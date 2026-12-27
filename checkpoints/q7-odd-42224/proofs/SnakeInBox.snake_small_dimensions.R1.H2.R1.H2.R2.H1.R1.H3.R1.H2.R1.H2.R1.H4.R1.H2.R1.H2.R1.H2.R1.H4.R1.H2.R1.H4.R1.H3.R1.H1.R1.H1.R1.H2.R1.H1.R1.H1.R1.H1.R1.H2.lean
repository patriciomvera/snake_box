import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2460311 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139651399532616) (lf 155653) (lf 155653)) (lf 2023615) (lf 140202699579551) (lf 3227907)) (node (lf 1302663) (lf 46734143692805) (lf 8781695141208057757862) (lf 3178833)) (node (lf 32987295203340) (lf 7315497029) (lf 132507057823949) (lf 524312)) (node (lf 1400875) (lf 119311441748119) (lf 2023635) (lf 16912842876))) (node (node (node (lf 4630585349) (lf 16913129596) (lf 4630585349) (lf 4630585349)) (lf 105015911211163) (lf 1153045214564909216) (lf 3244303)) (node (lf 14027202705) (lf 8412634141899923931268) (lf 62129454227529) (lf 3211631)) (node (lf 10805829783) (lf 1695943) (lf 62129856897071) (lf 11544002588)) (node (lf 96768634470540) (lf 6376104027) (lf 8523849851) (lf 139650460008506))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 69823350956079) (lf 15772442787) (lf 3195179)) (node (lf 14295474309) (lf 468414498119122952) (lf 1925227) (lf 12483354682)) (node (lf 2617548835) (lf 123709085556881) (lf 62129856946257) (lf 139648446742556)) (node (lf 4058562945784431853606) (lf 53332555767885) (lf 68726725247036) (lf 13423370312))) (node (node (node (lf 95118293082253) (lf 139653412798566) (lf 95118293082253) (lf 95118293082253)) (lf 4362584124) (lf 61029808365639) (lf 3326271)) (node (lf 204808) (lf 12175328519692063703106) (lf 68727060930667) (lf 15301640199)) (node (lf 10846892702916925472774) (lf 8043744303020015894674) (lf 8892402629997261095088) (lf 16912449576)) (node (lf 35737416572945) (lf 69825498701915) (lf 1153061708850118878) (lf 983107)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362992726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 135252682260630) (lf 53332690051153) (lf 3293443)) (node (lf 1695919) (lf 97926681079912863791333380) (lf 1908841) (lf 3178845)) (node (lf 50581561647116) (lf 7315496973) (lf 132507057627309) (lf 647192)) (node (lf 1342130966160039970) (lf 9076798002144061571222) (lf 8523817079) (lf 13087752250))) (node (node (node (lf 1155205) (lf 123159530176596) (lf 1155205) (lf 1155205)) (lf 12550750362) (lf 6913040483) (lf 3211543)) (node (lf 3422740499) (lf 56630687899719) (lf 57731139051561) (lf 3252619)) (node (lf 12819095707) (lf 53331750395977) (lf 69826438291503) (lf 13087506460)) (node (lf 129754184654988) (lf 6107586587) (lf 8523833451) (lf 647232))) (node (node (node (lf 40133852209157) (lf 131956428636256) (lf 40133852209157) (lf 40133852209157)) (lf 11732417495893935505438) (lf 55531981545509) (lf 3195187)) (node (lf 1237015) (lf 8560262142083443769540) (lf 7449960547) (lf 1105987)) (node (lf 3615787041520735256611) (lf 132506252353681) (lf 508967238281003088) (lf 548904)) (node (lf 16040468655) (lf 53332555702301) (lf 2072812) (lf 14227767363))) (node (node (node (lf 112711552835717) (lf 16912449656) (lf 112711552835717) (lf 112711552835717)) (lf 565315) (lf 4353900032388126785574) (lf 3227973)) (node (lf 50031738707987) (lf 1925325) (lf 68727060930637) (lf 16107044871)) (node (lf 15503581351) (lf 6174711890) (lf 1007735) (lf 1409091)) (node (lf 11216124826914795094032) (lf 69825498701855) (lf 1148553160883421374) (lf 17046683715)))) (node (node (node (node (lf 1204359) (lf 15302516836) (lf 1204359) (lf 1204359)) (lf 67624193466427) (lf 6510313552) (lf 3211529)) (node (lf 3288473609) (lf 112713432342661) (lf 57731273498665) (lf 3244383)) (node (lf 87971467575436) (lf 15906480269) (lf 139104127393965) (lf 15033171992)) (node (lf 129204227498147) (lf 123709622509781) (lf 8523800663) (lf 116560715481146))) (node (node (node (lf 73735) (lf 14228062292) (lf 73735) (lf 73735)) (lf 68723839311901) (lf 6913024035) (lf 3195163)) (node (lf 1269907) (lf 127008023060679) (lf 66527500509225) (lf 1105944)) (node (lf 8191210140627843104918) (lf 53331750363153) (lf 132507192090855) (lf 116558702215196)) (node (lf 4228259887) (lf 14698569883) (lf 8255135803) (lf 15033172032))) (node (node (node (lf 40134926082057) (lf 126459138850916) (lf 40134926082057) (lf 40134926082057)) (lf 12819325087) (lf 468429893160960036) (lf 3244349)) (node (lf 10256777031044749778950) (lf 8560262142083443769480) (lf 15906726115) (lf 1105999)) (node (lf 124256223805603) (lf 6107603027) (lf 141303419363565) (lf 1695784)) (node (lf 12819226791) (lf 68725718556701) (lf 69826438225983) (lf 15033172035))) (node (node (lf 647185) (lf 1614019) (lf 128108608643239) (lf 3260743)) (node (lf 102814874558611) (lf 1925339) (lf 13429788191944845590604) (lf 16912449543)) (node (lf 26940786663433) (lf 118761551708356) (lf 1007715) (lf 1695916)) (node (lf 131953275027628) (lf 105785658223678075989245982) (lf 141304224686305) (lf 116561655005256)))) (node (node (node (node (lf 1597603) (lf 16107823216) (lf 1597603) (lf 1597603)) (lf 4501284810151336230938) (lf 141302345441441) (lf 3195149)) (node (lf 14026940557) (lf 125908377247941) (lf 66527500755017) (lf 3228003)) (node (lf 4228112407) (lf 647239) (lf 62129856929895) (lf 983064)) (node (lf 1053937981860438178) (lf 123159866687700) (lf 2089207) (lf 126456320278586))) (node (node (node (lf 1122439) (lf 125358687682646) (lf 1122439) (lf 1122439)) (lf 1564735) (lf 15772459235) (lf 3195173)) (node (lf 1286291) (lf 1646665) (lf 132506789388489) (lf 1105960)) (node (lf 123156108132508) (lf 101553901283135817486237712) (lf 140203773485287) (lf 126454307012636)) (node (lf 7449468971) (lf 53332555816989) (lf 68726792364093) (lf 983104))) (node (node (node (lf 109960357789828) (lf 139653278580836) (lf 109960357789828) (lf 109960357789828)) (lf 17114325167) (lf 127558718603460) (lf 3211583)) (node (lf 963857191810515078) (lf 745551) (lf 15772442795) (lf 14362001415)) (node (lf 1368103) (lf 14295916691) (lf 141303419347177) (lf 15301640232)) (node (lf 1450033) (lf 105181121531399715726917660) (lf 572024230268092478) (lf 15435874371))) (node (node (lf 1187975) (lf 1613893) (lf 127008828350631) (lf 3244363)) (node (lf 120409073868947) (lf 6241787981) (lf 139104127639781) (lf 10469212184)) (node (lf 468400752277372964) (lf 531476438915366934) (lf 811059) (lf 15302230116)) (node (lf 3959840787) (lf 123710025162911) (lf 141304157569248) (lf 126457259802696))))) (node (node (node (node (node (lf 286725) (lf 14227767375) (lf 286725) (lf 286725)) (lf 1368215) (lf 8265145767599913156766) (lf 3252619)) (node (lf 1433735) (lf 55531042086981) (lf 9076843046387410583718) (lf 3211601)) (node (lf 50579481247756) (lf 5167947789) (lf 132507057823917) (lf 548888)) (node (lf 32438747488291) (lf 122609976631447) (lf 1859795) (lf 17047060606))) (node (node (node (lf 4630814725) (lf 17046683727) (lf 4630814725) (lf 4630814725)) (lf 104466155389082) (lf 1153045214564843680) (lf 3260687)) (node (lf 7674638256168252833928) (lf 8412670170696942895236) (lf 62129454227497) (lf 3285391)) (node (lf 12819112095) (lf 1827023) (lf 69826572574767) (lf 102265050841116)) (node (lf 129754184655018) (lf 6241869907) (lf 8389615723) (lf 548928))) (node (node (node (lf 13745036271621) (lf 139652339056726) (lf 13745036271621) (lf 13745036271621)) (lf 69823350956063) (lf 8634112179769926238370) (lf 3309867)) (node (lf 1745053) (lf 468418346611163144) (lf 7449976939) (lf 524295)) (node (lf 2885984291) (lf 132505178579089) (lf 62129856946225) (lf 1409064)) (node (lf 11879702699) (lf 68725987057749) (lf 17181941996) (lf 1695811))) (node (node (node (lf 112710479126669) (lf 16107110512) (lf 112710479126669) (lf 112710479126669)) (lf 4362584112) (lf 61029808365607) (lf 3350935)) (node (lf 1269787) (lf 1695949) (lf 68726792478821) (lf 15301927012)) (node (lf 10847144907794593103878) (lf 1744981) (lf 9445818464107209818288) (lf 17046683688)) (node (lf 62126769446953) (lf 53332690034719) (lf 1153061708850118846) (lf 1597560)))) (node (node (node (node (lf 1106053) (lf 15033172047) (lf 1106053) (lf 1106053)) (lf 1531963) (lf 53332622934096) (lf 3326211)) (node (lf 927837191354318982) (lf 97926681115943859833552900) (lf 62129454243941) (lf 3195229)) (node (lf 10805813403) (lf 14027432133) (lf 139104127590605) (lf 1695768)) (node (lf 96218878664867) (lf 9076770979996205891734) (lf 8121147495) (lf 109963645616186))) (node (node (node (lf 13221601413) (lf 125358553464916) (lf 13221601413) (lf 13221601413)) (lf 35738222026781) (lf 7181475939) (lf 3227927)) (node (lf 5570224147) (lf 98530627489893313900199942) (lf 66528037642313) (lf 3187075)) (node (lf 14966579355) (lf 62127843418185) (lf 110620845065368920025317422) (lf 109961632350236)) (node (lf 1433647) (lf 4501428942933745877018) (lf 8523833435) (lf 1695808))) (node (node (node (lf 22541666230281) (lf 15033368672) (lf 22541666230281) (lf 22541666230281)) (lf 11732696719620923834398) (lf 59930162274341) (lf 3277107)) (node (lf 17044108140563) (lf 7969930299079227113608) (lf 7449960491) (lf 1597575)) (node (lf 11476983971) (lf 8855446076609906966672) (lf 508967238281003056) (lf 1597480)) (node (lf 11745452199) (lf 68725987057693) (lf 17181941996) (lf 14228676692))) (node (node (node (lf 112711552966797) (lf 17046683768) (lf 112711552966797) (lf 112711552966797)) (lf 581699) (lf 4353927054535982366758) (lf 3342661)) (node (lf 10404368998033204142098) (lf 1794255) (lf 68726792429645) (lf 16107233392)) (node (lf 1035923583015338118) (lf 5704925252) (lf 974947) (lf 1597612)) (node (lf 132503030849709) (lf 69825364451415) (lf 141304359002353) (lf 17047249022)))) (node (node (node (node (lf 1335431) (lf 15435874383) (lf 1335431) (lf 1335431)) (lf 34638576115739) (lf 141302345490649) (lf 3227913)) (node (lf 5435957257) (lf 125908377215173) (lf 66528037642343) (lf 3277151)) (node (lf 1302559) (lf 1062963875027648652) (lf 9298240007368016167116) (lf 15301640216)) (node (lf 129205167038635) (lf 119311441764553) (lf 7986798679) (lf 117660227125306))) (node (node (node (lf 188423) (lf 138552693194836) (lf 188423) (lf 188423)) (lf 1423172670715281436) (lf 7181459491) (lf 3277083)) (node (lf 1728659) (lf 7896134315035445444742) (lf 132506789404901) (lf 10469212167)) (node (lf 123705863954589) (lf 62127843385361) (lf 140203907735787) (lf 117658213859356)) (node (lf 7449485359) (lf 122060489244826) (lf 2072701) (lf 15301640256))) (node (node (node (lf 79791760533807327459983364) (lf 131956697071716) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 17114325179) (lf 486445941139210276) (lf 3277117)) (node (lf 10256777031044682629126) (lf 8560262142083443753096) (lf 15906726059) (lf 1695879)) (node (lf 55528088969251) (lf 5704933395) (lf 141303419363561) (lf 14227767336)) (node (lf 16040452263) (lf 68725718491165) (lf 572024230805094494) (lf 15033983072))) (node (node (lf 647199) (lf 1630403) (lf 131407277777063) (lf 3342663)) (node (lf 120409073885339) (lf 1053962173398220994) (lf 132507057873125) (lf 16912539772)) (node (lf 26940786647049) (lf 1761367) (lf 1007699) (lf 14228488276)) (node (lf 131953275027600) (lf 123710025195735) (lf 141304291885296) (lf 117661166649416)))) (node (node (node (node (lf 873787397950718084) (lf 983119) (lf 873787397950718084) (lf 873787397950718084)) (lf 4501284810151336165402) (lf 141302345375905) (lf 3326221)) (node (lf 10805715081) (lf 125907840311429) (lf 66527500754985) (lf 3178861)) (node (lf 6375596055) (lf 778319) (lf 69826572574827) (lf 16912449560)) (node (lf 1053944579064422562) (lf 119311374647496) (lf 16577781975) (lf 131953878499386))) (node (node (node (lf 1237127) (lf 126458199326806) (lf 1237127) (lf 1237127)) (lf 35738356244527) (lf 15369789603) (lf 3211559)) (node (lf 14295474323) (lf 40136939708425) (lf 131957033582820) (lf 1409031)) (node (lf 123156108132496) (lf 101553901350691461298487312) (lf 8855513644349823500462) (lf 131951865233436)) (node (lf 4228243495) (lf 68725718605909) (lf 68727664902236) (lf 16912449600))) (node (node (node (lf 1155085) (lf 131956831289446) (lf 1155085) (lf 1155085)) (lf 17114325151) (lf 129757741859012) (lf 3244351)) (node (lf 204822) (lf 876623) (lf 1071986469458690218) (lf 14362402902)) (node (lf 25841275035683) (lf 14698602707) (lf 141303419314353) (lf 15435874344)) (node (lf 35737416622121) (lf 105181121517887267174711324) (lf 572022031244836926) (lf 15436636262))) (node (node (lf 1302673) (lf 46734412161093) (lf 131407143297191) (lf 3260747)) (node (lf 981871590655615122) (lf 7315529805) (lf 130307900350637) (lf 327704)) (node (lf 468396903785332744) (lf 531472590289027094) (lf 679987) (lf 15436447846)) (node (lf 1378133375235407890) (lf 140202833862815) (lf 3162371) (lf 131954818023496))))) (node (node (node (node (node (lf 286739) (lf 14228774996) (lf 286739) (lf 286739)) (lf 2023591) (lf 9371954918371161129118) (lf 3260675)) (node (lf 1433759) (lf 55531042021381) (lf 9076870068535266164902) (lf 3244369)) (node (lf 50581561647130) (lf 7315628109) (lf 139104396091597) (lf 1597464)) (node (lf 58827831861283) (lf 9076798002144061571270) (lf 16510632146) (lf 12482773050))) (node (node (node (lf 1122437) (lf 17047347326) (lf 1122437) (lf 1122437)) (lf 12752216234) (lf 1153045214162190496) (lf 3293455)) (node (lf 1204243) (lf 8412670172895966150788) (lf 66527500738633) (lf 3309935)) (node (lf 14966595743) (lf 1958095) (lf 69826438324327) (lf 10469507100)) (node (lf 1062946280693907596) (lf 6241869851) (lf 8389615707) (lf 1597504))) (node (node (node (lf 22541129293829) (lf 125359358771296) (lf 22541129293829) (lf 22541129293829)) (lf 69823216705583) (lf 1876069) (lf 3178801)) (node (lf 1745029) (lf 468418346611146760) (lf 7315742819) (lf 1105984)) (node (lf 6644080675) (lf 132506252353737) (lf 62129856716849) (lf 12482723880)) (node (lf 11879702695) (lf 53332555767837) (lf 17181941996) (lf 1597519))) (node (node (node (lf 112711552868493) (lf 138554572243056) (lf 112711552868493) (lf 112711552868493)) (lf 4362567728) (lf 4353927054535982596166) (lf 3178821)) (node (lf 32437539397651) (lf 1679555) (lf 68727060930661) (lf 15435874311)) (node (lf 11745419427) (lf 51132995625029) (lf 9445818464106941382832) (lf 12483657786)) (node (lf 62125695639569) (lf 69825498701911) (lf 1153061708849987774) (lf 16912449603)))) (node (node (node (node (lf 1335429) (lf 15034081376) (lf 1335429) (lf 1335429)) (lf 34638710399027) (lf 6510329948) (lf 3350935)) (node (lf 1187857) (lf 117111747322053) (lf 66527500755045) (lf 3277149)) (node (lf 10537361549) (lf 15906480325) (lf 139104127590573) (lf 14227767320)) (node (lf 102816082665643) (lf 9076798002144061472918) (lf 8121147479) (lf 12482895930))) (node (node (node (lf 1613957) (lf 126458065109076) (lf 1613957) (lf 1613957)) (lf 68723839311931) (lf 6778806307) (lf 3277079)) (node (lf 369322658980085779) (lf 98531217785703672605851654) (lf 66528037642281) (lf 3219847)) (node (lf 14966579351) (lf 62128917192781) (lf 110621361578709332567638062) (lf 10469629980)) (node (lf 3288719403) (lf 14967070931) (lf 8523833403) (lf 14227767360))) (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 11732696719070832476190) (lf 486445941139456068) (lf 3178813)) (node (lf 47830433718291) (lf 8560226109437932765320) (lf 7181459499) (lf 13422878792)) (node (lf 15235080355) (lf 1728595) (lf 508967238012370992) (lf 13422362664)) (node (lf 12819226795) (lf 68725718556749) (lf 2089087) (lf 14362001475))) (node (node (node (lf 918820095555379332) (lf 139654889193596) (lf 918820095555379332) (lf 918820095555379332)) (lf 680003) (lf 131407277777123) (lf 3211591)) (node (lf 10404369013426501148690) (lf 1925327) (lf 13429734148749317144652) (lf 983047)) (node (lf 26940786663461) (lf 6174711876) (lf 974931) (lf 13423181896)) (node (lf 132503030833297) (lf 69825364418591) (lf 141304359002337) (lf 13422420040)))) (node (node (node (node (lf 1335443) (lf 15436734566) (lf 1335443) (lf 1335443)) (lf 2287666513556575436826) (lf 141302345490641) (lf 3326217)) (node (lf 5436219409) (lf 117111478853765) (lf 62129454243913) (lf 3318163)) (node (lf 2080595991) (lf 1695823) (lf 9298226494919463764140) (lf 15435874328)) (node (lf 102816082649251) (lf 123709622509769) (lf 17114783975) (lf 123157785346106))) (node (node (node (lf 319495) (lf 139652204838996) (lf 319495) (lf 319495)) (lf 1423205656064114716) (lf 106993846205060452603936802) (lf 3326235)) (node (lf 10403111059) (lf 8486430125394151096454) (lf 128108608659657) (lf 10470088732)) (node (lf 123705863938193) (lf 62128917192721) (lf 140203907735783) (lf 123155772080156)) (node (lf 3154468903) (lf 53332555817045) (lf 68727732019293) (lf 15435874368))) (node (node (node (lf 79791760605864921497911300) (lf 15301804132) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 140200551866543) (lf 1062977070778040516) (lf 3309885)) (node (lf 14429642899) (lf 647245) (lf 16040943843) (lf 14227767303)) (node (lf 55528088969221) (lf 14430150867) (lf 141303419363537) (lf 14362001448)) (node (lf 16040583343) (lf 105181121531399715726983244) (lf 572024230805094462) (lf 15301640259))) (node (node (lf 647215) (lf 1728707) (lf 131407143526599) (lf 3162443)) (node (lf 102815008776339) (lf 1679437) (lf 139104396091627) (lf 17046683655)) (node (lf 57727649128457) (lf 52232641372183) (lf 1007667) (lf 14362706006)) (node (lf 131953275011216) (lf 140202833862875) (lf 141304291885280) (lf 123158724870216)))) (node (node (node (node (lf 1089541) (lf 1695864) (lf 1089541) (lf 1089541)) (lf 4501275802401721630746) (lf 1153045214564909264) (lf 3162383)) (node (lf 11879587985) (lf 125908377182341) (lf 57731273269289) (lf 3309933)) (node (lf 6375858207) (lf 909391) (lf 62129856929839) (lf 17046683672)) (node (lf 97318390292621) (lf 123159866671304) (lf 2023655) (lf 12483231802))) (node (node (node (lf 1368199) (lf 131955757547606) (lf 1368199) (lf 1368199)) (lf 35738356244511) (lf 15772475619) (lf 3227943)) (node (lf 1745043) (lf 44535120437257) (lf 128108541542600) (lf 1409159)) (node (lf 123156108116112) (lf 132505178579145) (lf 9372022478413690945710) (lf 10469965852)) (node (lf 7449468967) (lf 51133398294557) (lf 68727664902204) (lf 17046683712))) (node (node (node (lf 1207006482650996740) (lf 15436021862) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 35738356260913) (lf 129757943210180) (lf 3277119)) (node (lf 1677901832) (lf 876611) (lf 1941613) (lf 15033171975)) (node (lf 56627600613411) (lf 14430134419) (lf 9445818464107210014928) (lf 16107044904)) (node (lf 62125695688745) (lf 1826911) (lf 141304358887647) (lf 16107044931))) (node (node (lf 1433745) (lf 55530505183301) (lf 9076870068535266394310) (lf 3293515)) (node (lf 981886983952621714) (lf 5436448781) (lf 139104127639725) (lf 1409048)) (node (lf 468400752277372936) (lf 531476438915268630) (lf 549504032302579762) (lf 16107536496)) (node (lf 1564839) (lf 140202699612375) (lf 3187075) (lf 13422755912))))) (node (node (node (node (node (lf 548899) (lf 14362001487) (lf 548899) (lf 548899)) (lf 2023575) (lf 1843297) (lf 3285391)) (node (lf 1695903) (lf 97926090784102505085681668) (lf 9076870067985174806694) (lf 3342673)) (node (lf 414364153013288972) (lf 6241755149) (lf 139104396091565) (lf 13422362648)) (node (lf 1342104577880973346) (lf 8191327264458147414166) (lf 2023543) (lf 12482797626))) (node (node (node (lf 13221568645) (lf 117661971955796) (lf 13221568645) (lf 13221568645)) (lf 12752216218) (lf 1859683) (lf 3326223)) (node (lf 1812127763) (lf 1630279) (lf 66527500738601) (lf 3342703)) (node (lf 10671579287) (lf 1712209) (lf 69826438324271) (lf 10469531676)) (node (lf 129753983303820) (lf 6376087579) (lf 8389615675) (lf 13422362688))) (node (node (node (lf 22541666164741) (lf 126458870415456) (lf 22541666164741) (lf 22541666164741)) (lf 69823216705567) (lf 59930162520133) (lf 3309873)) (node (lf 116558702723204) (lf 128107668906121) (lf 7315742763) (lf 1597447)) (node (lf 2886000675) (lf 132505178546321) (lf 62129722499121) (lf 524328)) (node (lf 12819243183) (lf 68725987057741) (lf 2097405) (lf 1695939))) (node (node (node (lf 95118293049477) (lf 139654083887216) (lf 95118293049477) (lf 95118293049477)) (lf 1597507) (lf 4353927054535982596134) (lf 3195205)) (node (lf 50031738724379) (lf 1794253) (lf 62129722662989) (lf 15436144742)) (node (lf 15503515811) (lf 50583239802948) (lf 9445818463007429755056) (lf 1409088)) (node (lf 62126769446929) (lf 53332690001951) (lf 1153061708313116862) (lf 16913031292)))) (node (node (node (node (lf 1597573) (lf 15301640271) (lf 1597573) (lf 1597573)) (lf 34638710399003) (lf 6510329936) (lf 3178761)) (node (lf 5435957261) (lf 125907840344261) (lf 57731273498697) (lf 3211615)) (node (lf 10805813389) (lf 13758931085) (lf 130307497500845) (lf 14362001432)) (node (lf 102815948431523) (lf 9076798001593970114710) (lf 8523800679) (lf 13893058618))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (lf 68723570860061) (lf 7181492323) (lf 3326231)) (node (lf 1237139) (lf 98531217821735768159698950) (lf 62129453998121) (lf 196615)) (node (lf 14966841503) (lf 62128917192777) (lf 110621361574202983892762670) (lf 13892812828)) (node (lf 3288719399) (lf 14967070875) (lf 8255266875) (lf 14362001472))) (node (node (node (lf 40134926016521) (lf 139653010145376) (lf 40134926016521) (lf 40134926016521)) (lf 12819325103) (lf 486445941139456036) (lf 3195197)) (node (lf 47830836387863) (lf 8560262138234951729288) (lf 4501501009324950700074) (lf 1695751)) (node (lf 15235113123) (lf 5839167571) (lf 508966138500743216) (lf 647208)) (node (lf 16040452267) (lf 51132995575837) (lf 69827243663455) (lf 14362894422))) (node (node (lf 253969) (lf 811075) (lf 128108608643271) (lf 3227975)) (node (lf 102815008792731) (lf 1794243) (lf 13429788193594314408012) (lf 1106040)) (node (lf 22542605918217) (lf 14295916741) (lf 974899) (lf 1409103)) (node (lf 97318457409680) (lf 105784551419033653416149022) (lf 141304358904033) (lf 13893173320)))) (node (node (node (node (lf 1597587) (lf 16107044943) (lf 1597587) (lf 1597587)) (lf 4501284810151336230954) (lf 141302345490593) (lf 3178765)) (node (lf 10805715085) (lf 125907571875973) (lf 62129454243881) (lf 3342687)) (node (lf 4228112411) (lf 663631) (lf 1957999) (lf 16107044888)) (node (lf 129205167022243) (lf 123709622493385) (lf 17114783959) (lf 125356808634426))) (node (node (node (lf 581639) (lf 123159664394326) (lf 581639) (lf 581639)) (lf 1423205656265465884) (lf 15504023779) (lf 3178789)) (node (lf 14161240211) (lf 8486466157489704943750) (lf 132506789404873) (lf 327687)) (node (lf 88521290514576) (lf 101553310987325458780586000) (lf 140203907735727) (lf 125354795368476)) (node (lf 4228243499) (lf 68725987057755) (lf 68727731888189) (lf 16107044928))) (node (node (node (lf 79174032212100) (lf 138553766936676) (lf 79174032212100) (lf 79174032212100)) (lf 140200551866527) (lf 129757943210210) (lf 3326269)) (node (lf 14429708439) (lf 745549) (lf 16040943787) (lf 14228185172)) (node (lf 1315106069256880132) (lf 14698586323) (lf 141303419363505) (lf 15033172008)) (node (lf 8781505959783715651750) (lf 105180088500219139439820828) (lf 572024230804963390) (lf 15302418532))) (node (node (lf 9961593105864873607174) (lf 1859779) (lf 131407143526567) (lf 3195211)) (node (lf 120409073901723) (lf 5436448837) (lf 132507057873069) (lf 17046757502)) (node (lf 216195324652584968) (lf 531476438915366982) (lf 811091) (lf 15033794656)) (node (lf 3959840803) (lf 140202833862871) (lf 141304291786976) (lf 125357748158536)))) (node (node (node (node (lf 2483101701) (lf 16912449615) (lf 2483101701) (lf 2483101701)) (lf 4501284809600976371738) (lf 1013431976446263456) (lf 3211535)) (node (lf 14027071633) (lf 7822338331541218279556) (lf 66528037642341) (lf 3342701)) (node (lf 10805829787) (lf 1712335) (lf 69826572574823) (lf 10469310492)) (node (lf 130303739125901) (lf 1794139) (lf 2023639) (lf 138550948364346))) (node (node (node (lf 1630343) (lf 14362280022) (lf 1630343) (lf 1630343)) (lf 69823350956091) (lf 15504007331) (lf 3326247)) (node (lf 1286277) (lf 468418346611163204) (lf 131957033582792) (lf 12482723847)) (node (lf 1335331) (lf 132506252353741) (lf 1974385) (lf 138548935098396)) (node (lf 7449600047) (lf 68725718605853) (lf 68727664771132) (lf 13422362691))) (node (node (node (lf 95117487743109) (lf 138553901154406) (lf 95117487743109) (lf 95117487743109)) (lf 35738289143856) (lf 1892455) (lf 3309887)) (node (lf 1677901832) (lf 876635) (lf 62129722712165) (lf 15033491552)) (node (lf 56628003282983) (lf 14698569875) (lf 9445818464107210014896) (lf 983080)) (node (lf 62126769446959) (lf 53332690034775) (lf 140203773386943) (lf 16107724912))) (node (node (lf 1695889) (lf 55531042054213) (lf 9076870068535266394278) (lf 3342667)) (node (lf 1286173) (lf 6241755205) (lf 139104396091621) (lf 12482723864)) (node (lf 468400752277356552) (lf 119311441748167) (lf 2023651) (lf 1409144)) (node (lf 1564823) (lf 122610245099679) (lf 3195139) (lf 138551887888456))))))
set_option maxRecDepth 524288 in
private def p2460311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1e3e7801a8d5b1f6c00d46ab8e52006a354c7d700351a8e3f5801a8d331d2c00d46958ed6006a345c7c1003519f63e3801a8cdf1f1400d46638d8e006a177c2ef003509ce139801a84cf099c00d427584ea006a172c2e5003509c6138801a84ef09dc00d460b8cc6182a330c6630cc1195e33186568c7f198c31f46358cc618d2317c6630c5d186e331861a8c2b198c30a42e18d2a0b8203bc69500ed002634a80088c0b1a8c30244358d5210d231ec6a90c7918ae354862a8ccf1aa433746218d5a1882327c6ad119917fe35685fe8c971ab434546498d5a199a312c6ad0c9d186635686188c3b1aac30e44358d3210d2170c67d05c107ee32581fa8c4319240fd40778c4a01da30ec61d00ed182631080768013182400446058c0a0022305c60b001119de18e8676915b09bc4a248a7915a229a307c0310c1d268e1ab83b291e312344784163806a058a0b0c03502c110d613784348a5b0c742964339862e0ce2144c269051114ae18e852a8a5f0c7429743f186360fc21f7c31b07dd0a2e134828a850f09a4143405580620152029c03100a50abe01b82ae855b00dc15642ab806e0aaa19bc317066d0cee18b833a81a700cc06940d1806603424afc32512bd19d61298998853f0c9433a405784e20a7a01cc03900ad0d2e18f834a81b300ec06c416b807a05aa29dc3250a751016191840486c309d41b042a184e20a82151c2710545110e13b844288070c8c20142b784e60ada159c273056514f6192853c856b09cc15a4059807201624adc1cf12b5268628f842908cd267e4a085be933b166c158847c933718b4311c62300ed23be00488ef0c5126662cc85e8920317542a581dd0ba6152c08e81e5049324041244997871e15fc22d45ff8bfe00224cac4a7095a214a4c9c5490a9e146c0f28896932306440d1498f87ba17a24c6c3c30b75071e04e81c6922f245c088498b8876054223dc47b041126260f681eb0115261e075821c930b063c11249838322054233bc2e10a5619dc35686a0930300ec01e86f70b3208224b1c78f12c525fe0c9822492fb16842dd463b8a06117229cc4d304490fae1f683eb112d0e3629c85e2870f0e1c2c0838c8c7318ec356863892f7166c158838c9203240403b46238d46188a4bcc5090ac50a9613882a48acb12dc29a856492ef14cc27b856292eb0d3c1b3497381920de2445c517111525c60cb82288ff31fe425884990eb51fe63a6849b0ff125be12c825b011525b62df896b8ae60d9a1bdc34f06f525a6197854e92cf12e422a49658b4216fa4aac43712a9258e360808a92c303241ee838892bf10dc21c853c92bb167c2c2495b89ae06624acc4b708fd255e2d085d68bf71aac2fd80088cd31aa433446138d52184a4aac5950a6a11f24a9c59512a310fc2c2494f8b4e25361e585be8cff19fc170494b89ba17224a4c5a7045a16fa4a3c22d10e92516217843110ed250e1e18368928315cc1b4493f84fe248a49ec15d08d124ee15484688c8b191403b493981861d0230fc61f00ed24de154893588521192499c06b034d24c603b86810d561872497c34f06d124b6187845a925712cc22b492980a205fa493c32f0821249611582608cf319e4170492388521132490c4510aee0daa48fc27f1149247613f836c923709e41b6491980a2038248bc1a701c6060410e4291852200a418949158532116a33dc68d0c0f0b84303867a922701ac0d4491180a20372487c29708b124362b8844e921712bc484c32f0585241e21b859b056212d42414905824e03ea481c077049a240631186a30cb923fe27285bc91fb0a641b848fb886e0a4c25a845891f314c421e847c91ef0fcc1ad838491eb0d5c1b848f389e610e422a4675813a072404545fd8bfa19d417048f18852113a477c6ad0bfd23b60f383350a9d23ae11383af0bd104f62d085bc827304e403d813c91d3024413148e78986132422648e5869e0de2471c2c101260afa2edc57b06d517662ed85690bb1238641785f11051237e2f888a891bb0d341c448db8aea16fa46cc8cb0116235e07788d584a2089a465c18d1195234e149845491a30ac41c748cf8876115a466c67705c1232e12782249193133410f48c784aa095c04548c58bda230e1fb85970bc923060c78228917f0f942eb48bd8e6a1cfc3a088bb8bda171a022c18f0345010e02280430df522e621b8454916f143422b48b58a6a178a338c6a30ce122ce158859b071522c62d385be88f711ec2f448af8852123422848ad84e209cc16741c7838e048c04548ab863e0c8416848a98a0e1712453c2d1059e0c2c15248a5869e0daa451c3c506d918c635686308c831ab432047cb8f96006a450c58306e1227e36b880501151e263c486c1003522762f687b0913704ac07d48998a42146444bc07705c2187c3568676912b0d541c54893878a1032448c1e3111f147c2a5488d87ca1032445c3dd0ba522261aa83888133140c0f681a90132159a443c355070922161e885be8c1f01dc02a861d0d56183a441c0610351189e339860d80ee183431348818796103243fc27906d521f6281845690f7038402080a290f30d242114603801201dc2ff86ad0c3d180600486030c0121de00482e10c021aa433c48758b4e16f2322c61d0d561912439c1350266022a438c32d079210421dcc3b907be1032437c29306e1) (q (ReplayFast.packedGroup 6 0x15cc2d78a510c9d13364f086230c5a1a4c30f80770cbe1874332864d095a290451489cb099a07dc2ff8a25808e0382266c9e1148212b451489fd099a0d3c1f889d10c9e28ec31889e113fa29042ff8185144a246414488a2944b03ac125821e93a30cb41e0840a899b18c44fe8a4113a615f452880eb0c9e133451249cb800a00040fc827a936716242d68a1b13c228d452089cb047e175c2ea8a33124a28b44e88a1f145614a42938a4707de1a3c318864f14a215ec1a989b294a30da417f836a948f29041a788a506d20bfc517c6070d1a0f62515ca2d0c3a188c344869307de0d3c452836905fe0f6250fc23f1466290451a89e1145527462c485ad1436173429f8a150a3617dc30f8623080e28ba4e5c9bf143e272c3d885f10f6d272e2c48a41146a27842d68a1b13fa246406d80e1008e291c12285d513a206e42938a4f043e15ec0fb81f906d2182c4e54a4f93fa290405380d30c5218c432780eb0782228c17b8410948f29042d68a1b0c3e291c50d86090cce188c31689fd149a034c1a783e506ee15f42e984610559293630f8a41000a0d4c510836b0afa0a0c215864e943f16245208a3513c216b450d85cd142a187c06d891901c201040238a1f148f07dc0fc85fe943f188c316861d0cca187c256853f148217dc52680d30bfe24bc4528a47143d29363d380c9148200141a980cd14420dac2be87af04f210a41ca87b505620b2c20a838681cf0d4407383bd145a0eaa525ca4106d215f41e784330c9d292651683ee948f2904508842d06a215f2522c5cd1487101c2fb4a4184da09a41b54a3f847a098251ec9e10c3a188c332862d0512000451dc0471473034c06e4a1d83b608ec12f42af8f7a17ac3db427b895a27f450c89e10c3e182451085ff0cce0144488832f058a0b0c1a980cd04f60abc50e857c946f1a3c1f749b381d626ca51ac24701b528ce0f082629463046c06d4a2f8c9e1a4c1f7892f05fe2292516c35107420da2515c23f0b5a286c2e6840713b2036c2fb891901c2098c29f804703b6188c31680d3000a07e41a980a7144215f421489b2945327f45084a2783ee050c512c2370439288e1a7835311df23bc06942478b5a046c1234a218c3a187c33285ff06a60da41b58a1f85fe0a2250ec42f0c9d286e18e831b0ba52866136826f0af9282606d80e113fa26fc023861f0c461924508862d1412034a50bc5ad07d2091a50ac5ad048a148c2ea4a11942215ec0fb81f914270dac14285fe9423283c505c9ff14162482507c15302aa17fc1a9857d08920daa506c9ff08a6282e141864e94130d4c1b4836b07820a22453c8a70ebd281e3a8800f0032005c34a48a7914e21a2502c339081d280e28f858f0ba5280620785450bb127fe26f842b089d27f61a883b506d127ee28d84df0a95091e12385d692cf0a3c4b348a7914e171a4fcc1e304c9229e45387b893ef0a3c25a8454914f229c431877f13eb141c2e449f382960822453c77f03c61e74453873d13d708ac13249e98b2220fa453c9e90a7e1e744f989eb0976229a4f9c5990b3a21ac4e7885c914f27a43ce89eb114d021604289ed80f607ca453c85510ba20c40f187190dde20742e484dd09fa14444a289b5017e27b43fe89cf10d617b44538585029a098c11c89f1841227be06480da914f0d6c1d882b70732044445380610071273e11f89ce93db10a4251827f089927ae40e85c909fa14444a289b5087e059c0a88585033e0ec408849e993be1dfa382c00f0e09279e11f892493cb05644f1c0c9041126de3d589b6934b003c4d249e1806600c406e49df8a1a17224eec241048618224edc3390bfa1a024ecc5ad047e22fa4ebc0c901b9275613f82c493a70f141b449d18b5a22fa4e7c5ad139127361da89cb878219fa198c3310652270245fc591117d27262c7851f0ba9271e3048667055927162148468938712a413f8920934f003c4d34945801e25124e0c3e107d2225a4dfc04b01c126f602884af02fd26ee3b8877d0a0a26b600789ac93730d4c1b449b78032005c00786c6936b02fc05c86c8936716b42ea821f0372132c03b86a50a5526c61968896935f044405c80fc935b005c00c868a935713742a749a983c6098a4d3c019002e1e224d2c019002e1aa2485c05112151c1600c8704928b006400b86c8919b0a041b647eb8632189c15747e7827e17fa3f1c7210fbf08ac3b247db879604123ebc845094e1d5a3e9c74f0e92180a3e7c1df09c2225a3e5c97f002d1f1e07882268f8b0e1c1c4859b05691f060a8857f04111e96077825104451dae12982248e9710b42be44858b8216f41df83d30b4619e2240c4810afe1212394c0f905dd1c1600b86b48dc706340c7867d0115006e375801a8dbf1b7c3d246cd8de61daa365c6b10e091b26377874a8d8f1b1439446b58dae1f2a356c6db0d8d1aae37386ac8d531ad435546a38dc61aa234cc6f70d451a5635c86988d171af434a466f8d9a1a2a179c6d305e5198e368866e805f00bc3314273807e09ca133c6c904cd0ade19082b685670c8415942b586420ad233ec6d30cf90abe18c82ae855b0c6415642ab86320aaa157c26b055d0ab613582ac855709ac15542f38d960bca00cc01905e5003e00782f2802f005c179401b8fbe006a3d2c7d300351dae3f3801a8e0b1c1400d474b8fc6006a394c7a50035) (ReplayFast.packedGroup 6 0x14fc2f985f909ba152c28b82f10a260b9c1888111017203f41fd812913310bc617884d309a202fc05c86cd02a207f42cc85e90b0a0fdc1b04009914e00242e383db094e12b44158a5d105d0f6e3c885c90ee60f6c41a8507105e297c3d6464b900a1c121edc803100a1b542f685eb0f5a20a441781e313f2293c11589a90ee608e411d85c90b32137428884fd11da153c2a5861f065a145c32585e907ba10341ed839f0e09002600485c694fb13fc2e14a7b8a0e144453cc8190032003c00b801a8cbf141c32f4a778b1a239253ac345084529ce3be84ff0ef129ae0f187668013229c0048a6b0f0929c60a9844e94df02e405f878894db046406d4a6b8dfe29ac536879b0b92141c3b24a6d8b9a14fc2fb8407135212b44df878d0d7e252c12081e30a9e152c4cd851f14cb090c0f189dd0c1a18f4343833700a226f4532817c94d71e842f685eb0f2a1e6c37f84ad03c626a43c686bf01a3172426e88ed0a9606fc06d81191205002645380090e02034438b89f50df929a6489801894cf07e41a9857d14a21324327826303c2076c30f40d194be0342532c14102c529865168369145f294451740d18e3a17b42f587110e2e1c040f184ad13d61be452787090d5e1c0c4fe80d10b92137453088ed0a9e152c196820f14c606f430f86090c9e18f428c816294c705e400f817c94c304fc526c0b9017e1b2a107c5ff0c02187c28e867881a31c24357894b095a078c2a7832f11da27f400081f906a626a4132823b042208f41078a4d0c4602b42c6862d01a1297e11f89a88997132c10f4a5d89fe172252dc1b30ba905ee028817a94b30ed420643e387c610324d9c685046f0ce42084009914e26cc4df8009109e08dc44ec89d0f79213e52b88670be2213a52bc5ed0bd6212211bc4ad03c6293c11b8a55862e0c742a64a4f847a26a211bc4ad03c608dc2e484dd0a9e266e17c890985ee0db2464c9e101b626a411d899b14110a061ec868d0c4614743034237895a27840f18919135208ec30e85c90d02137419b854e8013289c52089fd001215bc2b4856b0ada0dac4e98a51046e0a0415784ad01b6046408a8219043e246407080470b92295426e866b0cfe0a2426589ff02e6152a140ca250501197e2868852850308f44d4826312320384518817302ea103c2e4833909ba1a142278669051108de004856d14a2274c1b5858d13fa290420382370502195437a85eb0dd1195648c864d947618d630e86230d021a4c19c844987e2103a140c58d0ad6161c29f84ad03c617dc06d8265006603242e482631396246426e8239047628f4227854b0c3e054c28b864f0bfe17a426080a505020b9c28883110fc61dd4088840101f90a062c5858d0b0e0c8c10489810502092c05f800f07fa1cca140c32302ce00641fe883a849709d413b8584846f00242b68a5113a60dac2c5858d0ad215bc15784ad046e272c142828103ba28f211bc4ad148218d411b81dd089108de4f0861d00ee187c3f5864d0cca197c125823705120144484423793c227fc26f81530bfe08dc10b82190996029c2a5817301b918d625689e113fa2904327867f0bfa187c32b86650c6a0a2406d8a4f0aea08dc10c457583ba06ec0df81790896152a075c1dd0a9a153c0de844b02f100264fe8a4113c203ac039891901b6038408c811b01960454023840f081a0f141e0800904c6078c10ac3390d0a1a0c300864f028f07dc2d78185043d002652082af095a00242ba85710ae616bc1b5867f0bfa195c30586650512054c227854702f208dc0a3821480132904464857b043e086452a867f030a08dc004865494ab195c11b48c994820dac52988c903ee18042fd86510cca0a244ff84df046e086c0b984cb0a952326464857c94a719fc2fe860b0cca13360fb874b051103ae07584cd1477076c514c23b04c5133651380e1008e246406d89e1099a2742513c3170636103a4e8c9fd1482187430f86230c12199434086930c5a282452889d10b5e193a504c34f06a6034a4e8c9fd14820dac528864f06720a24207842b07e215f406681f70c01133607080471232278452084ad03c6099413182110b9213742a5854f063a0cb430e861f141219945148289114903ae4fe8a410f520abc25684cd03ba1124075864f036b0cb41e0854f028b0c041b640eb895a18d40ee89e113fa290433680eb0aea15c42b9836b14a2272c33f85fd0cca0a240a281b50a96182c22581838306056c0a4463583ba0144197817d0c5306f42a641b593fa290452885fd0cca19fc32b84ad03ba0dac4e589d3051205142a5844b01b605e411b80a7036a06ec10a414593fa290452885fd0cca0dac25681dd13960a2433f865713a60da40df8521037206f415681790896153c11b8409042a0ddc52780da81d71a3c31481dd095a27844fe8145069e0d4c1f88a3913a2011c07544498a3a10d64a5854a81d727f4520867f0bfa199432b863513fa2904305815b02fa05e402881530512228c0758a26828b07744f089fd14820dac5288449139605142be81f70c0217ec33c86650a3a15342a5832f09be0a220a2c1dd028a10d24e5c047004605fa0a2c15b028a05e2224c1dd000a00040fc857d086b10d426484c50a9510d60ee85fd0cf2199421a854d0a960cbc2238288886b077429081bd086a11240bc44cd93c227f4520861f099a))) (q (ReplayFast.packedGroup 6 0x40e1c9f50e850006000874680df013407040498b362342000c6fb0eba1d8435b874f000217342c485ad142a08fc52389e70bee175c2038a2b11d20382000c6b90ec617b43ab81c3042a000411e8a0f036a24940ec87550e3e1d0c2cb85c90a2213f405c80bf140e092c1fe835b07661614086814f0341000603780e101b627f43a486b70e9e187c311860d0d2609ec0008049065e249c20783c107e2193c1a780cd0fa607dc219857c842b252c47640018c12183c31580010042084e45280d2838701bc07089fd0e921adc3a786b90b0e15b42c6836b13a6008438f85c909ba23b40e18a3105e2103c1978055017202fc30887e70495070e010860f0c460af4349844880df077c5144009914e002410a806e836b033c06d406f801201bc3dd41138c6e055a074c9ed01bd01be4538009106601bc074871b0f3e1bcc4df81b5022628c411e8a0f148e249448c80db01c2076443687810e7e1ffc067811502e605c40e1821310ae12e443e80b9017e10ec13b42139082246449082830426103c426846307ee108a109c7ff0a7e0c9c19c85650d0a217c333842903af0aac23441c38de620842c5885f0aca0d1c0eb808a836b229c004883300de03a438d879f103e1f9437881b5038628ec2d6823f0bae28b42ea89e7137e188c515862d01b6276453380d28387229c00488330e361e7c03780e9036a14fc3798821103e1bc443681c3109a0b5c42b82130356076c4f5873f0f02140c1ec8423017202fc1a2833f0d9a144e02b84d38876116a109c71b144a20cc3f2881f0e361bc44df860d04f6188c316861f0c12215c26981d90f02140c0d4805b0052144c39f80c7045624940738101014a036c10986011412292a289c857035200a440f87e50de220cc05c89130d9a04fc21d8a2108b60ae402b44d38e3626fc4f5873f103e1bc430e86370e361f9405f80b90d9a04fc510815712510b5e378881f0f3e14fc0da81c3109a21b44df86f31042118c21183f71082229414282d70356076c4f5873f07b21e02231c327068a1ffc02889d487b30fec1fa808b00c226ba16bc81f0fca1bc430686090c3e19cc13d8a0d13861ffc1a2842307ba0fdc420834f06ee239406682ad0c0210a40fb857c838726fc06d891901c2011c51d89d0836b161c2b685890b1a162c528885f123206d20dcc3f710f225bc2f341b590da14d442089bf0a7e207c37885e107ee21344fe864c81d31c6c3cf886503c627ac527881f0fca1bc44df80e90b1216b450a823f036a287a074c71b137e1e7c43281e313d61cfc527881f0fca1bc44368655036a03a442b8781017e02e40e140e9836a078c0dc80e901d7011c0aa817e81d3078c52780e9122226f413f815314460daa074c9bf03c627ac52780e913fe134c0bc40e983c6054c1ec82d706a20dac075844b0a961c14074817c837306d44df8a4f0c1a09ec28981b906a20554231427b8ae616bc2d88a510cfd06e64df8a4f0c3e18240da8513141a06e20dac9bf03c6293c0da89f9145227f44d480e111920834306861f0422011c2be867f142210cc13d46558de2207c2c3858b10be16344df81e313d61cfc5278a2901b626a431180c9047218b410480d302ce0294140c0bf0d9901be453800900de085625388570936217c21b84ad10ca122443e8780828305fc0a0817c80df229c00488330f3e0a0438d806f0ca9075e37988210ade15a42c4858b043e21b442f818112de14dc0b481d680df01bc432881f0fca1bc4523886d0bde21344fe8a6d01b628c4178891901c20454206840f008e0be410a4a478b1228d2507c23d04c5195638d8a0f10ca195440f86f1109a17bc3dd886d137e076c2c485ad13ce08fc50fca2b0bad195640f86f1137e19543dd89bf01b6076c50f891914fe0382507c8650e36207c3f286f1141e21342f787bb10da27ac4df85890b5a08fc39f85d70baa28b45158527148e06f453080bf01720fbc53183530d9a1a4409f8600941f207c37889bf0caa2a043dd4a0d82a628345074a81937e287c06d82631232038411d8a7f808e274232ac9fd103e1bc42b685890b1a294432a87ba94bf01ac189428180120a043c04a5d8a3a152a4f6c9e502f90a0600482810f75144e508861e85e3032c06d42818a7e002438d88330f3e207c3f286f103c6293c2fc85f3080e27ac39f82f110ae02fc05c89bf03871b3409f843b0b320a040e183db09f6161422d834d10fd070e28781c285030e7c2c2834d06d609e44e5845b09ba0a02269c4d303730d4423140e98b620b5c028804b066e1a1434086010c3a07e4074823b0372087a268c4e709be112c33f860b06a60daa178c4450012229c38d879f1066078c4f5873f0a7e17cc2e685f9080e293c410881f0fca1bc417884d1073e0d4423180bf01721b340e185130031070e0358913126604440e189ed01f9118e2d882df05ae078c4de817902fe011c02584630a9a0cdc3408a290c39118e0de80770c121a94297858b08c605742be8a0d83f21802382c54b0a9e06f4314c931066d144e05f80b906d61b3422584410322152c28b84da89a3078c26889ff137a05e40bf804b09a7134c273864f0d06187c19b862889a7152c50681bd0c3d13460f1815502a626fc1ecc28109ce137c22585fd06da1a241ec42818a96153c4cd82811372083a1edc8210032003c00b86cc85e3) (q (ReplayFast.packedGroup 6 0xf442dc84dd0b4e1b7440586230fa218cc26384e3108a234421d84490adf15ec1a989868427169c2d784e50f66084c2df822f14121c92109c5af09ca1ecc36187a30f5213a427084dd0b4e0f441e183bb0e4a02e405f89bd0d8e1f9c3de41858002169c0da85bd0b7608b411783c307760f343d487a30d861d9c39287b1030a1edc10982c58d8a1eac2b784f712ee0c9c1a287a700a20b1413c827f0f6610e422d4977884625dc0f583d88adf15bc2118421064e0d1419f839b0f4e26dc2cb805112220b0c1ad80c9054e0e3a2b7c3f507f626dc1bfc06b135d06162d385bb078606120dac37f036a1e1437f87910f1a1e1c0008a3b14a61e5c533853f0ade16fc4b685a30b4a0c04508456f8f220f44391856f0ec9299e3c28a6193f21e6a529c78d0f0e139427184eb0f36294c4b287a10bde08dc3ca4a5393961e343c386bf07860eec3ca85ef0f42293e51e8a4b912e090c1304a3d83b6090412f4a3b86fe06d43c28791000208c42dc872313e61e5c27184eb141f1e343c386bf06d228a41a883530cfe182c09f8a6e93e71e14118872312a7283c537437f836a1e44000837f0f36254c09e85c10f420f0c2f7879492a706d4000879106fe1e6c3c282310e461d942b787970b6e1bfc1bf879b0f0a16ec1e183bb079a1e542f781b7836e1e822b7c503017e15bc53741b78e0a16243c687870d7e26fc51489190f1606dc33f864f0c1629bc178861f0482175428b852912a506de3c686bf085629bc4f984cf0ba617540db8a31030e1906320861e93e7145c29289538f321e2625b864d8b3a10fc0b3847e86ff1e140f1826506fe16de2b985b706d10dfe3c2876504621c8c2d9853f0bf217cc2dd84cb07761bfc3c281e30a96145c2a78327080e1e343c386bf0f1e1b043268797017202fc4df878906fe1e6428c864f0d06246419b437f887616640b3848702a211fc0c584b507b20acc20f837f12a5193638281e301d626fc48c864d01b506d600081b513e61c32514c28502aa248250fc43b149927ce380822d0b4e16fc1e1871113a21c5c2f789d90e3927462d78700836b00040da89d1105e200c3e486d50b4e1eb41168a1d147e272c2de85bf0c1a0c144f9867f076e0e8441485ef106a162411f895693e71eb411685a70b7a13742df84c30ee6246c41a85ef10520f2c398826504c2076411c81a3017202fc2cc80db0d6a03244f94a1189da0b86170869c941f10ec3e949d18b4e264c3db87a90f461b0c4e885bd0b7e0f441e1830507761c943d885ef0f7a26f426e84e30ece1ecc05c80bf0ade1b1a4e8c6c30f461ea43db85a7045e1c944e885b914121ecc27184eb141e1ec42f787bd06d20d444de4a0f8f461ea411b4a0d86a20d9a11bc9fd137e24743278683046d282605c80bf0fa610ec36349d18d861e8c3d487b70b4e16ec1e183bb079a1ec42f782138f7a084c4dec9bf0c9e1a3c52385890b0e091448c80db01c2175c02383ef069e22940668a5284271b0c3d187a9137e291c2c48213048a149e29385d48427187c304891901b60384324862b008e26f45108289000a084a4dec42b141a113a4c9c5a7045a28742de85bf07a20f0c18283bb132628fc4de89cb0fa227442f789ed93aa276611f826093ab1bd43f4889693a31ba43ee88968fa31b743e888969397078413249bd863a202c40b891b0bde208a4c9c4dd0b4e130c271891b1252264c4de88670f061d0405c80bf0ade1a624dec5ef0e7602e405f87e70035264e39a87771092234405f856f8876116c22b855b0972244c02b4217937e27842b7856d0b1a162c10b836b047a187451e87eb0d02014419d82c29253214c42285ef10b1246e2c4823f0ba906d600085af036a1eb2453c51b0ba919ee33d83d6836b169c2d981b511fe16f42df84dd07a214fc45387b291a31cd405c80bf0dbd229e2f98725017202fc36387e7887611241a686558b3216120c2c5a70b760eec3f38a41099619540c2451d880e17e2265c3cd09d216ea219c26d04d20d9a0c2c0e10096011c48c88a7030a0b8432785fd0d4a19b43418665066e0a242a4854f06d622940ee81710ada15dc15584690a5d0616070804b01b624644f084cb03ee10cc0c284cf0a3a234430e8681066e153c0b981710291234608c8115043d132e070804b008e036c48c89e10c9a077451082f1023204542fd86650d020a2419b836b0a9215ec26548c993960a22453c589142a278448c80e1148e012c31489928cab169c27285bb07860eec1e686550fcf0c5c18e85488cab1c144f08a410ca91c162168a70836b08bc29f85a70b6617e42f98725080e1c1422280b9017e1b1c09f843b0b3206d43e9c4dd0b72246c22d41b581c2012c02380db019224643d384070d861e8c3d485bb07760f3432681dd14420bc40da860b0f5e19ac1fb839505120e241a6836a8e0b08bc2d387b309ca16ec1dd83cd0f661c9436187a30f5202e405f86c7027e195648c80db01c2011c025864d03ba05cc22789ff08a615ac2bb889705e2294a326c54f0a960cdc34286830d02180432780cb0a3a187231bc437096a115a2d7c22d13f1161e4f08a41112d118e3b786bb0ed2225a224c87f08b5070e40787d50dc2225a000c8a700121d14000876103861d843ae849f0eb217242868742868f0d6c2c242d78b321792000c0010b8e1d82000c7530ec2) (ReplayFast.packedGroup 6 0x16fa544c3e707be225a538ca7108992a1e28f85d2950b090412188969507138454147cf83be1f3c44b8a838b4616f2540c5230a36225a027c04f066629fe24a82a9058529d6245858f0a3e24d24d0c48b134124de2c8851f126d29c62b885ba94cf16740b3820894cb0cbc2074a618a8a14f42d485d4948f16a45234a5d869e0dda529c24103be098a527c35506e1291e2d58896947710f42c249b18b56174a29ec335136107262b3855d039214f250fc17301c1283e15484649413075429d41d383a2074c2f149f38cda0aaa4f6c33d0625264e0e5899293a31f1c4c286cc9327052c0cc4109820a042408b898780ba186430f49798556258633386788c4f119c232815f0c4d252606d89610819189e31382aa92370d14169491786e2239601682a08c07033c066860291330a1c3248610911707b41a189788cb3139432c827f0ae2113243cc59107ca174a3ebc4e5128d1f4621d887c8daf0eec2df462f8e7202fc31746d181aa0d7445946c18a9e152c19a832d11311a761e189488cb313944c645b7878622320dac22d0b79060e0c18489094e126c25681b50f2e1e643cd83f9886e21f43b243d986be16120f7c3d112c906d60c184ad0936129c24481b5105620bc416843710fa1dca0dac0010306129c258849b095a06d42d383d90cb216fc25384b1093612b43be81b507860eec1e683f909ba169c258848903de16dc3d387bd0f620d1453a8589111615722dbc5a71396287451f84630da21e0a0f7c4dd093612c425384890b6e1ddc3bd8595086e14d423f855d0abe0d240e281ee8d1b202c3e846598002060c25683d913261d9a31ac3c30b7d0fe625384b1093612b40da887487b3129c258849b095a06d42d384890ade16fc2de83c307760f3426e81b707b20fe431a880f0faa16dc50886d110b118d643e863b086e10ec016862f8e7202e435545b789121fdc42887d7068a14d42ae43f993260f663d987b5037310dc43e41b790a61fec31b885a836b08b43d987a70f6a1edc3b385030c6d060e0c18791000206d42b981b70b6a0da20dbc183000206d42d087a1036e1e443c285c107a20f0c3ca89f90f360f643b241b583061d940c180010f2206dc2df83c30f2a0f4439183cd077616f43c2878d0f0e1afc0da81b906fe1e841ec8a6086ff272c52741b989c2138c3cd83f90f2d06de0c18791000216dc0c181b90f3600043c2876504621c8c3c881b506fe1e541fc8797036e138c27585b9141d06de0c18001036a1bfc3c887230eca0fe43cb87850b760eec1e683d9036d0fe61fc8a6e87b3060c39181b507b229ba1fcc00d0f22140c21d887d08b6112425c8057069e0b9c19f806b0f26108c1fc89ae87b31e3c360859907b221e44b785e487b3166400a878f0d820fdc1fd83d901b209640b2820886ff1e141188723078610442dd82fb13e61e5c2718a0e8373060c00087850eca08c43918791037216dc0c186ff0f221e140f1854f064e152c3c687870d7e06d400084cb0b760f0c1dd8795084610941ee837f0c9e1964341862f0b12175c120851f137e2992317c3dd0f2a1bfc3c8878f0d821e841fb83d90f260e6c0d5858d11ca0ae40678337049a28ca1bfc78f0982146c3d083fb07ea0dfc4d341b989ca27cc3cb41838002060c0dc44ed823610321ebc62f0d2d06e63868701045a169c2df83cd077615bc37c85bd13a21c5c0dc8a3f0e121c0c50e86af1396225a0dcc4dd0e0208b438685a709c61c4c37e8a1f08ae116c05f8449097215ec02b806b122d060e0c181b500021eb42d787ad045a20bc51f89cb143a169c2de85bf0dae06e216fc0bf01721ad20dcc82b0f5a28fc36a88031396287403b869d09ba0c1427682df0986131448d86d5100620bc4e58a3f143a188c346863510520f5c0dc89eb01c205c402884670fe218dc416463590061b5413280e102e201443f886350c6e1634233882c8daf1b5440180770c861824182822d0f92169c2718897076e0e8c1d2882903721b5c3a5c1f70e951b5e0c48987043906e636b88050b1216342c58835104e06e441649bd83f20d4c2be47e7837a06cc0bc456f8b4e08bc4424217836619da109c42b0899044e2fd8112830b077452e41838002169c0da81850426085c2df822d045e1c9450487b309c613ac0c182c586a20da211bc5330bc1060e36187a9086619e40c189bf08661ea43b386c3112e1edc3d48433148e1ef411b82c50f61060e219836906da28a42bd857706a6112c0c186008a2702e405f8662842f00041e683bb07860f440c282130b4e06d410b856f0f521e8c36187b70e4a1ec43de8589137a137426184e30ba61ecc1ee8423017202fc1a2833f0a261b1a368c4c3123515be2d387e7042616e44e58a1d147e15bc36847e7863a246c41146d1947e28744e583cd077627b210bc00107860f440c28213036a085c3db87250f620b143b3442d8cf210b430042178b72084c4e58a1d147e1b441e683bb07860f442dc85a70ede1da410b84628da316e44e58a1d147e1f9c1e683bb07a2084c2b786d092ef1acc39388968da3161c40b872d09ba1b420dcc53503711b463688315017202fc33189190fda0d14211897707ea0f640f58a688adf0f341dd83c307a216e42d382db05ba085e26284c709c6278410b86090c4618cc2b7857d03ee261e0fc8a250c011f9e1e683bb0786)))) (q (q (ReplayFast.packedGroup 6 0x183434b80c30e5e2a2c44b84c316360fbc2e94b1b8912131426184e3102212e425987ef141e205258bc1d904c92c2e2488819063e0c8c19285ef0ac6179c0ec823904bd15663d58323064a15644128b0b0b3217a4587c23904c12c2e17582ed06460b8c1928aed845a19d44d34ab1878609fc4b64559880e1eac2d9849110320c7c19285cd0bea158c2ac881109721d4458d87ee8ab307643a882650ab226fc385455985da0bac17182310e5e07642d087c30d9e098c12080c3161e201427584e313822a52248c819163a1dc43d5881110322c5c2ac849109ba0bac53d8acb1562205458f8aed10492ac624484b70fde2ac44128b0b02792ac62ca8ab0960b16245828824962f124426e881905d61dc453d8acb162e209458fc7ab0a2a0bac176831f06460b8c2de8b0f045a08c440689a70e5e17bc114810b08452c5e40c82eb0ea2207458f877114f62b2c3d58811094e13743e18321062a0bb418f82e30b4216f4118872f0e0a2c5c21488f1158611340aa8279161e030c4068805091e1fbc4558395059a2024020870b01ba26fc2d84b1789ba2064175877114f62b2c2d087ab0b7a0bb4171822d134e0c9440a864d162d2c7e40c8b1d8a061dc258dc9190e15145617582ed06460b8c19285a70b4214544d34b158b3e221a582c5991561124617582ed137612443b845158cea2092248c51510322c54582818f1632140c26e88110ea212444028429064201fc18f848f089a1fbc13c82cd004a00e258ac8211032140c582851509ba156458a4b19817a031433e4b1586460c9433a88250f562bb63a885a10912204422f87c3062a0c7c191881d097a2b0c4788705161e0554406841d072a202438589bf15d9145617682e31032205458a8515160a063c41084dd162e122425b87ab064a0c8c33a882509ba04f43f7881116172c2c5728804962f0c941918675104a0bac17682e3151204f40fe87ab044e08c40588b110e5d2c5617685030966264c5444b13822203c4588c0bf0cf92c3e4c685bd161b2014585c2eb05da0b8c11880c30e5d2c1e2c1838e960b20843d5878f0b4e13740da4afb8786170257acafb0f4923063ae899510c51e96009818f15ea23043d28b07160a08e44c24b098ec61d6c447875c960f262428481a4960b2bd40c7876b15fa06840ec82630f6a1ef456087b69183230400c8985031e11040fe8150960706840a881c503e52bee0c78afa9603005406c8a6695ff1d4c41584a710612bf657e88c115fe2bcc4344afd91822bf457f8af31596219257fc18f15ea069a57ec18f0ed6063c57a81a103b223040c78af515ee069c26e8af310ae21b424f854b0a3e217c57dc43f02ce054257cc4e512f92bde57881a6922b143c48a4af189f62bc257ac01300c22362579c51109fa0062578c50f0031122e2458af110a2125c4294af18922128c42d448b8eb21d74245875a95df0904576c5b101b52bae435884b0bde218a460c0f3118102b606680ac95d325e42324ae783160682572c27f15412b8e2eb81bf0ba52b8602580de95bf01dc3524add89e6115a56dc0f3044d2b66311862d01a50f1e27583c70b812b5e0e982089597142427b83da955f064c27b853109b5298607983b294470c5c5304659894219624bcc26b12f109b61368a22890300f401f848095130c84192848083eb0f0c4b241f183e201f40fa4901943624023e7c1e70f9d28865208a208a8f0c5c2a34a2b863628aa360ca550d81083e18e820e8aeb128c2ba433186360cc22c8c59115952a0618e8a808a7b0c5c29e460386362a222d8c0330c050fae18d83ea81cf16c407349c1863627024bcc31b12f117ee13485fa944700cc51149d5904627524bbc72d12ed253e117894e926f122c49b49918b4a1b5a3edc2310fb524fe27d8990891f123c49f48ab955e22aa54cc597153124ae21b892a93ef10dc4fb49678a02259a3f5c0370fd526ee53d89ba959b167c5664a9d896e2a7245cc4ff11710b7e06182de94f713f453d4a738cbe29ca4d6c7711359269e3c789a6928b20744a242b7807e0ada15ac03f05692ab6412800f15592b560a5816a95a7125c0f1817895a3064c1144aad904a006400b86988a8f151c5564acf8afe115a4bcc3e507c225e2159c03f0565271624789c4959b0d7406a838e9277123c214893a95970f9445f857306ed2ae639b80bf15712b2612985e2958f0d842c24ac5845e1c9226ac4d50b092aae05a8aaa9587163c12085290ba92b062d089c8957f02fc3634abd89ca04f255dc3d106d12ae635180b90e6d0a9618682a4956f0dc405e8270874f0e9c0764ab587d2175a559c58f13412ac619283230bc12abe171831f0642009c1644aad8a7a15142674aab824e0362554c3f50bc9009e01382a4934b0f44497472f8e5e2692553c3c312862a942b987d30c6907460e681d102a124b62cb834686230c444964aa5928216ea551c5a309c616f2550c36b0aee113254fc579089d10b6215842c95170efc54545fb8bf6199414348b58bd6165445a48b9896622e20dcc4b303712a76298843d13392a6e54d879c87f31e741fc879b153712b43a243f989121e743a2849b094e1e641fc879692ab12cc4aa4a9987ee17bc2f0412f8a6a16542f0812f0bc52a5e049840e952b0f0c2064a9389c6054c43b4a9189ca152a547c3bb112d2a361db8a8b8b4a) (q (ReplayFast.packedGroup 6 0x12341f088af04fe0a0c2e785d51392149459545cf8b52173c574415582aa2c9a029ca6300a516462c8883b07ca22fc4d4888d0bb216a42d583c10ced2cae47888af05060b8617084ee95ef175c2ec85a90b56147c57b48b7896a10dc45b42ad80560a82044c08905592ca62d084cb15012bb617b836688170dcc2c88aed117e0c6415685a90b56102c33683c10c9d2c9e1428450964b1de413f876c9647119c2b88a0296430d341bb41ef846207ba58fc11906f12c7654b817c96370ec41b04b19852612e41644b17812a103a58ac32708212c4e1f08a588d431a8429642c185520b02588c5d5158614944e04b0d8ae2173c2334b0b8a062b5628a81a88397072c56a4b078b92171c27f85f6960b2bcc4a64afd85521caa1bec033006e0df257bc2630406103c0f089da95eb18ac4ee4af38412052c112494d841208940e5816a8c8308c44a6421d8afa086410e842b047619040c44af1881a080c1da864e95df10ac261844e95db0f9452e49c78632271a571c00b0d59164613585910f992586019803706f61b62205c3e5117e16444ba840b0b5216ac15682f712c12abe11889649513054c3004a7d8c1227740ed826294e7171c2e485070bed29a6046808a93d32b8c33b85d293c70d5c530424f8b3a05a41278208918f10fc4634999817a0314125499793d221aa469c00f0032234a4c4c4fb08b525be1fe85e891b31dfc28484f71289234e00b86ca8abf003c00b80190d4502862ae80a10abd231e0b384829157100c2f448958986085a439c5ed0bc1209627e8944904320842c5858d1075208641f859310b920762f585c69033094c104481586ba161214ec16913c50a6614e829910230bcc406c017003209c2404c0170032003c355450b8a16170a402c29311720c8441e47ef887616123e5c2990a1e11723e1c5ed0bde21923d5c0190cdd1e9625884ad0ff50e2e2f58a7c807f00ec01f838a8f1f14dc04547718232037a3a8caab044d11fe29a847e8e17037c064889486430d54190407f80fe2bd2369c07f0f491b3e03f8af28cfb01fc578467380fe2bda326c07f15f9182e03f8a68801f01fc007401780fe005a302c07f0f95006603f8018838f01fc0e345cb80fe25ba2acc07f118d145603f8988892301fc46c408b80fe022a21ec07f10e50fbe21b850311a50c960168370864710f45574321872621ba18fc02b0622015a18ac09b00710bb653987810a062192175c5f70b950b8e3b989df1055080e20682f9081d05be53985c881670cd420840898c1619ca03fc07f0ea1021e154837680ff01fc043820305d60bb417187ab011205bc3d581e3010e0c8c192825f0472089c3c7823f13322092044c231045a1cbc4d38771062a08a203fc20302de0c84191807f015e02f40598089100a1374272892f10220db44048279132d01fe03f82030b72022617582ed05c602f405c880507de1cba03fc7ab02de0c7c3b884dd002a14fc044807f05da07cc248819b034512460b781e304be08e40438226863f080c0b7808705d60bb417185bd0b4e269c11382390f56078c12f422189d20f4c2e0408785d6021c11080b101f90886110831e87df080c1e88aa4863f08940b7820305d60bb417187ab06fe1cbc3e3831e86ff08c44fc431f85d6021c07d8771062b1b4c043807f1639088611c831f0f55080e3d58821063e1dc40b7881d095a078c101823905da0bac1718221104a08fc4d3870b044e0dfc40282250da60c84043807f06460c544048acd163a03ea18ac81d02de12b43e183150b92277c26e881114521c144df8aee86ff089c110882502de14542e48aab09ba152c28f881514ce2c6218fc9a902dd088619183251331080e0b781e306460c941318239133205bc0fdc53f033b17dc2e3416f8ab20c9418f849110320dfc2ae856102de20840ec82eb05da0c8c17183250f5617d4576826482df1dc42488819063e0c941bf85610f560764132837f0f561c2c2ac8821103a2c3417182eb05da0c9418f8491103215743d582310e5e08b44d3856106420c8c0b78809159a06740fd820303fe2614588420386460c84566859f0da6021c03f838f0412160c11080bf0cf907ee044816b03fa26120cec59f06420c8c1928a8908fa080c583416f86c61eac17682eb05c608b44d382310e5e0fbc3a885ef104a16840ec86d3064a0d3c40687ef160a2044455841902de2054544864d03fa0674589416f86420c7c24d80eb085215f40b7817d008221fc166416f82ba07ec05489b901ba16e40b788f083f71f0c367860503f52c1631d87d1052e02e4138480d80a212c40be81591512205415482c104f209fc31d8810833b0674112467d8dc608a22adc5f10b890dfe1bf88210ab312442e4451586420c8c1c88b1486ff206440e8559101a1eac24886d305d6021c03f82ed063e0c8c171837f045a08c43b889a70e5e02e405f86e30346069c2ad810f084508860fe822102a2069c033867c86ff206440683ef06fe1d421f7c589160a17bc412437f8a2a203440c82eb05da0b8c2de85bf161620941f7880507a20eec39787711032203428a85bf162e2c2c412830509221f0c3678315163e2c6c1bf4b1f86420bac176832305c620241308acd047e269c369808700fe068c58ec0bf0dc50fbe51e85150b7a16fc18287c30d9e0c5417582ed05c609940f082610486) (ReplayFast.packedGroup 6 0x5cc13140438b9a0d8c021464780662b622c8c10f0351149e281887d0ac2068c0c6895e860701fc43e80bf017209da06ac35d01aa0e220bbc5d707c20c6c21985268087010c1818647047e05dc3b0874503de0b720bbc177078a27842c8417793c2194c0bb88838efe08fc3ce883b8e7a01fc4da468789c616ea29ec4eb0b7505de1e185a10482090c11c81f5131a097450d85b7137210cc589841105f614f4343804b15c205dc0bf80c902b2126c34ac2090b3a167c41d46878482090c4ee860d0c561a1c0698911067114f6270853c8ca727841208243047e1f9440f86f310d21e0439f85910f3e0f041da86950ca6272c4fc89dd112e183431586871212103c1f28883094e10ac228836501b615f405480d2910721943c086f310ae0bb444149098782246419c4653846a194c311808d09211a561ce89cb148d191e11f871b0dfe07bc194c6470df10c0e02185f50d2a278445c8303078a2abc19448b98ec21d243a785a10786175c1f08526860722e4130826303b207840ed89d713c22cb448485d50a2e0c0c116891d0f350c0e4f08b2d1212175c1f486230ca61f94194823507820c0a4ebc20b04c6076c0f081d904c2278459689090baa175c28b83e90c46194c11a89d7123a1f724ebc3c30bae175413181db03c227844c684c31382261e17d8410923b0f0c4c684dd162a158a484c5a10fca0ca41e0839c917327844d487610e921d3c2d0898d0bae13a41f081fa8d2b1c6c32bcb230d3a194637c86ff0c8f1bf42e7c07f1499149e5988b32870f28bc4a04043808629cc3bb401b8172006a175cb2d0a4d006e05f801a85bb1c7c3a1817580fe02e405f8694811f13644c9404385ba08fc11c8647078a010c3ce877f05d61cf2021c2dd047e191c2e385f70a7e0f1404789e10482090c2d98a2702ea0e1c021854581220382021c5b3011e0b7411f82430482278432383c50b8e17dc29f8a2702ea0e1c1e08265046a173c32886570cd218ac52080db01c227340268a9700860f9406980a906a615f41b5842b05110e1e31181e90ca608d413241758b8e17dc29f808f02ea0784025817f094e05ba0bac08f0c8e0f142d982dd047e27841218241144e188c329823504ca18341c389dd0c5619a41da83c103c6036c0708587123215140ba8047081e00141f2842b1242034c1b287e7815215f2323c08f13c20b742c8c2431372289c206841107ca036c07080d301262bd22a2c60d0d0e07a402883388663078c3af42dd85ba023c2d989e106620ca45898b2d078a0f0439381fb0e750ca65898b2d08661044194832d03f50cc629f808f13c20b742d98329078a29cc390432996262cb421983311662104459788a31336038415e832885bb0b740ce4331881a0f942088b3108662cbc5898263165a09843f385d50a8a191c0d98a7d0c3e18ac31288b900a20cc42c8823491732cb4219890906511f9e219857315da0e722e7c5b3073a29cc3b44527873a296c0f442dd85ba29cc3a1439d8b5a16a42d582350cae19fa194c3390d061a04327861d0b52149a16ec08f144e278407f85b304c2098c0ed81e106520f041ce85cf07d2188c3068653070e08d458389e10a7e16cc16e852b94e61dfa16ec5d5144e0fa403b86a50c3a1a6c18182dd0a550c0e2ea8a2707d2182431583e5138213244de83028b9f289c29f85b3081e0ce434186810c4a187450b8234873b246404743878b5229cc3b489cc8653098c0f081db04c2289c4f0853f01fe16cc598840d0822188c30e86530d0208d4194890906710ca62d68263064e0ae40288329073a0e1c19485ad13c207840ed80770d4a187434d853f0b6617542e782dd0fc214ae3ea852b09de23c22e7c5ad0baa01444f081e103b6182431583e50662164626489bd14710e1e1f2826303c2076c0ec89e109fe0e1c3e68775162206e42c8438787ba175428b856109660ad44eb83868817090c206841113720f9419a89dd0c560c0e06980da83f7098c0f38a00811f1bec38881fb0e2e102c11c823f0486090437f8225044e038c0588af70d5e1c241b68369069a0d3c387859f0b0a053c52686cb0df2007408184110606023c4c3440b8e221c640fd87170e061c242d987e7078a1be45268b070e26270c38385cf0e2a102c25b870f0b360ac446347e793fa1c5c38187090b662cbc1b683690ae615dc2ea88b90e26129c48e85cf0506113c3f38677898619da45cc3690ae6175c1b682790d5e1c0c45c87151622266c2084af7878a172437c84f50a0a2cda2e7c5cf15ed2d264d486fa968f06ec2334b458a2226da5a1c36d08220384049899b057a0ce402a86150d0d2d0618284c307761a3259fc1ef0e69220e24881ed11050016510800501a60f94452820305110d0e1a185608c8b19a414341e98c8a07a259ec3c1065a1042500ca5304c622fc1f48a0096772cc413683689673193459bc0f311a51b2621c8456899f291c44b8a810856133a326c5110b910bae37788d70b6619343e3897f044e1b24079800f0a220bac28a8912966b184402a4b338c8e175249ac48d12692cc61f4840c8c8f098c20881b30c8d2cbe131809508212cb618e831b0bb12cae3f285a114312236112888d04512c9e118826096470f2c5574ae98f0208b43b24a238a3e2c8a45fca81148e1752446c12901f5191e04a80771446191c0f445cf8852))) (q (q (ReplayFast.packedGroup 6 0x125c2e481e30ca1122e4ba8239044a072c18482271556090412181e30a7e122c34d88130d2a21444fd899b869e26fc528863912760dda34dc69b12dd25d648c830892df14fc08985890ebe14fc089858910d2078c4b7879d047e08b412f496f8a7e044c2c4886906fe20ea184c3090b121c6245fc3bd079e22fa184c53f061100c618b8030917f2cb445f41418b420502205ca2715e100c6018840a88f7166423d442d8b1e288a137c26f0859257e2f885c6929b002c58549418ad22c320fac59303e924ee01b89c6923b164c49d43ef89660fba48ac43b122903562cf80d48a1717b428549098b2e25ba40cc59910310e362ca838c918f167446342ed888a0bb2474c50715950ab618782ac91931c6425686fa86132d2411f86ff0612044c11c82270df2172429c8b390df9221601880350d6e078c441c4ad02f90eae2a5854d05f60cda184c23f0dfe1c6408980ff04720d8c37d82270dfa25fc4658309011a172428888d301f203dc063800b01150d4601d80d701150c2611c822701c6078c1218241000a101c25687090e061abc184834f125e29441de85c915021942184c6230d2618f452485d306a22a041e7899b02060c242a7435186a20ef41d5469b83c6147c21a467783ce099231ec5730c790e1e2eb8a31070d194626e854a8c7b29445234375869e229406d80e114a203341ba8021115a119231cca31145a161a268c1e704c505062d485ab02810e1e2ea85d70a4628aa0a0c573070d044e08981410ec221940f184d104c621a425681e310be207c3f286f1000a101c11c8241048616744fc80e900a21ffc11a8857086e12d431c84dd0c6d18e602887ff095a207c378854f0a96102c28b82f905ee26744ba8840846b090c12081e3095a08e4074804b0c3e1894512823f13f608d4282c9dd048608e406d80c9041205640bc81530c0209b44dc8a51077a2a12268c71b0283044c2d081410eba1f740f7873b1212259451e813d079a0eec26886770ba9134611f8504899722e43be42178a7a16ec1dd82170856287c2274141828207bc16e874502c708fc0abc22d04c1050631e85a10226001420384d10ca2286c4d484ad088a078c12082430d36278451284cb02fa05fc0a081570c72058a265c5a10996078c0258051081629f42a7854d0cd216e4464843306ce0d4459446d393ca037a34dc2430482168426589651506272c1dd858689a316843288a1b13521684265837f047e221425681e309a119460f1826306fe220a31ec6fb0b42078c135863d04be18fe11686508c7b16841358629847e1942278c23111d113464fd824103c613944be86d30e0a153c1dd867f0c7e058c0be8031012618a2089c005080e1344222863d02261d8437887e5103e219424b81e30a3e15342a582fb075216a42d585fd0d3613c21d4c51f092e078c2a5854d05f62724561824308160382089c4450b42044c40b87dd03de1cec48485bd0752130c3be85d5122322e411f879a921308b4282c91d0ef90ea62d085bd12ca0c141dd8a108227168408981ef139208fc48841138a3e16842228005080e125c0f183a914362724120824303f6132c2a6854b081614142708141121216e451289b9022524264e58a8f12c923a641d879c8c7b1c6c38b85a1139e09ac32845cf8b9e1be2268c8e90c7a117c2458005080e1d8437887e5103e215c43281e30a3e28a44d089fb0a9a152c0ae82fb121216ac33c84d10c020bc4282490985f6272450182430a0a112c268835107420d9a31ec5a10c7a1d7437488170fba214c3be81ef0e762b0c484822d123b22e43cd453d879a14f23a8c751129924262d085bd12ca272c55184eb0776292a31ec45f09162424118822d0c7a221644287968c7b168422f85cd09ca247431e8b08923b13944484909957a27e43ac48e98e361c5c22f848b0a3e1bec0f18a910e2518f612e89c882c318f40b047ab802e003c3d543038e661dd418187d101722b8a1cec739073a1dea00fc73f0172007a45cc07f0035221639b877900fe2ae2369c26904de113232bc2230ca70634317c43d022118a60f189fb150917de56d83da8a0b125c0f18ad302fe057c205c04b00a218a21d4c031006a05f21cec6d30c5d0bae19583ea850326f443b426b846222120fdc26b04de11920fac34f010d05de1d4835301d9001600287570b9a00143bb81fb000a07d42d08b3f03de17540bb8795045a259451f8a3d13962d042de41f5800a1ddc2e68005047e1e540fa81ef03f729cc42641f58e6a05de03f88d0808719a4464400583ea0014140804313c209845968a411626098c07088e902ee0f141e0839d03f6175c1f482ea82ef25040bb40438086001432982818b9a07d432b401f85021cfa002c1f5008608fc00f86ff0d7e00143a2401f8b9a07d411c865711721d8411389e10472010c2e6874f01c2007c20583c50b8e172438f85f70a0a14e40798a068817102c5a148b98b9a010c0fa865713c200165138a250486090411f891901b626fc07089dd0c3e05cc334862b0c4a09940028153046a0f1459d46578e3629cc37e402b8056015a0fac5b30cae27840fa88b913c20f0c2d085d712fa17541318b2f0866104426181db05f62702329c65301c107d632b81f5046208fc484891185ba1d12484c24304820f0c2d085b7137e036c4dc8a1b0c8d20ee41d877e8ca7) (ReplayFast.packedGroup 6 0x4340d286e30692028c2b0841f058e01621a8c62911ce09bc33c8a8908a10c0e030849080cf002c0338ad485db14ac2c485a10baa255c56185250a5616242d08a1b000a101c4df8a310c4618e434983cd125e292201fc55b007e0bb4118876085db0b7423441cd95d21f4400f822d14de1c8a01fc52b0b12156c08980050086173401f822b0462036c48c86f30f3e0bb43c080c90ffe06e41a284b90a4e2b3c47b403f807e18fc29585890ab6044c3c087210b420d4425c83030a0213cc4d680f315b608a411c81cd0bae06641ee843b14c211641ad8279114a1dd2181c52b0b12156c0898351007e1c8431f830304722b6c25c848b08ba0a3c4d64351807e24643b64303807e156c3c085a10a5616242eb85d50ede1da435d87210c7e044c49580b9017e0e744df8a31145a1a2c56185250876225c3e983cd154900fe31f852b0b12156c08980050b9a140c0dc8811068a12e42938acf0c76115c0f681eb04f2160c4528303072a0d4401f88f792ea2c12408c81112321caa408c63f00fe02e405f89190cdd18fe2ad8ae90a5616242ad8113037226fc31f872314de1f4425c865792321e2a31fc52b0b1227840028407047e16b411685d710be28c45618a2a8ab714ac2c4800512be010c2ad45cf8472098a2adc9df0ef911a63b0822d0e8900ae187802a8537010c0ab88f70e2e0a6c17284ff0ab50b9638d82310c7d0a6e2e7826110221be4021871702ae23dc11c823f0dfe1bf4358807f08d21364035829b0cae0b92489c28f1225055e0ab870c92771d742f888a90e8518a61dd8a0c82af055c2e7c8f7008624ea0abc71b0c52173c0ab86fe92f7004400586ca8c531c34021862911ee24ee4af871691ef14ac2c480050e19195e07886568b9f1bf440885ce8c5318a438948d39436193c51b89e88c53234c38d82310c51234e38686af0e061c2438d85a10b7a264427584e3150a272c37d481183de1c6a295c8d30a562042469c81112760cc4131899d1062010c431881111ee1734469873d12be00142c7899710ba12dc15888c71369234e41888d3109600141e2856d06d1234e4088831008624ea408c81111a6212c4348b2312f526764ce877e91a72044469897b81861cf2469c97b10221dfc469899d91ee0e5c11c823f0f3a261437785d10b022662408c869102220c40f7873d11ee010c43184b90efe1f444da48119062204442a493d855624f2408c8690ebe07bc41d879d045a168440d86ed0fc2272c51e8a3f0c1a16fc1dd83cd154619fa192c32506e20a34408499b8b0610fc2e8468d89d61a32295c5cd0a5525ee4f3879c92eb094428a496f9352218a49dc95f10c5244e280845c912b04f44b2830507422252278c22d09e1112621d844891a7234c43448f78ffa1d7c48c871891a70984118883a86771874340833a88ab140422a48bf818a02f436f469b89861a5621784648bef2b6c2fb88e9122517461928ab68a0b13ac54244d9867e142452f44cf80fe0b7a245c43915b911a64bf8adb11a502ee05d80c10d950e1e36785c8849f031405e86ca806f1c9c1f58732806b00dc01a8468846b13ac226419d822a029c3234043870e08d40ce80430e8a08fc1274387846a010c184c9e70e89093e02186b70e920c242c484d1165a0014203896f0b6605041c34235846a010c16e4235846a25bc0ce85890612001402180db14a6278452080c9049e134426787430eaa172427e848a899f033c45f892e87530e544bd424f92de08e4113822504860c240ce858901b603244f08a53046a0014021824f14ce16741d4874312fe122e2e489df09ba14443ac8a07093e2a8413f83f306b601243a643a98d721d3c0c08a4106c61d5405b834f125e28ec2c28a51077a066421b85c90a221d6426e8a07099e03dc5344235808608d416e437589b2053c2214235846a0c2406d80c91482278452980430e9e1d6c2cf851f160a08e426889c90bb228c431e42358612036c0218755019e06742c4830914822784529896f008614fc2e6874f0eaa1d6c497851f09260ef42e4837509ba280c58481e70c7906763af80439352010c2c4858f10ba17344cb896f061214fc11c823f0f3a122c0ce417d86f6037c028804b1275010e4d48005080e0c240f182390486090411f83a908be16740be879d0d7e1e3425680e900a2012c49d861d0d020eac2e88a5d008505f61d4859d04720014184896f02fa0dcc2458043895a078c1848a55110a0904121896f0b6627e448c80db137e290411a80430156191a245c22709161cf456d85c90a722514326877e8917167407f89190ffa0ac41ca86d111ee03ec06b812b12f505f611c82270752167422f824104860014203830903c60d8c5558a670412056401e80b70b0a10dc24584ad12c205f45318a55016201440258a410496187405f86810756146c4cd88390a0a1cca245c3a90b3a0d8c11c8227016e161421b8aab04120564245883e816f02dc58d448b90361f84120885509460c240f18a2501b626fc0bc81530b610ea611f848b0f3a1afc1d487988ca3003c00c824a891708e4245859f160a032406d8308891708e411281cb044e0c240f18aab12ea122c2228651095a258452a83a90d2a0d3c021c9bf06d6294402189dc875312b40f1830914aa09041218005080e147c0fd854b0a9a0ea417d89bf148d19464b7885d0a3e)) (q (ReplayFast.packedGroup 6 0x1df43ba85ef118500fe38f87430d72124201bc03704c200fc056823f0f3e14ac0f78589018e010a07ac1830e8902b601b80ad04c1031e50d85a1103d02b629580370b1209940ec8239041602b401f8113018e010c2d08a1a808714ac01b8965079a162409e826501c2024452089e10482090c0028407008605040f489dd144a24640b981710cd21b5c2c38aa3098a131c51082890bb60522063c73f0f0225fc2fb40ad807e07bc3b0803704c2090c4f0803f03de207c120826501c202443118633018e036c51280ac818f0f3c5288177020902b630e86170c4618cc084805d077a040405380ec807f00dc2958589000a010c01f80ad13b21d92056c9d9015900fe01f852b0b12001402185c70be21df201fc0370a561624002804311be1ba440b88b90eba1cec4e58a3d04c2289411c8243044e187c071861902020414183805c806f14ac2c48005008600dc07a803f04561f7c056c8df0f3500fe07a803f0a561624002804312be214c40b875d118202b401b8a4101c208c40ba40ad8a5603d40218589000a257c3be823904860904113803701fe0d8c05880c7003a038c07a852b0b1229044f080db007e0014203804311be214c40b875d118226fc53e863d0b92290426e80ad14f503d601b82310f0200fc42b881f04561e7c2958589022629044f080db01fe0014203804306c61d8448c8a25137e129c3ff8345032a08e4121824113ba03d431e80e312fe02c4063819f1482137447480ad95421c141cf82830c0209b4056419f80521bcc0d482910a2a03dc1ed41958a5600fc01b823110ae129c40f8a4101c205d6021826302e6076c490828302ea15c42d485ab05c2113a0bac52b0b12129c4908283137e17542eb8aef0c7103d601b823104560e743cf40378a5616240028043006e03d439d8723045a257c39f413194f6172207ac0430a56162400280f512be1df42958589000a03d42d9803701b629044f08407008624ec4df88df102e1e6c4888141048e175c13181db145503d62958589006e03d43798ae9022600141b187610262007c07ac52b006e08b42c48ae90226001407a801306c61d14098c1830266043c21e851515cd03d601b822d14dd01a61b18182806f14ac2c48005008600dc034895f0e7501a601b852b0b12001402185c70be2132a01bc0370e4200dc2958589022601a43c080f101c602fc34587430a56162401f81310b421de43b486bb01ea175417685170f121dea07ac52b0b12168450d845701b60d4c4dc83bb01e901a601b87810a56162401b811300d21d0a098c779164a1db41b684a50b722b92034c0bf0d7614ac2c4800501721a2c0098069026208e4176877b087e074431741318026088c0ca862e80d3043c05c868b12e2004c29585890d7616840028363044e08e44ab85d505da0f7428b877b087e0744034834900c6107c4d6878907660d6c1cd406984a2022a01bc52b0b12044c0ba873f006e1c7c03480e30a5613744be83bb0b421acc393803f0e6e1cb42c48043094e2a841b280db042e03d62958589094e28a42d0853d000a101c021824308ae02b605687e680d313dc284872f0a5600fc39b8589044e08e44ab83dd0766160c2c0835b0e66247c395871f0a5616242d082390baa145c35982ed0e7207f44ac403782ea00dc38f40398016017c034808b01ee1cba01bc52b0b1205d439f85a1007e1cdc29e86b30e4e1cb4089800506c6129c51480390262031c00880a501ea03e4057851504f209fc3958345006e06940c983130e5d00de008803700ca232c0454037868a1cfc2d086b30a561624036872f0c0a023404b84c1064608e439c895715860f7401b8395083d04c601c852b0b1200140058029034e06a40c9851501ee1cbc19f8302807314ac2c4803f0e6e129c51485a10a7a1acc393872d000a0d8c0cf833f06be031c0528039015e09e418940af8c5209bc2288a93089900e61b1872d007e1cdc39386b3033e0d7c06380a5002214ac2c48005067e129c51485a10a7a0c3c0328039015e115c4ab85d505da0f7428b83510e7209fc39584b70ac2246c2ae85150832094409844578a5626fc2538a290486090406d82c70c8d0d7e2958589000a0cfc0348303805a0c4a0cfcad10a5616241b1872f044e08e44ab83dd033e031c151c35f0765067e00580290352235428a41758a56162408982a3060605d428484f7033e03bc27b850901e60bcc28a80f1001e14ac2c48005021a06840c686e3087a0d2443d40ad943615e42bb842b085209bc05688d2833f14ac26e85a100fe00fc2c48005008602fc05c802f0d46099c253819f0472085e2ea826305da085a0cfcadb04460bcc0cf8652873b08e411342a38a5616240898303054605d2181c07f003d0a8e1518239048609042958589144a168450d807f007e00144df80db01c2246402087c7044e03bc03382730d4619bc1a282c70d5a191c1ca835310fe0b2a163c4a7148224bc2d885b90e090a8e2d0807f007e14ac2c4800512ae17541ee851713c20bb416380bf054629842c1858106be09d41ce8273007a121a151c0b9017e01fc1b186ab06460a8c05f8303022204d409986e30a2a0692163c52b0b1216842ea851700fe00141b180f301de03c403386ab06460b1c151c2f30902136425b82a2858f03bc03380f10a5616242d085d50a2e255c1ee85150216) (ReplayFast.packedGroup 6 0x1d621b2c2650362036c40e88170fba1d7451289cb0b6204fc00d41cf844e089456d80b709ae073c2c2814f03321934179435f89ae073c29d43038806049446b800883a70c0c0e94341844a16140a789b485e70bcc1a041d386e608e41b181d30192218c2cc834f06e617ac45a85e510420f741bc41d38b32082443185eb116a17940e9816b82d60bb600a814d0b0a0eb41b0407d81ea061c176807c82eb1d84253885680fb0034432858d0de60d3c11c836306be1cfc03e89d3109901f62cc8373048e1f0c03e85e50bc62aa41ee853502ea0de21afc00d10ca16642c6837304720d8c128839904ca0d7c53b837b01be0f7415380410bca17a42a985550a6a0b4442f82a90ffd0d7e0d880ff001a1f9440f8761139628942d8813f003d094643285990de60dcc1b182470f8601f42f285e315520f7429a8a7702eb0324104816b029a00545634105817e274207ac251020a207407a410584a204140ba4131881a27f41f841058476082c0988239006e2604462800d13f21d3c180835f020a1c7a1afc9f90b2e0d8c00085c90e86193427e834106a30ff4183c35b06a1041613280db03ce0674082413184722314105800d06c60c1c40e813107fa0d6c000835182160eca098c1310ef90d0600b86508663295c2e3430386620992128c00d02ea0a3c1058251080e00341b1826506060c1e09c8000860700344328841047207643c082e181720a4605f86cd13de165c1048a67039605340d1892d11d1094611c800d10822134461828f0f85061e006886882eb05d41488250800701dc32186230d26182430980e113fa0b841f8818714ca000c02a429182ea0a4411c822701c60c0408289f905b90c064fc875685db003414742e18c461a4c4fe80e114820fc42078a650c1e00841b585730aee151a148c00d04720a2446185ed051f27e43b04289917621020bac239001a02b40ba88650f3600dc4c0822701c6212414481050e750a262cc87c705120a3c56d8650851f25fc3be4105878a0412144c64d0ef905d640e8037001a1d8440f86f1137e29b40ba8902815b1f0c4618841103a20f2049c119023a29da031c807032900360068063012600dc3c187a1045a09943d0856f0e82169c11685bd09ba0d8c0ec82890ec5024e031800d0472024c11d823d015a169c116856f0b7e16f41e184dd04ca1ddc39a836303b20a243ab40ad845a099405685a7045a15bc4c885bf0b7a0f3426e828f03ce27e4270874f0b0d0a3e0ec83630e761df43ae82898b22060a07ac83d13f21d52056c5a7045a166401b89810bde091c46185e50bc62aa41ee85350a6620844b0856f0b7a137407a80ad04c903d618c8a5d100d02b61a4808d06c602b409a80970e4e1ccc39c872f028207d41898737051e1caa056c08d0a7e060c0f440938b32018c00685b3047200dc35f878d01ea1e541e180ad04620fe42088a9507ba04742f285e90bf2154c28b8535039a1e643cb858b0852119c0ac81bb0412240c064809301bd02b613281b1015a047454a40ad878600dc05640f58b3208e401b8981001a16cc53680f5037e06c4132823107f22ba439182890f36152c27289530f2d0a262f782470bc62aa403081ed0a6606a428489a681eb00343c686bf0b3208e401b898100c6240c126808d0cb618ac123879b03ce09441fc82890f260a4407a85e90a2e153404980e081eb0d8c20b80f4852316642f283dd07f629dc04580c915ad0a261b983f70bd2145c2a6854b012616e406f89b901a509464fc8744848f17bc2f285e307f61e3a0f8c7cf04c9018e01b886b001a1e7411e823b04721e74031856f0e79018e3ce85a7045a018c31a884a80c716643ce85a7045a00dc031875f0b7a206c37687e109d213844df86d7112d018e2038aeb10c617942f18aa907f61bbc29b8533087a022c4a28063135d0036006823905b60b6416a807500e601c423181f1044e1cb4071823107a204120f8c9850a2507be2c68a5c807f0ebc44d400d807e08c411c803703de08e401f8225044e003420382310b6607c43908985032606342cc8a9507ba19d42f285f90a6a15442ab803980721aa405a8b04807300e40d441f1847207c42cc8037130a1f1c021c9810085088e284806683e308e4006859903e2085e4f78af283e308944ad867507ba2a52006c03f046208e401b800d03df1e0c3a089850f8e016605f8698801b08e401f8225044e08c412e8363001a1c8439a8193031a20ec02c8aab016e20640e581a50162067a02cc59907ee230c33a85ef0a2e14ec39d871f095a03a42a5805109ba139439586370e6d0036118800d0eee2614468400d8f8e00dc006898513021664021400d844e00341b98aab00b1003656d8225044e07bc3ba800d07ee073c33a41ef8eee1dd42cb83f70bd2073c4ad80130879069623b8654833f166433a88eb113501663e3859915e602fc3454043817e092a006c0ef0eee010c3ba853f0b2e0fdc4c085e90116135c4ad89ad001a0d0403181f1083e028c1ca8058832b1f3436c889682ef135c4c9403f807e09ac2b98aba815b0934056865c807f00fc0bac1b104c905064c88aa3112e0f34089c4eb0b8100fe536820b006e00fc4df89e1120500fe1058037049a197401f86b70c4500fe046803e8213264446d814910ed02b64c885bf0b8225b421985a30602181a021c7830eee))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc2cc8655160a1c7c21b84ad0e6e04ec02140f582620dcc1b1873d04561e741138aab016e166440c8655160a11dc07a85e8826304c411588bb0e6904c61b9836311760e643ca80db044e1ddc45280e1019202dc4c282790082206432a85990eae1d44238891908f20b3c3fa410582d6207443140e98b3201f400f801b006e08e409880e9034a16341a7825d020a0844106857d084e16140a683ad0b9217a426e851703a6152a0a6c37306c602e41b0410586c608e41b988bb020a16345138961012609741fc8215029d03a60d2858d04ba061c108820d143216640c3823b144e08e440e877d0eba06dc074804b13be172442984dd0299061e45d837304720d8c2e385eb030e1e6a082c8d715b604120d2c3730b1a2584049803711760d3c12e823910160cc40d287950422083411d857d0b32074c3ab8a2501d2012c028861d0c1a1a0435383ab099214bc21484311441069645d837306c6061e1138adb01de16640824131803e22ec00d884b103a218c098879d04761dfc3af81870ebe1f8440d85c913be137442a8215029b289406d87050b6104c611c801b06e60d8c11380b70b320d02047c54d081e145c4c740439206093419a88ed0cc2104426f89cc8037006c11c800d00fa007c04783630b32010c41b87330456224c3c9877507ba089c4c285e9155602dc3a881a50411010e11c801f00360034047813906c6010c068c20b0001010e11c801f003600dc006808f01a21e5439183c51126036c536804281a308e403e801f003604c42cc81950396034444980db07ba03242f48209160a11dc0a6858481a301f45138239003e065401b825d0d661c7c25680d0839704c42cc803704720034047825d0dba202c3ab84ad0eee036c5368a25137e246406489030fea2c140dd88b702f221140a9857504da0daa0cac5990b8e17ac198873b11261df41ee897f119617a406d853b019211ec1c7814d869a274a098c239006e171c2f58981001a023c425883f0e7a08ac3af879d0efe24644c2897f11961ff41e28599112610441ee83270bd214ec1588acd049600b401282cd059611b4239858507020822021c9fd1372034c1eb83f0803708e4006807d003e023c12e8043041608ec11e8037001a08e44c0881d0396006c41b883d017e074c10a883d167a201c2cc83630172036c4fe824b019206541048a6709820bb40b2853b0bd1006e01b89810b32006c0e989e114aa07bc59e82150c3e04c4128864d017e166405c8a4101b627f412580c90c9e0824260814d125a0bca128c59903a603a40288a550ed228944f0861f167a02fc05c80db13fa092c064864f027e299c510877b0852162c28c8626826329544f0860d0d2e1d243a181310c9a27342e484c109ba0bcc2a58517121107be52a89e10b321d5c3bb80e90c9a012c028861d0d020eac28b890905e613f42e441d3892612b4255849f0eb61d343ac88b70e85006e2cc881d06621ba440b875d0efa06dc51280e90096014430e860d0d021a5c00d80db13fa04fc13681cf87e2294450241b78962126c253865f036d072e1b1883f0efe26d42e4800106a21b3a0c3c4a313be2152021c0370472003403e801f011e097440e80430f2a1e3435f879b153603420a7c903027706fc21a4105839e22aa021c239006e1f1c2cc8217008502b62138584811f2314144401f803e01f400688690b1a0d3c056884d13a61cfc1b9823906c61664047879f042208342be8761084e161408285e50bd217e429a8553039a217c2148856820b0eb418140ad801a0dcc11c8363015a1cfc11580db0f3e229407080c9044a089c13c8041016e16641048761039624643ff858508ee11e423885e90bc6105416640ad880e0034434858d01260d3c1b9881f0de2097411c803706c61664128808f0f3e0844106823b0afa1d8425680e900a2012c30e860d0d021a9c1d58517099217a429783dd08c207ba047c599044a089c0828aab016e08240478654803f01f40068841030e007c39f813b0f0208ac3cf8239044a06340c9859704ba1d8405685f9029e17a429a817793de2c12056c8410b2e02b41fb84ad01b6032407488410b2e17a428b80ad0bde14ec1d487ff0956153415e836b069a161423a838e829f0f741fb8893109904ee2cb800d0472230c2f2884d01eb0f74449401f830e0034420807d01ea165c12e800d04721d8400f853f095a17e420383f70bd2145c074854d0a960bec0e9879f047608f4018401f81fe165c432801f15d204ec29a85530aae14cc0e68291002a0d7422185848277165c37985e908021454170401f8b2e0894082801f02ee27c200fc0ff0b2e17a400f822515e6053c1c1858481eb061c03e8239001a21042cb85e30a2e179420088c30de609741b180f50ec212b42a584dd03a62ba4000829f0276025c0d441d3820a1e0207ac239001a21042cb85e30a2e179420083fd07ba230c42687e5103e1bcc43285350a6e14cc42f808b07b6162c04682f5081a103c1da8761093603a402883390d0a1a0c333864f05561a5203ec0f500fa0d3c0e9836502d622ec4fc830113a61c7a0b5c59906e608e41b188bb073617942f183dd079e22d429b816b019229da0b5c16b04110f3e42488930e750e6e1a785eb14ae274c39d436583a622ec1b2867701260c041328a2713f21d0c0d880e1114a0084307891f13be) (q (ReplayFast.packedGroup 6 0x217c38a8003105a037609080dc82ab1ed40aa882d0eb6030c39c85990dce1c54090885f0bd6216c4fc822b0ef61e644cc818f0ed504860908b2682ab05543da41798186056e416815580061c520a4c67d09a504262c18359030e09d2083c23110a22a2c55184a710261f643728109105a0f4413585c10ae213ac33f861b1396099413081550362017444b8117020d04263bd885101ba08c440987d90dca272c5518a8b02121e6405e80c50d56063c13081150ed62182084c8511546204c3ec86e50b4e28742de84eb147e225a06ec0c30e7102261bc8377019a022204ac0950f76030c3d683c31549025604a80c30f5a1eec05c83c30e02014446680bf01ba250c36384ed027e09b204ac0c30f5a1eec04a84e5043e1eca04ac7a709ba1eec3db810909c6052427580948293129c0618a290f5902563db87a709ba030c3d687bb01fe1b0c3d487a30e020254084c7b3097202e44678abe812b0f0c25389b9015e111c22580950212104419c89db0d020f8c30e4109878602544dc815b035a06bc20883390d0a1a0c3008625029207dc119810882b702544dc817902b618044d940958096104404a817e843f02e4553843b157d085e26a85e283e32a2c11081f084230a54146880c841b26543ac849f1181077e0ef876683f314840af846a83df14d456441df89fa2d120e9c5a30d0d073e11f822d0395073603f86fc83971684295858912ae175412f813d0a8622520dbc29b0e1906962de85bf060a1a6c508419f819220620cbc19714122aa20cec5190d29065e1fa8872832b065c1124177906a000c38e414f855e171a0a3c59508fd050e1c88a4e824308c41e5896504ca06c44f0894f11021044513811d012a240a08ac5a10462272c54585050b790416574876681d32a8c3bc40d982420362065c31d15be14b203ec4f7001d016627d86c8806f1394415401b8a222092006c29908a9000e01b8003001a006c02c87a1045a21b45398782801b00dc001801b00b21e84116886d0b8e0034203807d109d0166001801b001a00dc02c8741046221b43c18763135227d4433407d93521d8a02cc003006e1e0c03f80b900b100e60d480610115000e01c88bb0006053c006807d13521d5c3a2874303a61d2435b826309a2077c07080cb0af607e40fb89df06d61d64010827f14262cd2065c6b70e921d3c00680db01c227f44ef87590b9203a426e8aa10042015430786110c2a045406585ff141609ec0a1821e80fb00e4001814f066220743cd87dd102e1ba4082875c800700e401b85c70bda082c006807d028e26a438f87570e9e1adc1e2892f01b6098c26884ed03be000a0a3c00d0072094c03e85c70bd60e6c0ca883c80fb03fc03e89a905b901f61298adb02d6172201cc01b00fa00e407a879f04561cfa07ac231045a1c8a01cc07d001a00e43c0859904a6232c11387611352219413181d902ee094c2cc86f30a6a04c433a819f11d61ffc095860511d212dc1a1808a8073006c00682310e42166412988cb12fe089c4c2871f01ea1cd413189a9152a076439d83dd0cea179429a8551007103d6006801b04621c8438f80f513521cea07ac253130a16642f788c30bc614d43a8407d80fa06943cf86f10fca207c0a780f5109a1d84082c00d04c6076c5128a331232036c082834f0b1a229406785b114a21874306866504f61332082c0db1232003413181db144a28cc4d48037033a041417884ed14620f0420783390d0a1a0c3008147081504164fe8919020a188c30e83530d261a040e740f580fa069400683630ec226a4379886501ea04d400441a5803601f407f814f045a1d140d28795003608b4006826303b60f0c4dc8a9514661e3406d81b71462191a0d2c14f003601f411680ff001a0d8c3a289a90f3606943c981b7803608b400689a90f36098c0ed8a2514661e3448c80db0f160b1c3cb84b9039906962f78a99118614dc12d8963026a060a0c3c67d08b501f62cc8187017e01fc01b8253130201f20c3c59904a602e405f82170d1505f62cc824a82d729ec4dd84f50ef9053e3af814f001a20744b7414f90d213c400d414d8b4e23fa09cc4e50b8104c648c876081eb16642e5824681d312844a58ae48127140425c855c80fb1f1c125401b84c20036074825d01ea0d3c01b800d003621b4435809300fa04c44e985c901c222945288783109e13742868859093e1d8c2a78575006104c600d80370e8221ac07a80e90b1a024c1a7800d10da1bdc11c83630ec604c43d0823b042208342be87830b9214340c18a7310b210f4214886102fa167414e41318e8208e456d81310b9103d6074825d006e003400d886d01ea137437b88230dea08e443581390e8208ac3d08783044e089429c89df14e6141c288818d10b2101c4338aad093e03dc06d808b023202345508ae50a9e152c1418337037e24c209cc037001a006c436807d01ea210c1b1813900021e0c53984fd0a22105c1838aac8273006c01b800d10da08e456d81318a722ab4288878281d3006c01b800d10da03a407a410581b626fc32340f5803600dc00685c910d903a63b189f910ce0346283878280fb006c01b800d0b8e21b2021c5eb1151007e1e2892e8037007c00d807d001a08e41b180e90262101c09c80d1047204c41a7810501ea274c3938a2713c2024c1b9803704ba0d8c39182271556) (ReplayFast.packedGroup 6 0x4c3f6881b086f0c6418b840285eb1ea452a81e30e9d004e3d4881b063a0c5c12882f50496093440b874f0026203a17ac2f5100e10dc21c8803103616243d4831b0632031405e814305122c842c242f58f5210e440182910e12031405e82f5005d10e63d480030e1110de4118a27084710542e3422189ca0882006c2e700190c961cb8324867b08ac51f40878b26021a0fcc49703f1024e19e8092880f101c2fa4399880e0e621a5c4070695101620384048757108c1d5442188420eaa20ec41d0755109621283aa826704cc1d543f387e60eaa1c8c3910755106620c83aa872b0e541d5434986920eaa20dc41b07550d161a283aa882f105c1d543fb87f60eaa1fac3f507550fde1fb83aa867f0cfc1d544358bde0eaa09ac1350755104e20983aa883f17c41d544158bda0eaa1cbc3970755004e0f180128817006400b800f0cc5087e1358291043d0fbe1f78708880712c402882c288030c6418b8051093a0b0a1fcc3770aee0f3a1f7c00310050f8e24d831d062e078c2a643cf86320c7423243b594da2ad21d5c3ab0eae0ed41e7877707c6212425c82930c750eae42287b10eae0eac1e78777018622fc39a823104ca09840ed823907de26143ca43ef87561d5c1188aa31516272c2d38a3f0d1a16f21f1c7b107560f3c3ab837f01861cd21e7c3cf105105862148495033a27142328679037a05821e7c3cf0e21088624f85bd0ae2113422785c10442121401183d10c890f5e0b38150879f000c3d843c1887609da1ddc27b03fa178a1d5c3ab0f610ed63fa89190e210eae1da879507560eec3ab40ad84a202b21ddc84d01861cd42e3822b13ce27e442743b5875621343bb88bf130a094c53942cf89fe0b3a1d5c711000620a21d4c1fd0bc10e6e144838f84a216121c6c59915910e0e1b0822687031dac1a0865486f300540c7807f1119084612882088017002c1084039801600e219bc00b066d0dd600585d086df002c4cc436580162ada1b0c00b0e5109c6005827084ef002c13b42ef80160bba13ac00b04e90d7e00587c4838f002c0e3435d8016172a1a8c00b0ab10a7e005851484cf002c14f417d80161242045c00b011500de01b882e806700cc477417987260e120a1c6cb005f05f4017800b00061ad42e6827504ee09c417785d10d1616142e48a7313be05ac0a183970d461ab4337893704a10246071839c805f1b3401786ad00061ad41a886df024205e2017c0030d6a00bc1188178805f002c00186b504ea198c01782670ba20b7c354812104ca036c07082610dbe06c40678091072e07c4337805103d105f6005817d0d310d460058275072217421a1c5890a550d0622f837483df117c1af400583de00120a3c14700090cde4cd8004866323e4002432392a20012183c45f16090c0e45b80048603201400242fb871a001217ac8c700090bce580800485db0fbc00242e186460012024c049000906e60dc80048393117c0e442dd953a0012167c92b000904be0978004859b255400242c78da2001215ec9f700090ade31b8004856b1e2400242b188be1fe2157c56500090a7647d80048537241c0024295916600120b4c1690009059e0b3800485230ac4002428d8a620012144c43f000909ee2ca800484d7166c002425d88be12f2128c59d0009093625a8004849712dc002424788be14ea119c4870009087e2418004842f11f400241fd8a6a00120fbc46f000906be23b8004835b117c2214199886e00120cbc45f056d05fe22f84ba82b7117c15a408389660012040c45f097d01e6279855c807b0eec162403b88722622009c49f0a99004647880230899002e041815b0076166404086f70026004400586c7047e01e44bd8003124a05e444f403b8d8a056c041808100f200f4009800b007600444bd8003113e082411c80c3124a1aa20adc083010201e44b1815b02fd061e001829a82ff05fc379803b007a20640c38a730d79061e0bf86f3007600f4104823912be1bac35c80130022002c4d486c682ff00ec01e80130022002c10486c70472020c040807912f6000c44f8b2702f3030c354415b8402020403c808312c6056c37786b10b3a001401d803d10321bdc041808100f2004c00580110d8e000c44f86b90186126c04080790026002c00886a90d16089c07d82e700da05e411886f30b92237c26e88910dd505e6008801300161a2c4fc82650dd6076446f86f3027a13740d4415b8b3e1b6c01d803d010201e4041896310321bdc009800b00221b7c1f2815b0de616dc44086a900260b7a0adc08100f2020c4b18013007600f440c8083044a172453985390331055600c819a8213139455241078b4a0edc2dd40dd87a208bc4b240058f6a056c3da885d01861ce4084800501ba217a002c107000a22ec4234109820e16640028847021217b4285838b0b8613e40cb88088213217c3da875b020e030c39c82310b32001442386e7018a02f435589f904c2216c3bd82390bde2454084821715522022083c7b50e2a000c41680bd0f6a056c3da885d02f21ce406286ab10c20014423875b02aa041a084c35706de04220aac43b13ce1e643bd818f02a207f4112410790c2041c42f89e70f321dec4c288df047226a442d40dd820e1d6a002c7b510ba101c0aa8589000a20b438a817f01ba217a0bfc155080e1734539877a82ab21840aa85c70f6a))) (q (q (ReplayFast.packedGroup 6 0xa4454883280b70454593402980ca20d42d0820b0daa1d4c56182d70486133c39882311516064c13289cb03b2068c0d480450c66016c01481010d6a029407642d7899e2c9c3984237846209920c9c4dd0a0e20cc118813c80cb019412982d680cb01941ee83a9075a0e743d6883502570d0c4ab40fb853e158a078c4cf0e6101961c685df0bba089c1d7812b00ca133c07d4065844e0ebc09582250326192c0c6808b00ca08dc41783ad0f5a03c41b5c731046227e43a9423786d608da1d6c5c710650ea626780b1007d0e2e47085c686d7142427b864a844716642f0407d8b2e0fdc2f24067844601f40334347860a130c157411584622a8c08a433b895a20bc57f849b03721dca135c28d106905e61ab886e80e70d54135829102f2092c03940d181a21722146c0030f7901e61468078863b09ec1d4431984d60d541f74317850e0586334815480ab226402a401380260582110c0130441069600981a48623004c4ed41f1802607c208ac013022902be00980ae85ff004c43b41418026050217ac01306750bce0098a8483d3004c0f442dd8026291a137c01304dd0876009821c8493004c12442db802616c216cc0130c4d0b560098896855f004c50842ab802619ea142c01314150a06009858684cf004c2fe41f38026181a0e3c0130c9d0716009867e8387004c30641a38026188a0d0c0130c3d01de0098076830b004c30e4155802619e2094c0130c11048e00988ac81fb004c48140d78a561ee2067c9b700d3005c00c800f0285012e08f80010e8e02e405f86c700fe012c03487b8810b01fc00c860b00d6021407e81108097012c3a380b9017e1b1c06787b9070e0252067c10f0096035c3a380b9017e1b1c09981350116062c33981a10f66076414f81c704ce1edc06784a30afe0a2409185e9082e178a091c7b7111e1ef2025c04b0f5e0d6c094810b02460fcc1d9412382160d6c09185c70b920ecc28383fd1485048e091874682530d8c3a380b9017e1b1c03f815480971d1c05c80bf0d8e01fc1b1834f009610ec4ef81290f76140c4a180cf02ab060c3dc40cf821e04cc09a808b03162c0a025c0130e020d3c3a380b9017e1b1c03f813f0f460d8c3d980cf0f7202541b58285030604cc09a80db01c2022c02581ab0b61052e1d68584821b0ec42c24043821e06a402181a6819f0e7c06b8747017202fc363813f0f461c0436185c90a0e1edc00984a3069e24bc06d836b05fe03340678285142621dc07081850096187a06bc0b9017e1b1c03f8785027e0d8c26e80d70f5e0d3c086839f02521ecc0a585c90f75052e009834f0f461b0c2d384e309d61ee42c6836b088e0a14140412988921b1a091c0950f71043626e80b9017e1b1c08687b70b921eec27281c30f65043605c80bf0d8e13741b1874700fe1ee40d187b900fe0644305829f021a172404a410d8266060a06bc4dd0e8e02e405f86c700fe07143db87b90b3e04340f9814b031606440aa860b00d60a7c06b82090252048c08841f389ba01fc0d1c1a7021e060a086c0b9017e1b1c1ad81f3068e0a241a081a3034e0a7c08683ff076508de14f81a883e70d6c3f741c589ba02e405f86c70a7e17243dd84e50f6610ec0e1835b12b9070e21d807f038a021404e80fd0385071649f860a8387006418889330086044204ec983032207140d3806103e5010e042809d046d000608f80b9017e0d8c00181b70d961c7403f81c309ba0aac38d85c713be010c36784150e261c5c38c849f036e1c741cf86ff0d5e1c0c37d800103c616642a582630a2e08e411e89090bd21b0409282f28557070c26e8003017e02e4365807f128e1bfa0e1c0030b921c6c00181c303b202fc05c86cb00fe1bfc1168264846f062c04541c3800602fc05c86cb00fe0d8c0d4810f0df6060c38c411f8dfa000c3b340c787e201d600986910d1e199c32782ab033901c614883950591004e1c58a2700e2004c411843505e9004e009843d103501c640d8075101e01c4253874e80e70d141cb83f305220b7400582c880e3047c03880c707ee01cc41140c7818e0e5c38482370fd9031e403811f00e2031c18c87ec818f031c40b811f00e201d4407834500e6208c1fd81c3055e0a7c3b741c388520f3a063c013103e01d4407831d062e13942a44075818e205c40d80750fda070c14e4237886e1d3a063c11f018e1fb403a881a818f0e5c14984b911e6031c20588a112cd031e1d6837080eb1d3c21b870880e7004c063407185b60b6416a807500e601c42c4858d0872208a08fc4430fda0bd4200881b063610fc411811f081608dc13d859709320fe4403411f86ae10841f183b30186047c09b444385ea10041bb443f802610f62c480c686ef0d1420e431b867e107218cc31b06320c5c1bb82bf069a10fa200c2f506320c5c1c883971036201c38487ed0566100440784a50879100622184010e9d110e2c68013059a031c411443d858601443a742f5902e10f417a443f84f20dc221ec43d101e127c40d443d887a124c40d443d853a1fb4257874e87df0a440bc43e38842027c20e438b87de1ea20e1c49305e9004e3a7881b0f52004c2c5843f087a0b6c16c82d500ea01cc038831b063a0f3c2e9842910460f8c0e1838b102d10fe009849b103510f600985710ad20f3a1fcc59306360c641fc443987ee018a009c7090e9e) (ReplayFast.packedGroup 6 0x8e1cf852b093e06dc1b186af0e06104c10180230ae210ac14a854b0a9e148c133c34306560ccc1f582f30bad008e0db89a301c6278c37c839f0a56127c2d983630e06113c226802304fa0a544fd854f038a099c199861b0d1201741ea810285f714ac0db83630852123402d8717000a09fc1cb8203126e1c1a01dc03b00090b664ef8004852b078c37d428b8b3e081213fc5c90c9a137427e80cf089a09e447a42418a0600120fac201130906ce2a781b30a9107ae2c58934802f125c28f832f066a0cb40fa8017085a17642e9815f0ae215cc2d482dd08ca071c0f589f2802f125c28f832f066a0cb41f283e905b210bc4e0897903f1003e00c800f002e09ca11ac0030e2508ce43e800484430a2413b421f8e1e000c41341eb87ce2c7a0ebc03d03d62922069c0d3006618b4218815d0ce2075a057c4a904fe28a4057836684272a8c16a420782aa152a038c345049601c20b0c26902c20a2a102c391110d080e38683910e1d07d61f089b0837f06fc5a34099826602620f3c3cb082105e61cb81788383124c360419f80a618444fe81c6811b02340f3833506a2023a029c05311050606143802101c105ee001815682d7272c2e08aa315160c7a0aac44d042610a429741478b4616940aa40af8aee0d4c11a80ae828b0f340a2411f896205ea074c355072608ca03ec391149d001637e80050eda24643a14005823e1dcc3bf80050b1616343ba835507260a52002c11f0ee600141b7811f0ee61d0c002801507261dd43bf839703020ae43b482510b32126c3c183e501d2057421881f508ce0bec1dc8203081e1494188401586ea16041b740058ece047c3b9800503021d0c03e83550b3e0e4c0a3877d007e005440e8782807f059c144824b043d00562cf8355002a03fc4f387650b0a10ec1a08229044a00fc0ff8388828f27e44d487df04720c8c2c2822508760d0203ec13f0ece047c3b986fd000a1d0c3b4877500fa07040b38289144a051c3c189bf06460d5c2e480db02d6294c16d41478ece047c3b987430dfa06040a3877d13f2036c0cf87de83831d0c37e8a25023e1dcc3b3818101d21e0c3a186fd0ed203fc06d89bf01920b6c0ed81050fc60992082c253060d03a63a1877f09361bf43b38769137e0414074418181861c82082c52902be090456189410bb101f609f87670e861bf43b482510b32081c10082050f061f040c089bf00fa03a6512809d85b6036a03ec52902be076c12081c080b7107c2e340058ece1e0408f87730dfa1da435d874300fa1c840908231000a1d9402d85a70b32027413289250b7e27e40ed81e1047a0efc1e9877d05aa0d64074409d8b4e0e5c3b382310efe1da435d835507ee0e1415382910b16126c2de826104ca08f411d8a6b03c22a2c2df81a503420f4c27181c6800b08c4002874280fb047c061877280b71dfc3c087830b4216243b387690d761d94082823f039e287451f89cb027a25942ea85d703420e841828525038d0016002877506420ae43bc877f02421da435d8221164e1df411c805b0f0610d403e400584161dfc09083970e861da435d837304ca27e40ed81e10efa0d1459383590ef2016c3c180fd0b3210d43b88005008205cc0cb809d05a10d661a28397053a065c58c433f886a0eea14ac39b06e908ce1488295110e04b4202416d82da152a093c1270765043608683b2828f051c0fe824b056608ca18fc4eb05a9027622288af02fe09e404e42198af215c410c430f830e209a17dc3e508590ba61e8899e83370e441aa859703350b5e1ac8274857f094c56d4223872e0d1421241cd868a157205dc6ff0df2073405d4095812a1c920fac3e5163a0f9458b406f80de1be20f9c9ab0b9107ae0f9869283971314261812e83930aa4214827f03ea0dec48e8465091e238c15f811b037a239c2a080ca8347071c3504193846208b43988773099e1e42097c499141d02761a282ca805300a43b94099826a022a042c23b05a901961fa831c80730c4420840378a9606fc07e4029805220cc03284dd0b8900a603284dd0f5a02640e48029037206640d180bf056e02e422d81a905be015c04e804305ce0212014c7ad0392026403284dd00521e4401b8193025e0eec14f82590071072639880290f22072441785af0ea5072604c80290f22169c03284dd032607f4111864107ea0fec07d8349067e192c1ae82fa83271f240e7883481331d4c04c87f112321c3204cc0290f2208b42d3806509ba1b543e48753143a16fc18282d703d6072c398894f067a272c0da82d509822a8c41584b90326026456781c90c960d741fa85e4839700a43c888310ea6019411685a70b7e0c1416b81eb09ba072c41584e30f2208b450e86d50f92060c51f89cb05aa098413283b7047e076409a8133106a158c29b808a85af1e4411689f9105d07ae11685a70b7e287436a87c9068a253c4e583b70e6228fc16a8aa31056072e25c87d105bd06d61178a8a8347066415b831f08b5066e1fb838483270ba431d87d1061e06a40d381eb0335019603283ac822b08ac4fc40ed889e23c4056406580521e442d381b50f5900a63d683ad0052019441a86d50f9203b441584cf02031cc402d875281db1b543e484cf03721cc4417823101da072a014c065106a1b543e48029105e0eb4267873104622b04076c24303e102961a085848053)) (q (ReplayFast.packedGroup 6 0xf741f587330b3e0e441c480d503fe071411240cb8e4a011c39f8077061a2762055c28d0e621c94023873f00ee0d5c1d8872301ea276203bc741008e1cfc0758737002213ac27184e50e7a1c94019828d0e62023c214848d0b161c9c35985990e3e02ac39180f50b4e272c2df8a3f143a0aac03b80cb07420e8c1d2864303d6119c3a58189054e056410d819b04721ccc4b9820881570e04054c35707610276022824e80230a343988725008e1cfc4a38723049e063c054828d0e621c9439e80470e7e03ac39b808f049e04fc37c8429091a113413c801100661c9c2d08ac300fa1ccc38f89bf0139011e01985c9066604aa019c71f0e4a1cf414687310df2038412780330e7e03ac39b808f0e4e1acc1c385c9073e137419988f10e7605cc4d48a6d038100ce37c87250e7a046407a828d0e6203ac39b808f0852162c393824f01b6038409f818f0e3e26fc023803301531dac3a040338b420ed456182db006602a4055857c82331be4393815101d61cdc392873d154606e42da808f085212342c586b304c2036c0df8119050a1c7a0dcc725051a1cc42de85a70e46093c587839c82a31704392828d0e62137412785bf04ca169c0ec80450e4504ae2e384230e760a34398873d01d61cdc0478429091a1d04521827f14ea0e441cb82fa81d703ac101873f051a1cc41a983610e5e0d5c26e8725049e251c39181f50fdd03ae146873101d6116c37c82930e56246438f4105827a16842ea812b07420d1a075c725051a1cc421d824e800b0dec2cc836f073a089c0828005016a2412047c0eb0512023c392871f02ce05440c781b9025e1cfa075c0eb0e4906e639180f5037103ae146824f0e61023e38f87250e760a34398808f018a02f41278221031e0f5a047c72503c61c8c4fc830d0e7e0b6439b85cf0e461c944fc830d03c6098c39e873f03c612b414686b3047e08ec11e8741117a09ec37c80eb011e0cbc196833500ee06843528649050e252c10341b98e4e073c3a0894709ba28740dc81fd0e6e2a8c15e825f03c20c1419f843504b60d741a480fa860b169c2df8947060a28fc5468976857b1c9c0e787410b4e16fc4a38305143a1acc11c823d067e2a344e582d4849f02f4062802f049d0a3639280030df109ae1ef8a58838b063c354412f86661722068c28d025e20d406887bd024224e20b5c11b07e10346068886c819b033406d412f825e016c436412f8f7a1d8c1908741046209940ed89cb15162c9c135812f1086167c0e28859154629b40b541c584d60e443b182bd037220040ad80510e1504be3b181db10d608c44e58a8b164e1fa437a853f06e6163453680fd0386169c0d185bf0b7a0f4c0e284e3098a21641ac81b9025e20020b5c2310fd21bd40b583d313a90c86061826a809b06c448c80e114da01340f442bd872e0d1425c8293163205e419088f3155a065c28082bc877f1c6c0018832877b127450743bb8e0e000c3f841918882064426d40d389da034a11ac23510550ede1ab8386876303141bc82d6846b08d43d9404b8ade012c392430d845a2b1202fc30d06e1001602f800484ff09fc00241f583ea001207dc0fb00090ebe267800480cf019c0024043808600121bcc37900090b861708004837306e4002430386060012176c2ed00090e1e1c3800486470c8c002401b8036001202cc05900090eb6326800487531f2c002407f80fe00121cec98500090e363398004870b18ec002429f853e00121bdc97f00090dbe465800482fb05f4002406180c200120c5c18b000907b60f6800483230644002436789fa00121b0c4fb0009063e0c78004834f069c002406b80d600121a9c50f00090d462888004835306a4002434389ee00121a0c50900090cce283800480730f0c0e982191562272c4c8803886571c5c41780030f6d0116022800483ab075412343238882260a0c6c18d00090c7e2c48a86863b16a445340f181e200120d1c5a7045e06d42de85bf09860f4c0d141498292001217dcafd0e650a162de8a8d0b7e272c18282d4850326fc1b48a51077a0a020ddc0010e31067e05d870080030004380408d850a0682000c6fb05f61c5c0f1800113d6008c00086fb05f61c5c0f188c901761c7435787030dfe094c002897f11962614438808d011e0cbc383836f0e1a224c1ee86750a2e091c2a583030e26137c4d4811d033e06ec07e42fb81760bea07bc8a90009008e2e384150e3a008c380405f844e23ac07b8361048e022c02f894c860f0aa40f542fb903a1c7215cc88b00090a5621a83f7063909f626e845a84cf172428e424d849a243a000c0010df10866141896b0a79000606180010e1906de2e681b7000902ee00280bb0e36008c2e681b78b8e17242838a42817706dc05d82188047099c011871b036e02ee11682310175099e011871b043304f4132826103b208fc37f84dd000a06dc022824e8047008c16c87128407143400240e383320e3a056c357071d008e011805b0e2d008e00283430a56127c0db83630d5e1c0c2e4864d09ba13f4067839f00461bfc2d6823f142a175428d80ad072e080c3838267052a153a056c343036e172427e864d019e16b411f85d707ba268c071827f0186086411586f8804706dc00285c909fa1934067835709ba171c295849f05f6008c3838397015a09fa011c1b7088a0ae401188e511e9) (ReplayFast.packedGroup 6 0x16c3dd40e786aa0e4409d807b021e0d7a008c0610021023650a80e7137e28d404641b9849607320dac04d030d06a6026806f03de0892079c18f06f203cc114406f809a01ba0cdc0bf01721b1a09bc18b03aa062207dc34301f5044628b830702ad03fe07f813680db03fc036401182220042099c133002104d609a801080c3018400840bf817e0042085c10b002102e605c801081e703cc00840ef81de00420c9c5cd0be501be2f4806e8317178403741898bca01ba0c3c5e300dd06162f3806e82fb0954037417b84ae01ba0bbc25900dd059612d806e82c70ff403741598a6601ba0abc1fd00dd05562f5806e829709ec037413b8b2e01ba095c59900dd043e1c98888820b29040eb408986fa0222080c23103e1014e2568052802f163c00b40fd8b260722078c5890ba503a61e68218818316340e540b78b260ef202ac269062d00860108054813316842ea4079810601e2048c2d706c902160bd800080ff061c000406780021eb2021c099002100c617b82f480530fd40374005882a01ba000c06700620004037800510621d4c02180310f2200a403f88330a3a064c4a782410022060c087826503b206a203fc031088a0b8a021c04300ce00c4000806f000b0ebc1298004808700040378029086a105441987910b4e064c19587c90daa16f427084e9008600440da8b270cee0cf40424043832620c43c885a70b7a13743a982df0086060a033c03103320004037827b00ce093403f858504a602dc14d8815012102de05b822680ff019c018807f060620ca03fc7910062019c0c9807e8123059c35a407f8b4e16f426e82b680cf00040378067012201fc419409180ce0004037803101220cac3a9819313f1024616682950565019e3a980310332019c041823280cf1fc441884b10656078c4b484dd04ce00a2018c70d106220ac000806f006220cc03385eb0051019e419800100de019c03fc4150051019e419832b00ce127c03f8001042a082c36a875303c629b409d80fc80ff26a43a940679066252c000806f005210543c886d50ea6127c47681e304c6153c2a58969047a08ec196818503861994353818102a900c641580310656019c3eb879080cf0ebc1b5832a809b094c037403180520004037843502420044018879100fe094c15f88d70f8e019c35a4031845a0984116882b0052000403784350f921b5411e823b15462a341e382d513961d4a000c0010b6614ac2e680290be614fc203804d018100063a988330b9a00040808105071607cc41980e90f22173400080f11056055c0808105071602441318a53048600c4070409189ce153c17c82fd075e004413180910205041641980290b9a04bc52141019066078c07140f185b220ca074c20b0ea61e4411f89a91066038e097832a8183058c3c8404d865600a421a806f00b620cc2d0804d09ba16f411880f0809b0cac014843500de02ec19583af0022016c41982310daa2c9c13280c1009a1fc2060c32b00b620cc014843500de0304415806f0f921b541d78100818316242d087c9065611140c984b9119e01642df83851226041414b864b04720e0a050c43500dd00360bc839705260d1425c8b1911e6003c006858311f901ee1fb806e80d72b6c008406580de218c575806511b101a6431807b00de2bac1a480fb0ace09740fe400180d200043dc406980d212b424d800109121edc0cc823280d3129c3d9800180de122429584b10936129c256800101821fdc3ea885300de05bc42b80a100d203a4429806f025602a4170832480d304ac3ea8b23039e00443cb82e100d2002c1a0806b13d9028603788570faa038c0a58407007e2c8c28b81cf002202840be8796829701bc095835704a20e5c19b858481d3073c3cb40e382560d5c42b825101c60e5c1a2833706ea052c15a85510839038e0958b2300ed0306037815900de14ac24d819904a200041b984b109120a743d282b3066200343d583570b0900fe2d08878805b016c3ff400180de14ac25684a7093612c400087f3107a20e4176830e800301bc295849b095a129c25880c1005a000416787a4800314ac24d8251095a0c0419d8003000100b6128806f02561fdc429805b072600fc07482c711ea00b417740c180de14ac24d84ad094e12c4071812b0fee214c42b8393007e01cc38982c702421a8c060801081c701bc0ac83550a56126c07141598a56061c19d4151877e1eea06cc0d915560a8a0a4c24505a904ae3d9817b10550466246849b0eb103d63a380030ea503ae1dd87a681ab087c3d740d18f72025604a874681871d843a386fb0006048406140cb852605e40a440c380ee1d4a055c06500dd023e0b2818b131501be3b1806f10da023c3de871d01a20dfc433408f80220c8438e406f85b201bc400876312321c72037c7bd10b205dc38e80d110ce1d8c037886d06fe01de061801080df21ac38e80d10ec6129c2e38a43072e17241d684dd06ce2ab41ab88f506ea09e4491839a808f08bc4584033845e21d2008c73d0e4a011c39f8033051a1cc40758737011e1acc00884e509d61be403b85a115861c7c05580cb0e46035411c824301ea0e441cb87330e562bf4201806f05e903d61468731073a0dd206ac28d0e62032c39180c501561c7c39e8725008e1cfc03b808f0b422b0c0758737002213ac27180330b161c9c3598a330bae)))) (q (q (ReplayFast.packedGroup 6 0x4a40e18a1f0cd21a7c04bc097014606041e4898681470144369811e812f129c1158a1d067a06844868a9f0e0a113c04b85fe813704ac06280a9009a16141ce80bd04ed022e034807702a101a601c80690116048400240978ad615dc072821c811700e4037806880ab041c20881d300aa29c2037c003031901a60528039000a1e8c068894f11021e141ee806500ce02a4095806f009a05ec2c2839d031206b40ab851c80cb0f2c20881d3123200d4074803d137e0c4201cc6fb0e361c0401c8005014a1c0c3578077079608c45938a8b03a609944e583c703b60b5408b87da80a7109c214814b0b0900e637d870100ce001405281510786014c34e84330dfe00e4118832880a7078c25183c30cb2139438c80e9110a10cc0e9898d020e02cc2a581470c26014c0de82d5081a04744d4405f80be245a01ac3d1021100ce0cd804b037d004607a86fa800b001405180050e8e1bec07a8011014a08c401980a10eba23fc13085a70472072c3a24033800a1d1c00882310df603d405286b700661d74055874504ca24940d8823d0a8a07a2019c53f00fa05343a2400b86ce281a002c035004a00cc04b801100160014050886500d20134062839d017a00ba005c0a500ca00d40128033012e00442e380b510ca039c420808b0222002c04d408b806a025c00880330b8e009405a808b10c902d62e3853f00fa01a608a879e80cb00d40c28868806b00cc04b8011014a0dfc01a80a10dd21f74118826504c2076c0f08239016a072c3cd4035802200cc04b806506fe04ac07d8125006a162c0ab8068806b00cc04b80a5002208c403284a706fe03ec092826503c2076c09580ff04c208e45458aa3030e145c0ab8429006a07ec23382d502e21dc2092c0a50fba1ba403e879b046e076c0f080b58b4e08c407f82610b7a08f42718a8b05a901f6095804d036a0314054822706f601f41ce802f0b0a02d412381af042103ee05282310e061abc38b80ab01fe1bfc4e5833d143a2a2c1094065802200cc1bf8aeb0022025c052886301ce20fc03284290116145c00580b70ff9022e0958069830e05dc0b2808b069203ec014812c80cb2bac431812b00ca055c0dc818702ca05dc14f8069011502ae095804d036a02a40ab839d0155044e3c386bf05a903fe1e98112812f00cc00880670006009407f803300ce000c0528011012e1c5c01280a1027601ec5938239031103fe1e8892f043d025e00180970049026e2e387fe812f08c41e8813880670184052801101360284019400b868a002c1cb841c8017088c1a2812501fe00a404b80fb02b2033c00583410625026e0528701002204cc03381410136039e03d80e706aa0e4418d817d019e049c21083e301fd05f60ac818a8137050405280110e0204cc033817d072e0d14111841d024a00a407f809b01f605640ab800b032e0b2a07dc0fb0572033a0bec701028724643d34141814a0044019c7b709ca1c04099806700661e1406280bd0d8e04d60c7804d044904ce1e8892f0f5e01ec09d87a30d8602bc3d38395125e1ebc06d836901922372077c22f0f09028e0c287608023004437d807701e901860c287ba804b008c38d4011814a06dc0eb818d06c6000c01187030d5e05440f88717002204cc09a808b035601f437f822d04c2099411e81e1028100460c180f301de05f414f80610692004405180b1004a050a0f8c3630006008c0a884e5128e1bfc0be813501e6004405881ef817e050a0ebc18503ae1eea0f5c58d094e23c4382808883af06dc0c68363039e04cc09a808b00fa07560258784839f060c0e0c0f3033506de0e0818d80ee019a0c2c0050b8d05f603e80ef011505ee026837a814b02943d9416f830a08940c481ef029502ae2c2818702b206b2052c18d046a05bc3cb80a90e2606dc09082310eb209944fc81d910a62c9c11c80a5039e16f2052c5a106de089409580a5015505be38981b7024208d40b78839072208c43ac89f913ce2464429807b12520ddc3fb416f836e08c43ac82350faa1b84132892503b6078411e8129144a0334300813f049d02ae050815702960b8405581870abe05ec0b740ef82f603ba03ec17d00f906de11a818d10ae016c07b8853049e1d644fc89a9045608e41ce8796831b01dc11a40f782aa03da077c0ef044d05be15c808a823312e4149838481db085c0c582b280fb0634112405585ee015202dc11902de016c03e830901da24640cf40ed924a1e2a03ec05b01da02140db80c501520eb415081d50eba171c522807d017a050c1cd874d0eb224dc3aa41d5825e03b20dbc05b01da05bc2e489a9066602ec3fd416f80b608e404281cb047e1e2c3a280bb923202ea08cc0770109016e076816f010a172426e83970a56016c12783b706e209e41cd8119124505be0db80ec80b7016c0b781cd8a7e05d652285c680b71d64042852b072e016c2e4899510a613740f1854b0a3e0cdc1c783b7049d03b60ba8857010a14ac0e682630e361d8403b89250f3e02a40ec8a1f01da073e26e809c839b08e411f879f03970e7412741818302114c22884c509dd05d60ba852a8003000c000418b80f604ec0c541c980b61d820e2c07b027608120dac12b0369070638c80030f71003e05080ab0296003a096c0a10256062a007c00f042d049e0968126804f0b2401382d0837f03cc3c2410f8f6e) (q (ReplayFast.packedGroup 6 0x2b40418011016a0544007832b00ce01e400182e513f102d6056815100ce022406883c300060b9457d896d04f2024a041c0ad00fe054403cc0ad006700cc033405b80b60122039c08b0335003e04481570106028405a834500e601e400740b5829602240ab80a101d902ce3b087ff01761eea056c06d011202b40b3832300a902b604480ac80db031401c405580da033c02a8052815f093c3a34039817a00e2002c3c1000902ae08c8004814f23f4002400d801a0012052c0cb0009023e0478004813f0ea40024097871a001201dc03b0009024e13e800481230b640024007800e0582046c179000901e603c800481130664002408381060012042c007034901ce049800480e3134c002405980b20012037c8cf000901b614c800480d30e1400240658fa60012031c007055d017e22c800480bb12e4002405b852e001202ac3530009014e22d80048093117400240378876001201ac241000900be1498004804f00a41ab810c804304843db800982420f2c49387a6800f1114002c00501ae00240038005004e2c8c02d4009800e001400487bb039a1edc004801b825e1eea004c005033e1d1c0528007004e0f2c01080090035009e004818c8043001457c80a4801300141b1808500121eec0718005000e14fc0048363010a05d43dd4009801216cc0028363010a001c05280d10f4601940cf400986c600ba003c005000e02143dc800700ce00840048005000e02140e04009800a001c04281d5000a001c0428027033e008408787bb0012171c02184170832106c05f83150b9213740ef82a500aa09440b489190f4e0b2c169829103ee03642c283d90412074413a4027800a001c0134021800e00140428747000a067c0038067014a0214010810f137e127c51487bb0d861e8c2c480350416172426e81df0e0a2a841cf8283006e162453682f1063a0bfa01bc6c30f462a04480854b03ba0b7201ac005033e019c052849f1452021436187a30b121e140468a15146a038406d815302e609b44fd82808043001c00280850e8e001c03383d1000a021436187a30b1202942538035125e25f419587af09c613ac51480af13720b141b687a704de071c17f82790cda24f40384007800a035c03b800500be008401b8391033e01240028589014a16cc11889e7164e272c51e80ff15462a2c4f0824300c60bcc0d080cd000e18845954049800a00dc1cb8069033d00de010805f000a029400a80370462279c593813d154603fc54589cb147a099412184dd03b2011408940378042017c002819f0b12029401b801500a6129c3d186c30f6e01740248785154603fc545806d00de26fc51a82d480df16241228529013101b63db86c30f4616842c48073056a27a43d7851707da02644df814880bb005406280a5015201740c7837104f20e6c214844d09ba01140d381ed00d900de0108005033e00dc03489e70cad01a60a1802080a701dc02f80a5000a16840108053072e23fc0cf82310285014e052802100be139400285a111fe014c06280a900aa0e6c048405f800a016c3dd810f0042031405e86c7076e17241cd84dd00a901761738378806f031404880a9031e00da02ac0a5094e001428f88f102da2aca01bc37100be0ab40d3402d805a1fea010c005014a00843a3805b09ca00dc09e405380ee012611880ee804300843a34037846201da010c021000a168403b823104ca279c12785bd03b200dc3a24039849e1b1a01bc4dd008900be0028027810a1d1a010c00500b6043a00dc4a703ce22041e58047144a24644df80db09da015427583390d061864318805d0206029c1d340138b4e1bfa005c0f30115001600d800501561d7c07a8039014a03dc03b875d041a21c42e487470ebe03dc3ae80f50256000c3a484dd001623b41cf835700a61614226824f01c204fc14480210576162c009400b86a2002a00dc0ab003600e42d98005014a009c0a7800300ce03dc03b87dd075a04ac01b879b018a05ec09a804d005e29e407c8226806f27841158a1d147e249413289cb038608e450f866b0d3e025a013c0ab000a006c05284a70072009c4d481e304ca22140248a6d0456172426e88ed006d0126055806f004f006c0558005014a129c01c802700ee01243d785c909ba077c0b180690852113413c88f50726050a034c7af06321e9c028832f1216299406f854f0366046c0f287ea8093129c4388a2506c61b0c1dc80cd04de172426e8705089a24642fd40278f46006c0558005014a129c033802710e2246400f83c513a627f406d87a70f5e10341a6856d019213b41ee80c70091009e01c801b004e073c2e481df02c60d6c08583b2804f029401c80ab0036001403386c3094e14fc1cc87af00d205fc07e81970f4e001429f81cf075a009c04f834a80d3019c1a7858d0d861e8c2538a29167a09ac2e484dd0e0a01a40ee81e5143e27fc4e1860303d501a61a7854b0a9e0cbc19a808908120f9c4dc820e803700e400d80690b8d006e05587b90006019c01c812b00ee02cc2e4836700360d5c2c281ad026a04543ce40b38f72000c03385c900360d5c1cd824e815700e4051c12b0375022e05c81ee80d305544314039800a030c045806900721eec0518150812f129c5128003012d028e0958869000a02942538a2500061f94378809b0f3e08ac492833d13f209944e58a1d0472) (ReplayFast.packedGroup 5 0x1e1478005801200340308003002200140338017001214fc006856f134a003c3c280d50afe01ec0d44005800600243dc8011092614fc2c58701001a0d8c3a3801502b61e9c04081c500a2016404f87af058229fc4db82a904f20bdc1cf835700520ecc0ce805f000e02c400e8004802f002400680170f7601dc0194017913a171a004c0030f720044249858b0e021e8c006800900ce005c00f8871078a249c4fe80db00ea05ac206401781220342004c00d0e02004403b853f012214743dd8009129e2204017878507ba00ec0b782010006003409b401180221edc3dc87010f4600343a3801700ce006408780a1134a15bc06a8785027601ec02681888033000c2c5849b123200b200bc7b700f21c02008c00d029e1edc03b802b02a100360018011001a035c0cf80170002024400c801b0ec202cc0f1802f139e01bc01d879f011a0e5c05480a707b5006e001800d0022005c0cf800100321684560823104ca08fc2de81d903c61d1426e8045015d006604888650b4208c413285bd04c2076426e823f0f3603140228038802f0044006819f0f461b0c3db87470032019c00b809102a1005e00180d700ca005c0f3401980061edc04887bb0b42006450183dd003600561cb80a50029006e00180d709261b0c2c7815b0f4e0a2c02787ae8033000c3db851f007e008402087ae8023000c00680d70b1e01dc033807f06561b0c28f8493012205440c985a1013203c411c83dd00b6004404a804b00e61e14480808f032a01ac049804300320c2c1d5400d8006067c06b858f0a7e0034033807f0f461b0c00d810f0b42004424d804907a203744df803d12fa0da40a280630aee14940788467013204740af82488093003403f853f0036043c015c067006a02e402d80bf0092012c039805300ae00ac3c2818f05ce025a016c3c5003e28944dc80d301b5006e006801b025e054200dc00d00fe019c0cf80d70b66004404a8919114603ac13c805d00d1003629f801b001a020c036802d017601c2036c083033e006c0068077006a08c44f3826503b201b407080450e8a01443c5401b810e006c05580910ffe02ec3b0401b8036021e0cf8083024201da041c19f00f31d1c055814280e307243ae404f8006014428f81fb055229fc038804f033a07e417540718006021c2bb80b680df000c249851f0b1607ec4f080170a99019600183d10b42272418f897d023a138427489a50209010605e839306aa031401783cb08220c9c4a480e1027601044be82cb09ba01c4139405b817200dc05f8276809300d402e806f0092016c1384003812202b40a88003015a0224033800f87a22a9403282e88007))) (q (q (ReplayFast.packedGroup 3 0x1c03b800d002a024400487ff0de2056c0e288410ec200443cf822b000627e402882a90932099450e81e1147e0b0401882c28023003404d400980060034003801502b607140028077164e278411c800f00222464001823115161d243a28755067a011c4a3810107a60022008c00305620014118858b04ca2c9c0d88a8b13c200343df874d0f161fcc1bf8a2503c20cf402380cd034604a41e9860102460574233400f83960012004c0c100c5001e003800500ee024438d82e50796253c2e082650dfe13740ec809c800f01dc00281210122001c09887fe800f024403b800502420034055851d10ca001c115807d0f3d) (ReplayFast.packedGroup 2 0x14000800d000e028c0a84007800e001400180010012002c37d808b0306023c0214009800a00042d982e505d2019a003c005000600042d982e500ce0f0c4cf4003800600240038025000a162c03b80150e0e126437d800d02b6071438782a900460b94545870304c227e411c8085001e004a004c003000a)) (q (ReplayFast.packedGroup 1 0x4004812b006a002c01b802700aa05640c8400b800a000c38c824f0001002600180050e320004008879d012221a44a78076800f27e443140038006) (ReplayFast.packedGroup 0 0x18005012221a4278875f000e00340018719000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460311 : (runProg 6 (evenMask 217) (s2460311,get4 s2460311 0) p2460311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h22 h44 h58 h64 h74 h90 h91 h92 h94 h110 h122 h125 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460311 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4113,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 (R u91 Z1374 91) 92),Z2427,Z3321⟩,⟨(R u71 Z327 71),Z1727,Z2643,Z3689⟩,⟨(R (R (R Z673 u10 10) u16 16) u142 142),(R u37 Z1911 37),Z2791,(R (R Z3945 u76 76) u96 96)⟩,⟨Z1023,Z2200,(R u121 Z2937 121),(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4129,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1487,(R Z2484 u110 110),Z3385⟩,⟨(R u71 Z370 71),Z1761,Z2659,Z3820⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1997 71) 101),Z2813,(R Z3961 u22 22)⟩,⟨(R (R Z1123 u82 82) u94 94),(R u37 Z2278 37),(R u57 Z3106 57),Z4064⟩⟩,⟨⟨⟨Z141,Z4145,Z141,Z141⟩,Z1562,(R u121 Z2532 121),Z3519⟩,⟨(R u74 Z484 74),(R (R Z1842 u44 44) u164 164),Z2700,Z3908⟩,⟨(R u1 Z814 1),Z2052,Z2862,Z3979⟩,⟨(R Z1151 u151 151),Z2340,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4080⟩⟩,⟨⟨⟨Z287,Z4161,Z287,Z287⟩,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2606,Z3612⟩,⟨(R (R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),Z2755,Z3927⟩,⟨(R Z938 u27 27),Z2112,Z2908,(R Z3997 u84 84)⟩,⟨Z1199,Z2385,(R Z3258 u125 125),(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 (R Z1393 u89 89) 91),Z2437,Z3325⟩,⟨(R u71 Z332 71),Z1735,Z2647,Z3742⟩,⟨(R (R (R Z678 u10 10) u16 16) u142 142),(R u37 Z1915 37),Z2795,(R Z3949 u76 76)⟩,⟨(R (R Z1046 u5 5) u22 22),Z2219,(R u57 Z3000 57),Z4052⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4133,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2490 57),Z3424⟩,⟨(R u1 Z401 1),Z1773,Z2663,Z3854⟩,⟨(R u71 Z745 71),Z2022,Z2824,Z3967⟩,⟨(R (R Z1128 u82 82) u94 94),(R u37 Z2294 37),(R u57 Z3116 57),(R Z4068 u96 96)⟩⟩,⟨⟨⟨Z156,Z4149,Z156,Z156⟩,(R Z1574 u27 27),Z2551,Z3555⟩,⟨Z493,Z1865,(R u37 Z2712 37),Z3913⟩,⟨(R Z833 u145 145),Z2057,(R (R Z2880 u64 64) u184 184),(R Z3985 u84 84)⟩,⟨(R u71 Z1165 71),Z2344,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),Z4085⟩⟩,⟨⟨⟨Z292,(R Z4165 u124 124),Z292,Z292⟩,(R u37 (R u1 Z1666 1) 37),(R Z2618 u179 179),Z3635⟩,⟨Z618,(R u101 Z1892 101),Z2767,Z3931⟩,⟨(R u91 Z961 91),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z2919 57),(R Z4003 u22 22)⟩,⟨(R Z1205 u22 22),Z2392,(R Z3263 u125 125),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1451,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3352⟩,⟨(R u7 Z340 7),Z1751,Z2651,Z3753⟩,⟨(R (R Z702 u94 94) u110 110),(R u101 Z1941 101),Z2799,(R Z3953 u76 76)⟩,⟨Z1056,Z2250,(R u57 Z3011 57),Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4137 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1516,(R u57 Z2503 57),Z3443⟩,⟨(R u74 (R u65 Z418 65) 74),Z1799,Z2667,(R Z3896 u76 76)⟩,⟨Z754,Z2029,Z2833,Z3971⟩,⟨(R u7 Z1137 7),(R u101 Z2320 101),(R u57 Z3124 57),(R Z4072 u96 96)⟩⟩,⟨⟨⟨Z161,Z4153,Z161,Z161⟩,(R u91 Z1591 91),(R (R Z2565 u58 58) u178 178),Z3601⟩,⟨(R Z518 u27 27),Z1869,(R u101 Z2732 101),Z3919⟩,⟨(R (R Z859 u82 82) u89 89),(R u57 Z2070 57),Z2887,(R Z3989 u84 84)⟩,⟨(R u71 Z1172 71),Z2348,Z3231,Z4089⟩⟩,⟨⟨(R u7 Z306 7),(R u101 (R u65 Z1692 65) 101),Z2624,Z3647⟩,⟨Z631,(R u101 Z1901 101),(R Z2778 u22 22),Z3935⟩,⟨Z976,(R (R Z2164 u110 110) u122 122),(R u57 Z2923 57),(R Z4007 u22 22)⟩,⟨(R (R Z1230 u84 84) u96 96),Z2408,Z3304,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4125,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1470 u157 157),Z2480,Z3373⟩,⟨(R u71 Z364 71),Z1755,Z2655,Z3769⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1971 7) 37),Z2807,(R (R Z3957 u76 76) u124 124)⟩,⟨(R Z1072 u69 69),(R (R Z2272 u76 76) u124 124),(R u121 (R u91 Z3038 91) 121),Z4060⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4141,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1553,(R u121 Z2519 121),Z3489⟩,⟨(R u90 (R u74 Z472 74) 90),Z1818,Z2685,(R Z3900 u84 84)⟩,⟨(R (R Z807 u76 76) u96 96),Z2034,Z2843,Z3975⟩,⟨(R u7 Z1145 7),Z2333,Z3178,(R (R Z4076 u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4157,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u91 Z1597 91),(R (R Z2591 u82 82) u122 122),Z3608⟩,⟨(R Z541 u76 76),(R u37 Z1879 37),(R u101 Z2745 101),Z3923⟩,⟨Z917,(R u121 Z2100 121),Z2896,(R Z3993 u84 84)⟩,⟨Z1182,Z2353,(R (R Z3235 u64 64) u191 191),Z4093⟩⟩,⟨⟨(R u71 Z319 71),Z1712,Z2636,Z3665⟩,⟨Z644,(R u37 Z1907 37),Z2784,(R Z3939 u76 76)⟩,⟨(R (R Z992 u28 28) u148 148),(R (R Z2193 u44 44) u171 171),(R u57 Z2927 57),(R Z4011 u22 22)⟩,⟨(R u57 Z1254 57),Z2415,(R (R Z3316 u96 96) u124 124),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4114,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 (R u91 Z1375 91) 92),Z2430,Z3322⟩,⟨(R u71 Z328 71),Z1729,Z2644,Z3690⟩,⟨(R (R (R Z674 u10 10) u16 16) u142 142),(R u37 Z1912 37),Z2792,(R Z3946 u76 76)⟩,⟨Z1034,Z2209,(R u121 Z2942 121),(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4130,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1494 u89 89) u94 94),(R Z2485 u110 110),Z3386⟩,⟨Z386,Z1762,Z2660,Z3823⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1999 71) 101),Z2815,Z3964⟩,⟨(R (R Z1124 u82 82) u94 94),(R u37 Z2281 37),(R u57 Z3110 57),(R Z4065 u96 96)⟩⟩,⟨⟨⟨Z152,Z4146,Z152,Z152⟩,Z1563,Z2537,Z3524⟩,⟨(R u90 (R u74 Z485 74) 90),(R (R Z1843 u44 44) u164 164),(R u37 Z2703 37),(R Z3909 u96 96)⟩,⟨(R u1 Z817 1),Z2053,Z2863,(R (R Z3980 u22 22) u84 84)⟩,⟨(R u71 Z1158 71),Z2341,(R (R (R Z3205 u110 110) u122 122) u125 125),Z4082⟩⟩,⟨⟨⟨Z288,(R Z4162 u124 124),Z288,Z288⟩,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2607,Z3613⟩,⟨Z599,(R u101 Z1889 101),Z2758,Z3928⟩,⟨(R Z943 u27 27),Z2117,Z2909,(R Z3998 u84 84)⟩,⟨Z1200,Z2386,(R Z3259 u125 125),(R Z4098 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1447,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u71 (R Z333 u69 69) 71),Z1737,Z2648,Z3743⟩,⟨(R u74 Z679 74),(R u101 Z1932 101),Z2796,(R Z3950 u76 76)⟩,⟨Z1050,Z2220,(R u57 Z3001 57),Z4053⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1503,(R u57 Z2493 57),Z3425⟩,⟨(R u1 Z402 1),Z1787,Z2664,Z3866⟩,⟨(R u71 Z746 71),Z2023,Z2829,Z3968⟩,⟨Z1129,(R Z2299 u173 173),(R u57 Z3117 57),(R Z4069 u96 96)⟩⟩,⟨⟨⟨Z158,(R Z4150 u124 124),Z158,Z158⟩,(R Z1578 u27 27),Z2560,Z3559⟩,⟨Z494,Z1866,(R u37 Z2716 37),Z3914⟩,⟨(R u65 Z849 65),Z2061,(R (R Z2881 u64 64) u184 184),(R Z3986 u84 84)⟩,⟨(R u71 Z1167 71),Z2345,(R (R (R Z3210 u94 94) u110 110) u122 122),Z4086⟩⟩,⟨⟨⟨Z293,(R Z4166 u124 124),Z293,Z293⟩,(R u37 (R u1 Z1672 1) 37),(R Z2619 u179 179),Z3641⟩,⟨(R Z621 u5 5),(R u101 Z1895 101),Z2770,Z3932⟩,⟨(R Z966 u84 84),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z2920 57),(R Z4004 u22 22)⟩,⟨Z1212,Z2394,Z3292,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1459,Z2467,Z3353⟩,⟨(R u7 Z341 7),Z1752,Z2652,Z3754⟩,⟨Z705,(R Z1957 u110 110),Z2800,(R Z3954 u76 76)⟩,⟨Z1058,Z2251,(R u57 Z3013 57),Z4057⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4138,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1521 u22 22) u26 26),(R u57 Z2506 57),Z3446⟩,⟨(R u74 (R u65 Z422 65) 74),Z1813,Z2674,Z3897⟩,⟨Z788,Z2030,Z2834,Z3972⟩,⟨(R u7 Z1139 7),(R (R Z2325 u110 110) u125 125),Z3158,(R Z4073 u96 96)⟩⟩,⟨⟨⟨Z163,Z4154,Z163,Z163⟩,(R u91 Z1592 91),(R (R Z2567 u58 58) u178 178),Z3602⟩,⟨(R Z519 u27 27),Z1870,(R u101 Z2736 101),Z3920⟩,⟨Z868,(R u57 Z2074 57),Z2890,(R Z3990 u84 84)⟩,⟨(R u71 Z1174 71),Z2349,(R (R Z3232 u64 64) u191 191),Z4090⟩⟩,⟨⟨(R u7 Z315 7),(R u101 (R u65 Z1698 65) 101),Z2627,Z3651⟩,⟨Z635,(R u101 (R Z1904 u69 69) 101),Z2780,Z3936⟩,⟨Z982,Z2170,(R u57 Z2924 57),(R Z4008 u22 22)⟩,⟨(R (R Z1233 u84 84) u96 96),Z2409,(R (R Z3312 u96 96) u124 124),Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4126 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1471 u157 157),Z2481,Z3380⟩,⟨(R u71 Z365 71),Z1757,Z2656,Z3810⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1973 7) 37),Z2808,(R Z3958 u76 76)⟩,⟨(R Z1075 u69 69),(R (R Z2273 u76 76) u124 124),(R u121 Z3039 121),Z4061⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4142,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1555,(R u121 Z2523 121),Z3500⟩,⟨(R u74 Z473 74),Z1822,(R (R Z2695 u84 84) u124 124),(R Z3901 u22 22)⟩,⟨(R (R Z809 u76 76) u96 96),Z2035,Z2855,Z3976⟩,⟨(R u7 Z1146 7),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4077 u96 96)⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,(R u91 Z1598 91),(R (R Z2592 u82 82) u122 122),Z3609⟩,⟨(R (R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44) u140 140),(R u37 Z1880 37),(R Z2748 u125 125),Z3924⟩,⟨Z918,(R u121 Z2102 121),Z2903,(R Z3994 u84 84)⟩,⟨Z1187,Z2354,(R (R Z3236 u64 64) u191 191),Z4094⟩⟩,⟨⟨(R u71 Z320 71),Z1723,Z2639,Z3666⟩,⟨(R Z647 u69 69),(R u37 Z1908 37),Z2786,(R (R Z3940 u76 76) u84 84)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2194 u44 44) u171 171),(R u57 Z2928 57),(R Z4012 u22 22)⟩,⟨(R (R Z1256 u26 26) u27 27),Z2418,Z3317,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4115,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 (R u91 Z1376 91) 92),Z2432,Z3323⟩,⟨(R u71 Z330 71),Z1732,Z2645,Z3691⟩,⟨(R (R (R Z675 u10 10) u16 16) u142 142),(R u37 Z1913 37),Z2793,(R Z3947 u76 76)⟩,⟨Z1041,Z2217,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4131,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2487 u110 110),Z3388⟩,⟨Z387,Z1763,Z2661,Z3824⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z2000 71) 101),Z2817,(R Z3965 u96 96)⟩,⟨(R Z1126 u94 94),(R u37 Z2285 37),(R u57 Z3111 57),(R Z4066 u96 96)⟩⟩,⟨⟨⟨Z153,Z4147,Z153,Z153⟩,Z1568,Z2541,Z3545⟩,⟨(R u90 (R u74 Z486 74) 90),(R (R Z1844 u44 44) u164 164),(R u37 Z2706 37),(R Z3910 u96 96)⟩,⟨(R u1 Z821 1),Z2054,Z2869,(R Z3983 u84 84)⟩,⟨(R u71 Z1161 71),Z2342,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4083⟩⟩,⟨⟨⟨Z289,Z4163,Z289,Z289⟩,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R Z2615 u179 179),Z3632⟩,⟨Z605,(R u101 Z1890 101),Z2764,Z3929⟩,⟨(R u91 Z954 91),Z2122,Z2910,(R Z4001 u22 22)⟩,⟨Z1201,Z2388,(R Z3260 u125 125),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1448,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3328⟩,⟨Z334,Z1749,Z2649,Z3746⟩,⟨(R u74 Z683 74),(R u101 Z1937 101),Z2797,(R Z3951 u76 76)⟩,⟨Z1051,Z2221,(R u57 Z3002 57),Z4054⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4135,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1504,(R u57 Z2497 57),Z3427⟩,⟨(R (R Z410 u10 10) u137 137),Z1788,Z2665,Z3868⟩,⟨(R u71 Z749 71),Z2025,Z2830,Z3969⟩,⟨(R u7 Z1132 7),(R u101 Z2313 101),(R u57 Z3118 57),(R Z4070 u96 96)⟩⟩,⟨⟨⟨Z159,Z4151,Z159,Z159⟩,(R Z1579 u27 27),(R (R Z2562 u58 58) u178 178),Z3598⟩,⟨Z497,Z1867,(R u37 Z2719 37),Z3916⟩,⟨(R u65 Z853 65),Z2064,(R (R Z2884 u64 64) u184 184),(R Z3987 u84 84)⟩,⟨(R u71 Z1169 71),Z2346,Z3211,Z4087⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4167,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2621,Z3644⟩,⟨(R Z625 u5 5),(R u101 Z1896 101),(R Z2776 u22 22),(R Z3933 u124 124)⟩,⟨Z971,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z2921 57),(R Z4005 u22 22)⟩,⟨Z1224,Z2401,Z3293,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1468 u157 157),Z2469,Z3359⟩,⟨(R u7 Z344 7),Z1753,Z2653,Z3756⟩,⟨(R u7 Z716 7),Z1958,Z2804,(R Z3955 u76 76)⟩,⟨Z1060,Z2254,(R u121 Z3036 121),Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4139,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1525 u22 22) u26 26),Z2511,Z3449⟩,⟨(R u65 Z424 65),Z1814,Z2676,Z3898⟩,⟨Z799,Z2031,Z2837,Z3973⟩,⟨(R u7 Z1141 7),Z2330,Z3166,(R Z4074 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4155 u124 124),Z164,Z164⟩,Z1594,(R Z2588 u122 122),Z3603⟩,⟨(R u91 Z535 91),(R u37 Z1873 37),(R u101 Z2738 101),Z3921⟩,⟨Z880,(R u121 Z2093 121),Z2893,(R Z3991 u84 84)⟩,⟨(R u71 Z1175 71),Z2350,(R (R Z3233 u64 64) u191 191),Z4091⟩⟩,⟨⟨(R u7 Z316 7),(R u101 (R u65 Z1703 65) 101),Z2632,Z3661⟩,⟨Z637,Z1905,Z2781,Z3937⟩,⟨Z989,Z2188,(R u57 Z2925 57),(R Z4009 u22 22)⟩,⟨(R (R Z1234 u84 84) u96 96),Z2411,(R (R Z3313 u96 96) u124 124),Z4107⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4127 u124 124),Z35,Z35⟩,(R Z1472 u157 157),(R Z2482 u110 110),Z3382⟩,⟨(R u71 Z368 71),Z1758,Z2657,Z3816⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1974 7) 37),Z2810,(R Z3959 u76 76)⟩,⟨Z1105,(R (R Z2275 u76 76) u124 124),(R u121 (R u91 Z3040 91) 121),(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4143,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1556,(R u121 Z2525 121),Z3501⟩,⟨(R u90 (R u74 Z476 74) 90),Z1831,(R (R Z2697 u84 84) u124 124),(R Z3902 u22 22)⟩,⟨(R (R Z810 u76 76) u96 96),Z2049,Z2858,(R Z3977 u124 124)⟩,⟨(R u7 Z1148 7),Z2336,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z4159 u124 124),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1608,(R (R Z2593 u82 82) u122 122),Z3610⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u37 Z1883 37),Z2753,Z3925⟩,⟨Z921,(R u121 Z2106 121),Z2906,(R Z3995 u84 84)⟩,⟨Z1189,Z2382,Z3245,Z4095⟩⟩,⟨⟨(R u71 Z321 71),Z1724,Z2641,Z3668⟩,⟨(R Z651 u69 69),(R u37 Z1909 37),Z2788,(R (R Z3941 u22 22) u76 76)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2195 u44 44) u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4013 u22 22)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2420,Z3318,(R Z4111 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u92 (R u91 Z1377 91) 92),Z2435,Z3324⟩,⟨(R u71 Z331 71),Z1734,Z2646,Z3696⟩,⟨(R (R Z676 u16 16) u142 142),(R u37 Z1914 37),Z2794,(R Z3948 u76 76)⟩,⟨(R (R Z1044 u5 5) u22 22),Z2218,Z2999,Z4051⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2488,Z3390⟩,⟨(R u1 Z398 1),Z1765,Z2662,Z3825⟩,⟨(R u71 Z742 71),Z2011,Z2821,Z3966⟩,⟨(R (R Z1127 u82 82) u94 94),(R u37 Z2291 37),(R u57 Z3112 57),(R Z4067 u96 96)⟩⟩,⟨⟨⟨Z155,Z4148,Z155,Z155⟩,Z1569,Z2547,Z3550⟩,⟨(R (R u74 Z488 74) u76 76),Z1864,(R u37 Z2710 37),Z3912⟩,⟨(R u1 Z823 1),Z2056,Z2875,(R (R Z3984 u84 84) u96 96)⟩,⟨(R u71 Z1163 71),Z2343,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),Z4084⟩⟩,⟨⟨⟨Z290,Z4164,Z290,Z290⟩,Z1659,(R Z2616 u179 179),Z3633⟩,⟨Z609,(R u101 Z1891 101),Z2765,Z3930⟩,⟨(R u91 Z958 91),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2911,(R (R Z4002 u22 22) u96 96)⟩,⟨Z1202,Z2389,(R Z3261 u125 125),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4120,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1450,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3351⟩,⟨(R u7 Z338 7),Z1750,Z2650,Z3752⟩,⟨(R u74 Z689 74),(R u101 Z1938 101),Z2798,(R Z3952 u76 76)⟩,⟨Z1054,Z2222,(R u57 Z3010 57),Z4055⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,Z1510,(R u57 Z2499 57),Z3430⟩,⟨(R u74 (R u65 Z415 65) 74),Z1791,Z2666,(R Z3895 u76 76)⟩,⟨(R u71 Z751 71),Z2028,Z2832,Z3970⟩,⟨(R u7 Z1135 7),(R u101 Z2317 101),(R u57 Z3123 57),(R Z4071 u96 96)⟩⟩,⟨⟨⟨Z160,Z4152,Z160,Z160⟩,(R u91 Z1590 91),(R (R Z2563 u58 58) u178 178),Z3599⟩,⟨Z500,Z1868,(R Z2722 u181 181),Z3918⟩,⟨(R u65 Z856 65),(R u57 Z2067 57),(R (R Z2885 u64 64) u184 184),(R Z3988 u84 84)⟩,⟨(R u71 Z1171 71),Z2347,Z3225,Z4088⟩⟩,⟨⟨(R u7 Z304 7),(R u37 (R u1 Z1678 1) 37),Z2623,Z3645⟩,⟨Z628,(R u101 Z1898 101),(R Z2777 u22 22),(R Z3934 u124 124)⟩,⟨Z973,(R u74 Z2152 74),(R u57 Z2922 57),(R Z4006 u22 22)⟩,⟨(R (R Z1229 u84 84) u96 96),Z2404,Z3298,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1469 u157 157),Z2471,Z3372⟩,⟨(R u71 Z362 71),Z1754,Z2654,Z3757⟩,⟨(R u7 Z719 7),(R u37 (R u7 Z1962 7) 37),Z2806,(R Z3956 u76 76)⟩,⟨Z1067,Z2260,(R u121 Z3037 121),Z4059⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4140,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1526 u22 22) u26 26),(R u121 Z2516 121),Z3488⟩,⟨(R u65 Z431 65),Z1817,Z2679,(R Z3899 u84 84)⟩,⟨(R (R Z805 u76 76) u96 96),Z2033,Z2841,Z3974⟩,⟨(R u7 Z1143 7),Z2332,Z3168,(R Z4075 u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4156,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1595,(R (R Z2589 u82 82) u122 122),Z3604⟩,⟨(R u91 Z538 91),(R u37 Z1875 37),(R u101 Z2742 101),Z3922⟩,⟨(R (R Z889 u22 22) u26 26),(R u121 Z2096 121),Z2894,(R Z3992 u84 84)⟩,⟨Z1177,Z2351,(R (R Z3234 u64 64) u191 191),Z4092⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1704 65) 101),Z2633,Z3663⟩,⟨Z641,(R u37 Z1906 37),Z2783,Z3938⟩,⟨(R (R Z991 u28 28) u148 148),(R (R Z2191 u44 44) u171 171),(R u57 Z2926 57),(R Z4010 u22 22)⟩,⟨(R u57 Z1253 57),Z2414,(R (R Z3315 u96 96) u124 124),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1473 u157 157),(R Z2483 u110 110),Z3384⟩,⟨(R u71 Z369 71),Z1760,Z2658,Z3817⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1988 71) 101),Z2811,(R Z3960 u84 84)⟩,⟨Z1112,Z2276,(R u121 (R u91 Z3041 91) 121),Z4063⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4144 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1557,(R u121 Z2529 121),Z3506⟩,⟨(R u90 (R u74 Z483 74) 90),(R (R Z1839 u44 44) u164 164),(R (R Z2698 u84 84) u124 124),Z3907⟩,⟨Z811,Z2051,Z2859,Z3978⟩,⟨(R u7 Z1149 7),Z2339,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4079⟩⟩,⟨⟨⟨Z285,Z4160,Z285,Z285⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2594,Z3611⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R u37 Z1885 37),Z2754,Z3926⟩,⟨Z924,(R u121 Z2109 121),Z2907,(R (R Z3996 u84 84) u124 124)⟩,⟨Z1191,Z2383,Z3257,Z4096⟩⟩,⟨⟨(R u71 Z322 71),Z1726,Z2642,Z3670⟩,⟨Z652,(R u37 Z1910 37),Z2790,(R Z3944 u76 76)⟩,⟨(R (R Z996 u28 28) u148 148),Z2198,(R u121 Z2936 121),(R (R Z4014 u22 22) u124 124)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2421,Z3319,Z4112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460311 ok2460311)
