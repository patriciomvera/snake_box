import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2480834 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033909306) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 22146793550) (lf 2023543)) (node (lf 112711552966797) (lf 59926672416805) (lf 5973401673) (lf 3211529)) (node (lf 47832447000599) (lf 12282388643) (lf 486445941139210276) (lf 3211631)) (node (lf 1318945) (lf 35738356244527) (lf 130307900350637) (lf 13423050824))) (node (node (node (lf 2483134469) (lf 14362894422) (lf 2483134469) (lf 2483134469)) (lf 96218610196643) (lf 663631) (lf 16577650871)) (node (lf 1695919) (lf 11879702699) (lf 123159866572952) (lf 3277083)) (node (lf 1253401) (lf 34638307581975) (lf 4353927054535982366758) (lf 12080701492)) (node (lf 123705863905425) (lf 96114251522628260181950494) (lf 140203773485287) (lf 13892911144))) (node (node (node (lf 581639) (lf 15301640271) (lf 581639) (lf 581639)) (lf 57727649128485) (lf 123709085524113) (lf 2089087)) (node (lf 1204243) (lf 97318524526761) (lf 140202699579551) (lf 3178801)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 57731273269289) (lf 14362402902)) (node (lf 11476983971) (lf 6778560517) (lf 1071986469257216176) (lf 125355869110316))) (node (node (lf 92919001325701) (lf 32438613270563) (lf 1761367) (lf 17249067233)) (node (lf 1677893637) (lf 7084346957107568115856) (lf 6778806307) (lf 3195211)) (node (lf 720662262378037388) (lf 1126002723126591642) (lf 7449976939) (lf 13087473688)) (node (lf 29140078338053) (lf 8486430125394151096454) (lf 2007267) (lf 105565330604086)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 1794255) (lf 974903)) (node (lf 647185) (lf 486415151055273996) (lf 48934106505241) (lf 3211535)) (node (lf 84023517546408279781031942) (lf 1482805) (lf 8707908163813707907236) (lf 3252619)) (node (lf 1297071879269629968) (lf 35738356211743) (lf 130307497500845) (lf 1835164))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 1712335) (lf 1007675)) (node (lf 2214731785) (lf 16040452267) (lf 1826911) (lf 3277089)) (node (lf 396334361072549908) (lf 531454995955236886) (lf 9076870068535266394310) (lf 12483354682)) (node (lf 1335331) (lf 4362584096) (lf 16040960209) (lf 126455112319016))) (node (node (node (lf 1630343) (lf 17046683727) (lf 1630343) (lf 1630343)) (lf 468400752277372936) (lf 712787) (lf 572024230805094494)) (node (lf 5570207763) (lf 11879702697) (lf 123710025113761) (lf 3211583)) (node (lf 1269787) (lf 106115288703145) (lf 15638257893) (lf 15301927012)) (node (lf 24741763391523) (lf 125907571875973) (lf 1007735) (lf 102266661453876))) (node (node (lf 110511187435657) (lf 96218878664867) (lf 4353854988144777773126) (lf 141304291655872)) (node (lf 86321931657363) (lf 3557187619) (lf 15504023779) (lf 3342667)) (node (lf 6375612447) (lf 12550840493) (lf 7449960491) (lf 117657945423896)) (node (lf 88253503491431971867082756) (lf 3837319128084159971396) (lf 2023651) (lf 13893025846)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 1925339) (lf 7986798679)) (node (lf 9961593105864873607174) (lf 3288719399) (lf 729113) (lf 3326223)) (node (lf 100615985504407) (lf 29140413874196) (lf 1892455) (lf 10201653272)) (node (lf 123705863954585) (lf 34638576148527) (lf 69826438291503) (lf 94569274638376))) (node (node (node (lf 11074183301) (lf 15034024008) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 1712209) (lf 17114816747)) (node (lf 5436088337) (lf 35737416622125) (lf 123710025195735) (lf 3309861)) (node (lf 88520954929301) (lf 828762948696850582) (lf 9076870068535266164902) (lf 1597575)) (node (lf 6644080675) (lf 1614019) (lf 17248936113) (lf 102266124582956))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 101716168335497) (lf 14430134419) (lf 572022031244836926)) (node (lf 10403111059) (lf 11879686313) (lf 1013431976446263456) (lf 3178821)) (node (lf 102814874558611) (lf 864792845495992488) (lf 15638257833) (lf 17046757502)) (node (lf 55528357404707) (lf 1026932878448541828) (lf 1007715) (lf 12080242740))) (node (node (lf 7379454313395251101828) (lf 102816082649251) (lf 122609976533143) (lf 3227907)) (node (lf 99516339658901) (lf 3691405331) (lf 15504007331) (lf 3211615)) (node (lf 6375596055) (lf 12953493661) (lf 9224444023324234498218) (lf 139648178307096)) (node (lf 99517145063587) (lf 114912455614601) (lf 2056403) (lf 126456051843126)))) (node (node (node (node (lf 873787397950718084) (lf 139650862661696) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628003282983) (lf 15906480325) (lf 17114783959)) (node (lf 1695889) (lf 7449468971) (lf 119311441666201) (lf 3277079)) (node (lf 118209782145171) (lf 12416622757) (lf 61029808136231) (lf 11275395112)) (node (lf 123705863938201) (lf 69823216705567) (lf 17114718443) (lf 105564391079976))) (node (node (node (lf 1105927) (lf 14362001487) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 114912724066449) (lf 16846119099)) (node (lf 11879456905) (lf 35737416605713) (lf 123710025162911) (lf 3326247)) (node (lf 119307280507017) (lf 1107986675685179542) (lf 57731273498697) (lf 1695751)) (node (lf 3615787041520735256611) (lf 1613893) (lf 17248886961) (lf 11543371820))) (node (node (node (lf 79790579942186610048679940) (lf 17047486590) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560081976655523119240) (lf 679957) (lf 1153061709118619870)) (node (lf 29138736029715) (lf 106114751733905) (lf 1153045214162190496) (lf 3227975)) (node (lf 981886983952629915) (lf 549473243359494186) (lf 128108474212521) (lf 98966247473176)) (node (lf 55528357437477) (lf 12027736546106405347334) (lf 679987) (lf 125356405981236))) (node (node (lf 112710479126669) (lf 1417261) (lf 9076770979996205891734) (lf 3293443)) (node (lf 1237015) (lf 12550840499) (lf 59930162274341) (lf 3342687)) (node (lf 10671579287) (lf 105565599989916) (lf 7315693613) (lf 12215091254)) (node (lf 125906229436579) (lf 8560262138234951729288) (lf 1728691) (lf 109963645616186))))) (node (node (node (node (node (lf 286725) (lf 125356808634426) (lf 286725) (lf 286725)) (lf 125906229469349) (lf 1695949) (lf 1040503)) (node (lf 918828891648401540) (lf 216197523944275980) (lf 729175) (lf 3178765)) (node (lf 47832446984211) (lf 12282388627) (lf 130307497435301) (lf 3244399)) (node (lf 35736342749209) (lf 35738356244511) (lf 15906676941) (lf 1278031))) (node (node (node (lf 2483200005) (lf 1835203) (lf 2483200005) (lf 2483200005)) (lf 100616656707747) (lf 647239) (lf 2056315)) (node (lf 927837191354318982) (lf 11879702695) (lf 14967070931) (lf 3326235)) (node (lf 18143619768341) (lf 279253416822489110) (lf 4353927053985891008550) (lf 12214255623)) (node (lf 123708011454617) (lf 1581121) (lf 140203773452463) (lf 117659019165736))) (node (node (node (lf 1122439) (lf 15302516836) (lf 1122439) (lf 1122439)) (lf 216195324652584968) (lf 14027399313) (lf 69827243663423)) (node (lf 1543675923) (lf 106114751783085) (lf 8265145767599913156766) (lf 3260721)) (node (lf 7969822186296669536392) (lf 106115288719529) (lf 7047258185) (lf 1835015)) (node (lf 15235080355) (lf 1459221259681832964) (lf 1153052362329948336) (lf 126455380754476))) (node (node (lf 110511187370117) (lf 58827831877675) (lf 52232641470487) (lf 17249067201)) (node (lf 3556974613) (lf 1466419) (lf 7181492323) (lf 3244363)) (node (lf 2214846491) (lf 12953542837) (lf 7315742819) (lf 109961363914776)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 2007251) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 109964048269376) (lf 1335429) (lf 1335429)) (lf 125905692565637) (lf 1925327) (lf 8523800679)) (node (lf 253959) (lf 8707655931444491223180) (lf 5973401625) (lf 3244303)) (node (lf 87421443301523) (lf 29140480991253) (lf 9003056068993060733092) (lf 3187075)) (node (lf 88521357631641) (lf 69823350956087) (lf 1067481769849749676) (lf 15302099044))) (node (node (node (lf 13221568645) (lf 13422420040) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 1695943) (lf 8523833451)) (node (lf 3288473609) (lf 16040452263) (lf 69825364418591) (lf 3326241)) (node (lf 396330512580509704) (lf 531458844581478422) (lf 9076870068535266394278) (lf 12885426183)) (node (lf 2617548835) (lf 4362469408) (lf 16040960177) (lf 139649252048936))) (node (node (node (lf 1122313) (lf 17047347326) (lf 1122313) (lf 1122313)) (lf 468400752277356552) (lf 679955) (lf 572024230805094462)) (node (lf 1812127763) (lf 12953460911) (lf 141302345441489) (lf 3277119)) (node (lf 155033153003538) (lf 106115288703129) (lf 128108608659657) (lf 15435874311)) (node (lf 29139809902627) (lf 125907840311429) (lf 974947) (lf 105565196386356))) (node (node (lf 110512261177481) (lf 129204361732267) (lf 4353854988144777773078) (lf 3162371)) (node (lf 99516071190675) (lf 3557187603) (lf 15772459235) (lf 3178833)) (node (lf 2080595991) (lf 12550840477) (lf 7181459499) (lf 15033630744)) (node (lf 88255274378863047984037892) (lf 3837319124235667931144) (lf 2023635) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 15033958464) (lf 1335443) (lf 1335443)) (lf 30239321546787) (lf 1053962173398220994) (lf 7986798647)) (node (lf 1187975) (lf 4228259887) (lf 5973286937) (lf 3277077)) (node (lf 118208171548823) (lf 29140413874196) (lf 61029808365639) (lf 1277959)) (node (lf 123708011454623) (lf 34638576148511) (lf 13503516619794991923246) (lf 98967321215016))) (node (node (node (lf 13221666949) (lf 125357748158536) (lf 13221666949) (lf 13221666949)) (lf 6715398561535624495238) (lf 184723389923344) (lf 17114816731)) (node (lf 5436219409) (lf 35737416622121) (lf 140202833862875) (lf 3211559)) (node (lf 84122774184073) (lf 1107986675685277862) (lf 9076870067985174806694) (lf 13422362631)) (node (lf 2886000675) (lf 1630403) (lf 16040730801) (lf 105564659515436))) (node (node (node (lf 40133852274697) (lf 139652339056726) (lf 40133852274697) (lf 40133852274697)) (lf 128105521160359) (lf 14698569875) (lf 140204578824415)) (node (lf 14161207443) (lf 106114751766673) (lf 1153045214564909216) (lf 3227973)) (node (lf 120409073885339) (lf 864792845361676440) (lf 128108608430249) (lf 10470227992)) (node (lf 55528894275619) (lf 1630279) (lf 1007667) (lf 13893009460))) (node (node (lf 147335631970308) (lf 1053937981860438178) (lf 9076798002144061571270) (lf 3252619)) (node (lf 99516071190661) (lf 3959840803) (lf 8634112179769926238370) (lf 3244383)) (node (lf 6375858207) (lf 12953428125) (lf 1941613) (lf 11275567144)) (node (lf 125905424130211) (lf 8560262142083443769540) (lf 2056371) (lf 139650191573046)))) (node (node (node (node (lf 1089541) (lf 13423370312) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 13758931085) (lf 17114783927)) (node (lf 1302663) (lf 4228243495) (lf 123709622395033) (lf 3326231)) (node (lf 118209782210711) (lf 12148056213) (lf 4353927054535982596166) (lf 11543085063)) (node (lf 123705863938193) (lf 69823216672815) (lf 17114718439) (lf 13087604776))) (node (node (node (lf 73735) (lf 14362992726) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 15101206733) (lf 1144052309766652090)) (node (lf 11879587985) (lf 35737416572945) (lf 140202833862815) (lf 3260715)) (node (lf 101715094446217) (lf 1107986125593821334) (lf 57731273498665) (lf 1105999)) (node (lf 11208532131) (lf 6778593349) (lf 15638077617) (lf 13892943916))) (node (node (node (lf 79791760605864921497911300) (lf 126459138850916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118005452542083208) (lf 729109) (lf 1153061709118554334)) (node (lf 1677893651) (lf 12953460905) (lf 1859683) (lf 3293511)) (node (lf 981886983952621714) (lf 549473243359494170) (lf 15638012073) (lf 100065759117336)) (node (lf 29139809902597) (lf 12027736550504854511622) (lf 549504032302579762) (lf 126455917625396))) (node (node (lf 112711552868493) (lf 26941055131685) (lf 9076798002144061472918) (lf 3326211)) (node (lf 30238247673875) (lf 12148170915) (lf 486445941139456068) (lf 3309923)) (node (lf 14966579355) (lf 105565599924380) (lf 1639370194860933164) (lf 12483526714)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 9224480056518695862450) (lf 12482895930))))) (node (node (node (node (node (lf 1161947396767268868) (lf 126456320278586) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 125905424130181) (lf 1679555) (lf 974951)) (node (lf 139271) (lf 486415151055323172) (lf 5973401625) (lf 3326221)) (node (lf 84022336846697872777953286) (lf 12550824099) (lf 9003074085041039229124) (lf 3285391)) (node (lf 35736342700049) (lf 69823350956091) (lf 15906676909) (lf 1695900))) (node (node (node (lf 4630814725) (lf 15302418532) (lf 4630814725) (lf 4630814725)) (lf 127004935774371) (lf 778319) (lf 1040507)) (node (lf 1187857) (lf 16040468655) (lf 14967070875) (lf 3178785)) (node (lf 13745439023113) (lf 531458844581576742) (lf 128108608413863) (lf 12214919222)) (node (lf 123708011454609) (lf 35738356162593) (lf 9372022478413690945710) (lf 15033761832))) (node (node (node (lf 1237127) (lf 15435874383) (lf 1237127) (lf 1237127)) (lf 468400752277372964) (lf 15101206673) (lf 69827243532351)) (node (lf 1812111379) (lf 11879702701) (lf 9371954918371161129118) (lf 3309873)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 7047258153) (lf 1835143)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 1153052362061512880) (lf 139649520484396))) (node (node (lf 110512261111941) (lf 10994736874783114616866) (lf 47834326425623) (lf 141304358772929)) (node (lf 3556941829) (lf 3691421747) (lf 6913024035) (lf 3260747)) (node (lf 2214846487) (lf 12953542829) (lf 7315742763) (lf 10201194520)) (node (lf 55528357404677) (lf 1646665) (lf 2007219) (lf 109963377180726)))) (node (node (node (node (lf 1597573) (lf 12885549120) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 1794243) (lf 8523800663)) (node (lf 647199) (lf 1433647) (lf 729161) (lf 3260687)) (node (lf 100615582834835) (lf 3557179428) (lf 9003074083391570215076) (lf 3219847)) (node (lf 123705863954589) (lf 69823350956079) (lf 1957999) (lf 15436316774))) (node (node (node (lf 10000375941) (lf 13893173320) (lf 10000375941) (lf 10000375941)) (lf 100617059360931) (lf 1827023) (lf 8523833403)) (node (lf 5435957257) (lf 1450033) (lf 1576312102153994270) (lf 3178789)) (node (lf 396334361072549896) (lf 101717107957927) (lf 8781695141208057757862) (lf 12886007872)) (node (lf 2885984291) (lf 12953460897) (lf 17248936169) (lf 98967589650476))) (node (node (node (lf 22541666164741) (lf 15034138710) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402149) (lf 5839151123) (lf 572024230804963390)) (node (lf 3422740499) (lf 106114751766697) (lf 123709622460577) (lf 3309887)) (node (lf 87421711769747) (lf 101716973658265) (lf 128108608659625) (lf 15436144742)) (node (lf 55528088969251) (lf 1026932878649893058) (lf 974931) (lf 13087703092))) (node (node (lf 110512261243017) (lf 102815948431523) (lf 4353827965996922093590) (lf 3187075)) (node (lf 99516339626131) (lf 3959873587) (lf 15369789603) (lf 3211601)) (node (lf 4228112411) (lf 12550774941) (lf 4501501009324950700074) (lf 125354526933016)) (node (lf 88255274414894044026257412) (lf 3837319128084159971336) (lf 2023603) (lf 15033876534)))) (node (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (lf 56627600613411) (lf 14027432133) (lf 7986667575)) (node (lf 1302673) (lf 7449485359) (lf 123709622509769) (lf 3211543)) (node (lf 118209782161559) (lf 3557064724) (lf 61029808365607) (lf 1278087)) (node (lf 88521223381137) (lf 69823216705591) (lf 13503584176538449985582) (lf 100066832859176))) (node (node (node (lf 13221798021) (lf 126457259802696) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 123709085556937) (lf 17114816699)) (node (lf 10805715085) (lf 35737416605737) (lf 123710025195679) (lf 3227943)) (node (lf 119307280507029) (lf 1107986675685277846) (lf 1908841) (lf 13422878792)) (node (lf 6644097059) (lf 1728707) (lf 17248919729) (lf 13087637548))) (node (node (node (lf 40134926016521) (lf 15302656100) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 981902380672499858) (lf 9445881521099734106334)) (node (lf 7748434236364146507923) (lf 12953460909) (lf 1153045214564843680) (lf 3342661)) (node (lf 102815008776339) (lf 1531963) (lf 15638241481) (lf 92369177608216)) (node (lf 29140078370853) (lf 56630687899719) (lf 811091) (lf 117659824472116))) (node (node (lf 112709673787525) (lf 1053944579064430763) (lf 8191327264458147414166) (lf 3260675)) (node (lf 99516339626117) (lf 3959840787) (lf 1876069) (lf 3277151)) (node (lf 10805829783) (lf 12148121757) (lf 7315742821) (lf 11544002604)) (node (lf 99517413499043) (lf 7969930299079227113608) (lf 1859795) (lf 105565599039546)))) (node (node (node (node (lf 1409359877) (lf 1597519) (lf 1409359877) (lf 1409359877)) (lf 88858040197222780681601030) (lf 1062963875027648652) (lf 16577781975)) (node (lf 1433735) (lf 7449468967) (lf 123159866687688) (lf 3195163)) (node (lf 6715326495144419672198) (lf 9002839869819446395028) (lf 4353927054535982596134) (lf 11543830572)) (node (lf 123708011454621) (lf 69823216672799) (lf 16040911023) (lf 109962437656616))) (node (node (node (lf 188423) (lf 1835087) (lf 188423) (lf 188423)) (lf 26940786663433) (lf 14027432081) (lf 1007725)) (node (lf 14027202705) (lf 11215841098488869093392) (lf 140202699612375) (lf 3309867)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 7047274569) (lf 1695879)) (node (lf 11476967587) (lf 4899512325) (lf 1153052362330144976) (lf 117659287601196))) (node (node (node (lf 92918464454789) (lf 139653278580836) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 565269) (lf 1153061708850118878)) (node (lf 3556941843) (lf 11879653521) (lf 6913040483) (lf 3342663)) (node (lf 10537361557) (lf 549473243359428634) (lf 1049465172316979368) (lf 102264782405656)) (node (lf 55528894308389) (lf 127008023060679) (lf 2023669) (lf 139650057355316))) (node (node (lf 95118293049477) (lf 59926672416811) (lf 9076798001593970114710) (lf 3350935)) (node (lf 47830433718291) (lf 12148170899) (lf 486445941139456036) (lf 3178861)) (node (lf 14966579351) (lf 105565197271196) (lf 15906726117) (lf 12886179904)) (node (lf 95119098552453) (lf 8560262142083443753096) (lf 16443547829) (lf 13893058618))))) (node (node (node (node (node (lf 1106053) (lf 139650460008506) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 1925325) (lf 974935)) (node (lf 385041) (lf 486415151055323148) (lf 5973401673) (lf 3162383)) (node (lf 84023517438318590189256710) (lf 12550824083) (lf 9003074085041039229092) (lf 3309935)) (node (lf 1297054836638023696) (lf 35738356211759) (lf 15906480301) (lf 14362574934))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 909391) (lf 1007723)) (node (lf 2214731789) (lf 11745452199) (lf 1126021967331868826) (lf 3211553)) (node (lf 18143619751945) (lf 531458844581576726) (lf 131407143297191) (lf 12482723847)) (node (lf 7084274890716363292816) (lf 4362584112) (lf 17248936173) (lf 125355600674856))) (node (node (node (lf 1368199) (lf 15436734566) (lf 1368199) (lf 1368199)) (lf 468396903785332744) (lf 1728595) (lf 69826438225983)) (node (lf 3422724115) (lf 106114751783081) (lf 141302345490641) (lf 3326257)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 7047028777) (lf 15301640199)) (node (lf 1351717) (lf 112713432342661) (lf 1153051262549885104) (lf 100067638165556))) (node (node (lf 92919001391241) (lf 10994736881380318601250) (lf 52232641372183) (lf 17248821441)) (node (lf 10182836929063844724740) (lf 3959857203) (lf 13060772241828668530722) (lf 3293515)) (node (lf 4228128799) (lf 12953542813) (lf 7449960547) (lf 13892780056)) (node (lf 55528894275589) (lf 40136939708425) (lf 2056439) (lf 12214460470)))) (node (node (node (node (lf 1204359) (lf 13893107776) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 1925315) (lf 8523800631)) (node (lf 647215) (lf 3288719403) (lf 5973286937) (lf 3293455)) (node (lf 118207768879251) (lf 3557179412) (lf 9003074085041038983332) (lf 10200743943)) (node (lf 106113677910169) (lf 69823350956063) (lf 69826438324327) (lf 17046929534))) (node (node (node (lf 13221601413) (lf 117661166649416) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 1958095) (lf 8255266875)) (node (lf 3288604689) (lf 26941189365801) (lf 1576329145188204574) (lf 3227941)) (node (lf 396334361072533512) (lf 100617327796375) (lf 9076843046387410583718) (lf 1597447)) (node (lf 3422855203) (lf 1153027619828400288) (lf 16040927409) (lf 100067101294636))) (node (node (node (lf 40134925950981) (lf 125358687682646) (lf 40134925950981) (lf 40134925950981)) (lf 128104984289447) (lf 14698602707) (lf 572024230268092478)) (node (lf 10134659219) (lf 97318390276241) (lf 1153045214564909264) (lf 3350935)) (node (lf 102815008792731) (lf 106115288604825) (lf 15638257865) (lf 17046683655)) (node (lf 29140078338083) (lf 918844288368394372) (lf 974899) (lf 109963242962996))) (node (node (lf 7379382255801213173892) (lf 129205167038635) (lf 4353854988144777674774) (lf 3195139)) (node (lf 86321931657349) (lf 3691405347) (lf 15772475619) (lf 3244369)) (node (lf 4228112407) (lf 12953493677) (lf 16040943787) (lf 126454038577176)) (node (lf 95119098552483) (lf 110514274869385) (lf 2056419) (lf 125356540198966)))) (node (node (node (node (lf 1597603) (lf 126456722931776) (lf 1597603) (lf 1597603)) (lf 30239724216359) (lf 15906513101) (lf 17114783975)) (node (lf 1433745) (lf 4228243499) (lf 123709622509721) (lf 3227927)) (node (lf 100615985488019) (lf 12148170917) (lf 56631493189671) (lf 11274616839)) (node (lf 106113677893785) (lf 69823216705583) (lf 16040943847) (lf 102265856147496))) (node (node (node (lf 7231862348606289805445) (lf 139651399532616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 14027432137) (lf 16846250171)) (node (lf 11879456909) (lf 26941055115281) (lf 140202833862871) (lf 3309863)) (node (lf 101715631349911) (lf 9076626847213796245654) (lf 7047274597) (lf 647175)) (node (lf 6644129827) (lf 1859779) (lf 17248886993) (lf 109962706092076))) (node (node (node (lf 40134926082057) (lf 15436873830) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 680005) (lf 1153061709118619886)) (node (lf 1220629) (lf 11879686289) (lf 9445746397715736690848) (lf 3211591)) (node (lf 120407194820755) (lf 279255615845777434) (lf 15638241449) (lf 94568200896536)) (node (lf 24741763391493) (lf 12027664488512367419398) (lf 811059) (lf 15033860148))) (node (node (lf 95118293082253) (lf 1053944579064422562) (lf 9076798002144061571222) (lf 3285391)) (node (lf 702645114753925252) (lf 12282405043) (lf 59930162520101) (lf 3318163)) (node (lf 14966595743) (lf 105565599989932) (lf 7315742765) (lf 12080873524)) (node (lf 125905692565667) (lf 8560226109437932765320) (lf 1859763) (lf 13087752250)))) (node (node (node (node (lf 2483101701) (lf 1695939) (lf 2483101701) (lf 2483101701)) (lf 88859811120685952352403462) (lf 1695823) (lf 16577781943)) (node (lf 1433759) (lf 7449600047) (lf 119311374549144) (lf 3244315)) (node (lf 7895918115861830975622) (lf 1499191) (lf 4353900032388126785574) (lf 12080021511)) (node (lf 106113677861009) (lf 96114251527134608856825886) (lf 17114718383) (lf 11274936360))) (node (node (node (lf 319495) (lf 1835215) (lf 319495) (lf 319495)) (lf 26940786647049) (lf 15101206729) (lf 999532)) (node (lf 7674638256168252833928) (lf 11215908654132681342992) (lf 140202699612319) (lf 3326251)) (node (lf 7969714099905612644488) (lf 101717107974313) (lf 7047274537) (lf 14362001415)) (node (lf 15235063971) (lf 55530236715013) (lf 1153052362330144944) (lf 15033794604))) (node (node (node (lf 110510650499205) (lf 139653412798566) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034107016) (lf 48384015106068) (lf 1148555360443678942)) (node (lf 29138736029701) (lf 12953460881) (lf 7181475939) (lf 3162443)) (node (lf 10537312397) (lf 549471593488007194) (lf 1925227) (lf 105563317338136)) (node (lf 55528088969221) (lf 7896134315035445444742) (lf 2056437) (lf 102266795671606))) (node (node (lf 112710479093893) (lf 59926403964965) (lf 1777753) (lf 3178761)) (node (lf 30238650343447) (lf 12550856883) (lf 468429893160960036) (lf 3309933)) (node (lf 999887088878043286) (lf 35738356244535) (lf 15906726061) (lf 1597596)) (node (lf 125905692598437) (lf 876623) (lf 16443539636) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218642684871061 0x218e23585d9064d 0x86c28e85d70649 0x103e207801890cb) (w 0x9720dec1bd04e6 0x62433c5510456 0x1e72434c1f10402 0x14dc2a288350456)) (q (w 0x66c0c680a290d7 0x18c4319841290db 0x1a1c38586c090df 0x2bc360c091057a) (w 0x21ce314863e90e3 0x21d6002867d0cf5 0x18fa43bc2ad074d 0x1c2437148798ae6))) (q (q (w 0x21ee00284010ce2 0x11f243ec2e5061d 0xb9c186487f889e 0x19ce33986709103) (w 0x1c343444883800a 0x221600280910cde 0x13f20dfc1bf09e5 0x221e26e84f383b2)) (q (w 0xc3a444c44509a9 0x774186488b85ce 0x223e30d8658911b 0x224616e806704b9) (w 0x141a432c61310c9 0x117a449c5850412 0x86c19248958772 0x226622c85da912f)))) (q (q (q (w 0xc3244dc1c1046d 0x754186489d83c6 0x22860e3830c913f 0x1a42451c3730f01) (w 0x1b7433ec0910cfa 0x22962ab88328d23 0x184c28e85d70651 0x22a62ec845e914f)) (q (w 0x19fa455c36b0ff1 0x24402d86870e16 0x19fe455878080b7 0x22ae12281c70a0d) (w 0x22b615685af0b56 0x28a457c53f1069 0x86c28e48b18342 0x22d625486489167))) (q (q (w 0x1a2445bc70d0dc1 0x96a45cc0910802 0x22ee2ac834d0406 0x22f61a5834d0f31) (w 0x16fa452c8a50f39 0x1c1435d48bf85b6 0x1ca400c46bb8d42 0x1cd443447f78fee)) (q (w 0x14dc27f48699036 0x10fc1fd48c189ba 0xd341a787ca9187 0x231e0fd87c0918b) (w 0x23260ff855904b1 0x232e16882db0f65 0x1a5434ec70d0d39 0x233e1ee852e919b))))) (q (q (q (q (w 0x171a468c61908ed 0xb54469c43f0cce 0x112422f48d58b0a 0xf4246cc48311af) (w 0x236e1fd83f9082a 0x97c12e81bb041d 0x237616380a2841f 0x237e214842b07f5)) (q (w 0x2386163822704b9 0x238e11183010661 0xce619885ed0671 0xb9419248e5844e) (w 0xec41d983f891cf 0x195a475c01911d3 0xb9418848ed8c36 0x88c180833691df))) (q (q (w 0x23ce110825891e3 0x18fa47ac5270cbd 0x23e631288f78af2 0x23ee1ee861d08f1) (w 0x28a47ec63506c1 0x8ac12d48ff8b3e 0x1dbc1ee87689203 0xcd2481c6050c0e)) (q (w 0xb4412f49058c36 0x13a4282490783f6 0x242e0f9825a9213 0x243624d81990289) (w 0x243e16881ff04bd 0x28a488c2c904b9 0x6ec12f4913844e 0x126c26c491584ba)))) (q (q (q (w 0x10d426c4917887e 0xa242b28266886b 0x89c19842898506 0x246e2f884769233) (w 0x196248ec3951031 0x5fa48fc4b70c32 0x80c18e4921829e 0x249637084009247)) (q (w 0xc9a493c4ed0a0d 0x204a494c60f072a 0x17120cbc1970332 0x1932495c59f0592) (w 0xd62496c5cf0ba6 0x1724327492f8c5a 0x22a4187464f8ca2 0x24c6071848f0ca3))) (q (q (w 0x2b61f580ad07d1 0x1312499c44908d5 0x13ea49ac17b094a 0x18fa2b3c5610ace) (w 0x154c1ef49378c4a 0x1c34337493987c6 0x24f626e84fc9277 0x24fe08a83dd08f1)) (q (w 0x19b633686df0801 0xa9605d82a50145 0x250616f82cb0145 0x14aa4a1c5ef0cad) (w 0x14124a2c59b0456 0x28a4a3c57d09d6 0xe2c1d349498592 0x25360c083a89297)))))) (q (q (q (q (q (w 0x253e33381a309b1 0x11ca4a8c1110145 0x19724a9c4b1089e 0x185c2e289410976) (w 0x12dc1ef49558b36 0x185c43785290caa 0x2ec051486f8b36 0x81412d40bb82ee)) (q (w 0x1a3438286ca92af 0xeba365c0910742 0x25660cf82d9069e 0x18fa4adc0e30629) (w 0xca24aec4fd0ba2 0x225a4afc03d007e 0x152c29748978c26 0x2586274861d07ba))) (q (q (w 0x22c24b1c115066d 0xac1e748b18322 0x96c283850b0832 0xb9c44f4965840a) (w 0x25a61e4850a92cf 0x25ae02b84930255 0x9da0adc17902b5 0xc920bcc2a70382)) (q (w 0x1b924b6c2170722 0x92a33bc4010cee 0x88c19946e583ae 0x25c62ad85c692df) (w 0x141a4b9c0e308bd 0xd1c19a49758a9a 0x217a4bcc11512ef 0x15c097497b8c0a)))) (q (q (q (w 0xcd2247c48f12fb 0x175422f497f822a 0x3440ad498189fe 0x260e08a847882b7) (w 0x10024c2c4dd09f5 0x18243f946e38dc6 0x26262a48506930f 0x9d24c5c22b0665)) (q (w 0xad41d542758542 0x1a2634480908543 0xb0e16982c30145 0xc9a169c3d50a3d) (w 0x9224c6c1010c2a 0xeec4c2498f8422 0x3fc07d8884930b 0x264e172830c9323))) (q (q (w 0x265627184e510f5 0x12044cbc3bb08bd 0x179c19949998892 0x26762bc87c49337) (w 0xca24cfc62911ed 0x84419d49a185ca 0x269637484009347 0x11e423d844f0989)) (q (w 0x23961a188e4898b 0x269e30b859b0a51 0x1b4a4d4c06d04b9 0x19ac00246d38e12) (w 0x189432649ab8e16 0x13a427585a4935b 0x1f8431a888e935f 0x28a447c7f51032))))) (q (q (q (q (w 0xb6c1d749b18e52 0x26d627489a69367 0x255a4dbc5cf061d 0x259c400495780ca) (w 0x26ee2aa85049373 0x14224dec44908d9 0x26ca284c50f0bc2 0x179c32d450f869e)) (q (w 0xf54236465b8cba 0x44419a465d8892 0xb6616c88dc937f 0x2376217842d0cb5) (w 0x14fc2de859b102d 0x7544c949c18a6a 0x22be457879c9387 0x1d8c3b7843f12a9))) (q (q (w 0x1c443b385470a7e 0x271629a86650eaa 0x22bc2a3853d0f51 0x271e1b38778915f) (w 0x7544b389930fbe 0x255421d886e9393 0x269c02383b30856 0x19942a484e90a56)) (q (w 0x1e9a437c59b0c2e 0x22d24e5c1e303aa 0x180c4bd49cd8b1a 0x11b407c813c92f7) (w 0x27461138332939f 0x1e3a4e9c10d0279 0x155c28449d586ce 0xccc088891293af)))) (q (q (q (w 0x43c23b4913866a 0x270621f89c093b3 0x12dc24a891b0cb1 0xb94446491b8c32) (w 0x27762cf865a93b7 0x277e2cc857f0b85 0x27862a7859b0b89 0x1faa1e8c3b107a1)) (q (w 0x21324f1c6070c12 0x7743e049e58906 0x27a6248876a93cf 0x269a4c3c603130d) (w 0x147a4a1c59b1286 0x1c1434649eb88ce 0x27b607c81408d1b 0x27be30e83dd08f5))) (q (q (w 0x11d623a85eb08f5 0x195a23dc1130972 0x7fc28449f18b42 0x1c2c35249f38b0a) (w 0x123441849f58d0e 0x27d64fa809093ef 0x1e824fcc4ab1171 0x161428449fb8aae)) (q (w 0x27fe2cc865693fb 0x243603681151219 0x26c2500c06d028d 0x45423a49b18ffa) (w 0x28162f983349407 0x11c3a8861b0675 0x17cc32c4a07808a 0x188408d83349413))))))) (q (q (q (q (q (q (w 0x120c24887689417 0x1b0c38286a8941b 0x126c21f84d08d53 0x1b8438687008d87) (w 0x1932370c4010b26 0x19cc34f4a0f8952 0x394339c14b000a 0xc340d680cb02d6)) (q (w 0xc9c1ac835b1116 0x352508c62905ca 0x222a509c10b08a6 0x52c1af4a1588b6) (w 0x10041c9856b142f 0x1b3c37486291422 0x19c4384869f0cf6 0xb9418681b1000a))) (q (q (w 0x19c644580dd01ca 0x19ee16b82c50145 0xc3c22c86710bb5 0x19c631482e50c12) (w 0xdb43fa880d0e56 0x1254267469f8fc2 0x1df2374c4b7087e 0xdb43be469f8d3e)) (q (w 0x6c42b1887a9423 0xb9c2ed863f061a 0x23d419d4a198c52 0x234423a85f90be2) (w 0x205c08a8497096e 0x181c30288191022 0x286247ac6010c06 0xc3c07280dd08b2)))) (q (q (q (w 0x1bf42bd4a1985ce 0x1b7e20086df0e16 0x23d4406872b1431 0x28443fa88130d3e) (w 0x19ac38586ac8d3f 0x1fd2335c00503d6 0x38c3be836d1116 0x13f234fc69f0ebe)) (q (w 0x17bc29546fd8bae 0x28463018a1891eb 0x245a50dc4ed0389 0x38c1874a1d8cc2) (w 0x28861dd8500943f 0x197a511c3bb07d1 0x86c1234a258952 0x28a61dd83ea944f))) (q (q (w 0x12515c3730d3d 0x22dc378466f8cde 0x28b625688b78802 0x1432517c0e31115) (w 0xca2518c5e90bba 0x38c4db4a338202 0xba40ed8882936f 0x18d432f4a3585d6)) (q (w 0x199c48b4a378c36 0x1449d86949473 0x1a3634680909277 0x11aa51dc6670f11) (w 0x14a251ec4490202 0x1a7a51fc61d07ba 0xd143a94a4186ca 0x222c33283af01c6))))) (q (q (q (q (w 0x28443bc878f0f12 0x1c4c3c1877b0ce2 0x290e25b84d28ce3 0x137428e4a458cca) (w 0x292633183ae948f 0x1a7c5158a410ce1 0x1a7e21689348ce3 0x16921f0c3b307c1)) (q (w 0xecc1ef45a5885e 0xf8e1d983e287bf 0x6fa261c42d0985 0xec41e641bf876e) (w 0x11561da8454879b 0x8ca11bc047046d 0x11c11a4233808e 0x226e153889a846b))) (q (q (w 0x47a08ec0450239 0x10c037411f808a 0x1c6021807080df 0x2ea1e7c3b1079d) (w 0x10bc15240bb885a 0x24d621789ae854b 0x41a449c5fd1125 0xf40844107807a)) (q (w 0x10ce21084328213 0xf621ebc04107ad 0x1041ed43d98082 0x16601d805887b7) (w 0x12b2257c425095d 0x109c2c944ad884a 0x165621385948b27 0x872082c03d0209)))) (q (q (q (w 0xfc10f421d807e 0x21ae2a1886a843f 0x235245dc06d1175 0xd0c47048d58aaa) (w 0x243e2ab890e91c3 0x2462494c2ed1251 0xecc49c491985fe 0x24f629b893c9273)) (q (w 0x28f24d7c1a31471 0xec02d4a2b890a 0x221e29d888680b7 0x1b8246dc8e911b5) (w 0x19944aa46e1884e 0x2556006896491d3 0x244a4b2c03d1321 0x19d40024913868e))) (q (q (w 0x1633c80048ceb 0x24233cc68b0121 0x1a3c04846878d0e 0x100637384008123) (w 0x1a1a273c6fb09cd 0x1c3433746878e16 0x1a2e38689248cdf 0x1a5a347c7090db1)) (q (w 0x1c2435746978e12 0x1ad638486b48d5f 0x1b6a33ac7050ce9 0x1bdc00246d98dee) (w 0x24637b8090800b 0x1a12200c6f70801 0x1b3c34d46858d9e 0x1a8e36786a28d37)))))) (q (q (q (q (q (w 0x1ae2355c6cf0d55 0x1b3c35f46b98d9e 0x1b1e36786c68d7f 0x621dbc3b70031) (w 0x101400c43b18762 0xed61da8018880b 0x621d9c3b30031 0x1cbc00c440d881a)) (q (w 0x1b6e40e80188d9f 0x62373c81f0031 0x1ed400c46f79036 0x1c163cd80188df7) (w 0x62384c8290031 0x1dfc00c470b904a 0x1cbe41380188e1b 0x623bfc8210031))) (q (q (w 0x202400c479b8f9a 0x1f363f180188f6b 0x623b0c7610031 0x5420940199046) (w 0x360068412802b 0x104a00bc0170825 0x108c1eb44138e62 0xf6621183d887af)) (q (w 0x1b9a1edc42307b5 0x10ac1f046e78e7a 0xf7e21583de87c3 0x226a1f1c42b07c5) (w 0x1241d94731808e 0x1b3e01c86ce8767 0x104a36dc73b0db5 0x10ac49c44138e7a)))) (q (q (q (w 0x1bde39a86f68fc7 0x1c1237dc71d0df5 0x1d4438447058e32 0x1c2e3a4870a8e13) (w 0x1cba386c7150e19 0x1d043bf472f8e9a 0x1e6e390879a8eff 0x1f323dac72d0f69)) (q (w 0x1c443b047cd8e4a 0x663a280188ec3 0x14c2404c6151455 0xc9a296c52d0bd2) (w 0x7743c5453185ca 0x13842ed481b8ee6 0x207e02e80be903b 0x208617482eb1105))) (q (q (w 0x208e0348443017d 0xf82412c2ff11f9 0x209e23a84770c3a 0xcca253c639094d) (w 0x7bc11181c50bd2 0x1be231cc2ff04da 0x12b405788298cfa 0x26b41d483a702d2)) (q (w 0x4fc12881409137 0x946108832901f2 0x23f622286610b8d 0x2496222866109b1) (w 0x4ee12c813b04ad 0x1e9249cc79f1109 0x14a24c8c8550a8a 0xc92515c6170b42))))) (q (q (q (q (w 0x10641e74a398c1e 0xf6a51ec50b0a0e 0x91a520c4230d22 0x2592525c2130392) (w 0x1bd42564a4d8426 0x85e10b8a4c949f 0x293600b80150e19 0x294600b80150fed)) (q (w 0x1bea529c2b5074d 0x99252ac015002e 0x15a452bc0050d7a 0x114400b83b494b3) (w 0x11d423b8049089e 0x52c35d826494b7 0x5400687b48d77 0x343cd4a5d802e))) (q (q (w 0x295252fc017002a 0x1341234a55801a 0x98427281b894c3 0x29460068a5094c7) (w 0x86c29d84dd0a3d 0x1a3c1ec4a658c26 0x13fa534c67914cf 0x39443d4a6b8776)) (q (w 0x3400a87cc94db 0x297a537c7e9002e 0xe3c33c4a5f8fa6 0x75418a4a71871a) (w 0xf401d812a94e7 0x279e0ea89e694eb 0x2972526c00d1499 0x3e419d4a5d901e)))) (q (q (q (w 0xf144dd4a778422 0xe661cc864c9377 0x3400b80150e09 0x29ee1c2864c94f3) (w 0x29e253ec58d0a55 0x10943244a798f42 0x27d40c44a7f884e 0x59c0b4864c9503)) (q (w 0x112c1e1845e9507 0x1a1c34486d10cde 0x18b40b88398950b 0xe663168a830252) (w 0xe9a543c6f10959 0x4aa544c2b30702 0xf0c000804d0212 0x1a1c34686d10d32))) (q (q (w 0xe0c1d4400194ea 0x12b43264a8b8306 0x87c3168395131a 0x1aca546c6b30de2) (w 0x941254a8f8cde 0x20741e14a91809a 0x19b443a86d105e6 0xedc2fd481d934a)) (q (w 0xec0964a93876a 0x139428f4a95807a 0x2a6602b8246952f 0x1d8254dc38514a5) (w 0x92254ec0ed01ea 0x4ba00fc245003e 0x4a254fc051030a 0x73427e4aa182de)))))))) (q (q (q (q (q (q (q (w 0x2a8e41086e289fb 0x1352552c0f90669 0x181c4994aa7887e 0x2aae21d84d49553) (w 0x1432556c2b70495 0x290c5064aaf8772 0x922521c47f13d2 0xcf419949a39346)) (q (w 0x2ace30d8ab185ee 0xc9a55ac0cb06bd 0x181428d4ab78726 0x2aee040841c9573) (w 0xe6255ec21f0491 0x6ac1244abf8c06 0x2b0e4418ac18496 0x92a562c62f1349))) (q (q (w 0x196a563c04d03be 0xbcc2ed4ac9896e 0x98403982829597 0x13b428642838392) (w 0x2b3e0c28678959b 0x85e1928217064d 0x2b460e482130489 0x220c372c04d0dc9)) (q (w 0x12542694ad395a2 0x21043a388b895ab 0x225606b889495af 0x2b663dc871b1171) (w 0x141a56dca751171 0x13f256ec4e90a96 0x257c39144fd89c2 0x2b7e54883c292bf)))) (q (q (q (w 0xfb23e6c2fd0f99 0x3d400c4ae180ae 0x22e2571c78901da 0x13410b83930722) (w 0x5ac1ad421780a2 0x85c084816f0723 0x23642ec85cd0896 0x1a6c36883c308be)) (q (w 0x13424889a50cda 0xdc41b78774842f 0xe4e02b83ea86df 0x2b9630183850c95) (w 0x2b9e42a866110b9 0x1bac02b843307d9 0xe0c34380011482 0x1824302835908be))) (q (q (w 0x29d42e785cd0c0e 0x1efa000c491153e 0x1e3a2e6c78906ea 0x1984343c7c506ea) (w 0x15dc2b08ae50b9a 0x19844244a418c52 0x2ba6213883d15ca 0xaec575c1850755)) (q (w 0x2bbe3a188b895db 0x28b2578c74f1171 0x48c45c804108da 0x180c1c283a90c9a) (w 0x1164577866115e2 0x2a2c5748aed15b6 0x18a4544863f1482 0x3f440e4a2d8922))))) (q (q (q (q (w 0x134256844911b2 0x123c094812f0c9a 0x180c56d8189072e 0x26943558491157e) (w 0x2a3240ec68b0de2 0xbd422585db09ba 0x4ba520cac71106 0xdd43d94a8d815e)) (q (w 0x2ad2574c577158f 0x75c43a8ab585ea 0x92c520857b04fe 0x4ac0578ac10492) (w 0x20740438051025e 0x26943018491157e 0x100437f86e30d16 0xd640b6814a8af7))) (q (q (w 0xbcc2ed81b706be 0x36c070845910ea 0x2ba44d286a30af6 0x204c33088190c06) (w 0x2034395863f0efa 0xafa0dbc629145a 0xe5432542bf8d8a 0x6dc1b88a3a8af7)) (q (w 0x1b161768896836f 0x2bb457285611171 0x1f2c3ee8a891516 0x1f443eb86670cc2) (w 0x18a4517863f0e3e 0x20760e5866e8dff 0x22e20dbc1b70dfd 0xe9c2b08a830576)))) (q (q (q (w 0x180c1c28ae50752 0x18fc3b586610ee2 0x1d9438786291512 0x199c3b546ff8ebe) (w 0xf040ef89809483 0x6dc52086fe957f 0x13c4117852a836f 0x29062a786ff8c3e)) (q (w 0x24dc40386611001 0xe341d34af3836e 0xe3c1d44af58566 0x2bde57a88b90306) (w 0x1c9c4008661100e 0x1ec257ccaed0ff6 0x1dec57c83750aee 0x6dc3ae87f515e6))) (q (q (w 0x2be6190824895e7 0x2bcc57dc6671001 0xf540844af3836e 0x15240b283ed100a) (w 0x15c4b5848f0866 0x15cc1dc83c30a12 0x25cc37786950da2 0x19bc4d588030c7e)) (q (w 0x176417582e51042 0x76c0e581dd0ba6 0xc5454f8a1f038e 0x1bbe07184910e4e) (w 0x1ec454fc2d50ce1 0x1bbc57d87f495fb 0x6dc3ae8af30f92 0x2b5625b8ad4836f)))))) (q (q (q (q (q (w 0x285e2ec844b142d 0x2a441ae83a5025d 0xbd4441814b009a 0x285c22f85db05e6) (w 0x433c868d0d42 0xd7a000c49114ea 0x166c5644af385e6 0x2bfe38988b895f7)) (q (w 0x384441814b15e5 0x15d4350800101b6 0x19e434685630aca 0x1ee438d8ad91603) (w 0x2c0457f4b038c52 0x2c0c1ba87830e26 0x18a45768a891516 0x1b8c27088829603))) (q (q (w 0x2c04563877c9607 0x2b944244b0190e6 0x15845724b05884e 0x15541f4882a960f) (w 0x2c2628685070772 0x49c124803f1171 0x2112585c49115b6 0x108c26d84e91572)) (q (w 0x10845844ab9884e 0x8441994b098846 0x71c18c8b0d848a 0xbdc30d8ab91612) (w 0x17f458588490fce 0x294c56b83ab06fe 0x2a2454582b51536 0x85a55cc49115da)))) (q (q (q (w 0x12440978129091e 0x3841418882842f 0x624157821701b6 0x1aac34286e30cfa) (w 0xbd443a4283934a 0xd741ad804d04c2 0x5940b381630256 0x2c264d28491042e)) (q (w 0x9841af816d06b1 0x36c070888305e6 0x4aa130c6e31612 0xbd406d835f0196) (w 0x92c13f81d710ea 0xa0c02882b71582 0x203439589a504c2 0x2c042bc85771572))) (q (q (w 0x21cc2b984910c52 0x166431886549573 0x2c262ea851e9603 0x2c2e4b58165091d) (w 0x2ade17680ff156d 0x13ea4b6c2ed12d9 0xa543704b0f89be 0x62458583c29623)) (q (w 0x19b410b86a70da2 0x2c2e2488a750d16 0x1340c481650255 0x1a9c53a82171616) (w 0xd6a585c4910d16 0x17640b38b1382c6 0x2c2c353845f0312 0x124453a868b042e))))) (q (q (q (q (w 0x2c56104850c9617 0x2c5e439857906dd 0x22e04581891529 0x62614e82950489) (w 0xbd458cc44b0bb5 0x75c55a88829637 0x2b04125812b04fe 0x85c58580af00a2)) (q (w 0x85e2488a750dc6 0x85c55ac3710f05 0xe8c314836f0aee 0xa0a585cb1710e6) (w 0x1a9c248808b04c2 0xadc561408b8d16 0x1b8c045808500a2 0xdbc2bb8ab504c3))) (q (q (w 0x38406d83a30c52 0x2ae44398b171616 0xe0c58983a88507 0x2b2408d88fe956b) (w 0xcec07c8aa90ed2 0x1d9c38882f70c36 0x23fc1bf875a91ff 0x9243b884af0422)) (q (w 0xeac1d380a9070a 0x1c3c45c80a50576 0x1a2c378876b1512 0x58c1ae48ff8eca) (w 0x294c1d482f304ca 0x1afc47f8383156a 0x58e5448765134a 0x15dc47fc3750ead)))) (q (q (q (w 0x18a43a9863f02c6 0x180c53d41638ebe 0x290c26987710952 0x1d7c3b5816308fe) (w 0xdc43a941638c52 0x6dc141816314f7 0x52c579866e82c7 0x15d400080db01c2)) (q (w 0x22e434e85630aca 0x2bb45448a8b0d12 0x18fc38f87d10f96 0x982000c629145e) (w 0x15dc10b80db01c2 0x85e314863f0af2 0x85c130c3730f59 0xe8c51787d10eee))) (q (q (w 0x1dba000c1630002 0x18143b8876915f6 0x28643b58a110c0e 0x438787650eb2) (w 0x195a000c1b702c6 0x6de2cc81638c62 0x117a10bcaed15ed 0x2b7c43a82838896)) (q (w 0x91402b81270392 0x1b4445c829b0492 0x1b9433689a50306 0x15dc2bc83ab074e) (w 0x1dec1ba87b1056a 0x2bb43fd87270c7e 0x43ae84910fea 0x22e414b8286824f))))))) (q (q (q (q (q (q (w 0xe9c372818300e6 0x1a0c3d882b50756 0x1c9c3bd866d06ea 0x189c31e8aed0ff6) (w 0x43ae87f5024e 0x1a0e1b8877a824f 0x2bf2093c001024e 0x1b963fa895b03aa)) (q (w 0x1d7409387c90dde 0x198456440018002 0x1bbe2748892824f 0x10fc50cc59b0b79) (w 0x14d4419885b1322 0x2b0e1ee89b49573 0x2b7e426883110ae 0xf744d34af38cc2))) (q (q (w 0x1984516881295ef 0x2c2e516881495fb 0x2c4e41883dd1099 0xb82577c83d15dd) (w 0x16f42df84450546 0x2c5e274859b0a56 0x151c40589c11025 0x1efc2bb8aee9383)) (q (w 0x2c5e30b8b1695df 0x21143a585771171 0x2a2c5778b170f86 0x2ae44e08aed1512) (w 0x14fc2a385450a6a 0x2c1c3e249c18ae6 0x15dc5784aef95b2 0x2a2c5828aef1536)))) (q (q (q (w 0x2bbe3148aed1512 0x2a9c30189cd0b79 0x202c40c8813087e 0x151c29a89c115de) (w 0x1daa4e6c5730c52 0x2a6c3b84af18cc2 0x2c1e3af8af1160b 0x112423484a90cb5)) (q (w 0xf4c48183dd0ed2 0x2c14521859b134e 0x2b0c3f24903960e 0x290e30489e30fe2) (w 0x15cc1ba8ab915dd 0x2054585863f0f16 0x15142a3853f0c52 0xec425980149573))) (q (q (w 0x211c1e483c5154e 0x13ac45788570e9a 0x224c4fe84e909da 0xeca561c5350412) (w 0x2a9c2598015001a 0x15f42158ac9105e 0x2c5c4d386ff0b06 0x2142577c4e90b36)) (q (w 0x2bbc582c8af15aa 0x14d43038a4315be 0x2b0c4e0863e9487 0x2706314853f15fa) (w 0xdd444984e90f19 0xec41e280149587 0x254c1f985970056 0xf74117852907f6))))) (q (q (q (q (w 0x13a421f849512c2 0x1d44425883710a6 0x180c303897b130e 0xcc43f04aef8c02) (w 0x584108839501a2 0x1b8404182430c96 0x21c0528051056e 0xc6c10681f90762)) (q (w 0x22c0e38319062e 0x2ba456e85051376 0x1ecc31f84e90ae6 0x1cb440588171032) (w 0x19a45778a2d101a 0x20e56185fd0c52 0xdec04189cd0c7d 0x18a455c89c11586))) (q (q (w 0x14d42a285470a7e 0x16342de40838002 0x2bbc3c785730c92 0x2a9c474863f0952) (w 0x1e043c68667087e 0x1e243c587150f0a 0x151429a808306e2 0x18a4000853f0a8e)) (q (w 0x22e481875e8107 0x13a4449875714f6 0x20c3b687630ede 0x14fc2a385450a6a) (w 0x178c28240838002 0xc5e51787d881a3 0x16f421f8ac9105d 0x290c2c28b050b36)))) (q (q (q (w 0x181c29a8af315be 0x19a657788588663 0xcc629a86030662 0x11a45798ad50fa9) (w 0x285c1ec84af0fba 0x1b7437c869d15ca 0x19f434485610aca 0x21be43788ae8e2b)) (q (w 0x163425486490fb9 0x199c2de84d511d2 0x1f6c3eb8573087e 0x18fc39087d30f9e) (w 0x1c5436f4903945e 0x1f2c5768a891516 0x1c7c3e887cf0fae 0xcc413c8a2f0c7e))) (q (q (w 0xc5c248862906ee 0x151429f85350a8e 0x21443a088e88663 0x10fc5538ad5085a) (w 0x14d456f886f0cc6 0x14d430186070cd2 0x14d418b83311206 0x18a429f85470a8a)) (q (w 0xcc65788a18862f 0xcc41bbca110ee1 0x1c3c04587570b0a 0x13a43b5843f0eca) (w 0x14fc3b785450eda 0x22e2a387630a6a 0x1dac04589c506ed 0xc5c38787650eb2)))))) (q (q (q (q (q (w 0x2942041c0010106 0x16f425985830afa 0x1ff4330859b154e 0x15dc10b408b887e) (w 0x1fd210bc6250c7e 0x22c403821706e2 0x224c3d8877b1002 0x13a43fc87fb0e4e)) (q (w 0x22e0458800842f 0x9044108a71074d 0x2bb418a830f03b6 0x38c04588070dca) (w 0x1fe440282170f92 0x1c9c3fd875d1006 0x15142a3853f0106 0x235a000c0010a6a))) (q (q (w 0x114447d4083890a 0x9843bb408b8232 0x52c35189a4842f 0x9061ac835b0aca) (w 0xc5e1ad82618196 0x8ca198c20913f9 0x15e427943778556 0xe2c307864c89e7)) (q (w 0x186c4ff46698c4a 0x1b9631b86610d47 0x1c5617782f10cdd 0x21be18083030761) (w 0xcda46bc44d10f5 0x2542474c2f70682 0xd1419983350462 0x240e2e9864a91f7)))) (q (q (q (w 0x4724a8c43f07f9 0x1a441eb411d82ea 0x1a4628e851b0432 0x25224e0c2ff0669) (w 0x704139494985ba 0xc460f38310938b 0xf5a4e2c2a71389 0x11ca4e6c66f0dae)) (q (w 0x6040a349ff8bc6 0x1a640834a1181ae 0xca4192867502de 0x286631487de942f) (w 0x25ba516c4e90a5d 0x1b52521c2fb067e 0x146a36ac3c310ea 0xd41e74ab987aa))) (q (q (w 0x2b2626e88029587 0x11d256ec5d50a35 0x11242344adf81f2 0x1f240ee880295cb) (w 0x2b0e561850495d3 0x11e426285f91415 0xfbe1f7813e898b 0x2bc60fb820b0fed)) (q (w 0x260a504ca090669 0x412579c5f50bd2 0x8442904afd8186 0xac01a825a960b) (w 0xc5451a830e960f 0xe341c788b89617 0x2c761088522962f 0x282258fc8210bb5))))) (q (q (q (q (w 0xc32504c17502ee 0x3641874b218dfa 0x1a2433c866f1042 0xc3406f88209647) (w 0x174427d40df862a 0xe2c30788e6964b 0x2be657c812c964f 0x2ca606d80e10cdd)) (q (w 0x2cae30981010cb9 0x2cb62ba81cd10f5 0x1a22597c5d908d9 0x8ec0954b318e2a) (w 0x2cd637884ae9667 0x18fa59bc1d30619 0x16fa59cc6270aee 0x6040974b3b85a2))) (q (q (w 0x111425d80a2967b 0x259fc5c30cb6 0x185c32b4b418936 0x198432a4b438b36) (w 0x2c9431f4b45896e 0x26d62a489b4964b 0xf3a5a3c1810251 0x28fa5a4c02f0836)) (q (w 0xdde274896106ee 0x2d2e2cb84ef0a55 0x2d3616d834904ad 0x2d3e2cb84ef147d) (w 0x220a377c5490ddd 0x175c27f4b5183a6 0x175c4464b53861a 0x187c1a3833296ab)))) (q (q (q (w 0xa4428e4b578456 0x12343284b59852a 0x5d40a14b5b8776 0x4440a24175828e) (w 0xd1c4804b5d868e 0x2d7e2d186569203 0x18fa47dc61f11f5 0x15e45b0c30d0ba6)) (q (w 0x2d7a5b2c1e316c7 0x137c5814b5f8c2e 0x2c0e172889c89bf 0x2d9e22f85d509f5) (w 0x2da62bc81e31641 0x2dae31385750c7d 0x1e52599cb330651 0x8d25b6c7af03aa))) (q (q (w 0x29325b7c2330c3e 0xecc29747858f0a 0x2936274820503e6 0x2dc612b80b904b5) (w 0xf425b9c3010765 0x14941f04b758056 0x50401381448a4b 0x2de6038814496ef)) (q (w 0x2dee180822f066d 0x2df625986330cb1 0x1fe077807f02c1 0x22e40a5862f06b5) (w 0x97a350c68d0d42 0x1b412f4b7f80d6 0x10ac5ba83f29703 0x195a5c1c4030852))))))))) (q (q (q (q (q (q (q (q (w 0xf741fc4b858b3e 0x1b1e36389a4970f 0x2e2618083030f69 0x1c225c5c41907a1) (w 0x171a5c6c1f10402 0x81412f4b8f8832 0x192a5c9c0651723 0x2e56305838d0b22)) (q (w 0x1ad429181b30439 0x19e42ba858f0ada 0x137430586251172 0x15b611583368a47) (w 0x25ba35acb0908d9 0x7f412f496f8602 0x95c014825c9613 0xbf4076831c972f))) (q (q (w 0x11402383369733 0x7c410083b49737 0x2e7e22a85fa973b 0xb4a5d0c6350cad) (w 0x11f2169c53909ba 0x11ca5d1c4510232 0xbfc4e84ba58bf2 0x25c03788e0974f)) (q (w 0xf7e02483de80df 0xb1c037802904ad 0x28b2037c8e1044e 0x17a44c542c78a9a) (w 0x15644ab48e18bee 0x154c47088ce92af 0xcca467c61f0456 0x187c16348e185fe)))) (q (q (q (w 0x177428342c78456 0x2b742364a2d8bd2 0xefc0f384fe95bb 0x1540278884877f) (w 0x1b161bf86c49753 0xc725d5c2d10b81 0x8da5d6c0f30402 0x29aa5d7c25f0546)) (q (w 0x2cc2535c4dd0a72 0x8d2598c051009a 0x126c4a841c18382 0xf8602483e09763) (w 0x1f8a1f1c04907c5 0x11c29247e38092 0x1ff63fe8a508a4b 0x28aa528c7bb14a9))) (q (q (w 0x3c454e4a2b89de 0x85e1b7821694ab 0x2e8a54ec54f169d 0x120c5544b4f8c42) (w 0x26ee2c189ba9553 0x260a4c4c4e91311 0x18645a249838c42 0x2e8e30d89d0968b)) (q (w 0x2e4a5d9c6631709 0x2e0c46f4b938ab2 0x261629c89849707 0xdda531c2f314c5) (w 0x185c4a143778a96 0x2cae2408b2a9287 0x2932037c34300dd 0x126449f4a4d8a9a))))) (q (q (q (q (w 0x25564ab8954927f 0x18e249cc7171271 0x1e0c57f4639868e 0x233e1a188ce92af) (w 0x192256ec61115b9 0x10944fc4aff8c1a 0x218e30a886293f3 0x2cfa598c03b1661)) (q (w 0x10bc2964b3f8cc2 0x1242964bb58856 0x18cc3fe4bb7808e 0x28225dcc6350c62) (w 0x188449f4a098c36 0x3462fa80d0927f 0x15c20a9c153094d 0x9be137857f0b2e))) (q (q (w 0x16fa253c21114f9 0x86c1944a7d8b3e 0x225a5ddc2e50c26 0x12a451b4bbd925a) (w 0x27d64fa8186977f 0x8ca5e0c3450669 0x17bc27888ed16be 0x8ce30b852d0a52)) (q (w 0x2d7e0ed81cb1105 0x2a4c207840d0c75 0x2f0e02b812c8c77 0x27625e2c53b09e5) (w 0x15f428349d988a2 0x2f2629f824a978f 0x19625e5c2e71139 0x2443834bcd8bde)))) (q (q (q (w 0x193414f8648979f 0x1f3617d87cc97a3 0x2d9a5e9c0d71115 0x150c5b3c3bb091a) (w 0x2f5e2b9893697ab 0x16fa5ecc3e108f9 0x2eca20bc5c5082e 0x17cc5d94bdb8c6a)) (q (w 0x28e61ca8a3897bb 0x14842ea864708d1 0x185424388970a3e 0x2f7e2a0821b07aa) (w 0x26322c4c589002d 0x16042c44be185ca 0x37449d8afc8b03 0x172c192458981ca))) (q (q (w 0x12dc1ef493b8bae 0xcac2e7832297c7 0xcae07288208647 0x28e25f2c9371095) (w 0x2e0c4164a3985da 0xca25c1c47f091a 0x2f925f3c2f101f6 0x196c42548dd91ba)) (q (w 0x2ed62a88bb497cb 0x20fa46ec57311b9 0x15cc49b884b0cc2 0x80c5a648dd91ba) (w 0xae445c4be98aae 0x2fb603688de97d7 0x212a5f7c0c30651 0x18a431287fd146e)))))) (q (q (q (q (q (w 0x102c2168403085e 0xdb43c24bf18812 0x86c51c4bf38ffa 0x162e13c858a97eb) (w 0x10b4217860317c9 0x10b41d684d497cb 0x199c2e186670852 0x20fc21488dd085e)) (q (w 0x119428f43ad901e 0x2fde2bc893c88cb 0x196a5fcc21b0645 0x2fee216842f0cc2) (w 0x211a5fec56113f1 0x15542a4882d1572 0x158c2b085751086 0xdac3fe4bff8a6a))) (q (q (w 0x1e141ba87bb1536 0x102c2018bfb1096 0x212a600c83f0812 0x2f963018be50cc2) (w 0x102c20183750f09 0x210c47b87bb0812 0x2fc460087a10aae 0x2bc45c4bf1875a)) (q (w 0xea42b082951506 0xe2c4a5864b126e 0x107c5fd884b0c4a 0x2f945f887e90e72) (w 0x12b25f8c3ad107e 0x2ffc3258649071e 0x220a600c6e30ac2 0x1b8c36f8821166e)))) (q (q (q (w 0x134424b883b17fe 0x38c3c287670332 0x10a4216840301ba 0x1ce420f84090816) (w 0x2fec425893704f2 0x189420f8c00966f 0x2cdc18788210de6 0x2fec42589370e72)) (q (w 0x76c4fd88428de7 0x39418a49fb83ce 0x2f9437989fb166f 0xeb45f887d3107e) (w 0x92c1c78ba88de7 0xad417482eb074e 0x20b457a81d5113e 0x210c2ab85550f42))) (q (q (w 0x107c5fd8b651096 0x1eec41f85350e72 0xeb45f887d30de6 0x82c0fb86e6875b) (w 0x1bce310897e8dcf 0x28b2421c10d066d 0xd0418e49fb8dce 0x27fc2834ba985ee)) (q (w 0xb8437384ed13f6 0x2fb423a810f0762 0x20ec46f83f300c6 0x2e0c2468483105a) (w 0x28404c842d08fe 0x199c2e0873d0856 0x10bc21488dd0b7a 0xeac0c084d08857))))) (q (q (q (q (w 0x203c1568429085a 0x1b9e1158bb4885b 0x211c1ea853d07d9 0x22e405480b10dce) (w 0x252c59c838d0fd2 0x107c1d58a83074e 0xb443dd86250e72 0x10a446e85c1055a)) (q (w 0x2fca373c82d085e 0x102c20183a7070a 0x198442582ad0812 0x2642e080a105c2) (w 0x23742de8667101e 0x20ec373842f0852 0x10ac21684970936 0x2f94330880f1096))) (q (q (w 0x16f42e0883f0cce 0x10bc21488dd075a 0x28651a895a8133 0x11242ed83690fa6) (w 0x158c2b08649095a 0x1a243fe86f90d16 0x2a0c1c28a710cfa 0x2bd41d3893715da)) (q (w 0x102420584030756 0x1d9c1568739083e 0x199c4078be50132 0x16f4330884b0c4a) (w 0xeb42e082d10f42 0x100e46e8429085e 0xe9c59c838d1171 0x1eec1d581850306)))) (q (q (q (w 0x1984407884b0806 0xab439c841f0cce 0x23741d685bd0b82 0x2643b3842f0852) (w 0x3e42374099907e 0x40e081866e875b 0x11a2201c1ab1109 0xb34338440987aa)) (q (w 0x102e34783d6859b 0x107e31082ff12f1 0xe9a13bc00b04ed 0xe141d4442986fe) (w 0x153c21f83f28857 0x10be1e983ea885b 0x32c0a588cd0211 0x13bc31b826e8dcf))) (q (q (w 0xf1c21c83fc84df 0xf1c5c3405f80be 0x264436443980ca 0x28e04c80a289df) (w 0x250231bc0991161 0x26433d46f98132 0x1ce604c89128cf7 0x296a00bc099002d)) (q (w 0x264161473d8132 0x5604c80148587 0x2522006c0990019 0x26447d47678132) (w 0x1eee04c8b3e8f43 0x1602262c0990989 0x26416c45818132 0xb662b985068133))))))) (q (q (q (q (q (q (w 0x1f4e4e589e70f21 0x1fa63c386110f19 0xce2407c59b0a55 0x71c16c482d8422) (w 0x20ee0b7812c85b3 0x20fe02280470671 0x28a423c4ef09a5 0x195c260884b8b3e)) (q (w 0x5c37b486d8cb2 0x22c62a78af6910b 0x16f2466c54f134d 0x214246ec59b0a9e) (w 0x213a46fc3df136a 0x173c46f88fb911a 0x49e2cd81269227 0x8ca4a0c59b1689))) (q (q (w 0x198c1ee859b0a9e 0x25262b989888467 0x5400b800d0e5d 0x198c2cd88ec92f3) (w 0x23ea4e5c9e311db 0x20ca4f3c6070b9e 0x22324fdc5470a8a 0x5c3bf49ff8b9e)) (q (w 0x2dca51ac00d002a 0x89c0514a5b8606 0x2cfe17f833a95ef 0x8ac2978b9714b5) (w 0xb6431f4b738bee 0xb662e485cf061a 0x2e0e302860710a1 0x2d120b5c16b0dcd)))) (q (q (q (w 0x166c29646e791ea 0x1f8c29548f58aa2 0x154437347e38a66 0x158458846e78b36) (w 0x16fc26385c09623 0xd1c1158338898f 0x2ed6261865e970f 0x28a5f2c0690145)) (q (w 0xccc19a82310222 0x172c27f4bed9736 0x2fce0ee83bb17e3 0xc3401180dd1039) (w 0x242a40ec5cf061e 0x2e6c39c490b8446 0x2ffe117852e97f7 0x2f62de80bd0b7d))) (q (q (w 0x21b421f81a109ad 0x11d41f084770be2 0x300608a8497096e 0x17dc2d1c5a30fc5) (w 0x8ac1a38bfb0146 0x30163b388669807 0x3400a80170e15 0x30260ca80a2980f)) (q (w 0x1952605c3c50a15 0x2cea606c633097a 0x4544e04b3b8aa2 0x67c0c780a2981f) (w 0x27c631889f0831f 0x17cc608c1111209 0x10ba609c8ed0df2 0x4fc4c1804b08ba))))) (q (q (q (q (w 0xc3c16c80d70bc6 0x261c08a85cf091a 0x26dc3b8860710a6 0x216457785470c06) (w 0x13a42a48b870f56 0x181c4298987022a 0x2bbe30189b70ee2 0x180c57789ff10b9)) (q (w 0x2bbe08a8b8693ff 0x1eac4ff849710b1 0x26dc3b8898715de 0x27fe301860710a6) (w 0x1e3a60ac60310b1 0x1dc44ff8c150332 0x1daa4ffc603136e 0x1541f64c15936e))) (q (q (w 0x27fc0938c14982f 0x30664db86070ed2 0xfa260dc5cf0619 0xee460ec5c10862) (w 0x3086303884c983f 0xed4051805f0019 0x11c118822f0982 0x25844f78a2b089e)) (q (w 0xf7449f808b0a96 0x19ec60e405f822a 0x1efc22e85730982 0x178c44f863f08ee) (w 0x26d416c8bb707a6 0x151c187859b0a92 0x45402f89f71062 0x27fc2e485cf0c02)))) (q (q (q (w 0x1fb461084e91832 0x13064f382d98c12 0x269a446c88d0fdd 0x20c4589854f15e6) (w 0x21540ee8bf10776 0x8e44ff86071322 0x1fb426082d91832 0x66450e42d98c12)) (q (w 0x1e1c4ff860511be 0x181c2e788fb0c0e 0x23442f889408983 0x130425b811511a3) (w 0xf1453748df93fe 0x254c2398a2b01a2 0x23ee25b83dd0a96 0xddc47d89530b01))) (q (q (w 0x18cc00b437787ba 0xf6c1f545818c62 0x21d402586dd08ba 0x66406b80dd028e) (w 0x151c2468779061e 0x76c0e583770fca 0x1c8c1a88c1b16da 0x181418485cf11be)) (q (w 0xb6426082390c0e 0x180430489ff1832 0xddc46f888c86ef 0xb6460c86090b9e) (w 0xdde2a38bf285b3 0x1da4610849b1225 0x27fc3038605136e 0xddc41844c185b2)))))) (q (q (q (q (q (w 0x26dc3b588550932 0x27fc45884a086ef 0x128627484c105b2 0xf6c1f480ad0865) (w 0x207436b86ed08ba 0x20c4376c547061e 0x173c25084990e86 0xb6423f86070c0a)) (q (w 0x130416c83770982 0x1c3c376876286ef 0x13041bb8497092a 0x26dc2e782d908fe) (w 0x27fa16cc6070c0a 0x1e1a1bbc2d91396 0x8bc202860700fe 0x28d4086815b033e))) (q (q (w 0x18cc5e087a10666 0xddc2f986350c62 0xd1441f86070c02 0x1fe4ff82d9182a) (w 0x4545e085f311d9 0xb644ff860100fe 0x1fe30487ed182a 0x1d6c24b81a31489)) (q (w 0x1fc30489b713c6 0x1da20adc2d913fe 0x304c1d7419f95f6 0x67c1a281a3107e) (w 0xb6403f866502b6 0x1fe4ff8607136e 0x1efa02fc49900bd 0x19c602415b83c6)))) (q (q (q (w 0x2e1c41f81111806 0x1e8c1a389ff0c02 0x26dc303876900fe 0xb6603f87a4833f) (w 0x17dc32f84710675 0x1544296852b0bde 0x67c4ff86010b36 0x18243f682d90456)) (q (w 0x5460a880d485b3 0x45425b849711a1 0x181c4db87550f46 0x1fe16c807f13fe) (w 0x1fc0cf822b0dcd 0x1fe30089ff05b2 0xb6403f812713c5 0x1984600407f93fe))) (q (q (w 0x45425b84750092 0x2e0c24b86090fe2 0x25ec30089b70ede 0x1fe03f860510ae) (w 0xa6014803507ed 0xcca093c4f117fd 0xcfc115819f85ee 0xc5e1c8831685b3)) (q (w 0x46406a869f169d 0x8c419d437788a2 0x3bc3bf43918c3e 0x1b8432444a181d2) (w 0x17dc19944c197a2 0x8ac30f85510a5e 0x187c5bd44f1868e 0x18060ed8b368b9f))))) (q (q (q (q (w 0xf402089bd0e7d 0x1b9e2118a688d3f 0x2bf408280cd061d 0x3745af87028ddb) (w 0x18ac187830d0b26 0x5a4541864f125a 0x1ada2c9caf5071e 0xfb410f83db0db2)) (q (w 0x1540588ac10492 0x2bd42c989f50576 0xdb4400462b8a8e 0xa8421586b78f7e) (w 0x118424c88310c56 0x1d0c41e831f0242 0x18ae23f87d70f4a 0x29b236cc0e51105))) (q (q (w 0x2ce418a82e905d6 0x1efa381c1d5113e 0x2004381881d86da 0x27d415d83a7070a) (w 0x20f428881210b26 0x26f22c9caf50e86 0x29c437386970dda 0xeac1d482bb071e)) (q (w 0x127442683e50b26 0x144418f81210c56 0x1e9457a8743107a 0x21643c4847f0fae) (w 0xe9c05789f48b27 0x164e2c988128c57 0x71c18682e30665 0x187c03685531202)))) (q (q (q (w 0x2382373c3470456 0x13c2446c22b0c3e 0x164c3738aef07be 0x189432544f18fae) (w 0x1b9e54d88008b27 0x187c1a082f712fd 0xaec5fe48b189e2 0xe9c49b89ad0c96)) (q (w 0xdac40083851512 0x1e944588625109a 0x204c27888590e86 0xbdc1a0898b0f12) (w 0x2f92278c61f09e2 0xf543c048b18086 0xe9a46fc78d11a3 0x2ad44fa8385015e))) (q (q (w 0x18b4173842b1512 0x244e05489f491f7 0xa8457a838f0496 0x24b615a8a5303aa) (w 0x1bb24a9c5130bb5 0x27d24bdc68b0d2a 0x25fe1d383a90576 0x48447d892d0d6d)) (q (w 0x215c29f8743107a 0x1f5c3c488590f4a 0x702496c81309e2 0xbdc37941c1854e) (w 0x1b9a4d3c341054f 0x1b9e3c485cd06d6 0x24b640987a5125a 0x21624dbc36b100d)))))))) (q (q (q (q (q (q (q (w 0x18844bb492d925a 0x2bdc19c49cb822a 0xc0c1bb49e7907e 0x27de0c58c0886ef) (w 0x27fe03381950279 0x4f40c5c18b0145 0x287603080ef13fe 0x11a42ea882d0a3d)) (q (w 0x272e17b89ca905b 0xc72522c0f30639 0x2002534c2030bfa 0x6042158a6d883e) (w 0xddc00c8061027a 0xdde1a3862111e2 0x29b2577c0e90031 0xf841bb80d71116))) (q (q (w 0x1acc10e43778932 0x2c1419c46b38cde 0x27fc0c54a6d8c8e 0x10ac40089190f12) (w 0x1274036813d0302 0x238a0c5c745068e 0x3bc5774af7868e 0x2bdc57dc78915df)) (q (w 0x9520c5c3770316 0x147c10887671142 0xf5423685d90baa 0x11fc3a288310a7a) (w 0x2d621bbc84d0fae 0x2e4c4fa885509ba 0xea41d382ad015e 0x2e4a450c743107a)))) (q (q (q (w 0xbac3594b378ece 0x13742ed851d05d2 0x191c3228b3710aa 0x8e400d88a1071a) (w 0x27d2322c7450e86 0xea41d380af0562 0x7cc5b488549143 0x2db43b3825496db)) (q (w 0x6411186390f7e 0xd1c18f81210c8a 0x62322c8130e8a 0x14dc42a890b166e) (w 0xd1c32287450a6a 0x10ac5ca862a96db 0x2db4400862d070a 0x204c3a1883d0242))) (q (q (w 0xddc2248aa90956 0x4340888139109a 0x1f5c0c580f9022a 0x13c442b892d068e) (w 0x3cc00c418b9026 0x1efc47c885486ef 0x1272278c1fb0406 0x80400c462b9396)) (q (w 0x177419a49cb83e2 0xd1c27882f7063a 0x96a278c92d0316 0x272c00c82230ab6) (w 0x1b427880eb01e6 0x62c49683470c56 0x156c3b3825e89e3 0x44409c89cb093a))))) (q (q (q (q (w 0x62c2788115021a 0x4e649683470e8a 0x28a0c5c22704a9 0x7bc12a82c1059e) (w 0x13c60d5851e893b 0x113622680c308d9 0xcd2315c7010b29 0x4e442c492d85ee)) (q (w 0x17e452d89828273 0x296e0318a5a96db 0xf825bdc4dd1789 0x1314379814314b6) (w 0x27e252dc621022a 0xdac3c44bb7814a 0x2d565aa84fe978b 0x1ada5e8c0f30765))) (q (q (w 0x4843c4870311f6 0x1e943eb8743107a 0x43419a46b79026 0x204c37386b691f7) (w 0x45426246b78f4a 0x1b9e22183fa898b 0x13ca1d6c3ad1059 0x1dcc3c6877509ba)) (q (w 0x2f9600683ce905b 0x2fc608680e90285 0x23ac0778175166d 0x1b45f885591216) (w 0x3bc1d94b37868e 0x45452d84c511e2 0x21bc47d4bf3868e 0x242c1fc83c911d6)))) (q (q (q (w 0x23ae03683470ab2 0xd1c52d80e917e5 0x1534526890097e7 0xeb2526c22b0c3e) (w 0x2fca1d6c53d07aa 0x2bdc5774bf38c42 0x3e40368af78286 0xd1c1d689331062)) (q (w 0x2bde1a38af697fb 0x19140c0842b1001 0x4441a38bf1028e 0x10ae409806d15ee) (w 0xc54111849d02b5 0x14dc21580d715de 0x2bdc0888745068e 0x25340a2415b80da))) (q (q (w 0x28441d4442b94da 0x2b742ec8647061e 0x14f421580f908da 0x1a32215c3ad07aa) (w 0x29b434c83a90162 0x12c07c86ed07da 0x14f41ea842b137a 0x10ae255831f0242)) (q (w 0x20c40ad8b3710a9 0x11245fe84ab0856 0x4e43c48bf3109a 0x1d0c41e86b7068e) (w 0x215c4098b950e8a 0x2fcc3c4415b8c4a 0x1adc09c815b13ca 0xc0c00c415b8fae)))))) (q (q (q (q (q (w 0x10ae30f85cf066e 0x10ac086896f0031 0x8ac30f834700c2 0x2bdc0888c048857) (w 0x10ac3c48745068e 0x56e35b813902b6 0x10ae1a389bf0ecd 0x173e075810d0285)) (q (w 0x3e40a188f106ed 0x21344f283d5137a 0x173c26288571062 0x4e435b834702b6) (w 0x3cc51e437787c2 0x19161018557063a 0xc7434cc0f10f11 0xbdc1bb85dd1396))) (q (q (w 0x1adc1a3815b0b9e 0x23c45e843778272 0xd1c08a8a5b098a 0x236c100825e898b) (w 0xbdc1a3855b0856 0x20fc26283e311d6 0x1adc1a3815b0b9e 0xec2215c3770272)) (q (w 0x22ec48583c9008e 0x173c1fc88db068e 0x2eb42ad84c5868e 0x10ac2ee862107c6) (w 0xd1c0ad82f706ee 0x262a09cc1390d6e 0xd1c09c83778c3e 0x4e60ad82f70d6e)))) (q (q (q (w 0x19c02182f70e71 0x14dc1ea8a288857 0x20c4426885513ca 0x10ac0ad46ed90ae) (w 0x1912215c6b70272 0x17a403682f7068e 0x1b402586ed0bba 0x4e40ad842b0c42)) (q (w 0x187c39c442b8d6e 0x4e402180670856 0x4e60ad82f70d6e 0x56e17580dd061d) (w 0x216216cc61f05b1 0x11440a841398272 0xe2c1c287de82a3 0x176c321851c8857))) (q (q (w 0x1f041dd87b68c87 0x1bb61e084fe8d6f 0x236e2c682110a59 0x2ef45fc893b13d5) (w 0x27d24c5c21b0a7e 0x43c0a849bf8162 0xfc1914151860e 0x3a40a84307807a)) (q (w 0x27ae2f68ba482a3 0x28460fc820d0e5d 0x291a376c1df0dd9 0xf4c56f4a298436) (w 0x86c29f8521114e 0x29b6089847494b7 0xc3256fc0d710f9 0x28b257bc821039e))))) (q (q (q (q (w 0x12c2174b3783fe 0x193a217c25b0a5e 0xa0a327c427084a 0x394188428381ba) (w 0xbf4075831c8623 0x27d25dec019174b 0xea405782951506 0x20f4090864b1296)) (q (w 0x2f46312838b0e86 0x176c59385150c95 0x1fb228ac2e50716 0x4e6409813917a2) (w 0x145429884631359 0x100a231c6250716 0xea447380af0522 0x3cc3844403874e))) (q (q (w 0x4e442c451581d6 0x239e2b1863e8273 0x8c29880c30805 0x2c9e22485da8807) (w 0x7ac3258aed14e1 0x1b8c3568b390ac2 0x9427c88211356 0xbac18a8973126e)) (q (w 0xc3c31285d905d2 0x20f43a180e313d2 0xc3a4f4c1390ed6 0x1340974aa39546) (w 0x2a8e59c8aa297a3 0x2fce0ee81d50dbd 0x204a5f5cb3917d5 0x8043b049e993d2)))) (q (q (q (w 0x15542e04bfd83e2 0x2a9619f8aa497ff 0x300602b85470495 0x300e228811908ed) (w 0x2f42604c5850b8d 0xbcc3504bd181c2 0x249a350c7171272 0x129c325492783f2)) (q (w 0xdd43c444a79472 0x304e0c286889273 0x2faa60ac5fd10a9 0xe9c1d482b10306) (w 0x2f165e288009833 0xac45f54c1b870a 0x20041d38a8b183b 0x1d0c41e878906d6))) (q (q (w 0x1f5c60d89390f7e 0x190409c876b13d2 0xda43ab49398746 0xcc4a849e98eba) (w 0x8043864027804e 0xdac3b94a8b8ee6 0x1482610c7971837 0xeb429e83d50c8e)) (q (w 0x2b72612c4831847 0xeb429e83d50c8e 0x1db45fe89d6984f 0x4141dc83bb0182) (w 0x1a2c4fc8695015a 0x2e5431f858f0ae6 0xf5425589bd0c96 0x1c3c18f83ad0a7a))))))) (q (q (q (q (q (q (w 0x28343b486250eca 0x15cc5d587569853 0x192c31f88f90b1a 0x15f413a4bab8c4a) (w 0x13b44938257038a 0xdac1ba8a550446 0x1db4101831d0ea6 0x1d8c2ad843f1756)) (q (w 0x2eae17b89391852 0x2ff418e896f14a9 0x26b42548b4f0ea6 0x144417b83e507c2) (w 0x12e46014b4f8c42 0x194035863b0146 0x15e43ab890706d2 0x19041118227126e))) (q (q (w 0x156c24a862105ee 0x67e310819e80cb 0x283c601406580ca 0xc7452a802701ee) (w 0x88c032876d0406 0x1d8c24a855b033e 0x2eac310883f169e 0x19631282f71272)) (q (w 0x11240cfc4810811 0x241e24b8a028c77 0xf5425580ad0a45 0x148e3c587870776) (w 0x213c47c83750f79 0x1c342768644941f 0xf84501882e8c8b 0x230e2ad88c2969f)))) (q (q (q (w 0xdd43db4bab87c6 0x2ff6419878111f2 0x126c03685590989 0x23e41ba87c29853) (w 0x230a615c85b0f1a 0x20d41f1849b00da 0x2c1a153c939054e 0x3c40a34b07975e)) (q (w 0x4541f14baf8332 0x126c03688c30286 0x30b611182569187 0x156c3b38b7f0145) (w 0x45c0a680d496ff 0x2dfc1138256985f 0xc52618c55b0ece 0xdb43c34c3388ba))) (q (q (w 0xea40b4897e986b 0x94410497f95ea 0x2860508a1e986f 0x90a61cc0570491) (w 0xfc12442438422 0x2b0455e4c3b8076 0x2b3e0c18ace957b 0x1eba61ec16913e9)) (q (w 0x109457f4c3f86d2 0x221257fc839084e 0x287a442c015001a 0x60c6094c4185ca) (w 0x310e2b985bc9827 0x23e4622c36d0f79 0x18844b14c478f0e 0x244e01d891292c7))))) (q (q (q (q (w 0x1932624ca770259 0x27a43ac497f92fe 0x1de41b587c693d3 0x31361b487749897) (w 0x61458b4c4f86d6 0x3e44de4c518756 0x1d5c20f87bc98a7 0xa545f5887098ab)) (q (w 0x192c1d383a90956 0x226a438c625135a 0x192c43883a7052a 0x25ec49948718c4a) (w 0x226e24186470ac2 0x28a4bdc715064d 0xc3a5f5c0450236 0x19c12a4c5785d6))) (q (q (w 0x1f3617b87cc98b3 0x27c2093c61f024d 0x186c4e049f18c2e 0x317630d8b3e98b7) (w 0xe42606c6191819 0x8e4457439185fe 0x249e2fe892698bf 0x11ea601c6211805)) (q (w 0x1fc298447b892e 0x303e1a28c0e8a63 0x173a5d6c34d1759 0x184416945cf8682) (w 0x18ee308863a85a7 0x2682617c303185d 0x154c21c4c6180fe 0x2dce2f68b728873)))) (q (q (q (w 0x2fea5f6c61f17d9 0x4424e4bfb868e 0x14ee29d8a28893b 0x250ec0071439) (w 0x186c43640018472 0x118e306846290db 0x2d024dfc421137d 0x18344c54a298472)) (q (w 0x262e3108c0e8c1b 0x14ea5a0c61b17f5 0x150c510453b8c26 0x131603684c49443) (w 0x1a8252dc61314b5 0x2bc61e46a18f3e 0x1cba607c3a9074e 0x303c3264c3d81de))) (q (q (w 0x1c4c3bd8c638c5a 0x318c4024c658c9e 0xc9a631c64f0e96 0x319e0b28a830ba6) (w 0x31a600680171525 0x240e30789031319 0x15b619f861f0ad9 0x1d72635c33f06ed)) (q (w 0x1c3c4bf838506d6 0x180c31287530eca 0x27a61c289e898db 0x180c31f88710af2) (w 0x31be31287650e1e 0x31c63ae836b0ea5 0x180c2fe8065070a 0x1db2032cc6d0eaa)))))) (q (q (q (q (q (w 0x196636806518de 0x20b61b4836b1059 0x106020803f0a3d 0x14fc11c85111059) (w 0x31b61b5878a905b 0xdd43d8482d905a 0xe143bd84f318df 0x29fc26e804112fe)) (q (w 0x31ce1c2897e89e7 0x13cc63ac7471006 0x180c29f8a7f105a 0xee446c44f38c4a) (w 0xc7419980d71462 0x9243c381c70422 0x244c2b986f30496 0x294c150863f071e))) (q (q (w 0xda41b58775056a 0x20b62fe8af505ee 0xa8463bc9130495 0xc743d881c7056a) (w 0xe143bd80f106ea 0x31e657a82f7071e 0x31941ba8a530e35 0x29fc4168c7912fe)) (q (w 0x18942fe860315ea 0x2eaa279c53f09e6 0x1bcc3d1882f00da 0xbdc23f8483091a) (w 0x156c01384c4905b 0x18ea013c8c30936 0xdac262c7870a46 0x1a7c0138bfd0a7a)))) (q (q (q (w 0x29fc60d89a707c6 0x24e4288882d172a 0x3ac38645238c06 0x80c5d68927063a) (w 0x24dc3b985730aae 0xbdc29185fd06d6 0x148e03284f30c4a 0x1e5c461c38510e1)) (q (w 0x306e301879f0e2e 0x191c1c28ac90a35 0x283c31d83d5181e 0x2ff4246869f098a) (w 0x13163018a7f172a 0x131429e85371065 0x306c4d383e3004e 0x180c49c86250a22))) (q (q (w 0x3ac322402789e6 0xf8c18e8c2901e2 0x306c4d38203175a 0xbdc29180270bfa) (w 0x13cc30189390a22 0x23e447f402780ca 0x2a6c3ae40658ea6 0x1db4377875706d6)) (q (w 0x1d52032c75300ca 0xbdc3b7806506ee 0x1f0c1ba878c80cb 0xdac47c8c4c898b) (w 0x244c121833289e7 0x294c1508af5071e 0x13cc6364243856a 0xe145448c6289e7))))) (q (q (q (q (w 0x1c6c6394523900a 0x1dea322ca7f0f62 0x189453f871318e6 0x23e4322837511ff) (w 0x31d2507c6250c06 0x18942798a0f1082 0x252449b44f38c06 0x1dd430f8243038e)) (q (w 0xda41b587830f1a 0x90a4a4c5fd05ee 0x29fc322831d038e 0x23fc30f86ef01e2) (w 0x13cc2fe89490a46 0x19430182f70c4a 0x3cc106831c80cb 0x180c15387a88487))) (q (q (w 0x3c45348c2a854f 0x13ce17b878d0f52 0x148e1aa888d1841 0x29fc38b88c31841) (w 0x191616c86250c06 0x146a446cb5f0619 0x230e1ea863b0c8e 0x3e43238b1d0671)) (q (w 0x23fe1ea89bd0c76 0x2ec2490c1111241 0x25262aa80630792 0x1b420f83771755) (w 0xeaa507c49b068e 0x29a61c6838f18ee 0x2d7254dc0350761 0x13ac5e34ac98322)))) (q (q (q (w 0x240c46d832295eb 0x161c55d48db8202 0x2cbc4c64abb8876 0x2c762c385c6931b) (w 0x2632253c60f094d 0x138c28d498d8202 0x15dc4d24b2f8ac2 0x24c41de8aa2972b)) (q (w 0x2c4449b4bab81c6 0x1ddc1b687ac9623 0x1e425e3cc4f1763 0x1b7a5fec77306ea) (w 0x12c439e4c1b8ac2 0x30ae1b587869853 0x31ac3cb4c4d8ffe 0x194627880518c7))) (q (q (w 0xe144f48341004e 0x23e417b83090716 0x27a461f842a93d3 0x1e724f4c38b11f2) (w 0x15142a1883516ae 0x1d4a5abc2ff0a6e 0x31963ae875706da 0x28a636c8f9070a)) (q (w 0x163402384c70546 0x241c324855d0676 0x188420f847b022a 0xe3c3018c47095a) (w 0x14441f0862505fe 0x311e1b687b6898f 0x120c4de88c311be 0x10458b80a5098e)))))))))) (q (q (q (q (w 0x1bc45ab851109ba 0x180c3128a7f0d16 0x39426f8b1e898f 0x26f434f83d91332) (w 0x12b423084490906 0x1bc408284c70982 0x1b8c0ad86d70d2a 0x29fc2b98bc70d16)) (q (w 0xe2c3128b6b126e 0x2d52263c603071e 0x2a1c2604b1f83ba 0x13fa543ca7f0d16) (w 0x39426f85db0616 0xc2e22483bb1332 0x4541a3847b13cd 0x2b43ff879707a6))) (q (q (w 0x22e41858b1f014a 0x1894141863f0aea 0x1f242a1848d0776 0x131c3fd87270ff2) (w 0xe3c1c2860318da 0xc2e4f488f9071a 0x11ee3d7836d0ef1 0x23e418584c78856)) (q (w 0x148c42d430b8716 0xc241a0802700ca 0x216a4f4c7ef0eda 0x107c1bb884f184e) (w 0x1a6c3d38105068e 0x1d1c3b68b950e06 0x24dc3f782ff1082 0x1f04301848d02b6)))) (w 0x1e2c4f487d906da 0xe1418588331006 0x185c38f0716 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,102265320046633),(2,1823976541990731780),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,123156175143044),(15,468400752277372933),(19,3732416507834865081650099069026328),(20,8560226109437932511365),(32,531481937547378695),(44,9740061028098951421956),(45,193140408490553001469529890820),(47,77077544427637189358575769),(50,455617249491560678362609688600),(55,70125077104573321095487640),(56,900812294115631236),(63,974901),(65,47833319415828),(69,8523368657784315240595),(72,14942214005766452543494),(76,869292046204256390),(80,1787958191875891206),(81,95668115996806),(86,3837319124235667931153),(93,1004400035360940166),(94,1153052362330144913),(104,1062977070777917636),(111,1787958191540346886),(129,118780171758322814623465476),(130,10256632915856673923090),(131,10256777031044749778962),(132,10256777044239291965458),(142,819743653069250706),(143,963857191877664914),(147,1044962120432017571),(156,1144037463540572278),(157,70124191552762045392953493),(168,968376734759198867),(169,999919527893885085),(173,434195),(177,1153061708850118891),(181,47282624094231),(186,7969822189595405746312),(188,128655344099495),(196,499956736397221924),(197,55617340003333672759754888),(199,869290396399902854),(203,88521223381056),(207,4353895523839958990921),(219,140754603131115),(222,52594619603403980974112900),(223,1053968771944571045),(224,126455314186407),(263,4706083584322330994628697533776004),(267,12952436780),(270,10846928735012546469922),(271,10847144912193109418018),(281,9408879927316784357544),(282,1035923583082487970),(283,1035927981531652258),(288,302090315692188616834932785170),(289,73752924434039987816833157),(296,4381418948600595886251992049705010),(304,2474723866150409149111769376186391),(311,129208119943341),(314,1053944579265757355),(315,1053944579064422533),(321,48383075459091),(324,737829794609565677363315097612),(336,35737148137504),(338,1076457628526428294),(339,38219037295324167170404901648255688744),(351,14905257468874591666192),(353,869292046472691846),(355,1040457421293019305),(358,7121222428106892509237),(361,463926292795432998),(364,127005875413161),(387,4161200135),(389,68917073653656781081534488),(392,55528894382085),(395,36876259239769118265982999),(401,34088551759894),(405,1787958192546947078),(408,1044961020786155693),(412,101167352037526),(439,12953493548),(443,1040432681274720425),(456,1040434330542137494),(457,31435318265738591692202009),(460,38387748600715076633305108),(470,455617247167162834287646662729),(472,887298196832829572),(473,109412279795844),(474,950348591616016516),(475,1022406185653944452),(479,3837377684774920298501),(486,125358017413317),(487,112163609419908),(488,125358017388676),(491,179226167279687),(492,179227241021511),(493,179227241136199),(495,14362935495),(496,15436677319),(497,15436792007),(503,534850852836411352306643288212),(512,27179958350),(513,19607695126727539442308243745109352454),(514,923326993851793540),(516,35667112131297494145056841),(517,218258830065735),(518,986377388634980484),(519,1058434982672908420),(521,128657491853447),(523,1153052362061488304),(527,968376736504160409),(532,35738087776304),(533,837769594772398143),(534,8523409190730717511876),(535,2743307479841811935775876164741025327001182276),(537,22549241872),(538,9445746394416463552672),(540,69823436044571310682349701),(550,4353827965996116385811),(554,119861130453138),(561,4685936913316963606581),(562,292185285143130405016711774231),(570,999917878962077846),(573,102816551452716),(583,328785314934104084),(590,55616971036922052972101768),(592,7895936133009253769302),(595,4990047236500343923828955613192247),(598,192420910907422),(599,192422991355934),(608,4686022498755065725022),(609,1008928926708973726),(610,126455984734252),(611,6715186835721309044780),(623,3726688202134600597508),(627,14905446649199623692322),(631,1013405584475791494),(632,35667149065323534627414051),(633,569508035411300766027046764584),(638,486445941138989091),(644,1062977070777794724),(647,1153027618821636249),(650,9371761230047717007486),(657,8523238036351483289640),(658,128106528039079),(662,1071984270166769830),(664,34088551882774),(669,495452590638030889),(691,499958389490360388),(694,8523220020303370723478),(701,4686022498755333808183),(704,140204578537635),(708,133713543764444681722424107014),(709,1067481769849749549),(713,69826908110910),(714,1648386740300103726),(721,631423777496863933121885970598),(722,1144045712696983726),(742,15033868332),(743,7969817698090406273160),(768,3557105669),(774,4685936913316762279977),(789,1765480330611736622),(795,1013405584475758726),(796,6899906537418279641241),(797,56631157776457),(801,2576158204948905274243567503949862),(802,8523220020299947319336),(807,8523472958),(808,48383075459092),(813,140754603065566),(814,4353895520541424033814),(820,69825297129527),(821,247601307516997993676629131268),(822,26106216526),(823,1769933346462285828),(824,792728652910952501),(825,1254513719845685608452),(826,1805962143481249796),(827,26911522894),(828,14610172612439680614406),(829,97318390186118),(830,15089787958356128956422),(831,109963310071866),(833,106115355811898),(834,3350797),(835,139650124464172),(836,14462598659850004201478),(837,26374651982),(838,14794640053176776130566),(839,3252551),(840,1315893708236805254329856215789287278739849222),(843,3252503),(844,123157450268821),(845,3350807),(846,3219739),(847,117655663738887),(848,3407598335811705138308266290446340),(849,1153061709118529719),(852,2498849),(853,3350817),(855,3252517),(857,133711428365661822899751796740),(858,292185285143085369019565654038),(859,1026930677746540588),(860,3350823),(861,262457192598933338478252089362),(863,3350827),(864,193133457167108237248782532614),(865,1013431975439237273),(866,463906499706937385),(867,20469071950),(869,2555776747748960717202868393869318),(871,89070240825351),(873,3252549),(874,30225802132279410737332228),(876,14646953503998741725190),(877,89070240825423),(879,490950640211181612),(880,61030009716782),(881,26575978574),(882,1148547112696766647),(883,8560262138234951311496),(884,1153061707440644297),(886,468429893160738821),(887,127008962420909),(889,968375087236792473),(891,900808995714924616),(892,106114751643782),(893,774708206148550700),(894,486445941139071012),(895,1071984270166646947),(897,351309911013269510),(898,756693807639068712),(900,1144003375592931454),(901,1026909785281298532),(902,89070912028804),(906,1769944893548969988),(919,1035916984536039526),(920,126456052408487),(924,74355690216364324613652614),(926,609137229680181815514833797252),(944,729666712316706840),(947,97318121750662),(959,963859390498111574),(962,128657491853468),(973,810737003167514676),(976,69822587350213885338714246),(986,864780198695960640),(989,77077802713584914564235398),(998,99517815881782),(1001,1026915284315185189),(1009,74357719596934553090203814),(1012,126458199769207),(1019,837758600931737658),(1022,1053962173263855674),(1028,51682885427225),(1031,9408947490659057287334),(1037,1026913084486623269),(1038,123157852954668),(1039,62870636635070970534658181),(1040,1787958192546824196),(1041,7416383839136856023180),(1042,1148520721598988442),(1043,67103352950441143751065734),(1044,12949965645805820968966),(1046,569520426937854326717668859944),(1053,3246910701343672049672),(1055,12349530247),(1057,74355727132375418844422291),(1059,77379554490087312689700998),(1061,1148549307223376006),(1072,123159665246297),(1073,3468384250457521315862),(1074,4058752127206357917737),(1075,8523224525002375504008),(1076,7379512873936181411912),(1077,900820541996081253),(1078,77380661420831975677231238),(1079,887309743919513732),(1080,38387748555682380974981126),(1081,884795),(1082,1841990940500213764),(1083,11878801470),(1084,1941626),(1085,3911061043090265522180),(1086,3691421716),(1087,9076798003793328914582),(1088,3959857188),(1089,1787947744971767812),(1090,1053962173263970376),(1091,486445391383207977),(1092,1153045214564450449),(1093,3959857172),(1094,14646953512796176924678),(1095,77379443674465396205240374),(1096,8560118005452541993105),(1097,1044961022799421613),(1098,108311895277650),(1099,463904850171019305),(1100,549504032302317589),(1101,172883050760391930179433814137700423548952),(1102,55528894382125),(1103,29140413947945),(1104,23576451838462769070538758),(1105,109964116205640),(1106,1049448671051579432),(1107,4058752127205888016406),(1108,48383075442708),(1109,4949492321115697447237826419957798),(1110,604186980938614244832480403494),(1111,126457260343401),(1112,905319193217540233),(1113,35667370430758769427669033),(1114,1004372544080232558),(1115,23556079694),(1116,3911061049688140677126),(1117,8449514108801221181593),(1118,833265447134036008),(1119,9445804952208547520681),(1120,56631627382820),(1121,314472437127551913360146112575),(1122,833258850064269364),(1123,8412530542063915925548),(1124,69218419556783805007446152),(1125,97318120980524),(1126,1148544913740734662),(1127,8523364146487569604777),(1128,900805694293991495),(1129,8707908161613006905520),(1130,1031448023216431277),(1131,32039744327098150898679812),(1132,5839028244),(1133,574474000999981850562608422937),(1134,9445881513402145833161),(1135,1035937875927687239),(1136,1107988325019869350),(1137,828762948092846230),(1138,869295345141883030),(1139,8188158051),(1140,9076622342513851834518),(1141,4990039804325714370577877165088902),(1142,1148555359436677303),(1143,30240126828564),(1144,9076626847213192241302),(1145,70124191579785292424700040),(1146,1148544911861424294),(1147,8188108845),(1148,8523653165),(1149,9076626847213796139155),(1150,9408902454662380519569),(1151,30575955898482970423111046450465284159),(1152,70126220757662197494259848),(1153,4685968438514153873433),(1154,1148519072331612310),(1155,8302034750497363517593),(1156,9003074085041173471428),(1157,70126146975197199200444552),(1158,557138004857645290602078904473),(1159,1031425481348817032),(1160,8560118008751278309512),(1161,2877899259225504415753),(1162,8560118009301034098824),(1163,1153045213155164313),(1164,6899911046515867852950),(1165,9445881507353758081174),(1166,9371810715761507786807),(1167,1153061709118447831),(1168,67102282895142189979115673),(1169,73752924434039987816964244),(1170,1148541614534426769),(1171,1062977070777671843),(1172,69822948237334),(1173,9445881511201578803369),(1174,1107986675685302422),(1175,571991241496346666),(1176,40136738250777),(1177,531476438982516758),(1178,1144045712361414830),(1179,1040492),(1180,123153826103361),(1181,54429986775078),(1182,59380540940324),(1183,8523364151435908800665),(1184,1148555359436939479),(1185,1153061707910537414),(1186,77078097843478997297979561),(1187,1099007517265797316),(1188,1031448023216103557),(1189,69823350890544),(1190,10805059646),(1191,1013428677374386329),(1192,8560302678878136598664),(1193,36876591429803774273183794),(1194,604184865318429923084078465157),(1195,702619819073323024),(1196,1153027618821578897),(1197,3557064729),(1198,59380608049188),(1199,100063477383175),(1200,1040457422434017446),(1201,7932928714643804045465),(1202,193135270555792614949463916548),(1203,32439150157865),(1204,73753035317191153861034117),(1205,328785314464317460),(1206,531457195314110505),(1207,1107986675685204131),(1208,9445795929614049476777),(1209,396361851749179417),(1210,73753182900152593737392292),(1211,9076622340864785719446),(1212,1053968771273293926),(1213,118781315487992126812241924),(1214,3246955742287815188500),(1215,2576168112699537440103499034722310),(1216,3837377679277026476052),(1217,7969961829224420925593),(1218,59380540940361),(1219,17047142519),(1220,1099008066954502308),(1221,968380035307593881),(1222,35666558697440188184322073),(1223,752158315597078536),(1224,125359359328361),(1225,3691421732),(1226,3800475178429438803972),(1227,454911946379567124),(1228,55531176271892),(1229,1130504673822130342),(1230,1144008871808704613),(1231,6778478637),(1232,531454996156563478),(1233,609121814252370951897644081160),(1234,27381284942),(1235,118209782390937),(1236,70125113957525223174881433),(1237,1751918947952803844),(1238,69826907979838),(1239,123708548587673),(1240,837765198806908986),(1241,1153027619828342944),(1242,140203236565190),(1243,1144013821691543610),(1244,1008908574669512745),(1245,1099004218328064201),(1246,531473140380385302),(1247,2988579723667761725446),(1248,1107988325019869334),(1249,30240126902313),(1250,128654404575399),(1251,106115422928950),(1252,869294787197771817),(1253,1008905833676054674),(1254,25994561772635407880601604),(1255,30575489467444036638753360534628352070),(1256,9076626847213796319401),(1257,55617339931263982684496008),(1258,139650930270334),(1259,1062975419295539364),(1260,9076798002144061104275),(1261,55529028624425),(1262,140754602934447),(1263,9445881512850846253229),(1264,9445881510651823202480),(1265,14362787959),(1266,15034138713),(1267,6789226070776260771984),(1269,999917878962077875),(1270,7969822190145161560087),(1271,8523395679932774949014),(1272,140754603040999),(1273,1044961020786090153),(1274,23575750731575332173905926),(1275,783714856385847430),(1276,38387305910397899165007878),(1277,125357748199465),(1278,1044961020786090148),(1279,55616823408919120069165201),(1280,65289410679062857581273236),(1281,8191327264457341984921),(1282,1130538758749741206),(1283,100617260425342),(1284,9445881484811621900447),(1285,968375087236792479),(1286,14362542169),(1287,68009493786714269895958681),(1288,8486533697737938059366),(1289,66195256380948201331654803),(1290,5973172277),(1291,19607857361241940465230311890937233412),(1292,102266796204086),(1293,8449410519962276364451),(1294,55617007930405251917725829),(1295,3557179417),(1296,59380406493220),(1297,3837377679277832085574),(1298,1148555360443678815),(1299,3837386668332527419400),(1300,8302012224801839775785),(1301,1148547113166889158),(1302,1112518865903722660),(1303,3959857177),(1304,1112518865702125732),(1305,4353823444802960932889),(1306,1053962173935091798),(1307,1148548761762881719),(1308,69822948237350),(1309,17248559260),(1310,73753035317191153793925252),(1311,8781695141208057897161),(1312,1071983718397567139),(1313,1107986125795172515),(1314,73751264213560904868110469),(1315,4353927054535982620710),(1316,1148524020201029792),(1317,3837170490052855488520),(1318,69823915515782244624121992),(1319,219908701601822),(1320,1053962173263740972),(1321,35738289020969),(1322,815240603533221912),(1323,262457192598933338477446610948),(1324,274836592991787141226437853188),(1325,67103352950386161659338793),(1326,1053962173263904832),(1327,1053962173263806516),(1328,3837107435809445978117),(1329,3800295016303744548899),(1330,463926291654434857),(1331,218259903807559),(1332,2576123534768385345906498634809368),(1333,56631627423780),(1334,8191327264457341788313),(1335,1053962173263822902),(1336,119688341966159519812812806),(1337,29140078370836),(1338,48380189507591),(1339,1107986125592780823),(1340,1053962173263708200),(1341,106115020029976),(1342,9445881513402212679855),(1343,69827176611919),(1344,23576414872910430543675398),(1345,572024230804463647),(1346,136127569858535245814340611962074212384772),(1347,38387896309801498419314718),(1348,35738087710761),(1349,6678464537692285845544),(1350,3246847647099859902472),(1351,1328580582979977220),(1352,3837233542096906035205),(1353,619044377583409274917980520580),(1354,48380659310599),(1355,4353900032386247475235),(1356,3837251552646923583513),(1357,887299847174111366),(1358,129208120172745),(1359,869289846576250933),(1360,3246910701343672049684),(1361,2877930791019294539780),(1362,9076622342514657271831),(1363,1153045214564786336),(1364,6308945942),(1365,1153045214564819104),(1366,3837125451857222836232),(1367,9003074083391569952837),(1368,1107991623487627430),(1369,1148524020133961894),(1370,549474892626935839),(1371,531457195313979417),(1372,35667370430758769427931209),(1373,1013422629254963357),(1374,727940178934492593807220350984),(1375,3837377679275214405637),(1376,468400752277348360),(1377,604186074354943536046485864613),(1378,224308627095611),(1379,864790644794064940),(1380,68010047171014384816431240),(1381,4501537032622733484067),(1382,9003074083389556687011),(1383,119686534126683053747281926),(1384,3837170491702391414819),(1385,8052374120802385627220989945462790),(1386,9445881507353758081184),(1387,8412192734150725451792),(1388,6346157368208307503120),(1389,262469887574431397696359268368),(1390,33249297426088779860983830),(1391,9999671349),(1392,31435318297265438485454873),(1393,123157450342549),(1394,531476438982516806),(1395,141302546022500),(1396,8412553066102185599013),(1397,35737349333009),(1398,35736879570961),(1399,1008895387510186133),(1400,8449446550408495513658),(1401,8375794705194437501081),(1402,1099007517265797284),(1403,14646953510046995103748),(1404,2109588495269298967992738181750792),(1405,123156175200405),(1406,10256632915856673923093),(1407,117656267997263),(1408,1153061708850094302),(1409,55529028624429),(1410,6161744005855139651654),(1411,38552277319775392979926055206345834629),(1412,70124486732196270763475077),(1413,1787958191875850246),(1414,609122116668419397081599647780),(1415,486447590608248900),(1416,69826438283313),(1417,1040454672580264008),(1418,73753182891143743202042029),(1419,38387305833824612012654598),(1420,549504032302317587),(1421,549504032302391315),(1422,9445777915215808430253),(1423,468429891147571241),(1424,486445941139087396),(1425,1582159184632895982664006456360964),(1426,59380608049220),(1427,549504032302620722),(1428,1769933346932170758),(1429,463918595274367001),(1430,269901456819034912740255776772),(1431,4353922552585689817158),(1432,193135270740314107678650736649),(1433,2393542227302386215730607370190868),(1434,215512735539230),(1435,9113754549483296104617),(1436,876589),(1437,9445804952208480247977),(1438,725127920196157448),(1439,1107988324952621206),(1440,9408663734191557648528),(1441,140754603163879),(1442,1148555359906701527),(1443,725127920196173844),(1444,13423386765),(1445,1108014716520554662),(1446,8560158544446459527332),(1447,569519521424157798756376035400),(1448,119989614077765957342773252),(1449,468429891147571236),(1452,4353900032388126613551),(1453,55530236583956),(1454,65288746528717261757423752),(1455,14646953507848106164230),(1456,7248191524),(1457,55528894341156),(1458,6778429485),(1459,486445941139251220),(1460,57181383073837),(1461,876645),(1462,7969961814379738636420),(1463,1112484776747786402),(1464,8560118005452542083217),(1465,70126220762173494709846185),(1466,125358017388681),(1467,7969822190145161576581),(1468,4381495706021261492624337459609732),(1469,56631627194409),(1470,1153061708850012379),(1471,60755311621173496046141574),(1472,70125113957525223174865049),(1473,15436791927),(1474,1153061709118619823),(1475,1040432130579177622),(1476,864791745782644800),(1477,130307430326404),(1478,9371761233896812986494),(1479,9445777915215808602288),(1480,70126146975193350909526149),(1481,8449514110450958409861),(1482,224307687571501),(1483,8560118009301034123397),(1484,9002839869818506813587),(1485,1107986675685277831),(1486,7785341243557791547526),(1487,619044377583625478490983645330),(1488,1153061708850118843),(1489,9408668240540568248489),(1490,9002839869818506780819),(1491,9076640358562769789097),(1492,9002835366218879410324),(1493,2878020867411566338054),(1494,9002826357370692771973),(1495,68010047175524581379350664),(1496,102816417218604),(1497,1148555360443310255),(1498,631424986976139918658319859870),(1499,43828246911458822951649286),(1500,140204578537530),(1501,463901001746030614),(1502,604182445806381054213051588740),(1503,1148548759414038623),(1504,9076667379610442473622),(1505,3246955742287815188502),(1506,15033868346),(1507,12549783596),(1508,463897152649986056),(1509,55529297059885),(1510,1153061708850028766),(1511,13540261456164526620678),(1512,396339309344661509),(1513,9999704117),(1514,59380406493204),(1515,1941631),(1516,74357424408490929508909206),(1517,1148553157863235759),(1518,1148553157863170223),(1519,38387195193896963911598121),(1520,391847256133115929),(1521,1148541615004516551),(1522,1053962173263970501),(1523,531454995149824019),(1524,1031430429688012966),(1525,968374536876777616),(1526,8523224525002509590672),(1527,4353679326865300561939),(1528,65288783485254154289569928),(1529,4021867632513694113829),(1530,572013781484757033),(1531,56631627194404),(1532,463904850170945558),(1533,9076622340864785719440),(1534,99517076963368),(1535,8781713154505847677104),(1536,328789163828871193),(1537,999917878961954963),(1538,69822255308815611099938950),(1539,1053967671761666148),(1540,9445777926760881848493),(1541,73753035317191154129772708),(1542,1153061708313092311),(1543,28714866200691005316071430),(1544,9408668240540568117401),(1545,118477608307068424572575750),(1546,134705208270948),(1547,31435318297265438485454865),(1548,2877984843562349699078),(1549,499959488733364268),(1550,2877984836415524159494),(1551,4827797863492606607893446817030214),(1552,99517077078056),(1553,30575955898482970423066009903496159270),(1554,3732416491514034475471374341627942),(1556,4990052186446854482382583170777220),(1557,117660295012438),(1558,70124486763723117422739619),(1559,7748456757111532191891),(1560,60755311661705892692476038),(1561,4630945828),(1562,117660294946902),(1563,14647025572040153538566),(1564,3837251556495415623705),(1565,57177826205703),(1566,69519212080070323577438310),(1567,842273198023557164),(1568,3691421721),(1569,1153052362061512813),(1570,963873135131279404),(1571,900822740347977772),(1572,609121814252091692985545334792),(1573,102816551452724),(1574,117659891580986),(1575,12550840364),(1576,314468809390691221609814106118),(1577,680108420825276486),(1578,56524034350026942025400344),(1579,3556933651),(1580,55617081717386495296479377),(1581,1148520721666203798),(1582,1148520721598955670),(1583,126457259827241),(1584,30240126844950),(1585,69822329095798504349450280),(1586,83566776385560),(1587,4686004453566807547935),(1588,5071211541165355067697819817230470),(1589,1040432131384688809),(1590,5608382211090079539224),(1591,837769047029792812),(1592,99516003336216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480834,get4 s2480834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1941538c4f18c5 0x23e417b8341004e 0x27a6184838b070a 0x27a421588f9187d) (w 0xc2c63683e50716 0x2d5617f8a0e93d3 0x1f4c5abc2bb14d1 0xe341c78ad90f22)) (q (w 0x206c5ab87728fa7 0xe3c3e9836d12ae 0x30cc58f47d3871a 0x29fc3e94ad983ba) (w 0x1894301863f0aea 0x1dca3e9c2ff141e 0x1f4c2a2879106da 0x1f4e17f8a0f1762))) (q (q (w 0x1e5c3ff83471219 0x18fc3248ad91136 0x1dec3fd86250c06 0xd1c16889a8921b) (w 0x151440287970456 0x12a448685350a6e 0x1f243bd81990d86 0xe2c1c287d30f62)) (q (w 0x11ea3e9c8f9071e 0xe2c3e9842b11f2 0x1f4e4f4830b18da 0xc241a0802700c9) (w 0x21043a3870280cb 0xdb43e0490d8f4e 0x1943ec878b121a 0x200c17f8a0f0f4e)))) (q (q (q (w 0xc2c3e9876d0fde 0x24e2185c38b070a 0xc2e18587d38c06 0x2436013852309e5) (w 0x1940138c6309e5 0xe2c18482f70682 0x1c3b049a9870a 0x25fc43849e9801e)) (q (w 0x25fe312860310e3 0x283e3b2870f0616 0x2c7e3e8871f12fd 0x61a56cc54515b1) (w 0x2bc54182bd0d52 0x192c1d383a9052a 0x180c31288f90d53 0x19142794b5795b2))) (q (q (w 0xd0403280270682 0xc2c5ab831f163e 0xf1c00644f3941e 0x113c21681271526) (w 0x22c1ee85f90be2 0x22e3108a9d127e 0x13cc3a3884112fd 0x156c2e243c78616)) (q (w 0x24fc2f1808a885b 0x193c391897e8117 0x21c21e3c30b078e 0x189430183070c9e) (w 0x1aa2183c3c70616 0x784551430b8c06 0x220a1e3c45b062a 0x78414444f395ee))))) (q (q (q (q (w 0x1afc05384f30006 0xeac5ca88b90dc6 0x30740ad89371672 0x1d5c1b587590007) (w 0xe343a9875d06da 0x1c3c3b28385071e 0x3940f083148513 0xa244bf464589e6)) (q (w 0xa144c7650e1e 0x193e1c6838f070a 0x1cfc3998c250e95 0xd1c20f8b5506ee) (w 0xfc391872705fe 0xe141c5864f0c06 0x2bfa327c7d30512 0x872354c7e7083e))) (q (q (w 0x23fc61186b9036a 0x1f543e787db172a 0xe2c49b890d0c06 0x20b43ea41b5871a) (w 0x2d541bb81b50906 0x8e417f8347083e 0x6d61c586250d52 0x312a35fc36b0ef1)) (q (w 0x1f4c354864f036a 0x6d6312838b0512 0x26a43fd864f0f91 0xe1414481b50fbe) (w 0x158c47f41b58716 0x193e3db87c30dbe 0x243c51680670e71 0xd1c41f855703fe)))) (q (q (q (w 0x1ce43278c548e73 0x13d430189370ae6 0x193e17f834706ee 0x193c241848d105d) (w 0x1aa423d841f16aa 0xe2c0da8625060e 0x21ba20fc7d30512 0x243c39c89fd00c2)) (q (w 0xd1c2c281ff107e 0x6d420f87df0f62 0x155c14483850716 0x180c53f41b5860e) (w 0x61c34586a6883f 0xea459c82b91506 0x193e3128603074e 0x1a9e312860314fe))) (q (q (w 0x189418546a9836a 0x1aa40da82390617 0x1aac0c382a0836b 0xc5ca80850e2e) (w 0xe341c78385036a 0x180c49b862514fe 0x146429f8248810b 0x12a457286490982)) (q (w 0xa840cc89130d86 0xe3c3c98777056a 0x1aa63018a7f071a 0xd042918027054d) (w 0x18844d1402780ca 0x1f54489853f022a 0x1aa415a82a1150e 0xf9417f80270f26)))))) (q (q (q (q (q (w 0x29fc1c6838f0716 0x312c3018b390c4a 0xa243e981b5010a 0x5741f740278716) (w 0x177c2f183611306 0xcec0e085070a12 0x21617f8621022a 0x160c2be8c2914f1)) (q (w 0x1c1427681bb010a 0x188404581510676 0x1dcc3d18199022a 0x25242aa849b0e32) (w 0x116c18a415d85fe 0xa243e9815d03aa 0x9c2418307036a 0x70439183c68383))) (q (q (w 0x189420f80270716 0x6ec2b980848383 0x1e6c19d863f09da 0x6640a881150c42) (w 0x1c843bb87d50116 0x6d417f815d00ca 0x25242aa849b0c4a 0xe2c14487d3060e)) (q (w 0x120c0e0838b1896 0xc3e44027804e 0x10ac4d487270ff6 0xe141c7838d004e) (w 0x1b0a013c6a70512 0x226c0cc86490952 0x2163018a7f0ee6 0xaec538832b1615)))) (q (q (q (w 0x12a436181810756 0x226c2b186490bb6 0xc1c27a87d30dbe 0x29fc1c7838b0512) (w 0x1a7c04284490c06 0x6d414487d308c2 0x216301838f0716 0x342045cc350f79)) (q (w 0x12a423b873d078a 0x15cc2af85610c92 0x45431081518dbe 0x180c53f84f502bb) (w 0x126c312808b08f6 0x5743ff41c18716 0x24dc04281c10856 0x126c31284f514fe))) (q (q (w 0xc1c30189490aaa 0xe1401382890fa6 0x15540e08936810b 0x54431f415d9292) (w 0x10ac3ff81150c42 0x214241841f02ba 0x155424d862509ea 0x1f4c18386031292)) (q (w 0x2161c280270512 0x1e4c3cb83690f21 0x2ec40328c3e82a3 0x26a43e4415d8512) (w 0x5420e0c3850856 0xe1401381b502ba 0xa2404281c10716 0x12a40c086c2804f))))) (q (q (q (q (w 0x21630189ad0752 0x13d43258c1b126d 0x107c3128603060e 0x9c04241518c4a) (w 0x1f52013c7d30512 0x2432042c7eb00ca 0x1e5400187930682 0xe2c1c7838d0f2e)) (q (w 0x1e7c38b864f070a 0x2bfc34f87028007 0x189430184610906 0x92c29f8a8682bb) (w 0xeac53f8b391226 0xe3c15a86250c06 0x5760ae81d5071a 0x2b0435c83d5043d))) (q (q (w 0x151c5ca83ed0492 0x19435f421f8f9e 0x1a7c49b89bf043e 0x120c57f83ab1226) (w 0xad4312860308c2 0x7041c6838f0716 0x9c0da800302ba 0x151c4c7421f8512)) (q (w 0x45431087cf0676 0xa8448982ff00ca 0x21462580650fa2 0xe340ae81c1043e) (w 0xc15a838b071e 0x1a9c14481b5004e 0xe141b687968007 0x6d43b987910616)))) (q (q (q (w 0x2a3c55e40658006 0xeac534891303b6 0x56c1c6838f0716 0x29c436c8b0a810b) (w 0x230c17480850576 0x13d436f85630bb6 0x11240ad8a7f060e 0x151c30184610d3e)) (q (w 0xe1462387f8810b 0x28a042c0850f02 0x13441f084450722 0x11c24b89211406) (w 0xbfc08a86210676 0x306c324415d8332 0x87e53f81b58952 0x8bc54983cb0f09))) (q (q (w 0x113c068877504de 0x5741f085e30be2 0x87c6018a03104e 0x11c24b857309ea) (w 0xbfc08a86210676 0x14940da890681a3 0x454310833b01a2 0x29fc27a82ff0116)) (q (w 0x2622045c6030c4a 0x11dc57883e10bc6 0x19242548c031406 0x125c08a86210ac2) (w 0x22c3d887ff0dbe 0x189453f838509ea 0x21426385730c06 0xa2418387d3126e))))))) (q (q (q (q (q (q (w 0x19400180270c4a 0xdb43fc40658716 0x21624687b70f02 0x2140328bc70381) (w 0xc0138289070a 0x141a001c00302a2 0x10fc5ff40279586 0x13fc59684fa80cb)) (q (w 0x8840e2408589be 0x34603580be8117 0x2a141e188a90371 0x2b6c5b585630aca) (w 0x123c11f823d0da6 0xe3c3608a7117a2 0x4bc0558a95071a 0x4be24889370756))) (q (q (w 0x255a0a8c62514fd 0x2a5460e415d86d6 0x5720dcc3ab036b 0xe3c59c81b9030a) (w 0x180c2488151071a 0x38c5e341c1989e 0x87e3018151025e 0x256a110c0e31761)) (q (w 0x176c5e3823d986e 0x192425684490106 0x1a342b185610dea 0x88453a8adb159e) (w 0xe3c0a8821f030a 0x24dc31281c1071a 0x6e210fc6030922 0x6e6248860302a2)))) (q (q (q (w 0x2b6c071871f162d 0x87c59c81b9030a 0xe3c301849102a2 0x5720dcc1c1071a) (w 0x24dc32582950ac2 0x60c1d380af0c4a 0x57630181b90752 0x38c110871f1839)) (q (w 0x192c14a856115b6 0x2bc0a88625126e 0x6e41d48183074e 0x5760ae86030922) (w 0x5741c28c6f0ef5 0x2ce460e8c508373 0x8f456741c1871e 0x38c50f8651025e))) (q (q (w 0x1c9c0e081b90f92 0x12440a88385071a 0xaf2097c15d0c06 0x1a7c60e41b98d8e) (w 0x17d41f084730383 0x170428389890996 0x155c1018a2d0b7e 0x24e415680650bfa)) (q (w 0x1a843cb40658c06 0x6e447c8ad700ca 0x456d80db01c2 0x12a42c682950ac2) (w 0x24dc4d6864b0ae6 0x5740a881210c4a 0x60c0c083a7015e 0x180c248812f0752))))) (q (q (q (q (w 0x38c38f88b880cb 0x192c2b0829515b6 0x60c312893700ca 0x4bc1d383a9015e) (w 0x196301849102a2 0x18d4097c661123d 0x6e6254880882bb 0xeaa10fcb6b1171)) (q (w 0xe240da42218526 0x1a2c36441b58922 0xcfc3d3423d8742 0x1e3c0978788847f) (w 0x9be1aa836b189a 0x2d1432b861b0fd5 0xdac3c742958cc2 0x2aa413742a78c6a))) (q (q (w 0xd5411e816f02e6 0x1940da82a71672 0x6d611083ab189e 0xe2440488b7095d) (w 0x15bc4e2422180ca 0xa140108072847b 0x1cfc45c4021850e 0x9be032826e80e7)) (q (w 0xee411a81c30a19 0x26d42fe8319067e 0x1e2c62d8c5d08be 0x15e407c812307a6) (w 0x845548ae50ae6 0x26943788685095e 0xdac3c787790d16 0x884365828d052e)))) (q (q (q (w 0x1124303869f1672 0xd54032826f08c2 0x6d41d281850306 0x151c61c40218922) (w 0x1941538020836b 0x181c5724021989e 0x8840ae88388443 0x212421184250922)) (q (w 0x86010883d00ca 0x26c2068c76701a1 0x1fe4553818d0336 0x185c2cf88051656) (w 0x12a433086590cb6 0x1f7c3ff877b1012 0x22e2137c12f0042 0xa1659c8c1d15d6))) (q (q (w 0x1de414283750f5d 0xe041c1837f0fce 0x4bc4f1869f04de 0x84400426f8922) (w 0x1fb215ec26f054f 0x9bc15e830b86fe 0x195c25d884a84df 0x29415ec6610cb2)) (q (w 0x194503831f0d96 0x1c9c137861b05ee 0x1ffa18cc0210ff6 0x5bc0b98aa9025e) (w 0x3443cb432b8042 0x1e40c087f90002 0x1ff41d5877b07aa 0x166c2cc8221100a)))))) (q (q (q (q (q (w 0x25422287ff0952 0x247c32c865716fa 0x12440908661057a 0x186c17b8065140e) (w 0x8419583190526 0xc66010880104de 0x4195cc1d0d81 0xf143c0438d814a)) (q (w 0x87c31d841d0f16 0x2d43c3878d0f0a 0x1114052838d0336 0x108c5728838816b) (w 0x1e8c03c80d0871b 0x29e21c7c095146a 0xcfc1dc87911576 0x48c19a8083050a))) (q (q (w 0x281c1c78aa901f2 0x60422282f700ca 0x1dcc5528aa8871f 0x249424f838f0f0e) (w 0x2d41d581810002 0x1a7c31f8573071a 0x12a42cd85991706 0x247c32c865716fa)) (q (w 0x12440908661057a 0x186c17b8065140e 0xa142e640b58c52 0x2d41c7c83d0e86) (w 0x9bc18c83810706 0xdd43e240b58042 0x21243a7878f050a 0x201c1c0838300ca)))) (q (q (q (w 0x8403280b504df 0x17c448d8bd8816b 0x13ba18cc4b70bce 0xe4632d84d50b3e) (w 0x105c2e185830ab9 0x136427782a30462 0xe421e3c43b093e 0x11418c43cb8876)) (q (w 0x12dc32d83cb0b36 0x1ca41e543ef8cc2 0xfbc3ff88090952 0x19843ef8bb90ef6) (w 0x29bc1f78778883f 0x170a215c6310c66 0x194c3d784c78cf6 0xf2c14285730976))) (q (q (w 0x1c8c21d87790c7e 0xdfc53787e70e4a 0x198420f83810706 0x18c431986230042) (w 0xfbc3bd441f816a 0x60415044cb9772 0xdd43cb87b10002 0x2aa407c8335067e)) (q (w 0x1ffc3bd83cb0952 0x179c0908bb90996 0x19842f98065140e 0x207c06b8b468a47) (w 0x10145458075063a 0x3e42ef85f307de 0x12dc32d859b0632 0x1d611c84450cc2))))) (q (q (q (q (w 0x1d4292c3910f09 0x179c19f896f0ece 0x46408d86310c66 0x166c18c8beb088a) (w 0x198425b865b0b3e 0x1a440c08bc280eb 0x18fc4ab856309aa 0x1dcc3c686050a7e)) (q (w 0x188c1f787130f06 0xc6407c858d08c2 0x198425b865b0b36 0x111403a85250922) (w 0x166c18c8beb014a 0x18cc25b865b0b3e 0x19450384910c62 0x1eea08cc6610be6))) (q (q (w 0x46e25d86530ece 0xa9424f855b11f9 0x13542678a09034e 0x69e330865b0722) (w 0x10fc3c2849f108d 0x15cc08d81a70876 0x48419f8ba30c7e 0x18c431986230746)) (q (w 0x19842f98065140e 0x1e4447b87a68237 0xa8c43c85c2834f 0x26ec0d3800109de) (w 0x69e21d83c706ea 0x15cc2e182ad0755 0x1e8c00081810c7e 0x69c19d80f91552)))) (q (q (q (w 0x4841e584a90ca6 0x188c2f385df0bde 0x19842f98065140e 0x131a0d3c43b0236) (w 0xc6633084bb0ca6 0xc644dd849f099d 0x15cc5b587750f16 0x255c3898783050a)) (q (w 0x69c3b98aed0c7e 0x177c2f781210876 0x17cc0328a070c46 0x69e08c811b0cc2) (w 0x2e546038b1514a1 0x18fc33e821f0ae6 0xec436786db15da 0x3453c8581002a))) (q (q (w 0xe0c08c811b034e 0x17bc01085230702 0x18c431986230bbe 0x2d42f98065140e) (w 0xc2c40040b5883e 0x69e05a82a68233 0x69c1c08383071d 0x194010826f016a)) (q (w 0x1c7c10f87d88043 0x20e403940b58fa2 0x16640a98a5e80e7 0x196432d83cb0bd6) (w 0x40455484a90eee 0x18d4330891f0faa 0xdfc62087210f92 0x2df453741a78042)))))))) (q (q (q (q (q (q (q (w 0x157c51886611576 0x2a8c43d87ef0f5e 0x941dc84f90ae6 0x256c328863f038e) (w 0x174c17482eb0ef2 0x1f9c39180e3061e 0x124401081a70f8e 0x1fb462087d6834f)) (q (w 0x69e01081a704df 0x1eb42c2855511f9 0xab41498c1d016a 0xa16052871f0fa2) (w 0x1e4c1a98c5b1451 0x1ddc03c843501a2 0x1f3c14283ab0302 0x297c07c816f07aa))) (q (q (w 0x16641108aa90fb6 0x11143ea84a90b36 0x247c32c8657012a 0x48433082bd16fa) (w 0x1c840d3861b0746 0x105a03cc4910042 0xcd41a982530ece 0x194c55480f90676)) (q (w 0xf2c3ea84a90976 0x1c8430d866107de 0x18cc3188a5f0be6 0xe8c09080790eee) (w 0x2a8203cc021034e 0x118434f40d182ce 0x10941c64253890a 0x2eac0da81ea850b)))) (q (q (q (w 0xf0c047829b0526 0x1b2435886d10742 0x13e433780051356 0x29d4328863f004a) (w 0xba4175895b01a2 0x124418785d305ce 0x38c0d3831f00ca 0x843eb800580f2)) (q (w 0x94551881c80f3 0x20043c4895b0ca2 0x38c248830f05ce 0x2c720d3c743107a) (w 0x1e20dac43d05ae 0x130a002c005034e 0x1f1203cc17b094a 0x94551817b86da))) (q (q (w 0x12443c7895b0ca2 0x19407188490e9e 0x201c01087dd054f 0x1f745178065000a) (w 0x160328021000a 0x860e4821514c5 0x115216bc01518d1 0x4c0e185fb0946)) (q (w 0xb5e20982d68387 0x2892185c63b0f9d 0x30741d343198b1a 0x1ef448f87be8677) (w 0xe3e00283a88703 0x6cc2b2827d0d75 0xe9c31f80fb0522 0xc9c192835b06b2))))) (q (q (q (q (w 0x18a40028609156e 0x52c1ad41b385da 0x304c33e869d158a 0xe9c07d8291030a) (w 0xc9c1928ab70752 0xe461768609000a 0x108c25782911051 0x4044c688090646)) (q (w 0xf1e23084850d3e 0xfbe553849f09a5 0x18a4002816b06b5 0x104e2768aae82d7) (w 0xbdc5cd833f0e31 0x10ac0d984ca883f 0xe44626442b923e 0xe4639f88390fd6))) (q (q (w 0x2002215c6610855 0xe4221ac7ed0366 0xe461b584350856 0xf1c3f38c1d0f5d) (w 0xea41d38183030a 0xe4423086070d3e 0x1244002806506ea 0x1dec19d8bc68723)) (q (w 0x1e0c1d481b30306 0x141c887790e26 0x15542de433b8612 0x132c32c43918b06) (w 0x20046268661096e 0x29e221ac36b0c36 0x247c1e5863100ea 0x186c5be841f096e)))) (q (q (q (w 0x80c0df40758cc2 0x47c0698b990bf6 0x196419a85990976 0x46c19f8c6b052a) (w 0xc7c09080750f46 0x198424882f70c36 0xc744938ae280eb 0x15e442a82030aae)) (q (w 0x1734314863f0ae6 0x10d403a87a5067e 0x30743d8407585ee 0x60c0e040d38ff6) (w 0x1f0208dc461050a 0x20c5cc83c10406 0x6fe00d80e10df6 0xd7417a82f30ce5))) (q (q (w 0x6fc360828f06b2 0x46c5fe833f1486 0x6140698629050a 0x1a7c1d483a70306) (w 0x1403a84610c0e 0xdd41b584910c36 0xea40c0800080eb 0x14090836b00ea)) (q (w 0x1e2c2ad833080eb 0xee41de83c10f02 0xbd4179845f0ce6 0xd641ae80d70bb2) (w 0xcfc0fd828f063a 0x18a400087730d82 0x30745e387750ef6 0xe9c0c08183030a)))))) (q (q (q (q (q (w 0x1d438987830752 0xc2400281210922 0xcaa03ac33b05ee 0xea41d38183030a) (w 0x10c426a40d3800a 0xf5431d83ed0952 0x574215411b8302 0x1f5462087ea837f)) (q (w 0x1f6c5f087f08383 0x88425484d28657 0x1f92198c48507aa 0xcac19887cf17c2) (w 0x127c0e0838f0302 0x1de2195c0050242 0x2d6a198c7771882 0x1f943f7833b81c6))) (q (q (w 0x60c0c283c70f8e 0x26d44f183a9074e 0x6fc1ef81c10656 0x6fe00280650cc2) (w 0xf1c3e4815d0fa9 0x19430481b31882 0xea40c28183074e 0x12cc537415d800a)) (q (w 0x1ebc5538abb13be 0x38c3288c1d0772 0x5743e387230fce 0xe9c0c08183055a) (w 0x10fc33084910752 0x9bc0df8331000a 0x1f220d9c07502bb 0x42462d80cd02d6)))) (q (q (q (w 0x1f220b5c31f01f2 0x6b40d78a3706ae 0x85428e82470b1a 0x36c594814b09ca) (w 0x1a5c1a9816b12d6 0x19e411c80570d3a 0xe8c09080d30d12 0x14f4302871f0fa2)) (q (w 0x141d481850306 0x138c36f863e8297 0x52a0b5c5d109ba 0x15c08d87d5096e) (w 0x30740b58b5901a6 0x14f41d483a70306 0x1f3c3ed84910c0a 0x198400287d10e3e))) (q (q (w 0x19e405086c081a7 0x2d142cc82d68143 0x11f42fc85f1089e 0x10ec050828d17d6) (w 0x186c44484d51832 0xe9c25b866107c2 0x141d481850302 0x18d417384ca8143)) (q (w 0xe408dc86d143e 0x1cec08d414b8cc2 0x604444814b0142 0x12dc33080050752) (w 0x28600283a90306 0x6145ac83bd1645 0xba41d489310306 0x287c1d3853d0bae))))) (q (q (q (q (w 0x214439f8839105e 0x28603f80050142 0x201408dc36d0f85 0xf5437287f88297) (w 0x30645dc814b05ae 0xb8c173842311be 0x12cc21d8a1f0442 0x60426984d90952)) (q (w 0x198430d80050752 0x127c03f8253090a 0x34c09080a108c2 0x34e3308ad48143) (w 0x18a40a5cbc70f91 0x15545ac80b4835f 0x18fc2b985c70a6a 0xab460e816b035e))) (q (q (w 0xea41d38183030a 0x1f4438f87db0c0a 0x306462240b5800a 0x1e1c50f82e70ffe) (w 0x6be002873f1072 0x18fc01284f90da9 0xba4175895b0ca2 0x12141298a1f0ba6)) (q (w 0x38c03f83e5035e 0x141d4818101a6 0x70633086e8837f 0x10fc33081bf0169) (w 0x18c452f40a18142 0x12dc4a08c0d1556 0x2aa2129c59b0cc2 0x236426981230952)))) (q (q (q (w 0x1f544da87d90776 0x604129849f07be 0xea43e786610242 0x21dc4f04253800a) (w 0x19840028253087e 0x1f041b6880284a7 0x15cc14089890f16 0x194431f81c709f2)) (q (w 0xe9c2e982e712b6 0x38c0028491143e 0x6cc03a80a104a6 0x69e0d387d68143) (w 0x69a0d9c4bf0cb1 0xfda03ac0750142 0x18544c640a180d6 0x16a427784d484a7))) (q (q (w 0xb9c3ef426f8b3e 0x2f8442642d785ca 0xcc630d82bc8657 0x1f5a1a9c44312e1) (w 0x4ba195c7ed0656 0x87a097c0750bbe 0x60c0c283a716b2 0x181426e8537071e)) (q (w 0x10cc1f44357800a 0x19b434786eb07b6 0xea45b581850dc6 0xd7600283bb0a86) (w 0xd744188b131199 0x1d0c42a835710ae 0x17840978491107a 0xd7603a85fd08c2))))))) (q (q (q (q (q (q (w 0x4be1ae812f034d 0x17942358a770a39 0xf644de435d8bba 0x12a42c6835c8797) (w 0x177c2ee86590cae 0xf6e3308b4286bb 0x177c427835710a2 0x1fc21fbc12f00ea)) (q (w 0xf1c3f7835707b6 0xa1434f83a707ee 0x5740c181850bfa 0x177c0028065071e) (w 0x4bc4f1849100ea 0xc8c14883a682bb 0xe3c0c18185043e 0x1fb42fe810110aa))) (q (q (w 0xcac426883d0e86 0x4bc03a815d000a 0x177c2cd829482bb 0x2144426815d063e) (w 0x1d441c873f06ae 0x1f542fe884f025e 0x8fa148c12f00ea 0x127c29f80b50bfa)) (q (w 0x30740b584d906ba 0x111455480f9066a 0x281c32c82bd0952 0x17742f280650242) (w 0x604224815d0bbe 0x1a7c142838f0306 0xa4430383a7025e 0x198400280750922)))) (q (q (q (w 0x12a41f740b58a22 0x216c2fe87da847f 0x127c4928330852b 0xa544da88cd0e92) (w 0x8fc11083d3016a 0x177c2f081210cc2 0x1d41c7818102ba 0x2d609784910522)) (q (w 0x1d405a8c15034d 0xd5c53386e2816b 0x2aa411081231332 0xa1434f8b6b047e) (w 0x1244090838f0302 0xa4409786610c0e 0x8ac3f1423f816a 0x166c1d382b30f4a))) (q (q (w 0x60c0c28857043e 0x20f43a1838f06ae 0x178400280b5047e 0x57409780750bba) (w 0x2d409781ae816b 0x1d341ea87348307 0x249425483310442 0xf7c0c084d3136a)) (q (w 0x17fc1c78661093e 0x177c09081a7037e 0x574248812f00ea 0x1d60c180b50612) (w 0x21243a780051831 0xdd43e2806500ea 0x1603a80650f1e 0x287c17382a7100d))))) (q (q (q (q (w 0x1d403280050fba 0x1740fe8036800b 0x1762598152806f 0x19aa032c1e716a1) (w 0x36427940758356 0x95a05ac821061e 0x237c237412f83e6 0x60e11588f482bb)) (q (w 0x171a0aec15d0f0d 0xac41d341858b06 0x78406f41a7870e 0x3242ed40b5816a) (w 0x109c5e7859481bf 0x6fe0b3883a835f 0x181c1ea853d0a3d 0x6840c7813883cf))) (q (q (w 0xa462ab825e847f 0xe9c147827d0d81 0x18a431f8359156a 0xa9e4cf879684fb) (w 0x15e44ae42b18f4e 0xcae2a282b383b2 0x1e62198c2290b45 0xd5e40a87b303b2)) (q (w 0x2512015c02b160d 0x30221aec61b0aa2 0x88c24e438f8aae 0xf6e30b880e878f) (w 0xe5c1ac82990c95 0xfbe30d83328533 0xfde17b833f1245 0x107e31f8b2f0dbd)))) (q (q (q (w 0x180c3258b11074d 0x10ce1c2842b8c4a 0x2cc221ac36b0ef9 0x2fe429d8329053e) (w 0x150461c443d8436 0x11be2cd8ba088ab 0x15ea23ec6290bb5 0x181c3ea44858c5a)) (q (w 0x33c08e449d80fe 0x6ac52c40cf8262 0x28e4497864b0186 0xa6401183951252) (w 0x6b40628a56823b 0x24bc1ad864b0ad2 0x41a098c2990046 0x41e194832502de))) (q (q (w 0x11e2251cb7716f1 0xdda23cc451021e 0xf42257c55116e6 0x21ea20dc02f0836) (w 0x1b8a25fc1c903ae 0x131e27984c39672 0x25d2265c15b01ca 0x154c12d44e389d2)) (q (w 0x120c11044ef80da 0x14960ad887a8a47 0xc3206cc0d918ad 0x287a2b4c1cb05d2) (w 0x176a2b7c9730bb2 0xa6c489457b8ac6 0xe9c122824b02ce 0x15f42c1800c8b03)))))) (q (q (q (q (q (w 0x149422c857a8b47 0x178644582e700fe 0x1cba2f1c0050005 0xc3a0fac20703ea) (w 0xbb455a89930806 0x2ad4130863e840f 0xbb4304832706b6 0x2114130c62906fe)) (q (w 0xc0c4ff8b408bcf 0x2d022fac347021a 0xd1c180822318b2 0x7c4100872e8c2b) (w 0x23ea327c0f10bea 0x216a342c34105ee 0x7d43e1832b1422 0xa5419584c483eb))) (q (q (w 0x7d417b831d0612 0x217c2f18816898b 0x1ea434281f48d23 0x1e34078831d0c9e) (w 0xd04348861b05ee 0x7d640b80050ede 0x1e32327c0eb13a5 0xbdc5a08067175e)) (q (w 0x1dbc1a0869110ae 0x131234ec817000a 0x1ea4342878d01e2 0x1dbc1a086910c36) (w 0x2c92262c817000a 0xdd43e186918af2 0x20d42a183bb0f1a 0x215c262869d0936)))) (q (q (q (w 0x7d414a80050ede 0x1e320fac8170612 0x7d60fa829586e2 0x2f32262c3c11105) (w 0x5a4431469d8bd2 0x34607f812901a2 0x7d43f885e71009 0x1e320fac295102e)) (q (w 0x15e4510429586d6 0x7d614a81f48d43 0x4ba14ac2e706bd 0x1845c8412f8446) (w 0x63c5ee8b408d4f 0x198c524861b12b2 0x2d8a354c34305b6 0x19437146ab83ba))) (q (q (w 0x1b41a7825e8d63 0x56c26387c28d77 0x1f6c422874b06e6 0x9418a46bf83ea) (w 0x1cba328c0e50ca2 0x186c1a3806112de 0x1b0e11683328d83 0x19c36083031681)) (q (w 0x1b1e05483ec8d83 0x472365c62d0261 0xd9c402411d8c5a 0x1f6c071888b0f1a) (w 0x1dbc002881703ea 0xb161628a7c8da3 0x217a36ac9c30f51 0x16041d546d98006))))) (q (q (q (q (w 0x1b9448b8c5e8dcb 0x1e340cc8121108a 0xad442b86610da2 0x46c0fa87db03aa) (w 0x2b643ed46e98f1a 0x1ea2375c1f510b6 0x2d9408d46e98dd2 0x1bc60fa87db0f1a)) (q (w 0x1d9c47e884b0b7d 0x9bc32a47278cc2 0x25e402e84b30bd6 0x18d43a6857d0b06) (w 0x6f202ec8570cc2 0x28b40858361040a 0x53c15e817f0bda 0x1c9c04f80950976))) (q (q (w 0x155c08d827900ba 0x18d437486f110b6 0x1b443c681990e9a 0x1b4409086d910ae) (w 0x42e265830e80bb 0x201417388450e96 0x46e0fa87db00ba 0x39418681d30bc1)) (q (w 0x18a41738b5b0c7e 0x51c1e38c3c829f 0xd1c3608bf11592 0x6f642b86d10332) (w 0x126c0de86eb0f51 0x179c3f8814f106a 0x1d2c001885f0f1a 0x1b440908857108a)))) (q (q (q (w 0x17440281f50fb6 0x6f627a811b0f86 0xd1c08d890f0f85 0x6f442d85e70fe2) (w 0x46e368805d100a 0x46c360843310bd 0x201436885e70fe2 0x72c2f0411b80ba)) (q (w 0x18fc18680e5037b 0x18a408d87a9061e 0x1d2c02e880505ce 0x1760fa87db108a) (w 0x18a444081bd0c7d 0x6f60ad84c68237 0x17440b86bf0f19 0x7d43ed847f0ca2))) (q (q (w 0xb6c44f87a884df 0x17440b81f50fb6 0x128c1a287f0857b 0x1be415e817d05ca) (w 0x7d43ed874d05b6 0x134c4a78445122e 0x17440b81a30cce 0x5f642b826f0da2)) (q (w 0xd141a786d50fe1 0x2a7c3e1817d075e 0x1b4440b81a30cce 0x1740fa87db10ae) (w 0xd1400187b480bb 0x44003800f0e22 0x1140238c5d0ea2 0x143da4003907e))))))))) (q (q (q (q (q (q (q (q (w 0x44003800f02fb 0x26c439283670006 0x1c3404d8093013a 0xe0088007001e) (w 0x5f2049c00513d1 0x23a45cd89e9067a 0x1c022800f0f9a 0x26e39280470022)) (q (w 0xc04d8a2f0e41 0x1c441a283388137 0x1c9402380450136 0x4f41a387188137) (w 0x35c07281990236 0x114007830f0e1a 0x1cec01c8011000e 0xc17387250086))) (q (q (w 0x1c9402288e90e42 0x1c0078019008e 0x27600880930022 0x441a28a1f13d1) (w 0x27404d872c82fb 0x220413d81308137 0xe4187892f074e 0x27630183850c5a)) (q (w 0xcf439082e702f9 0x11419c87250006 0x272023c725008e 0x1c02387b505ce) (w 0x1d440018011001e 0xe392809b0c36 0xc39083410125 0x4400780070f6a)))) (q (q (q (w 0xe3928047107e 0x26b41c589af0e59 0x11d425484b70ea2 0x1d043a287350e22) (w 0x114241848d0922 0x11fc00186090092 0x12602b8a26808f 0x44003800f0031)) (q (w 0x26e39d82608127 0x27612280ab048d 0xd341bf8a530e31 0xdd409e87f70e3a) (w 0x1c3452a819906d6 0x11400780050e22 0xc0218011000e 0xdc438640ab8126))) (q (q (w 0x1c00780ab0e5a 0x2f4c39040ab8022 0x1c00787f70156 0x46c38c41318022) (w 0x1944388813d069e 0x1cec01c80451882 0x11c05587210086 0x3c00387f70006)) (q (w 0x4c4049819d0022 0x1160b283a88087 0x3c3fb809b0005 0x1c32023c011000e) (w 0x3c023872d0086 0x1c32021c011000e 0x1e0088007001e 0x1c7439d80390379))))) (q (q (q (q (w 0xc3c186802306da 0x1c841728043000e 0x16f2001c0030156 0x152402e40078afa) (w 0x46433805c801f 0x169201cc51107c1 0x14441f140438a22 0x24e274805c808f)) (q (w 0x17204dc59b00b9 0x14bc02e40ab8a52 0x5f6295805c8263 0x1720fac52d00b9) (w 0x144411b426f8a66 0x8d62888234846f 0x17213dc5110e61 0x152c02e42bd8a9e))) (q (q (w 0xf8e30f805c87c3 0x172219c5110ab9 0x153402e44c78aa6 0x13a62a8805c8997) (w 0x172294c61d00b9 0x8ac02e452b8c2e 0x14b62cb805c8457 0x172297c5a100b9)) (q (w 0xf7402e45338b3a 0x8be117805c87bb 0x172112c22500b9 0x8a402e45278a4e) (w 0x8c6118805c8453 0x1722a4c96100b9 0x1444457454b93c2 0x153e515805c8a9b)))) (q (q (q (w 0x1722a8c6ff00b9 0x1e8402e45539482 0x165e4da805c8abb 0x1722cdcb4300b9) (w 0x2d2c02e459d9202 0x16964a1805c8b43 0x1722f3ca3f00b9 0x233c02e46178dde)) (q (w 0x187e4f7805c8c3b 0x17221cc43900b9 0x49c02e46bf970e 0x1b06476805c824f) (w 0x172368c94100b9 0x233402e42338466 0x1b6646e805c8dab 0x172374c90900b9))) (q (q (w 0x14443f446eb93e2 0x1bc6602805c8ddf 0x17237fcb3b00b9 0x2fb402e405f80be) (w 0xb6616c805c8e23 0x17238cca4d00b9 0x14445a7442f885e 0xb1e163805c8e3b)) (q (w 0x1721bbc37700b9 0x236c02e456d8ada 0x129e253805c8e43 0x1720aec51102b9) (w 0x144401541838306 0xf6e1ed805c8057 0x1721aec35d00b9 0x13bc02e44af895e)))))) (q (q (q (q (q (w 0x138e271805c89df 0x172198c33100b9 0x110c050405d88de 0x143b040a18ab6) (w 0x11ee23d87de88df 0x2dda288c3d7152d 0x1c965b68115068a 0x28a393c1d91441)) (q (w 0xc31b40a38006 0x2ee00180ba8c6f 0xa9237cc0030df1 0xc33d42a58006) (w 0x1ca600188268cf7 0xed2202c0030809 0xc20743b58006 0x1036001840c881f))) (q (q (w 0xec21dbc003076d 0xc16143b18006 0x1cb600187668587 0x21ba2aec0030ab9) (w 0xc5ce472f8006 0x26600180988e63 0x63a378c0030de1 0xc475418f8006)) (q (w 0x1ce60018c308e6b 0x2a6a39dc00316fd 0xc4fb473d8006 0x8fe001823e8e83) (w 0x24f2001c0030d51 0x9c404546a983c6 0x39426f408b860a 0x11420142718506)))) (q (q (q (w 0xc1608880a2808b 0x8ac2774403943a 0x7542c04745868e 0xd1c1bb45818756) (w 0x1d2e08883388e93 0xeba3a6c61b1741 0x8b4122818f055a 0x28a3a8c3450422)) (q (w 0x13a40fa41b38366 0x1d8604d865483eb 0x90a3b3c2b51619 0x1a12121c34105ee) (w 0xbf400c476f8c36 0x444251478385f6 0x3c04983da8f1b 0x1e8627683b687b7))) (q (q (w 0x264c3d4c1e10379 0x1eee3df883d0e86 0x204a3e1c29f0b29 0x2d426147cd800a) (w 0x1dac3df883d0e86 0xd0c16d84ae816b 0x1f4e10883ee895f 0x147a3edc2ff07dd)) (q (w 0xc3417185d70fa6 0x21341ea87a900fe 0x20c429e883d0e86 0x2004173810a8f53) (w 0x4543f1cc5b0fa7 0x1efc41e87430f52 0x1ea63dd87ed016a 0x204c3d282b50b01))))) (q (q (q (q (w 0x48441e8345068e 0x20c429e87a90fd3 0x2d43dd87ed0f7e 0x2f6c3a882348f53) (w 0x259c17188010666 0x1e940ea853f113e 0x186c3df86630006 0x1eec3f680b5068a)) (q (w 0x14fc15a86e48007 0x20f439a87a503aa 0x186c05a81210f7e 0x11c3d487bb0fda) (w 0x6f2001c0031026 0x20f43a1847f0ca2 0x2d940018854837b 0x1f8a001c7bf037a))) (q (q (w 0x1d4641e87430fd2 0x1b44788afb0285 0x1d4429f87a5068e 0xc24c81150c36) (w 0x1eec3f687bf0f52 0x2bcc36a4003816a 0x1d420a1c3dd0932 0x4540a188310a86)) (q (w 0x1e942a387508287 0x215402f86bf1062 0x1b0202fc1150286 0x50e30d8345140a) (w 0x1702360cc5b1371 0x4fc03483f105c2 0x9cc3a08aef0afa 0x197c03c836106fa)))) (q (q (q (w 0x3c2a8861b0612 0x20041ef81bd0462 0x1b04196814312ce 0xf6c02f809b0b2e) (w 0x1fb405a86bf0f4a 0x18d400187bf0f76 0x1afc3d289671002 0x2d43dd87ed0f7e)) (q (w 0x26443a841438006 0xcdc2fb835c84e7 0x50c13983470456 0x1fb430d80b50f7e) (w 0xf7a0a1c0030f76 0xd1c0c186f100da 0xff2196c05f04e7 0x8c40518443037a))) (q (q (w 0x18c15e83db0792 0x44404d85530032 0x15e459041bd821a 0x6f442a8991066f) (w 0x44419687a503aa 0x165c19b8854837b 0x6f441883df0a8e 0x44419687a503aa)) (q (w 0x1efc001805f0286 0xe05a87bb0fda 0x49c00c801b10f5 0x3c17482eb0aee) (w 0x1e940ea830d0c7e 0xf7c47c8855058e 0x17e312883d0e86 0x27944de8a670985))))))) (q (q (q (q (q (q (w 0x1fc1f2884d107a 0x43408a805f01f2 0x4bc5c9801880bf 0xd9c3c441278132) (w 0x1e940ea88811002 0x49e2aa8345024e 0x49c41888610cb9 0x213402f88f910aa)) (q (w 0x3e40868111022a 0x9fc1af405f80fe 0x32c1b383131002 0x2bf40828789019a) (w 0x24dc5ca869b137a 0x21841ea83ad0956 0x48403f883d109a 0x20c43f683450c4a))) (q (q (w 0x32c4c587d28197 0x1fc09c883d0e86 0x1e92065c7ed10b2 0xf8c35f89c11372) (w 0x4e402f80cb068a 0x32e3f6885900fe 0x1efc41e87430e05 0x65c577813c819b)) (q (w 0x1e94471806d0f12 0xd141d180cb019a 0x216403f813900be 0x1eec3f680b50006) (w 0xdc43c440038f7e 0xc1b887d680bf 0x2ed2065c789016b 0x3364e2823d0822)))) (q (q (q (w 0x8d45bd892710a9 0xc3eb87bf0472 0x272c033825e820b 0x26c05181050f4a) (w 0x169c2d685b10b3e 0x209403c86590cbe 0x269c0868111019a 0x186c62d83ef00f3)) (q (w 0x188c31481391002 0x1f5c17b83410b92 0x316a066c0cb0006 0x1f5c1a0863500f2) (w 0x18fa03cc61b0006 0x3c4554105819a 0x15e442a85fd0126 0xc3eb81050ae6))) (q (q (w 0x32c40987bf056a 0xdec3a0813c820b 0x1a400c810d01d6 0x264441885fd0486) (w 0x8c411781050a8e 0x1f5c17b83410e22 0x1e410880cb0006 0x3c41bd40198f4a)) (q (w 0x21540e385fd063a 0x645bd853f0ece 0xbdc1a087bf0f4a 0xc3eb80cb1026) (w 0x2ef200cc0790c36 0xd042fe82430406 0x1e447b885480f3 0x1f5c3df80190446))))) (q (q (q (q (w 0x186c19980cd0006 0xc3eb82f70682 0x216430181388033 0x24da00cc0cb0032) (w 0xbb41ca8929062e 0x17c09c40798c4a 0x1f5c00c87ed0c12 0x10a4400405f8006)) (q (w 0x1efc15a80190fda 0x1e9405a881306d6 0x2d63c480030fae 0x2f12066cc0d07bd) (w 0xc3eb863f0c52 0x49e2ac8968820b 0x97c01585b50b35 0x1842ab850b0a0e))) (q (q (w 0x17dc2f982fb0f06 0x642fe8203063a 0x1f5c05a834d00be 0x15e408240198006) (w 0x1a643df801910aa 0x2d32001c0030fae 0x660f8822509d2 0xae17b833d0639)) (q (w 0x2b4c12480510cf1 0x2d61f188e080bf 0xc72082c38b0855 0x1f3209cc2f7067e) (w 0xe001876b0196 0x1f5a065c3031085 0xc0e381fb1102 0x5e414541439002)))) (q (q (q (w 0x6f62ad8b80832f 0xf3c2038081032d 0x155c03089fd04ae 0x20c40a78855121e) (w 0x1e241ba87d7037a 0xc41e874305a2 0x1dac31f85730286 0x2064008629000a)) (q (w 0x1fb417b81150ad9 0x181c30487d7109a 0x81a0a1c07f0c0a 0xd1c3eb87ed0232) (w 0x1d0c0a18081069a 0x18a4002876b107a 0x43462d40819002 0xc1b687888233))) (q (q (w 0x2dac29240818102 0x50e4c981d30046 0x264c1878045064d 0x204a022c2e500fe) (w 0x206001808106e6 0x1e220a7c6330365 0xdb400140818102 0x46c072830e8367)) (q (w 0x1e9441e87430237 0x6cc40082e70102 0x17343eb40818f12 0xe00182790102) (w 0x129a040c2e70235 0x1ac436f411b872a 0x81e44088730367 0x8be21184270a35)))))) (q (q (q (q (q (w 0x19ec31b84bb09ad 0x126c2aa85c7058a 0x8f63308585087e 0x8ba162c49315c1) (w 0x34a189c07f0a7e 0x10fc330892b0c6e 0x234c28186ba81a7 0x21242f1880d05b6)) (q (w 0x25441fd804701a6 0x155c24d806d087e 0x12440e0828481a7 0x212400180d30eca) (w 0x14f4415815100fe 0xc4c3cf807f045e 0x210429b822e8383 0x5420e0c07f0382))) (q (q (w 0x1a0402c431380fe 0xfb4011866f0476 0x14841878a1f02b6 0x20ac29e848d061a) (w 0x109c211842100fe 0x13942eb80890e6e 0x1440640598382 0x8f446a83278eca)) (q (w 0x34c44f879e847b 0x1ee42eb8a1f0eca 0xc4c4248059047a 0xc0e084dd1082) (w 0x108429c8a2280b3 0x151c16240d38846 0x8f60a888488383 0x1f9a162c5f10da1)))) (q (q (q (w 0x1ca407c81151342 0x16403f823b058a 0x1b4211dc4b7092e 0x8ec44087fb0c6a) (w 0x16403f81511092 0x12341f682850006 0x1fc2a381c10eca 0x8ee1f284230842)) (q (w 0x26c2d28be30cb5 0x13a418988490cc2 0x8ec3cf83e500b2 0x3436d423b8006) (w 0xa162c017002a 0x1994001419d833a 0xcb633380028627 0xa0cdc19b0005))) (q (q (w 0x198400141998332 0xd8621d8002866f 0xa1bec4b70005 0x12d400143f18966) (w 0x10ee25d80028823 0xa249c4b90005 0x1104001443f887e 0x129e26480028883)) (q (w 0xa222c4450005 0x126c00144b3899a 0x125624a80028937 0xa24bc4970005) (w 0x12c400141a38346 0x64e0c980028963 0xa0c8c1910005 0x694001418d831a))))) (q (q (q (q (w 0x6860d08002834b 0xa25ac4d90005 0x134c00144b7899e 0x12ee26a80028973) (w 0xa264c4d10005 0x155c4f9400389ae 0x8fe04b823e899b 0xe42267c66313b9)) (q (w 0x183c2424391886e 0x10263088408886f 0x122242c03f0d65 0x18440cf40498a82) (w 0x13460b38c66833f 0xb320aec6ef02b9 0x18b414c42cd8746 0x134e1d18a9e8533))) (q (q (w 0x308a1d6c60b0759 0x184c21e44d58c16 0x476307811c887b 0x135e24d81a30969) (w 0x28c37c85330b89 0x12d40bb81a509b3 0x108c2914177896e 0xdf45014503884a)) (q (w 0x15462a18a228a83 0x154e24684230842 0x2c022b6c43f0b8d 0x5422d3c61906fa) (w 0x7e436d45ad8c06 0x17262d688488b63 0x173621184210381 0x8f2117c4dd045d)))) (q (q (q (w 0xcdc424423d86fa 0xee41f445ad8b5a 0x28c45886e68be3 0xf7430f81130c17) (w 0x124c305460f8932 0x179c155860f0932 0xf841ee85490126 0x182e1018ba48933)) (q (w 0x2b92307c43b0df1 0x148c41c46138906 0x126621284230932 0x8e400282331019) (w 0x12643b2850300e6 0xffc044808f011a 0x18240a842338b92 0xed421c82c48c3f))) (q (q (w 0xdf4239844f08a2 0x125430f88490a9e 0x152430e82250fce 0x140c039852907ba) (w 0xffc047808d0112 0x1d94002880d07c2 0x8ce119879f0932 0x26c2cb80cd0b45)) (q (w 0xfdc3f3861f1092 0x28f4283850b0066 0x24c2d684cb0406 0x20ac11d87d10bfa) (w 0x8342d840cd8466 0xed4007850a876b 0x125c1be83b913b2 0x1d94295828507d2)))))))) (q (q (q (q (q (q (w 0x182430f85cd1092 0x123404984230842 0x151c11d87d10bfa 0x8cc41580cd0f3e) (w 0x90c0158326850b 0x17f42858a3d0066 0xc9e415823b0fa2 0x123421184210be1)) (q (w 0x20ac066879f0a8e 0x18cc2e440cd8466 0x160c16284530bf6 0xed406689470a0a) (w 0xf8c17b800f064e 0x1f442fe82850fce 0x24c119882b0476 0x125421f83f2819b))) (q (q (w 0x12541f9423387ba 0x10ec32d423b87ba 0x109411d838c850b 0x1ca11dc43f057a) (w 0x23404484830466 0x8ce15e83ff011e 0x212403983dd0b49 0x23404486030c0e)) (q (w 0xaf42d683ff011e 0x12d405d84b6858b 0x2bfc2a9882b092a 0x26c29988490c4a) (w 0x16b420c85bd0b8e 0x20e205dc0cd1082 0xfec1ee83278442 0xc9a1c6c4250846)))) (q (q (q (w 0xf345ba838d092a 0x33421284230176 0xaf42a9882a8177 0x2ee06688410176) (w 0x14d415e8a231055 0x33442084230842 0xeec62184fa864f 0x2124415809b0a86)) (q (w 0x16b42e58603058a 0xb1619380cd1082 0xc9e06685531081 0xb14193823b1055) (w 0x20aa05dc43f0176 0x108c21080bb0aa2 0xa9205dc0cd1082 0x12d42de85c70926))) (q (q (w 0xfec5ba8419096e 0xf7415e843f0466 0x120c24680731056 0x23404480bb08fe) (w 0x3342d683ff011e 0x4dc067831c80e7 0x21042a2822e8177 0x114439883b50f3e)) (q (w 0x544424861908e6 0x1cc02c87d10c0a 0x33e21f84b6819b 0xa09bc4950b5a) (w 0x28a0a8c441034a 0x86c290422f8b3e 0x181421384230a7e 0x2ec25c423380e6))))) (q (q (q (q (w 0x280c23a89eb019a 0x16b40028765092e 0x34c56b85fd0072 0x23409b882b091a) (w 0x1f441ff8089011e 0x2fa205dc07300b2 0x1f442138423160a 0x34c56b853d00b2)) (q (w 0x2340398605091a 0x1661ff8089011e 0x1d943f384971405 0x1643cf85cd0466) (w 0x20ac01c80bb101a 0x181411e8073026e 0x184c41c405980e6 0x1814211842500b2))) (q (q (w 0x64c051405980e6 0x22610188c680e7 0xdd456380050ead 0x143d9408d81e2) (w 0xca205dc757011f 0x4042ed846d0a2e 0x33630484910892 0x404068843d0255)) (q (w 0x112c04240d180b2 0x1642a2871b08be 0x4de2d5828481a7 0x1d4a119c44107e9) (w 0xd8425a423b943e 0x6ee0dd8234847b 0x259202dc05900b5 0x1644ca42a580b2)))) (q (q (q (w 0xc9e02c887a858b 0x1b8a1c6c0590cf1 0x16404843b580b2 0xf7602c86888123) (w 0x19f21f0c0590d19 0x1644d243f580b2 0x108602c868a87ff 0x19b2211c0590ced)) (q (w 0x164200442580b2 0x109e02c8ada8803 0x22e221cc0590dbd 0x164540443d80b2) (w 0x90602c82408883 0x27d218bc059062d 0x16426f444f80b2 0x11b602c88a088a7))) (q (q (w 0x307224cc05917e5 0x16448944df80b2 0x145e02c8c0e8a07 0x304a2a4c059159d) (w 0x16410f454f80b2 0x21602c8084843f 0x12fa0b5c05902d5 0x16413e44bf80b2)) (q (w 0x107e02c841e84fb 0x1492261c0590985 0x16446b452580b2 0x154e02c86e48aa3) (w 0x9822d1c0590bc1 0x164138426180b2 0x160602c858084e3 0x1e2085c0590215)))))) (q (q (q (q (q (w 0x16402f407980b2 0x50e02c814280bf 0x202022c0590089 0x1640d9408180b2) (w 0x16602c82068367 0xe32103c10d11d1 0x14ac3b045a59106 0x1e29680068b5b)) (q (w 0x1362296c00f0dd1 0x136619681a50326 0x1bca2d8c9a7130d 0x17261a281a30e4a) (w 0x181c3ee85b110a5 0x2543c645b180fe 0x17362b084388b97 0x100419384e701bd))) (q (q (w 0x176c064830e81bf 0x1fc03284f705d6 0x5b406286728193 0x12642b2829506b2) (w 0x19620b6c0230396 0x15b224cc61906fa 0x68c1d7456d8ab6 0x9f22f8c3370bc3)) (q (w 0x17ee21483a9015e 0xeba309c3d5182d 0xadc15244b38966 0x115452581d7055e) (w 0x187610d80570092 0xfea30fc4450005 0x255451e43fb887e 0x80c2fe84cb1176)))) (q (q (q (w 0xf8c10346378126 0x64c0d280a2840f 0x197633d85c2834b 0x86c29f8101114d) (w 0x198624a84b68cbf 0x1996222809b0b85 0x8ac27482d104ad 0x2aa333c1fb067e)) (q (w 0x434482466d87be 0x19de17b8c108ce7 0x54426780730005 0x1be2039c43f06fa) (w 0xfc42d64151850a 0x16b60cc8146850b 0x141c2df82ab1269 0x6ec08b83388557))) (q (q (w 0x22aa08bc2cb0df2 0x10ec2d585af0d3a 0x16ae15686f902a2 0x229a039c49500e5) (w 0x2a40d783dd0206 0x7c5688b390712 0xeac52981a70492 0x40e15a853f0436)) (q (w 0x19e628284150b79 0x11233ec19b0145 0x14f455c468186fe 0x1afc08687188d13) (w 0x152401188828d17 0x222c06c828f035a 0xd641d383a91102 0x3a438440d985ce))))) (q (q (q (w 0x130c0bd41ad81de 0xc3c4458821100e 0x162147c6510e9e 0xb9c31488730af6) (w 0x1d3c3e2836d100e 0x13cc261405980fe 0x1e3c147845900b2 0x1663a7815b0ca2)) (q (w 0x201a147c3470e71 0x56c322417b82f6 0x15ee3a785498986 0x182e2fe834d0c15) (w 0x3a44ff8c2f0145 0x49c3844645821a 0x2062346c093044a 0x8ac3f9842905b6))) (q (q (w 0xbe440386a7055a 0x18dc3468a3d148a 0xd3426580930c16 0x8da265c2030bfa) (w 0x1a9c121825b0592 0x17f41a6800b00c2 0x3c43c7400b8406 0xbec31bc31d046f)) (q (w 0x80c2fe800b0e12 0xd342ab84cb0c16 0x132e210862a85f7 0x8ac42982f712c5) (w 0xd343028607130e 0xc57 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,102265320046633),(1,1153043564894748832),(2,532505),(3,9445791439210440949862),(5,70126146961678702662951015),(6,128657491853445),(7,15638241382),(8,6789226074625289551974),(10,128657491853459),(11,128657491853475),(12,869294245227552870),(15,468400752277372933),(16,463903200232415267),(19,73753182904656193365049544),(20,8560226109437932511365),(21,9002880403315805683860),(27,59243748495756043683463301),(28,13423403111),(32,531481937547378695),(33,1144045712696524903),(34,292768064330964998),(35,14362927207),(36,3800358072196287201305),(44,139646433165365),(45,21762362033678585266511876),(46,1153061708849700966),(47,141566604055250987158212760531816375533574),(50,14647169687227289714694),(55,70125077104573321095487640),(56,900812294115631236),(57,1153061706769440961),(58,247601307517007002525151313924),(60,8523309111),(63,974901),(64,32439150125062),(65,47833319415828),(66,31435797858550563729358852),(68,815244452360388652),(69,8338770590665645785251),(70,864790644794761260),(71,105564659351577),(72,1823983139865886726),(73,15369789542),(76,106114751733918),(77,17114718310),(78,468396903785332753),(80,905332389907341457),(81,11678236816),(85,9076870068534930620518),(86,3837319124235667931153),(90,842274297670320230),(93,105564660236332),(94,1153052362330144913),(100,119990389093253818997841926),(101,9076626847212990832787),(102,4501469472579196960793),(103,140752388292809),(104,255046176716752406395664670740),(105,425881902138049309891509780484),(108,36874635854231388117213190),(111,20273120522527317585367888183882203140),(129,311992022949797139016659050502),(130,69825834000439),(131,688330328327437770552456183826),(132,10256777044239291965458),(133,29140413947910),(139,477900472504164619534889803879),(140,9408681751889541537939),(141,609136625364445089288950341687),(142,314454603663692957885862682630),(143,963857191877664914),(147,73752924623202166678782085),(151,70126146975197199670255779),(152,9076843043636752203878),(155,1153061708245639327),(156,9002835366219215044756),(157,70124191552762045392953493),(161,454893802491125766),(165,98959939239980),(167,9445881518898898387088),(168,1153061708312879281),(169,999919527893885085),(173,434195),(174,64684910749630317695008790),(177,1153061708850118891),(181,6913024044),(182,2474723860407679424011610045456390),(186,7969822189595405746312),(187,9445777919614056407142),(188,128655344099495),(189,1144000625471078444),(190,9076870068534930358374),(193,1148526768912932966),(194,9445777926760882086064),(196,499956736397221924),(197,55617340003333672759754888),(198,10805829789),(199,106114550341785),(200,10805829785),(201,12953329823),(203,584378427566128469632441680012),(204,10805813401),(205,10805813393),(206,12953329821),(207,463922444504809545),(208,10805780625),(209,12953329817),(210,12953436321),(211,35737819275309),(214,9371675658906017898622),(215,38085258972452033805811718),(217,32947139532957243425308678),(218,1153049061714403473),(219,140754603131115),(220,122601385418777),(221,783718705347731559),(222,7416419876731041906841),(223,396351403905458184),(224,360328107062009881),(225,619044377583611965490662269091),(243,463924643527991334),(250,1071965574308085862),(259,6752323573779983917158),(263,4706083584322330994628697533776004),(267,12952436780),(270,10846928735012546469922),(271,454888853145255942),(272,51682952798278),(274,92919941062758),(276,96218610196582),(277,100616656707686),(279,140203772854416),(280,100617059360870),(281,7969898772232433442952),(282,783718705347706983),(283,1144013821423296638),(285,85772107948082),(286,140751985549472),(287,1144002826306986102),(288,36876259167709874356469778),(289,9003042532902390931589),(296,4381418948600595886251992049705010),(297,3247018808627530489881),(304,4362559543),(311,9076870065234516426854),(312,30529029796950135313440774),(313,77076917031147808721412198),(314,1053944579265757355),(315,1053944579064422533),(317,100067035111527),(318,19647332230742732563415046),(321,48383075459091),(322,1153061709118398566),(324,83571407069208),(327,7416415369282788245657),(328,8449437544858776797320),(330,549471593689333786),(332,572022027821924399),(336,35737148137504),(338,16624427273292065200537604),(339,837761896446009384),(341,5192925805827967506366335093629092),(344,1026922980896514088),(345,57181383008297),(350,15638012006),(351,14905257468874591666192),(353,106114751766686),(354,463925188652744708),(355,1031433178601300070),(358,869289847181017141),(361,463926292795432998),(363,102266795630643),(364,100617462030438),(381,9371977413276265029758),(386,824254399589310608),(387,125352848924696),(389,7379508334047905112116),(392,55528894382085),(393,17249067201),(395,4501496480433334272023),(396,1148555360442638431),(401,34088551759894),(403,477400253406953476),(405,6778363945),(406,2105537),(408,77078097816448050262253670),(411,2105599),(412,101167352037526),(413,55530236583961),(425,9445795925764081000593),(427,8412580083309285474341),(430,1148542162075721830),(432,1712333),(439,12953493548),(443,828762948696875110),(446,17114587351),(448,9445881521094766805036),(454,1783450743219552262),(455,9445764404414980137129),(456,1153052361860161737),(457,31435318265738591692202009),(460,38387748600715076633305108),(470,455617247499204227614418591817),(472,108312768168068),(473,109412279795844),(474,3244138),(475,124805442584708),(479,3837377684774920298501),(483,55617339989819574940057736),(485,98531808189609219535208470),(486,125358017413317),(487,112163609419908),(488,125358017388676),(491,179226167279687),(492,179227241021511),(493,140203101831270),(494,1765436344710070278),(495,14362935495),(496,1805968741356404742),(497,16577388646),(503,1148519072331612326),(504,17114587355),(506,1841997538375368710),(507,9003042532902391062676),(509,1044953874296258696),(511,3342442),(512,3317866),(513,455617249233495442757501714565),(514,112710814679172),(516,3800452665933491224649),(517,218258830065735),(518,120407396073604),(519,129203489095812),(520,14967070879),(521,9003074083387409195077),(523,1153052362061488304),(525,15302434957),(527,36876591398278578089541676),(528,3219562),(529,3285098),(530,3186794),(531,32039781053926723222142992),(532,35738087776304),(533,69825834000446),(534,9445804936813304217769),(535,2743307479010192540067842427035027538925133892),(537,1049464070926041191),(538,105565667106880),(539,69826370822199),(540,59930498072620),(541,17114587295),(542,477406851282108422),(543,1712329),(544,2361390425161636904966),(546,1712273),(550,4353827965996116385811),(551,1697249090063267135494),(553,454917989398003716),(554,3800358068347996520473),(561,4685936913316963606581),(562,292185285143130405016711774231),(566,2398355977500163768326),(567,729666712316706881),(570,999917878962077846),(572,9076770979995400216723),(573,100059450884140),(574,531478637602889778),(578,16322195845417702990692356),(583,328785314934104084),(585,14967038111),(586,14564384969),(587,14564384921),(588,140754603163863),(589,14564270233),(590,14362771575),(592,7895936133009253769302),(593,534850550051423522048869318800),(595,14966988961),(598,192420910907422),(599,106115154387046),(600,14967070935),(601,9445710361770348445872),(602,140751985574048),(603,140752388292816),(604,140752388292768),(605,140752388227232),(607,3910912428152128159750),(608,4686022498755065725022),(609,3244077),(610,14647169696023181410310),(611,128106594902118),(612,122060287901856),(613,69276682502190),(614,125907236135081),(615,140202632290479),(616,572022027553349663),(617,106114483224629),(618,3732416491513481005595168644522022),(619,1153035867306598553),(620,1044949475712573542),(623,292760916834107398),(625,9003074083387744747622),(627,14905446649199623692322),(628,15637749862),(631,60755311598653848641806438),(632,35667149065323534627414051),(633,14646953510045854253060),(638,486445941138989091),(641,207183726814363657),(644,1062977070777794724),(647,1153027618821636249),(648,807172572763133256171920867363),(650,9371761230047717007486),(651,3505174142068541554694),(657,6308945990),(658,477410699841159172),(659,131404995551334),(660,16577650790),(661,17114783846),(662,1099008066820014182),(663,140203773485158),(664,34088551882774),(665,16040452198),(669,495452590638030889),(672,9408812373322172391577),(676,3557138438),(677,9445881498006969516134),(678,109962437927015),(679,14462540113055049785350),(680,3911101602426020478980),(681,3837215527698396643352),(686,7121267469050499432550),(691,499958389490360388),(692,3557105699),(694,1153051260469248169),(695,48383075459097),(701,139646432878637),(704,31434469625427112334008344),(708,133713543764444681722424107014),(709,1067481769849749549),(713,69826908110910),(714,1648386740300103726),(715,140203102093414),(717,140754603163750),(718,70124449807177977076711526),(720,1108014716520022118),(721,36876259154195775865536516),(722,13903901439283133258186756),(723,140754603040983),(725,5192928281707787647040875355512870),(726,7969822188495894118536),(728,139648245416055),(740,972895729965523097),(741,534850550051491080441796223129),(742,61030211026988),(743,7969817698090406273160),(752,1153027619828400281),(753,1040449),(755,8781695138458540515430),(760,1148524020201029785),(762,77075773269958246540673171),(765,19647332230745482013769734),(768,3557105669),(773,1031423831812808851),(774,4685936913316762279977),(775,140202699399345),(777,257522661258232988006093234193),(778,77075773301490041740353689),(779,125906229502054),(782,257522660704686531363129729047),(783,1153043564894355601),(789,9371761233896007516279),(795,628947291221186740553623216254),(796,6899906537418279641241),(797,56631157776457),(801,2576158204948905274243567503949862),(802,519990433839854038631796908179),(807,55617340025843423485517960),(808,5906014213),(813,140754603065566),(814,9445804952206936744094),(815,4058747614810167648281),(816,1153043564827640009),(818,9445881513398454329446),(819,824258249222332518),(820,69825297129527),(821,247601307516997993676629131268),(822,74357719601438152717828198),(823,1769933346462285828),(824,792728652910952501),(825,9408668240540568068243),(826,1805962143481249796),(827,9408668240540769443993),(828,633899053370824349284533289165),(829,11879686302),(830,95668317438109),(831,109963310071866),(832,292766415063523334),(833,106115355811898),(834,1107986125795041427),(835,139650124464172),(836,4353927053985891147849),(837,8449433037409784758374),(839,3252551),(840,57181383196717),(843,3252503),(847,117655663738887),(848,55530236518436),(849,1153061709118529719),(851,70126146975193350909665413),(852,486445391383273517),(853,55528894341161),(855,3252517),(858,292185285143085369019565654038),(859,1026930677746540588),(860,3350823),(865,9076626847213796319395),(866,463906499706937385),(867,31435318297265438485389329),(869,2576158192253560638617800149213190),(871,89070240825351),(873,3252549),(876,9445881513400602271846),(880,61030009716782),(884,9003074085041038983270),(885,140754603040870),(886,468429893160738821),(889,968375087236792473),(891,900808995714924616),(892,12953460894),(893,774708206148550700),(894,486445941139071012),(895,9445804952204587901030),(898,756693807639068712),(900,1144003375592931454),(901,1026909785281298532),(902,89070912028804),(904,6789226075723727503462),(906,1769944893548969988),(910,549710666816489904365827178568),(912,574464024742419781414476505113),(914,65289927228437015951573145),(915,486444289992532009),(918,11879653534),(919,108314177724548),(922,609135718301478805002182271129),(925,7416419875631530279070),(926,108312969625746),(928,95668317429913),(930,7416415369282788204646),(932,824256599686324326),(933,828762947891486873),(934,1153061708312830135),(951,1148518522441375891),(959,963859390498111574),(962,128657491853468),(973,810737003167514676),(976,125909316288644),(986,864780198695960640),(993,1648386740300103743),(1005,1148520721666203814),(1019,837758600931737658),(1028,51682885427225),(1037,1026913084486623269),(1039,62870636635070970534658181),(1041,7416383839136856023180),(1073,3468384250457521315862),(1074,4058752127206357917737),(1076,7379512873936181411912),(1077,900820541996081253),(1081,884795),(1082,1841990940500213764),(1083,11878801470),(1086,3691421716),(1087,9076798003793328914582),(1088,3959857188),(1089,1787947744971767812),(1090,1053962173263970376),(1091,486445391383207977),(1093,3959857172),(1094,14646953512796176924678),(1095,77379443674465396205240374),(1096,8560118005452541993105),(1097,1044961022799421613),(1098,108311895277650),(1099,463904850171019305),(1100,549504032302317589),(1102,55528894382125),(1103,29140413947945),(1105,109964116205640),(1106,1049448671051579432),(1107,4058752127205888016406),(1110,604186980938614244832480403494),(1112,905319193217540233),(1113,35667370430758769427669033),(1114,1004372544080232558),(1118,833265447134036008),(1119,9445804952208547520681),(1120,56631627382820),(1122,833258850064269364),(1124,69218419556783805007446152),(1125,97318120980524),(1128,900805694293991495),(1132,5839028244),(1136,1107988325019869350),(1138,869295345141883030),(1139,8188158051),(1143,30240126828564),(1144,9076626847213192241302),(1145,70124191579785292424700040),(1148,8523653165),(1149,9076626847213796139155),(1153,4685968438514153873433),(1154,1148519072331612310),(1157,70126146975197199200444552),(1160,8560118008751278309512),(1162,8560118009301034098824),(1164,6899911046515867852950),(1166,9371810715761507786807),(1171,1062977070777671843),(1172,69822948237334),(1174,1107986675685302422),(1177,531476438982516758),(1179,1040492),(1181,54429986775078),(1182,59380540940324),(1189,69823350890544),(1190,10805059646),(1193,36876591429803774273183794),(1194,604184865318429923084078465157),(1197,3557064729),(1199,100063477383175),(1201,7932928714643804045465),(1203,32439150157865),(1206,531457195314110505),(1207,1107986675685204131),(1209,396361851749179417),(1211,9076622340864785719446),(1213,118781315487992126812241924),(1214,3246955742287815188500),(1216,3837377679277026476052),(1218,59380540940361),(1225,3691421732),(1227,454911946379567124),(1228,55531176271892),(1229,1130504673822130342),(1230,1144008871808704613),(1231,6778478637),(1235,118209782390937),(1237,1751918947952803844),(1241,1153027619828342944),(1243,1144013821691543610),(1246,531473140380385302),(1249,30240126902313),(1251,106115422928950),(1252,869294787197771817),(1254,25994561772635407880601604),(1255,30575489467444036638753360534628352070),(1256,9076626847213796319401),(1258,139650930270334),(1259,1062975419295539364),(1261,55529028624425),(1267,6789226070776260771984),(1270,7969822190145161560087),(1276,38387305910397899165007878),(1277,125357748199465),(1278,1044961020786090148),(1279,55616823408919120069165201),(1280,65289410679062857581273236),(1281,8191327264457341984921),(1285,968375087236792479),(1286,14362542169),(1289,66195256380948201331654803),(1290,5973172277),(1291,19607857361241940465230311890937233412),(1292,102266796204086),(1293,8449410519962276364451),(1294,55617007930405251917725829),(1295,3557179417),(1296,59380406493220),(1302,1112518865903722660),(1303,3959857177),(1305,4353823444802960932889),(1306,1053962173935091798),(1308,69822948237350),(1309,17248559260),(1310,73753035317191153793925252),(1315,4353927054535982620710),(1317,3837170490052855488520),(1319,219908701601822),(1320,1053962173263740972),(1321,35738289020969),(1323,262457192598933338477446610948),(1325,67103352950386161659338793),(1326,1053962173263904832),(1327,1053962173263806516),(1328,3837107435809445978117),(1330,463926291654434857),(1333,56631627423780),(1334,8191327264457341788313),(1337,29140078370836),(1341,106115020029976),(1345,572024230804463647),(1348,35738087710761),(1350,3246847647099859902472),(1352,3837233542096906035205),(1356,3837251552646923583513),(1364,6308945942),(1366,3837125451857222836232),(1368,1107991623487627430),(1369,1148524020133961894),(1370,549474892626935839),(1375,3837377679275214405637),(1381,4501537032622733484067),(1382,9003074083389556687011),(1388,6778429481),(1390,33249297426088779860983830),(1391,9999671349),(1394,531476438982516806),(1395,141302546022500),(1396,8412553066102185599013),(1402,1099007517265797284),(1404,2109588495269298967992738181750792),(1409,55529028624429),(1412,70124486732196270763475077),(1414,609122116668419397081599647780),(1415,486447590608248900),(1420,549504032302317587),(1421,549504032302391315),(1424,486445941139087396),(1427,549504032302620722),(1429,463918595274367001),(1433,2393542227302386215730607370190868),(1434,215512735539230),(1435,9113754549483296104617),(1436,876589),(1438,725127920196157448),(1439,1107988324952621206),(1440,9408663734191557648528),(1444,13423386765),(1449,468429891147571236),(1454,65288746528717261757423752),(1455,14646953507848106164230),(1456,7248191524),(1458,6778429485),(1459,486445941139251220),(1460,57181383073837),(1461,876645),(1462,7969961814379738636420),(1463,1112484776747786402),(1464,8560118005452542083217),(1467,7969822190145161576581),(1469,56631627194409),(1474,1153061709118619823),(1476,864791745782644800),(1477,130307430326404),(1478,9371761233896812986494),(1479,9445777915215808602288),(1483,8560118009301034123397),(1487,619044377583625478490983645330),(1489,9408668240540568248489),(1490,9002839869818506780819),(1491,9076640358562769789097),(1492,9002835366218879410324),(1494,9002826357370692771973),(1497,1148555360443310255),(1499,43828246911458822951649286),(1501,463901001746030614),(1503,1148548759414038623),(1504,9076667379610442473622),(1507,12549783596),(1508,463897152649986056),(1509,55529297059885),(1512,396339309344661509),(1514,59380406493204),(1515,1941631),(1519,38387195193896963911598121),(1522,1053962173263970501),(1523,531454995149824019),(1524,1031430429688012966),(1525,968374536876777616),(1527,4353679326865300561939),(1530,572013781484757033),(1531,56631627194404),(1532,463904850170945558),(1533,9076622340864785719440),(1534,99517076963368),(1536,328789163828871193),(1539,1053967671761666148),(1541,73753035317191154129772708),(1547,31435318297265438485454865),(1551,4827797863492606607893446817030214),(1552,99517077078056),(1557,117660295012438),(1558,70124486763723117422739619),(1565,57177826205703),(1568,3691421721),(1572,609121814252091692985545334792),(1575,12550840364),(1577,680108420825276486),(1581,1148520721666203798),(1584,30240126844950),(1586,83566776385560),(1592,99516003336216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3c1ba86910f89 0xbec42e85430776 0x21741ba899c8d1b 0x201a34cc78f05f6) (w 0xdac15687f30852 0xdc412f859d1032 0x140426e81c7098e 0xbec42e834d09f6)) (q (w 0x20dc34c878f00da 0x8a448844c78d1a 0x1cb407581748453 0xd34277825d171a) (w 0x217429b853500da 0x8fc05144ef85f6 0x89428a8175028e 0x14dc114862b09de))) (q (q (w 0x1b429a82fb10ba 0x20dc263849b069a 0x126c41b41758d1a 0x10fc1fe42258d1a) (w 0x3c42d642298ab6 0xee4112822885f7 0x1a3441b806d02ea 0xa742b381ae82eb)) (q (w 0xb4c28d80ad02e2 0x13741dd863b137a 0xdc440c422587aa 0x20641b8878e8453) (w 0x5d60ba8771000a 0x12ca263c20315e9 0x158434444b3865a 0x189c31f84ef8ac6)))) (q (q (q (w 0x149e29385c08a2b 0x6642b3c49b0969 0x77c530459d887e 0x3ec109866e8b5b) (w 0x3ee38a897b064a 0xe34152868f0a21 0xf3a109c10101fe 0x8ac05a432586c2)) (q (w 0x144619688be816b 0x1f1c315c3710ef1 0x108e2118a4e8d1b 0x1782022c38b0089) (w 0x119432145e1865a 0x81409344658652 0x190e34187f4824f 0x10d632183630869))) (q (q (w 0x2aa321c43f0b79 0xd841ef80270bba 0x3c2c285bd087e 0x42c3ba84610126) (w 0x163451d871305ca 0x9c082877c804f 0x9c4ed878a804f 0x144c2418468804f)) (q (w 0x225c32384650baa 0x1824013853f0436 0x68c269402785ca 0x42c1c587750efa) (w 0x1c4c30486250c96 0x1492013c02705ca 0x8c38981cf1672 0x416172830f061a))))) (q (q (q (q (w 0x68c08282cd0ee9 0x414022877c820b 0x9e38980270ee6 0x164426880af089d) (w 0x10ac4a583a90c96 0x189438986090716 0xbb418b8928820b 0x24dc0828435072a)) (q (w 0x189401387770242 0x41624d8a00804f 0x73e08089290869 0x1d4a18bc4d90975) (w 0x10aa0e7c027039e 0x94c48183230a32 0x40424581cf0716 0x16a0e7c0270ea6))) (q (q (w 0x9459983e70152 0x26f4477812b0252 0x1824224897301c6 0xe6c172848b0202) (w 0x1d4c0808531073a 0x960e78777004e 0x127a02dc43f0969 0x4a625d84b9087e)) (q (w 0x21ca095c14310f9 0x5ac2ed41438b46 0x6840c880a2839f 0xb6c1a385e087cf) (w 0x113e47c87b68857 0x181435a4465906e 0x122e24383d50a7a 0x1f62268c5d10a39)))) (q (q (q (w 0xc437b45138aae 0x113e0fe844e8063 0x1cb228cc29d0b29 0xd1c111812f0e96) (w 0x10ac2f1880a825f 0x1bdc1818b41106e 0x14c60338061025e 0x4342f18905106d)) (q (w 0xd1c215880b0606 0x1e0234cc53d0d07 0xb24088869b943a 0x1a6437b86a70e5a) (w 0x14f429b8833025e 0x1eda34cc3470a6a 0x178c41b469d96ca 0x1ac65e587f918b6))) (q (q (w 0x20da359c0611611 0x1afe5a086bb860e 0x1192360c6f70602 0x20cc18081ef1682) (w 0x9745cb85310dee 0x1cb4051822704ae 0x14c43604257868e 0x4440c8813d00c2)) (q (w 0x202c1a3812104ae 0x1a7441942578856 0x245437b820503fa 0x97603382dd04be) (w 0x1edc16881ef0275 0x1bdc41982230d62 0x95c03085310266 0xd1c215880b04ba)))))) (q (q (q (q (q (w 0x97c48a80308267 0x2414171830e8063 0x1cb408885e3106e 0x95c06b81330062) (w 0x10ac405834704ba 0x88c0f8825a8063 0xc1c5a081748267 0x2c100825f05ba)) (q (w 0xd1c09081330dee 0x4ce17b842b1016 0x4cc03385310d7d 0x48401887cf05ee) (w 0x1e02018c42b1016 0x1472099c34713fe 0x4544178aa90632 0x5d45a0813301f2))) (q (q (w 0x177c19983070422 0xd1c090831d0bba 0x10ac40586990c0a 0x88c1f7413385ee) (w 0x3cc18386f702ea 0x202c1a381210266 0x8e445284dd0856 0x21a4018855705ee)) (q (w 0x8061a383ee8267 0x202c09083010d76 0xb8c18642578856 0x1bdc22788370402) (w 0x22940e3824d04ae 0x1f3c01885570472 0x1a645b442018266 0x20bc1be871c84af)))) (q (q (q (w 0x1a6a12ec47f0906 0x1a6a18cc347022a 0xcdc32d444f868e 0x113c07c89330952) (w 0x137428e858d044e 0x97418c882f0422 0x95411386050d32 0x18412b87b705a2)) (q (w 0x1b2c4454257868e 0x48412b86ba84bb 0x8e401888a50aae 0x10ac40581330f9e) (w 0x97444042578402 0x20dc173838504bb 0xb4431c86150ff2 0x1ccc3028b650f6e))) (q (q (w 0x2d0218cc42b1016 0x113e180861505ba 0x80412b83190ded 0xc445281330f9e) (w 0xc045a040318472 0x62e160818a8267 0x28a018c6830061 0x1620aac1551232)) (q (w 0x181411f814508fe 0xc0c1a38067120a 0x17ac19a4201821a 0x15ea0aac15501aa) (w 0x8fe18182011682 0x55212bc0e90f1d 0x139433541558606 0x1912160c1e705a6))))) (q (q (q (q (w 0xd1c4b18451044e 0x89433543198606 0x214c24382c10356 0x2204011878f0632) (w 0x95c0aa88071116 0x8045a0874f047e 0x8e40608303021a 0xc434c8605068e)) (q (w 0x80614e848482ab 0x18403381330efd 0x8fe24b85408267 0x10ac40885e310a5) (w 0x193414c851684af 0xb9c1c2862d0c06 0xd1c16e82908533 0x2872148c20500c2))) (q (q (w 0x1a9c4aa82a3065e 0xc662f285f7068e 0xc62197c3470805 0x95c5a087870aae) (w 0x12842fa42918522 0x182c0aa87d48633 0x95c32082910efe 0xd1c4b783df058e)) (q (w 0x1dfa148c2570c36 0x242c1e4872f11f6 0x186c03683470ab2 0x49c3bf440384ae) (w 0x2d042fb85e50606 0x242c02384030142 0xa4403685590d16 0xfe2093c257068e)))) (q (q (q (w 0x17dc1ae80470936 0x8aa148c06d04ae 0x2d041f780a1008e 0xa4612b83470522) (w 0xbdc3ea82e31139 0xfe6093884f06bb 0xfe43de82d10d65 0xc0c180877f068e)) (q (w 0x2d0404a827287f3 0x29ac417440384ae 0x71c228c127109e 0x2541a3872d04be) (w 0x100c12b8b4100ce 0xa4614883f90807 0x261218cc31904ad 0x13a4093884f0af2))) (q (q (w 0xfe6148855b105e 0xcba0f7c1ef089d 0x62c250807d006e 0x554099877f0f0e) (w 0xde12b8641068e 0xdc3ea83750f0d 0x1dfa01bc25703de 0xdc12681fd0196)) (q (w 0x156c1fc87bd03de 0x186c1a3829109d2 0x16dc0b1403784ae 0xcbc1b680bf02f2) (w 0x97c0c5861b0e82 0xb44145834704aa 0x13ec2c685730f0e 0x137430282110a3a))))))) (q (q (q (q (q (q (w 0x440de82550d32 0x213c12b834705a2 0xdc01783b9024e 0xec43de82570266) (w 0x65a008c0370e7a 0x1ee203841900f6 0xde20aac00907a1 0xb3c0aa807b03f6)) (q (w 0x46406583191682 0xd1c3de80110606 0x49c12b861b0856 0xc0c3394011806e) (w 0xa3a03dc34704ae 0x25401b807b0e7a 0x11420aac2571682 0x58e093884f03c6))) (q (q (w 0x30ac40f819506f5 0x58c3ea83cd082a 0x2d040aa8403049e 0x4413c81270856) (w 0xec401782570456 0x213c1ae803700f6 0x195a008c011024e 0xccc2d785b90be6)) (q (w 0x1cf412d82550c36 0xd1c00880cb0266 0x25bc01b82570c36 0x4612b861b068e) (w 0x2ddc24981a113cd 0x17e424b8b6d08ee 0x188408a83470de6 0x178c3ee40118022)))) (q (q (q (w 0x1ee29c8224806f 0xd605080350e75 0x49e09786a70f35 0x49a099c3470e5a) (w 0x2dc45a04127868e 0x144c1a3830103e6 0x186c27a80cb0f36 0x23ea0aac3470fba)) (q (w 0x554111879b0606 0x5561a387dd0c36 0x58e036849b07f5 0x4da0aac5e302a9) (w 0xcc01b8509066e 0x4cc0888191027a 0x13d41a38513024e 0x55410280610012))) (q (q (w 0x49e2108b34806f 0x1f72099c6b907fd 0xdc0908307066e 0x196421d822e826f) (w 0x186c5a085f30cae 0xdc09083070fba 0x68425a4155826e 0x1e6c10880ca82f3)) (q (w 0x4d401682d311e2 0x5e44e78011068e 0x2843e7848107aa 0x11c30880bf0836) (w 0xd1c139872d088a 0x4422487d908c2 0x48418387dd0c36 0x19c04a8137006e))))) (q (q (q (q (w 0xc12016c1550342 0x2d042fb83390662 0xf8c0088461068e 0x2dbc19c40378456) (w 0x18da033c013013e 0xcd42ee83e30376 0x44404f82f70672 0xf8a05fc3410cee)) (q (w 0x32e19c83350376 0x2fa09ac5fd060d 0xd0449640bf8bc6 0x15141598686826f) (w 0x5141e98c5282ab 0x28c45881a10466 0x5560aa87aa82f3 0x4dc0258bc907c5))) (q (q (w 0x1692025c10d0b9e 0x13c02a89bd02e2 0xf5431d8219042a 0x91410882070496) (w 0x12c24d88370a8e 0x3044d388530906 0x7e43e28709056a 0x90c3a781c70412)) (q (w 0x17f431b85b10bfa 0xd0417b815510ba 0x110c014404b8f56 0x13e2ad81628053) (w 0x1cec0518029041d 0x6ca014c55b0e5a 0x6941d740558aea 0x156412f4155865a)))) (q (q (q (w 0x1d5c2e487bc82c7 0x2343ba418b8906 0x2242fe8139011b 0x118413941398f82) (w 0x1c6c09c807b0022 0x19dc0088607091a 0x178c05d83410f8a 0xc7203dc7b70f66)) (q (w 0x2ec1a082f7011a 0xe0c43b85c2811b 0xf7419b84450136 0x1c4431f80a50ae6) (w 0x181c11286291512 0x2dac3de87b10842 0x17f43e089a7178e 0x1eb41a082f70e36))) (q (q (w 0x1f143db8547091a 0x199438840a58bc6 0x89420f4139866e 0x18fc2b9813907aa) (w 0x154c3d882ad0c52 0x1417b871b178e 0x151c24681c70682 0x2342f187c50f6e)) (q (w 0x2ec03d8791014a 0x1ee30387ad0f66 0x2ec03d89a70f79 0xcdc2cd407b8f5a) (w 0x126c17d8774811b 0x1bea052c0bb0682 0x29403188b1045a 0xbdc1998335021a)))))) (q (q (q (q (q (w 0x186c05d83410cee 0x1ec3d985e30f8a 0xcdc24c407b8f5a 0x39403a82c0814b) (w 0xb1c186888b02b6 0xb9c38d87b707be 0x44230807b0f62 0x1d63e087910176)) (q (w 0x1a2c023849b0e69 0x186c3e0807500da 0x11843d985e30f8a 0x1d63c880bb0022) (w 0x21d42ed862f07fd 0x74c3a2815b09ba 0x1fc38d830d038e 0x1ec17384490622))) (q (q (w 0x60a09cc0bb0022 0x1edc1ef8543044a 0x118424180750272 0x178c05d87c50022) (w 0x1ec03f871b0f62 0x1d2203ac7910f66 0x1e4403a813985fe 0x1a2422682008307)) (q (w 0x60c26e82d307aa 0xc3c186802303a6 0x1e440088487063e 0x1a220c1c07b00fe) (w 0xefc05a82d30402 0x60c2eb82e905d6 0x150c1a38075063e 0x1ec03f87910022)))) (q (q (q (w 0x2e8c04a80288307 0xbfc03d83091682 0x1b427a834700ea 0x118402381830f6e) (w 0x1f12014c7910022 0x4843d98029060e 0xd1c03a80b509ea 0xd1c47040298f22)) (q (w 0x1e441a38890816b 0x1bec0f9808a8307 0xce4088810d0146 0x17a42ee89550306) (w 0x1e441a38075016a 0x1f042ab80290f82 0x1f02045c7910052 0x2d63c880290aae))) (q (q (w 0x1a9a0c1c5e30f65 0x4645a086fb05ba 0x88c05a81830f8a 0xd1c01487c10116) (w 0x2ec03a82ff0f22 0x147c14e821c8053 0xcdc2a540758a36 0x2d631a808c8117)) (q (w 0x4661088a470455 0x5ac34486350701 0x1ec43a6805d0b1a 0x186c2ce87b70102) (w 0x1c6c2f187750f8a 0xa43d9807b00fe 0x1f12014c08f0eae 0x1ee3d985e3066e))))) (q (q (q (q (w 0x18c435140298052 0x1be42e1408f8cc6 0x60e33186530876 0x198c26781a50975) (w 0x65643987b08323 0x5520cbc32d0ad9 0x1be20dec2f71746 0x168a0f7c5e10cee)) (q (w 0x18a431f88810396 0xd9c21587b10f22 0x1c6c07187750eae 0xd9c3ba41fb8052) (w 0x7ec18782e70f62 0x62a0fdc0290ca2 0x62e014847f0922 0xa40c581fb042d))) (q (q (w 0x5e444a81468053 0x112424d809700d2 0x5e61b88774812f 0x6f20c5c5471531) (w 0x22cc3c841bd85b6 0x142429a8557001e 0x1ebc30488ef038e 0x15842b185730052)) (q (w 0x29420fdc5750f82 0x11140a7c361029e 0x18641be8191099e 0x22429f87908323) (w 0x17f429a85090dd2 0x2244eb41fd8f82 0x1e44459852c8403 0x1eb42fe81fd0402)))) (q (q (q (w 0x1ebc2b9860903f6 0x1f042b085630052 0xe7425641fb8aea 0x85a0fec6490c96) (w 0x138a100c7b70676 0x1eb2044c5fd0112 0x15cc044820590fa 0x22601487af0f82)) (q (w 0x1adc21f84950969 0xcb43ba819d01a6 0x2afc27a81210176 0xf2a069c7bd0a8a) (w 0x34c4cc810101a2 0xed434786090872 0x802068c0290f5e 0x1e4421c88cb032e))) (q (q (w 0x2ec002857301a2 0xd8452840d18242 0x1dd40ce81530976 0x1ec42548447065a) (w 0x182421b864908be 0x48405d80290f5e 0x20c0c887bc81a7 0x1f1409080bb0cc6)) (q (w 0x15840fd83b901a6 0x20e068855f0c4e 0x1ebc13081790f65 0x11243de40bb8052) (w 0x9843d980730bb6 0x182421f86d909ba 0xa43d782ed066e 0x1eb4225806480e7)))))))) (q (q (q (q (q (q (q (w 0x2ec4cb85431302 0x1c6c03987b70d6e 0x117a039c4f50ae6 0x176417782f1098a) (w 0x1ef426e8b268177 0x1ebc30484990b36 0x1ec431a83370052 0xed421c80bb00e6)) (q (w 0x1c6c01487af0f8a 0x6cc10b40738c7a 0x150c4cb89810896 0x1ecc38d87b70d6e) (w 0x20c21c84f5060e 0x15cc465819700e6 0x10e427a83070f66 0x159a05dc0730106))) (q (q (w 0x112c04240d1887e 0x3443db86b7132e 0x151455f832d0346 0xc1c3d980bb0f22) (w 0x1c6c039843909ea 0x2c62039c0830eae 0x17f43d640bb85e2 0x176c1dc82e50a0a)) (q (w 0xa43d7860908be 0xf4c2188c1681a7 0x1bd4239800307c2 0x1ef40fe84970a52) (w 0x3c06984470892 0x1c6c2a388b30126 0xe741cd86490952 0xe2c3d981a3065a)))) (q (q (q (w 0xa43d786090c96 0x10fc24d800281a7 0xcb40d180d30f6e 0x192c254838b0f66) (w 0xa43d786090c92 0x189c04187570ae6 0x15d43e085610ac6 0x14fc45940d380e6)) (q (w 0xa8c0a741538c12 0x14ac2df80bd0b7a 0xcdc04d83db001e 0x2f406987c4817b) (w 0x15d43e0855f0ae6 0x158c2b0879102a6 0x2f601487af00e6 0x22603985750112))) (q (q (w 0x249c005860b0df5 0x2f404482050aae 0x1d5c2b980290f5e 0x1cc2ba87c10106) (w 0x21f45e3819480e7 0x1ce01487af00e6 0x1ec2041c459039d 0xa43d78bc704c2)) (q (w 0x2261b787b30612 0x1bb431e80bb0109 0x2fba05ec4dd09f6 0x8c12340d385e2) (w 0x189c1da401d803a 0x72c47380de829f 0x1c6c2ed82c5061a 0xa43d782e50c12))))) (q (q (q (q (w 0x37c446814e81bf 0x37407282e50e36 0xa43d789db00e6 0x1cc22c80890f5a) (w 0x166c16087bc81bf 0x1edc0d586350932 0x1142ce866b0f8a 0xd9c3d9807b0256)) (q (w 0x1ebc172830d0e36 0x158c0d940458052 0x1ec431488730bb6 0xc34304871b008a) (w 0x39401487af05ca 0x1dd4071875701ba 0x116406f80890f5a 0x474440404580e6))) (q (q (w 0x1ee246804480e7 0x1672044c4a9033d 0x1418340df865a 0xd340368162823b) (w 0xa413087ae8257 0x58e19b85a68053 0x5e63de84830089 0x1f140c8c6350149)) (q (w 0x5e401487b10bc6 0x5e619b859c8053 0x15d418680c90769 0x84a064c625126e) (w 0xa7c0e68329013a 0x1b5c07d866f0e2a 0x14ec5328be707ae 0x3ee2a286090436)))) (q (q (q (w 0x1edc01480df0f65 0x114248875700f6 0x18b408d40298eea 0x1ee21f8324808b) (w 0x4b206fc18d0cf9 0x14e02983ed0162 0xa2096c40b0719 0xd940144195836a)) (q (w 0x72e16a8028836b 0x114a0e6c0050eb1 0x27f401441cf81b6 0x180c255864c83f7) (w 0x8061f3800283fb 0x252c1d48a8309bd 0x816304838b0c4a 0x1f7431a80a50fa9))) (q (q (w 0x1f2c13087c9040a 0xcdc25b40a58e3e 0xe2426f420f887e 0x2aa210cc3a90756) (w 0x1f7210ec16902ca 0x137c4a5877702f2 0x8642a78759043a 0x2ce438f80a50842)) (q (w 0x1b1a0bcc7cb034e 0xf5421e82190162 0x18d419b859b0a7a 0xe2c1c487c90fba) (w 0x121c59c81a706fe 0x1f2c05281790f9e 0x59443140b18e3e 0x14236416582d2)))))) (q (q (q (q (q (w 0x121c05883a902ca 0x1f2c05281790f9e 0xc2c2cb40a58e3e 0x8843bb83d30b3a) (w 0x2c631f85790fb2 0xa20b4c60509a1 0x143b4417983fe 0x876449802883ff)) (q (w 0xeca110c0050ed9 0x8be00b800d002a 0x135a0fbc1f70051 0xdc43c54233887e) (w 0x92e2ab8b36848b 0x802126cb8507cd 0x16140144201887e 0x95615c827c849f))) (q (q (w 0x179a104c2090051 0xdf432d4257857a 0x160c33c425b866e 0x11a139c00f04bf) (w 0x302a13ec3fd092a 0x17ea147c5fd0406 0x1362148c2ed06fe 0x1d7a14ec43f057a)) (q (w 0x129c0c142a38512 0x60e0d28bb3099e 0x296a15cc48d0ec5 0x285a160c625116a) (w 0x140c12442cf81a6 0xa416ac2b50542 0x21941c4838706d2 0x86c29f82610eba)))) (q (q (q (w 0x5aa175ca7b0ebe 0xbbe1728153113e 0xa92175c2eb0eb2 0x48c00e8af90526) (w 0x7c4e64123824a 0xadc096401f88aa 0x7c149816b0c3a 0x13943a3810101fe)) (q (w 0x14ec43288a70a42 0x14fc3048be702a6 0xafa092c2eb0436 0x38c0f640918122) (w 0x25f400e89ab0d5a 0xe944be412d815e 0x187409681230122 0xf410d853f0092))) (q (q (w 0x2a32048c29301fe 0x19bc1fa804d003a 0x2441eb86d70dba 0xf400f829301fe) (w 0x1394248853f0436 0x229c0a9852110ca 0x86c29f860917ce 0x197c175812509ea)) (q (w 0x14fc432401f85d6 0x48e1ea85208123 0x202a092c7d50f9e 0x5aa096c77d0b3a) (w 0x228a0f6c4630206 0x7c0f6812d0466 0x14fc0a9821b0246 0xa4e4e180290c12))))) (q (q (q (q (w 0x119c32481ed1031 0x2eec0a985210ba2 0x14fc304832d066e 0xc7c4af82930436) (w 0x171a0f6c2e50c12 0xb3a149c43f0aaa 0xb94186887d03b6 0x86c304815309ca)) (q (w 0x7b439f801f0242 0x214c456815083b7 0xebc1b187ff17ea 0x136c2fe81a30696) (w 0x14fc10d801f02a6 0x7b629f82d482a3 0x9841c387ff189e 0x5bc09081511022))) (q (q (w 0x86c00f8865114e 0xe2c42941518a7e 0x54419683371022 0x213a0a8c53f10ca) (w 0x76c3ea81510a76 0xafe196823282a3 0x51425180b90bc1 0x54c2eb832901f2)) (q (w 0x68c10d82390c12 0x7c1a582bf003e 0x126c1b887808173 0x86c091801f0172) (w 0x2e60a886090a7e 0xcb405c82330249 0x7c10d853f0c12 0x5ac0a940b983b6)))) (q (q (q (w 0x49605c81db014a 0x175c4af80d30589 0x11240a9845f003a 0x14fc304831f0906) (w 0x15541f983b90436 0x760a88047087e 0xe2c081c103189d 0x202c13080910ff2)) (q (w 0x14fc10d81230e66 0x126c00e41238c12 0x54400f81250246 0x40c401401d8172) (w 0x1d1c40a82610716 0x74048853b0fb2 0x760ed81510172 0xe2c3e481910fb9))) (q (q (w 0xbbc00e80910d8a 0x125c30482c08173 0x12e2081c01f003a 0x125c08187dd06fa) (w 0x7c0d182ef003a 0xbbc05c87cb065a 0x40e1bf891c8173 0x296a091c49714b5)) (q (w 0x7c00e849706fa 0x7c091801c824b 0x5161b680288247 0x86c1c381ed0f1e) (w 0x494048801f0242 0x12a40a985d10c92 0xd8c40c41518c12 0x1744324880702a2))))))) (q (q (q (q (q (q (w 0x1824194816f02a6 0x49404880b90436 0x54a091c1230952 0x8dc0a041518bae) (w 0x28e408181a30696 0x544194812301f2 0x125c05c8091024a 0x86c304801f003a)) (q (w 0x259c041888a803b 0x1e3c1b887dd003f 0x225c10d8a390206 0x20e304862905da) (w 0x259c3ea84830161 0x1dda048c6290052 0x24416183730ce2 0x196c254837d0876))) (q (q (w 0x1f2a048c1a30626 0x7e3148091003e 0x1124241895315c9 0x96c32d88110952) (w 0x20c048c58d066e 0x7417686c50c52 0x183c2f840b18c12 0xc4c1a580b98cb6)) (q (w 0x1634041801f0162 0x182417686c5003a 0x20e59c84ca803f 0xdcc3a981010f0d) (w 0x244189865b06fa 0x1e3a048c58d0c12 0xa4048810306e6 0x7c31482ed0106)))) (q (q (q (w 0x28e44b686c5003a 0xbb444b821b0652 0x12443ac401f8c12 0x1f8400887988107) (w 0x2c608781408123 0x98c06284f30769 0xc3c314835906b6 0x49a062c30d03c2)) (q (w 0xa2081c51702e6 0x12e2087c2cd0a92 0xf4c3904123892e 0xa0431f412584a6) (w 0x54602b818b0492 0xabc44181bf0719 0x292c0eb8bf9056e 0x15c024861d08aa))) (q (q (w 0x5cc1cf40498436 0x147c1eb88090c8e 0x1b5c00285d705da 0x17a0a9c29f0d92) (w 0xca407f82a5056e 0x75c337829f02a6 0x17e0e4821b17ce 0xc8c28f810107ad)) (q (w 0x19bc36b805f1276 0x86c5f381d70392 0xca438a815280bf 0x624026821317f2) (w 0x12402f8247013a 0x14fc5f3801d0922 0x2f2024c6090436 0x144556404d8776))))) (q (q (q (q (w 0x9fc439826680a3 0x2761ba802880bf 0xa205ec3730051 0x82c01440ff85a2) (w 0x54e2c380288203 0xdea0b7c57f0051 0xa2c014418984f2 0x76e13c82e0837f)) (q (w 0xa20f0c26d0051 0x9a4014407d80fa 0x82e135802883db 0xa203bc0770051) (w 0x9e413a42139192 0x94e33d8028846f 0xa2131c6710051 0x9e41ab4267899a))) (q (q (w 0x9ae1c7802884d3 0xa2136c3c70051 0x185c01442758dfe 0xa06269802884f3) (w 0xa2145c6670051 0x1acc014429f8cba 0xa61258028854b 0x11ba110c2211029)) (q (w 0x1d6a006c015001a 0x212125c7e1000a 0xa2a157c5450776 0x155c57a42b78a6e) (w 0x3600b800c8583 0x1fc2ed856b0529 0xd45c542c385ce 0xd604a83530142)))) (q (q (q (w 0x1782166c0050ec5 0x68c2e582cf8df2 0xb944e382d685a3 0xd0c037815485ab) (w 0x612037c2db0aae 0x275440c418586c2 0xb865178807000a 0x222c0ea81b5100d)) (q (w 0xa8411442eb862a 0x1f743c781750f56 0x86c2d642ef85c2 0x206207dc54501f6) (w 0x1f74177800506de 0x12c424f42e185c2 0xeba177c4b50976 0x1eaa178c2db0686))) (q (q (w 0x31043f982f105d6 0x1e3c1b887dd01c6 0x206419682e10302 0x14ac02e42e1800a) (w 0x178c31d878f05d7 0x125c25487810f0e 0xd8411e84bb0936 0x6c4229866a85e3)) (q (w 0xa0438985488363 0x8ee173823b0346 0x8ec17dc1b50ef5 0x176a11dc7130a92) (w 0x13742bc84fb08ae 0x2e2182c6050a6e 0x26cc3b9801d0b1a 0x7bc3bc81a30626)))))) (q (q (q (q (q (w 0x2e611d87770696 0x1e120dec33d0379 0x133c2c181ef87e2 0xc4c1d781550306) (w 0x1e2c2fe85ab0307 0x6f43b9853f16f6 0x23c30d8ab30422 0xc4c11d8777067a)) (q (w 0x18640b18182811f 0x33418287870f16 0xd8c3bd862905da 0x1243b9834905b6) (w 0x2e43a9808f0ef2 0x85c11d87770e26 0x1e1a047c78f0476 0x1de424b84a9075a))) (q (q (w 0x2fd4246823d0976 0xf3c19681a300f6 0x155c2aa87730f02 0x3dc3868acd124e) (w 0xe8c21a8573011e 0xdbc2bc878b0bfa 0x2e611d87770636 0x1e0402b8b3d0001)) (q (w 0x12442ab85550ee6 0x3cc01987530a12 0xa34213403381ae 0x41cc8051034a) (w 0x1244302853f097e 0x2fa419682aa80a3 0x1443b982db0aae 0x2e40608ba50ea6)))) (q (q (q (w 0x1c4c06b831b0066 0xd8c2b9808f0c82 0x17f42bb83a3086a 0x1ddc1b785790f16) (w 0x2b2c19340338476 0x1440708459058a 0x189430287130ea6 0x12cc25d4051811e)) (q (w 0x68c252829305a2 0x19c06a8159065a 0x144342810d0bd6 0x1dcc5fa8779022e) (w 0x30417e831d0406 0x10d41b18573011e 0x1e2c2fe85770746 0x8ec3bb836f0af2))) (q (q (w 0x83438640518066 0x1e43bc802b03f2 0x1e2c2fe803300a2 0xe8c1b784350af2) (w 0xae047823b0eee 0xae0158937011d 0x24dc2e6804d01f5 0x14fc00e80250092)) (q (w 0xd2c3b987790ea6 0x23c0158349067a 0x1814389823b0eee 0xce16288988057) (w 0x1944172815b10fa 0x18f43898bc70c0a 0x196417881ee809b 0x1d4c19b81b7049a))))) (q (q (q (q (w 0x1e3c30d8635000a 0x1de4015877d0bc6 0x394019404d809a 0x1814173830f01ba) (w 0x1e1c4d387788067 0x176c120844906fe 0x143a98605156a 0x1c32028c02b0efa)) (q (w 0x90c22f8ba50826 0x1e2c07385fd0412 0xc9c33a85750d26 0x1d4c1a085730e26) (w 0x2b341db40678eee 0x17f4104850d174a 0x6c1dc83c10f16 0x17f4104831c811f))) (q (q (w 0x35c01188c10f16 0xd04033808f08be 0x176417982ed0ef2 0x1d4c58d805105c6) (w 0xcc3bb8573000a 0x1c4c31e804d0ef6 0x5ac015877d0c0a 0x12640e186588067)) (q (w 0x1c340c486350fb6 0xd0417b861b174a 0x7e43b7870c809b 0x1362fe8243009a) (w 0x155c00589270e19 0x165400e87730c16 0x1ddc0268779034e 0x108419b87010a92)))) (q (q (q (w 0xcc2bc85770f16 0x15cc00287530e26 0xac3be85e30f1e 0x40c24c815c8067) (w 0x1438981a7066e 0xac3be85e30f1e 0x178c0c8878e809b 0x1df401984830f0e)) (q (w 0x7c14840518056 0x28543bb89a70ef2 0x120c3c380510ef6 0x143a987130066) (w 0x83a019c02b0efa 0x125c2f1878f06fa 0xac3be80050ea6 0xdf4334878e80a3))) (q (q (w 0x188c02640678952 0x3e4627863f1672 0x1d4c24b806708ea 0x21cc3bd8039000a) (w 0x1df40198781091a 0x178c3c7404d8056 0xe40268779047e 0x1df4002875300a2)) (q (w 0x49a026c7770056 0x26f431f81710c4e 0x18143c088d10c76 0x1df42f184830066) (w 0x16345df40518056 0x84407c81691552 0x18fc3bd83ef18b6 0x178c3c7803310e6))))))))) (q (q (q (q (q (q (q (q (w 0x1dca033c02b0efa 0x14dc29f878b0e6a 0x186c028849b00ce 0x143a985e30f1e) (w 0xbdc1a0802b0efa 0xac3be80050ea6 0x13402387870eee 0x743e1889680cf)) (q (w 0x13c3b9408f8e02 0x174c3138421011e 0x1de401380510c7e 0x1343c3804700ce) (w 0xac3be80050ea6 0x11c02740278066 0x1d4c083846100a2 0x1dcc34b8605000a))) (q (q (w 0xc3c07281eb0356 0x53c03286af16be 0xc34389854902b6 0x1df4019863f0ba6) (w 0x25a026c0270056 0x2d041f38051012a 0x186c1a38ba70022 0x1dcc026877905fe)) (q (w 0xc3c186845b16be 0x18fc3bd85d3029e 0x178c3c7815b10e6 0x18143898033004e) (w 0xac3be80050ea6 0xae1a0864e804f 0x1e1a019c0ff0ad9 0x14ac294878f004a)))) (q (q (q (w 0xc5422e8b52809b 0x14611c878b1036 0x178c3c7833700b9 0x1c4c2a481b50efa) (w 0x9c172877907c6 0x19e18688810ef6 0xe8c0e581a304c5 0x178c046878e811f)) (q (w 0x236013808f0efa 0x38c3be888b05f5 0x177c0468753000a 0x71c0ea824f0a0e) (w 0x144049800f00ce 0x15240da4051804e 0x38c3be888b0ef6 0x19a046c713000a))) (q (q (w 0xcdc36c406783aa 0x1df42f1878f087e 0x1d4c033824f011e 0x151c3c58781011a) (w 0x14601380510a8a 0x1124303812708d1 0x1e0412b87870906 0x19e013878f0136)) (q (w 0x19c1f2825b07bd 0x1e3c04d859707a6 0x294c15085e302ce 0x9c04982791672) (w 0x54c1b0829e80cf 0x196c31987850876 0xcdc04d859b0dd6 0x9c08e808d8f1e))))) (q (q (q (q (w 0x19c3c585450566 0x19e3be80510eee 0x23e1b781d90d41 0xa7411983630001) (w 0xcb4013808f0f02 0x23e03380510eee 0x166c37586330f09 0xb7c2ae8000812b)) (q (w 0x10d41aa81a502aa 0xbdc558833d0462 0x25e01383a307c6 0x1de4026811b0869) (w 0x24c1d18625012e 0x252026c027001e 0x1e3c04d866304e6 0x1e2c04985fd009a))) (q (q (w 0x1ddc0138067011e 0x9c257404d80a2 0x16fa028c04d0ee6 0x552033c32d17ae) (w 0x19e27480670a66 0x1343b982db004e 0xd246208776811f 0x1de40268773011e)) (q (w 0x1840a3408f80a2 0x3ac058409781e6 0xd3c00c80970e1a 0x6408787768033) (w 0x23c3a981a3092e 0x1443bc80250f0e 0x1343b980270e26 0x198c20b80948033)))) (q (q (q (w 0xb6c00c878f0136 0x9c026877309d2 0x8ac44880368033 0xbac3bd402589d2) (w 0x943bc833704c2 0x1dcc1a685e30f1e 0x143a98027009a 0x232012c0190efa)) (q (w 0x943bb85e30a92 0x9c38980190efa 0x18b41c280d88033 0x146434440258532) (w 0x322013c59703ce 0x22f43c9403785ce 0x1dc2026c3a3069e 0x67400c405185c2))) (q (q (w 0x23e0a28018811b 0x640ba804b0451 0x9844db404b80a2 0x8a402587f30032) (w 0x15ec3ee404b8032 0x2040bd40958096 0x20602587dd0e9e 0x12c3ee848d00b1)) (q (w 0x62058c837012f 0x7b450d40818102 0x25404040b9845a 0x3260cc8018812b) (w 0x2543d58347020a 0x33605880d70fe6 0xf5428a813300e9 0xb9c40381390d32)))))) (q (q (q (q (q (w 0x20dc18785d705d2 0x2543d5801100fe 0x33402587dd0fe6 0x6b42a4826c80eb) (w 0x640cc810516ba 0xd1c03a849b00da 0x2543d587f30e9e 0x1d6028804b0fba)) (q (w 0x2c0c340817b0031 0x12c3ee80750e9e 0x2c606880b0812b 0x2c2066c1f311e5) (w 0x25440c40b18192 0x84a04ac0b1065a 0x20dc07f825100da 0x16404b854908fe))) (q (q (w 0x217403f874f0332 0x21f406b82e5012a 0x6402587dd00ea 0x1d44e1808080b3) (w 0x12c3ee80590f56 0x2f400c404b80a2 0x166142804a80a3 0x12a03ac43f0115)) (q (w 0xe9c156807511f2 0x1d62a1879d0a6e 0xdfc02580b50f2d 0x14dc3ca80750716) (w 0xcdc02e82a680eb 0x1d41f188f90096 0xdc400c405d8a6e 0x49a040c79900eb)))) (q (q (q (w 0x9c31d85d7156a 0x16743ce83df0b2e 0xdac31482b1066e 0x108438080191842) (w 0x1d542f1804b1672 0x181c2308081000a 0x269c3ca402797fa 0xdfc12a84288117)) (q (w 0x3084045809585da 0x1d5401387a317fa 0x9e38b8081000a 0x1e62040c3d50d69) (w 0x2943e3408b800a 0x2963a38548812f 0x1522058c7170215 0x3563e580bd8e56))) (q (q (w 0x204206cc70f0a91 0xb3440540e183fe 0x3ae246888481cf 0x3ce29b853f0f4d) (w 0x198207bc11d1029 0x2d9c3e740fb8962 0x14cc2df41078fb2 0x45e1058570821f)) (q (w 0x222a08dc4e509e1 0x28a039c2e500e6 0x43438541338926 0x22040b688728273) (w 0x1cac3fa82e71116 0x1a40d08146828b 0x2ce437040698936 0x182421b8bf512da))))) (q (q (q (q (w 0xd8c40141558096 0x1d1c102881502aa 0x5564e187d90096 0x2a60d780a90491) (w 0x2d400e821b01e6 0xe2432082390e8e 0xe9c0d38b391006 0x55415a84290542)) (q (w 0x3ce2f9899a816b 0x91a0aac37d0095 0x12a01dc03b007e 0x26c0254159866e) (w 0x5761b580188137 0x6fa0b1c2b50b01 0x3184391416984f6 0x9720b6c03d007e))) (q (q (w 0x2e3a0bac2e700fe 0xfc4025417b86c2 0x37e06f80188307 0x44163846107bd) (w 0x17b445e831c8313 0x9843cb41918bba 0x6762ac828e8333 0x90a0d5c5fd07ed)) (q (w 0xd143a541ad8bfa 0xa61278028835f 0x131a0dac0ff04d5 0x3c00341b78aae) (w 0x65e16d8196800f 0x4ba095c2030255 0x1a642a6412f8aae 0x2e60fb80b8837b)))) (q (q (q (w 0x802005c5570015 0x151402e41c38936 0x7ae308868880bb 0x5920f6c60709dd) (w 0x10ac037416582ce 0x206308808080df 0xc5a0f7c62f0585 0xf42c441f3865a)) (q (w 0x81630186488403 0x58a104c4870759 0x18441124163800a 0x17e02f82648417) (w 0x135201ac2dd0069 0x18d4025420d890e 0x84e30d804a841f 0x12a10bc6190095))) (q (q (w 0x18cc02542258c62 0x8b6295804a8453 0x12a119c6630095 0x1664025423b8ca6) (w 0x9062cf804a847f 0x12a121c4bd0095 0x10ec02542498a5e 0x94632d804a849b)) (q (w 0x12a12ac6570095 0x195402542578cb2 0x10e32080428097 0x620a6c14d0031) (w 0x3b400c40f181e2 0x3a6074801881db 0x6212dc3670031 0x3d400c415f82be))))))) (q (q (q (q (q (q (w 0x3be077801881eb 0x6203ec07d0031 0x66c00c407780ee 0x6360c680188337) (w 0x6204ec09d0031 0xb9c062401982c2 0x58612080a2818b 0x163404d84dd03d5)) (q (w 0x976396842c83d7 0x1cb42ad817b0141 0x1ac0bd827c8143 0x10fc051872d0142) (w 0x66c25d406b8ab6 0x5ee0c680a28143 0x9962ee85e517f5 0x3a607780e90f69))) (q (q (w 0x12a40aa863b1021 0x3d407687b484d7 0x18c077814684db 0x394174832680c7) (w 0x12a077c315061a 0x12241f541478952 0x554408427387aa 0x9e623f84830972)) (q (w 0x22043fa8549011d 0x23c0a2427d8e56 0x9f40ea8b5f029e 0x256a0a2c72b02b6) (w 0xaf4321427d83ba 0x12ec0c68252850b 0x26c0fa428d8b8e 0x43e165810e851f)))) (q (q (q (w 0x5600a81571425 0x8940abc22f0155 0x8be11685ef0452 0xa6621f82bd07f9) (w 0x12a14ec21304ad 0x89460342a78426 0x3452e42ab8452 0xa9e0ac82a6801b)) (q (w 0x8bc02c822d02ad 0x124415c415782b2 0xac61098254855b 0x12e0aa82170095) (w 0xace11482251109 0x205215cc15504a1 0xa2205ac7ef016a 0x5143cc42c3800a))) (q (q (w 0xd140d782ce828b 0xb1e0f88c2c858b 0x952168c233075d 0xb4216ec09b0466) (w 0x12c1ef42df85be 0x2543f740ab8156 0x1fba171c74705c3 0x26c0a342e984c2)) (q (w 0x13ec2a884dd08d6 0x95a0a3c5f30bda 0x93404c42eb82aa 0x85408d82468133) (w 0x426084888307aa 0x46e24b824d14d9 0x8b404d822f05b9 0x11c0278792842b))))) (q (q (q (q (w 0xcb4001424788c2 0x253426440038346 0x193425480030f96 0x11fc24387cf087e) (w 0x23425d40038c0a 0x20a178c7cb065a 0x10c430940038006 0xafc25d89f90f9e)) (q (w 0x14fc38f81a3065a 0x178c3e540838952 0x163c2c8808305e7 0x120c30285930c9a) (w 0x10fc16182f08107 0x2a4407e810885e3 0xed405980530d2a 0x15c13989f90842))) (q (q (w 0xbc43e783d50382 0x19342c785910952 0x1c7c0fe860d0b26 0x1d64241853f0c0a) (w 0x2f5c28840538106 0x3fc1278c1e8107 0x20c3e5846d04ce 0x20e090871f0aae)) (q (w 0x1f644fc83bb0159 0x163c2c884ab0106 0xf542c9864d0b1a 0x1c7c12387cf0a7a) (w 0x14c3c980030c0a 0x14e07882208007 0xbe440182f705c5 0x1e9a041c239013a)))) (q (q (q (w 0xe8c17b8083016a 0x18c09c4083813a 0x32424d8341026e 0x2b60ae880280c7) (w 0x1a403186c30145 0x27405a80bf0682 0xe8c02980830f4e 0xe8c05a85e30426)) (q (w 0x2c32031c7a7013a 0x2d41a082b50106 0x18c4fd83a3013a 0x139c58d40698f4e) (w 0x40c25f84010812 0x181c2248a891672 0x18a424689a7109e 0x1a40e4815d1006))) (q (q (w 0x27405a81210e8e 0x1e9c03188330746 0x1a40e38ba880c7 0x2d40908063026a) (w 0x2741d180530f4e 0x18c2f1821280c7 0xe8c04e87a7016a 0x3dc10982e080c7)) (q (w 0x2743a3815d1006 0x1a603182390746 0x2743a380950159 0x1c2a056c0630472) (w 0xc745d681f10d0a 0xd3419a40b3869a 0x122c0828832816b 0x6841bb83330422)))))) (q (q (q (q (q (w 0x2cc05a80f904ca 0x1a405687ef0022 0x14c0418063069a 0x14e1d182210746) (w 0x18e1f3861f0145 0x852034c2db05a1 0x2b604d8083882e 0x26a059c6091465)) (q (w 0x205205ac58d003a 0xb3a029c053048a 0x2fe1198251049a 0x124c08981c30945) (w 0xa043ec40fd892e 0x2054046881500a6 0x42618f82e8820b 0x39406e81b10619))) (q (q (w 0x4422485db061e 0x1db403f87470f4e 0x1fe02987d9000a 0x1dc0ca88230865) (w 0x60c0518253180e 0x8fc120809b049a 0x84c064825504ae 0x4243f7807f0472)) (q (w 0x23c40182e70c52 0x143b683a301ee 0x1de02987d9020a 0x12ec126823b053d) (w 0x1dc155815306c2 0x1db406483a301ee 0x945738105000a 0x1d1c082808f1006)))) (q (q (q (w 0x1f6405280530fb2 0x8cc056402580a6 0x1de16d84e900a7 0x80203fc1551405) (w 0x9340e140a582e2 0x3761a285e0815b 0x47a07bc24d0975 0x3cc181829d02aa)) (q (w 0x69411388e50666 0xd0c21582130326 0xaf404140f38466 0xf9409640838466) (w 0x112c3768084820b 0x2743e541098baa 0x202a08fc1450227 0x3240ac86a101a2))) (q (q (w 0x47e08f8269004a 0x4d64c98a210f9d 0x3040618147173d 0x8b402c87d509b6) (w 0x12c58784fb010a 0x83c1dd848d130a 0x2ba438f87cf020e 0x21cc09a81dd03be)) (q (w 0x151430480b509fa 0x30e2ff8159004a 0xac2083cb610f8d 0x21cc3e44135841e) (w 0x26c083813516c2 0x4d43e44107927a 0x1f1c4c288730136 0x30c08381dd0f9e))))) (q (q (q (q (w 0x52a061c159004a 0x4de4c9810784c2 0x1f3c157863d0175 0x77427b81df0e3e) (w 0x87a05dc609026e 0x2a242eb82bb156a 0x1f2427f85530c52 0xeec535809b026a)) (q (w 0x2b6438f87cf0f8e 0x48a09bc1590a8a 0x18f42ed849d02aa 0x4240428997018e) (w 0x77c38f87cf091a 0x4dc0ee84f909ee 0x32409080c30176 0x2740ac80250a8a))) (q (q (w 0x47c064815901a2 0x109435681e8810b 0x2c3c01184e104e2 0x150c5ea850109f6) (w 0x192011c48d0776 0x1c5c3c98b530506 0x8c2ba83b5013a 0x1e742a183bb091a)) (q (w 0x2160428717004a 0x16e24d815900b5 0x154a042c0c9010a 0x1a4205dc1d9056a) (w 0x3443ce40c38776 0x2ec06481590186 0x48408f808500ba 0x9f4012405d804a)))) (q (q (q (w 0x216089805d0ebe 0x1d6205dc0f508dd 0x2140028ad9013a 0x94195805d004a) (w 0x22e0458754810b 0x2b202ec05d010a 0x8fc0254085813e 0x904128409f844a)) (q (w 0xa1420c858a815b 0x26c15e82990b42 0xaf40be40c7845a 0x2d4c02a802281eb) (w 0x9e42a183bb0506 0x8e39580c9025a 0x156050817b0975 0x54c1208a5d0306))) (q (q (w 0x10fc01985c502de 0x1d7c19d880b0ab6 0x232c11c87cb0046 0x8e02e8025013a) (w 0x8a084c09b04e9 0x8ac147402382b2 0x181c30480908227 0x10bc10880d28123)) (q (w 0x64427484db08a6 0x3c45ea898509f6 0x78c0f287cb118a 0xeec2468a21038e) (w 0x8e4048872b0a86 0x8c09680250af2 0x7d2048c7e100ba 0x150c10581eb0456)))))))) (q (q (q (q (q (q (w 0x94395880b07be 0x414069c48308c2 0x1740ac80910022 0x85c10782568123) (w 0x21412e410582aa 0x48e21f809b023f 0x2f5427d81e5039d 0xeec2a185791442)) (q (w 0x1254067412d8e56 0x97209cc155026f 0x4a40c6819b02c2 0x4e4408843f0372) (w 0x1d7c3f0812d1016 0x9402e80230122 0x934094413982b2 0x1ac2c54147831a))) (q (q (w 0x15b411f82410136 0x10fc0a3872d04ba 0x8c02e881101a6 0x202a035c1390122) (w 0x1ac0aa812d026e 0x2443af8023004a 0x1ae10989d08047 0x53a011c1590045)) (q (w 0x56c590863f00ca 0x2460d9899280cb 0x2443f240d38fd6 0x42406984830416) (w 0x2dac03285730066 0x1f1a019c16d02b6 0x2740198091820e 0xacc02c88848067)))) (q (q (q (w 0x4240b7815301a2 0x32401985370a86 0x166064805a8067 0x15cc084820b0061) (w 0x196008848300ca 0x19429b886b051d 0xb434f805907be 0x442418607013a)) (q (w 0xa4463240338066 0x14387875b0472 0x3bc0e9832680b3 0x1d640ad865116d6) (w 0x462032c0050e1e 0x10fc19985c50b1a 0xa2c10582cd0ab6 0x19417b833f056e))) (q (q (w 0x84c303848301fe 0xcc38781ff00b2 0x12e2019c159000a 0x56424b81550192) (w 0x9402e80230066 0x564082875c80b3 0x1c3c11c875b0522 0x33c15640d3800a)) (q (w 0x111402a40ef88fe 0xcfc505806b0146 0x564077806505ee 0xcc0aa805901a6) (w 0xce011805d004a 0x13c12e80470135 0x152202ac43f010a 0x10fc08f40598e66))))) (q (q (q (q (w 0x1aa4510809b00b2 0x5642bc809703c6 0x30e2a180c280cb 0x1f9439980950cfd) (w 0x56403280550186 0x56406340558472 0x164115849b00da 0x15406185790d52)) (q (w 0x166012802300ba 0x3441ef80310225 0xbdc03583e702b2 0xd1c0618059005a) (w 0x8c02e802500aa 0x1660ac812280ab 0x414067899f0ff1 0x55401280c302b2))) (q (q (w 0x1560198055092e 0x2fdc14381d100bd 0x137c10f83d9014e 0x40c0b286bd0a46) (w 0x2dac10c84010d1e 0x1c3c3ad81a70986 0x17e00280c30af2 0x196109822b0665)) (q (w 0x11c01a81470145 0xcfc035815900ca 0x7fc506805f05ee 0x36406182cd0eb2) (w 0x94019800500ba 0x33a01ac02300aa 0xd40aa849502b2 0xcc02a80c3059a)))) (q (q (q (w 0x1d72011c023004a 0x14401140338522 0x8941248254806b 0x3443e74055845a) (w 0x8c11989db0e4e 0x23403a80250af2 0x1d43ac405d8046 0xd4011805d13b6)) (q (w 0x2c0c3c9405d804a 0xd4012805d004e 0x8d41808bc080bb 0x9202fc111035e) (w 0xb4c3ea40658d56 0x21407e809b0f9e 0xb7c05f82cb0422 0xebc03a82c5059e))) (q (q (w 0x8cc032868d068a 0xd401181a300ba 0x16cc25d4065804a 0xebc16780bf049a) (w 0x68c0328795068a 0x19602e80230466 0x26a035c6ab0ea9 0x1be4126825116f6)) (q (w 0x8c2042c233075e 0x2ac404281a516f6 0x84c0358759067a 0x9403287550eb6) (w 0x17601a805d0046 0x8440c580b3105d 0x9541ef85ef04de 0x221c37e822d0106)))))) (q (q (q (q (q (w 0x15142bc8233016a 0x8440c5406583b2 0xf7c3f285ef04de 0x8b404d808304aa) (w 0x55437c8065110e 0x7642bc8233049a 0x26a032c0250046 0x194035c251110e)) (q (w 0x9401185790466 0x162c24f823c80cb 0x69405184450b86 0x17bc1ef826f0462) (w 0x14c04d82dd057a 0x55437c888700aa 0x15e40908233049a 0x19410980250046))) (q (q (w 0x8cc035805d006a 0x9401a85790046 0x14d429b805280ab 0x14e12686f91642) (w 0x14c128893d0135 0x154013879303c6 0x8cc01280350af2 0xbb418240538046)) (q (w 0x78c3e487c70c52 0xd2412d8077127a 0x8c02980350af2 0x2341d74035804a) (w 0x8c11982db006a 0x3cc034403580a6 0x8c01a80558686 0x85c175402380a6)))) (q (q (q (w 0xa7404c82d0806b 0x31240c540538466 0x3b405d405780ae 0xb6016809680bb) (w 0x63c16f805f0145 0xeba02fc3450426 0x17cc2ae40658596 0x1ae107825480d3)) (q (w 0x85c114824304ad 0x15e449b802280ef 0x12440924083804a 0x10e1548042810b) (w 0x180c1cb85910b25 0x266041809c812b 0x1fd2053c08300a1 0x9401b80b3811e))) (q (q (w 0x29c3e5872b0106 0x8e0118099023a 0xf8c118853301e9 0xde27a8022804b) (w 0x20e114822514bd 0x8a04cc3c50045 0x80c01140a78bfa 0x2fe2ab80228177)) (q (w 0x8a061c24f0045 0x13ac01140c7843a 0x34e2768022819f 0x8a076c5090045) (w 0x141c01140ef8a1a 0x3f62c1802281eb 0x8a081c0370785 0x155401141098792))))) (q (q (q (w 0x4660fc80228227 0x8a08ec50b0045 0x7ec011411f8afa 0x49601b84388247) (w 0x8a096ca2d0045 0x249c0114137947a 0x51e13380228273 0x8a0a5c3910045)) (q (w 0xdc20f4153836a 0x5960d5802282c3 0x8a0b7ca1b0045 0x24c011400f801e) (w 0x5c60d680228127 0x8a0bdc68b0045 0x6dc011418b8c16 0x1e0038022831b))) (q (q (w 0x8a01bc0370b99 0x97c011400b8016 0x4ae0958022831f 0x8a097c12f0045) (w 0x674011419183ee 0x65614980228327 0x8a014c0290045 0x404011417982f2)) (q (w 0x2e605c80228203 0x8a066c0cd0045 0x614011406f80de 0x66e1608022830b) (w 0xc4c1890045 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102265320046633),(1,445704660241359649037070352436),(2,532505),(3,140753260642406),(5,815244451555352679),(6,1053962173263904920),(7,1908838),(8,100616656592982),(10,70729687520766035332595859),(11,128657491853475),(12,87971266199692),(14,60480052191273),(15,56628808704041),(16,463903200232415267),(17,228),(18,1017924028986679398),(19,12148080680),(20,16577273900),(21,6752323570481449033864),(22,58035080930561189852119085),(24,7379521881134630494280),(25,56220658715042879360925702),(26,140754267332734),(27,7449976876),(28,13423403111),(29,57177356402695),(32,531481937547378695),(33,1076488965278654567),(34,74357498213433237096063031),(35,14362927207),(36,3800277001905436303366),(37,1153058959533990014),(38,869296443176157224),(39,110514207531161),(40,1581100),(41,75564984997889723398881406),(42,106115154387070),(43,4989925902353135302064923253932057),(44,905316444102705254),(45,110511657263230),(46,815240603197677633),(47,58337423088455539783352423),(49,9445732883615500714137),(50,1153027619828392096),(51,7121271971551688777830),(52,9261134820345860194406),(53,1153056760510505086),(55,109964116287657),(56,900812294115631236),(57,4685738737340367863814),(58,1581237),(59,140752186957950),(60,8523309111),(61,14027366532),(62,9463439404),(63,7969961822626344280190),(64,31435871735624143573663766),(65,1130515668736655412),(66,70122383470058209267867673),(68,1004359347591594057),(69,105564391800872),(70,1581217),(71,1531948),(72,819754092590432300),(73,1859686),(74,69825901060143),(75,864791196093284397),(76,13758963909),(77,16040050790),(78,1482796),(79,140753260699774),(80,140752388227217),(81,11678236816),(82,28713980702916877089955861),(83,2007221),(84,171520758116787425317332887002969255690246),(85,5192915902912189920106097669029990),(86,140752387956862),(88,756633877812191272),(89,105557411708972),(90,131400095686697),(92,824256600089059372),(93,12148088997),(94,105557411668013),(95,1908905),(97,1941548),(98,279255616047128582),(99,127558516908076),(100,1319065),(101,55617340012340322191581334),(102,8560081979954259320968),(103,1925347),(104,140750978547865),(105,1859747),(106,105565196386349),(108,83566440849432),(110,106115154444441),(111,1425569),(112,117660630319190),(115,109964048924744),(116,864780199165861952),(117,1053962173263970393),(118,129757942939812),(119,1099008066618687652),(120,12147957909),(121,869295344739164286),(122,1099008067021586596),(123,1153035864554856574),(125,1153041915560198345),(126,1941709),(127,11879653420),(128,11074052140),(129,178125716103172),(130,140751918293118),(131,810683670746005548),(132,13490495621),(133,29140413947910),(135,9445795942807652130918),(137,1908937),(139,75566645439072129009442860),(140,12148056227),(141,968382782207369342),(142,1099005867595432100),(143,1941739),(145,127556503502892),(146,7315734572),(147,69276346867742),(148,1153043564760137880),(149,905323042716328089),(150,135805525622948),(151,100616656674969),(152,9076843043636752203878),(153,122609976328336),(154,1153052359041409150),(155,9003056067342048198788),(156,129757942816931),(157,70124191552762045392953493),(161,4501271295502485340164),(162,105564391079989),(163,13154721836),(165,140753461944521),(166,10671579283),(167,3244155),(168,36876074749801035976720409),(169,140751448383532),(170,14967038078),(171,71939720388256304020308070),(172,2105470),(173,434195),(174,1532085),(175,1220749),(176,4501537035922677743660),(177,468410098931572777),(178,100617462030484),(180,584362711161498060632718368812),(181,6913024044),(182,12214247431),(183,801734203301724323),(184,100617461899397),(186,4685752250338273230854),(187,9445777919614056407142),(188,11342749740),(189,824251650810118246),(190,9076870068534930358374),(193,14967070846),(194,140753059291312),(196,900820542130692198),(197,99517144965267),(198,134156190654633),(199,9445831974905823641805),(200,11074297900),(201,1017926229217943721),(202,140753327694000),(203,129755862540457),(204,837761894030172200),(205,134156190556324),(207,463922444504809545),(209,12953329817),(210,12953436321),(211,35737819275309),(221,783718705347731559),(222,900820541056557159),(223,8707655929794820931628),(225,1153043563887837337),(229,12953460780),(230,98966247579700),(237,7084346957107299483693),(240,102815814148140),(243,463924643527991334),(246,490951190168395849),(247,481930244065239066),(249,1044957173300863078),(258,69827176546398),(259,6752323573779983917158),(260,55617339782617703566205001),(262,455617247499204223765121064998),(265,16577388670),(266,1044947276689031270),(267,16577650814),(274,16846250110),(276,16846119038),(278,16576921702),(279,9261337509270549151846),(280,100617059360870),(281,17248559230),(282,783718705347706983),(283,1053944579265749037),(287,16040943742),(288,16040452222),(293,105565331324982),(294,14966579326),(296,140753462083710),(297,11879563308),(299,1153058960070918270),(301,1581243),(304,4362559543),(305,792721499642830892),(309,8228112617279060516928),(310,864790645130305600),(315,1053944579064422533),(316,9445597744837132230720),(317,100067035111527),(322,1153052362329890918),(324,83571407069208),(326,9445795942809598558252),(330,549471593689333786),(335,9445804952206936621100),(336,35737148137504),(337,105563317854232),(338,70124486732194070666453036),(339,1126030763625996414),(342,13423018073),(345,1130515670078832712),(348,140753462026366),(350,15638012006),(351,13490462873),(353,10201587777),(354,106115154362521),(355,70124486763725866671612067),(362,106115086327859),(363,102266795630643),(364,100617462030438),(366,1126035159725883494),(367,869295893890867326),(375,9445719368420316938392),(377,105565196902452),(403,477400253406953476),(406,2105537),(432,1712333),(457,31435318265738591692202009),(472,108312768168068),(487,112163609419908),(497,16577388646),(499,11678261401),(511,3342442),(512,3317866),(514,112710814679172),(518,120407396073604),(519,129203489095812),(520,14967070879),(529,58280492318750),(530,3186794),(533,106115154387097),(538,12147228730),(543,1712329),(544,2361390425161636904966),(546,1712273),(572,9076770979995400216723),(573,100059450884140),(574,531478637602889778),(583,328785314934104084),(587,14564384921),(589,14564270233),(599,106115154387046),(601,977396031058018480),(603,140752388292816),(604,140752388292768),(605,140752388227232),(608,4686022498755065725022),(609,3244077),(612,122060287901856),(628,15637749862),(647,1153027618821636249),(658,477410699841159172),(659,71335183583371458252169318),(660,16577650790),(676,3557138438),(678,109962437927015),(681,3837215527698396643352),(692,3557105699),(695,48383075459097),(713,69826908110910),(721,36876259154195775865536516),(752,106115221553305),(753,1040449),(768,3557105669),(789,106115087376438),(797,56631157776457),(808,5906014213),(822,74357719601438152717828198),(834,1107986125795041427),(871,89070240825351),(873,3252549),(898,756693807639068712),(914,65289927228437015951573145),(918,11879653534),(973,810737003167514676),(976,125909316288644),(986,864780198695960640),(993,1648386740300103743),(1019,837758600931737658),(1081,884795),(1082,1841990940500213764),(1086,3691421716),(1087,9076798003793328914582),(1088,3959857188),(1089,1787947744971767812),(1090,1053962173263970376),(1093,3959857172),(1095,77379443674465396205240374),(1100,549504032302317589),(1103,29140413947945),(1132,5839028244),(1179,1040492),(1211,9076622340864785719446),(1235,118209782390937),(1241,1153027619828342944),(1246,531473140380385302),(1249,30240126902313),(1252,869294787197771817),(1270,7969822190145161560087),(1292,102266796204086),(1295,3557179417),(1303,3959857177),(1306,1053962173935091798),(1321,35738289020969),(1323,262457192598933338477446610948),(1326,1053962173263904832),(1327,1053962173263806516),(1337,29140078370836),(1345,572024230804463647),(1390,33249297426088779860983830),(1391,9999671349),(1421,549504032302391315),(1429,463918595274367001),(1436,876589),(1439,1107988324952621206),(1444,13423386765),(1476,864791745782644800),(1492,9002835366218879410324),(1499,43828246911458822951649286),(1501,463901001746030614),(1504,9076667379610442473622),(1512,396339309344661509),(1515,1941631),(1519,38387195193896963911598121),(1522,1053962173263970501),(1525,968374536876777616),(1536,328789163828871193),(1565,57177826205703),(1568,3691421721),(1586,83566776385560),(1592,99516003336216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4ca011c7a10045 0x3c0bb84b9088a 0x151c1c94133865a 0x1f1c03c87c882ef) (w 0x6860b68548833b 0x852081c6d30205 0xaf404d82330296 0x5360a6817e8357)) (q (w 0x9620d6cbd7032d 0x10fc02780ff0a4e 0xa240bc80c300da 0x13a43e58097000a) (w 0x178c06a808e835f 0xe5406a81748363 0x1f8439581b10fea 0x5d60d681af0bc6))) (q (q (w 0x6b650f870f0215 0x2420d7c1750355 0x23a048c7cb012e 0x24412582e5035a) (w 0x1c3c01941b180b2 0x92c11c8a1f0ebe 0x2440d8805905ae 0x1f52019c175035e)) (q (w 0xe5404280450a52 0x24c3e387590f92 0xb5c0d68050808b 0x11612d84e9008a) (w 0x11416d834f00cd 0x1f2c03987f4808b 0x23c2f187e10e56 0x19e172810a80b3)))) (q (q (q (w 0x178c039c7e10e56 0x1160228059012e 0x2aa02cc1cd0f95 0x8b4049809b02b2) (w 0x5640c7822e810b 0x2142ef80930136 0x13a40198045010b 0x72c06185c68067)) (q (w 0x6b2022c32d087e 0x178c0a2409185aa 0x96c0ce40ab85e6 0xef407288d88217) (w 0xb9444f80b081cb 0x2c439185488163 0x2ac019810b00a2 0x6ac04240b18066))) (q (q (w 0x30c1424175801e 0x2120c7c09b02b2 0x25c083419d801e 0x2c43e381750f96) (w 0x5d60588174820f 0x3620c7c18f0339 0x6740a2800500b6 0x51400280d90192)) (q (w 0x2c40838175031e 0xb6c2f040338066 0x55a083c34f0163 0x21421f814b000e) (w 0x24c04d800f02b2 0x2162f187e0800f 0x1fd204dc5e30f31 0x1d40ae85e300f2))))) (q (q (q (q (w 0x18ac04241458066 0x9b2019c033028a 0xcc003405d80ba 0x69424b81328067) (w 0x42408080ec810b 0x96c00087928203 0x1e5a084c08d095e 0x43aa8133945e)) (q (w 0xcc257825b0212 0x2a0c2204109811a 0x180c6008057015e 0x2be44580b280af) (w 0x51639580e30a92 0xb0c08487cb0546 0x52e15f8109800e 0x37404285b30cd9))) (q (q (w 0x15cc254810f03e6 0x14449b8b390982 0xf8c049800f065a 0x42401986030c4a) (w 0xb7c03440858296 0x2141a283e305ba 0x1a601981090346 0x2160c4806d02f5)) (q (w 0x42404280690155 0x2034c0070066 0x24c01280df02ba 0x9603a82d90136) (w 0xa6c08e81c700ad 0x16340bb85930772 0x844098817d07a6 0x24c00780c702a2)))) (q (q (q (w 0x180c17b80a707c6 0x9407385470c4a 0x1cac24882d90136 0xcc16180750546) (w 0x8c4065400f80d2 0x178c3da8207021a 0x3c45d480750232 0x3c042834102e2)) (q (w 0xcc03482f7014e 0x7c3e44007800e 0x3e00387c70f26 0x1e4c012c7170a91) (w 0x3e12d800e8067 0x10ac02f823300c9 0x60a02bc007068a 0x3f425d8a5f0216))) (q (q (w 0x65c21f832d023e 0x26ca02fc793011a 0x17c032c343065a 0x14202fc08d0f26) (w 0x44c02240698122 0x1960468064808b 0x17c0348045004a 0x23412d8000808b)) (q (w 0x1072022c04500bf 0x1d402240698132 0x40c2614045857e 0x3cc1a18052810b) (w 0x1e412d87c880a7 0x24403787c68123 0x108a037c793008a 0x1634102864b02e6)))))) (q (q (q (q (q (w 0x24dc59c85730b7e 0xcb400386050c4a 0x1bc01282db017e 0x2cac3e3406f80a2) (w 0x1c02287cf0eb2 0x1bc01980650342 0x134058403380a2 0x3b2032c793009b)) (q (w 0x16ec1dc82c50376 0x10c425983e90596 0x82425484b90976 0x15cc0338795068a) (w 0x1c5c24383d5126e 0x114083854d0f3a 0x19419680510346 0xce0378033000e))) (q (q (w 0xec2a4406580be 0x204399403b83aa 0xf6003803d007e 0x2f02007c239001d) (w 0x125c31081150e4a 0x844162403f8346 0xfc3ea8003041a 0x1f3c312800f068a)) (q (w 0x14401d8007008a 0x19401980070a7e 0x20c11980348007 0x3c59587d4801f) (w 0x14c3e380450f9e 0x61400387930106 0x1e4c3ac80bf05b6 0x1fe2007c0030466)))) (q (q (q (w 0x1d8c022825b145e 0x31043ae4033808a 0x177c5f2811c8077 0xd404f80770bde) (w 0xec5178768806b 0x12a4094403b806a 0x96c046803b0c76 0x61418681c7006a)) (q (w 0x11411980bf05b6 0x28bc3ef4035800e 0xb5412d80350eb6 0x154001800f0066) (w 0x96c09940338006 0x17c00780330eaa 0xce11c804c801f 0x79c2ea808904a1))) (q (q (w 0xae43ea4035800e 0x1e4c10d80b5006a 0x1143e782330066 0x143a019c0070f8e) (w 0x45a01dc1a30466 0xfe1598885019e 0x28d40678225022d 0xd84051803f006a)) (q (w 0x934061829f088a 0x1634128818302aa 0xfe003821b003a 0x13624b811b00c5) (w 0x12a40aa863b0f45 0x312029c00704a2 0x121c56e85210642 0x156003860507aa))))) (q (q (q (q (w 0x1543d181550099 0x1c5c029858d0482 0x153401c879d0f2e 0x270c119825b000e) (w 0xcc01d8051008a 0x1144e48794808b 0xc019803b00a2 0x68c02b4033801e)) (q (w 0x1d4001800f0066 0x3e10b806a8007 0x3d409685ef04ad 0xb0c0a280588067) (w 0x59201dc0030546 0x15cc125813900ba 0xb0c21a893700f2 0x116001803b017e))) (q (q (w 0x88c16382370389 0x14602e815d01a6 0x36c22f848f0109 0x6045e888830896) (w 0x10d426180010042 0x124401d809d02ba 0xb0c045872b0546 0x860018007008a)) (q (w 0x2741dc856f0f95 0xc3af8491028e 0xa3412682528077 0x30c089843f032a) (w 0x414094404582b2 0x39c247826b0302 0x38c44587f5008a 0x1e6404e81590f96)))) (q (q (q (w 0x1c010875f0076 0x37c07b403b8006 0x14e0ac82c90e5a 0x60c07d80df0251) (w 0x171408f800d0482 0x10fc02985c7030a 0x14e001802102b2 0x9ac43e8a2f111d)) (q (w 0x1f2c071805301ce 0xc01081590ebe 0x840194055800e 0xbba019c0bb014e) (w 0x56412085a901be 0x2cac07040578042 0x15c153804b0fc2 0xcc07e800d0452))) (q (q (w 0x63402980e704d6 0x1d7c05f8055014e 0xc003802102b2 0x12e0c180a08067) (w 0x2dc025806914b9 0x16f411f824103b6 0x10fc0898159032a 0x90406f404b8006)) (q (w 0x8a40c182a70976 0x12c07e811f001a 0xc0108159087e 0x8fc11282a68097) (w 0x2fac43f800c80a7 0x12ec094844506c2 0x9ac05680df00a6 0x84c02580e70072))))))) (q (q (q (q (q (q (w 0xcc3cc80490fc2 0x5643af803b0e56 0x3600380030042 0x6340b280510139) (w 0xc05d80a705ee 0xee01080448067 0x23c11f824104ed 0x2d242df807b037e)) (q (w 0x51c07f80bf02a6 0x1260ac80c302f2 0x189c31f85a318c9 0x1243aa85690a4a) (w 0x8401d82ad0ca2 0x1402c80d90e1e 0x27401dc003001a 0xce19f80328093))) (q (q (w 0xcc125826118e1 0xec0068005017e 0xd5400040338006 0x21c00e83a08003) (w 0x1a9401081870f86 0x100438386cd084a 0x452981671672 0x1d5402482a10302)) (q (w 0x1c00680050066 0x1e4a002c1210003 0xc00087cb005a 0x860cc8794801b) (w 0xce003853f02c5 0x1c3f583d502c1 0x86c05a80348077 0x69c0544035800e)))) (q (q (q (w 0x59c61d801d0436 0x1c15a853f074e 0xbc0b48258803b 0x4003817900c2) (w 0x6fc2038042805f 0x10e0038b49079e 0xf9c09f84710991 0x126c02780cd008e)) (q (w 0x17040ac804300da 0xbc1d8807b02a6 0x2fc0bc80ff028e 0xbe00380010186) (w 0x202c40882e517bd 0x126c3e587990fc2 0x40018007092e 0x1f8400f80b28087))) (q (q (w 0x12600380030f32 0x12e06181130201 0x5643cc803f0fc1 0x23c0cc40518006) (w 0x3c3ea40558f2a 0x1f3c13080350f92 0xfa007c0b502b2 0x3244f6403582b2)) (q (w 0x1e643f080431776 0x1c00083510f96 0x16f201fc5e30006 0x2d4021c43f0226) (w 0x30c3cc87e100a2 0x14602a800302b2 0x30c05a80430069 0x2264445403582b2))))) (q (q (q (q (w 0x5ac23d82e70c52 0xfc02880350f8e 0xbe0038605005e 0xd1c09782a50761) (w 0x405f80ff028e 0x295c22c81ee807f 0x222c1ad835f052e 0x5243fa82e70c52)) (q (w 0x642b4815b011e 0x1cac00d80c900fa 0x1fd2021c0010006 0x5fc0478149052a) (w 0x19242b281110952 0x98c01b812504a6 0xc3028625126e 0x26f2028c0070002))) (q (q (w 0x204431d83d5014a 0x9ac3fa804d1116 0x34401c880b011e 0xf9c028815904f2) (w 0x1ed45c481a90172 0x18143e587990086 0x14017803f063e 0x10e0008003000e)) (q (w 0x220c3fb814f0285 0x3ac3288569011e 0x1b3c20681230226 0x1c141d8840f080a) (w 0x1fda026c15b007e 0x1340e38881011e 0x1fa026c02f0f36 0x582028c001092e)))) (q (q (q (w 0x18143e480578c52 0x8d459f8059800e 0x26f425480f9015a 0x12343ea863b07aa) (w 0x5640de86050f9e 0x1c01c80510426 0x15c3cb405d8002 0x1e743d183d5011e)) (q (w 0xe402881bd0c0a 0x11f202bc001000e 0x20bc3fc844905ce 0x1ffa02fc0070c0a) (w 0x53c31f85a303da 0x18e43a888307fe 0x23c020805f0ad2 0x6f4302815b02d6))) (q (q (w 0x15c032c001000e 0xe42f1805100ba 0xfc026801b0096 0x6e0038043005e) (w 0x1634108816b0a39 0x6440f0813502de 0x1f3a026c0070602 0x1443ea804507aa)) (q (w 0x14fc026805907a6 0x178c0ac86050f26 0x1804032404d800e 0xe402b805100b3) (w 0x6c2f1804d008a 0x1c017803f0086 0x12dc0aa80468037 0x56421f849b009e)))))) (q (q (q (q (q (w 0x1522017c001000e 0xcc01240438d9e 0xce0d08096804b 0x2f2023c0030036) (w 0x35400d404f8006 0x18402140658006 0x26f41f380f9027a 0x67c1ea84a9015a)) (q (w 0xbc22484830062 0xb40088347025e 0x42f181590c0a 0x2016c003000e) (w 0x18ec3ea403180b6 0xc401c87cf00a2 0x294c59c8167024e 0x3415a83ab0302))) (q (q (w 0x94006c0070bc6 0x6c0238065005a 0x9ec0af81be8037 0x30c0bc80ff0276) (w 0x6a016c001000e 0xc3e587e115be 0x6c09780e88063 0xc600180010062)) (q (w 0x29cc00180d7015d 0x35c3e580310f32 0xb2018c0030036 0x178c01a402d817e) (w 0xb401887c70f26 0xb9c23d402d8036 0xb406b887d061e 0xb600180330036)))) (q (q (q (w 0x1e6c02585e300b9 0xb401f8031009a 0x23c02c87968087 0x14401f830f05ce) (w 0x10c2f180450072 0xb4018801b01ae 0xf42a4401b800e 0x440178483037a)) (q (w 0x178c0128001000e 0xc4016801b001a 0xd1c01483348023 0x324131401b8002) (w 0x28a014c00101fe 0x562228361002a 0xc3e580730051 0xc0c027801a8053))) (q (q (w 0x1f2c0088029021a 0x12400dc0030002 0x1e643e587e11386 0x53200dc0030036) (w 0x98c32482530952 0x189449b80c9006e 0xa600380010c0a 0x14c05680150975)) (q (w 0x202c13580c901d2 0x4c0148159008a 0xc0008303021a 0x1f2c00d804f000e) (w 0x54a00ac0030022 0x1e4a00dc14700f6 0x11e2007c7c7001e 0xa60008497042e))))) (q (q (q (q (w 0x3942b486270a49 0xd43f287eb0076 0x5b42a6860500aa 0x240ac801b001e) (w 0x178c02280390052 0xcc0038011002a 0x1944031400f8006 0x23c02f848d0ad2)) (q (w 0x18140b5804100ae 0x240ac801b0182 0x11401c8051037a 0x6c02e8001000e) (w 0x242f18159008a 0x3c00a80110026 0x410989768013 0x2400685e3004a))) (q (q (w 0x54007810d0606 0x202a004c0010022 0x14fc003400d8006 0x461a08000801f) (w 0x1e62009c0030fc1 0xc3fa40158006 0x9600188108037 0x1caa014c1410001)) (q (w 0x434000402d8006 0xc63028006805f 0x1a001c0030f69 0x269c00040338c76) (w 0xde3428000806b 0x201cc1710001 0x62c000403b8936 0x40058006807b)))) (q (q (q (w 0xfe09580008017 0x1a020c1c30001 0x2ea4000401f803e 0xae01580008087) (w 0x2022c0c90001 0x142a9404781e2 0x60688000800b 0x22003c095000d)) (q (w 0x10440204049813a 0xec4164872d002e 0x47401f81930b6a 0x2c011813701ea) (w 0xf405d80bf0336 0x22005c009014e 0x7c00d401782ba 0x2edc019401f802e))) (q (q (w 0x340388b39000e 0xac01482130076 0x94001802f006e 0xe402180350232) (w 0x6c00f80130022 0xb400a8045002e 0x11c0058049014e 0xad400240038012)) (q (w 0x360058020800f 0x5240778b490031 0xbd41af84db0002 0xc9c2b9827f1636) (w 0x743ef8a1910e6 0x30ec0e481d71672 0x3c15a82a1000a 0x11c0538031001a)))))))) (q (w 0x178c0ac80450012 0x60018049002e 0x34002c00f000d 0x5c0018001038e) (w 0x71c00240018092 0xc0008043004e 0x12400480a7008e 0x16)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h33 h42 h46 h56 h58 h60 h62 h64 h94 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480834 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4058 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,Z904,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u45 45),Z2999⟩,⟨Z293,Z1089,(R u42 Z2225 42),Z3352⟩,⟨Z503,(R u121 Z1276 121),(R (R Z2567 u58 58) u178 178),Z3820⟩,⟨Z758,Z1555,Z2786,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4088,(R u1 Z41 1),(R u1 Z41 1)⟩,Z944,(R u37 (R u7 Z1962 7) 37),(R u121 Z3041 121)⟩,⟨(R u71 Z332 71),(R u71 Z1158 71),(R (R Z2275 u106 106) u124 124),Z3446⟩,⟨Z546,Z1358,(R Z2619 u179 179),Z3904⟩,⟨Z802,Z1579,Z2843,Z3989⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4120,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z983,Z2055,Z3211⟩,⟨Z387,Z1209,Z2427,Z3545⟩,⟨Z595,Z1423,Z2657,Z3924⟩,⟨(R u65 Z849 65),(R u42 Z1732 42),(R u120 Z2908 120),Z4011⟩⟩,⟨⟨Z181,Z1028,Z2170,(R u120 Z3298 120)⟩,⟨(R u42 Z455 42),Z1229,(R u57 Z2497 57),Z3663⟩,⟨(R Z700 u110 110),(R Z1499 u95 95),(R u37 Z2703 37),Z3947⟩,⟨Z881,Z1814,(R u121 Z2932 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,(R u101 Z1895 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z306 7),(R (R Z1102 u30 30) u150 150),Z2232,Z3384⟩,⟨Z519,Z1288,Z2590,Z3854⟩,⟨(R (R Z782 u14 14) u48 48),Z1559,Z2798,(R (R Z3973 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,(R u65 Z64 65),(R u65 Z64 65)⟩,Z950,(R u101 (R u71 Z1988 71) 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u7 Z339 7),(R u71 Z1171 71),Z2382,Z3472⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1365 u28 28) u155 155),Z2641,Z3908⟩,⟨Z811,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2888 120),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4130,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z995 u28 28) u148 148),(R u57 (R u42 Z2067 42) 57),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R u120 Z1215 120),Z2470,Z3608⟩,⟨Z599,Z1431,(R u120 Z2674 120),Z3928⟩,⟨Z865,Z1754,(R u57 Z2919 57),Z4018⟩⟩,⟨⟨Z185,Z1050,(R Z2191 u171 171),(R (R Z3313 u124 124) u126 126)⟩,⟨Z467,(R u57 Z1244 57),(R u121 Z2516 121),Z3670⟩,⟨(R u7 Z714 7),(R u94 Z1531 94),(R u37 Z2716 37),Z3952⟩,⟨Z885,(R Z1839 u164 164),(R u121 Z2936 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4071,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,(R u101 Z1901 101),(R u57 Z3013 57)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1135 7),(R u60 (R u42 Z2239 42) 60),Z3390⟩,⟨Z525,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2594,Z3896⟩,⟨Z791,Z1564,Z2824,Z3980⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4107 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,Z2011,(R u121 Z3142 121)⟩,⟨(R u7 Z343 7),Z1184,Z2409,Z3495⟩,⟨Z573,(R Z1388 u95 95),Z2645,Z3914⟩,⟨(R u1 Z821 1),(R u101 (R u65 Z1692 65) 101),(R u120 Z2894 120),Z4001⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,Z1004,(R u121 Z2106 121),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R u120 Z1221 120),(R Z2483 u110 110),Z3632⟩,⟨Z631,(R Z1442 u124 124),(R u120 Z2680 120),Z3938⟩,⟨Z871,(R Z1763 u106 106),(R u57 Z2923 57),Z4023⟩⟩,⟨⟨Z190,Z1060,Z2214,Z3321⟩,⟨Z478,(R u57 Z1251 57),(R u121 Z2529 121),Z3752⟩,⟨(R u7 Z723 7),(R u94 Z1538 94),Z2748,Z3959⟩,⟨Z892,Z1851,(R u121 Z2940 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4078,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,(R u101 Z1937 101),(R u121 Z3037 121)⟩,⟨(R u71 Z322 71),(R u7 Z1145 7),Z2258,Z3427⟩,⟨Z535,(R u94 Z1325 94),Z2613,Z3900⟩,⟨Z797,Z1569,(R u120 Z2834 120),Z3984⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,Z970,Z2050,(R u121 Z3150 121)⟩,⟨(R u71 Z366 71),Z1196,Z2415,Z3506⟩,⟨Z581,(R Z1392 u95 95),Z2650,Z3918⟩,⟨(R Z833 u145 145),Z1712,(R u120 Z2903 120),Z4006⟩⟩,⟨⟨⟨Z162,(R Z4152 u48 48),Z162,Z162⟩,Z1019,(R u46 (R u42 Z2124 42) 46),(R Z3260 u95 95)⟩,⟨Z443,Z1225,(R Z2487 u110 110),Z3645⟩,⟨(R Z649 u69 69),(R (R Z1469 u30 30) u157 157),Z2689,Z3942⟩,⟨Z877,(R Z1788 u33 33),(R u57 Z2928 57),Z4028⟩⟩,⟨⟨Z288,Z1076,Z2220,Z3325⟩,⟨Z493,(R u121 Z1268 121),Z2560,Z3757⟩,⟨(R u71 Z742 71),(R (R u94 Z1549 94) u126 126),(R u62 Z2771 62),(R Z3963 u14 14)⟩,⟨Z899,Z1868,(R u121 Z2944 121),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4059,(R u1 Z6 1),(R u1 Z6 1)⟩,Z905,(R u101 Z1889 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z296 u69 69),(R (R Z1097 u30 30) u150 150),(R u60 (R u42 Z2226 42) 60),Z3372⟩,⟨Z509,(R u121 Z1277 121),Z2586,Z3821⟩,⟨Z764,Z1556,(R u120 Z2791 120),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4090 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u37 (R u7 Z1971 7) 37),Z3105⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1161 71),(R u101 Z2313 101),Z3449⟩,⟨Z547,(R (R Z1362 u28 28) u155 155),(R Z2620 u179 179),Z3905⟩,⟨Z803,Z1606,Z2850,Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4121,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z991 u28 28) u148 148),(R u120 Z2056 120),Z3226⟩,⟨(R u1 Z389 1),Z1210,Z2430,Z3548⟩,⟨Z596,Z1425,(R u60 Z2661 60),(R Z3925 u48 48)⟩,⟨(R u65 Z853 65),(R (R Z1735 u33 33) u38 38),(R u120 Z2909 120),Z4012⟩⟩,⟨⟨Z182,Z1032,Z2183,(R u120 Z3299 120)⟩,⟨(R u42 Z456 42),Z1235,(R u57 Z2499 57),Z3665⟩,⟨(R u7 Z707 7),(R u94 Z1527 94),(R u37 Z2706 37),Z3948⟩,⟨Z882,Z1817,(R u121 Z2933 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4067,(R u65 Z22 65),(R u65 Z22 65)⟩,Z909,(R u101 Z1896 101),(R u57 Z3010 57)⟩,⟨(R u7 Z311 7),Z1125,(R u60 Z2233 60),Z3385⟩,⟨Z520,Z1296,Z2591,Z3866⟩,⟨Z785,Z1560,(R Z2804 u126 126),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,Z952,(R u101 (R u71 Z1997 71) 101),(R u57 Z3116 57)⟩,⟨(R u7 Z340 7),(R u71 Z1174 71),Z2401,Z3475⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1366 u28 28) u155 155),Z2642,Z3909⟩,⟨(R u1 Z814 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2889 120),Z3998⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,(R (R Z996 u28 28) u148 148),(R u57 (R u42 Z2074 42) 57),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u1 Z398 1),(R u120 Z1217 120),Z2478,Z3610⟩,⟨(R (R (R Z621 u5 5) u14 14) u45 45),Z1432,Z2676,Z3929⟩,⟨Z866,Z1757,(R u57 Z2920 57),Z4019⟩⟩,⟨⟨Z186,Z1053,(R Z2193 u171 171),Z3317⟩,⟨Z469,(R u57 Z1245 57),(R u121 Z2519 121),Z3689⟩,⟨(R u7 Z716 7),(R u94 Z1532 94),(R u37 Z2719 37),(R Z3953 u48 48)⟩,⟨Z887,(R Z1842 u164 164),(R u121 Z2937 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4072 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z919,(R u101 (R Z1904 u69 69) 101),(R u57 Z3014 57)⟩,⟨(R u71 Z319 71),(R u7 Z1137 7),(R u60 Z2243 60),Z3417⟩,⟨Z526,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2606,(R Z3897 u14 14)⟩,⟨Z794,Z1565,(R Z2829 u56 56),Z3981⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4108,(R u65 Z70 65),(R u65 Z70 65)⟩,Z964,(R (R (R Z2035 u38 38) u48 48) u56 56),(R u121 Z3143 121)⟩,⟨(R u7 Z344 7),Z1187,Z2411,Z3500⟩,⟨Z574,(R Z1389 u95 95),Z2646,Z3915⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),(R u120 Z2895 120),Z4002⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,Z1005,(R u121 Z2109 121),Z3251⟩,⟨(R u65 Z428 65),Z1222,(R Z2484 u110 110),Z3635⟩,⟨Z635,(R Z1446 u124 124),Z2683,(R Z3939 u14 14)⟩,⟨Z873,Z1765,(R u57 Z2925 57),Z4024⟩⟩,⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),(R Z1072 u69 69),Z2217,Z3322⟩,⟨Z480,(R u57 Z1253 57),Z2537,Z3753⟩,⟨(R u7 Z725 7),(R u94 Z1540 94),Z2753,(R Z3960 u14 14)⟩,⟨Z894,Z1865,(R u121 Z2941 121),Z4049⟩⟩⟩,⟨⟨⟨⟨Z35,Z4080,Z35,Z35⟩,Z926,(R u101 Z1938 101),(R u121 Z3038 121)⟩,⟨(R u71 Z327 71),(R u7 Z1146 7),Z2267,Z3430⟩,⟨Z538,(R u94 Z1331 94),(R Z2615 u179 179),Z3901⟩,⟨Z799,Z1571,(R u120 Z2837 120),Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4117,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z973,(R u120 Z2051 120),(R Z3155 u126 126)⟩,⟨(R u71 Z368 71),Z1199,Z2418,Z3522⟩,⟨Z586,(R Z1393 u95 95),Z2651,Z3919⟩,⟨(R u65 Z840 65),(R u42 Z1726 42),(R u120 Z2904 120),Z4007⟩⟩,⟨⟨⟨Z164,Z4153,Z164,Z164⟩,Z1020,(R u46 (R u42 Z2130 42) 46),(R Z3261 u95 95)⟩,⟨(R u42 Z444 42),(R u120 Z1226 120),Z2488,Z3649⟩,⟨(R Z651 u69 69),(R (R Z1470 u30 30) u157 157),(R u120 Z2692 120),Z3943⟩,⟨Z878,(R Z1791 u33 33),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4029⟩⟩,⟨⟨Z289,Z1077,Z2221,Z3327⟩,⟨Z496,(R u121 Z1270 121),(R (R Z2562 u58 58) u178 178),Z3773⟩,⟨(R u71 Z746 71),(R (R u94 Z1550 94) u126 126),(R (R Z2776 u38 38) u56 56),(R Z3964 u14 14)⟩,⟨Z901,Z1869,(R u121 Z2945 121),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4060,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z906,(R u101 Z1890 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z303 7),(R (R Z1098 u30 30) u150 150),(R u42 Z2227 42),Z3380⟩,⟨Z514,(R u121 Z1279 121),Z2588,Z3823⟩,⟨Z775,Z1557,(R u120 Z2792 120),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,Z947,(R u37 (R u7 Z1973 7) 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z334,(R u71 Z1165 71),(R u101 Z2317 101),Z3469⟩,⟨Z548,(R (R Z1363 u28 28) u155 155),Z2630,Z3906⟩,⟨Z804,Z1614,Z2858,(R Z3992 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4122,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z992 u28 28) u148 148),(R u120 Z2057 120),Z3227⟩,⟨(R u1 Z392 1),(R u120 Z1212 120),Z2432,Z3550⟩,⟨Z597,Z1426,(R u60 Z2662 60),(R Z3926 u48 48)⟩,⟨Z859,Z1750,(R u120 Z2910 120),Z4016⟩⟩,⟨⟨Z183,(R Z1046 u5 5),Z2185,Z3300⟩,⟨(R u42 Z460 42),(R u57 Z1239 57),(R u57 Z2503 57),Z3666⟩,⟨(R u7 Z710 7),(R u94 Z1528 94),(R u37 Z2710 37),Z3949⟩,⟨Z883,Z1818,(R u121 Z2934 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,Z910,(R u101 Z1898 101),(R u57 Z3011 57)⟩,⟨(R u7 Z315 7),Z1129,(R u60 (R u42 Z2237 42) 60),Z3386⟩,⟨Z522,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2592,Z3868⟩,⟨Z788,Z1562,Z2806,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,(R u101 (R u71 Z1999 71) 101),(R u57 Z3118 57)⟩,⟨(R u7 Z341 7),Z1182,(R (R Z2404 u45 45) u48 48),Z3488⟩,⟨(R (R Z571 u28 28) u140 140),Z1369,Z2643,Z3910⟩,⟨(R u1 Z817 1),(R u94 Z1646 94),(R u120 Z2890 120),Z3999⟩⟩,⟨⟨⟨Z155,(R Z4140 u48 48),Z155,Z155⟩,Z1000,(R u57 Z2080 57),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z401 1),Z1219,Z2479,Z3611⟩,⟨Z626,Z1434,Z2677,Z3930⟩,⟨Z868,(R Z1759 u106 106),(R u57 Z2921 57),Z4021⟩⟩,⟨⟨Z187,Z1054,(R Z2194 u171 171),Z3318⟩,⟨Z472,(R u57 Z1248 57),(R u121 Z2523 121),Z3690⟩,⟨(R u7 Z719 7),(R u94 Z1534 94),(R Z2722 u181 181),Z3954⟩,⟨Z889,(R Z1843 u164 164),(R u121 Z2938 121),(R Z4043 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4073,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,(R u101 Z1932 101),(R u57 Z3015 57)⟩,⟨(R u71 Z320 71),(R u7 Z1139 7),Z2254,Z3424⟩,⟨Z529,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2607,(R Z3898 u14 14)⟩,⟨Z795,Z1566,(R Z2830 u56 56),Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4109,(R u65 Z71 65),(R u65 Z71 65)⟩,Z966,Z2048,(R u121 Z3144 121)⟩,⟨(R u71 Z362 71),Z1193,Z2412,Z3501⟩,⟨Z576,(R Z1390 u95 95),Z2647,Z3916⟩,⟨(R u1 Z827 1),(R u101 (R u65 Z1703 65) 101),(R u120 Z2900 120),Z4004⟩⟩,⟨⟨⟨Z160,(R Z4147 u48 48),Z160,Z160⟩,Z1017,(R Z2112 u106 106),Z3258⟩,⟨Z436,(R u120 Z1223 120),(R Z2485 u110 110),Z3641⟩,⟨Z637,Z1447,(R u120 Z2685 120),Z3940⟩,⟨Z875,Z1773,(R u57 Z2926 57),Z4026⟩⟩,⟨⟨Z286,(R Z1073 u69 69),Z2218,Z3323⟩,⟨Z483,(R u57 Z1254 57),Z2541,Z3754⟩,⟨(R u71 Z736 71),(R u94 Z1543 94),(R u62 Z2758 62),(R Z3961 u14 14)⟩,⟨Z895,Z1866,(R u121 Z2942 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z938,(R Z1957 u110 110),(R u121 Z3039 121)⟩,⟨(R u71 Z328 71),(R u7 Z1148 7),(R (R Z2270 u106 106) u124 124),Z3443⟩,⟨Z540,Z1338,(R Z2616 u179 179),Z3902⟩,⟨Z800,Z1572,(R u120 Z2839 120),Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4118 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z976,(R u120 Z2053 120),(R u62 (R u46 Z3166 46) 62)⟩,⟨(R u71 Z370 71),(R Z1205 u56 56),Z2420,Z3524⟩,⟨Z593,Z1421,(R u60 Z2655 60),Z3920⟩,⟨(R u65 Z843 65),(R u42 Z1727 42),(R u120 Z2906 120),Z4009⟩⟩,⟨⟨⟨Z179,Z4157,Z179,Z179⟩,Z1021,(R u46 (R u42 Z2135 42) 46),(R Z3262 u95 95)⟩,⟨(R u42 Z450 42),(R u120 Z1227 120),(R u57 Z2490 57),Z3651⟩,⟨(R u94 Z684 94),(R (R Z1471 u30 30) u157 157),(R Z2697 u124 124),Z3944⟩,⟨Z879,Z1799,(R u121 Z2930 121),Z4033⟩⟩,⟨⟨Z290,Z1080,Z2222,Z3328⟩,⟨Z497,(R u121 Z1271 121),(R (R Z2563 u58 58) u178 178),Z3810⟩,⟨(R u71 Z749 71),(R (R u94 Z1552 94) u126 126),(R u120 Z2780 120),(R Z3965 u14 14)⟩,⟨Z902,Z1870,(R u121 Z2981 121),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,(R u101 Z1892 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z305 7),(R (R Z1100 u30 30) u150 150),(R u60 Z2231 60),Z3382⟩,⟨Z515,(R u121 Z1280 121),Z2589,Z3824⟩,⟨(R (R Z780 u14 14) u48 48),Z1558,(R u120 Z2795 120),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,Z948,(R u37 (R u7 Z1974 7) 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u7 Z336 7),(R u71 Z1167 71),(R Z2325 u110 110),Z3470⟩,⟨Z557,(R (R Z1364 u28 28) u155 155),Z2639,Z3907⟩,⟨Z805,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2887 120),Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4123,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z994 u28 28) u148 148),Z2064,Z3231⟩,⟨(R u1 Z395 1),Z1213,Z2469,Z3551⟩,⟨Z598,Z1428,(R u60 Z2667 60),Z3927⟩,⟨Z864,Z1751,(R u120 Z2911 120),Z4017⟩⟩,⟨⟨Z184,(R Z1049 u5 5),Z2188,(R u120 Z3310 120)⟩,⟨(R Z461 u14 14),(R u57 Z1242 57),(R Z2511 u33 33),Z3668⟩,⟨(R u7 Z713 7),(R u94 Z1529 94),(R u37 Z2712 37),Z3950⟩,⟨Z884,Z1822,(R u121 Z2935 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,Z915,(R u101 Z1899 101),(R u57 Z3012 57)⟩,⟨(R u7 Z316 7),(R u7 Z1132 7),(R u42 Z2238 42),Z3388⟩,⟨Z523,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2593,Z3895⟩,⟨Z790,Z1563,Z2817,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,(R u101 (R u71 Z2000 71) 101),(R u57 Z3123 57)⟩,⟨(R u7 Z342 7),Z1183,(R (R Z2406 u45 45) u48 48),Z3491⟩,⟨(R (R Z572 u28 28) u140 140),Z1381,Z2644,Z3912⟩,⟨(R u1 Z819 1),(R Z1657 u95 95),(R u120 Z2892 120),Z4000⟩⟩,⟨⟨⟨Z157,Z4141,Z157,Z157⟩,Z1003,(R u121 Z2102 121),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z415 65),Z1220,(R Z2482 u110 110),Z3613⟩,⟨Z628,Z1437,(R u120 Z2679 120),Z3937⟩,⟨Z869,(R Z1760 u106 106),(R u57 Z2922 57),Z4022⟩⟩,⟨⟨Z189,Z1058,(R Z2195 u171 171),Z3319⟩,⟨Z477,(R u57 Z1250 57),(R u121 Z2525 121),Z3691⟩,⟨(R u7 Z722 7),(R u94 Z1537 94),(R u101 Z2742 101),Z3955⟩,⟨Z891,Z1848,(R u121 Z2939 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4074,(R u65 Z33 65),(R u65 Z33 65)⟩,Z922,(R u101 Z1934 101),(R u121 Z3036 121)⟩,⟨(R u71 Z321 71),(R u7 Z1143 7),Z2256,Z3425⟩,⟨Z531,(R u94 Z1319 94),Z2610,Z3899⟩,⟨Z796,Z1568,(R u120 Z2833 120),Z3983⟩⟩,⟨⟨⟨Z87,Z4113,Z87,Z87⟩,Z969,(R u120 Z2049 120),(R u121 Z3149 121)⟩,⟨(R u71 Z363 71),Z1194,Z2414,Z3505⟩,⟨Z578,Z1391,(R u60 Z2649 60),Z3917⟩,⟨(R u1 Z830 1),(R u101 (R u65 Z1704 65) 101),(R u120 Z2902 120),Z4005⟩⟩,⟨⟨⟨Z161,(R Z4148 u48 48),Z161,Z161⟩,Z1018,(R u46 (R u42 Z2122 42) 46),(R Z3259 u95 95)⟩,⟨Z440,(R u120 Z1224 120),Z2486,Z3644⟩,⟨Z638,(R (R Z1468 u30 30) u157 157),(R u120 Z2686 120),Z3941⟩,⟨Z876,(R Z1787 u33 33),(R u57 Z2927 57),(R Z4027 u48 48)⟩⟩,⟨⟨Z287,(R Z1075 u69 69),Z2219,Z3324⟩,⟨(R Z488 u106 106),(R u121 Z1265 121),Z2548,Z3756⟩,⟨(R u71 Z740 71),(R (R u94 Z1548 94) u126 126),(R u62 Z2762 62),(R Z3962 u14 14)⟩,⟨Z897,Z1867,(R u121 Z2943 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,Z943,Z1958,(R u121 Z3040 121)⟩,⟨(R u71 Z330 71),(R u7 Z1149 7),(R (R Z2273 u106 106) u124 124),Z3445⟩,⟨Z541,Z1341,(R Z2618 u179 179),Z3903⟩,⟨Z801,Z1577,(R u120 Z2841 120),Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4119 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z982,(R u120 Z2054 120),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z386,(R Z1206 u56 56),Z2424,Z3525⟩,⟨Z594,Z1422,(R u60 Z2656 60),Z3923⟩,⟨(R u65 Z847 65),Z1728,(R u120 Z2907 120),(R Z4010 u48 48)⟩⟩,⟨⟨⟨Z180,Z4161,Z180,Z180⟩,Z1022,(R (R (R u42 Z2141 42) u58 58) u170 170),(R Z3263 u95 95)⟩,⟨Z454,(R u120 Z1228 120),(R u57 Z2493 57),Z3661⟩,⟨(R u94 Z695 94),(R (R Z1472 u30 30) u157 157),Z2700,Z3945⟩,⟨Z880,Z1813,(R u121 Z2931 121),Z4034⟩⟩,⟨⟨Z291,Z1083,Z2223,Z3351⟩,⟨Z499,(R u121 Z1274 121),(R (R Z2565 u58 58) u178 178),Z3816⟩,⟨(R Z754 u95 95),Z1554,(R u120 Z2783 120),(R Z3967 u14 14)⟩,⟨Z903,(R u37 Z1880 37),(R (R (R Z2998 u106 106) u124 124) u126 126),Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
