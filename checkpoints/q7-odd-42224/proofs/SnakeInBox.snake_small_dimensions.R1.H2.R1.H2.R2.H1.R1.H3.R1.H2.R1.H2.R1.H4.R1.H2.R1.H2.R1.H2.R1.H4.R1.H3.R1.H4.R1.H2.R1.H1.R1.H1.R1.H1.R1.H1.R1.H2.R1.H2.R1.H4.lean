import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (lf 286725) (lf 12953460909) (lf 1044961022799544484) (lf 3318163)) (node (lf 5436219409) (lf 16979959965) (lf 17114718443) (lf 15301927012)) (node (lf 14966579355) (lf 44535120437257) (lf 115457138711704186634747966) (lf 126455380754476)) (node (lf 57727112241189) (lf 6376087579) (lf 3359011) (lf 1695840))) (node (node (lf 2483101701) (lf 12550824099) (lf 57731273269289) (lf 3539303)) (node (lf 46730922074131) (lf 69823216705567) (lf 1007715) (lf 1695768)) (node (lf 53330676293649) (lf 1679437) (lf 3187075) (lf 105565599039546)) (node (lf 32438747504683) (lf 68725987057741) (lf 3391797) (lf 16912449632))) (node (node (lf 1122313) (lf 1396180759026647062) (lf 16846266603) (lf 3441021)) (node (lf 10256524826167014998022) (lf 1441222253865320480) (lf 1900728) (lf 13892812828)) (node (lf 29140078338083) (lf 647239) (lf 3178761) (lf 13893107776)) (node (lf 11068532859376786243596) (lf 17114587355) (lf 3408193) (lf 11068532859376786243596))) (node (node (lf 1187975) (lf 16980123835) (lf 16980484325) (lf 12080021511)) (node (lf 120407060603027) (lf 46734412161093) (lf 17114816699) (lf 11274977320)) (node (lf 125906229469349) (lf 5704933395) (lf 3375385) (lf 15435874371)) (node (lf 16040452267) (lf 6913024035) (lf 3260747) (lf 16040452267)))) (node (node (node (lf 1106053) (lf 12953460881) (lf 108203214782563847118798918) (lf 3490145)) (node (lf 14027071633) (lf 35738356244527) (lf 9372022478413690945710) (lf 17046683655)) (node (lf 53328528793629) (lf 12101532530700077023240) (lf 115457101795695841518534718) (lf 105565196386356)) (node (lf 89464347790445215167578120) (lf 14832853203) (lf 3375401) (lf 15436734566))) (node (node (lf 4630683653) (lf 169328347856932) (lf 128108608659625) (lf 3285391)) (node (lf 46731190542357) (lf 140200686117051) (lf 811059) (lf 15435874328)) (node (lf 2617548835) (lf 6241755205) (lf 3285391) (lf 12482895930)) (node (lf 10994736881380318601250) (lf 68725718556701) (lf 3522869) (lf 139653278580836))) (node (node (lf 22541666230281) (lf 12953526441) (lf 68726792478821) (lf 3359103)) (node (lf 1261025489527685140) (lf 106115691389105) (lf 8389615707) (lf 126454307012636)) (node (lf 55528357437477) (lf 1695943) (lf 3162383) (lf 126456722931776)) (node (lf 3288719403) (lf 53332690051105) (lf 3547567) (lf 3288719403))) (node (node (lf 1302663) (lf 12550774941) (lf 16980484269) (lf 12885426183)) (node (lf 10478164982626875818004) (lf 55531042086981) (lf 14020102025499227553884) (lf 138549740404776)) (node (lf 125906229436549) (lf 51132995510293) (lf 3490073) (lf 17047249022)) (node (lf 26941189365801) (lf 15772475619) (lf 3211601) (lf 26941189365801)))) (node (node (node (lf 1204359) (lf 3557187619) (lf 127008828350631) (lf 3391845)) (node (lf 1812111379) (lf 4362592287) (lf 130857723297968) (lf 11543085080)) (node (lf 18143888220177) (lf 1695949) (lf 140204511707326) (lf 12080242740)) (node (lf 101716168335525) (lf 9224371956933029675162) (lf 3506473) (lf 17047347326))) (node (node (lf 73735) (lf 169328347742228) (lf 1908965) (lf 3391859)) (node (lf 46732801187861) (lf 140200551866527) (lf 2056403) (lf 94568469331996)) (node (lf 87650737709102135901454371) (lf 7315496973) (lf 3416479) (lf 125356808634426)) (node (lf 26941055131685) (lf 121510666272924) (lf 3473719) (lf 26941055131685))) (node (node (lf 79791760605864921497911300) (lf 11584834533905444192282) (lf 68726792429613) (lf 3539327)) (node (lf 1269787) (lf 581699) (lf 8255266875) (lf 98967321215016)) (node (lf 29140078338053) (lf 53331750395977) (lf 3293455) (lf 1597512)) (node (lf 3154468903) (lf 12987084341976450695200) (lf 3408201) (lf 3154468903))) (node (node (lf 927837191354318982) (lf 12953493661) (lf 9298226494919463764140) (lf 1105992)) (node (lf 2080595991) (lf 112163408068740) (lf 1711438235534458972) (lf 105564659515436)) (node (lf 3154452519) (lf 1531274456545656852) (lf 3277083) (lf 786504)) (node (lf 26941055115281) (lf 13134568226422340206660) (lf 3391829) (lf 26941055115281)))) (node (node (node (lf 1597603) (lf 417811) (lf 1071984270166769830) (lf 3539301)) (node (lf 10403111059) (lf 4228341807) (lf 1007735) (lf 548888)) (node (lf 53330676293661) (lf 1794255) (lf 70927023841345) (lf 125356405981236)) (node (lf 8560081976655523119240) (lf 68725718605909) (lf 3457325) (lf 16912449620))) (node (node (lf 1122439) (lf 7986274327) (lf 7449976939) (lf 3219847)) (node (lf 98966516703364) (lf 70922862583841) (lf 8523800679) (lf 10469531676)) (node (lf 1351717) (lf 14832738501) (lf 3514795) (lf 12885450816)) (node (lf 59926672416805) (lf 69825498701915) (lf 3391803) (lf 59926672416805))) (node (node (lf 9887797112474236461060) (lf 9224227823600260169882) (lf 16980484331) (lf 10470088732)) (node (lf 10404368998033204142098) (lf 1630403) (lf 16980599003) (lf 13087604776)) (node (lf 88255274378863047984037892) (lf 14027432081) (lf 3358995) (lf 786499)) (node (lf 11879702695) (lf 6913040483) (lf 3539273) (lf 11879702695))) (node (node (lf 5435957261) (lf 16980123805) (lf 69826438324271) (lf 1106004)) (node (lf 6375596055) (lf 1035941177349128326) (lf 2089087) (lf 13892943916)) (node (lf 88859811084653856798556166) (lf 122059885166742) (lf 3490077) (lf 17046683720)) (node (lf 11879702701) (lf 13134568226422339960868) (lf 3539285) (lf 11879702701))))) (node (node (node (node (lf 548869) (lf 11879686289) (lf 1062977070777794724) (lf 3375457)) (node (lf 82209907429036952849055752) (lf 864793395117523100) (lf 17114718439) (lf 15436144742)) (node (lf 14966841503) (lf 12101532530700077023300) (lf 115457138711704186634616894) (lf 138550008840236)) (node (lf 26940786663433) (lf 6107586587) (lf 3391779) (lf 15301640271))) (node (node (lf 4630585349) (lf 837768498751226002) (lf 57731139051561) (lf 3309933)) (node (lf 46732801122323) (lf 8523341871) (lf 1007699) (lf 688152)) (node (lf 87046201075363972919820304) (lf 5436448837) (lf 3195139) (lf 12482797626)) (node (lf 32438613270563) (lf 68725987057693) (lf 3424565) (lf 17046683744))) (node (node (lf 22541666164741) (lf 1396180759831953430) (lf 16846282987) (lf 3473789)) (node (lf 86871553228934) (lf 11806492703664705503264) (lf 2056315) (lf 10469670940)) (node (lf 55528894275619) (lf 778319) (lf 3326217) (lf 12885590080)) (node (lf 15906250925) (lf 17114587295) (lf 3440961) (lf 15906250925))) (node (node (lf 1302673) (lf 12550840493) (lf 15906676941) (lf 12080701492)) (node (lf 981871590655615122) (lf 55531042054213) (lf 16846250171) (lf 11275075624)) (node (lf 125905424130181) (lf 1794259) (lf 3408153) (lf 16912449603)) (node (lf 12819226791) (lf 15504023779) (lf 3293515) (lf 12819226791)))) (node (node (node (lf 1204357) (lf 7084346957107568115856) (lf 108203214782563847118798886) (lf 3514795)) (node (lf 14027202705) (lf 35738356244511) (lf 16040960233) (lf 17046757502)) (node (lf 35736342749209) (lf 12101532530700077006856) (lf 140204578824415) (lf 12080144436)) (node (lf 10920940888539839889416) (lf 16846135515) (lf 3408169) (lf 16912449615))) (node (node (lf 4630814725) (lf 169328347856916) (lf 1908967) (lf 3309935)) (node (lf 29138736029701) (lf 140200686117039) (lf 679987) (lf 16912449560)) (node (lf 2885984291) (lf 7315497029) (lf 3293443) (lf 13893058618)) (node (lf 1053937981860438178) (lf 105181121531399715726917660) (lf 3359031) (lf 138553901154406))) (node (node (lf 40133852274697) (lf 105565532881064) (lf 59930565189677) (lf 3383707)) (node (lf 1261021641035644936) (lf 12953526449) (lf 8389615675) (lf 138548935098396)) (node (lf 29139809902597) (lf 1827023) (lf 3211535) (lf 138551351017536)) (node (lf 3288719399) (lf 70925010313249) (lf 3178821) (lf 3288719399))) (node (node (lf 1433735) (lf 16980074669) (lf 15906480301) (lf 12886007872)) (node (lf 10478164982626875768844) (lf 46734412128261) (lf 1711438235534573676) (lf 139649252048936)) (node (lf 6641602578041397330052) (lf 1531274456545771588) (lf 3522841) (lf 647240)) (node (lf 35737416622125) (lf 15504007331) (lf 3260753) (lf 35737416622125)))) (node (node (node (lf 1335431) (lf 3557187603) (lf 1071984270166999238) (lf 3424613)) (node (lf 3422724115) (lf 8523358271) (lf 130857723101360) (lf 12080021528)) (node (lf 35736342732825) (lf 1679555) (lf 140204511576254) (lf 13893009460)) (node (lf 101716705222823) (lf 1810525) (lf 3522857) (lf 786516))) (node (node (lf 188423) (lf 12416622757) (lf 15638241449) (lf 3252619)) (node (lf 46732801122309) (lf 864796144299262110) (lf 1859795) (lf 98966515908636)) (node (lf 11208532131) (lf 14027432133) (lf 3449251) (lf 126456320278586)) (node (lf 26941055131661) (lf 138553297944732) (lf 3506487) (lf 26941055131661))) (node (node (lf 24740957921293) (lf 11585104751532957909034) (lf 68726792233005) (lf 196615)) (node (lf 32437673631771) (lf 680003) (lf 8255135803) (lf 102265856147496)) (node (lf 55528894341157) (lf 53331750363153) (lf 3326223) (lf 1695811)) (node (lf 7449468971) (lf 12987084341976450596896) (lf 3424585) (lf 7449468971))) (node (node (lf 1187857) (lf 16980123829) (lf 1957999) (lf 1695751)) (node (lf 4228112411) (lf 1630279) (lf 16980599021) (lf 11543273516)) (node (lf 6912548903) (lf 1827027) (lf 3326235) (lf 15301640264)) (node (lf 35737416605713) (lf 13134568226422340206628) (lf 3424597) (lf 35737416605713)))) (node (node (node (lf 873787397950718084) (lf 3959840803) (lf 1908841) (lf 3359079)) (node (lf 12013756563) (lf 4228341791) (lf 974947) (lf 1597464)) (node (lf 35736342700049) (lf 1925327) (lf 70927023611969) (lf 126455917625396)) (node (lf 8560118009301034123400) (lf 53332555767885) (lf 3178801) (lf 17046683732))) (node (node (lf 1237127) (lf 1396149972701069334) (lf 7315742819) (lf 3375485)) (node (lf 1237015) (lf 70922862469153) (lf 1040503) (lf 13087506460)) (node (lf 24741763391523) (lf 15906480325) (lf 3522821) (lf 13087801408)) (node (lf 59926672416781) (lf 69825498701855) (lf 3326271) (lf 59926672416781))) (node (node (lf 9887797121270329483268) (lf 12953542837) (lf 15906726061) (lf 11274616839)) (node (lf 10404369013426366930962) (lf 1728707) (lf 16980598971) (lf 11274879016)) (node (lf 125905424130211) (lf 114912791199888) (lf 3195157) (lf 1597536)) (node (lf 12819243183) (lf 7181475939) (lf 3162443) (lf 12819243183))) (node (node (lf 3288473609) (lf 12148121757) (lf 69826438291503) (lf 786439)) (node (lf 6375858207) (lf 40136939708425) (lf 70927023726655) (lf 11543412780)) (node (lf 783718705347707014) (lf 1794139) (lf 3522845) (lf 688207)) (node (lf 11879702697) (lf 130307497681093) (lf 3277149) (lf 11879702697))))) (node (node (node (node (lf 548899) (lf 12953460905) (lf 1892455) (lf 3408225)) (node (lf 14026940557) (lf 1564735) (lf 17114718383) (lf 16912449543)) (node (lf 1318945) (lf 12101424440460528091144) (lf 115457138711704186097745982) (lf 139649520484396)) (node (lf 10920688686960707141640) (lf 8255135771) (lf 3178789) (lf 15302516836))) (node (node (lf 4630618117) (lf 1482805) (lf 15638257893) (lf 3211631)) (node (lf 15944596496389) (lf 8523341855) (lf 1007667) (lf 786456)) (node (lf 106113677910173) (lf 6241787981) (lf 3227907) (lf 13087752250)) (node (lf 58827831877675) (lf 68725718556749) (lf 3473717) (lf 126459138850916))) (node (node (lf 40133852209157) (lf 12953526453) (lf 16040943787) (lf 3506557)) (node (lf 18143619768341) (lf 1441222253865205792) (lf 8523849851) (lf 10469769244)) (node (lf 29140078370853) (lf 909391) (lf 3178765) (lf 12885688384)) (node (lf 8707655931444491223180) (lf 53332690051153) (lf 3506497) (lf 8707655931444491223180))) (node (node (lf 1433745) (lf 12550840477) (lf 15906676909) (lf 12482723847)) (node (lf 1286173) (lf 46734143692805) (lf 2072701) (lf 125355600674856)) (node (lf 125906229502117) (lf 1728659) (lf 3424537) (lf 16913031292)) (node (lf 16040452263) (lf 15772459235) (lf 3342667) (lf 16040452263)))) (node (node (node (lf 1335429) (lf 434227) (lf 108203214755541699262988326) (lf 3539297)) (node (lf 1204243) (lf 69823350956091) (lf 16040927409) (lf 10469212184)) (node (lf 53328528793625) (lf 630851) (lf 140203773386943) (lf 13087703092)) (node (lf 10920940892388331929608) (lf 14832853147) (lf 3424553) (lf 16913129596))) (node (node (lf 78582687194285503361908741) (lf 1387137825643986964) (lf 15638257833) (lf 3482023)) (node (lf 46730922074117) (lf 140200686117023) (lf 13651140118577370775602) (lf 17046683672)) (node (lf 2886000675) (lf 5167947789) (lf 3326211) (lf 12482936890)) (node (lf 1053944579064422562) (lf 139103053766813) (lf 3408183) (lf 139653412798566))) (node (node (lf 40134926016521) (lf 1531963) (lf 68726792478765) (lf 3408255)) (node (lf 1261025489527685128) (lf 869299194036617376) (lf 8523833451) (lf 139648446742556)) (node (lf 55528894308389) (lf 1958095) (lf 3244303) (lf 139650862661696)) (node (lf 4228259887) (lf 12987084341976450695248) (lf 3342663) (lf 4228259887))) (node (node (lf 1695903) (lf 16980074653) (lf 139104127590605) (lf 1597575)) (node (lf 2214846491) (lf 55531042021381) (lf 1711438235534573660) (lf 98967589650476)) (node (lf 1368103) (lf 1531274456545771540) (lf 3195163) (lf 1695816)) (node (lf 35737416622121) (lf 1876069) (lf 3342673) (lf 35737416622121)))) (node (node (node (lf 1335443) (lf 483379) (lf 1071984270166999206) (lf 3457381)) (node (lf 1812127763) (lf 69823350956079) (lf 130857454665904) (lf 12482723864)) (node (lf 53328528777241) (lf 1794253) (lf 140203706269886) (lf 12080283700)) (node (lf 101716705222821) (lf 53332555817045) (lf 3195179) (lf 15301640276))) (node (node (lf 319495) (lf 4228177943) (lf 15638241449) (lf 3449251)) (node (lf 83417800140907063963435012) (lf 1581121) (lf 1859763) (lf 102265050841116)) (node (lf 11476983971) (lf 14832771277) (lf 3457285) (lf 138550948364346)) (node (lf 59926672416811) (lf 138553297830044) (lf 3522871) (lf 59926672416811))) (node (node (lf 24740957888517) (lf 11585104751532957909018) (lf 13429720636300764741676) (lf 1105944)) (node (lf 32437539397651) (lf 811075) (lf 17114833147) (lf 105564391079976)) (node (lf 55528357404677) (lf 12396576851988690042896) (lf 3457297) (lf 688195)) (node (lf 7449468967) (lf 12987084341976316379168) (lf 3457353) (lf 7449468967))) (node (node (lf 1140957193) (lf 12953428125) (lf 69826438324327) (lf 1695879)) (node (lf 6375596059) (lf 12027628456416746422278) (lf 16980484317) (lf 13087637548)) (node (lf 6912532515) (lf 1728711) (lf 3391773) (lf 15435874376)) (node (lf 35737416572945) (lf 13134550210374361710628) (lf 3473749) (lf 35737416572945)))) (node (node (node (lf 872488965) (lf 3959840787) (lf 57731273498697) (lf 3408231)) (node (lf 7748434236364146507923) (lf 8523341883) (lf 974931) (lf 589848)) (node (lf 53328528744465) (lf 1925339) (lf 70926889394241) (lf 138550545711156)) (node (lf 8560118009301034107016) (lf 68725987057749) (lf 3309873) (lf 15301640288))) (node (node (lf 1368199) (lf 1396180759832051750) (lf 7315742763) (lf 3391869)) (node (lf 1677910035) (lf 1441187619047604256) (lf 974951) (lf 10469572636)) (node (lf 29139809902627) (lf 1695823) (lf 3547567) (lf 12885491776)) (node (lf 11068262641749675245580) (lf 12913153249393756454942) (lf 3350935) (lf 11068262641749675245580))) (node (node (lf 253969) (lf 12953542829) (lf 139104127639781) (lf 11275395112)) (node (lf 10404369013426501148690) (lf 1859779) (lf 17114816747) (lf 11274936360)) (node (lf 125906229436579) (lf 1728595) (lf 3211543) (lf 15301640259)) (node (lf 16040468655) (lf 6778806307) (lf 3195211) (lf 16040468655))) (node (node (lf 5435957257) (lf 16980025517) (lf 13503516619794991923246) (lf 1106016)) (node (lf 86441664369572614550798358) (lf 57729259986953) (lf 69826438225983) (lf 11543511084)) (node (lf 1035923583015338118) (lf 6376104027) (lf 3440927) (lf 1695828)) (node (lf 12953460911) (lf 1062977070778040516) (lf 3244383) (lf 12953460911))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879653521) (lf 57731273252903) (lf 3440993)) (node (lf 14026940553) (lf 4362592315) (lf 140203773452463) (lf 16912539772)) (node (lf 18144022470681) (lf 12101532526851584983048) (lf 115457138711701987074490430) (lf 102266661453876)) (node (lf 10920940892388331929636) (lf 14967087323) (lf 3227943) (lf 15435874383))) (node (node (lf 2483200005) (lf 1387137825643986964) (lf 15638257893) (lf 3260783)) (node (lf 29139004497941) (lf 96114251527134608856825886) (lf 811091) (lf 15301640216)) (node (lf 106113677893777) (lf 5436448781) (lf 3252619) (lf 12482838586)) (node (lf 10994736874783114616866) (lf 51132995575837) (lf 3506485) (lf 138553766936676))) (node (node (lf 40134925950981) (lf 12416622761) (lf 1941613) (lf 3539325)) (node (lf 13745439023113) (lf 12953575609) (lf 8389615723) (lf 125354795368476)) (node (lf 24741763391493) (lf 1712335) (lf 3195149) (lf 125357211287616)) (node (lf 1433647) (lf 70925010329693) (lf 3522881) (lf 1433647))) (node (node (lf 1695889) (lf 16980074677) (lf 16980484301) (lf 12483354682)) (node (lf 10477894764999764770828) (lf 55530236715013) (lf 70926889607261) (lf 126455112319016)) (node (lf 125905692565637) (lf 46734814781461) (lf 3473689) (lf 17046683715)) (node (lf 1450033) (lf 15369789603) (lf 3178833) (lf 1450033)))) (node (node (node (lf 1597573) (lf 3959857203) (lf 108203214782563297027211302) (lf 3375461)) (node (lf 1543675923) (lf 4362592303) (lf 130857723298000) (lf 11274616856)) (node (lf 53330676293663) (lf 12175328519692063703106) (lf 140204511707358) (lf 12080185396)) (node (lf 10920940892388331913224) (lf 14967070875) (lf 3457321) (lf 17046683727))) (node (node (lf 13221798021) (lf 1387137825643986964) (lf 15638257833) (lf 3359091)) (node (lf 46732801155093) (lf 140200551866543) (lf 2056419) (lf 92369446043676)) (node (lf 6644097059) (lf 7315628109) (lf 3350935) (lf 12483035194)) (node (lf 1417261) (lf 139103053652125) (lf 3424567) (lf 139654889193596))) (node (node (lf 40134926082057) (lf 34638576050203) (lf 68726792429645) (lf 3441023)) (node (lf 1261025489527668744) (lf 565315) (lf 8523833403) (lf 94569274638376)) (node (lf 55528088969221) (lf 1712209) (lf 3260687) (lf 589891)) (node (lf 7449485359) (lf 12986944728738600452128) (lf 3375433) (lf 7449485359))) (node (node (lf 1695919) (lf 12953493677) (lf 139104127590573) (lf 589831)) (node (lf 4228128799) (lf 97926681079912863791333380) (lf 1711436586065690716) (lf 102266124582956)) (node (lf 2751782947) (lf 1531270608053633044) (lf 3244315) (lf 688200)) (node (lf 35737416605737) (lf 59930430971973) (lf 3375445) (lf 35737416605737)))) (node (node (node (lf 1597587) (lf 417827) (lf 1044962122311188646) (lf 3506533)) (node (lf 82814444134824463330082835) (lf 69823350956063) (lf 129757943038128) (lf 12885426200)) (node (lf 53328528777233) (lf 1925325) (lf 70927023841377) (lf 12080382004)) (node (lf 8560118009301034123428) (lf 68725987057755) (lf 3309867) (lf 15435874388))) (node (node (lf 581639) (lf 7986470935) (lf 1908905) (lf 3187075)) (node (lf 98966516703378) (lf 35738356162593) (lf 137454121795762) (lf 105563585773596)) (node (lf 15235113123) (lf 15906513101) (lf 3482023) (lf 139650460008506)) (node (lf 59926403964965) (lf 1826911) (lf 3359035) (lf 59926403964965))) (node (node (lf 42334217805837) (lf 11585104749883086422042) (lf 15906726117) (lf 10469212167)) (node (lf 50031738724379) (lf 1614019) (lf 16980599019) (lf 11274838056)) (node (lf 55528894275589) (lf 12396644407632502292496) (lf 3490065) (lf 1597524)) (node (lf 7449600047) (lf 1859683) (lf 3490121) (lf 7449600047))) (node (node (lf 2214731789) (lf 16980123821) (lf 61030076833839) (lf 688135)) (node (lf 4228112407) (lf 12027736546106338197510) (lf 139105000063196) (lf 11543314476)) (node (lf 6912598055) (lf 1827015) (lf 3440925) (lf 16912449608)) (node (lf 11215841098488869093392) (lf 13134568224772871192612) (lf 3490133) (lf 11215841098488869093392)))) (node (node (node (lf 1409359877) (lf 12550840499) (lf 57731273498665) (lf 3457383)) (node (lf 29138736029715) (lf 69823216705583) (lf 974899) (lf 647192)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 3162371) (lf 139650057355316)) (node (lf 25841543503907) (lf 53332555767837) (lf 3375413) (lf 15435874400))) (node (node (lf 1630343) (lf 1396180759832051734) (lf 7449960491) (lf 3416479)) (node (lf 2080579607) (lf 1441222253865320496) (lf 1908921) (lf 10469629980)) (node (lf 55528088969251) (lf 663631) (lf 3383707) (lf 12885549120)) (node (lf 11068532859376786292772) (lf 12913288357382577569822) (lf 3375425) (lf 11068532859376786292772))) (node (node (lf 9961593105864873607174) (lf 12953542813) (lf 130307900350637) (lf 11543830572)) (node (lf 120407194837147) (lf 1613893) (lf 17114816731) (lf 13892911144)) (node (lf 125905692598437) (lf 6107603027) (lf 3277079) (lf 15302418532)) (node (lf 11745452199) (lf 7181492323) (lf 3244363) (lf 11745452199))) (node (node (lf 3288604689) (lf 16980025501) (lf 13503584176538449985582) (lf 15301640199)) (node (lf 10671579287) (lf 57729796874309) (lf 115457138711704186634747998) (lf 125355869110316)) (node (lf 1384489) (lf 6241869851) (lf 3178785) (lf 786511)) (node (lf 11879686313) (lf 1062977070778040484) (lf 3277151) (lf 11879686313))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ba471c4c50a2e140a28fc6370a3e001a470c4830825237e25e87ac91bb10bc26048db84562366409836c91af132c46ac3a309d9234e05388ca8bcb179418748d1815e232a467c465080523361ec841f111a22a41f948cb819e205c11548c9841a0902463c353061121c643884ec918b129425484ef0ad60fca1efc3df07c21efa461c39d06d92306251836c917f083411448bd817e02f43e648bb829a22e6106822c913b0b8c44e48b7845a210e255836c8b1f210c2c748b589de21c41b6484b822a0f5230ac4e90ad7212c30a4569908a15a22b2c6350ac914f629e856a8a97152c02f48b3844e22c640b80ce915b13540da879a915709e43a648978b8616bc44841b589aa06d43bc45378a6e163a433c5f1031d163631a858c8ed310941ff45318152228a0dac4d50a621ea40da87690f22219c2188896914308541438173112204040c6489788da12bc1ff8233098114c60da84d50a62108c45045318a62135445581b48fa30b0c2f8c7d10b1914c626a8897036a14c43f086ea8a6314c426a81b5029209f4382453189aa225c17181b50be214c42c5827304fa1d343f087050dd607bc356804f031d177e2ef830e8c23044c16045f18be218444574815902a17c2454c8410b15225e17181b509aa225c30a85370bea22a4455c27f0d9a02a435648a986e21e8c1cf88a784fe1b3244bc1b509aa225c13e8705029222863f686ea913b0f641f8489789aa106c17188ac836b13543b4879110ce119c0da45a1823e032229fc0b10a730e7c45241b589aa1c7c45084d511561d3426d87370e3e22743d488a90d9a0a043828153041e08ac2d385390bee169429b86150b4214c42e0859f0a7e16dc26187a3114e1de444b836f094e0fdc356811f050e214c0da8252914f106c45388af87ea129c1b748a989aa136c39b871f041e08ac2d385390bee227445487a8915b0fd41ec842b0f5922ae26a84db0e6e1c7c44e87a904f21b34058820f0456169c30585f711531e8c1cf8371114f0b8c3bc48a585c60dc244ec4d50e3e2274450c0af0d59227626a87a30ed21e4445086cd0e3e136c39b820f113a08a443384af04f21d3445286eb086a13041ff83fd032a0ccc24b48a58ef2168429885630d5a047c44d48a3822a226a450c4d50e3e136c39b820f113a08a405885a70a7217dc25787a3073e10c41fe889f85be0dc244ec4af027220aa44dc04f019d225e25782df05c6225a44cc0af06dd225e1fe87a88bc3051c0c74529861e14a42f041df82e20a6411e413583be04d40d648958c1615a2299c7d10ac912862d185a50a6614dc320861509de12841f94893841e202a448c4bd02e608f2447c033006a0902446c41f02e6061a445c1730842062a444c51d023e208c2754887815e08c2442c293057d220e3ea863a83f707ec038488188ae0f941fe4855895e14422edc4d510a907f610481fd00e1148629085db061d21fe107822890fb18e4291487b898a13aa283c6350c81141628384990a0921e6267825290ef128425283f510eb1f2c114487383ca07740cd48718c8217ce31a85f290df12ec14e823e90db1294276486b87ce0ffa434c5dd061d15e629c8578855f0abc1588070837b11843a341a9837a070421e81a890cf135c26c831e90cb0aac156807090c7066c099819c90c3204c1b7485f87c60ff22bac63f0ae9217616288390461216e0ff8469092d216619d833909ed215e26a84f690ab120c2884853850e0af2428c4c508a213aa427c4cb09d9213625184ec909718b43214849845a1f2c1fa48478c2a18b42fa48458c161912421c5370b4915ee29e857a8b3318b42cc48418c7e184241fc2a90a2520f60af8198907715742b6c6390ad920e63dc85c08b2b18e42ca47578eae006a41bc6790efa01c2309c6350c2520d63928667003520ce102819a90630a1c3ed460381fe180a080c7d50b11038e08080e2905f03242d5c5ab0c961582416c05f061e152c31c85dc905710c41ff4829884e1302413c773104b10c426048238fca0b12410c5c50c13182c304464987a218f631e863f0c0916d629e85b48c3710d41ff40ff8c961922061c61b0815026607f80990185207e1f18414903b193c2d7c6350b5d1f0e15e87c306e1206e0b9840a9033091426045a98a7a16a240bc5a1102b18fc2b148138fde169a408c3a909d918be31784ac8a83017c02885490c6e1502407c4bd081612a412045538b9a14be02f852f0aa520361d183d090170514114480982a608a2403c44709dd201612984eb036a0afa401c6db100309243e947ff88621fe23fec46502ca0ffa3fdc51d0fe91fe623283fe8fef053411447f5823e0b023f9c20f09de08ac3f8c7bd0c811fbe29c85f68fdb10dc3f047eb841e08aa3f4c7e505811f9e08f82c109da1f962e087e38c7e18f23f0c24709811f7e25e83d9029205cc1f9840b0c1e1f76325861a8fb712f40f78173057a1f6611e87d78b7e1f5632585aa8fa710dc26047d18c6a170a3e7c0eb01d2015406a80d30f9b001c02f85230c72152a293c0070a4b149c29247cb8b4a1f2631686148f8f0d8c1bc47c5841a08aa2e3c53d0b8d1f0e2e087c18c7e17c2031c06300ca0aca3dfc007061e149431985de8f7b14cc2d147bb899613aa3dcc63f0b411ede26e84df063d1ed639387310e5a1ece171836a8f6305cc20584a90479) (ReplayFast.packedGroup 6 0x1e623b2c6ab04fa1a4a3afc27d0e0d1d6e00c80171069196600c80170ba90ed605480cf0192010c0248659073e0f541b8833f059e19e41da823c8cb31d643bf87a30cf218da28fc0190a3d15262a486590da21b4c35786e90eb609cc36a475b8d1e02a414381130c2217042e185c50f82159430480cf0db61b8c1cf83d506020dc232cc5490eb61c0c37686910cb209cc37846598cb21ac23adc5490eb61aac34a86930d1a1d7c13986968ebf0a1c10a81ef057e16fc3ea88910b6e18d42e2860901fe1a7435286a9050e1a641cf811907aa0f441a883b70ebe1ab40da87b68ebf085425d84cf10f214041dc81a50bb91d6e2a4864b0de919e60b886788deb1d6c3ab86f50d951d6e3ab86f50d6609cc35b47578e421cd439dc2730e0d1bd637a87770d0a1d8c3c5874b0e3a0914260841b0f42013c054839f022a228c2b085630ace1f542db85750a6e03ac33680530e751d461db85128deb1bd43ab8751009e09cc3874751822a0e7c05480cf0ac2158c2b385650faa16dc2ba87c10a6e181c075837107a20f5402982cf068609cc38786610ea11d5e08a839f015219a439c873f0e7a013c45185610ac6159c2b287d50b6e15d43e085370c0e03ac1b883d500a61d4617f866d0e771f3c386c2990c691bd63a282730e2d192e0f786590d6a195c35f86b90d7a0a1c02782bf0b7e170c2e287d50b6e03fc2b2858d0c1218d4362811f0c96033405080ad017e1b6431cc639017e1f7c29383530bfa0f541e98395077d1b6610a84bb099e21e412a850303460e0429246bb8ade036234dc1a10f9919e60b787de8ceb032c2d5847e874f0b941b8425181520e7c1b882cf07aa0cfc01983a705320942336c16f0276062a2a9c3410aa60b421d3c0a9073e0f541b8833f059e1f7a1c2c42707c610041ff833b86760bc2128c0bd0152085429687df034209441298385094613441b683a70bc9196605481130c97192c14386ef0e4e07bc02782c50a66033a325c2c10b7e17042e187d50b6e159406480cf0086013c024874f0ed61bdc3938635042a1f7c0b7813b034608f424d854c8a931cb438a86a30dc21e6436186fb0a9209cc3a145498ef61d541438611022607bc2df85c30b8a1f542db85650b1a18d43b78793009e228c06680a50a9218e43ef454980a60d4c2a4463f8292063a31cc16f0276061231bc4bb047918d610a8171034208f424c82528c671d643bf867b0f9918c61068627045618b63dc85ac8c53084410985268c4f083411f4585841a08f228fc0170bad056628f85270b0a177c22781588c3f0854418401b8cfa006a305c6870c15180632a86008bd719ac2f545e38cc6178a2ebc6790ead175632c85d68ba71a042ea45c98cba174a2dec65f0b910c7e33885bc85ef19d418f42d9807e0b620d5c34903550b461a082d085eb0d0417a42d185a20bda17ac2d105e90c7e336831e8033006418f400f801e0c7a00bc017063d006e3ad801a8c171d9400d46018d36006a2f5c73b0035178e386801a8baf1aec00d45d58ebe006a2e9c6d90035172637a801a8b7b1d4400d42d985b2006a16dc2db00350c4e189801a85af0b5c00d42dd85ba006a296c5bd0a5916ee2de85ba8ae716f42b945438b7a150a187c601061d017e300805e800f180400345b98c52189a2c9c6290bd5161e31985868b0718e443445238c72148a2adc6390ab5151e31c85468a7718dc29d402d8b9200b22c0c5c90b2515f631a85d2895b18fc256454d8c7e15322acc63f0b71152630585488aaf182c2eb40838c5a020a295c62d0a551556316861e8aa318b42ea41318c9604c204bc64b012d12b631884ac861f178c18741318b0204c22a6c583026103f62be80fc812f156404b40838aaa020a2a4c5570105017e2a8805e8a77152402f45358a9a017a016c53b005914ae29a802c800f14ac003452d8a5a001a3efc033117917761a285dc87bf0b541ef4541883e1f7a244c0310a8111fe10a886e82f300d40bc447d868a11fa1aac33f06a90bbe16782ee888b0d1423e43bf86860efa1dec34307790146018805085ef00dc17b42f5806e0bd21abc33f06ad030601980c086b70d3422242f185ae0bc217cc34706b505ee01e817a82fb00f40be41e1869a12220d5c2d905f102660f081aa807700ec04c492387b2102a490c8c109d9153e2a7805e90fb0304003887d0ab9239e1d488e6923f084c108814b0a4d148e2918006923b0b8c183491b82e6062a2dbc64b0b6d246632084ee8c5f192c3174917840607e4038452581b2001c292856e8bbb0c3c23e85dd0c7218921c5c38b070e144a421c84304552456240851092271a3c0a686a6922301cc416490f86ce0daa486c16d0335242e24184908aff017c2a486370afd2426232815f0805241e239849091cf02c44734905898a13b22a7c6290a9d2156241885511c1240e10688909203131428140c38c96030a47fc0bb048123f611688fb8b1e061a47cc58f045923de0f3849291eb0b7c2014367894e0d9c1fa4507898a141a479c153028a1b92478c20d101523be058868c908b0d341a384948bef17dc42284f091db13b4475c4a306d50ed624e836c87670f8c2094315876a0c541d948e9893e127446d48e78a0e08aa3dbc4830a1d1c961f188e08b47138439287b68a0f168c28384ec888b0f8c1f28488835711140d548e5841e)) (q (ReplayFast.packedGroup 6 0x1512325c7410c952476443881711351d963f5828d0ec91966007865890bb118427b4769806600c4065476590720b023adc5550b490a5e14a82970a691d5e1ec841f07e51b66054839f0db214c237ac61907e91b662b187c111491a1e389885c8ca305241f94635823e044c362454181520e7c1b6425187c61da2113c0a301661efa0d6c2e307e901761ca839b0bc9015e02e80570f321d2c3558735044e09443d786ab0f321cd42a08139028a053438187a704021194218849107fe125c2018481090a0f9c19981ad05f202140e24541815e0854116859f0b4e16943ea88950fde14dc3e486350eee1a1c3c6804f1116032c3d582350a82062c21187a68c6b1a1c3c688910f561ddc027854109161e9a2a0c42b09060f8c20a841302da0ddc0c285150a1e079c43282ab09ba137c24a8359003205ea1e4c3d90819094605782150f161d8c25d84cf053a1e841288891047a1eac0b6842b0eee0f242fc86190ca21404239841507c61e9c0a6848b88460b8c45743c9842a14f42d48109045a052c3db4251899e16b42d787b90c9e224c11685010e06053423982010f4e1194127c4310921089e3a5871d04de09c437a870280af017402b87210e5a1a5413b87570dde08340578145045a169c44a85790c12093c14282510e6e06d428983b704f21ad4113872e84a31ca433282a5054609e435a82510e5d0ed6007875a84a3042408a839f0a9e03241e880e90ae202f41dc80dc849f09dc3778145041a02bc11685a50b32169c44a859f0faa1ca4391824f036a13dc13c84470d6a24a43978115073e234406488e900861d92127c2770dde1ca439184bb047e08f40b8816f0e4e013c44d82790d6a04443ef8055125506ce316822c822f0ee41dd882c8213012408e80ce80af0174084811700ae0a1414e88ad09ee111c0d987430f3609dc37d851108e6118424187950a821e5a0d9c29d115a13dc1428225042a1d7c2d38609036609dc13c83b50792093c456825109ed11160d183e10261094622388ad0f461184288879d08e6120c2a0879e849f051410a875f0b4e18243f78579112a167c2db80af022a0e7c46880c901d20db40218049046a094412784a702610f2613c8447115a1b3423085110d8e16e42398540812f0d8405e8096876b1c143588513076e1bf4113c115073e0f420d9c24b0e9a144424584c080af085448e83b5115a09dc02b879b0df6051411385ad11221b643cb4057915a13dc223827904ee0854057875f0b3e169c2d287d50b6e22542cc88910792051431a85b900ae06cc24c86310b0a05bc222892983e2014c0e04445817e02f449480550c6506ce2cc825504a6034c06a81a3088a07c40d9892892570b9429549298c66010c29582e50ee1111622381c100a6015422240578ebe169c30487ef015e04541cf88d107a20db4018834305a6015a2dcc6cd0db21b22222c0d301aa18ca1e4c6b10dfa14c437b43b5842a0ed413b86fb028a089c2b1876f04f21b0c05388a30f25089e3dc822704f2029c36143b5899e12ec10a80af04ee1d7c2cf85a70faa16dc07f88950fde182444885850a0614040b68473076a1c0421586f7082a226c37e83e30792229437f43b5897616140b8847f017e02f410a8891099e13e443c8255034a11142dc83810bfe15c41de80d9022a0ed2493c0170ba524761128743049608543af859f0faa2244437874890630d841b64117822e20c413987150dda09e437a485d8032005c00785e29063045c3a186f10e1209fc37a47cf84fe1ada325c019002e003c2f5411784fa09dc38441098d2e09cc13b86910d460424142829d0d5a06d427b851108e6111c24184610d52150435341098d2609dc34882150d46202c2cf85b70faa1a7c32986990c6a09e434680b10212015c1cf86a480af169c2bc859f0b6e03a407580d301ae014c02b852f0f9e17940d184d104a5042613b8691042a202c352859f0faa085444886a90b6e09dc34886350d3e194c08b81090a9e157c32586ad036a1b66215848309820b1c288464b842a133c23f825501aa030202ec05d0c961e643558735015e0a1c3f587b90b820b0408f87a08c97192c3968695015e1b6437781ef028a217408f872e8db30834140875f0d6a1ee408985c105820a4c0da846909ed192e10682870c961b64418875f10161bea418c2870f72170443482c1023e1bf236cc69110d217043dc880a8c970ad4112824b041a192c14086d90ebe1b0c053822a8ebf02bc11546d9850e1ee42e086110582047c362464b850e083435182810d1a02c4115859f0faa224431cc86f0d5101763af87990d561cd438e88310e06192c355828710d216fc3ea85b70c6a171430485c30b1a159407f81ef0f161d8c342879901ca1ddc3d0804f023e033406780bd015a18e436c805d0f6d20c614386ab0f3209ec3658113015220c4308408386a6020a45ec4af0a1d1d7e45e82810ebd165e211891c834f10fc003c0070b2e069a3afc75f117b152445e892584fe1c1a45ec287042a0ad413f86ed049621a42df87d511221c6c437c42b098120ee06c883b018121a60f782be906b224408081868f6f0a7425d821508fe1d9633c823c8ebf1d943db875f0d961cd40548113050e0b04418c5c30aca226c3bb475f8ebe20c413e86b290630a1c05481130c22170c2b2889b04fa1c3a3dbc71504fa) (q (ReplayFast.packedGroup 6 0x11cc284491f8462247c11546498c9213b24eac0ff11c525de4bb830a8c7b18f41e649d38ad613c24e8c04f041a12f40b9888b1392052c09e87de928321ec14987e8905f20bc3134817902e1fd2410c82107a515161f1831708ba0944237c94107f9016629d854500b1070623781c0924b0c0c20487dd0b9d07060af8250816f1cbc34a872d016e13043e987c3083610c436986b50e621c9c17181c112491f0e26087d308621b4c39886d90e4d02e605380b8816f1a5405b87210e5e1f0c1238707041a274445682930fea17043dc875f0e5927463e182470e0e083421b80b70e421cbc34a811f0cce1c9c39680af0ebe151c2d385a5112a1fbc30487c90b4202ec4e884f707260db4452837106ba1cc416f830107fa0f3c1f183b703560de24e8c44708d211843778731139f054c1718899094e0fda48ec0af1239273621883fd0666077624b848f03ba07824e5c0a7114526ee24b848f03ba0d6a3abc14d0ead1f0e36980b704961f0c398872f0d2a1c9c13f86b50db21cb24d6c3c10a1d26ae255849d12a91f0e05b87210e5e1a5408f843108c209f413f82330dde1ad41ff840303de12bc16f885d07261cb44d680a90f85089e1ca839b044d250601782f0902f20e411547f7841a1fda39dc11f058502e61188817114502de34a89410e7626ea005c0b7001602e239dc73b135602bc39649ab8e4e1cbc4a0842b0e66106c3918729138e22ec4d549c7841a05cc25e804f1392167c2d385a50faa225429b88910212222c0c6813d029607343ef49418e5a1c9c260869504921b4c39788190e0e250444a8531138d25062d38940939309042d580ca938f09e435a49c588460b8c0e049c3815e18c24e0c153117d070605781c0937f0b8c4dec3f50c3216a445f49bb886e1b4a4dcc11306da205406449b788561cca4dac7d50fba25124d9c4d5096d26c608a80c8935f12bc1fe49ad88c21cb414282930e6e06d442e84c1071609fc11983b10672100a3ebc8910fae0b0a4d5c4310e6126a621a84c0934f10d43f049a58fda1b4a4d1c43107f926862f8818c933f0914412499d87c6105a433c8670589266e456885c93330a444cbc10f0581265610680af11861f66409822a8a8f047c4684207823e12f43f382c1094a1f62015c7d5047900860558021019e158c3dc87c1045a00ac44c402382ae08b2010c0210046151a0fdc20703f51fd628d87f490c30834149823e838305340e084a9094e151e430822c80b703a407580f300b6151c2a541c1829a07024c9c99308621e9c3d086d90eed264e21b86e893231b643d3498f842e0864291498d82922332411c82309e1251625e8173081611cc4a2823c9317202c0a289878b4a14dc445497586760b2448546438ca211443e4864309d51c963928483130d15261ce84ed0c82184c2f9863b05c6108c452898512ea0dac2278449095612741b083670bca15240a7852c9313013c21084bd02e6222c3368241031a051c0f887de8ca3114432841e5882e104c0f2817a82cb0594467433b89060cec4c3c3770a292616171842313070fc4253836a9303095404a897f84a6095421e80d90ae617924bec0a90226226a4bac35f073225d4276433b884e0f8c20b8413090e05ec006813304a20cec200497b8dfa09d436249798d6609d437649778aa217d2083c0d3020e03a23f3c39d0fcd25d632085f306d525ce142851492c71dfc4b1488983de22224b8c3e30ff925be1b0836e92db09d436140ed851603b4160421d843a0d8425640ed81da09520efc21503bd254610a80bf12a125ae24084dd0a1d25a62ef83dd0a4d22be11a818c8c4707b414a82be88ab21043e082ed029e22ba187c455061e188a4b3c35f06d511e623c850092cb1a243b3882c92c719ec3ac882c92c307d408d82c492bf043405f80cc92bb09c413786b092b703c412a495985a60b3c1b549578ed2172c41645e192ae149c02185e092af04ec0b7818692ab08f433c823e89a7128c26884d3065217924a9c18f025206324a8c29b047d253e3c68019001e005c305494d876e140a28fc77d0a3d252e26b84d90c95249e23089268223012408880ce924f1e142338019001e249a4a4c4610e31251e23086fe928b0a1428840fd92861f7c2a583bb021a03f24a1c2a50546152a4a0c277110e0514377493f82320b0249ec28d10d124ee1ca83d08f9f00cc01880cc864b09cc3e74323864a0c8c1b842dd84fa09fc35842db85b60b7425b4935867e0d0c1e945fb86560dc2194c36d06520dba1d5c5290bf60eaa1bec37d0779172e16982cf06dd15fe0fa811b05850df61af837d06d90bbe29d854b0b96148c1b0836d06de0ca417741238afe048a317c2d305aa18ba150c4cf07760a822a4c13f07ba0d9c317405780ae1b4c374893b126a089413e827f0a9124d649a86d092671b7c499493b8da61b8410a868f0daa09cc36880af04f208ac35785a70fde18243718115073e23441ea837106021b6a49cc473082924de0578764926b1b8c34786e1015e1fac3dc85c10dbe047c3b282c10dd606d414284f70a26116423383c11267003c00c80170b9124c613c86ae925f083c3af492d869e0f4a495c35f072a0db2150c2a10a0524a613c86c28a3f003c28f4611851a1842290c28508e614420e0c3f50c32185c2d487ef045a12ac44c41bf838206fc02c81a50a42) (ReplayFast.packedGroup 6 0x26724bbc97706d527b6054853893d707ac26843c9883a0f224ecc35302420f524e9c73113c9271e1a9830a8113124424a833701120be225cc26509710c7618b831c930713bc32085f30c26260a470c8e1090626de1bb850e930b0e744e9889c91db1f043f188ec89732614275447b904a1e7214ac4b9052a11ec28049a582321a324c2c4cb016d0c7618e83b08bef02a41d485f706d925d61558971890a14424b4c4bb1286152c1dd850291df09e4477822e92a70d341a5850e856f0e741b541c982420adc129812b03921f32268c54f0ae220b406c84d104a924b60558045019d243626f851291070854448888309d923de1ce84ec91ab169c3de87ef0c822482457c0b1014e1a8a360c4c511a90b661f1816302b60b6420b46598d821962111c019002e003c17b822305b51cc6263844909d51ca61b784a707e11c8e1ed8968890f121c15585108ddf07341ea83d1010203ec29a4665839e072c20544898286149a1fcc42510bd081e0a683f8824f10944b84125824e049403840c78906143c0818510816f02dc3988720816f1cbc10386d3016e083448640b78e521c8c33280b70e6a081c24486ef00f61a5408f88af0da6031c47b88550c8e16a4115890d8fda1c1a47bc0b70e6a147434a811f058217043e1872c915f14742d687d50fc616fc42a82c0818f1bbc00f8695016e1cd428e811f091201ec10386d30cca1c8c39480c70c8e171c2d4899905820a3c29d859b03ee1fb438382290282276a063c0b70e6a14740f380c70e59215628e828f052214bc29d859b10aa0e5c1d085e503ee2216263844d09d5215629d859b09da13c426384c9105a114c0fb40c78d2a1bbc0638041040e1b4c05b8735073a02bc2768707093210dc123890d0481122637782070d2a02dc39a872910aa16fc2e085c50faa1f043f186090e5e047c28e872d073a1f0c276886d07aa02b40638499094608fc03e836b051e0a44180848890ab1a5405b87350e5e213608f851d0589201e28c88848ffb14a43dac5ff077d1cc610388010da51bbe397872d0d2a1ed4383820d0ebe1ef432082070da602dc39a839d0a8e23444ca8721022a128c12486b509de09d441286ef08a21cc23e1c7e30f820e7428e884d11851ed610389a48e7702ac04f85228e4f0e5c1d085828c0705c40b787cc840f1c9c301873308561cbc34a82070e421ed412287070e76180c399817f016e1cd4396839d138a1cc446c89950ebe145c25187bd0e6e1904403897482cf080423283fd07fe125c0b3833305e11ed62608603136d1cee1068707040e1c843018733048a21ba333c1390801180e39786670e0e083430146678e5a081c3908695048a1f0c13886b48c071a5439384210e5e1cb43918729015e271c3af4207816e1cd4103851d0e5d168e2158306840f081c393457f823e0d9e1ce83d0860f120c42a88e108320fac17fc1e302f5081e17f81ef0dde07d40f681e70afe1a5405b87350e56081c14282930e6e1cb4183872f0e660e7421085a311b21cc438384650ffa059424b84af07ca0ccc28983c107690cee281860307a1081e17f81ef0dde07d40f6857f0d2a02dc39a872d060e1ccc0b982070e5d0c1e34a872d009e1994202833b0e62108c171872f023e0d9c2b185d1019a0c1c05f855286cf02dc39a872d073a1cc421186950cca1c8c39487c1108222943da8985015a02841af8367089e1836224813f0f7d0cee34a846507c609443fe872f02721c1c08f891c85ff1a54027817f016e1cd439187290c1a108421187330e621cbc08f872d073a0cec39d85bf0b82170c2e287d50f82159430480cd019e0f5405682ff06a60dac33c84ab093a08f219dc28505260cec39b460d82fe23dc14987370d2a0a1402780b70e6a199c33287230e521cb445785d90c1a24b4398833b0e6606ac0b9818d0b222254397811f073a03341e880bb076e0de42588512925b0a4c39b857f0d2a0a1402785a305c61ccc18382f310a923de34a804f016e1cd439187290e5a1cbc08f839d0e7617042e185c50f8215942c6860911ee03340c683d506a619e248bc18d0202090a47bc695015a0b944ec48af85220a3c29e8581115e06344a9811b046a152c06580a1015a148a2bfc57f136d22be29e8581115e03322bfc41b0d2a19943918729097a05cc21887270e62013c2d188f70b8e16d42c0857f047a090c0c5818d042e086405f814f03da1f3247bc41b0e4e10c439885a307b21a540278173097a02dc39a87230e52176430686190c42194420586ef08e6245c39b847b0e5a0b8c44e83f50616111c0a7813f069e24b447b818c925b16242c687d50b86090c2bf87de922f1a5405b8735122e143c261872d0fce1cba48bc72b0782245c22d846b0769168e1ec8695009e05cc25e80b70e6a1cac33287230e520a14149873713d2183430c86210ca2102c37784730a2214542d1846b122f0edc395866707861cbc48b811f125a124a4f4c291051e16d42c0818b031a053c09f81f50fbe152c4f3c98f0481065e102819693cb13b4275832f072e177a43bc423029a0b8c43b854893c70afc1628999051e048441649e183ea048416248b1916208c24efc23104522776055862893b7152c29a85230c52027c11548d9815e236432386410b5217cc42148d9815e21b4276875f094623624ecc0b70e6a0dc41ce872e93af)))) (q (q (ReplayFast.packedGroup 6 0x704382878f0ece1a2424e849f037e09243a6811f0ef21e6c057875f11b6151c2cf85a70f7a0e6c1cf8395009616dc44a85c30d9a1684111c26d046e02fc05e80b713d60af20dfc4bb115a0704382878f0ece127424f86eb028a202c2d385a5112a1fbc2cc879b015e236c194892b0a8204241c986cd09ee09e413684470e9a02dc0f7811f069206fa0e0c4bb093a127c11182490e9a12f43d687790f461e6c4f9875f0f5e169c0e087ef03121ea2389c11f0b4e1ef444a85c30c822134160823710aa1be602580cc8dbf057c1f187f88447088c13b86a189761ebc24e87a3132a1e6a111c2250495019e0338222824b019c09241fb80ce07ea007c067001d005e03380168033019c00c42af80ce0aba168c06710c907f603381fc80e3019c038406f80de0b42339c4bd0e91199e25e86c88b4302bc2d0463788e206220cdc0870116066a283c507045108b611687a68b1f02bc1ce88e8845b053424e849f015e271411687770ee2169c3f788c28927044c46944718bf216a43af442d91520fd21a6c49f0b1e063a1a5c72b08ca1c0a1a4c49f008602ac4594347851a0b0219ec2df0ccd0626171889880df14b42e6406d940e18a4051822a80cf0d341a3806700da1d0424784370dbe10b43c2849304021be40a4842b0f120f643b681e708361a84027877d05c60fd430c858102e60622036c067068e0d340368437091d01b63c086df069a0d1c033806d0f1a123c215878902e60d243b6849303ce106c51a87910a361f44350406d8dbe1e0428e876d056a10b43c287530ce60cf40368791098a15243be406d80de01b41a5834d0a2a254c27082b2885b019c1a3834d0862123a1d9c14504610d261a5834d10f50c6e0f7884c86330484297431182e608ea0e1c2150c6d061e05d837880cf10b40bf844706320c6c1a3834d03861e144938465140a10c41d986f90f1205cc033879106221c4c0a2820d092a08a40f385a50a6e061c210876c80cf01bc033834706960d3428a84c1092a0b24105431188620c4440c8740862307bc51c41c3885a111c18d831107da070c238834908561e2437c875710ea09cc0f787408eaf1d5c389487b850a0a4c51d4875931a1be21a4c6f9029205fc2238347069a12540f38349119a1e221a4c34900de0d3443a41c3885a11a40e14875882624d41f5817a8c2b05340c546138c2a22720e1c31913f6111c037806d068e0d2c188834d0386184c3c8851512a6125427083b508561e2443a871304de0aca309c347069a125421587890eda1d5c389826f0e82146443d86410c2628c23abc7570c3216a43fb4a31913a1df2216c6df085a07fc518442d885a1b7a422c1f3105910b62168437108a064c3e943b386920d341d9442d8df210b43c6831b062211c451b84470e8210cc037806d06960d344228a3303ce0acc51c8a3b8a2a1e4251cc519147110b618c831b085a249a51ac4d512a510b62168789088e28d43f68712946b054c45f85a50f920fcc3b6442d885a24d2519c741146a21140f38a331473201c3f2887a946f10cc1028844946b1464519c79109c2254a518c347069a10dc24a4875841e186e0a688750ead056e1f3815b0c3528be1ce8822945b0afc3f2885094571e5405786a6907320e43e24a2982022232513c51910f51f4608f804f0fa1090e3d2814d0e3508ee121849f047528964e28778942b1264275473b942a032c39d854a8c6f0a7431b4a238dc61ba41cf893094431ee43f1886d045511560568454943f02844184a1d8862100c24b833305f10cde24a83370921286e2708974941f0e745074a19873a0dc250bc43113760ff20ebc50303ae13fa50ac11d00920332315c05f0c55284e2578512930711441718982922b137448a4a1185f2124a45bc7c1116d283e228815311c9283622b83fe91cb132c47287f109dd27563fa89d50b7d2826504814d0a3a1d543bd8677094a131c26482290f7a170c320884d12c207b4148882d089e282e1d084f09413053428e87550ef619dc4ee85c1109a25840f687f70f7a190439884eb09da113c1cb8291105927763dc87e3046208a44ee89d2940f052c09e8526890f106420984af07d6121c0bd4a0588c6115c4a74a038b5608fa17fc483070a1c941f1800d05fe10524c9c9930d95280614282870a26138405b463f884618fa4f4c0cd0b56090a3e8c7d10319053e0b984bd009e27a40a7440d883e1032430c4bb10c127fe242849093fb07cc3ef440d87b212f40b988bb0eb610320a7c173097a013c2da85811122090c445818d042e053c0fa81ed0fbd24e60b6893893f711ac22d894e93f310dc12549cd89660ff24dcc0a9137126ae23189cc812f028404b43b589c2137426f83b4931700f401f8418926b0d241a6841885df172c17746ef926a1bba4c2c20d1315259620e8984928314644a04603806a180a4aec2d313551ec625e87b08fcf14743f341178686045a392c4250e4910a63c7896480af05fc02b42d988520b622bfc51d0afd111610d8444812f086404b489d883a22722a9c0370aa50fe623083f8928f25744bc472b88d2251a1dac72b076906ae01f81aa93ef0afc1628289024214d20d9c20d015e06cc12049b9875226e22c7c58f045127d603281e09107132c14388828ad715ac27749f38a3a23661ce88d893e3170c16143f387b210741f949ef8852) (ReplayFast.packedGroup 6 0xb042e087e30d811da613f82810dd901b628d84c5073a13b432385c70c4616a429a806d01251d961b088da8eaf05cc491459d82e6070a02fc05f0b3a07da3a0c0b110720b0239dc07d07a91c9e16f83d707f91c9613380b687a702c43e24319821e0c621c2c7e9120907964758500806b00cc01a823a82670b8c3a3400d884e0f8c0f28417001a04cc1c2407f80fe0f4a08bc43f022d1c4e393854a8df3003c17846678c8e2412328c26b0dd913fe1ec841f0ca10f4e04083d287bb0ee449d43db86ba128c4a68378852b146c280829508ea045a1e8c7b90f82210a19cc339005d089e17188410f8205341fa829709160f6c1ee8226852f0b8c42087c1121e2292108c10f07a100be1fc846105e200bc12841d783ae177427f4093898a146c1ce84ed0c8e16a431d80ff045208c404982110166148c293854b052e0eec47145b9902608c224fc95b13010ade15b851287d7054c37e4365801e0064333433d89ba137c00c42d98786145215bc3c300e108de1ac8209092d026e19e809b07d61be404d86a7046e1a8c260842f0d1e244c34e82d905c6186430b85a90fde0d9435586a3093a0adc35243658136127c4774237813608dc35586f90492244c34786a70d3a1a94351839d0b720b6211bc09b0df20924489868f0d4e0d9434e84230136127c35182e3046e23ba37cc365084e0f8c41482490ff118e625d87ae8b73211c2c744138a1e0ddc209449b89be26b219ec09b067a0fae25e86a8867b026c34b863906ca0cf404d86a70d3a0fac35586a30b721a921f5c09b085e135424180c71316143c47081fb07820fa41f583370935199e00b8600867b18e4217809b093a127c1f186a50d461be43558667073a0cf237cc3650c720f8c21784d511c11a8600780170032174a333c4990a3a23da31cc09b044a092c25e86388c6f135428845cb891e022c248449b802e003c3004237893a126c2d385a50fde1f241b5823707e116e624c851d073a21c42c741c9821e072219ec6470c8216a42f98229067a0daa2c7c49d0f65124e25d88de88e312ec3a64365813612ec35642d989360b621a6c1190ec90b6621181ac84730dd425b422d802e003c00c801a82d7003c0b541bf80320c7a0c8c6e903221dda04dc09b037d06463d389c50f31026e04d81910eda163c3a9409b81361f4c116819104f21d4c33380af073e23a2116c4e5045a127c36a87430e7a02bc474804f07260e7c46886b7079609b402b422d845a06fe3b881bf093a127c3c9847103131e4c0c4879c845b026c3e98191023e026c2608499037e08b411c89f30a3a1b843bd87550cee1e54504814d058227742e04239893a127c11c82d90dca18dc37042d9823e106c24f804f11a2124c1a687990df60a043614239893a127c36d876f0ee61dd43bb80af11b6186c11bc3930f1108b625d86eb0f5228943cd41bf813620920c8c09b10dd038607b80cc8137127424f822d04721d7c2d387ef01c208b411c849d015e127c3af85a70fde026c46181bf11320b7c3b884bd03121e7c2dc879c8137127c11c875f0b4e1fbc116849d0136038621a842f0e820624350409b845a038424f82390ebe169c3f780af037e127446d889907260b7c3d0877110ae12f40c4879f0f3a0f8c2a2840103220b644f7836506ee026a070c22d049208944fc822d037e092424f8239093a02bc46d839301c206ac3b688570ce6127424f875f0b4e1fbc2a08667050209b426a80af12560ca42e588950ed21ef42e1859f0b6e08942d0811f017608dc0c4874108ba11b4033822387821f1a070c22d037e092424f82390ebe12742d387ef0a8202bc46d839311320b7c111874b0d6e1cf426a885703121d1c1f1854508da1004325819105b20f041b180e10721088e11681bf093e08e43af849d0b4e1fbc2a080af11b60e4c44c82df12560ca42e588950ed2168408f85470b72088c3d381890eed088e24f875f0f7a170c2d387ef0b3e16dc24e885708d208dc0c4804b0f061bfc11186c6846f127c3b586bd0dee02fc11b80bd04da0af405b81eb03e613422dcc3e3080206443c0409b89aa11b44d9801701360e4211cc22d049205fc0df8499093e1d0c3bd86770eaa1d4c3c9876f023e08e43cc851d0e2608ac11480ab013e04e42dc87950286149c4e986470b8e14f442689990582073411b86f913b516e628e8251088e285432385c705820a143924239845a1d4c21781bf09aa120c063898b0a1e07ec47083c1066e0fa428f422d844a127424f824b045a1b8405788db0dc60e74511422d893a127c11c80af0ebe169c3f785b9118612f411645b984721d5c3c8422d8472127c3af85a70fde12743ab8225049606fc25d8541045a135413c85b884731d5c3bd86770eaa1e540a687f70b4e169444a85370f261dbc027842312be062c0b8823902de1cea3abc225049606fc24e849f10421d4c05788db07261d5c3b6839d0ef91d5e26a886507821d5a432c4d5058e144a410c3e3044a092c25f81bf0ff3120c39282ff082a0aac3e8c13302f51e463ce878d938a1dc23c4c44710ad1e160f382bc869b05140f7834c8f03120c20a477d897a1e7a3b6c4bd0f551d5e42b845d08da09840334753897a1e5a249c49f09251d0625e87a48d4312f43ba434986921b6c20e86e68693108c20f87748383047c41082c0837f12ec3d186a10976)) (q (ReplayFast.packedGroup 6 0x2a42b185650aea1f042e180eb06e20b14160862312c2009419681ef00b5068628d826d0ed202dc0f784cf051a21a42df85c301fe163428084730e1e013c0c7863f030a106c210871902da207c38d4117800e1a4c08b81438fda1a3a08bc6a504fe1a341cf82930d4a146c329869909ca09fc133810b0d1a02dc02b85bf0b8a046426784f501fe182419d850107aa11cc1a7869d091e27641a8842b052a1aa2085c27d057e07bc348406d89ea0b0a003c0070d2e1d143a1806d0e96022e28b88d880db001c3a287430d2e022c036810b073e045a036c08b000e1d1434b8743015e01b436a88870b4e0a743f7872109b61f4c0a1839f04da1ada0a1c73d086e0dc445282df0e8e06f442e83f907fa100c50b833507ca065417c89f5092101b6003808b0e8a1d0c34b806d022f1adc136829d0e4101b6057839f0eca158c036408b800e1d1434b87430cd21ce439f808b02160e7c1cd83950d6e09b439084cf041e24bc2cf85a70faa16dc44a887904aa04ac4e1823d017a25440e880d909a215bc39e811d1041042e09c80af07a2158c08586d5086e1f142d387ef0e7a0dc417182df0e8e06f4201410b828a1bc4140806d0d6d01461b883d5019e01f4191830106aa01442a185ec81e310d41084095875e0eb4325408b800e1d0c34b8745015e1ce439f808b110e167c2d385b701fe22543f7892b02160f2c1cf83c701921adc1368721099e083c43c82550a1210fc078809505d9042e34b88870b4e1fbc2cf87d50e8a02bc39c873f06da0dc425582df0e7a0b9408582e30daa1d1c0de843707f20ff450b8749095e270c11e817702ea21743ef833500e60be2085c8870b4e1fbc05783710e7a0b941b684ab112a167c3ea87390e7e04244aa408b800e1a5c3a28743015e1ce439f88870b3e169c2db80ff0fde24ac04586d5086e08344e180bb017e02f4085839f0d6e09b439084cf04aa21e428080b581b210fc05a410b8e7a0db41b888a507b60b7c3a381bd10be06aa045c895015e19a439c810901160e7c1cd86b704da1c84267820f10f2140c28081d3022d022e057889502121fbc49586690e7e0db450f84ab0946140c28083bb01161adc136872104aa21e406c81d301cf15b42a5408b912a01b6451873c800f001c03686a30f261e64149808a81af2214422408b898a146c3bd87550cee1fd44ea85bf0b820ee407f87b90fc61404513890508720cbc2f285df13be022c0a0815101ae14b2045c08b0bbe0c3c0a1815702b2035e314809f102d022e0a68145061d01b6003806d01161e8414980af0f8a131428c859f0f7a03fc2e186410a020b0415f8a27120a073c08d810b065e10e41cc896281271464362863507520e12045c00700da0a4c3ec40818086033a036c6a50d560a4c28d839d120a191430486410be6191c2e3863b01fe131432986990d3e240428083bb00da05fc15f87910102073c049854b0a76166c22e81f680db146c1ce89050c7603fc48083bb0c8a182432385c70ca61a6434f868f0c460204049814b00d9001e06b86a30f26047c28d80e7016e133c146820f068e16fc2e085c50b6e03fc3dc860910f214040e9843f08e6001c2188461091e12441a7808b07aa0be41c98333135e2172003c7550cee1e543f5887f0286055c04f8153000d039e3c9826d0d86029c149834c81af079435287590cf6039c140826b08d21b1431a872f125e133c146820f0b3e169c3de87d50b6e03fc44a85c310f2095415e80d301ae03540f381a10dc610dc2488473047a142409683bd0bfa1dc4410c92d0a4d0686352892f0b4e2254057818991361dc2073c6a5044a1bf40d086c50c6a0a0c12684db052602bc10689c30f8a167c3de87d50b8608f415e81eb0ee202bc3e285a50f92169c3f78579112a02fc05e820d0cf61d643bf88cb125a012c3ef854f028205d409785710f3e0ce43ce818905c60d7c1fb80dd0376039a19cc85d06720fe20d0c6a50cf61d643bf80e504da1cbc49784cf051a083c2cf85a70f7a1f542db88950fde170c43c8255034606844e189510ee2208408d87df0a9e0b942b8880711312086429892d13f9201e1af836101b11e363c686e283cb0a4c0f287d9815e0d36106881685d30ba41b841e585260794140826b0d1a1a5428d88af06991f361d783ad06c90b0e12886a883cb1a44161868d04da1a5428d86530d321a7c0f242c38a360b0a3d9c3e507fd1d963dc88b68183084c060474185a60b3c3aa88990d31028e05187d91041013602686028abf28a4448455d88a225022adc8090fe2214222ec1510282148a176c0d9016b15cc02e40298a360e7448286450c12048432085f312b20a4c262863b01fe140428286470b8e1f5401a88070102073c05a854b0956263c461802906d50b0e08c874084230f9422e83fe83cb08440f240b5847a02d411f4211899e083414987d50b6e03fc43082550542140c04a8381107507962cf85bf0f8a266405187cc82430eec108402381660bb4011881306e10306051876481030484161808107a9008e0598022816b141405a836d09461ecc280855f03aa153a05ac505011e03042ae855f0ab6153c05a81d500520792410c0a312dd14161a283430a091f362cf85bf0f8a22fc15f80b3028207cc0f587cc8ff324fc35947898232146c3c447c7884e207a3d9c36101811e4605188308f13) (q (ReplayFast.packedGroup 6 0x1576387876f013600922a2c55d0a89157e27c80070e2915163b486b28897029c458432f89f20ad41468545065d0fde22583f68abb1b4438c8423009e140a2a2c6d10e32108c027850304da044c359403b86f200ec1c84543872e14ee229844d0bc9140e0a4850286af14ec2f38356822f045c27c8639004a1e6228cc15f0ffd014625d8050822f13e415a8117051b026c0034117822e0a3422e89a70e290a362628519022e11e42a180b7051a11743c986e1023e0b042df87d501fe12ec10a81c30a0222440b684730f8e1e5a2a1c29308ba1c543c9878904ca1b0a299c46b092d1416317859e8a0707bc4334117822e026c27c82b5000d045e23c85030e2a1c7408b87168a0712ec23c80250f321e543c9811f05261e24361855d04f61bea266c451111112e63f68714809b0f945064047808e013223cc6a308bb12ec01241b9913a06e41fa443f842a225c49e43c7889e0fc2175ca03059d0b6e007801905b5035e1758370814b07ac06b402d814a00b2173c4bd078d053e211814e844f108c113402d85ce00b2213c51d145d0b5616a872287b7026c4174213813618c2051c21301450f2e28e893e878f107c3ab43bd8a2e1b020d9c09b03650ee62138544870b026c4e14383884a1b7a1a8c09b0c4d0d3604d858486970fb41a5434788c22812197c2670ca10bb64c7823e859f044c05480c8805300a434942c3832a125a150c2470d250a5e10780b6852b08343af41bf802e003c0df41e592fa14cc30841d5920618b43fb41cf83de05242af82150e4906061ec81ef029210b4446416983ce12420aac3171355050e12584c0816b044c05480b5102104b6027818c82431fc4118410b894e102a05ac5690191024e3f28810805b01540aa8045005a1bd2046c39909d901b636982650d5d015e1c1836101b900a634a82630d21009601280290dc613e415a80070fda1c5a014c025056a13e435280070e2e0a4c02b86fd03de00a43d0827f0d8a18d415e85c30aca25f43b8402989f20ad400380250e2e1a9414980570dfa07bc3ac877f0a32131404982bf145a039413285bf0b821e7405b87d50b6e1f8c25c8905088e114c1cc8431005201b40b4801b011a08544a8897e80db09442ce879e80af09f413d80930f4101463ea80ff038624e4280402982ba21aa012c2b509f2001c02b869300521c741498025056a13e4003805100ae00a438e82930d26047c38586610a3601b4359876904da051c09d87f5016e16fc2e185c5099e16dc07f85650c120a841ee80b511361c3a05ac0a10a4a085412a406d8a360394054839f0ff20a540904057852600a405a824700ae042c374806d04fe02dc0e786ae8217015c08f82930052014428d87f50b8617142b286090f9e02041ee806d016e073c096406d84ce0a5a02bc0b5048e0a4c01480510272146c355868f04ce042c13e80b70b7e1a4410a87d50292015c448806d0d4d02d60148293059e02dc0c081430586073c267851b0ec61e2c10a832f0eee1fd40ea85bf072a1f542db80ff08fe21e412a8501017a02d20c0c2cf016e0a4c01480510a360bb408f81cf0fea170c2e285650c121f3c04083dd025b04b428d87f50b7e03fc15085c30b1a16dc3ea84cf0ec61b2c0f2827b042a11fc0e1870304aa02f40c085e10d750bb616780b7052600a4028851b0d56085413e827f0d221a340f7814902321f5c35388290d510b3e149802904ce0a5c35540298052045e26281168053139415a84f9052600a208bc2930fcd014627c82b500a2045c28d8007059e1aac08f878b0ec60d1c05b84cf039e0a34365827b0e061fd42df85c50faa16dc07f860905420f743bb81d5042a11fc1298255017a069417641d5851a133c28d87f50b7e03fc280811f0b8a18241ee82a10b6e1f540e7878b0ec61a141ea89d906a20484050821503860754268434789f20ad40038051059e045c3558293052f0a5c191c2650d95045e14984f9056a045c191433b84f61c0a197c951103a0a820f2c51b03ea07b40f24081815a0202191c29300a200a600386ab0f1200a2167c2930e3a13143f38692822f13143f34051822e0144167832305261fb437180a9022609f437e81ef057a170c2b2818886470b3c028827f0d890b3e028811704ce02dc161c12d039f0e7c054828d039d08463f686ae825b09fc32b86b90d7e0b7413380b7051a133c08f851b058216fc2e287d50b6e03fc30482a10a020f7410a847f038602f443c825503aa04b40d280d90ade15c42b985270a9e01740568210852f0e7c05481cf823e146c49f821102431714304811f0a3604840e741e58a0a25540f284a512d10a5608f810903ea15944f842118b8617142b286090e76033a090c51b0776048419d860503ef1f0446041cf87aa0f742df85c10b8603fc3e085650f9e1414067837106460b3c0e741e5931e25520e7c301039d07462118296839f0d542f485e70b0614ec2668478834307bc31f4051822e001c38b81a10526009628d80510d660e7c054811f058217042e185c50aea1f042b2860901d600941b8405181ca09b43b480b7099e047c28d87110e16198416085bf0b8a1f542db80ff0c1208544a8847f038602f428083dd04aa21e40ea80d9034a1c3c2b8857300ba27642a74025804a01420d0c117000e1c5c08f851b0e2219840d086b3073e073c4be870e839f) (ReplayFast.packedGroup 6 0x147407440ed86e20e941ab830b080e0c12040c295041a167c46587d5008b012c022843e80af020402b86cb01da1cd40bf87a1023e0ad40e0842b0906168c24d837701e6145425784dd00c6105407d894e83831eac30f833a81db015c19140e793420af2040c0570fda1ba202bc0810d7e1b1428e80568103039c0bf8015056a099405b84cb0fce1d643bf867b0ee2085402781c10efa1e7c0768173018a22440fa81ed057616b42d885b313d2156429b889504a6222c040812b0fbd07062158483060e03cc24d8377095e137428a8415045a018c07dc1e3066e09ec10540ed802a132c3f382150cf61dfc3ac877d0f3e220c062889107320e940fa81ed0b5a1f542ac87e30b7e03b426884eb105a10ec10e40c5884205cc0278015031a245c2c4858b0b1a02f43ea87dd0f82170c44887b1057a12ac10b811b018a0db41b7832907320b943ef84770f7d03ce2158483136e0c1a074c01500ae0cfc1a181c081cf084400a8265016e132c3f380a58fda1b8a03ac7e909d5015e00a8025023e0e743f382c1094a126426485bf0b8217143ea85030c1208fc2ff857f017e0efa019c20f11b5008605d82ce802b009401080150f5e0a1c39b82670e3e083405787a3023e0a4414782950a8e169c2d285790fde1f24019844708d211843bc8705139e1ea2019c737036a1e3c34484f704da0e4c36688db01d203ac02b807501cd00860528033004209b431a402181f60a441478033004a06d4010407d90b211b442f4021850a144c14286370902176c14a85a7112a02bc0648235017a0834465809b0b3e1f5444786090fde15e43ee824d076e11cc1e0826d004224ac079839f0a82045c1e78057067e01f407340f381361af432c86bf01e61b22010c0af041a232c3cf877100960082019c01505720a1c01942b981f60a542d38895050a00543d085a1046a02f41068547023e1fbc2cf87dd05220a3c3c58685015e026c4958a010a220f04239848109061ddc4a787ab01e724b4025832107be14bc2e680f28407119c1d78856826f0bdc09b418986be0db209bc01705b503ee14380fa822f0e7c07440fb850a005401982b5016e144c28883c107861214240811701f602a41338322822f1c7433187170e1e1a1c038846706b209b407186b30da2092c36c88250e3103ee288848308e6144c10f80fb0fda047c13387770eda1eac3748373113605cc21084b70ac20f5c06140fb84ce1e82019c4d509c21cd200ac0250066005438f89f30f4503de1ac82030a6500ce143801505220a3c05b84e1050a00cc25284a301ee14742738717015e236a07bc4c9098e144c2888481090a03dc4f9867d07820f0c1168071064201cc4b140f7876e198c38886610e161c5c1ce857f0c0a1f8c47683c309e201c4195891080670054148828f016e138414280330a3a0ae428985110e2e19f4239848509061e7c1e1807100e6008633d877f0a5e173414a85a7112a167c3ee820d015e026c46580c9046a02f407984a707c2008431940f3881e102c17e82f48067005405b84e1050a0a3c1488033056a27cc14a877f0cfa1d6433d87bd0c82144c28884eb0902121422383c1078608b4038835900e6038c28d824b08f500ce38b811f0065038e0fd80b5886e125a00ac015014b0a1c05b4033873a1d443244015804a00cc1a1878f09c200543bf811f04ca1afc054852880670094019851d0aba005628e80250f460ae428e821f050a099413185130a22029400a809904b2034436280a9075203a42bb85650fda062437140a5843e029412c8099026e0dcc25b40a5871e038a036c3a5066100ce019811f0226045a02dc5930ae100ce03683a90152016c12680f70f8614a405a85c101f600cc16281f301e6029207bc06d075202a4196805b03e601b41d4824d0cf603cc05280f7016903ce0e683a90152191c2bd80e901d603cc0dd854b0ada015c2fb406d80da0b142e087e3011a171430480250a8a045a2aec4e10f4515161ce83670a0603ec3da406d80b607bc03640a5811a0294198c45309e101b612687ed00d9035e05680d6814b07bc19880a50fda196a198c7ed0dad045e13286c480b7045c19885c100b60734162433181521f0c13186fc80b7045c1d480a900b60cb616285c10f821f8c460881080b702d401983a901520cc432386410a7a15ec2f980cf01d60dc403d801d065a016a198c0b500660ea4054881109e223042fc853d0af6033c075807b003a0cc402d40b5816a128c4dc45298f8618141b3451b811a1cc441683a5089e13c2281c7e3011a1f0427684f111da2564263832b0a510236264808c85ab0b541fa421b8436068c43c43f188f20b541fa860d07e111be23783fe8927149c3148141045111e61cc896688bb00440048600887f08f411f817702ea1f7a1edc0d101d10cbe0e786fc82430ef40538120822f099413186b0804b0ad408b84bb004a157a0f2c113014e0f6a08bc7ed065e079415a81170527092c412411783ca0a4c08b84f908c22094133827d046602dc1288493004a1e4c37d87970a3610fa0f2c1e5065f117437041e58a06045c23c82b50aba15a408f851b065e02dc0f287150136157a0f2c1e5126e1512197c55d0ad2146c19745698f3a1e4c4e287168a07045c23c85030a3611743c945038ad2013c22e87950f26108c08f827d0a061bea2b4c45d0edd))))) (q (q (q (ReplayFast.packedGroup 6 0x4be28e87928257005407888af04d21b0a089c0150f32005437080f10f8a1ef432085c30eaa19dc3bd8793023e147442682c1050a0a1c42a80b700e6138428985110786121441b40f1802a12e2055c20f09960b042df85c10b6e1ee43f1825304aa1fac43f884f09d604ac21e809106fe02ac0ac409f8a3a0a1c46b87e5079500d642787f10fd500b601680150dc100b601a809f002a03c437d87ed002a044c26a877b0eaa1dbc38a84370982015c04d820d014e1e5c0d5812f0f2a27040a983d9083a00b2097c4d509f2029415d838907160e1c1bc828501760792016c59f0b4e00b446589bd0faa1f7444a804b05f610fc0648235079100d600a8799002a1bec04087ed006903c600a86c281cf02ec109409f802a1bec00a809f09aa09fc3bd87550dc21c5404d820d0102047c07380f10f2a27042cf85a70f7a1f5444a85c3057a07cc02b876f0f2e24b421f40f1802a26a421a84d510ba080c23083ad0a3e03c424081950921039e143826d016d029626a885c813f027c00a86fa813f020409780150f3200d6073851d023e0b042df87d5006a17043dc80150ef61d5438a8351117e027c05f814103e607ac05240e7802a1dec33b87550e2a039c04f412f802a046e3f686e081d3099405b409f8a3a047c42685c10f721f8c45f87c5110a05040a8809f0a4e14b44f284c90a761efc1d0882281cf0a4414781f310aa1fc445f81410149031626585ad0faa15643f185bf1009029645f815113b5024e0d88252810300543c9405f82ae1222022c39b072a0da416a4021886a20f200ac02500421d9c3c78689002a020438f809b015e0a5410683850b3e169c2d287bd017e1f543f787c90b860d340b687a3023e03a42a382bd0f5e010403d81e70306072c0da85350a5e017c37587790b0e10dc02281990f5a05e409c8339025e1ea445282e307ee0172040c025004200543d1811f01d21ebc3f6827d0dd61c140f782bd0b8615943bc8531114d008e03882af12e1008601080250046046c0fa81b500af10ac07d848310de03cc0c9849b08260cdc25a83e9026d008e011802100ae005415a842b01f6120c3f6849b01e6168c26184d509c213741bb87e70eee06ec4a78515024e0cdc0f180630415008e01080570226005421584830fda029424d877101e625f426e8565045a170c3c283368043015c08982b50042008c125882501021b9c3ba871b04862472040c01501021c3c3b981d50db5020604086d10e2e1b6438c4023804206ac02b80150046024c13e80c50eea1dcc36d81cf0ded031606286e70f4a1b643cf40c58226005406280e70152044c00a83d90db214e41a482e30d9e17e42fa85c70f9206e415e40e78dca1bfc027842102e607bc07340c58f3a0cbc3714093804a06d405480e5086220944cd846104660b6c20183ff0bf22164259853d07620b3c1e081868047008402b80a90226005406281650046053c04981bb93221ba20a7c0a90eb21dfc33d87a10f3a1b8c1d482e3029e17e41b841658ee203a43bb40c58f3e03a43d54023886200840d58057018a008a049c51d0125031621880570152044c00a84bd01d207dc37483471146013c21081730ac2039c3ea87dd03ce241c3d8402381521d643bf867b0f421df437183a9018a25f40f785630dfa1f0444f8164804306ac02b80a9022600543f681ed0376026c01082c30ee21d3c3b587750ee60e7c10683d11196008c2e085ad057a01ec21f42c3815202043d2879f0a7205de4098294810302a4089801501020e7c1e88563059e033c496804b01520e7c1e885ad052a08341a685a711b605d40bb87ef05a61f7c4f687828103026c3ac877f0101008601281b5086e1f4c02b80a901ca266c15d839307820d8c1e883790ac600820ddc0250fda07b40da84370fa605fc0d580570152044c07280150cc21c44387871b0e2e12f41cf81f705761c641ec8539083a17bc2fc85f50fba171c29e857b0f920af416780cf01d6227433280bf009606ec02f42bb93360ec410ec46110b20cd4161840283ef0f041b1821d06f2150405d82ba83db015c0fb81ed13e61dc404d80a9022600541d489f307a21d643bf879f041a16b402288ca83ef1c5c074871c81270ea4160809303ee170216dc99b08c2100c1c9889e85772054167421d802a0d74255837901760baa049c093058108463c6879c81db10c4237405781da026c00a80570d721afc10682950b3e1f541a686bd02da03ec36286c9008a151a02bc0ed00ae084415a8025036a08941d683af04da019c240845904390ae61cd82e8842303b402b8025036a0ad411280df84da215c101845900ce126c1b183c10722121428980df056503b602b80ed0d66080c01281b5056a09b410883ad09ea019c240821d92d6144408180630566076c5084211804a06d442b84590d0e126c24181ab00770d8c1e0803a81db03b431a802500ae06d43f686af04ce0b7435a861f01e61b22076c27f00af015c07681f58e3a07b63d0809b0ec61e2c00a820d052a151c2cf87d5069a05b43bb80fb008a1eaa0e0c139028a233c38040ed80ae03b408dc01501d21c5c14a859f0faa0d340b680fb8856120c20c841506ee22f2076c01501d21dc438b877d0f3e1d643bf867b015e08341c28295017e02f42cf85a70faa155c3f78045069a232c0ba8177023618cc17280ec81d3) (ReplayFast.packedGroup 6 0x20943d2412d8db21dd2094c39f109503d6276854309d50226439808881e70454225408d82e6154a036c88500da02342ef40cf819e13fa077c4cf04aa21e406980d50d35037e2158483090d033e228856a811f0564013829d08fe070c43c8501011e04a40d34083852e08a2029c015005a1e6a026c2df060900ee3f78370800f1d0c0418747009a1c2434b80070daa1cf4027874500a600ec077842b0e9202561ec82e3084610b44454083809a1c2400386d50e7a10c43a1803b0e890136112800704960132003c0070e790086025811d0199001e02684370d2e091c38487430e8a06d405784f90042001c14a85a70fde020c45289ed0726037c35b40838e8602bc3a381bd10ba087416d809502c60bc2010c04d086e091c38481b509f21a5c3a180af0e8a0834334873f0e721d2c1ce80830e8e00843788995052a0f4406084a3094e0d7c2cf85a70f7a16b43f7864106e207dc27782df0656111c226853b0372217c3df85bb02721d240ba8131033e06cc222834d017e0a9a041c04d0e8a1d0c3a5839d048e1c2434b80af02ee2292026c7d30e7a21bc3a486d50cd21cfc26084310e8e1a5c3a18745009a03bc029c73d00a604b401d80f50e11014e39e84310e8e271436c870904f61ada026c04f111601142c5403b8d2e04b40bf86690e7e00ec3a386d90d6e011413d80ee808b108c22a88410f82011201dc697009e04b43f1803b0e92020c02985d90a7a1604298804d0285020e09386f10d2e05fc04180f306721c843a684710e96145c06740f582fe19a439f8739044e073a041c8410f8205fc334873f043e020c3a380f508461154022c1d1091602840224083801a0f8c11c4053809e04b43f187c100761d240bf84af0982092c0ae874d00a6136c132874b077a1ada029c74d009e1cfc39c872102860e7c29881150db207dc2b085670e8e1f5409387b70de207c4029808282bb05fc24185a30f020bcc1bb85970a2a1d1c0f182ff02ba05ea0a1c74d09860c943a58133873a145c276412d80761d240bf85ad0ac6162c2e8864d025a1d3423881430e121cf402785310d6e04cc25784c304ca1c840e1829d02da105419284730e9604ee28b850082671adc01d8749026611cc192874b098a145c280829d04ca1c82099c73d02fe04cc00684190e8e05b421181c302ca062a099c2f306ea165c3a383e3096e105410f816d03861c82096c03b0e92162c0bf84830b460ddc39e804f0a1e013639e803b0e92120c0bf84af09ba137c3c0864b02da0cdc0f381d90fa20bfc3a38423031900ee0e987090d2e1cf43a18745007612ac10a8721009a158c298812c809b1f042a0812c8077074c384874500761a5c39e874302e61cfc39c85ad0ac6162c448853101ae073435b898903c900ee0e987090d2e1cf43a284c10e86013420281ab0f8200ec192839f01521b641b882df046606ea01dc7e30f821d1434b8743080a19cc3a5839d143e07b427684ef0a2e111c3a6803b027611e40fa813280771d2c19084530c961bc426f803b04f60c5209dc7c1073a07dc027842102e619a439f873907be04ec21c844d08161bc4310827b0a7a14c435b413b884204ec3df830f027e07420fbc0ad074d07d63e0835f08f21c9c256413b82e6160c1ef87bf0c4a19b409d85890a9a1f740cf847d081507b625184cb0a821c84096c2650d6d01360b98697009a1374271844108861d3439084910386079c2d885370e7a035e210812c809b074c384804d08b213dc13f831c809b074c384874b09821d1439e874304660e74210804d0e8e035c35b827b04ca1bc439084cb1305079613d86f083a71cf40bf87430d2e27140e7c7470862050e1128142839722ec2d287c90a6e108c0a683d9081a222c17d83f483771d1c0de8431080506e61ce8403088e1a5c3e289950f7a128c48c41b5851a1d320d8c5a90529065621888ce81af1a5c3f686d50db21cf2067c6690e72033c14e8215098a0e74482863b0c821f542db80ff0be625440ef889104aa094c10d850111c6287c1c081a50a4a035c2ee41658e4203d613180ee819f04541d480a90e7e1ce40b2860507aa203406785f90be615ec320811701d60ef404684ed01ea0c9c26387fc819f02a41d4837102ca045430283a90ac602a41ea873d0602033a0b2c7c10fc624820adc145041a05cc47d822881db046416240958e8602bc1c983d10ac6056c0768095017626c435b415b800e08941d786b70016056a003c09b115a135400340ed8e8602bc112894b09ee0e4c1e885630e7a02540058164812b252c27b809507ca03b20b2c743015e1adc1d881151136065436a415b822a1d0c27b816507260f442b180c90176226c36a866b086a056c4e683fd080612d409c816311720c4c2d3809d0af20f6a0cac38d071210d40ad83fd080612d40b1809d0bd5060e01281798f3600543564165815e1d0a03dc07b0c29056614f825303a614020abc20d11cd053e0bf802c81df1d1c37881490da9038607780e0825f0d14315847c82570a3c0f582be81570d642318496805b0054370802d01560a0415a8469086e09ac42b885b00c70cd41d882f900c60e2a089c5c30afa0c22010c1ff086e057c28c846507060f9c24b8a1d010e01940be802081e3117c3d940ab802a044c3cc86e10eaa19dc3bd802d035e03c4097812b016e0a1c055811f0f25)) (q (ReplayFast.packedGroup 6 0x1e4c3b880af1136011c1be85fd0bfe149c2a782e500ee14aa0cbc16d101208a4405879d02721b8c21a81510e8a09240cb4091841a1bf42d687b910161b8c048874502a30204352409181221cbc2d687b9041a08ac12f86c5014e1a920a0c1f70a21024602a86fd041a16b43dc822b045205040a887e30ab21dfc3ac867b0996094c12a81b7034a0244277852d06fe17941d2879283b71a940ed879d0f2600544cf8744848708543868988845b097c05b41db845a076c3c980150e8a0154117827104de1b1437e83a9019d08be265825b016d08b63c980150e8a089e122828c83b71b8c3c980150e8a09143e941b38752260a040c025029e1e8a02ac6a500aa02043a2405580aa1c5c13987a0822307dc28741038a22143c24885cb020601ac0ed82b280ab1e4c02a80150d4901563d086a50f2601543d188ad015e1d1413082770f8a02dc37e859f0b4a1f542db85370222092416386e30a261c341e086e3041a1e4c3ac877f0ee208444c4824303c601f411641118e8a09e436282770dfa1dc408881b303a101563c980550d4a1dc4088c0af0f3a1d1410881fb083a0f641718261016e083c13b83eb109101563a281fd0f2604443a287710d4a09dc13c84f50dfa1b140d981e500a9044642e874504c202dc25784d909ae08b413b846d04f21bf436280558d4a1dc4107874502ea1b8c0a280b1045e169c44a859f0faa16943ac877f009e06cc08881e307fa1edc16f80550a5507f613080b683f7092411341b3814e1d140ba86e3028a0ecc02789868097012c463411d884205cc027820d01361f14465859f0b4a04743ee853713a2199406b418b82e60f64106809b015e06cc45c840d11fa02fc2cf85a505ea1f7429b85cd0cca1854024852e801300240c540238012008a071c00901c504960048124839f00240fd407180120b5a035c009055d01a600482d080c300240fe403f801201c201ec1e503c6100201cc0150bad006e24282ab0a2900461d480b1002208bc2d387bd0fde1904009c8c109dd004625284ab1169002601c8013001200443008009002600442e4803d104a004c008800900c201ac0348837002a17ac00d85d3063e271436c81cf0bc500f60098011001201840358069106e00542f585c9048a178c01e85d3138a0c7a01ec0110012004c030806b00d220dc00a85eb048a178c2e4803f001a004c0048011063e013c030806b00d220dc05780150bd600f43058277130a16f201ec0130012004418f806100d601a441b801b073a037c09c8145007a16f206fc88b0eca162a01ec009007a0bc40ca40d581be0352148c78101a903ee07d80d480fb01f406a405780ae0352028c05101a90a3e19c80d4801b003406a402f805e0352146c86f01a90a26202834884af10143a9425191c20352093c12701a9077620281dc849f0c1c06a424790be0352121c3b901a908e62ed80d484670fe406a422791ba0352063c0c701a9087e2d180d482ab10140aa421d92160352105c25101a9080e21780d482fb10140be41f9882a03520fbc48301a907d620880d483db0fa406a41e587c603520f0c40503c106ae20281aa83c7109406a41d3885603520e8c82901a900f6338806100d601a441b865500260024008801b007a0054335803908c619740e98680839f09c42ea41bb85521384288403d837600e432e803d0ce100e60098009002200e40e785eb004a1a2a01ec41b007e00f421084230d06267434041bb80d601a4030883703a21a2c012866b00721974009803f007a06ec341842b082e0f8c4378681048a117433189c50ce106ee0e8868b004a19ac18b806b080a078433881bb0cc6078c057865483c700e432e817303960794127868083770744008801300121a2c01286710cd6091400d81bb007219740f1865483a3004c00480110036074433881cf0cba00fc2d180d502e6018422e85d703c61a0441282450cc6083405781e5143a04e447c81bc83cb08340f382010cbe051447e41e38026002400881d38db227142ea82710cc507460098011001217ac035806900c2117400a8836839f004c004801102fe00e42f5802d0ca900e621b803d0072092441941c1841a02c446d4189873206220dec04f123506ee4128680837307e44ff41b587520f4206ac0d50f3d069e46a87c482cb0e74427415d85160a24389884e825b017c2ef40d58eea035438d8165034e1b9c0a681b50e66083c09686c90452169c44a815c825b04b43a481b904f21eaa0dcc79701aa1c6c0da8733041e05940d386e7029a04b43a484cb073a08a43de864109de114413a8700836b04b43a4825f025a1d24364826104ba1eac380816508a20e8c06a871b034e1b9c0a68349118a128440541a7825a20043a4418b85a20ada0b2c7a5025a1d2406a871b01361e1c3b081650d921e5c13c87ab073a1aa405780c107a216b42b1858b08621304124820d0f8a265437385a70f7a128c1af81090fde19043ba837109de013c0fb82df05c2257c4aa818b0c06061413a81cd0e0211344ab419f841e095a0b2c1650f49062e06a81c10e3505963ba812d0e9205943738175849220920b2c0d50e361e5c058839f07a2158c0aec9cb0d51050e027844a825b04b43cb40d58f2e03543a4812d802a1aa206ac2450259025e3ea81df0a6a149c06a8096825b1aa413886c90f3e1e5c3e986e7025a) (q (ReplayFast.packedGroup 6 0x92437086a301361d543b7804f001a059c17986fb028a08a4283859f0b4e1ef41cb83a101fe155c32084eb110a111c0eb8247078a0132090c03b02821e6c28b818b0082083412486e10d4605342ad812112da1bea020c28d03621a8c0c581410f360104370829d05461cb412f86c3115e074410687550766167c2d287d50a6e067614f876e80830a140c581410f36081421b82cd020a1a8c106829d0e5a097c13086c30f3222bc4658041033a00ec09c8120836306c440086e083631a8c0c5876f104a1e540a68197836a240a0c5c1410f361c54122828d032e106c21b84310dc21e541ec818b0e5a133c13782730df61e643218517007504060b98215025a040411e418b84b61c520a0c18b0282065e40c8714828320043708141032e11cc0fb81250f2a0b1c4124197828201a4104818b0ede0cdc40084c1032e035424d837712d6147a0a0c18b0282137c26e851f0362145419b83c300c106c60d8824303ed05060d881410487065c3b741b1831613020cbc2490dc21a8c0c582450e2a065c3ca81b10075074612e86fa8217091438a82490dc21a8c08580f3125106c60278755130a1bec0b383d7023a029c4b64197809e10840b986150b161ee43fb418b897e1a8c0e984370dc21dbc218879503161bec0cb804f02920f6420d825702e6222c2c487d50fba102c4a28473042a06ec39641a582861b0a0cbc75509c21354396879909fe183c30c87d50b6e1604121418b88621e543b784370dc2074c10082750d8609bc38a814d031604140a186a283170b3414281d482d7132c3f9416188ae118c28f415f80aa0a3a02ec3fd07fe0b7c09c85b906e1015627284af0986136c26b84d9115a06c409c8461004a02dc02a815f02c205d421a819702d61d0c39c86f107fa083c19082df04521a5c141859f0b4e0a741c280af01ca16dc3f780bf04a6095444c8371034a0d7c40382c30ae6017202ac8ad004a001c4cf88ad004a001c13b81b109ae136407c818b08c21354257815503a2078c1fe83330596125a008c01100a9090e0088242823b004408e41518022054207ac01101e9025e008809682bb00440ae406d802201b2077c01101dd01160088044858700441d542c180220fc215ec0110a750aee0088318856f00444fb41c98022072202ec01100b90ace0088602855f00444ae405980220162155c01113c50a9e008849e853f00444c442918022152211ac01109a503f600880fc8457004417742278022250a108c0111059080e008852e83b700442a541d9802219e20e2c0110a6906f600887de81a70a7443f80b1073e167c2d3821301821f542db88950fde070c12a89cb06e205bc06982e510f906de10a829d02e620d20dac101025906c625784f31055066605d8384832f05d4384418b915a009400341858d861d7c346416b804a192a085c14504ee1bea07cc01902d5024634880150de10046008877b01221e2c1a0833f0982106c08587830ed60b8c18185d100761f041ce858f01f2074a085c8250023004438882450e7e042c34f4091830a0244388869f0ef60054139873e830b06143c7805789aa015a0c2c0110e220094113873e82b3004443b4151883e062a040c1e3010104d62678158825b10840de412388662422008c69f02461a7c3bd801103621762008c091025a1b7434f876b0ef627143c1803b03c60794057804f06820cfc18282df080208cc12381390f16111c1ce801111ca08b435f412d8122080c260869f02fe092439f8025005a1e3a092c7f70eb60b9a091c73f021700543bd40918ef6024436e809b0ed603e43c1869f002a05d439f40f9868a0d0419f83d9083a0b8c492409186820cfc04d876b08421a7c02783090b9e17643ee85a9012212a43af409186820d1420440898306001a028c29d00a10156096830e808f0f640a68421137d00ee02381af00761e4c352801512f61d1201dc0910f261a9401d80f90862084201dc12300761e4c0588055036a18743528047002a1d14100809b01f21b8c0928465092208340b9847302160222092c79301f20842091c7930d4a00543a280f9008e074c092821080771e4c058805507521a9400a874501f21b8c023841b024604943ce814d046200442d383ef007504960f28166824703e437184210ee103e60a888010e8903864ba8008810b021404381c5026a0662047c20f0996026c42780350a0e18ec3ea85b701fe023a023c0470123076c38b408180ee079410e83ff03b21f42023c6fd0102011a044c0b10752236a040c6a50102024435286e30f2602bc00a805511e2169429b85a70fde22540a2877f0eb219ec3b8891d009e03840c480cb046a06140f881e90a5e048c29d801081031e743528055050a11440a9808104221e4a040c055010210dc3a28249040a0b340828793015e004445886c5008202240924091810205d43a2407783c60794148404781220d340b6820d008e00943d181510dc622440fb81d303f2079403b40478dfa0834048834d032e16943e480550e8a011c3ce845102a603e40db83f30ee106de0fd874481f31bf404880470dc601de11286a50ad21dc2023c20d069a065c2d285a70fde22542cf80ff02da05d437181451122078c0f281f9008e07dc3d14047841a22440f1834d02da07940fc847302de05c404d823f00aa1dfc3ac867b098a142407c86a5017a) (ReplayFast.packedGroup 6 0x1c3c05b802b0e3e1c2c33080210ac600340228149005e09ac38e839d00f90036330870b00561c7c38787170042159430385670aa214dc2b187e30ac21f74027817f0e3210c405383530096108400682f3060a0b7c1238233088e1c742628517073a13a2025c17f00960bcc006831102e6203c06b84fd09f601fa053c7190cc21c2c015871f0e1e1c5c01085630f82158407f80b7004a1c2409280a705ca286407e40a78cc21c2c015871f016e1c5c38780210ac203fc38c81250ac61f042b280250e12036c0538361118603f6130871c81b712ec11f823b055e049c10c821702e203f42a0892b0a4e15bc06d4125897602b405080a7047e08ec18884a502da0acc09283bb13ad029e25d82a5044e0acc4f34021809e12ec01080cb12be02b405082b3047605d4120407d88460b8c3e0884108aa029c1b5402b8056209438c870f00fa1a4c0c08716831b018424682d882972004368407d8d261c5403e870900562094387828d0e3200ec3e9814a805700ac03e8708810305cc210888b031a04e40f78195005d01f638a80150d2500ae40086d10e2e01f438c802b03ee020424d846308ae1a1a015c8010da21a4c38b819d0e2a0e7403e87190e1e12fc0d584bd02e606c40da846308ae00ac1da86f9016e0f0441f41b585be05cc25e870f009e1c540da8707042a024407084af09620ffc2378139022604b4285858906f21f5447f4091897a108410485cb092e11cc1a789770616129c04885ce836b138415481bb1436144c2408009078208dc37c41b1910206c405b84e10552286c2898009078208240558686836322040b984bd0842085401583fd08060f5c2578139025a26d42c4402b842a132c22384630d0e137c1e084ef0a2618ec142802a80fb1c3c25f817f00fa07dc1278377093625ac28a868705920cda03ec693033a04bc03e871483430804017419d8e3a06740d08716835b013c04a41a183021c3a0cec719129210c40528715002a1c2416382cb04f20e2c24b83350761060638e866103021b440278715002a1c2413b802f029201142e8859705e603540a386170fde27b413c86b2830320040a7870882ef0b8c0c040f781ee00ba0bac98f044d052e368812f0db225e209ec277005d037e06381f70922018408140c387ce088425b40a7894e0d841e382c0812305cc061403d874a17ea017c6910df60054017819d0d9d00be37d869101221bb4057803b005e1c0c1ce86f7009e271437f8431014e286446082df007a04e406f88b9048e1ef42238918807b1a4404886ed0df600ec01787030dee271437f80af014e286416f839d06da129c379811d0079029e34886fb012205dc37640918fda1b3c37d8091048a209437b86ff0d220244112803b00fb1b644a3402f805e024437d402f80fa200401786cf0dfe1a4437b89c50df500be0ba802f00fb09cc376402f84f21ac436784310d22029c02a803b0de61bdc4e585610ace1f5429b8551027a01f4017413d809e083404d83ed084205cc481888b1392035c0e68139027a052c0de89c70e5623d20cec8010de103be10a80ee82f3054c42441698b4e16943f787c90e5105861708210828f0f6420e81ac81df086c0774141856e07cc0f581c4825f052427f88a90259049e4c782ed047a02f40b78522824b078c0f281f88243026c464411b82f222aa036c49300d901ee3cd807b0e5a138403a87150f36049429081d480f7107c03a8715029a19dc10781250fee07540b9861b0872169414d82990a6e04bc03d888c82270ff4199848e80eb01d401d410b857a282a03ac76f02361e6409387430216044c03a86fb134e1b8435181ef02e60c6c2f880d68237049c3a1810b00ea1bec13f82670d861cb401d81190c3e046a085c1270e86042c0908112824f08940c5412183ee048424d8160824307dc08981e503c6091c247833308dd044e020874300ea1bec3f686e10d46044c3ca876f009e06842c5884109fe1e6420f81ef1142099c396411380821d0c012879b0fda074c127803b0dc21e5403a86fb00ae0ddc3cc811109861332078c28b132d01d603a844704c61cb40208743004a1e6c13e87ed0f321b8410a828701e2049c0e981f7043e1e5424782f300761a8c1a7876f0ff6108c027811281e31fb437086a300821d0c44887d50b7e1fec01d4075844a0484078822500ea1e6c012812080eb089409082630e5a0a1c10a807504fa1e6426587ed0dc213ac31d86470faa171c44882bf03a607dc0b4407580ea11a43cc407584c61cb401d80410e860a1c265851d00ea047c351412183161d0a085c0250f3503c613e87990a3a00ea026c173009e04b406b866d028e07a40f881bc808305043cd818b0082092435186e1041a0134078859f0b4a1f5429b859d12061cb415181d10eaa0672078c041097e013412486e1031605040858139028a053437d8795040203c40b388cf08ca26ec248833303c2019417c410b917e062a026c03b02821e6c02684cf03a6062c020820d04921b8408587990a2e048437d81450452156c2cf879503ca0142090c517053a133c10686770eaa06bc04783a3072e0e84090859f0f7a1f542db864108fe0a9c3dd4121841a08a43fb81390f2a1194105410b8ede010412486e10d46013c085404d8e5a01341308798809b04843ca81e5007605043cd8517098a062c02081d3041a)))) (q (q (ReplayFast.packedGroup 6 0x21602080af0db622ec01b859f01aa07dc07d87d502da0d341bb8972806f02bc20680370109012e020803f009600ac03f828d07b20a2404180110cde1b6c042c14d02a10046057820d138a0b8c32d86d701461f1442485a702d223cc3f78449089e062400840838d1e244c34e81cb028e02c430c868d0b52097c041407f8056010403f868f0d560a3413c869d0d1a02c40e5407f805601040578191051a04f40a9808500e7051c3e588b88097010401d828d04e2012a026c28900de08bc1ce80cf13061b6a025c28900de09cc039804b0d1a1a7402686aa80e709cc03786e90db61abc026c22f0365012e139806f029206b43bb804b045e033a01fc75d0d4e2004372803f005601bc122825b051a130405b827108361dcc363804f097a05cc10a8041007602a403f8530807f2004372804d007e1e9c11c813d11e61dcc515820d0d4e23e4096403f809a245404986a1013e06ac0398a2b0082200437286a7009a0834043803f097e1dcc166804f020a234201fc09910021b9404f8173041a1a9c04d80d1007e1dcc07083c3009e12c40c389c8813f07dc0e9833680e7013448a88010d4e01cc25f80930d4203dc19b808703ed024e1e0890c810f1b9410688f31016169429b812d0ee501ce515804110021b94353875d051a00ec4ca84a7023a1dca026c04d10021b92026c02703ee074c19b849b0d4213740f68250804f0aa405b8215050a22442d687b9004e09140264027855202dc10a8285112216b43dc8027009b00ac51587ea804f0aa405b8215050a1a9c44885b3112a16c429b8173097a01a4039867f0eba01bc26087730836013c08080d7009a032c33680cd004e07a401d80410142149c08681c4810b1a7433781510db502062318337092e12141ac803e8073006401c406f810201ba001c0030f290076355801d0d1901be03a8007002a01bc3558093016e021c00a803b013e1a3201cc017001e00e4300400380061d1a002c1af000900be042802e81b706bc07c40d1837200ba061c26b005d02b6091802e814f216c01740a5850200ba04ec45b005d0266235802e812b11a4017409384c600ba048c1ff005d0236134802e810f09ec017408184de00ba03fc567139214dc026407d840617b2037c27d005d016628e81648053083c0bc402583c6118c089401f88ca00ba00ec6970d46007c347851d07461fb400e800d0946055a00fc6a30d3a1a5c28e83a30232194c34c801f115e288446a891f0b82181416286ef0795007e01286ad013e00a404f80b709c210c428e83a3023207bc07684270b82170c2e2844711da163430480df05be0f541808080803b269c0e0800c80171a34133800b003a098434b401d8d460294133800d01620e4c1358055056a00740e083d306ba169c06185790fde00ec1b8811905be045c0688461020601742018099096a058c12c8601050a039c04e401d856a1304133824a800b060c01284350fc20154230899b02060a0c24087cc8007005435340018a3a27840a281ef000a00740008599000621fa002c51d0255000601881ef0a3a0b1408789e1057e03b40a2801d03b607142cc859500020014314822900071ef43208002803b05142d288be8007147415f82c5021e00c40ed859500020aec07688850006001407a84c902160aaa002c1db0b2a001418680590351000e28e809b10fe132c107850502b90006018851d0006000400f801d046216943de85990c8206a4442815c80a302bc4e5839f0ac61f043b2837102720b7c1a5840280971dbc1ce8776808b125419b82f903360194043886302f90086016868e801b1984015871f004a1c24387800d0e32012c0fd86d10d26013c38a803b0db2014405f806f00fa0084022407d85c612ec21185ad0ba2070c0ef8597138e0232037c02b0e3e0094384804b03f61b4438a870f001a1c64349803b0db208b4359405180561c7c0128709009607ec36887150e1e003438c869300761b64359870b0cc208b4027847f0cea16b42d880ad014201142a8813f00de165a025c693007600ac38f80250e12003438c870f10021c5436886d9009e0254010c149128d0036015871f004a1c2440086930da21c5c015871f004a1c24218870f0e161c54010805100fa02dc02583d700fe00340488591112a14c412f86b281231084027888b009a04e4467802e80ff10c4440802b0e3e05cc3878421009e1c5c25d870b0cc216c42d985370aa2155444a888b01ae206c4af813903ce19942398475119e125419b802f069e1a1c0f8830b06f6058203ec1730976133c10a829d0b3a04042d685b10272156429b88cf01ae024c01740518da200ac38f80250e1200840b9870f08421c540278717097610c416f8051099e0a742ce85b10b6616bc29b8551112a193c06b830b0a62079c1a786b3092a09e4239813b0e39014616f80210e2a1c3c368804f0e2e00ac38f80250e1210c405b804b07ca0fec0ee826106661c7417c839d0121012e38786d10042108438a802b0e3e0094384871708620fb4385816702aa00bc237844712921c742628517073a13a431d86470faa1604026800c80431c5438786d100561c7c38b843103ca057c38e8021016e012c323853d0a621acc015871f004a097c384404b80561c7c0af871d098a1c5409987168043145c26788f700a218ea006c02b0e3e0094384814b0e2e) (ReplayFast.packedGroup 6 0x260008182800b09cc0064003845a1b1a000c00909f2006c00f80010dc2001403d8002800b0024000801f00ea0a4a000c009000e00ec002803f073a007c00a868f003600642108021000200ac28e800b004e13c405b84510006099400e400b8012001c01d8005007e0e7400f80150d1e006c00c84210042000401581ef0a3a191c2e380ed0d1a0114074400183de14740a2800b10da191c2e38581000100860048007000a00fc00f80150d1e1a64329803b0a3a0064037802b02b20a4c001401f803606ac00480070076001401f851d00321fb40a7802b0ca61a64351839d018200844b5801f09c2144c14282b100d6073c0d388af01661a3401180b5088e259427880030c76118c3ea803906a202ec1114023841a026c1ac8039044602ec046823f0b5a1ee43f1806c803f00844b587ed00560024003814f0d46001400c803b007e0e7406086990ca610dc00d851d016e132c1078059006a18ec3238645016616dc2e385a90c1203c443f81390046024400f80b5069e00bc1ea82f903920ccc15b80ad00be000a00fc447003e259400140238a3a03c402640218012001c0a78005007e00ec351839d086e14741db83c30042073c05b80590c8a18241e6834f016a1254240802480430084240802509c2002400383c1078600e4011835901c500960028009000e053c351801b007600fc28e8019088e2594001846300cd00862708009000e001401f803b029e1a8c00c8437003614740818511088e0ac44b281cf00060cdc22b849b0071006e00480070076001401f851d03ee074c00d84e10206031c0888447076e00840a781cf0d4612541ce834f0c7a13c2010c01b09c204441bb821e803707dc00480070076001401f851d016e0a3407d849b0036087c125837703ea01bc4b5804b004a00e200dc0b7001200ec10a8007050e03ec0b681f709360a340e98005007e14740a782a103260d3404f8491018a027401c400b828a07bc11485a50f7a14dc2e180018002063a002c005016e09b402b80090016000c1ec80070032107400280b7018600b400d87ed00ea05dc010402d8012002c0018057000e006400280b7018600ec3e982670056054c01080470d461b0c08f8142803700ac0a9801b005a26fc351400b8012001c00c8005016e030c01d84f90862099c015826d0016014c08f8015028a0692002c03b0012001c143821500ae00143f6806f00ea0054010827f00c1001602b8009000e0a1c126802b000a1a8c0a7802d049607540314067878200e2002c0090056001c00c80050042092c0238063904a000a002c009000e006421b8005012a029c42b80a500c5001600a80050006054c20e82e307b226f2030c9a50fb501362498140808b1474022404b8042000c22887bb0c8e171c022c28710d100fe35580150f31009e35580590d45006e0bf824a80331a7400a876e802310c421b86e4801f1f4c3474009801e002426184d5100200440378245133e0a343b986db0eee033c01d87770746005e13886bc802300ec015800909c202dc26f84dd10021354257800f0db606fc3bb83210d3a01041ce874f0cde026c0578295132a0f440b585a706be16b42b184470fde077c4a881091432084416f844913461dca004c00904120382004c00f100605fc00488250095002600881f7035605fc2408975001e091434e802b02e60024025804108620a542cf87d5024202ec11180ab037d004628882ad00c2003c00886db049210dc022828c80231444156806102fe004400d804a802306ec008802b0a220ab40308285016e240c2d687b9002e10c42488893003d005e28882ad00c205fc02540118a220ab403087ed133e012a007c03b00221354007802b048a1304146899f0fda005c020804d007e1b94013818c802f1aac007802b00de267c3d387ed0dd20524122828d035a0102008c00f0056267c3f680110a220ab4030804a8023003c01582450982267c3f6848d0095003e008807f007e10c40078463092e0d6419983fd095e0382007c01100fe00fc2188073049208940338481003212bc26f833d0102003c00b8071003e0ff200cc0670902004403f803f086201cc124822500d204dc0078017003212d403883fd0802036c00f406980e60b1c1e0851280cf01cc124807f002200fc00d8069086208940dd849108ae007c0a2807701020f040334081895e137c19e800f002e036c038840080ef1454287828509be065c1b2401b81aa07dc03b809f06ee143c00d833d02f501a6008807f007e10c4039824900d207dc10e809f08ae126c499406980e60924347801100fe00fc21881ab01060a14034808112d6021c24b83590109021e040896b050a1a3c23180859266088c0cc8040810310c4286849108ae0202041c0730492004403f803f0862245404089150a26284c26f893308c6125c19983fc81030f0c1e08081126501fe165807380222094146803f040a1b942108825007e081437281a103ce056c1464011802220041f682cb0095004640083ed044a0a3402083d9051201fc0088082809701cc34e80730d1e012c122802b007e010421182e3010607dc0e9821d013e06ec24d844706ca02dc103809d0f96224a039c04b048a00ac01f8041015e02144e2808707b210740088191027a054c039408783ee074c10e809f0376126c49980b70076027422c8a0f0dd1)) (q (ReplayFast.packedGroup 5 0x1040008003007609140068007001203944c98005049206443bb800f00a1002635686ab041a131428b88e6800f000c122800d115e010401d839f000a000400386ad0ca61a64106813d028a0ecc2d387ef0d3a230406981fc800f000c122800d115e01040038261007604541cf800500060914006809b049202dc14b892f006623442cf85a7094e00c402180490af2041c004813d11e6068c0b7813080130b4c04b4007807604540208003048a0034457839f000a00041f68431027a1184007814507660984165876501e601742cf85a7016e12442b18031008601240f2835b0af21fbc06481c7020e1d0411581d90889001600182490002001421880070dd2118402a84f70596125c248833505f201941ad846e800f00ec001824900021bac28b868f048a0052002c0410006091400682490dca00ec36d80050dd2001c2d387ef0a7e24c2003c00304921a3c12282950019001600182490d1e0914006803b0002022c37540038076000c0048007104a1a9c02086990ca6001400b84c50016145c40082910d1d000e004800700820a340028003002e00ec28b84c500160e74008800d00de11443094011873a145c05788a50be619044824003851a000c00884c08007005c002803b0a2e002c0048007104a01041ce80030ccd005e26080050012001c0208001104a1ea4356800b086e074c37589c5001a04bc037400b904e00043bc80050076145c34e8009000e002c00ac00d11b20102005c0050012001c34e80010ef200ec00b800b0746045428b84c509da191c32086450af617cc304804101520ae450f836702520f7408b80eb077601e41aa805b01b9002e1d181150a2e19bc46b863b0c8e190432285b701fe15ec2f986090082150405482b9025212ac24e810701d601e41aa813500f9001601d8005104a002c3e986e48017001400a88250012001c020828d00161dcc35382790d8e098405b859d0b5614c2001c6a70012001c29e85b50a6216740014015800a20943d3400f828a02e2002c005001201040034005802a00143e986e8800b00240038015001e00140048007027a02bc14683d90012001c0a984c10fa6106c36d82e3028e00a430b80b70fde097c4f686ae801f003c00ac009000e00543558279051a04f434681490d3a1a8c0a386170fde09cc29f800c802b002c0048007002a1ddc00c82790d790066146841f0012001c020874f0cde00dc006806f04ce052405b859d036e0a742d681f10ab211540774015802a003403781490012001c14681ad031500560048007138a0102005c009000e000435687af104a1f4c08d87a90dd604f43668779009e052413980f30019) (q (ReplayFast.packedGroup 3 0x2c35686530d3209e4355839d0a2e023c0a28506801702dc004803b0006091400680050082001c106809b015e0a542cf85a70faa16dc44a87ef111e077c4a8810912561d040ed82030ada08d4005829d08fe095405e80d8801700ec05782950b4e1fbc495809b0b3e1f544a887bd0c8216dc000811b0f5e0e744ca8013100e00f40cf843d0851002600080030076091400680050082001c10686cd099e0a7434680af0cae026c0c282130b3e169c05e80bf0faa16dc44a87ef03be0954084892b01b215b40ed400780060914006820d007600040018245001a01040038009022a22bc002800b0116232c02787788017) (ReplayFast.packedGroup 1 0x20224000800700121b3434680050076000c122800d0082098404586ca8013097c002c0010076000c122800d000a010410680b70012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h30 h43 h58 h91 h94 h107 h108 h120 h122 h123 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z1223 120),(R Z2591 u122 122),Z3756⟩,⟨(R u7 Z344 7),(R u94 Z1546 94),(R u120 Z2834 120),Z3928⟩,⟨(R u71 Z746 71),Z1831,Z3233,Z4012⟩,⟨Z974,(R u37 Z2291 37),Z3477,(R Z4119 u112 112)⟩⟩,⟨⟨(R u1 Z38 1),(R u121 Z1279 121),Z2657,Z3792⟩,⟨Z444,Z1569,(R u57 Z2923 57),(R Z3950 u76 76)⟩,⟨Z778,Z1905,Z3318,Z4050⟩,⟨Z1025,Z2343,Z3564,(R Z4151 u112 112)⟩⟩,⟨⟨Z141,(R (R u27 Z1365 27) u28 28),(R u101 Z2734 101),Z3876⟩,⟨(R Z515 u43 43),(R (R Z1629 u28 28) u30 30),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z3970⟩,⟨Z869,(R u37 (R u7 Z1971 7) 37),Z3351,Z4069⟩,⟨(R Z1102 u30 30),(R u107 Z2420 107),Z3615,(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 Z319 71),(R u94 Z1530 94),(R u120 Z2790 120),Z3903⟩,⟨Z632,Z1723,(R u121 Z3144 121),(R Z3990 u106 106)⟩,⟨Z905,(R u57 Z2074 57),Z3432,Z4093⟩,⟨(R u71 Z1171 71),(R u57 Z2503 57),Z3666,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1228 120),Z2615,Z3762⟩,⟨(R u71 Z369 71),Z1555,Z2858,Z3937⟩,⟨Z762,(R Z1843 u44 44),Z3237,Z4019⟩,⟨Z993,(R u101 Z2307 101),Z3508,Z4123⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2677,Z3823⟩,⟨Z453,Z1583,(R u57 Z2927 57),(R Z3955 u76 76)⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),Z3324,Z4054⟩,⟨(R Z1049 u5 5),Z2348,Z3570,Z4157⟩⟩,⟨⟨Z158,(R u124 Z1438 124),Z2758,Z3880⟩,⟨(R (R Z569 u28 28) u44 44),Z1637,(R u57 Z3111 57),Z3975⟩,⟨Z877,(R u101 (R u71 Z1997 71) 101),Z3382,Z4074⟩,⟨(R u7 Z1132 7),Z2439,Z3620,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1534 94),(R u120 Z2794 120),Z3909⟩,⟨(R Z675 u30 30),Z1729,(R Z3179 u58 58),Z3997⟩,⟨Z910,Z2135,Z3437,Z4102⟩,⟨Z1183,(R u121 Z2525 121),Z3690,Z1183⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1244 57),Z2636,Z3776⟩,⟨(R u1 Z392 1),(R u27 Z1559 27),(R (R u120 Z2907 120) u128 128),(R Z3941 u76 76)⟩,⟨Z769,(R u101 Z1889 101),(R (R Z3259 u123 123) u128 128),Z4023⟩,⟨Z998,Z2325,Z3514,Z4131⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u124 (R u120 Z2684 120) 124),Z3835⟩,⟨Z459,Z1595,(R u121 Z2940 121),Z3961⟩,⟨Z833,(R u37 Z1915 37),Z3331,Z4059⟩,⟨Z1077,(R (R Z2377 u106 106) u112 112),Z3577,Z1077⟩⟩,⟨⟨Z164,(R Z1468 u30 30),Z2771,Z3886⟩,⟨Z599,(R u37 (R u1 Z1672 1) 37),(R u57 Z3123 57),Z3981⟩,⟨Z881,Z2022,Z3388,(R Z4080 u100 100)⟩,⟨(R u7 Z1141 7),(R Z2458 u44 44),Z3653,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 Z1538 94),Z2804,(R Z3916 u100 100)⟩,⟨(R u7 Z716 7),(R (R Z1760 u100 100) u106 106),(R (R Z3184 u30 30) u58 58),Z4002⟩,⟨(R u27 Z922 27),(R (R Z2143 u44 44) u58 58),Z3446,(R (R Z4107 u100 100) u112 112)⟩,⟨Z1194,(R Z2562 u58 58),Z3708,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 (R u27 Z1251 27) 57),(R Z2645 u123 123),Z3783⟩,⟨(R u65 Z424 65),(R u27 Z1564 27),(R u57 Z2919 57),(R Z3946 u76 76)⟩,⟨Z774,(R u101 Z1895 101),Z3268,Z4028⟩,⟨Z1019,Z2335,Z3531,(R Z4138 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u27 Z1361 27),(R u37 Z2703 37),Z3868⟩,⟨(R (R Z492 u76 76) u106 106),Z1616,(R u57 Z3010 57),Z3966⟩,⟨Z864,(R u101 Z1936 101),Z3337,Z4065⟩,⟨Z1089,Z2385,Z3591,Z1089⟩⟩,⟨⟨(R Z269 u5 5),Z1499,(R u120 Z2781 120),Z3898⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1698 65) 101),(R u121 Z3137 121),Z3986⟩,⟨Z887,(R u120 Z2053 120),Z3401,(R Z4089 u112 112)⟩,⟨(R u71 Z1161 71),(R u57 Z2490 57),Z3660,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z338 7),(R u94 Z1542 94),Z2821,(R Z3922 u106 106)⟩,⟨(R u7 Z723 7),(R Z1814 u100 100),Z3211,Z4007⟩,⟨Z940,(R (R u107 Z2222 107) u123 123),Z3456,(R Z4113 u100 100)⟩,⟨(R u120 Z1212 120),(R Z2567 u58 58),Z3715,(R u120 Z1212 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z1224 120),(R Z2593 u122 122),Z3758⟩,⟨Z360,(R u94 Z1547 94),(R u120 Z2837 120),Z3930⟩,⟨(R u71 Z751 71),(R Z1839 u44 44),Z3234,Z4015⟩,⟨Z976,(R u37 Z2294 37),Z3479,Z4120⟩⟩,⟨⟨(R u1 Z39 1),(R Z1282 u91 91),Z2663,Z3816⟩,⟨Z450,(R u27 Z1571 27),(R u57 Z2924 57),(R (R Z3951 u76 76) u106 106)⟩,⟨Z782,(R u37 Z1906 37),Z3319,Z4051⟩,⟨Z1028,Z2345,Z3566,(R Z4152 u112 112)⟩⟩,⟨⟨Z155,(R (R u27 Z1366 27) u28 28),(R u101 Z2740 101),Z3877⟩,⟨(R (R Z540 u76 76) u91 91),(R Z1631 u28 28),Z3105,(R Z3971 u106 106)⟩,⟨Z873,(R u37 (R u7 Z1973 7) 37),Z3359,(R Z4070 u106 106)⟩,⟨(R u94 Z1117 94),(R u107 Z2427 107),Z3616,(R u94 Z1117 94)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1531 94),(R u120 Z2791 120),Z3904⟩,⟨(R Z647 u69 69),Z1726,(R u121 Z3149 121),(R Z3992 u112 112)⟩,⟨Z906,(R u121 (R u107 Z2102 107) 121),Z3433,Z4099⟩,⟨(R u71 Z1172 71),(R u121 Z2516 121),Z3668,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1229,Z2616,Z3763⟩,⟨(R u71 Z370 71),Z1556,(R u120 Z2886 120),Z3938⟩,⟨Z764,(R Z1844 u44 44),Z3251,Z4020⟩,⟨(R Z994 u28 28),(R u101 Z2310 101),Z3509,Z4128⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u124 (R u120 Z2678 120) 124),Z3824⟩,⟨Z454,Z1588,(R u57 Z2928 57),(R Z3958 u76 76)⟩,⟨(R u1 Z817 1),(R u37 Z1911 37),Z3325,Z4055⟩,⟨(R Z1072 u69 69),Z2353,Z3572,Z4160⟩⟩,⟨⟨Z159,(R (R Z1441 u76 76) u91 91),Z2760,Z3881⟩,⟨(R (R Z570 u28 28) u44 44),(R u94 Z1643 94),(R u57 Z3112 57),Z3978⟩,⟨Z878,(R u101 (R u71 Z1999 71) 101),Z3384,Z4077⟩,⟨(R u7 Z1135 7),Z2451,Z3632,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1535 94),(R u120 Z2795 120),Z3910⟩,⟨(R Z678 u30 30),Z1730,(R (R Z3180 u30 30) u58 58),Z3998⟩,⟨Z911,(R (R Z2138 u44 44) u58 58),Z3439,(R Z4103 u100 100)⟩,⟨Z1184,(R u121 Z2529 121),Z3692,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1245 57),(R Z2641 u123 123),Z3778⟩,⟨(R u1 Z395 1),(R u27 Z1560 27),(R (R u120 Z2909 120) u128 128),(R Z3942 u76 76)⟩,⟨Z770,(R u101 Z1890 101),(R (R Z3260 u123 123) u128 128),Z4024⟩,⟨Z1001,Z2329,Z3515,(R (R Z4133 u106 106) u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 Z1325 94),(R u120 Z2686 120),Z3854⟩,⟨Z460,(R Z1600 u91 91),(R u121 Z2942 121),Z3962⟩,⟨(R u65 Z840 65),(R u101 Z1932 101),Z3333,Z4060⟩,⟨Z1079,(R (R Z2378 u106 106) u112 112),Z3578,Z1079⟩⟩,⟨⟨Z261,(R Z1469 u30 30),Z2773,(R Z3895 u76 76)⟩,⟨Z602,(R u37 (R u1 Z1677 1) 37),(R u57 Z3124 57),Z3983⟩,⟨Z882,Z2029,Z3390,Z4082⟩,⟨(R u7 Z1145 7),(R Z2460 u44 44),Z3654,(R u7 Z1145 7)⟩⟩,⟨⟨Z334,(R u94 Z1539 94),Z2806,Z3918⟩,⟨(R u7 Z719 7),Z1765,(R u94 Z3193 94),Z4003⟩,⟨(R u27 Z926 27),(R u108 (R u107 Z2197 107) 108),Z3449,(R Z4108 u100 100)⟩,⟨Z1196,(R Z2563 u58 58),Z3710,Z1196⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1253 57),Z2647,Z3784⟩,⟨(R u65 Z430 65),(R u27 Z1565 27),(R u57 Z2920 57),(R Z3947 u76 76)⟩,⟨Z775,(R u101 Z1896 101),Z3274,Z4029⟩,⟨Z1021,Z2340,Z3545,(R Z4139 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u27 Z1362 27) u28 28),(R u37 Z2706 37),Z3873⟩,⟨Z493,Z1626,(R u57 (R u27 Z3012 27) 57),Z3967⟩,⟨Z865,(R u101 Z1937 101),Z3338,Z4066⟩,⟨Z1092,Z2392,Z3612,Z1092⟩⟩,⟨⟨(R Z270 u5 5),(R u94 Z1527 94),(R u120 Z2783 120),Z3899⟩,⟨(R Z624 u5 5),(R u101 (R u65 Z1703 65) 101),(R u121 Z3138 121),(R Z3987 u100 100)⟩,⟨Z894,(R (R Z2059 u100 100) u112 112),Z3413,(R Z4090 u112 112)⟩,⟨(R u71 Z1163 71),(R u57 Z2493 57),Z3661,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1543 94),Z2824,(R Z3925 u112 112)⟩,⟨(R u7 Z725 7),Z1822,Z3220,(R Z4008 u106 106)⟩,⟨(R Z964 u91 91),Z2276,Z3458,(R Z4114 u106 106)⟩,⟨(R u120 Z1215 120),Z2573,Z3746,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z1226 120),Z2594,Z3759⟩,⟨(R u71 Z364 71),Z1553,(R u120 Z2841 120),Z3935⟩,⟨Z758,(R Z1840 u44 44),Z3235,Z4016⟩,⟨(R Z991 u28 28),(R u37 Z2296 37),Z3488,Z4121⟩⟩,⟨⟨(R u1 Z42 1),Z1288,(R u120 Z2674 120),Z3820⟩,⟨Z451,(R u27 Z1572 27),(R u57 Z2925 57),(R (R Z3953 u76 76) u112 112)⟩,⟨Z787,(R u37 Z1907 37),Z3321,Z4052⟩,⟨Z1032,Z2346,Z3568,Z4153⟩⟩,⟨⟨Z156,(R u124 Z1433 124),(R u101 Z2742 101),Z3878⟩,⟨Z547,(R (R Z1632 u28 28) u30 30),(R u57 Z3106 57),(R Z3973 u112 112)⟩,⟨Z875,(R u37 (R u7 Z1974 7) 37),Z3372,(R Z4072 u112 112)⟩,⟨Z1125,Z2437,Z3618,Z1125⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1532 94),(R u120 Z2792 120),Z3907⟩,⟨Z652,Z1727,Z3158,Z3993⟩,⟨Z908,(R u121 (R u107 Z2106 107) 121),Z3434,Z4100⟩,⟨(R u71 Z1174 71),(R u121 Z2519 121),Z3670,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 (R u27 Z1239 27) 57),Z2618,Z3764⟩,⟨Z387,Z1557,(R u120 Z2892 120),(R Z3939 u76 76)⟩,⟨Z765,(R u37 Z1874 37),Z3257,Z4021⟩,⟨(R Z995 u28 28),(R u101 Z2311 101),Z3510,Z4129⟩⟩,⟨⟨Z61,(R (R Z1312 u28 28) u58 58),(R u120 Z2680 120),Z3830⟩,⟨Z455,Z1589,(R (R u57 Z2929 57) u58 58),(R Z3959 u76 76)⟩,⟨(R u1 Z823 1),(R u37 Z1912 37),Z3327,(R Z4056 u106 106)⟩,⟨(R Z1075 u69 69),Z2365,Z3574,Z4161⟩⟩,⟨⟨Z160,Z1447,Z2762,Z3882⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1657 u128 128),(R u57 Z3116 57),Z3979⟩,⟨Z879,(R u101 (R u71 Z2000 71) 101),Z3385,Z4078⟩,⟨(R u7 Z1137 7),(R Z2456 u44 44),Z3651,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z331 71),(R u94 Z1536 94),Z2796,Z3914⟩,⟨(R u7 Z707 7),Z1732,(R (R Z3181 u30 30) u58 58),Z3999⟩,⟨Z917,(R (R Z2140 u44 44) u58 58),Z3443,(R Z4104 u100 100)⟩,⟨Z1187,Z2541,Z3696,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u27 Z1248 27) 57),(R Z2642 u123 123),Z3780⟩,⟨(R u1 Z398 1),Z1562,(R (R u120 Z2910 120) u128 128),(R Z3944 u76 76)⟩,⟨Z771,(R u101 Z1891 101),(R (R Z3262 u123 123) u128 128),(R Z4025 u106 106)⟩,⟨Z1007,Z2330,Z3519,(R Z4134 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u27 Z1358 27),(R u124 Z2688 124),Z3861⟩,⟨Z461,Z1606,(R u121 Z2943 121),Z3964⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z3334,Z4063⟩,⟨Z1080,(R (R Z2381 u106 106) u112 112),Z3579,Z1080⟩⟩,⟨⟨Z264,(R Z1470 u30 30),(R Z2776 u56 56),(R Z3896 u76 76)⟩,⟨Z605,(R u37 (R u1 Z1678 1) 37),(R u121 Z3132 121),Z3984⟩,⟨Z883,(R Z2034 u56 56),Z3395,(R Z4085 u106 106)⟩,⟨(R u7 Z1148 7),(R Z2461 u44 44),Z3656,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z335 7),(R u94 Z1540 94),Z2817,Z3920⟩,⟨(R u7 Z720 7),(R Z1787 u43 43),(R u94 Z3204 94),Z4004⟩,⟨(R u27 Z932 27),(R u108 (R u107 Z2198 107) 108),Z3452,(R Z4109 u100 100)⟩,⟨Z1199,(R Z2565 u58 58),Z3712,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1254 57),Z2650,Z3786⟩,⟨Z436,(R u27 Z1566 27),(R u57 Z2921 57),(R (R Z3948 u76 76) u100 100)⟩,⟨Z776,(R u101 Z1901 101),Z3280,Z4032⟩,⟨Z1022,Z2341,Z3550,(R Z4147 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u27 Z1363 27) u28 28),(R u37 Z2710 37),Z3874⟩,⟨(R u27 Z496 27),(R (R Z1627 u28 28) u30 30),(R u57 (R u27 Z3014 27) 57),(R Z3968 u100 100)⟩,⟨Z866,Z1958,Z3339,(R Z4067 u100 100)⟩,⟨(R Z1097 u30 30),(R Z2404 u43 43),Z3613,(R Z1097 u30 30)⟩⟩,⟨⟨(R u7 Z304 7),(R u94 Z1528 94),Z2784,Z3900⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1704 65) 101),(R u121 Z3142 121),Z3988⟩,⟨Z899,Z2064,Z3424,Z4091⟩,⟨(R u71 Z1165 71),(R u57 Z2497 57),Z3663,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1544 94),(R Z2829 u56 56),(R Z3926 u112 112)⟩,⟨Z728,Z1828,Z3231,(R Z4010 u112 112)⟩,⟨(R Z969 u91 91),(R u37 Z2278 37),Z3463,(R Z4115 u106 106)⟩,⟨(R u120 Z1217 120),(R Z2588 u122 122),Z3753,(R u120 Z1217 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1227 120),Z2604,Z3760⟩,⟨(R u71 Z367 71),(R u27 Z1554 27),Z2850,Z3936⟩,⟨Z759,(R Z1842 u44 44),Z3236,Z4018⟩,⟨(R Z992 u28 28),(R u101 Z2304 101),Z3501,Z4122⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1309 u28 28) u30 30),(R u124 Z2675 124),Z3822⟩,⟨Z452,Z1577,(R u57 Z2926 57),(R Z3954 u76 76)⟩,⟨Z798,(R u37 Z1909 37),Z3322,(R Z4053 u100 100)⟩,⟨(R Z1046 u5 5),Z2347,Z3569,Z4156⟩⟩,⟨⟨Z157,(R u124 Z1435 124),Z2753,Z3879⟩,⟨Z548,(R u94 Z1633 94),(R u57 Z3110 57),Z3974⟩,⟨Z876,(R u101 (R u71 Z1988 71) 101),Z3373,Z4073⟩,⟨Z1129,Z2438,Z3619,Z1129⟩⟩,⟨⟨(R u71 Z322 71),(R u94 Z1533 94),(R u120 Z2793 120),Z3908⟩,⟨(R Z673 u30 30),Z1728,Z3161,Z3994⟩,⟨Z909,Z2126,Z3436,Z4101⟩,⟨Z1182,(R u121 Z2523 121),Z3689,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1242 57),Z2620,Z3775⟩,⟨(R u1 Z389 1),(R u27 Z1558 27),(R (R u120 Z2906 120) u128 128),(R Z3940 u76 76)⟩,⟨Z768,(R u37 (R Z1888 u5 5) 37),(R (R Z3258 u123 123) u128 128),(R Z4022 u100 100)⟩,⟨(R Z996 u28 28),(R u101 Z2317 101),Z3512,Z4130⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1313 u30 30) u58 58),(R u124 Z2682 124),Z3833⟩,⟨Z456,Z1594,(R u121 Z2939 121),Z3960⟩,⟨(R u1 Z827 1),(R u37 Z1913 37),Z3328,(R Z4058 u112 112)⟩,⟨Z1076,Z2375,Z3575,Z4167⟩⟩,⟨⟨Z161,Z1461,Z2770,Z3883⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),Z3980⟩,⟨Z880,Z2011,Z3386,(R Z4079 u100 100)⟩,⟨(R u7 Z1139 7),(R Z2457 u44 44),Z3652,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z332 71),(R u94 Z1537 94),Z2797,(R Z3915 u100 100)⟩,⟨(R u7 Z713 7),Z1735,(R (R Z3183 u30 30) u58 58),Z4001⟩,⟨(R u27 Z919 27),(R (R Z2141 u44 44) u58 58),Z3445,(R (R Z4105 u100 100) u106 106)⟩,⟨Z1193,Z2553,Z3707,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u27 Z1250 27) 57),(R Z2644 u123 123),Z3782⟩,⟨Z410,Z1563,(R (R u120 Z2911 120) u128 128),(R Z3945 u76 76)⟩,⟨Z773,(R u101 Z1892 101),Z3267,(R Z4027 u112 112)⟩,⟨Z1018,Z2332,Z3524,(R Z4135 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u27 Z1360 27),(R u124 (R u120 Z2691 120) 124),Z3866⟩,⟨(R (R Z489 u76 76) u106 106),Z1614,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3965⟩,⟨(R u65 Z856 65),(R u101 Z1934 101),Z3335,Z4064⟩,⟨Z1083,Z2382,Z3589,Z1083⟩⟩,⟨⟨Z267,(R Z1472 u30 30),(R u120 Z2780 120),Z3897⟩,⟨Z609,(R u101 (R u65 Z1692 65) 101),(R u121 Z3136 121),Z3985⟩,⟨Z884,(R Z2035 u56 56),Z3397,(R Z4086 u106 106)⟩,⟨(R u7 Z1149 7),Z2488,Z3658,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z336 7),(R u94 Z1541 94),Z2819,(R Z3921 u106 106)⟩,⟨(R u7 Z722 7),(R Z1791 u43 43),(R (R Z3205 u122 122) u128 128),(R Z4005 u100 100)⟩,⟨(R u27 Z935 27),(R u108 (R u107 Z2201 107) 108),Z3454,(R Z4112 u100 100)⟩,⟨(R Z1205 u56 56),(R Z2566 u58 58),Z3713,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1268 121),Z2651,Z3789⟩,⟨Z443,Z1568,(R u57 Z2922 57),(R Z3949 u76 76)⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),Z3317,Z4033⟩,⟨Z1024,Z2342,Z3563,(R Z4148 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u27 Z1364 27) u28 28),(R u37 Z2716 37),Z3875⟩,⟨(R u27 Z499 27),(R (R Z1628 u28 28) u30 30),(R u124 (R u108 Z3098 108) 124),Z3969⟩,⟨Z868,(R u37 (R u7 Z1962 7) 37),Z3341,Z4068⟩,⟨(R Z1098 u30 30),(R Z2408 u43 43),Z3614,(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1529 94),Z2786,Z3902⟩,⟨Z629,Z1712,(R u121 Z3143 121),Z3989⟩,⟨Z903,(R u57 Z2070 57),Z3427,Z4092⟩,⟨(R u71 Z1167 71),(R u57 Z2499 57),Z3665,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1545 94),(R Z2830 u56 56),Z3927⟩,⟨(R u71 Z742 71),Z1830,Z3232,Z4011⟩,⟨Z970,(R u37 Z2285 37),Z3469,(R Z4118 u112 112)⟩,⟨(R u120 Z1221 120),(R Z2589 u122 122),Z3754,(R u120 Z1221 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
