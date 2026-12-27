import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10201194520) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 696403) (lf 7986798647)) (node (node (lf 1302663) (lf 2031796) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 68725987057749) (lf 3449251)) (node (node (lf 819742003801809030) (lf 139652204838996) (lf 819742003801809030) (lf 819742003801809030)) (lf 12819325099) (lf 59930162274341) (lf 3375433)) (node (lf 53328528777233) (lf 125907840311429) (lf 8389500973) (lf 3391859))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (lf 97318121824421) (lf 121510599237843) (lf 8255135803)) (node (node (lf 11879587985) (lf 13893058618) (lf 11879587985) (lf 11879587985)) (lf 797232803100295312) (lf 139103053717709) (lf 3522835)) (node (lf 119307280507029) (lf 12148121757) (lf 108203214782563847118798886) (lf 3473749)) (node (lf 6644080675) (lf 876623) (lf 7449960551) (lf 3359103))) (node (node (node (lf 1630343) (lf 116559507521576) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 6510288981) (lf 1711438235534458972)) (node (node (lf 46730922074131) (lf 2031808) (lf 46730922074131) (lf 46730922074131)) (lf 6863008549520194945170) (lf 140202833862815) (lf 3375401)) (node (lf 10404369013426501148690) (lf 106115691405495) (lf 860261) (lf 3473761)) (node (lf 55528357437477) (lf 6241755205) (lf 8657952849) (lf 12214919222))) (node (node (node (lf 756688309476966532) (lf 125355869110316) (lf 756688309476966532) (lf 756688309476966532)) (lf 4228259887) (lf 136354006204568) (lf 140204511707326)) (node (node (lf 99516339626117) (lf 14228774996) (lf 99516339626117) (lf 99516339626117)) (lf 105015642841255) (lf 1013431976446263456) (lf 3424567)) (node (lf 6375596059) (lf 581699) (lf 16040960235) (lf 3539303)) (node (lf 6641602578041397330052) (lf 1712335) (lf 1007667) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 125354526933016) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 679955) (lf 2040024)) (node (node (lf 1187857) (lf 12886392886) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 68725987057693) (lf 3547567)) (node (node (lf 31337759301653) (lf 138553498501216) (lf 31337759301653) (lf 31337759301653)) (lf 12953542813) (lf 13134568224772871192612) (lf 3490121)) (node (lf 106113677910169) (lf 1630279) (lf 68726792233005) (lf 3539315))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (lf 128104984289447) (lf 121510599237829) (lf 16980598971)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 9298154428528259072156) (lf 3473689)) (node (lf 119307817394313) (lf 1135012671697289372) (lf 131407277777063) (lf 3408215)) (node (lf 87650737709102135901454371) (lf 1794253) (lf 7449927727) (lf 3473791))) (node (node (node (lf 2751537157) (lf 16644374568) (lf 2751537157) (lf 2751537157)) (lf 1053937981860438178) (lf 6510288921) (lf 2089087)) (node (node (lf 46730922074117) (lf 14227767363) (lf 46730922074117) (lf 46730922074117)) (lf 99517749035156) (lf 106390194929471084095537232) (lf 3506473)) (node (lf 18143888236565) (lf 140200686117047) (lf 136904835916005) (lf 3342691)) (node (lf 125905424130211) (lf 14832771277) (lf 13577380159482921549904) (lf 1572999))) (node (node (node (lf 42334217805837) (lf 139649520484396) (lf 42334217805837) (lf 42334217805837)) (lf 4228243495) (lf 6241869851) (lf 8658083965)) (node (node (lf 1237015) (lf 15302516836) (lf 1237015) (lf 1237015)) (lf 104465887019158) (lf 6778806307) (lf 3227961)) (node (lf 10805829783) (lf 1630403) (lf 16846282987) (lf 3211631)) (node (lf 56627600613411) (lf 1712209) (lf 13651140118577370775602) (lf 16912449543)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 14698569875) (lf 8523849851)) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (lf 3288670225) (lf 68725718491165) (lf 3162383)) (node (node (lf 31337759285257) (lf 138553766936676) (lf 31337759285257) (lf 31337759285257)) (lf 16980074677) (lf 128108474179749) (lf 3244363)) (node (lf 123705863938201) (lf 4765294601) (lf 130307497500845) (lf 3219847))) (node (node (node (lf 1105927) (lf 139648446742556) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 972894631594852500) (lf 16846119099)) (node (node (lf 10134659219) (lf 1572931) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 8523620447) (lf 3326235)) (node (lf 972865490711134344) (lf 34638576148511) (lf 1071983720075411622) (lf 3539287)) (node (lf 12013854883) (lf 1794243) (lf 110621361574202983892762670) (lf 10201653272))) (node (node (node (lf 2751668233) (lf 100067101294636) (lf 2751668233) (lf 2751668233)) (lf 1417261) (lf 5973385241) (lf 115457138711704186634747966)) (node (node (lf 117108257235091) (lf 15301640259) (lf 117108257235091) (lf 117108257235091)) (lf 31339772698647) (lf 106390194929469984315408416) (lf 3391789)) (node (lf 10478164982626875818004) (lf 140200551833775) (lf 136355080093924) (lf 3457381)) (node (lf 125905692598437) (lf 13758931085) (lf 13577380159482652917808) (lf 1695751))) (node (node (node (lf 647185) (lf 1474627) (lf 647185) (lf 647185)) (lf 11879702699) (lf 16846151899) (lf 3187075)) (node (node (lf 2080579607) (lf 16912449615) (lf 2080579607) (lf 2080579607)) (lf 171527639466008) (lf 15504023779) (lf 3440955)) (node (lf 14966579351) (lf 5704884293) (lf 8389501035) (lf 3375473)) (node (lf 56628540137507) (lf 794705) (lf 1859795) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 89464347790445215167578120) (lf 12544200349672429731908) (lf 8523833451)) (node (node (lf 10805715085) (lf 12886425658) (lf 10805715085) (lf 10805715085)) (lf 97318390276241) (lf 123709890928845) (lf 3326223)) (node (node (lf 84628054252196339615170568) (lf 139653412798566) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16980123829) (lf 1062975421309026468) (lf 3457357)) (node (lf 123708011454609) (lf 12101532535098593296392) (lf 1067481769849749676) (lf 3441021))) (node (node (node (lf 581639) (lf 12886278184) (lf 581639) (lf 581639)) (lf 1044931881915941000) (lf 12618104422856315781142) (lf 1711438235534573676)) (node (node (lf 14161207443) (lf 14228652116) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 6376087583) (lf 3359011)) (node (lf 50031738724379) (lf 69823216672815) (lf 57731273498665) (lf 3244383)) (node (lf 24741763391523) (lf 1679437) (lf 1076488969238724782) (lf 11543085063))) (node (node (node (lf 92919001325701) (lf 13087637548) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 136903762026649) (lf 115457101795695841518534718)) (node (node (lf 99516339658901) (lf 16912449603) (lf 99516339658901) (lf 99516339658901)) (lf 93696104730989123407855638) (lf 123710025179297) (lf 3440943)) (node (lf 14832345237) (lf 12953575585) (lf 7449960547) (lf 3408231)) (node (lf 99517413499013) (lf 663631) (lf 974931) (lf 14228185172))) (node (node (node (lf 9961593105864873607174) (lf 14228553812) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 68725987057755) (lf 3285391)) (node (node (lf 100615582834835) (lf 125358553464916) (lf 100615582834835) (lf 100615582834835)) (lf 11585104751532957909034) (lf 15504007331) (lf 3350935)) (node (lf 53328528793629) (lf 6778560517) (lf 68726792478765) (lf 3482023)) (node (lf 96218610196643) (lf 123709085556881) (lf 8523800679) (lf 102264782405656))))) (node (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 6107603027) (lf 974903)) (node (node (lf 1433735) (lf 16912908412) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 53332555767837) (lf 3482023)) (node (node (lf 819742003734659206) (lf 125359358771296) (lf 819742003734659206) (lf 819742003734659206)) (lf 9224227823600260169882) (lf 13134568226422340206660) (lf 3408201)) (node (lf 53328528744465) (lf 125908377182341) (lf 68726792429645) (lf 3424627))) (node (node (node (lf 11074084997) (lf 13892812828) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 119311307530437) (lf 17114833147)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 864788446778294416) (lf 139103053717661) (lf 3375385)) (node (lf 88520954929289) (lf 16980025517) (lf 108203214755541699262988326) (lf 3490133)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 8523735147) (lf 3383707))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 729173) (lf 16980599021)) (node (node (lf 46731190509587) (lf 16913006716) (lf 46731190509587) (lf 46731190509587)) (lf 12148170917) (lf 1008928926708908190) (lf 3408169)) (node (lf 981871590655615122) (lf 140200686117051) (lf 7047258153) (lf 3490145)) (node (lf 55528088969221) (lf 5167947789) (lf 8657952817) (lf 12482723847))) (node (node (node (lf 1155085) (lf 126455380754476) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 1794139) (lf 140204511576254)) (node (node (lf 117110136283269) (lf 15033172047) (lf 117110136283269) (lf 117110136283269)) (lf 105015642742935) (lf 1859683) (lf 3473719)) (node (lf 6375596055) (lf 680003) (lf 15906726115) (lf 3359083)) (node (lf 8412490009117514285188) (lf 1695943) (lf 811091) (lf 15436144742)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 6107586579) (lf 16712007896)) (node (node (lf 5435957261) (lf 13087719478) (lf 5435957261) (lf 5435957261)) (lf 26941055115281) (lf 68725718556749) (lf 3178761)) (node (node (lf 18143619768329) (lf 139653010145376) (lf 18143619768329) (lf 18143619768329)) (lf 16980123835) (lf 13134568226422339960868) (lf 3539273)) (node (lf 123708011454623) (lf 843847) (lf 139104127639781) (lf 3252619))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 128104447402121) (lf 119311307415701) (lf 17114816747)) (node (node (lf 5570224147) (lf 16644522042) (lf 5570224147) (lf 5570224147)) (lf 3691405331) (lf 1826911) (lf 3490073)) (node (lf 720660063086346376) (lf 1135009372759752860) (lf 1071984270166999238) (lf 3424599)) (node (lf 11208532131) (lf 1925325) (lf 8523735087) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 138549740404776) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064430763) (lf 729113) (lf 70927023726655)) (node (node (lf 46731190509573) (lf 14228676692) (lf 46731190509573) (lf 46731190509573)) (lf 1499191) (lf 106389051217826615441096736) (lf 3522857)) (node (lf 51129505521685) (lf 140200686117039) (lf 128108608659625) (lf 3375461)) (node (lf 125906229436579) (lf 15906513101) (lf 13577380159482921549872) (lf 1597447))) (node (node (node (lf 9887797112474236461060) (lf 12215287862) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 6376087579) (lf 70927023841377)) (node (node (lf 30238247673875) (lf 15436734566) (lf 30238247673875) (lf 30238247673875)) (lf 100617260679318) (lf 7181492323) (lf 3277113)) (node (lf 14966595743) (lf 1728707) (lf 16040943787) (lf 3244399)) (node (lf 30239724216359) (lf 6510223437) (lf 2056419) (lf 16912539772)))) (node (node (node (node (lf 1597603) (lf 92369446043676) (lf 1597603) (lf 1597603)) (lf 26940786663433) (lf 981901281160872082) (lf 8389615723)) (node (node (lf 5436088337) (lf 125356540198966) (lf 5436088337) (lf 5436088337)) (lf 106114751783085) (lf 123709890978005) (lf 3211535)) (node (node (lf 31338296188937) (lf 139653278580836) (lf 31338296188937) (lf 31338296188937)) (lf 16980074653) (lf 1062977070778040516) (lf 3260747)) (node (lf 123708011454621) (lf 5436399625) (lf 139104127393965) (lf 3375485))) (node (node (node (lf 73735) (lf 94569274638376) (lf 73735) (lf 73735)) (lf 1044931881915957412) (lf 990909030104334484) (lf 9372081034554964132026)) (node (node (lf 14161191059) (lf 1597632) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 6510338079) (lf 3522845)) (node (lf 972865490711117960) (lf 69823216705591) (lf 1908841) (lf 3359067)) (node (lf 15235080355) (lf 1925315) (lf 140203773485287) (lf 10469212167))) (node (node (node (lf 79790579942186610048679940) (lf 102266124582956) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26941055131685) (lf 6510288921) (lf 115457138711704186634616894)) (node (node (lf 99516339626131) (lf 15302418532) (lf 99516339626131) (lf 99516339626131)) (lf 30239992635415) (lf 123710025212121) (lf 3440941)) (node (lf 10478164982626875768844) (lf 140200551833759) (lf 128108541542568) (lf 3506533)) (node (lf 99517145063557) (lf 15906611405) (lf 13577380158383141290032) (lf 1105999))) (node (node (node (lf 385055) (lf 1597620) (lf 385055) (lf 385055)) (lf 11879702695) (lf 16846119067) (lf 3195139)) (node (node (lf 3691192343) (lf 16913129596) (lf 3691192343) (lf 3691192343)) (lf 1531963) (lf 15772459235) (lf 3522875)) (node (lf 14966841503) (lf 6778626117) (lf 7315742765) (lf 3408241)) (node (lf 56628540203047) (lf 6510223377) (lf 1859763) (lf 94568200896536)))) (node (node (node (node (lf 4630618117) (lf 102265050841116) (lf 4630618117) (lf 4630618117)) (lf 89464347826474012186542088) (lf 12544200349672429731860) (lf 8523833435)) (node (node (lf 10805715081) (lf 12482797626) (lf 10805715081) (lf 10805715081)) (lf 106114751766673) (lf 139103322218709) (lf 3490065)) (node (node (lf 84628054252200188107210760) (lf 16913465468) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12953428125) (lf 1062977070777794724) (lf 3375445)) (node (lf 8264866511433774596240) (lf 12101532535098593280008) (lf 1135037413930401964) (lf 3473789))) (node (node (node (lf 1122439) (lf 13087604776) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 12618104419557378146326) (lf 1711438235534573660)) (node (node (lf 7748434236364146507923) (lf 15033958496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388643) (lf 8523603999) (lf 3391779)) (node (lf 32437673615379) (lf 69823216672799) (lf 860263) (lf 3375457)) (node (lf 55528088969251) (lf 5436448837) (lf 1144045712696787118) (lf 11543830572))) (node (node (node (lf 92919001391241) (lf 13892943916) (lf 92919001391241) (lf 92919001391241)) (lf 8707655931444491223180) (lf 136904298930329) (lf 140204578693311)) (node (node (lf 99516071190661) (lf 16913031292) (lf 99516071190661) (lf 99516071190661)) (lf 93696104703966975552176150) (lf 1013431976714764496) (lf 3522863)) (node (lf 1302559) (lf 106115624206496) (lf 8255299691) (lf 3424615)) (node (lf 125906229502117) (lf 647239) (lf 974899) (lf 15033171975))) (node (node (node (lf 1187975) (lf 15033860192) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 68725718605909) (lf 3326211)) (node (node (lf 100615985504407) (lf 126458065109076) (lf 100615985504407) (lf 100615985504407)) (lf 11585104751532957909018) (lf 8634112179769926238370) (lf 3547567)) (node (lf 53328528793625) (lf 46734412128261) (lf 8389501029) (lf 3506545)) (node (lf 100616656707747) (lf 123159329751244) (lf 1040503) (lf 12886147096))))) (node (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 100617059360931) (lf 5704933395) (lf 16712007896)) (node (node (lf 1433759) (lf 17047126142) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 68725987057741) (lf 3514795)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 12953542837) (lf 13134568226422340206628) (lf 3424585)) (node (lf 10625473221738958618640) (lf 954875284410613892) (lf 68726792429613) (lf 3473779))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 119311307530389) (lf 16980599019)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 8265136760400524181660) (lf 3408153)) (node (lf 119307817394327) (lf 16980025501) (lf 108203214782563847118569510) (lf 3539285)) (node (lf 3422871587) (lf 1695949) (lf 7449960495) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 125355600674856) (lf 22541666164741) (lf 22541666164741)) (lf 10994736874783114616866) (lf 5973385241) (lf 16980599005)) (node (node (lf 15944596496389) (lf 17047224446) (lf 15944596496389) (lf 15944596496389)) (lf 12148170901) (lf 1144036915530023070) (lf 3424553)) (node (lf 981886983952629915) (lf 106115691372719) (lf 7047258153) (lf 3514795)) (node (lf 55528357404677) (lf 100344827939109294114897932) (lf 8657936465) (lf 12483354682))) (node (node (node (lf 24740957921293) (lf 16644407340) (lf 24740957921293) (lf 24740957921293)) (lf 3154468903) (lf 6376104027) (lf 140203706269886)) (node (node (lf 7822122132367603810436) (lf 15034081376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855784546461073558) (lf 6913040483) (lf 3506487)) (node (lf 6375858207) (lf 811075) (lf 16846266603) (lf 3391851)) (node (lf 1368103) (lf 1827023) (lf 811059) (lf 2031623)))) (node (node (node (node (lf 1335431) (lf 16644243480) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 14698586323) (lf 16712007896)) (node (node (lf 2214731785) (lf 13893025846) (lf 2214731785) (lf 2214731785)) (lf 3288703017) (lf 51132995575837) (lf 3227913)) (node (node (lf 31338296188951) (lf 126459138850916) (lf 31338296188951) (lf 31338296188951)) (lf 12550840493) (lf 128108474425509) (lf 3162443)) (node (lf 88521223381137) (lf 113263053914246) (lf 130307900350637) (lf 3449251))) (node (node (node (lf 13221666949) (lf 16644276252) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 990910679573217476) (lf 17114816731)) (node (node (lf 5570256915) (lf 138550948364346) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 6510338139) (lf 3522841)) (node (lf 972865490711134356) (lf 1564735) (lf 1044962122311188646) (lf 3473751)) (node (lf 12013838499) (lf 1794255) (lf 69826438324327) (lf 3539327))) (node (node (node (lf 1677860873) (lf 139649252048936) (lf 1677860873) (lf 1677860873)) (lf 1053944578930204834) (lf 6510288981) (lf 69826438225983)) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (lf 34638441930791) (lf 106390194929471084095537184) (lf 3326251)) (node (lf 51129505521677) (lf 140200686117023) (lf 136904835915945) (lf 3391845)) (node (lf 99517413531813) (lf 14832738501) (lf 13577299093589848621104) (lf 1105987))) (node (node (node (lf 774704907479523460) (lf 12483723322) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449600047) (lf 6107586587) (lf 8658083937)) (node (node (lf 1677910035) (lf 2031695) (lf 1677910035) (lf 1677910035)) (lf 104465886920854) (lf 6913024035) (lf 3359035)) (node (lf 10671579287) (lf 1859779) (lf 9224444023324234498218) (lf 3260783)) (node (lf 56628003282983) (lf 663629) (lf 2056403) (lf 17046757502)))) (node (node (node (node (lf 873787397950718084) (lf 94568469331996) (lf 873787397950718084) (lf 873787397950718084)) (lf 31338833174537) (lf 1744981) (lf 8389615707)) (node (node (lf 82209907429036952849055752) (lf 16644489270) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783081) (lf 139103322218715) (lf 3244303)) (node (node (lf 84628054144109948558278664) (lf 16644882534) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12953493677) (lf 1062977070778040484) (lf 3342667)) (node (lf 106113677861009) (lf 12101532535098593296452) (lf 1135037413930598604) (lf 3391869))) (node (node (node (lf 188423) (lf 12080971816) (lf 188423) (lf 188423)) (lf 1044928033423917192) (lf 990910679573102740) (lf 2072701)) (node (node (lf 10403111059) (lf 1572943) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 69825498701855) (lf 3440927)) (node (lf 32437673631771) (lf 69823216705583) (lf 7047274597) (lf 3490139)) (node (lf 8338730055520019054755) (lf 1925339) (lf 140203773485231) (lf 10470088732))) (node (node (node (lf 84122371432581) (lf 12886310956) (lf 84122371432581) (lf 84122371432581)) (lf 11068532859376786292772) (lf 136904298930389) (lf 115457138711704186097745982)) (node (node (lf 117110136283283) (lf 2031683) (lf 117110136283283) (lf 117110136283283)) (lf 93694038668630720082395158) (lf 123710025212065) (lf 3457325)) (node (lf 10805813397) (lf 9371806279240076607646) (lf 136355080093864) (lf 3539301)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 1007735) (lf 1695879))) (node (node (node (lf 647199) (lf 1474639) (lf 647199) (lf 647199)) (lf 16040468655) (lf 1810525) (lf 3227907)) (node (node (lf 3691175955) (lf 17047347326) (lf 3691175955) (lf 3691175955)) (lf 34638576050203) (lf 15369789603) (lf 3277119)) (node (lf 1318945) (lf 6778691653) (lf 68726792478821) (lf 3441009)) (node (lf 88858040197222780681601030) (lf 663569) (lf 1728691) (lf 12080840728)))) (node (node (node (node (lf 4630683653) (lf 12886179868) (lf 4630683653) (lf 4630683653)) (lf 89464347826477860678582280) (lf 12544182333624451366932) (lf 8523833403)) (node (node (lf 11879456905) (lf 13087752250) (lf 11879456905) (lf 11879456905)) (lf 106114751733905) (lf 139103322218701) (lf 3358995)) (node (node (lf 84628054252200188107194376) (lf 17047683198) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16980123821) (lf 1892455) (lf 3391829)) (node (lf 1335331) (lf 647245) (lf 1135037413527748780) (lf 3506557))) (node (node (node (lf 1237127) (lf 11274936360) (lf 1237127) (lf 1237127)) (lf 32438747504683) (lf 12618104422856315682838) (lf 14020102025499227553884)) (node (node (lf 1220629) (lf 15302393956) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 105785658228184424664121374) (lf 3227943)) (node (lf 50031738707987) (lf 11732696719070832476190) (lf 7047274537) (lf 3408225)) (node (lf 55528357404707) (lf 6241787981) (lf 8657952877) (lf 1474567))) (node (node (node (lf 684626317392527492) (lf 116559775957036) (lf 684626317392527492) (lf 684626317392527492)) (lf 1433647) (lf 136354476007636) (lf 140203773386943)) (node (node (lf 117108257235077) (lf 17047249022) (lf 117108257235077) (lf 117108257235077)) (lf 93696104730989123407757334) (lf 1013431976714764448) (lf 3359031)) (node (lf 4228128799) (lf 1597507) (lf 7181459499) (lf 3457383)) (node (lf 125905692565637) (lf 778319) (lf 1007715) (lf 15033491552))) (node (node (node (lf 1302673) (lf 15302295652) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 51133398294557) (lf 3350935)) (node (node (lf 100615985488019) (lf 16644735060) (lf 100615985488019) (lf 100615985488019)) (lf 11585104751532957843482) (lf 1876069) (lf 3227973)) (node (lf 18143888220177) (lf 97926681115943859833552900) (lf 7315693613) (lf 3539313)) (node (lf 127004935774371) (lf 114912791199888) (lf 8523800631) (lf 10201096216))))) (node (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 745555) (lf 2040040)) (node (node (lf 927837191354318982) (lf 102266795671606) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719405) (lf 53332555702301) (lf 3522821)) (node (node (lf 13745439023113) (lf 16644833376) (lf 13745439023113) (lf 13745439023113)) (lf 12953542829) (lf 13134550210374361710628) (lf 3457353)) (node (lf 10625756950164884652048) (lf 1026932878448541828) (lf 59930162339885) (lf 3506547))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 117112149942421) (lf 16980599003)) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 9298167940976811278492) (lf 3424537)) (node (lf 88520954912905) (lf 16979959965) (lf 128108608643239) (lf 3359063)) (node (lf 6644129827) (lf 1679555) (lf 8523735143) (lf 3441023))) (node (node (node (lf 1677795333) (lf 126455112319016) (lf 1677795333) (lf 1677795333)) (lf 837765199746654370) (lf 794713) (lf 139105000063196)) (node (node (lf 46731190542357) (lf 1597519) (lf 46731190542357) (lf 46731190542357)) (lf 12148056213) (lf 1843297) (lf 3457321)) (node (lf 1286173) (lf 106115691372703) (lf 860201) (lf 3539297)) (node (lf 99517145063587) (lf 14027432133) (lf 8657707057) (lf 1572871))) (node (node (node (lf 24740957888517) (lf 138550008840236) (lf 24740957888517) (lf 24740957888517)) (lf 7449468971) (lf 6241869907) (lf 1148555359906676926)) (node (node (lf 7822230220957683957892) (lf 15301640271) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465887019174) (lf 7181475939) (lf 3522871)) (node (lf 86441664369572614550798358) (lf 1614019) (lf 16040943843) (lf 3441003)) (node (lf 30239321546787) (lf 1958095) (lf 679987) (lf 2031751)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 14295916691) (lf 2056315)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 3288702993) (lf 68725718556701) (lf 3178765)) (node (node (lf 31337759301641) (lf 16644866148) (lf 31337759301641) (lf 31337759301641)) (lf 12550840477) (lf 130307766132901) (lf 3195211)) (node (lf 106113677893785) (lf 5436399685) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 128104447385737) (lf 990910679573217428) (lf 17114816699)) (node (node (lf 82814444134824463330082835) (lf 139650460008506) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 69825498701915) (lf 3277083)) (node (lf 972861642219094152) (lf 34638576148527) (lf 1071984270166769830) (lf 3490135)) (node (lf 11476983971) (lf 1925327) (lf 69826438291503) (lf 10200743943))) (node (node (node (lf 2751602697) (lf 12081004588) (lf 2751602697) (lf 2751602697)) (lf 1053944579064422562) (lf 53332287332377) (lf 115457138711704186634747998)) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (lf 34638441930775) (lf 106390194929471083827036192) (lf 3375405)) (node (lf 51129237020685) (lf 140200551866551) (lf 136904835899561) (lf 3424613)) (node (lf 95119098552453) (lf 15906480325) (lf 13577380159482921353264) (lf 1597575))) (node (node (node (lf 918828892453707908) (lf 1573044) (lf 918828892453707908) (lf 918828892453707908)) (lf 91277957943850287122169894) (lf 104576584825608357357961242) (lf 8658067553)) (node (node (lf 30238650343447) (lf 2031823) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 106993846205060452603936802) (lf 3391803)) (node (lf 12819095703) (lf 1613893) (lf 1941613) (lf 3285391)) (node (lf 56628540153895) (lf 6510223437) (lf 2056371) (lf 85772107743256)))) (node (node (node (node (lf 1089541) (lf 12080873500) (lf 1089541) (lf 1089541)) (lf 89464347826477860678582308) (lf 51132995510293) (lf 8389615675)) (node (node (lf 9731940489) (lf 138550679928886) (lf 9731940489) (lf 9731940489)) (lf 106114751766697) (lf 139103053766869) (lf 3260687)) (node (node (lf 84628054252200188107210772) (lf 138553901154406) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953493661) (lf 1044961022799544484) (lf 3440973)) (node (lf 123708011454617) (lf 12101532535097922191368) (lf 1135037413930598572) (lf 3416479))) (node (node (node (lf 319495) (lf 102265856147496) (lf 319495) (lf 319495)) (lf 1044931881915957384) (lf 12618104422856315781190) (lf 14020102025499227553884)) (node (node (lf 12013723795) (lf 1695936) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 8523604059) (lf 3178785)) (node (lf 32437539397651) (lf 69823216705567) (lf 7047274597) (lf 3211615)) (node (lf 1351717) (lf 1053962173398220994) (lf 140203773452463) (lf 11275395112))) (node (node (node (lf 92918464454789) (lf 11543273516) (lf 92918464454789) (lf 92918464454789)) (lf 11068532859376786243596) (lf 123709622493337) (lf 115457138711701987074490430)) (node (node (lf 86321931657349) (lf 2031811) (lf 86321931657349) (lf 86321931657349)) (lf 93696104730989123407855654) (lf 123710025179345) (lf 3522861)) (node (lf 10537312397) (lf 12953575601) (lf 1925227) (lf 3359079)) (node (lf 125905424130181) (lf 1695823) (lf 974947) (lf 14227767303))) (node (node (node (lf 647215) (lf 1695924) (lf 647215) (lf 647215)) (lf 11745452199) (lf 53332555817045) (lf 3252619)) (node (node (lf 3691241495) (lf 123159530176596) (lf 3691241495) (lf 3691241495)) (lf 11584834533905444192282) (lf 15772475619) (lf 3326271)) (node (lf 18144022470681) (lf 5704818693) (lf 59930565189677) (lf 3457393)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 137454121795762) (lf 100065759117336)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10469531676) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 89464347826477860678565896) (lf 12544200349672429617172) (lf 8255266875)) (node (node (lf 14026940553) (lf 12482895930) (lf 14026940553) (lf 14026940553)) (lf 864788446912544936) (lf 139103322218653) (lf 3391763)) (node (node (lf 88520954929301) (lf 139654889193596) (lf 88520954929301) (lf 88520954929301)) (lf 16980123805) (lf 108203214782563847118798918) (lf 3424597)) (node (lf 2617548835) (lf 745551) (lf 1957999) (lf 3539325))) (node (node (node (lf 1368199) (lf 13892911144) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 1777753) (lf 1711436586065690716)) (node (node (lf 15944596496403) (lf 15436611686) (lf 15944596496403) (lf 15944596496403)) (lf 12550824099) (lf 140202833862875) (lf 3326247)) (node (lf 10404368998033204142098) (lf 11732696719070564040734) (lf 7047274537) (lf 3440993)) (node (lf 24741763391493) (lf 5436448781) (lf 7449976913) (lf 1474695))) (node (node (node (lf 756683911430455428) (lf 123156845821996) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288719399) (lf 123159866671256) (lf 140204511707358)) (node (node (lf 117110136316053) (lf 14227767375) (lf 117110136316053) (lf 117110136316053)) (lf 93696104730988573316399126) (lf 1013431976714698912) (lf 3408183)) (node (lf 6375612447) (lf 565315) (lf 109412288176133265261609002) (lf 3506535)) (node (lf 125906229436549) (lf 909391) (lf 1007699) (lf 15301640199))) (node (node (node (lf 1433745) (lf 15436513382) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 68725718605853) (lf 3391749)) (node (node (lf 711652314142883974) (lf 138552693194836) (lf 711652314142883974) (lf 711652314142883974)) (lf 11585104749883086422042) (lf 55531981545509) (lf 3342661)) (node (lf 53328528777241) (lf 125908377247941) (lf 8389501005) (lf 3359091)) (node (lf 100617059377319) (lf 1728595) (lf 974951) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf61af837c80a700cc0294673869e19ca050c3e701410e161b3838480bf00ec02f405d807601721fec3e107f90fee1f083fa81ff00f407f4103807a040a080c03d0201083601f820c8b730f9c2dc420b807e082a107c03f041d104e1b58412870f0d9c1c345bb87ce16ea27dc36d09f513161f284c489870f94261438d86d20e32030c03b00c1049e01d812694fb169c272852094f728a431d4a7986920d6a53bc40101e610e2339c62f0ccd0a0e1008282800319cc0004a7580ae08c24a7c375072d1bce37d86f28ddb1e8c376474989ea06d233dc7a3129d13be00084ef0cf61be43a44a738bde198a538ca570cc607fc2f782e694df002c01e80030076039c0954a6d944218ea525c8a1149529ae25d84b712ed146e28d80788d6f13241c78436830b01e40c2851b8d221e3c35b41d183a2146a534c5b30cc124ae19687a31255299e1f283e109c129962d3852489530e941d684a88d2f0a24148833d867a1a5c03c4a63914a12c44574a61828e12a252fc24105f126be17482e701f626ba52ec59f0ca1296e07482ec94b30d1c1a28086931b0a744c64a578cca198c1f385ef0ad20b9c10185b8931f0d441a980868e471c8c4c7864094ab18ec2ef841894a70a740434a51880210ea527c3f10ba52936278852a94971f140434a49880e12b421b46fd8f161bf2523c0f302312916074843a8d1b1e2c3464a438a760e2c520c395086e1cae39387008d031a04395412781360084093805c947f286436e811a947b25043c9471592821b021d1c715074528ee1f9839885cb0b9411182c894730b242fa8430946f1cfc2684a358ea21412519c40108860dd420e89950a0528c629d8377145a148c28f81f1145f16844974a2d89d613b44974a2b8902106a514c5df083519d603c86950d221e2c3c786750d6e000405f8186944f03bc0758936944b079417549ff86ea27fa511c63f1443270c20d4a178a9e285a50fc639143b25b42e94a1b83f625d250cc0f30c060b6250bc57b122528562a7851685370e2c291429385360a4c0434a138ea2140a508c3f1133f05fc2684751933e1d42500c4531401283e22a860893e3114c4f846ad8af618e2353c78d0d4d1a2634486ac8d271a4c03c4a0d8716282e272851e94130cb41ad46c7928a2472341c6830d8d09c6138824a940f080c173493d8bde003c058893d05d609f417446c58f1a1b12502c0c713e1280e18c88c494030fc426847118e220e8a4fec62313fa23124abc6c70ef21aa238ec9570e3927fe272850293fb0c64311888493f70c7c41849f986ea150428549f5889a27d24fbc375130927d61ba841e93e7100420d49f182fe014408e49ef88b618224f6c54b0a29048e091823093d7163c28a49e983f60b9a389c1bf043d19e61d186790e25279e0f5832f05ad279613b81af049d1aae3a286aa93c718fc2ee850493c327440eb82350a2a145c1e780250709277e2a383f10731277630081ef05ad276e213838493b314142ee863893a7125c4e947278f461c9a4ebc195053a0d6a34bc6970ede1bd24eac54f03ae08d24e9c40d086527460eb83830a2d273e07d808692a7254c376470d8ad217da050c0a104ea021a338c6710e1a0e8a4e6c3f70ba5272e30886389393100421c4657872e02441ca46558cae175432a49c78c3a0be24e2c5db0bc2194a0c8c18f032222ea4e1c7990e3f1e3438f49c18bfa0ccc16c49bf8b4e1722387c70f074526f60ea82c8937718a4317891e937312c432949b7869e0ba24dac7a10f2526ce1a5834d010d25e6337848109a11d5e4bc875693630d0417449af83fe021a4d6c4f10a2526ae1a982e89353188c32349a78c5e0c0a4d2c6110b0a18e24d1c9430a45268630b863a8dab095c36a8638933f1de43cd499d83f60aec175499b83f208c24ccc19708b604c24cbc3490cc126563a887790e41264e0ff8991868a0bb24c7c7450f391ace34486b28dab1e6c3bc86d4931b0a54043498b8ba6142c4c4c7730e9b1e5c3a64987881a10ba340c6810e7d2616200841c8da31e5c368498381aa02ea4b7c96f0e39260614b81cd0461232e46580148da71f6447080868177103c05d450984ae1424369874f8f1a1d3a44ec89d0f8a00524bfc0df086918162a4860492fb193c3d0873a92f724fc36049798f461dc236ec6dd0f461a8a4bbc07907461a4c3c8870e92eb0b9c175816f01fd108e2f884230a2d25ce2a486068e871d143a1497188b2182a3cac79512df1e5c39e496d928e1dca4b5c7a10ee11d6e3c6875a92d303e417446e78d121b9a3d0c7a30f41259e3ad878d0f4d259615882e892c718a42fb49618f4e1b863c686e092bf1e9c4aec78d0e55256e20685f692b307bc29049578f2e1a924aac3490cc51dfe2f4863b0efe254e3d1879292a3123c31d494f8efe17a24a6c6010a42179416d469988ea18da33ec0790cfa1a624a5c48909991a1634287229293010c05149478f2e1e524a2c4590c11250e3a589418f461d5a49fc7a30db924f600a820d01620baa49dc005001e078a49cc15302a2019c09b8135126f000403c86730f221a4a49ac43f0c1119de00086770ce924ce3bc875092631e5c38e492f80020e8c33a878b0e2124b630b863892571b7416c4929914e228c493c37508310ece1d98014924b180c07984490875248e0f985a90a4124861f7848709a1) (ReplayFast.packedGroup 6 0x1de2589c44513e52bce2ac867a82ef04d40bb815086c30ccc1538a8f12c228620e1c45100a215ec1ba86390f321e6c382871f0e9e1ccc1cb839b15c6142c585850315f600e41b083ed0386178c20c841d08f62bca588c331065e1a1a208c411056e17da587c7990e3e1062581c8e316052c362738aa492a3185c4a84b0b89ce140a4f3c2a713cd2bd615380ef15e92c262f185228b4b0a242d244e98e2213a433b4acb8df62b945658976960f0ccc3284b0588061062581c7db119a25da580c5a30ca12bfe1a482e8902b0c5c18a881495fb15fc31b4777856e1dda57dc3d907be1722571c4e915c500ce0198ad112ed2be647388d10fbe25da445c5a10a3d1c4e4458677008a1c4a445c1b903ce085a16bc2d711160b6257bc4f50a3116962d285ca95eb0cc416c4af3818224ba578c7690b612bbe1588aed86920b9a575c8f300260024008878295d303a45124ae7809605f408e4ae586760ce43494ae383761412570c18109a12b7e00086770d2616943884add90be076c4814adb8632269a56cc36b06da17da280c28904d209b410b85010b952b5e14485d10ba609ac280821695ab1bec1e0c41b07821072569c403027211f4567846e95a30d8c1af841c959f100c232841a8a3705740af8652830f146c0c34acd8c3a0cd4565c5ab0ca12b263d487190a3d2b1e18c8838958b0a345604a3782fe120c1f88a3695870704560c31510cd2afe2d385f90c9d2af618c88c095770fa41ea4ab992d6172a55bc59f0cc12ad618c88b88ce3095c12a806b048219c4347497b916e25ea559c53111d5235e00488d6806700d4019811895630e5c2838aaf8e9a1c0a556c7550a0d2aae2d3838b0bfe100438587310ec20e641cb84370876147c1f68377096e03b45164aa98d961a245514aa78b1e162c4e0c87713812a960e0850495470ac410f821d036e079416482eb017a03a408c4aa18ac216e254fc2e705d605bc54ec0b101fd2a6e175827d035608324c4c9890b9528de51b85d095331d0c3bd4a97889e031c241841a952b02e42fb4a93851a2152548c27d04192a3e30e89b8951b13c42a48514951708340078a89800e0392543c61d14612a16295852d04fe16ea541c64f1503257c21b498b851a15f41f8898a94ff09d42dc4a7786ea141a51bc77b0e8613424dcc5fb137128c62fc85a70ca1231e38287748d2b139429144b58012231a257c4af096a25da205c05114610bd6198832f0cfa1a1c153825704aa01a403382f5047e09041d18677144e102c34a41a9847e13b40d440658516019412b4a318a8e087a502c4050835276e18f88169383004c00880090ed9269e192881c92f7004c00880090edd0386365870a81a703840698778929f15f44fc493d8e0e1aa21f7c3ef12ed23762a2894e907705fc241844f1076281246dc9dd12f6085a46bc01300221d9a33fc05108a6277a024c0cb00ce0ddc02481bf0cfd222e0f5888a91a70c6440e48cf863221b2465c31910f5231e00980110ef122ce11e89369117079c513487382321b744e0485986ee107a41dc3f10d4e28da410c28d0ba51ffe2e986c50ee91f762a484f10fb3145c28a83cf07091f5603e82a0812b01941f980948f9f070410f47cb8bfa0b5a39ac5ed085d15b62d984f70ad90d761ae8735126d1ed627985f68f470ae41a789a68f2f0f4c1e7843280af015c05147918bea10ca3c7c36708651e363008a308f17002c49e47898c0629da00ac7dd00291e0e3f587828f031ec43c047798fce1de23bbc7c10eed1dbe3e4876e8edb1efc3b647878fb2232a3b3c7b50ecd1d963f087648ec71fb43b1475d8f6e1d723a2c7bb0e891e1601689da876f1f541db47358fa61cd237cc0310df10da6020836886bb1f341ae438d87c60e321dbc7cf076d004e00983b6801300241db401180220eda00ac8cf00291e0e46d80148f031ffc00a477991ae00523bbc88b00291dbe45980148edb21cc00a4767904200523b2c8d300291d8e46e80148ebb20ec00a474590b2005239ac8c700291be63e5801487630ec400a436986d200521aec35d00290dae1b58014874f0e9c00a436786ce00521b6c36d00291bde37c86f68d9b1be436646bf8df21afa358c6f90d611c3e3b7876c8dd31e2c37446bd8f161af237dc7910e1d00063c8800080f31e3c03c426f8df609ba057c6fb015d007e37d801e8d971bec36546d78df61b5a36cc78d0db11c163c687048d771e5c35d46b58f2e1ad234dc7970d351a463cb86908cff1e5c33f46ef8f2e1bba350c7450d4102563a280948e5f1d1439747098e8a1c2234fc7790d3d1cce3bc87768e331de43ae47078ef21c1a35cc7a30d7111be3d1846e83531e8c0d446958f461a522f4c7850bd11c5e3c385e88db71e242f446d98f0617a235dc7810bd1157e3b3855e8d731d8c2af46b58eca157a237c73308dd1a8639a846e878b1c5c1e2469f8e320f12137c6db04dd1a7636c826e83531ae40d4469b8d7606a20b3c6b502cd02be35080ae8d2b1a7405746918d3e02ba04ac69b012901e634880788d0f1a5403c401f8d0e007a33fc67f003d28c61b88a308d6f111c35b4a438bfe290a49ec0111279289e01a8a2693c300244f04a2d86ca28b2502c44d140929de2228a769247180449149db86ce276a4e0c2a7138107d601b81f483ef00dc0fb45b187be16c225ec3dd0979)) (q (ReplayFast.packedGroup 6 0x181c30482b1128a115445289bf115e2d5458d822505ce0d2444c4b558f8a2d5406a8b4e976b265c33289ab8bde05c44d54bb38cca18b42614bb18bde18ac31682e70986199429485b8907705a40b5883a943b28743204baf8b021902494c3750a8215ec27e8415090219bc49487210e3e24cc3cc85030bba18da5d6c66913952eae20384b70bf6169c1c58a828ae315c43098638975316ac2d18976974f1cac1cb4ba58f2a18ea5d1c021005608d24dfc8cf115a15ec2fd85330a9a22a427283f1071626fa5d0c8cf115a16045cfc31510a52e762a6852e96332c641cd4b9b8af6150450f4b9988ea10b25cbc04f07ea2e5446385d092cf28c44b38524947b15ec5068a3d13952e5629d838b07312e4e3a186b708312e4631b879509912e3e3408436941714d42fc85a7141529f629a8a7c941b17ec2d38a0c96af15ec4534a7396ae2c6a531c36f0a0526462ff88cf115a14cc45087c50716298c0ba8189032e06540c788a5010e206c337844707e2264424481e509a21cec39e8941128e148c2ee863a94c70e2c2ff88cf115a14cc304843f08b6116445288a307e2120400e8399008604ac05e8b650956298c1a4883b94e60ba200ec8cf115a228c2408401071617fc29987c31136227c38087030e4e25044988a51149224a451584190a9e029c1b8801d107620da5c6cb3908792e2e1f884ce96e728c42ee851e8f4f1b94370872f0f4e2dca347c38b0a490e1654683850a2501ae03c868f00d525be4b78418944b0a945124b858c322e125c4c401086d2e1e1ca851f12821c025c2c61b12ed2e0e1b98502970306dc0218b7f850a08c25bec43716f7178c28f4b7989ee17da1f7c3f707dd2dde07984491432179c21c4b759282147a5b9c4390bbe26e21c2c02f07092dc62a6860696df12ac32f4b6d87e2151c2e849bf8b4e26fc3abc7570a3d2dae4f8860696d3147c3af875b0e5e1e9c21b85df166126fe33689be96cf0b6c36e811896cb100420d8b61086d2d8e1c5843696c324c439448cf919e22625aec53709ca10042218b5d06ea11d42818b5f932a10625aec443071617fc20084e506ea28cc281874b0ea61c9c384843b086e0e541cb84ab07d2041c26d845b0ff12d6e3aa86cb08152d662008415088624a25abc0db019e22725aac0d501c622725a9c2ef01e6255a5a7c2b51435045e0bf811696731cbc3af4b338a9e181a58fc54500a2255e10f895702352b16383874095872ce432f463d859228e415b82b50c792b06278852c95470c6444c463d87060d9a2e7c63d12da173a54bc8870c2e225a510c0c7091e28844a84a8b903a0c8442a4a2f84fa09fc330427784ee28ba532ca19163e1e22517c1af0491289e042834d02e22cca052c533018e0294425854d0a9e245c48885bf86ea139422885ff071628cc4c2871b0e422504383851f0b7e0e524c4c9890a0526c615882e6814b084420a8147020a289c4888549122e1144052872f1186220c2ff838b14a203a4079889705622d444b282eb068a2a2a08ec2b91361029646188830ebe289c48884510a92245c29985ff07160294351872714a203a40798a65112d0296364875f018e14cc5178a271222152448b838b080217fc0288451023a031c29988f111b21fa41778897062a219c53280e9022a10ec0ba87290e5a0124383839907d217fc20080e908761ca449880c7020a2c4c1e0847508fa137c0b880ff014a20ee516883a94cb0ac44b282eb06920794532891e944f0dd44418a270ea6230c56189f90afa2b02517c05108a2046456280f31546225a513c0c70d0a26124f8c51d0aa520ee291851f03d228ba08ec909090605fc22780c70a66289c44b811d109615342a7891712220fc4272860113ea0dd438d87210e3e250438389330e7e220c461839b0a061344021857d0b7a219c29081e513010476063853305de04744888549122e18040f7883b00a227c435186a50d5225044988683043a170c29085e3152d047624180c7023a27d2513c909090605fc0638a27169e212a54dca9b12c92d461588b1b12ca0bac0d583450419289e227854f12220fc44fa896f144d2d3e241817f018e220c46182b1089e01441f88a270e761d1c39e87a10d1224c408a89f501d224441748549065a0d241a08917123e22b43368a86944f132c26884ab0cda230c48f83490cc619942f7856905ce14a413f85b8823b113c392868902fe047408b871f0e7e1c84499871b1282120c29988f111b227c41ba804d008e212c2a6891707e2139430084d10a06248c28385bd144e067c2904b0d8e321b8a05bc0b70205011602280c50239273e52c82e705d208244e745778aee2c325a6c2b105d52d2e2038409125d12e621d843d081219dc38884b90d0d2d2607880ed126d0aa615482ab0001070e0e185dd14662d1e063886d168b0c5c40d496b8c9e25ac2e44b4396562d06429831510d92cfe4e58b3d92da172a59dc7330ba52ce62cf851e966f2cac2c28b3592661e6c31c4b338cca198c31585b8966317ec258864e965f18e44b685c8965b0bbc1b04b2b8b0a2a92594c52d0a56082e13f820a8e3b107438e8118964f140c2f18418964b100c23d8b0f0c752c8e22f8608964316041468a1e963f1cbc372497d92fa132258ec8170636213a4c2c44513092c6e15882c896331c1c3904b1785de222258ac2b7056a) (q (ReplayFast.packedGroup 6 0x79e00e8bbd1152181c0288549114e14cc44c81c3110e0bbc0f341eb81e6180c1778a1905b60cb434b81eb0cca0cf42cf80930b99169646788ad177a22a430380730cd2007422580510a92229c29981c3110e2e8444c82ef0f86227c37386cb178e136e50c869703cf1a6410f40738a02007422580510386221c079860317420bbc3e1889b113e19d41fa80730d121b9c5e381e680e72ef445486070cea0fd41f68501119e22b42a488a70af6007422585330386221c07986030f86226c44f87310eaa1df43cf87ad15c601cc5658379071e136c21d85a516952b2e2bd86030a062c2c2ee85e30c6e10e423286fb15962d0639b84bc80e71d5444c88cf115a2ef445486070a92229c2bd853300e6136c285869983822d0226dcbbd1152181c2a488a70a66233c456857b0eaa2b8c3cf87310cea0fd41f683e90a02229400e844b0386221c07986030f86226c44f8379071e0dd421e84b9114612ac30984550d32136a33ac501114a2ef445486070a92229c299801d089601440e1888717420bbc5df82910cea2f1c3858bc4978f03cc34486e702bb046c0ae8a18977f140445288cf115a2ef445486070a92229c2bd8533003a112c0288bbf118d19d628088a5177a22a43038549114e14cc00e844b00a2070c44380f30c062e843e1889b113e19d43838bc587362efe1ba8a0f114519d617786e30d52079e16d8119023607ac0f381878cea03140c34501919e22b45de88a90c0e1524453857b003a112c02885330386221c079860317420bbc3e1889b113e19bc1f88bc30a0205ec5df86e30f36286416d81eb0d260cf430884b112d618dc2d18479090a1bea5dfc01d113e1f0c0e188871742181c2998bbd1152152445388cf115a15ec337850102f60bbc079805108960fc45e1889911361a0c38389330e660e6c57185d306f22b5c349800108122f143518bbf10d92f16079860305de24fc3938a19087212c434b450185de03cc028844b07e22f0c08d86a30d521a9c49f86830e0e1ccc39f8a19073617245c585010c9a12cc19e4bc383060a4408d85d30e661aa25e0c1eb03ce24da5d0c8990386221c43685e7177a22a400e82ef01e62e844b98609114e10fc22a805111460dd438e80c716892e860e18887003a03cc45284491132070c443886d0bc2007417788cf115a01445d0866f177e1a944a38638977f046c0bf8b44977b070c443801d17730bbc0f7853f176f1804079844b07162e7c21d85e70bc60b6c586cb0d0a452e7e30087310e5a1b9c38c82db0bca148a5c7c5e7087515d62ba81bb125d2d6630080f30716294255ccab90ca12d5e3d2874d0a0526262bd898896a303040648000968f11ec4bb48c78ba6231c1cd4929817e19da3fcc72714a100763fc801d106e24a44364aaf8a062abc1ca4a738c2a2924561863a942719042f18a12925322643038945174214cc2a6854f114624a445488a7132a27fa515c8cf115a153c5ab49298c0e153c30488cf115a116c22c88a516b2228a3e2c931083100763fc821103861f141c6801d115228ac30488a7119e22b421f845b08b222944518401125128ae2a484f10c0a14b45948459000e06ac3ec49678b4e259a4efc37514811e36395843c803b182421f845b114a11644518401119e22b429f81c3110e180c1c584810f1a28ac05e841906e229cc3968741087603a4303801d07e2277c4bc804302ea04aa539c8a5071614fc0e1888703de180c46788ad0f86226c44f87070e32148c29284eb14e52b0e4a3872894e70e2c33783f113be16a402789bf144f2e3c26449bf896612b44bb478d880222941c581c3110e180c3e1889b113e1c6c390872712821c1c21d8a4901ea0fc43c6839493231c64390455389562b0a0e1ca7313221fe44df886d0c1210fc30382b1119e22b451388a70aa622645a883170386206c33788a508aa228c2008b47091e288a0e1c899137e20dc43686070a66233c45681c3114a0fc45908b9e96a3183c30888af0692265c29482e68387226453989910ff226fc41b86070a66182446788ad08aa070c4514a2790da181c4b98a270396076c0ef85110a1a2274429889910da2d144df8837051a29cc4c887f910da181c2998609119e22b45db8bb9017a2d1c5a888a30172115421988a508ea0fc450e4bb794e626443fc886d0c1210fc15888cf115a19bc33488a5115e11541a488a312ca100424780c70172288c30785f6944f21b44b989bf106e264446788ad163602f45db8853051a226418b881b177219a4457834912ca289c54e4bb994e6181c2998609119e22b45dc88a308aa22945ddc3f1091228725dcca7313221fe446788ad091e19043cc871f16252ede4368315113129ce4368ba1113126464368609087e181c29988cf115a251422d88a3114a10041f88929114e25cc454838b003a0e541b789910ade160442981db15ee29ca4c8c8cf115a182422d88a5087e251445184011252229c4b988a90c0e2edc090899111312ede46788ad10da182422d88a5087e251445184011252229c1f8866f090226fc41b86070a662c6c0ed885316ab0a3450e49bf8c0e14cc30488cf115a2dc459988a9114e15ec4df88a313fe1d4c3428b550ff2116c4528b5989022d625aacb711152181c59988a7119e22b42bd8533137e228c4ff87530d0a0dd44c28b47113126fe59988a710da) (ReplayFast.packedGroup 6 0x159c2b1865f09a6191a492c2b117422594385ca5702e22a72234c0bb1185066e39787528177182421f86070a662dc45a38b3314a6066c196834b069a0d0c00e84690fd223c446c87eb11e6245c44b89b309ca0a9c044829d11060c5c41780a511fe1154484838b01e61c2c02189250202079405d8230924b180458682de8e1705fc1f880f3071618045ca87010e1624fc39389410d120b7c492843d124604540f884090966031449b40bb838e074c16382c30f0602ec0a283b50c5a13ec4ad446996e22ccc3118609087e181c299831f063a0c64234887b10d621fc40b83f109ca18045b7810902220e2c4ddcb950e021c9c4a089ba96df213c2be887b02fe21fc30084e510ea1ef443886230c1210fc303853316de27fc43c838b171a1d7c28f859f0cbe130c1d483b5092e16643234b8d81e60e2c2be860107e21aac384872f022a0e54492843d008e0dcc2558a2b0cbe06f42dc855716952dbe30084e50c1210fc30385330e961c9c4a0838b01e626ee28f843d0eaf167c5b7446988aa21e443f8817059b031c2df419b94a618245a382cd052a0d6c2348623063e198c26c819a88d318243038b4711060c5c0cd882f08aa029447f42cd96e2182421f86070a6619243ab860f13fa26ec315862d0fd223c446c8917112e00742dc8aeb09ca180415386650772220c255831510ce15f41c580f3134a10f42d085a90e621ca439687270de61d3438387190e7627fc29188ff059a283c48484c307e2056c1cc804d022625dc265846905f51d5e5b88bdd0c1210fc30385330cc61984255859f0b720ed42b08757122e225c27289a58c020e2c0798b8d0a3d1d5e50886070a662dc43048647063a0c64269887b098601f44d2828510fe21ac42783f109ca18041c5857d0eae17325eec7eb06321efa529c34914a62ec601e803f05d9294e1a48bdd14ae0f943038bb10c12294c5eec08513262e845edc2bd01fd294e1a48a5707ca13642608a5314f1066e03f8085052a066a5d8cbb1053a08a4043817105d92ec61a4860706b620ec5d8834906b620ec52b8b71132e16e41da84c297b3114c5ebc3f10cde1e52593c63f0f321c7c3a78b26968f2d1c5e9c80f17a61fea5eac7570b912f4e18c87f497a3198432f817309852f3e1ba84e5179e27fa5a3cb3310122dc440584e50c1210fc30385330af62d1c337880708aa20141ba89ff0bfe0e2c5e7c74b155e25042e0851e968f2ccc404857b16e2202c2728609087e181c2998b47100e0fc42ff838b170218e430785df0c2e00745e786630cc212ac2cf84371672147a5e7c3430ff52e062bd84e50f261e643cd89410e0a1d3c3998523073228d42e981e5170102361c585ff07e2287432087930f321e744a087050e86147c048839909a213242d0808d137d2f262408bc913fd2d1e2bd84e5087e1ff43d7880108aa20141ba89ff080217fc1c5874b0ea61d3c557872712821a143cc83ed07ea10ec21b851f083215c40b185a9168d2f362078bcb0bea0b225e5c1c703a60daa52ac931128e2952589cb130c712f263a88640978b10c421783cd070d2efe0058003001a1dba5dec03d007e0baa3cac17f091213443ca8640974307fc1a882e696d317fc2ee85df0a462ce421d4b5d8af62cd451a4b438466008c11b4a1b8576286a4f4c2bb13d105b6584843a816b02d40b64b138c2e0072585c57b167d1c8e063848f0e46106a565c0c7091e29b20c3c57b030e28d2541c333150d29f6217842d01aa0d9a51ac57b1457139429a850492df17e453e49618bf603cc199896f12c226e2508c3e707ca197a4d2c08713660d6c0b586628337066c1ad496f854e0ccc16f48d789ca14d4290416d82da03fa467c48f16250da615d8368915b242c3348908915708cc04e82348e1b1c342dd48a59046235a44fc96f0991226e2a6860a910f0e2c2fd844709622da42ee85e3150520de477858b0b1e12d240dca290c6d13a620e85e30a05139e27384e88f870a7414a8a59010e03ec1764699946a269234bc0fb026119d60998169025d169635e86868123098c12f8520811f023c04885d28a0300641be41a181ea0e2c33b81a10a45136e00e88aa867b2c2421b41eb969619ea0e1c9dd03de179429040738bba18fa00ec8cf115a01cc41b860716e2153c51588a9114e00740f5866f11462d74452401d89b600744368899062e206c03988370c0e28ac304843f119e22b419e873d0c821e643a781c31146115450888a489b721b444c83171036182446788ad0912123c452845511450cf64368899062e206c03988370c0e28ac30488cf115a1d344a381c30c82228c24484551149070e03981c3106d07ae46788ad0c12115433788a48387153c0e141e7846608dc011805c8387229c03988370a66153451589ff1151061e3a889ca82bb0e2c21e4073803a070c44382ef177a22a45d086070a66152445380510896140445280730b4a1c2c0c3815d03ce171c5e2415d81e61b04364893f0d5605720c3c8cf115a2ef4454860700e619a444c801d00a2152445385331742070c44382ef0f86227c0c386a30d5224fc34184da830f2ef445486070a92229c29988cf115a15ec2d2875515c61df439880730cd222bc44c8501003a112c02881c3110e03cc3018ba105de1f0c44d889f0232046c5a185e3087212ac0f586e30d06079c1488289030d)))) (q (q (ReplayFast.packedGroup 6 0x29aa569c669167d1be63108ad286bb1be41ae44af87ba12ba5a3c5ff168d2c2e3348b0a926f112c49b42cd8a6a0b324b0c61d12c1186e30d8baa9697003c5a74b2586c62d2a2dfc53b0b7d02560c08094830f19a40c34a1b801a286a506c535141920ee2218b5886a70d4c41d478b8c2a2c920d4c2ad03510a66002878a839f0a640e749ff8a6e27fa492c10512492f9640a8b1c8adb18ac2b644b591de12d236dca190dce1b6a5f1c4e508020e2c22183750a4626464c8841c93ab110c1c5840109ca14dc1ba85070e961d4c39387090d0a10ec1cb841d01d2010c05e812e841f01644ea823904e6083a3e2c7c50e050fce1f98183073224f649e811a97c30e2c3a587530e4e2dbc384843b0b420e541f68b4a8ceb19d40814bdf8cde190208bc0f30892045a5cfc3f10a760e52584c2db173e1b8c21d871916112f5e3a8863e974f01f402d810302612e3618a81e2970304b4097809b00bd2dee1e383fc96df14ec1c58b478e4e25045bd843a96770af43bc4b1384062c4a53ac29d14e92c661ba841c86830d0415c82e6839f073c53a410d821a2202589c54b158113fe1f884530cda18442bd84fe92eb15ec4e5496b8cda18442bd848508f22ea44b548c7910e22fa455c57b165d149e5de8974871b14cc303438589e214ac54283ab0ac20e12152c041071908d6455805d046904360868835110e2dc443f41eb966620d2086c60710de114c08682a510fa15ec293848903d60a3458e45278c220fc433684ff89622e42152c549162507ae30883f10cda2e6c43e410d90de151c1f88b190cda220c443887f12e621f408685ef0c1e2dbc0f582e703ca0144229831f102e05fc18e84b1109e133c0e087470d9608620f5c32d16760a92086cb1910de220c443887f12e621f42a3805108a604342cf85a3167607ac1968341003a18745b782a587e219b42e987710f4226e20f5c97310fa2cec2a383f10cda2dbc463837303d60dd443c41eb96de19b44b9887d1676174c3be86cb0ee218243df87bd10e221d41c685fb09620c2c00e861d0a4e17cc15282bb057a14c43b681e5002e086427f81bb03d52cee2be8b468a4f0b9c174852701d217dc1ff84210872191c396856f1675043643783f108a619b45c087710ef61c9c3d087430bf612c459884cf0bbe043421c4b8196da2dbe1468b47863a213a58cc8810c0e2c342a68b13910e21fa586c86b05de20d2492c027118a2dc445f8b33117a249444388ba956f269c46149258a7617e4506838b124a283c45c492588960dd449248878a76169c336888684b309642b0859a936b26d454346958a6e1a5250dc00f1435295e340843c853714dc272829a94a7074c0718b1a93eb0b4429149bb86e60de4497493789ca14dc1ba8b590336141a0b7c2eb02de0b9a492c7590ebe24c43978985021229423fcc375164d009e5998111004e22f2234c62f069e1982013c11110de009c088860908d2115436c857b087e181c2998b71168e22ec5eb83f1117e20742ff838b1702142236cc66f117511a65a38b710c0e14cc304843f0222009c2bd84688a130c3c589446991721b6445f4111804e182421f86070a662dc45a38a53022215ec23484550a1221e443f86d993fe17fc2df838b0e9604243fc4509862a0c5c182801d0c2e142440c882b104a03cc1c584010bfe0a9c272888a8a13185c2bd86d90c7218fc247888f10ba23ec46487d711be142236cc57b0f321b64447885d11f623243eb88df126d1b663a7871f06ea031c27444698c120444303853316e21824234887b1122241418a885f060a007436c8317104d1b6630087db11c6233421f8617054e2494284c2a70c2e1394300857b01e60e2c49b863f0922222c34d85090db2157c5a5450986f207140338aaf0b8e142234dc2a709ca18040f8823f037a148c34d8758911710ec38bc72f0e2d157e2d082410abd1b663ad888b0db124de1c582a70c2e1394300857b0f261e644a0867b0e9e148c28f8a350a0607c42d081c506e62d2a492c4e50fb6238c466857b0c722d743c98799037a07144a0867b0e9e140c1b9838b1117222c5a544698af6182421f86070a662dc433783f117ae11a440c882b0c02205c182801d0c2e0e2c5c0863888d30fc4337857b062e0c2400e86170c7221fc2ff838b17010446599887d062a21842c0843f062e0c14414801d0c2e2f5c481845511f202ee200848f018e288a013cb33004e244405d831910f902ee59988bd004f182421f86070a662dc45a38b33017611a4013886f117e22242ff838b01e6249445d845511720dd42df8a5102222e9a492c8bf071617fc2728623087e131c1f8845f124a24dc4dd86630cbe167c140851f0eb21d7c3a688bf116a1f1c458862306462b6c42a817f171926ee25584c3134a05cc55b493787520ed424b864706461662492c38b0bfe042408889ba84570dd41f88b1913e902ce31186630cbe0a042dc83ab076a158419284a50c8d009e437862314222dc4304860716660ac4191802705920c94112822d038e074c11782e705d60d4c01e80ff131e02e42fb84fb07560ed42b3806f0cbe24dc261402785622e843118a1116e218243038b33124a0d4c54e82eb007e07ec1158229131e02cc56c80e3004e117c49b865f0b720ed42b38413882617da49bc4d909ae028a059c62301aa02cc22f85f709f6) (ReplayFast.packedGroup 6 0x230c1938855070a19b435b88bc972710043d287ab12621cbc5c943858a920e125fec1c703a61de25bcc62516f1296627c8a5891d7003c4754bfb81aa038c56c4bf78bf622125fac20305d92fce10187c294d318ac5344bf184061f0c11b4b7791d22fc43bc41dd83ba14625a1c043017a04aa59ec1950312021a59dc43115c300945e24ab38e060e52554c5491581299e2db89b694b3081c2964a4d977a1b7425447b58f6a25c251ec32d0b3e12ac3324a2f967a18e2508c44d0831273e2fd88c4916f17ec45b49b7854a14c24d9c5b309ee14c24d7c58b0a310da62f982030a5a2d0c1b4498f8c561ed24c6c1ff010d0da615e836891eb18ac47a498584fe0b9a4b8c38306fe0edc008801306cd2466250858f135123d62d9899691e713d42fb48ef857226da475c2070a4d23a615d8b3a91cb17ec48e48e1945e083246bc4c7020a117a446c475111922de2ff8918915703a40f2832d05d922961b7839a91431804448488d8ade26a243bc6230cbd216e2ff88be908b17fc415483f8c06224a411c5ff10c5200e22a8603112102ae055898c8b1b02ac2c647c381561f0a3e8c0ab139d00260558008802302ac008429381560a4a009c0ab00251e9e0558a588dbb02ac4c745db815626ca254c0ab135d021e055808688db12045fc402d885a00b421743f79266140a1f3c54111550f962a6854910890f8e2eb857d0a862a921f0c4cd077a133a055c0ab11dd0b762a68970855712c43d340ab916e0aac5b888eb05ba1b7405588f305562dc447582dd07c20f9440183e311d2221c47285db10460b3450788e085bb02ac47988f50c460b721ebc38b173d04461fb8ae0815723bc43b83e311d20aac45b83051142181c299854d11d602ac47a8669147902ae45b831510b60f8c474811107ce1824526832d06b22234055866f11ca115425440ab854e180427286170af61f441eb863916ba1e4c3cc81bd127e1bb433d874f05b20bec17c8503015611b412089ba87c72ccc15541118556044459988e882230f8c47581110b4e17e4334861110ee22dc2bd89cb0f260c144a087a11142235c518833303ca0cb44d8888c82230f8c47582ab116e23d408889ef128a2ccc47288e111d219bc2bd8b7687cf0f941f386648dbb221c53388e487c72dc4155c2ab107d017602e8230875f15fc32042ab855623ba1d6c57f092219021d2c5810c710aae45b8877075a0ebc1d28ab31552200c1f188e1088a229444680f317e6031c0288bb9023223ac35282ab126223a41ba898487c7283c5548803114a223443b88e507c619b45fa43e39552200c0288453114a223443b8bf307ca0f9c47a866514220cb41f183ad075e0e9430180f30dba05fc5594bf5965a2aae18284da914b22944018aa994ce2fdc47248a590ee0eb41d783a51556239418b88a502fe21dc3038609149a23d455588e50cda10fc2998bf300a20c54258885b17160a3455487469557293447a8aab10ed2fce5fd880305de22dc4468bf310ee2fd44728bfb100622dc177888d1557283c0288aab055623a42548175141e23841ba844b075a0ebc1d28193114a031c4c287250d122ff2555ca0f11c2112c3e883d711d62aac34484a902ea2ffa254c3e107ca137c18c831709512ffe50788e1075a0ebc1d28193114a031c5fec11501d20d644b24bfb97ea239453388b697eb2fd444682ef116e200c5fbcbf7128a23825fbc3f10a8e21dc5fb88f51422183c31188f30cde0c54590885a97f30dd42bd84191387270c31b4bf78cda221c47582ab11d21adc18a885a97eb2fd447a8a4d116d2fd6258866d10ee181c2998609110e23ac15588e917ea0fc421f83ad075e0e9440188b7062a0c5c42d88a5051a15f40bf85d315322e2a5fac88711d60aac47483f1096219b4304843f075a0ebc1d2894511c210041ba889f09061204452832511e50aae2a482aa94cf116c5334ab3862e22921f1c5eb07c60f9c0f281ef15651f2e15387ca97e723d4526c3e507ce2932533c19714cd268e272838b134627fa526c3490cc90aae1f183e7149903ae15580eb05b5176e0c9849f09bd0b761f383e50cbe23d216ac2dd0bb60b525f8c20705cd2fbe33488c497db243c2bd891a937318444dc458d8b1a2fb2463c8bb118e23125f6c59100252fae2bd850a97d3013c51d47cb86661f2a502c0c114092f9e1f88b208d6f0dd435b479187061e425f0c481083d1b562c281c10da91dde15a8776979f194c136864e8ff316143fc481b9262251c40d4bc9891e10042218a6c97872b641d983b10c651f3e2a287ce8dbb046c36e82dc978327f424b86469757016c095408d8a7602325cbc5ff1781068630081a09697012c5d54aab8a762aaa4c5c291172d1ade0e0898a87e701341f9422b889a08aa2cec00d1695165e240866b0c2218ec3c984410e4e10042fd84b10f321c7c20c879d0e861ada151c5970756167214fc29f00fe0a8a046c66f01192f0629d8be0834300d40d04bab87ee2f0a555c44315551c4e177871295bf0f7c56f42d785de0b5a584c60316112ea629d8bce972f151c5cb4ad78a862b5a51bc451146d262e2a3898a93ab17fc4ea43f388a60fca4ddc35f1375269622589a4845715041154b778a6e2f225acc3df17510fbe1ec83ee937f0f744df4b4f806e2f025a4c60316ed070e30081c2967f00d45a44a6b87ba)) (q (ReplayFast.packedGroup 6 0xb1c4374267866a0be41338650929b27bc311809285eb0ea41da859885af1b04361893f0da2279c57a806504ae1a4c17a806705ad19564ca89f68c9f250449f85a70a7a07bc4a642618c9e19541308b848ceb16144ec412f8cea04ba610c8bd10aa070441c4a678402299a601c1df03960daa5d9c2b1177a2b625c7c16901fd23864b9820d11c2021413f8bb291c325cc4704ae587da0fd4572446588ca10e25bec7310ec22df22aec379008e15725a4c9710a312b562bd8bd8934b0f4c2cd44678cc2163433140ad8b0a185c15386010a6e139416c86df0dde1d344a386bb05f20bec281863f015a119c120823f13751636255859f134913162c6851888e311c42624a658e020e5a274c57b0a8228cc2ee84e8919f031c467493d856225941758351041a003c00381ab01ca2c6a36ec0870dba16dc33047378c062e3a36dc4ab137115ae5a4820c834f180c0d3455d927a0e5a235c34f05cd069e30b8445080203cc15382d914ca1b6c36f86e507ba0d9437789310e5e0be417d8c0308d605842ae81a7097a1cdc5a88ad484f715ac13d85b8882706cc0078412835306e40f481a8983f120c0a844cd80fe2e845ed84cc983b15842b5825a84ef15ac13b43af89160eba602c615180915d6156823f138d141e58284e70a0e15d42814b0588f62c1260dc00b00061e02155c0f3089212c41554b578be213e453e4b4985622a7c042827d153a259235ac53516ad0aae1558a190d6a2d22216c5ed0c4a189c2164a6d90322ee441546818d022e2a2c4c0e301aa1de22bcc5890af20e8a201c47b080629b2014c029086530662a7860b03aa2c6c21580e301aa0db428b463181c6035400a42bf8a9213c4295820b1652145428b8423057e18c260bc89117722412318c5610bee18c44b84c1189d6147a607c53b0a8e211a5c7c0f3127e1c9c5c78a1894fb00b453e4583899e2b141cc43bd86e6160c1de8aae97c7119420384368d33161434c40dd81a203725b7c5a70a76147a017c02f06cd10b64b8842c8073036c0ef82c8806f00e401b8522818b160c281401f818a007a107c1d7041d268e2ff89a28abf15cc2af408d888e0232572cc0f15c90c9e2ff83268db7180c36d401f86f2007a539c47914e5259e2fc8966867b17fc19e4991888626424d7c5ff135d0dee2fc837a82bb17fc0ae44e786ca139a4d1c5371345187e2ff8b6e8abf187c2af48eb857623aa5d5c5ff17c526e62ff8c10853717fc14d466b8cd626e21e8c195175500a61e880288eef0ac43bb42a985520b625abca3109ca2d5a5d1c54f03aa08d45d183ef13c130562b184fa944b0e2c3938a45144927de22189f683ef1af40fa41a3834607da556c0510439007e03381c5008e007c5564ba3974608d259ac541166913a62bd83750c721e6438f874f09d128964a084e50d2a289433d4ac3958610ea59ac3750af62cd45f54c1383ca0862608c40108862d8a602c47b0c752f8e29b8be29617169c29a8b0a96e715ec4ff4b398b0227d62d38ad2935f110c1c58a51167214924afcbfd1091249e069882c8d6b257c4e2424384861ad216bc2a905ad148659988bc84d309a429048c78a82140a44dc6c30815165e2a682030465024e4628093117512be247882687df17cc164420f800e083a1bdc5a712821e845b94327871614dc27286bb11161d644fa42dd856e033c164420f8a9e083a0c0c4f3135d024e0c0809311820b7446341819172165c45c88c101260c9c45a88b10f8e249c44d886f0cda22fc188832315b6169c44c88550c3a0ccc1538a310f5a1e943d586f312621d0c4e382fb047a08fc1208135026e04e41f7844d090625f42688181029212bc343841f06f619da493c093118210fc4378adb09062dc420088bf071630145998729117a24c44934c0f87be0f7432a4327864e222219ec4470a7e0e2c19e4c0d8f2618ea049c8c1012618225c9c54106ea1f141ca4ae596b22e1432847dd854a16b23e5c1ef0f9506160e581df0ef1024e0c288bb012610fc1938889117220743ee886e92c72ce429147dd8fba19b42588483181a2e4c4618a8f062222623eec33311320c442cbc5971185024e049818588b22302014c029070d024e45d883911820a940a3843f064e041445a88b10f8e222445c84010962192c461866b0c2212046068b930126061439e88bf126216b420c83751179192e192886e8b5b15243ee420b8a5a14ac0d5820a87c30acc4b1418586720cec25881ef071614fc602872d0e4e1c1c38c873b17d214940c28ae50c9616b41f04c0d896212045c989b887ef1c842ee83f68fbb13c4594852d000e06ac3ee4c0b86ea2182604cbc5005e10c2603cbe9137d037606e8778864f230419386089763221c4154a9189ca14e4595499188020dd44c88a0c8bd3283438c85e8931b071c0e980148f1f036c164451b86d61e3a0c6c05b031a04aa266cbb1131a0bb2193c327118d11de5488b4c81272f3c26684c90a36024c0c24035806a00e421e43e1899a0f8423b86fa980b12c45c44c03806a00e45284b79892e12842108b790bee0edc004801300220db2193c86f05620c9c1018b71169a03e40908bfd05910c9e19388c09803008c02f4bff819e036c3bc4327864e1164152843f070a231445d88b9103a22f4258840109060dd433683f1113d0c9e22c82a5118a20e445d88b90b2e) (q (ReplayFast.packedGroup 6 0x1e1c01e843f08b6306c018c0310f7d183659987e080631f243bb80f30fce00fc01d87cd0fa600c45b88b331302202c3f087bb126e0dd42be81c5037a2e5c4ff403d801a002c00187870fce00ec01e87c91332183460d854d0a9e202c3f0890d0b7d0aae006800300161dbc155889f0f6224ac3f084418fce00f401d899907520204261800d0006002c00a89450f0e192423686630686227422087eb06320c7c1ac8a6e88831004220866f0902185c5fc446d8802110430789fd0fd619bc236492b801a000c00587e7007a00ec4cc80150c9208441d583a9010625cc60785b917a2183c4fe83f10fd619bc3df831516421eea44fc89f0fc2278c21f80510eee0bbc0068003001603cc495878706ea10044c1c71d121b24343df492b913e1f844f1843f05560ea43f387770106020403d800d0006002c22a8015098624ac1538a4b068618bc331492b87e21ddc079860300a2151c177821f122e1a8c354893f0e660b6419686650cc6167c31187eb0cde23ea48bc00d0006002c08d817f06361d9a10fc77701e6180c028854705de0844041807b0f760a840e0828d163e087c0ba86c112560d6a44fc2110fce1ddc1658bb90fc61f742a4837f13590aae1d587e7010616ec4d086090fce260c3f1800d0a921f8444f8c1b00a21ddc1778041007e14c42f982110006002c21f82ab141e1e1c079837508021c743df80bd171a0b22155c777001a227c60d82ef122e1fb42fe8083010201ec3e687d30062000c00580150cda0fc407984b1165a0aac525833b06161fac2bd84ff169625aa44fc7e70fda00ec0068003007a002c4cc80150cda0fc4258844713c611643c383750d6e100444f874509020c743f549e38c121f9a4c1c98312aa1ec24d0c083075616ec020803f001a14bc40589551836260e5dc877692ab1fb43f3803b001a000c01e800b1332221c00a4917808200fc299853d0a5e1f8a48ac533008200fc29f85450fc62b043f0490d818e0c5c3b349058296046a47dc57b0b911d5e5208757170d1dde3bb87be8f832ccc3db47778f82000c3bb8bbc917f085453543a58c2e0e92454c62312a921fe5ac8b30899b02142664863890226822b8c4790ae2272c32084850df62bc2092cb3d024a264a130cb5904c2172a201c6150805211e2c08b54901721fc40588be804b116406f8bcd00490ade15b898288f3185423c863690571604410480b901627b4405830511520c6448b8617062a218c18b882b120a122433789e3122a181c4a2853311f61fe41f8890d16422ccc42349e3887e278a405c80b0632245c18288a90c2e0c544318581122a0c5c4158a3d120a1824507843f017623ea51ec31510c60c6448b8581062e2f6441549ed93de245232ac655129d279e33682aa93c7182448a44c581620b22213c40d084e131223bc2b1001e03e423b82e893bb16045ec418d81f20af40c68a4c92a70bec4a98638898b17c420784c506d519d64a3874d038219d2463c57b118d27663a6894713c5273e27889ec837f06e40df892e937b12243378bae92d30d244b443ef8706077c1f78518934f269c5484925924a19642f18a809167187417d89c7026a04dc45949a78b0a2f5a012cbc50862001401249958dc61b9438c872f0679252e06f812c818b10242038b25137603124a1c29b128628aa492cac90cb10f0e2c382570786142a42cc5f507fe291417547378b5207b42924691809e0a46148821c8c771874583441f891e18dc3ce80c70d0a107a154c32d055115ae30b867a899701340c1811a877f0ac454d4167896604d421e895d02cd0e4e0648858861f14fc556430181e61c9c39b8b47147a10f212cc415098e024c5914161924a2c5c41c412f8ea22a42059c2b7056a1dba012c025025d024e0b0808d8126023405988c2811b27bc45d844d0902024c3e388b51162100430385330a9e152441c88bf10b61b641f8838b14e6289c13c84b306de0dc4046856f0b0221540ed82dd15ee14643b785f30f1d02361f88a1d011a13ac0a942398702096411c427994aa2aca0a9c291051225da049c8bd13de0dd445d844d0126230c240840108321c7c3cc81528127024c45d844d06ea1004191830f08320c0413c871a861f120c4d34279882a09e2049c9cf0125054e2bd89ef02a505864a288b882a722ec36c86390c82185c244889902830c3c40e40a982fe113c24780c7116a22c426587290d4a1cf4268894b119e1c9438f86b30f32307c0a98951180a18ec0b083bf0baa177c30983a30d6205040548115072610ea265c931128e29ea10bc33705f6058432942158b4230420e8c2b1137906862a781d0816727bc45d84410342105410a8973166602ca10ac2a501260e1445b4213856215ac54f41a193de0c9445d8483103902ce059883907e222fc29d84ab098e216c188840113720e2c52184db0e621ca4396872706ee0dc437386cb0e0e1c6439d8b9517d2132c10b82150426068210bc4ab0c461f1c45a88b10a4a148c2cf85a109da19845b281730986118c4978325018620720d0c93108021f1c45a88b103422224192881d02f2265410b81e503d207b45a6869301d200040618137055e1a424cac1b7163602f420d41a187160a9c4ee81ef16222c240d08216860321545b88973117a30841ba8b5f129d09e639388b9117e26e425580b2848f0c0413c82468ca3) (ReplayFast.packedGroup 6 0x1f3c36086c30d8a24fc393874d0eea2a942f285e305b610ec0f2852f0b3e0704285838f0b99019642188cb120618c4164806503c6045618a88ba80cb0b240db80510fce15ec46688e3000a005c0ec885f051a22ec1828317003a209c16b86c30d921b443a689d90d56019412a825715c6053c0a6823d167e045216bc051020a1f3c10c82ef03ca149c448414b854a10fc46589030be60ac415982b51122200c00e89090a66153442188bb0fce03cc2bd82ef00a21f6c46688e3121a0c5418b885f104e07043e78b1f0d860b5c0a589d8921b0a3418a885e921318142dc48cb919600fa470c40f0eae108a465cb33020a210c47a853f1176210c3f3831510be160414688cb069225944d888e1040a003c5c780ff0faa0d6a465c7e713ea242a45bc90b0fce14cc2a7884310470a3459c47e79176232c48447c38382253a3dbcb5b13f100e615880388f4f17d42548195068a01ea3c0c08306b51dde2c589a88ecf0a343e7476594022b1433f475d871617fc528819b13fd16be30e83350b5e24920b6c04d14750496393894102d9000e0018124804b000c01244278006109a3abc003180500be001802e8dbb000c36e474580063062369c003116d18f60018a7c8bb7000c5e6451b8006146a2dbc003104512a60018b3c88db000c3db446780062fea055c003015511060018bc2876f000c3e143b380062f2a1d8c0030b6d0e9e001863c86db000c56c429380060a4a1b3c00306cd0dae001836c86bb000c1d8411780060eca050c00306d5021e00183a68107000c3d340818006176a03dc0030951010600180a0807b000c043403b8556152428b4031945218fa006c5e10bce288a005c4810cde15041ba857b14262432001c00d0016000c01e80150e8a221c22087e7001a002c001804100f61e043b7803d002a114c1f887450a9e1d9427285330eee18043b18027006203cc5db838b0076119c1f981f303e20c043c1832d06861a8c380831f09b62e543b3804702fe045c0b380bf06b900c6018862b0c5a0eda03dc00d0006002c01e801500821f9c22083f10e8a153c3b284e50a661ddc3008083010201ec4f1843f08b21b4c443838b06ea11b420087570ec51d1602087e70a9a1102020cbbf001a002c001875d001a000c005876d007a0034001800b002a24541828319062a136c3c187450c2e0fc43378b20807b1f9c3bb8083010201ec00680030016278c21f845508b61b4c3c080f308021dbc01e80410eb9147628e8a7e88ef147423b427b8a3a09ea405ca6710150efe28e83be926f273c40542138a3a084a495c51d1541245e28e893c8dbb1b7440548f58a3a305a475c51d14d90afe15f880a916f2d5c405489f8a3a305244eca07101521de589880a8b2f165c405485b8a3a2ec2107c51d041d21165bc880a8417082c40547dd8fba202a1c2c385101516b62d6880a90472fcc40547ed91d6202a3f5c51d10b51f8e28e882286d30da440547e18a3a21123e9c51d116d1f465fa880a8f9b29a440547c991ea202a3e0cb7710151efe4d9880a8f77296440547b797e2202a3d8c9b710150f961f2880a8d4b2a14405460d935a202a302cb71101516e6594880a8b6f1f4440545b3951a202a2b6c56d10150a0e141880a8533147414c45938c0a202a104c20910150806100880a83fb07f44054207840e202a294c529101515562db880a8aa316cc40544f989f2202a101c203101515262a4880a8a97152c405454d8a9a202a106c51d041914c628e85b88a5f14c4405452d8a5e202a295c52d101513ee295880a89ef147427d44f189ee202a155c4f110150a8e28e8550843f14742aa403f92e6202a018c03f0fce0034001800b13c610fc22d845518361e1c10f80310f6d087e006803f0fce116c60d800b000611543c387c908021ddc079843f00830bbc02887bb0fc20dd44c1403f8f620034001800b002a0aac1d583a90fce1ddc041808109862efc020859306162274153803f0f6e2dc430685b910ed00fe5df803f0fc2114c10f4041801a000c00580150fd619bc1f887b10eee0aac07984530ade1f343e9803f0fc20a8c2a0803b0fc61efc3db82ef00a2245c35286a9128e1a0c383873307362b5c2b885c8807700fc3f085410cde0fc422981050fce1ddc006800300162ee4443838b0f6e1d8c013803a807f1f9c3bb803f10162ee43e0403f8fce010401f8aa88f771f9c3bb82cb008208445dc85ad0fc51ec60068003001600543f38777059601043d887bb0f6e227c3c38bbf126e1f8449585ad0fd924de2008915055615bc5ee890d86ea1134337848117f20fde1fb8418913f25143f347bb8fce020c040807b0f761b4c22c89e28fdb255440547bb8fce0eac0418041007e2efc44f87e7001a000c005801507560ea4041864916661efc3f085b908da2f42155c00d0006002c155876e8883181c3f342ab8f760ea404084c305561edc3f3800d0006002c00a83ab0106111c1f88441183618340138b330f7e1f8440585b90716197c31187eb0cde150401dc7e716661f842bd87bf10161ddc301803f00760c043a58771146a06dc5bf85d28c1b1f9c0418041007e1fb42dd88870c19110615587b707561f9c0418041007e110444fc5bb12aa18365ce87e288830aac3db87e7088218323dfcb710fcd1eee15587b7007b00f450787e6807b1f9c00680030016))))) (q (q (q (ReplayFast.packedGroup 6 0x18d447883df07b20f9a096c197025918ee22a8608860315ec18043dd907a2ccc57c43bf87ba0f6c1ec83be8c6b21d418c88b484c32bec13046318bfe28920b3c17902cd16be2ff85ae8bbb185c4a942678c3a099a10bc61d042d16962fe89e68ad717fc5be432986521532284c5f90b4905b6229816c89d317fc5b144e18a7a1cda26fc5470d21132e22984ca899b0d4426644dd8bf22dba263c66912e91176263845c894f131c25344a5898e129222fc4c708bd0fee26383fa8987131c261401589c2005226cc4df0029135e26e80148333066400a418b8316005224ac4950029124e2498014832f065c00a44d589b20052269c4d700290fe61fc801489a3135400a44c18982005225fc4bf0029126624c8014893b127400a449f893e0052257c4d30029115e22b80148937126c00a445b88b6005222ac4550029064e0c9801488d714a417343bf8802277a1d7c9ef00290e1630483dd07b60f6421f845b002a1004240866f144d0ca61ef83db07b214cc2a788e70af619bc180c4e517a90b964a288ec85670f7c1ed83d909ca14dc1ba8b8684730f741ed83d900a214fc1cc87010e4e250421b85e3047109d600a8a0f11d908e61ed83df0a3d083e1f5848509a107de2258b94824712a40ff81231325078e39085dd1266231a0ecc4e50a76085434a851f0e2209ac0fb401590f6005448341cd928e24c4247803083231c4c10e804b0d0d063e10682e6831b0ad40e382c8829f0a9c2b5414b8562264c1e884a901060b9409541298a760e2c5b44115857211aa05ac7a3016a23ba06cc18f06b5019627a836a804b0a941c2401581b201944038015056a1f9c3048945007e10fc47b89030af6045436c802509d21e6405e874f059206dc4fc411580ca201c06c803f1206251447b8609087e181c29987e7060a0c5c18a801d104e052c42f40d980ca201c00a82b5001e0364421898d0592037c05e8007022a13d40a7411591ee1f9c481857b09ca14d451940d980ca201c06c894511ed036645d87e700ca201c00a82b5022a072c16480d9104e123c05e8305062a007442f86170b0218fc3cc871f0c1210fc4f94025804a1f9a08ac21116d500960c68640802b0194403802505ba00543c780db163617bc2f987e70c6a0734481894503b2210c2a387dd022a09442c0828d13ea242c304819100aa04a445d808106b6198413a82a083231f9c0128065100e0b7400a80db163622443c782b3003a0734481894511ee18d42f981d910861f7408a858103de22842a3861703c6167c1c583bf0a4a03a43ac812b128e06420f1c02500ca201c16e80150f1e17cc06d8b1b11221f9c0e689030c6a076442189450fba228430385ef077e22dc074866102560d6445d41d9841e153c02c8a15054a24dc11c84fa839b18242a087e70af60194403802505ba00543c782b3003a185c21f845911ee0dd4593848f104e0c5c45d418d8a1212ba012c0250c0a063403288070602240c16381b70fce078c00a8315061a1b6400e8617166a23dc22c840f1811063603288070602240c2a087e703b2217c45d8945062e18240be88f7104e10fc05640258602240c3f381b7030e242c012889116d60b0c1638065100e1f9c31a81cd131a03e44b4818d11de0ca2012c7e7120606dc51a874f0f321d4c384874b12821c9c29a84e50af6019440382cb0c02248c5b5802511ee0e2c1ba8443137208545d4878b0cae1d740b183af1605045608a885e8603077c18080148b4b184429e8581051a169c3348ab88603075401f8065100e0c0445088910b4a181c0328807058e07540ef8b810716210c29f843f0fce251447b81ef09fa2b740db88b70b020a3431d86310256010c10c86c10d861b244a089470e12149431c85c1172918c631881908c771f9c0be88ba8c630e2c29f81ef0f261c9c4a089b90a4a12ac2cf88bb06b219920c8c7e70c7e123c0c888268b4b019440381d5007e0c044508891108613f456e80e90c120efe3f38065100e251447b81ef087e14fc1c58a5116d21ca44a388bb062e209c24785810c7d0c0607c83be80cb0194465890285af0bbc3e5417d8c2e2aaa0a7c54f0fb1053624789c3119d019645d86090c0e10fc299831510be019447b88bb0fce0c1418b801d104e052e30b80ad891e1fe2032c1050fce18d4465890300ca182421f85ff029a22ec1828317062a0074413885f0c2e16140a7814b015a22441588b1b036e2d744a188ad03ca2bb2056c7e709ca14dc00f861707161f6c46688e301e60a9c34d888b081219dc05683331622242c026817d06021a8c08d414b9086009c0a5890a829f1f9c46589030c12053442188bb062e209c03284e50a6e0c5442f801f060a007430b838b0bfe10fc08287db119a02f4318819d0b3a224407982a71116102433b814b01e60e2c29b81050fce1f6c471890b004e0c0405686a31622013408c414d8c1201944658903087e041447a805111760ac41c585370bfe13943f38305062a007442f86170b0a070454889a712862ac43a5847503ca0dbc3938859153e10ca0a5c5a70fce19a42bd88bb0bf218443ed88e3060a0c545858bad16ba007442f828f050e1e4c0de89410f4225bc518863b157e07d40b285a480cb1824303814b054a10fc3f388cb12060414299854d108615ec028806509f21fb4448880301e60bbc08a885f051a) (ReplayFast.packedGroup 6 0x22ac29241218b1615b43e687bf035e091a035c8b911fa01ac1ed885d007e0d1c4208121100a0c6418b88ff064a2092090c121111e0d1c420806b11fa2ee401f434791fa2ccc035432591fa14f430488fd08b60fc433789bd12da20aa090c8fd00d60ac459986070c12152445c8325007211dc22d8787110e072c4808b1b02422bfa192c06b062e209430383db10ba2ccc420828d0a9214cc30482b1100a0c6447f858117b227d4480834915fe26c40ae83dd041a2c6c2628a8882bb0d24139827f14f2135433240fd868e03f4176415b89ae0f2400a406b917201ac18c88fe811707941c4852e80d723f447c83db10ba15f43eb88c902b62404334861102ba228c1d287930f3e1e644a086d70e9e006c420860509ca14d42d38a0b0a060e3c597401b8f421bb430886690afa0704146854316422cdc36a83e30aee2b8c1e1850b15a617942f1808b159a006c10b8b5900d61a44238847f0c9a11ba0aec3051171056e45c815b060a228a0adc3db10ba23f445c86070a66182421f817d11f215f43eb88c902b619bc1f883a5165e287c59087930f32098c14788410e4e1d3c3028a3509ca16840e281bd0a060dcc062c4e5018a26fc274415b87b6217447e88b90c0e14cc0be88f90afa057414688410c0a13942ff838b02b628ac5ae874b0b862dd20adc6050bfe182422d8027100a181c299843f02fa19241ed815b10b9057645c88fd0c12116c40286070a6610fc0be864911f20f6c42e87d711920c944208605004e17fc1de815b836e07140de815b111e0ac45d08aff06921c2c58d415b871613943eb88c9054e2edc07981f303ca222c20384090cee1ce40ad8465083a12f41fa815d0e5607da232c2a709ca2bd45e386e10eaa157c062415b80860134118841d02b602aa1dec38b09ca15f45158b5d0e961d543a9874f127e1c9c4a086d70e121e642af851f04aa18fc2e085a9047e0ef45f181f700e217540268af50a250c96299864911f21f5c4648211038201444f8846508160864177832488cb07042be86c10d861b1439386d10e9a27643ba825504ae0f0c1f1850b165615dc571823d06f2178c25c85cd0b621dac3b486770baa03b423244b981160e3c33884b8893b02ac1ad4471826e04e4343442d854a13ea1edc31511710f560c5819900790efe15581d50a9627843ec43a18c5a130a192c1e515de223a172c495093a25ea159c0df181204cc5708a3880ab036c02a812a82a304dc05f815085330ac42fb40998dfa10b2046c38b07e21c243978b95087610f40238409096619dc20e406d8802110c20d402583b22ccc1598ac703b20b94311802507b607644fe829905661a4c04687fb08a201442a381db1526077c312862712f618a400e83a1036e188c2f785f90b4e0efc4448645064a221c30385110d2a1b04380821903ee07941f4816f07aa11c4036809909b11a561c585ef1282187c57485248d270c64159416b82d60d6a1edc2b305ca2ad2159c86f063a18a40ec801d13fa0a640db85ef03c2213c41a86070a66152414683db05661fd21edc5a70bf2041402883bf10d6149c1c581e50a4a1c5410c41d987b62302038c07103b1064603881908ae301c42b840c580e203120a9c07102a51a4603888b2837f01c40df450780e2141a2bcc0710af11a1e038892e89cf01c4273468380e226ea33ec07112d519e60388b4e80d701c403544b980e212e2338c071167d195e0388b108c8701c44bb463580e219c2019c0710065175e03886788bab01c437d43a380e20e8a2c7c0710cf9144e038869280f301c403c442d80e21c4220ec0710d0d0f9e0388a2c87bf01c449c43dd835608320f0c005001e07821edc31911010f661528876877f0a9c19981ef05de236a1d0c6250c4e0a64287858f00222a9c3038184873f182442d845a873b0a3444d438185d203e43e042998c4e18942f5829907020c64460897b0a9e27aa1c0cb3311010a664fe82e50c4e17ac14c839d063218a426d89fd05ca189c31285eb118225ec45c8839111202342c787fb0a2a16cc58b853303de1f2c37180510d0608741918a9285330e7c18c88c1007e27f42fc82e50c4e18942f58b1b0c860c6419282990a3225344bd838101c90e7e4fe82e50c4e17ac1cec879154e21bc4408835063e146428a85490c12205c1b78533110e10fc22d87f500a2031c200838b072e1c0c498841c870b02143ea42e58c4e18942f58971070a189431389710bda0e741d084a108660b9444081cb01aa021a172c2e5073d0e86312862712e20e7400880130ede0c644e0439f8c4a189c4b885eb0a26181c41b439d8c4e18942f6802b0012128421943858c861462194c1d511010b964fe8549110e126c22a842c85671824443845a84eb16a414385d080e301c44764239831600f203bc2b10a96075444e820306ae08ca03ac1d505b901c63048607087e14cc03888e70c6a23c413a88df07b60f641df83750bae15ec55740718c0e15242ff827511be24d41d0839f073a01dc03a807105ca0acc11c83dc85cb09d446f89350c0e00fc29983bf11cd08e613a88df126a18d44788239070a200213ac63511e209d433788ed0c0e0b944008275088e0f9c476863511e20f7c1ed83d90a660ca441e805104720e642a4870511ce1dd447d43e791da0e841cf839d00ee01d403883e715f217fc01f43e78baa)) (q (ReplayFast.packedGroup 6 0x213c3dc817d045f0e2c226848104f20ddc1b8822f181908e61a486630cca17bc31589850a6108de433816900162172117c6030e4e25040928a490a4603d41f341fb8c1221920b4c7f3128a2192069c86501a605a443440d381a621940eb854f10c2139429985a710aa221c0cb894510ba302c0fd88670af6184433489890d6a0a1450441fb800621442fc84e50616214c153861d080217a20ebc60710c9074e5ea819b8b4226fa0b4c6051666218429b84e5128a21746058609087e116c005838b08020fc44338b93025b223455740d38c0a219200dc4c70f261e7c3cc86d70e9e006a066c4570259026e33480d2812f0ccc55540159092025c4608881019a247404d88c110920054066888103f6066c0b4880c83a314dc0564169923a0c6448d861103a623f42228401062e20b43348aca819b05a4066807d1182220442481d7002a07fc1a4820309860c141da89e503a105a6460888110920d240eb801503fe0ac457f803d02d20d6a066c07d1182025c1a48015019a07464608881012e21241a483191236075c00a81ff040619bc1588aff03362a7405a84db0c2e08bc0e8890e845f2d740db8b1a844f0d244cb83a10cc9088e1da85308407080c11c835a84432f6c173420383320d6a0c3c38b0b4e19643d587a90e5e1c640c38436802b005444041878bc6137207ec53b0716091c53240d3936a0e9200ac8491182025c577891d002a026e0db81d5121e0c640c3891a804311142c280ba802b2304158884903ae025c0cd823104060b240e988fd0632246c577891d101a034c493802101ca03f4058899305da111420088cf007a0cb438d809b013e1c9c3d0846109d219ac2558014840721240cd859c83af220442488c101560a5c432819b101a112c10181fb0442075c18c88fd123616041828b1b09b6249c30b80ba84070ac40b741d783f608840e9c5891635025e46088490336080c04b8881039f0ac454f8b1a812f21241018097136222020e4c7931759025e0db884903360f644878541012e21942be829109b6080c1968349123a18744408319123612e44728bad0d321e4c27187a114ba1ec20e3c3191235025e04b8083113a0a5c10182ed057a2e3c1ad40978522080c0e788e905ce0d24175807f038e152c2998297101a286c23f8a9f0172025c11881c90e1a1ec20e4c1b709b6138c18e890f12362fb425c85050ea224b204bc44b09b6247430e807f0a960a5c117809703921ec4278824f04b615bc18e831b1236165441680bb0f2e23f20e4cc1d0b75071e14b820306d20b9c1a48345054a14ac29684f10b75066e4248003118104ae0fa86bf0745048e1e08acf023f17545a040e7827204d432140dd81860f9a067c2f70bc20bf2066c27b0cce19cc31589e480f70dcc2c38aae80571884203888a8047065c22b81328007048c10880cd01f2000c4af888080070334011800301f602ac07c8123019e116c53c802b03ae072414a402b819a03ec0118003019e02ac53c87d308b6116421f80e9024606dc01583b7071629440cd84e50a6e29da011c609004500ae44389128047008c01581950106033408f87a701f2048c0db80cf00f627a4474802f03ae10c406e890e8047048c011805b045e020c30588e900f503764ea88fc805704cc06680fb0156089c1718237024600ac06680f9019e18243bc81c9054503364c984a901ce04c406680dd08ae23f409189930952039c095802b11d22bfc48e80bd019e2644194890e81bb03344c984a901ce04ac22e899d01b903360738459019a116a073c1230446016c04182ec819b264c254812b024600ac4c984a903a6267406780cd01ce07940e383b7910e2402073c2eb169a0af407341d394f208b430341c7817a033c0e38bab1666244a0e3c887019d033644380cc8247071c09183b708ca04ac09881d308b607ec5ff888088cb0edc0ff8464876f0edc237446581f60b8c4eb803c83a7074c0678465128a2ccc22388871202244c1f8800b0712247c24189fa852b221c3b14123852a048a113c22706b5119606781d3110e24720e9c1d3149a0d244eb42278d2e02aa0e9c1c703a608c409182e106b5074e15883b70452181c44041c788ca089c1db40cf840616dc06785970462016402d80d991d20ec2067c5b7019e016c11783690761033e10180d900fe11b4158889d019e071c0e9834908fd11b6236854d110112e648e8669123511fe08b836b0b761ec206cc2030762020c2f985f505620af415d87d1005e03ec01e87b11016167c3e8846d0a9a16dc148835b01b2065c08f8003086211fc5fb8447123a20b426d88fd0c3a12c424183f112f911fe336891c88df08c4232c12300b61e021f1c40f014105061f1830502810f8e5a28898852b0a5425443db85561452188c31115450f2606a80e3010d0f0e43583bd862e20621c4c40107162e4a1c3c66f149d0a4610183408097012c1484005800a03541c38432868f231418b88c51406247c18288af106223141a388110c2e24743048607071201ac21f8a1701750e261bd831710622ccc489860908aa0d1c56a881086f70c6448f4347923a231436383471202244c18c891f0297002c1d740cf819e03e40a543479666247206bc38b0f261e6439387050e3e29445ca806d01d22d0a066c0d7019a1d8a192c6dd007a17bc10482e6848f169c4a08b4706f6) (q (ReplayFast.packedGroup 6 0x1c1c38c8073072e0e64270837106ee0fd40908883154e26a2090c5ff042a100443887bd119e160440b830910da185c1d2863f0b8211ec20b851f0c8617941f380f1027602ba064c86f004e21ac1a4809108aa21e421f87bd10fa078c06087290e06048441a805111ba0e2c06486650cc6181c2f7846a819321bc013886b020a02443de843f08aa21e443e81e301821c0c1a48729024220d402888dd07161fb43e483750a820e6c1f683f50af621c426a84c114f20c94142829300fe01cc12487c30382195405a87550ea60324063886d0dae1a1458286348243181436d8a70804f024422a8879087e04143de82cb02be21f40f180c10dbe04840138b0c81830dd420089310e9a27dc20c8b05118e0324060848b09cd057e1658b33049e20d2090c09108aa21e40908bb9107620d43948b330e9a2dcc43e412190de0244165845510f20a9421f8605106a16b443e83750a82180c079840110e21ef4028871d0192030406388170326048438d87250e421c9c3448707126610e408d839b118e057c1fa85e5052104861ba8401083211d424585070e961d4c393870908720e6c25583e909b102464378121012221f45998835051a2f94048887d10de04845998835051a01cc18e88830cde05fc2448765071600fa048c12110de0fc421f85410122181441a828d00e605ac2cf831b102e078418e888283c319bc2bd8289153217220b5c091024221bc3028835051a01cc0288285087e07c40b5886b161a03cc0f0832d06860c6c4368817054e05fc51f41e18cca0e8433040918a8213f40908285087e13941c585ff03c21b943af851f0122167c2e18b6b10de041443887bd004e07c443580f304d605d41ad832d06860b64153886c84d7150407983f30aba088c25584b30cca0aa4289422394ae2e2a0b5c34d02d619920f8ca7906a6089a0f0c38b10de041443887bd0e1219fc41a8027035a21ac266823914f20d4c1138223098506b61c5870902da17fc5db80f303e207cc04641698bfe0e2c10a809102d1048643783f1087e041409088351666181443e8535035a0b0444181e108bd06b6599887d0c0a139429a83f110e21ef43b887750e4e25043828b95071617fc14d804d173e085428f826b06e605a64df826c82430fc421f805102421dd40d6870517290486090887d00a2151c43783f10582220c0f0887902d2276a160c57b070d07863248623076e17342cf829507520ed45e0831d0b3106b6090887d00a2151c43783f1087e1df43ba86cb0e0a0e6c1ba8879035a078444182c1092e128414a855113810b06028821113520c7403982f503821f3c10c8b0d03ca0d2445482ed02e305c426141e190de04843b989470a8e21f433786ad0cea185c039830709b506b643e83f10c1e188c441866f1735048601f81210eea1c141c5867e8243235c43782a50242220c3378b6d0b3e06b45dc886b132e089c4d5823882430a94028854704220fc4437862307a204842e6859f132e21ac5dc81ad8556152427d4121863a246431182a507e210fc324856f0b7a26a45e0830b085210844e08295131e060409085b5035a07841ee838b172a0b04380834914b62d1a1e8c6230a8e0fc43248b6d0ba6167c2b78bc10529078e437860908aa21e4200845b0fea10fc44181e3163216fc3908605126620d40fac7c306f9078e06389da8323110c20083750832078c5fc40eb8b4e14f40f786010b020a3428485cb06720cec3b8877d127e1b2c0758190834b0d9c28b40c584b607d2038c211103e20a4416881715b620bc2bd8617018a181427285350fc20e2c31d882513460dd44ff844308022ea43a58aaf0eba2fe433d894107da11ec16981a500e1031640b8adb105e185c414857b105a207c3d9866f07a2205435687930f321e6c39389410e0a1d3c39986070c1225143028533087e1fbc27287e116ba140c1f8838b038a06f41b98275042a05b406243d19052002c41243b78afa0df2096c38b0a6a13941ba812d07110df618e807286bf18ec412409986be02641be43b38cee03dc20e426d871613a421e840701e2190a134c26d04d10da614789cc868b0c7c3254329966620e217ec60510710bde2be87ff08150b8e00a889485b70fd42e942958cbe19841a684c2852319e416d42898912267a13cc55b15e5096e35e841c82e705cc261422b81d20f420ebc40f05620ecc16480df1436119a069c2ab09f61a9410585610b6501ce115886101a601cc0eb886710aa2b545f2422b90ca08ac5998832845721942a380d300a201cc1f8845303ae219c337885704561cf439f8741128e1c143998b95007e21842bd83870b920a242b8422b90aa075c4338073045612245f2422b90aa075c43380730cde034c500817f17c907ee2a4860c82d3120c063822a80e72154039816910cd01ce0fd886510aa034c21f845510ba01cc01f85ff0716096c4198bb910a2213c40a88cf091e031c38f8b65060a1e64255885312a208e4334886884b72194599807390c215ec432854108aa217442a80d317ca233c24780c70e3e28cc3cc8072849f08445dc859308aa1f7211bc44b07162f8c21d84e90baa03c45a040d381a6075e42a81698632213a069c7f310ca0ebc0b4885d10ca08dc43081d7089a0fc42a4853310ce120433787f301a620cc44387e308020e2c4348a270956215411c885103de) (ReplayFast.packedGroup 6 0x77446180c9103a0b6441c8b3301a50b6606480d309ea12240648bef02fe114c0288a010a8e2f641f8873f02d61c1445242d381c6035422042bb82be2d22159c62d12b50abe44b8bb9101d0aa647587ee852f18ec14b429f928e1d34272857b14c60a7a14bc60903ba032403581f5103a031c0f484db03b6230c30b843f052e15bc2bd88cf179222f439085c502be16cc599870703ee014441c429b871610041ba84e508321c6c39389410c6219ec528829b05a61fda150c3f50ce10a7e15386170d7618fc1ff8b98852f02ec40e429585de03cc439429382c2032207ec5f9089603f2128c27105b9021612880848523094417a428184a20e12039c42700e509de12889a483430684039427184a224ea135c2511841098e128827684c3094414f425d84a22a4a126c25104e101be128806e849709442cd4249852e01ca121c251054108e6128824a845f1644039421b84a20932101c251065507d6190807283e30f54093899a83db176c15941eb83aa0e9a05fc2810a6102be1578137017e10240578731087507a61868072811f17242ea86430ed2023c5ca85b083c70d9c21841e18c322c02098c47105fd02c609880b102650216042834d070a080a0eec31500e506be03588788067031c573841b078211f4019407b87d601ea08ac717086d02d608a8469016a09fc0d7820c83b70c8c03941bb8afa20820c8c28f05b5061e304880c82d715bc2c0851902bf076c039414d8ba6098c2e4413d8a7a07a410c413b873214041ca412d83be2c52090c545071a243a086c4f906d503760e08545051a19b41f882f681a72b5445e40c981261fea060c0a50c0d020e275855e8097005c4404045890a2bf2013c2a70666271a00bc017007e009c442886f008a005c30288350a8e21c43de887d075e078c3fa86110cd215ec0288609087e11545fb8879032205341ba80c108ea122c23d88170e521c0c3b987a503260e6c1f483f509b212ac4e480f104c1005e0228027110a1ef402587f5002e21f40f18609087e115443c8a0d01821d6200bc045002e18ec43c401783d6009c44280dd0976012c3fa845101a6220c334861b0716184429d85a70bf221bc43887bd00a22ee4064898b10d603a407e811d002e0dbc1b8837710da259c29287590eb6020a06ec0d31106009c44286690c222afc0f087aa81a7012c3fa84510a76009c44285a70bf221bc43887bd07161004599883500a22ee4435830b10da187406984e90ad6061c2d7872d066e1c1c38c81f7072e149426e821507760fd41bb81e9002e1794321851300022d4409e80ae81a7012c3fa8b33106a2ee44358027110a21bc185886d00a20e2c228853b0b4e17e443887bd096e12ec06480170a4a1d843ac875f0e321c240fb839707760fd41b783770eb6020c3d480d28107012c3fa80ed0f7a0f9c0748027110a18742d38871065a0cd41748643010617cc15e82bb0abe15bc3b681dd00e5034e07683e70c3a169c54385c50b8e020c137823d06f9020e32182430ce1005e074887103ca07a40f682eb05da0af415d80830eda022400b8670819301441c584510a76169c2fc8b4714a226bc380872d03da07dc1cb871907760fd445f404b875e01160138885110e012c02287f5007e251443e800b10f1012e013888510de01143fa866d1106221c302803f128a20d443e88790d6e0df2022c027110a0434229866d07e221c45fb88870962034c435803f0c0e181443e8533106a0144064886d0c3a03744418345102e05fc267873b0e8e1e8434486cb179e194c08d8045065a03a417681e50096086c0dd867081bb03244368027110a21bc4438605106a00fc43e88710f7a13fc00d848916390326013888510de221c30288350c0e14cc01f887d0616032444140d3804e2214086866d01e60d8426d8027110a19b41f884530bfa0b2c43887bd054a221c2d284b10c0a0cec41a80d300a2151c43e80dd0d461aa435387270f421c1c39f843907362e2c2ef840706e6060c43f40dd804e221430288350a8e01441f8845310e21ef4265811b02fe205c18988830cfa13fa069c54901a5029e240863681032e94264402790de009c3fa87bd128a21e40968b33007e20d429d8609087e116c1f88401071617fc040860f0c46220c3378481144e12ac11c886b03de08ba040c0270fea04b401f85ff0716251443c84010c12116c1f8843f014e220c3378481144e12ac33180810686065443680d710c5029e01387f5025a00fc2ff838b0c12116c21f8b330a7620d44a288790f7a0c74090807302760dc41bb816b02be029c298808506960c7c33188170956130c5b2846301b9029e2f285ff07161ef44cb86610cbe0a54435832d0956118c0f7899516ca0f9c05382de82bf0a342ff838b10e21ef40af87010ee22fa40f889970cbe21ac25581ef12c626e20f8c5ff07160fc42cf85310b9a147c12e85730ebe26fc0f0c72f137105ae1d583b50eee0c7c252415f8bfe0e2c39389410aa626e209dc38b08021f145cf412d804e1fd44a2887910fa18241d7843f00160dd41f88401110604b4302883502421064390893303e9048624189da819319bc1f8857b17b22f9441580918cea1dca013c60910de10fc048845510f2009c43580c9166600fc41a853b071617fc11c80510956135425784c1097e26e453c87310e521cb41498931128e)))) (q (q (ReplayFast.packedGroup 6 0x230c012864706220b9400b8181015e06dc09e8686814f01cc12e85a70a760324053866d146e2ada019c0c900e609742d3853b08a222240b081ef061e1b0436186c9127e250432789310d560b5c0e182f501de0ce42f184eb00660502051c0c900e61e6438f879f0d961e4c4a087271666114429d883904ba0bfc10e87eb08020e2c274843b042a058c084812280c3073c20a821104c2097408288b1175a151c028804b007e08740b082b116361fac1098a9f0802003c003820500c203940a0815502ae056430b863f091608dc38081f707d2028c26c832b007908de1c587271282085411b41cf820a1b0436186c90e4e25044a38709175a151c2288051009600fc0e783510b3e1b6c1a1860f053618e444c85c103520e6c1bb86c11282012c08288b1007e151c0e7845100a20d442d486c90e121b040fb82a102490d463f5868e843b01442a38105081608740db803f039f07940f781cf1111022e2b085630ff622f41a888b90a8211441a9883904d6097402887c30eaa1d4c36587090432022c46e43518ac2158c2b283b50ade0d441a9c54d08590d4645e883904d618ec1a7c7fb00a209742a083f1054a14bc0f282190d8a1dd42e9866d066e05cc1a1434d8afa0bb2047c14d011d0236224808c828f051c2534203828e080a072c14701c901be0a3806e8287051c0a14145828e051200bc49f002d055e0ab801682ab055400b415982b2005a1a5c4a3002d0d263248354868f192431943458c9216ea06dc66701b50d0e32f80da8677198c06d43378cc2036a19ac66501b50cae26080da864b154406d4323869a036a190c34b01b50c7e1a880da863b155406d431b8686036a18bc34901b50c5632d80da8627197406d430d869e036a185c62d01b50c2631580da853718bc06d426d8bfe0a6a01ac03504d90a7e29a829e846f17fc11b412395a2048a123c5fb048d093e165824e824b17fc092430786ca13ba17fc53d104502be07680ae85ef110c1c440bb888a02ea160c541058106ee2a181ba808b19bc02242f58c022562002c40f00090bb6221875c85c3038c1f7426588a20e4a0ebc5ed03ad068e13281a2858b01cc162416182c2230216ec3c90f2d0b6e15587b085b3115c4bf40b7820602dc54a42d3897e036a059c0db062e005c24486170166224c15387df11a2243c33789450c0e16045d7844711f220fc29987930f321e6c3ce83f1080219ec382871f0e661d0c16984c9165e156420c814d09660dc404740b386922bbc18c89110c2e0c5c00b84890166167c13f84a906b60a142c0866f07e2173a169c407027212b435042c7881a115c249842e858b0774460424d962a06143a48778845b037c22b83a6845308fc1208686836b08b4114824d059206d41e441db85c2076a073c2f905f608f407340eb81d6230a0bac839109201cc18c884b0b020c5c00b81751082251431d8bd90fe104961c58124844f185c378879905f20bec31f823d027204d41134175909201cc563884b0b0205d441c8317060a005c26d848f0c2e18fc3cc871f119e0ebc3f8417590922b1c425866f00e6160424086410f3a1d0c005844d07e225e40ba8839062e005c3ca87f10c0e0f9406bc5ff01ad02c6336891107e212c430884810b022e42053c28d0cda18442c082c5014d016e02d80b1174d0b1629e85a70f361ccc1f885d081b7036c44242bb8afe12145ef40eb851a160407542a987e2211a0cfc36f0327111c1eb415d8326005a06dc91d01b620440ae809281b724740cf88c50c1218ec21f890108020c1418c801d123e036c18b8a21002d067e46280d3123a01cc18c89dd123d05761d780d306f601cc1a3884d02970a342c089bd0f361ccc075c547070d036e03985810cde182418283af087e007440886170176034e18b8017802e20b205ac2b511e5021658d8431081e1d5a038c19f0d0d016606d80590265005e00b807111a620ba038c14b105200fc00b807300e2204c05a866f0cd2207441880850c120ebc31d82a9122e2bbc1a480ff02ba034a05ac071102614f400b80730b020a3405a83870ee6251c4968140816b005c0398071102603ac1d786090c7610fc41282a90fc210041c580b5122e00740748ac3074903ae03888130a7a005c0398581051a207c3d988310bf2169c40e85cb0ee20e7c3f780eb07860e2c2258246829701c4409801700e607042a1828d103e1ecc0a587ef00a20aec10c87cf03ca207417783c3060a2bbc00e801b10610aee03888130a86005c039828d0d861b143a687750f860b041af414b928a052c412407180e22072159c9ff0e9625045064071966601c40a0801681d70bbc07582af80e6005a14bc1c10b0a2762113c58f0af10836157884a83eb203c4258897018e27dc38d8727107618120f4cb610f11076e209820c82fb05f424489a6831f19dc32b40d3801e0af40c740b386922ed411340a9880a030c20d407383ba01cc14b80c91172076c0fa88c3103a19bc0544073852e076c0ee81f51186032440e807315aa2f6445e856f02be0b241f780b280e7077407180d50ede0b1c16281f5103a03240ed88c301a60a5c56a8bd9117a15bc27a8073131e0acc15d40d383b60774069815f052e231406488c3117a13fc2448a8a81a707a40ee80d3052e032426d88c511862fbc16982b105260d8444442d385a60b22069c29703ea) (q (ReplayFast.packedGroup 6 0x1fec01288c30cde1fac1c58047016a0b2c443853b07e222c404587010e0a1bb439389410c3e1cfc21d843d149208542cf82890bce177c20484ab0bae01c435786f5113204fc19f82fa8117011421f80071172115422c87fb004a230c33787eb0716011c29d83f111621f1c0b6858f01161bfc397808d027610f4276857b03a5011e07880be808b00d400388b907161fac22a83f1004a230c33784590ff610fc02381f7008a043c05f4047800e22e422a802501b6230a022c035000e22e41c5853b08aa0fc401288c30cde11643fd843f02da07dc087811301161d0c1074035816a001c45c838b0a761fac22a83f1004a230c33784590ff610fc45887c7008a03c407680e5006a22f4026816d03ee19fc20e8047107219dc0ce80b8809b039400388b908b21fec07880b505960e2c29d87eb08aa0fc401288c30cde10fc45887c70e021c1439389410eea292410a804d0b3e147c2e485250ba213b42bf81530255013600388b908aa0fc422c87fb004a230c337843f0e0a1cfc144853b0fd60e2c3808941042a1c9c5248703128e1bb407280ed01e202d4165888711621f1c06d8643074601340c186b10d9a1bdc2c1813f067e12ac03888990c2e033c17d82ad074a091206dc703128e0aea038c29b061a036a01ac0ed071614ec1f884e50af62abc5ea837306f2168401a87010e061c9c4a0874d1492148c0388a34806b0e2c29d83f102da07dc4df810b0d0200d2072c00711720e2c29d87eb08aa0fc401288c30cde16a4077830101c903be2d487010e0a25043ba852504be1742072c8bd000e22e41c5853b0fd611541f88025118619bc22c87fb087e064c0fb867f06de0064085883901ca1dc43bd872712821d0c5248215041e0262072c275029a15bc0d04045800e22e41c5853b0fd611541f88025118619bc22c87fb087e02fc02285a9168e1c04064c771032619fc13a814d06de20e42b7857b034222f205fc17b0966088a022c0071172115422c87fb0a760e2c1f987eb07e20094461866f087e22c43e3858f0dfe022c384872f011a064c33f843b087a20e42ef80bf0eb225044a38771008a04ec4df857b0b42172205fc19d016a001c45c838b0a761fac22a88b10f8e08544df8373117a02e63a2886e81171f1c2c786ff000e22e422a838b0a761fac1f88025118619bc22c87fb087e22c43af879d0ef61d4c10a808b057604ec4df878c816b001c45c8455071614ec3f58025118619bc22c87fb087e22c43e3888902c22ee40798bb7035a20e41f981e503e61d7c3ce877b0ea6085404588bd174621ba045c53b09ca15ec16088c708f20dcc0b489bf0c861c9c0bd873b17150096437808b000e22e406480b50c12009422a82a50cda221c2a482ab11c214ac1f0829903ca22644b08888816b22f40458007117202d4443863a816b181441c80c9089601cc0458007117218ec1f8866d096206ec3bd8743171605fc56d408b800e22e44fe80b9107202d444489450a8e21bc03986070c120ac431d80bf117a09ac4f8857d108a1fb4323846701160a4458d897b04e20b7429385f10a520d3a05fc3f10c1210fc30387fb00a200fc1c587eb03ee1c043938941017e0794292833d0b3e12ac1a140bf8562216454f85f70a1a2c6a05ac04b00e602d445e857d017220e42a1826b04ba0b2c14980c9000e22e420586c30d921d34355850b06de02fc02880f30896255c08c80bd086a126c0bf834a817f02d445e804b00e602e413588390a8615f412e82cb0526032420586c30e9a142c1b786c50eea1b24355805113fa001c45c843f08aa0fc407985cd0232167c05e8343066e274c0b940b58096032416580b9107227f400388b90c120a945dc85490556238405a85b88173181c00388b90c1211544a289fd0a9a153c05c8a1b0096075c15884670bee0b2444f84f7044a2f042b3816f09860d0a05cc54d0a9e22f427286090a66001c45c8455128a1fec22589fd11621f1c4448161017206b419686e51432012c153831081730cec2c68336814f167c19a40a3871614f43ac8703042a1384603409b88022842049c4f1064a1ec2047c29b0675001e003886e80c7064c1b8808e800f018c45e8073000e181441c854304ba09ac04d857d0192024c3e180510f6e1d540b086cb05622c6c10c827103ca149a04dc0bd00e622f4003860504d61952031c007007d0186199809a800f029c12c80070651005e1a180bf0675001e10880a7002e0324049841500c2009456d80b9049e001c4444061802e084405380c900e6024c20a88c30b02018c05c824f1112084c0e580a300c1018e03988c30b02029c00b80c90c1e0c24185897b0146018431f8475036e0ee400b80c900a201cc12e80a70a76114445887eb08020e2c11b86cf0e02181c12b83990a1e14440318aba81730844064824f11120ac458d860703be072c2868bb30bee104405c896505d60c7c0ed40a7819201cc45e80338afa27fc3a9870906ea14ec228838b0b7e0d340838396802f005c03985210afa0aca00bc83900660ac40498415014e005c3348607118627c456d80ef0592001e109800f000e0392077c0250c0e0ac428781df039614343238bb30bee125405c896505d609f40ed401787160324028807304ba17e42d3853b08a222c43e3861b01fa091c1b7837506e20ddc3608771117a172c2b785810ae6) (ReplayFast.packedGroup 6 0x8447e804305be079400284750932089c31f80b90e9e1e4c2ab86ed01ce024c27285371705001626c83f9013e001402d405d85f20bec11e81a3026a096a02dcbfd0461010e30b86df0dc21bbc11382f90922010a02bc0070636136c30b803d0332003c10880b1005200b400a880d01b6016c22b88fd08020dd408f848f0096043c2c281dc805b00b418b810b011a181419a835b06121472016c57b0c7600b419a833b0c1e0c2430283af0c12147421f835b02ba015c05d81ae80af2014247826c805b0c6c01e84db0c2e00b402b805d023a01ca02ec57b0c7621e408e80bb17c9015e02b857b0205015e0cc845b00b500b60168113055d00b618d84db0c2e00f431d80db0232012c0d7807303a21812014c00f000e0cac05580290216033a014c0ff020a003c003832b01560b4c0588211020200a402b835b02ba0f540cc84d109aa1824171888103ba0c142c284db028a185c15380bb11fa0adc0918bfd04220b8c082844b064e0ffc31e802d03f2017202bc0b1000e003c07f802900ae12ac19580ab0276048430b811f004223f416982f3028a084417182a70c060414080844b04060adc1ad8bfd07aa134426a812309ca14dc5db838b03ca045411883ff024e2cea091c6d3063a08043d8412189b60436182804a80af0cac24e84d50c1100a607f810506560404007800705a602c4196831b007a0c4c18a84db0c2e04ec08e888101a6051401088fd056e112c30b80b1000e0cac05580d3004223f410882e301e62ff40cc84ab0162043426984af00520ad40c684250bee13e40d982a3046500a62c487790bb600a402b410d84220b8c301810d053e0e2c394843c821b2ff410882e3054e1f9446a8089021a07940fe82df0b121b842ed842f08ea089a086ca75021a1ec208ec63b035e008408c41138636136c196863b035e185c01081a7078503fe195800f000e03fc24e819709aa061a081c7f70c762014089860481ff001c007832b01fe00f406d831b09b6185c09d80b10206203431d88050a82012c056c0ad01a5040e0cc80b10b0a016c22b845b11fa10041ba810f091e046207fc3170216127206dc199087e016c406863b08862012021c24101cd00961848325066d003e00380b1023e048c0958849123604ec0e0800f020a009444a8317009626c40f28043152214e43aa86cb051a014410c40438562001c18b82e91362081c104858907aa2c6c1ad8271050203fa012c025109100d624c84b4804b0bbc058812100a21d9c02882ef0d861b2414b86ab0049003e09d812b1236048c08f8007101a065c22b800f112a0c5c1ad803501be2c6c04e8132806b065c18b835b04060a0414d82b9023a00d407e80f90285003e4068457000e065c058884903820b2c025894b01be094409081330086003c361813f0432002408181ef01b5040e0cb8457129601f408140db807a036a004c0df08ae0c240048734827f065c142835b0646040a007c58503821d34007850b06de0b6209ec1dd0095009607980250896241209dc2c5009504ae31d8123823e048c424891b11fa012c247800701620b140e0858502420c1426d86170c7e1e643a783750a15048e08f80b1009601cc0358175075e18243038543087e02b40528bd281430a6c050411f800e0466069804a821f2c3c31f40ad891e02b42ef810e82270bb416889a281e30c941a140098932002201ac29b006a0c340788302821f16141ba83f70ff1042e18b800303160f540ff8221132504260ae831706b602ac195833b066a17bc184851d1139041e1fc84d880d31234034837107820fb438f83c4816302c443e40fd85a6023204ec09d180102c6058890e8167120433782a900e502c603980fd122222f406980b1128a20244ee863a816303f448888bd060a229c30b80d300e6160447c848f0c7e1e6438f810717b2202422680b10165041e07e8911075e233c40440fd863222f2078c26305cd01361f5804c81df1a1c238862105f503b6197865712520f7a075c541121d039615583db04960c9421640db866e0d6c18e8242819f0c5c1ad40c98666039a05fc0f7023d028618d833a80270b0c2fb40098926115c06f80090026004405081e2806324c44a380308173124c25a403d86460c8401e40b581a6298406f81ec812b084400a409185560a62046c3170675022e1858309096901c6027828b012901362c3848700d20dcc34f40478632012a003c00711810116249898680770b4c00b403585360c3419b40258896291a007c475052d001e304803505fa0094461800f117a01c400388b908aa19bc0258073012203aa007c035000e22e4022804d008e1dbc007842b0075011e01a800711720e0c023803b8ca200ea026c00711720a9401a8549055614ac27d80251186115433784590ff61eec0d881ab1112058415f803b0a2a108c44c837f0ac217dc1b0830b12f5011e01a8007117200941c1804d10dd003e01a8549000e22e415282ab09f614ac13f8025001e103c2dc82bd0bee15a41a2830b12e225ec0fd8047045d01c601a854705f9011e02381fa809b01cc1528549055623840fd84fb008f10cc2b08276808b181401ac007117211541f88025118619bc22c87fb087e1fac29d838b006a01142d480ef168e032201ac035000e22e422a83f108b21fec21f810f009a2e52022c045087e001c45c845508b2))) (q (ReplayFast.packedGroup 6 0x1de03b8000813b152c000409b926e0002049c2ab000100fe01f8000811f0b84000408d8f6a0002041caf7000101fe0c2800080f71f64000406192e2000202fcb330001017628b800080b7077c000404d83960002021c5110001010628c8000806f13cc000402b83aa0002011c30b01f9004e48d80070002012c01582ab0046203401b8041045a00240ef81cb07c6004a020c04103b9008e000804b0056203406f8037008608b40cb802303be017c04e830500fe01f41a4835a8087012c01582c5101a00dc020c8490296034a01bc00101be0aac2a589d103aa01d40c681a48057246c4608001006e012c44a82ef01a600ac0ee830509b60a9c4ee80f300a2112c3018041017a038c06a8b6703ca024c16d804d0499010600082a504220aac02181dd059200042f78b150f220e9c02082e080af00042fb830b011625c416e8518809b0c7411c4043830a04b4105840f0bee144404584990865010625780f104ed00ae06988950c220c1401584da806f000408282ab009621242a589d103aa2c541648057046900ce27e8000805b223c44a89450fed00ae19982a705de014422580f3052a286436f86e50dde1aac17d8149023500a607a83b2803f034407c80cc8003000409d401b85020d6a000c0b1000e006c00f85430052000402586090c7610fc056806a800302c400f854300520004334861117cd00a6058801f0a860a340e08211003600a4015804b075e18245e9845500d601443e187550d9608640f28041112e0ac454f852704e22c6a015c01b0052007c14680b1038215f402583af0c122f4c22a82ef0f6e01aa014c0b1003e150c14681c100360004003866d0056012c014894507e206ec3b8877d0f421b2c016880f112e014410c81e513620d041968a8f09b500ae00f801b000e012c014894500560c64407402b800202c417780dc80530004025866d003e02c435b806a803f006c00080070162012c0ba80290c2219a430284e50a6a17e400f89410f4200dc4b78a31157e09a40b2830509b62d745858061037a0a3c0624029803600a431d80b10036012c0ba80290c0a0ebc5e9803300d500a602581750036181444380008037000400380b111aa1f94014802b00360482015c001005219a430880b101d61f9446a80070afa0b8c2fe804b01a60c144e584db0f261e6419982a70dda1e843a785dd05f215d40f0821704ce04dc09c8ae50d062e6c1298bea8053001c010c0471235007e05880010afa0722007c4430802043a000c0010275002e0148334800b030448d400180160a3405885430afa0014000866f1776047a000c00b051a02c42a181c1009600040038005001e047c020891b101e181c49a805102fe2d4c44b831712ca26c42948337066a0c2c0b8400f809602c42be800b0382001c00280d30632246c4a2806b13f2120c1ba87530d0a026a005c0410096000400280b1023e002c0ba857d0c0a246c5ec880c8017012c0828007000a00040208175003e002c17886eb0e1e1ba408f80b10afa181418287e505c6246c26d89bd0c2e0a9c3c9879b0dda1ccc075800f07e20da459782870cae297c2d8401f8cde181448d400b823e02c42be804b000e05d40208001000a181418287e505c6246c26d89bd0c2e1e4c3cd893f0dda1ccc00588fd01be0634075800f07e22cbc1b482850b3e007c012835b04360a0c254401f854e0cb401e805d04560b52005c005001602c2000c0b1000a001c015804b00820004108811f003e04bc4de401f96d6246a000caab02ea034c02180010c0e182421f8021003e2b5444b80a511fe0c5c52989e913621e0c11280d51635008656a88d8803f2b5415386010a6a13943f480f307161a6c02280af003e01ec010404581061d6c10a400182fe14d42be84e511aa1f9448d82e30cde26f42448617054e1e4c3cf879b16ba25043598733037a0714491815106d203b400085dd026a144a021c5350afa20343fe87af101e182433789bd091210fc3cd879d0e661d0c1f8804d06d217240a6819b099100ae0588007000a012c020802b04222dac48d817d01a500ae025817501620014003804b0082000c01583f10c0214d42be84e5060a136c15380d3008619bc0058617137a12240358b5d143e2cbc3bf87930f3625140de81c504a616841b186ed009a1f94098404387e2246c4a2806b09060bda020c047000d00b618c800680570b8c44b89450016223a014c30b098500860158686801f03ac5dd891a800b001c02380b1000e003c002891b0c7623fc010810900061814166880e8043246c31d88ff042204641d781f4800b003c00380b1005200b40028043023e012c0ee830509b6185c01088fd0162001c0ee858504220b8c0798105066a0a94225804503160f540cc8041063a09fc15181e6808b0cd418284db0c2e07741ad829d008a0eac24c851d09b22dec19d85eb0bde17b40da84330a56015e0fe8588808b0cd42cf83fd09b211d4249863f096a1e4c30f80248087001400782110162001c014802d05c620340cb835b0492161408c8043060a136c02b88fd08ae037c0ad84d7008a02d202bc6170c061004247863f0f26053c272802506760c2c25a815b087e0dd40874043811e080a002c00f042202c40038029005a0b8c3f288d5065a0c6c191803d09b602ac04481990c2e0a9c02b80f30c06046402581dd0b0a) (q (ReplayFast.packedGroup 6 0x3c021860100960464015807300be05d431d8581051a182429d81ef00d610fc247803b0ffa1ebc1c580230802032c061810d09b60a9c30b80450c7e043c3c983710dda25040d4812501de13841678031005100ee00681ef05de031c0e686c3061d00ae006804b101a00ac5dc81748057203408c804b060a077426d85810c2e02ec47e880d01e6112c0078043009e0cb4191803d06420d64080802b01160c5424c8106805700341c5804b060a136c153802b001e180401d8145056e0104255843d0e621b9c37982df05f2079411d8a7501690106006800f00960d0c00b892b006e0eac0478041162a02343c282c8807700341da803a809f003c02581dd060a00ac02785eb0bde17b4184808b06160b2402b806100ba06d40f8835a809f00340258305001e0cec19b82d3065609ec0558101028a0d6c15b83d509aa09fc05780e30169010e0258033007f00d418c804e806b00fc0254033801a00d408c84890a7a19bc0194035809605d408c805f03ba009e4ee880c8013012c00480df0172115c163804d00b60f8c161808d0861003e0138035008e225c006804b058a010c14685a712360ebc182866d16da136c0078770806b009c02580350632225a01ac00d004e012c01a81ef17a604f4177828d061e1b0449f82d71555013e106800c8087012c0ba803f80be071a01ac04b0632009c025817500be246a007c7a1001d009e00680270a7a012c01a8895104601ca01ac02700960b14006804b012e1422013c00d02321844025866902ea0c1402f84db112a1f9446a82a7001e14ec3d687a50f521bcc4a38733004e0eb40ee858104820644064403387e2211c09e4031801a013c1fa84df01c22e52012c0a30679008e006844308020e2c2c0848f039a01a45118b650e52184c30a80bf14a1006e19880f702cd0066006853b071601141f887090e5e2e540c98a49003202642438921022205e4029868b0d1a01e432b8287047a16a413a81f304de1df200ac4ab0141004e443800c8023062400d400f9506003601f804b157a2304021891b001e012c00a8211002223f446a87e501a6077408684db001a0c5c01189b1004a079410484b507aa0ee40678243011200c44068039002500c630b848f0b0218fc3cc871f0f3e1b2c35987930a8e0a34063845100a205dc1328a23140a1be410c82290bc606e40df8adf0d71003608684db1236012c00781dd01a6005446a87e50c22003401c80d9002602241968581051a151c3348bad164228bc3c983ed0b56168c37687a101ce29ac4e2400d9236184408684db0096003c0ee80d3002223f4247801511aa1f9440680c708a2160414685470cd22eb4391841f103600345908a2f08061e4c2ec83710f4a0fd45ac86ed042d003e0ec88c1002223f448d8059006a22543f28093009601944248031060a0b140cb80d309b61604146848f0c2e18fc3c9879f0f321e6c36b871f0e66003c2a3806d00ea29841e983cd02b6010421f81b70152095c12a84010c06019c11f82410066053a036c5470c2e160400888fd091e18fc3cd87330f321c7c3cf86cb0f261c9c44a82a7051a1f9404984ab054a1004301844300da043c0a78b890152032c1c783910b9a167c13c852f006607940dc821880eb00d402c807709b2022c1f483f90b9a00f4053400f9236012c18284db0c2e004447e80d3091e00d4162858101260ea41da830b0822092c03f804106de003a018c059006a012c03288491236225400888fd012620341778119018e01d4043845100fa00c453083d3079a029402081b7015a0a340e6889a8063004447e845100b2225401a8087018e123c177809300ee136404583cb078e02940208031036e0e740564087895607a4467407d83320f5401e831d066901d602c8035009601944248895101a0bbc03a891a80ef00d402c834306761364192803d07f212d203ac01111fa0c2c169833b065a0c6c0d384da806b230402388950bfa230400888fd11aa1f9448d804b006a212418282c509b60a9c19980d3091e19a42a38581051a0e942ee8ad3143a1e4c09a81390b561e84572403580962304049809d005600d402e83cf03ba092c2b0842c80cb00d404e8093005601741e780bd03b901660258abd0087230400888fd12361204021884900960b1433785470551010e00888fd12361204049809d00960c14015803501a6017426d80430ade0dbc30b880d0c7e113c06387990e3e2f82021c0110126027c03a802b040207f402e84a906ce117402c40358056026a009c8e90701004601f81d9007e230448d80130096034c1588011062e26c41748207006a037c01c80f906da0d74043851b028e002201ac3171362081c0ee80d3101a16242c08b1b17b2016c01183e3004a018401a84328023004c02580d30562004406f803907622c6c182807d009a0f8c0488065068e0514021811680cb00e4239835d008703e415b401183ba034c03b8175101a151c2c0828d0cd21fb42c48b1b036e016c03f83e301222f64152805100ca010c2198475092612645d780110f3e15a43658c1301610196049852b09f608242b483448003019400040918122000205ec0e5000102e61168000816b093400040b185b60002019c033060d02160428000815f07ac00040ad82be0002052c16b00010266019809880eb01d4000409f877e000201cc0390001) (ReplayFast.packedGroup 5 0x700960c64001800100160ebc48d400380022f4c025800300d60c6400080050231000e000800b009618ec0e34001801a002c0258009056200441d780390006065c009800f062e033c173847704e6087c00083dd00f5004e005804b0012037c05c8457003e0214026802e80230034005804b00120ac40ee800f062e0ba4173830501a603a40f280110c0e182431d801d0a6610fc03586170b02123c31f81250f250046006800f00120c5c02582b105ce079417480e901a60774008806b0b0220342288129017500460078009012a002402582b1062e0ba40ee801101aa2a745c78281019d0046006804b00120ac418b82e700162c6c026805b07ba0f8c139827f019e0cd426884d5085d003e006804b03ba003c02f82ff02e9003e006800905960b8c29f804b10460772005c00d009600241588013062e26c417481e501d2003c01c800308ee03ec0ba853f0022111c092870100160c6413f878307ba24ac0cf808280230034025800903ba003c08c8489000605d429f866f0551003e00680090026012c158831705d203a44d881e5001e181c02f86090a660c640ba843f0066203c1f8805103ee0494380400f8096071c02581dd004e034a004c00d0096003c00a82c500220ebc0cb80d3112a1f9446a83050042180426d82a70c2e14ec2c0838b008a0024035848f0886100431f8023021e1e4c06b80cb01860dc4376867b07ea039c276818e8013004400a800f00110046006804b002a0b140828011112a0ef4016804700be05d4241853b07e2225c3378846802300340258015058a003c3008019006a05d40f78021128a14fc035844707e204641c58011065a0c6c191803d09b602240ca82a70036011402387e911b20d5c01480250686005c2cf80370756149405b83fb0ebe0154384806f12920e62012c00d11b21fa4307830906162bac1dc80e70de21bbc4ae875b004900a6006840107160fc425584c313722904231872d06e2190c38c84e080230034007801900420054025838b02320b1401a8175128a0a34223806b0a7e07bc300801106320c143f488d909b60114005859f135e149407a87590ebe1d6c02487090e5e01c40c989b914920dc44df8229065e1a72005c00b066d0066006804b002a00644a2805f02ea01ac29d80b3009500660068601009600541628105001e034c3f288d5060a122426d86170716111c00d83f10b0219bc4de853b108e02043cc879b0f3a011425687050e661d0c0318018802b0034007804b005222541de87f700e6182421f8047112e16044ee863b0bfe01ac1c580bb091e031c54b801516c900a6025803f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h36 h43 h56 h58 h60 h92 h94 h100 h107 h122 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3949,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,(R u57 (R u43 Z2067 43) 57),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z4031 u26 26) u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),Z2341,Z3333⟩,⟨⟨(R Z544 u107 107),Z4139,(R Z544 u107 107),(R Z544 u107 107)⟩,(R u94 Z1475 94),Z2560,Z3652⟩,⟨Z773,Z1757,(R u56 Z2768 56),Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R u65 Z63 65),(R u65 Z63 65)⟩,Z997,Z2144,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1231 u120 120),Z2372,Z3410⟩,⟨Z576,(R u94 Z1543 94),Z2616,Z3712⟩,⟨(R u1 Z821 1),(R u37 Z1880 37),(R u56 Z2807 56),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3990,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R u43 Z2224 43),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z444,(R (R Z4076 u32 32) u60 60),Z444,Z444⟩,Z1282,Z2418,Z3508⟩,⟨(R Z625 u5 5),Z1580,(R u56 (R u36 Z2659 36) 56),Z3761⟩,⟨Z877,(R u37 Z1910 37),(R u56 Z2867 56),Z3906⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4011,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u7 Z1137 7),(R (R Z2273 u100 100) u107 107),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z483,Z4115,Z483,Z483⟩,Z1378,(R Z2486 u128 128),Z3575⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),Z3792⟩,⟨Z911,(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R u65 Z23 65),(R u65 Z23 65)⟩,Z961,(R u57 (R u43 Z2080 43) 57),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z334,(R Z4035 u32 32),Z334,Z334⟩,(R u56 Z1189 56),Z2345,Z3339⟩,⟨⟨Z549,Z4151,Z549,Z549⟩,(R u94 Z1529 94),(R Z2566 u58 58),Z3658⟩,⟨Z790,Z1765,Z2773,Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1003,Z2154,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z398 1),Z4060,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1250 57),Z2380,Z3436⟩,⟨Z590,(R u94 Z1550 94),Z2627,Z3718⟩,⟨Z833,(R u101 Z1891 101),(R u56 Z2813 56),Z3884⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z3996 u60 60),(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1072 u69 69),(R u43 Z2230 43),Z3211⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,(R (R Z1338 u92 92) u122 122),Z2456,Z3514⟩,⟨Z653,Z1586,Z2675,Z3774⟩,⟨Z894,(R u101 Z1933 101),(R u56 Z2880 56),(R Z3910 u32 32)⟩⟩,⟨⟨⟨Z267,Z4016,Z267,Z267⟩,(R u7 Z1146 7),(R u37 Z2285 37),(R u56 Z3266 56)⟩,⟨⟨Z493,Z4121,Z493,Z493⟩,(R (R Z1390 u92 92) u123 123),(R u57 Z2497 57),Z3583⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),(R u101 Z2740 101),Z3820⟩,⟨Z921,Z2011,(R (R u57 Z2929 57) u58 58),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z341 7),Z4043,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1201 56),Z2349,Z3382⟩,⟨⟨Z560,Z4156,Z560,Z560⟩,(R u94 Z1533 94),Z2583,Z3665⟩,⟨Z797,(R u36 Z1822 36),Z2798,Z3868⟩⟩,⟨⟨⟨Z88,Z3979,Z88,Z88⟩,(R Z1017 u92 92),(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z415 65),(R Z4065 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1265 121),(R u43 Z2388 43),Z3449⟩,⟨(R Z597 u92 92),Z1565,(R Z2646 u123 123),Z3724⟩,⟨(R u65 Z851 65),(R u101 Z1898 101),Z2832,Z3896⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4000,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1076,(R u36 Z2238 36),Z3233⟩,⟨⟨Z470,Z4091,Z470,Z470⟩,Z1349,Z2461,Z3528⟩,⟨(R Z675 u30 30),Z1597,(R (R Z2694 u100 100) u120 120),Z3780⟩,⟨Z903,(R u101 Z1938 101),(R u56 Z2884 56),Z3918⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4020 u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1158 71),(R u101 Z2316 101),Z3318⟩,⟨⟨(R u43 Z500 43),Z4128,(R u43 Z500 43),(R u43 Z500 43)⟩,(R (R (R Z1420 u26 26) u32 32) u60 60),(R u121 Z2516 121),Z3593⟩,⟨(R u71 Z749 71),(R u36 Z1723 36),(R u56 Z2755 56),Z3826⟩,⟨Z932,(R u56 (R u36 Z2028 36) 56),(R u121 Z2942 121),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3963,(R u1 Z39 1),(R u1 Z39 1)⟩,Z993,(R Z2138 u58 58),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z362 71),(R Z4050 u32 32),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1220,Z2366,Z3390⟩,⟨⟨Z570,Z4161,Z570,Z570⟩,(R u94 Z1539 94),(R Z2592 u122 122),Z3675⟩,⟨Z804,(R u36 Z1843 36),(R Z2802 u120 120),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3984 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1022 u92 92),(R u43 Z2193 43),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨(R u65 Z428 65),(R Z4070 u32 32),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1274 121),(R u43 Z2395 43),Z3477⟩,⟨Z609,Z1571,Z2651,Z3753⟩,⟨Z865,Z1905,(R Z2855 u120 120),Z3901⟩⟩,⟨⟨⟨Z181,Z4004,Z181,Z181⟩,(R u94 Z1117 94),Z2265,Z3237⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,Z1364,Z2468,Z3539⟩,⟨(R u94 Z697 94),(R u94 Z1635 94),(R u37 Z2712 37),Z3786⟩,⟨Z907,(R u37 (R u7 Z1962 7) 37),(R u57 Z2921 57),Z3922⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4025 u26 26),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2332,Z3324⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,(R Z1469 u30 30),(R u121 Z2529 121),Z3613⟩,⟨Z762,(R u36 Z1728 36),Z2762,Z3830⟩,⟨Z944,Z2052,(R u57 Z3010 57),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,Z952,(R u57 Z2070 57),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R u71 Z328 71),(R Z4032 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,Z2342,Z3335⟩,⟨⟨(R Z545 u107 107),Z4147,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1499,(R Z2562 u58 58),Z3653⟩,⟨Z776,Z1758,Z2770,Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3970,(R u65 Z64 65),(R u65 Z64 65)⟩,Z999,Z2145,(R u121 Z3132 121)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,(R Z1234 u120 120),Z2374,Z3432⟩,⟨Z577,(R u94 Z1544 94),Z2618,Z3713⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),(R u56 Z2808 56),Z3881⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,Z1041,(R u43 (R u36 Z2225 36) 43),(R u94 Z3193 94)⟩,⟨⟨Z447,(R Z4077 u32 32),Z447,Z447⟩,(R u94 Z1319 94),(R Z2430 u107 107),Z3509⟩,⟨(R Z647 u69 69),Z1583,(R u56 Z2660 56),Z3762⟩,⟨Z880,(R u37 Z1912 37),(R u56 Z2868 56),Z3907⟩⟩,⟨⟨⟨Z247,Z4012,Z247,Z247⟩,(R u7 Z1139 7),Z2276,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z486,Z4118,Z486,Z486⟩,Z1384,Z2488,Z3577⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1677 1) 37),(R u101 Z2732 101),Z3801⟩,⟨Z913,(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R u57 Z2083 57),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z338 7),Z4037,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1194,Z2346,Z3351⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,(R u94 Z1530 94),(R Z2567 u58 58),Z3660⟩,⟨Z794,(R u43 (R u36 Z1773 36) 43),Z2784,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1006,Z2158,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z402 1),(R Z4062 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1251 57),Z2382,Z3437⟩,⟨(R Z593 u92 92),(R u94 Z1551 94),(R Z2641 u123 123),Z3719⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),(R u56 Z2815 56),Z3885⟩⟩,⟨⟨⟨Z158,Z3997,Z158,Z158⟩,(R Z1073 u69 69),(R u43 (R u36 Z2232 36) 43),Z3220⟩,⟨⟨Z458,Z4086,Z458,Z458⟩,Z1341,Z2457,Z3515⟩,⟨Z665,Z1588,Z2677,Z3775⟩,⟨Z899,(R u101 Z1934 101),(R u56 Z2881 56),Z3912⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4017 u26 26),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1148 7),(R u37 Z2291 37),Z3267⟩,⟨⟨Z496,Z4123,Z496,Z496⟩,(R (R Z1391 u92 92) u123 123),(R u57 Z2499 57),Z3585⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1703 65) 101),(R u101 Z2742 101),Z3821⟩,⟨Z922,(R u36 Z2022 36),(R u121 Z2939 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3960,(R u65 Z33 65),(R u65 Z33 65)⟩,Z976,(R Z2112 u107 107),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z343 7),Z4044,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1210,Z2356,Z3384⟩,⟨⟨Z563,Z4157,Z563,Z563⟩,(R u94 Z1536 94),(R Z2588 u122 122),Z3666⟩,⟨Z800,(R u36 Z1825 36),Z2799,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3980,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1018 u92 92),(R Z2168 u122 122),Z3155⟩,⟨⟨(R u65 Z422 65),(R Z4066 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1268 121),(R u43 Z2389 43),Z3458⟩,⟨(R Z598 u92 92),Z1566,Z2647,Z3733⟩,⟨(R u65 Z853 65),(R u101 Z1899 101),Z2843,Z3897⟩⟩,⟨⟨⟨Z162,Z4001,Z162,Z162⟩,Z1077,(R u36 Z2241 36),Z3234⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,Z1355,Z2462,Z3530⟩,⟨(R Z678 u30 30),Z1598,(R (R Z2696 u100 100) u120 120),Z3782⟩,⟨Z904,(R u101 Z1939 101),(R u56 Z2885 56),Z3919⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4021 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1161 71),(R u101 Z2322 101),Z3319⟩,⟨⟨(R u43 Z503 43),Z4129,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1447,(R u121 Z2519 121),Z3596⟩,⟨(R u71 Z751 71),(R u36 Z1724 36),(R u56 Z2757 56),Z3827⟩,⟨Z935,(R u36 Z2029 36),(R u121 Z2943 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3964,(R u1 Z42 1),(R u1 Z42 1)⟩,Z994,(R Z2140 u58 58),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z365 71),Z4051,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1222,Z2367,Z3397⟩,⟨⟨Z571,(R Z4165 u60 60),Z571,Z571⟩,(R u94 Z1540 94),(R Z2593 u122 122),Z3707⟩,⟨Z806,(R u36 Z1844 36),(R Z2803 u120 120),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,(R u43 Z2194 43),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z436,(R Z4072 u32 32),Z436,Z436⟩,(R u121 Z1276 121),(R u43 Z2401 43),Z3479⟩,⟨Z611,Z1572,(R u56 (R u36 Z2653 36) 56),Z3758⟩,⟨Z868,(R u37 Z1906 37),(R Z2856 u120 120),Z3902⟩⟩,⟨⟨⟨Z184,Z4007,Z184,Z184⟩,Z1125,Z2268,Z3253⟩,⟨⟨Z480,Z4100,Z480,Z480⟩,Z1365,(R Z2482 u128 128),Z3543⟩,⟨Z705,(R (R Z1657 u92 92) u128 128),(R u37 Z2714 37),Z3787⟩,⟨Z908,(R u37 (R u7 Z1971 7) 37),(R u57 Z2922 57),Z3925⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4027 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),Z2335,Z3327⟩,⟨⟨Z525,Z4135,Z525,Z525⟩,(R Z1470 u30 30),Z2537,Z3620⟩,⟨Z765,Z1730,(R u56 Z2764 56),Z3831⟩,⟨Z945,(R (R Z2058 u100 100) u120 120),(R u57 (R u43 Z3011 43) 57),(R Z3945 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u57 Z2074 57),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z330 71),(R Z4033 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2343,Z3337⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,(R u94 Z1527 94),(R Z2563 u58 58),Z3654⟩,⟨(R Z779 u32 32),(R Z1760 u100 100),Z2771,Z3839⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1000,Z2147,(R u121 Z3136 121)⟩,⟨⟨Z387,Z4058,Z387,Z387⟩,Z1235,Z2377,Z3433⟩,⟨Z579,(R u94 Z1545 94),Z2619,Z3715⟩,⟨(R u1 Z825 1),(R u101 Z1889 101),(R u56 Z2810 56),Z3882⟩⟩,⟨⟨⟨Z155,Z3993,Z155,Z155⟩,(R Z1046 u5 5),(R u43 Z2227 43),(R u94 Z3194 94)⟩,⟨⟨Z451,(R Z4078 u32 32),Z451,Z451⟩,(R u94 Z1320 94),(R Z2434 u107 107),Z3510⟩,⟨(R Z649 u69 69),Z1584,(R u36 Z2663 36),Z3763⟩,⟨Z883,Z1931,(R u56 Z2873 56),Z3908⟩⟩,⟨⟨⟨Z261,(R Z4014 u60 60),Z261,Z261⟩,(R u7 Z1141 7),(R u37 Z2278 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z488,Z4119,Z488,Z488⟩,(R Z1388 u92 92),(R u57 Z2490 57),Z3578⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1678 1) 37),(R u101 Z2734 101),Z3803⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3957 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,(R u121 Z2096 121),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4040,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 Z1195 56),Z2347,Z3353⟩,⟨⟨Z552,Z4153,Z552,Z552⟩,(R u94 Z1531 94),Z2571,Z3661⟩,⟨Z795,(R (R Z1813 u100 100) u107 107),Z2786,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3977 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1009,(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u1 Z405 1),Z4063,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1253 57),(R u43 Z2383 43),Z3439⟩,⟨(R Z595 u92 92),Z1553,(R Z2644 u123 123),Z3721⟩,⟨(R u65 Z845 65),(R u101 Z1895 101),Z2817,Z3886⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3998,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1074 u69 69),(R u36 Z2234 36),Z3231⟩,⟨⟨Z467,Z4089,Z467,Z467⟩,Z1346,Z2458,Z3525⟩,⟨Z667,Z1589,Z2682,Z3776⟩,⟨Z901,(R u101 Z1936 101),(R u56 Z2882 56),Z3913⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4018 u26 26),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u7 Z1149 7),(R u37 Z2294 37),(R u56 Z3272 56)⟩,⟨⟨(R u43 Z497 43),(R Z4126 u60 60),(R u43 Z497 43),(R u43 Z497 43)⟩,(R (R Z1392 u92 92) u123 123),(R u57 Z2503 57),Z3589⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1704 65) 101),Z2748,Z3822⟩,⟨Z924,(R u56 (R u36 Z2023 36) 56),(R u121 Z2940 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z978,Z2117,(R u57 Z3111 57)⟩,⟨⟨Z360,(R Z4047 u60 60),Z360,Z360⟩,Z1213,Z2358,Z3385⟩,⟨⟨Z568,(R Z4159 u60 60),Z568,Z568⟩,(R u94 Z1537 94),(R Z2589 u122 122),Z3670⟩,⟨Z801,(R u36 Z1839 36),(R Z2800 u120 120),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3981 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1020 u92 92),(R Z2169 u122 122),Z3158⟩,⟨⟨(R u65 Z424 65),(R Z4068 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1270 121),Z2392,Z3463⟩,⟨Z602,Z1568,(R u56 Z2648 56),Z3739⟩,⟨Z859,(R u101 Z1901 101),Z2847,Z3898⟩⟩,⟨⟨⟨Z178,(R Z4002 u32 32),Z178,Z178⟩,(R Z1098 u30 30),Z2261,Z3235⟩,⟨⟨Z476,(R Z4097 u60 60),Z476,Z476⟩,Z1362,Z2465,Z3531⟩,⟨(R u94 Z690 94),Z1605,(R (R Z2698 u100 100) u120 120),Z3783⟩,⟨Z905,Z1957,(R u57 Z2919 57),Z3920⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4023 u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1165 71),Z2329,Z3321⟩,⟨⟨(R u43 Z509 43),Z4131,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1461,(R u121 Z2523 121),Z3610⟩,⟨Z758,(R u36 Z1726 36),Z2758,Z3828⟩,⟨Z938,(R u56 (R u36 Z2030 36) 56),(R u121 Z2944 121),(R Z3942 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3965 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,(R Z2141 u58 58),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z366 71),Z4052,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1225,Z2369,Z3401⟩,⟨⟨Z572,(R Z4166 u60 60),Z572,Z572⟩,(R u94 Z1541 94),Z2594,Z3708⟩,⟨Z811,(R u37 Z1873 37),(R Z2805 u120 120),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3988,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1025,(R u43 Z2195 43),(R Z3182 u30 30)⟩,⟨⟨Z440,(R Z4073 u32 32),Z440,Z440⟩,(R u121 Z1277 121),Z2406,Z3501⟩,⟨Z618,(R Z1577 u32 32),(R u56 Z2654 56),Z3759⟩,⟨Z871,(R u37 Z1907 37),(R u56 Z2861 56),(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4008,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1129,(R (R Z2270 u100 100) u107 107),Z3257⟩,⟨⟨Z481,Z4102,Z481,Z481⟩,Z1366,(R Z2484 u128 128),Z3572⟩,⟨(R u7 Z713 7),Z1659,(R u37 Z2719 37),Z3789⟩,⟨Z909,(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57),Z3926⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4028 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),Z2336,Z3328⟩,⟨⟨Z531,(R Z4137 u60 60),Z531,Z531⟩,(R Z1471 u30 30),Z2541,Z3635⟩,⟨Z769,Z1737,(R u56 Z2766 56),Z3832⟩,⟨Z947,(R (R Z2060 u100 100) u120 120),(R u57 Z3012 57),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3953,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R u57 (R u43 Z2076 43) 57),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4034,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1186 56),Z2344,Z3338⟩,⟨⟨Z548,(R Z4150 u60 60),Z548,Z548⟩,(R u94 Z1528 94),(R Z2565 u58 58),Z3656⟩,⟨(R Z782 u32 32),(R Z1761 u100 100),Z2772,Z3840⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3973,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1002,Z2152,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z389 1),Z4059,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1248 57),Z2379,Z3434⟩,⟨Z583,(R u94 Z1546 94),Z2624,Z3716⟩,⟨(R u1 Z830 1),(R u101 Z1890 101),(R u56 Z2811 56),Z3883⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3994,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1070 u69 69),(R u43 (R u36 Z2228 36) 43),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z453,Z4083,Z453,Z453⟩,(R u94 Z1331 94),Z2435,Z3512⟩,⟨Z652,Z1585,(R u56 (R u36 Z2666 36) 56),Z3764⟩,⟨Z892,(R u101 Z1932 101),(R u56 Z2879 56),(R Z3909 u32 32)⟩⟩,⟨⟨⟨Z264,Z4015,Z264,Z264⟩,(R u7 Z1145 7),(R u37 Z2281 37),(R Z3263 u123 123)⟩,⟨⟨Z491,Z4120,Z491,Z491⟩,(R (R Z1389 u92 92) u123 123),(R u57 Z2493 57),Z3579⟩,⟨Z728,(R u101 (R u65 Z1692 65) 101),(R u101 Z2738 101),Z3805⟩,⟨Z919,(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u121 Z2100 121),Z3105⟩,⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1198 56),Z2348,Z3372⟩,⟨⟨Z554,(R Z4155 u60 60),Z554,Z554⟩,(R u94 Z1532 94),Z2580,Z3663⟩,⟨Z796,(R u36 Z1819 36),Z2796,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1012,(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z410,Z4064,Z410,Z410⟩,(R u57 Z1254 57),Z2385,Z3446⟩,⟨(R Z596 u92 92),Z1564,(R Z2645 u123 123),Z3722⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),Z2824,Z3895⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3999 u26 26),(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1075 u69 69),Z2236,Z3232⟩,⟨⟨Z469,Z4090,Z469,Z469⟩,Z1347,Z2460,Z3527⟩,⟨Z670,Z1592,Z2688,Z3778⟩,⟨Z902,(R u101 Z1937 101),(R u56 Z2883 56),Z3914⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4019 u26 26) u32 32),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1151,Z2299,(R u56 Z3278 56)⟩,⟨⟨Z499,(R Z4127 u60 60),Z499,Z499⟩,Z1402,Z2511,Z3591⟩,⟨(R u71 Z748 71),Z1712,Z2753,Z3823⟩,⟨Z926,(R u56 Z2025 56),(R u121 Z2941 121),Z3939⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3962 u26 26),Z35,Z35⟩,Z992,Z2135,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z361 71),Z4048,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1219,Z2361,Z3386⟩,⟨⟨Z569,Z4160,Z569,Z569⟩,(R u94 Z1538 94),(R Z2591 u122 122),Z3674⟩,⟨Z803,(R u36 Z1842 36),(R Z2801 u120 120),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1021 u92 92),(R u43 Z2191 43),(R Z3179 u58 58)⟩,⟨⟨(R u65 Z427 65),(R Z4069 u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1271 121),(R u43 Z2394 43),Z3469⟩,⟨Z605,Z1569,(R u36 Z2650 36),Z3752⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),Z2850,Z3900⟩⟩,⟨⟨⟨Z179,Z4003,Z179,Z179⟩,(R Z1102 u30 30),Z2262,Z3236⟩,⟨⟨Z477,(R Z4098 u60 60),Z477,Z477⟩,Z1363,Z2466,Z3534⟩,⟨(R u94 Z695 94),(R u94 Z1634 94),Z2700,Z3784⟩,⟨Z906,Z1958,(R u57 Z2920 57),Z3921⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4024 u26 26),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1167 71),Z2330,Z3322⟩,⟨⟨(R u43 Z512 43),Z4133,(R u43 Z512 43),(R u43 Z512 43)⟩,(R Z1468 u30 30),(R u121 Z2525 121),Z3612⟩,⟨Z759,(R u36 Z1727 36),Z2760,Z3829⟩,⟨Z940,(R u56 Z2031 56),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3943⟩⟩⟩,⟨⟨⟨⟨Z61,Z3966,Z61,Z61⟩,Z996,(R Z2143 u58 58),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z367 71),Z4054,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1230 u120 120),Z2371,Z3403⟩,⟨⟨Z573,Z4167,Z573,Z573⟩,(R u94 Z1542 94),Z2615,Z3710⟩,⟨(R u1 Z814 1),(R u37 Z1879 37),Z2806,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3989,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1028,Z2223,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z441,(R Z4074 u32 32),Z441,Z441⟩,(R u121 Z1279 121),Z2411,Z3506⟩,⟨(R Z621 u5 5),(R Z1578 u32 32),(R u36 Z2657 36),Z3760⟩,⟨Z876,(R u37 Z1909 37),(R u56 Z2862 56),(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4010,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1135 7),(R (R Z2271 u100 100) u107 107),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z482,Z4114,Z482,Z482⟩,Z1367,(R Z2485 u128 128),Z3574⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),Z2722,Z3791⟩,⟨Z910,(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57),Z3927⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4029 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2339,Z3330⟩,⟨⟨(R Z541 u107 107),Z4138,(R Z541 u107 107),(R Z541 u107 107)⟩,(R Z1472 u30 30),Z2551,Z3641⟩,⟨Z771,Z1755,(R u56 Z2767 56),Z3833⟩,⟨Z948,Z2064,(R u57 (R u43 Z3013 43) 57),Z3947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
