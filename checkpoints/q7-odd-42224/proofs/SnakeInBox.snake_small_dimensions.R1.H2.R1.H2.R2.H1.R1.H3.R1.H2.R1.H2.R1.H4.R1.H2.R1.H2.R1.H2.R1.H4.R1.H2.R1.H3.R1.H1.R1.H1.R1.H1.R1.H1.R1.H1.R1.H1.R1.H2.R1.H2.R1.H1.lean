import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1780375 : Store4 := (node (node (node (node (node (lf 155653) (lf 35737416572945) (lf 14967087323) (lf 3162371)) (node (lf 14161240211) (lf 4501284810151336230954) (lf 1013431976446263456) (lf 3244363)) (node (lf 53330676293663) (lf 55531042054213) (lf 15638012073) (lf 139650460008506)) (node (lf 127004935774371) (lf 53331750395977) (lf 2023651) (lf 127004935774371))) (node (node (lf 22541666164741) (lf 3959873587) (lf 12839366271999406669900) (lf 3293455)) (node (lf 47832447049751) (lf 35738356244511) (lf 1053968771944571042) (lf 3342687)) (node (lf 1335331) (lf 179226167279687) (lf 1639378441399517260) (lf 139652339056726)) (node (lf 468400752277372936) (lf 5839151123) (lf 8523849851) (lf 468400752277372936))) (node (node (lf 112709673787525) (lf 1515685) (lf 69825498701915) (lf 3162407)) (node (lf 17593863946248) (lf 106115691405495) (lf 61029808365639) (lf 116558433779736)) (node (lf 55528088969251) (lf 128107668906121) (lf 1957999) (lf 55528088969251)) (node (lf 11745452195) (lf 14295916741) (lf 16846250171) (lf 11745452195))) (node (node (lf 5436088337) (lf 9076653869361651925142) (lf 1144037465621479582) (lf 3309885)) (node (lf 2080595991) (lf 1581121) (lf 57731273498697) (lf 117659019165736)) (node (lf 1351813) (lf 5436448837) (lf 16040960177) (lf 1351813)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 16980476124) (lf 7449485359)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 14967070875) (lf 3252619)) (node (lf 1253509) (lf 4501284809600976371738) (lf 7181475939) (lf 3178833)) (node (lf 53330676293649) (lf 55531042021381) (lf 7315742763) (lf 126456722931776)) (node (lf 127005875298467) (lf 1513262256791060496) (lf 2056403) (lf 127005875298467))) (node (node (lf 40134926016521) (lf 3959840787) (lf 139103322218715) (lf 3277079)) (node (lf 118207768879251) (lf 69823350956079) (lf 486445941139456068) (lf 3211631)) (node (lf 6644080675) (lf 14362935495) (lf 15906726117) (lf 126459138850916)) (node (lf 128105521225897) (lf 14698602707) (lf 8523833451) (lf 128105521225897))) (node (node (lf 253969) (lf 30239992635415) (lf 69825364451415) (lf 3260715)) (node (lf 7969822190145161576584) (lf 106115691372719) (lf 468430992672604198) (lf 1572928)) (node (lf 11342749859) (lf 8560262138234951729288) (lf 1648386740300103782) (lf 11342749859)) (node (lf 15772115115) (lf 1761367) (lf 68727732019293) (lf 15772115115))) (node (node (lf 14026940557) (lf 12953526455) (lf 53332690051105) (lf 3350935)) (node (lf 10805829787) (lf 35738289143856) (lf 57731273269289) (lf 138549740404776)) (node (lf 25841275035683) (lf 7315497029) (lf 1071986469257216176) (lf 25841275035683)) (node (lf 7449468967) (lf 123709622509721) (lf 69827176546398) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 1450153) (lf 1810525) (lf 3350935)) (node (lf 116558434287748) (lf 1126004372998013082) (lf 7181459491) (lf 3195229)) (node (lf 106113677910169) (lf 125907840344261) (lf 4501501009324950700074) (lf 125357748158536)) (node (lf 1035927981531652258) (lf 14027399313) (lf 17114783975) (lf 1035927981531652258))) (node (node (lf 9740205152083120300036) (lf 1466531) (lf 139103322218701) (lf 3326235)) (node (lf 118209782210711) (lf 69823216705591) (lf 486445941139210276) (lf 3342703)) (node (lf 3615787041520735256611) (lf 44535120453641) (lf 1941733) (lf 139654889193596)) (node (lf 8560118005452542083208) (lf 1744981) (lf 8255135803) (lf 8560118005452542083208))) (node (node (lf 1302673) (lf 30239925518358) (lf 12913288357382577635358) (lf 3260721)) (node (lf 120409073901723) (lf 140200686117023) (lf 9076870068535266394310) (lf 1835104)) (node (lf 15369281699) (lf 876621) (lf 16040943847) (lf 15369281699)) (node (lf 15906201765) (lf 51682885648406) (lf 68727664902236) (lf 15906201765))) (node (node (lf 1204243) (lf 101717107875993) (lf 53332488618016) (lf 3293509)) (node (lf 10671579287) (lf 106115691389089) (lf 7047028777) (lf 138550679928886)) (node (lf 56628003282983) (lf 14027432077) (lf 1007715) (lf 56628003282983)) (node (lf 16040468655) (lf 123709622395033) (lf 140204578824415) (lf 16040468655)))) (node (node (node (lf 1155205) (lf 106114751733905) (lf 53332555767885) (lf 3162383)) (node (lf 30238650343447) (lf 173731159187514) (lf 15369789603) (lf 3162463)) (node (lf 123705863905425) (lf 954875284611965060) (lf 1941613) (lf 125358553464916)) (node (lf 26940786647049) (lf 5839167571) (lf 16577781943) (lf 26940786647049))) (node (node (lf 110512261177481) (lf 12282388627) (lf 1135030266232520908) (lf 3293473)) (node (lf 18143619768329) (lf 69823216672799) (lf 1062975421309026468) (lf 1245208)) (node (lf 15235080355) (lf 468414498119122952) (lf 139104127590605) (lf 15235080355)) (node (lf 58827831861283) (lf 5704925252) (lf 16980598971) (lf 58827831861283))) (node (node (lf 2214731785) (lf 135802505339063) (lf 123710025162911) (lf 3178813)) (node (lf 2214846491) (lf 140200551866527) (lf 9076870068535266164902) (lf 2080894)) (node (lf 15369314469) (lf 1925325) (lf 17114718383) (lf 15369314469)) (node (lf 129753781928076) (lf 8191327264458147414166) (lf 139105000063196) (lf 129753781928076))) (node (node (lf 369322658980085779) (lf 106115288604825) (lf 1013431976714764496) (lf 3260743)) (node (lf 8191210140627843104918) (lf 106115624206496) (lf 15638257833) (lf 123157785346106)) (node (lf 10847144907794660253730) (lf 15906611405) (lf 811059) (lf 10847144907794660253730)) (node (lf 12819226791) (lf 1794139) (lf 1148555360443547838) (lf 12819226791))))) (node (node (node (node (lf 286725) (lf 1369121227842846736) (lf 16846135515) (lf 3187075)) (node (lf 1253523) (lf 4501284810151336230938) (lf 1013430876934635680) (lf 3260747)) (node (lf 35736342700049) (lf 46734143692805) (lf 1049465172316979368) (lf 109964048269376)) (node (lf 100617059377319) (lf 53331750395921) (lf 2023635) (lf 100617059377319))) (node (node (lf 40134925950981) (lf 3691405347) (lf 12839492374438441861196) (lf 3326223)) (node (lf 10256777031044749778962) (lf 69823350956091) (lf 1876069) (lf 3195235)) (node (lf 2617548835) (lf 179227241021511) (lf 16980484331) (lf 125359358771296)) (node (lf 468400752277356552) (lf 14430150867) (lf 8389615723) (lf 468400752277356552))) (node (node (lf 13758505101) (lf 12349489316) (lf 69825498701911) (lf 3260711)) (node (lf 2147688456) (lf 106115691405487) (lf 61029808136231) (lf 1376296)) (node (lf 55528088969221) (lf 8560262142083443769540) (lf 69826438324327) (lf 55528088969221)) (node (lf 12550791339) (lf 14564368581) (lf 16846119099) (lf 12550791339))) (node (node (lf 5436219409) (lf 9076626847213796245654) (lf 1144036915530088606) (lf 3326269)) (node (lf 4228112407) (lf 35738356260897) (lf 57731273498665) (lf 123156577386536)) (node (lf 1876133) (lf 6241787981) (lf 16040927409) (lf 1876133)) (node (lf 4228243499) (lf 123709622509781) (lf 2089087) (lf 4228243499)))) (node (node (node (lf 10872832132) (lf 11879702697) (lf 14698569883) (lf 3285391)) (node (lf 14295441541) (lf 855786745484361882) (lf 6778806307) (lf 3211601)) (node (lf 10625612834976808763408) (lf 11953868503918762827780) (lf 7449960547) (lf 138551351017536)) (node (lf 819750800968704162) (lf 15101206733) (lf 2056371) (lf 819750800968704162))) (node (node (lf 40134926082057) (lf 11289668611578869858322) (lf 139103053766869) (lf 3195163)) (node (lf 100615985504407) (lf 69823350956063) (lf 486445941139456036) (lf 3244399)) (node (lf 2886000675) (lf 15436677319) (lf 16980484331) (lf 138553766936676)) (node (lf 6789194545579406164104) (lf 14430134419) (lf 8523833435) (lf 6789194545579406164104))) (node (node (lf 385041) (lf 34638307581975) (lf 69825364418591) (lf 3309867)) (node (lf 1269787) (lf 106115691372703) (lf 495453140528185382) (lf 1638472)) (node (lf 11342749859) (lf 8560262142083443769480) (lf 1648378493627318318) (lf 11342749859)) (node (lf 102816082649251) (lf 47834326425623) (lf 68727732019261) (lf 102816082649251))) (node (node (lf 11879587985) (lf 12416639145) (lf 53332622934096) (lf 3178821)) (node (lf 10805829783) (lf 35738289143840) (lf 7047258185) (lf 102266795671606)) (node (lf 30239321546787) (lf 7315628109) (lf 130857723101360) (lf 30239321546787)) (node (lf 7449600047) (lf 119311441666201) (lf 69827176546366) (lf 7449600047)))) (node (node (node (lf 4630814725) (lf 12953460881) (lf 53332555817045) (lf 3178761)) (node (lf 1237015) (lf 1126002723126591642) (lf 13060772241828668530722) (lf 3244381)) (node (lf 123705863954585) (lf 125908377215173) (lf 16040960235) (lf 126457259802696)) (node (lf 1384489) (lf 15101206673) (lf 17114783959) (lf 1384489))) (node (node (lf 92918464454789) (lf 1466515) (lf 139103053717709) (lf 3178785)) (node (lf 819742003801809042) (lf 69823216705583) (lf 1062977070778040516) (lf 3252619)) (node (lf 11208532131) (lf 57729259986953) (lf 16980484301) (lf 11208532131)) (node (lf 8560118009301034123400) (lf 51132995625029) (lf 17114833147) (lf 8560118009301034123400))) (node (node (lf 1433745) (lf 34088551759894) (lf 123710025195735) (lf 3309873)) (node (lf 120409073868947) (lf 105015911309471) (lf 9076870068535266394278) (lf 1867876)) (node (lf 15369281699) (lf 876635) (lf 17114718443) (lf 15369281699)) (node (lf 96768433094796) (lf 47834259308566) (lf 68727664902204) (lf 96768433094796))) (node (node (lf 1812127763) (lf 12953526441) (lf 123710025212065) (lf 3342661)) (node (lf 12819095707) (lf 869299194036617376) (lf 15638257893) (lf 105565599039546)) (node (lf 56628540153895) (lf 14832738501) (lf 1007699) (lf 56628540153895)) (node (lf 11745452199) (lf 1008925627905638552) (lf 140204578693311) (lf 11745452199)))) (node (node (node (lf 1613957) (lf 12953460905) (lf 68725987057749) (lf 3211535)) (node (lf 47830836387863) (lf 1564735) (lf 15772475619) (lf 3211615)) (node (lf 123708011454617) (lf 1026937276696404100) (lf 68726792478821) (lf 126458065109076)) (node (lf 216195324652584968) (lf 6107603027) (lf 16577650871) (lf 216195324652584968))) (node (node (lf 110512261243017) (lf 12550824099) (lf 1135030266232471756) (lf 3178789)) (node (lf 17593863946248) (lf 96114251527134608856825886) (lf 1062977070777794724) (lf 92369177608216)) (node (lf 15235113123) (lf 468418346611163144) (lf 16980484325) (lf 15235113123)) (node (lf 1342130966160039970) (lf 50583239802948) (lf 17114816747) (lf 1342130966160039970))) (node (node (lf 3288473609) (lf 135802102669479) (lf 140202833862815) (lf 3195197)) (node (lf 2214846487) (lf 140200551833775) (lf 9076870067985174806694) (lf 102265856147496)) (node (lf 11342749829) (lf 1925339) (lf 140203773485287) (lf 11342749829)) (node (lf 129754184581260) (lf 9076798002144061571222) (lf 16980590828) (lf 129754184581260))) (node (node (lf 1237139) (lf 864792845495894168) (lf 8302034753247350751392) (lf 3342663)) (node (lf 1318945) (lf 869299194036617376) (lf 15638241481) (lf 125356808634426)) (node (lf 10847144912193109418018) (lf 14832738445) (lf 679987) (lf 10847144912193109418018)) (node (lf 16040452263) (lf 6376104027) (lf 1148555359906676926) (lf 16040452263))))) (node (node (node (node (lf 286739) (lf 1369129474381430800) (lf 14832853147) (lf 3195139)) (node (lf 14295441555) (lf 4501284810151336165402) (lf 1859683) (lf 3293515)) (node (lf 53328528744465) (lf 55530236715013) (lf 7449976939) (lf 117660629778496)) (node (lf 127005338443943) (lf 53331750363153) (lf 2023603) (lf 127005338443943))) (node (node (lf 22541666230281) (lf 3691405331) (lf 12839492372788973043788) (lf 3211543)) (node (lf 10256777044239291965458) (lf 35738356211759) (lf 55531981545509) (lf 3260781)) (node (lf 2885984291) (lf 179227241136199) (lf 1941739) (lf 126458870415456)) (node (lf 101716705222823) (lf 14698586323) (lf 8389615707) (lf 101716705222823))) (node (node (lf 13758472325) (lf 1499191) (lf 53332690001951) (lf 3309863)) (node (lf 14564139161) (lf 106115691405471) (lf 495453140528414790) (lf 1490998)) (node (lf 1315073083908046852) (lf 7969930299079227113608) (lf 69826438324271) (lf 1315073083908046852)) (node (lf 12550758563) (lf 14832804037) (lf 9372081034554964132026) (lf 12550758563))) (node (node (lf 9731940489) (lf 9076653869361651826838) (lf 1843297) (lf 3162431)) (node (lf 6375596055) (lf 35738356162593) (lf 7047274569) (lf 125355600674856)) (node (lf 15369281669) (lf 7315529805) (lf 130857723298000) (lf 15369281669)) (node (lf 7449468971) (lf 119311441764553) (lf 69827243663455) (lf 7449468971)))) (node (node (node (lf 1089541) (lf 12953460911) (lf 16846119067) (lf 3293443)) (node (lf 1745049) (lf 1126004372998078634) (lf 7181492323) (lf 3342673)) (node (lf 10625756950164884619280) (lf 11953940561512800755716) (lf 7449960491) (lf 139650862661696)) (node (lf 1035923583082487970) (lf 14027432081) (lf 1859795) (lf 1035923583082487970))) (node (node (lf 9740061028098951421956) (lf 1499315) (lf 123709890928845) (lf 3244315)) (node (lf 118209782161559) (lf 34638576148527) (lf 468429893160960036) (lf 3285391)) (node (lf 3422871587) (lf 15436792007) (lf 16980484325) (lf 139653278580836)) (node (lf 8560118009301034123428) (lf 14698569875) (lf 8523833403) (lf 8560118009301034123428))) (node (node (lf 385055) (lf 34088551858214) (lf 12913153249393756520478) (lf 3178801)) (node (lf 1270064574955216914) (lf 140200686117047) (lf 495452590436827174) (lf 1736788)) (node (lf 125905424130211) (lf 8560262142083443753096) (lf 1648386740300103726) (lf 125905424130211)) (node (lf 1053944579064422562) (lf 52232641372183) (lf 68727731888189) (lf 1053944579064422562))) (node (node (lf 14027071633) (lf 12416639129) (lf 53332622934048) (lf 3195205)) (node (lf 12819112095) (lf 35738289045536) (lf 7047258153) (lf 123157516910646)) (node (lf 56627600613411) (lf 14832771277) (lf 130857454665904) (lf 56627600613411)) (node (lf 4058562945784431853606) (lf 123709622493385) (lf 69827176415294) (lf 4058562945784431853606)))) (node (node (node (lf 1122437) (lf 1581233) (lf 68725987057755) (lf 3227913)) (node (lf 30238247673875) (lf 68723839311931) (lf 15504023779) (lf 3277149)) (node (lf 123708011454623) (lf 125907571875973) (lf 15772442795) (lf 138551887888456)) (node (lf 22542605918217) (lf 1008921229187940496) (lf 17114783927) (lf 22542605918217))) (node (node (lf 92919001325701) (lf 12550856883) (lf 1008927827197329612) (lf 3211553)) (node (lf 963857191877664914) (lf 69823216705567) (lf 1062977070778040484) (lf 3187075)) (node (lf 11476967587) (lf 44535120437257) (lf 2072813) (lf 11476967587)) (node (lf 8560118009301034107016) (lf 50583239802948) (lf 16980599019) (lf 8560118009301034107016))) (node (node (lf 11678236816) (lf 105015777091751) (lf 140202833862875) (lf 3195187)) (node (lf 119857371898002) (lf 140200551866551) (lf 8781695141208057757862) (lf 1884262)) (node (lf 1384613) (lf 181426532859980) (lf 17114718439) (lf 1384613)) (node (lf 129754184630436) (lf 51682885550102) (lf 68727664771132) (lf 129754184630436))) (node (node (lf 3422740499) (lf 12953526425) (lf 123710025179297) (lf 3211591)) (node (lf 14966579355) (lf 106115624272048) (lf 128108608659657) (lf 116560715481146)) (node (lf 56628540137507) (lf 15906480325) (lf 1007667) (lf 56628540137507)) (node (lf 12819226795) (lf 977398781112287384) (lf 1148555360443678942) (lf 12819226795)))) (node (node (node (lf 13221798021) (lf 11879653521) (lf 68725987057741) (lf 3244303)) (node (lf 47832447000599) (lf 35738356244535) (lf 15504007331) (lf 3277151)) (node (lf 123708011454609) (lf 1630279) (lf 68726792429645) (lf 125358687682646)) (node (lf 468400752277372964) (lf 5704933395) (lf 1144050110474928310) (lf 468400752277372964))) (node (node (lf 900803498022609028) (lf 12550824083) (lf 1826911) (lf 3195173)) (node (lf 2147688470) (lf 96114251527134608588390430) (lf 1892455) (lf 102264782405656)) (node (lf 8338730055520019054755) (lf 468418346611146760) (lf 15906676941) (lf 8338730055520019054755)) (node (lf 1342130966965370923) (lf 6174711876) (lf 17114816731) (lf 1342130966965370923))) (node (node (lf 5435957257) (lf 7010591510958326464662) (lf 140202699612375) (lf 3244349)) (node (lf 4228128799) (lf 140200551833759) (lf 1908841) (lf 105564391079976)) (node (lf 15369314469) (lf 15705260236) (lf 140203773452463) (lf 15369314469)) (node (lf 3288719399) (lf 9076770979996205891734) (lf 16980590812) (lf 3288719399))) (node (node (lf 1269907) (lf 1531963) (lf 1013431976714764448) (lf 3162443)) (node (lf 35736342749209) (lf 106115221553312) (lf 15638241449) (lf 126456320278586)) (node (lf 96218610196643) (lf 8707854109071898083468) (lf 67076786634802) (lf 96218610196643)) (node (lf 1450033) (lf 6241869907) (lf 1148553160883421374) (lf 1450033))))) (node (node (node (node (lf 141839281831940) (lf 1450159) (lf 14967070931) (lf 3227907)) (node (lf 1745043) (lf 4501275802401721630746) (lf 6913040483) (lf 3342667)) (node (lf 53330676293657) (lf 55531042086981) (lf 7315742819) (lf 125357211287616)) (node (lf 127005875314855) (lf 1513254010118275088) (lf 2056419) (lf 127005875314855))) (node (node (lf 40133852274697) (lf 3959840803) (lf 123709890978005) (lf 3227927)) (node (lf 100615582834835) (lf 69823350956087) (lf 59930162274341) (lf 3309933)) (node (lf 3422855203) (lf 127008023060679) (lf 139104127639781) (lf 139653010145376)) (node (lf 128105521160359) (lf 14295916691) (lf 8389615675) (lf 128105521160359))) (node (node (lf 112159850864772) (lf 34638307680279) (lf 69825498701855) (lf 3195179)) (node (lf 101715631349897) (lf 140200686117051) (lf 495453140528414758) (lf 1523770)) (node (lf 1315106069256880132) (lf 8560226109437932765320) (lf 69826438291503) (lf 1315106069256880132)) (node (lf 15771984035) (lf 990910679573217476) (lf 2072701) (lf 15771984035))) (node (node (lf 10805715085) (lf 9076653868811560468630) (lf 53332690051153) (lf 3277119)) (node (lf 6375858207) (lf 35738221944865) (lf 7047274537) (lf 126455112319016)) (node (lf 1368103) (lf 6241755205) (lf 130857723297968) (lf 1368103)) (node (lf 4228243495) (lf 123709622509769) (lf 69827243663423) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 12953460905) (lf 9224371956933029675162) (lf 3326211)) (node (lf 1745029) (lf 1126004372998078618) (lf 6913024035) (lf 3178845)) (node (lf 10625756967207516225552) (lf 117111747322053) (lf 7181459499) (lf 117661166649416)) (node (lf 1035927981531660455) (lf 15101206729) (lf 1126035161941164210) (lf 1035927981531660455))) (node (node (lf 9740205143287027277828) (lf 1532083) (lf 139103322218709) (lf 3277083)) (node (lf 118209782145171) (lf 34638576148511) (lf 486444291670442020) (lf 3309935)) (node (lf 3422904355) (lf 1646665) (lf 15906676941) (lf 138553901154406)) (node (lf 8560081976655523119240) (lf 981902380739747986) (lf 8255266875) (lf 8560081976655523119240))) (node (node (lf 148437157003280) (lf 34088551858198) (lf 12913288357932669026334) (lf 3211569)) (node (lf 102815008776339) (lf 140200686117039) (lf 131407143526567) (lf 1753174)) (node (lf 1351843) (lf 745549) (lf 1648386740300070958) (lf 1351843)) (node (lf 11879669925) (lf 51682885648454) (lf 68726792364093) (lf 11879669925))) (node (node (lf 7674638256168252833928) (lf 106115288719529) (lf 53332622835744) (lf 3227973)) (node (lf 14966595743) (lf 35738154827808) (lf 57731139051561) (lf 125356540198966)) (node (lf 30239724216359) (lf 15906513101) (lf 129757943038128) (lf 30239724216359)) (node (lf 11879702695) (lf 123709622493337) (lf 69826371108926) (lf 11879702695)))) (node (node (node (lf 11074084997) (lf 1450129) (lf 68725718605909) (lf 3326217)) (node (lf 47830433718291) (lf 173727132655674) (lf 15772459235) (lf 3342685)) (node (lf 106113677861009) (lf 125908377247941) (lf 9224444023324234498218) (lf 139651399532616)) (node (lf 26940786663433) (lf 1728595) (lf 16577781975) (lf 26940786663433))) (node (node (lf 92919001391241) (lf 12282388643) (lf 1135030266232520916) (lf 3277089)) (node (lf 1253401) (lf 69823216672815) (lf 1044961022799544484) (lf 3219847)) (node (lf 11476983971) (lf 468418346611163204) (lf 1941709) (lf 11476983971)) (node (lf 32438747488291) (lf 6174711890) (lf 16980599003) (lf 32438747488291))) (node (node (lf 1187857) (lf 105015777091735) (lf 140202833862871) (lf 3309875)) (node (lf 1302559) (lf 140200551866543) (lf 9076843046387410583718) (lf 2064508)) (node (lf 11342749829) (lf 1794253) (lf 16040911023) (lf 11342749829)) (node (lf 129754184630412) (lf 9076798002144061571270) (lf 68726725247036) (lf 129754184630412))) (node (node (lf 5570224147) (lf 12416524441) (lf 123710025113761) (lf 3227975)) (node (lf 14966841503) (lf 106115624272032) (lf 15638257865) (lf 117660227125306)) (node (lf 56628540203047) (lf 13758931085) (lf 811091) (lf 56628540203047)) (node (lf 16040452267) (lf 1008925627771322520) (lf 1148555360443678910) (lf 16040452267)))) (node (node (node (lf 1122313) (lf 12953460881) (lf 68725718556749) (lf 3260687)) (node (lf 47832446984211) (lf 35738356244527) (lf 15772442787) (lf 3318163)) (node (lf 864779649745617040) (lf 56630687899719) (lf 1639370194860933196) (lf 138552827412566)) (node (lf 468396903785332744) (lf 6107619411) (lf 2056315) (lf 468396903785332744))) (node (node (lf 9731940485) (lf 1515699) (lf 53332690034775) (lf 3309861)) (node (lf 1677901832) (lf 96114251522628260181950494) (lf 61029942616135) (lf 105563317338136)) (node (lf 1351717) (lf 128106595147913) (lf 16980484301) (lf 1351717)) (node (lf 1342130966965346338) (lf 14832804051) (lf 17114816699) (lf 1342130966965346338))) (node (node (lf 3288604689) (lf 9076653869361651925158) (lf 1008928926708973726) (lf 3277117)) (node (lf 6375612447) (lf 9371810785588483047582) (lf 7047274597) (lf 109962437656616)) (node (lf 125905424130181) (lf 1679437) (lf 1144045712696983726) (lf 125905424130181)) (node (lf 4228259887) (lf 9076798002144061472918) (lf 139105000063196) (lf 4228259887))) (node (node (lf 10403111059) (lf 34638710399027) (lf 1013431976714698912) (lf 3195211)) (node (lf 53328528793625) (lf 1613893) (lf 128108474212521) (lf 138550948364346)) (node (lf 100616656707747) (lf 1712209) (lf 2056439) (lf 100616656707747)) (node (lf 35737416622121) (lf 6241869851) (lf 9408965512754617893054) (lf 35737416622121))))))
set_option maxRecDepth 524288 in
private def p1780375 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13bc3fd485f8b6e177242ec0cd0511216e22084470ecd216601281050185215e010819e90ab0e741db4649819a19240dd48538b5a17ac14481e50a1a013c357854a908b13bc4224851863a0f62427c7e90d951e9608387e88dc716341eb46b782de1ada359c2ad0d651ade0b5880a8d6b188c19246b3844205bc12646ad8e4613b437146a5872615ba351c6110d41103e2e1840e8d3f0f641ed859706551a6611a82d509b316fc1464033806601ba202c48b0af908f620285c3047a08ec149423d8b86002c348823d0525135626a858109b11a46069800a8cd3110c40a46638cd2198a318c6690c61185e334861686ab1a7c1aa404f8d3e013a003c69f000d19c634f86708c731a7c31c46858d5a1a92313c6b30c4d19de35986768c3b1adc30e44938d6e124a336c6b70f49181635b86048ccb1adc348465b8d6e19b232bc6b70cb5186635a86188cab1ad433246418d6a1902310c6b50d31124e351849286ab1a141aa422b8cae08aa30ec6550455013e310804e8c331864027460d8c3a013a003c60d000d1eee2e187ba9033140440c47bf89be1efa3d5c2210f551dd627d8774908f0b54423479184621e423acc1f30eb1213640685d49097165c19384d090930e6404e83d08c3f187c02747bd800e1ef431248478b2a16fc2ff46058c0a001a422c3010671210e20d85d09083126409e483f88ae0e3c1f38478907b085c1038054907703341434839838a0a32316c1c70279181e06680070c0e18b233fc3550a9619fc35b86a8906f0fc41c7847a8ca3194435686368807162c2fc4401880610042fc41d786f20dec0eb4835846a17040e4828c906716842e8436d86da0de42b544bb8a6212ea418c44b08921d9a417c5550acd156e2ad804e8c6716fc2c985fe8217013c085855b8c321ad431943df8ab617da1ecc3d90b060f7a31ec6b70c791f362cb832707bd0aee15d87cd009d187e356861e85230f34264428b8522162c1454347863a0d1a416c403080a0a3a415c5370ad520a616382f8904f13dc2aa856c904b154c292856a8eff164c22b83e70efe17e2411c3990769144e289835c8f93024c1e842c985960b2402a421989e61254168838b0f91082610c82088bfb0b6c16e80548bf717f42bf85fa904317543b0c57307691c961cc83d2887713ec2594437849a1f6c0b387250b221554279876086af10ec1ab8436903f16842ea481d892a125c2af481b838a04f240cc21d007206ca40bc4f709a510fe1cf843f079d20562d085ec8c031ad430080068cdf1acc3374813812a02fa30ac6b30c291a1e343835490230e1419d40ed84c609840fc80ec901f106c1db480d8ae60eda405c099012a1d423fcc3010ff1202604e824e8c37186c0274807890e1312402c5b30db1200e0c3825e9003057413982428fff13cc25a47fd88220ef23fdc3010fe91a0634083548ff3121c25447f7820e02f23fac4ad0fe715dc1dc47f186021dda3f7c30107791fb605682608fd70bfc1de47e98056030a3f3c17f04bd1f9618b84b88d071a54305c3550c161a0a3f1c16f055a09323f0c589061e0f941e347df805602fa3eec587092e1d3c2ec47db82e609323ecc28d0516170c07880d48faf1e642ed83730f351f5603e87d3880a03523e8c22f04851f3e02782bf0f9b187c35686668f97023435c44b7892a0c4c27a84b68f9315542c8873b09a217d422b832885a315542c8856d041a0b4422d85fc8f8f023436647c581f60baa3e1c2a705d1082e10580548f8316cc3c3420d843e083402a467d872201520f8c06b03e20152301c6030cfa0d523dfc48709551ef635b86048f770a3c20485fe8f7316842e947998bc2177429185330f311ede02d805905d91ed6282850b09511ece1cc83d0866f0ce402e83368f6315ec1dc47af890e131a3d6c5750bd91eae158824e87770e6c20b83ba8f530c9c1f047a7893212d23d2c67f06a91e8e2ca82608a1f143c14442d985ae0b6402a47a188ae164c2fc470d85621c323bfc58907b50b0e161877e8f3f110c2f6479d85aa09823cdc5b50f3316dc1ae4797859e0b4402a4795838a07520a6c14d03611e4e29d84b48f23053c121478f8a3210442ec478d82aa08440da478b8b2a0b74130478982ba090a3c3c5550bed19e635686788f0b05fc11b82628f07121c26f84ac8f030b342ca85f68eff0b1402a42658b0a0992076c0ed00a9082610480548efb052c121477b8462090a3bcc5350bb51dde1cc83b88eeb14c410a838f0add18ae35b862a8ee714ec2ed46478d6e191a3b8c38f06951dbe383811b0e45192631786ad0c911db613a82770db9190e35686428ed703d406a4769856217b23b3c04f06aa186c35b867e8ecb0e8c1ee40b381e201fc0594763887a17a23b0c49509a51d7e0b984c68ac7041c176456183fa158c2b0819d027e12d23aec09d01791d6e263857904a1188e33d8611809e18443114759826e06423abc21505f11d562988163096904d60ed81d7026a07323a9c10705d51d46003804f0c0a1adc30d4609800e181e30486068e9f10a43a6c43106b91d2e1cc87498bba10441db4747800e0d5430386b30d011d161cc83b68c1f001c308860e8e87169c14a85d28e83013c10186190d6a193239fc1db02aa058c281473d82aa090a39dc5bb0e7316f41ae473782e6131c39ac57904991cce1e8857b049d) (q (ReplayFast.packedGroup 6 0x225c37e4219800a139c27684dd04321c6444b871a8433230c00282190b4e139c27884ed09ba085417c829b092e1c4439484910d5a0e3c45b82d10ada10f415e872c892f058c3aa853103aa126424b81f50399124639488430a32159c2a085550bd61cb2202c29b0bf50866461821900090af62a085e8855b169c143c41b0ba9086627684f109ce08642d384dd0baa174c20d8417083e146414382bd055a222446c872c857b1d54159c4950da90ab626e87110e521ab41c785550ac90a1e38388970e11086614a87070e061c24298816311a5001600286c6837309ec1214005800a1ae20bdc0db01ca11b206cc2a101b20baa002c0050d9901261138404800b230c477800503720b842d3817b076e0ef41cd839d06d2222428288730d8a0a1c025804900ae009442c80bf0186018402f81a10432092c2f54287850e008444c8013017e067c04c88ca850f124415688df0c2200ac339830c82f700140dc85a70b9e106c20b841f0a9e222428285070a1208a4143804b00ae009405f80c300c2017c10c88cd02f50a1e17082b30042030c08786350c5623f40668221050d0ace15988cf0c3618ac41d4229845206de1ce857c82d307a40f0819c800b06e428e851b000a0edc1cd81b70d0205a42a78766800b06e428e851b0b4e105c4708681000a0af447e8609004a204a002c00502821fd43fd83b30c0510de0a3819e81b3036414141b98b4e174420d8417083e06e421b44a583c219fa21bc437094a012c02480250cda0d5430580bf01861894325863f0c5e017c45e81a3034206ec0a38001113203341dc87770af602941258288894b153c47e82210fc61d9a21bc8ad11c20af401286810186182402f8229073a12940d142bd91c2153c47e82ad0ecd0ace15688fc837323fc0dc804b0092015c01280bf0186018402f81a1043205ec11088930496025434d885d0bd505ee0d081a3117a0acc19e83b31132051c31d86410c0205ec114848d0af90ace159800111320ee43bb8577014a18a433c8643064205ec2a184c48567051c440863f077219c418642198342068c45e809305c20acc44c83b90eee0cf42bd88fd049605cc10c872d0e4e1dd438b4219857a10dc3ba82190e250af639187110e3a1e5c3bf42b3828e18ec32a860104520e7404a8073057a143a0dcc2e10566153c0dc86b311f90ab611082ad0d6d153e47e8511844202644604491844223da0dcc2e110f6184406187e90cf619cc3588021061a23f443f877702d612440dc83210992153c28848ff891212a41d9857d044223f643986c491f7085417e48f98aee1322463c601118d23de15786b6919f186c467860491df230c2d388ef11da1752479c5530b7617d20dbc025077a030c253805f034505a61db83bd11c215ec2bb839d094e18240b481b70261236628288d891df230c47788f30d9123d6340848b0c1123ce2e788db111a223c20f84170ece105c2e785a70a0e1424306861f0c5e20ec1dc857d044e08a430480cd0042226414282e5018523c620d86d0907715ec1ce883a91df230c2d385d311db0a5436448eb8836207a474c24b0341239e04c80bc91cb20342e848e383fe0aa417445cd8ae617341db48e18612050c3fa48df8c36013c3028653040a22f246ec2210fb5233615885ea912b194c10248898a3e1a9e1aa86a690bb1434315885c8cb7017c06142b391120acc44a865a85670acc43bc5450bd5196e43d861b0c1a1fa405e80c30cb6189c010887710fe0c3400288cc90ef122443b84aa91b7080408182ee91b30a8c2f5468381fe026406044218d0610823d1c2cd0f450386070828291af09a4116886491ab0e6c1db48ad891622b23f5c5190b9e1fac25c48d3892a13d425a48d18752163a3d4c5970f51233e11384910af923363bb80a4912f12543aa489584420ac4126816f0b5a17b444187ab012a225444b861a90e709a417e887305ed232e0ee88c98c32193410246b7849a1adc12748c78c76051a462c1030c19230e3cc86d68d2b126425c45b18042050c0d145af8ae616bc2d886950d0d22f60d18123034121de0a088bd10ed2306157824e917f16541168269059a097a45ec2290c1122ee17f84b8917314cc2f048b7871e11fa45ac52d0da522ce04982609163041c17748af85720adc30d48ad828212aa455c0e3017922a601288a78206030a211c695084522960ce800f0341228e0f085ea8827104c23648a1891e132244fc363113b0d841de466b800e1982287c50f0af9180e34386030c1e19ac11384050619226e1b483bc9133008400981a28d2b0edc1b383b88847182c34a84228d1f220c30c861f0d1e1a7422683990eee0edc1b38422912f18ac066489585621f6c42948938b5a0ac440485ed1123220c226488f81fa0a84175488d83fe0a7c174488b8d361132444c5ad10fa0ad405e48878402040c176488581fa039405e488387360fec1db488187320e743dec7bd01490ad62d680e5056921fe30c861b0cd618141ce83b707720d9c186487d81ba037c2f6487b8ab6043a43cc5ad088e0ad243bc141028618141ce84a58afa12941dc48758a82134a439c2cb04190ad615a85ec88770c4421d487185520aac306486f870e180c344486d8b5a0a8c3cf486b820e1b42434c5ad0f3d219e116824290cb058c12148638c1a19dc191486182e6138c24384c88ff7) (ReplayFast.packedGroup 6 0xd841da433f921605ec30d860d067e189c00080a289630c1c41181fb86d612c2099c4d709a204cc0fd429182e6139c3fc893b0e6a0a42076c2a702e61f6c3fc893b0e6e088c11280e50a8e028c312862901da181211ac05f04690d2618484ac867f215430243158afa179c263414d89ce0a9c0a6416582ca054c0054239854e0a8c375414d82e61f6c49d8737044a1eb42a3844701461894314863b01db187c10088a4814f0cfc195408b845a09c43c44085810a022a036c03b04e213fc0a6834b06920c540058239014e032403680ec930301640d0497f88160eba4bec31309f60d0a4bdc26d12f3020c0448791001508d6031846e826f08d409b497786fe11c2209c441082523ae22188ea92e71df434b49158bd6241c2a1885a91d723ac20d897283e707cc48a497585d20bac100855a92e72054171846c92e301640d14137826e259a4b7c6d512db0c7c365496b8afe17724b4c52d09f612d209bc267026e0a324b3c267051a07cc0c646978106022400542ad852a0ab21a9c6970d6210941a9854a92cb110c3a64963828218224b0c30307691e2e080846c8923248c33f85e881c3038424846b58d6a0cea055c0ab0f150f7e2dd83de8f27045c088805488bb16f422e85f482ff05643c9414d82fe05324afc505094916ce2d985f4802f061c00b823892bb0b5411a826692b710ac36b495987ce12024abc4f109da1c424aac38708d50c5e18b835c83170c9c2aa84f703151ffe2aa87fe8f3b08d43ce456589ee15924a9c5bf046a163a4a8c55900a9253e19583d6929b1de438a44d38aaa134a228c47107f6114228bc01b078d126e24d85c10a2d252e2dc85de9293065c060494788da0d8c23749458b72233629a85de828b16b44664007800e18fc0a24943863e0f3a4a0c01f0341122e24581308fdb166c3f646e38b72176a26dc6e309b524fe0848610927b106c1808820927705cc129415782ae00640ed493988361fba49bc3cb09911fee221879f0ff611b249ac26b0ca924ce112809504a124a61108928926309cc3be47e584a602e40d04149830205220a8c1510a7a1f92496c529125924be29f852b06b924b629e835c9257176c1bc85dc902300a440849298562093203cc09700f11fd620d88e489b30b1c26c464386121fd2262c64309890dbe2b6836f0acd249e19583e0924b106c1de49238bda07ac2f440bb820a02ea490c04f0d5d247e17e82f7043e1e5a48ec5870bf1246e29185da9233017406149178c3e18a405246ef8e5a0a9c37748cb8a3a10742eb48758b4223a43dc85d50a3a10543b34781805603020c5c59109aa13442c3849d0f0215740c5455b8ab6043240dc43d108d1fe63d687da829308ec24e8149103515460b388748a2f072429285510a2d03be2ca80ee872313dc1c840ef85ba03ba270c4e10ff1060e2ca81828fff164c465452f892a1ffa21dc52f0875212e27b884a869b0fc41a64915826e0632439c025004221ca489c1c905251a8630886a1089d24462c084b48c87110c22086428a4f149c2ed490f88221fba486c3010431242e1c2810908e124261c2846e8fcf23a440742db870a0cf211bc5a10bd106ce043808f0015060e0c182db04bd005e0d68017036506d60ab81b4816b08dc3f3407f80fe02d2483c2a90a8e17aa0afc15f036924163e886728efb08c43be4869856221a2481c5b904b9240620885dc91ff1a241c348fd810e002a47cc2cf11ef15642fb48f5915e186c3ebc4470bd900e601c81b481e314b43eb85db0b0e12e205ac0f10169099622a85bd0bf10976117828e83f3099412e41f583ea07e409e48d18b7a164c46848ef82a61dea449c22511260942474c5a30a36174a469c5790955209e24488f4872320bc413855506de0e44469455d8b22157246fc5530f0115762ae82cf0bed1f062c887c0912f13cc44b484b8aa2126c42548d9843609cc0d648d38b221cec3cb85f68cfb209c460867c919f03ec05e48cb88ae17d2460c5550b2217d407b85f680b3017402c846e916f23e41e748998ad617ec1c9845b00a91a6e34d844e8ea305bc0b587509127065405f4881820e21ee20d846c90e718ec30d485f8af60f4a42ec51b107705043a3483991d20302415c63b04a102ee01280ba902710542d285d4901f17542e9836b082a1a023fdc29b01f60bca201c20102120bba077c0eb01de100a3bac77509511fce15482ab0ecd1f8e1cb83b68eeb15c42e8440388060982393c5a90e4d1d361cc83ce8e530e8c1e347278b561d9a391c65705311c6e04983d88deb1bd435e408b8116002a38bc09d101215ec1e847138332030a384c31d07a91bf640285da8a671bf429185330856217c1ae47038bb617842db85b50e991bf62ed85e10b6a10aa37ac08d0de910ae21586fc896714b42ed87d70b0e12ca34fc093087a1a7a37ec43306b91ab608082ea8ce70a5436346718c0a19d4190421d847620e2105c21d041519560aa87d08c870c84311c6770d0105c626384c502e2188c190434d871e0d32320c5750bd5098e116826d04c508e611b82390015026e04d80970ea118ee11182250c0918d610b838d105518c60b981a08c0316842a7c2a70bd9143e22185e883f707ec0c5449789321d52248c28300e60b4614082830a1203343188686857b0e6440742198fe612a2002c00509ba13b427382190df6))) (q (ReplayFast.packedGroup 6 0x1ae40418243011213fa0bfc53b0fba05fa3b8c5350dc508e607e82388e07171c4a6879b086222e2096c5b90bb61774495812c8c3b14d4381412d8a5610a41ae412791b6238c30d861d024e04b40cf475581be156a39ec0fd11891c3e06d855a8d1b00ac0d0462f91c60bac06f89748c4f08bc43240398a02082c01c805486330e2c18c404b8096043230bc37f068916663e8808302c9158e28087708aa30e644a144c5882e17520adc6c302b6002a15ec599100508e6081861a83af24a42a885ea829b054c3d340a59292094a007c6d1014a003c31381d7020e05320ebc2bd001e158c313400f814a0af42f182e1018a0a8c0eb800f0d7a08e413584c50db5003e2f182bd014a075c15386170c5e1a342dc8107057a030c0078901020e00c2346c6f104d61ba2317c5e3057a029430b84c5820e0aac15482a310b2030c30d81990cae131230bc2e10c2d075e09f84af10ce08e2052c41b0b420af43138107014a075c2b1c1070ac6030a052c62f0c4e0a9c052868b8d8609ac362462f857a04fc31745638332158a317c41b120a207a313c2e10bc6185a257c13f0fa10af62f182e107620af220cc6730caa1b0a1fbc1630a621d542b481d5038620721b0c3ab015e0f6a15ec0c506c20af420c86b90dae106c475810708e224641fb441983261ae4083873d020e064c0a6c14d05d6106438785ed05da111c34584ae857b03141b0862f057a1ae21b2c02b09e2068a15ec6c30dae029620d85a1020e210c15e885508e20d9442c82a905560a9c43886110c4e1a340528781070d18be06283610d72041c31786e90e7b168420d81d68c5f1d4c2b181fd040207fc083870f0bd6150439e870f0bda111c30f865f029a0a6420c862e8e7b106c421851912ee15aa387c5a1029a106443b41d78f121fe209ac1d706f60db40fb81348dcf17b4211c5730b5216ac211880c86c30d8436846e184d622ca36fc1e10e811a2e02d80c2898b0a64177436186c20a8c2628411128a1b1a312c0750af9131630b83610b8e131226bc22d04d61cf2262c10708da110c238885505560a8c15384c500ba018c06082ef014a0a6432b8624898b041c236844307ef215415582a710e2189c1fb414d820e11c43c4874908260bac26b85eb029a1fa426244d78ae6135c43b43f7814a1fda1b0c61706c20fdc0c9810705da10444aa85ed0bd6111c0f087410f6e030a1fbc61707ee1d2408384710f12104c262c89f0d150fde30b810706c211c41c0890b0f12064c2e382eb095e0bb21b0c617020e171c062885305d60bb41fb86df06c2104420c8969087a111c22186e1113a1edc38780c10bba1b940498589098a1ea4373489d8b8e12be43b88a30e810d8636f82ed03fa104c3c484710e920dfc345836106ca0ed42b985770bd612bc2a086e50a5a13ec2b443f78c2e041c42982eb018a0cbc1fb889d082210644b4843d088e110c37082ed0b8e21dc2ee896b0bd616240f083db0e82024c3db80c0913b171c23883810f1205342f588778b5a16a42d5829910b7198c343468b870e1a2c344866d0c3216a443b48538c2e041c2e3875305da07fc100889d083225cc4c184470c3e197c4b082990c5f17ac08384470c3e18bc30686270886104c42d89150a1608a40668853044224fa387c5dd0b0e16242bf870f09f61d52387c3f70e1e225c4a749838b8e11bc1c3868b0d12195c30c8879053125ce3d2861692d317b44b0c41112ab167c2ee489d820e0bb410081ff0f1211c430c86890f4a22741c3493f814a02f230bc0c50d710cd6308885b0d1a25520f3c1e7098d00c61de84710186017444f8335070e00c430b868c916f0164060482d8042030a403c39b073a03323fec5dd12561ff23f1c58f08221f8a3fec82d08691fe60a685ea8f9b16ac22085ec83f70d9c0fd40c5818a1b623d7c0290ea11e5627587b48f17137c4034789888e1e2a0a6c2ed08e207840a6474982120bb40318470818b1bac062471b8106002a375c27712e51ad613b8788818b031436840ed854e139c14880ec8d3f13a418f88b68cd31a7c2f64521851a148414945e58a9619fc35883830c21031604680c48a4303cc06a44ff829e002a27ac17309ce132c3ad831d0e35136e0b987ae818b0314364433f82e624a20a6c0630e8104ce0a78794818b031405b8495054e1b0c36681330dae106c33488150d9e053421e86d508ce1b2c3f784fe82671b34361849502661b3c22184f48267031424a86c30d9a0a9c05b83c9029a1b5409986d309da136c21e844708ce1b2c180833f12521ff436344db8a9e167c2b98748826702dc24a86c30d9a0f240a686d5054e25ec09986cb09e2136c223833f12521b1c2dc877289eb0a9c2f687f90f5a17bc2b985a90b5609340b784f5076d131624384df08821e0c1808307098a17ac2a18520898b16a42f284c489b70a9c2f687ad0bde167c2b985a90b5609342ee81e9082211ac23683b506c21bac343434982860d22234c1a1114a00ba233c3270f9a024c26d433f82de05ac19f846908ce0bb410081970d690cfe485833f0c36093c31d857b12c11a9e07d820105d913d620c867e89b7165c129824f02ce15d43d685eb087a150426d449592f61b12099c3270b2e13d424a813312d114863df8783060e1a9c29047fd8b721ff42ee46eb820224fa27fc8970da50316062897889af) (q (ReplayFast.packedGroup 6 0x20f40b080cb0a3220cc20b85a1040e1b4c00784ed0032074c0e180550726005410c806f076603ec05e803f066e17aa01fc4ed11c216843d3800f08ca0aac18c80790c49006e292853706ba170c28c88330822081c369822f001e0ec405b825d05260a6c0e88815087a103c2c68583075a0ea412180910d9e006c00a87f10d960e3c01f86c30d1614041a38808807f168414d85eb0a820b8405b8193056a09ec36a8255102d00e636b83b1016e06e436181550422076c0ea81c3039200e401f8091019e034c02a804306b900fe01f804500aa03441ae40398d8608440aa81d50392070c0ed85a1040e1b4c00783b105c202dc14c809100720e2c021805500f6014414d85eb0a8201342b486cb09ba080a028c0d70d8608442d084190d160a9c2a785eb087a150407c856901f613e417680c30daa016c42f403982aa178c023835d00a2170c1d6825d05360b7c40a826b087a00e4207890f0d950a66361821102ad06e636b83b1016e06e414c807d01210a660dc82070da616843d3800f08ca058400c81d903b6072441e80d701a20d741c5801b06fa104442a85d10e8a0edc18c851b07360a62169c3bb104e12b442e84a8837302dc1d882070da606e4169809100e2003c1c584ed11c216843d383190bd60ad42a083030daa0c042b286ca863322a427688e1054e0aac15482e3017a0c6448b42d3801e0e2c2d087a708ca058402281db107a035c00d88a906fa10442e88745076e146c1cd87f305330ad424841b9845e0b4c10386d309da23842d087a7076202dc1ae85c304ba0a6c40a85eb087a06e40488071075a0c0c20784110ba2146c14c41b983260b8405b81b885a7170448941b9845e058400c81db03b220f40e4835d0b86097416981b88673016c3a040798af215dc2448487104e01e4248433785da0ad43894299894e05a414c42038602080c486431989da1d1404d85cf11590c0e1dd87b5104e1a044b184ac856b16842f58815120e150c14cc00f08ca22a4442861f0ff21a7420f87451121081e0ca8207021a003c2f183b10a62058c36184fd042212ec1fb8157071e0c62103c2990326003c2f182e1016e14c444b81630c4e09ec15a838f09f60fdc48884bb096a085c10382ff0b0e1ddc367880d116604da15ac195112e1b5427384a30dae1b2c2d0802b0fd2241c17182e7047217ac1b281a1117a18f4261814706060ce214cc195112e22a4363800f08ca0a8c2d682950bda1cbc44289070d1d065630e800e82ff03ec3f440ed81da043633986d681db08bc35a86c2818b043402580ed018a119429688e30dc61d52086c0ed0096031436184fd02fd03b635c804b021a065437488970e5e03b444586f0832b0a6448081948533043436141b191161b120cac5a1018a1194317410d8d72012c0c98195021a0ba4175805f03621bfc2d685eb10fa1b7a086c19503260314232810c836309dc313410d8b4204320cac2a70d721b1413884fe8097012c366404d871e14042b4404b8da6031430e89010fda012c35c80c50dae01342758298809b065423281b1009a0a6636586c30076140413b878c8363121c14c86c30d960fc4280803b0ac60d3418e82ff09921e0c0b3813f04ee06c214cc30109c2080e2e783bc832b1b5c23285a1102a17ac10182e880971ae4062846509da06542e386c50d82012c2f585ef0aea15c42d585ad049e09341a4816b0532039432e86590c12188404f844c8097031435c819508ca1b1407686c10b8e012c2ba85a90b5a09340b7854b0e461aa2025c5ed087a150406284650d72065436285c706c613b4360833701da0c0402587b505690cde0b786b303fe05a412688a505320504112866a856b152c35586a90d6219dc32b832505320cdc3d582b50c210d8e38183f1071e120407d82ed03fa19420cac6c508961b5a025c4ed060217ac3da85ed01da012c41184b106d60d8c254833d032a1cd2225c46509da03b402686cb07e2205421e86d508ce1b3c23284ed01da01343658815087a16842f587a70732112c025851b091215142e883490afa104431d88370d4e186a026c5a10bd61e9c40a83010f6a0eec2f5804d00971124225860b094a19fc31b804b05d91b0647182eb01b625d2026c491009a19fa328c5350ad5080e0f084e2821b17ac17482eb03c2017c43e82030ca20432062c5e305c2031400786c0911709b427f44918cda222c2484901854e1b143f6c97b0d7105de116826d0fd905d6126824f02ee05d440548ff883e2222475c4a702d11c5e2218716918b251c47f846e91670b4c41e48a38f72207c1b583fb12bd217e4838740871318643448388862f170c18b4809813a2022334c5ad0cd21eaa404c85f1011145e28b88fc8f5f008c3d7489f925e177a44ec36b05a1220e24c800a8eab14543aa48778a3a12a228ac2a30d8d04ee28a813b09411906320880890cf02044bf40db81b621f42ba824e8eab1b1c2d684e30bd9056e3be815a89c70bac174805f0ea9108e2d08422800b064c00244db89c6136a429c59512a5054624c815086c3166c1b0445d8b26117240ec59512b91e762ca879c87bf16441ef480d81620152401c63b049d1fe644288830ecd1fde0c9826b08311ea613b86548dcf1a3c37347138f4e174420b84a509121c4c255462f8c5e17b23d3c41f0a3a17423c4c22d12ce01fc12e44ff845a) (ReplayFast.packedGroup 6 0x1d2c36740b588ae20fc479874e815f22d436985d90fba1f8a03fc00f008e20142e386c5019a177436784290b26115c05a85b280cf13ac180890d0f1e0ef2029c38f08ae2562028c0390ae2121c24685d511fe174a026c2d504bd011e36b804d008e00cc175810301fa03ec17483c9045a165405b80cb032607fc02885bf05aa0a3c03f813705aa16fc2ca878680a300e41d880050822208c2ea85d706d2168c3b34047819e1b4401983b1016e1b3c22b82eb05d203ec07e810303fa135c36181ff00a21b4c298889702c6019c0ea81db003207cc02380690122014c4128009015e20740e640b1893222ea026c04d01621bc4066c09d00661ecc12982eb05d2077407e8103020e1a3a058c04d0066003c17582e9007203f408181070d8a02744248253089e0774351404d809a02c437882210066093c126851105d60ba404a81dd020608e4308862b0b5e0a0c066880707fe0eda068c1a904f502c602686c50442169c0198511049e0934141828105d200e42e9809503ba04ac2848648809b01342df86c6809b1b1c02686d70d8a146401982eb05d200e42eb85d301fa040c20f85750b4609340ee8766809b02c402640cf80661d4a058c2d700660b8405b82eb05d203ec0fe86cf10d6025e099859308ae17d411787ff0aa60644033835d11a21284313816304f6076c27e8157008e01940d74067871615bc23f848106f60f9c39f404d80661b3c17587a110d500ce007804d00661cc429a800f009a00cc37e8730809b019c02680970161032e26b86c2812f1654007880507320f2414d83b10bf217dc21e87c10ab21f24116826104ce09ac04b40b59256144c2ed40b1853602c405a85850d8a0a74007880507621ff436340b5801e201414d85f9087a212436240b18d8a04b414e86c6812f063400481390b1e101c1d740678d9e013414d80331186003c40283b10f42164c49584010869013601986d680830374455403f899a131c1998320806701e401980cf00660104122804d0df219cc01f404180ce0134065859f0df219cc1434033812e019c14d85bb0b7a0134363829f05420d743638295006601042cf8587076202dc1af838b0d86236c01c85d50ba61d9c208851911d21b4c058843b07ea11e2058c45b0be2034a020c58b0b7616f42cf83b105c202dc13581830baa174c2088519008202c41c5835c816317ec23f847901de047c0f883f50a021a92020c45b0be2082c44c40338b7616f422b85fb0ab21554068880d00ae0e4c019835d08ae17ec2aa80d1012615041e4859f06be1b0c36a84e70ba600e42ea87670822141c23f817101f61e02019c4570bf615642aa80d1101a02bc05885bb0b7a15fc13580b504160d741c984570bf61554068809300160104467803281a720f42b540d188ae15fc2c4877f124d019e0338079801e1b62033c04d0536025c03c829f0542019c067c5a7052a23c42ea40678b4e0a542ca822d076202dc06787a10bf217dc132843d0aaa154c2ea85d30822146403382ef01f6001436786c30dc21eca033c39300ae0ec406880670d9e1b541ae80510aa20df436983110d95034602b80050e8101f603e8880807f041c45881df007e039c43d403f8836003c15f803f0ccd033e2fc85f708b62542065c29d055a1bb204bc079053a1b1203cc6c7009b003c04b800f0db20a6c026807905c6033c36285950195033e03c841b08ca013417183b1016e033c2c985910d9e0fcc1968399013a208c17f83d3018211c44b7801f0c2d033e026807905360b8c065c87b00fb10f42fc4079801e025c00786d9045e0a6c146828f076202dc03c86c50da21e8403f88670f3a207413581f301a601f4068407985360134171875d001e01e2026c00f0db208bc14d800f009a025c146828f076202dc06780cb079201fc43386c50b2a1e7440e826b03e617dc069c4cf10a503462ca88470f761daa067c04d020e040c07e829b001e0a9401c80cb0d422122065c00f012e21ac3d086ce812f16fc36c40798db21b3c037c7a10da1013602681df05dd014601c88e90ece107c28e85d6809b22ac13e800f009a22a43e7804d032609f417080b7048a0bbc13d8201017a030c416804f0496091c0cc880b0c96189c36988e9037a122a026c2ef008b0ce4061403f807217542eb88210b460da430540398b4a131200ac6d90da21b543ff86ce801f00fc00a804505d603f4174805f0072065400784650dfe16b42f581e10dcd00fe00a803f008b145401cc1950dae005401c803f85d603f4174805f0b42207c3dc85eb082e107c0f085050ecd00e601c82a7126a1b1201cc00f032a09f401c86d7002a207c20f84170f72168401f82a9055611943b3861f009e23a428385050d3a17a444883990eee15f436182a90e7a19bc02287df017e0044186404585521cf433782ab054e02e404b8127045613c4001830c807f236c3614039832a1b5c00a881f083e1ee417780c300b60aa4155800f08ca108c3a08871105a1fa40cc81970cde13143b388e90a0e142443f830d0f6204c200ac00f002a1b1c14a861d0dad006e0be813c802b003c096800f076202dc36b85a10072149429b835d0036034c068809102c220f400a86c30032074c0e1805500ae0e4c01980fb007e20542f582ed110a1b7a01fc6c3054e1fdc36240158a4a14dc1ae801b01a202dc1d880d30122)))) (q (q (ReplayFast.packedGroup 6 0xe0421e8908825b09bc10d812d05e910162d0841b04221fea15ac60b0d39078e04e80990c1a202c33b82b4837b18ec401824d012a05ac302412f819a101428e83550d021d1c3258407025e05ac0de81e30499101e30488270282088c0b58130880b033445685d10ae212a41a483070e8d0a260a1885685030dcc29341378bf604dc2b0425f85860a32104c25f05120a02055c22d0155073e13982f505ee0824074828b039e1f42096c2c9023a04b21ebc2a10d590d1e19383d6843f085417c821f068d100614d87970fb60d340e6856a858b0a6c16282c30bd60d342a080d287ef045408e805487eb0a6c3a943f386720d2a1f8c34d07790d1e10a811500aa156414f832b068e20942b583d38a6e0d721c8c36b0a0a2222188c39106220d72154c40907a5037608e811501b904361d1820304720aa40f8810c87df0dcc3b943ed8cf21a7210fc11d043e0be2064c20701910f9610183a307c9071e0e3852b03a9037e40a82e905d60fec06f82010ecd0fae0fe883d05d20cb4202437382c60dca1f4c7e90d710dce3cd85870a7212e41b985e0849315e412484c88727102c206858e84cb13f424b410d86720c0c1c9823904ca04341a143e7869a1e5a1f2c23905510cde2c9832711e509861c8833704c2118a1f1c5b51235037602a820d045615b206dc0dd01b507be1f581ee825b09bc096430d861a1b321efc46508710e56232839487a7119423043c188ca117a1abc46506ad0ef624086d0875f11ec36843ad88fe1b421d5c47d0da10ea624186d082330464368411d823a1b42089c1130da1045608a86d08727114c368439188521b421c7c4270da1046e08d86d0871711d4368438187c61b421b4c3e90da10d8e1f886d0869b0e4c368434788ee1b4219cc38f0da10cde23986d086671164368432d88b61b42195c4550da10c9e22b86d086330e2c3684317885a1b42188c4310da10c3e1f786d0861b10bc368430387da1b4217ec4f100560cea0ebc2b103ad010602087d685cf0ba417581ff0e1d060610a8275022d052e0a5818103ee236203fc219030201fa171c2730ef5045e48f82f5022e1e5a140c20d0501005e0c3826f043620641648016859707ac2a642bf840e07342fb403f810e00fa130c0f705ed0446088820c83df08e405441cb8a5a0982064c1cd0be900de01b80c881d71a6409d885280d70bdc0f780eb00d6015200dc23b0396006a004c009057b071429042b586422282156c44710fa11b2154c3e507ad0a7e2ac82cf0bf504ee25e813a802f005c36a403f807e1b5203fc07f0da9075e0eb86d4814f12f4053429987be1b520c5c18b0da90a5624d86d48293052436a42898aba1b52143c3910da90a0e44b86d4850319f436a426590961b52130c52f0da9097e46086d484ab20bc36a4185830a1b520c0c1810da906260c486d484730c9c36a422b8aae1b5210cc49d0da9061e0c386d4840f164436a42038b2e1b520fbc4f90da907ce25e850283e313dc36a41dd897a1d620c7c4bd031d074e26a86d483a3134436a41cd8aaa1b520e4c4bd065906e625e855e835f12f419541a989e61b520cac4bd0b39064620b88d480b7067402d819e831b041445b41838f7e004c254417d85ee0bf410f82c282bf00d40af40ff81fe239a0bac5ad0ed105c62a586b10882111c2f2867f083a11c4082861082cb08bc26c4139813202f402080df0e6504de2c0891c825b0bf417b82cb041104ae0b4867e819f0e941e080ce80e7169c14a829d0442093c14180d90ba6175403983ff1139049e15882210b4224a40b582890bd614340dd86470d52152a062c3b1008f011c062411f870a11aa067c58d019d02be26f84870f7e12a400980af02e9018e082802508e2018c0d1403389e205cc18f869f006610fc26584450af2123c246873504a207ac04f811e810b09c42cd80ad0f0a021200bc4f9002e0af2054c3ab01520f7208fc8110ece186c1c0860500460cea051c251049a038c051410d861e0d7207ec2b10cd103e6274868c80cf0b6403385f901ea0a3a077c1731276136c12881eb10e5035e2e08316819b168c28d85d0816b0a8c14a80a58b4220542f588a305d1025e22183d4809b1654026407f89f21644269407d8b82148203cc3d1079e02844314053853a237201fc165096d00ce18f84e5099100c6490854c803f027436740118d021694407400f80f200440078015900a1de2008c6d7008e00442df86728023011c08686d70022165416a801500fa1b4200ac935016e0b5410e85950f4217dc2aa8788802300540c9801110d600c436840158d8a011c01982e1016e09ec3618627110e1b4c27688e1016a0894111801501fa0b9c3a887e4802b221c17681ff10160292008c0470d8a00fc07d8033001e0b840aa81930d8a084400a8253049e02fc0b3857b044a007c1db83b9035e173c00884dd09fa0334369401588ca1b1411780b7013a1b3c00a859308ae014c03f86cb012e139428c8531121a1b4a01fc03305da064c232800f018602f43db8099013a00543a081e103ba1cd4126803f0af619d41dc80110c75033e49684b8819b088c00388d2816b00cc44386b68063106c1de80c3002200c2057c225000d01fe16b828d03ee17fa023c04700f1019e02a82d911ed011e023803310d60baa023c07f008e08b42ca800f100a02bc03386cb016a) (q (ReplayFast.packedGroup 6 0x1b24117809d10021b0c05f80bd0272009408740a1813a13b445680a10286224c30440a1895607ec2bb84890c1611241e84097813a1eac36485a10d8e14641628215119e0be2042c0130d7202743d586c7000616e42ee84110e8a0c32009c0130dd61b0a009c0790d920a9c0098291016e022404680830016012c0a981ca80f309d44bc40138dae02dc00980790d920a9c339808104ee1b0c148808d0506012a040c0b7011a189c0254079800609d4030c11b11f5004e2d080b70006207c3dc836b00261b2413a811b00c20ac411087ab02ea112407040618d9205f436340138b420a9c05287c305d617ac2a380db00be156a001c44300c2004c3a680030dad018600986d70f8e1ae404e80970007110c11b8003030a168403082b1054e01e4011841d082a02041e5857d0276142c31183228103094426183230cea195c336850502bd01e62218185056e0ae443180a1097e130c04040618026000c1588061010a1b5c36380c100f21014366808702b61f42042c06104e601e606086c280c3000c15386c8805b033441980230a3a0cd2009c00305620a9c14d8123002600b403086db0dba1e643b6808312061f4c074817c80c3000c14d82a70562048c00986eb005b1afc35e81cf0d75008e0fc846c8027048c01685c700060adc15c82a70886004c2788023115e013c43180790cca1abc0c64023802613c401684430046143c2b985ab0b520f3c191867500c219b2011c44300b2021400984f109da13740018185005a15042f380f10336047c1cf8022823f0f3c2be83230252142c24986748047110c01180618706047c23540238886008c030846d023f10443cc40f182ce092c38481d280470e642218059010a13c427684dd005a171c00181950d2619dc19180970496066c09f85350da60acc25a40138046110c091802d0b8e000c15b813101e20164125816b0f660f441ea857307420e7c28781790cea1aa4191854b023e0b6c1a883530026183a0bcc0590cca181400982db064619dc355854b06a206540308178832b1094235413188860adc15c82a7115e1864326819502620f441e7824b040a06bc0d04131809e1abc33284430ae60e641cf8130832b0ae415b86190c9a184c1538863012e092c10284688047110c0018185024600b42e382b705720a9c0d488af009e1994357819504a2067c04f802310c601e40c6c74d087e15cc098c50f0a960d440c640238886013c35780230c0a091c1e785730aee143c098850d0a95091e22181af8662042c237419580060adc15c84430352013c3578123005a171c12587b307a20f542b983a1073e143c431854b06a206520d4c443010a25c20cac003056e0ae415384430f5e068c04288af0cca06360858179884a11b2091c02d00060adc15c8443013a0f540c688630fbe110c04e83d5063a000c0c2825102ce00b41e885730a1e15040e982b70572063402786af0c8a15dc0bc812309ba152c28284ab035207dc372402d8006110c016809d030a0f441ea82510ae6130c287402d8006110c016817309ce028404081858af6091c1e8408181020942050c4430aee04ec1e74081926e0c52016c0810732178c12283c9032a000c15882a70536110c3d98965048e092c09d831509ba137c01684b30df500b611780a1005a1ad440086be827715c4260850e8103000c15382b10bc609141e481950536061425186f5005b16e41178903051a04ec2c78081005a219a0c2c6f5030a1aec36e86e504ea16620c2c18504e61db435f41858fa21df40ae81b30e3102861f786e4805b0234047800b0d7e24c435d40038e2e110c399879f0bde1eb4050809f0ae616ac2d48541049a0f3c0b381e9063a130c0e985e509ba11ac0c28619009e01e439386130c8a0d9c19e87af005a000c0bc418588861e7c2d585ef0b521ccc05087ad049a07a42b983cf0986179423581670a820c740e984dd035e01640c241f980c211aa0d7c4430f3e17bc2b985a9079e0c8c33b86ab0a95030622184f1006603043cf87330bde1eb42d585a90142027c12681e90f5e17942358185867a0d9c33f40c187920cbc194803309e221a422182a705720adc06083d10f6615ec2b983a1073e0944287816702d61ebc2a081d3035e0e14042811f067a068c1b380130e8e182430785050cba06120d7c7af0c321d4432682050352068c0a186d281830a9c36482b7057200cc27888690886027412586b901e2042c30f804f0c2211b44a3865f0d5e1c9c28780c10a960e64282818586a6057e14b85d281831e7c15c829b0a1e110c491832f07920ca405b82e112860f3c1e8824b01821b0c27880f102161864237864d0662040e10281a081e3110c04289808183150413c821b03ee074c0c2879305e502b608d82fa810b110c11a40278d92021404686b9004e229a054c7910365021636486cd001e011c35c804b0506139404286c5054e1edc04586c301da0574078408b840218c2042c6c90d9a003c02584a30d72139404586cf0b36021405686c3005208040d0816704c5022e364800f0d720cbc4b687250126022c361802904020cec0d0806102ce0bb414d826d03f10216369832f035e166c06086b9015a021413886cd0f0a13f4081836907b202a4199800b0416057a081c6d31216104420d86d706e622d42ef40c1804e003c08186cd07460304049876507c2) (ReplayFast.packedGroup 6 0x2b63b8805a813b0714005406988220d644ad831708660de41bd85d5015209040da81db0d8e0854476405b8a6a176c29986cd010a16d42db86c903f60d72000c0690db2000402d8193042a00940e68207031a0b8404e87970bf610f436586c706ca144435982351191027602b86cb0d8e0d9428886b31191016e0c98215004a255c0e68207031a0274015805b015a1e5c02b86d302861b1c11086b6815b02740bf875680b7073414d85fb087a1a0c170805b046a077a04ec193042a0094365405b853620e407d8756804b081c0e681f1031608241b780ad0e71000610a82e100020274012805a813b15040b98193065e00ac07c81f30d060784464856d06de015c1ca40258066139c00082150db215040b982e1013a1f6c128829b01c607ac17c85fb057603ec21e8024813b05cc2bc84c901ce1a0c0d081e1047a2324190809d0175039e0b985790992088c2bd8933004206644638237013a0f4449d80e701dd016e273817302d2067c02d819d004208140f1882b0c9d01a61228193016e0a0c0b1800100661504034827b0fa21b1a034c1630a6208542b5856703b60dc403484fb0729018e20d84ed0262050403140e989da05e40b9828881731f9c4658138815b0d6c2dd80f681470e941df889e812f16240478009012d02862c483c70a2e0d742e2837506ee07140ec409f86ea0de41e3406b845a0b3445f806b0f4500be3ed893b012621441244011883603340e7893d0bae20842018039002221bc25383090cda18542388101005e07fc0d1408b89ce19b43a3864f02da131c02d819d02d2081203cc131060204a201fc49f0c5900ce02f8033030200fa02fc17312521b6435c84e702e6012c11087db055e0a6c12886b300a600a42a085fb087a017c08280b9009e22540d0405f82e60abc2378947004a013c30c86530d120e1c0158102804b009411a883880bb0e8c1c08593064e0f6a025c2210fb605cc12889290052012c14d86d90a8201662fd8327003f007c35c404b84421f6c14d80290a8200cc01f82750bf602b4196820c807f014c364403382e624a436c402980020054014832700be0da427a402980be000400a836900f200cc01f802909b60a9c383804b0e161684112404b8de625141408310807f00fc26d872c807f00cc380805f000200541b484f5066614c441e8058806701e4014829d0e190056000805f02e6139c1228015009600cc03c803f0052136c14d87110e0e0d8c19c80730dde1bec11785bf04ba0a340e180a1035e0ea419687d4807f012c000805f00ba0d8c01f405d89ce05cc01986ca807f012c0e48001067213ec01f834305fe1ddc366404b802a012c26d871c8097139c0b9805f00021cdc14d80790e0a01cc15386f70e42012c298805982661a5a025c4e7026e0cb441e4015802a1c7c0e4800100be05cc273803302461c54243836306721cac27d81cb12820d2a00ac01509b6000402f817309ce0fbc2f180b70e3a00cc388836306720234025876f0e0e0ea41de827504c100ce18f84ca8053139c39b400182e6139c3ad812309961cdc071848f01d20a940008033013e0f34014820105ca18644624029914a068430480590c190006273873701d2048c247857902e61d6c07184cb09b6017c05b82a5054e05cc00082e502020674452863d028d00060b980290c3e013c308869d0c5218fc33d824701460c840008331086d00a6045805d0052091c1f68320848f114423741df83be2322074c6c900f301e402f40998ba6204c2ea840306d61d9a02fc6b900be05cc273809d0eb5017e35c817309ce24cc3ad812309961cdc24784e702e608dc0ef809900be0c8433a867b0c0a1844010865a80bf077c04c805f01d2232202fc05f0fd108f633d88590c21035634880d4846f03e44528670844b1d8c27a41fb8a7e085409a879883f31e6c2ed40dd867207c406e41e784d203820e9c3270bf5073e18387610f4d072e0fe85310add06f60e2821d108209640d3827a835f0ce40d741b78432002a0dac08f010e002c0e2823d07be0de41bd81d8835f02841de41a983220ad4448419b8b7e0b642ff402d8836054c2208923005904c6277830111c204c41da418d8b7e0b1c2fb406380c621ba01ec341007904261d1818c82030404084861a832b07ac0f340f78aa603dc479418d870203f20c2c43d075905f62d681d682f313b40b984db10c224cc1908675037a181431d81eb0282094402d81e282bf003c025415b81ea0aa20a9c0cd0ba21474343413b893208ec2c740f78bee03dc1e041398b46169434041318aee0e7443b82d28253107c24384a90692172408f82d28247139c3af411f844a06da08cc41f1135045617b811505e901ae03582f4822b04541064113853e0fdc1d6410f8be20cb4106856a821716ec46f40f187021ca2074c2e50fd100fe19c8303007e07244be4023888216ac209892300460ab408540e187ee0bea01dc5010075036e336869a807700ec1b183f2806b00d40da40c18ae2131a052c3810746164c1a340a18232044c02a4097874e002a042c00f076220141b9804a8007004c35c809d0f561b1c122800305c20a9c00788090c82094c36684c30152023c043827b0292002a001c0130d7202743d586c9010a1b5c2d086c70006025c2e98833052e197432f86610c72029436980a1017f1b0c1398654814b))) (q (q (ReplayFast.packedGroup 6 0x9bc36581ad025a002c36b841b0fde004a002c00500521b4a008c2bf05321ce2002c011000e007400c84110046001407d811b01ba213c35c400580161b5c10a829b076223ec13a800510520b0c36c834d030a2052011c215000e008c36580dd05f1008e08a82f904ea03ec1f440198022007400586d7000e085401182f901ba0062011c0070022007400586d709da08540118519005a1b64012851d019a0a6c2f585410ace15ac0f8834d0d960b2416183010d8a1b1c1dd86b30cfd00b610a81cd00720f9c2b5402580161b5c00385a10b4e1b6436382c70071008e00586d7000e17443ba85a106021b6414386ca803b004401286cb00161b5c20d80cd039e13b41708007003a1b642d0881f10660ab40168663052e09f401d80b7005e008c492829b094e04ac2f5403b80161b5c20d80cd039e0ec41ab84ed0d720014470885501f6183c238841300c500be00586d70b42085400381f1083609d404487fb05e61b3c3c98203047207bc11581b703a1009600589390dad007610a800b0dae106c0c98007004a006609886ca8023002c36b800707621b24014815f0db2081c0e680110ce60a542df822f005e0d5c00c835d003a0b640cd828f051a03d40e18054803b14dc10b838d008615a41be81db03e2007418d40198d9200a4369800b0dae001c1d8815f0db213b40088673045e00bc20d80cd039e003c35c80190d8a23b40e6820707f21eec34083550cda0a6c33b864b0d5e1d242a48745064a00ec080876705da11c40bd886f04a6065c422403b83fe05bc0f6819d024a06fa017c5bf052a073410380c900ce0cac31a835c8023002c36b80290da6001c1d8815f0db2073400786b900220fac01c829b05d207fc10084e305ce1ecc367845d066e00bc1b6835c8073073415f82990bf616f41ae832d0a6e0c64069402f83a60da4193829b0f8a0eaa008c4ed001e0042014c0070505002e3b8800a801b081c10186d900061b3a005c00b0d921e641f182150a6a04d40fc400b810a1de2003c0070d92003c35c86eb000e1b2400786b9092a001c36486c300a61b1c00587710dad002e00687f500150066136804680270574369400b801a001c364800f0d72006436781c9007a1b14009800b005e175c2e98039083e15d42d1866d005200ec36140298d5200a416587da8017001c364800f0d720064367803d0d8a004c36c800d0e861b1c2df822f0392014413b86c300be1b4c0b180890106002c24c81c5009a087202fc4e7001a121c27084a90d960bfc2e680070d92003c35c8363001a174420883390752031c1a24051800e1b2400687430d8e189c36984af0f7d013609e82d7031d00f600c81c90d9e001c364800f0d7208b4136803d0ce6011e040805f0db100f600386c9001e1ae41d880470db216540178363007a137c27386d300da1b0a01ec0070d920ec402386d9001a1d0c2e986c7009a1e740b3809301821ecc2a0881a805f001c36483b1008e0034365896d0aa21c942eb85d30072039420f85a301b5006600386c9001e1ae40d880070d9200343a186c7001e1ae41b4802f003200f2017c43d064e180436c401980521504273802f05360a9c31986d8801b001c364800f0d72003433987a90d8623b41d880510da6057c00c80610db101460b180890106220c3f5401989ce173c2e584870692047c0c8812e801b213402880070d92172400c86c7082e107c28c800f0d7208a4032857b044e01ac1dc800d05fe0c24369816301061a54005406b8d72105c20f85190e8e146c369816301120ee404180b10015019600386c9001e1ae406c857d05a20e6414d829d0d9e05dc3624019800e1b241d880470db2003c35c801900c31b1402fc2d50b7e09b412e8083043a022405580d48033001c364800f0d72006401ec7a90d85006620b83b1008e139c0148391083e105c282866d0d5204a4475854c800f0b8405686d7007a1684003827304d209d436186c50d72139c0148003067e150c00c805f0baa00e41c8807901d1017e17080ad0dae00f400382690d8a09d435c82730d860cfc01485430032000c14b865f0d0a017c1a783bb0a3e0c04074405f8232182a00cc5a11066174c20f841710b60a5a003c007003202b436b803d0b42210c0304007803202b436b803d0b421ae402f86c50006210c419841f000e1b4c31386c70a2205140ba85430351001e26f84870f7e1384254811f030603a41d98007044615f202fc05f0d8e0b0400c80ad0dae00f42d088430229017e00c80ad0dae00f42d088d70da6137c243822909c212a42e985d10f4e0c241d984170afa180c13f85430bd5006628c805f0da623bc10a886502c608cc0ed80190015017e02f8519015a1b5c28d851d015a1b5c26f848705c20ec40c88065027e05540b086430d860244038808a80cb08541d881db00320244119824280bf146404482150106002c0a781d503821e4c47d403d807a1ae407786d9123e044408b403d8db200f4077806b0d8900f607b86c3015a1b5c36c805f048a02dc077841b041e05541718745076e239436783970a32164c0ea81db02ae077400581ab035a01ec0538065007a0f7207bc6d90002017a077c6d900be09cc13482750d861b1400086b880bf017c0778797023a23ea077c11500bf09cc13482750d861b1402f86c7042a039e0b2882903860fda05dc32b06b9) (ReplayFast.packedGroup 6 0x5436380070b1216f42dd835d06320c5c089810f0be6027c1c582f8802b039c004400780321b140028221000e01bc15f801502e615043e3805904a1001e00c86c500120a6c20087db0a6e149400340198012042c00d832b06ba0c642ca801911f214dc08740198012006416681e68037006400482cd053e079a00cc2150011005e004829b058e205436c400d802e058c00286cd001214c40068012802f1b1c004801111ae1b1401982828023002400286cd0d8609cc054400d8d2a071411d80d704be084c0ea400b843a004a004c6c900321b5c00b80050d9a0034369800b0036147400886b9003a008436285e30b4208b426b89070d86009401186c700520a6c155883500120e0418186cf0d9625b417e80270711002600286cd0012170c1c7821d0a2d002600286cd01520d740348517048202840044029800a1b3401186c7011e0094008801d0d8a135c36186c900321b5c35c802100161684483822d001a1b4c00d851d0a3602a400b88870bda10f441886cf0b360e041ed836104ae02743ec40238022007436284d70d861b2400c86d70d72008400585a1120e0034369801b0a3a146c4768022804b00143668011003a1b1426b86c30d92006436b86b90042002c2d08907045a0034369801b0a3a146c1d280970d8e19cc011c2a301be207a010c6d900321b5c00686d30036147428d86c9002e0014366800b090e137c05b801d0d8a08b426b85950d86008436386730b4e236c2ea888f111a1084027803107f60ff41ff864b0f16131c02481bb063a059c14280a505361b3c3e48266804308b407583a5012d007600c86d70036146400286cd01521b24122807304f61b1c10881330365006e00286cd01521b2400c86d7001a1b4c00587430d8e004435c81b30242071400d86d90b7e1a6410e86c504f60a6c16c819300ae02ba00dc0050d9a1b2400c86d7001a1b4c00581b30242004435c848709be12a417f8183002e168448385d108220d9c07886cf00061b1426b86c31152026c3ef80bd061619bc39e40198a6a005c002830d0bc1005e36480050d9a002c00b86d7015202340d98241047e1ae408380c300321b1413d80ff003610ac00e894b0bbe1b1c2cf879b100a0a74483835f028a1f342a187b70ecd007600b85350dad006e0e381a5007d006600286cd002e1b5c0d98019015208fc12080cb0036256c2da803f093e096c2c7401b8d920014366808d0d721e9436580170dae006c2dc879b100a1b1c3f0886d0d9d006e00b88cd0dad00662c480a2802f001436687cb0d92041c00b8673000a1b3400686d30016121c0d980bd018604840e28019048a135c36188a90042006c34c86d880371684020890701361ef403a80770af9006636480170ce6001436681b3038a048408380c30152090405b822f001a1b4c00586c504f6064c00c85c3043a0a4c14d80f30f6e082c057851903a9006636480170ce6001436681b3038a02a41208087045e002c15e807d0b0e16fc1ae801b027a06e40d381a506dd005e00286cd0f96005c00686d30d9223a400c85c90016121c26f81070ea622c405e819501c6026402240198d92001436685d30b3e169c363808d036608741fa86b8802f175c36480050d9a146404681b30d72041c2ea82ef0b4e07f409986c6801b003429d86d7000a1b3429e852906ba0e9428c86c902c606cc11884990e861b1c2e18627038a04ec10e8293027a0a6c12c81f501e6059c36282df0032094a006c0050d9a003400b86c7011a06cc313813301a2053200bc0170d920034362800b0066088414e86c3049e056400cc0050d9a02340d9801f019e08c424c81510e76164c2c74017801a1b1400286cd0db2005c00186cf02c602340d983a3097212d4118801906260f0c07e86c6801b1b2400286cd001a1b6400b8163011a06cc11684b9096a033c35c82ff06260f141e184dd0d96006436382a304ca16b42f6843d0d8600ac3d287e9067a03ec1bf83ae8033058c31380d7037a163a00bc005002e1b32006c0050d9a003400bc4990365003600286cd0b2a058c0d9822d019e054439d858e8017004c1188219001e1b240a7800d0d86004413d8189027a0714005805b0dad004600287c6801b086400286cd04d600440fb807f0d8a1b1c36c800d02f9002e36386730015004e00281b30d9900460a481b2801f001405486cc801702d436c80730d8a1d0c28c888d0506073436988e900160ba4100800f00720b742fe834d01a5003e2d385d50e860dac1eb88130ecd002e05a86d90b4e17543a1836b111a0a6c15080391026100c3b3400781760322002c0110d92003c35c80050016004c00386d880270ec40af80ed0189001e00286c300221b2400786b904ee001c0fb807f042200d438d4011800e001436181f700161b5c10d80130db2081c0e68255031a0dbc2b685190d8e00442d3879710860d32009c007000a1b0c0a580130d2e1ae2009c0130d8a002c36b85a1000e005c42180190d8e24a40a2817503d214140b84019800a02fa00bc0050d8609cc00986c500161b5c00286c30436001c0fb801d0ada006419c86c7002e1b2a00ec5a10a8208ac2f5829b01c100662b6834d0586045200bc00b0dae000c003800d0b42001436181f703ae08840a28511090a0acc2be86d307360c043d387950921004e00286c30436001c0fb8187002e)) (q (ReplayFast.packedGroup 4 0x1b3400386c500061b3c007800b05360b0c178801700ae10f400d844704ea000436c80190f9a16842f586c5001a1b4c276801500120b8435c8013052e02e4465887503c207a40f285b11266101a00dc38107e1004e33186570b421f3447a815303c207a40b48545083a16c4499883a8017001436680150d8e001c047800b0036007400286cd002a1b1c047822f052a002410a8087002606dc099839307a5006e00286cd00021b6436280030d9e0e8c00686d310c20c7400d801f01660f843b2815b0701007e00286cd002a1b1c047801d8516071447e401b84ea0022005c0150d8e15fc00540078012001400386cc802b005400cc6d7000a1b3400c85db0bba148c4ad40198dae001436685b50f36256c45c401580021b6400480050d9a0054054826904e61b14361800300961b3c0868108802b000436c8879001a1b4c00480050d9a02a4134827304ea1b1436186b9000605d40a287ab12520cfc27686b302d6049c04a86cf087a11041f281710c0e1b2c18287b4800f09a40544001801200143668001015209a43624001800e178c00480050d9a060405486b904e6000436140078012001436680190d8a001c361801505360b1c16787970d8e0fdc110824f0126006c02e801e80370c3c13c8036802b087c00440078012085400480050d9a) (ReplayFast.packedGroup 0 0x4400086d9003200543638009000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1780375 : (runProg 6 (evenMask 217) (s1780375,get4 s1780375 0) p1780375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h28 h44 h56 h58 h59 h60 h64 h74 h78 h90 h94 h120 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u3 := (R (R Z3897 u14 14) u78 78)
  have u67 := (R (R Z3898 u14 14) u78 78)
  have u86 := (R (R (R Z3961 u14 14) u22 22) u78 78)
  have u33 := (R (R Z3966 u14 14) u78 78)
  have u97 := (R (R Z3967 u14 14) u78 78)
  have u39 := (R (R Z3969 u14 14) u78 78)
  have u103 := (R (R Z3970 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1780375 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1199,(R u101 Z2304 101),Z3317⟩,⟨(R u65 Z431 65),(R Z1469 u157 157),(R Z2486 u128 128),Z3665⟩,⟨Z768,Z1726,(R u120 Z2692 120),Z4064⟩,⟨Z947,Z2022,(R u121 Z2936 121),Z947⟩⟩,⟨⟨Z155,(R u57 Z1248 57),(R Z2351 u14 14),Z3388⟩,⟨Z512,Z1556,(R Z2537 u97 97),Z3757⟩,⟨Z811,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2777 u22 22) u56 56),Z4146⟩,⟨(R (R Z995 u28 28) u148 148),(R u57 Z2080 57),(R u57 Z3106 57),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z286,(R u90 (R u74 Z1328 74) 90),Z2385,Z3498⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1580,Z2606,Z3951⟩,⟨Z868,Z1864,Z2806,Z868⟩,⟨(R u86 Z1050 86),(R u74 Z2152 74),(R u121 Z3149 121),(R u86 Z1050 86)⟩⟩,⟨⟨(R u7 Z343 7),Z1390,(R Z2432 u103 103),Z3603⟩,⟨(R u7 Z716 7),Z1606,Z2650,Z3991⟩,⟨(R u90 (R u86 Z907 86) 90),(R u37 Z1906 37),(R u120 Z2889 120),(R u90 (R u86 Z907 86) 90)⟩,⟨(R u7 Z1139 7),Z2222,(R (R (R Z3210 u94 94) u122 122) u128 128),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,(R u101 Z2317 101),Z3322⟩,⟨(R u90 (R u74 Z480 74) 90),(R Z1473 u157 157),(R u57 Z2493 57),Z3689⟩,⟨Z778,Z1732,(R u37 Z2710 37),Z4074⟩,⟨Z958,(R (R Z2035 u39 39) u56 56),(R u121 Z2940 121),Z958⟩⟩,⟨⟨Z160,(R u57 Z1254 57),Z2358,Z3427⟩,⟨Z523,Z1562,(R (R Z2562 u58 58) u178 178),Z3820⟩,⟨(R u1 Z821 1),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u86 Z2786 86),Z4153⟩,⟨Z1014,(R u121 Z2102 121),(R u57 Z3116 57),Z1014⟩⟩,⟨⟨(R u7 Z304 7),Z1355,Z2394,Z3522⟩,⟨Z597,Z1584,(R (R Z2618 u59 59) u179 179),(R (R Z3965 u14 14) u78 78)⟩,⟨(R u86 Z891 86),Z1868,(R (R Z2827 u39 39) u56 56),(R u86 Z891 86)⟩,⟨(R u86 Z1058 86),Z2170,Z3166,(R u86 Z1058 86)⟩⟩,⟨⟨(R u71 Z364 71),(R u90 Z1421 90),Z2439,Z3613⟩,⟨(R u71 Z733 71),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2657,Z3997⟩,⟨Z918,(R u37 Z1911 37),(R u120 Z2908 120),Z918⟩,⟨(R u7 Z1148 7),Z2256,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 (R u86 Z1221 86) 120),Z2329,Z3328⟩,⟨(R (R u74 Z488 74) u78 78),(R Z1497 u94 94),(R u57 Z2506 57),Z3743⟩,⟨Z790,Z1750,(R Z2722 u181 181),Z4108⟩,⟨(R Z969 u67 67),(R u120 Z2056 120),(R u121 Z3036 121),(R Z969 u67 67)⟩⟩,⟨⟨(R Z164 u3 3),(R u121 (R u90 Z1270 90) 121),Z2369,Z3449⟩,⟨Z538,Z1566,(R (R Z2567 u58 58) u178 178),Z3825⟩,⟨(R Z833 u145 145),Z1825,(R u120 (R u86 Z2792 86) 120),Z4167⟩,⟨Z1020,Z2117,(R u57 Z3124 57),Z1020⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2408 u39 39),Z3548⟩,⟨Z641,Z1589,Z2641,(R (R Z3973 u14 14) u78 78)⟩,⟨(R u86 Z897 86),(R u37 Z1876 37),(R u120 Z2833 120),(R u86 Z897 86)⟩,⟨(R u86 Z1109 86),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u86 Z1109 86)⟩⟩,⟨⟨Z387,Z1428,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u71 Z742 71),Z1638,(R u60 Z2667 60),Z4048⟩,⟨Z924,(R u101 Z1935 101),(R u57 Z2923 57),Z924⟩,⟨(R u71 Z1165 71),Z2267,Z3251,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z1225,Z2340,Z3382⟩,⟨Z499,(R (R (R Z1525 u14 14) u22 22) u26 26),(R u121 Z2523 121),Z3750⟩,⟨Z802,(R Z1760 u97 97),Z2753,Z4134⟩,⟨Z982,(R u57 Z2067 57),(R u121 Z3040 121),Z982⟩⟩,⟨⟨Z186,(R u121 Z1277 121),(R Z2379 u78 78),Z3473⟩,⟨Z551,Z1572,(R Z2592 u122 122),(R (R Z3939 u14 14) u78 78)⟩,⟨(R u65 Z853 65),(R (R Z1842 u44 44) u164 164),Z2796,(R u65 Z853 65)⟩,⟨Z1041,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3138 121),Z1041⟩⟩,⟨⟨(R u7 Z339 7),Z1374,Z2415,Z3598⟩,⟨(R u7 Z707 7),Z1595,Z2645,(R (R Z3979 u14 14) u78 78)⟩,⟨(R u86 Z903 86),(R u101 Z1892 101),(R u120 Z2841 120),(R u86 Z903 86)⟩,⟨(R (R u86 Z1127 86) u94 94),Z2218,(R (R Z3205 u122 122) u128 128),(R (R u86 Z1127 86) u94 94)⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z1437,(R Z2482 u128 128),Z3647⟩,⟨Z754,(R (R Z1656 u94 94) u128 128),(R u120 Z2680 120),Z4058⟩,⟨(R Z940 u3 3),(R u101 Z1939 101),(R u57 Z2927 57),(R Z940 u3 3)⟩,⟨(R u71 Z1172 71),Z2276,(R Z3260 u128 128),(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1205 u22 22) u56 56),(R u101 Z2310 101),Z3318⟩,⟨(R u90 (R u74 Z469 74) 90),(R Z1470 u157 157),(R Z2487 u128 128),Z3666⟩,⟨Z775,Z1727,(R Z2697 u124 124),Z4067⟩,⟨Z948,Z2026,(R u121 Z2937 121),Z948⟩⟩,⟨⟨Z157,(R u57 Z1250 57),(R Z2353 u14 14),Z3390⟩,⟨(R Z515 u3 3),Z1557,Z2541,Z3767⟩,⟨(R u1 Z814 1),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2781 120),Z4147⟩,⟨(R (R Z996 u28 28) u148 148),(R u121 Z2093 121),(R u57 Z3110 57),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u86 Z289 86),(R (R (R u90 Z1336 90) u94 94) u122 122),Z2388,Z3503⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1581,Z2613,(R (R Z3960 u14 14) u78 78)⟩,⟨Z880,Z1865,Z2817,Z880⟩,⟨(R u86 Z1051 86),(R u74 Z2158 74),(R u121 Z3150 121),(R u86 Z1051 86)⟩⟩,⟨⟨(R u7 Z344 7),Z1391,(R Z2434 u103 103),Z3604⟩,⟨(R u7 Z722 7),Z1609,Z2651,Z3992⟩,⟨(R u90 (R u86 Z908 86) 90),(R u37 Z1907 37),(R u120 Z2892 120),(R u90 (R u86 Z908 86) 90)⟩,⟨(R u7 Z1143 7),Z2250,Z3211,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u120 Z1215 120),(R u101 Z2320 101),Z3324⟩,⟨(R u74 Z481 74),(R Z1494 u94 94),(R u57 Z2497 57),Z3690⟩,⟨(R Z779 u14 14),(R Z1734 u33 33),(R u37 Z2712 37),Z4077⟩,⟨(R Z964 u67 67),(R u120 Z2051 120),(R u121 Z2941 121),(R Z964 u67 67)⟩⟩,⟨⟨Z161,(R Z1256 u26 26),Z2361,Z3443⟩,⟨Z525,Z1563,(R (R Z2563 u58 58) u178 178),Z3821⟩,⟨(R u1 Z823 1),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u86 Z2788 86),Z4156⟩,⟨Z1017,(R u121 Z2106 121),(R u57 Z3117 57),Z1017⟩⟩,⟨⟨(R u7 Z305 7),Z1358,Z2401,Z3524⟩,⟨Z599,Z1585,(R (R Z2619 u59 59) u179 179),(R (R Z3968 u14 14) u78 78)⟩,⟨(R u90 Z892 90),Z1869,(R (R Z2829 u39 39) u56 56),(R u90 Z892 90)⟩,⟨Z1060,Z2185,Z3167,Z1060⟩⟩,⟨⟨(R u71 Z368 71),(R u90 Z1422 90),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u71 Z736 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2661 60),Z4034⟩,⟨Z919,(R u37 Z1913 37),(R (R u120 Z2909 120) u128 128),Z919⟩,⟨(R u7 Z1149 7),Z2258,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u86 Z1222 86),Z2330,Z3351⟩,⟨Z493,(R Z1498 u94 94),(R Z2511 u33 33),Z3745⟩,⟨Z791,Z1752,(R u101 Z2729 101),Z4109⟩,⟨Z970,(R u120 Z2057 120),(R u121 Z3037 121),Z970⟩⟩,⟨⟨Z179,(R u121 (R u90 Z1271 90) 121),Z2372,Z3469⟩,⟨(R Z540 u67 67),Z1568,(R Z2588 u122 122),Z3854⟩,⟨(R u65 Z840 65),Z1828,(R u120 Z2793 120),(R u65 Z840 65)⟩,⟨Z1021,Z2122,(R u121 Z3132 121),Z1021⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2409,Z3550⟩,⟨Z644,Z1591,Z2642,(R (R Z3974 u14 14) u78 78)⟩,⟨(R u90 Z899 90),(R u37 Z1885 37),(R u120 Z2834 120),(R u90 Z899 90)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R u86 Z1123 86) u94 94)⟩⟩,⟨⟨(R u1 Z398 1),(R u90 Z1431 90),Z2465,Z3641⟩,⟨(R u71 Z745 71),(R Z1653 u94 94),(R u120 Z2674 120),Z4050⟩,⟨Z926,(R u101 Z1936 101),(R u57 Z2924 57),Z926⟩,⟨(R u71 Z1167 71),(R Z2272 u124 124),Z3253,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u120 Z1226 120),Z2341,Z3384⟩,⟨Z500,Z1553,(R u121 Z2525 121),Z3752⟩,⟨Z803,(R Z1762 u97 97),Z2758,Z4135⟩,⟨(R (R Z991 u28 28) u148 148),(R u57 Z2070 57),(R u121 Z3041 121),(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨Z187,(R u121 Z1279 121),(R Z2381 u78 78),Z3488⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1577,(R Z2593 u122 122),Z3940⟩,⟨(R u65 Z856 65),(R (R Z1843 u44 44) u164 164),(R u86 Z2797 86),(R u65 Z856 65)⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z3142 121),(R (R Z1046 u5 5) u22 22)⟩⟩,⟨⟨(R u7 Z340 7),Z1376,Z2418,Z3599⟩,⟨(R u7 Z710 7),Z1597,Z2646,Z3983⟩,⟨(R u90 Z904 90),(R u101 Z1901 101),Z2843,(R u90 Z904 90)⟩,⟨(R (R u86 Z1128 86) u94 94),Z2219,(R (R (R Z3206 u94 94) u122 122) u128 128),(R (R u86 Z1128 86) u94 94)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z1445 u124 124),Z2483,Z3651⟩,⟨Z758,(R Z1657 u128 128),(R u120 Z2685 120),Z4059⟩,⟨(R Z943 u3 3),(R u101 Z1940 101),(R u57 Z2928 57),(R Z943 u3 3)⟩,⟨(R u71 Z1174 71),(R u37 Z2278 37),(R Z3261 u128 128),(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1206 u22 22) u56 56),(R u101 Z2311 101),Z3319⟩,⟨(R u74 Z470 74),(R Z1471 u157 157),Z2488,Z3668⟩,⟨Z776,Z1728,(R u37 Z2703 37),Z4071⟩,⟨Z950,Z2029,(R u121 Z2938 121),Z950⟩⟩,⟨⟨Z158,(R u57 Z1251 57),(R Z2354 u14 14),Z3424⟩,⟨(R Z519 u3 3),Z1558,Z2551,Z3814⟩,⟨(R u1 Z817 1),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 (R u86 Z2783 86) 120),Z4148⟩,⟨Z1001,(R u121 Z2096 121),(R u57 Z3111 57),Z1001⟩⟩,⟨⟨(R u86 Z292 86),Z1341,Z2389,Z3505⟩,⟨(R u74 Z588 74),Z1582,(R (R Z2615 u59 59) u179 179),(R (R Z3963 u14 14) u78 78)⟩,⟨(R (R Z885 u22 22) u26 26),Z1866,Z2821,(R (R Z885 u22 22) u26 26)⟩,⟨(R u86 Z1054 86),(R u74 Z2161 74),Z3155,(R u86 Z1054 86)⟩⟩,⟨⟨(R u71 Z361 71),Z1392,Z2435,Z3606⟩,⟨(R u7 Z723 7),Z1614,(R u60 Z2655 60),Z3993⟩,⟨(R u90 Z910 90),(R u37 Z1908 37),(R (R u120 Z2906 120) u128 128),(R u90 Z910 90)⟩,⟨(R u7 Z1145 7),Z2251,Z3225,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1217 120),(R u101 Z2322 101),Z3325⟩,⟨(R u90 (R u74 Z482 74) 90),(R Z1495 u94 94),(R u57 Z2499 57),Z3696⟩,⟨(R Z780 u14 14),(R Z1735 u33 33),(R u37 Z2716 37),Z4078⟩,⟨(R Z966 u67 67),(R u120 Z2053 120),(R u121 Z2942 121),(R Z966 u67 67)⟩⟩,⟨⟨(R Z162 u3 3),(R u121 (R u90 Z1265 90) 121),Z2366,Z3445⟩,⟨Z529,Z1564,(R (R Z2565 u58 58) u178 178),Z3823⟩,⟨(R u1 Z825 1),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2790 120),Z4157⟩,⟨Z1018,(R u121 Z2109 121),(R u57 Z3118 57),Z1018⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2404 u39 39),Z3545⟩,⟨(R (R Z621 u5 5) u14 14),Z1586,(R (R Z2620 u59 59) u179 179),(R (R Z3971 u14 14) u78 78)⟩,⟨Z894,Z1870,(R (R Z2830 u39 39) u56 56),Z894⟩,⟨(R Z1075 u69 69),Z2188,Z3168,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z369 71),(R u90 Z1423 90),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3633⟩,⟨(R u71 Z739 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2662 60),Z4043⟩,⟨Z921,(R u101 Z1933 101),(R (R u120 Z2910 120) u128 128),Z921⟩,⟨(R Z1151 u151 151),Z2260,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u120 (R u86 Z1223 86) 120),Z2332,Z3353⟩,⟨Z496,Z1504,(R u121 Z2516 121),Z3746⟩,⟨Z794,Z1754,(R u101 Z2745 101),Z4112⟩,⟨Z973,(R Z2059 u103 103),(R u121 Z3038 121),Z973⟩⟩,⟨⟨Z181,(R u121 Z1274 121),(R Z2377 u78 78),Z3470⟩,⟨(R Z541 u67 67),Z1569,(R Z2589 u122 122),Z3866⟩,⟨(R u65 Z843 65),Z1831,(R u120 (R u86 Z2794 86) 120),(R u65 Z843 65)⟩,⟨Z1022,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3136 121),Z1022⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1372,Z2411,Z3555⟩,⟨(R (R Z647 u69 69) u78 78),Z1592,Z2643,(R (R Z3975 u14 14) u78 78)⟩,⟨(R u90 (R u86 Z901 86) 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2837 120),(R u90 (R u86 Z901 86) 90)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R u86 Z1124 86) u94 94)⟩⟩,⟨⟨(R u1 Z401 1),(R u90 Z1432 90),Z2468,Z3644⟩,⟨(R u71 Z746 71),(R (R Z1654 u94 94) u128 128),Z2676,Z4056⟩,⟨Z932,(R u101 Z1937 101),(R u57 Z2925 57),Z932⟩,⟨(R u71 Z1169 71),(R Z2273 u124 124),(R Z3258 u128 128),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z1227 120),Z2343,Z3385⟩,⟨Z503,Z1554,(R u121 Z2529 121),Z3754⟩,⟨Z804,Z1765,Z2770,Z4141⟩,⟨(R (R Z992 u28 28) u148 148),(R u57 Z2074 57),(R Z3050 u124 124),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R Z189 u67 67),(R u121 Z1280 121),Z2382,Z3489⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1578,Z2594,Z3944⟩,⟨Z859,(R (R Z1844 u44 44) u164 164),(R u86 Z2798 86),Z859⟩,⟨(R (R Z1047 u5 5) u22 22),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3143 121),(R (R Z1047 u5 5) u22 22)⟩⟩,⟨⟨(R u7 Z341 7),Z1388,Z2420,Z3601⟩,⟨(R u7 Z713 7),Z1598,Z2647,Z3984⟩,⟨(R u90 Z905 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2850,(R u90 Z905 90)⟩,⟨(R u7 Z1135 7),Z2220,(R (R (R Z3207 u94 94) u122 122) u128 128),(R u7 Z1135 7)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1447,(R Z2484 u128 128),Z3661⟩,⟨Z764,(R (R Z1658 u94 94) u128 128),(R u120 Z2686 120),Z4060⟩,⟨Z944,Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z944⟩,⟨Z1182,(R u37 Z2281 37),(R Z3262 u128 128),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u120 (R u86 Z1212 86) 120),(R u101 Z2313 101),Z3321⟩,⟨(R u90 (R u74 Z476 74) 90),(R Z1472 u157 157),(R u57 Z2490 57),Z3670⟩,⟨Z777,Z1729,(R u37 Z2706 37),Z4073⟩,⟨Z952,(R (R Z2034 u39 39) u56 56),(R u121 Z2939 121),Z952⟩⟩,⟨⟨Z159,(R u57 Z1253 57),Z2356,Z3425⟩,⟨Z522,Z1560,Z2560,Z3816⟩,⟨(R u1 Z819 1),Z1799,Z2784,Z4152⟩,⟨Z1005,(R u121 Z2100 121),(R u57 Z3112 57),Z1005⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1353,Z2392,Z3519⟩,⟨Z589,Z1583,(R (R Z2616 u59 59) u179 179),(R (R Z3964 u14 14) u78 78)⟩,⟨(R (R Z889 u22 22) u26 26),Z1867,Z2824,(R (R Z889 u22 22) u26 26)⟩,⟨(R u86 Z1056 86),(R Z2164 u122 122),Z3158,(R u86 Z1056 86)⟩⟩,⟨⟨(R u71 Z362 71),Z1393,Z2437,Z3610⟩,⟨(R u7 Z725 7),Z1620,(R u60 Z2656 60),Z3994⟩,⟨Z917,(R u37 Z1910 37),(R (R u120 Z2907 120) u128 128),Z917⟩,⟨(R u7 Z1146 7),Z2254,Z3226,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u86 Z1219 86),Z2325,Z3327⟩,⟨(R u90 (R u74 Z486 74) 90),(R Z1496 u94 94),(R u57 Z2503 57),Z3742⟩,⟨(R Z782 u14 14),Z1749,(R u37 Z2719 37),Z4106⟩,⟨(R Z968 u67 67),(R u120 Z2054 120),(R (R u121 Z2945 121) u122 122),(R Z968 u67 67)⟩⟩,⟨⟨(R Z163 u3 3),(R u121 (R u90 Z1268 90) 121),Z2367,Z3446⟩,⟨Z535,Z1565,(R (R Z2566 u58 58) u178 178),Z3824⟩,⟨(R u1 Z828 1),Z1818,(R u120 Z2791 120),Z4160⟩,⟨Z1019,(R Z2112 u97 97),(R u57 Z3123 57),Z1019⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2406 u39 39),Z3546⟩,⟨Z637,Z1588,Z2633,(R (R Z3972 u14 14) u78 78)⟩,⟨(R u90 (R u86 Z895 86) 90),(R u37 Z1875 37),(R (R Z2831 u39 39) u56 56),(R u90 (R u86 Z895 86) 90)⟩,⟨(R u86 Z1103 86),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3178,(R u86 Z1103 86)⟩⟩,⟨⟨Z386,Z1425,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u71 Z740 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2663,Z4044⟩,⟨Z922,(R u101 Z1934 101),(R (R u120 Z2911 120) u128 128),Z922⟩,⟨(R u71 Z1161 71),Z2262,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 (R u86 Z1224 86) 120),Z2335,Z3359⟩,⟨Z497,(R (R (R Z1521 u14 14) u22 22) u26 26),(R u121 Z2519 121),Z3749⟩,⟨Z801,Z1755,Z2748,Z4113⟩,⟨Z976,Z2064,(R u121 Z3039 121),Z976⟩⟩,⟨⟨Z184,(R u121 Z1276 121),(R Z2378 u78 78),Z3472⟩,⟨Z546,Z1571,(R Z2591 u122 122),Z3868⟩,⟨(R u65 Z849 65),(R (R Z1839 u44 44) u164 164),(R u120 (R u86 Z2795 86) 120),(R u65 Z849 65)⟩,⟨Z1034,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3137 121),Z1034⟩⟩,⟨⟨Z334,Z1373,Z2414,Z3560⟩,⟨Z705,Z1594,Z2644,(R (R Z3978 u14 14) u78 78)⟩,⟨(R u86 Z902 86),(R u101 Z1891 101),(R u120 Z2839 120),(R u86 Z902 86)⟩,⟨(R (R u86 Z1126 86) u94 94),Z2217,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨(R u1 Z402 1),(R u90 Z1434 90),Z2470,Z3645⟩,⟨(R u71 Z751 71),(R (R Z1655 u94 94) u128 128),(R u120 Z2679 120),Z4057⟩,⟨Z935,(R u101 Z1938 101),(R u57 Z2926 57),Z935⟩,⟨(R u71 Z1171 71),(R Z2275 u124 124),(R Z3259 u128 128),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z141,(R u120 Z1228 120),Z2346,Z3386⟩,⟨Z509,Z1555,(R u121 Z2532 121),Z3756⟩,⟨(R Z805 u78 78),Z1773,(R (R Z2776 u22 22) u56 56),Z4145⟩,⟨(R (R Z994 u28 28) u148 148),(R u57 Z2076 57),Z3105,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u86 Z285 86),(R u90 (R u74 Z1317 74) 90),Z2383,Z3495⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1579,Z2600,Z3945⟩,⟨Z864,Z1854,(R u86 Z2799 86),Z864⟩,⟨(R (R Z1048 u5 5) u22 22),(R u74 Z2150 74),(R u121 Z3144 121),(R (R Z1048 u5 5) u22 22)⟩⟩,⟨⟨(R u7 Z342 7),Z1389,(R Z2430 u103 103),Z3602⟩,⟨(R u7 Z714 7),Z1604,(R u60 Z2649 60),Z3987⟩,⟨Z906,Z1905,(R Z2858 u103 103),Z906⟩,⟨(R u7 Z1137 7),Z2221,(R (R Z3209 u94 94) u122 122),(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z424 65),Z1448,(R Z2485 u128 128),Z3663⟩,⟨Z765,Z1712,Z2689,Z4063⟩,⟨Z945,Z2011,(R u121 Z2935 121),Z945⟩,⟨Z1187,(R u37 Z2285 37),Z3263,Z1187⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1780375 ok1780375)
