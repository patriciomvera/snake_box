import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2431716 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139648178307096) (lf 286725) (lf 286725)) (lf 15637880999) (lf 46734814781461) (lf 9298240007368016167116)) (node (node (lf 918828891648401540) (lf 16644595832) (lf 918828891648401540) (lf 918828891648401540)) (lf 3355738132) (lf 51133398294557) (lf 1153058409375531192)) (node (node (lf 954846693886673028) (lf 136355548954736) (lf 954846693886673028) (lf 954846693886673028)) (lf 55530505183301) (lf 53332622835744) (lf 3244303)) (node (lf 2214846491) (lf 1794243) (lf 13282160193960349040712) (lf 3342687))) (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 11611234467) (lf 51682885648406) (lf 110620845065368920025317422)) (node (node (lf 927837191354318982) (lf 14227767375) (lf 927837191354318982) (lf 927837191354318982)) (lf 12416639129) (lf 123709890977949) (lf 69827243663423)) (node (lf 118208171532435) (lf 117111747289221) (lf 7181492323) (lf 3309863)) (node (lf 18144022470681) (lf 14027432077) (lf 136905372803273) (lf 10469212167))) (node (node (node (lf 188423) (lf 12214362166) (lf 188423) (lf 188423)) (lf 95119165653132) (lf 123709622509721) (lf 508967238281003056)) (node (node (lf 1543675923) (lf 17046683727) (lf 1543675923) (lf 1543675923)) (lf 1564735) (lf 9298167940976811344028) (lf 17249067261)) (node (lf 828746454143238280) (lf 57729259987013) (lf 486445941139210276) (lf 3309887)) (node (lf 11476983971) (lf 1712209) (lf 62129722712165) (lf 14362001415))) (node (node (node (lf 10268844169) (lf 1695811) (lf 10268844169) (lf 10268844169)) (lf 16040452267) (lf 9150593986187843141784) (lf 1007699)) (node (node (lf 1946361877) (lf 139652339056726) (lf 1946361877) (lf 1946361877)) (lf 17248542905) (lf 123710025162911) (lf 3195139)) (node (lf 14698111123) (lf 8560262138234951729288) (lf 130857454854310) (lf 3178833)) (node (lf 125905692565637) (lf 132505178546321) (lf 132507057873125) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 101166211170440) (lf 46734747664404) (lf 9298226494919463764140)) (node (node (lf 385055) (lf 17047249022) (lf 385055) (lf 385055)) (lf 34638307581975) (lf 68725987057741) (lf 8523833451)) (node (node (lf 17044108140563) (lf 139654620758136) (lf 17044108140563) (lf 17044108140563)) (lf 55531042086981) (lf 123709890961617) (lf 3211543)) (node (lf 2080595991) (lf 1679437) (lf 136905372803303) (lf 3244397))) (node (node (node (lf 10000343173) (lf 109962706092076) (lf 10000343173) (lf 10000343173)) (lf 15772016811) (lf 122060287959238) (lf 140203907735787)) (node (node (lf 2214731785) (lf 15033172047) (lf 2214731785) (lf 2214731785)) (lf 16711622809) (lf 123709890928845) (lf 69827176415294)) (node (lf 7896026205551422750854) (lf 8412670172895966150788) (lf 57731139264549) (lf 3178801)) (node (lf 53328528777241) (lf 15906611405) (lf 9150666052579048063176) (lf 12214255623))) (node (node (node (lf 1237127) (lf 13893025846) (lf 1237127) (lf 1237127)) (lf 1062944631225090188) (lf 123709622493385) (lf 132507192107241)) (node (node (lf 5570224147) (lf 125358553464916) (lf 5570224147) (lf 5570224147)) (lf 1432213954964602910) (lf 53332690034775) (lf 17249067249)) (node (lf 972878684850667656) (lf 468418346611163204) (lf 1892455) (lf 3260741)) (node (lf 55528357404707) (lf 53331750395921) (lf 59930565189677) (lf 15301640199))) (node (node (node (lf 7379382255801213173892) (lf 14228676692) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695688749) (lf 6241869907) (lf 679987)) (node (node (lf 5704458261) (lf 136354475212896) (lf 5704458261) (lf 5704458261)) (lf 2097342) (lf 140202699579551) (lf 3285391)) (node (lf 6241361947) (lf 745549) (lf 130857387475110) (lf 3342675)) (node (lf 56628540137507) (lf 8855378520966094717072) (lf 130307900350637) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (lf 127555698213000) (lf 14564368581) (lf 69826572574827)) (node (node (lf 1187975) (lf 117661166649416) (lf 1187975) (lf 1187975)) (lf 34088551759894) (lf 51132995575837) (lf 8389615709)) (node (lf 47832447000599) (lf 97926681079912863791333380) (lf 1013431976714764496) (lf 3195163)) (node (lf 6375858207) (lf 6241755205) (lf 16712016103) (lf 3285391))) (node (node (node (lf 11074117765) (lf 117659287601196) (lf 11074117765) (lf 11074117765)) (lf 7315234859) (lf 999917878962077846) (lf 140203907735727)) (node (node (lf 5436088337) (lf 15435874383) (lf 5436088337) (lf 5436088337)) (lf 1556634) (lf 123709890863261) (lf 140203773386943)) (node (lf 18143619768329) (lf 98531217785703672605851654) (lf 59930430971973) (lf 3195197)) (node (lf 10625756950164884652048) (lf 663631) (lf 7449960547) (lf 1597575))) (node (node (node (lf 40133852209157) (lf 125356540198966) (lf 40133852209157) (lf 40133852209157)) (lf 4228259887) (lf 136903762026649) (lf 141303419347153)) (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (lf 2089151) (lf 69825498701855) (lf 17249050865)) (node (lf 1270064574955225115) (lf 468418346611146760) (lf 61029808136231) (lf 3227975)) (node (lf 55528357404677) (lf 62128917192721) (lf 68727060930637) (lf 16107044871))) (node (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 450611) (lf 14832853147) (lf 2040021)) (node (node (lf 5704425477) (lf 131956697071716) (lf 5704425477) (lf 5704425477)) (lf 565315) (lf 1843297) (lf 3178761)) (node (lf 86322065875085) (lf 876635) (lf 57731273498697) (lf 3277149)) (node (lf 11745419427) (lf 5704933395) (lf 132507057823917) (lf 116558433779736)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 1342097980676988962) (lf 52232641470535) (lf 69826572574767)) (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 104465954168982) (lf 105181121517887267174711324) (lf 141304224653533)) (node (lf 84023517546408279781031942) (lf 125908377215173) (lf 1153045214430691536) (lf 3277089)) (node (lf 14966579355) (lf 3984911095072614285324) (lf 16175145189) (lf 3187075))) (node (node (node (lf 13221798021) (lf 131952938975276) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 136903762043093) (lf 9372022478413690945710)) (node (node (lf 14026940557) (lf 16643981391) (lf 14026940557) (lf 14026940557)) (lf 1024045) (lf 139103053717661) (lf 1153061708313116862)) (node (lf 13745371906056) (lf 8486430125394151096454) (lf 486445941139456068) (lf 3326269)) (node (lf 6644097059) (lf 1712335) (lf 15906726059) (lf 1105999))) (node (node (node (lf 9731907717) (lf 138550679928886) (lf 9731907717) (lf 9731907717)) (lf 7449600047) (lf 136903761928345) (lf 1153054011731837136)) (node (node (lf 46730922074131) (lf 126458199326806) (lf 46730922074131) (lf 46730922074131)) (lf 17114325167) (lf 105785658223678075989245982) (lf 17248952545)) (node (lf 120407060603027) (lf 128107668971721) (lf 495453140528185382) (lf 3244363)) (node (lf 15369281699) (lf 123709085556881) (lf 59930162339885) (lf 16912449543))) (node (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (lf 3691405331) (lf 53332555817045) (lf 138555109966036)) (node (node (lf 86321931657349) (lf 131956831289446) (lf 86321931657349) (lf 86321931657349)) (lf 1614019) (lf 53332555735073) (lf 3178765)) (node (lf 120956816408724) (lf 1794253) (lf 66528037642341) (lf 3244383)) (node (lf 15503646887) (lf 102157552558725185994768402) (lf 139104127590605) (lf 126454038577176))))) (node (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (lf 12416491657) (lf 51132995510293) (lf 9298240007368016167084)) (node (node (lf 253969) (lf 16912449603) (lf 253969) (lf 253969)) (lf 1499191) (lf 53332555767885) (lf 8523849851)) (node (node (lf 954848892909928580) (lf 138554572243056) (lf 954848892909928580) (lf 954848892909928580)) (lf 55531042054213) (lf 53332488618016) (lf 3260687)) (node (lf 2214846487) (lf 1925315) (lf 132506789404901) (lf 3309923))) (node (node (node (lf 2483200005) (lf 100067101294636) (lf 2483200005) (lf 2483200005)) (lf 129204227498147) (lf 47834259308566) (lf 110621361578709332567638062)) (node (node (lf 1187857) (lf 14228774996) (lf 1187857) (lf 1187857)) (lf 1515673) (lf 139103053766869) (lf 69826438225983)) (node (lf 118209782145171) (lf 125908377182341) (lf 6913024035) (lf 3326247)) (node (lf 53328528793629) (lf 14832738501) (lf 16712081641) (lf 10470088732))) (node (node (node (lf 319495) (lf 13087719478) (lf 319495) (lf 319495)) (lf 129753983303844) (lf 136903762043081) (lf 508967238280806448)) (node (node (lf 1812111379) (lf 17047347326) (lf 1812111379) (lf 1812111379)) (lf 69823216672815) (lf 9298154428528259072156) (lf 141304358969585)) (node (lf 972861642219094152) (lf 40136939708425) (lf 15906709733) (lf 3350935)) (node (lf 93469629776035) (lf 53331750395977) (lf 68727060930667) (lf 14362402902))) (node (node (node (lf 110511187435657) (lf 1597519) (lf 110511187435657) (lf 110511187435657)) (lf 12819226791) (lf 9150593986187708924056) (lf 1007667)) (node (node (lf 46731190542357) (lf 125359358771296) (lf 46731190542357) (lf 46731190542357)) (lf 1556664) (lf 140202699612375) (lf 3227907)) (node (lf 981871590655615122) (lf 8560262142083443769480) (lf 1071984270166769830) (lf 3342673)) (node (lf 1026915284114751620) (lf 132506252353681) (lf 139104396091627) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 127555698213028) (lf 414377900465750036) (lf 9298240007367613317292)) (node (node (lf 647199) (lf 13422420040) (lf 647199) (lf 647199)) (lf 34088551858214) (lf 53332555702301) (lf 8523833435)) (node (node (lf 30238247673875) (lf 139654889193596) (lf 30238247673875) (lf 30238247673875)) (lf 46734412128261) (lf 141302345474265) (lf 3227927)) (node (lf 6375596059) (lf 5436448837) (lf 132506789404873) (lf 3309933))) (node (node (node (lf 11074084997) (lf 11543371820) (lf 11074084997) (lf 11074084997)) (lf 15771984035) (lf 999917878962077846) (lf 132507192090799)) (node (node (lf 3288473609) (lf 15034081376) (lf 3288473609) (lf 3288473609)) (lf 12819194011) (lf 139103322218709) (lf 69826371108926)) (node (lf 1253401) (lf 1630279) (lf 59930162520133) (lf 3211569)) (node (lf 53328528777233) (lf 14832738445) (lf 1925227) (lf 12214919222))) (node (node (node (lf 1368199) (lf 116560447045686) (lf 1368199) (lf 1368199)) (lf 129753983254668) (lf 136904298930389) (lf 132507192107217)) (node (node (lf 3025491222364862709779) (lf 126458065109076) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1564855) (lf 69825498701915) (lf 17249067233)) (node (lf 972878684850651272) (lf 360328107062231048) (lf 61029942616135) (lf 3293509)) (node (lf 6778298403) (lf 62128917192777) (lf 68727060930661) (lf 15301927012))) (node (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (lf 62125695672337) (lf 6376087635) (lf 67076786634802)) (node (node (lf 1946329093) (lf 138553498501216) (lf 1946329093) (lf 1946329093)) (lf 17181425848) (lf 8265145767599913156766) (lf 3293443)) (node (lf 2214830101) (lf 876621) (lf 1908841) (lf 3178845)) (node (lf 56628540203047) (lf 8855446076609906966672) (lf 139104127639725) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 127555698196616) (lf 14564368533) (lf 62129856929839)) (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 279253416822489110) (lf 68725718556701) (lf 8389501021)) (node (lf 47832446984211) (lf 97926681115943859833552900) (lf 1153045214564942040) (lf 3326235)) (node (lf 3468267126628559306774) (lf 7315497029) (lf 15638257865) (lf 3309935))) (node (node (node (lf 13221601413) (lf 123156845821996) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 122060220711062) (lf 140203773485287)) (node (node (lf 5436219409) (lf 15436734566) (lf 5436219409) (lf 5436219409)) (lf 12752076954) (lf 139103322218653) (lf 140754603065566)) (node (lf 18143619751945) (lf 98531217821735768159698950) (lf 59930430971941) (lf 3244349)) (node (lf 1335331) (lf 647239) (lf 7449960491) (lf 13422362631))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 136904298930377) (lf 9445818464107210014928)) (node (node (lf 84672462880915) (lf 139652204838996) (lf 84672462880915) (lf 84672462880915)) (lf 12819292335) (lf 69825364451415) (lf 17249050849)) (node (lf 87421711769747) (lf 119310502125765) (lf 495453140528414790) (lf 3342663)) (node (lf 6778298373) (lf 101553901283135817486237712) (lf 68727060930605) (lf 16107233392))) (node (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 417827) (lf 14967070875) (lf 2072805)) (node (node (lf 86321931657363) (lf 136354743648356) (lf 86321931657363) (lf 86321931657363)) (lf 581699) (lf 53332690051153) (lf 3211529)) (node (lf 121506572230797) (lf 12175328519692063703106) (lf 66528037642343) (lf 3342685)) (node (lf 15503515811) (lf 6107619411) (lf 139104396091597) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 1342130966160048171) (lf 47834326425623) (lf 69826438324327)) (node (node (lf 1433735) (lf 136352864600136) (lf 1433735) (lf 1433735)) (lf 101167352037526) (lf 105181121531399715324264476) (lf 16980484317)) (node (lf 118207768879251) (lf 117111478853765) (lf 6913040483) (lf 3178789)) (node (lf 12819095703) (lf 14027432133) (lf 136904835899593) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 136350985551916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3984712917445207425036) (lf 119311441764505) (lf 1974385)) (node (node (lf 14026940553) (lf 16644694136) (lf 14026940553) (lf 14026940553)) (lf 1024029) (lf 139103053652125) (lf 140203706269886)) (node (lf 17593863946248) (lf 8486466157489704943750) (lf 486445941139456036) (lf 3211583)) (node (lf 3615787041520735256611) (lf 1695943) (lf 16040943787) (lf 1695879))) (node (node (node (lf 10268778629) (lf 139650191573046) (lf 10268778629) (lf 10268778629)) (lf 4058562945784431853606) (lf 9150593986187843240136) (lf 1153054011731804368)) (node (node (lf 1946329107) (lf 131955757547606) (lf 1946329107) (lf 1946329107)) (lf 17114325151) (lf 123710025195735) (lf 9482770506747171700960)) (node (lf 14698127515) (lf 8560262142083443769540) (lf 128108608413863) (lf 3260747)) (node (lf 11611185285) (lf 132505178579089) (lf 110016382146554406048989228) (lf 16912539772))) (node (node (node (lf 112710479093893) (lf 16107044931) (lf 112710479093893) (lf 112710479093893)) (lf 417829) (lf 68725987057755) (lf 2039929)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 1630403) (lf 53332622934096) (lf 3244301)) (node (lf 120956816408716) (lf 1925325) (lf 62129454227529) (lf 3277151)) (node (lf 8486322024707295297670) (lf 1744981) (lf 139104127590573) (lf 131951596797976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15637880997) (lf 50583239802948) (lf 8855504637150434525356)) (node (node (lf 385041) (lf 16913031292) (lf 385041) (lf 385041)) (lf 34638307680279) (lf 68725987057749) (lf 8389615723)) (node (node (lf 954848893111279748) (lf 139654083887216) (lf 954848893111279748) (lf 954848893111279748)) (lf 46734143692805) (lf 123710025212113) (lf 3293455)) (node (lf 4228128799) (lf 1925339) (lf 128108608659657) (lf 3228009))) (node (node (node (lf 4630683653) (lf 11543273516) (lf 4630683653) (lf 4630683653)) (lf 15772000427) (lf 51682885550102) (lf 110621361574202983892762670)) (node (node (lf 2214731789) (lf 14362001487) (lf 2214731789) (lf 2214731789)) (lf 2039993) (lf 121510733455517) (lf 69827176546398)) (node (lf 118209782210711) (lf 7822338331541218279556) (lf 106993846205060452603936802) (lf 3195179)) (node (lf 53328528793625) (lf 15906480325) (lf 16175145161) (lf 11543085063))) (node (node (node (lf 581639) (lf 109963377180726) (lf 581639) (lf 581639)) (lf 1062944631225090188) (lf 119311441666201) (lf 508967238012370992)) (node (node (lf 5570207763) (lf 117661971955796) (lf 5570207763) (lf 5570207763)) (lf 69823216672799) (lf 9298167940976408625308) (lf 17249067257)) (node (lf 972878684850667668) (lf 57729796874311) (lf 15906676933) (lf 3178821)) (node (lf 1351717) (lf 62127843418185) (lf 62129722712109) (lf 15033171975))) (node (node (node (lf 13490069641) (lf 1695939) (lf 13490069641) (lf 13490069641)) (lf 16040452263) (lf 1794139) (lf 811091)) (node (node (lf 1677893637) (lf 126458870415456) (lf 1677893637) (lf 1677893637)) (lf 17181425848) (lf 122610245099679) (lf 3252619)) (node (lf 1286173) (lf 8560262142083443753096) (lf 127558852591782) (lf 3227987)) (node (lf 1368103) (lf 8855446076609906966728) (lf 132507057873069) (lf 100065759117336)))) (node (node (node (node (lf 1597573) (lf 10469629980) (lf 1597573) (lf 1597573)) (lf 127554490237064) (lf 50583239688212) (lf 1957999)) (node (node (lf 647215) (lf 13893173320) (lf 647215) (lf 647215)) (lf 34088551858198) (lf 68725987057693) (lf 2072701)) (node (lf 47830433718291) (lf 55531042021381) (lf 141302345474257) (lf 3277079)) (node (lf 4228112407) (lf 6241787981) (lf 16175145191) (lf 3211631))) (node (node (node (lf 13221568645) (lf 13892943916) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 122060287959190) (lf 140203907735783)) (node (node (lf 5435957257) (lf 15301640271) (lf 5435957257) (lf 5435957257)) (lf 12752076954) (lf 123709890928797) (lf 572024230268092478)) (node (lf 18143619768341) (lf 56630687899719) (lf 59930162520101) (lf 3326257)) (node (lf 53328528744465) (lf 15906480269) (lf 7449976939) (lf 1597447))) (node (node (node (lf 1630343) (lf 117659958689846) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 123709622493337) (lf 141303419363537)) (node (node (lf 10134659219) (lf 131955623329876) (lf 10134659219) (lf 10134659219)) (lf 1564847) (lf 69825498701911) (lf 17249050873)) (node (lf 1269787) (lf 468414498119122952) (lf 57731273252903) (lf 3342661)) (node (lf 3020201989) (lf 53331750363153) (lf 62129722662989) (lf 15435874311))) (node (node (node (lf 9887797112474236461060) (lf 14362894422) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1369121227842879504) (lf 4501428942933745877018) (lf 2072825)) (node (node (lf 46731190509573) (lf 139653010145376) (lf 46731190509573) (lf 46731190509573)) (lf 2097336) (lf 9371954918371161129118) (lf 3326211)) (node (lf 6241394717) (lf 745551) (lf 62129454243941) (lf 3195229)) (node (lf 10846928735012479320070) (lf 5839167571) (lf 139104396091621) (lf 10201194520)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 990910679573102740) (lf 69826572574823)) (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 855785096552431766) (lf 105180088500219139439820828) (lf 68727664902236)) (node (lf 47832447049751) (lf 117111747322053) (lf 1153045214564942032) (lf 3178785)) (node (lf 10671579287) (lf 5167947789) (lf 136905372803301) (lf 3342703))) (node (node (node (lf 11074183301) (lf 125355869110316) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 123709622509781) (lf 8855513644349823500462)) (node (node (lf 2951695242168969035784) (lf 16107044943) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1392794) (lf 139103053717709) (lf 140754603065534)) (node (lf 144128933447761928) (lf 127008023060679) (lf 57731139018789) (lf 3277117)) (node (lf 2617548835) (lf 778319) (lf 4501501009324950700074) (lf 13422878792))) (node (node (node (lf 9739988966106397196292) (lf 131953610063926) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243495) (lf 123709622395033) (lf 1153054011731837160)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 12819292319) (lf 69825364418591) (lf 17249018097)) (node (lf 10671595675) (lf 110514274869385) (lf 495453140528414758) (lf 3162443)) (node (lf 10773348923200854310916) (lf 132505178579145) (lf 62129722466349) (lf 16643981319))) (node (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 417811) (lf 122060556427418) (lf 2072789)) (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 680003) (lf 53332690051105) (lf 3227913)) (node (lf 121506572181645) (lf 1695949) (lf 62129454243913) (lf 3162463)) (node (lf 12282355879) (lf 5839151123) (lf 139104396091565) (lf 123155503644696)))) (node (node (node (node (lf 1409359877) (lf 136349911810076) (lf 1409359877) (lf 1409359877)) (lf 11745468587) (lf 52232641372183) (lf 69826438324271)) (node (node (lf 1433759) (lf 138551887888456) (lf 1433759) (lf 1433759)) (lf 104465886920854) (lf 123709890978005) (lf 140754468831452)) (node (lf 118208171548823) (lf 125907571875973) (lf 7181475939) (lf 3211559)) (node (lf 14966579351) (lf 14832771277) (lf 16712016101) (lf 10200743943))) (node (node (node (lf 1105927) (lf 138550008840236) (lf 1105927) (lf 1105927)) (lf 95119232770189) (lf 123709622509769) (lf 62129856946257)) (node (node (lf 114358941221000) (lf 16912449615) (lf 114358941221000) (lf 114358941221000)) (lf 8388976669) (lf 9298167940976811344076) (lf 141304359002353)) (node (lf 17593863929864) (lf 1646665) (lf 468429893160960036) (lf 3244351)) (node (lf 11208532131) (lf 1827023) (lf 130857723322538) (lf 14227767303))) (node (node (node (lf 110511187370117) (lf 13422362691) (lf 110511187370117) (lf 110511187370117)) (lf 11745452199) (lf 9150593986187843240088) (lf 1153054011597586640)) (node (node (lf 46731190509587) (lf 136353804124246) (lf 46731190509587) (lf 46731190509587)) (lf 17114325175) (lf 140202833862875) (lf 3162371)) (node (lf 10671579283) (lf 7969930299079227113608) (lf 131407143297191) (lf 3293515)) (node (lf 15369347237) (lf 132506252353737) (lf 110016824881924623630434348) (lf 17046683655))) (node (node (node (lf 112711552966797) (lf 16107724912) (lf 112711552966797) (lf 112711552966797)) (lf 417813) (lf 53332555816989) (lf 17249018089)) (node (node (lf 117108525670533) (lf 138553901154406) (lf 117108525670533) (lf 117108525670533)) (lf 1613893) (lf 436900847076114464) (lf 3162383)) (node (lf 990878240020267148) (lf 1794255) (lf 66527500738633) (lf 3293535)) (node (lf 12416508069) (lf 51132995625029) (lf 130307497500845) (lf 136349643374616))))) (node (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 15637880969) (lf 50583239802900) (lf 9298240007368015970476)) (node (node (lf 647185) (lf 17046683715) (lf 647185) (lf 647185)) (lf 30239992635415) (lf 53332555767837) (lf 8389615707)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 55530236715013) (lf 141302345490641) (lf 3326223)) (node (lf 6375612447) (lf 1053962173398220994) (lf 15638257893) (lf 3178861))) (node (node (node (lf 4630814725) (lf 13087637548) (lf 4630814725) (lf 4630814725)) (lf 11745452195) (lf 122609976533143) (lf 132507192090855)) (node (node (lf 5435957261) (lf 14362992726) (lf 5435957261) (lf 5435957261)) (lf 16711622809) (lf 139103053766813) (lf 69827176546366)) (node (lf 6715326495144419672198) (lf 8412634141899923931268) (lf 1876069) (lf 3244331)) (node (lf 18143888220177) (lf 13758931085) (lf 16712016073) (lf 11543830572))) (node (node (node (lf 1122439) (lf 12214460470) (lf 1122439) (lf 1122439)) (lf 129753983303820) (lf 136903762043033) (lf 508966138500743216)) (node (node (lf 1812127763) (lf 123159530176596) (lf 1812127763) (lf 1812127763)) (lf 1432179319744348190) (lf 1826911) (lf 141304358904033)) (node (lf 7969822186296669536392) (lf 44535120437257) (lf 1062977070777794724) (lf 3227973)) (node (lf 3020202019) (lf 62128917192781) (lf 68726792478821) (lf 15033491552))) (node (node (node (lf 13490135177) (lf 14227767363) (lf 13490135177) (lf 13490135177)) (lf 16040583343) (lf 6376104027) (lf 811059)) (node (node (lf 46730922074117) (lf 131956428636256) (lf 46730922074117) (lf 46730922074117)) (lf 17181425848) (lf 140202699612319) (lf 3260675)) (node (lf 18143888236565) (lf 647245) (lf 1071984270166769830) (lf 3277139)) (node (lf 30239724199971) (lf 8265082710607389065360) (lf 139104127639781) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 13892812828) (lf 1204359) (lf 1204359)) (lf 1044936279761125512) (lf 121510599237781) (lf 62129856929895)) (node (node (lf 9961593105864873607174) (lf 116561655005256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 30239925518358) (lf 68725718556749) (lf 8389615725)) (node (lf 30238650343447) (lf 97926090784102505085681668) (lf 9445746397716005191888) (lf 3326231)) (node (lf 6375596055) (lf 7315529805) (lf 136904835915977) (lf 3244399))) (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 118761685827734) (lf 132507192058031)) (node (node (lf 3288604689) (lf 15302516836) (lf 3288604689) (lf 3288604689)) (lf 1556650) (lf 139103322218701) (lf 141304358887647)) (node (lf 13745439023113) (lf 98530627489893313900199942) (lf 55531981545509) (lf 3178813)) (node (lf 10625473221738958618640) (lf 1695823) (lf 7315742819) (lf 1105987))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 119311307448473) (lf 141303419347177)) (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (lf 1564831) (lf 53332690001951) (lf 141304224686305)) (node (lf 1270031589472165906) (lf 468418346611163144) (lf 61029808365639) (lf 3211591)) (node (lf 6778363941) (lf 62127843385361) (lf 62129722662957) (lf 15436144742))) (node (node (node (lf 86321394720901) (lf 15033172035) (lf 86321394720901) (lf 86321394720901)) (lf 1369155862660481040) (lf 14967087323) (lf 2040037)) (node (node (lf 5704491029) (lf 126459138850916) (lf 5704491029) (lf 5704491029)) (lf 1597507) (lf 9371950412022486253726) (lf 3350935)) (node (lf 6241361941) (lf 876623) (lf 66527500755045) (lf 3244381)) (node (lf 10847144907794593103878) (lf 6107603027) (lf 132507057823949) (lf 13892780056)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (lf 58827026554915) (lf 1761367) (lf 62129856897071)) (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 104465954168998) (lf 105181121531399715726917660) (lf 17249050845)) (node (lf 84023517438318590189256710) (lf 125907840344261) (lf 1153045214564909264) (lf 3244321)) (node (lf 12819095707) (lf 7315628109) (lf 132506789388489) (lf 3252619))) (node (node (node (lf 13221666949) (lf 126455380754476) (lf 13221666949) (lf 13221666949)) (lf 3020201997) (lf 119311441764553) (lf 9372026984762365821102)) (node (node (lf 9731940489) (lf 16107823216) (lf 9731940489) (lf 9731940489)) (lf 368669) (lf 121510330736797) (lf 140754602934462)) (node (lf 17593863946260) (lf 7896134315035445444742) (lf 59930162274341) (lf 3309885)) (node (lf 6644080675) (lf 909391) (lf 16040960235) (lf 1695751))) (node (node (node (lf 9740205138888510980100) (lf 136351656640566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449468967) (lf 136904298930329) (lf 1085498367919587536)) (node (node (lf 1677893651) (lf 125358687682646) (lf 1677893651) (lf 1677893651)) (lf 17114325175) (lf 105784551419033653416149022) (lf 17249018081)) (node (lf 10537361555) (lf 128107668906183) (lf 468430992672604198) (lf 3195211)) (node (lf 11611185315) (lf 132506252353741) (lf 68726792429645) (lf 16644104312))) (node (node (node (lf 112711552868493) (lf 15435874371) (lf 112711552868493) (lf 112711552868493)) (lf 3691405347) (lf 1810525) (lf 1876181)) (node (node (lf 117108525670547) (lf 139653278580836) (lf 117108525670547) (lf 117108525670547)) (lf 811075) (lf 53332689952801) (lf 3326217)) (node (lf 86321998758028) (lf 1679555) (lf 66527500755017) (lf 3211615)) (node (lf 15503581351) (lf 6107586579) (lf 132507057627309) (lf 125354526933016)))) (node (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 129204361732267) (lf 51682885648454) (lf 69826438291503)) (node (node (lf 1695903) (lf 139651399532616) (lf 1695903) (lf 1695903)) (lf 1515703) (lf 139103322218715) (lf 2089087)) (node (lf 118209782161559) (lf 125908377247941) (lf 6778806307) (lf 3227943)) (node (lf 14966841503) (lf 15906513101) (lf 15638241481) (lf 10201653272))) (node (node (node (lf 73735) (lf 139649520484396) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 136904298930391) (lf 508967238281003088)) (node (node (lf 1204243) (lf 16913129596) (lf 1204243) (lf 1204243)) (lf 173731159048220) (lf 8265136760400524181660) (lf 141304359002337)) (node (lf 84122774184073) (lf 44535120453701) (lf 486444291670442020) (lf 3277119)) (node (lf 11476967587) (lf 1958095) (lf 1941613) (lf 14228185172))) (node (node (node (lf 13490004101) (lf 13423370312) (lf 13490004101) (lf 13490004101)) (lf 12819226795) (lf 9150562459341049888920) (lf 1007715)) (node (node (lf 5704425491) (lf 138552827412566) (lf 5704425491) (lf 5704425491)) (lf 17114325151) (lf 140202833862871) (lf 3187075)) (node (lf 14698143899) (lf 8560226109437932765320) (lf 130857454854342) (lf 3342667)) (node (lf 15369281669) (lf 123709085524113) (lf 110016824868412175078228012) (lf 17046757502))) (node (node (node (lf 918820095555379332) (lf 16643981379) (lf 918820095555379332) (lf 918820095555379332)) (lf 303125) (lf 68725718605909) (lf 16712016089)) (node (node (lf 954848893111279762) (lf 139653412798566) (lf 954848893111279762) (lf 954848893111279762)) (lf 46734412161093) (lf 53332622934048) (lf 3211535)) (node (lf 120956816359564) (lf 1925327) (lf 66528037642313) (lf 3318163)) (node (lf 12416508041) (lf 51132995624981) (lf 139104127393965) (lf 138548666662936))))))
set_option maxRecDepth 524288 in
private def p2431716 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ad641187e301d225d40e28407081a198417e86950b7e14dc41a85970a8d24ae4af89690d1a0fec4ce84c112562ad434683fb098224ac23b85a51576012c3cf820d157f03a455ec1c514192aee34683fb09822ab455cc47701aa05d45068407038a19841258ab78b7e1a5255ac5a512ce012c3d5879f041a03a4559c1c512e925a603383fb12be25a2558c2c105a220fc557c4cd148d2ab65558aad075212f2556c99d09822aac25e83ab02ee263c1234aab88e20ac24cec37506fa12f2495c3e1125525a63468a5d098216941518211042606f40f2804b133a0b8c160896910462aa6138828a92d316944c081db12d200640798141033603440508a9b80e605da4afc95f15352a9e3d18966954b0b0452387df12cd29de5368a76953f02f41d580730985257e34683fb0cf616944af867886530be41944a9b953620fc41182710d0620b4413882507ba1b6431d833d08ee0aec401893d0d2a16ac54f8831087a145c551c4c70d522a8616082e8953f0fb44f7866b080e0e4c29580f10bb60c443a38788953b0aec4014a9b8db22a424cfc049008e267c3cf4a998b1618b432d4a978576201254ac06501792a4e15182ec95230b441744a8f815224d2546c19b01a52a2e0b982b495130b041574a3384e228cc4ba840d080e14dc543c6610d2928ce13f8401146610143478a858a5619aa200c665080214f2541c1e514812a062df854694ff07742a34a7d877e0eec2b34a7b838a29e62cc854694ef196c32e83a90b6e0e1a53ac46f08510e8e1d1839d06b529ce19a855f086224fe306893e94e308ac15a4a6f81f2052a169c2d505a60282536c2f905f60d6a535c0ef0fc129a608f842c94cf018405e4a6581de27da531c047028129861df83b90cb50bae16882ea94bf0fb42114a5d86ee0e0425e4a5b870a12f2262c3cb0c8d130626283790981296608384c70859295e2dd822c94ab075c110824094a7075c0f98221038529460e281d703b625d400c80d5149f055c0bc4a4d83ee18bc2b04a4b80ca0842524c3f30992107a523c6830d512916039817e94871e6436e80048e8f1e5c3a34a4185820a2a51fc24f0c8128f607480ef035d28de1f68a369477019c1084a39822228a251bc0e9142d28d608581388deb1e5c37a4a33890a285c518c69504fe2742517c62d0abd28b61d5807e94571d7c1b94a2984e20a3a513c3cd069d28960fa8296944703a409e4a218606102250fc4590b4e28760338360943715d41828a190aae154c0f4860f1245286629085231245285e2428406942b0cd42af4a138cc2101a508c10f0216249a4f6c30313d9283e1e58350941b0a0433484069417131c2194a0982220a32503c32d0aad1ca61368729011d28160d485029407183432c4a018dfe023a4ffc32d13fb146c2a949fb8bfe274a4fcc1f9052d27de1f6840693eb0f2c28149f382460a6a4f8c75906e527be1f6840493db146c29c49eb89ea04da4f4c3030af615024f3c0ef13c12796181895b92b614f24f1c30312c1278624389df860610324eec2fd0819276e06a81c505012766074840893af1a744eac3ad02fd1d6e3b886e986e61ba43ad49d380fa092a4e8c65f0a7509261128248939f0f2c1a749cd866a16142b249cb8b0e082a4e4c04100860a3a4e3c2cb05611cfe38187910e7d27162f186529387189c2af49c18b4a19724dfc2a305d526f61f080a08eab0c443aa87990e891b7e36f875506e526ee33583fd0a7126e630a84cd0d5526de28d853a936b1e6c37049b387a2191a4d8c33b0b260cda4d7c2b108e61aea4d6c5ad0b6214e24d5c19908e613b24d4c3ed0841269e1a680ad0691269633484089347146c2aa49a18cc61aa24cfc4550285263e10e898e933b0b8c4cdc2630421266630a863e932f0cd4219499584420ab24c9c75706e5264626f86b6931f0554050498d83ae08224b3c2cd12cd262e26686a893130aa42d3897c930f19d440f42df85b20b7a0dec211037a084a4c2c4850a05260e165829893030774109497f85820ac24bec4590d0125ee2fa865c92f318b435a4977866a10ba4bac271050125ce28d856f0a7925c622b814892df0b5c35a496d803225ae17c82fb06c125a61ba886507720eec194835e92cf0b3c05041e3842608440de81e292cb0b4435b496386c60d841cd832892c30fb4204495f8be20f7436c865c92bb0cd42b247118f361c424adc665081125660ee859f0419255e243840c8e4b1e6c392495585460822434c8690031254e3df88a30141254622a8148929f1b4c28c494d88b2111446e494b8332058a4a4c6170c1e251e04783730dfe1e6c3ab49458b0e15824a1c19501a2049a4a0c4cd09fd24fe26386a4927b12c4250838692770714109492185ae248249cc3ed0926101a49bc04f027524d604780570dfa1e64378493382aa0ac2498c5550cce0a3a497c073049524b63a986ef811e1bbc383492b80e602f2494c1c103f5248615182db0142018449042df85be0282493c005011e1b843cd86fe8dcb001437286e2924b0c24491c00506e61b8c3cb87589243084410981bd03f51bb600286ef0dd91ca637e87990e51247e1558246923b16340fc821092370c0c20249198706006248bc667051524560888422922707ac30b855492231084334828c921f0f1c2458502921b2434477857311e124362bc856f11f1) (q (ReplayFast.packedGroup 6 0x18c15c84c31052208c41687a7104e20ac41287a5125611dc49e85ab0eaa0b9c365883f0d061a542e585d10e0e0b8c41a85bf14062834203840d038a19941f883ef05fa151c1518ad30fc50b9e2d5882d0f4e20ac41287a505ce20fc34186950ba20ba4383c68304e20b044b38707051a0a2c35380a301d2095c5068ac308190b9e16882e7132220c44fb8a0381d20a8c3f147598b6e1ad23aac2b9098624ac41c86d9105a1e9c23b8a91107e1a0c34a85bf0db20ba416089670d4e0f8c50146e380c20502261c92b00c6297423b84c300c624ac3aa82bb0fc2202c0748a0d080e10340e2866105fa0c0c34a88170b7e151c371859910351b8e23b80e9141a071420682fd0606205c2df85470ad60bfc20383ef07e21994013880d100e1e8413885c306e61d643ab85870f2e1e6c40c86e30e76244c50d8005068607a45118139051615540c1861505911d5623b8755111a1fac42f80e9127a08945458abd04811d56138847713921d541de83bb0fde03a45068407081a071433083ed07e20fbc17e83030d2a229c45785bf0a8e298c083843294c70c0c45782ff10c20ebc09c83430b32161c45b8a1b11651d5623b87550f622b223aacab908ee298c3f480e912ea101c0e286610d2a16fc125875502e60ac2531cacf154e298a261c92b00c6130c52ec845152e2124421893d044a2a2c56782410b7e17942f481c510aa27a442844c39256018c15d84c31016297444c888d10be24f41128a8b08ee2b3c12085bf0bd2071434a88950cbe15e429d44c3898624aa55dcabb0519130e26182bb0f46011c0248ab90a170a8c0a044c394ba0aec285881b09862a9c41044c388ee04ac34683fb09860aec403880d0d061a542e185d10e0e2ad23afc4d509a6251a383c68304e227241608967051a1a9c52380a30c32063c04787070e021d0c3cb875f0e160dcc1f784d3080e037c08b450b954e2ae456b82a305c60bb42858ac095af2ae4531875515692b3e49e82251516091a3aac75512cd298e23b85bf0d2a1984341840511120c0c49e85e911ed297636c8a92933b1004202492b80c60ae423b867b07f61a3452e899d1256208c419882914c620d456784630fc603a44ba8a17081a071433083ed05fa1a5441885bf0a8e20a43d385990b0e20e419c83cb15ab10a426384fa95a715ac17f882b104a1e942cc8587107220dc50d86150aaa0d0c353828902712b3e5678ad185a22ad2567c2b9106611dc34683fb1052298c41a82710f4e267433d82a305da0b8c36d82c112ce16641458acd80c207941084ab18d9218b432a4aad8b0e0ce421447158e2a023a531c57d146524ae03183fb0cf624ac2318a63009201343e3879f01d2285c1f6842f0f85298e34683fb09822ae452e8ab1155a01cc5558177097a055c52a83a913a6076c00c492b92561eac1518a6292571a341fd84c1157224ac558c68d07f62674558896694c71a341fd84c1157209c44ce82e305820b3c1668ab1051a02840838a62953f023c0d787158dfa1e6438a495f8be229fa495caad1556018425e839d153d1d56039891f02ed1426306865480c70ae423b833d1256257c0318509104a20ac413882d10721f8c0748a6d127a16ac5068407081a19841f780270d2a172c3aa450988ee1424536c2bb0fc2206c0748a0d080e10340e2866105fa1a542df85cb14da205a284c4770a121ec43dd8ac98f3e24f40748a0d044a101c0e282430cc22ada4a8c0e91001142623b83fb0d1a25442844a6d8b3e151a4a8c3b9077622dc3f780e9080e103433083ed05fa1a5445385cb087a22bc2cf835a8a1312844a8850912ce0ba4171850d15920be417d8a6d1597081c1ae4ac9927a2b1e11282ae958b076c120495187be2542284c4a10a12142c174896712a3019454f406380c6208c1388950954f1b2c54849518546019c4a8810705c60b04146499f877a0ee428b406380c62ad2218c3350861018e34683fb00c60aec4cf84c3154d267e0958ac51572267a261c37506fa130a562c68d07f6018c22a8ab912ce2b0616083bd0772212428b8271051a0b8455dc1070289018e22a83df00c602f454f807300e211bc28b82e112a2052c066810292bf0ae4495833d08ee257c55d88251056208c41c87e301d225d4203840d0cc20fbc01386950a6e170c3aac5d10eaa0dca55dcac1158a11dc55d804700961f1c3e987ab12b21f2c2bc8a32958b1a341fd84c100e6019455c8177017a11c41ce84bc95831a341fd899d08ee0b04558896705a200f43dc87af0f8e1f4c3d5879f0fbe09c4145828d01d2283420686830d4e009c0da86950c7a18644c281ad14212ac634683fb098201cc55c817708e212f41d4891e92bf0ae4495895f104611dc15c8833107209c455a82c115620b441458831107e079434186a70d2a18542e58837139a20d24afc2b91256257c55ac2a305c525a6164873f8e7e023a381c7910e05257e4af8969008e257c34683fb098226744b480490f8e2ae40a184450f860b443ef84cd154925a634683fb133a19ec16f86db1525257e34683fb09822974048809500c601cc05e839d097a11c40bb80f301f2006415181d7037a26341208593125124ae23b895f12d22ad449580471582019455d4ac188ee257c4b48ab51256011c34683fb133a2b044b34ac3836a009c5084ac188ee25a455a80651255) (ReplayFast.packedGroup 6 0x1fa400c4809910200623d6c84300311e6e43680188f3321e400c4797901200623c8c87500311e1644480188f07209c00c477f90be00623bec86500311dd643180188e871eb400c43818702006217dc2fb00310bbe177801886ef0ddc00c42f985f2006239cc7430e711cb63a1872c8e471d0c39147138e861c4a387c7430e1d1bde3a186f686e71dfc1b9408f8efe023a002c77f00091d2e3bf874a8edb1dfc3be46e78f221b9a3a4c7910e910fe63cb83f88ed31e5c3c2471f8f2e1c7a385c7970e151d463cb87508ecf1e6c4c943838f360e0a3b2c79b0ed91cc63cd87308dfb1e6437e475d8f321dd2292c7830a490fe63b283f88e0b1da41fc47018ece0fe21b9c75d06e5023e382808e8dfb1bf404746eb8e02023a002c6eb00091b9e37380048b0b16145394a1994c229da508c0411421275e1db8ace92d70bdc50c496392d6258a49ac03f126926ee1518af0936b12ec4eb49b18b0e29fa124c5eb049126ae2b789b693470bec4d849818b3226024b8c2a712e107b602181ec83df010c0f743f985ea0fe2292c2f70a49188e1db862287a70ec41e9431185e20c42310c3b70c4118961db862489b30ed426c44d7876a135a189c2f106250c3e178830e80af00fc02b4055807e0152199c04506650cc60228330865f011419741198082046208bc041022d263e2c68a4c92870b7435d432585f20c92034c04700d10fa61dc83e887cf0ee41f343eb87720faa1f2c3b907c904a60248128824f0124093492984ba24a231ac3bf0c6907ee02581fa89db0ef4276432785f20c9a31bc3bf0c6d13be1de84ee89d70ef4275433b85f60cea19bc2fb066d18e61df863886730bec19c475784c2295a383c3bd13551bfe02489428dc318544d1441d8866229a1a6c6cb09be144a156c2ad069a0aec407434d94ba0ab457082bb100a29b413882bb055a2084576868315c21f841a6881b01d225d40e2880d100e1e84117867b0d1a107450d8407081a280c2df85d10b860fb41f782fd102e1c1c1b9854705d21d5c2c386db0f36206427887770c2a135c352441d84e22bb434180e912ea0aec40688070f42121434988150dc20b0c20e856b0ae615fc2bc88191016205c37f8813087a26d237fc11112c204dc09c8027151d1076161868304e2203440387a113762bbc40b860d0c221854351841d10321d5c2c3879b0dfe023c4c7880b14f228544094a7987da04442104a6d857620143f0834d103603a44ba81c5101219ec1fd8a910d9620542428a1714da103433083ed08c6202c17e8a031592204c1e588170b7e13ec2a384c715590d360748975038a09c415d873f10422bb41a68a1b081a16fc17e853714f2205a1a6c68304e2203440387a1090a205436c834d05d12b8655c82ad15c1287619a8a1c95c30aec402827105460b8c160896705160a3403081e5020e08245598140936b273456f8a728e071c0c0474709800a26d43844add8c1a1aea39fc6c91521107623f841c858f1cfc16342ad94ba0ab21a6c2c114120a2c5238ae10d4d0ab6156884904e20d343f7806301d221841d7897515ba22ac1de83b90a2a1b2c4618aed0db222dc0e2886507f61a3437082c105862bdc03c82af04422b9257bc8b70f6e0eec1d7837f06ea0efc117817b02fe092c0ab85bf0c020404014803715ee2bbc30a88b30b0e157a57bc3bb077215ac2bf835f11192b760e283bb10ca0ef450b866107da2b2445385bf0486092c11080790032055c0bc80cd086526ee4dd86650a5e27624c7c57f079e014c32380af14451b86074868304e22724145828d0d4e291c50481b50216095c30a81ef15c21c74206879b004e0e0e3708004855b0d3403183fb0706263c42182ac931f0fec031834d0706263c00a800d020205fc0bc807302aa2b72577c6410c7e2946059872894670164104498f94a2263a1c1caef12cd0d360318383069a2ae4424441d891e0dca1a6c3bd077228cc28885150db222dc22a888d0afe1b2c46186830882229c13888650546294417182c105160a3452386a703ca107430a820b041222cc2c3804f115e0c0c1a64a338cf61a344558a3305460bb417182d10db528ce242827110ca0a8c52882e305820a2c0f2820b0ad6166451988ae95eb0b2c1714af38c2a1a9a578c06113190e0e1c18ab495db0b14146818f148d2b9e111824295a7131c35d4ac9890a1a521c1c0630d1a259c0398a45159205ec07980f90706247a328c48514190e0e1518a6714aa07741768651073e00641c18600855b2b1c4c78aed00fa08f41c3815b0559263e5738ad3131d2bbe0398ac915db05fc0bd803502ae0402575c0270dbb00140ea86dd0f321c6a574c485150e285a4c7c98f02fe05ec120815b02ae16e4080838700520e7c05e4ae78486092c110807915cb0064571c15705612b8612b81b508fe123c26b87790eee1e5c3cd871f0eae0dcc30d81ee95bf041c0f2828e95bb028456dc21d055d2b6611082ae95af18ac2de4ad3847e0aba4c7c17b131e0902567c3730c421d5c3cd878c956703545594ac982f62b0e15582409583131c2144ab985960a841714a97853e0b92092c12505312a2e23786b694c70ea41d5824680c7018c52ec2cb0985286e34186949407172c34a493d80960124165829c92570e741d486588eab03a450644c3853e0b8a173c5f10a8d018e15c84c3153a))) (q (q (ReplayFast.packedGroup 6 0x199429c4c398a6e2d841f78408986f199c29d4c3588fa30ce26584fe986327c438086890cd530be1e584fa970314745c04c2d8b7e30ae23b869c985305ac0b78502937b11f426584fa92f325e416c89bc984f290c3a2830e984b18b42b04c2384a2140c27f80b303221baa610c1cb0dc9307e07789e2983b189c50a4c1b8c4e158260cc437085130462f881dd1362092c0198677074e0c924deca99182226f2284c5b50b4a142260bc0ab015a191a5ddc2d705c92a2e2378a8b17761aca60ac0210625304e26f86c70d65304631686b3033e1ad2607c0ad01521402606c5a50cb5302e032835e98131b5c1764c07854a1b5c3404c05865a1092601c111027606145044c01833a049a5ffc111065a108c334828e97fb121427f4bfb8cd2108a5fcc5cb0a712fde2b28bf583ca2aa25f9c99302f12fc62e58ac897df03041c14bed899e13244a34beb8b461a025f4c2190b692f9e30c8611128d2f960148035041d2f8e1e5857513312f860f2855897bf16740ee8213125e151c016806897bb172c4f64bdb8aea0cb41a74bd98ada18544fe46e18ada1b824ffc61513fd2f5e1988a4897ab197c34a4bd38c5a15a25e8c42f085206740668126979f2bcc32f8552979b0a5c16086aa8df31bf437c806c97970f2c2804bc58d122f125e4c3ed083d2c762e08b1c978f185457986ab0d122bba5e2c68b128d2f0e332855297831a2c3524a7f87a229fa5dfc111141219a42104bbd865610925ddc2d90c692ee63308b9a820b038c4f040ff81fe00240824bb7968e0afa5dac2670c692ece4898a10976306a409b4439887210a25d7c3ed07e2155c1c1874f065d2ea612e8ba8975b074c1404bab803e0a025d4c1c104592e9e21f8428974b0cbc3a889f0974704dc52c84fe9743198c3534b9f87e60fd44914b9d84ee09e41c14b9b899a1a92584c41f16121a925ccc40d161a0bfc4a34b978a7219942024b9581d2101a5c9c3d1035a26125c8c5b10cd52526323864107a20f1c4a44b8f91260cd446a4b8d87e210225c5c4c7148d2e260c1818f09fd2e1e1f8866a970b14bc3354b838a3a14e25c0c9f10a3e1b925bfc7a1100e251a5bec76716ae2c844a34b7b8bb62de61b9878a96ef0fbc2024b758c3a1a9a3adc6110d4d12563ad849496e7123c5b8c5d10d292dbe058864696db0ec41da84fa96d70bd4178840496d327243d44b6787620edc31f4b6580a604f25b1c60f0aa52c7e5878b1f0b9a1d9a084c0d9021204da5b0c5cd0b8214dc51586ed07e203642044b5f917e005c00680150fd12196451886495c317e45704b5d8bea17fc5ad45f98bda17e45adc8b7002e003400a801895c323c445785f3002e003457045fb8bea17ea5acc8390bda20d25abc2c5058628025aac1a516a7063409b4b518356140a57ec64715fa0f445004b3b967a2cea309c3830dca280430989f0969f11e427f4b4d8d821b4c4764b4b87620edc3224b49871a0e2c20645fb8bf623c25a3c0050e6d2d161d883b50a012d0e1c9840c96831b044604b3f878e120c27d4b3d880e0e442044b3b8dd21dc424b476b965a1bf4381876b0ef6135c1f68961080e0e4424b4b398da61b444734b3782da101a59acb2d09ad2cce17a82f108112cc636086d112092cbe33988f6965b0fbc233840696570fbc23c84cb08d91c26384811896531bf4500874507060fc4203840907220c4238ac185030e1aa20d8c71503612c9e1db83b50d492c9617a82f70cd52c8e30886a495fb191c32083c715f92c8630c86a6963f2c3c2a083090ecd2c762e689f096370b043534b1985820b8a58bc75306652c560058100962718543524b11819e0402587c5c10a3a14ea586c3ef08f2101a585c6110b821902432c00d10c929b60068a6c807f010401f813896130cac306855e960f041c09c4b059092005c00680150f4d2c0e0718487080d2c06181853c95ff11e42418a2a95fb18443b34afb86560d2257cc6eb0ea20cc22cac5950ca92bde33988f295e317d434e49a3801a268a577c4cb09a2251a576c3f10216032a572c82d107217cc539c00d14e52b8600a8790959f0fc42034aad8b9e27a2547c6ff085929fe1e3894694ef131c195842a94e7005400b878294db005c00a879690cb005c4324a578ef6135a526ca0914f20b0426386b69347005c00a87ac925b0ecc4968332932706540688128925301cc120492783ca0a3c083814303fe0512177c2ef0eea249a490c6d905d122265638014910b033c158488184e609d4372487d90d20ac243cc059017921d626584cd14561ba438086ed0a3e19aa438c96701420554159486d84e20a32434c1610701219600a87a290c70874110877d0141210e019807e904f290c372871b13e2175c0ea480985b2248200cc7d300311f1e3e388428fd31f6c41347bf8f3e1fa23d6c7d710111e9e3d587ac8f471efc434479b8f861e6a3ccc7cf0f311e5e3d187968f231f2c3c847858fbe1e123c1c7a70f051dfe3da877e90bf0eec4d143878f760e1a3bac7b90ee91d0e01e874285f7013417d42ef8f5e0bba3d8c04b12510cee1dd833a866f0eec19b433987760ce23bec7bb0ef90cce1d9833286630ecc198432f87660cba199c2f306650cc61798330865f0bcc19743878f620e1a00bc017070d00360068386802b00541c3401990fa0062421c8710031209e44280188fd3) (ReplayFast.packedGroup 6 0x73c4d54c63916e0dfc1ba88bf18c6349c3044d31877a0efc35d4d279a4e34ae2cc8a609a4f16fc36486d9118622ac34186771592228a631c8b7117e16fc1be837f06ea088411f8c6314c21b2436c88c311561a0c56488a30d2a0aec23b8d2a98c722fc45b85bf0c9e08fc63188c30d06349c34a4d2f84f2042c1474d2d8daa2982695cd2914d91076088841c9a5305ec0bf815701fa1df2693c47706fa0dfc1dc83bd06ea0ba428a82ab115605ec2468a6c9a4b22cc53ec58d14f9348e36984b30a29348633988ae9a3f1b046314d1d8cde23d268dc3cb0c7d346646480e90fed345e5ec8b1306562b0252cca590d5134565b580df0705344e07487fc9a2309c442b4c4398862b62687c247048216fc0e2853a9a1b09c45044c43844200440eb8929056a310c0cb80a09a1717fc2f580169a13172c2a04d07888e116419b4a5b86f6296a681cc37050130e60748bad18720a0267dc0d9159d18f634584cb0d4a18f427d4ced85a20aba4cac2cd056521c615282e484bf21c412f8cd510b233ec17486d510ae1eac156884b1a0601f403c899519da05e24cac07901ee05c44ca87a69a0705fc07e80f714aa1e9a67dc25f10e21eac424896700e605ec48f815b0bee1794582425f99f621c412f817f00ea05e468188590da233cc0ad8b049a0b1b546744ced82b633b4582425f84be2164681c2b9104534062be8cff860630f212fc8710da233cc34e85f3160a19d412f887d1526040267ec58d0c7133ee41187ab1092259c67a82b910b133e60ad817a99ef12142064cf58da20ba2679c5e30d3933c603c824a99bf1aa412c86a499b30b34675487199b221c466f884b00c6215c674c2a505d933664388cdf19d21eac42482b910460ba42f2822519b2259a438ccdf0f56212436a885700c6212c6748cf10572208c2f28225048e01cc4384cf199be1b5442b8063109633a404a87ab1092259c675c229055d337e42c86d1096612ec66f84a7160a19cc4288ceb038a073c4118243125e16ec32c86550b4a0f9a675c47710b212e44258ceb19df1b445494ced95c60abc11587a699d71d543f24ce9896e12945824cdf8752337a673c2050ca9339610e824099c7056c1584ce18b720aba66dc06f02fd097e368800b19b6097c34e86750ce611dc4118851039e212c3aa8a930fc9097e2f985e3160a056c12f82b099bf129c66ec5e31609336e36885f519aa01e465284a7048e08945824cd980e6091a66bc5ef0bc22d7a62cc5f70bca2d7a0bec15b02f9308e11285e50c4e16f25d7c15b08e91b8e15186e290eb2c9443a4ba585ea2eba5ccc2f317492bb606c8aec8c17012c02685628c07180c1bd860a90eb0ed443a4b2996662ca25becb2716f92d2e62c8b988ed70ed43b54949969625225d7c665175d184e1db861297bf0a945ef4bdd968a308a2bac57517b9324e1788c9295170e145454be7876e2f9a53fc3b114fd2fb61da8bec975703c45d5475f876a1d7a177c74305dd2bbe1da8aee974b0ed45d24c27853e0bb24bcc2f1184d1af635e8978973f0bd45cf4b7f901a2dfa626c587189927fe2b689fe95db09e4576487d801e21f24f6c57113d9321e2cf8c8698b70aa462d4c1d8b1228ba595c68b165524b6022892c95cb2d645724b5d8b1630725acc5eb16b917e62f385f88bf717ec5ac4cd58da22bc2539c82d14e5268e45d89a290870e9c421485f809a217a19dc04d06750ce6026833899a705fc0bc807902ae1e12662c8c3001a33125b1c3ef07e21bb43a98a2b065e2d8a668c0cd0291333e11282b4999b04445d84ccb879615d41a44cc98b3a1a02094c09300c204a40a44cc7860e074c29e4cc59186005c00a87849987146c2b8853a998317ac34e4cbf80e232f601580bc99770b3415a81bf045921f60b0801300120e1443e825f84be0ad265cc575065a2f0a65bc0b1015e190a5e1cbc3084532d60fc8caa996703a45104cb185960a5a657c2c10d5128ce0ed8a3292bb07e42c9895c974b13342658ba4995b164c2b04cab8b0e1592654c47713bd329e33688fc9873072c61c4337809a0cda092c2d3024a0282652c4bb0d39328e336889c9943073c2e78c6a993f01641094c478aea18546234c9d83e6158264dc6830d4d048e0918432960315c428d8b0099330f342804c9782ae05f2503c5710a36281a64ac3cd06a1324e18083071245324634186a498f30dec63c4c8f83b6084a646c66d11d5322e33688d0991319b442c4c8780be0c741af4c85866a285449f84289907077c1094c81873e0faa63fc68315e531f624284cd0d061a5427d863d173531ee2d38453180d31e61c284be98ef0e941944bcd899a1b8430a81e5179931d636a86cd120531ce36a88f884bf097c1164c718b9631aa637cb57140231b626886a898d7146c2b6853a98d319b43ff4c678b96286a632c6c50daa2412631c3bf077a1aca630c5b70c71317e5dc842098bb146c2b6855498b7169c033821298b30bd4178840a98af019410943578ac20d5c2b44c5581f6113c20a4c5381ca014409e4c5189ba1ada016c02d0651313e07780e10fe131360ef81d905f61592625c8f7113e279c4694a6d901e29b2624c6610d49311e19684cd0aa6197c3524c45917617cc2f189a28acf164c19a85669887097c13181c298830eec1de843295cf17945734c3f94261a5261ec4091877)) (q (ReplayFast.packedGroup 6 0x161c222833500ce27344bb836103e6046c20e4d238bfa17a44d14d218552111c3404d1f802a1efa08ec1450296047403080a09a37003400a80170f21342e5558bae99e303e407987ac99770b0430684c70d71317e2c885a7067126463658990869b10d4256834c8d7f1afc359485f8ad2217c2b04c4383961bb2620c6330ad1304e2f589a2980b18342bf8d1a9803118c2174bbb8d822eea53bc10714ed24ce49980a097bf129c25d89a296a30ebc478857d11310b762c98564853b0b7414e43af8afe15e444a437587f60dd41d74b378cea23f2552c58d184929f6339890a94a310f428b49b9801a005400b879a933f005400680170f8d25be1e984fa92cf005400b82f892631b24316896e9187005400b800d0f310c8625b8320917f18b460948bb802e1dfa459c5f307aa194a457c049009a10ba455c6731139229e0c6813a852b0b0414a48a3980210a2446c50308ce136204bc0971a15222604b8c42824b025c09246bd812e1af2006c0970019005604b801490c3025c4444017812e005a169c09705a50b7e04b82de9093025c552482d812e259a404c0971011028604b80a0901f20fc15c890a8fdf01f41208a63006a05fa190c0fd064210523ddcc4d139517ee2e08946817702ec1084575820e260a20ec31d05f10efe2fd883d0be2240a1dec8fd107a308c48143bb863210521dcc67311910e3627f838d0a010ebe468881f096e12945af43758972128c25a8a6c813f19c44684097813e22ec04b8d24813f025c45f809f1a3e230a062c3d116a1027e1ba80c5114e0b041658849013e21b2062c375018a0b2c42440c586ea031416083af1a1a1fba1d7c097117e0ef41dc8d23101e1b4c4cf8a7d089a11dc2ba40c5818a0dd416083bb077e22ac4dc88b30596212455481e50ad10dfe39c82be86eb2ad41ba837f0dfe0ac21bfc37f07760efc1d7856911650ebe1ba88611186107442487ef018a15cc30a893103d631044538cb9075e22ac2668c5e875f0dd442488611186025c45f83af07720ef4691880f10da03841628975027204dc054801f126915d653288a2883b1fbc42483bb077a107221cc6ed0ea50dfe1ba8ab503ca21243f7837f1472229a1bfc2b107760ef437f843286eb031404b88bf1a62230c14f89f9116618541ba81e518ba34821bac29f052d027e0838c40812f025c43088c2812f025c52888a2812f19dc062863b012e1a7c34685750db622ec3dd837f07720ef41ba88af0c02172c50d82b9057611dc416880f0a220ab445184350892229c44684391166294c6948079013e03dc5274a7d87720ef428a4a51812e22ec3dd82b9055a20b2421c5c316f915d62ba8c27109115d62ba88a71526210a4ffc2c514a1210e14183bb077a10cc08386ff12fe21b22baca93184e1fbc4248111154221b221cc0c50c2a025c45d85730d060cb465c855915e6041c0f2828905822124091c29f0529025e59b80971156048c4538c7b111a29f4062866f13fe22ba04bc0c514fa1a0c30a80971736229a04bc3bb077a10a41dd83bd0872228c53e80c5012e111c221888d0aea22bc2ce8ba70b7e174c41681dd17be151c421824a974f121450d4a7d87760efc53e88b2966f230c1df83bd0d8a1aca53ec5910abd29860348208916f0cb420f48638cde1802430c3bd077e0b4435d416f99760ac20b5c16f02d613fa3bec16b166d0df63308b128403147c0dd412387760ef45d340c5916e03141df83b904021b542d18652818b0efc1dc8201116e195c2b588bb040222dc1dc83bf0b3216342d288af1166223432c86c90db21b4446188ab117e146c1be837f06ea34ac45180c50572331c416877d057629b4091809f0f6f076c678412386ea0df41bf82bb14da146c43087b7075e02fc0ab80d3020e048c14081cb07061b94373886308f6122461884cd1809218e34187b7075e286c2eb85c710ea291c66f84ff09f606140588a0082471a0c1dd83bd04e2212414f812314c2229a3bec37d06fe0dd413e809f01ee0aec536427d83b600bc125409f8f76027c04b877d10c6075c12140c5818a1a4c13f8cc2818b1a0c28d88610f6e0ebc50d85d70b8e331c13e827f0cd625cc0628875148e337c27f84fb030a02c419f8a7d16ae155c0f483829a57121418189df04fe25ca631c41b0aad29f63db83af058d298658c898a94830c0c2a04201916e080445d85a31a59193e52082ae840322dc6318a6106fa2d6462c82010be222bc53e88b30b7e0dfc1ba89ab038a090415d8a6d00f20ad40ab81c30ef9080645b864f184e08040f2884915520b04172464f83ca297442485bf116e0df45308b5918b217c445786c911861a0c34a86d91156121423d837506fe0aec536864f18c609c4554828f05820b0c15981571a6a147433580c91a6e34cc38281111a5534de1dd83b9135614ec29f88b30afa0bf4529888d06be017c3be4d3586ea0df41bf88b714c22d6462c85f1115e16fc15d8a6d18c60acc0ab82710d061a54244848508f621843db83af145634cc4d582811166275c0608a530d4a1df400d88749a6721843db81cb03a61bb40858d2b956a1fba530c8b714c220b436882b9117d298641688b706fe0ee41ba83bf1a56196c45786090b1a34cc459420184022982692c66d117d318e45b837d06fe318c5ac8ae515c22ea46928d339a4e19b445d4d278b7e) (ReplayFast.packedGroup 6 0xe5635f8bb518a10306307852080db25d40128271056e01b41358269018207bc554828f17de2d5a060c71d0e420e0c04780c1058a21b2036c23b0c82191c1ca8619014e01b437c86fb058a1c7c0f789169c8720b46704e41844a091a35fc4dd0d7d34262bc8d089c7f038c666422b84560aba71ec379070a181271dc379070a182271cc3ed1ae2134c4f889230ea2044c19884229ae30fb44d4841f022635c271bc421083e04541504e358d4a1aac1288bc49b7316646dc499d860615f44ad80df01e2386c4ce4e338f3215bc3c84e31831e21b2453c185114d17be2f7865c9c5f044446f417d894a05f2716c5cb1191304e2ff8c12863316940ee831905cd38ae263842497a707e45e94a0b94162f2a714c5a71051389e3388810999712945ad42f385e60bc442e8ccb10ed389625b84a5133d388e338882e9c4319c44254c2183a6308270fc1cb1b21387600f80569c37120c23c84031c0d35a602684330f852b965ac8ae50bc620e202cc0e91ad100ee02c81db0075347668e8af78cda2bda68ecd1d120d322664488569273038c49c4097905217fc04b4e1987c2270270bc1cf13d1365e2418d968bf317e457085e311e1139e27386b694a31b1c1ee84df14a115562b985549c2b0ecc1da8bc89c2716ec13086349c230fbc2034e0f903e12c44754e0d873e21e2705c3b51c112d4e0c28b528f8322943e04d239a4620ea704c3b3179222924a5c473129521ae008822701411f0643587c1128d375e2dd8ba88317039c0c5421b8d0e11fc6eb420184360802593cb270d0622f2703cb810a79070e0f881c29c0b056c0bc4e038d26103264bcc9700fa35e23b5c6a70d52095c3b54dbb874e36ea700c8890f3137be18b8dee973b2e743354b7788fe2dda6ffc3031bfb15f4520827f187937ee00780070f7d37e6145828d03d607a45084df79556268a5dfc4cd177d37d641b88891af21e62063c0d7018e04da6f9c5b9056937c637f84749bdf17bc2a345218a42154a5fdc11117f537b607e817e9bd703dc07e87c69acf0c9c20a4bfb97f628225d0c3f308410a460888ba11ace0a4201cc03905f137a60e3892299bb17cc66e4de781ee03f43df4de5896e12946bc4de38aee15bc44a4045808a010c2ab4de18bae14e26efc1570556040401a89289bbb0bc417b88730af214f26edc1570f312e865d08a089bb32b8c3cc4dcf83061c54331828c861733c46e7418b861610320c4c18b031226841464dd787de11b2205c3090b9a102a5b1c3ed16c534560788d14948315f45204a1d8b262872669c39d073e1a723b1cb6d0ec52cee3418b3a87930edc1e44b7987622de25c0c2f717012be64448cd2943b111450e42a1808a2be208fc2a1023d0efe29383be98b317d462c4cd78bda335a193c3a7064d37562bc8dd38ce61fda6e8cb9d05192cee344868b0cc22cea6e4c8891b91373e0bf80790f5935a661c8c3c8edb1db40f748bb802a003445d40979052025c6b44dcd895e17fc34e4dcb8bfe2c126e4c17902fe055c03c80189b8f0bc417b85389b8b055c0bc84a1096235e2537c05d14dd07d62d28c3b03ea082a61dc5a518ae0282205cc3b0815370e030814a9b8315c457b4dbf85e60bdc2a948b787da22da6dec027081936ee01983249a9307846a44db98be219723b6c76d0e412cee59d8a129b6f255c09e80211b6136d6130863892df17cc34e47638dde2bbc3b1896e9b6709542aa4db1881a140c09e80ad16920d1c1e980570dee1d8a6d7c733057d24960e589249b5b0c344404dab878e184a6d4cc0f0275369e44083f90cd536960f28da3809e08326d0c0e912e9367e087886c9b3b1b943b784969b3717ac6ccc225048533e62538cf89b2f0c242064d9589060f1c2814d93961a248a6c8c3830de6015a4eec9dd0a8d363e34584cb0d51363617a82f110ce27643f34d6b872235aa5e7c615179d362e0eb81f3041926b62be89ac9b131bb43824d8782b6129c23a49fd8ade27f26c2c1b503dd360e0788bac971b037c5c64d81876e0ed43554d7f899a30ba52cca5910d92c9644186831649058e15781630569275e3398834879329fc31089d70f2a0f243774b79871e2de26bec31d0a8d357e30a8d5e959f1aac354868b17cd065e06f8ace82c7065c0b14d7b8bc621926bcc157199e00526bbc24f04a62e841454d7592c600e41b04b7996f217726b9c04100860a42193c033064d35c621c83309adf1a0c5b98be69adb0c244f78d6b872e15026b4c5eb002a00343bf4d55815e35526b3c60d03ca158a6b2c835060620a26b1c66b0d4215526b0c30312e5357e2aa865f16250df61be84209abb19cc4714d5b8632167c1b04d59831a10826abc15502ed35560598500969f132c5a74d53920a328441f4d4f81f2353a6a8c3830e3a07b26a7c0f30f8d353633a88ca9a97041c4d44d498be2092a6a3c2f305ea21ac266841e9a8b2e6c2a7866a9a87133c2124d418976331269fc041008a109254dc00f02ae2a6c0504d3d890e299264cc1ab19311dce3b9879509320dc43104d3b82a2032a69cc4cd17912be61d98af89a6f01e43d14d3381f634ca4cec303133a277a69ac1f90b1a1592699c0f301f21e8a698c1cb070534b633988fc9a3f003400b8d1e9a5719d44674d2980c2052208fc11f130534962c6865497bf20ec2fb85e5134527365ef881c883b)))) (q (q (q (ReplayFast.packedGroup 6 0x255c18689e7112e27dc46c840b161a284c0cb88b110ee1f345ee87f9088a29a40d181ab16aa2f9c27b86450d4e18fc12885fa94d3078447c88b110ee1f3428184ff07a2131c2688be70d4e34c4534885297bb03bc24384070cd2284c0cb81a90eaa0e9c6108b0b0c222f743534c99879626f46bf84cd0916140464c81a317ce38d432247598eb2391a08fc11f11f9329e15688368eb334b41c9c7cf023f0ab472a410980ce0a8c1094089994e23ec0f081090112243472688cb0f9e19cc15688fc8213042447f8e4d194e23ec46580890f9e0ab454886c111f9042672688cb194e03540f088f9161a022445888770f9a04241c98d950eb2047c2818487103234b44778a5d10a609c47288e010ff1394609e8c390c8e18fc0558be6964722c443b87cd161e256c4f8830d11020a0208fce4d0112329c0f088f9119604241c987591b2a2c8c26688d901aa2c3443b87cd07a213cc5f38a13081a065c08f86a69c9f3084587411f91fa08bc46580d5116221dc3e6867311de0c346988853023e393a698c9751a622d5a727c8cb10ee1f343fc80ff0eaa0594561cc211b5d1d6646581e111f23654278869f01aa2c3443b87cd0d1a121461f89850db639743ac8ac3138e214a1c9ce4d1196329c47d80890f9e0ab472688cb164613d41c987550352065c044822f10ee1f3447e8673057e23bc57ecc210e650e4e04487f91cb6393446580d5164613d42068a1302122c3404481ab045e078447c88b110ee1f3455a82c10d4e18645f3872907262bf2591c1091c9a232c06a81e111f22c3404488b110ee1f3459f8b2316aa06b43fc8e0103562062725c2c115692d565f386a51c6a284c27c86449647078447c8e4d11962cfc08480d5161a22c443b87cd0a020f445678be70d4a2f141618a5d10a5042672688cb194e23ec06a81e111f22c3404488b110ee1f3c3e684d1167e2c8c40c8e010ff20ab40d28b5511fa042435489a10ce61a2414088ef175730844f84b23890e392a044ce4d1196078447c80d5116221dc3e688371ca2397c58682b911fa1b0447f8e4f1cc22eac3fc8e5909a22cfc04487670d122c8a044c0890e9e1c741988d3911b2047c4298975058a071c731c1ef155139663e688771162078447c8bab0ff239845868e591cc6133446c811f10a625d473381cf038e073430c8b2897572c345d58e591cc6399c30c8be715fa120c7324e678c7e19042798e6584662832731cb3f1bd139660428e589bd32f9c71a864097572c340d284d116aa365409e81090d5226843448281175637a2730c1e111f22c3445888770f9a0f2c323863f1cc609a413587f91cc206942688bca9c9f173c7274e6383c223e41e58b0d116221dc3e686470c7e09a413582a31cc213445e5818505c60b2c6e788529cc318445a5848317cd397e65388fb03c2243441b82b91a59394641b80d505da0a7c42989750572073c7284e5984d62bf2653cca71c9a397c07f8e590f9e0ae441b8ac302f601cc03c882d15c60402561c0ff019e05c4080803515860ba272fcca71cbb0ae415d88371cb72064700c0f301f2380272cce4d11961b3447e86c50cde23fc34181e111f22fc44774e4d9c9a20dc33a8e57857223f2726ce4d10322cde15d8b3693070a7c4c14e4d81fa03dc7004ddb9112379425b84a50f32230c03c8e40990722240bc8ded1bb524ce41685211265318641689328b430a9c2d041e18f9e320c0f0889705d21cfc630882c9a9303a44ef41e19906341447d81e10afa22c443b87cd15261fe472688191a92232c0748303133a277c67f8b8d047230842428dae9a9319d46a488fd1cab0ae441b4e4d99062a4c3fc81e1057604146eccd4d11f935264448d490f32055c07b8db59bca05e26a4c7b71bda17dc2f284a51185320e36488ff0da223f434186d511f60aec15c8819106e222464187990f6e16fc2fb85e51592230c46584a51bd9320e15c8837057620643e78ae3059a0b3c1568a9b01ee232a630c3e1012a169432d8c611c3107860f088ee98e7016c64141e19a5a1f3c15d82b9103220dc4448d4903c216560398079105a37620f0c7cf0be2222431d8e410496091c0f08db50f32055c0bb80f711960ab447d8c730b29352641b888905a22b8c7268d490f31394e33688fa9ca323f4727c67311dd393641b87cf00f201cc03e8df505be338a5bac68708f61a52421cced05a216ec35c47598d060f4442147458b7e1a5450d87450eb223fa502c5bf14352646087813716a6061c48841a1821e068409b475d85a226423a2c68305a223fa1a3c48701c604f409b8957161a284c27f8a05068e02b4087802107160c443a2875d0dfa1b7c26c82c316e9392e0d184fe940b121c5024e49861a1b926e2c8fd05720aec41b8819095a22246f6879901ee37126f6c0791bd9391e33b88ca9c8b172c2bd85388b5f16bc3354d9397aa14ea6bec0670b26083a1d3c57901d21d540e981cb00b20c240cb8d928653167c6be403380660e9c1944de1823610ba2d0c5a112f92e7e1fa83f3173e324c6f04117851e0a2c0c6811695972b2c1ad496786360c544b34ccd80a606b409d4cbb9552043c164491b890a246a628c0e119992fbe07489e2976b04445fd8bc31976109256dc4cd14f1245e34285c70d291bee1578e130d691be61f0865a8d7f22243f1460f899a1092290c2cd15b5) (ReplayFast.packedGroup 6 0x3c3e382711a1a0a3c12a8583063e00ac0f48c5108560fd41648191034a13fa164c7af0f7200f44b482c9035a1cf409b813b003a1b92215c4a3022209c414781e91a1a09540268047122a108419684cf09921ed42158d5b0f961eae0728bac863f0044003800f0f8e1a5c6fd83150b061e142518d0d022209c4147825505821ebc3dc803d0f5618b43e9831f0cc2108426384cf09921adc36087db0d0a25a453f81ad0a050c7e0088007001e1f1c34b8dfb062a160c3c284170122026c04c879912a6128c68682c10f5618b43e9804d009631043e684eb070e1adc36087db05761a543cb85cb096e1f2c18f84148f9b0044003800f0cea1f6c15d8ce30f2d1eae026804b0ad1160e2518d0d022209c414782550f5e00f4266860f058a250427d8421035a19841f98b9b0c1a15443e783c90542182c308833f135a1f4c2c187ca8f33004434b8dfb062a1d6607489f6862b004434b8dfb000e003c3e388af0f86128c3ac80d5022211dc04d809901221ebc3dc803d0022001c00780e912a619d433b84150fb61f2c17e82711a1a038407280d7091211ec15c8b81051e0b043cb878319c60abc1128387062a1ed42be8e070a7206d42e388268eb3128c04d809901221ee401e811113221d5c09c813712a602a427a8421122219a41fa828f04aa1bac25187af007a19dc3e58c2112e91d5e53c811113d51cee08781a5026d1a5e02380490bf70a8c0a445e78cde1f2a251c93d0f5510ae024804b0022001c0078785053a1eac3d7803d05921cf439d86e50e22035c0858d3a87271ee401e86830c2a2bcc31f89ff0c810d36026804914121f0c21a834d08562e2c3ef406d8122001c3698dcd0d3a092c259807e805701b401588e5094623f46e288cb072623ec1538c08894700ac47286d3152601b207ac6b50d6e03d43ab82ae81eb004c4a582b080db03d403688cb0056371447240f59a9a01b607a88fd00da23ec3e78ca701ea395a0f0c0e90606380c68040f58ce607843fc80e901ea23bc25185e719aa20dc0e7897514d1179e477802b11ca1fe4369806d11f603a407a88b110ee1f3447c890d0d3a16fc6818c3d03a6072c0e783090a5e20dc14f8dcd10a6230c1388465072a23fc25a811f1426065c58586111c9e165635382510b6a1c9c10c44b587fa19ac3448b3b124605a457644a391de078401588e50ff21b4c03688fb01d2128c34e85bf0bd6340c0e7883689471b4c679890c83c300ac47287f901d222c443b87cd08ee12bc24f88c30b5619cc477811f941a1034708819703a6249207ac02b11ca03d46e2867501eb01b447d802b11ca1f3c46582ed0da6047a044c52f07fa19aa036cce900561b5c472402b8bce1fe4044806d11fa0aec15c8e5d103220dc444859502ee355c23881570f3200ac1d488c3044a2b12015c7cf0b2a02242788ddb048e092c25e821d00560e7405e80a080db022423b806d097612d41d583a91032232c15b80ef106e28340e2824a80db179c3fc808908ee1f3c0368165056e20dc07a88c308e2128c4e388cb01de28340e282a305da1a6412187b104122ad4030882c81eb02242788c79044a17ac1518d9b048e00c40eb8a2d0f32018407a814101a2333a036c0891032129c46181e111f219b447d8089103222c443b87cd0bf620dc34b817302ea271c538885311b223fc3ac82b3042a19cc477890d039e173c2a0853b0a3e01b23acc9c710a61f3c160882d10da01bc08380d30f311a5e40c85fb106e022425c88cb0cda23ec23b81e1032e236447f86730d2d1d16054834e8d2f078447c88b10f9a23bc48681cf0b9e14ec522854101aa03c418481771702053459545fb8bd6165472045e78bce022434b808911fa0aec15c8819106e16542fd83a90e8a232c25288c31bea16e45624745811217ec1d488fd03c213c41fd806314b6218c47d45fb811223f415c8837057620642f38ddb1196018c47d86c50cde23fc044847703c226d447c45e7811233a447d85e70bf623f415d82b900c6206441b8ddb119517ee04484770cea232c3aa81c50bf612ec1d58819056e092c41b45fb811211dc33a88cb0eaa09ec0f088f9116221dc3e6867311de24341d385ab0eb2230c40c8a8b0bf623fa2f3c0890752179c4618ce911f61d1447e82bb00c6206425288ca8e8b1a6c04445e78b7e33a447d808908ee07843a288fd146217ac2f3883711de24340e78d0294d30a7c4294a3181c203a446584b910311d6604484bb094e230c2d584b9119611dc0f088f9116221dc3e6867311de19b447d875504f60e9a044c75911fa022415d82b9103220dc2ca817e936b319c477459591121f3c2ca47599ca61d644658a69103202244da82b9190620da4dacdd90eb31d6447781e1121a23e451889b5148a29a440c88fd038a1d6447781cf106e27ec0448b230bd638144614b2394d220643e7892f126529160f088f9161a256c1848b22936b078447c875911de243451888fd14d220644da808911621f3c3e680df01e205e40a68b2b04fe100470d840506122e0429d85cf106e29144994a31890a172c5188b36936b23fc0f0875914d2206404487cf0d8226d434e8b55106e291416f82e896ab08bc30282d119c12cde24285cb187d29a60f08759121a23bc15d88fd166e232c2fd88ff11b31b0416886fa912f1bac72789468bf703bc24381e111f2)) (q (ReplayFast.packedGroup 6 0xcb43c286c5028501ae00e87d70b3a00f2023c06b0fa500f60258047003a00f43eb4143828600ac5da84a2828700743eb804d009616442b24049803a1f5c024843f115d012600e87d70f8619c400e87d70022001c00787a30092114c22b87b51bf603a44f185e68093004400780070f4600743eb8047009225c463d8c071bf61ed42ce8bef0f9501b616886b480d700743eb85a30096011c01ec2a5042100762518271003a13c4048804b008e1ebc3dc803d0022001c00782ef0f2e050c15d82b712ea1f6c3c181c50da619cc6e687cb00fe074c0e58249070e01ac1068465093e37ec036856b19aa16fc33a87d30f4633fc61e87b5061214bc2c9802b072a2d8c3ef84b517290bbe2518271003a026c04c8091009a012c0088007001e0bbc4a986750fb60ae43c183151bf60d3416082e912421b2c3e987df058619dc15787cb044a172c2bc86370ad20e4c0154315889a03ec18a42ef89460bbc06a8975038a0fec007800700d60402177c01d09460044003800f063e03a44ba81c505de1b4c1cc87da87d311fc70842ef89460c7c0748975038a00740088007001e0bbc1ccc063057205e40bf8783029a056c03e8aed070e089412185ab0f5e1ee401e85bf0bd230fc3e5848f08fe2eaa177c1650946024400387db09661a740bc817f075a05340408aed05dd0c7e0238049063d0d5e369869c8287035404d80990122011c02480ef01c2254c3cf844d02850c7e285879e862b011c024814285bb0f3c31f42c987420fa20eac0d512ea0714104401d803a128c023804903aa07144ba80d50a15075600e806b8096011c4aa401d894609c400e80111bf60b24003800f0f8e19ec03581d50f46118c19e82dc85df1f6c3d7803d045e19cc15f8afd0f950b762518a2301d225d400f813702161ebc01e82dd098e2ff460787db0ce6387c3e542dd809235a20eac67503aa01ac003800f00221f1c3ed82bb0f2e00743e182c9086e1ed415c878305ba0bbc18f83570fa617dc18a838686af01340248a0a863f1ed40088007001e1f1c02485e50fa62f2c2638d6885df0044003800f0f8e00743e182c9086e1ed416e82ef062b02445d784c709c6212467142ef93a6090c112838685bb11dc25284b713ea0e1c3e985e51b31075603580111bf600743e182c9086e1ed42518c53000e003c3e381c512ea035c33a87db0f7200f40248d690cee131c3e584ff071a15f423d8693170214ea035c0111bf601ac0968007001e1f1c0d48797035a128c164867b0096011c4ba81c503aa1e8c231810105ba083425187af0f72164c2cf802b0f96360c6fc42dd8582004400e8007001e1f1c16e82e90096011c0088007001e1b2436087d30fb62cdc15c87cb12b21e0a16ec09900920c7c6b441d5803a1f0c0268049086600743e182c9086e1ed425180111bf601ac0968975038a04c40858007001e1f1c0d48797034a06b4025804703aa08342518aa9036a1ebc3dc803d0ad60b743e58bad1bf21bb43e787530b1a0ccc4e787d285bb15ac251804d00961ebc3dc8cab005637e401383510b320f2c3e941d5859200743e184a30022001c00781d505861e1433a84e30fb60ae43c18ced044a0e1c25b807d082605fa0eac2c105de1c1c158406b800e003c00887c71bf606a43cb81a5035a00743e184a3059219ec04d8099009a1ebc3dc803d00920a3414782c104aa1c0c37e808f0e6a1c6c39082dd0f6a118c18a813300a225d40da8d8505de1f7c21984c7063e1c1c276840f05660e14232817b045a01ac11782bf03aa324430d89470786122418085d707310bbe3dc803d05dd0c560088007001e1f1c6fd84a3051a0a3c00e82550f8606a43cb81a5035a026402687b9007a012409c80d508660c7c177c69f12d10b760088007001e1f1c6fd81ad034a095400e87c305920cf421b87a30f7200f437e86f10e061c642518a3d027238744ba401d8022001c00784a30f8e37ec33d82c9082e118418a845d02220bbc210801d027606b426784a302220b741ab842b051d0d5e13884a285bb3434251401d8022128c6fd8d0d0cf60b2420b8461003a1f3c026804b05b900760088007001e1f1c2518dfb022219ec164841708c211741778421099e131c48a83150f0a0d5c00e8a2905820cf43dc82550aa224d405580ad0c8a1f4c2d28411009a011c1af86b70c9a1aea1abc4a30a9a28a2177c4a30022001c00787c7062a1e14088866914120a3c16082ef098e133c20c842b035a04ec05580ad06ae00ac39186771c651c8e56e8bc286af0b24026804b06ae32ac306862d0f961f4c305c5790c8910ae3dc8255007a25a2177c4a30cd22824088828f04aa0fcc1fa86650022001c00787c7062a1e1419e8425085607a42c1860b05de00740728138803b128c00e801f12e9182e3d7803d16a6229c00e8d908b0706b46d4442b84aa0cf4164804d00961ebc3dc87cf06621d4c3a8872306ae18b43e981ef195606d43e58579163a14ea1abc04b06ad0c562518111099a183c21086690cc20a3c5cd85510c1a1f3c2c9860a85930b2406a84a300221a5c6fd87b9007a09c418a869f115e1f0c08889911a1a0a3c09c813704aa02a44b44315862a004434b8dfb000e003c3e387df0b0610aa164c2c9085722bc3e1431f8e0e13b423781788593024404d80990f32254c00886971bf6128c0888315000e) (ReplayFast.packedGroup 6 0x2ea415a42158f360ac208fc7c510de22a44ba81c50ce6238c0e7883319aa17d423b8243023e103450982150a3a0c0c29b850911250a5e2b5856f0c4d0166646862d0ab6231c47588e7052e2a4442788e911da1f1443788a900b235745ca866501d2284c0cb897504e215e40e78c390396047c61086110b2a2c2a02cc0e912ea09c43e2886f115211dc34e867311c615e40e78d830396016441983090a5e17ac2ff84b508ca267a14bc8e70ab60a5c16b8a96852f0a5c476462d8ab62a4c3fa455b91d62ce45a6855b109e0a5e14f88eb05960a5c47287ce8ab7193c3fa88c701d223ac59c8b4d04e225d42ad804f0272288c087811102161cf43b682c305122364074873d12ea1f14454862d0d4a2cd43bd8703196e069c11c88d48c5b03a44ba88eb0f8a21bc454860d0c2218b446a867302da047c471462d81d225d40e7823911c623ec2b1862d0725235647587c510de0afc33987331842238a3b6caf30d4e1aa41458619166a06d43b6473d90de22a4330877d1675156e646864f04e20a0c475873d03ca0a2c160855b09460aba2adc64f0fea09c464688e9118e0794147811111aa042c083828b11d62ce45a687c510de22a42ad88fd11f223ea47ec0e912ea07141388b390da21f1443788a9112618b433988e30af2360c02c81cf1a620bf441980a306be32041f583a1049523ee64688e911d637fc6ae455b8abe156c600473d918e1fd407488e912ea07141388b39169a1f1443788a9041a1cf42b1855f11c6224c61c8d008e7b15ac46387f501d225d413887c510de22a430a867f0e7a23e661c8d5c8e7b18542b582710f8a21bc45486410c7e02cc33988e30a36360c4898df9058a1ca233fc23904661902327c73d1572213c33f884f04e20794251864e91df041c43648e583ca23663708d5c808f18542b9832d17c2011a39ec2a30e7a07940fc884f16322aa239ec73d109e19fe46c82a30412018433f48d9854607144ba80d51197230c08386e30cfd230e58c886c8e7b0a8c65846318886345c2a6873c8c072e340788b808b73014c51342279112006407b8dc88387089c0e1416385c20abc05e886a80df18c433a806f120616e433b86030c020de41d483ad00260064461817b02f9004e00982211112058a34bc2bb0572206c44488388b7319d44818df30b720e1434b88c382ae05f234bc9030032058c44486968e1311dc50d406f8e1201bc33a85bf1206230c48286830012232c46c84770d29236666d88a691970e140b148c381fa05f615d881a80df1c2433a82af0f361ae440d80fd00de336c0be83a916b51c2633a8708917f299c458c79b15691c262dc870911620ea466548b181fa16e466d879b19c627545ad467f8f360b8a318c2d10cfe2a443608ced0c620ac2003c007126522be0038c60914f001c72148a3800e259a01cc007007121a60038c3a83eb001c0fa441d800e107208ec0070239049600381248c67001c319482d800e21a217cc00705f10e0600383808faf001c4b647bf800e24621bbc00706ed0ab600382ac85a7001c16942df800e0b7a3cdc007105915a600385688143001c05046318b720b443848ae319c605545ad83a90f36006444486308f37001c07e8cdb01420874318470990361ae615d89028cff0b4434f867f12023194438467f800e233433f8903055a240c34bc2b9107119fe16886c105d118c633b860288a319cc47842959c5a233212fc007073a0ea403c81550fde092c10e8cbf0141026e02087088133201412f88548123134438a84fe80d703845d8404b82221e6a024c5a507c2302a023c32d0aee185465c8107052a2f3a01ec8a3085d0076616840c802318c416c86b8801f12142e58a871235001e00780070022007402487c7008e012c01e85a70efe02443df809900d622bc3cd4099803a19fc01e40918022001c00780490f8e011c00e803d0b4e1dfc1e5804b0b3a1e442b5809b0132024434b844708a21e6c4a9832d009b0c0c1a4404b803a013402585610729007600e87d68a93152470946fb8a921bea015ccad005521de6be802a90bf2a940154853984a00aa179c54905e520de5e9802a9033270c0154291852200aa404cc9d00551fe665a802a8fbf362c01547db9a6a00aa20ec41d00551f4e4a2802a8f9f27e401547cd9a4a00aa3e5c8bf00551f0e498802a8f77287401547b990be00aa218c43100551ed63dd802a8f63257401547af984600aa3cfc99700551e66529802a8e7b321401545678ace00aa391ccab00551c6e626802a8e333044015470797ee00aa35eca15005519365ae802a8c73306c0154635983a00aa319c6bd005518be584802a8c5b2e3c0154627956200aa2f3c98f005516a64d8802a8b272a6401545858b0a00aa2c8ca2f0055163e4e5802a8b1b25dc01541f783ee00aa2aec55d0055156e2ad802a83e707cc0154335866a00aa2c5c62f00551626319802a8b0f189c01541f983f200aa2b4c549101115962c6802a8ac7161c01545618b2200aa2afc593005515362c7802a8a17162c01544a38a921ec2215c5490c6907ee2a481fa882315a4015440f8ac600aa1ccc56100550e562b2802a8727157c01543878a9224321a6c62d00550cee2a4833a8673152431c431f8a9216a218ac54906710bbe48e802a82871624015406b80d61f2c2bd801d0fae0044003800f188e))) (q (q (ReplayFast.packedGroup 6 0x25a2406c04d16951fe60268bb28fdb01345b041b1809a06c23e1c04d16511f060268b568eeb01344a34767809a2dea24ac04d09291c0e0268b1e86e701341b946df809a1b7a374c04d0dd11bf602687668ddf013451546eb809a1bba361c04d0e0518d60268a00811f01340474617809a1bf22c9c04d13e1164602686ea891b013441343b7809a25aa1dac04d14210ece0268934876303a4140436f9a26233a1b6c7f903f227cc19b43678da623ea1a9c3cb0c2a2f8c11a864482e305c401783ad020221f46f98014853b01cc3cd408d8c2e09a4322404d90c60132045c3df00b1021e19a843d06b5013648a836f06da0d9c046808b010e01343e08335053a10f447188c109be10a2026c04d1c2a228214ec6c3117a013446c88a0809b013445488b8809b19dc456804d0c6a22d2026c3b310c60134445850b0636164c36188bd076a0edc1d88c9109f62304246834d0b22214c42787c3053a203435e835303ca1dd4423828f114a03dc08889270fd90ece48a83b30fda23fc5b68592876719dc4568635116a218c47188c1076a0ecc285834d0d7a229421281110f86211a47fc5930d8622f423b848d18aa20322c9c59311c62304363890c8c6b1b0c45e83b7076218d2471c6c3164d164e361804d10c623fc44588b507ba164c47148a387ba112426d83350c9a228c1ad4915809a222a486c8b511ff1b0c45e83b7076219dc33888ad117218d62e5863491fb0cd460c48fb895e1a7247cc3dd0cb923b60f9835691d7115428c48e996ce37a21a3c1a9068d23560c28a9e918f01344ce486f830a373a424c2df109120de0218d509057173c70b47cb8b4a1f1239ec2a31b851b6e222873c80231b2400845a18daa168228bc59912bd13c627886da88b713c422d446389e2118a22ec4f108b912fe27884be897b13c425e446189e211821f3c4f107cd0fae27883ea87cb13c41f244ed89e213b2275c4f109d5130627884c080b3145c02c45118a22016228ac51500b1144e28980588a1f143c02c45198a32016226dc4db00b112862508058893f127c02c449d893a016221ac43500b111062208058887b10f402c445588aa0162286c50d00b10f661ec805887c70f8c02c43df87be01621eec3dd00b11416282805889c3138402c45078a0e016226ec4dd00b1137e26f805887af0f5c02c44a989520162258c4b100b112be25780588d8f1b1c02c44ad895a0162259c4b300b11b6636c8058889b113402c44ab8956016222bc45700b11b3e36780588daf1b5c02c46cb8d96016221fc43f00b1112e22580588da71b4c02c4449889201623aec58713891b0e33987cb0fda013444588630eba1b0c02c88a9117222b443183b5076e0ec42bc84fb168a18fc23b81a90b7e173c406882b0a4222bc3db879900e61dd40bf80cf02f51f2e5498b411c9636023aec8b50c6620dc46046c3809a222c1da83b30d8610f422488a517922282361c04d11161b4c431855f05d21e6c03283df017a0d944a784ab006518d62bc863e86af0cd41ca404d86ae22840268059076a382431a8b270eba230231ac357114222a445c83b1076618d42bf8349060621ba1abc3570b7e22a445c86350afe2d9a1abc8a9117218d42bf804d00b22d9c46a85cb117a12ac1ab4635809a016419e8863116a159436188c10f9618d2361c8a90d8622e2026c8a911720134361c6c3116a20de5938d810da22a82361c3b3076215fc59383490ce619d445683031141013602688a111aa013445088a911720edc1d8857d0d8622d431f85cb0cea22f214ec863069a0ed41d9866904e2107c42388a503f220dc4a1842705391b0e39f88c08c6b0cdc2c8404d915222e41d983b10c6a22b42be804c8c6b2364463445388a601620a1c1430d8618d46838680915322a415288630ac223a434086711142236402c843f1c1523a634686c511c72c9c4604893854e1b144be48639126238c02c8863117223a446cc3b507622362474c6711141239e2e5863e91cb0444212489390c622e4338866f114222b463d88931115238e43188b9115319b445e489387660ec42b8804c90c722a402c83b50762218c4508893117a236624284fa90c7218c28d88d58cee22b2454c8a9154e2302463c673117922a6593889390c6146c437c6731159218e43788ad0ade218a437c86f116a15cc431486f90c615dc445886f0ce62c9a437c8c110de19dc4508a511c1521be02c8b6d0ce622f424286771141218e1d983b70aa5217e1e184890a0520565a98c6c8feb2eac5bd47c78cee205a3afc6a70d4a0b0c3af476d866a2f4202cc76d102a0aec02c476d8fea05943e388e9054a0bb43b682e28f8f01643fa8889055a231c6f5885f0f8e076c03c8ded04820894712485f82ae36d2427c1f310bd20ce0f988768feb20cc15c80588f8b0a8c51d476d902a1e6c16782cd111201cc3b6817715360aac3e381db12511db63b68815111201643cd82cb109e1a346f588c714b60ab447486d5156624bc1d488628edb20543cd8073111205fc0bd8d4f1bd6377a39ec3351bc1193e21b858c80b323ac33a805889cf0b7c27380a08c5b161c2de45958aca1b442f185870ca9156e1618619147e2aa2177c13d0272069c508411f9856283202cc62d118e156c4758059023e309c427429b83f20bbc14d804f160d047e074811e8337049c0cd82e88a13) (ReplayFast.packedGroup 6 0x6ac55a87e1055e22bc12e87b8814b000405282c1134208ec677834b06d60cf43398b5086d707142b5810911310d2e00080a50582268411d856b0afe15e433981c5021222521a0c1f3070108ee67a8dd50ff502964d0837d00020b0c16284cd082e351c69f8285014a2e6c32f86610d161a2420f823b02d60d04198874f0dfa0e441cb853f06950d060b5832b0ad61a3420b867b067a0f342be834106961ba43b8849907f6258422d80d50ce60e5449387f68697120c33983458cea232211dc2a1116a0d144e240a5899a0df42b580010d420b1416182850c1a272c14780a5047615e433986750c5e0fb4464423b899a34fc20b8d470ad61a34310878f0f1a1e543a887690eca1bac11d836b0696106c317434b82d6303c5e48a4906960e4424c436b82d616041988bc9083e292424c8665072e0e4429f423b8f2a1bac3c7875107920f345eb416b939e13fa052c001099a34fc4d082c3058a029427f84fb016205ac45440a580020b1416184cd1a7e184435082850b6219ac1f685b306fa16b41b580a502d608ea052c68d05860b1405286eb0ee605ae0b5897484771a343b987390dd6270c11d82be939707941448bbd081d24562668d3f082e351c48a82a11c6e29245dc861117ce29fc4e2c38d09f6122c4544915899a34fc20b8d47122a22a45e549a98b5a188224cc4fb0a0206ac24c49a1899a0444212832b00020a1414781e506fa10843308b9b0c1a103c2b582c3058a34fc2c1808f0f261c8415083f30cca105c6a381ef036a24445e589c5026625d2488c56b0c4216b429d85630aca23c21bec001099a0df408882850842109414786610aa22e6a142c669050a1082227c44f051d153e26686650a9e107a227cc631ac50df6227837d07da000416084cd135234e414282890a9e358c2b78911156a1fea488ccef1ba5153e32f854f17350df600084cd06f9113e00084cd089e0df61be85730512357a227c6750fe233bc466430595261faa053c067089e052a000cbbf099a105c6b98d471222262c35589a1022a198434586890c1a0a2c20f81e504ae0cac2a8840f079215ac27d80a70c2e023c71b88b50de21c841c8835100aa00040f740a7899a262c3458d73082e351c3558689122204544d0828b04ae198420f8551079213ec28081e50c1a0cac207856b02262abc4e58c0f03560d441c886e90b261dc424c8403060a1b940da8974814b02940538500939f02c427d49cb8106133420b8d4713161aac4e186610d161a2420f83c9066213ec3a787510dfa1e3c1cb86470c4127161e58c2f17ce0e441a849c3899a35524dac6d3184d26c636c8c26933f0b043cd8a470d4e0a2c05185ad04ae2bba3fac1370fea04e24cec683148e1a9c1468611031e1ba452b49978dd21dea4c7c54d112525be36c8654901f0a7c0fc8cb08f0b02a441340298d1a0aec407802910410a7636b82ec853308540ae80a083ab0a8c030886d1552041c0f281d50dc50346068829f053108f63cd82e880532224014837b070a08946bc878500f22b12014c23d053a00a466287ef82b605ec03982148053222403e817b02ae05543c280350fde00a4125821d073e02f4050429d95f208f64cf823d07523314237896f1a160a740bb496f847a16fc4ce88d3132e242c23b80d5187d08f611e892f0f3625ba11ec99f038a08f43cd82cb00e6216c0bb80d512e908f64cf82b3047a263a4cfc15b133e33124c7c98f05c5267e444815704be1e124c7c98f054a24224cec4b7094a33124b7c889049601e4571878492a31fb43238dab0c8117b6368896f0bda19d4469869d08ee19cc47b8a9312a2277a2f6c96f0b7e17b42fa88f7107e073c33a88d30cda2904484496f8cea234c33988f712de20fc0e78c271526216c6d0880092df227c4b783e1000d25be4b785e3138125be368899715e226744b78cc4933b265c33a869d19de38140b88cf8932f129c6a0498f82f6265c66284b70976263a4cbccf9094a263e485806311a508d632282350c7d04961698a25024907262ec85c90391008e2be83030a7233fc2a08b830cca147c01180dd080a1bb424084910ddd03b6202840d07de0fc407684010393072446049778b962f54722497181f203cc3c2439b86c60e6c1b0496d89be10fc214496b8aee0cb42a949698f360aba4b3c2cf05d1257e24f84af10c925762d28a1892ab028c45e49538226108a4a7c5a708a61a02287c43d0a1d251e2f98d7a928b169432a494399e612fc66c88ae92830f741b1493d87c601622fbc5f70bca219247cc5a511f124d626f86b692670194106493185762342494cd33111205e40bf81571a6d24963c78620924711cc27643a387ba142c21e8335010e14641b183a30059228e19a8c190a16228a490c30f123b1d1c2c94223844617ac121491b8bd6372a48cc32d07962f6c211842500a20fd426786e50b211fd605481b0809b01343fa42ef809a0bba301c04d0c0524560268c98921b01346984347809a0d1a25ac04d0969225e026889691ff01345cf48fb809a38e2471c04d16390e9e02683a691ab013446a48d9809a386a460c04d124522f60268df89173013459d48b5809a2f12456c04d17010b1e02682c69153013454f48a5809a2d8a450c04d18711ca60268728911701346184863809a324a429c04d15fd213e0268c6e908f01345e34827809a)) (q (ReplayFast.packedGroup 6 0x200c5d7851507ae29ca0f0c929028616fc412829710721d9c313891103c1189e4948825052e1d9c52e882319ee14dc4ba42978286297441182970d06209449486e90ef61bf43d285cb0aa631fc58982c3058a1f043138b9309ad189e0958051127204444c887f4852f050c41f82971072297441185cb0aa615cc412892906e61d043d289750d2633ec203840d0cca009c489848d03d232ec514455394ba208c41a85bf0ac625d434981c513b90a5e49488250b2616fc31d8767052e1594313429782860a5c36485530b4a07860f088288aa7146c0a187510caa1974306855303c229744118829065e0f743abc75713ed139e35286a7058a135a008c4df107600441f183d709ce29ca4a0c5c7106a170c41c85bf14ba208c53d89749253123c5a1436580660d92488c6d911f122be059872890771b2428a47cf8cea20ba3e3c677105d18c62bc85a38cee20d22cec55f11d9112e265868b169e337c0b58091115110fe6108592855316342ce8428828720ec711843f0f9e20f4225814310520aa441c800f1221114e17e8a8082871f3c41e844b10761b1441f868302860aa441c843f08a620bc51b88310cde18c441a459d833a13b2229c6711075112e674883a887f20ec21f866d107910fe41d86d70f8e10fc3408e290b4620ec3e386d7087e1a042ce88350b96158433889ed105d10fe41d866f107610fc418844b105e0fb42298829028632cc41a47c7854a20ea2d1c83b0dae20e42d18831087e0a945f545a3907220ec36b8143054a168c340894f089620bc1f6866f1aca27620a1c1430fc50aa636a883a8287050c41d82a90b3a20d428d85a70b4620e42b58671105e35943368bf91079168656086a4855320ec336883b055222bc41e89111c461f1c41f8527090a245441c85a10daa359469089ef106124562428c668f8f1b143e34911922220ea0a1c83b028624463378834828720ec1548561115e19c441787cf107a050c41489891222224c41f4911890a20ec34186d5140620e20a1c83b0ce220bc1548561115e1f3c41e800f1072050c41f86d50d0234846838831072613343068c90915f20ec22b86d70d011f3e336883a8f8f0aa44c486710cde20a441788350f8e15840a1866d0d0220e441e800f08ad1f1e33788350ce220bc4c48829062a19b441e87c7106225b4690800f0b4620e23e3c66f106a26244148671105e278c13f8b008f1b11340a24773819204441fc47719aaa1ca2092c29f02491da61f08a948ec310d4217472f886a10a235fc4db08e906560ca84748d430ae44834653853e18be0fc855f0f9e0a7c52582d28b6716942d94037806e052a307cd33102116ce03384551281160e30683988b0319dc469405b80b6323a2a8c2b91139153e47b8c4711e1152e03384550291126623784ea88c3155c3dd445b895e127c5ad443186ae10c4227c1e5084b041c51444138cee0e1a1f9c0010db20fcc1ee8515098e1a0c657840e87e7105c0dc80010db219ec17682a30db2117c207851907930f8c3cd439188920f7428c41b98d3e105c00084ad0db2103c4b3879b07c6145428c84ef082638120d8c00103aa1f84088886d0582103c0ea87e1022206c409d800110da0b143d082c30fea035c07283910686204451481e5100e105c40d83c907e60ecc2c881b9067a1b9440b833703d21c8a1f9c0ab015a014c322880b0c1a1a8c30a855f139506e62c886170dca1cbc0dc853b0b96173c15f41b1800207543f0811110da0b143d082c30fea0d0c4088a290582201c09981b1015e02c4207881b0792191c322860d0d4618542d6842113960fcc2af85631016205c1a883010b96173c20dc37f0ddd103e36c82e8879315e43e3439183aa1f8408887a110da0b14161800104fe1fd21a1c11107da27640748a5f12ea04e409b8027068602a41d9438d89a610820eacab5058207543cd437d8cee20421b5c67510210d2e3698a92867f1a245c8428587ba194a000c0511c96000211dc88912510146141827116d20294592800105860b1426683c919220aec306805104761fc40888583072228a42108425011e0dac0f2866507e60cac2a887210f26122420781ef17ce06d4488423b87920294266837d067e08ea028c3c905761334648828304e22da40528b25082e19ec028841b0fc20a1419e836b08c211dc20a8677064e05fa142c3c90576106c3f08001099a3244141827116d2029459282850146001c15c87e2850b0b0c16284cd050a22a4524838d0695106e26683c9192218340008111072228a4212832d03ca0cac208405187920aec2668c91050609c45b480a5164a000406a897505720f4c0888051036a28a21e9c7e10d7e379a028c4cd08420fd42c1839102721f0402883828793029426687ff022228a4210842503ca19841958b9b0c1a154420843c38ea2164a1c8c4cd0222160c2128285899a0a1416182c50542153c2a58551089d0cfe5e489ef067e13ea1beca79090a1ffa1b5c00105860b142668a1b09fe05ac27d85ad11520f0c0888ba10ee90d2e26686170dd62f9c3ba87610ea6186c1e983310a02183c08888a884771a0c00082c3058a13341f68485050a34e46a28bc902d60a82052c001058226840528ab5047509760bc802f02f508ee67a87fa814b02944d0837d00020b0c16282c1099a105c48a80a313860f4432285010c1a) (ReplayFast.packedGroup 6 0x94c39442298f4a20940a18a5d10460044417837104e21eac2be80010d060b2448b86950122172c2eb883910ea05ac27d84ff19be291c64886eb0c6a0bac3ca8383045226a40f48a28859311ec34982c886e309c400180d71a5e042c39d813710da333412a86eb011e209c390868303de146c33583f70642122427a87750c363242190c9170d2a175c37742eb84e21eac029813312190b263418a1b091222b4335853b18861c12114ca5d104609c40a187ab0afa0fec41287a5021608a409682c90dca1b9c1da82eb0e7e20fc66f84cb062322b444542c994ba208c13887a50396147c29d873f0b8e1a3c349883f10ea13fa114ca5d1046042c13887ab104a1e944ba813d0e7e072c61084f7107e0ed41758cde840f3614060c71f0b2101d633a883d14ba208c0a180c10fc619dc41a82c9107215f41fd88250f4a01d441881111a1a28a4160825502c620fc36582e882c7044415d85cb14360b143fa827f161e14ec6b584950cca0e3203ac675107a0aec4018a5d01820b2441c8435045229cc19083110d9620fc34183710a22131c2708a4716261a94160860d05c6058c0bc817b056603dc03a886b0f05058e0ab87831012081410381c3014201d40b143718742141c547817a8623144c28c84c707b2212417442c98cea030436c82c914ba08a421a8a7305bb0f5c28c4229886a136c10dcdf10859030633b814314ba208c16e88390afe19d441e821b067a08a419b8831104a1e9441a85cb01820c44226841505fa39145c186670cbe0dc4306863f07820f141e7875f107e1444357851886e3113452e8823124e1042188c7a514ba208c0a1822910620b7441c857f0cea20f410d80c10b9604ac4128001079613145ba863f04a60dc42e5857f12ee0c445c18489071d0dc62e581430afe297441183cb0c7e2094262825316ea000418083710a3a18941c7c3730f250dc618083070b96050c2bf8a5d10460f2c31f84c504a61e941b883e9179613ec6aa838f02da045445443e994ba208c41287a508320fa405785030d220fce138866a87d3133c5f686350d0a2e721c7c3cb14ba208c3d28bcb084213ec6aa816d0cd223541464371879618fc129834f182e01543788617022a350a060c51b140e0cb472281e901820bf4183841511fe11342118a490226218a188c5391706146c31242dd8cea08a4164c831037320f452e882302860aec39f8803037220fa114c6770cea20f421d822904361052114c33d064e19d441e821b107a0aec0bf8802843703ec54e41af84aa07ba03dc2c1081d004603d821b1072050c52e8823002203bc40180e901be03c406a88250f4a1b9438b877905920e241b4848f07d220fc0318683143605e41f985bf071e056c0aa8a7305ba024428181af014602841148ad685bb139c36c860d05d20aac2de42c985920fa441f42c9904a004406f80f10f4a1b9417587890ef2086c41c814314ba208c077880301d21f8c13882c90d2a018c1f982dd1182176c1f78a8516ed0b7652e8823104a1e941b885ad09ce267c55a42c985d61de4138847707fe121423f866b0b2616c41f984e68437050c52e8823002203bc40180e90fc6037c078827101aa20943d283e9107e1a0c0318b7302f205fc0ad807b0dca0e0c10d83ff090a11fc349866b0b2616c42d586a50d4e29cc26387c10742144422a88290afe0b7210dc01101be1e94078882500f61bb43a680050706035407487e301de200c1f4883f0286018c0bc814d02fe2974411868316e618ec13886950b96170c46083ef16ee112c10d866b0622131c2698525067a20c463f84410f82144405182c880f70044077880301aa050c031817902aa055c0ad817f03661e0c66d807b0f3602846758a7287d300440748ad10fc50bae34286870b2500460088ae905d620fc1a1c6cb15210bae24687e300220bac41c8a5d104630fc348848f07d20aec41287a50a562d4c16187f50686041c41885310a9635bc60b82771445152e32088af0c7d14c60a1857f0ae615e44148835087a1612295c2711a1a2672246ca5d10460bac41c8975038a004461f8691091e0fa413882a305da1b2c41f848d0a5602260448c3c8a5729744118271054614ac46181b514ba208c41287a5051226744b0811315d514ae58c828a841f167c033854b15be083a246c14314ba208c2bf8573105221dc56f854a85d71cfc41f80110db2286c23b829785d20b0452384c70792145213bc0af16dd004613b85d10b86172c0088a5d104620943d2855307d2164c385827112ea1a4c4fb840d032e009c08b81e9091909de13b85c7106a16b4342883900221f8c2cc829705460bac41f846196360b8a175c6c90ad226fa14bc2770b8e154a13cc279170d09de14b80110286297441183e9104a24a43b387a50b2609dc38588390fc616fc17589110f96000450b81e507e2045a175c01107d2209449487670a4e1f8c15188391aca33dc36c82ec852f0a5c242883f107200443f188250f4a0fa44948cf7142e27dc2c9876705fa0c0c18685310a560fc4418875110521b94197846114ba208c0f281e9069a159a14bc83f00220a5c3f142778cd209dc13c8e4908110a5e41c86c703c30a8c175401180220fa40f040118b56170c34285ad128220e417e8297107e33dc41c86c912c21034418847700210a5e352840d19ee131c23b84930db2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x208c138801d002220bc1ec87e30832282452c883082c712b407e817919b6055466c80a0803b0b7c417880301de00e44148011107a050c33988351aca15f428384090da6199400e853881eb1de40d48271121e06ac5e5847d0622136201cc0f5107a050c0b18039106229744118001049a20bc3d28271057606e4401883907b21f8c6868111145209541cd83bb106a1eac2e58b75096a1cec09b8785027112d613f80d71b2614ec24488ac877709343e3439b828600e441880f5049a20bc0dc86311071058e126882f01ea058c27385a282c7297441180f5107a0e6c1a1883f049a20bc2248039106220943d282bb0372200c41c83d90fc6343408882c50586058c3fa883501aa0eea1cdc24d105e03d441e84ad1539093607a85248303067c17440f5828600e44188a5d104603d400086d304e20ba417682c1054628243f140f58cea20bc52e8823007220c441f86c104e2293454987e2811713246b84039807210dc4178011107a11143f1843d082e297441188250f4a022c4018151107e1b0416880f482a306a424380e904e20d1c3aa84230f56072c4ab8b0d19f636c428187ed0dca14d41e8855b0b21022e01c8437105e004441e84450fc610f404586c10da220fc41c8011107a1e94412814314ba208c0b289d701d22c3421182710a5615e44508d9705860afc2a587350c221ba2045c165007210dc4178011107a11143f1843d028619cc41a808b02a215bc2bc88390c9a361c5398ae5194905460748a5d104609c400888250f4a0ec46cb8b0d02a233ec561415194ba208c13883b10396074c0748011107a20943d284770d3a16fc61e852f07fa19ac063868912ca20fa063c8c10dde2bb438980c703020542045ca5d1046050c0748011107a19cc41a816504e220943d284c701160de41c48ca50b7e2b942bc873b0762074c0e58b0d187a14bc12683fd0cd60e6c1d3c8c10dde2bb4389815087371a24548883e849b03a42bc8c3d0a5e2c340e581d3074e33ec509816b0c26254444b824d0b69022e008883d0ce620d40b28a5d104609c441287a5011611dc2538a730b56360c07483b10396384467d8d9711810dfe4b38a9109d9022e008883d14ba208c41287a50d3a022c239897f0a55022e52e882304e2004441e8143104a1e945398ae50b560e9c1bf885280730e6c417852509c21f8c1cd882f0072154c40189d701c612d434e8477081a022c29b811e896b16fc045c143073620bc01c8553100613843f189d70ad2146c2b78a5d104614ec0e28539061a0c2407188250f4a09c40e585851606101c0458481096a20fa2c2ca5d1046038c19e88250f4a2e9445281e503d620e417785a51b4515a61cd84e113ae149c52e83350abe163401e86ff0012085403289628aa7154c160803905d1154e27087e314ba208c3398835073620bc0b2868d0a6320943d2852b81d209c4146828102162b0a270c03915250e6e33a803905d220f416082d1107e1a0c52e8a5910450b7e4018675057620f201cc039107e1b0441e8a9d05be00e441f86c1107a004441781430d9220e452e8823104a1e941ec87e305a22b8c158803d0cee1bfc19a8835085a15cc28d8c710b96131c489827f16ea1cec3b8848e80730b7c52e869f007220e4368883d002220bc15d880307b20e6c17082b1071e2a3a1cdc03910721b4441e8a5d10461a0c58c8a5885530b3415840398a561a7c16f863b09c200e419a887d055100e616f8039066a297401e403991da0cd43dd86db00ce0a8c3c1803907360d8c64f83ea89c32974411814309c210c62b9843089c3050c33d869f05be18ec2788417067a297441188250f4a0b1416189d70ae618542708bd88a570b7c20b833d14ba208c41287a50ad6167c2af88350c2a146c489843117b20b14270c32f0a961d442e085cd11c62e643458b12886318545798663179e0a3453b86aa85bf1b4c36586d9107a20fc41c82df0abe18542b58a5d10461e942cf88350b9631fc16282c30a950b7e16f86d3107a1b6441c86cb107e10c41958bd909c220d2218c2df08521b6441c86cb107e1b4c41e8683098e2c4a16fc6d30d9620fc41e868314ba208c35e893f0861022e21e84df126a022c16f4525802220f2279cbe711d213cc31f4423834a0b1421145078a4e35944ab44eb88aa052a0d5c1a913e906660cc84ea8347191c0d581a30e51139e29381430af215f441c88290db20f7422488f91c7625741c844e180221f1a247c573129112362af86bc80570794015447f832e0e0c68a8dbd12e908061388a291552063431a85910e4a0e0c61082008847043c0c484d10325106652e8823089a10d43f18d0d10610ffe1ee805887d31b4c34e43d9854603ec1ec8145020e2974461882287b3113421d82a3028629744118831000220fc1e2c2d105c50e86477814086e30f141b8882f15262974411814305820b844368107028a1e3421d883100020b4441f437194ba208c0a183c50582004441e8a930da61b44170883910da041c1b88141074220a21e2c2c105462974411814304e203ec41780d5002220f454986d30da220e4436828b12ea0dc40f281c5105208241d0c57f0796013c1a886731ac90e3e0cc892286e3041c52e882302860a8c0338149088a20c4000883f0d820bb2175c1a5035a050c2be87a5045220fc39f88390b960f2c26282c98c7e) (ReplayFast.packedGroup 6 0x258459e848102d2072c297866b0d122304065c1130195185e13884b30c2e1f8462782b70502144e00881c51b35142631287eb087a05bc33986310fc2144c28c869d09b6334c1ef8509114e1812318c6250fd610f415b80110d3a17fc2f58d1f0c4f136c28946258ce61fdc33a87f10606189434e8477096629ac20646258cda1ff418185bf1bf9067e4b282710cea1fc433987f71b0619b43fe816f0ff61e743f384c709ba137c3f98625033e0042312c5790b9e073c650882b0a76147c6b8419f84e219d43f885090fc2313c532828108ee071434e8d9b033d14262598cc10d3a067e2ff8d1e82df1b3c3128cd500221a7433985bf0fee073c33a866d0fe21ff40b783dd14821faa0b7c6cf0c4a1a7433687fd19aa004433987f7039e16fc4d586cf0c4a1a742f9866d0ffa19d43f88cd5002219cc3fb81cf19e6347c2df85650bce0ba428a819f148211cc05087eb02de1424499462589661f842558c4f0c4a185c2f187f108ee1b3c32e88f90b321fac4ef87f68c4b0f743f584ab0fe212cc3f084770ce61fdc62789de8c2f127c2578d1e8c27142c35e45f18be20042129c64704a618fa0eec59f03ba0422268c889095a37b43c880f7192d064e1a78c150691062626882c51712062443781928bb7128429845d59a0a23322e2c3dd11d516f624f84af134516c625087ee8b47005c006801505f515360888a5e889f110c19a854d0b1a113c1ca4569913a341448183cb082e13341528a5d0cde23d42bd830309f611dc243881f13c603542d18bf30ad1168e07487fe8ad30504094c04f06a100de20b833b14ba216436a86d70d8a31d44858c47113a00dc09487ff15b6027a094c5a708b2287c033831706c60fac0948cd10e7900de44e85a711ea19c4468856908b2019c01b45698ad21ffa2c2cd3d11a115a62b48adb10b115a65e6880e8aa7077400841bd837a07ea29ac377070212f2298c531095e383a298cb5f096629b2267c4cf1ab102c6058874489c311ec31e8b74862712245b8402187961bf43ba874f0666269c1a780ab004202a42708985062514ae66f816b0c691496160898a85cf0b9c0084507854a3322273c32d0b722ffc08881e903d62462270c5cb098900de4b1803706c113260b58cdf0ec5126e15286c505d911b6336881e88d7146c1818309114911a66a988f686270bc448e831288a717242ec86fc87770eec281441988d611a427d43d989962f021ddc4670a010ee623c8404873719d43f8437f880a0fc41f788c086e309646d940ed8bb217242be830316d603b21b4c4850ca2071461f845319ed015660b805485d7095c1da426984d626ca11ac5790039014602887f2828719d40a18011046a233436886731a0a232446781cf04d215bc17584b30d3a16fc4db42eb919a223c368867311920bac2df8ca50d3a129c70c894310c90bae0e78d051356233a134c6d104d20b7e613884a84d3223c31988d31a0a233c368867315261fc413489a1118a0cd44b385e701420f8454a8033009109a63688a9309660f744888515128e11cc0bc817b10fa09360178100846b050c3de8867002208d433988c9039e173c126866d184e233c425857904d225d42ad85410a76009428f82ed05461fc406b838312f21c741c581ef0c8e2aa413587c084d32a44469424d8ce6328446442358ce62324650888f0abe1b3446786c111a61b4c2bc85cf10ce073c00e853b05fa199c28f8a5d0502212c01280a50ab6231435e83570f7618340f287f10c7e190451480b3076908ae30a832f0ea61d4411589990c8202cc1e386eb058a211a115c5c50baa2e645e085928453175431f4143802219d433688cf0286212c4da8c27053e2eec36888d3119a15fc1a9880e8287233c3de886702ca050c36086d10da6234c46683b9029b15fc1e581cf0b9e340c587801d0a7627442ad864706020c1c28f826b109e2bbc1c186a91796035c46a4143919e0cf417682a3028612cc23186731192050c25384bb10ca12cc17682a30fe209c419e81cf0afa08a429d865f029908a62e788cd0b2a1cfc1bf831511a610a402888c4829b073c14080d70f5615f4114851f0a7a0c040a64229839e0a0406b87ab0afa16ac3de88670452230443185d90a8108a60e7828101ae1eac1b4814d8b561ef41bf884305d2234c16088750d51050e17682a30fe209c43de88670d1a1a7433985bf1192073c2be82810f560074661853b01aa035c180865f0cca147c28e8e050dca0e0c43189470ede1e3c4668143079608d4323826b04d2213c312414382ca0ba424d817f02f21e6c0a680b908da131c28a403994ba215a00ec1cf0a81004600887cf003a03a40a18011007220a411488390da219cc41a81630b7e32a434e422994ba208c13880391052050c00e8011104a1e944eb81b99142058a00ec01d156a1f8a03acb0d1181007600e807506e21f8a0b1c0e91a0101d6160801113ae29744118075105e0044346801d02ca14c203ac675002320f4008882f0cee20f403a801d007220a4008882f07b21f8c41a8163045220e439f883e82c700e441480750796050c2bf883d002220bc52e882304e200741ec87e30f4a20d43d585cb05d613145ba863f096a094c39d813d00a61ca203ac01d007220a441e8011105e12b403a816304560b0416881b9107d08ae00e8ae304561e0a0dcc68314ba)) (q (ReplayFast.packedGroup 6 0xadc33981d70d5223dc33a852111a61f1c06c88f9093e227c66283030ed61cd40e2897281b300a448586d10bda208415b81d70d52148433a87c701b212fa3e3c37b19a624ac67e865c81b300a448585ed1042341436882b703ae19d452e885b0d5204ac555846f05821e6c686886d1c32238408380d88bdf0f5c2f746278db210d424e86268f6f09c404c47af8cf634723d2c66d0f3300a44854795957221321fcc3f90b250d961b280bc837b06f4108478d838a089a3c4c79d15721ea206ec3f101ba101a3c3c6cd11391b5636a80188f0b0c342354783835a1f021bfcb0f0a82256c29e85cd11b2147c1bf40e7861a039c4ad41dd8c92090a008c1dd0021134626880108b6316c4008405b80b60042117c22f1c79050e117814288d308bc234423b847600423bec91b002117de2fb80108447088c0084013802600420b8c22f02e116a62d480108ee31f7c008476f8f320042003c00700211dae3d780108ecf37b400847198e32004212fc25f00211d8e72080108a431484008475b9b72004201dc03b00211d4e67280108e9b304c00845178a2e004218cc31900211d1666780108e8308bc6eb430b8616004239acd9b00211c5e6bc801084fb09f4008471398b20042388cd0f00211c2e56c80108df728cc00846df845e21f235ccae700211abe1178ba88d57218400846a999aa004234cc91f00211a1653180108c132954008460793760042302cac70021092612480108bff263400845fd930200422fac97b002117ae4ac801083c708bc0f1407380e60042038c0710021087e10f8010847f08fc0084225844a00422f4c22f0c0d17962f5801088b717a40084451845e1822215c22f0c0901e603c8010844308840084081845e0202116c22f045909161228010848f091c008407d80fa004203bc0770021104e2fe8010849717fc008424384860042113c24b0021076e2f2801083af17d4008417d83b600420a2c1d700210366231842c810f036451a40198032206c35c86850ff605f400c881b101e215404381a901c225d409e801f0cea23342438db0810f0064369822711b61a143fd8145120205f440788550cea233440d80e3010e25d409b82b7038a041c00886731b3623c422d869d0b7e2b940b184db0f3e2262043c6850ff605f440788550cea233400c881b01c61b4c138816d081a19cc17488f105821e6c18180871131089e34287fb02fa203c42a8675119a006440d80e302220fb43be8136810f1a143fd817d0abe01941ef80bd0066021c50488da82fb05f44818019103619d446682b702fa240c20987fb1526089c3698a5d10aa006440d80ef090e25d44ab8407004e10ac44c89e708a110ae0e2801108261fec15187d1067a019c0ee820911e207940e58ba4844f0514480817d1206104c3fd8a930da6006440d856b0aee089c44c88cd01de121c50681c5021105f600c817c8827006440d86b90826241459882d10df5104e0a289010032206c43d87d10cea19cc46688f114ba21540a882711b061b4c17483c5858225543cd415180020542113c14508262402037c30d118100be133842a803301bc48186850ff6297442a82710cea2334074828100de240c01781c500de240c0b2887b0fa208bc33989fb1b360afc4788b5b0e66129c61080bf003101be03782ed028a0f1434684f10d32233425682b9002237b41134699828a175448043c580de0f12348c0e90ca21214511801f1b6101be03788cd028a24042ea89030d521a143fd806f119a03a414f885504e20a041708ae30d561a64348802e8d570b8457186850ff601bc46680e9053e21541388281003200be00881cf08a1006644486911b922d6400c802f19f11aa634287fb00de233414f885505d2240c07482710502059443d87d105820b443cd886d05162414051810f036a1a5c58680c70d4e1aa412b869d109e11dc23f40c781d219843448409167a009c06346a9836a1aa435384c704ae361c1da8ae503a217e234bc8b90ed501be037867512061aac34b822780de1a446f282268d571edc34bc2b900211a4644487b700311a1e10283988d0b0a8c3428ab910aa09c406a8281038a185e17182c11552079430b82088d0b2ae446588548cc70b041d0861780c21e6a2eac2b9055b0ab4008449b911200420a2c663054a206c14e849b054a0bb40a28c7518ca12143428616893719c42ea414599d231d415c849a823703cc223811b0289126e008849b120a31d434186d7090a0a94171879b059e0b3454d80d50d2a16fc55e892e8d0b1a0c34a82b90b7e1edc00846638cda1ae204ec2a3013a047210ec21d0021078636081e08cbf392c554464d8412082c033831e8483095c12c8aa882cf0644718414f84820042061c4cb0d162cac048852b161a13fc38881670186053a2efc6df0f0e177a31ec67f0a9518c6344875a8127024c10a46258db22a8a30bc6970031142640f8b7509122dfa066c149019a052a115c8c90cea23d20cfc88d0a0106664d781990d7505be28d861517b2244c1ec832f04561d4c3a8872d11c618fc32083d104d9044e369866d0ffa05bc3fd879d0fce19d433987f10fee26d43f28271033e200431286170a121fcc089869d0b7e18c413f863384e215e46c18b0f1ada26ac29d851f11f518c61f6828111722e144b041138fe20fb41388d830f3a1f9c6278a650502) (ReplayFast.packedGroup 6 0x1841d040b78052242c5978201001e06dc00c8579016e234c127889f060620ac507804f042d093e100800f016e234c0d88271036e00646c185790a4e221c3ee833d00ce085c0e784690b9e00741408b0f0a760bf418480df0a3e1eec04588e0842f0a8c0d88ab505822aa41d081e50bfe25c2100c0b711a606c413881b70032360c2bc8527110e1f7407784871a7a255c6258975080e238417e81cb08d61eea0dbc02919de242a0a1c2b70286003a0d8ca5d10b5066646980b78cea1e62036c4ad001d006e0778b0c801f006c007806d102202dc3f08ab90546201413182ed019e2ad20b0c21d19d9033e16082d10f3621b4278810704f502de05b8817019e1eac1388a5d1009033e007881d00da204406782c105a20b2c0b08821100a06c4409843514b21a0c4c340cf819e0ac20b0c00f103a006c40d825b016e205c2bc806d1022201c3d082c105a20b2c3cd8821100a028c0d884230c62363c13883c5155221b440981070216193c40583cb01a217343ba81e7118100863088020819f130c0674119858a152a067c12b0dfe201403688110232085c00d881b016e205c007881d00da20441a188210362204c21a842d085e11cc4a5832b0d56033c5ec84a90cea163420a881f05fa0c9c1d2878d1a110466402801b103602dc007881d102e15e403688110f4204644108675103e172c15c8b75029a058425a873a82c3006c40d80b719da089410e800f103a205c03688110cea207c2e58b750af2201c3d0854b0c1a066435d89af09d2252c53680a1017e0e240518896829b0904320824f04a22aa208cc12b0dfe201400d881b016e003c40e88170af201b440888070f421a7c0d88423071e204c219842d065610dc40583cb029a16e406885cb130d03462ad87290c8d006e007881d016e205c03688110f4218ec39f882102c21a0c12d826f0562103c1c7830b0fc2006c100869516ea130c24488050f6e1bfc0d88423102610b4219843706560c5440585650afa12d42dc8975036e046427a8a29192207942c1401b82c20c2c3f0825b04de1c2c158863b016e205c00d87ab0f2e03443db426f801e207439f882102c201b440882cb0f3609bc40284c70362204c17586d9086a24f2175c79b01460b2c402873f1042058413781670f421a0c16086a704821644375886d0c761edc34680b7102e01b44038d8f06420c2c34987e10a121dcc19f42878b4a1be213dc44d054634a2137c2c105a2291c410426380da0daa0b0c06d130e20420aec6eb0f0101de15782b1043a05840ae80a10d5601dc113425b80da204410bc675042d02de036837c8153157c033859d0db61f5a036c00f103a01b42ea881e80db01b4054880f1009022e04588c0815302dc55a80b7015233d440d40a984e2003c40e87e101d20a0434688070f4219cc40b81cf1b0606e415f87330dea30840858087026e02a402b40b784e21a3403688070f420b04168879b155221b441080a303ca041c12d8281038a098c15187e10316206c3398565102e08340e780b703ae089a0c5c86d021e2aa40da86310d2e363c0638b7d0d4e120c0c582ea84c7003c40e806d100e1e842c7820b0412205c2b2855f00c2206c40581b90fc1096e06a80e90dc61f8212cc6d90b8901b6036881f0572003c40e806d055a207a036c673100e205c036881b0da22a4c52e87e1100a1edc1d881c503a6073c39a81d70d522a4429083c50f8e2aac53640e784c607ea052c5dd06e61e2a036c81700da1b04410800f103a15bc36986e103ca18ec40387a114ba2014052816f067a0c0c6b083cb063e07146d1835080db205c5498a5d0fc220140368c5d03d2039c0e7825881cf003c40e851b0ade201c3d0853d1356039c23585bf0d3a11dc5ca425994ba2014007881d15261f840368c5d0ade146c48988070f422a44410825904e2228443682c50c79096640387a1021e0a1c450854a80db183430a806d1041003e152800f0539085e15c881e801f11b410b880b0cde205c682881b001e389a10bc66f102e169c236867110221214682881b0b96085c50d8820842f1b1444986810fc2110c51b8812836f09ec13f82bb10360c2c3f086830f420ae43488137027a007c12c880b10be014c0db811908f630ca0dbc683000213343ef8aae8233041c3d08807023219ac0db810b130602620dbc1b7115a1b7208cc0c90e0a1c04387872d0dda1bac374811904de085c0da82c30c3a096a12cc27f0576206c18587e1027a007c0278691102204dc13d81c505721a0c3d088070632169440b82130402072c14f869516ea026424481b102163084373831084030aec2eb85c70d1e1a4c2e587a1100e0ae4048808f04ea035c140852d0a6614dc33583f507ee032419086fd026e04e437b874f0a5606b427b805716fe0d24199861f06e21a9a047c0910ec6363c26583d904b214ac0b5808f07060b1c3c9820103d218823b1c5931102024437e852b009a1d5443a430b956a341415d881d0c760ae455c80990f6e0b04168828d0052041c0d88a47055a204c2638811087610b212fc2b9055a34143fe849b061633c43f187ad00f205dc0ad825f001a076c3b147e382ae1d140bb807300fa1e6c6fb430b893633c4527830a8fbf337c16347d1853e0a6a22fc5190a2a136c22f47cf8b0e25ba2f6c2b70d51036668289090052242c36885ed1042))) (q (q (ReplayFast.packedGroup 6 0x3a0b9c173001d05560aa800e82a7054c007415982b2003a0abc157001d13c634f84f089db1a7c27643398d3e0ce22edc69f0c6d13be34f84ee80531aec01445d38d6600a22e3c6b70051171635a80288b671b2c01445898b1200a216dc2db00510b6616c802889c7138c01442d185a200a216bc2d7005116c63148028869b0d34014459b8d6200a22cbc6c90051163e36080288b071b1401440cf8ce2033a2c0c6651149156e01f87f48aab250c040454f858635da111cd731ba105160a282228747228c1d1453d8afe283a298c2f112410ffe22a83fe87730fbc1dc42358b9e08d201dc071007514b66828bde8793149c1e4452b8b2e37ba003c98f000d14962f1862c8653077c194450f8c8a19041e585d31139142644d8d0511311376569802881d7137401440db8cea220a021c0eb01b62302020c041008628a43d44507961a0a044ad8dad0b2513a6155813e89bf148c2aa44db80e205f4113416182c200a2268c4a3048912b62b2805a81cf084c10480e70ac1129e1ce83e4894b1b1c014449b89be00a223ccb51070e20ca236cad1000e23cc1a588f505720aec156800f119216c426841e1957221440f08974875f2b4401441e1957221440e28067054608240f2865e830f1fdc1e5833d075e1f244398ab910a2061c23c8483090a23d455a81e1058200a431880f50bbe03420c3cab910a22a4c151863b0cf61f2443984fb0a06061c17182c105a21e6c01484f100c2030c318868d01a20e842ef80d5168511ae05188b0806b1a742598034818711e406143698d061b641f182e90c4a0b0428a86a708ee183450d85bf06d111a636c8a9288b3338c007417f82fe003a1d1c6d90745115e36881d7061608f202cc43d09b60162185c3e10cb9097e095825f06150f5e36c8390879317e466b8902871f237c00088588713129c00742118422003a1bec08111390dce252800e86d70aec15c800f0b62126c3b387170efd0da61f1865886870aec483425d857616c400741dd89b6143a040c1dd093e02042f6800e82e32314088884a810333bc0ee86cf093e19d4354869d01020f7428a847302f205c40bd40818d9e077424f8cef0cea1aa41bc8d0508be0f8c0ad817b04ba020219fc49f0d390c862df816284df159432e41c983a20722102c441023907763678d0503ba15ac1028c4511f2197444d83d7134637042ca42058cea077431d82050b2a09bc2f98ae1128e005c006801505f6075c2be877f0fb616cc66e81130633073c6d0426f840a16540ee856b0d9e23e432e867307ae346c2be88ba840b0774367863b0aee15bc2fc88f90ce622520eec26f0d9e178c17682e90632003c1e486590cba16ec10282b703b90c6636784b319e509be682826f188a0d9c4d143118a3a172429d42eb81d2047a14ec4ab12bd09be13783670d9e09bc54981130d9e23e445d868d0d3a19cc23b85310956257c68d80e313bd09be31d81d715c20a7408982eb062233740e7827104dd0c462f9800d002e005417d87da85d718ec5708d2703ad0a762f98675128e005c006801505f20bec31d8ae103ae16fc0e78a41136e22ec1ee850b08aa0d6a137c3b1028508460b285da827f05f40a740ed8f360aca011c0ed0045046e3dd884c81b3337c4924035856e003a003cd05003219b400380d9005208ec48a8034806f1834404403581b2001c01b8ca10a4e00d4415889c806b0a9c03384590ac2078c62d8035029500de01482a704760364003811b0ada04fc01b85a718be22740d883cb060627b46f085bf02522ae4137817d04220822137cab90fd205142ff82118946090a09fc459088e06c201bc2a700b61a0401b88df027e08440f8c1e50dc104fe0338315085e378409f87e9023a05140f8820a82370a9c2b0826f113a15a41e583030af6237c223812900b6046a137c2a70ac2016c22c806702371dc406687e881eb059c4378bca800f001c2238457005219bc46b866d11ea1a0c2928ab4800f001c15380f50dae253a07ac02901b2001c137866f0cda23d414e88d701ea09bc33782a70cda23d4341811b14de1e4456485d309350a7647a8c7d005109be1538d0511e2166c36a897c800f001c11dc2a70539001e06c87af090a3414014868304de19bc11d86950cde3414478867d054e174c02d82bb001e001c3b78061019a1e4213dc0a30f3509be28382a70d0203643d784851a0a158411dc8f1112a0f2c18a854f15aa235a0d8c89d188e237a06cc0d9013f19b404f419986e206442a540fb9a0a006206cc0290ce219bc682829501b103d615d800e81b31a0c15d86950572003c23b823a816f03ec007402980521e94484402b854a0a72014c1b104e2221c3ee80b71002036448280f500521e640cc83b1169a07140e781d30372227c29087350c6e0ba416083c500562aa210bc1a1029a0bbc60b83b2805323dc0148a7c81eb02dc40080d9120a085c2bc88f70b0202dc40080d9120a085c2bc88f70ad603a41b48a7c803f09c414081a9027a007c035810b18a21cec0e5826318420e0c373877901ea1bcc0cf83d100ad085e0d880b71002036448282170052242c44387dd03322cbc131c73b04e20a043d581b91142072c0a68251076a096e1d9813884a306b460b8a22849f06b460b813c842f02dc40080e9033102de3cc80b7169a2a4a100c49b001d02a622280a8836f) (ReplayFast.packedGroup 6 0x15cc2bf889d0af223d42b5863b050a0a1e3ff81f910b207cc0fb81e514522aa408381110582237c35e8335050e1fa41948c870b6e0e7c3cf85db09c62d7a143c15705610a162b981f910b215e447a88830fb2095c137c67711a1095e71f8346842319c448341f585820b2c686885883db2ad455c885912ea03541518662828f2ae442c897501aa0a8c33d806709d6000446f8445028e041c51481e505da1f2c27841d180e601e43cd870b0fd2055c10a41c9838a227433d84f10b4a082c0f281c905c60b0416a8aa910b107260f2889d10d207d40fb88590a36155c000832e838309c40dfc80f10b1027639e809d033b1484050419b81c20354138851b067a105c0ce87c100a606d40d683cd192a0eec0cd41b580da10d46b3817e833b105c138851b198e0cf418a88bd051a014c08387611b1e32540cdc30111150256314832702fd008e0408d05120e220c3ec806308ee067446880950b0e0844011891111390256040819d11a23414483852711061f6403184770db20a1444e81ed0afa0c0c202840d07de0fc40e4840080c706d404083a900c602540cd8b5e836b020403180950c760f240df87130b7e11dc0f6819d856e01b204ac0950b7e1c22031c6d91526128424e81bf012a16fc23b808100c6286c0f682b70be102e64fb88de812b129404a80b908de0ffc031c4a1093a06fc04083dd00b224c423b806311be1d643ff40b9817216dc324809507ba12940df83a901022d7c50c844900c6219205cc09507ba12946064095812a17c431d81b5017217841d4819d0cee21920dac3c9056e128205cc063037d02560df83a90b7e11dc04081b503da02e404a85b7033a346a04ac0b9036a232444a84a503a2235c0e088b7098e025205cc4a5037e095c6f180b884af020423b85bf037e06d40f6825700c6223a12bc08108ee16fc0df81b503da09bc18182b904ad09be2df8477172e15040e78257833a17da0f6c89d11ea23442be8303172d074624d85d2836b01b424e81b505761c4a05cc34d017106d60368081036a0af447a41b580da02041d484510b5616dc15e84a5037e16fc040863b0fb2220c44e80b9062a146c13788df140e0cb44b589ab036a095c31181d10f1e1c7c37281ed07ea254a137c49b0e5d070625280b8837f02046828907037e0ae429641bf81023414483819d857612820cdc5b702bd065621a803c83030b6c16c80a082bf16941ee86d90cb502e62b285d30a0a196a04ac4a50ba5012611f80bc805b1b44004834d0b8a0b6c16c80a10cbe174c01684e3066e12fa016c6d100120d342e282db05b2028401685950b4612fa016c5f307b61962006c19d0329002602481d7005a02e40048335001a19d40408d05054611741c286d10ce6142c04a815f0bce02841f0806506c9025610a82b5012a06fc143400999de0022016c6d105d9002605c850b072a1b4400481ff05d9002633a8d05010202e428586d10ce600341bc83930092192c016845d072a0e140eb86af0fb60d7c63b8009033610cc23982b4809302e4285800d0da20c2c34e8471042900b61ad802d06c5003605c850b0da2012400681c1103206020e0c6750172142c36881c10aba22cc2d185e3061615520e0c049001a02e428586d10c7206061378014809302e4368850b0302070431c80488383142c0e0855d0a4a22cc00b41818172142c1c980b90da2161c024c26f002d003633a80b900921b440c083e107aa155400641818a161b443ae8181001909be1ea81818be609ba024c0b90da234143df82fb05f21eb41bb83050c26162c3ed8049015202840cd818108650c16182808087cf193c27688fc860b26e400087db160902e633a85f50172075c36882b70712179c549822d870a056c36f82b5045a2c540bc40b9860a17d41bc86d10d020adc36880b91526313a05cc0810da219cc34788c904de0f9c05c82270d23071408f468f8d5211dc04086d113c209bc1e0850303520bb415187f08d030e2434e43059a0a1b442fa8305010218ec284888f10ba1ecc2328c2705d20bb442282c1054600043f584631122054452c8aa912ea06d40634305911e1b4407483048beb165436885f50d1e22ea2fac6d10bea21944a386808beb1b44339863b0bea17e43408d1a8beb02043688d050d22268c00b8015001a1d0c2b288c7038a073c0eb85f5044e02e41f346918da21a3e2f9868199a609ba33ec4bb0d39197e28586f88c07180c29c463d856a11cc28a80b90c1204fc41641bf8e8208b40df89328c6f01cc0bd462d934a0a02142c50b050918a605b862580da10521b0c36106b601941f5426d8b960c4c5ba856d057218fc1e8856d0c82146c0a68c5d04da07a4395872517d21bf2210c111099a1894210860d1891189608884cd177e272c514442f885e13b60ce84ec8c43055c1bb461f82ae1d1230ec15b02f1017602e80f9029517fe26385c68bdb0ed44368b530ab5177603e8226805f174c01785c68983055415844bf8aca0e4a10bc0e1042d05960b284be82070594081417782ca130203fc16500fd03fe0b280fe801f05dc007417b82f6003a0bcc179001d12ce259800e896312c400744a18942003a039c073001d05d60ba800e80f301e400740f981f2003a07ec0fd001d12e625c800e81e703cc00740f781ee003a03ec07d001d12de25b800e897712ec007415b82b6)) (q (ReplayFast.packedGroup 6 0x1940a48035030e13c40f080f701fa08043c841e180ca0edc0f083730c39078668d822503b6004c123832700e603b20c3c67100c904fe0738065006a23d417481870f3611dc1b984b71a3601cc1128a05048d039e03282d10e160ddc03283b705a21c2c11f8373027d019646481e1068a23cc6748065054a0b8a038c07302fe003c0ad8157097a1a14038837a80cb039c68c87f71a0a23c44648149006a23d43e482c105c21e6c16682cb00e628dc46b82a706ca22542d3844300ca06f43b643658d062c843418c6d0146121457485c310190a9e0bf800f08e20aac34284bc81cf0a9c1718ab9054e1e6c039860900c2039c0be879101e60d921bdc2210a690d1601a88f5068a23cc15688c8868b160c168887082930d140a488c900da1c2c11fc23f06ef03dc07e8790868b0524464806d030f061c3cd414983c2052211fc17902fe055c1bb413f9a361aac112879100f204fa04ac06d089a02dc04a41e1806a0ab447a418780e618dc0bf815b02ae03f40098790829300ac479403582920adc01a858f0f921b4c439818702921b344798a5d10a205441a24187806a1b3447986d302921b4447883450fee03bc235818703c222520a4c3e1006a1b3447986d30b1e08fc21181490002235c36888f110e61f240a180e912ea2c341198239091e0dec2af835f866a0e5435e87070e822a22159c5b70d7908fe3fb80350da2163c36986cd11e60524151822f0002235c47880d501f203cc4ba8791038a08cc11c84790c820dec30a80a8845f0a8c4654149868a05240748975038a1cd41af822b849617720a4c0350da61b34479868d0b1e00043fb822b11ae1b4447882a3156a11ac160879b030e21b40308895020e11140a441ff82b618dc0bd879b047e0aca01ac3e1068a2a4c3fb81ff045e2bdc43987c902a207fc57b822f0002235c54987f7084609c401a887301d22c344ba8387039a08cc1d288f10bf200b40ad83c505610e962df88730f9218ec247837b03ef0cd42af8395072607dc2db85da870f00d42f2824b06bf346c12bc389023d07fe54987f7045e21cc3e481ff14ba19d44288257119107fe1a283e1006a0ffc0ff863b075a17e20ffc2d115261fdc074822f15ee00d42df88f107ea235c4ba8367046618342db837b0c86190421583c10ad60e1c1d282e5066a0d5c0ff835e87ff00d42f2824b075a346a1fac0e90ead0eb6168845886f723c444a8b51098908be01a808106f608bc57b846d136a21443fb88f10b7e1a3443987c9056e050c25980e907be25d445c81cd038e08cc1fa83ff08560eb41cf817b0a3214540aa843d09dd0ffe0748975114e338405182c103150fd64788873112a2d440a68647073a0f3c1da43df85a20ba21bdc0350bca092c68d837b006a17941258d1b07ea012624f823d0c7a0f7c032804887eb020423680350bca092c68d86751a3226d44288af70fee23c433d85bf0f922d441e3c49f0cea047c22f823d03420f0405180d086f703ac1fa436785a2171219fc4730c6e0604174411f8a42056c31b8362806b19d454988c9067e16ac1c2837b10e61f243fb8d19006a23c40408c2b06ce047c0e381cd19f62c3420688c10aaa0bfc70c889486cf00d447880811192346419f838506f61aa40b28691043f1ae41218227043e05d40b9807300f202841748a8d0f7d00d646487f71a320cfc2d5838506f600d46158755038a33ec206869d02ca0d9c3a2817304910d9e0138b0d10e61f240e38233047229744608851078e2cfc6ca82ff0c86059c0d682410f8500d634e87f711920cfc23b8035157e1cd219fc345067e346c33e868d1a3a0ffc1b38401090e06a427f82d10bfd0ffe1b3867d10e61f2454987f702a20f8652e8850867f0ffc1f08851067e1a0434688730f9219d44648d1d02a2100654987f687ff1a7423783f585a2171a1f0c69d08e2271a1edc68308f6132c18543b7896e01f40bf439d8ab61c5409b437780f21e421b2c157001d0d8e10a815501410d6e4c9800e865f0b6c260432782b6055c68d8791044a01e41234031848e090c018807e8617024426442d583020b5216cc34d0b8901c603883a9073a32f411342d5869a165c2e241ab84de216444e828511061f640d582d50ffd06ae0d581a901c201ac39d848b08fa314c09e82b702160edc02989130ff21ca43ba81e909be16b44a442d5854618ec33d82ed09e20a1e16882e284df2ae414f87ff0aea01aa0f9c89d11ea07cc137859f0f8909be44e859f04dd07ce47a889d03ca07e442c828711be0b640f981f910b207940338a29020e17ea0f9c1f910b207cc0f2830b0cee019c22a88d11a7a0a8c514810705aa0502185c1f910b2079416cca390ffd0a1e0fc885911ea167c31d88830fb210743ff82d9086e10f44688257050d0b660fc885903ca0c9a142c5730afe2274142830b0ffe0b640f281f910b228e446f843d064f10942c6430b8afe22742bc88f50ae60a142b5830580ce1154151801109d6033418281f30fd20adc07c430590ee2f940ec87e885b315cc2bc88f50ad615fc44e826f86ae237c3ff865310b209bc2a6832b07290a162bf889d0af223d42b9856b050a0d5c46f87c50ffe194c42c81110e460cac52f826e850b15fc44e857911ea15cc0f281f303f22164142806705460044514810702820adc16ac0f9057b03cc3f442858ffe) (ReplayFast.packedGroup 6 0x1eac4ba873b026228a44368ccd04aa081a098c1cb0222042c61083830ef21d3c0cf833302620d3a0acc89d0abe11e4514886d03ca09540cb8159026e06b412d415986ea035406b81b30276013c106877102fa1fa41db817902b200520d9c37511061f640d681a5076e05fc0bc863516be01e40ac838303661fa2041c02f0cea00d401980650ffe0c9c1ef82710f56165c16a8903011619ec44187d907f6146c4898083067a139c18f88df044607140e5827f059606b416dc3b5027236945144223867a0c541e5851b122609c43d5897312ea2c3c06b82db145207a4431822307750b6e083812d1415020e28d891304e21eac19081cb065e0cfc11182da80af020c02b4223835a0694111433f825a0b6a197c2cb035a0ed412d432184e21eac4d589730b9a0afc187874b0e6d0bae2df814c85b709c43d581cb04fe0b2e09b810b076a1b9412783d10776238a15ec0d712f101960178675016e01920cbc589073104fe2c4841100520cac715406595720a8c55a813f10b100ce108802f805e00cc46883af0ffe0c9c01a8065015b09bc42c406591061f6424382711b061d640d480ef12ae0ec418181cb08fe04f40d0801b015900ce2c783de805f0c9c01a8033005e1f6444188d100ca165c48181970ffe098c10dc49b10b1065e0458033005e018655c82a3156a21641608181155201840f283a10c0e1bec15e40659526019208ac8811b5d01963ff88d111061f64176829f10b2098c00c806508da0c84165406590b209c446887ff11060ec40e982e9058225540c04055869a0192017c08b064e00d4215802f005a0b542c78a5d05da015442581150d360e2425d8865065e16241608181155201cc0f28687044d04562c7869d049617941d6886480ab297408a8477071212ec5b580550fca1ea458280e9032e1d542d58d97161a10fa02aca5d022a11dc5b584bb071200b400c816b005a00642c7879d1a3e09c46c1832f0b12015416d85d30fd6123424c41158b1e1a7412585e5022a0eb458241158b1e1a742df8dc7005a006408a816b8082098a08ac58f0d3a179412585bf005a00643ce8d1f043a1fac26087f3067e05342e985c70c1a0b042a5811510d900be193842b011600d42b7858f14ba11f431d802f0fe2212c43382710f560d14263821b08ee05ac55088bc8437163c1a2869d0496179419f886484070e24432402f94ba11f431d856f0a3601142c782030fca21041f080e905d6365c58681cb0fda27b42c08b9508ee30ac2f2877d067e00ba101c47d0c7615bc2c782ed043611dc34d8345098e13ec1e082e9030201cc05e8203044d0d1628d858f0ba6171c2a4818100e61c4210dc58f0ade146c022847d0c761a742df824b0bca371c0178263067e347a019c4bd01160c9c01a84bf0c760fac21580330cda297446787fd06de0d1444d846317de2374654869d0e9a138c10d43458cda29743fe855f06c2171435e82c106890d862af8a5d06de1ff446780390b12273434e824b0e9a130446e845d12c20bf41b0832b0a9913062718df107fd0fae25e8ce9120d00ce04584bf0856297433688cf064e1ff41b7887f097a00d46448d1107d600cc18a889b08c6278c46e84290b360ba21f5c5c5058206040518d83117900ce04582ed06de18ec193854912ea0714121822b029e17943a68073006600bc1f584e30676117456544bf897a03ec00c848f03ae0bb435489cd043e16c467344bd8b06163c483448f920e34144814479820e044432788de88db0d34032889c81170ebc0458035039e11e4247832708da0b5400c82b90b9e1f6444187ff0382126c68187ab0a7609a442c80d70a3e053400283b50e4207bc51441499572212a045c4790cea10ac6c68035039e123c01682d50032173c193853b0a3e199c11a8b0f0b1e340c0a18dff004a0ec418487eb14ba1e742af87e501160d9c0a487f30e820d5a252c2bb113911e625e84a50b0611e2252c4a50d4112f625282a50d4112962c782ed054a34ac152842b006a073c1fd845e89370b442614223904e088c31a4075890e038c06e8074891f00d4650847d88da006223cc2d105c911b62cb83de88d7341433a845f80720dbc4ba44518cea212a226ce21007110ce20282e4814f02dc053442b8b1e2a4a056c6f30eee015c26c80ad09f9109655c811a883b07a40dd4405933606f212dc73b04b50bae4d585bf05d5022e4ba80df011510062af83568493092430f87be849301e40be824887ff138c3cf421d86060ee45cb848304390fd607c80f30f59007e2bc80e1003d026e2438d3d00d6255c3aa8cfb17120c340e5809a84c703a42bc826287c30c340e98972874b0c245cb40558af20c0c4638b8d077214f40e58c211486238c3788054870f01e43d6437b896a340a164c227048601cc03c84a314c106161648646830709c40a688a9030a060c14643778c6e2c440bf436591ba1d64467434591ba215c6888a0885ab0b5401a432f8b121712193c5b307bd0b5e33887fc85ab15e400c42cb869a1f32108c6750421044e08987fe854f30dc1d8423f9946226a10ec3030afa180c680416182c20cbc05040658b2e197c16a4035806a23d415d806483c31b5c152894e836f041c69441878b660b5c54b4065806a23d415c806482930b44157413f858206dc0c040e782b6055425e80a1043a1a12032c13f01ce)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c08381411a7a03ca022cc8b119d00f611f8ab9000a0a8c033803d129a34f417184050f360d64056403d80ce0014151803d0b4e316c02d8963038a027419d403d803e0a8c022803d0c7600d469e88dd013a07140f8864c813b019c1518045000a00f404585bf013a09f40668102811731ac01a4045957200145498ab5008a019c0a584050b4e08041fa40458f0e226a01ec2a30032123c2848a5d0b4a1b440168067086500be15180a6800b0ae400240258c6a16441c1871f03de34ba00ecbfb06560a42002c005006a007404f81cf155a173c01289ab005d00960128035003a007c04f81cf155a0cf431d82d50b9e25d413880d513920adc11a853b161e050c332851f11a207b40da811311be035c088838d10c5009601a801d013e073c55685cf13560094017c143037d009600e863b013e0b5401a81cf0b9e007c29d8667046a0c041e5825304d22c3c6e389ab000225d44e482b701ea2bbc4968bcb069e04cc0c14005805e00140128035039e007404f85cf01b226ac4074025805e001401a801d0b9e027c31d82d5039e0a9c0898ab9006a073c00e809f0c760b542e7885906960a9c0894005806a073c00e809f12ea035415b823505fa00140a1889d11a211243124005806a007431d809f05aa073c2e7801f0a76147c4ba8235004a05346e382711392328407480df0c66001437387210e1a07bc08b402f805e00f452e8844807b00bc00e809f006a173c0e789ab007a011406c81430f62237a022c035013e00742e7801f039e26ac31d82d5099a27443528619131614ec1348665083e133c150403d806a027c00e85cf039e18ec16a8dc7161e00f452e87a9008a1f9201ec035003a18ec04f82d5039e173c00f823505fa371c4d5812b0f12030c381874f066234e4212402f807a22740178142807b00bc045801f013e0004141801d006a173c0e789ab0286237c0f6803c8117050c468402f806a00742e7809f0c760b5400f808b0506073c13889750082360c06f80c3005d027e15c81af0ce206bc04f866d006a007441588d0813f027c65181ae836700d42bd8ca2835f0ae410888cf013e226c00e882b0069027e15b82b9013e06bc33a81e1120d06be04f81e1120e027c3698035039e2a4c22f419f8d7a0acc1ab82650bb5027e108809e82c300cc05387fc813f05840d7809f02c203a40d78035039e067c33681c1050106be01a812b039e117a0cbc60d0d462fd42b3416182c2007c019819f0abe04240038067119e23742668196833f00d4650801c832f065c07c81e2832f352c0a04109866a04240b0cc690ff9042620b894d0212019c6ba413181c606a42438db6803b0adc00e40d988a2216205ac1ad00a60f3405a40c19a5e042c0f78ccd0181022e24185d90749007615c801c808b03a46cb819680470f9c04588fc803b00640b08045003a0204089802313622162011c035004602040e081cf01b223441eb840f058225d450480d5036a237a06cc319006900760228161026200744078098803b007c00c8035039e0a0c138800100121f6444187ff11be1594211831912ea1eac46880d7007a22742be8311003a16fc2ec8231033e1a2c1ec80d90c1a19ac32b83c10831067e01a85d904e2073c00f84530b262304456874f1b4e06ec19981e70b7222d200ec0350afa073c4e8853b003a0c0406c403d866a10dc1f386df007901160b08019026200d40228113033e26c404c419f8db2020444181cf04e20ec4468806d072222744b9830703370f142074045826205840228a5d0131065e0748506808b007c01a856f0a36073c1418271000226ac4ba89730bb200941788041046201140a187ff11be234406b841d12f20e0c37386e5033501161388035039e0ec40224161803211a409881610032007c01a81cf1572002404c80010546237c0a388d1016e061621d811d8bce04720a3c7d9003e00d446381471139058600c8ab9013211a401a812b039e01140a181ec808b00d40e7801f0ade25cc17883e10a3601144d585c90bb209c44ba80df080608c4225841d1181036600f80350a3a147c45688750dca03641ec414f85860eca098c1310572123a098c019006a073c3688a9308d5022e1b9847302f101960d281ad09f2061200fc01f05760a1c01a8327003e0194098808b08fa056407281c50c761a34100816100e6089c0a782250c020ea41cf817b10f21882072c5cb16ea15e468180e506f50586045816082b30a7c020413f81fa1eb2098c28705a2022c10082a505620584157815702b601cc11287ad1346383426d4065803e0aec0328286815b01cc53340658116019415187f107a60b441db82b1055e056c1128d1e80cb019400f808b055901961fd801f0d1a00cc17685830cf100ce15182a50ff900be61b853b16d222b200fc02f0cea0194019803511061f64193813105a20ba42cb8903003e02b2098c02f0cea04be1d787fe8107157c0844065805e19d410d8035005e19d4019832700ca1ffc1ef859705aa240c04588830fb209c43d5808302b20f2c0cb80d7025e072c1c1871d026228a40d7886c8263043c098412f8fb2220c1e5819701ae09c43d58b0f025e28a44368ccd03ca0954160813f13ea2f2c1dd8d6b02ce1dd209fc0d50fb2069409981b30dd60d3c09f8b16825f0f2c0878111025e04b429e83bb033e0c044cb419784e2) (ReplayFast.packedGroup 6 0x1ec2bc800514ba01040708085095612742548883113a216408b8b5f04e225d411287ab038a072c12182eb02410216070801f006a01ec2bc8a5d008219d4441889d10b209c44ba81a10f56072c08b8121010a18642a7814d0586182c2e68d0d159e0f0446f84c7086a1442090c1a105de014c01241179106007c01a85790cf618ec18f86e103ca146c070889d10b2331c0f581e912ea0bbc0e28da28097012c00282bb00da00ac100810902f205fc0ab8386821303dc09f404b803e01ec01a82bb0b96286c23b800514ba0104056876f009604160bf817900e605540ce404b806a007c34182bb0af2172c00280d507a603dc07e80d905f605340ca804b0739036607b80fd0f4d02b601a801f0af2172c34180050a36185463f8199162501ee03d8019003e1b6415d806d052d01ee00c846901021ffc4d8885904e202b406c88df00f6282206cc565000a10d4082862701b21c4c3e741058db212a416e40d98102189c5af40ad81021ffc42c888304e200d43d5819a8153007c01a82710f56146c2b780a908f6122434989ab096a14e40e5853112f2186c08589eb192102a6138801f0d0600d428d866b1436245c2eb83db0616164c5cc877313fa1a8c146408b809a002415180050d1a0aec05682e2809b0024003803d800a0ab2004c019003e001c33d8005007a234435486d1001233bc026831508c601d4462800105bd01d653a842f085101360028074807b001c00c801f006a19ec002803d01160cf42be830313ce0ee45c680a908c6363404c829f05da1b443ec87ff01b203a44b0829b13ca365c08188df062a013430d85a0815300d44f38ab90131022e01e8005003e001c00c80350152022c074813101320a7c3e8803f1b1a365c58683e105da146c2b786d102060454140866b039607241f884388207001400f8689083502a600f82a31572216442286d100120b9403385a5080900f60028007003200d414182710082360c01e830313ce231c5c681cb01b216fc0548d8d176d036601a857d043902a601a82830082231c0e289e7000a0a8c17180a7844e01cc3cd403d84e200d400f8d8305060104002803d1b1a022c0748151084625d46cb8b0d03960afc1d380c70e66147413c8c20811700143ff87eb00eb169422b403d803e0004002803d054600b425688df0152227201ec2a3050600f403385a5080a24ec17286d1028d00f6677889c800f00c401e80fb014e001c42580750206203a03ac0a7054a223c31780a7111e00d42e5801f0d06185403a8b9b118901d62d382a50116071462b8124800f00f407d80070062029c3f88075020615843de8035003e219c633848908f615ec06c8417020a186430886ef0dfa1d3c19985b90f82367c3754105879600d42bd88e6820700d42e58be3003d01d601e80fb000e00c405387f1111e169c03a844f01b3007c21088c480eb03ec00f8867006a1a0c30a826c807b001c467803106de00f401888cf000e0dbc67b403d806a007c34186510a6e2b22018c007006a00c407d82a5007a158433688d10ffe03a403a889d03660c0c1e58351009e084c0e2862c80eb00c400f8007007a19b43ff88d100ea2b6c22788de80eb0a94336862f10b100f601880fb000e00d433688d10ffe03a401e81a9090e34f408288df113a110c5d1403d8ffe220c152803d00ea297442c4075806a27b42df833d01d20014141810301b20b2201ec2a5007a2bd442c403d913a169c07482a5050625d40e2820b18ae128c4b440398976080a018c005000e00d443f88cf120e1ff4018802d003200e4082807508ee00f406cc1c501b100f611587350079036601a800513d20afc2e0873910a501d66a480348073226c00f802d0032233c00387fd00721f5443f803501d209c406c8d830212072c6cb81170c2201d208bc01f07b200d40e58271090e360c07480051606365c06e8a130fda199403a8c210d4e16d439382c304310426243875481b300e400387fd119e007c56d88dd0b3a157c00280d9021205f43d681570c3e08544e68636821308ac62b873513461e6c22c40d9800a03640fe84008207277c01a4031920e00c400c80070ffa00e446787d510fe00d408480e30ada25d40e5810282131ff40028907007203a44ba81c501b1040e2438b030f0a103206cc22b0e6a273401ec11f134500c600280070ffa075c35486d118560d94018831508c611ac53a81c5044e0eac0b2821f134500c636880050d52075c4a28e1913820f5401e8005003e0594018838504c20ce201ec6d10d52075c4e68145043e18ac2dd817d0142091c3df812102a605d40694007800e00f407d80050d1a029c15d8ab5015b1e6c03980710c12183a053c0350b962e9c00f403d800e233c346801f007a027e31d809d89e22a4a01ec25f0031001e022803d003e001c19e82a3006a0c0c04f80fb03660f2c336856911be279c2b0866d15f6027204fc035000e00f4151890713ce0cf4016800505c61dbc3cd83f500e622fc253817e807b0114003833d062a00d400f82a3007a03ec33681b1088e37844f3803513da16fc00282e30f3601cc26d86090fd102762238de1000a016c10087e8807b00d400383030ae20cf4151890719de006418f83cb15720b8c0948404800f08fc0028045007a0a8c09580670abe001c02d87c502121dc401c81e511ba1eb413882e30582)) (q (ReplayFast.packedGroup 6 0x3145b580dd00822f9c44b86a706e20b0c3f2811b108900be52e8041000a00bc018804d038a025c39a822b160a0e240ad87e5156a18dc3cd4097806a074c00e802b0af22c346cb8b33004e02540818b8d0a5e09e2026c035003a00ac2bc8b0d1b2e2ccc0138005161e106a018c04104fe03c406f801d0056007c01a85791bba030c5878027000a0dfc184841a805f18ec015867b004e007c00e84f115261ffa015c01d07f600c4013c01f0d060fec00e803517e2013200ec027005e007401588ce81132ad452e8201059a1e6c1fa820500e60d6c3714027804e08ec00e8005004e0a8c17680cf156a241c3cd82bb00e6080453383f50a1a0162013c02b004d01be2908362804f009c346802f0cf101660bf817900f2055c0ad80130f590126039863709d20dda013c0270056001400e8113006a241c3a686d3093e0ba4024879b113618f45f782ab0d7e2372013c02b000a0074017890707d216f439a81c508bd00760178027003a07540a4401d805e009c00e8005006a01642be82d5111e0224031891080b3009c01787f100b2001452e884b00de007c468801d10ce1ef401a8a1b08ee022446680ad0ede02cc06a8096816705fc0bc807902ae1e8a04bc2710f5625d40e5807a81131b6411e83e300e621e41bb407b829a17b460b8277027901be00f8027005e01644688295081e0da43cd4059803a00bc013800509660fa412585e5023e219201ec035000a228433489d9061a0452013c03d003a001401a802700321b64549811301d201640378163047a01ec039876880b303a4040875913be237c03d843d07ba169428c8059143101be04088830fb216fc1cb8911113a15f418189e50812072c0e983ef07e23672013ca5d004e0a8c07e80cf007f03640f64027803a0014089803f004e21642598088804f00d400f857916d600740138b9706120c3403786d3047a0ba405182c1008203a40c5875480df2dac3ec806f07de2e5201fc113006a15e400e802f000a11dc0448d8d004e00fa044c85907d207fc3be403f803a007c01a80e9054e09c445c8088804f010413888a0803b00740178931000a00bc00e87bd0cf6007c04086d3136a233416a8a931096313c3f88975038a1cd414e83e90b7e092c4328049078d007615d80b30226038c0028097003a009c00c80810db20f744e080630e26077405c4027803a02cc04b8113004e00fc4da8005021e127c25787550a262c1201fc035003a02cc08980e3081a0c342bc840b1c222ccc01f806f806a33ec2bc80950ea9007604b801d00321b641ee89c10b7e020444187d90166044c01a89b110b209c4037856f07460ba446f82c1141101be13884910902038c00f8035054e074c0e58c3d02d20ff42978aed0cd61a24460401d812e02cc089801d004f02cc089803501c600fc5998579012e0cf403782a714ba30f401381cb042e216200ec477003a26d4087c00507d2179412586d300922c1200ec0350af2038c00f847707d216fc369803f0342021417482c1021e157c00e410f81c6007c599849109020b0431886fd0eee2cd413d8ace812f02cc08980e3006a043c04b89df00f5025e08780b30226038c01a80050af2025c67d8b33081a3844205830d060622743d98a0d093e12bc0e2809514ba1cd4582410f8166044c071801f006a11dc2408491012e006403d80810db215f418187d91106279460f84091362074c0e5866107e2216446086e505d206844d6877905822cd435640978166044c07180351666025c5108669007e06e204bc0b30226038c01a801f166615e433d8005113a1ecc36983e900de297404b83c7108902ce059810f023204a623480188233007c6338034821f2ae407e80ef12ea03660e280cb8546185a059c47709262ae407e80b3006a15e42be82d504b201ea059c03501de1244240849308ee0a0c06c827112ea01041f68c1f175a05a459980b304b20064065809481fb0d2c42c40d98926036407bc34b11bd036622082a3156a0b043cd81b710d902ce1a5889c812b00d40e5801f18420e0c46088e30c2218c4585863f01661f02037c5cd0b822284334827304ea2e544ec848100dd0216002801f006a146c30a89130a9501ee1be88988097080407e402f80f6012c04a8085005d02560258449000a078404a8211057601b4100810901f902560028a5d00f600d404a85cb003e012c22483fb14360aec23b8041015a157c3b780fd07a603dc30680d9006a007c2e58579000a053408c810e81fb05fc20a817900f2055c17c40f781ee03f417d8392821f09c401a85cb0af2007c6e382bb14360a3452386311a1a042c087846709ae12543bc8c211ad5025652e811300f600d42bc801f0096112419e83fb000a19d43ec888310b209c43d580950a3618545ec86e112260f1419581e902520b142a585bf0b9a04cc0e28973057a25d2099c6750892090c11082e9026601dc3f4805f06360d742868414826709f444287e88253343421888de812b007c01a804b0cea220c3ec80050abe11e43b7886d058a0b0c04a806d0243045c09040959452079413887ab01c225d40e281cb041a009402781a70269012e03d804b012a021615d8084819f1b4c1764085957218ec55a8a930da6033c42c404b809608440258005022602140368675024b04841008116824307440bf411781ee03f43f44085806a) (ReplayFast.packedGroup 6 0x53421187bd010a09c43d5868d0046009c0e581ad004900ae2df8003000a006c100802b049200e2015c005001e04ac037802f0092136c4428100804f007c01a800f003a000c00b857900821a340028023038a00c42118085006a074c0e5801f003a15e40028423029a0b2c012854b01ae0f441c185010e3a1a8c7314023806a001461b8d030a761eac15f80d70a3e2d1a010c6750005005e346801d000a002400c84b90d51000e52e8035004e005c00180050042146c2b781d100461c441128374804700140924021801e009c00b800310b200ac002801f003a00d4211800111be1f640e8876f0042045c1ba8023077a089444e8579079627d412381ad0b7e0342015c027002e000c002847700431dbc0904003803e1a0c007801d006a010400180990af2172c08c84e10626039413f8815049e13ca001c01f003a1a0c01a801b0002108c13887ab0006146c2b780ad015219ac010847b09121a4c4d584b5039636240858d2f026e33340f584f50eea186c352402184e2007c3418035003a146c335801b01521eac2118a1b122e01342eb810b1a5e0fdc66681eb0ee9000e00e8021000600ac23d84890d2600d42be801f003a09c43d5842300021a0c00d8071039609fc294866b01163622038c035003e007413887ab0002006c4ba80d7115a369c29f888b0e920c3a015c035003e09c43d58a1b009a14cc06b89748007008401a801f003a09c43d584230002006c0158003009a11ec244869306f622b40e58c210135013601a801f003a1a0c0028a1b122e175c0474003803a007c001810b01820b0c436402b84e2007c01a801d0f56108c026847b09121a4c25a802b06f5013601a801f003a09c43d58683000a286c48b85d7011e0f6c06b810b0dfa04dc3c1886c804300d400f801d04e21eac21180010d0615e42e584e106260084072827f0057072c03a4017803623443de8027001e212c00b80ad006a04ac00e801f0002231433d82710f5602a419e83c5062a118c5e8802b005d005e00d800f004e212c02688cd11a2005c002801b006a007442587bd003e1dbc13887ab08460004462868301aa0a040e5807108f6122434980910afa14a4447866b012e0b0c01281ad026e042c3b9809b8dce222a04bc01f1936065c523409181aa006c425801f003a000446287bd0cf604ac03a833d08c62f4452c832b058616e40124075803a007c03a808b821604dc4368139035a053a03ac01b006a22b44bc8538809301243cd4071803e1a0c00d87bd003a00d40028a1b122e16fc2eb808f04fa02fc3d1404d8036234400e801f00021ef401a85790b9613841388021029a1eac07284b503960cba013c04d042201340138005009a01c404580fb00320804084805900ea076c112824700e605cc076408b803e185401a801d0d0609b2038c005009a01c407d80190ed61dbc084807580b20edc1b989a280e3013433880050ede04240028059003e00d423b8c66805f006c00282010165003e52e801b001e0e6c0178035001e00cc2b7801d003e19ec002801b0cea1ef4425800101161b841518cef156a05bc0f2833d0f360c7c03980bb14cd003e017800500e2003c3ce87ff05ae02b43fd83d30096076c112824700e625a2007c02f00e2007c00e8671016e003c03a8001012209c446f82a3156a10ec1608aba80eb007403a801e8123007c3418035000a02dc28d82710cd6041401a801d003e000400d84771436245c2eb8ab505820a346c780c907f1003e0388671000a007400f8a93156a13c405b867100b21e6c1b980730a5a1a64007407180361fc4026867b00e10136003801c805f29740178675005e00b401982d5003a007c00d87f11096233400088c504e20a8c55a82c10c62363c55481e50802223c022804f0742276c1044045803a0f2c01a834f0a7a0ccc18083c2806719d4346801b008900be0208033000a006c01787f10ffe1f941e9801f003a00043f9800500361fc401a80230fd615f401087fb0ed6012e02583b7009a05e2010c01f0d06007401a85cb079613840a6831301ea008431f4023803a008c00f402f806619ec00f801d005e01d604f8098805f19ec03880b7003a007c000802f11be0a8c549843b023a13c2017c01f003a000433d8071152613c431d802e80e3007400f809f011500ce00d801d000e113416b8033003a001c00f8671016e058454984f100e2061446e4071816e2ad41608271082e0cdc03881e50526041c371879a80e315941ca404d82b6347a025c4b706e6347a017c005016e0edc017804b02f210ec0ad88db0ed626e2017c005016e0edc00f8683003a0dcc017876b0b4626e421d8074805f007400f867b11b613c421d8aa114b1005e002801b003a1dac038879b005605fc0bc80b300fa056c00b402b800a007403880e70561009e3388856803700741fd80270012297400d802b006a0074026802f02d61ea2026c01b02560fec6c6403d844e01cc037402f803600ac01a801d01d2098c04d8005006a006c00e802b04c615e40178027007a0a9c0e2803184561cd412b8b04805f007401580350036009c0b588588037007c0158035003a15e40178487018a2dac06e801b01de365c2038a130cca024401882830f122f9c44b86a706e2203a018c02b006a15e4017801d003e121c0778a130122103417e84070cca365c69e89e70036))) (q (q (ReplayFast.packedGroup 6 0x4c432402b8db20f7400f865c80030034193800d000200ac026846900320ae442c822f050a026c06a80f301f225d43f480370cfd01461668ab4809b0034000802b000a0ae446888830226216444e803581d225d445c8239039a071c01a840f003215fc03d403585821e6c43686a7014609041da402b800a00540138031002600d40674001801a0cf404d804d00a200ac15c80008057015419e802a80ab103c36c806307ba146421e82b911be07d40894051801a0cf4026891100550136002801b003e009c01880190006004c01ac2ad10c9004e25081fe801b005c006890700260ae415d800d0047006c1d680b88027003448382b9001a241c3418005119e0aec2428ab70035003600b800c801f003c010400d800a003442585d510b10036006801300460104138803500320ae4001828507960134138814d04d218fc306809703ca0a2c147818d104d0136097803d84e208e41d84035869a165c04b8a8305b100ae00c82b90005008e0208023002a023c2df801900560aec2438003050a27d41e5814d034500ae156806100061ffc14283cb01d209440a686470e761ca2011c33d00aa00641568002802700144688271001a004c15c809b000a008c4478337002a023c1c985bf180a0062011c005118a1ef400880550fe200645048171051e079412a8035012a1ee4027832b06aa1834601813b11ca02cc0d684f70b7e1ca432140138572004c00c8271000a008c2df802700622194271802b111e15fc1e5863f0c1a0b44014402b88022b7c1ff40238176001405980150b3a00ac3d182d100ed004e1a6859706cd003600b801301b6004c00680230b7e0014026812b057223443ec888310b2011406082b703ee0a1444e80c3079603d4134803c809b16fc00282b911a21ffc42c8045018203a40fb8551050a0f2c4ba82330c8d008e01180130572216404d803b85462ad4160879b159a2aa2011c00500260ae446887d90ffe220c42c82b701d225d4586809b038a071c0e68233046e008406382fd06be2e34231889d0706296405a87c08027003400280130b7e009c01880cf143612144324013801a004c00ac0050176035c0594013802602ec059808b0486003c17c822500290036006803b0046003400f809c807b18fc0c18d9517cd008e006802300771b7c151809b014a0d040264023801a0de4008800501360a8c05980a5064900361c28379000a003423b846f08e2008c2df8a1b008223443ff88590eb2062446f803b0bd21594158835f0dbe0b3c2318127085900ee46f800511a216fc00f807103ee0a1403a825107960342011c02301b60034238846f0dbe00ec0028463085a024c093403b800a022c2ce8534804700140068177003702ec01e400d800a0e141bc80d9001a17a431d82b911a21ffc098800501b9003606c800d00a201ac0ff400d81b2007c1c280050036008c290811f033e176c07f846307260034050876f00760e044168475084e034a06cc0d9000a0adc06ec22d02b60aa206dc2b9071d01ae15d806b1c5e216206cc00501660bf408f8c4f0576255c468400d89ca0034216403f807e035e6dd8226819f009c0188b5e80a301443f2401d803a0062064c15b02f5000e00181f280030c1400040c58a560002060c3c9000102fe2f780008177154c00040118022000205ccd23000102de0018192816716a400040ad8006177a054c20f000102966398000813f0db4000409b8ac6000204bc7d30001025639180008123000c1a3408f8e320002045c329000102163ad80008107145c000407591560002038c3bf000101363da8000808b335c00040438e36000201fc2e7000100e62fe8000806b17ac00040338bc20002018c45b000100be0ec8000805b077c000402b863a0002013c4130001009619180008047151400040218a8e000200fc5f1000100762cc80008037150c00040178ce60002007c317000100262cf8000800f19bc00040058cee0002001c5270003000400e80070002008410840018002006c43380030576036a000c01b001e005c0a4801b002e1ef4007801d003e00d433d800300020084002856f00121b8431d861502de0a8c0f281e907b22f8c32685c10b9a07140218974800b007400d8017001e0084468802d119a007c00088c50046223c1e5803505aa1ef400180f5137a0014471875106660d2429b8c2912e9008e222806701060cd42af8d74802f005c55c800e80430aec0014017801e19d400180170576216200bc003057600fa007c0030036003c3f88c4f002e29744254017803a000c0d4801f186a01ac15d801b0f7a00d4138897502162eb40108008801f297400b4005803a0f2c00f8001000a18fc00780d0802f19d4001801705761ffa00bc01d003e00d400181a9057603843ec885904e20a0409b8c350f56042c00b80218af2243c04a40178006038400e81a9003e04dc085803504e21eac15d87d90502072c3738383003630d46288d890dca071409e89030042146c2b7866b11161a2400b4021809e1f642b28479041a22740f280530f822aa200bc017091614e41c58502802f007400181a9003e30d400280a516f20e5c281400f8c22003a001c01b0006219c33a800311062974001801f0d06210417b82f507e5000e52e8002801f305c0224003800600cc00f8035001e007400180170af2006c010884b0056) (ReplayFast.packedGroup 6 0x5c00880190002007c36c801d010a000c55c82a30176016c05f83e3041601fc268400b801a008c012800b00021854089800f002e0004004889d10b20a7c023400f800200240888cb900e9002e15c8001001200340058023002e15cc30a800f022622741968cb9179e15640838111058207940918858801f003400580230576000400486831626135426986150ae6326c1608dbf00360b8c2618159001e1f94422832d197225ac2ac810d0a46095441b82c70162314a007c0010c2a326c16082e302b201b41568683017615cc004803d0b7e170c2e882270ebe164c03e874706d60cb41e780b6801b008c013800f001a1e5400a82b901ed003601482b90002185400b8ab905462164006805101aa0812014c0170023004455c8859002b02ec065401180022ad41608c7e801f009c0118015056e005c00280010ae618546df82b90ffe234407488b90022003c3528af308ce064426b84970eca1dda00ac0010052008c00b80270ae618540048005189e36fc15d87d9113a1ffc4688a5d10b209c40d0803d005600b4330868b167a0052016c0010c2a1a945798b3505860572015c1a716c900a601180270002005c30a80050036220c3ff88d101d222e43528af3165a064426b87770e620afa00dc2ad006e006a013c0230252009600582b70016008c00c8005010200242a880811b1a0ae43ff88d1136200d404c400b800200940118019004e15dc000801f0db2007404180850176195405f82fd07820f8c1a8804f0072083414f84a304ca07ec122800b00fd009e04080090949009600c802300071b6404283e3003a2a4c17482d30005008e00b8025120e0aec01286a1004a00ac011402594ba005c01583af004a00ac0048033004e154401482b90ffd00a602082b910b20b4400080090ae60bcc27383cb011a00b45e583bb098e059c26c80290ef61834361826b0a1d00b60008271034a06b4413886d117a04b40e68974804f00b401387ff003600c415687f107a6012a013c001079602ec2b980410c76002401f8181014601cc11385bf004e191c129802f07ca1ca405e81a5031e24da01fc04100020f2c2b9801b0b7e18fc30684dd005f00041e585731796019427d402d801222741688009055a223c0168027006222ec1b981fe805b1c2c05d822700ee01e43bf4025805611f2001c025000500ae00b802b120e00bc0168ba70b7e0ae431d84f1057600ee17480bb014d00b60158907057200b2015c03b0c7613c4549802a807700ac01f8ab90572216400e803a807f00bc0158ab907f6000400482a30032007405d8083003e082c6dd84d080572974015402d808600ba015c001005e002401586150ae600b4020803f07961914022804d055a2162026c0f50a9e1ca2022c0af0156261451187fe805700bc1fd80091b1a010c15c82b70aa221643ff87b7003a03a4015404387f6000e0048002807f0024156889c8067000415d81aa805f005c00288d10572000446880090d06000c31d8af309e22a82001c0bb00320074001402d800215cc15c8353113900ae0008975038a07340e38237046602d445e82c305b500960008009003e020c05d8227004a090c03984a300d20832008cb490451003e00085730cfe1d52006c0010ae619fc4ba4009802e00cc0f0801100660c9c01787ff005a240c000800d005e241c2b98615056e0004004800d01c21f640078a5d0176013442c81a1007a16fc0458243005601fa01ec14d0a9500b60068033056e00b2019c0330023003415b8010806700cc01788df001a00142c24033805e00cc137800c806700343ff88830fb2105c42c800501222342017c2bb001b001c0064021910a0152006c03f001a008422a8ab900120a8c033885900ba033413887d7005e02a2010c021007e241a010c00d007e00043ff8883004200cc481800511a203a401e8859030e0a7c30a88b908c100f6000857301d2220c13883b1038e073401e807a806700041ee86d91222057c031804500661454075833904ce103a010c02100a500fe15c8021007d00b600f8910801b003455c8001001a0024151806700a206f2010c00901760a7c62b82d30985003600686a114ba00340218021038a0ae43ff8da110b10086000802d00120cf415c87d911061ffc42c80e900422d7c4ba8b0d018a08cc11c80190ae61cec4a44021800216ac13880e912ea2c340e381cd078a015c20682fd19c2008202bc48310a623041d386f700ae021a016c6df00be00bc016838080bf00040ad86df070a0024030838100be08340fd86af132901860ad83850012070c1b189330d5e0ad202ac15b019209340bc400d94ba0032029c1d1009b000400480bb0c121d4c0fd820d1266017c14c87e88087001452e88d1007f0ae4006402b894624ca007c0bb0012009c007400d8002002405d852100de08040fd89328003001c000800d03f2026c14f809f0086082a006c6530003005c0068001120e000415d82b90172006a006c001120e003412e86a10003005c000800d064d005605686890b5d000e00f803e80030004006804d10b20adc00288d10006227444187d90176023c00c857f002a16fc067814d08ca00ac06587fe805715fc07781a10a961844015840d14260bfc5be8053034e288a015c49102da1dd40298a228007026c19e800300320adc015404d8576000201bc0270062)) (q (ReplayFast.packedGroup 2 0xec00980b880030004001802300120aec00282b90176002c17080490592128405c400b8006008c00584b1094218144d1400b8176000c1008059004202e413e82270f5a01f4355400380460c9c011800d0016000c0948001157215cc004834b0002185444e8859065a32e45e782890ab1000e011800b0572) (ReplayFast.packedGroup 1 0xe008c0018001000a005c1a14005802e241c15c82a30111000652e80030002005c48340018002000c01182bb0572))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2431716 : (runProg 6 (evenMask 217) (s2431716,get4 s2431716 0) p2431716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h59 h64 h80 h84 h88 h93 h96 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2431716 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3959,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z1005 84),Z2126,Z2800⟩,⟨⟨(R Z296 u69 69),Z4098,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2336,(R Z3103 u123 123)⟩,⟨⟨(R Z490 u90 90),Z4162,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3385⟩,⟨(R u7 Z707 7),(R u101 Z1898 101),(R Z2670 u20 20),Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1054 93),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2829⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4114,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u96 Z1426 96),Z2359,Z3226⟩,⟨Z532,Z1756,(R u57 Z2499 57),Z3505⟩,⟨Z759,(R u101 Z1935 101),Z2690,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1123 u88 88) u94 94),Z2256,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z389 1),Z4130,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1553,Z2378,(R u96 Z3294 96)⟩,⟨(R Z593 u80 80),Z1821,(R (R Z2567 u58 58) u178 178),Z3611⟩,⟨(R u65 Z849 65),Z2011,Z2754,Z3923⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4082,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1171 71),Z2274,(R u57 Z2924 57)⟩,⟨⟨(R u26 Z452 26),Z4146,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u96 Z1639 96),Z2415,Z3319⟩,⟨(R u93 Z644 93),Z1868,(R (R Z2642 u113 113) u123 123),Z3689⟩,⟨Z909,Z2056,Z2780,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u84 Z1017 84) u88 88),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2804⟩,⟨⟨(R u7 Z314 7),Z4102,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1358,Z2343,(R u57 Z3116 57)⟩,⟨⟨Z494,Z4166,Z494,Z494⟩,Z1729,Z2472,Z3424⟩,⟨(R u7 Z716 7),Z1905,Z2678,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4005,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1064 93),(R (R Z2217 u105 105) u123 123),Z2834⟩,⟨⟨(R u7 Z339 7),Z4118,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1440 84),Z2366,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z545,Z1763,Z2545,Z3545⟩,⟨Z771,(R u101 Z1939 101),Z2694,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4040,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1127 u94 94),Z2260,Z2886⟩,⟨⟨(R u1 Z402 1),Z4134,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1577 u29 29) u32 32),Z2383,(R u96 Z3299 96)⟩,⟨(R Z597 u80 80),(R (R Z1839 u44 44) u164 164),Z2594,Z3637⟩,⟨Z871,Z2026,Z2760,Z3927⟩⟩,⟨⟨⟨Z189,Z4086,Z189,Z189⟩,Z1186,(R u37 Z2281 37),(R u57 Z2928 57)⟩,⟨⟨(R u26 Z456 26),Z4150,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96),Z2427,Z3324⟩,⟨(R u30 Z662 30),(R u37 Z1875 37),(R (R Z2646 u113 113) u123 123),Z3706⟩,⟨Z932,Z2060,Z2786,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u84 Z1021 84) u88 88),(R u122 Z2157 122),Z2808⟩,⟨⟨(R u71 Z319 71),Z4106,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2347,(R u30 Z3168 30)⟩,⟨Z503,Z1735,(R Z2483 u80 80),Z3443⟩,⟨(R u7 Z725 7),(R u37 Z1910 37),(R u84 Z2682 84),Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4009,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 Z1085 30),(R Z2221 u123 123),Z2841⟩,⟨⟨(R u7 Z343 7),Z4122,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2370,Z3257⟩,⟨Z551,Z1788,Z2553,Z3599⟩,⟨(R Z782 u32 32),(R u37 (R u7 Z1962 7) 37),(R u37 Z2712 37),Z3914⟩⟩,⟨⟨⟨Z156,Z4044,Z156,Z156⟩,(R u7 Z1137 7),Z2265,Z2899⟩,⟨⟨(R u65 Z424 65),Z4138,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 (R u93 Z1583 93) 96),Z2392,(R u96 Z3305 96)⟩,⟨(R (R Z623 u5 5) u29 29),(R (R Z1844 u44 44) u164 164),Z2613,Z3645⟩,⟨Z883,Z2031,Z2767,Z3931⟩⟩,⟨⟨⟨Z285,Z4090,Z285,Z285⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2311 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u26 Z460 26),Z4154,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u37 (R u1 Z1666 1) 37),Z2435,Z3351⟩,⟨Z683,(R u37 Z1885 37),Z2650,Z3746⟩,⟨(R u84 Z944 84),(R u57 Z2074 57),Z2792,Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1044 u5 5) u29 29),Z2181,Z2815⟩,⟨⟨(R u71 Z327 71),Z4110,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1390 u89 89) u123 123),Z2354,Z3198⟩,⟨Z519,Z1752,(R Z2487 u80 80),Z3472⟩,⟨(R u71 Z746 71),(R Z1931 u166 166),(R u84 Z2686 84),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4013,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u30 Z1094 30),Z2252,Z2858⟩,⟨⟨(R u71 Z364 71),Z4126,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 (R u26 Z1518 26) 30),Z2374,(R Z3262 u123 123)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1814,(R (R Z2562 u58 58) u178 178),Z3604⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z1988 71) 101),(R u101 Z2736 101),Z3919⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4048,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1149 7),Z2269,(R Z2909 u88 88)⟩,⟨⟨Z444,Z4142,Z444,Z444⟩,(R u96 Z1588 96),Z2408,(R u96 Z3310 96)⟩,⟨Z632,Z1861,(R (R Z2619 u59 59) u179 179),Z3665⟩,⟨(R u84 Z894 84),Z2052,Z2772,Z3935⟩⟩,⟨⟨⟨Z290,Z4094,Z290,Z290⟩,(R u57 Z1251 57),Z2330,(R u122 (R Z2998 u90 90) 122)⟩,⟨⟨Z477,Z4158,Z477,Z477⟩,(R u101 (R u65 Z1692 65) 101),Z2450,Z3372⟩,⟨(R (R Z701 u80 80) u94 94),(R u101 Z1891 101),Z2658,Z3753⟩,⟨(R u84 Z952 84),Z2086,Z2796,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3961,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1010 84),Z2135,Z2801⟩,⟨⟨(R u7 Z304 7),Z4099,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1341,Z2340,(R u57 Z3106 57)⟩,⟨⟨(R Z491 u90 90),Z4163,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1726,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3386⟩,⟨(R u7 Z710 7),(R u101 Z1899 101),Z2674,Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1056,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2830⟩,⟨⟨Z334,Z4115,Z334,Z334⟩,(R u96 (R u84 Z1437 84) 96),Z2361,Z3231⟩,⟨Z535,Z1758,(R u57 Z2503 57),Z3506⟩,⟨Z762,(R u101 Z1936 101),(R u84 Z2691 84),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4037,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1124 u88 88) u94 94),Z2257,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),Z4131,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1571,Z2380,Z3295⟩,⟨(R Z594 u80 80),Z1822,(R u122 Z2578 122),Z3613⟩,⟨(R (R Z859 u89 89) u113 113),Z2022,Z2755,Z3924⟩⟩,⟨⟨⟨Z185,Z4083,Z185,Z185⟩,(R u71 Z1172 71),Z2275,(R u57 Z2925 57)⟩,⟨⟨Z453,Z4147,Z453,Z453⟩,(R u96 (R (R (R Z1653 u80 80) u88 88) u94 94) 96),Z2420,Z3321⟩,⟨(R Z647 u69 69),Z1869,(R Z2643 u113 113),Z3696⟩,⟨(R Z915 u90 90),Z2057,Z2781,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3968,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u84 Z1018 84) u88 88),(R (R Z2142 u58 58) u170 170),Z2805⟩,⟨⟨(R u7 Z315 7),Z4103,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2344,(R u57 Z3117 57)⟩,⟨⟨Z496,Z4167,Z496,Z496⟩,Z1730,Z2473,Z3425⟩,⟨(R u7 Z720 7),(R u37 Z1906 37),Z2679,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4006,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1067 93),(R Z2218 u105 105),Z2836⟩,⟨⟨(R u7 Z340 7),Z4119,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u93 Z1487 93),Z2367,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z546,Z1765,Z2547,Z3546⟩,⟨Z773,(R u101 Z1940 101),Z2700,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4041,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1128 u88 88) u94 94),Z2261,Z2888⟩,⟨⟨(R Z410 u137 137),Z4135,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u96 (R u93 Z1580 93) 96),Z2385,(R u96 Z3300 96)⟩,⟨(R Z598 u80 80),(R (R Z1840 u44 44) u164 164),Z2600,Z3639⟩,⟨(R u26 Z873 26),Z2028,Z2764,Z3928⟩⟩,⟨⟨⟨Z247,Z4087,Z247,Z247⟩,Z1198,(R u37 Z2287 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u26 Z457 26),Z4151,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u96 (R (R Z1657 u80 80) u88 88) 96),Z2430,Z3325⟩,⟨(R u30 Z664 30),(R u37 Z1876 37),Z2647,Z3742⟩,⟨Z935,Z2061,Z2788,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u84 Z1022 84) u88 88),(R u122 Z2159 122),Z2810⟩,⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1367 u59 59) u155 155),Z2348,(R u30 Z3178 30)⟩,⟨Z509,Z1737,(R Z2484 u80 80),Z3449⟩,⟨(R Z728 u143 143),(R u37 Z1911 37),(R u84 Z2683 84),Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u30 Z1087 30),(R (R Z2222 u105 105) u123 123),Z2843⟩,⟨⟨(R u7 Z344 7),Z4123,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2371,(R (R Z3258 u123 123) u125 125)⟩,⟨Z557,Z1791,Z2554,Z3601⟩,⟨Z811,(R u37 (R u7 Z1971 7) 37),(R u37 Z2716 37),Z3915⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,(R u7 Z1139 7),Z2266,Z2906⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4139,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u96 Z1584 96),Z2394,(R u96 Z3306 96)⟩,⟨Z626,Z1846,(R (R Z2615 u59 59) u179 179),Z3651⟩,⟨(R u26 Z884 26),Z2034,Z2768,Z3932⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2317 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z467,Z4155,Z467,Z467⟩,(R u37 (R u1 Z1672 1) 37),Z2437,Z3352⟩,⟨Z687,(R u37 (R Z1888 u5 5) 37),Z2652,Z3749⟩,⟨(R u84 Z947 84),(R u57 Z2076 57),Z2793,Z3952⟩⟩⟩,⟨⟨⟨⟨Z35,Z3976,Z35,Z35⟩,(R (R Z1047 u5 5) u29 29),Z2185,Z2817⟩,⟨⟨(R u71 Z328 71),Z4111,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1391 u89 89) u123 123),Z2355,(R u122 Z3201 122)⟩,⟨Z523,Z1753,(R u57 Z2490 57),Z3488⟩,⟨(R u71 Z748 71),(R u101 Z1932 101),Z2687,Z3868⟩⟩,⟨⟨⟨Z87,Z4014,Z87,Z87⟩,(R Z1099 u150 150),Z2253,Z2859⟩,⟨⟨(R u71 Z367 71),Z4127,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 (R u26 Z1519 26) 30),Z2375,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1817,(R (R Z2563 u58 58) u178 178),Z3608⟩,⟨(R Z833 u145 145),(R u101 (R u71 Z1997 71) 101),(R u101 Z2742 101),Z3920⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4049,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1151 u151 151),Z2270,(R Z2910 u88 88)⟩,⟨⟨(R u26 Z446 26),Z4143,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u96 Z1589 96),Z2409,Z3311⟩,⟨(R u93 Z635 93),Z1865,Z2630,Z3666⟩,⟨(R u84 Z902 84),Z2053,Z2776,Z3936⟩⟩,⟨⟨⟨Z291,Z4095,Z291,Z291⟩,(R u30 (R u26 Z1293 26) 30),Z2332,Z3052⟩,⟨⟨Z479,Z4159,Z479,Z479⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3375⟩,⟨(R (R Z702 u80 80) u94 94),(R u101 Z1892 101),Z2659,Z3754⟩,⟨Z969,Z2117,Z2797,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1011 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2802⟩,⟨⟨(R u7 Z305 7),Z4100,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1353,Z2341,(R u57 Z3110 57)⟩,⟨⟨(R Z492 u90 90),Z4164,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1727,Z2463,Z3388⟩,⟨(R u7 Z713 7),(R u101 Z1901 101),Z2676,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1058 93),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2832⟩,⟨⟨(R u7 Z336 7),Z4116,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u96 (R u84 Z1438 84) 96),Z2362,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z538,Z1760,Z2511,Z3519⟩,⟨Z765,(R u101 Z1937 101),(R u84 Z2692 84),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1125 u88 88),Z2258,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z396 1),Z4132,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1572,Z2381,(R u96 Z3297 96)⟩,⟨(R Z595 u80 80),Z1824,(R u122 Z2584 122),Z3632⟩,⟨Z864,Z2023,Z2757,Z3925⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4084,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1174 71),Z2276,(R u57 Z2926 57)⟩,⟨⟨(R u26 Z454 26),Z4148,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u96 (R (R Z1654 u88 88) u94 94) 96),Z2421,Z3322⟩,⟨Z652,Z1870,(R (R Z2644 u113 113) u123 123),Z3701⟩,⟨Z917,Z2058,Z2783,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3969,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 Z1019 84) u88 88),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2806⟩,⟨⟨(R u7 Z316 7),Z4104,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2345,Z3158⟩,⟨Z497,Z1732,Z2475,Z3427⟩,⟨(R u7 Z722 7),(R u37 Z1907 37),(R u84 Z2680 84),Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),(R (R Z2219 u105 105) u123 123),Z2837⟩,⟨⟨(R u7 Z341 7),Z4120,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2368,(R (R Z3237 u59 59) u191 191)⟩,⟨Z547,Z1773,Z2548,Z3551⟩,⟨Z776,(R u101 Z1941 101),(R u37 Z2703 37),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1132 7),Z2262,Z2893⟩,⟨⟨(R u65 Z415 65),Z4136,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u96 (R u93 Z1581 93) 96),Z2388,(R u96 Z3303 96)⟩,⟨Z599,(R (R Z1842 u44 44) u164 164),Z2604,Z3641⟩,⟨(R u26 Z881 26),Z2029,Z2765,Z3929⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4088,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1203 u20 20) u32 32),(R Z2299 u173 173),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z458,Z4152,Z458,Z458⟩,(R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96),Z2432,Z3327⟩,⟨(R u30 Z668 30),(R u37 Z1879 37),Z2648,Z3743⟩,⟨(R Z938 u20 20),(R u57 Z2067 57),Z2790,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R Z2165 u105 105),Z2811⟩,⟨⟨(R u71 Z321 71),Z4108,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1388 u89 89),Z2351,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z512,Z1749,(R Z2485 u80 80),Z3469⟩,⟨(R u71 Z742 71),(R u37 Z1912 37),Z2684,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4011,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u30 Z1091 30),Z2250,Z2855⟩,⟨⟨(R Z360 u136 136),Z4124,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2372,(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z567 u28 28) u140 140),Z1799,Z2557,Z3602⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1973 7) 37),(R Z2722 u181 181),Z3916⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4046,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1146 7),Z2267,(R Z2907 u88 88)⟩,⟨⟨Z440,Z4140,Z440,Z440⟩,(R u96 Z1585 96),Z2401,(R u96 Z3308 96)⟩,⟨(R u93 Z628 93),Z1848,(R (R Z2616 u59 59) u179 179),Z3661⟩,⟨(R Z887 u20 20),Z2049,Z2769,Z3933⟩⟩,⟨⟨⟨Z288,Z4092,Z288,Z288⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z470,Z4156,Z470,Z470⟩,(R u37 (R u1 Z1677 1) 37),Z2439,Z3353⟩,⟨Z696,(R u101 Z1889 101),Z2653,Z3750⟩,⟨(R u84 Z948 84),(R u57 Z2080 57),Z2794,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3977,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1051 93),Z2188,Z2821⟩,⟨⟨(R u71 Z330 71),Z4112,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1393 u89 89) u123 123),Z2356,(R (R Z3208 u94 94) u125 125)⟩,⟨Z526,Z1754,(R u57 Z2493 57),Z3500⟩,⟨(R u71 Z749 71),(R u101 Z1933 101),(R u84 Z2688 84),Z3895⟩⟩,⟨⟨⟨Z88,Z4015,Z88,Z88⟩,Z1108,Z2254,Z2862⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4128,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,(R u30 Z1520 30),Z2376,Z3292⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1818,(R (R Z2565 u58 58) u178 178),Z3609⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),(R (R Z2748 u113 113) u125 125),Z3921⟩⟩,⟨⟨⟨Z182,Z4079,Z182,Z182⟩,(R u71 Z1167 71),Z2272,(R Z2911 u88 88)⟩,⟨⟨Z447,Z4144,Z447,Z447⟩,(R u93 Z1592 93),Z2411,Z3317⟩,⟨(R u93 Z637 93),Z1866,Z2639,Z3668⟩,⟨(R u84 Z903 84),Z2054,Z2777,Z3937⟩⟩,⟨⟨⟨Z293,Z4096,Z293,Z293⟩,(R u30 (R u26 Z1294 26) 30),Z2333,(R u122 Z3089 122)⟩,⟨⟨Z484,Z4160,Z484,Z484⟩,Z1712,(R (R Z2457 u44 44) u176 176),Z3382⟩,⟨(R Z703 u94 94),(R u101 Z1895 101),Z2661,Z3755⟩,⟨(R u84 Z998 84),Z2122,Z2798,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3966,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1016 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2803⟩,⟨⟨(R u7 Z306 7),Z4101,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1355,Z2342,(R u57 Z3111 57)⟩,⟨⟨Z493,Z4165,Z493,Z493⟩,Z1728,Z2469,Z3390⟩,⟨(R u7 Z714 7),(R u101 (R Z1904 u69 69) 101),(R u84 Z2677 84),Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1060 93),Z2214,Z2833⟩,⟨⟨(R u7 Z338 7),Z4117,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u96 Z1439 96),Z2365,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z540,Z1761,Z2541,Z3521⟩,⟨Z769,(R u101 Z1938 101),(R u84 Z2693 84),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1126 u88 88) u94 94),Z2259,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),Z4133,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1574 u29 29) u32 32),Z2382,Z3298⟩,⟨Z596,Z1831,(R Z2590 u113 113),Z3635⟩,⟨(R u26 Z869 26),Z2025,Z2758,Z3926⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4085,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1175 71),(R u37 Z2278 37),(R u57 Z2927 57)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,(R u96 (R (R Z1655 u80 80) u94 94) 96),Z2424,Z3323⟩,⟨Z653,(R u37 Z1873 37),(R Z2645 u123 123),Z3703⟩,⟨Z928,Z2059,Z2784,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1020 84),Z2156,Z2807⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4105,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2346,(R u30 Z3167 30)⟩,⟨Z499,Z1734,Z2482,Z3430⟩,⟨(R u7 Z723 7),(R u37 Z1908 37),Z2681,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R (R Z2220 u105 105) u123 123),Z2839⟩,⟨⟨(R u7 Z342 7),Z4121,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2369,Z3245⟩,⟨Z548,Z1787,Z2551,Z3598⟩,⟨(R Z779 u32 32),Z1958,(R u37 Z2706 37),Z3913⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u7 Z1135 7),Z2264,Z2896⟩,⟨⟨(R u65 Z418 65),Z4137,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u96 (R u93 Z1582 93) 96),Z2389,Z3304⟩,⟨(R (R Z620 u5 5) u29 29),(R (R Z1843 u44 44) u164 164),Z2606,Z3644⟩,⟨(R u26 Z882 26),Z2030,Z2766,Z3930⟩⟩,⟨⟨⟨Z284,Z4089,Z284,Z284⟩,(R (R Z1208 u20 20) u32 32),(R u101 Z2304 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u26 Z459 26),Z4153,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1659,Z2434,Z3328⟩,⟨(R u30 Z671 30),(R u37 Z1880 37),Z2649,Z3745⟩,⟨(R Z940 u20 20),(R u57 Z2070 57),Z2791,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1036,Z2170,Z2813⟩,⟨⟨(R u71 Z322 71),Z4109,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1389 u89 89) u123 123),Z2353,(R u122 Z3196 122)⟩,⟨Z515,Z1750,(R Z2486 u80 80),Z3471⟩,⟨(R u71 Z745 71),(R u37 Z1913 37),Z2685,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4012,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u30 Z1093 30),Z2251,Z2856⟩,⟨⟨(R u71 Z361 71),Z4125,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 (R u26 Z1517 26) 30),Z2373,(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1813,Z2560,Z3603⟩,⟨(R u1 Z821 1),(R u37 (R u7 Z1974 7) 37),(R u101 Z2729 101),Z3918⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4047,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1148 7),Z2268,(R Z2908 u88 88)⟩,⟨⟨(R u26 Z443 26),Z4141,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u96 Z1586 96),Z2404,(R u96 Z3309 96)⟩,⟨(R u93 Z631 93),Z1852,(R (R Z2618 u59 59) u179 179),Z3663⟩,⟨(R u84 Z891 84),Z2051,Z2770,Z3934⟩⟩,⟨⟨⟨Z289,Z4093,Z289,Z289⟩,(R u57 Z1250 57),Z2329,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z473,Z4157,Z473,Z473⟩,(R u37 (R u1 Z1678 1) 37),Z2444,Z3359⟩,⟨(R (R Z699 u80 80) u94 94),(R u101 Z1890 101),Z2655,Z3752⟩,⟨(R u84 Z950 84),(R u57 Z2083 57),Z2795,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3978,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1053,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2824⟩,⟨⟨(R u71 Z331 71),Z4113,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 (R u84 Z1425 84) 96),Z2358,Z3211⟩,⟨Z529,Z1755,(R u57 Z2497 57),Z3501⟩,⟨(R u71 Z751 71),(R u101 Z1934 101),(R u84 Z2689 84),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4016,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,Z2255,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z387,Z4129,Z387,Z387⟩,(R (R u30 (R Z1524 u29 29) 30) u32 32),Z2377,Z3293⟩,⟨Z574,Z1819,(R (R Z2566 u58 58) u178 178),Z3610⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),Z2753,Z3922⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4080,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1169 71),Z2273,(R u57 Z2923 57)⟩,⟨⟨(R u26 Z450 26),Z4145,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u93 Z1595 93),Z2414,Z3318⟩,⟨(R u93 Z641 93),Z1867,(R (R Z2641 u113 113) u123 123),Z3670⟩,⟨(R u84 Z906 84),Z2055,Z2778,Z3938⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4097,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u30 (R u26 Z1305 26) 30),Z2335,(R u122 Z3092 122)⟩,⟨⟨(R Z489 u90 90),Z4161,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1723,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3384⟩,⟨(R (R Z704 u80 80) u94 94),(R u101 Z1896 101),Z2664,Z3756⟩,⟨(R u84 Z1004 84),Z2124,Z2799,Z3958⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2431716 ok2431716)
