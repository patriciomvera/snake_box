import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11543273516) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 876623) (lf 69826572574823)) (node (node (lf 918828892453707908) (lf 14228774996) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 1761367) (lf 974935)) (node (lf 954848892909928580) (lf 531458844581576742) (lf 140202699579551) (lf 3326223)) (node (lf 14966841503) (lf 106115288670369) (lf 7047274537) (lf 1105999))) (node (node (node (lf 2483200005) (lf 12214460470) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 1712333) (lf 140203773452463)) (node (node (lf 2214731785) (lf 131955623329876) (lf 2214731785) (lf 2214731785)) (lf 62125695688745) (lf 712777) (lf 2105589)) (node (lf 118209782145171) (lf 106115288719513) (lf 6778806307) (lf 3195197)) (node (lf 123705863938201) (lf 1630403) (lf 128108608430249) (lf 94568200896536))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 128105521160357) (lf 1958095) (lf 132507191877809)) (node (node (lf 7674638256168252833928) (lf 139654083887216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 1794203) (lf 1153061708313116862)) (node (lf 10671595675) (lf 368669) (lf 486445941139210276) (lf 3293515)) (node (lf 12013854883) (lf 125908377247941) (lf 16040943787) (lf 94568469331996))) (node (node (node (lf 110512261111941) (lf 15302418532) (lf 110512261111941) (lf 110512261111941)) (lf 15771984035) (lf 1728595) (lf 2007267)) (node (lf 5704425491) (lf 417811) (lf 1745053) (lf 3227907)) (node (lf 6375612447) (lf 140200686117023) (lf 131407143297191) (lf 10200743943)) (node (lf 95119098552483) (lf 44535120453641) (lf 130307900350637) (lf 100066832859176)))) (node (node (node (node (lf 1335429) (lf 13892943916) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 1925325) (lf 69826438291503)) (node (node (lf 647215) (lf 15034081376) (lf 647215) (lf 647215)) (lf 11879702695) (lf 122609976533143) (lf 8523800631)) (node (lf 30238650343447) (lf 105015777091751) (lf 1843297) (lf 3326231)) (node (lf 53328528777233) (lf 869299194036617376) (lf 62129454227497) (lf 14362001415))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 62125695672361) (lf 794709) (lf 2089087)) (node (lf 7896026205551422750854) (lf 101717040758936) (lf 15772459235) (lf 3178821)) (node (lf 123705863905425) (lf 55530505183301) (lf 132506789159081) (lf 13087473688))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 62127843385361) (lf 9445818464106941382832)) (node (lf 10134659219) (lf 106114751766673) (lf 15101288661) (lf 17249067201)) (node (lf 14698111123) (lf 35738356211743) (lf 9003074085041039229092) (lf 3342673)) (node (lf 1351717) (lf 7822338331541218279556) (lf 62129722712165) (lf 13087506460))) (node (node (node (lf 110512261243017) (lf 16107724912) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 14698586323) (lf 2023635)) (node (lf 1946329093) (lf 12282388643) (lf 69825498701915) (lf 3293443)) (node (lf 6375596055) (lf 17114325167) (lf 9076843046387410583718) (lf 11274616839)) (node (lf 125905692598437) (lf 110514274869385) (lf 132507057823917) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 125355869110316) (lf 1335443) (lf 1335443)) (lf 96218610196643) (lf 1925315) (lf 140203907735787)) (node (node (lf 1695889) (lf 16107044943) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 1108003719927611542) (lf 17114783959)) (node (lf 47832447049751) (lf 105015642742935) (lf 15101321377) (lf 3326241)) (node (lf 87046200935750735069642768) (lf 9445602264933327044768) (lf 7584161833) (lf 15301640199))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (lf 468400752277356552) (lf 1695823) (lf 508967238281003056)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 62125695639569) (lf 696345) (lf 572024230268092478)) (node (lf 101715094462613) (lf 12013887643) (lf 15772442787) (lf 3211591)) (node (lf 1335331) (lf 55531042021381) (lf 1080992019110232232) (lf 116558433779736))) (node (node (node (lf 40134926016521) (lf 1695939) (lf 40134926016521) (lf 40134926016521)) (lf 1342130966160048171) (lf 114912724066449) (lf 974899)) (node (lf 10403111059) (lf 132504104607913) (lf 1794205) (lf 17248952545)) (node (lf 2214830101) (lf 12953575607) (lf 9003074085041038983332) (lf 3309933)) (node (lf 6778298403) (lf 56630687899719) (lf 62129722662957) (lf 116558702215196))) (node (node (node (lf 86321394720901) (lf 116561655005256) (lf 86321394720901) (lf 86321394720901)) (lf 130303739076749) (lf 8043744303020015894674) (lf 1728691)) (node (lf 83418980732527781374738436) (lf 417829) (lf 69825364418591) (lf 3211529)) (node (lf 10805829783) (lf 9371810785588483047582) (lf 62129454243941) (lf 12214255623)) (node (lf 1026915284316102818) (lf 1044949476249747652) (lf 15906676941) (lf 117659019165736)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 5436448837) (lf 140203907735727)) (node (node (lf 1695919) (lf 117661971955796) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 712789) (lf 16577650871)) (node (lf 118207768879251) (lf 9076626847213796245654) (lf 1153045214564843680) (lf 3244331)) (node (lf 123705863954585) (lf 581699) (lf 128108608659657) (lf 16107233392))) (node (node (node (lf 73735) (lf 12885549120) (lf 73735) (lf 73735)) (lf 128104447402149) (lf 909391) (lf 132507192107241)) (node (node (lf 14026940553) (lf 131956697071716) (lf 14026940553) (lf 14026940553)) (lf 106114751783085) (lf 598041) (lf 141304358887647)) (node (lf 828750302635278484) (lf 11946770586) (lf 59930162274341) (lf 3162443)) (node (lf 11476967587) (lf 112713432342661) (lf 16040960235) (lf 126454038577176))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 129204227498147) (lf 132506252353681) (lf 811059)) (node (lf 7748434236364146507923) (lf 8855301943827497287824) (lf 1843405) (lf 1157564758318907584)) (node (lf 720662262378037388) (lf 106115691372719) (lf 4353900032388126785574) (lf 3309935)) (node (lf 6778331173) (lf 8486430125394151096454) (lf 132507057873125) (lf 126454307012636))) (node (node (node (lf 95118293049477) (lf 126457259802696) (lf 95118293049477) (lf 95118293049477)) (lf 1062944631225090188) (lf 46734747664404) (lf 16443547861)) (node (lf 117108525703317) (lf 1499191) (lf 140202833862871) (lf 3211535)) (node (lf 12819095707) (lf 106115691389089) (lf 7584161895) (lf 1105987)) (node (lf 1368103) (lf 1044949476249747592) (lf 8855504637150434525356) (lf 131952670539816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087637548) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 12175328519692063703106) (lf 62129856897071)) (node (node (lf 385041) (lf 14362001487) (lf 385041) (lf 385041)) (lf 7449485359) (lf 6376054855) (lf 974903)) (node (lf 954848893111279748) (lf 531458844581576726) (lf 8265145767599913156766) (lf 3178773)) (node (lf 1318945) (lf 141300197695665) (lf 57731273269289) (lf 1695879))) (node (node (node (lf 4630683653) (lf 13893025846) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 15906513101) (lf 8855513644349823500462)) (node (node (lf 3288473609) (lf 139652204838996) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 5839069209) (lf 2105581)) (node (lf 118209782210711) (lf 101717107875993) (lf 7181492323) (lf 3244349)) (node (lf 106113677893777) (lf 1728707) (lf 132506789388489) (lf 100065759117336))) (node (node (node (lf 1237127) (lf 125357211287616) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 62127843418185) (lf 9445818464107210014928)) (node (lf 1204243) (lf 106114751766697) (lf 14967070931) (lf 1148553160883421374)) (node (lf 10537361555) (lf 173727132516380) (lf 125909316706469) (lf 3342667)) (node (lf 15235080355) (lf 125907840311429) (lf 15772442795) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 1053937981860438178) (lf 6107603027) (lf 2007251)) (node (lf 1946361877) (lf 3691405347) (lf 1679517) (lf 3252619)) (node (lf 2080595991) (lf 12819292335) (lf 9076870068535266394310) (lf 10201653272)) (node (lf 125905424130211) (lf 44535120437257) (lf 15906726061) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 116559775957036) (lf 1597573) (lf 1597573)) (lf 88858040197222780681601030) (lf 1794255) (lf 110620845065368920025317422)) (node (node (lf 9961593105864873607174) (lf 15301640271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 1108007568553951430) (lf 7986798647)) (node (lf 47832447000599) (lf 105015777091735) (lf 53332689952801) (lf 3178785)) (node (lf 35736342700049) (lf 1153027620231119024) (lf 7047258153) (lf 14362402902))) (node (node (node (lf 10000375941) (lf 125356540198966) (lf 10000375941) (lf 10000375941)) (lf 468400752277372964) (lf 1941709) (lf 1974385)) (node (node (lf 5436219409) (lf 131955757547606) (lf 5436219409) (lf 5436219409)) (lf 62125695672337) (lf 6510256153) (lf 572024230805094494)) (node (lf 1253401) (lf 105565532782744) (lf 15369789603) (lf 3195205)) (node (lf 123708011454617) (lf 55531042054213) (lf 1080992019110461640) (lf 109961363914776))) (node (node (node (lf 22541666164741) (lf 13423370312) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 62128917192721) (lf 9445818463007429755056)) (node (lf 10403094675) (lf 132504104607917) (lf 1843419) (lf 141304358904033)) (node (lf 981871590655615122) (lf 69823350956087) (lf 8707908163813707907236) (lf 3211615)) (node (lf 24741763391523) (lf 8412634141899923931268) (lf 62129722712109) (lf 109961632350236))) (node (node (node (lf 6198790635083801870468) (lf 17047249022) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234853) (lf 14295916691) (lf 2023603)) (node (lf 46731190509573) (lf 12282388627) (lf 69825498701911) (lf 3326211)) (node (lf 6375858207) (lf 17114325151) (lf 9076870068535266164902) (lf 11275395112)) (node (lf 125905424130181) (lf 128106595147913) (lf 16175177933) (lf 11274936360)))) (node (node (node (node (lf 1597587) (lf 126455380754476) (lf 1597587) (lf 1597587)) (lf 100616656707747) (lf 1925339) (lf 132507192090799)) (node (node (lf 1302663) (lf 16107823216) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 1108007568553853078) (lf 17114783927)) (node (lf 84023517438318590189256710) (lf 7010591510958326464662) (lf 141302345490641) (lf 3211559)) (node (lf 88521357631641) (lf 1153027619828400288) (lf 62129453998121) (lf 15301927012))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 663631) (lf 4169459615997977296944)) (node (node (lf 14026940557) (lf 131956428636256) (lf 14026940557) (lf 14026940557)) (lf 62126769446929) (lf 794697) (lf 572022031244836926)) (node (lf 88520954929289) (lf 12752142506) (lf 8634112179769926238370) (lf 3227975)) (node (lf 6644097059) (lf 97926090784102505085681668) (lf 1080992018976014504) (lf 117657945423896))) (node (node (node (lf 40134926082057) (lf 14227767363) (lf 40134926082057) (lf 40134926082057)) (lf 1342130966160039970) (lf 132506252353737) (lf 1007715)) (node (lf 12013723795) (lf 132503030800529) (lf 15101239501) (lf 17248952513)) (node (lf 10805813403) (lf 12953575599) (lf 1892455) (lf 3211631)) (node (lf 3020234789) (lf 98530627489893313900199942) (lf 62129722466349) (lf 117658213859356))) (node (node (node (lf 95117487743109) (lf 117661166649416) (lf 95117487743109) (lf 95117487743109)) (lf 792728653582860428) (lf 1744981) (lf 1108019663920054450)) (node (lf 86321931657363) (lf 417813) (lf 105784551419033653416149022) (lf 3227913)) (node (lf 12819112095) (lf 1581121) (lf 7047274597) (lf 12214919222)) (node (lf 1026913085091496068) (lf 936859236700815496) (lf 15906676909) (lf 123156577386536)))) (node (node (node (node (lf 1409359877) (lf 12214362166) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 7315529805) (lf 140203773485287)) (node (node (lf 927837191354318982) (lf 123159530176596) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 6510272585) (lf 8523833451)) (node (lf 100615985504407) (lf 9076653869361651826838) (lf 1859683) (lf 3260715)) (node (lf 123708011454623) (lf 680003) (lf 128108608659625) (lf 17046757502))) (node (node (node (lf 188423) (lf 13893107776) (lf 188423) (lf 188423)) (lf 97318121824393) (lf 1712335) (lf 132507192107185)) (node (node (lf 11879587985) (lf 139653278580836) (lf 11879587985) (lf 11879587985)) (lf 132503030849709) (lf 549490837693284378) (lf 1153061708850118878)) (node (lf 828746454143238280) (lf 532525) (lf 486445941139456068) (lf 3195211)) (node (lf 12013838499) (lf 125908377215173) (lf 15906726115) (lf 131951596797976))) (node (node (node (lf 110510650499205) (lf 15033172035) (lf 110510650499205) (lf 110510650499205)) (lf 15772000427) (lf 8265082710607389065360) (lf 679987)) (node (lf 1220629) (lf 1466419) (lf 1843357) (lf 3162371)) (node (lf 1302559) (lf 106115691372703) (lf 4353927054535982366758) (lf 3252619)) (node (lf 55528088969221) (lf 8486466157489704943750) (lf 16175177963) (lf 131951865233436))) (node (node (node (lf 112711552966797) (lf 131954818023496) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693858444) (lf 14295916741) (lf 2023543)) (node (lf 117108257235077) (lf 34638307680279) (lf 123710025162911) (lf 3244303)) (node (lf 14966579355) (lf 141300197744825) (lf 62129454243913) (lf 1597575)) (node (lf 25841275035683) (lf 1044949476249731208) (lf 1957999) (lf 139649252048936))))) (node (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (lf 30239724199971) (lf 1695949) (lf 69826572574767)) (node (node (lf 647185) (lf 14362992726) (lf 647185) (lf 647185)) (lf 7449468967) (lf 52232641372183) (lf 8523800679)) (node (lf 1237015) (lf 531454995955236886) (lf 9371954918371161129118) (lf 3211543)) (node (lf 53328528793625) (lf 141300197695649) (lf 7584161893) (lf 14227767303))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 1679557) (lf 9372026984762365821102)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 712729) (lf 2007277)) (node (lf 6715326495144419672198) (lf 106115288604825) (lf 6913024035) (lf 3277117)) (node (lf 123708011454621) (lf 1859779) (lf 132506789388457) (lf 105563317338136))) (node (node (node (lf 1368199) (lf 126456722931776) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 62128917192781) (lf 9445818464107210014896)) (node (lf 1543675923) (lf 97318390276241) (lf 14967070875) (lf 17249067249)) (node (lf 14698127515) (lf 1564735) (lf 130307497435301) (lf 3178833)) (node (lf 15235113123) (lf 125908377182341) (lf 1071986469458690218) (lf 105563585773596))) (node (node (node (lf 110511187435657) (lf 15436636262) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 5704933395) (lf 2007219)) (node (lf 1677893637) (lf 3691405331) (lf 1008926177527169180) (lf 3260675)) (node (lf 6375596059) (lf 12819292319) (lf 9076870068535266394278) (lf 10469212167)) (node (lf 125905692565667) (lf 4899512329) (lf 16175177957) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 117659287601196) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 1925327) (lf 110621361574202983892762670)) (node (node (lf 1302673) (lf 15302516836) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 999917328870719638) (lf 7986667575)) (node (lf 30238650327059) (lf 101717107859607) (lf 53332622835744) (lf 3211553)) (node (lf 53330676293657) (lf 1153027620231119008) (lf 57731139051561) (lf 15033171975))) (node (node (node (lf 11074117765) (lf 126456051843126) (lf 11074117765) (lf 11074117765)) (lf 468396903785332744) (lf 1679501) (lf 62129856946225)) (node (node (lf 9731940489) (lf 139652339056726) (lf 9731940489) (lf 9731940489)) (lf 35737416572945) (lf 696393) (lf 572024230805094462)) (node (lf 18143619751945) (lf 12819259563) (lf 15772475619) (lf 3227973)) (node (lf 123708011454609) (lf 55530236715013) (lf 1080992019110461608) (lf 10201194520))) (node (node (node (lf 40134925950981) (lf 1695811) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034107016) (lf 101553310987325458780586000) (lf 1007735)) (node (lf 12013707411) (lf 132503030833297) (lf 1794261) (lf 141304358904001)) (node (lf 1286173) (lf 69823216672815) (lf 9003056068993060733092) (lf 3318163)) (node (lf 2751766563) (lf 8412670172895966150788) (lf 59930565189677) (lf 10469629980))) (node (node (node (lf 7379382255801213173892) (lf 13422420040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3984712917445207425036) (lf 14698602707) (lf 1859795)) (node (lf 5704491029) (lf 1466531) (lf 69825498701855) (lf 3350935)) (node (lf 3468267126628559306774) (lf 140200551833775) (lf 9076870067985174806694) (lf 11543085063)) (node (lf 125905692565637) (lf 128107132035269) (lf 16175177901) (lf 13892911144)))) (node (node (node (node (lf 1597603) (lf 131952938975276) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 1053962173398220994) (lf 140203907735783)) (node (node (lf 1433759) (lf 17046683727) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 9076798001593970114710) (lf 16577781975)) (node (lf 87421443301523) (lf 9076653869361651925158) (lf 17248821457) (lf 3309863)) (node (lf 106113677910173) (lf 1597507) (lf 7047028777) (lf 15436144742))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 101716168335525) (lf 647239) (lf 508967238012370992)) (node (node (lf 10805715081) (lf 139653010145376) (lf 10805715081) (lf 10805715081)) (lf 91880723694654925561987088) (lf 6510157849) (lf 4686022498755334094910)) (node (lf 6789122479188201341064) (lf 12752142490) (lf 1876069) (lf 3293511)) (node (lf 3615787041520735256611) (lf 117111747322053) (lf 1925227) (lf 123155503644696))) (node (node (node (lf 79791760533807327459983364) (lf 14228676692) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745468587) (lf 123709085524113) (lf 1007667)) (node (lf 14161207443) (lf 132504104607889) (lf 1843413) (lf 17248821441)) (node (lf 10537361557) (lf 12953575583) (lf 4353927054535982596166) (lf 3244399)) (node (lf 55528357437477) (lf 127008023060679) (lf 59930162339885) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 123158724870216) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907620) (lf 46734814781461) (lf 2007269)) (node (lf 117108257235091) (lf 303125) (lf 123710025195735) (lf 3326217)) (node (lf 14966595743) (lf 35738289045536) (lf 57731273498697) (lf 12885426183)) (node (lf 1026915284114751620) (lf 8560226109437932765320) (lf 130307497500845) (lf 125355600674856)))) (node (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (lf 100617059360931) (lf 7315497029) (lf 131407411994799)) (node (node (lf 1187857) (lf 125358553464916) (lf 1187857) (lf 1187857)) (lf 26941189365801) (lf 794711) (lf 8523833435)) (node (lf 118208171548823) (lf 9076653868811560468630) (lf 6913040483) (lf 3178801)) (node (lf 88521223381137) (lf 811075) (lf 132506789404873) (lf 85772107743256))) (node (node (node (lf 319495) (lf 116561118134336) (lf 319495) (lf 319495)) (lf 97318121808009) (lf 1695943) (lf 141303419363561)) (node (node (lf 14027071633) (lf 131956831289446) (lf 14027071633) (lf 14027071633)) (lf 106114751783081) (lf 1827035) (lf 1153061708850118846)) (node (lf 828750302635278472) (lf 532509) (lf 486445941139456036) (lf 3244363)) (node (lf 15235063971) (lf 117111478853765) (lf 15906726059) (lf 139648178307096))) (node (node (node (lf 92919001325701) (lf 15033983072) (lf 92919001325701) (lf 92919001325701)) (lf 11745452195) (lf 8855378520966094717072) (lf 549504032302579762)) (node (lf 1677893651) (lf 450611) (lf 1745101) (lf 3187075)) (node (lf 2214846487) (lf 140200686117047) (lf 4353927053985891008550) (lf 3187075)) (node (lf 6778363941) (lf 1646665) (lf 132507057873069) (lf 139648446742556))) (node (node (node (lf 918820095555379332) (lf 139651399532616) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719403) (lf 14295802005) (lf 1040503)) (node (lf 702645114753925252) (lf 34638307581975) (lf 140202833862815) (lf 3260687)) (node (lf 12819095703) (lf 141300197744817) (lf 62129454243881) (lf 13422878792)) (node (lf 30239321546787) (lf 647245) (lf 62129856929895) (lf 100067101294636))))) (node (node (node (node (node (lf 1204357) (lf 11543371820) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 1679555) (lf 69826438324327)) (node (node (lf 647199) (lf 15033172047) (lf 647199) (lf 647199)) (lf 11879702699) (lf 122609976631495) (lf 8523800663)) (node (lf 30238247673875) (lf 531458844581478422) (lf 9371950412022486253726) (lf 3277079)) (node (lf 53330676293663) (lf 141300197630113) (lf 62129454227529) (lf 14228185172))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 15906480325) (lf 9372026984762097385646)) (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (lf 26941055115281) (lf 6510256201) (lf 17181868268)) (node (lf 7895918115861830975622) (lf 105565532897448) (lf 15504023779) (lf 3350935)) (node (lf 106113677861009) (lf 1613893) (lf 128108474212521) (lf 10201096216))) (node (node (node (lf 1630343) (lf 131954281152576) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 62128917192777) (lf 9445818464107209818288)) (node (lf 3025491222364862709779) (lf 132503030833321) (lf 14698569883) (lf 17249067233)) (node (lf 10671579283) (lf 35738356211759) (lf 9003074085041039229124) (lf 3244369)) (node (lf 8338730055520019054755) (lf 8412670172896167502018) (lf 1941613) (lf 10469531676))) (node (node (node (lf 110512261177481) (lf 16107044931) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 14430150867) (lf 2023651)) (node (lf 5704458261) (lf 1499315) (lf 1826911) (lf 3285391)) (node (lf 4228112407) (lf 17114325175) (lf 8781695141208057757862) (lf 10470088732)) (node (lf 95119098552453) (lf 128106595147973) (lf 132507057823949) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (lf 88859811120685952352403462) (lf 1794243) (lf 132507192090855)) (node (node (lf 1433745) (lf 15436734566) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 1108007568553951382) (lf 17114783975)) (node (lf 47832446984211) (lf 100617327796375) (lf 15101321425) (lf 3244321)) (node (lf 53330676293649) (lf 1153027620231053472) (lf 7584161865) (lf 15033491552))) (node (node (node (lf 13221601413) (lf 131953610063926) (lf 13221601413) (lf 13221601413)) (lf 468400752277372936) (lf 15906480269) (lf 508967238281003088)) (node (node (lf 10805715085) (lf 125359358771296) (lf 10805715085) (lf 10805715085)) (lf 62126769446953) (lf 5704851481) (lf 572024230804963390)) (node (lf 84122774184073) (lf 12819194011) (lf 15504007331) (lf 3293509)) (node (lf 8264866511433774596240) (lf 55531042086981) (lf 1049465172316979368) (lf 13892780056))) (node (node (node (lf 22541666230281) (lf 1597519) (lf 22541666230281) (lf 22541666230281)) (lf 1342097980676988962) (lf 132505178579145) (lf 974947)) (node (lf 14161191059) (lf 106114751733905) (lf 14698586269) (lf 141304358772929)) (node (lf 1946378261) (lf 69823216672799) (lf 9003074083391570215076) (lf 3342687)) (node (lf 55528088969251) (lf 1630279) (lf 62129722662989) (lf 13892812828))) (node (node (node (lf 7379454313395251101828) (lf 13893173320) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130304007577765) (lf 14430134419) (lf 1859763)) (node (lf 5704425477) (lf 1466515) (lf 69825364451359) (lf 3178761)) (node (lf 10805829787) (lf 140200551833759) (lf 1908841) (lf 11543830572)) (node (lf 774711505958748292) (lf 128106595131529) (lf 132507057627309) (lf 116559507521576)))) (node (node (node (node (lf 873787397950718084) (lf 139649520484396) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 1679437) (lf 132507192058031)) (node (node (lf 1695903) (lf 17047347326) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 6510272597) (lf 16577781943)) (node (lf 100615582834835) (lf 9076653869361651925142) (lf 15101206689) (lf 3195179)) (node (lf 106113677910169) (lf 565315) (lf 132506789404901) (lf 16107044871))) (node (node (node (lf 7231862348606289805445) (lf 109964048269376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 778319) (lf 508966138500743216)) (node (node (lf 11879456905) (lf 126459138850916) (lf 11879456905) (lf 11879456905)) (lf 97318524526761) (lf 794649) (lf 141304358953151)) (node (lf 720660063086346376) (lf 12752076954) (lf 55531981545509) (lf 3342663)) (node (lf 11208532131) (lf 125907840344261) (lf 4501501009324950700074) (lf 125354526933016))) (node (node (node (lf 84122371432581) (lf 14362001475) (lf 84122371432581) (lf 84122371432581)) (lf 11611234467) (lf 132505178546321) (lf 811091)) (node (lf 14161240211) (lf 8855234388183685070992) (lf 15101239453) (lf 141303419248833)) (node (lf 10537361549) (lf 17114341567) (lf 4353927054535982596134) (lf 3285391)) (node (lf 2751766533) (lf 7896134315035445444742) (lf 13429720636300764741676) (lf 125354795368476))) (node (node (node (lf 112711552868493) (lf 125357748158536) (lf 112711552868493) (lf 112711552868493)) (lf 1062946280693907596) (lf 5704818709) (lf 2007253)) (node (lf 86321931657349) (lf 3355738132) (lf 140202833862875) (lf 3162383)) (node (lf 10671579287) (lf 106115691389105) (lf 57731273498665) (lf 12886007872)) (node (lf 1026915284316102788) (lf 1044945627757707400) (lf 15906480301) (lf 126455112319016)))) (node (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 14027432133) (lf 140203773485231)) (node (node (lf 1140957193) (lf 126458065109076) (lf 1140957193) (lf 1140957193)) (lf 62125695688749) (lf 6510272537) (lf 17248985325)) (node (lf 118209782161559) (lf 106115288719529) (lf 7181475939) (lf 3326257)) (node (lf 106113677893785) (lf 1614019) (lf 132506789404841) (lf 92369177608216))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 128104984289445) (lf 1827023) (lf 132507192074417)) (node (node (lf 14027202705) (lf 139653412798566) (lf 14027202705) (lf 14027202705)) (lf 132503030849705) (lf 1794259) (lf 1153061708849987774)) (node (lf 828750302635262088) (lf 4362444829) (lf 468429893160960036) (lf 3260747)) (node (lf 11476983971) (lf 125907571875973) (lf 16040943843) (lf 92369446043676))) (node (node (node (lf 110511187370117) (lf 15301640259) (lf 110511187370117) (lf 110511187370117)) (lf 15772016811) (lf 8855446076609906966672) (lf 2023669)) (node (lf 1946329107) (lf 417827) (lf 14295867549) (lf 3195139)) (node (lf 4228128799) (lf 140200686117039) (lf 127008828350631) (lf 3219847)) (node (lf 6778298373) (lf 40136939708425) (lf 15906726117) (lf 94569274638376))) (node (node (node (lf 918828891648401540) (lf 14227767375) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 1098995421161226388) (lf 974951)) (node (lf 954848893111279762) (lf 279253416822489110) (lf 140202699612375) (lf 3293455)) (node (lf 14966579351) (lf 141300197744801) (lf 7047274569) (lf 1695751)) (node (lf 30239724216359) (lf 745551) (lf 69826572574827) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29a608f848c94cf026c532c2e7008601141894a6385ce298612d833293130b9c4c44a5f8f3e07643db4a5d82a60e3a52dc1d91171296607b805d0269295e2dc85bd14ae1af2388c711146d295e335833294ab052c19a4a538cbe15b2388c35705821b344ca8141066e0cd433582ed142e1af2376c4030dda1c4237bc6f701151d7634886c28e1712b425488748def1bdc3ae870a94a31a3c30d86bc949f10fc21d85188927080c300855a891b12343348492949b1a541ea84928dfb1d5c37e4a4b890a1562524c1c911b127a633e89e8948f12a425887b4948b07644084a4385ba2392520c4a9147f12644524a3d89820cd251dc6810d06209a475c45711d528e603a8158879b0e7c1e64a3786ae0e3a51ac59d0c2a1922519c325072511d632b84750a7d28c608c848e92bb0c5c18a811b12b928be0188100945b12fc25e848a93c319f44f04a2b8ce2123a514c35b06b2026a513c1dd03a61fd248fc2cf123d28961b6836f0135288e22a85189443047c09e4a1f80c6030250ec65f0d75286e220843b0c91154617383348a971544330854a9433111c31b49b580c226d2505c5271415285e2e08262942b078412b82729427095c0e34a118cbe198410c86170ac91b6e3ae86db00051cb63ad872c941f09fc3184a0d80d2092a379c75b0de5282e34786150ac526f61d186630d4e12fc4de492f863e24ba504c491092611b42824a0785860e2a502c42d00f91d0e3a18402940707642c4823094030b74182492786320c5c14a892693ff19b42b649fd80d20fda4fdc109020e1b8a4fcc1d911b127de2e3854e8d1b042c346830293eb0b2415c809a8e3b0ad438e808a8df31be404549f38a3a15524f8c0e305ed27462fb89d093df086c18a49ed8b2e15224f5c121063127a634188308e7b1cf420149e7823e12422c3c3ab0b0e15024f2c1f90455278e08f831693c319fc45f49df823e0c8c18b49dd81ce0bda4edc2d10c952766099824293af16a432549d58cfe1a0c45f883113a7047c4a3473f84260c52373c4030dce1cfa4e8c07b04f5273e1df854c939b096c13c49cb935e07ac12485490a9a109c01483c891e3066447849c9823e0c624e3c5270d2a0f542cc856891cb1a2c47249c5807600f418249c38aee080c11549c182ee052a4dfc2030b0608b20fbc2e706a20cd20f8c1f1001207da4dec42b0b7a10524ddc0cb137313040a549b7834e0b3c1928390936b07ac12449b382ea1c0e05d809a81e3000c07886db0eba1c0a4d8c527077616642a649af8cf207ac1e2854c935b047424749ab8c2226a62ed8642934f183c2968562934b13d44d1c46d0915268608d809a933f0b7418142bf857e026a4cec5d9133714a42a3499981f611fa4cbc05f077a0fda4cac2d50582026a39cc45701350a3605d828d01351b7636e87390805264e28e853c93230f6c2d083d6931f0cd426286c2931b0f544a3866d0ad11ace05180a106e91ac60bd84c50a091936359864d0d61262e32886550d5d06860cf81a1108125ce1618972928706ac4a1498992f625b404d497b84aa25ea4c3c2bd07120a5412549858776151a4c1c6010c5d260636486a692ff0f5424a497d8e76100a4bdc363066523461b488d092f3210c2f2884692ef1b1c4bac4f90d221afa4b9c1e1048525c612b833892df0b9c4b6c14106ca0cd2376c6ed0e8524c61a9893092d71ff44af87fe92af05bc19a833902e6255a4b4c2b70135259e1b3831692cb085c1b1831291bb1f543ee87c10d8e23724b1c35f06c2026a4b0c24b036e09324afc351062d257610b809a92b719943534959868a0cd24abc291013525560f1824892a7119c348849092a3149c2a3494f91b21f824a6c5f30a91252e10d82489293185435e494787aa1a5424849458ac21b0a4a1c6d50725250633c83bb0a9924fe10982e9063124f61ae86930d7924ee00b8939873e0e841fb49378d0624d616e830092672364414493186aa026a497c217124b24941ac892d8cd60c6a495c21305d20c4a494c28b124f05cc04d492586b20c4a491c2bd042e092a490c43b087a0fe248fc2bd013524762e88636923717b4353491987f20fdc20f83cc91bb19dc46e49078cf219b4295890708fd245e22986d70c952456348848e92270f542b4491192220b0c163884692231ffc1688814921f19d42f986a6848f07a42d38246921b03d409d47178ebe1c5a42ac855002d242e28e85730a7d24263c388810135241e07a8016920b11ac06c49038d8e210238dc7570e3524060bd814a91ff022c20186f90ebe1cea47ec3a708fd237635385e311b923ee233849091f305dc068812491ef171c35348f58406155a479c467091523c60d4809a8c770a6c31f863b045607242a448ef82820cd2476c68b0aae1964182470181161bb438048eb80ea0302474c1bf044d239e0cd81ad013523961018300919f1a2c46748e385a6018c12548e18a3a237e0ea853c8dc7000c04586df0ebe1be2370c0030dc61b8246ec4cd09ba105246dc1050605236616e82f691af077429e48d5875e234e00184030dc21d6c39e46eb80061bb437548d186d6026a38ec6f70eba1c72208c411002d233e10185570cb20c02466c2090c06155a464c8c9093a232e2598872919322942508874918f127425b87b2918b226424e889a9187230c45b85791171230e2c285731179) (q (ReplayFast.packedGroup 6 0x20542f2881096231f6c2f287d6961f076417b4b0d85520abc3ff4b0b869e0d3437c41cf839e14f200ec22b003a08ba584c05304592c1e36486d51169240e4818848960b2c1446086d111692c1636386c511652c0e21984390c692c062f988b895ff0abc1ba4afd87460e943394afb912a1b2441c4af98daa1b4c4594ad98d2a166456c4af7853608aa57acaf510921b144234af58d921b4c460474b8e9613ca0afc15f02c21aba542c439086e1aaa1cdc39b15092bce5758541075e1c823abc7ed0ead2bc62e7873c8eaf002c00a80130ead2bbe1a2838895db180434286aa95d7172428f853c8a1718d4285864c95d317fc2e48630876f0edc2cc854695cf14f4115851b03f2159240ec00b10392b961c9838d06b627d2563c83b158d2af60058abc948b074c5224ae38a3a15dc29e4ae18b72188a56fc823002a002c009878295bb0a541124adb8ac615a414b862495b30f5429389c70ac60a5c31282230b7206dc2a44ad781c203bc4694ad58552174450c4ad3875614fa544c68515112b4634582030aee14742ac4acf89d213b447f4acd80a6164c11849ff93fe1252565c809102a17ac55fc00b157d2b26009875e958f0054009800b0f012b1622288fe95871234247804708da11bc00a83a29583139c1e7848c957f004c00a874c957b00540098766903b005440e4abb83fe07f44fd4ab98a9a152421383c8956f023416b4ab58d1e186c2b14ab3915e162c3f94ab182ee03440944aaf80ea09ca556c85b110e1e343714aab8c3614b42e24a67858a0adc5334aa985ce095c0f08213038e199c18c831502360d8c04d8063058a090a553c0f5022e045409a896500c6026a552c35106422a8c1c482b913ea046c5504aa385860c941c44aa185ce0c4c18b86970666095c1124a9f85de29840094a9d911212dc3d74a7585de29d251bca3711112a6e43784b311112a6625b88b4952f1e4c25b8786946f12744424991865e0df413b497d92721ed425c8874927312dc25987aa91d31234247869507b1237633c85290ce521ae17782ed081d21a633e89e1043e1d6a432c84b0669218617383670665215615c82c910a92176335833490b319e42a7411585de11ac08a814701b12156498809b02820cda428c2ed0671213e3df81d90fad159e2b386670ad5212e0a4840e906b220412b825b00162076009877c900700bc03e45e984ee09cc2ee85e9002a002c0f947e79076096c005883b04ae096c00987808e231b3438847c98f9e23723d4c0931271005e3cc80168f271e3c42547878ec61ea23c1c77310391e063bb88348efb1e1c42a476f8f16200a3b5c7950fcd1d9e3b387c88ebf1e4c3af475b8f361d6a3abc76b0ead1d363b7874c8e831df43a04779887a264220ac78308291c9e3c087268743011c1d043958ef20e523bdc04511d10f6e21e83da87af10f41eb43d9887a0f6239ac7830e690f4e21a839907a510563bd8414802b005420a400b80161052009c0130829005e43480169097217400b47a98f52005a40ec81d002d20d641a80169007216400b47e790ca005a3e4c7c9002d1d7e43080168eb721ac00b47578fce005a3a6c803002d1d0642580168e6b214400b4727909e005a207c40f002d0e861d08016872b0e5400b43a38746005a203c407002d0e7e1cf8016874b0e9400b471f8e4e1c7a384c7270e111bd639386f488071d34201408b8e9a022a001c74d00051cbe3a6872e8e671d3439a46e58eae1b92395c75b0e651c863af897c8dbf1d7c36f46ff8ebe1caa37dc75f0e41100e3a0840281171bfc04546e98df6022a001c6e900051b9637280028e2328dc388495d864625724fdc03b13f5275617383329397002c4e548dd8f92237239dc4390e75255e33e89d49273025c4ab4907874a241a48cc939123123862bb88e0931b1a544c648cd8d16233251bc2cb146d27362f189cc93571b144d549938ae6264a4c8c3a1132125ee173897a92cb0b9c4b24923863e248a107c03d041d082e01e820a841b00f4106460b8872182a306c4390c1913ce21b84f287670e5c1d94055807201521e9c03f07a51136219844c822700ec0894a118b3e2842520c367151d0a36220828c936319e44d849b3887e26ca1e4c39f079101be020806e80d70104035406d808201b222ec43b08b9116e21d845a88bf10ec22f41278086049a094c04302510496021812491d30a3c4744225808a0892311c4410c45088e0228222844f011411348c594822312282c43f0a0911c61d18470878f0e7c1e343cb873e0f2a312c4410c49189e22086268a670e942994507887e141a281c43f0a050f6e1d083da87af0e841eb4629888218a21ecc3a107b1285e1498a16937705544dd46b1887e1ac247cc04311f12a563008a938a3a155a548c69507aa158a4fec3d513f91bf637e808a946f1b3451b4a8f8d261b0a546c4650cb91b7e36f8002951701641214a898c021ab2543c20304592a161ce865c9507162c2c888b884b3096413a4a818cca0cca53fc3ab0a8124a605d892894fb196429e4a7b82420c5a4a2c945063929e629e8a778cb20bda53ac14306690aee16682bb013529ce12b833291d70194475473b8806182c39d875f0ea525ae17387ff06420be434c811f12d529c634c8123062d29be25e86be94db010c022879b0d260c72535c00d0086001402081010269) (ReplayFast.packedGroup 6 0x2e8a4f3c69913cd27b629389ec968b0bb45a243b78a4e0eda565cb17159521a643489e88f5302343d449eb8d3227aa5d6c59d17592c662f28bb2962f178c58c4b138bbe2c5a481cb0712052c065808b12956b14b455a4abf90122afa08ac0f50229200e21488028ef3011c3bc43db808e0f6a1ecc04707b109660f282588e87225c0058c1c8bfb118c23286eb0e6e1d0c1e985fc985b15f4615c2af045530a612a8332984f0cec40b45758a3a15d45694c25816a01ba611c25b067130861dd847e983f178c3534129825204f260ec897002a004c3ad48658302130c282429182920bbc008800708262194148833897db169c1df8bf117da152a60dc21b0d2e2d7a5edc2cf17b530662f9827a97cf0d4417383149517079c5454b878b8e2e1a489c69917b101b62d0869704360f544898569059e0af40364913843616845f38912982f13ac2748b50936b169c4da4be78cde199c10d85a117cd30562d3854693370eec2d3899a982715345b48a2898230f142a78529099a13740054b5f8b362d7a607c5df0d4d0c3e338830f092901b63378c0c804f248c10b82bd00da009c12243d7808e0f5a036c08f00da248a606ca2914e2026a605cbcb00da0922604c2e7042e0d8c18a4c078ce2122a602c5d10ae1300e1678059049915361c5838d057a2ea21e8c57b0c020f42012c009004a2e2c019824d0a9a0a24293822698030c640be831497ff0d9c35e4beb88122faa5fec5d103ba15c2093c2eb024d2fee23f842507952fe6021804506312fde122802704952fd6162805917e7079c126473f85d21cfa5f8c061077e0fd25ecc0d117b12f9e5f383150496019c5144bef80c207ac1264bed8846117a5f5c41309c92fa61ea83f685230a441314be7808201141254be586a20e2a5f1c5bd04c5186630c86bc97c31a2458586f909da1aba2b8c51d0ae214f25efc68515292f762dc86288053101421d843d00520fc25edc06704992f660bb812697af13dc35f4bd585d2087c18c4bd38272009409e4bd180120892014c02907992f3e17483a094ef163453b4bcd800e00440f94bcb848a02dc1244bc98826170419c80d102952af607680e30f6127ae17589ea925b149c0f581e3074215a2343c7cf15790c4e496831287a30f4434384eb0aaa194c355470382de1c0a2b5c6950b420f542b5429585220a540e34bc78be626025e2c013001603f25e1c1d905c2037417b471b8cae14ea13ec58505ba23641a180e101de1c8c39286e10e362bac0fe8521036a08ac13e8250978307e41214b2d8a3e2cb218dc325059e0af4514809b02360c6a5dfc11712192ef63478bbc92870c9416189428c271a5c30947298db61ca41d94bbd8c420d7c35e494b8646252a59ec3d516792eee191811b02792ee609f817102752ede18c867112292526362868f12912ed60e886e09767165c5d8c527175f19d42a34ba983462ea25d6c60f0a5a2a425d5c60f0a5a15925d4c195013501fe0ac842d00fd2d96017867908520f2251ac67516c91ce651a8ba10e712e9e05180a50c6d2e4e1ae8693071a0e2c5c9828c9417165c5054ba587aa2d1a5d1c4f90d961aea4c2c67913092e8630a868f0d76060435e46e383fe07f43714b9f82fe04925cec105079e12425cdcb3f06092e661018b9786961a2449a4b958cd211fa5c9c1750d7d29de1d58a76972307642a04b8f855e2e362c481d904552e2e012803104912e26223857b130527ce2b886850c0227ca54ac57115292e1e1d3853a970b0ba434b821f06392e0e248848b02fe03240924b81884a0f325bfca890ca615525bec52903e52dee2468491141219c40c08a7096f30f442ad4b6d96da151a578c5c915e12b3e3008a890c9a1a6c5674b77820a12325bac52d0ce52dce07d847f005204ea5b8c69d0d552dbe1de8998958b112c5624ae383b22b8a5b6c0350791164e22385930c692dae2e88630820706341ba40ff81fe001c0814b6983462d9e167839294ef039c53b4b658bca1a9a5b1c4250a952b361578acc96c307940f6841096bf149c2b4439b873627145aec30506021b940b3870702252d6e09e813b033a04025acc6df0e620f4a5aac28f16a92d5e0ef82f694e70bb45394b538d122d4a5aac1bf04c50afe16982be96a70b741a5830292bf0b9c4af4a7783b229dc5a74b5187a61cac39e4b4f83b214fa5a6c5cf0b92234a5a5c45307f52d260698128934319543564613864228a418a8317044226822e6c5cd0c252d1e34c811f11f52d1613081c696870ba4175839e9683075415489c2967f0b8c17286de87cb0f9400f84b7095201541d986ff0de12cee33c83bb1676153259ec4f911e52cee330866d08fd2ce630f86bc966f080c1174b35852e088a599c12108de251a309c51f11bd0a16309864685070a14141822a966321ec45589c711792cbe30886ba965b1cf429086e096571d943e388fe89e31cf439588ff09e20f4a594c29b0c612c9e25c8870964b17fc35647458e8a11320e7c521039d2c8e29385990a912c86445885f0f2223fa4bfc69512fd17f62fe85548397072c0fe822a963f14ac2a7404b8096076c1184af395d62bcc58ec5cf0e411d4e3a9860c963717ec2e2481d91022072564cb1715912c662f685f716292c5e2f285f1162b224c00a800b0026005a564c8b9111a17ac00a800b15912c062f68b009627))) (q (ReplayFast.packedGroup 6 0x20ec62487af18b61b9a62ec6d30c8d316e34c843d087e23ca13fc27f045931460e98808980310f421f84a509623002624c56f11261b4c449843b12d2110432382cb10120a6c19081d3045607e45f38c138cbe1a9a54dc3210d3229fe08f895e94d310f421f8a6894370d441c6496988162c4c4498c1312d2171c205840d159622340ea856f153629fc437859d143529fe4468a7f16352a6e0ea8993111e167454d4c1392d2224c6248c510da622342e3843b0882192414d82cb101207546098c5b111d304e446880903aa162c6094c5b93262232628c40b12d2312458b883b111a162c2e3880903aa0a944c9888f182727946094c4988162c4a534ca69146d293e0d58a4e985b0764116496992d2102c58b4c01910a220434c88f293ff031418249698fda224c40489690da60cec41d49699012224c21d8441180220ec16889690c9222342cf89fe98030cec40449ff93fe223a5b4c3450d852c6e26a888095af29044114aaf891a221250dc993111d27fe2e3897183ba264a4b4c5a505a2286a4a7c2e5020e0c12014c881095a00a443748638d2a27fa3a9c4e309a200523a8c3570d921b023a2c4db09c21c9644484a911011b9e25888808dbb07e45f345ef8532189a2a6cb69126215322ebcc011812026a03fc14100fd142e54187f8883b080c616440383b222da183c9c310490bfe183865105fd09c631886df15d60a0c3a941318d2e087c5c28131062909be3f7858b113906c632c864f06010556007800912e217bc0aa826f04ae003c138827710aa09e40f081bd039213840048971155e0bb40d883330bd20d14494828b0ff222443cb886711420b6454180b708062184460867d09c600542da85c50bf61ab432a86530d3a0bdc29e853f01de038420e88d2880720bc193868311b2036c07384030f7509be007800912e2095c1388aaf0bd222e20aac4e1001e00244b8825704e22abc176826f18922184199834506d623444b4809d02aa1fd4445885f1086227441585ef055e1a0c13c81c9133e24d41ba8c5f11b10556007826f05da095c19988d1013a09c41b58969068a0ce44308c4909c200244b882650bde09e413b81c9053624a405b832702aa1fbc3f0894f0d06036c073879f080704d4082899e82ab05340aa883d0eea20cc13e881882ab055433f8683105a2aac3a24155868a0dd42c28b03068a138c00a8aab02aa100c412813f187d100e11589c311b2267c44f886318bd09be007800912e2095c1388c5b001e00244b8825704e22abc13282ed05361c940de826f15ae1644285888b10be22ec33e8333068a1d142da85c50bf61ab431886350d3a106c20187510bad142e3738ad70b221384007800912e2095c14d872504de06f417686dd11460ccc1a2837509c600542e285fb0a16136c44d46dd95ae003c004897104ae0a6c392826f037a317431582ed0dba0ccc19c828b02f2314427180150b8a17ec58d862698c312a445a4b1b8c56136c25886d9116a1ef435385930cc621f424c89d311591b7636e834514e51b7656b859105361c940e486e7046209bc0de83750d661b742fd8b1a98bf03bc070815d0dc52c6e12b800f001225c42e2874589c6005236ecb0315d619f43188c2f0d5a142c2e786530d3a14fc1cb83ab0dba1d1256bc4e1001e00244b8825704e22abc14d872504de07840de81c905da06c43f587e50ed21fd43f787fb0b0a19f4199834515d6138c00a85c50bf618c435685cf0caa1a7456b82f68e4b003c004897104ae09c42f782788dcf3174007800912e2095c1388aaf04ca0bb4424884306660ce41a2817912d21f8c2f782770536161433e8833107205340ec8aeb09c60054373853116351b9e31886ad0b9e1a74373872506853176007800912e2095c138885518b717bc13b4c5981b629e2138c27114e5285610a8a1292d3003c50a82c512d1296e52d87f898af23644164c5593f220b2557c1e5052a09e22f4c2ed04ae0ccc19c817904e2003c004897105762abc2f448518fe60abc45942958bc23152138c257001e00244b882ed00f601d400a893111a214c4428817913120dc414a829904e21712557c257001e00244b882ed03c22854557807b002a14c4428829502f2026a2f7c5f70bc600522f4c2770bde17a262ac5f5002931461458c5098a715dc2c488bc98a321541b84c4f88561a9a626c4cd09ba2b7a4b8c14510d625c2625c713041d31261ab8332884719242118644988f09844284c4580f209ea621c35304be0cca620c4e1104a136c2548828987f12c43d14c3d84aa09ca61dc145066930e62de8332986f176c56f4a3188de28c20ebc8bb069620aa0e6c1d7039a1b8261ac321062d1bde37b81909867262c4724a1385da14bc0f08a1298630b7434582030609177612d85dd0c1e1712617c5850c6930761928063026913c61cc84f0954f00345534bf187322fc24e5c00f13950a460068290968b14c45a24c17808a011c2b34c13887a11042b344f1886e13c2608c2dd13b92b162198ac48dc700f43714aa786462a9a5f6c1eb17d901b618f806c97e310dc60b4b2b8cea3042554c31f18251ca61cb872895171f3459549cb86462aa2493cbf9124d26d64da89ca925b166c4964027863e009a12cc5e104b1266e1628a8a924319e44cd430f8cd60c3a014c02912412fbe2d38bf09767169c5f74ba38d22) (q (ReplayFast.packedGroup 6 0xa44ae42bb80520aea3a8c029124d1d160148a088e6b00a44de46ef80522652373c02911e1196e01488e68bfb00a44c44571805224c204dc0290135129603083b917d11146358848e80b7016c1dc845107f511060148a3d0026002c20a8afc887f00a45318a9f00162bf221ec4e1012e096c3e0443b8b36149c49689b5181502e605c80bf049510c61498624881b0334176878288171944587439b877e2ec2179c52d0bb90bc6412826389c21f0a0abc0471275054e45385f31019025e27084cd09ba1a1a048c2e7063100a60ab8097107600a427082628053025c41d8091081a2214014834505e2225c1a5882305ce0b640a9833485e310fc220875c85b31a6417389de8053025c41d833b10120cf43e78029111a102c26d82d88053103444086e7109a1dfc218858505e600a423c865b0cae118c23282f716ae14ec0e88b4c8053220420682f30dce1614442884d086210fc22083ab075e0ec4437802905e214dc0e8839b0cba10ec447843d1046290444b869b0d3a2d444f9443d887a10fc5bb830288770244220856b03f2086c49a8822873721bc44280910dce21343bf8431087e110423085fd111e15ac4bf81f90436041417f8822805322041d5886f0dce14d4048843f0882236417b88230caa290444b8a89111e168401442f3812210f421d80e701de038417a82f30f5e0e6c1d383ab10de01a41f9439b8dce16144428091087a1104485853f111e146c32985210d2a15b40fc821b0736208a206c4991101102e373862b121e136c36c42d785660dd2131c33d0f9d02660528634812f025c04c8885068a10f421f835110462ddc4cf4099812e02641a888228133025c04c83450dde1ebc085899e8133120451b4097812e1ebc54e84b11635025e131866b0816026404b840d06660cd43a280910816025c5518943033e052c0688571146d098e04c840d05ae12943a88735066a0cdc17687ed04c51cd604883250816025c431833305da0bbc0a58735033e2962431c40b0132025c20687ed0e8b098c00887448fdb02444a189e28ea3102c04b875101a21d163a2814a8ea310f404b843f066a19c42458b48894b0b5c04b84a511f204940698334894b1ebc2b884a5110915c621e843f09190c3e0cf8aa285af1b9c4ac889701220c7c16b888f0c0215e42b881f90aae194c576896912b2225c187888509d62224377c6d5149d0c3e21e843f023e0c3c61a45718122101618f8be685af024421e844104360c54337856c812302443f64157887e110433e868315ae225a0a9c7af087a10fc60084a511f22aba048c15310461a0c0ab883b087a102c04b843f05ba024436a8889146e278c2548a9d10c612343358881068a046419a84e1029509f61018a948123054c41186e70b22055c41d8441087e1d4444b82dd0d0608a4315884d08620264048827d0f5e0ca46338345069e0e2c14d82d7121e22345e18b8d0096280c02786e284fb054c411827d0cea1bbc35388d90be6314213ec40d080a15c42708881029a054c41186e70b22055c220862b109a1dfc21e888d03b209f413282a917fa17442fc8b8d111e14f435381f90a36294a377c57109c2220407080ef151e2224095815310461b9c2c8884d0efe19d435385c70be6202415481d30db7072c31b82310db6111c22586ef00a915c6547840d081610143438c5d0d4e13942e38aff0dce07642b8888f18be28da62ec153104619d433b888d110203b44fc4aff868222342f98808951f055c527883a82a7055c41d86e7045218ac2058099012e0244206835105ce0cd41998a8f05ae098c00881530295244e18a891306252a86190819f07112a3e0ab883b06a20b9c19a840b012e2a3c0a584db18b92a3e0ab883b05ce0d4419a822901320344550832112d330043d7415389c2054c440838909620c843d7415782ae208c6328c5c92b310fc2208a8e85b328dc34889e282af055c632888882af1a0c16e850902ae225c1a58863146d055e57f888d0cea1b9c2c88091045218ac04c837305b20abc63589690cce19ac347888f040608ac0e481d3101217cc4ac827b0a9e055c4014c6b85ba1a0c21e844114860c0444781f90a4e1a3c2b64aff8dce1a0c157884d086207644fc8b8d1406270c00d888f18da225c347896915fe31ac4cf4c6d8dce27e41578a0300362e34426843106962d4c1ba8c6b8d6603140c386e2836b14840da4c69837e088a633c8630d1a22125b4c1d90461278e444843d087e28dc25488f3110125a621f844116d1224e08b83188dcf1b9c4f18441087625a444986430da22a724f1c969112610ec22086430da61b1436889e294d3194c2ab49e3911210f42058099012e10fc51b84a914d21234440837102321384479814b10b91c9634c89e28dcf1b9c3928c658816103420284db18c91c96373840b081a101439284e118cb0cf43434c6380aa1bcc3744c5d94d22a720c7c18f0e01316e10182fe8dcf25a4449843b088220ec37387ed05a23172622c1e718891b9e3738823107625a4449843d08761104369864718b607e4101888f0d4e19845294c5f887a10fc34a88f298b70b2c404829b0ade31260e9822a90c710f421f844111ca0c04181888f03f2041443146e7907615bc4498c490dce1b4c4b4889308761104323829b059620240e9822b03f20d4417381f70d4e2f6432f831c8dcf) (ReplayFast.packedGroup 6 0x23ae166819d11d530063218bf7817e1912376c6ed03211f3e10f85688ebb2fe43e7875c92ab084c4aa4be983d601c401b48dd91ba2cf224bcbe9092e129c4394be99132126c4384bd780ca2e2a5c9c06501352e2e0ce813e8ca30174191821b06260c645a88b8b0fda04d22c6c59b136912be02e8bd302761fb401882428957193c1d5858d0a7d10ee40b819d0bf9101627f86be824f19ec25584af0cfe1a0c20286cf024e2e8441684f9179d049e25784ab080a194409581270d9e2e4a093c6cf0cf6049c51d4405895e194433d89e9080a2782013c31f043627ac036859b087624b40138bcb0cca2342093c21b06ba0c7c5e78313062a13f40934bcf86ba1afa593c4b1164d1de62b687790ac92b9630d852d0ad912be25784ab0d06206451bc33d1397136c3e144af8956194433e812b095e1b1c5728a36895f14244b488488957194433d89cb0cfe1a0c5e784ab105a0d7418f873f095e1ae63648994895f0034002876a89572f3c34186810d72272c32884ab114a20a410d835d063e0c4c021806d095e21d2255cbcf0d061ae4328867b080a12ac4124bcf8d0619fc4e586510cfa12dc458882910820cf419d87d5101e0d9c1738a75142a0cd45318a6d0f2627462fe814503ce0b144e8800a978b1e0c03c81e7139a2b0626884e315bd1f260828ac08d73272c35c87c90ca21a0c33f882d063e0d7436484e1140e1f641a088129753177c2a74ba18cfe1a0445447c98d061ae44e587c90d9229de27087c30cee0d0435387fd0bc631323e4c65113961ae43e4821b06ba0c7c18980430246247c53b41f5863e086c1ae83130086048c48f873f0d9213845038aff0d7e0e440d784ff016a090c26e800b03e92d46337821b0ad22fdc4734a778d920e2a3e4c6b90ca219ec51d84058436101235cc7c90ca2272c420867b0cfe211434188190d0220fc10d86b90e7312cc41b46b98cee119c1ea85a10ad6122c55a84ff0d72313c563436d8b3e185460b8a3b04361b144a4856717420db41eb82bf0e7112262448a40946f1a0433f8a3694a713745a647c98cfa0cf419d87c9139629dc5a8833d14a52e8e27087d6973f0d9c173831c971f086c4738b5e96a30cf43288a9907aa168455a809695330cf433f8a9894ef1a0433f89cb0ca204ac51bc67b147622a410d836705ce0cd45ec831c92fb1374266874292eb11bc33949438ce6239e1758bce8ca319f44be86510ff61a0434187f10fc20d7447386cf12e9239e3288a368ee71b2433b8c4e8cb7239c23f4651928625f45a88b8f0d061b3c32884f909aa25d41ae836106be20ac412877314ee196c04d8a23103d19463408651114e076426a89dd11312e3e4be894316a219f432888bb03b213544ee88a296a32d4436784d9171e2e4e1ab8974971f1b3c340867f0cf628ec454835d127a2f5c30d8b7b8016004c00a876e96a319f436a84db0fba0d0448788168737177c1cd4b4d8026002c00a8792928712c44a14a298b2a162c43b4943939625f45148b4d0fa2038c20586c9113a0d044a14b4d92fa19fc44f8683104a1b24271893d09a2186c40e4b3d878a0f0420a8b0f802600541cf4a29961e19445144b2b86ba252258dc013002a002c3b54b0f93961a0c340867f12fa19ec25b86c909ba19e445888a51052149c233835d127a19cc35f861b05d60ba427f800b0f252bfe30d893c955f149c2cc8985099a2c4a4f1c6c715c925f6340867f12fa278c33d84b109722abc422883f107a2cf441b4aaf92fa278c25c84b1155e13544384aaf89621a0433f867b067a2aba4b3c2e712cd2b961b3897495af0cf43ec4ac38c2a2e8a3e4c4e10f912abe5618aaf09f214241ea88f313112b0e26a8898955f227c26b87d892fb278c4be84b71082226c07387f3155e102c4574aaf8d0620a433d84418cea0cf419d87d5101e0554173836709c6298c2204aa983f22e3a553c8250fa2202c27184d1106a2182552c0150e812a7e25987e8953b0d9c4a44a9989c21f6254ac84113eb0cf454a497d93ea04ac4be4a9589c21f52547c2e70ce5299e3628a3494b313843ed4a5389c2293e25987ca948b16542c8887a93eb27d451bc4b70fe528962f5844f0c8527d633f89f5096e22c24fac9e313ea04ac328867b07aa23cc27f8a25145312dc45781d909c227c43ea4a2587aa119c33b83bb0b3211fc26e84e1156a239a4fac67f0d0222a441f89f5114e102c0718a0989c21f4a4fac5350b32149c4c2833b02a5278e33e8849139614244efc67d12d30cf44b449cb8cfa2a624dec043008e12424cacb93127912be257889a9313226c4bfc4db0fa125a645a84db0fb9258e2f1895d89a220724acc6150ac9250e487880a926313745634929944e29143ef492785de1e4a3a9cb9f091500a601487528a9b00a42a645d78052175a036c02900d9247e014891e852b00a414a45e9805217a20aac02902a91c0e014870291e300a4595431b80520c6a473c029178923460148c0c912f00a4554473980521ce2447c02916f522360148ba88c2700a430942bf80520afa444c02915c9002e014800a802700a4009488580522a7a440c029154d21be01489f490c700a453348558052272a426c029158520ee0148854802b00a400a482380522a92404c02914511fb601489288f9f00a451247af805223423bfc02912c51c4601487108ebb)))) (q (q (ReplayFast.packedGroup 6 0x98c51d87a30fc213e40fa8ac3087e0c9436781ab0a3210845b3845c887f1a0c1318819087e009a131c027073619ec3cf821b122a13e4131811f06462eda131c67b0736009c48a84f904c61b3c5e74263824e098c3d249158f3e009c1cd8681024e19ec3d98323124a0d743678adb136e299408d8c0a8f3f009c038839b0d02049c33d879f122a1fc24b5c14301b1235e1908a7e804f009c341867b073628ec03887e1024e1e8c0fa881f096620a22c6c33d0f8507d61ea80690b4227f455a83f9083e2b7c27f89a2804f0e6c013894503e912ae08f8b4716e60e821b6c6650cde086c2c68b8e83eb0e6c1b3802703ea047c0388adb0fc60cf419d87bf0fbe0b9c5318335028a138c3ab41f5804e01c41cd86810fe20db445583670d0201c43f8821b06460e6c327867b15b6299418a873f022e046c33786650ede302c2c6899b114e20342c285d111ad009e1cd80710d02049c33d87b30f3e098c3d286c906ba2cac18f87bb14ca281c013806d0f421edc0fa87ab0ba207742c387b084c70e6c1b3812700e21e7c33e8262880b13744754263867a0cec3ce87a105ce28545318a7514da0cd44e8878680e3098c1cd80710d922ef411486830c9e19ec202894512d620ac2c581d914ee209420580ed0f8612ac29e881f0b8e0f545608aab18d22b924b5c675121e1a9c2ef87fd15820d043e1494586ba0c8453286b8880b098c1cd80710d921a0c093867b0f460d7457f840511d6313c33b86750f6e102c55e84e30f3923ae005801518c9098e1cd80710d921a040938a3b0f660d741908a65132901c61cd86830d0219ec038826311d620fc40c891589f2047c48a848d0ce20d9c4a248eb84c610fe1cd86c70d0619ec19e843f09f21aec30d89e315821f0a21fc68109b61f4a131c263108201c41cd843f088312a441e443f8d0220fc3418819023e19ec233867709c226f424787c509fe13741a0836705ce25ac539843e84c723ac220826300e20e6c341864f12ea20ac2c581d9081603b43e1853d0676171c4cc87fc92eb047c1cd867d0cf60cec4f484a9101e0d9c173815514da29d44ba879293d30cf411487d7109e0d9c5cf858b129207e461587da928703dc4ab48eb8882098c341833d05e20cf41cd833b128623ac54e87da928719ec1cd8071067a0cec08f82af11d61f5c4a18b8c91d71a0c2708aa68883098c1cd86811476229c2208899081603b447549df89c6002a220c6810875098e131844109522102220c39b0d06110419e833b0f861ff42f98999982e2b0202dc11f07aa274c5998599138e293455a846d008a088410f85010746026c02d800a8883110413149758bfa257e07b805712af067409b4441873619ec2548440928707e45cf492587361a0451d883f067a23ae19d87d3101a0d9c244c2e714c628f42718b7a84c701c434186810cf6098c41f881911d620f2131c39b0d061224131833d06762a9a131c5270d0619ec33c826291d7119c43486790a4e250c5a348698cf2255a131c467067a19cc173826289131a0444c843b867a2822038c12700e21edc09386830f4608a419587a5073619ec1b382e712920c5455487ba87871b1c4874071824e1e94114832b024e1a0c3d186810f660e6c33d80710f761854505848912cd01c609386830f461a043d9839b0cfa19ec1578591067a1e741b382e712ce29b418a8a71024207e4110821f045608bc04d87870392074c02480710f42298c19a814500160f0c4dd8036873727a433e81270f7a1e6c34088ad023e0e6c21d832118ce0884492443b8cfa21241cd879b024e1ef44f4833d0fba0cec21d465185d625d21cdc39b0cfa049c3de8681115a27a408f867b0642257a1cdc67d0d0222b409387bd13d219ec1cd88c10ca221a43fd4651823e1e6c191821b0b3e19444ef48698cfa266445d81d90736230447581270f7a1a0445689e9023e135445184ab0cfa1a0445689e910fa16745998bad131a1364265800b10d123ae33e81270f7a1a0445689e9023e1e6c33d88eb0ff60c8c10d859f0ca231ca475c67d109219f445d81d90f36049c3de89e918ea228c20580ed0fba12ac19d887d102e23ac2fe4c758cfa31c62708c27867a1f724ccc67d073626644604b5f8646086c3288b5e933319f44248681115a27a433d85e50cea26644f681e5184d2666293879b0bca2c6433a89ed006a1d6c5a18974873719f442481270f7a1a0445689e9023e19ec1cd89990ff60c8c10d8bd313bf27ac18c82e90eb5266633e88bb055e26621cdc39b0a12277a5afcc7116bd277e33e89df10910e6e33e81270f7a1a0445689e9023e19ec1cd87fb0646086c5e98c73911e31c64738318873719f445a862b0db2212434088ad13d20abc2c8839b043e271c43e84470c6e171c637c6750d4d2b6e191821b0625266633e81270f7a1a0445689e9023e102c06d81370092280a4abc3c513310e6e637867d10921644157862b0cfa049c3de8675073621f422388f70c6d0e6e293867d0d0222b43cd89e90cf6255c1ea8b330b320e8c1cd8ada98df19f4424862b0db214244b4431b84360c6a636c2d50c9531ae1e281ed10b1319e0d381970135253633a81e912993196009878698bf04e409f811d00c6026a62ec19d013531460058013002a1d7a60bc25b1555303640785e31699302e10d83230eba026c33786210ef1) (q (ReplayFast.packedGroup 6 0x241918157023e02440fc80bd043a0f3c228caa715ad055e004845100d20c8c02284970abe231407c8bd71772299205ec009064601140ab845109120f6c1fd80690646169c4aa83f907ee0efc49d8b43022e04f405e875089130c8c4cc81c307f70cf43eb41c3864601a408f813d008a12243f683fb176624340e14489864601a408f813d062e0c4c33889e7042e123c4d98bb287f7169c1918069023e04f417382d90ea21fb405e8bb3049a0fec0808543019e19ca228c00906460f6410e88c882af0024191804508a201a424b81570912157e191811f1332087449f80f70741055e1918069092e169c4aa893b02ae03dc1ed8bb914fd011602180450121125e08b80f30275055e4cc821d01ee03cc0ab4489893a229a228c00906460f6410e84e1092d10fe2968a0a86171f643ed83d10f95088622b83f8843b047c44740098012087202bc4cd1261002602b80090616211456e8697023e119c110848f06ca10ee26685048617015c22041bd898e11c2098c451087d015e02b8009061603e456b833d0d2e03d407d80f905ce1d9c098852f06ca22f419d8469029606f2185c0570952242202bc33d00ad088634b82e7023e0c7447d84670abe22f20dec43d0671015e24e800900ae1f643e9869705ce02d4093c47308ce19dc5ba89568243219419a40b589521f4202bc2e70012015c4b68aab11521a5c5fc80b5022e24541738aab0bfa2b4c5c5406f8282282202bc05711522454037830b091101be4bd815505ce25b4037876f001a25d40ce822080df0b9c003800504422b4c4a1405785ce25b434c811f024201bc2708745024e011c1ea809b033a04dc056805702b20e843588b8502aa123c33181bc8013002410ec841043a0cf43ea833b14ee0554407421d85ce1e3c19e87d50676203c0aa821d0bfa25ec4b6819d12ea04fc02b8792843b0b9c3c785fd12f625b40ce897509a2138c3c98b4d00ae250c1858a62801310ec56e8ac1087619ec2a98699023e223c1ec811f0d321ddc2a982e70122284c18b8011001208741b2809b132a04f40ce81c30201266634c811f111e2aac09d899907b12b0621d867b05ce2aac56e443b88762b942398ac0838719dc1738699023e119c0488bf915fa070c45e4aff8776168c1f8443b8cf60b9c5558ae5093a10ea484c33d12121f42572c5530cf623141738699023e223c5fc8a1301220c5c1ec8011001208741b2809b132a2d6a4ccc05f11cd02d6173813b0272266405a809a95a717f40aa80570edd2aae34c811f027604e405a87508cf712a433d883d15a603e407d80f50f8a1e04174834115561ffa569c67b095220f42a9867715a62b7624e883e95a7047c34c88fb08ce0f64247847f097a0fa42828175026d22f633b86728cf722f418484a9117a19ea561c679184122f625488bd15832424173833d11ae1f4407d80f50ece2aae12b8a7306720d944dd490981f20e6c0aa8924917b12a445e830b12120b9c19d833d066610f43e8490985ce0cd4199814509c224942718834917b24242c0833b095222f4515c49d136d255e04b87d0917b154c34c88bd12f607c41b28745079e011c1ec8a2b0136265409b87ed015e0cf43e887db0bda10f413b490989522422112c4e1118901be173896d0d3201bc3a28225008e255a484c2e712da1384492815512f624240ce813712ea015c3be4aa9893220fa0f8c2e703e1255e1b28363013626544ab49e78ce2239c4f34aa78a3a15cc2ac4a2b8c021a642aa855b0ca607e454486ab068a139c515831c80df047c34c83d913ce1d142468671012a02340c98865026e0c745e8806e953b078412182b7058a026a54ccbfd102d29fe1df8be917da0afc5d94a7781ee03cc3c94a6d80ba03dc53681350326026a536c063033a04d2533c19318b92996604809a947714745694a3989a22d32509c2e701222b7418b422585ce0892505c25b0b8928260c9815893d313444ef49e3867a1f52050c0a10ded268e19d880e844b268c11249e189c61d0a0f8c1f10449274619e87d0936f0cf43e949a386660984014499986c60c4c1478332932b01045c94975801a050c51c809a924b0cec40549158676203231ec5e50b461522184c33d0f7d098e2f98b1e83e30c740df8332837b0c2413181f1037a06e400484e300520f2431e48d7867622f619e87c0844b0c74199828f044918f62ef86a70a8e171431e86d88ef30a643bc47cf8646086c34b833d06761f04173809114262fe42eb811713361d9a399c7330e291e7e2718b4c88a31144367c425081519ee27087ee8bd303e41cd445d8d2e2f52228cb19087f1b64487440b963217941e4803513d90e6e07980f70ef9098e5a280288443049c4b6809a83eb00dc27183c6824f1a5c110836306390486175846f0242114406c40718a5e1f3a013c027174219fc341882d024e1ee433d88d7004e2e8433f8683105a049c3dc811f13c219ec038832312cd01c633f8027108a2e84341882d024e1ee408f89e10cf61fdc03888bd03ea22dc131889f081603b43ec833b10c2204c2f48b9f04aa0892131c0270cfe21140138a9883eb009c33f884500e222f40138a6713c101c6013867f0fee16441578ba10d0620b409387b9023e278433e867b067a1f641b382e7173e29b40fc822b03a6204c0aa85fd011e0892013c683024e19ec1cd8071004e) (ReplayFast.packedGroup 6 0x1c6c23c499980c604fa4b6c6670b8925ae1cc839d0aa9252e5aa89438826295249ac1d5180924c603485a9169524ae34b89ee8bbb1aa41b985dc879300bc1e4491980a6165411849158ba222ba484c5f7158d1d2637a87488d9f1b3c58c47e782aa1e3c5a68745139a01e420847798bc6096c13a466989c61344475463d8a521522303c1550882138c26887450f0d17760048a468b6f178c13b44518d3a13a43574437896e291c3d8437181f6241a0fac0510dc5033e03483b9006d02d626889e0801302d40048c71109102d600488b50952228a03dc60116fd00260678a95019e07d442089e3019e210400480b5134601a403d815514ee1e4c0f38079139a00dc1dc8a3883eb00240678841016a0cf419d87d5101e01ec0aa8a770f2601740f3844103e9064e2948ba8819f00241b880cf09c219dc05a84cd09ba064a1e8c5e304b6273413a82c500f9064e56387c506821ffc3f385e30d4e1b64163827504ee07840f3807d03261e02185c30b0fa50e6e417882707a2207a1b8c0cf016a002419e833b09c219dc3e084cd09ba10f404b85e30d4e1b64163827504ee07840f38a050ece064e047808d06e22212067c0b5019e12a441e849d11320d2c5a9833d020a1f44131892502aa1df41cd800500ba079c03c895f026e060c0c9837501360a6c61e440f8c0e16da1f4c0ef16ad0c2621c84370c990b8e0f381e10f05033e0048819016a0cf406787c30ffa055403d8bc483630adc61e40cf8676206205ac0cf016a2a52098c34b0ef1033e06780b50256221c42d878d001220a43f98841113603544588327026222bc0ec88d901b603bc5a98451020a22944a3870a826302d444d8a3f0cea02d4095888710b61e3400488290fe6210444d80d5116218f438540d5869616040d882e2819f02d442087f3001220a41a5878f0676203c52188b101aa036c067813113f222ba098c6630be604c43588b2308e207940f6840e81ab02d400488290fe621041a5889b148622c4193885b110e035445781d911b203bc5a98451020a2294090870a81ab02d400488290fe621041a58a4311620cec40783270cd2198c33685f3026216645918bb1091200d40f283e90742035409d41318cc604c205ec0f50179049e29888a8816b049c56e80b508ce0c2400481270fc60c9c2ee83450cee133426e87c506821ffc53988850fce1e0419b89c116e5177600488190bba03d407d87810f8a0d043ff82ed04ae133443245dd88ce19dc23f84cd09ba2b1c1d386770f8a0d043ff85e30d4e1b6448488430b160764521853f108a146c2ee49098a521774521884488d319c4234846b087a219619988650671232629788a985da22f22c6c4cd1679049e093830914550fae24e87d28613138405a4127816a1384184833d001202d433b84e10b1a119c240832702560fac3ec8695024e26f45a9809705da0bbc0828b730821223e1df854a808b1804022486582f2052a3bcca890caa23923a8c11d091905ce62786a709a2050e2ed881c80f703cc177814314ea0ce412d825502e6056403d84d100251d1617781431846004a220c4d109c601e40f689cd001502d605a84408e7f080c2c0855b11da0f3c5bb470584062a4a2fec9a1060102d619e85fd01690fee48c803507ed076e0ed83fa8def007402a445185ba0d2c5a98105022204e42288183055a0dd22fec8c50bfa19ee25487ee8bfb17f40048481025612a4259887107d6227c33d86b18cea18f2090ca4d128e1ac433881208cf70d2c17f812b10a622745a989350676098c4fc81fd10160314078815500321df231ec3d50d2a16642938ad9091218f2304c66b180d17f600485fc84c703cc13145fd895220922afc4cd14a5063e0e489c2830f061c0c742ff807600f417f43cb805e0f2a131c2ef0232098a0b9c17306e112262b48563036e2cd21b1c0a90ded06c610185811866316c0d88a4a85c70d2c10188e51866316c46782e305ca05a430481130e0a1c1c1b186de88a30c04181810f0dc507d603c81f487f70ec429f43eb8b020d2c10188e518b6233c0d8855905ca262c01d84390c120e6427681130e0a1c1c59f83638dfa0ab400e426388de25aa0e1cbfb006a11fa004c0091092309c27080090386228a112c3eb07b1087637880548387002463041578cea098a022c5570ca62bb2004c009008a055c3c783fb044a21043e7821b0d2e1e3c191821d0386046c53b8a9d1345089610d86970f1e0c8c02e8063044a045c08d87930136122439f42258d2e117418c82eb0f25070e3c783231772070a0abc04502ae1f5419e884082af00240ab8224843b1e3c191813b027a29dc0ce819312560d8c04d41578d32055a0e1c13f033a2992048c90d01f60e82022c009008a1ddc04883fb15b90246004809115b902f607d8780812321141918699133208740ab83d9012219dc220409186461a6408f809103f208741e781c3154e210a022c04508a202f2257c21b0d2e166c496894a891314bc3bc44518f9e0022022c009017a0c8c34b8045044a0fee10d86970646047c10e89eb15b624fc25783a0817b02f433a86770cbe1994004832309120fec462811f043a0c641e781f908a1122605e86770cbe0024462815786462664079855e817b12740ab84890179150e03483bb0b4e0fda244c699136d055e05e84e10d32231205ec1571456))) (q (q (ReplayFast.packedGroup 6 0x29ea399c66f0a52020a38dc105133d1c360ef8bb48ddb096c30885c48dcf23bc04d46ad962e2b2c2ed88148d1b1b1448d461981361ebc30c464f88ae275a2c3c80f10ea22bc0ee85868bfb2c4c56485db117115ee2d189aa8a77019c1fa453386ce0c5228fc4250be22ec2278c6bd0d8e140a24bc4e309a21f9a18bc32b062d120e35e8a6f08eb313c35385b9010510fe2718082882b170414986228107105404143c992ee1a446278a6f09c9020e0098082875f16240ea822a875705ec26285028633220c18c40c1857e03021b8c4c512010d8e3498a41131e240218cc8570f1223fa128c5c116a906ce32781b3060906d612881b484231b443538c4f09b60eaa060c0670181071e10881c685ff1b444e041c588520f2206acb6d0a91000e18c8003067a25fa001c319092e0c6426d8319067a04440e2836302be000c19d83710ed21f0416384d9090612b40f3843f079a24c2001c67d0632162c184833d13960bfc23a80030d5a1954329869b0d3a0c040ed81fd03b227e429f80e111a9000e33e83190222162c19e89cb08ea0c2417f80d500061954329869b0d3a0c040ff873b075e2d3a23ac4db0f8d000e33e858b06120c6419e89cb05fe035408882dd03b22e5c4fc83e9050607f40708475000619743ac851f0c15035633e80d507322b4224bc33d09b61f5a0e2c15f038a0c62241c4d90ef2136c4f041c586760cf4256843f09b61f04173897b09b2132c509868706ca096c4ca88650672003408b89bb038910fe26d87ca8757176c4f0437189b61f6a1b1c34b063228dc1a28319067a28aa0afc15f06310c7619e879c863319f43548373001217743d842f586020c0c104820713f50ace0e487788547232445e82ef074108762bd857d0fd107d61dd85a712820dc459d41c58dce04da038c5270b2e27b42a38071037b00d41cf404d809a07d20c8c5eb186d060e07d801682bb01a402e8bfa82631a5c10d831c822312c400040a98b86071429940a18d122684346408b81ae06f2041c00b002a2bf2000c67d000100e64ca83f28003177426d833d01421efc19d87c1000215e42c287d902c21f5a000c0390bba28fc19e80a10f7e0cec5cb899f0f821424041829b05660a8c00087d709b2132c0f487790d0d00060fc87bf0eca1f34000816902221abc32687d30ca617ec300862d0fb214ec2b583ab0f95020e01c85dd147e0cf405087bf06761f043e387cd0a120dd40ae80a90fb205843eb8ae90106142405487d902ba1d9409883630b8e18d42fd84d9099610fc343400181161c0437e87150e9e1c1c0c1820d00021264089415f867a292a041c0830c0a064435686310e1a1a7458e413182ba0d8c31b40a1855e08a419e85dd0a1228fc01c81310b22059417f830906ea05741b180a105ea18d431b82310bf6171c26d821d0fb2213c26c84cb0a4e282c343415d82ba057c32a830285eb0d8c05089ef0c6d00e619e8039139617720b2c60503fe17f20b1c16502c6262c18142d7939a00ac1e8420b875e173c38d41838c020b5c54441618b36299201cc5dd147e0bd419e803904521aa419d818302c20acc151820b09b61f3c3ec420b85f218ac354820b14fe08720b0c6a90bba0bd419e8039147e0cec0c1816106e9060e191862b0af216142c78a7f102220143e0881300d2125c25741618306142423980a909b60c62054c3090c022a2431a863112d6193434d869d083602a40b086ec86330b9c19187c1142629ac3ec8a1512f60d9404d86970436266c18c81170ecd00e619e862b0bba282401c42f5867a29da105c6010a3a2a2403d8bdf0c9a1a6c34e820b05ea14f42ba85cf09e1082e32a82f703a2120c256820b0e660f4a39fc68b0e7d270633a89c094db1a5c53645d785ce175a2bbc68b0aed1d76349875c93fb16844fe415783ca055a553c675178d13c601f84f086c710cc1b149c1921e2702022c68500890f4620483d080f71a1403d4aa5873a2cb2255c467095529b62cd8b5e8baf2fe42eb402583d600920b9c4e102e51c160028a6c8aef15dc382440b8cea102a3aec3230eb90c6e34b831a953b19ac5a8405980b22fa2252c5a1094909f6342827c9403009c5004a238352288a1b6c66b06d92a3e3498a8e952b069c60e499f804e267a21bc509086d157e26a855e832719d40c94a938d262e7a4b3c69312cd01c634b80708d6714d4580440d85ce10321e5c429079507ee1478c6880730cf451f85dd0d5200e43598a7f03f61da253fc4db12f60b9c3eb84d9099619d42f9868704b614a419c88650b8a035c31386970ce507ee0ec81fb072e0e7429f46b38bba0cf419d821d89b61f020fdc2af06ea0c242ee850903b22e3450186b314fe0bdc1f480e103f6057c329869d0a7e2bcc1d5821c94ff195432c82e102be076c0fd4a7794961772532c52712992956031824294a7195c23c4a3f8bba0d2c19e8a3f1395292e26d879c947f0cf41a285dd14570cec509c4db09b2132c3e08a630d0d28262c8876989b61efa01cc039007a1da4157870f8b2208ba279c6310c6a106c22642d78c9a01ec32a869d06061214279418b83160b5a0fdc0a1032207ec370870e93df09ac11840a1807202824e4c699139127ae2f88abe9383136c4e049e38026002c55249e189961a1a4e0c6a7189e177c2658687067e2afa29bc53708f126f6029822e8e37) (ReplayFast.packedGroup 6 0xa4a464c8c905251b3e36782928617154c18542258aa60892257c4af052507c62a981f089131224149412182420a4a358c6b10525102e205829293fb2e94149445d88ba0a4a4f6cb7505250c6e18d829280b7016c149436d86da0a4a4e9caaf0525271e60b8292937b2a7414949b194a20a4a4a8c951052526964fe8292931b29b414944a5894a0a4a4a4ca4d0525251e2a98c5280db01b414942f385e60a4a496ca150525230e4e982928ad715ac14948b1925a0a4a44fcbbd05252116548829290272ec414947f7975a0a4a3eccbab05251e6e4f682928f332524149479596320a4a309c61305250ede1db82928f1f2c8c149478b95ce0a4a3bdcab505251dde56c82928ed72844149476393620a4a34bc98d05251a564e382928d1f251c149421984320a4a2b0c5610525085610a8292843f087c14943d587aa0a4a30bc6170525188631082928c37186c149460f8c1e0a4a30ec61d052514be29782928437086c14946238d1e0a4a30ac6950525167e2cf82928b37166c14945a18b420a4a2d7c5530b5d176634b82928b331664149459d8b3a0a4a2d8c5530ef516b62a98622844f154c113456d8ada0a4a2b3c567052515962b282928ad315a414945638ac60a4a2d5c5531185165e30a82928a5b14b414945278a4e0a4a1edc55307b510ee2a985ac87b3154c2d542ff8aa60f62080c597052503962a985b081270d5c4de40538bb2190a023c38f071a0b0c194404386f60cca020c053150d003e2708766801b03945ab4005808e0104007800500860034049877d093212a4258878b0f1e1d8c24684f90f360bfc3bb81ab026e136c080409389aa024c023800f000a010c0068793093a1e2c47d848d0d2210ea313c65f08071b4c48d42ff801e0014006877d0962044400182ff0f310a4e14988b1134a211436a8a090fee1dac3ca84d509b6189c44f87d9080603b41a088130bde315a504c76b134a21141928293116206ac3ca8a090725282e192896314130e34167857093e30c8450d49d78d7a1afc4eb8a1713c30ccc19b82ef06e1275e00882ed06e20cd24d2cad70526136c4584995868a1c6a3dcc2d1071d1dae3dc876b113d1ee625887b88ed70a4c26a88b08c4f19d414989d711611866034811f144224bc63345ef904625ec6334293852613744ca4293934a12dc3dc8619029a0d044098293163613344ca4293852614245f585e304b6240445b876b0bde00444ea45ef8826219433785c50bde189c19b809513712756480825b0bc6104c00388850bde0df42e28b7d0ef11dae12d85e3064a0b0c3bc8277005a0784502876b034e018c07a82ef026a034461149018d920d5c52b86c906ae2604332865f12012696422833d0c3318643ec49958952227a45fc1ed0a9d22de33b86a690f30d444ea482d88960ac431b471180d204fa126c069064a0932376c34515451b9e1c9838d059215c2346c6c9127918a61768351132a07da149c68d108a1b4c14986198952138444f41a38582068c446857113490b061c682c1072515461a88328894f15c437342c185aa15c2149c7d90c32129c34688450f2a1bbc1aa82c1116e0a4c3fb838d0e06319c3dc855101c6315230cc7d9116e0a4c3fb81d90d1a21143ca84a717ca258c41687b905ba27c2253c6190f72129c33b84b1113d186645b82930fee076434688450c560c8441688d901da1bb2253c2930d1a21140958c4f0d4e176c58d84c103ee0ca21bcc6650cbe1862149c68d108a18ac284879505a2282425388790b520a4c3ec834110260de42f686a717d6193c32286650cbe0d4c30c862885271e54346884514120b4425388790a9a0a4c1c78711117e15c2253ca0913c2129c44f49e18c560de2376c379113d108e192896286f3138433b87d90d4e0d0426686ac85271a3442283250b5214241bc8a0b13c21a344228a0905a20a4c33286ec852730ec1998c430526108c58d4a0b8f2a1a344228a0905a222343ec8341102617b432786a7013619943d44a098d1a1b4c42248bf88ae023c2d4864917ba193a45bc8bf116d27061a88aa0917f1a3446a88448d1b142434646ed89a2138c4e086a68d1b009c19e833b0fb2204c2f684e1113e177445f868d09a2138c33086ed163527be2d1898482cb0d340b249e1811e02540d749d789b2132c6078b1a9397114c57f49c18bb62c6a094c08d016e04a24dec6910d792696160838a93430e4c1c6835b123d266e19182e9042629543ae4995863e084c48945e78bb2179c005465b852a2c7a264c4c90cb5262e36986a6927f16743078644911f01a42d08248812301a41918699023e2d1c49f8091027510a6013846d0916269427f8008879b169c447402f805e10a41e6497f88de0464248496387260e2c0d3857092b30c141808167022524265e681bb03790ef61de83b5161d1c5648487fe841f083c1d9872f0e2924c6158822e88c3118424849098bc624223a3c583137918663d786190d7e05ec19a472d8e5a1d1a480c333082a1af2477c15f067a13843ce45338d2614ca1a9c66506a630a2202c4cd080923563698a349077096c41d8276917b0984199462d8d1e2562066c62d1385032e06580cd18450ebe15483ae8f9f1804101857d0f9e01143e4855a8f9f18042be820311d91e260b4899e8ed306a463380088e9f138c4b186a68c7b178431e473b85d6)) (q (ReplayFast.packedGroup 6 0x72e180838b06b228da028c02500a2072c459430186420e341c982d51011072e3da8a350396226c46283ab01da0c043ea43ab91b22a6c4144301839622bc385847709c6242c3fb8a388397076446a88ae80a30094028812183b2074c457890f101d01460128051116a1ed444d862b024106ce33a8c0e82d3138c51c412186ae251441488d901da1f5427184d1169a24044d840518f6a226c24280ef01da03843ea88c509c62a6c13184d1169a20a4028880f181a05543f3883b005a1e4a012c3ab120600944208af90b2208a436986c91136009c3c6885b04d61ed4180848501de03b407088c50e1611dc54d882905ba01443e7834302421ac43918105115e1b840d9853e80a31644013878d10b6221c15482670462072c0fc82030dbe1bc424c88a500a21b8c5858055133e05a4357869b0d3a234c2e984430c6d01461548051014a21d431b86951229121646c848510510c063da8229004e07640e988af101e19d42f788290932229438587cf0eed09ae258889a84cf0aa462440258fe60094523889a834319d4351878e81a709ac1338630804b0eac4208af91206226c01285871052034c3508841064a0684031805d0ae20db41c48333033e28dc3ea82550682203a069c02710520b740fc85b117be0c04457834501a60cca350caf905860b3c15e880f17fa22bc06984a7111d068642083250486072446c80db01da1f540d08389132a04d22c3c3ab1082121654d88c486370c941be891f0383046c18940d38ce219ac16d86010af2009c17682ef0f26034c0fc8045060a156c2738485020a0f3c24a88a481a707ac02e86650cde0c94121829b070e18c42e3854f006604fa012c841064a226c01386a10cde199418d882901a6166c01289b506d900962cd86650cde0c940fc81c1043228dc0128069046e017455c40259052199416d8305020a0bbc09a80250f25034e16d8841064a009c457858501a607e410c8301060a28dc1a2810507122a8c11d880f026a17440ee8c5881a722bc2c2866b0cde2104192858700d21684069824b0aca203c14d85fb16d5161e2c380d300ba0db6176892681a721041618325048625cc0e481e711b21e4c06d80ed01a61f540d0813486370c941b682e905d6086c18d8793137a01742d0824303ce161a350c841064a1a840fc821b043220a451b8937068a0e2419a8aa3123e0504407888f86821f52350c841064a226c35088291256223c3854587915e203c2e885869257210419281c911b2036c07687d5034224ac0828135152a08f42b883889257267c1a286b787120cd40a0891e8d430c9424bc5d917cd10fe191892a8757226c1d580270bba22d419e833b0faa138c21f880f02aa0bbc3c984d1001630344e3443f804e177419d880f067a1f5435088b50c461a8c26889c7087d0eae350889b004e177458288b50d8a125c4578bfd0756203a20ec11b01350eae01385dd116a1074414869305ce0d9c430833514c61054054898f0d8619cc21f83ab08de0d8a20ec33d0faa138c0aa841d0f2613443a2441d80f2134400589cd0392079c20e87f2892f226c01385dd160a22d436284970cd61adc19e87d5067630ec2718333101e096c5a64497892e268a238c96f10c22a3c130825f08e20e8c04d811f12bd125e4b187f303d2125a4b1c963105210740e48497867a125c3ea49638452009c44d85dd116a12c43da8963023e0d9c0f849639136009c2ee88b506ce25ec1738a630b5a0cd41d58a4085130d445f2838d051205c405d809a928f14d452d8c110a6a296c46c87f9128e14d452d8a3b01de1fe44a3853514b622443cb86e784060b7401383051486059c4e18c2d0502028c631425d8dce258c0cb886e838f0bb412e81c6943f0b3c50f4a558022095c0aa886494a3119c30a8672949b0bb417780169497135445949a189ba133458a4005800a2682505c0051415186600286188bdf00142f746e7800a1b9a0d1c00503450b0600282c0894f00142534379800a0de2211c00508451da600287689077001441d43bd800a0ef2484c005121128fe0028a66837b00140de4963800a258a060c005018107d600281f480e3001403846b9800a1ae218dc005063528de0028c669457001462f498d800a26322a6c0050a9901b6002806c923f001448f4703800a1c0a468c00511a1225e0028896911b00144464a1b800a2d0a50ac00516c1184e0028612857f001415f4889800a2222425c005109521ae002886a90df0014437439f800a0e7a1d2c005074924ee002893a8823001420843a3800a0e8a203c005080d23a600288e8904700144114809800a20223f6c0050fd91ebe00287ae8eff00143bf42bb800a0aea146c00505191bbe00286ee936700144d94571800a15c2483c005120d026e002809a93cf279c08f832117a5284e1a087da8f0f31043e14211800a284c3c3837308221aa433e8009142a0dcc50987870cfa1aa4004877d0006044433a8017067a084250ac5090abd284e19e800509621df420880968a7716a422b853a93ab167c2ec821b0ad11d4e3a98490927f1e1c2588a9709aa1df22a9c55313a924062a989008153154c05444158aa61052149c93f0525223e44782928c5b18b41494a118aa62b8228fc51f05250a8e1518292934f269c149413182620a4a038c071052524ae49582929413306c149416182c2) (ReplayFast.packedGroup 6 0x160c02041658d1205920b1c68902c51da619287ce83970c840e540c1811a03023b1c36b0f691c2e192870a8ddb069c50f461986421862002c31f00091b6604787688a1313244c440098da600220d7c509035d139628484e48a33142436c445b8a12116a22fc50908bd141628485048a07142428140258a3200920d4c1a9004906b60d6802483330664012419b8336009227ac4f50049132e2658024835706ac01245158a2a009228bc5170049116622c802488ab1154012445388a60092288c5110049143e287802489f713ec01245138a26009227ec4fd004913de27b802489f313e401244d989b20092365c6cb0049136e26d80248daf1b5c01246d18da20092363c6c7004906960d280248dab1b5401245f188562d8a26ac60f13510c2643f84d710da091c184888b0a4e166439385f0861321fc18488390cee0db43f5843908660f0c448800902e61f34184833d1071002636286d100110f0e1578c2e861319dc1b687eb09ae21b4123843908660dcc1e1859d0b3222444458c2f05360aa426a84e109ba133440380250846307c57d849d0612220c3bc825b068a18541ea8467179a0cdc1b8848a8787091c1e1852d0dd91c9e2ef89848ddb1354012836d09ae21b412384b7093a1eb4441861513fa1574422846711922cd21e1c4dd078517c626b886d048e0edc1e1c4cd08450db612384d710da0f0c376836d10fe12c43d68435908210d21dbc6750be20eda1b6c6750a4e16843b183bb135e137426681e306da004c39346ed9072091c1e1816110b5108e00a801300161c9a1e1c4d710da0f0c0128423107212dc3d682470012188c19d8807101e1274254888310fe0f544d284290779108e44584d710da091c21187ad078612dc012442386e6168421c843310ea22442c28b030c5e0a6c2e884230bba201c57d8219061228dc37648758da60b44211485186660cdc2a2c2ef13710f0e1e1854510831b540d58a0a87871eb425883c28a8b20e42a2812b09aa000a2aec61507aa15a22a2c4d510fe126444184d710da135443f84b10f5a225436384f912ee288c3d744d789a612b443f44d38966132626a80248787135443f42478786009412384b310d9091e123887f078610d62548024848f132444a82470a3a222c28d8439086a10cc01386790776134c44885790ab618d431785c7182a153c3f582a90406201c41081ed03ca1c9c2358a8e89a717944f743c3848e147444584c9112a134c1e1880689a70d0426944c9804e091c3298a84848f009c123888b0ae62102123c027048e22442bc8840848f21443f58439086a009c420855d0afe07e443685a5048e135c26487ac848f009412384b70f59091e2d285451072091c163885a848f01a4123885b8676201a2a2c2d10bb9135e2d280691696135c41c82d1122e151412644d7867a134e26d87cc899312c443f84d30cf20eec4e5899d07b6119c26b84c890a3009c2c08841886a10e42aa480f8bc6271a004c027001200944078829896e1e92407c025096e009c00488ef0f791fce1ef890a8fcf076448547d58776241a1efc9bf07be2b42162c65f17290ade16282b701351f3e51b821713b224ba3dac1750f5219ac35f479f8c2a0f545c1479b86461e4e08b89668f1b0bac449472d8b462502226c41907661cb422647778b4e273a385c1a713311c0e4a588788c27069c30946a184c210420fac3bb0cf201a40fa854303c607ac1ed893b08ce191607a847e8a5714ac1d245dd864a28322c3c1010a4e18b22afc5270ce5072e0e581970ddd154e50b856c890b0f544bf44778bca1e6a201c5970d750db62ef859b12a109e618f8be506a207dc1c682bd0e050286296860f0b890096050880f04f2009213ec5df124109e6270888e84e3167c36982d10bb6183c3224169946e04f2050c02502d202842af4263869a181450789368143210413180a10fe60b0c20485e309c21f5412d877910f209dc0e481e703c220a41b6879300fa0ce406588d901a2038c54a87b48123024417f8b4684c719dc20140a18452098c2af82710a5219dc60f84e1082610244c088b504b621e42e288290bf609e40f681e5142a0db42a98885067229441a2837b06fe15c44c888a5015a032c0a38bc9014204d43da427984b6138413c877911e20b2450242718abe22bc0ec825b04e221e449942719166098c33b8981116a157c27087d501c61ed406f80e901b622bc20985910452009c2f7825b105209f40b2852d0b8a17ec1388779053621bc5c68b690c6a056c0fe80a5155909c65e688650ce2242423f42638bc617dc2668b4c82d327d401241218d262ffa028c86101522a3a012c051004a1fcc44d884109621ed424c88a5067a0cec3ea880f02aa134427182630fce079c3c94025804a014444d812101de03b407087d504e219d4607816884e308a444d8027108217744578ab303b211dc2e382710bda268a138c2290f1a216c45988511326073c1384477915e07641148ab3004e21042ee88b509621e3444386a70cca13442718b4d0676203c4e38a610aea1b9c1b3882884d716740b8c59702e1048601281211136009c02888410bba22d401288d905ee0cf441482db0faa1a4c1b3886117fe30ec2e0879e82e31af460087ae80a309ac0284125824a05f40b8838e888715c419a4051804a1ed402887f30757108c48f81971415))))) (q (q (q (ReplayFast.packedGroup 6 0x2c541b38a62912b0d9c61d4831896211cc00187b90a6a0cec58086a686d7115404d436989b2132c58a419d835211540124017867a1f6c0ce881502aa110427184d10e8a005a0cec8b9102a0cf43ed815509c2228425887bb00062304079801709a201e44ef880f139a079c4a340f381e629d43d7836906d606744ba42158a5e08542ae4183830611fa3fdc10514011fde07d805f026d060e07a81828f7319dc33a80028eef11642b847438dae1ee2352c49d099212643e841cd821e073421c45b7893a132224bc2bd146d0ec600980150fed0e063538a3d0bf9050636988d512520b2c0758353146e0e3a07fc1eb0eed03de1c480f7149a0502075c009123503661568b3681a30c7c36a8005112a066c48f838a816b0c7c10d8496811b0bbc22181470135012607583b114a6076a015c0d9114602d44be867704b6307c0248779139a0b241be8a0510060ccc015867108fd012606c88a312fa19dc60f825b10f220c42f184cd09ba02d43ee81c9009222ec50a852905de221406585c511b2308c1bf857106aa0dec5e480e3132202b409a87bc8093072406c88a312fa096c43c883106e603443fd8677183e2bd42c884cd09ba02d43ee8535011a16dc14d886f06fa0e1c1c1823114e60cdc442804902ee1d6c01889f9026a038c3de408d81a20364451897d016a00b4502808d01fe311c0f940ff979a26e2068c0d9114625f412d8879106202d43ee82c30ef216dc0e481e703c21d6c50282ef0196236461180e301a22a543de40d986e6234c06c825d09621ef206cc8ff117602d43ee88b301da11cc48086650cc61a943a1838104f609d4216825709ca130451e81f708860d14418807313f21d6c3fd832501fe1c6c06c438185860e043fd81d911891d0e45980b509b2132c3a1825b10ca308c3bc814710dd24061b984a9120613642658c1f0e8523fe1b9890f11a712a448148c5816a1f7407684b111b21ef44118830916b15c41c748b3839202d43ee80ed096223643de85ef106120ee199833906aa26e205ac155016a102420987450eb601e42f1883a915f013c49848a589c2228c44dc4a909b5224e00485188b6f096c2db488786a207dc55089128eb318d4134862e8e5f243c390c5190991107e20488928283247c16781410885102e2c0858b1176040428f84c90996102c3a1845309a90de61fc841f07ed0b362e388a1114614d441286a70cbe0de4166883d06ae221c35e42cd86760cf440587d1059a138c2688075106a09da226c541089a18da257c98d022e12ba306c57106650ece0ca8355071d0a2e26583b2850f0a2c143896d16710ece26c881c85eb027417a428396820aa40ea85850ba206bc31b863104620a0c2e68541088e111400f860d07661cbc3ac46ff855207542c285d1035e059431b823111be150422384450896007c32983b30dfe1c8244ac809035a00120d7c5850ba2075415482310a8218dc5d3801f07c6113205dc0bb035d224e20984e491230f542d9488f8c2a0f5451647ed893a2262263c2bb0c8d0cb60cd81ad0135050e2f581428317051461d8925111e209419687b1112205541a288530cca0bbc3a784e30efa002400c80791142267c49b818b098e1fbc0f389cd12b90cb60aa85e911221994177832d0e9e1df403c81590d461fb413b489198462242447c2e706ce308c1b9888e91231344271881c911f228c27184d10421222e2ed86a709ca199462184a6910f22742fd85768d430d1461d8a7506661a8440e40878b52021a441c69109f21afa43fc83d067a1422436c4cb09b2084242dc5911142216c41e800902e6274242dc2290cea09ba420c11d0a0920e608f8321035604f44f3806510121c92410c4c50a090c26233861507aa122c2ce830880a7183c0294807835a0b541c744038c46100a3fbc14b10ca02545f147eb815a090a123c61508ce091a373ca1d0d4d021604286e68f5b0214578477b810a234a17ac08505e90136042804c8e7b02145524187810a061a38ec0850e391c860428be08e03021456746e3810a1b8a37ec08516151be604288fe8dd302143904603810a1c022c1c0850df9135e04286f8898f021455d44c3810a1cf221cc0850dd110ce04289fa8847001c00881ee8803163c3f443ff901230d21fec095156d0c060048a3484232b1c00980150016084207ec14d01f9072e0e583008787130c33943bd898e19ca1b6c4b10f410c6634884f909150a7e301829f0c690c2622984f507aa1fdc1de83f084d716642938984848f0f542454085848e0212044c69109f22cba043c4530c95021604284d710d9021620083ff07fa022404380850b0620e41b6830908e612c424c87ad063218541ea8485085209ac3548003022214d433a86b1112217f4038426b8b060c2425887ad08020214044808707fa0ffc24c83190c2a0f54214889504d62c842cc83b70ef6108a135c58310720db43f5830909621eb420080850112021c1fe83ff09320c6444a861507aa10a421c84330676201c1e18b171122002413547cf899a141426447cd89f21aea2c1c3090b061ed625486d48b07160c448859d061212a426c845309961354211458386da1fac184840107fe0ff40448087010a10e421985910c6a0a6c1548807121e222c0ec84a90962136c3d68a8b035603b41c988d90642208217ac68b05e90d8e1b383628083) (q (ReplayFast.packedGroup 6 0xd4400041e188ce0782109c0ab0e3902fe40580bf0d32071e2db880c817f0b9c1998677099213742668abf0b8619cc233849d101900a633b86c909050006014800110222054359867500b3002435340298ffe235c014836d09c2202a014c7ff11ae000440884e305ce19d402c880b0222205c1b38a75112a2afc2948470800300043ff8029161a2e340fc80bf0f4214d446b84e11016000c40b8a93023e04ce24c880c80531ffc40a8133017e1ffc29a8473067a000c3e088170d262054430800917fe18440148a168267202c46b8677023700240b940bf8ffe12c4048405980b21ffa000c7ff00020db4048c80b00b30cf427087c0800300040998301102100063ef8073090204cc408821b07b604ac3ff88150122205c000880b0a860162048c7df0122084c03984810266204410d83db06460b9c3c9875d0e9a02fc02c40918fbe04cc40880730122169c2508804812304cc40887df064608fc333865f136a0924048811b022e026c3a681e3038d02464b28091062509263ef83230266204411f865f0cce26d41738533102e04ac01387ff00c61b644718955102a1d340008881101508fe191878d0bae018c5e5895503d61d3210dc3230bb2166c10d878d0bae22c45e541338a6a1f7c039848106460b9c3ff88d712de04cc349886106ce14cc44a825109e22902099c7ff11ae04ac0998816843f087c297859d0ab908f62d08214847312a42588499095a1e844068839100908de33a855e83c30f5434781bb11e507062be8492837705fc28241b98bbe27aa0b4c1e90fd63062058c52d0b89020631685970b3a0f5c2b6405980e6128402c407380e61a64191811f05b20d94604809b00c6259c01386d9027901ce002883f067602c41918005107e259c08d80810f361dbc173875d06ce2034531886300e6079c4db827b187610ac5bd408181620c8c04040bf976602fc5f740b1800a02c43e98169114e20fc19d880d121e066644984da82d302c43e988ad000a20fc09585350267138400140b1800a0cf441f409186ca026a02cc67f00b20c8c04880b10f2621f2058c2eb01ea045c48283230d52220436c814712ca026a048c005106e04ac438879b10fa000c088830110f5020617482130a65016602c8871012221f411b849910e50166048887d016204cc43d8005106e020402c40b180ba018c3a082e90eb902060e481c10e82078c0f08877180a201202cc09110fa001441b8133064602c4109874100b20b9c3ae405981f602041e2803700b201cc46b408187b22fd404040b1812221f419180b10e820ba429940b182660c8c12483d90486024443e869301f60f1401b80b10bad02460028837026621ec0b4867f06461aa4300811110e2024443981b90e82017407d813f0db206642eb86670472197c0dd423983d6079c43b8bfd100906ee121824905360f6431883c513ed06660fc8217092e06620dcc005106e21540404133800a20dc09581b90b4a06ec099874104720ba44cd82d30eb908e643e8003067a13843e54133800a20dc0998805058e0cf43e585ed188908de191811f12cd06ee002883703761d040e0c1e7010106ee002883703c202020dcc005106e0c8c0dc833b100a06ec3a0821303c209120ddc05d17e506e6163808082d315fc2bc887b0ae60c0443b4133800a0cec41b408186762012002c005010208f4191823702662452040c08109520c8c0dc81bb123e00140d5813f02d2045c0408473138228ba0dcc3510646001410b8a3704660e22040c3230102248c51b81c1037208e43be811706a20c4c0028233118908e60408923000a00c420e41b9924628dc0028323037200c4275811b123e0c4412541c1800a0c8c0db8961123e06ee1ad81c0837306e449280b50122248c51b83231776247c4b0874109421dba0dcc0b501220f6c4928923146e0c8c4cb8bbb1276247c4b04081816a0014191823f037618642d483db0842245c04083f3037208e41a881a7118906e605a861907b60fcc0d584551012145418d4169864605a2040c323177e001411f81bd14360fb41da81b903c202040d3880906650206191871101f202043768908922f06ec2d485a71142227400281c9016a264c2e887698bde202a210c3db006a00c4493870b07e608e6210845e8377001411c89170ed224ac0dd803109d6047c49741bb800a08e4191877d03762724497c4a1113124ae191811706a20c4a3b4c92b124a02d417f8b47122e0014250876f03c61da2495c0b5000a07ac3b44927835604fa48bc00510e22494493874103d6245a493c00503c6245a492c11701ea13aa48bc0b50ed321d41ec4169925e05a2275c323125e28dc09a4237800a0c8c11b806310120c4a185c30b0fb90e4607a80fb0edd08ee3008a691511001611d83910009125e27580448723125c3b4431b86460e445dd891e86230c441c4423b8636085c51b8323122e04f4031823b1211245e18d8217146e0c8c08d8311123e0e2220eca3706461c2c20e813886370c8c18d876904862456031890990120e22483c063178124064558901115923fe47f88ab12032f7c45348ff89d6011424c88a091a7230454c88ba918b0c8c1c44017802e228419e8a58835306a40ccc199013522ce23583a2802f22cc00b83730d52224c19e84db0fb522ce418801791820cf43ed833b102a005c41784d109c6) (ReplayFast.packedGroup 6 0xe3a00fc001052222743f7801f1146162415485d10506209431885fb1279007e44e80010f0a162415485d10dfe06bc1d78a03039e2e44318801f0c6d01b61488bfd1139011641e8045113a2ff436488a30daa16142e888710f0a01b43f782a903aa1bfc1d781cf0c6218dc1188541003f1814222801f041d01b62d086c911461b542c285d110a607740c4853d074e146c32c8521038e0bdc4128023093a098c44c88450aba26942fd81f90f6218bc3188a01015610ca022c83d0daa21c40e0804500da127444c8695046a0682036c5270b4e1b5424e8899108a1a540368297034207e41198825111a2bbc49b40458d92228c300857909c619d433e86d510e21e14429849d038e20940228209043201ec2aa83450a3629d407f877d05da1a8210cc60107a61cdc3958219130618c405584450c060d3c38042198b96174c5f88b71098501163008045126e155c2ad84e909da0d342918ac517e2174c31741c1907a1b543f785910382086413381f9040620940fb82e706a2244c39287ec8433164413381f90d2a1fb20e0c7ef0b221b2436a849d1132070441286b1042b080c13341c1864210da0ddc00109c220f40dd8219042a070414842158fde165444e82150da61b5456a88a0847f0aa448e42158fde227410a865f03aa165411f88a10492242c1ef8825053b25bc0fb83510dde2972124c7ef042a199412485c709c6136c268881d1886183c050888b111a098416a838f0c8e0d4419780b3065217a40ac42498fde085433281d50b2a1e144298a790312073c1d680f1025624645e1824906520a7436f82f9189503c63c28853029a1ec4078819f0396138c06284d1104a267c40e834518860e3c16a84a6847f07541ee862b055217445fe85b31406062411f878a8433138400081bb043220f2148c4e30366257210cc7ef03a60f742ca82150cc2197c33a889d043222842d982a90ba2238411581f90aca280c0c4823f8bf60f8c31942198da6068a10ac2150236228210ac2a90382165435384db0b8e28620ddc1bb1079071e18f823f06a20b9c35b41bb8376070625986d48377153419284b90f6106e610c8242831307742a04133889218da048c2ed117900060008805012212b440540918002134c40240018122202c00081328123071c000c00103821e82021c67108da11bc39a88648003085402180910ffe0eac0dd8189008600043fe87df052219d435381b91486223a148c7df0f82204440580ed05a508560dd87c10312202c02180910ffe00043fe8291146a08544084291852206ec3e081891016010c04887ff00021ff4189867501da23641d5892886270d1404887ff0d4e313c55f84e50b7a06ac1c6838f064a30e419b83fd0a890a461488815068a06ec0c48043012200043fe876d111e0c4c2bc86a70792171c40b834f069a180403082128627199451e4291808628d440881bb0f82062440580910ffe00043fe821581da21d41b641c1831212c440541bb8636136a0c4c4670cee0624337866b099222a4177874d16de12dc3d041898cee010c04887ff00021ff43538c4f099a1ab455f85b90b7630e40498a51068a08e440b404381221ffc02186c9102d010e04887ff00861b4c40a404380860702030c5910c020d6a021c5030d5214543158189042a11c4030874d008607ac0d0406187aa185423782910d1e06ec24540438a2a0c4c10a83d50c2a02443ff80010e9a1d4c25280610cda19c41fc83fb0aba211422f825100862f6a189c21507aa185404887ff134a121403483250e9a06f41bc83f91806117a0c4c0010ffa062411cc579047106262bc86010a2a08a4281848107ba02443ff80010ffa1a0c400876d068a0d3c1a6843110220c4c2aa83cf07a613c4398873709ce1bec30183430896062428643138af2180428d80910eda084c2e38985062513c6304848d06660cd447c81770b6213c2218c5790c0210c44f945038a2a12041ee809100021ff4400876d0ade070411485a70b422044300851d119a08e44f9834f08630f4c109872b0b92173c3d68bf10d3a2bb211cc6010d062a2432a807b06061f2432641c18c5600043fe87df0382290c35480010ffa0f5430a851501221ffc2188355133e041411c894883831f7c35485150c5600043fe83450862140c19a83110a6612341e781c08a6700043fe81051861140e00087fd0cd619c46188b9d038110c628a80010ffa18541ea84310cde19c417686090d1e0c440828a01066e07e42a9443186660cd418885030b8210c228ac0910daa1ffa281c61509161824336856d03f60cca1adc20306b513c648f85dc83831a0c0e04185843217720b6c185069e05b2238c4cd08e113ae262817b0a05124e1dd859912a111c630a81e081131b2c0444455833a1eba048c091067a136c3e0442b8bf62ca2048c4a9012106d616e8a01126e059c26b84390e2e1b7c38681b488431bdc387416d8212058c276816c883b12c400143878e3604d21b6c9f90fbd0d96121806380c615c21adc0450647139c39f431b89c20c4e254880a862305ec41040218d221f3200dc01b004208b2172c2e513fd084e31882130c5d0ba6341858111e90b661728a8c85a700044fc87fc851f1bbc1c742498b2a2c2211cc49108da141205fc6d7071a0e2c0cd86ee8003000411c80be847f21e41738387111a0a3c44340bf817e))) (q (q (ReplayFast.packedGroup 6 0x21ca020c5810452008c14d82810562180c39b83d307ba111c072862f0b8e09ec2a48b650a95008e2c9863507a6112c39b86f5084100760a08af7071d0066011801d096e006200ec2030b02042c476401983ae16040118203115e18ac05d82290d0619d4264801d12d60ba41ee87470082146c07282a103922ae400c8170803b160410188af0d06253c4b582e90ab623b4292803f003a0f4c08482a101fd075e2c082030046075c05d42b58cea1b442f285a308a6190c26c84cb0c9618ec333873283af132425888a1164e1b442f285a308a619d43258643051616fc31d40bb8046080c2c0868305f2233c47685770ab6041408583cf114e02ec25881d712a6227205dc023096e0ad4101858111da233c17d822905f20ca405d42b58aee0ba410185810d06156c29286590f22217c10185810d06253c182810b003a1a0c1018659060a0424085879105420ac421c872b09720f4a00ec747003a2d6205dc8e50aee0d1442180bf1171008e2bb87b700460cec00086070639008e2bb87b705d2194c16e88e50d060d140af82f904520ca43d280bb0f7a008c19186aa8177057c36481b3071a0e2c33487630175086628e86010d1227cc466807b07a6086439b872b0e3e1eb4317863108960ad214ecc1f080909fe47787a480ab1bc402a84d704fe280a14bc297086e057a14bc473052e0a7400f82d30f390bae45982eb0ce50a7614b87a506a2298c20241bb8ba606ea14bc15f067a1e74270843682bf0a5c36386d50f7a057c3d24297860219dc33a829d0f460c1c3d282dd09b60a5c3ce8abd06820bdc00081c914be0b0c3bc4307867a0c1a14ec3010cee1ec418487a511de1ef414e88ef06ce1ef214ec88305390c2626d879d068200041a88a63052d0c1e26d879c8603136c14b879d183e0b4e1a08000859713243d8829701120a7624c87b2852f132c26c88ea85271b2c27c840285071674422426184c221920afc4c902bd09e633b898106ae1b243b989d714ae19ac42e84cd076109c6132847306e6007c1a083ea83d3169c0f4824c81ab14b430a85db0b7215b4448856480db16e42e08a810d4d017e101856f0b16017c06a8a8314521274229806d10861b5c26c84d504df132c628406d80be162c06a806d117608a42db841d04dd01b606a8a830b22162c2b782030d8a01b420184bd0bf90356101805f090215bc0fc80d5148a0f5c2b3860f0441035602f859101aa127400b884703de085e63785df06d107be24e86d481ab080c29381f90ade18b402f822900121e541dd80d5114612a420540d58f2a0efc1dd83b70bca19d423b849d08a60354265864b10da005416581ee80bf16442ca820303f2085c02f83011661092630a86950fb208863ca867504f1017e2c5856f150628a43db88a704d218542ae856712fe1a5c29786170ebe047402f82210135085e0fc82030492162c2c88217045209c45418a29114e12c41378471061109c62ca85910ade2cc413886150d2a1f6441b86750d9e0cf404b427190e612c44e9885a849307e4101858b0b221654124861504e2229a124c1f90406092213cc58d0d9d09262ca858b0b2215bc1388a29114e09a42ae866f049109c646a8b3084d3162c51483d5114d09262b782290ace15a4330852715061b4c23a84cd096209ba11ac6a70cbe1f6206ac5270812014c3ec84530cbe0352119c1e5000108c600a800b00260e82113c4b10f6d085e2ca856f042e21dc4538a8307aa165c2b342178b0e2cc2107c52f074908360f48000838f258411341c189b2136c34341bb958a18ba0d7c8bf0001068e444800083431a241a786fd0dc62e6a0b8c2030d1623d44768525086505be16580008237115435f40ff8e5610e2078c8e10001037619280dd146e0d7c15e838a81bb0e341c98361123d02be33b8c1f012d02a6068831f0d720014173827906a202d4369887903ee071c48980a901ba00045aa84090826177c29484e5015e24841a0830a8153001418f835105ce07dc48981f904f2071c43c86b9016a1b4c06880a90b5602bc48080f10002234c24b8a1281e309e43698005063e0d4417381f7122607e435c80b50b56034443c80a9015e2404531802b11fe125c4d040af800a0c7c1a882e703ee244c10b8279038e18a4468869914e20b3c39d838902961c0c057884b077a079c34f827a81bb0b0c0f48c19085a243c18f82e706a207dc0e38779147a0e240b78013029503065d1889c80f713a45b8406d8c4605c2022cbf708b500be09c8c250275007e270801e804712743d9401f907a06ec000801f1142008c26d88a110e21b4c51a889d12e2171c01784e30fde1344168864f11162072017c8a10da628d444e81dd04d200bc183402390e21b4c51a889d000207742ce80230b8e138c268881d04e20a4c35387ef04de0a6c32f89e50fb1008e0118825005f1b4c14e402390e21b4c51a8001004609bc16884db093a22641ea811b07661dac04d888d08ae0304017853a80470be43698a35113a07743c288d90a8214f401185210346046c33280f102560374194872904e2105c4ae401f907a06ec3c2885300020114148889d03ba1744036801f0452225c412858500f6236413185410a7a008c290854d064a1ec406e86df0e521c4c20c820d0c6e24dc15586fc80f70a4444e8585000217444518623113e22341ab86bd0856) (ReplayFast.packedGroup 6 0x7d615c800083df096c00041ed8bc600020f3c5e10001079613285f880f301e400041d784ae00020e6c2c30001065e13b800080ef01dc00041918bee00020c3c2750001060e13d800082f717b400041718be600020b5c1e70001059e0f6800082a70b1c000414385920002031c0630f76005c0a981431141054e42383ab03de22ac06e800e8287005c03187bb086a211a0a0c4a9114104761a282f50ae1018e00b80630fb6211c054882f05ba038c25888a10682000448882f70566268207bc2990b59018e03187bb09c212c4450406380c60c9403fc017108d018e0318017108e001441782dd01b60bdc0e4807f068a24dc0fc8365002e211c1aa891e80ff018c00b8847033e03da031c4db002e211c0cf849d1156050413280630712247c16782bd023a1c1403f4063800a018c4174141802e211c002882f033e00041878063868a018c1c3412f921e0002007c4e1099a13742648677075621d4351800f00220bb41308014801f0c94233800f0e1611fc09e8571025e01a45b7813b02320e7a007c48100e6036c07d80f508fa1e0c00783a1074a0504479884111f50506192848100e619ac30a88650b6223641a081c90002153c16180f8827b0c9404a8197145504be282809b012a119c47481191372217419b88f304be002c1d0410b84aa000206ec6c901b903e6121824500d20f6206cc16b0f11010616e8027138a080c02089f88177127425b84b309521e8c4138825103e119c06c80ba8193169c0fa40bb81761f8406484a9104a127441384670966207c25b87a30cee13843e18c4d04fa20ac07c890b074e0d0423f800101ea0b8c16b40f98fc207240ee80f187a2000205dc4b70f46127441384a9104a12cc40f80bb01e220ac0ec84e10cee032423387c301f211fc06d80f505ee0d043c1833d05b6000440c8257107503c60848727189902ee11480c90952209424e882708ce12cc40f84b70f4603c405d8783023203d409b890d15860c9c1c2843b0cee13340c886a681770324259881f0952209405d80f905e20cf41a088190002042c0ab882a817712a424e8827025e02ec412412f895220942988c4c81f30e9c1dd87e7105503c606484b3103e12a4412849d104e12dc3d1822507de03e4078878281f303d4162897e81e312cc40f83ef019208942548825093a209c25b87a301e2197c16280f9025e1f0c24684bd067a0d0440c8001021620ac0f2865a821708a429a8627087503c6259881f07de032411284a9104a12744138467096e1e8c47d812f0cee11fa064c4a9104a127441384670966207c25b87a30192036633b8b6e819312dc3d1849d104e12a441284b3103e18542428783041e02ee23388a8816709cc00040a78c2a12141ea80690b4208f44cb893a814b206403987e280c3112c31a80a70a19008e3008018803b1a6c5924019807e0064011801d0d0603641a282e90e7e194c27384f909f61aac4608969109206ac36b828e807f006409582030b021a0c01f80d9069202942ad403f8032008c00e82030b02099c000857700c21cfc27c88490daa06ac315890f1176220c348803f09f21dfc1af83770d7600940598415142209da04cc13d019204fa01fc393071a0b243bf401d804615dc00e85810406026411782a9055e02ec15082b1045a0364341896b0ab623b401f81670399026600e8023003204ac10185810d0603c42ad80990c6a0f84210874909e503c62bb801d00460abc15480bb01e2132424c883c81e3006401181ab053603641a286d5071d02ee453883f02a619d436a86a681330ac404c40a5807e0d1c1578635045e02941f080bb0841031606280f0821319e43368b6f0fa903c633c885918d607944598182818b17842fa8b14803b00740118229002e211c36a8a4b1142251c10b88b8803b008c00c820304521a0c36880f1173204245218345003a031441f88730d4e050433a8677114e15d444c401d8da216041148b79106e06ac00e41098046114c00c86a90da20424062883f035600942658507030205ec07f4109804616040848203056a15dc42141098046114c00c86a90da206ac01284c90996141c0c0817b0932050c07fc95b066903c607888ad0046080c2c0868316f221f42bb82b5117503c607880230406160434184c90aee03fc24c828b16f221c4229857a81ff008c2648499113903c601186d1018a1a9c33a8577114d03162e385e50bda03c445340858a6a20dc423897913dd01060ec801b0109008e25482030b021a0c17485770ab623b432983cf020a010439f84e70d56008c44e89531175008e25480230d061604101855b079e23b4082804105d2194c39f84e70d56031441e89531091031617486530d06010439f84e70d56080c2c088ed093a196400c812b0966156c1e987370e12256406280c3020a0f3c25480ff114623640e98aa7000103fe33c846711f621a4348887d0eb623641dd81c903a6133432d80008083080c2c088ed093a0ba432c8683003204ac259855b07a61cdc3848959018a03640b3803f0a3615dc25488a7113221cc46c81c903a61cb40008041115503662c088ce8047160446782030b021a0c011855a81771bcc21c4023896612741e98737069200fc1a386030b02036405282ad030e12cc24e82030b0208ac0e484a9003204ac17485770a36008c28684e70e7e229c45588990e5a)) (q (ReplayFast.packedGroup 6 0xdf414082610ecd035e06b87bf02e2010c3e8803f012e14a418484dd099a19e412c876711660bbc130867306d2046a05fc6d7035a02fa073c1d705da18340a18186816b07e4101811b0a4e16642b240a3916611fa01fc0a3007e01460218508807f039c3e180430fa219dc01f80b508d2034c028889281cf010c28480e701e312dc3ce40e781ce010c3e88677016a00fc3eb857308d2142452783dd025611fc5b78041074e0ed426687bf12161a1c0e480f081cf00fc05a80430fa2036c33b80eb08d2034c07380510f8623640e4884f0572025a073c0430e421f4201fc0e70f7e028c02187d10cf202d40758171060e10f404b87db10c214a43e185c50bf600fa073c0a301ad01de1778333066a042c0a481470136098415b80770305035e10680430fa205c447880f1012d02d63e2833b00861f4433b8043016a034c06ac8930a11034e021829d0d4d02d602187d10602025a051c33b0f89027e233868e812b07340f4408f8b4201a411e8485127501360d582548087010c3e1804d0f8a023c3ed86d303960d6a047c0430f86023c02687c5016a1efc2ec859106b6016e17483210dba099a026c0430f860b9c04784b10f3a01343ee83670f321f6c02d843f0fae1efc1578b8d03f22a4c08f835880b7023c258879d00861f0c10d87bf009a1f741b387990fb60abc2ec82e7046e19d423984830d8e0cd404580d706c6016c2fd85930f950136088883100121f6a021c08f023603543ed847301a614d409d87dd083a1f1436984990fa6010c04a858b0d061f1c3b282dd13f20fa40ec80e701c21e740a98345069a0d3c0518a01034207f437087190e460d0c2e682a704a62da4026809f0f9609b41ea84850b8e122c1b880fe8147076417e8113185a08ac38380a30b05054e49b899f03fa07fc37086e50e461d5438383430226173406c860b0d6a194c34e88df0baa1dea09dc4990fa6023c08d80d50fb612a4149411b8c2a1a943e940d586b20354254811a81ab025406989f901ce1e7429a8229011e12a409d804305ba1a0c1ea84850d1e122c08284f506e2280418181f9068a0d2435380d50381046e36a86c70f8a04443ee40d38fae034c04a822905f2023c35287d30d6204ea069c7d701a6046c09740d3811e188c19d87c50d920d5c1694095811e1efc04a80d30fae0cec0b040d3812a12c43df879d06e6023c2398535067610743ee86230602126425687d30f96168403483d508520de434340958f7e1f1421a835a812711bc11b408f81261f1419d80d301d61f6c08887dd012a023c0a98a11093212a43e986c70041054e08d86a6812b02540a980930f8a0cec06980eb0fb604443ee87af08e605dc348835882ef1b0c35f85ad083e1b1a04ac0930f8a0cec06980eb0fb604443ee87af012a042c428415381261f1419d80d301d61f6c08887dd0f5e054c04d810b13c1054e04987c50676034c07587db02221f74280835881a7024c3e284b10f721f7432f879d0952126425686c70fa6034c3e5413b895a1f2a08dc4a90d8d021e0a9808681a713e408d409381261efc2c081770cea14d41b487b5025e1a9c0d98c4f16221a1c1338a3d04060b9c3e1409382ee19fc3e3876501521f0c46a87db0af2024c06986c90daa0d141be837b0ae21f7411d801d08a2027430081f9041219340b4870109da06ea069c17701521f0c23980930daa12b435287cb0fa604ec35180d282770b740e481e303d6277446c87670f3a036c08c832500d204ea069c5a70be20f34272886b1479024e05487c305ba05dc46a87db0af204bc1d5879d0126034c4ee417783ea1f6c369836503ea1f6c3eb84730f7e213c2ba87cb06d205dc0f8c4a909b105de36989930b8e1a9c3328a3d01fe197c3df84e50d0e114c403806d1886191c04d829b02ee270c0f887c286d30d141a88a430f8507d63da81f50f7e0d961d5835b89621e72049c5fb0c021f74049835989321f4a0fac7d703ea1f0c0ec80cd803203344c941f58fae12c43ce893503470c840d18a3706b207d41c5435389221234338846d06220cd41aa85048693199419a434784aa0b9c30943058cee0c12160c079032d06b62b881ad0581092e1668ae2838f071c125432f80c61fe2019c47d00662e02191c4cb158d0c7661f8824844f089c44e431b83da015a189c63f0c72061a14ec1ed12ad0a3e1478548818b236c4264001818a000213cc29d00010996132827883d307a4000416982d2000200fc265003d0c3e60c8000815f02bc000430b898e0002079c0f3000100ae0158000861331ac00043078e5e0002075c0eb00010c1648d80008603203c000425d84ba000217dca5500010ade15b800085eb099421142f3925a0002178cc1f00010ba62f7800085c70bcc00042d78c4e0002023c04700010b4e13289d685930d4c00040cb819600020d8c1b100010b1e31e8000858b1d3c00042c39846000215dcc4500010946132825085730b5c000416182c2000215ac2e300010ace3bc8000855b110400042a18e8a00020abc15700010a564a6800082ab0554000428f852a000212cc25900010a06539800084f7281c0004277942a000213ac265161909ce41a800084c32214000425f9546000212dc86f0001095e4c8800084ab208c000424584ca285a121c2bb000108be5318000845b2734000422592f6000203ac0750001) (ReplayFast.packedGroup 6 0x164401a8123108e01c4098c021108d048e2c8805f024604c436a821682630084091c05f0b2212a446a88a080bf16442c588b90042162c01a88430b02048c415805f093a229c1348615140204141a941238b0217642c8858b117200d442186d30b2a21dc2b7849d114e09a41738351070207dc33086630622157424a830d05110486268800c806b00ac1b9858b0b2200d409088b908e6008433b8893067a05cc00640358b220dcc03f8035024604c42c085d9090215bc0a383d7134e08820a3c6790bca124a098c373028d048e01a8131024616444178595103e16041b987950776051e24c885a8247048c015413b80422912098c0350b22162c45c849d004100d601580350262048e02f8b968127133c00640358b1600d4453859111560dcc0108071912628d201ac5810bb2162c2ca83730ade048c33a8071148a09243ca8477036e00d40de8a1b012501c62c0859106e6274c42d84b1052e01c400b41238056048443b84670d1e091c09187ce80e317641ea821f090a230c1d1866308da179c03841318b1616042ca8229103e209c358882a81bb042c1968046810f0efc0d740818bb204c418b402189961b4451a80810992037401085db0da204ec353866509b6021c0f782c310ca051c5e68243030d0086010802b010221b206ec0dd067620f209dc081004200ac264887f083a04de25688368243210c20e889c817f15cc2c087f48103020426d86d10bb606cc35386650242052405f838f072604ec09b815e82db1264413414989b6052400641538cc6197c27d89ac82930d040b741438962057a09bc0bf071e15c41aa84590c8e192c30785c1179216bc19c8065137604da09dc12b0aa1048616886d10bb602fc1c9838f09b600343bb86470c9617041208341062502fe19685170509020605f81210da2020409784d9038204a462880ed0962057c19089f915bd04a6264828a824313643ab86d105a2004c0058015127e046e0d58a32813317ac005801500260e841d2862b159205ec2e389d50eae075404c40b783ba026653e89dd003d02061a081c08043132401084cb09b20a2c00a800b00260e8c1d083190101022614580818932046a019c4d90645008636880210c2204a2010c5db0c221b4401085c50cc21a9a010c6d10c22176c287864709fa0a1c04d80b713660afc377808901021a4c19380990066184426480890596008444c84a310e100ce040869309fa1b4430885db0a1e191c37782bf050e13244d5809b016e188c04483db064e26cc354862b0b460fcc019813a8103170c27e86d10c22176c2878647057e022404081430d4d0206040812103f5050e33a86d10c22176c287864709fa0a1c04d80b713660afc37789ab09920224354862b07b616bc1f9803302420c9c09dc13f044e008412587ee8043126401041298bb61b9a010c6d1004204a4360811d107e1dfc22c82d50c8e176c08d41298da2008408d85db0da2008427e850f09b6191c185800d0dde0cfc41f411d89b6015208dc4cb09b22dea08bc2a504ea211a059c2b702d602ca089c16b0361041e40c8825022220ba07fc117005d03c62338ac281bb0d0444d800c8133026409440d789961c5435340d395620ce419b817d169102d60e68392803f0cec00f40a982aa0032047c615011d02761a0800c803f0d0400f800c80ab0cf4006403f867a003419d803e80a31384006403f833204ba015c02b007d010e36f8054807f2294006402b867a0d0401588488053136c006400f834a003605a87d701ae1f6c2c280430fa200343df800f055217445b48189099208fc5d3844507c9003e02880f1007e003c17487c2801f035c3ed800d0f7e02d43eb884f019a046c4fc80db00861f4401486a50fa6119c33b8509099a07840e1800e812f0e0c1594029807e010c3e886770d92034a007c00d0f7e02d43eb89f901b600fc02187d10cee11a404b82b3045a050c401847e801b00fc006879d00861f4406e86a5001e1f4a006c03f016a1f5c014800d05ba02a43e1402980861f44014809d099100a609d80290225027606b87db027600fc05a8229004e1f5c2c2837300861f443e38765068a0d5c1a885710fba1f0c04e86a502da007422882dd023a24dc4cf87d3020a041c233868f0f96111c07f85cf0df208143bd413b81ae1f6c01f80b50fae010c3e88bfd04ca132409d827082270cdc0f7804312ad00a601f80a900861f4401484c901ae1f6c01f80b50fae010c3e8811317fa09c4132813b88e2293a089c03f05da0bbc3b38331039a05ac0c380b3085e130415986868053035c3ed80b50fae010c3e8802902362ff421e83328053010c284803f00861f4408980290fb9044e09588f900861f4435486a506221f4c233848e81ff098c38e863681af00fc36980430fa219dc35385db012d02d602187d1012e035c02187d10cf200fc3e387650b6a177c26480ff0b82044c3ed813b0f960eec13e849303261efc33f857903920aa41158201016a1f0c34682f50fba180431a807b06d20b9c562815b128504ee02184d30fa1044e2ef80430fa219e44c5803e81ff010c3e8803f0bbe14a406b86790b8a17ec08987cb01fe262c3ed41138a52177c2e285fb00861f4433c803f04fa124c3df801910f21f0a07fc0430fa213242c784470eb1035e01f80430fa204bc0b88097099a1374294830901ae)))) (q (q (ReplayFast.packedGroup 6 0x604060c4b310ed02fe02f86d50952030202fc0bf00be12dc3db405f8756017a05fc09d02a607b40c8826e80bf078400f84b103c20d04513801f0fea02fc0a985c710be1e443db819f13e220ac014805f01c203bc0f181210bf9078e15486da83c3054c0f6819103c6314205fca83017e02620a9c8b7044e0eac0f080290682089c35381e1113a12644538153005219940f4825b02f22f3415941bf837e290a0f4c1e9113a078c26e8c5083d3078c0f88c5083c7132c26681e1895222720eec18f0666068420a81348293063c0cc812d09d505160a4864908b205120e5c2cf014106fe1a28198805b065c0c3802d00f9006e2c0820305ca006c0df83d30ab219642928b5c837f1cc439b8b3f0e1225620d2c47b078a286c46e41958a5208cc18482eb04ed051609a80a1028906160c68750828b05240a281988307061451b417d8cee05f20c0c46716de070412380b10c2a21ac10783c282fb137435384cd03da08420bac123025a06920b7c11903b9049609a8198822700643ab40a1830605f404d40998da6001c0a48135011f058c0cc405f944e2362003c1e3000e1674369808f00be1a9c26086650885023e0f4800680d712a43f6400783c616743698099011e001c05081130026113c2f58a2500be078430b842507ea01ac0e582230d4e198432f85688227176c60989a6814307d40f1859d0da602842b08a250462176c02f81128143026404781e30b3a1b4c0928175002502660f186d30b3a05bc0508125013102862ce81bf0ac20284512801482df14bc0f1859d0da605bc2b38563037e197c0508c4f002905be0f1859d0da6183c04cc015089e05ba047c1f503c61b4c2ce808f01320494005817583c6113c2ce86d302df17ac325816f068206da092c5db04690266369809908ae113c089800a8133167436984d5001617ac1dc86430ac20fc2047c1f503c61b4c51a859d0746104410783a1073e101c3af81eb0c2a0a0c2ae86170132088c29d82d1011e026c0928495030205d41c740998c2e167401086d30396275447587570b16026402f880900d6026c0a683f5032a19041c741eb83d600820fac1e300421b4c33b84cd09ba1a9c2ed81c103d712745bd41c1813e070412341e38da6078c18281e3020311cc00f4045804208842f281010a3e183c02241e982f60d0409041e7864a067c1c941e38042078c254887083c712cc01041e18b3e276a0bcc1ef08260b0c1998179029507760a3819880cf0fdc1f8806708bd00ae0a3802a835f0f2c116417f813e091c0bf84cd035d075e18d86a683ab12440e0c17f035d05660db8158811719cc045833481ef069407b81a082b30484563414d829a139203ec14d00f9052e0a6814a801b05640064195832a003203ac075001901e603c800c833f067c00641bb89be00320dbc4e3001906c63548518835f1aa428241ad8d521892015c6c30055069635d802a83431afc01541998d7a00aa0c7c6c10055063627e802a8317186c01541898c3e00aa0c1c361005505f61af802a82ef0dbc015417389fe00aa0b4c6210055058e1ab802a82ab0d7401541498b2e00aa0a3c36700550516366802a82771b2401541358c4600aa096c69100550466349802a8227222c0104055800e0152081c67704f103fe0e6816881cf08cc07340f384660a3a06ac063128d033e1a7816281670bb417d40538a52014a058c615090902862ed80a0815b07ac1e6408980c6142a001c41d000501ce001883c80df132435381ed011101760398a0909020f5a02ac0f501fd013e27b802a80970cf400684e1002e136a01ec6c7005500ee07480df0ef500de01d803d14021dc200bc4a90007000c02a801f02aa0ab426884e305421df2001c33b113a0dcc00b8037009601fc19e800d0fde0abc3d88003005603cc0aa877d09a201e42718273103a2184180822d031e2092025c055002e1ec4001802b00960b8c079815513d21df2025c0370fde227400b87b10c56000c0158ae301e60554362877d059a27a41b3822e806f227400b87b10096013c28e8573067a00340aa877d0bd201740b5807900de00dc5c381188097005c3d8804f002e1ec4025833d05e600343be85e900f201740b5806f006e046421383c6809f000c015833d0159012e001802b067a003417985e901e61df403c816b022601bc0678a3f016605640a28272802f12dc08e400380aa136c354837300aa224c19d82c50cca01541b986a911260a44001833b09c605540c680170fde062c025837505360a84108841102d60aca025c05503160cec1a2833309c609ca01fc1ef016100d620c841b0a81005e01f80030256227411483730656076419e800d01aa199432f80170676055401a829b055e01fc0bd84d109c60a8413982c10ef900d635480350456040c0fc8134802f1aa401a8bc303b21e140108017055e2b345018b8d0096013c0fc844d0b9e04d41ba812d05ee196416f87290a7d04d61a2834b062a209206ac6a9067a00341b9833b01aa0b1201fc6a906e600fa091c4f90055046615b82ba813b136c04e4045808a190a056c0f300190216369816f02f603ac02f86650592026c3d488b480e302b409a405f88ae31b2029c1e7061100d601a856f0b2a16042c8805f00e202144e98a4502761b4c3ca85e504420f04307804500a500be08c802e810b149c042407180be) (q (ReplayFast.packedGroup 6 0x162c0058049000606ac02380ed03b227e424c84ad05ee09543b8816d05b60b7c170881b103e1bac0108737105e132c26c83d315be27cc0588178803b000c016801d0ae60264044401d808e000c026803905ba03b40d5800b0cfa00b446c81c903be00dc06080630fca008436a84cb065e01b426c820b0d4e1d5c00e8665018605e2031c325039a097c1a28571120e24da01cc1ab0fc20c940314011839a0042001c0b5001613240018775106601cc33e802d00721f8c07681310b0a020416e88d916ae1264105883f0182007423280ab08f2023c29c80cf015d0306005867d005a1a7423185370cb902ae2328479095a0e9c4d28836803b00b40e8800b0e1a1b7c3bd87ad0bfe0074574862f01561bf2047c2dd005a161400584c900061dd441980730cfa14743008bdf119a023c23282d9018e1a6c08682fd021e1ba43a5864c811f00b428e81d1008e002c386877b0e321eb434d824f081d020600584c9000602040394039816a002c26480030eea20cc039802d008e162c07681d9095a04c441b88d91032089417b865905be0b840ed853d0a7e1bac2e383a70e6e126441f83d3023e27cc347894907aa023c28984fb007102de005802d0ef61b7c00e8ae905621bf205ac00b099201cc258827e815f011c005802d0a3a1804466821280870ac402186fd01b21aba050c2b10265018e36a80b4800f0cbc0058047095201cc3f7817b05ae1b4c00388750f62018c17f808f0136127c44c409b945a0212047c6630d4d02160ea848a80c701cc02385a9010901860db80e0809f16842ae856b0a5a0a640d640478682013c0144041895201ca00ac6e90df9003e0ec858b001d002e005806080231684126400f8fe60102005c0c1008e04ec33b82f1015e1374266800b00260054459839f001e03f423f400f8cee0304023813b05e2133426e8013002a002c1ca86a70d5a05ec2e380af001e00b40d1809b189a018c04481d911b2264c0b180e901be04d40084061801e10dc047802d0142162c02380c10276068c00781d90952214c41280b7026a026445088d902c603a406f8011802228dc03040b7801e00b40ec84a9104a011c09d8019018a035a050c0470182026c33d800e81370c9409d80b504f6069c050408f801e10dc023813b011e02dc0778121036e026c40e4061833206841c785fb09ce0a6c12d8061171a056c371408f808e04ec06081a301ba003c04780ba81df058c023408f801e011c00c85fb02c6023c0a4885c81bb003c06e843681c3048440e40dd808e003c05f867a81af17ec0df40d58386057409e813f123e06e451b40cd8b421c4451b82bd030503164c9865f11ed0306027800e817f067c192813b071a072c0f34047808e040405b8072808f012c00784b7001e12743d28047045202dc039883f014a02fc0168047016e01cc2338677018203ec0b58b6f08fe06bc02b40c189ba0b74233812d0452047406080bd01660a040938173068a0312060c4670cee11fc2668057074e02cc48587810392045415b82b2817f01bc02b40b78952003a040c499014901be0f6806e808f011c070406d8322042a031c4dd0d4e13340854047808e12dc007405f896201ca023c04b008e0d043d2802d001e12a403980631032017c02b4063895201cc03185c703b201b457a8057019a01be0c5803e80c707642548073132604d4259883700c62b72036c67703ad018e33b846716de07644c988c901621e02027c4a9003d011e00784a9004f0144039401182d20492007c00f004e0204583838d01de14440c7400f804e013c008800f008d013e0138011008e0c940af802d06ee008403185d1017e02da023c02700222c1c192831f02c6011c06b4011802200a41a0802702aa01bc112832c80230ca40408027035601bc583802d009e00440d0404f804204d40278bfd105d013e26480c08023009c0408b070332013c0c68027010200840d5806f160e00a403680d50cca0d24199814b0022091206ac6a7189e0792037c027160e0e3c12d818d0342197c096806e818300840608bfd114103060108bfd01a9022601685850111003e1a0800e817f161405f400f801e247c0c680c0801f2c1c00740bf817e018a06bc1cd001d011e58380dd008e0ccc0cd866b028a035a077c38d0716066c14640c1960e03040d0866b03b9035e58380dd06660cdc177814a817f15bc2b980be801f003c1c7409b826a062c0cc408182c6009e025809d099200f40108073004e020406b831d0cbe198c24c883f024606844ca848e804f00f40778027005a00840318585093220fc096812302ea06842fd82990066062c28e84ad106e067404d8185079e15520a2c04f0341020608c816f044a017c0a382e70b5a02040d0833502462f6208ec6810d060292077c0ef023a1f8a085c1ed0ead03be08e802d01de057c25884c900e503be01e81d9099200cc0398499107e04b40918175034217ec0c58189003215d40d48819106e00940bb836a81c3012c3f140c1801e058c3a140bf960e051202fc147045d00b6016804b108500b605f834100be1b5425b805f02761b543db80e10fea0014415849d114e02fc36988b90f2212a444e84dd005a029c060402d839a0dcc2bc860104720d141a7834d04be084c0d38a370b8e042c01640e180be1b4c45c813b0daa0ba4415849d0046229c254889d0cee) (ReplayFast.packedGroup 6 0x25c05a839f0162012c5548072809f004c03180398072004c027829680bb023c00785d900060264173814701160ccc42282510111013e001805e807300e40098003164e0a5a01cc01300720d0404f808f001e17640018099018a015c04b8087009e286c05640398052000c21b402780ba01a405340218072034401340138026008404e802d807a02e2010c013013a0084007800301320314014805700e6041c07688d90392024c016886d038a08b202bc6d50171013e25f814c8083000c0204043836202a40ac40098012010a01fc121007d004e2548013003e0312009c0030fda003c06180490c2a026404783d50912024a001c1010026000c02580568007031405580130bb2038c0038099009e132426684dd000600b406e8b7b0936278a009c0c50156004c03784dd0992133425989e28027132400980c501560114038c1b10171011600480448027137426680c5099202e407380990182038c06c88b3010a004c24e876e802703d408a82610026096c2b8837b06fe07bc0cb80d300e1021604c861505460212071c0e901c5015e2ec800708e6007c06284cd00ae000c06e806c81d30a5c08084c90132031405585d9018a001c26684dd000612d401680dd13c5030e00f80c281cf04ec05c40e38992231c49c84670f3e0352070ca45065e29142004003834a000a022c0450005037e295800281bb0654001405380a6000a043c0870005017602e800281b3039c00140d791aa000a06ac0f1000503460b38002819f083400140cd84fa000a04ac095000503260848002818f09dc00140c582e2000a061c1610005030618480028003000400140b9825e000a05bc0f3000502d61198002816703fc00140af861e000a056c237000502ae1358002815306cc00140a7895e000a050c0c90005027e1db80028133149c00140979026000a049c78f0005023e2cc800281131a540014081975e000a03cc0ad000501d6163800280db064c001405582ae000a026c2950005011e4788002808728d4001403f9626000a01dc5a3000500e61df8002806b151c001402d8a9e000a013c54b00050076294800280231794001400f8cea000a006c3bb0005002e2d38002800f19e4001c04b000e20cc1ce83970732002c016801d0f4e00343f2800313e621d4433400d8b162d3a001c04b000e00743d38833006a214c001849d10ae19dc03a4007806a011c021802700e6001c3b48824800f00d4013878500e6010c0958003001619f4016800d008e12740088573001e001c3f78bdf0c56180410c81cd064a07e4103807b171203e42e485cf039200ec46c4011806a009c0058003093a22643c280730cfa00b4006804701322284044801103b205944fc8aeb01d2037c0a8804d10e20f5401c850d088a112c0da81fd0dc602dc1a784508073000c00584e709d213b424680390ff5004601380350006127444c80430fde012401a8073008e01a400883d50b420fea013c03f004e010c02382e8809f001419089fd023e015422e84aa804f009c01fc6770006011c036800a804f000c05d8027000600b40ec80470452010c095849d001e236406d804d0cee133426e80b3009e232c5bd81ed05e200fc0f7861d01a628dc3fb813903e6025a027c4cd0cee011c233804f08fe070c0d789e2809f000c005809f0382091c0278105098a267c1a28348804f010c005802d008e19dc01387e1039a0c9443a832f00f22f7c0fc80f903920ad448580f508d623f203cc003008e020440f849b00f2209a040c3250022033407a82b480f30c9433b84670c2a029c06a8c4d01f610344f640278cee000c005802d008e127403c8573006e03ac013832e80f3000c24e80430cee01e43f8804f153d01e60218677000601d4192849d008e0bcc1c880cd119501d619280030016011c2338615009e035407d80f505e60e8404d404f800606040054043800610dc027804280db03ac0d8817c809f000c25b82968087000c0058047005a00743d187610206127400487b30f76022425987ab02fe003c10c402789660862006c035004e00d4006805110a50036006801d896e000a006c00d006a007402187b0803b0034023801c801b00d400680510f610036006802d0ae6000c005804706e600d40cf80510f0a209424e800f0fde001c5ef832510ea097c10c81f907ba15c41ec807501721bb2006c00d009e018c021c04706a208bc0214063808e0d1a027c00d008e00d41a387b0801b014404c80030016011c01a87b1104a067c24e8899001a1fbc12f8345126e07e40278871009b12cc001400d805a00d44128003093a22643d889f901b60034024c4b310e1003630a819f008e00d4001800b07aa02c4054877d00c2026c03c81ed03de19c4331800d0d4e095c19940438376024c475403983fa000c01686e30dc21eb441640358952000a00ec19f04a9000e014800b0cfa00b42648047000600743c28853007208a42c581d900421b544508049157a038c07480df04ba068c4128165029e01342a0853d039e194c37086df00c600d41d480430c6d018e32b8653001600b4394873d014212ec2778438809b1b5402388f70cca04a40f7817906662f341bb82b2809300b401c801d0992011c00181d911b220941a8822f025100e60018047099200743f781cd0daa034408d8825157a23640e482b3025100760a1802d003a))) (q (q (ReplayFast.packedGroup 5 0x14419e8011000200240628007001a03240438055017a028a008c0010e71002602580130682004400489030171004e0148011800220a2004c0110682000413f805f0002002405c81b109910046000827f00be0404004800100e200a2002c01100b1000601d8017002a006408c80130966000c00285790002016c3f44019802e0054073801b0025005e01f80158952000400a801910e2005c000801910e212d43d84019802a00c4009401789422a6c44c4015801e004c00b80150056228436980110d4d00560018013002e0004013862b01ca000c3008001043a1a1401b896b005e02ec0018601043a006400a87e8805f000c300862b001e000406280b909ba133401c801d00a601d405b8035037a11f4020839b005e0dec13040418006006454f4027803e000405c86d3096621ea00bc00100920c9400f8003018a014426e81cd019e02bc023818700fa16c4059401580061a14300807b088e2e2431a829f0ba6172c15580150e01004e49c80018076004c00080170062067c013806a8063014400bc34105d100060098001002d006e1a08040802f006c00b80310083000c2bc80e70276003c05f80a9189e048456f82150ead00fe073813b0682003c01f86a68037006c1a080408037005c00d8003064a01a4005819f130e071c167829b002e18042bc800f0c62171c353807906fa12a40308091011a1042020c017012a006e254802a802f04ac00b8341000619fc1ee878701ae127419788670f2e074c00d88d8802f02e436981408003000408080e68003000c0098051002e0004300834100060324050800d001e031402a80870072104445986448003003402884cd01920d040004013802600ee014834100ad00c61a080e68027004c07383410276003c0288c4f0152048403084b111d500b634c800f0ca1004e00984368057000c3f780231049004e01588c7001a003c23380d50d32133426e809b002608c4339806d0062239a015c8c7002e00ac00680d501b600b4001860100a20034239803900da00c400f80cb01f900e600184dd099a044c626402d934220bc524806c802f003401d8016805700340058017019a002c00684cd09ba08c40334017801e004426e8081099a005a013c3210d32047c510806513ce0ffa00bc667002719bc00e8082800700b41a08029002600e40138041008a0384001804f00fe00b400785d90132005c3f1883703a6045c223822b03f20b9c2c98637015a17ec2e3856d0d4e0f5c24381b10055010601683410052000c027802d0026005c004804300b900b6027803900c601040168045000601fc0398111026d018e0628003001e02640478093010e) (ReplayFast.packedGroup 2 0x3b4007862b0046206408f86990066007401680c700da01d41d380e507ce118423c400b801a0274002800d018a003c005803d0d4d002e00380090006000406780c504521264256883f014a20dc11c800b00420d14026807701bd00362548006800b0004007800500fd001e003800100e5001e2648473003e)) (q (ReplayFast.packedGroup 1 0xe006800b000a00a41a080090006003c3158011007a048c0968175146203dc0c480c7035201b403a802507da0392008c0090002000c00387e30052) (ReplayFast.packedGroup 0 0x4b0002000c41f8499000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h60 h64 h90 h93 h110 h125 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,Z924,(R u37 Z1880 37),Z2811⟩,⟨⟨(R Z298 u69 69),Z4115,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1137 7),Z2170,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z491 u90 90),(R (R Z1363 u28 28) u155 155),Z2427,Z3390⟩,⟨(R u71 Z751 71),Z1649,(R u60 Z2656 60),Z3919⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4039,(R u1 Z43 1),(R u1 Z43 1)⟩,Z961,(R u110 (R u101 Z1933 101) 110),Z2850⟩,⟨⟨(R u7 Z339 7),Z4136,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1189,(R u60 (R u44 Z2231 44) 60),(R u126 (R u110 Z3196 110) 126)⟩,⟨Z535,Z1426,(R u57 Z2497 57),Z3599⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),Z2683,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1011,(R u101 (R u71 Z2000 71) 101),Z2895⟩,⟨⟨Z386,Z4164,Z386,Z386⟩,Z1217,(R u110 (R u101 Z2311 101) 110),(R Z3261 u125 125)⟩,⟨(R u93 Z628 93),(R u30 (R u26 Z1517 26) 30),(R (R Z2567 u58 58) u178 178),Z3668⟩,⟨(R u65 Z851 65),Z1755,(R u101 Z2742 101),Z3961⟩⟩,⟨⟨⟨Z183,Z4092,Z183,Z183⟩,(R u93 Z1067 93),Z2064,(R u121 Z2932 121)⟩,⟨(R u26 Z450 26),(R u57 (R u26 Z1245 26) 57),(R u126 (R u110 Z2374 110) 126),Z3321⟩,⟨(R u7 Z714 7),Z1589,Z2639,Z3895⟩,⟨Z891,Z1825,Z2786,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,(R u101 Z1892 101),Z2824⟩,⟨⟨(R u7 Z316 7),Z4119,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1161 71),Z2214,(R u57 Z3012 57)⟩,⟨Z499,Z1372,Z2435,Z3430⟩,⟨Z773,(R Z1653 u94 94),Z2660,Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 Z1938 101),Z2858⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1195,(R u60 (R u44 Z2235 44) 60),Z3211⟩,⟨Z545,(R (R Z1444 u90 90) u124 124),(R u121 Z2519 121),Z3632⟩,⟨Z802,Z1724,Z2692,Z3947⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,Z1020,Z2030,Z2910⟩,⟨(R u65 Z415 65),Z1222,(R u110 Z2356 110),(R u126 Z3294 126)⟩,⟨(R u93 Z644 93),Z1559,Z2589,Z3696⟩,⟨Z864,Z1760,Z2754,Z3967⟩⟩,⟨⟨⟨Z187,Z4096,Z187,Z187⟩,(R u30 Z1091 30),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨(R u26 Z457 26),(R u121 Z1276 121),Z2385,Z3325⟩,⟨(R u7 Z723 7),(R u93 Z1594 93),Z2644,Z3899⟩,⟨Z903,Z1848,Z2792,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,Z944,(R u101 Z1899 101),Z2834⟩,⟨⟨(R u71 Z322 71),Z4124,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1169 71),(R Z2220 u108 108),(R u121 Z3037 121)⟩,⟨Z512,Z1384,(R u110 Z2465 110),Z3475⟩,⟨Z780,Z1657,(R u60 Z2665 60),Z3927⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4049,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z996 u28 28) u148 148),Z1958,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z363 71),Z4148,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1201,(R u60 (R u44 Z2239 44) 60),(R (R Z3235 u64 64) u191 191)⟩,⟨Z575,(R u93 Z1490 93),(R u121 Z2532 121),Z3644⟩,⟨Z811,Z1732,(R Z2698 u124 124),Z3951⟩⟩,⟨⟨⟨Z160,Z4084,Z160,Z160⟩,(R (R Z1047 u5 5) u29 29),Z2050,(R u57 Z2922 57)⟩,⟨(R u65 Z424 65),Z1226,(R u126 (R u110 Z2365 110) 126),(R u126 Z3304 126)⟩,⟨(R u30 Z664 30),(R u93 Z1580 93),Z2593,Z3816⟩,⟨(R u26 Z873 26),Z1773,Z2766,Z3971⟩⟩,⟨⟨⟨Z284,Z4105,Z284,Z284⟩,Z1121,Z2112,(R u121 Z2944 121)⟩,⟨Z462,(R u30 (R u26 Z1293 26) 30),Z2401,Z3352⟩,⟨(R u71 Z736 71),Z1604,Z2648,Z3905⟩,⟨(R Z912 u90 90),(R Z1865 u108 108),(R u126 Z2796 126),Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4035,Z35,Z35⟩,Z950,(R u37 Z1906 37),Z2841⟩,⟨⟨(R u71 Z332 71),Z4132,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1175 71),(R u60 (R u44 Z2226 44) 60),(R u121 Z3041 121)⟩,⟨Z523,Z1391,(R Z2486 u108 108),Z3521⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),Z2676,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4068,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1000,(R u37 (R u7 Z1974 7) 37),Z2886⟩,⟨⟨(R u71 Z367 71),Z4154,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1210,(R u60 (R u44 Z2243 44) 60),Z3245⟩,⟨(R Z595 u108 108),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2560,Z3661⟩,⟨(R u65 Z843 65),Z1751,(R u101 Z2729 101),Z3955⟩⟩,⟨⟨⟨Z179,Z4088,Z179,Z179⟩,Z1056,Z2057,(R u57 Z2927 57)⟩,⟨Z436,Z1233,(R u126 (R u110 Z2369 110) 126),(R Z3315 u124 124)⟩,⟨(R Z699 u94 94),Z1584,(R Z2618 u179 179),Z3824⟩,⟨(R u26 Z879 26),Z1814,Z2780,Z3975⟩⟩,⟨⟨⟨Z290,Z4109,Z290,Z290⟩,(R Z1127 u94 94),(R (R (R Z2142 u46 46) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨Z479,Z1341,Z2414,Z3384⟩,⟨(R u71 Z745 71),Z1638,(R u60 Z2652 60),Z3913⟩,⟨Z917,(R Z1869 u108 108),Z2802,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R u37 (R Z1888 u5 5) 37),Z2813⟩,⟨⟨(R u7 Z305 7),Z4116,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1139 7),(R u44 Z2175 44),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z492 u90 90),(R (R Z1364 u28 28) u155 155),Z2430,Z3412⟩,⟨Z758,Z1650,Z2657,Z3920⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4040,(R u1 Z44 1),(R u1 Z44 1)⟩,Z964,(R u101 Z1934 101),Z2855⟩,⟨⟨(R u7 Z340 7),Z4139,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,(R u44 Z2232 44),(R u126 (R u110 Z3198 110) 126)⟩,⟨Z538,Z1428,(R u57 Z2499 57),Z3601⟩,⟨Z798,(R u101 (R u65 Z1703 65) 101),Z2685,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4073,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1017,Z2023,Z2906⟩,⟨Z387,Z1219,(R u101 Z2313 101),(R Z3263 u125 125)⟩,⟨(R u93 Z631 93),(R (R u30 (R Z1524 u29 29) 30) u62 62),Z2577,Z3670⟩,⟨(R u65 Z853 65),Z1757,(R u101 Z2745 101),Z3963⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,(R Z1072 u69 69),(R u57 Z2070 57),(R u121 Z2933 121)⟩,⟨(R u26 Z452 26),(R u57 Z1250 57),(R u126 (R u110 Z2375 110) 126),Z3322⟩,⟨(R u7 Z716 7),(R u93 Z1590 93),Z2641,Z3896⟩,⟨Z894,Z1831,(R u126 Z2788 126),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,Z938,(R u101 Z1895 101),Z2829⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4120,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1163 71),(R Z2217 u108 108),(R u57 Z3014 57)⟩,⟨Z503,Z1373,Z2444,Z3469⟩,⟨Z775,(R Z1654 u94 94),(R u60 Z2662 60),Z3924⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z992 u28 28) u148 148),(R u110 (R u101 Z1939 101) 110),Z2859⟩,⟨⟨(R u7 Z344 7),Z4143,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1198,(R u44 Z2236 44),(R (R Z3232 u64 64) u191 191)⟩,⟨Z546,(R (R Z1446 u90 90) u124 124),(R u121 Z2523 121),Z3633⟩,⟨Z803,Z1726,(R Z2694 u124 124),Z3948⟩⟩,⟨⟨⟨Z155,Z4080,Z155,Z155⟩,Z1021,Z2031,Z2911⟩,⟨(R u65 Z418 65),Z1223,(R u126 (R u110 Z2358 110) 126),Z3298⟩,⟨(R Z647 u69 69),Z1560,Z2590,Z3752⟩,⟨Z865,Z1761,Z2757,Z3968⟩⟩,⟨⟨⟨Z188,Z4102,Z188,Z188⟩,(R u30 Z1094 30),(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨Z458,(R u121 Z1277 121),Z2388,Z3327⟩,⟨(R u7 Z725 7),(R u93 Z1595 93),Z2645,Z3900⟩,⟨Z906,Z1854,(R u126 Z2793 126),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R u101 Z1901 101),Z2836⟩,⟨⟨(R u71 Z327 71),Z4125,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),(R Z2221 u108 108),(R u121 Z3038 121)⟩,⟨Z515,Z1388,Z2469,Z3500⟩,⟨Z785,(R Z1658 u94 94),Z2666,Z3928⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,Z997,(R u37 (R u7 Z1962 7) 37),(R Z2882 u184 184)⟩,⟨⟨(R u71 Z364 71),Z4149,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1202,(R u60 (R u44 Z2240 44) 60),(R (R Z3236 u64 64) u191 191)⟩,⟨Z577,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2537,Z3645⟩,⟨(R u1 Z827 1),Z1734,(R Z2699 u124 124),Z3952⟩⟩,⟨⟨⟨Z161,Z4085,Z161,Z161⟩,(R (R Z1049 u5 5) u29 29),Z2054,(R u57 Z2923 57)⟩,⟨(R u65 Z427 65),Z1227,(R u110 Z2366 110),(R u126 Z3305 126)⟩,⟨(R u110 Z682 110),(R u93 Z1581 93),Z2594,Z3820⟩,⟨(R u26 Z875 26),Z1787,Z2769,Z3972⟩⟩,⟨⟨⟨Z285,Z4106,Z285,Z285⟩,(R Z1123 u94 94),Z2117,(R (R u121 Z2945 121) u125 125)⟩,⟨Z467,(R u30 (R u26 Z1294 26) 30),Z2404,Z3353⟩,⟨(R u71 Z739 71),Z1606,(R u60 Z2649 60),Z3906⟩,⟨(R Z914 u90 90),(R Z1866 u108 108),(R u126 Z2797 126),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,Z952,(R u37 Z1908 37),Z2843⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4133,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,(R u44 Z2228 44),(R u57 Z3116 57)⟩,⟨Z525,Z1392,Z2488,Z3522⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),Z2677,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4069,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,(R u101 (R u71 Z1988 71) 101),Z2889⟩,⟨⟨(R u71 Z368 71),Z4157,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1212,(R (R Z2299 u46 46) u173 173),(R Z3258 u125 125)⟩,⟨(R Z596 u108 108),(R u30 (R u26 Z1511 26) 30),(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨(R u65 Z845 65),Z1752,(R u101 Z2732 101),Z3956⟩⟩,⟨⟨⟨Z180,Z4089,Z180,Z180⟩,(R u93 Z1058 93),Z2059,(R u57 Z2928 57)⟩,⟨Z440,Z1235,(R u126 (R u110 Z2371 110) 126),Z3317⟩,⟨Z705,Z1585,(R Z2619 u179 179),Z3854⟩,⟨Z880,Z1817,(R u126 Z2781 126),Z3976⟩⟩,⟨⟨⟨Z293,Z4110,Z293,Z293⟩,(R Z1128 u94 94),(R u110 Z2148 110),Z2999⟩,⟨Z481,Z1353,Z2415,Z3385⟩,⟨(R u71 Z746 71),Z1639,Z2653,Z3914⟩,⟨Z918,(R Z1870 u108 108),Z2806,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4005,(R u65 Z19 65),(R u65 Z19 65)⟩,Z928,(R u101 Z1889 101),Z2815⟩,⟨⟨(R u7 Z306 7),Z4117,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1148 7),Z2188,(R u57 Z3010 57)⟩,⟨Z493,(R (R Z1365 u28 28) u155 155),Z2432,Z3424⟩,⟨Z765,Z1651,(R u60 Z2658 60),Z3921⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,Z966,(R u110 (R u101 Z1936 101) 110),Z2856⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,(R u60 (R u44 Z2233 44) 60),(R u126 (R u110 Z3201 110) 126)⟩,⟨Z540,Z1437,(R u57 Z2503 57),Z3602⟩,⟨Z800,(R u101 (R u65 Z1704 65) 101),Z2686,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1018,Z2025,Z2907⟩,⟨(R u1 Z389 1),Z1220,(R u101 Z2317 101),(R u126 Z3292 126)⟩,⟨(R u93 Z635 93),Z1553,Z2586,Z3689⟩,⟨(R u65 Z856 65),Z1758,(R Z2748 u125 125),Z3965⟩⟩,⟨⟨⟨Z185,Z4094,Z185,Z185⟩,Z1076,(R u57 Z2074 57),(R u121 Z2934 121)⟩,⟨(R u26 Z454 26),(R u57 Z1251 57),(R u110 Z2377 110),Z3323⟩,⟨(R u7 Z720 7),(R u93 Z1591 93),Z2642,Z3897⟩,⟨Z897,(R u44 Z1833 44),(R u126 Z2790 126),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,Z940,(R u101 Z1896 101),Z2832⟩,⟨⟨(R u71 Z320 71),Z4121,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),(R Z2218 u108 108),(R u57 Z3015 57)⟩,⟨Z505,Z1375,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3470⟩,⟨Z777,(R Z1655 u94 94),Z2663,Z3925⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z994 u28 28) u148 148),(R u110 (R u101 Z1940 101) 110),Z2863⟩,⟨⟨(R u71 Z361 71),Z4146,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1199,(R u60 (R u44 Z2237 44) 60),(R (R Z3233 u64 64) u191 191)⟩,⟨Z557,(R u93 Z1484 93),(R u121 Z2525 121),Z3635⟩,⟨Z804,Z1728,(R Z2695 u124 124),Z3949⟩⟩,⟨⟨⟨Z157,Z4082,Z157,Z157⟩,Z1022,Z2033,(R u57 Z2919 57)⟩,⟨(R u65 Z421 65),Z1224,(R u126 (R u110 Z2361 110) 126),Z3299⟩,⟨Z652,Z1571,Z2591,Z3756⟩,⟨(R u26 Z866 26),Z1763,Z2760,Z3969⟩⟩,⟨⟨⟨Z189,Z4103,Z189,Z189⟩,(R Z1099 u150 150),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨(R u26 Z459 26),(R u121 (R u93 Z1279 93) 121),Z2392,Z3328⟩,⟨(R Z728 u143 143),Z1597,Z2646,Z3901⟩,⟨Z909,Z1856,(R u126 Z2794 126),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4013,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,(R u101 (R Z1904 u69 69) 101),Z2837⟩,⟨⟨(R u71 Z330 71),Z4130,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1172 71),Z2222,(R u121 Z3039 121)⟩,⟨Z520,Z1389,(R u110 Z2475 110),Z3505⟩,⟨Z787,Z1659,(R u60 Z2667 60),Z3930⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,Z998,(R u37 (R u7 Z1971 7) 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z365 71),Z4152,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1203,(R u44 Z2241 44),(R Z3237 u191 191)⟩,⟨Z593,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2541,Z3649⟩,⟨(R Z833 u145 145),Z1749,Z2700,Z3953⟩⟩,⟨⟨⟨Z163,Z4086,Z163,Z163⟩,(R u93 Z1051 93),Z2055,(R u57 Z2925 57)⟩,⟨(R u65 Z428 65),Z1228,(R u126 (R u110 Z2367 110) 126),(R u126 Z3306 126)⟩,⟨(R u110 Z685 110),(R u93 Z1582 93),(R Z2615 u179 179),Z3821⟩,⟨Z877,Z1799,Z2772,Z3973⟩⟩,⟨⟨⟨Z287,Z4107,Z287,Z287⟩,(R Z1124 u94 94),Z2126,(R u126 (R u121 Z2977 121) 126)⟩,⟨Z470,(R u30 (R u26 Z1305 26) 30),Z2409,Z3359⟩,⟨(R u71 Z740 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2650,Z3909⟩,⟨(R Z915 u90 90),Z1867,Z2798,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,(R u37 Z1911 37),Z2845⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,Z1183,(R u60 (R u44 Z2229 44) 60),(R u57 Z3117 57)⟩,⟨Z526,Z1393,(R u57 Z2490 57),Z3545⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),Z2679,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4070,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1008,(R u101 (R u71 Z1997 71) 101),Z2890⟩,⟨⟨(R u71 Z369 71),Z4158,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1213,(R u110 (R u101 Z2304 101) 110),(R Z3259 u125 125)⟩,⟨(R Z597 u108 108),(R u30 (R u26 Z1512 26) 30),(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨(R u65 Z847 65),Z1753,(R u101 Z2736 101),Z3959⟩⟩,⟨⟨⟨Z181,Z4090,Z181,Z181⟩,(R u93 Z1060 93),Z2060,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u26 Z443 26),(R u57 (R u26 Z1239 26) 57),(R u126 (R u110 Z2372 110) 126),Z3318⟩,⟨(R u7 Z710 7),Z1586,(R Z2620 u179 179),Z3866⟩,⟨(R u26 Z882 26),Z1818,Z2783,Z3979⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4113,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1132 7),(R u110 Z2161 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z487 u90 90),Z1358,Z2418,Z3386⟩,⟨(R u71 Z748 71),Z1641,Z2654,Z3916⟩,⟨Z919,(R u37 Z1873 37),Z2807,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R u101 Z1890 101),Z2817⟩,⟨⟨(R u7 Z315 7),Z4118,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1158 71),Z2207,(R u57 Z3011 57)⟩,⟨Z496,(R (R Z1366 u28 28) u155 155),Z2434,Z3427⟩,⟨Z768,Z1652,Z2659,Z3922⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u101 Z1937 101),Z2857⟩,⟨⟨(R u7 Z342 7),Z4141,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1194,(R u44 Z2234 44),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨Z541,(R (R Z1442 u90 90) u124 124),(R u121 Z2516 121),Z3613⟩,⟨Z801,Z1712,Z2689,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1019,Z2028,Z2909⟩,⟨(R Z410 u137 137),Z1221,(R u101 Z2320 101),(R u126 Z3293 126)⟩,⟨(R u93 Z637 93),Z1558,Z2588,Z3691⟩,⟨Z859,Z1759,Z2753,Z3966⟩⟩,⟨⟨⟨Z186,Z4095,Z186,Z186⟩,(R u30 Z1087 30),(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨(R u26 Z456 26),(R u121 (R u93 Z1274 93) 121),Z2382,Z3324⟩,⟨(R u7 Z722 7),(R u93 Z1592 93),Z2643,Z3898⟩,⟨Z902,Z1847,Z2791,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,Z943,(R u101 Z1898 101),Z2833⟩,⟨⟨(R u71 Z321 71),Z4123,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),(R Z2219 u108 108),(R u121 Z3036 121)⟩,⟨Z509,Z1381,(R u110 Z2463 110),Z3471⟩,⟨Z778,(R Z1656 u94 94),(R u60 Z2664 60),Z3926⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1941 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z362 71),Z4147,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1200,(R u44 Z2238 44),(R (R Z3234 u64 64) u191 191)⟩,⟨Z574,(R u93 Z1487 93),(R u121 Z2529 121),Z3639⟩,⟨Z806,Z1729,(R Z2697 u124 124),Z3950⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,(R (R Z1044 u5 5) u29 29),Z2049,(R u57 Z2920 57)⟩,⟨(R u65 Z422 65),Z1225,(R u110 Z2362 110),Z3300⟩,⟨(R u30 Z658 30),Z1572,Z2592,Z3757⟩,⟨Z868,Z1765,Z2765,Z3970⟩⟩,⟨⟨⟨Z190,Z4104,Z190,Z190⟩,Z1115,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨(R u26 Z460 26),(R u121 (R u93 Z1280 93) 121),Z2398,Z3351⟩,⟨(R u71 Z733 71),Z1598,Z2647,Z3902⟩,⟨(R Z911 u90 90),Z1860,Z2795,Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,Z1905,Z2839⟩,⟨⟨(R u71 Z331 71),Z4131,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1174 71),(R u44 Z2224 44),(R u121 Z3040 121)⟩,⟨Z522,Z1390,(R u110 Z2476 110),Z3519⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),Z2674,Z3931⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,Z999,(R u37 (R u7 Z1973 7) 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z366 71),Z4153,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1209,(R u60 (R u44 Z2242 44) 60),Z3244⟩,⟨(R Z594 u108 108),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2551,Z3651⟩,⟨(R u65 Z840 65),Z1750,(R Z2722 u181 181),Z3954⟩⟩,⟨⟨⟨Z178,Z4087,Z178,Z178⟩,(R u93 Z1054 93),Z2056,(R u57 Z2926 57)⟩,⟨(R u65 Z431 65),Z1231,(R u110 Z2368 110),Z3310⟩,⟨(R u110 Z687 110),(R u93 Z1583 93),(R Z2616 u179 179),Z3823⟩,⟨(R u26 Z878 26),Z1813,(R Z2778 u62 62),Z3974⟩⟩,⟨⟨⟨Z289,Z4108,Z289,Z289⟩,(R Z1126 u94 94),(R u44 Z2132 44),(R u126 (R u121 Z2978 121) 126)⟩,⟨Z477,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2411,Z3382⟩,⟨(R u71 Z742 71),Z1637,Z2651,Z3910⟩,⟨(R Z916 u90 90),(R Z1868 u108 108),(R u126 Z2799 126),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,(R u101 Z1932 101),Z2847⟩,⟨⟨(R u7 Z335 7),Z4135,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1186,(R u44 Z2230 44),(R u126 Z3195 126)⟩,⟨Z529,Z1425,(R u57 Z2493 57),Z3551⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),Z2680,Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1009,(R u101 (R u71 Z1999 71) 101),Z2892⟩,⟨⟨(R u71 Z370 71),Z4161,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1215,(R u110 (R u101 Z2307 101) 110),(R Z3260 u125 125)⟩,⟨(R Z598 u108 108),(R u30 Z1514 30),(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨(R u65 Z849 65),Z1754,(R u101 Z2738 101),Z3960⟩⟩,⟨⟨⟨Z182,Z4091,Z182,Z182⟩,(R u93 Z1064 93),Z2061,(R u121 Z2930 121)⟩,⟨(R u26 Z446 26),(R u57 (R u26 Z1244 26) 57),(R u110 Z2373 110),Z3319⟩,⟨(R u7 Z713 7),Z1588,Z2636,Z3868⟩,⟨(R u26 Z884 26),Z1822,(R u126 Z2784 126),Z3980⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4114,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1135 7),(R Z2167 u108 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z489 u90 90),(R (R Z1362 u28 28) u155 155),Z2420,Z3388⟩,⟨(R u71 Z749 71),Z1642,(R u60 Z2655 60),Z3918⟩,⟨Z922,(R u37 Z1879 37),Z2808,Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
