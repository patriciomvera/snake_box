import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2488056 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140204511707358) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 1409068) (lf 53330676293657) (lf 53330676293657)) (lf 68723570745373) (lf 53332555767885)) (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (lf 30239724199971) (lf 55531042021381) (lf 15504007331)) (node (node (lf 117110136283283) (lf 3195205) (lf 117110136283283) (lf 117110136283283)) (lf 8707709976289488486540) (lf 6241755149) (lf 62129722662989)) (node (node (lf 10404224882845128286226) (lf 3441003) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638464533) (lf 52232775720983) (lf 974947))) (node (node (node (lf 4630814725) (lf 3162371) (lf 4630814725) (lf 4630814725)) (node (lf 106113677861009) (lf 1523770) (lf 106113677861009) (lf 106113677861009)) (lf 139101174472861) (lf 69825498701911)) (node (node (lf 10805715085) (lf 3359011) (lf 10805715085) (lf 10805715085)) (lf 11879637129) (lf 1026937276964839556) (lf 130307497435301)) (node (node (lf 30238247673875) (lf 3342667) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 53331750363153) (lf 139104127639725)) (node (node (lf 15944730714125) (lf 3506547) (lf 15944730714125) (lf 15944730714125)) (lf 31339772698647) (lf 999917878962077846) (lf 137454121795762))) (node (node (node (lf 40133852274697) (lf 3457285) (lf 40133852274697) (lf 40133852274697)) (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (lf 17114341559) (lf 122610245099679)) (node (node (lf 82814444134824463330082835) (lf 3457325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 10994520702001000833058) (lf 99135164195684672269221896) (lf 108203214782563847118569510)) (node (node (lf 100615985488019) (lf 3424599) (lf 100615985488019) (lf 100615985488019)) (lf 11879686289) (lf 1728595) (lf 69826572574823)) (node (node (lf 846764701413228684) (lf 3383707) (lf 846764701413228684) (lf 846764701413228684)) (lf 35737953558553) (lf 119311441764505) (lf 8255266875))) (node (node (node (lf 24740957888517) (lf 3326223) (lf 24740957888517) (lf 24740957888517)) (lf 15369281699) (lf 1581121) (lf 1013431976446263456)) (node (node (lf 46732801122323) (lf 3178809) (lf 46732801122323) (lf 46732801122323)) (lf 59927477723179) (lf 972891882211803272) (lf 7181459499)) (node (node (lf 84122774184073) (lf 3514795) (lf 84122774184073) (lf 84122774184073)) (lf 3691405331) (lf 51132995510293) (lf 1144046262788374702)) (node (node (lf 1302679) (lf 138548666662936) (lf 1302679) (lf 1302679)) (lf 68723839311931) (lf 8255152219) (lf 14020088513050138345532)))) (node (node (node (node (lf 1335429) (lf 8523751521) (lf 1335429) (lf 1335429)) (node (lf 88521357631641) (lf 109963242962996) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472891) (lf 53332555702301)) (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (lf 1324114368627269666) (lf 117111747322053) (lf 57731139264581)) (node (node (lf 99516071190661) (lf 3260743) (lf 99516071190661) (lf 99516071190661)) (lf 7449485359) (lf 15906513101) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 3211631) (lf 102815008792731) (lf 102815008792731)) (lf 11363446580124630417428) (lf 103366625961301253300994070) (lf 1007699))) (node (node (node (lf 13221568645) (lf 3227907) (lf 13221568645) (lf 13221568645)) (node (lf 7084274890716363292816) (lf 123158187999296) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905906333) (lf 52232909938719)) (node (node (lf 11879456905) (lf 3227941) (lf 11879456905) (lf 11879456905)) (lf 96768164659336) (lf 179227241021511) (lf 125909249589412)) (node (node (lf 47832447000599) (lf 3195219) (lf 47832447000599) (lf 47832447000599)) (lf 62125695688749) (lf 123709085556937) (lf 139104396091597)) (node (node (lf 51129505521685) (lf 3449251) (lf 51129505521685) (lf 51129505521685)) (lf 11437512781245968695334) (lf 48934106603593) (lf 7986798679))) (node (node (node (lf 9731907717) (lf 3522821) (lf 9731907717) (lf 9731907717)) (node (lf 8338730055520019054755) (lf 1753174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12550856863) (lf 1144037465621479582)) (node (node (lf 14161191059) (lf 3375413) (lf 14161191059) (lf 14161191059)) (lf 102815948431523) (lf 99135754527527676485861384) (lf 130857387704518)) (node (node (lf 963857191877664914) (lf 3178841) (lf 963857191877664914) (lf 963857191877664914)) (lf 132503030833297) (lf 6107619411) (lf 13503521126143666995246)) (node (node (lf 2214846491) (lf 3506559) (lf 2214846491) (lf 2214846491)) (lf 67623924883483) (lf 123709622493385) (lf 16980599019))) (node (node (node (lf 86321394720901) (lf 3358995) (lf 86321394720901) (lf 86321394720901)) (lf 12148121765) (lf 12953559217) (lf 123709555343520)) (node (node (lf 29138736029701) (lf 3440955) (lf 29138736029701) (lf 29138736029701)) (lf 90671650296583557193433100) (lf 181426532859980) (lf 15906726115)) (node (node (lf 119307280490633) (lf 3391845) (lf 119307280490633) (lf 119307280490633)) (lf 12550840499) (lf 12544200348022960848916) (lf 62129856946257)) (node (node (lf 18144022470681) (lf 105563585773596) (lf 18144022470681) (lf 18144022470681)) (lf 33539064438813) (lf 6107586587) (lf 16980590780)))) (node (node (node (node (lf 872488965) (lf 8389533761) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 131953475846196) (lf 123705863954585) (lf 123705863954585)) (lf 103916399599773) (lf 68725718556701)) (node (node (lf 2214731789) (lf 3440925) (lf 2214731789) (lf 2214731789)) (lf 12282355879) (lf 117111478853765) (lf 13134568226422340206628)) (node (node (lf 117108525670533) (lf 3424585) (lf 117108525670533) (lf 117108525670533)) (lf 11879702699) (lf 15906480269) (lf 110016824881924623630630988)) (node (node (lf 120409073885339) (lf 3375473) (lf 120409073885339) (lf 120409073885339)) (lf 99517816152213) (lf 119311441748119) (lf 679987))) (node (node (node (lf 11074183301) (lf 3293443) (lf 11074183301) (lf 11074183301)) (node (lf 2885984291) (lf 138551351017536) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401632412) (lf 12913288357382577635358)) (node (node (lf 14027202705) (lf 3309863) (lf 14027202705) (lf 14027202705)) (lf 1400875) (lf 15436792007) (lf 57731273482279)) (node (node (lf 10256777031044749778962) (lf 3375445) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11216124826914795126800) (lf 132505178579089) (lf 139104127590573)) (node (node (lf 85837127663780156267462668) (lf 3375485) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 11437512780695877238806) (lf 48934106505241) (lf 2056315))) (node (node (node (lf 10268844169) (lf 3211529) (lf 10268844169) (lf 10268844169)) (node (lf 55528894275619) (lf 131956697071716) (lf 55528894275619) (lf 55528894275619)) (lf 17114259631) (lf 6510338129)) (node (node (lf 12013756563) (lf 3506485) (lf 12013756563) (lf 12013756563)) (lf 1053944579064430763) (lf 114912455614601) (lf 1071983720075411622)) (node (node (lf 48930482233353) (lf 3211615) (lf 48930482233353) (lf 48930482233353)) (lf 132504104607889) (lf 14698586323) (lf 140203907735787)) (node (node (lf 10551960966121102983190) (lf 94568200896536) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 94905178115550791936065562) (lf 1008925627905638600) (lf 17114816731))) (node (node (node (lf 112710479126669) (lf 3162391) (lf 112710479126669) (lf 112710479126669)) (lf 15369412773) (lf 46734412161093) (lf 6778806307)) (node (node (lf 46731190509573) (lf 3350935) (lf 46731190509573) (lf 46731190509573)) (lf 130303739125925) (lf 15705260236) (lf 9224444023324234498218)) (node (node (lf 972861642219094152) (lf 3539301) (lf 972861642219094152) (lf 972861642219094152)) (lf 12282388643) (lf 117112149942421) (lf 132507192107185)) (node (node (lf 53330676293663) (lf 98967589650476) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 14967070875) (lf 8523833455)))) (node (node (node (node (lf 2483134469) (lf 1729451534465237056) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938201) (lf 102266795671606) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138589) (lf 105181121531399715726917660)) (node (node (lf 3288604689) (lf 3440927) (lf 3288604689) (lf 3288604689)) (lf 127005875298467) (lf 125908377182341) (lf 13134568226422339960868)) (node (node (lf 7822122132367603810436) (lf 3195211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11745452199) (lf 62127843418185) (lf 139104396091627)) (node (node (lf 981886983952629915) (lf 3359091) (lf 981886983952629915) (lf 981886983952629915)) (lf 99517749035156) (lf 122609976533143) (lf 2056371))) (node (node (node (lf 1122313) (lf 3375365) (lf 1122313) (lf 1122313)) (node (lf 87650737709102135901454371) (lf 125357748158536) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12953542815) (lf 140202833862871)) (node (node (lf 1812111379) (lf 3309867) (lf 1812111379) (lf 1812111379)) (lf 58827831877675) (lf 57729259986953) (lf 61029808136231)) (node (node (lf 118207768879251) (lf 3490133) (lf 118207768879251) (lf 118207768879251)) (lf 12953460911) (lf 132506252353681) (lf 9298240007368015970476)) (node (node (lf 103914654638229) (lf 3473789) (lf 103914654638229) (lf 103914654638229)) (lf 12282290327) (lf 53332287234073) (lf 8389615675))) (node (node (node (lf 900803498022609028) (lf 3211535) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 55528894275589) (lf 1966192) (lf 55528894275589) (lf 55528894275589)) (lf 1144019870952112286) (lf 106389051217826615441096736)) (node (node (lf 29138736029715) (lf 3424567) (lf 29138736029715) (lf 29138736029715)) (lf 26941055131661) (lf 7969930299079227113608) (lf 62129454227529)) (node (node (lf 84628054252196339615170568) (lf 3342687) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3557187619) (lf 14698569875) (lf 140203907735727)) (node (node (lf 14966595743) (lf 116558433779736) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 1008925627771322520) (lf 2072701))) (node (node (node (lf 918820095555379332) (lf 3326231) (lf 918820095555379332) (lf 918820095555379332)) (lf 125905692565637) (lf 46734143692805) (lf 15504023779)) (node (node (lf 99516071190675) (lf 3473729) (lf 99516071190675) (lf 99516071190675)) (lf 130303739076749) (lf 6241755205) (lf 68726792478821)) (node (node (lf 32437673631771) (lf 3457383) (lf 32437673631771) (lf 32437673631771)) (lf 6863008549520194945170) (lf 972894631594852500) (lf 1085498367919390896)) (node (node (lf 35736342732817) (lf 116559775957036) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311901) (lf 53332555817045) (lf 140204578824415))))) (node (node (node (node (node (lf 286725) (lf 8523849841) (lf 286725) (lf 286725)) (node (lf 53330676293649) (lf 138550008840236) (lf 53330676293649) (lf 53330676293649)) (lf 106115557187765) (lf 68725987057749)) (node (node (lf 148437157003280) (lf 3522841) (lf 148437157003280) (lf 148437157003280)) (lf 56628540137507) (lf 11953868503918762827780) (lf 15772442787)) (node (node (lf 86321931657349) (lf 3227973) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488437388) (lf 7315496973) (lf 62129722662957)) (node (node (lf 10404368998033204142098) (lf 3539307) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93089501971846011145191444) (lf 48934106488855) (lf 974931))) (node (node (node (lf 78582687194285503361908741) (lf 3187075) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 123705863905425) (lf 138550948364346) (lf 123705863905425) (lf 123705863905425)) (lf 103915996946589) (lf 53332690001951)) (node (node (lf 11879456909) (lf 3391779) (lf 11879456909) (lf 11879456909)) (lf 11879620745) (lf 1630279) (lf 129757741859012)) (node (node (lf 47830433718291) (lf 3440973) (lf 47830433718291) (lf 47830433718291)) (lf 1958063) (lf 62127843385361) (lf 139104396091621)) (node (node (lf 51129237069845) (lf 3539315) (lf 51129237069845) (lf 51129237069845)) (lf 30239992635415) (lf 999917328870719638) (lf 8523800679))) (node (node (node (lf 1188963496839159812) (lf 3482023) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (lf 17114341551) (lf 140202699612319)) (node (node (lf 10134659219) (lf 3522861) (lf 10134659219) (lf 10134659219)) (lf 10994736874783114616866) (lf 99135754491495030974873608) (lf 108203214782563297027211302)) (node (node (lf 118209782145171) (lf 3473751) (lf 118209782145171) (lf 118209782145171)) (lf 16174686381) (lf 5839167571) (lf 62129856897071)) (node (node (lf 846763051944411276) (lf 3408255) (lf 846763051944411276) (lf 846763051944411276)) (lf 35737953542169) (lf 123709622509769) (lf 8255135803))) (node (node (node (lf 42334217805837) (lf 3440913) (lf 42334217805837) (lf 42334217805837)) (lf 99517413499043) (lf 4362575929) (lf 123709958062240)) (node (node (lf 15944596496389) (lf 3277113) (lf 15944596496389) (lf 15944596496389)) (lf 26941055082509) (lf 745549) (lf 8255266859)) (node (node (lf 119307280507029) (lf 3539297) (lf 119307280507029) (lf 119307280507029)) (lf 3959840803) (lf 12544200349672429731908) (lf 1144045712696983726)) (node (node (lf 14966579351) (lf 94568469331996) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 6241869851) (lf 139105067180221)))) (node (node (node (node (lf 1335443) (lf 8523751489) (lf 1335443) (lf 1335443)) (node (lf 106113677910173) (lf 116560312827956) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665325) (lf 68725987057693)) (node (node (lf 11678236816) (lf 3277083) (lf 11678236816) (lf 11678236816)) (lf 11745419427) (lf 125907840344261) (lf 59930162520101)) (node (node (lf 117108257235077) (lf 3293511) (lf 117108257235077) (lf 117108257235077)) (lf 3154468903) (lf 14027432077) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 11363464594523139899412) (lf 103367511432038939215151126) (lf 1007667))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773776) (lf 125357211287616) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084401006900703232156) (lf 69825364418591)) (node (node (lf 14026940553) (lf 3211559) (lf 14026940553) (lf 14026940553)) (lf 11141415048) (lf 127008023060679) (lf 1062975421309026468)) (node (node (lf 47832446984211) (lf 3227987) (lf 47832446984211) (lf 47832446984211)) (lf 35737416605713) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 51129505521677) (lf 3187075) (lf 51129505521677) (lf 51129505521677)) (lf 11437512781245968695318) (lf 48934106603545) (lf 7986798647))) (node (node (node (lf 10268778629) (lf 3547567) (lf 10268778629) (lf 10268778629)) (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (lf 17114292407) (lf 1144036915530088606)) (node (node (lf 10403111059) (lf 3391797) (lf 10403111059) (lf 10403111059)) (lf 129204227498147) (lf 114912455614661) (lf 130857387704486)) (node (node (lf 963870386419859607) (lf 3178845) (lf 963870386419859607) (lf 963870386419859607)) (lf 12953460881) (lf 5839151123) (lf 13503584177088541573166)) (node (node (lf 2080595991) (lf 3178881) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 123709622493337) (lf 16980599003))) (node (node (node (lf 95117487743109) (lf 3391763) (lf 95117487743109) (lf 95117487743109)) (lf 11611185285) (lf 12953559201) (lf 1859683)) (node (node (lf 46730922074117) (lf 3473723) (lf 46730922074117) (lf 46730922074117)) (lf 90673421238059478307651620) (lf 1794253) (lf 15906726059)) (node (node (lf 720660063086346376) (lf 3424613) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170915) (lf 12544200349672429617172) (lf 7584210993)) (node (node (lf 35736342749213) (lf 1277980) (lf 35736342749213) (lf 35736342749213)) (lf 68723570860077) (lf 8255135771) (lf 139105000063164)))) (node (node (node (node (lf 1409359877) (lf 8389402689) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454623) (lf 1474612) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 68725718491165)) (node (node (lf 2214731785) (lf 3473693) (lf 2214731785) (lf 2214731785)) (lf 15503581351) (lf 125907571875973) (lf 107598382910851810972958756)) (node (node (lf 117110136348821) (lf 3457353) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 1062963875027648652) (lf 110016382146554406048989228)) (node (node (lf 120407194820755) (lf 3408241) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 122610110881991) (lf 13651140118577370775602))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 2886000675) (lf 139650862661696) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 123710025195735)) (node (node (lf 7674638256168252833928) (lf 3162411) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747504683) (lf 1646665) (lf 61029942616103)) (node (node (lf 10256777044239291965458) (lf 3391829) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11879702701) (lf 132506252353737) (lf 130307497500845)) (node (node (lf 85837127663781805736230924) (lf 3391869) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12282388647) (lf 53332287332425) (lf 8523849851))) (node (node (node (lf 110511187435657) (lf 3178765) (lf 110511187435657) (lf 110511187435657)) (node (lf 29140078338053) (lf 1867876) (lf 29140078338053) (lf 29140078338053)) (lf 17114259615) (lf 6510338081)) (node (node (lf 7748434236364146507923) (lf 3522869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1053944579064422562) (lf 119311039013061) (lf 62129454243941)) (node (node (lf 84626873552489231146975240) (lf 3244383) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8855301943827497320592) (lf 14295916691) (lf 132507192090799)) (node (node (lf 10805829787) (lf 98966247473176) (lf 10805829787) (lf 10805829787)) (lf 12685107371) (lf 1008925627905638552) (lf 17114816699))) (node (node (node (lf 95118293049477) (lf 3211543) (lf 95118293049477) (lf 95118293049477)) (lf 15369281669) (lf 55530505183301) (lf 7181492323)) (node (node (lf 46732801187861) (lf 3375425) (lf 46732801187861) (lf 46732801187861)) (lf 130304812916909) (lf 1679437) (lf 1941613)) (node (node (lf 972865490711134344) (lf 3359079) (lf 972865490711134344) (lf 972865490711134344)) (lf 12282388627) (lf 119311307415701) (lf 132507057660081)) (node (node (lf 18143888220177) (lf 102266124582956) (lf 18143888220177) (lf 18143888220177)) (lf 68723839311925) (lf 14698569883) (lf 8523833439)))) (node (node (node (node (lf 4630618117) (lf 1729451534465105984) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893777) (lf 1490998) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472885) (lf 1826911)) (node (node (lf 5436088337) (lf 3490079) (lf 5436088337) (lf 5436088337)) (lf 1035927981531652258) (lf 1026937276964864197) (lf 130307497681093)) (node (node (lf 7822230218758660702340) (lf 3244363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1433771) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 981886983952621714) (lf 3391859) (lf 981886983952621714) (lf 981886983952621714)) (lf 846776247694688404) (lf 999917878962176198) (lf 1859795))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (node (lf 11208532131) (lf 131954818023496) (lf 11208532131) (lf 11208532131)) (lf 17114341563) (lf 123710025162911)) (node (node (lf 1812127763) (lf 3375405) (lf 1812127763) (lf 1812127763)) (lf 32438747488291) (lf 57730333745221) (lf 108203214782563847118798918)) (node (node (lf 100615985504407) (lf 3539285) (lf 100615985504407) (lf 100615985504407)) (lf 16174686383) (lf 1080987069898653896) (lf 9298226494919463764140)) (node (node (lf 103914386137229) (lf 3506557) (lf 103914386137229) (lf 103914386137229)) (lf 100617260679318) (lf 12691792317210438467608) (lf 8523833451))) (node (node (node (lf 1155085) (lf 3244303) (lf 1155085) (lf 1155085)) (node (lf 10773348923200854310916) (lf 2064508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1144019870952046750) (lf 123710025179345)) (node (node (lf 46730922074131) (lf 3473719) (lf 46730922074131) (lf 46730922074131)) (lf 59926672416811) (lf 936859236700815496) (lf 1925227)) (node (node (lf 84628054252200188107210760) (lf 3408225) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3557187603) (lf 981902380739747986) (lf 140203773485287)) (node (node (lf 10671579287) (lf 125354526933016) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 1794139) (lf 8389615709))) (node (node (node (lf 918828891648401540) (lf 3375385) (lf 918828891648401540) (lf 918828891648401540)) (lf 125906229436549) (lf 55530236715013) (lf 15772459235)) (node (node (lf 117108257235091) (lf 3522881) (lf 117108257235091) (lf 117108257235091)) (lf 6936768500368374268044) (lf 7315497029) (lf 59930565189677)) (node (node (lf 32437539397651) (lf 3506535) (lf 32437539397651) (lf 32437539397651)) (lf 1482805) (lf 117112082825364) (lf 132507124760752)) (node (node (lf 53328528777233) (lf 123156845821996) (lf 53328528777233) (lf 53328528777233)) (lf 33538661785629) (lf 68725718605909) (lf 17114816751))))) (node (node (node (node (node (lf 141839281831940) (lf 8523849825) (lf 141839281831940) (lf 141839281831940)) (node (lf 87046200935750735069642768) (lf 102266661453876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187757) (lf 53332555767837)) (node (node (lf 1302673) (lf 3162395) (lf 1302673) (lf 1302673)) (lf 56628540203047) (lf 11953940561512800755716) (lf 1053968771944571042)) (node (node (lf 99516339658901) (lf 3260741) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 100344827939109294114897932) (lf 68727060930605)) (node (node (lf 10404369013426501148690) (lf 3178861) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11363464596172608782372) (lf 52232641470487) (lf 974899))) (node (node (node (lf 10000343173) (lf 3195139) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454617) (lf 109964048269376) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971885) (lf 69825498701855)) (node (node (lf 14026940557) (lf 3522851) (lf 14026940557) (lf 14026940557)) (lf 96768164659336) (lf 56630687899719) (lf 129757741858980)) (node (node (lf 30238650343447) (lf 3457357) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 62128917192721) (lf 132507057823949)) (node (node (lf 51129237069837) (lf 3228023) (lf 51129237069837) (lf 51129237069837)) (lf 65424633159703) (lf 1777753) (lf 8523800663))) (node (node (node (lf 1188989885118226436) (lf 3490053) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12013854883) (lf 131955623329876) (lf 12013854883) (lf 12013854883)) (lf 17114341535) (lf 140202699579551)) (node (node (lf 10403094675) (lf 3359023) (lf 10403094675) (lf 10403094675)) (lf 10994736881380318601250) (lf 99135754527523827993837576) (lf 131407143526599)) (node (node (lf 118209782210711) (lf 3490135) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766673) (lf 6107603027) (lf 69826438324327)) (node (node (lf 846764701413179532) (lf 3441023) (lf 846764701413179532) (lf 846764701413179532)) (lf 1405154423445291032) (lf 123709622509721) (lf 114248139091603012690067514))) (node (node (node (lf 9887797112474236461060) (lf 3457297) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125905692565667) (lf 4362477601) (lf 123709957996704)) (node (node (lf 29139004497941) (lf 3359035) (lf 29139004497941) (lf 29139004497941)) (lf 59926672416781) (lf 876621) (lf 109412288176133265261609002)) (node (node (lf 119307280507017) (lf 3228003) (lf 119307280507017) (lf 119307280507017)) (lf 3959840787) (lf 12544200349672429731860) (lf 1974385)) (node (node (lf 1826975) (lf 98966515908636) (lf 1826975) (lf 1826975)) (lf 33539064504349) (lf 8255168603) (lf 16980590828)))) (node (node (node (node (lf 10872832132) (lf 8523620417) (lf 10872832132) (lf 10872832132)) (node (lf 123705863954589) (lf 123157382692916) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 68725718556749)) (node (node (lf 1187857) (lf 3326235) (lf 1187857) (lf 1187857)) (lf 12282290339) (lf 112713432342661) (lf 59930162274341)) (node (node (lf 117110136316053) (lf 3375433) (lf 117110136316053) (lf 117110136316053)) (lf 7449468967) (lf 15906480325) (lf 59930162339885)) (node (node (lf 102814874558611) (lf 3309935) (lf 102814874558611) (lf 102814874558611)) (lf 11363464596172608667668) (lf 103367511405016791359471638) (lf 811091))) (node (node (node (lf 11074117765) (lf 3260675) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624741008) (lf 131954281152576) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808194401697964) (lf 12913153249393756520478)) (node (node (lf 11879587985) (lf 3227943) (lf 11879587985) (lf 11879587985)) (lf 11812520072) (lf 14362935495) (lf 129757741613220)) (node (node (lf 47832447049751) (lf 3277139) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446957) (lf 132506252353741) (lf 132507057627309)) (node (node (lf 85835946946058649289785356) (lf 3219847) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 93696104703966975552176150) (lf 53332287348809) (lf 7986667575))) (node (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (node (lf 29140078338083) (lf 1835104) (lf 29140078338083) (lf 29140078338083)) (lf 17114292399) (lf 1843297)) (node (node (lf 12013723795) (lf 3424565) (lf 12013723795) (lf 12013723795)) (lf 837765199746654370) (lf 119310502125765) (lf 127008761233574)) (node (node (lf 963870386419851410) (lf 3244381) (lf 963870386419851410) (lf 963870386419851410)) (lf 16174817457) (lf 12470404365078758055954) (lf 13503584176538450182190)) (node (node (lf 6375596059) (lf 3211649) (lf 6375596059) (lf 6375596059)) (lf 11585104750433446281258) (lf 119311307448473) (lf 16980598971))) (node (node (node (lf 112709673787525) (lf 3424531) (lf 112709673787525) (lf 112709673787525)) (lf 15369347237) (lf 106115489988768) (lf 6913040483)) (node (node (lf 46732801155093) (lf 3506491) (lf 46732801155093) (lf 46732801155093)) (lf 90673421238057828838834188) (lf 1925325) (lf 16040943787)) (node (node (lf 7969714099905612644488) (lf 3457381) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170899) (lf 119311307530437) (lf 111225344864161882050265136)) (node (node (lf 53328528793629) (lf 138548935098396) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860061) (lf 14967070931) (lf 16980476092)))) (node (node (node (node (lf 2483101701) (lf 7584096321) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 138550545711156) (lf 88521223381137) (lf 88521223381137)) (lf 139100906021021) (lf 105181121531399715726983244)) (node (node (lf 3288473609) (lf 3490077) (lf 3288473609) (lf 3288473609)) (lf 15503646887) (lf 125908377247941) (lf 13134550210374361710628)) (node (node (lf 117110136283269) (lf 3490121) (lf 117110136283269) (lf 117110136283269)) (lf 1450159) (lf 1712209) (lf 110016824881924623630434348)) (node (node (lf 120409073868947) (lf 3457393) (lf 120409073868947) (lf 120409073868947)) (lf 103366241173668) (lf 122610110881943) (lf 2056419))) (node (node (node (lf 13221798021) (lf 3326211) (lf 13221798021) (lf 13221798021)) (node (lf 6644097059) (lf 116561655005256) (lf 6644097059) (lf 6644097059)) (lf 12953542839) (lf 140202833862875)) (node (node (lf 1204243) (lf 3195179) (lf 1204243) (lf 1204243)) (lf 58827026571307) (lf 40136939708425) (lf 57731273252903)) (node (node (lf 87421443301523) (lf 3424597) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783085) (lf 123709085524113) (lf 139104127393965)) (node (node (lf 103914654638235) (lf 3416479) (lf 103914654638235) (lf 103914654638235)) (lf 12282388631) (lf 53332287332377) (lf 8389615723))) (node (node (node (lf 13490069641) (lf 3244301) (lf 13490069641) (lf 13490069641)) (node (lf 55528894341157) (lf 131956831289446) (lf 55528894341157) (lf 55528894341157)) (lf 864793395251757214) (lf 6510321753)) (node (node (lf 1220629) (lf 3359031) (lf 1220629) (lf 1220629)) (lf 1417261) (lf 119310502109321) (lf 57731273498697)) (node (node (lf 84628054144109948558278664) (lf 3277151) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3691421747) (lf 14698602707) (lf 140203907735783)) (node (node (lf 10805829783) (lf 102264782405656) (lf 10805829783) (lf 10805829783)) (lf 12685107355) (lf 977398781112287384) (lf 16846250171))) (node (node (node (lf 112710479093893) (lf 3227927) (lf 112710479093893) (lf 112710479093893)) (lf 99517413499013) (lf 42336097181701) (lf 6913024035)) (node (node (lf 46732801122309) (lf 3408193) (lf 46732801122309) (lf 46732801122309)) (lf 103915460010125) (lf 5436448837) (lf 62129722712165)) (node (node (lf 972865490711117960) (lf 3408231) (lf 972865490711117960) (lf 972865490711117960)) (lf 12550824099) (lf 118761551708356) (lf 132507124990160)) (node (node (lf 35736342732825) (lf 105564659515436) (lf 35736342732825) (lf 35736342732825)) (lf 35738221912093) (lf 16846119067) (lf 8523735135)))) (node (node (node (node (lf 2483200005) (lf 1729451533659799616) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938193) (lf 105565599039546) (lf 123705863938193) (lf 123705863938193)) (lf 106115557073053) (lf 53332690034775)) (node (node (lf 82209907429036952849055752) (lf 3522847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879637157) (lf 954875284611965060) (lf 130307497681061)) (node (node (lf 7822230220957683957892) (lf 3260747) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 53331750395921) (lf 139104127639781)) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (lf 103366241058964) (lf 999917878962176150) (lf 1859763))) (node (node (node (lf 40133315338245) (lf 3424517) (lf 40133315338245) (lf 40133315338245)) (node (lf 11476967587) (lf 1638472) (lf 11476967587) (lf 11476967587)) (lf 12953510063) (lf 140202833862815)) (node (node (lf 5570224147) (lf 3391789) (lf 5570224147) (lf 5570224147)) (lf 58827831894059) (lf 57729259970569) (lf 108203214782563847118798886)) (node (node (lf 118208171548823) (lf 3359063) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607919) (lf 1008921229187940496) (lf 1957999)) (node (node (lf 720662262378037388) (lf 3539325) (lf 720662262378037388) (lf 720662262378037388)) (lf 35737953558581) (lf 123709622509781) (lf 8523833435))) (node (node (node (lf 24740152582149) (lf 3260687) (lf 24740152582149) (lf 24740152582149)) (node (lf 11611185315) (lf 2080894) (lf 11611185315) (lf 11611185315)) (lf 1144019870683611294) (lf 123710025113761)) (node (node (lf 29139004465171) (lf 3506487) (lf 29139004465171) (lf 29139004465171)) (lf 24741897609229) (lf 972888033719779464) (lf 7449976939)) (node (node (lf 84628054252200188107194376) (lf 3440993) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959873587) (lf 1744981) (lf 140203773452463)) (node (node (lf 1302683) (lf 131951596797976) (lf 1302683) (lf 1302683)) (lf 35738222026797) (lf 6376104027) (lf 68727732019293))) (node (node (node (lf 918828892453707908) (lf 3408153) (lf 918828892453707908) (lf 918828892453707908)) (lf 8412526040113556504708) (lf 55531042086981) (lf 15369789603)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (lf 8707709976289488486564) (lf 5167947789) (lf 68726792478765)) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (lf 31339638579237) (lf 118761551593620) (lf 132506990543024)) (node (node (lf 53330676293661) (lf 125355869110316) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810925) (lf 51133398294557) (lf 17114816735))))) (node (node (node (node (node (lf 1204357) (lf 8523849793) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 105565196386356) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187741) (lf 68725987057741)) (node (node (lf 1433745) (lf 3195163) (lf 1433745) (lf 1433745)) (lf 1324087980348203042) (lf 11953940565911115702276) (lf 1876069)) (node (node (lf 117108525703317) (lf 3211591) (lf 117108525703317) (lf 117108525703317)) (lf 3288719403) (lf 14027432133) (lf 62129722466349)) (node (node (lf 87421711769747) (lf 3309933) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608782356) (lf 103367511432038939215151174) (lf 1007715))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454609) (lf 116561118134336) (lf 123708011454609) (lf 123708011454609)) (lf 139100905971869) (lf 69825364451415)) (node (node (lf 10805715081) (lf 3178789) (lf 10805715081) (lf 10805715081)) (lf 11812520100) (lf 179226167279687) (lf 1062975421309026468)) (node (node (lf 47830836387863) (lf 3211601) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622125) (lf 12396644407632368042000) (lf 132507057823917)) (node (node (lf 51131384569883) (lf 3252619) (lf 51131384569883) (lf 51131384569883)) (lf 11437233557518980268054) (lf 53332287348821) (lf 8523800631))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (node (lf 15235080355) (lf 1736788) (lf 15235080355) (lf 15235080355)) (lf 12550856879) (lf 1008928926708973726)) (node (node (lf 12013707411) (lf 3178801) (lf 12013707411) (lf 12013707411)) (lf 96218878664867) (lf 99135754527527676485877768) (lf 131407143297191)) (node (node (lf 819742003801809042) (lf 3539287) (lf 819742003801809042) (lf 819742003801809042)) (lf 132504104607917) (lf 5704933395) (lf 69826438291503)) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 119311441666201) (lf 17114833147))) (node (node (node (lf 9887797121270329483268) (lf 3490065) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125906229436579) (lf 11806208974138999439392) (lf 1013431976446263456)) (node (node (lf 46731190542357) (lf 3391803) (lf 46731190542357) (lf 46731190542357)) (lf 59926403915789) (lf 876635) (lf 16040960235)) (node (node (lf 88520954912905) (lf 3375461) (lf 88520954912905) (lf 88520954912905)) (lf 12282405043) (lf 12544182333624451366932) (lf 7584211053)) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 6376087579) (lf 139105000063164)))) (node (node (node (node (lf 1089541) (lf 8389533793) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 125356405981236) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021045) (lf 51132995575837)) (node (node (lf 1140957193) (lf 3391773) (lf 1140957193) (lf 1140957193)) (lf 15503515811) (lf 125908377215173) (lf 13134568226422340206660)) (node (node (lf 99516339626117) (lf 3408201) (lf 99516339626117) (lf 99516339626117)) (lf 11142328842871013457958) (lf 13758931085) (lf 68726792233005)) (node (node (lf 120407060603027) (lf 3342703) (lf 120407060603027) (lf 120407060603027)) (lf 103915996995733) (lf 103367511432038939215052822) (lf 811059))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 1572928) (lf 1335331) (lf 1335331)) (lf 9298023808194401697948) (lf 12913288357932669026334)) (node (node (lf 14027071633) (lf 3260711) (lf 14027071633) (lf 14027071633)) (lf 11812503688) (lf 15436677319) (lf 1892455)) (node (node (lf 10256632915856673923090) (lf 3342675) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 62125695672337) (lf 123709085556881) (lf 139104127590605)) (node (node (lf 85837127663781805736280084) (lf 3277179) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11437512781245968597014) (lf 53332287348761) (lf 13798732086115580952630))) (node (node (node (lf 13490004101) (lf 3178761) (lf 13490004101) (lf 13490004101)) (node (lf 55528357404707) (lf 126459138850916) (lf 55528357404707) (lf 55528357404707)) (lf 17114292383) (lf 53332690051105)) (node (node (lf 14161207443) (lf 3473717) (lf 14161207443) (lf 14161207443)) (lf 1053937981860438178) (lf 119311039013063) (lf 130857387475110)) (node (node (lf 1253401) (lf 3277149) (lf 1253401) (lf 1253401)) (lf 16174686353) (lf 14430150867) (lf 132507192090855)) (node (node (lf 6375596055) (lf 3244417) (lf 6375596055) (lf 6375596055)) (lf 11585104750433446281242) (lf 123709622395033) (lf 17114816747))) (node (node (node (lf 95118293082253) (lf 3522835) (lf 95118293082253) (lf 95118293082253)) (lf 12148056197) (lf 1613893) (lf 7181475939)) (node (node (lf 29139004465157) (lf 3522875) (lf 29139004465157) (lf 29139004465157)) (lf 90673421238059478307602444) (lf 1925339) (lf 16846250155)) (node (node (lf 972865490711134356) (lf 3506533) (lf 972865490711134356) (lf 972865490711134356)) (lf 12550856883) (lf 119311307530389) (lf 132507192107217)) (node (node (lf 35736342749209) (lf 139648446742556) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 16846151899) (lf 2089087)))) (node (node (node (node (lf 4630585349) (lf 1729451534465237088) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893785) (lf 139650057355316) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138605) (lf 105180088500219139439820828)) (node (node (lf 5435957257) (lf 3522845) (lf 5435957257) (lf 5435957257)) (lf 127005338427555) (lf 117111747289221) (lf 13134568224772871192612)) (node (node (lf 6641530511650192507012) (lf 3162443) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040468655) (lf 53331750395977) (lf 132507057873125)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366241173652) (lf 119311441649815) (lf 2056403))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6644129827) (lf 123158724870216) (lf 6644129827) (lf 6644129827)) (lf 12953542831) (lf 123710025195679)) (node (node (lf 1543675923) (lf 3260715) (lf 1543675923) (lf 1543675923)) (lf 32438613270563) (lf 48933166964745) (lf 61029808365607)) (node (node (lf 100615582834835) (lf 3473749) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849709) (lf 132505178546321) (lf 8855504637150434525356)) (node (node (lf 103914386186381) (lf 3441021) (lf 103914386186381) (lf 103914386186381)) (lf 100617327796375) (lf 48933972287513) (lf 8389615707))) (node (node (node (lf 13490135177) (lf 3162383) (lf 13490135177) (lf 13490135177)) (node (lf 55528357404677) (lf 1884262) (lf 55528357404677) (lf 55528357404677)) (lf 1144019870952112302) (lf 6510321697)) (node (node (lf 15944596496403) (lf 3408183) (lf 15944596496403) (lf 15944596496403)) (lf 26941055131685) (lf 972891882211819716) (lf 62129454243913)) (node (node (lf 84628054252200188107210772) (lf 3318163) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3959857203) (lf 14430134419) (lf 132507192058031)) (node (node (lf 1319071) (lf 105563317338136) (lf 1319071) (lf 1319071)) (lf 9224218816401005428890) (lf 1008925627905540248) (lf 16846119099))) (node (node (node (lf 112711552966797) (lf 3277079) (lf 112711552966797) (lf 112711552966797)) (lf 125906229502117) (lf 55531042054213) (lf 13060772241828668530722)) (node (node (lf 86321931657363) (lf 3440961) (lf 86321931657363) (lf 86321931657363)) (lf 130304812884133) (lf 6241787981) (lf 62129722712109)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 12550824083) (lf 118761551708308) (lf 132507124990128)) (node (node (lf 53328528777241) (lf 109962706092076) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311917) (lf 1126021967331868826) (lf 14093884496544902529118)))) (node (node (node (node (lf 4630683653) (lf 1729450434148171840) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454621) (lf 109963645616186) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472877) (lf 69825498701915)) (node (node (lf 9731940489) (lf 3178785) (lf 9731940489) (lf 9731940489)) (lf 11208532105) (lf 1026932878649892996) (lf 125909316706469)) (node (node (lf 1237015) (lf 3293515) (lf 1237015) (lf 1237015)) (lf 1433767) (lf 62128917192777) (lf 130307900350637)) (node (node (lf 18143888236557) (lf 3473779) (lf 18143888236557) (lf 18143888236557)) (lf 1499191) (lf 972895731106496662) (lf 1728691))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (node (lf 12013838499) (lf 138551887888456) (lf 12013838499) (lf 12013838499)) (lf 12953510047) (lf 140202699612375)) (node (node (lf 5570256915) (lf 3440941) (lf 5570256915) (lf 5570256915)) (lf 58827831861283) (lf 99135754527527676485877828) (lf 108203214755541699262988326)) (node (node (lf 118209782161559) (lf 3408215) (lf 118209782161559) (lf 118209782161559)) (lf 12953460909) (lf 1080978823225868432) (lf 62129856929895)) (node (node (lf 846764701413228692) (lf 3359103) (lf 846764701413228692) (lf 846764701413228692)) (lf 31339772813337) (lf 119311441764553) (lf 8523833403))) (node (node (node (lf 24740957921293) (lf 3293455) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148056227) (lf 139654889193596) (lf 12148056227) (lf 12148056227)) (lf 1144016572148727966) (lf 123709958062288)) (node (node (lf 46731190509587) (lf 3522871) (lf 46731190509587) (lf 46731190509587)) (lf 59926403964965) (lf 972891882211819656) (lf 7315742763)) (node (node (lf 88520954929301) (lf 3490145) (lf 88520954929301) (lf 88520954929301)) (lf 3691405347) (lf 51132995624981) (lf 1080995317913796782)) (node (node (lf 14966579355) (lf 1245208) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 6241869907) (lf 8389501021))) (node (node (node (lf 253969) (lf 3424537) (lf 253969) (lf 253969)) (lf 1368103) (lf 46734412128261) (lf 15772475619)) (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (lf 8707655931444491223180) (lf 7315628109) (lf 68727060930661)) (node (node (lf 32437673615379) (lf 3359083) (lf 32437673615379) (lf 32437673615379)) (lf 31339638579221) (lf 1761367) (lf 1007735)) (node (node (lf 35736342700049) (lf 131952938975276) (lf 35736342700049) (lf 35736342700049)) (lf 68723570810909) (lf 68725718605853) (lf 17114718431))))))
set_option maxRecDepth 524288 in
private def p2488056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118423388f311ea213441d8999111e22f446581b305de0e0c2f186f30dbe2c042748827122e24744558823105e0a244a58985111606141e383c90b0a19b43858aad13be28f458d82ab02e21acc30ac25f14d1161616a85850fbe1852388c53309bd185638888150c2916163798461033a184430289df055620642c288338b9e293240ccaed1411161615581710b0a2c1c359c42b0fda28522c2ca63141d160608f827f00fe020401d8afd07460e8400088af0262138c1d28095012600f404680150026005c0088039000627741c18aff1192233446788d1122e246448e891f109a20fc42188471046209c4178833133226fc44888bf12da24e44a58985139622ac44588b903660bbc14484e70dbe06141e485810cda2c2438586950f261acc2c287f71031160613f811f0b02277c16a819d14961d9438286150c9a28f45898b1b8b9a291a589c2ad02e62c4c1a9808904552c4e19c8b0f841e022a525c7df0e2128ae2998668903703ec00645818c2218142a185670f26160435b87f71035277608f827f00fe020401d8afd07460e8400088af0262138c2bf8177012a024c01e80150026005c0088039000628ac2f18b01104e22ac14486af14962c3c58489dd148b2c4c5228a25146a28ec1a6810d054a29c41b68b198aa6034a584c66d0e061b4c1778b090d252c3e4ef8b0f162328245078a0b0962123c2e684dc94970204001811f04fe01fc01d8afd07460e8400088af0262138c01c8011002e004c00a803d0126025451585e31602209c4558289139a18443028a4b0cda2c34381881e961b0bbc34b8b09917e25ae4d4896a9497277c5258a09141b281c4948a0c949722ec5128a3f1472106c13883950f321fa245dcb07149622ec2e78172945715fc0d98891112620fc421893511820bbc3798b1514561c2c38189dd162629145128a35147e106c57087990fcd29165818a2716222912515c6f316121c144ef89e11412283c505848f0b9a1a8c26e8679096127865868a25146a28fc51c841b021a09c41ce48bb9456089452544e3812a024c01e803b011a020403f80150026004401c800f0006000427184e511760fa40c282c51116262c45b48bb963220ec47a846711760e0c466883f112222fc4f04b19911e22f44f0c1b309fe0bba45dc4f316320bbc4608843112606cc304860f0c262c743438b1f0eca22ec4f089d913ae274c51bc41b0fd21e6457048bb946e2c6c45d4b1f963e27764eb8b1113b92c7e5898a37948228dc51a849f0b9604342be4a419606290451389298b9e24a258ecb090eca277c45d8b0d1637282c5038a0d0b9a24a611281729177289451b8a350a7e172c1128668915f01fc040803b15fa0e841d1809501260054009801100060004438887310ee208c413882f110e22d448c8929115e0a2457f84e7030a2c041e483e900fe020401d8afd074209fc04a8093002a004c0088039117606cc44788931076210c47a88c108ce0bbc58cc70d0e0e2c4c5838a52962f0d343bb4b0996122c3c5894b158a8615a2589ca0714222c461a682ac961f2c345838a38961b2c0c5838a42960704342e681709177272c03f808100762bf41d083a3074a025c04a8093002a004400084ff0c12183c30982ef117622f4426883b133226fc47a899308ce2c0c2a68585161a1fdc3a0881e961b272c40d4b0b8b8e2922584c9db13a62c1e13882aa960b0d343bd4b038f261adc358876d103d139e273817d05892c0648c888700fe00040c282b909d12bfe1fd8383119a20fc44888bf03660bbc27f85e30dbe13a257ec003000204bc143887715f7262c4574af982ae2bde46a89c110f52bd604184e910b22bce4d6891895e30eec0f0814895df1e6c2b686a895db09c451c495f92c2257a575c54f0b3d2ba61b68101072d2b9e080800c92ef26a44bb48df9096237a572c177079d2b8e4e089be95c30e541cb810114e12b7e3e687a095bb19e43654adb86da0dac0064ad983b6032c0a34ad78a9e167246cc9a911b125064d4894091a7212c4694ad58a9e166a569c8cb15a326d443e4acf954e2342566c0fb0aa615da564c6a915921a92565c24b055d2b26286849c958f088c0454ac593321e4a561c083008a215c4d5884e90c3044c1cd4837810620dc4304ac187fa2afe12a8384957b090c14d4abb84fe0aa255cc213044e022a55bc6f30fc12ad6237856695671c9c13b86a495630c943be4a85950a1592557c34f00a20ab2556c5430f252aae1ab87e1070e2aa653d89b6954f211c49c430186ae0e1a11ec303060208f416949b3936a26ca552c27107312a8e29c8664954315643d04a9f92ce2a764e08972953723cc54cc9c111a92a5e1a782af01561df254ac2410d092a4e0d981af00c205ec0bc8855800a020c41289ad10b1019e0d981af00ce05ec42a882b800a20a6415882895231a44547c8cf151b265c4b64a8b86aa0e1a47dc84b11f52a2608f83aa950f1104225842a950b23d4541c9b512652a06042808708a929fe00284e91052269c48d4a7d88361f9a53dc83f119929e629c834f0ef520d60028837106929de05582a894eb26d446548c786861dda198c0830662215c4d588c694e70874106808a94e3097c537c26f001929b614a82ac94d70e541cb826f14d303e40064a67891e15d2532c395072e298e07c810904be0032530c3bd1425) (ReplayFast.packedGroup 6 0xcfc45d82ae834f069c01e8a3c834f28040d38a2e93f70c544f0c1d70115139e44383fb012a024c03f80150026005c008800113ee178c30784e6834f00e408f800f0022005c0098015011a024c04a8177034e278434389d7067224a45268a1307f627e458d8b0f02e5278601c811f001e004400b8013002a0234049809502ee069c4f044e789ce0614174835711820e2c42188ce93c3294c4948a1307f629344f089f98c0a27de0d98891107e233449a838b0f2215a24f0cb1b02e6083c523808b10320ce40068261055d069e0d38a00912f24ec0d986e39096225a0d3c1a70dc6294a4eec9971181276e24783a30d5125a619c808a91ab0f6453248bf936a25a227fc003012a024c01d807f002a004c008800107f60e3446488cd109a20fc46a8891117e06cc17782e90bc613fc36f84e909ce2474413882f10e6222c0978131030a1eb44e849d7855e0ab411d827c93ab097c1ca49d186ba0ea2040c4010e16184404082ee8dc72b6c37189d104be29c453580f907b2274e0b880d30b4a173c2a086938ace293449a86050d25274656d82ab055e0e641ca80f907b200341478a2f069a29645848a56834f09c440d86a50de6069c20082ef1182210c44981b30c22182c52041a7960e09c4157831313a20d4c0d38a5b06d6106c1ca49d1869a1c8c51849cb8aa215da4a5c4df09ba141c250481b8f361e7433e800d01f2034a359c3ff0c1606ca1d1c79b0cfa206c2bc42c18a86159a040c1b31182265c4494003800601fc040803b15fa0e841d1827f023e0254049808d002a004c0088039001e0b043598013002a024c04a807f010200ec57e83a3074217ac13f8039129526fe2278a5c930b18e42ce494b855622ec50046b3801e00e40088013002a023401d8093012a047c13f807f01022bf41d183a100060b0435989d113ae0cfc15648b387fe18443f046b38072004400b8013002a023401d803d0126047c13f807f01022bf41d0800f012a0e8c00182c10d660e244688847127222cc51e48cb8a66138445ec4a1116b14343be48b385560ab441d89f504ba0ccc006808b1166206451348b3916616942e7856b0c0a28a2459c1d702e520ee19f8a00870721cc162c9ad110d0b0616082c507ea119c17488f5136a22f2160c3fb07060ba416088cc858b0b144ef471582022c62162c2c51425138e20d8396858b0b1415542e186da03e41cb42c5855a097c51781a78672069c00642c1935222fa0d3c0f90116083c0b540038076277c04082c505c201fc01d8afd07420e8c08f8095012600f400a80130072003c0d380030bd60b043ef8a09146a043413483c995b60e62160c2c113ed000e04084e304fe00f400a8013002e00e4007800307920e24467884312da1a5434b86df058622d441388ab05121b4c1568715067e0d0c516471593ea0d344ff43c991660b041e4833f054a09a412e88af14150f265038b03144d0b064f88b0313f1069e04082c505c2138c03f803b15fa0e841d1827f002a004c00b803900061c541c486b3034e1a5434b86df058622d441388ab05120aac36982ad140209a41e441a7858a01fc040803b15fa0e8404a80930026005c001800112d225b441d884311ea24dc23383df034e0b042b488b50a86209c43981309167289450489f70fbb0cfc13482a48e2b0204271807f00762bf41d183a5002a004c00b80030002232446788d1109a210c423899912da24e434a86970dbe0b0c45988b51046209c4c28873115604c41448543155a1b4c2b487dd0c1e1c52271c0030cda19bc14482c309c622aa359ca010d6622ee1348a128d670a9419f8a2e8d2720fc44881b28b031cc43f342e180260054049809500fe020401d8afd07460e8417085eb058a09fc01c858113a2276c34989d68b03004c00a8093012a01fc040803b15fa0e8c1d082e10bd60b1413f811f007a00e400785810d6517ae1f885eb070622de53a88f48d671acc15588b704da098445789f89033173440c48b793fa290c12e88af8b9a003440cc0fb02e1160617082c500fe020401d8afd07420e8c13f8095012600f400a801300720e2446588d11076211c47a89390bd61604359ca25147227dc349c33f04da0a922f5c3f108cd160608f808d0026005c01c858114a609b44fa82ad0672022c10781730b4a173c2b5860513f5160601c82aa89c726b445a42e1858a09fc01c82e105550f261a18a1085c30b84507826d13e10b86583826913f90b1603f808100762bf41d083a3074a09fc08f803d0072000c00088af026215fc27183c907b210041fd83f507d2069c17084e7104e22ac14486af0b021acc16289d913a627541b48ae0858b19b413f8177012e025401e808100fe005400b80390006000452286d30d26259c4b4884d107626644c9876d0e7e0b1445b882f111606142f485eb0f251f7e50986e39606291a359c9df13c22c422c0c097012600f401d808100fe0054009801700722c544988933126e213441d88431332256c4b685810cda1a5a2c0cafd07460e9413f858113bd139e0408003116a139c58045818b02282440c8a1f0b0b0da41ca4581823e160445d8a0c8b03150c00180010b4e196430e8185111620bc45b82c50ce61b8c3c943c9823e09fc03f808100762bf41d183a1000222bc09884e305aa0e940ce8095012600f400a8013002200e400780030b02)) (q (ReplayFast.packedGroup 6 0x2cbe0858578965b013424884dc965712242ba4b2986a20cf404549178a6e022a411c823122e13a2593c35707b60e12592c3ab075204ac1428b2385062152590c9ad10492c7e0ee819694c71fb43f487190e52298a58ec4ab13b61e6c3664b158a86162a589c4c5012e12fa588c0ed0b6e0e1c3c88566961309fc14a8a570cda1e8c35e4a658f7e0f3251dca8f070928e63ac833b0ef528d64db8935935224d2506c7a7075527de2238449011524e618f82ac9253123c351403b8956168a001c03b0006277a46ac67d0d49225648c84e8908f211c44a48cd87b6119a448c44d089e022a443c25d0549213642688e5079d20fe16483d6904f153c2bb47df886e2832231c1d307ae0a2e0eb89f680270ccc04540038006047c049803d011a004c00b80110072003c2318a65147a047c4f5837b0fbe2b6c46a81ad112220fc49a882702e605c407c81d714e20034045828b0555209e2d285cf0ad618145264463807a28f40078039002e004c00a808d007a23340ce8929023e118a30ac4150fd1118e509819d104e221c526880d146a29742e68b1b0c2a24e442388d11472118c51d4a39871a0e2c1de835714712336001811f012600f404680150026005c0088039147a27ac50988cd07b20f941ff8b039442296c4fcc7cd0fd123364f581ad112220fc46689eb142627e41c5817306aa0d5c50d8a2103ae111c0454b01884e2bfe3e387e895fb1e6c2bb40038076000c4ef407f81fa0e5a001c07f0006047c01c800f13d62996082816b042e08645178a4d15b629942138aed9026296a534c7c914c71f2c2784a558f8e294621087e8949f14cc2e7866894970fbc1ed89f280ff000c01e803b011a00e4007807f13be24a608f8a3d13d628bc10b892902d6293407b800d149629641a68a409497290c522c80914b9290e221844501152906156823b055d01fe01e807f14792826567856680ff00ec4ef8003023e023401c800f141201fc2e68a3513d501fe5048003023e023400a8013002e00e4007807f147528fe16482fc947727ac5098a47146a173c30a8a4d127220344238a5d11a20e341c483db06aa28e6510844b143528d60b8817301ee0824006808b0516289e19d82ac943f0d0c508c26d055d2826001811f0072221e4f58a59102a2934413c5cf043205ca0c0cacf071501fe001803b00fe005400980170002284c530812f10e6209c4438183030217a42f1835707b60e2c4688961148e24e42b449f78636022a4b9c6790d45252639886a49197098c27f488f936a223a001c03b0006277a460c72b0fd922be39186a490e30d0c395877c9087197c33481d904511b761348343055d16ee28687e489ff10941ca4003807a000c51e44e78e4602020d3c7310fc902063e387e4800700e40088017002600540498081034e0fc44fc8461033a047c04681730006075c1154003801e00e408f8003115e004400b8013002a024c04081a707e227e40b988c106f60234108808b144e0c544eb40038072004400b8013002a024c04081a707e227e408f808d02e6139c001826d05560abc189808b042213fc523400389ce047c01c8011002e004c00a80930102069c1f889f902e20dec007819d023a002c0b98003007a00ec046807f0002252c2518a090c9a08440458333055a232c14984b10afe04c443888731046209c4a48887123216ec508809300fe00540098017002200044fb85e30c1e061427483570716232446788d1109a210c423897312da24e42b387830f1a287c34b86f50dba1b0c52a4a1f94a2293c39f86c294130fc44fc817106f6067408e800b09fe2842273c011002e004c00a80930102069c1f889f9007601fc0008a0909ce2802504c37b001e067408f803902e204740058a1093f3173c58d84ff93f22932273c4ff077a139c50f812e9213262c48449db8956167a4e9caa70acd23062e6848f13b6098400680fb112f154c2bc4893953e1afa349c211103518562d282c1161502060d3800302ee047c01e8015002e00e400780810c2a282456d8269072a0abc2128343147e204451d4615942609a415582af0686296430a86930b9e206e40a8a4c8d27294c5818171129603e4251800d051a0a3c50d8a570f5619b436986bf153e1a5230acadb10360e5417986a4810300f451e800f0072004400b80130126047c0bb81a7010228041fa8a130fbe2b6c53880f913a5020600780390022005c009808d007a024c08f8177034e18542308095007601fc00a800105560c4c1a988930d0e280450987df07ea020456d8b0314b60e641ca80f9081e0034510828f02fa295c3368b0d0e1a1bec2748919104e21cc098857f0a8612c44a585a50b9e1a4a449ca0114a6284c3ef83f510361a94379872305de296c46086111086224c0d94615947a0abc156823b140222bc1fa8615146a275c51c85a50b9e2c2c52685430c0a225c2b34a39855e298c0b84a35855e09c450946159636282c30a8170834f00ec0d389de945b265c4dc41a7834e28ba514c48f0d51289e12e8333144b0a2c1544a0f851a0dc41dd41a7807a069c51e48bb951e1a520d3c039034e024c04680150026005c008800f141e22ea50fc9ad10e5283e08f833f055e0ab412e8a0f142322bc5234a0f925229344fc83e514420c7c506c439011522ee01c88bb034d27fe4b68997126d27f64078a5a9177) (ReplayFast.packedGroup 6 0xd6c415498b8a1a15ea4c1c049016526063378ac492ff19c4562497986ea0f5a4b2c17502d617040a649618f3e15ea4abc355075525161aa83a8914f2f5441588a712361c2412d492f8f562eaa496c7ad1889242e3e58b2c91e300cc5ac488d91e2223243cc8f110f113a64ab84e88107255c041400592ae0012482c957121520b64c5882c9203262c48247af934e1eba33bc9a70ced15364d3854c915b269c45648a9934e22a243ac9a710e922564d68894904b26b441248fd935a2402424c9ab109122164d58884847323f411c41d191fa0742060c8fd0181008e47e8022918723f446148a593522292431c9a910c520f64d4883c922326a448848a3936a228a435c9b510d5217e4da885e91cf26d4473486792c2219a42bc96110ad20e64b08838925725844a2491592c22452437c99710dd216e4cb885a9083265c4204925932e2652491c99712f1244e4cb891291432704450430f93820c3a436c9c110d921964e088648f8b26bc3e247af934a1eba3c9c99f0f25247e4d08792918b268c3c948a5933a1e4a451c99b0f251b964c086e4914325fc372489d93061b9233bc9650ced1536495854c913724bc2a64899925a1532282c9230a0921be492850489d3247c274430f918a0c3a11cc8a5047121b6450823890d7228c11c41d1913a0742434c89903a1219e44d81d0818321bc060486590d20302431c86d0181217e43580c0813b218c04e485b90ca027242bc8670139020e42f80829093215c041484590b6020a011c849004520f641e8022908321040114839908a008a418c839004500164188004905b20b40024bab88e22eaa592c7a916492a4e1f48a92988b16ac62248cd877a2332596c5510bed2c1e2e68b2c941b0d745064abd80ae2c1a465c36b11951bb618c8abc863b0c743764c4b8a6a022a624c6390cc5311e25586c8988b150c094858a988712ac5d6485d90ba020a590c005164221ca620c62d15e713a45798950904b20940024c3f80920a92477c8fd11dd30f61e788c911cb270447249fb815a27ea009c341002530ee33e824898731e543654c378f1e1a42410c00504b620844d588a6986b18e4619c5330b86197a562c9c115890cde1a48337011520a609a855901a511660c180051052222222bc4590112115a48cc4e90e9224644d689889863012c0b94c2f97360e1a616c6f3183930ae09f85a098531c9c3564c27848e309612287a0984701440b54c2193820ac447283cc983f18ac3138af4983b1d543bb4c1b8106215c4d5889e98331c9c13686ac982f04f431d85a090bb262c42e4c1584960aa2609c72d0ef130463aa877a981f03cc5e34c0d80aa02ca605c7510e361de2604c1390b391a9e13686790d4d301e23780d50ad1301615c83cc9807150c2b24c0180521aa25ffc05702e925a623681e112d12ff621f843d01152fee1a5896897f31144229808a97ef04fc0b94bf580a202ca5f1cbe30d2d2fce38b8bf18cf61a925f7c5430b192fb601482a497d70a4c3ae86ca96a7013c5a94be98f0a1e0c5e34be78eaa20025f2c679179d2f8e23784e08ddb1bb41674be184e61a925efc25d05920bea5eec2c904912f6e1a78bd980aa0ab25ebc35707ce0e2a30ec5490c3a161a5eac9ab10420012481c9a712052f4e094815897a3015c1564bcf8eaa1b225e6c6810f412f2e39487e49793029c012816700b12f1e1c38acf0ac92f162bd857d0a9e175a5e1c0e51775248649084e897830e1c5698152977f16d40768bba977b0da4205839a977705745dccad3070d2ede1ab83db070d2ed61aa83ac97670d5c5cc49e187760c7c4f04bb187321e7c2bc4baf8a8616a423b856713fe1a3a5d6c05709b92eae36b847917521afc35d82830e7e29fa5d4c6730cea29fa5d3c6030ac92a6e1e0835d08ce2a6c5cc4ba58f1215925d1c35516a92e86092812110a92e7e1aa838886030f9c1804b9d87860e32556c47715592e6e3c88564946b1f8451a8564973304a43d683aa945b129435f496d851a2bc219ac345066a022a441ca2d12d921fe4d4887e9097212c441485990b2020a5cbcad302b92e562528b938cda1aea5c8ca8f07152e3e3cb86690a0e15d20efc1df03352e3618882d0971714243f64b8984e20e525c3c7c714b92e1612583989237246c2744ad18df629fa499cad112652ab6336868e933319b42a187a90ace2ab449889c113312e0e09f859e8c9f193c0ab4b8188ee1b6434c4b7f8b6a08040ab4b6381962d8a5bec0f316eb18145ba4b7b8e061a425bcc6950f1a159a5bac5b316e92dde23b82c096eb11dc2b54b7384da1a925b8c14307752dbe076856696db10a43f64b6b84aa28ec3474b69869a1df25b3c4950d5524764a7882f89d220bc48e4b658632090c1694b6383b6066a440c96111012d863ca87e496bf124c3544b358cf22cd25aecb4704e60aac35286a90a1a00a424e4ac784222b1a5adc13f07752d662b8849c96af03b41c6493d938224f25aac3fd07091616201858496a709cc1554b5183b202b40454b4f892a15d25a6c5510af52d2e20d87e8969319e45144b4784e612643544b458f961f925a1c63910012d06319865e967f1f1c33c875b0e3a1b2c37886a5051e0a4c21d826d05992cf63a7867f0d912cee31985550b352ce609d808a966f15442ba4b3584c21a92599c33b01152cc638b867b0d45))) (q (q (ReplayFast.packedGroup 6 0x2d526e1c71d19513706394871909e136fe18d831f049132de3e88cb69b7b0fa41e74dbb8ab203142fb4a2b8b9228aa6dcc42310c136de2b38db58f1a1a3a65fc66f197d36ce1a58bfc9b6304dc40c4daf827e17045754dad97aa23fc2414dab827605ca6d4c17503aa05c26d3c295055a05d40b881d51665369602b84de9b470944415420b8436082a6d0c74f0cfe311a6cfc34d054d36763a78d9b8cfe1b2a105c20b01152dce33c872716e5245e6088d95122d34ee38c8d3a9b33085c2364d97802e121a6cac75503ca20026c9c18b0bed364628a877a9b1f1e1c3f04d8d80aa136a6c5c27f055536262d7815a9b0f021c02c4d8592a218ba6c1c1e3028d36062bb821f0aea19a40888507093d09e61a387270d461a943be82790a0e12726bfca99153a0eb435f811f0946167a6bec4790acd35e63d581290b6212946bc858d0f221e341d68d7b9a0a1afa6bcc7ab128e250c46f8923075a1e3c35f4d778c72166c2d0855703c2051a6bac3ad1ae71e442c64d7181b603ac4124d6f81ae20aa6b6c1070af931e63478c79097d35ae33c867d053535a6491893699db186c6764d67878603940fa8b971739359661b838499d30d9c6744d63891e1ab26b0c02500620aaa169c26b00e60c0c17d86eb05a5357e36b84a5098d2e4e36987a30e822e4a5cac7a50e822e526aec10d1761356e237868e8d1b231456288d3126226c41c585690d1a1f826acc67d0d521a94397849c95f32be44ab4d578b3e166c0f188538186051a27fc26909fd0196424885300c935560ba8d53818605326a8c5970d99353e2a185869a9b153c2ba4d4b8f1a1aea292c491165d146e292851a9a932a7435d4d478efa1dd418b87629a8b16ec01a849c97732ee40ab4d438f961fa26a0c4510ebd34fe5fe821b1a7b0d2c2364d3b8f921f9a69cc3ad15ee056269bc5430aca161c541893e9a6b03b44d04d338d1e34c64ff85629a5f09541c64d2d83b2192a695c1f50aca24ce49981569a532b144644c6f8b1631bc0ab4d2788362e22692c36b12d9348e0fb81569a4324ac4bd4ced99da200268fc6790d9934765c38cac9a371f243d04d198b9a15e268bc8a5136d2e9e2da8ba69a2b0fcc1f08a04974f0d5407683bf174e344e56783869a1708041e18bbe84870c64121402181d2342c0ae887d14ea2a0c1c4802116dd344612c83889a17005400b8d0a99c32e64670892c8487090c1674b33869e2cca687c03f10a934361f889a08ed311dc33685b70f5212945d782c1126224dc54e89130d761da425f4b1194ea2a0c5884d0b94120e22293c5270ed934260ea81469a0f14cc2704d059246236a681c5751a0315dc67fc033093d33f6296866899f703340a64c4b8cc619a431e8c4a99f30d9c1dd4cf78a92152c53f46298b1a163c2a5882b0c5133d609f8aea98270dc41b9800c8c53246c314884486bf0d7c1b088248a6323f44284349869214c46094cf3891e33bc3544cf18c722b52677c79b0af133b639e86ba99d70d1c20b846c99d310641cb4ce78d1e1e342b14ce58cfa2aca36fc3cd079e1b7c671c183111a2482665c4171995338649588dc99bf050c2ab89da858316ac1604cdd86ce0e6266dc5ab180533660bc81e9035d335e49a896b0d321a3c125878d073a03542b34cd58ab20db43d04cd3936e24d42b54cd1936e24d42b14ccf8cf22aca666c5470acd332e236834514853326018800c931326243a4430986122462663c66f0d1d33161ae81250755330e3c686be99831d443e78800997f246c338882a997318e465c49878d020a64365491d87c20f9c50347138e2613a44c342c5858a060a30bc91d0c2d32f61b6800c997719e43524cb98b86198a65bc5550f4132d6020815c991332242364cb383fe2112658c6390cc932be1b18ac4995b1c8c3f24cab8a5a1992654c72f09e1329e2998664994b028c2364ca386ae314a650c10f0019327e64b894e993b0d9c1cb497f9242208c41a88ff06c625fc2424c9b89f615aa64cc895192f159427c8566929f20bc4a78618992b20944554c9383de073c0ab4c918a8a17742b24c8f81da2eda590c5430a8e2c840994c8d9836081a645c275073931ee23b8c7b071531f620f8c7c991310fc594411b818a046a643c6f50cde1a42642c5450bf21592245c48b0d45320e3d28a489903109c3f44c7f85de0bac03282b91046214a63ec46d087e0cd263dc8d1154e2dba636cc6d0b3d31e645f890e98ef25c434a4c75823e0562639c6e70ebd31c61dd81e101860522637c93d10f531b60a286490b3531ae06787a098d30d9c1ca4c6788ee1a52290c5210a2e187a327c1290a8616d446488d1127a2204553892d0c9e1592632c2410f41318e0ee81e50bed318620f88c08c4b267c1c4461f8c3e189457a486d856e19d443648658a8e04844324c5f883e2cb262ec72909e1316e2a3856498b3179c0c14c578f820f3262ac10f01fa0032629c0ed070d31463818b8080ff0db403f4c4f823e283228dc51b15e931362ce8c458aaa13c25d5c2b914fd2d663cd859a965b1fa43f687c90f96270639a84f0936b0acc42a49af82b22bdc50649ad88f215aa4d5c8dd1256163242bc05f0a42215a4d4c7a70751269e3cb8576934b14e433449a38a721df24d0c35512ae0e1c4cfca7511ad26763eb85f6933719ec3d0499786ee0dd4006499586b2) (ReplayFast.packedGroup 6 0x20245178a59069a29b470080590aee029c08b842108d93b3e2ba80330aed3b364068a2e904f03544134cff8aea15dc2dd8cfe9d972a343474ec98cf237345a98e349a3702ac05882ac98db296c2ae8e511436292452b8a3d0b7e31b468d85749d8f16fc5334d518aaa39821c1cd51077504ce05d8183070604ca5e1c1f517853b16246852909ad3b0e3798ea714413b066e98dc7006614342dd8b8f022e06e43f64d1b9ba600cc66f84ab0912003459d84f106e21a0468d458187b20f6c1f78a2114021f342c04d258b6e28f2636ca571492286c7288a47147a12ac6928ad518da17bc3d085750aee3afe0198c129d7b21d40994d258d021e6c2df8d2513b52c0e1ec83f307b62c0a75dc3671a4d3ae620487e69d5f109c7574e5b894a396a75bc5a50ac5051e0a385a29d6b036407488349d6704a469a4eb1894a161a757c10519393ab62a9800c9d571e5c2d14ea9826e0eea753c4150fd92ef61348bbc9d4b103c1cb4ea384d20e724d4c35d13513a862e08ad499d3044c6744e9f823e168a449c66d094a224c5564e9d84e2367a74dc1f515352f7647388d68c2b1f3430a4ad384c2097439b4a3b87de0d541de87d59c62095451d43af86aa0ef41c243a7875e1e141d3418995a6055a03bc41100ee2f7c20880770faa06244fd81c096cf1e3c3c083a893ef2f54427497981da277a41fc28f17b91f560098bde84cb09943998b6688bb1c7c74d42f986aa2e6203bc2c9001220fc208837500ee01bc27887df11221a0c4bc87d503ba27dc22e8dbf06460be43784e9b8e6613c274ccad3071920fe20881910fae265c41f4e97883a07040378a4298b703b42b240db81b6316a74acb870fd13a4e3bd85090eed3a4618d82fa9b8b0fac12a8dc49d1f1c5c3a887789d03180c7404e8d83220702745c6030ad53a2619187789d0f0adc4154e8581062632741c46d06a2290a426c1771099385e3858e169d030ff438582551cfd25e63ea89789cff1ee45eb8aa90fc130262ab8c089cfb217443b81329cf7386c124831b08b5306e31c85c50cc5081660d820495ef2bdc1d54bdd86ea1a0412e8bdc9cf31e9c4ab4e778e5a1c6c2784e6b8c0a03cc2a185a7178d39860c8899c9c672e1c3f24d2b81ce34aa69ac3bf1a6934361de8d0c991f0f0c647436181b60d826e9c54f1ba5359e3d48e6a95f30efc57c4d0d8f4e3432312c3bf0c4935661de8e609a971ea46a54d258f3638ca5cac0091ab10b4e00482d296bb0fc46b34857801634923b4c6d70ed107ee0fd885696a72d4c5ae486d8da62e52432c36310d90d861b08864832b1f5c0ca4e3d868238f2556c6d51559376e3d38dda9ceb19e42454e738e4a122a231c08508c539c6391897293831c844e04e6f8b9e341a312c35501da18941d648c59732237c4624d2b8c2234aa736c66d0a8612942d484770d7e35a66b485669cd716a425285430cda1b5423b869512ce25bc49e8915154e16342628567023e00e406a81709cd32b144b34e67821209bc1cc4e6592ce1a52731cda9029939861ed89a09cbf123c2bc4e5d8e421f9a691c1290b5e348a72dc51f0dae12fa72cc08500a205340b94e5788f6096434a4bb98b622ee2087c07f13aa043c0064e558a0e14fa729c5390cbd3946523854f149133d633686d50d210b3e2d285b90b5a16cc4ef8a4919ea291a0cac19506ee002c27782cf07ad393e36b84a51a9724f454e8d4b0b19393614a8d1e9c970d2c6eb4e4980aa01242578e210019391e3988302987f0d2c61f4e4582220032721c255140139060768e3f88ee159a71ec26b187d38ee6d98dee9c733804153825d001937be14a8dee9c6f1f2438e87e69c6b02a402c82aa9c6715d42bb803301860032718c2550e06378a69fc4211a7d38be1a58049055d38b650983bf143538ae00480251ac200cc15786a9062619e414d4e2981ce2dd2713c681051e1b2a712c327111525b6005896c91430ae44504e2383ba116a710c5570286168a633c6d50cda319a516c6d50cda28b270fc3a10d7d3876239847b14fd386e0f083ba9c3311dc25286d50cda31e2673c6d519cd385e23b8ce690d70d7433687ab05060adc12786bf10d625d270ac58d1c2724ac48f4e118e7e0ae43724e0f8a8618440738a349c1b24ac4b74d7b8f5635ec1d84e0b8e0609545c88de29c13093c53f4ce78fc226dc49a896b19cd381e1fe8255071538165e78755095a164c4004e038aa629c43cf83989bf712646fd4497892e00da1a9c2a701520d4a5c2c69501aa2e12700c2a7004e0ab24b6c37112d937fe1a080491bfb09ac1574dfb968e04443cd857a9bf3154c061857a9987330c2c64df7894a12fa6fac7b9146937ce027849309b537c614a83ba83b7093441540cb8196076a6f7c2ad00aa2ff26f6c04f1bd709cc15749d586d62752087c10f1bd309bc1ce4de784e222ba6f2c50d09412b9e5738576859f0c6c1674de38cda1b4c3484de19506336a6efc4230739377637387629bb70d741d84dd980ae0aba6ebc055055d222e42e888b15ea060c3e083ce80eb040c03a81bc83b7076c0a44dd581d200fc0ae42bd92360af44224dd38b7a15da61bcc370715374601484a09b9f184466d40a9854e02a415549d981e603944ec4b7186e62dc26e6c2731b9709840064dc994ea26cc1c2878b0fc1371e2a785bd1a0537161ab87b9187a)) (q (ReplayFast.packedGroup 6 0xfc41ed89e682373c7c08d8a570f56286c09982f1888228ba099c11b14ae1eac50d8f390afe3c7c4138a4701da29342da877f0f0a3c8c6298be91192234430285f911ca22045bf844b14420f3c0e5813282373c7c4138a4701da29342da8f0505e2046c5f486030c0a3c0452d420b9e1e296a08dcf1f104e0bc40a7844307b20dec222843b14862fec51083e507c627ac500820b05a601bc74b811b03890bc678f8a4d104e291c2c08a5301da16d478287830f0a28bc10080211ce2286c1788d0b18a6234453d8881154e23dc5bf8ed9024a205451e846714b20c9404a8917060a2b0a178cf1f149a209c5238a2f1026296c100858114a603b42da8f050f061e141ec83f107de0f6c4f58a01144222441a082f1147a3b6449d88d310960e240ae824b00720aba178c891068220fc02a8dff055e00341bb818d07ae0bc43f64e718b02294c07685b51e0a1e0c3c28f2318a623445538ed9147a205452c8d951666114448b458181da16d478287830f0a16045178f0314b6180c7878bc68b0316d43c187851026296c2c08c5311a22a9c5b7846f1ce23d0e40a8a5895fb1c74355482795fa209c78f8f4194ae1eac79a4f3f8e4a13c279cca490f52295a5bdc2951c02304a57ecf39104e3c7c5268b7b0882053c1bd8f3d069a1d547498afd1cc21d541a68e930a9e200421d863f09e219fc6ce87a11c0a0a3c1bc80c70aed2bf62a785bf0956355c57e4f3d983a296a795c63f09e13c3e1f3843b144130764078a5896f7053c3c287c714a227ac07284411e5628f47878a531e7a0e1c4678a8d16f629641a68755183a200431f8dc096f71f1c3c086d90fd2107c500825516f53cf63e38efc9e771c845004f0f8f8e29442a78b3f0cf23c1c57f87a109e2102431f890b03ba3c3a79cc8271e3e3cde52487ad1e6b110450d4f338f9e266a266c577099a15ea796ca8f0d2d3b1e27c84be904f28bc5268813104d39863e787d109e12f163e88b6b9e121aa257ec5bf15fa311a413ca2f0aba3c7c19f814f0f021e1452d8f2d14ae1eac3d48a1b14923944730881b14b22fe44138a3d1a3a294c36a8f3301aa03944f58bc51d8e02042378a010de62daa799ca4d14b63c7c7968a570f5229242ae8a2f1ca2398440d8a590f56286c5fc8827147a16e425782010f0a0e1c468888102ae047c2d18f318c7e3cbe6e08080904f0d3c3c08785152216fc02a853714a6209c3be84e110e20e1c379846f1402233c12a8a8d0d2d3cb678f8a5b0f8e3c9c52c87551b2a200459987771b8218fc52487ad14360a5422886cf122e12b2730ca5b0f8e0f641f883ef07b627ac5008a210fd61cd439084f10c7e3982795c54f0b7e12ac6ab85769e5319e45a38c130f413c9e5268f25902a28ba791c3db1e43112c5104f1f867e297278ec5570f413c6e31c8cb10a5e3c662788f178aaa17da78ac5bd08862ae46244f0d8f061e147864f138b86199a788c4ab1aed3c3e06881969e1b18441ff8bc69e1714543bc4f09892a13c2783c72f01013c163c187850f8e1f4c52d8a210c060f9c5e34f039dfa2fa43028f018fd23bfe21089ea9dfb0f643f44efb8cfa1e82399c4950e661ab277cc75109e13bde3aa8b428a5314a432f4ef58f8e18e42a785bd1ba6167476787e90cc6030c0dc81169de7078422a4ef18fa214b42784eef948e295c25787a91ddb292472886390b7a166a775c4910af93ba62a884f09dcf29cc6254ee5954e3b62771cacf1db13b8606885f69dbf1bcc0404edd8f8e200276dc7550d953b662db8e4097871e145e14ed7897a1a42763c7c708521fa26c1cd830b352a462a78ec694632a441c2491d94420f6c48e8a309dab1c8427849e993d20f945104ed390062962762cdcd054d36064028a5a96ff03b41e18b7e965b2034526433f8f4e286c3d18a57052a1e94524814f0f061e145968a5b1d8a37bc51e8b711d92294c7698d8101da16dc720893b11a6314c70383c3140228bc19f8e389b031e9c50d87a314ae0a545968a5b029e1e945248ec51bde2dc4764837b148e39442de8ed5145e200c6c08a59069a380408b85769dab2cb46364ed387e60f9c5178ed1886a2882762cb2d14b63b064028a4c98f700a424f4c6d900e296a596c7a714361e8c52b82950f4a29240a787830f0a31b40768c7b1bde28f42db8b711d92294c720893b11a63b04517843514422cb41c5825518bf317c5004b2d87b20f8c5968a009d831e0c63687a314ae1e9452487a7143631ec6f78a3d0b6e053c14a8b711d92294c720893b11a603b43c283c318a62edc51087cd07b20fbc1f88a0113d61fac390873509e218cc6a84def852a170c66f84ab16761b3433f868109e23b140064c7b98da03b43d38a1b0f46295c14a87a51492053c3c18785149a16d45b88ed514b23b04510880d145e0d346f78e39054e28f47648a010496294c1f18c7a9d833b4c5264c6d8fb21e9c50d87a314ae0a543d28a490fde053c1bd8a471ca231b42598ed10b7a15d47678b71001a0dc434087a10f921f2c27884951d813b463f787a30f4e1e943ec8a4718da12cc50d8a571492053c1bd8a4d1da220345178ed71daa296276bc29516e20d3476482a71c72380413e83710d020e0a76ac80914993b4e3d38a1b086a3b32768ca4d0fde1e8c3d387a50fb2291c63684b31ca2286c52b82951492053c1bd8b71101a) (q (ReplayFast.packedGroup 6 0xaba2b8c13f1799124608d89df1e72124452d8d6d02762fe402889d30ff112462488a4d0236277c79c89e9052a29243c08f231ada04ec09b8bf9011a0144111888713a6280452c832d0ae2172c2e78163148e28f42568d1f14a61b643818477175e2c34079805b1bde27aa2b8c11b13be3ce46b6813b17f201444e98a59052a04dc4438a010446021c4f4837b0f0a05d406a838b119e2a346258a3d095a347c48e8a530ae231445234d6d9e722f3614a83bb067e304a248cf3913d2124457649e984960a544a6c0a917f1124608d89df1e723c8c248894d0276059440a8a5913a72ccc536494d9e720a541dd879d0d961d547a144919e720a5408d89df06f61e043c28e53026e2fe42488051110e28f42568d1f123a294c4f48571148e11dc34a897112de234c553838b16fa03544a689ea8ae31f1c3f48cff0aa213c454385bb1ad9124608d89df1e720a547298bf9026e29243c1878500ae0ab468d80ad09c205d423780d509220e2c52388d10b4e274a248c7c7076a12442b88bcd0019394e1dd8e3d85e6304a6f7c77f0f0a06740de81c502ee10545108b630bb637bc1c580f5079e1e0447488eb12d6277434b847d18fd37be3bf87851879221e71e8341110e0032658c775187302c43bb4b598fa23c2259fc2990d9901a61398069006d22de45b84669337266c7844ab9808e05d2029c053129b08540ba46198c3229743d38a1a909b1e0c23b85b30ac5186608d8a5d13be28bc3d187a514ae292414a813f0776304c179880d0bf31714526433f80960a541dd8b7b1ac227ec0b542f3809630c40b889fb00620a92178c8e514c9046e1bd833f02360f0c71682f114b9082e4078a4c82370bcc19f8a5d1e820bcc08d833f14ba053c3c187850bf2291c79b844116b228f430c8a531db224ec4698c530b02082a30cc5f9148e046c19f8a5d05e63cdc31c877f0f0a19e45f58ab90c32296c7878c5311922394658884d0eb610ec52187fb14422b9478d484d90021f3c3e88a430a5e13c230cc11b05e60cfc52e867917d62ae479b85f9148e1dfc3c287c71dfa2cfc629843b14862324510884d1e3517e6179811b067e297478a8f3685e7046c19f82f314ba3ce431c85f90f061e14517861914a630e452d894d148e314c4688aa71db2204451e8c3314b1366e1a18a00929b253461c82f314ae1eac50d8a2f02360cfc52e8f390c7216f42a7859d1b3605143ac8e530115253661c894c9b371fe452d4c398c32294c1798a570f56286c08d833f14ba3ce431c85f9029e0dec3c187851dea291c5fc8c5311a22a9c76c8a3d0b8614d432f461985e6295c3d58a1b02360cfc52e8f390c72186452d8c391b36291c0768def14b21d646198a3d0b6e3c344f58e7194e62a8c5fc4def945e18645e14d9b9e7215742de854f14ce3bba61cc619129b296c1798a570f56286c517811b067e29744088a590f5f29e45fc461985e6295c3d58a1b02360cfc52e8f390c723b7422886190e3a020230ccd1d0ebd0bce3d7833f05e629740a785f902361e145178a1b148e1eb46298a4911a218e45538c3914a619e44a686cb0c321d6c3aa8a591022296c3e38f0709e23b242aa85f701a232da61cca1b0f5a292419f8a5d029e1e0c76c8a3d16b3170c788494d852609fc3c28c5311922a6408d87ad149225343ad87550d8e29645ac8bc39022296a5acc6391e0e13c41d385551d3d253633c811b0c7203b46238a3d0b6e3b7452d8f0d13d629cc4088a59168619943e78ef08f5f0cfc1798a5d06f6053c08d8a2f14361eb45248ef514b62d641798a1b0f5a292408d833f14ba2f0c2ae82f314361eb4728833f14ba046c52486390b7a16741498b430fa63bca294c7550d9d0bce78f82f30bf228bc52d8529148e1e1462988d1154e0a5408d8783129a37bc51e85b71db22dbc529846f0cf21ebc3fd86ca929b1e1462988d1154e046c6cd881114b225343aa8c388a53296c294811b052a204452c8be98eaa2f0e61c8b428a530a5452d8529095a296c3678b598eaa1fe64088a588a530a5408d8b590b921e543e787d10d9613c43fc852896b320444a6ca590eaa14cc6ca8a791472022a3d7c6790d5209cc6e68c131e3918662e184ab16b21b32179c11b1e3e1f641cf86af0bf2193419f814f06f61e0c3bf878505e615fc77a8def0f5e291c2258bf9147a25340768c53144202342db88c911a22fa44728aa7079a0f3c64b85e3057a05e430c42f3945e046c78f82950bf20dec3c1877f0f0a29241798a4701da16ac6298be911922344472893d154e325c5b7844b14420f341e785e31786366e3c18a3d095a3b6468f8a5297871f1c3f487e517f202342258a2108de0a5402a853509b6128c5e187ff0cca08744fd8a8705ee0aa25e1c8270b561f1c3c186cb100219e430d863514a616242788481024e048c39a82bd1d0e2802413c75b1b350bce524811b0f8e0a541bd87e50fd211444138a3d095a16c468f891d1ce21d543ff8e9713d62a1c5e182f305ee3b5601c82a49d2f10a453987370a121992738c91d0f8e1fa43f286d110021e6c340863509e21cd44c58a871c8b03fc72249e98db21b3c3aa8a58923b1d6c33f86d0904f2fe422887c70fd21f942e480550a6a312c32f84e1043a18d42dd8ed5150d17e62fc8a2f07e6296a2fcc33f0b030f6474a438986f62472182c9e90267) (ReplayFast.packedGroup 6 0x377e0828dde9eef042c1d14d1381c2344c60a4f7591760eba7b9c79d0731387e25286d50cda228c70a89751c3d3dc61b680f907312bf633d8afc913720d444d4f6f9c0615da7b6c27f1bb534066808d4c9ed705c408f8dda9ed304e45384f638cf2379a504c0f5090228247b14f6781ea12047b18f65959e15aa7a7c0e11e9d3d8e07a8d10879305a402583c89ec327547afcc1b1ebb0e747adc39706da29c27a3c10500fe3336538839c982b03846664919864a305228ec4151e8d146e28d87491232263c28e88369eb3280c1f089f29eaf124c3564f558a86151c0984f5388522302645c10919153d4609e85a095430ddc5504f4f8a8e2f1a51fc263147d252e4a5803509b93d36133827b00193d2e0798a8a9e9300bc24f4ea586d23a927a3c191037d3b2e49b87871d953d162d38a469e8309c41cc810915913cde07c813702e13cd6599834f027627846d54f3190323c9a797c48f09b93cae5f0849d0d453c9e085800c994b0d5c6524a318f161e1c5184f238cf61bc278fc53709bd3c5624784d69e1f103c1ca4f05827e05c40b780a713c13bbe45288e89d831dec52c40b78a9602dc2c64d6984ba004c152486d8a8611dc6b4886c9d3f0f7c1ed89e49d2f012c67c833304d6390e14882a49a633b345264cf98096040c67c4d1580a208540b54cf982d62636104898c999319b423b8d310d2932966948b2689231f342484c2f94ea2a0c6174c8387e2278a625c29519f204dc1b38a710731300e30280f3180531262148e94985b07ac0fc8844920b24144584a4b8c92168a50aca4b140a0f744f843899a2a0e2450a4c1b81f204240064b53949a28bc4068a5c82cb0a54366879d0776386c0b289d2967f27541cb8cc907292cbe3408b3e909b009c01a84da8f4b040408a800c8f0b320c52e477f898a2c4c02145918f3a0a545a98c128577145425f411b89322cba023c2bb008e295c3d187ab1e6a2972023c11b13be0aec2c88a5d008e082e1108a42808f164452e804714b6046c4ef82bb0efe1e142bf820b14a61e9458585c10b8a28f45238a4d0c06203c4268a59126a3a0c4db83d90fc211a461647a58f0a164452e811b13be0aec3d28a591d06110c521846900a235b40b982af148204e466447838a6e3042105c7850b2229740238a5b0236277c15d84450f06296410587a48f072ca43c147a58b2229743c287a5189229323d2c04713f9082e2e2820a8f0b164452e8f3705751e0e3aa8ec90eee3a4c77745979d2613c22c8c04714b6046c4ef87a514923c142e28ec0808f046c4ef82bb06f63c3c2218b0f008e294c78a8a1b0f5a16442cb85a5161628f423b844514861e0c06a80f313d6108465281c48f070aec3c187850ace24ec4698bfb08da0f6420f8e430715165e1bd82bb0236277c7878443161e011c78a8a1b0f5a16442ae8a49088a290c2cb813917f635b42368421023a00c471745978236306c4ef459194921f1c5238e510b823a5c3ad867f10021e8421d8591027216641bc8245123916462e087c713b633fa023c6791e1e1f1c08d89df05760dec78a8a1b0f5a2924023813918963a7c2c885970f4210ec1bc82451a3d312e78782bb0886046c4ef8f1514361eb45248c4b008d3c6e07989ea9d3f3c5450d87ad1492046c4ef8047027204f415d817517f6290466482ae808f3c5408d89df1e1e286c3d68a490cf20aec3e38f1b088a290c0288bfb1d3e0ab452087ff0d8e011c2d14f1b8236277c78782bb02e601445214f15857611047874f058576046c4ef87a714361e94524813f1e0a3c461108bfc9e1f0aec08d89df14ba1e9c50d8bfd00a20a546d982ac9e1b012c0ba4f0582e63c0e0288bfc808f15542ab800d1b86011c0b5803300621aaa77ec03901aa05aa60dc05102e52c3e1108b0e8c33028c0de42bb8236277c15d8a1b0f5a292460d85c5149a1eac52b8a2f0c323bf452c87551d92204c7978a5a9dfb046c4ef82bb14361eb45248c1b0b8a3c9a74fc8010b261b2260dc2bb14361eb452487ab14ae28bc08d89df0c323a7c5268c1b14b61fe431c875516863b243e784f10a5a197a60dc6391dba1d745638c1a9d3f28bc74f8aec9cef39dc5004ef3902628ba778c7251ddf1c5c2784ec98fa218fc4004e9f8c321f1c15d8a1b0f5a29243d58a571e4a29643aa8f3110013a5e3e3854f19fe15d425585bb1e562b524a4c26d129135b60b78175189704f4028808a931b0854045449188261f9a002c00513190aee30c811b13be28bc248813f0896288415d83bb1ca60dc462542bb8236277c248813f1ada2fe415d805114b605cc1118e87902629326f7c7970ffa16726b6c28d0236277c248813f08962884625c5a50b8217145238a4d17f20f6c08d89df0f061e14042805113d227ac07986050aca2a9c468838b179b20541258a5916660aba4f4c21502d615c608180f700190aee08d89df092204fc5fc805102e60aec27ec22314990aee08d89df09222fe409f805102e602b40578571057612bc5c185a10aaa1ffc40a8a59057f37043bc42bb8236277c248813f00ae05cc2258a2107b602b4565811b13be04fc02b8173042a27ac056808d03ce05c406a828d0f061dfc3c2838b119223444728847154e27a400680b501f6291c1e783cd0c0a05f40bc85690366006e27e801b057a20ac15d82bf15e927a602b87818062))))) (q (q (q (ReplayFast.packedGroup 6 0x11f43808db49c23277c7b08a128047038c0114cc98daa33221c4c3f70711224e3d488928def1bdc7084c038b4e300a16fc6d505bd1eee3d987ba9c3f1ea470f468d808e1a32462c7ad11891fce14a87f2804711ec0114e4f86e239ea652c047194921b62d4886c87130fe41c44d218f523482449c6d5112538ae3d48e4e9c231f047084d1384e638aa57cc04715f1268602389a091c31044470435b86b6344a034c04900d1310e2e38c429d671eb47594e9b87be3a6a6acc0471ab139b63d48e6c8c4b011c3124e7f87ce39fa69ac0471a6905061b981409d1b10547464f498cf21aa27a0c7a91f2d14962e685249e3f015478f4a2d8f5228b251fc40b147d39e61de8e789847088461142658cfa09924abc04712ad25160238944982f171460b4f358836275275cc4171d453abe3e68eb89ccb143c7a449498cf22522729c0510549375e070835b070d05160a2808a992707d407381568f7b324c6488af4871311841f083891eb23e644f347bb8f761ef464fc789193d369e039800c9b0f1cac2484b778b522a2c5678b76926716dc0fa80e712662dda6a4c6e90d09227e0c18885113d32ce1aa8c52994316a45bb49ed83de32ca07ec9ed01fa328263bc6270261312e1e68b0984660a22470c18d037d0b9e596816107860f045098a1b06ce31b41738a3d0fe214cc08cc119052a238208cc53306ce1fbc08c83990fe623865ed8f948fe70a4414e88e28233298c213855d06ce053c1c981870fe6238408c4afb8b761282471c77b0efa1c643b147f380661fca470c085018627840f28ca68fe714cc0278f9309b6170c25847f190162962173c1610786284c1e08a1b18da3e0c5008367029e2cb43f784610966202c52c8f9f0702298c52983d9084e103c4f58a2103ea1fc41cc824b14e209bc17382951c36274c6c3845a85cf039c23b85b70fde157452b8faf0cda008c34a82e712de2dc45538b7714911fc60a787ef0aba1fc414a83148fe3039c23b85b71f0628040a787ef0aba295c7d7866d00460b9c18a402380c2095c01f802318ed0b9e23b827f0fe219b43f98931127624dc54e86e3151a2c2455686950e8a1c3417381b3035a17f40bd8a7e8fe711dc13f87f10ad6159c30785fd0f22151c16f883512ea24843a28b088fe319b412788651cc90c561b383bb1c36030c5388b3f1e1e109c22d8119062a1e4e01282a4830f2ccc3888291054d05060a0818701a51c465998dd70115115e6b08e34870309c445742df88ee19b447388bf05be0f320b0c1611436201c52d8a6113be3d8420787ef08c2115a143cdc10fc905864058a5913be2cb4143816102ca173c02b8da682cb0a540b28e53027e04dc09d84ad1f6105962e284ad02c9058614a8d6118260eec70d816113a50a1e596880b100e296c52c89df0fde15743f8837d147a0a1c7d68a5286fb173c02b871102e204fc258428794ae19b42308b2d1016201c52d8287142615744ef87ef09663ebc23b837d095e0e041bf869512ce2a3449e8793149217147d447938a863e5c3f987928fe31184596880b100e296c1438a5913be1fc45318fab0e4622bc01a8b6104da0984609800d019203dc56f842a8fe303542308b2d1016201c52d828714b2277c529837d147a173c02b85330dcb3e4c4388c131e6a275a1beca570cda1184596880b100e296c1438a1313be1fbc2ae84b31f5e12bc3728fa9149212941be85a916ee1fc46a489308dcb19b44ef8b2d0b4a171452484a516ee24c41e2c93d153a3e5c3fa86ba850f0e7c52c89df0fde0dec531840f14420f1447188e115f60a1c14cc29918950a1e7ce8a490a860d9c5358a011d5e27ac52c8f9f073e1fbc2ae8a571f3612cc7d785a91e82294c3368477050e0e641258cc90d2a183c2fe896b10460ae437d87450dc90a1e33685a9094a035460d8b771cda08bc4988287153a0c3435d429998360e4c14c86811f452e367b08425081e03e460d838f1f4a0a3c12482a71b3a2e32178c5a918361a041ec80d518360e3c5bb828f04920bc44984fb9867629c41534db59b6a15a2737c0570b9e14cc3888e6f09623ee41378de5094213b46a34fb980ae173c15582af06262ccc5638fb7827a05ca16fcaad05be1a527dac9b712d62ab27d9c05102e93ec64e98b2f009600327d7ca5709661b5436b8a5314b23eb63918fab16c22f8424e84ed0a5a351a7d5c72316c21a8a1bec5a908ee0df27d4c13f1706394c5078557001a0a445638c3086fb359c1c0837d13313e8e1b38fa29f4f09d4131800c9f4b1a04733800c9f473c3c73d4fa18c1e11f42b14f9f8f7e28842078a629f3b0d9c2e2813f1e0a283c60d4a6b884a232c5354f9b86ce28f452c85cf00ae3cdc5388f35055d3d061388399183619f47a04f9984d2377a7cbc5430b523ac2457c72316c222ba7cace1b1666022c191877a9cdb1b547364d218b5212945f78d210d813e4e01280331a0d0bc615882f091ab099c46a4f9186ba2882650cca113d93c3e1b48f0e9f1f00bc24e4c5598aa27aa7c4ca011f1227aa7c6c7270ef93e2e2ab81430b393e2603b8c54993f327c5d24f879c362ccc1524e2386ce0e6453881430aae2dc4069831f1c453e165008f8386ce13fa1cdca7107353e0613f8ed49eff11f42b54f7d8a862b12720c79106b20d6c7208f7b904a21440224f4f86b63d3a7bcc24b115d) (ReplayFast.packedGroup 6 0x3413088af0fe1130e636816113be020c3f784610fe22d4c2e58acd03d6298c250810702161e543e6800d08560a3412e8e4e896f042c77542658b962b341be800d03d6298c656810708561f243e5826486fb12641be44a199fe12463f283c58aa237021bec10b0af90bc63a086d70d75059601a800c82c3201c52d8161101629643f7846113be2d4c39181650a661df43ba8317158e293a0b2c80714b605844058a590fde11844ef8b530e462d844578fab17c21274276852d0efa1dd46a3829d078a347c2e284ac82c3202c52c87ef08c2277c5a9837d14ae05842e78533078a1dec5998211149d05860418a13008e1fbc23089df16a6291c4058a5918da11fc1be8a5714a6058451e816514360bc412a8a010e5621c446385390a5a1d3c3ab808b09e22b1c31b87ed0cc610a42e289eb149203cc5bb42f193be020c50980470fde11845a98a47101629641be8165143631b423f8a5702c20bc44648a9915c6251413f84a1092219ac3c386cb0e7a1d5c3fb8ac70c36198a248c4a10106284c4ef80470fde11845a98a4702c2202c52c8c6d08fe0bc44648a9906fa059450d8e79023e251413f88cf151a2b8c1aa8a53147a11dc52b86970de612445248d9d096e2b143d887e4896f15043c4859d0c3618cc31d87f709e22ccc39e8e928923277c0418a13008e1fbc2308b53148e202c52c837d02ca286c5298a3d08ee31b423f81610a862ddc2488f1a8943020c5098047148e05844ef87ef08c22d4c4058a5906fa059450d8c6d08fe0bc44648a99128a09fc5298a3d08ee295c2e28a49095a150c5bb80f313d6124433586cc8923020c50989df008e1fbc2308b53148e05844058a5918da11fc17888cf151a294c34b83c91d8505960b28a56878b1d5c563866886fb294c523880b14b2020c509804702c21fbc23089df16a61abc336880714b60df450d847f098a0f1402b85331a0e21c42378a0104aa0ebc46488cf15322a3473c8697023e1bcc3ba8d4709da1d4c2508ac71f2605b21e2c7ef0106284c4ef8047148e05844058a590d5e19b4262846116a611fc51e84af1f5e11dc1e28f751492095460b8a0116661cac24888c9151603cc5b689ea8923291c4058a590e56020c50980470fde11845a9847f02c22a6454e8ae3128a39e408f85a10c36130c35d87f70f121efc2488a2101e63a9c4f54491951612444688aa7096e159a261c5a10c661cf43bc852d09e21f243f244918e56011c54588d1122a130c35c87f70f7e124451044c38d76130c39e8f0a898b11845a9847f148e173c2e28a3d14923ebc1e2447f87b60fbc1f88a21140227ac3958ea6878b11dc7ba8b7704aa03cc5008f5313d50df64058a5901061fbc23089df16a6201c52d8a530d5e11fc1e280570a661b941be43c588fe277c3578083148e284c3f7846116a628f42578faf08ee3ea45248d670b5212941e2825904a22434498877f182a27da23fc9df0cda1abc0418a4714261fbc2308b530b4a173c2e28a3d14923ebc23b84a5078a24344988967098a2c4c60a8e570d2a010c12889f6878b1294336804707890f263df8ca485e32c9c1c68a2101aa03cc4f582191d4e14746e0426584ca13c2174cf090ae90a6673281bc846b042c55c41f98afa154478441eb939637044d387e481070dec04187ef08c2277c523810d16a6172c7b741c7821209ec1cc40838fde020c3d187a71426277c3c28a57143604fc098c3671be1020e509847f14ae201c52d8b2d1016296453184251402103c510842713d60f647cf89df05ce1fbc230829914360d7409883250656119419381eb11d2236450689a9023e09fc15382ad072629c40288083038e04b40458a490eae17143bd8c090cba05ba041c85d010621dc45881f883d70d7453283cf056e0ae416c817b02f205f4041884515ea22c4415860f189603c446b888f036504c6596880b14b2298c2078a2108c21fbc4ef8a570532286c1ae8f6314a61094500842713d60f647cf82e7000623a447588e511ce23644ee88f3138628344d48467023e09fc0f381eb046a0acc140830d0fee04c405a812b14e229242e28b8d02dd04c608f83d913be0ba412582570556209402b83c910e628f40b782f102610ba617482eb00c6018437d882b104a246c4398c76846b07ac6168875115a07e67aa8289046a2292001c35d14ca0f3c15982b7057205ec0bc817d0006119c0fc8c2d033e2bd4456882b0e1a312c12b82ef13ba236a001c35d14ca0adc15988f311ee2a645068c4b115622c4412808301e2018412b8481000620f223fc6af100e296c596880b14b2298c2128a01081e288421389eb07b23e7c4ef82e70fde15745868a1b06ba0e047378a53147a19b436a847705be235c50689a9050a0a0c23f88e912d6229434a8aad0a8a151c12b870d15a111fe16f88f505ce29941e7817b02f22e1423381f9185a11fc12b882a970b19b419582db10ba2ab443b89671eaa2b12586c6af100e296c4058a59165a1fbc2ae83671f3a3e6c1c08a491f5e294c2d484a50cda11dc3fa8a83117e2e1465047f592ea24fc35d87f51a9d11fe3368a65079e0acc15b82b902f605f40cf8859104a2bd423f870d16193e26384868e9cfb072c05d8e7c977b28047c48bbc95ef0f0457b8c929eb3170c257407f884e01fc59f4c4b86ba1efc62589a89cf703cc1f88a8a9b6b)) (q (ReplayFast.packedGroup 6 0x32fc1e48a2108b61ef604a8327158504664058a59000614cc636808306ce0462372ca1314a6095437244a18b9214cc2508f148bd717243cd8a6689432a4453384b10aa63d345a4448d91aa3d347ab800c87b712ac66f8b2f09ae137c006848d1ba10c560728a8a85d315d4173c48909e10b8e3cd8681058d0a662998f1f1085000e636800316d908a65318a5880072cb414c82e318da16f400182e905cd000e17182991ba603542a785bd0aea000c509831514420d5c3df83d901060f0c023814f08c2371c405850714b20e1c32f8cfd1192186c31d81b904522b8c3fb842b0e7a0d2218ac31518da1f34173431598da1f3417182991016296459685bd09410b8e1ec80830006284c1e18a3d18da11845238d31101616dc0768a5905c628843df8357191e232446888cf14f623945538a8d11ee0f3c1e68315140210a44f581f502f22eec233804107030c1c1984315944219345098a4701da28f42db87d905aa0ae4215819d062a294c7d588af08de00d45b7856b093a1514279894e862b03b42db825508ee3b642b5878d0a8a1a5c386894e85c731b40018a13148e202c52c83d9147a020c3e68413082a28044f582e314a63eac6a288ae85c707d407685b710160f0c023825508ee2d741c68b11007e010446888cf10fa270c5538a8d1db215ac7208b790f121e342a2860f0daa1a5c37d85eb064e0c243de87f680072cb40018b6d18d9000e636880b14b20e044058a59010631b42138299029e118400185bd1ba6371c67e83930a5a2f24421834f055d000e0418a3d18da103c51084251402109c4f581f514a60f6c4058a5907b20a640a78461148e16dc07382e301ce11dc2db81f50f7e119c47988f511ee2394541887f0ace324c0ae8791007e0f3c16f83cd02f2000c15b8b2085c7294c5238477081e28843df842713d6109450083d90fde0c943f887e50de6370438c85550c6617dc0bb831514360d741e788e911da24d44b588470ace06b43c682e30d2d0c561b38e230f420c5414a828d0d091fc63e487cb0fc613c4296877c88af0c8c3b143db98da103c14c857f0106053c3f784610782286c0a18a471ca2388c2de8393058e0a3422b429998da20345268b6d18da0a641ed8a010e62202c5b08a5910e21f943e487cb09e23c2429686ab05ea144a1edc7f107b631b414c8083029e1fbc23082d50856202c52c8723195a1e5c3e487cb09e214b446085d50cbe34b433448c19e12144c0dd857a90e31fc450983db14420a6451e8083149216c46368a471016150c64780ed14b223447d58aa715691fc6636829910160e0452c43db98da1f3414c82e7901632b452c4299965a31b45b68c6d01060b9c3f88a210f7e202c52c82990e561f943e487cb09e214b44384299947a29245298a1314422304523835707b60f0c2568461140210ac12a8b2711922a644728b99079a0f3c50d82b9056e05dc4998a57052a2cbc36786cd1c8a1d5c3cd857b14e60a62499c255164e233c546866d0daa33d46528e570e1a33da460c5431dc6323a3f8ca5305ce284c5248c6d0f9a1fc452387e918da1f3404183c3147a16c41ec8413082a28044f5825503ea03945ae838d11a2233c4408a8d02ae04a450d836f101629643f286f31b82154456f866b1dae1a5a3f8c083078628f4636880b0a86296476c847f1276234c5ab825508b7361c50042e7965a31b451e8083149216c40a787ef08c22e1451087bf05ce1fc453188c107b2109c50089eb03ea116c50d83c106ba04a454d8b99064e0cac46c88dd11d2220453283cf02b6055c15b81790172343a22dc3671266380c1cc857b04de127c394852d0fe6386c5998e8908b524ce08a810110ae00323fac36715c10b9e6368a53147a020c52485b10fde1e14523880b05ce2964531842713d6039c4998ca1023e04a45418a1b06ce37c452b8faf0cda12943fa4b8598da103c5b6ca630fe12c4e0898411037e06345384b0d82522682573c1f501ca2be2174c7970f921f2c17448c1884a2302568c0e511c12b1e1bb800c91c32e5c1c648618b462b642fb441186d2218203bc077082207144708da695731c3c37e89208287202c52c80830fde0f0c1738a130f461e141b38a571be20a5452781431f71293e6f882950286051453880a890c3103443049f79cca15ea475c7250d4522c633986ba90eb29e404544c382522a6449e84c290e703944d0426584ca15da41ece650af9130e6b98b98858f3b3c57342659d9e03fc00641618bba15242c340838fde11840418a1313be2d4c0b084c310162964636826514a60b1c12a85330dcb21c450042c78b9607ac35c810b0496284c52984a104aa1e5c3e487cb140215d42788343171e1b941638ac6900f09fc54c89448dcb399424f850d05fd1ae607d8f268a3b123c5148f7719e513161be8acd0019130e4ef87ef08c22d4c0b085cb159a131426184b700ae00344058a59145608442e744c593be05843f7846116a6131463644c38106284c2618a1b06aa277c0b087ef08c22d4c63685cb159a202c52c81eb08fe298c250810702160ebc3cb87cd0fc600344648575144210ac12e88e51cca0d0c53282b105fd099665687cd04c9130e4ef81610fde11845a985cb159a130c25b8057001a14743f885cf9666290228ec2111b55130e63687ef08c2277c5a984c302c213162e58acd06fa) (ReplayFast.packedGroup 6 0x62c22a48238c72208c0eb8edd0646115250cc35506ae2862411c63919722a0476e86650ede208a4cac5550c7e2182087c10f1425208e284853e821f043c4f547bb8f5a130a370c1d708a9043e0108427021d008652d80211d0d0b7e3dc87ba8043303416f87f90042284c02380ed0dc2150c41185ab18ee14cc46488d114f6304449e8aa711ee0c9466d84670fb6079c22586651442186c3dd85870cd6128c5e7482380421b842a1857f142628f42568c7717ca23447728a5280431fe44ca84b31426011c0768a57194a150c2d58c77119223444728aa719b60b0464b85fb0fb6112c51083570f760f3c33686731242208c44688ff090a000401081ef030532964f58a49193208745fc4c998a6618e47894995942603b437085ab132a07bc093818918ed2656509804701da1b842d585430c9a000c52b8a3d094a265463bcc8f1e41303616f8c0c98db1e5414988911b2a11524cac8c911a224f45538f4117de0b0464b8c910c5e048c23c8ba912a625444ca88950f6a2b1260bc7ff14f1303674387f9181a305c62dcc35149130ce5098cb31435303661689eb0c7230343aa8ef71d921e543e784f117d629cc6554c2d9492305e5098eb31435303625784610c7230340f38cab182e284c50d8d35023e3aac5c64c178c721f4c6a88ef916853036257814f1aee16945098a1b147a295c02380ed19660d544648bbb15322e76020803f010523160e7862e846f1eb43dc85ab0a8604a41ae83ab19c2231446b88e715060f3411b83ce85bf2e8416f8b9d14b52f8e3928774973b204c52687f913d62a26228845317f22ccc49985390ffe1dea16fca5b000627ac50d840d0846288450087b906ba204c16f85430b5633845cc88d711ce2a0c1e683cf05720adc2f381cd17c50b7e51087b91026293450d881114b20d744f58461149218e45c687970fa21f3c3fd84f119562e746198a730e4a28f418f8a5317d2295c25787ab05be168c46b8a888dc3204452c8813149a27ac524863908a239c211bc5e7039a1b8411b8be38c5e25446b88c9897c3329c2ea86629743043c4f54b9d995614b44fd8778972f118440889eb149229645c6c63916861d44191845514e607746558f18970b16d45264b799d0e296a5b6c357178d2a162a08a8496c307d407381ae96bb039c425815d01ce07d442586e3192606bc0d9808f1cf92d5e39a80808b7716ec397897296831ca40404b2d812a2b0a595c00b048e1e842f6855a964315142b24ae18c0a06ba56fc01115852ad636186bd0972129a537c4f109e62bd24f3c129031124b6464893d12590cde19b8778926729cc55148ed84de3372460cb33181922be1928c0c90e30f0450d480d881a27aa405c7d314b91fc665f86948f7b0d8c15b8a648a1f143c7c747bb86ae34a418046dd8f9632b223fc0f508b7094c1c643c9905626541268b5483730b844ea81b9020a33320dcc9e714de3c3a08cc0570db9020e1d483ab050a0a0c5d04003965a020c63681190006116c3f44083965a1eec509847f143631b408c80030106172422d81b913d60394686880b02521f9452c8a490a660f223ddcb2d010631b421381190006053c23085c9101629640f585331456040408a865f1086076405385cf001911fe0018c6d023211fc59685eb891e17242f58a670aa2370c351447f965a31b408c847f13d6000c22d81b90fd11e163c786968373000c08c85c918da202c52c81eb037228aa372c4270fe911fe5968083033a294c6368119000611842e4845b101629640f5853314c603543f28a2b0cbe0f643798dc10e5607642a885751d9e11bc609847f14261b942158b9d119e2a3434b866b15bd11fe0018393030d11961968f8488b717241edc797165629a208cc0031016296408c8c6d0e462d847398a6919590466523880b14b231b400180830232286c1e08b2d0a660f6c4f5845b14261b9423f8eb3075e292453d85c311ee19a432f81e70c66119c6e08ab088b7109c53143db901629640018a1b0f4e2cb42998c6d01060f040ce83db14261b941aa847f075e050c4648a99075209fc299814f08c22f6c42143db810607d44058a5900061e9c596853318da0f047cf8a6307b2103c510835d028611946708a4907922ac423388f315c61fdc39e877487932d046e041438b4a170c57b812914910466523880b14b231b4001808302860f2408c8a13008e2cb4076847f0c9a14cc3728b571192234453d8ae3154e23dc1ed86690cbe079c30d8467064a2ac46e0877b0c661cf452487f70b561eea1edc083148e0464509814318da2cb44058a5908fe000c29986e516ae29ec47b88cf151a234444080ed0792294c0fa846708b629241ed8a570f0a054c08f85331562370439487190c6631323c2c66d00722ac43798be288b7020c2d5845a82332cb408c8a4688cb14cc30d865e8793291c0a18a531016296463680030966020c3f785a5101a293429985c314921e142a1811914261b94076847f16ae232446888cf14f6239449e8881154e277447b8c5b16de325c240845b13d61eec7a98a010f7a079c2328ca70c36162c09187f114420d5c1e483cf0bc632fa3f8cea70de63704177805b1d191ef6470815708ce049c3de445b8a86020c5ab88d1154e2dbc2408c5b01da325c53d88f71102202c52c8c6d000612cc0fa8b5d192617f42338123024e))) (q (q (ReplayFast.packedGroup 6 0x4c60088a4d1e8600840088b79116e000c5c3819d08c2043e3f480811b823b242aa863f0eb217dc1ea8b1f03261152008c10f060e00840ce81f5021e00445e18003170e0b943f48081089628841b1846711ea23dc53a887f191e324c509811f084a04c21b1ca2101ce07d40ce8461064a1194509842b06ae2eec17b82951da90b9608782e5060f16942db85ab147a29245fc85350c72197a172c10f08a20c1c79c8a4914ae000c0088bc3170e1d943f480810de60d8c1728c7310010b963798bf9011a150c0018b870c9a008407381f5033a186c31a8c6f1b8613c40938a530db61c8437486d30ed22804172832d0bfa183c2338af5112a23e43a18927124a149a1b1c10f17f2023422883071492150c79c8a57000600840088bc3170e1d9407381f509da3c1c5ab875f14a628044008769065a186c2338c6f11ea23dc0918a83117e21fc1608de302ba12041278f7a860f000c087801117862e1c3b28639100211443af86e70fc90b965008a87065a0d9c2338a850f4108f64fd80a7055904c60988a868023043c010819d000629640088b87047a18d45f38094847b000c0a1cb87050d036e2338de111e9025604a84b10aba053c36e863501022f84400845317f21dbc053865f0baa136c57d884d030d0256225845306c60a1a008c02103ea296c30880e714b2036c5248cdb127623ec23383250b56150c08780110eaa112c5fc8a210a721ee43bc86f31469004601081f514b618440738a5901b6292466d893b0dc606cc2d5884b02ba004447d8467012a2d842a18d2b024624c40878f3914ae112c51087b902fa28d4172850300ce2ea465740db8c7233040a187d109e214b411e863919821f44278844f021e1f4c510857f0042296c308839f01ce07d45fc808d060e119c47a80db15062e6a183c02114ae18e466087d109e214b43d886111562208c61a8a3c8287043c31c8bf90a72050c11ec5a50cbd050e0878bf90a72112c77b86391982296c010823d09e2155418387911a56047c0a185a2860f296c51087b9011a15fc308839f03ea036c2338ab10de61f844d889bd11ca2d7418383cc81b71ee430880e703ea23d406d888f136610be0d985030fc10d8e2aa8ef70c7230d42fb84af1c42065a11ec10f089628845fc808d0afe008452d8611073e039c0fa84f3047a1e441b18565127623ec42586e316ba119c0ae81b3064e0044033423d821e08f401040db8f72184407388f311ea23dc472888f10fe0f3466c8c931506159406d85451d7a0af211eca5b089628843dc8bf90a723bdc52b84510c7233042bf8611073e039c0ce8461186a2a8c51e84af13f6028471088230a2608f42378431085e15ac7d3893118420bfa411c6f30e4a294c23b8ce6847b039c0fa8513047a11bc500856b127623ec5ae832708cd043e010810f1786208c45bc003170e286c6168a490b5604a43d68af706ba288420787e8904700840878bc303ea11841af8003170e1fa4209840f140230cc19688b686bf208c04043318c723b741918cc11dee2f2c19886e108aa32640f084af188a168a198cbcb0c72330427885550bee0f543f441439eb21672087c0210006053c50d8a59021e2e1c1148143185a292420785ab02521eb4510835d15ed050e77b8287186a12bc4ca410f94b6296450d864d0042000c2308331144208dc524810f0b6e28f42998c9914721b82087ca4914b218e46608a1b14420d741af87970fa213c42278a57021e1eac695811f0b4616740a184ae889f14b43aa8e9313f619921afca49143628841ae861114b2039c0fa846116863bdc3ac8a57021e11543d5856503ae24c449d8c991532212c51e8b9d02b90cc652c8a1b00420cc42db85ab18b628f2198c3311492150c0948d2a86631f4c3088a5901ce07d42bf8b431dee113c448873d14ae2ccc04687ab021e34ac2b28125126224ec54c8a9d11f6212c371846702ba06cc5bf833100220a140418b67156a0d7c4834b7f8c22039c2b2893115321eac04689a5146a1e2c0308082821f295c3d586390a821e440878af7095e047c0a1859c934b1bcc4d1410f8a821e442d1811f15ed008601088710786043c52d807f942627ac1b3807e821f3a1c01088710aba053c3fc89eb08a229cc08786391ce1043e5f086350c7a022c5998539134a175453c88c10ea2268c28884f0804327ac64f881b193e043c0018021170e1fa430a8429144231dc64788c9170a234455380ed110229ec47b88e506ae28045268a490402342c5bf8c850a86119c04a8123024e325c7124c77993e043c01086151442323c4688a7b11ee22040408003170e1fa463b8003170e29645268dc117f208045bf8ec90aaa18fc233811f0eaa1dbc2fb85a3095e06d40db88ae993f27ac63b810f01da000c0108e950c2a10a40408ca71442323c1ab88c911a229ec4728aa711ee19340018b870fb22804196846703ce07bc0ff8cab1492150c2d58cdb192e327c1e683cf05720acc2f18af4995719343ec863917f23b7433186650dce169429784f1193e2b9478b4ca7804231dc6538a58993f1f043e18c9e994f02045a0c719168213c45fc8635043a2a8a63bc10f004231dc4f5881b06f6118430a8081104630b2652c255170118063008f7e98ef043c01089eb14b20dec0018b8708c230b4606c61501022d0438c84f11d92155431f85f70eb2) (ReplayFast.packedGroup 6 0x1f946e0855114a6104448b80550a6e295c258866d0b12136a208c5d719fd0e6e3e387e51b82298c764863f0eaa1dbc4858a57036e06d467a88af147907fe20a8afe80cb09541f78011148e1f1c0ce87ef0fca112c3798a21164e233c53d89dd151a249447b8b4114b20cb46f182ef05d60ae4159846703de07fc41b898f0e9a019451e85c908a23b9a032c6d90d321db427a847b00c9070e0088a4709ce296440d84e70f8e1f940e185eb1b861c7425686351c9a350476e41f98042296c4098a5b149a2a243fc41c38a9e16f431c8a911e5212bc56a402180421f1c0088461029e291c500841109f20f641f783dd14262884089836903f20e6c23181c3045913e62088a4d14362c0450985ef0c2a13e4529461584aa0eba2f7ca130822293450d87c708c2232454c881514b218546068a211766292227cc4e71e85104650d87c708c21fa430a8c8106be0f645108a1314920be446b8a9914ea239c479835d0f8e004452387e50a0635641d780e901b2093412a882b14a632b46e18a590aa218d42fb832d02ee119c1e582b313d900865768020874f1c2c0d2c25519e900860d281e7002211845008a1b14b629341fb85030ff20084510835d0f720e9c509842d1ab2255c06a88d7037e239c57243a794b61fe40108a210f72286c1ae8011148e079c5158a3d0a060fdc0ce81130822294c27c8a57074e235c47383cf02ee06f4732857b0afa1e6c3cb8e04874f2e641d38a4904fe2fa227cc70b0f720d743d586d50cda0eac46b88e7117e26cc45183cd079e1a3c3f080bf0bbe0ae415b8e1c882300445238a5b14421ee450d835d03ce1fe45158a3d0a060fdc0ff81ef04e22fcc2f78b970afe1eb45cc85b1095a235c46e8be511ce24ac52b83cd079e129415c82b302ee163c2f3827117e617bc53785510c6a17da16bc5bd19e100863e98021182e22420fcc40d162506960088a011436296c52683f70a0607e4510835d0f720694509895711ae2a6453a88e711e62e8c20883cc834b286c52d87f9002229345108a4707ee067408981a514a60b5c3cb89a70fa21f3c2bd85bd09e22924296850d15622a6a16bca5b0e16286c3fc8011149a28843dc835d07ee2e5c54d8b9911ae239c45f89b3079a0f3c3f082b905ae178c30b84f90d2e19ac3368a570eaa36545f58874834b004452381130ff209c42508dfb17e62b6c0d285ef8f2a1e5c3e886a5131613c20d2ca3d0022291c6fd8a1b14420d7428187f9033a11840a78a81171a2e5c02c84ad15361eb45cc85b117ca0c9446e8a57055224ac252831f053606942c6441185ae119a0fcc0111436296c5008a470822284c3fc83550022291c526850307ee26844ab80d511ae237454c8a75110223cc5d18ac108ce092c529832517e60abc01c815b0b4a07e42bb45ed8cda162623786968b033cfc4d1455b951e33d2293c9e71515144e51c8ee68a07291c08f8129149239442de898488231034089841114e222440e1c18d0385119612c8da286c7190c6c943079f0627ca169cf8313c50a1e1438c8313e10a1e1fa83ef13c901ce0398e9105a5070e0e180a1037d069633e85410f4100460d280110006160211ec12915f1069652d81a504790126024826b006d08f600883f3142506960088a5b024f0fe41fb83e1177a2882008c0030022297204ac5ef0c95008640087591266224200dc0e71b9d004600883c310e2284c00d85a50b6e16ac5c28a3d149218e45fc8f8b0a6a01545388667015a0aba00dc01110e20f0c50983670036293401082951c362fe47a187551666346c3bd40218042004400d8a4d10e20f0c5098003012a2e1c7a18f8314ae0d9c22880e70aba053c3f286f30e461c646e08a530cda112c5fc82d1034a049c2e98a4909623c7c51e86d5175d049e5fc845306ce049c65b8a95030d069631f85ed12da35243d041318a6e1df2093c3670bb212bc7c585a10b3629c41dc879b1f0e0924724409596f2006e00888710786284c1b3802103ea000c230814f0036296404a82951be2112c5fc811f144202343fc8a5b170e3e0c2328a01104e020437980db149231c41cc824b04e21cdc275852f047a19943ff854301ce2004367861b0946162449f8a8319b617f44a3894111860bbc17581a505720acc4348a6e81b70a547c1845116e229c41a940958022006c52c88710786284c1b384510042039c001855d029e295c3fc8a5b170e2fe404a8c73100218e431a8a49096225b46e18a531a921da43d08a3d0ab614d402a800715f6136a04ac01b0ff2296c0018e3280370044438801b0eaa1eba00dc01110e200840ce800300362e1c04a828680370044438802101ce07d452d861101b61bcc2258bf9144202343dc87e1146a26c44de89b70f2215142a388e50dc624d41e681b319b2006c2b540db802221c42298bf91666268a008c011149a20540988003004200445bc8b87149a2e140fa8a5901b61d546ca84511002186c59987550c0a245c51e8cad14a638a449a895d1b22196206dc0210022293430280e703ea0c1c52480db14b2295c1838a49004200445bc8a4d0c0a2e1407381f50006020468e86f30e56294c5008cdb064e0cac49d893710961b8c5468c9302ba06cc556812715bd0c1e0018021033a00445bc8b8702622964172c7e90102347438c8dc10aaa18fc2fb83d5163e002c1b98685196d)) (q (ReplayFast.packedGroup 6 0x32e1dd82ad019618620a4c48906ce044c1cc800b047608042298bf90776153c2b68053029107d60898367073200d41cb840d1cca127c2758507036a07d2111c57b1e662d643d042019cc231920dac11319d20d9c64e8451073206d44c68a731c0609bc12f800d1632050411680ad014e07e61dc82ac83eb0d9c0de8b6307762fe414e829f016507be34f87a083d709c415741c384462c3c5a94189807e11d426441279d0a1d2a071c7250ef901de38f8bf080e708c4410406583122a2a010c02100ca01cc52c8011148e206c3e387e908261fbc6248b570fca1cc439084f10aa218d44858b1f000e03142bb82e51699019652d87f914b6008403280771426038c0fa80e50eca0fcc16a8bf9011a112c51087b906ae0c044648a7b11ca23dc1e683cf08ce05e41c040e3804201944f58e8706862fe410e85391546302c3ff8635069213c203bc011148e053c1b3826907320454080800d01c6215a032c0210fde286c03287c7189227ac0398a590fd20f642128a1301ca2c345248011148e1f1c3f48425029e0b5a039c72b0101019652d87f9143607e452d806514260d541f9802106862924039807704960ebc06dc8c915322e6203bc35502521eb40088a47054e0abc13f8039075a235c46e8a7511022a2c07289eb00ee29341008d8880ef14cc2e4851280e70d541f98343149204a43d68011148e053c51e85b100e6294c17c89a111ae237406a80e901b229d4473888112560e14125825110562224157803902b6079c0f78ae713d601dc51087b9079e060c2f485e70b1501ce1368727143e2a5c356849900b1019652d802100ca294c0fc8e8700420044523834300e60674230814f01b614cc2e48c110531036e0108011148e0d0c03981f504d2292450d8461147a12b406d8a570eaa29e41b140db8b6204a425286d50f7635e443d827f1daa056a032c011148e049c134834301b6070c03281f500e5070e3ca87d10f9e117478486aa81c7070c3fc40db868609a466787270d5a1ddc39988d50efa123c3ac829b14ee14f2039c26905aa27ac5de84231b7201cc56d402181c6008406d82d903d61f1c54387e883d7004452387c7029e0d9c42b87a51c060e64138826f03d6296440d87e5058e15ec4c582e483d70d9c3e388570f4a0e6413782711c061e840f5835f0bae0204266839b1a910d7e42b83318f4a3dba0f5cbcb03d615ec172c5c9093d0b6652d80db004228040088a4701c6118416c8a13102629343fc89eb01ca07d41fa8011148e118417285c9147a12b41cd8a5707962fe4198834f0aa226941af838c87971e543e987d10f9e28842788bb7119e2a341e283a714a50f1678488ea86632fe41a789a506620e3652982550ab60e321cdc2950a510cc65fc835f0c6a17dc225817714421ee41ab8c3d176d0b964f580e51492053c17285410aa22fe41a78539134a197c30d835f14a609541cd833114790e6e1c688cf151a232449e80470b6223842c384b509721a621afc539069e3a3c2c043319e3e1e0c25842e585ca1f443e784f10aea14b45c7850d108628e432f8b5113450b965fc834f0a72197c2ba82e50c6a122477c8a7885cb2fe429c865f0aea3b3c31a8c131336127c28689a285b31fd40ffc44b0861036e01080e303f20044523814f03fe296406d82d79dea206a06dc02101c607e40ff8a5908c2206c22887c70c721f9406d8c731db907fe3e387e9150e1f1c5fc80870fde0d9c52782e483f3296c4088a5b002229640e1ce870afe07e461a82d7095d043e0948bb881c7070c0108a0113d6038c40d832d07ea004450d87c70a061fa4087840f10e6284a0d6c261054d043e50d846114420d7c74d8a4881c727ac0fa83f514360044523846114b206b40718a1306aa03940878a490252348c43e8a750c2a0e345dc8a53049628f43918d6281c71f1c0088a4714b21fa44f581ad0c9a286c230814f081e043c2738a21149207fc25985af02521eb40fa8e9b06ba0c9c1d588dd1102348c0ad80e3165a188c0bc886683ff1f1c3f283c50821043e3e3810e835b29640088a4714361f1c3ec87ef08c2293411485030fca0cc46e08a490aa218d42fb8177035a0f5451041ad8f5a07d41fa8e9b06ba0eac46b888f11ce0f2c15b82d9102e06b44e780e31add070e52d881114b6070c5298a010042204c52c8a1b0022291c230814f149a07fc52b875514f20b5c1b184ad0a66172442143638eaa2f3c63686ce85af1d5431c8ec91982113c27841ff93d6293452c8011148e11840a786af03fe28f42e48c35053312c414c41ff8d5e004452685030e160fd40fa84b3095e07e436a8d7904fe12942d887ab098621ec479896702b6119c67a8039123107e67768a468387280401089eb07ea296c50d81c31426204c0728a8b11922a641aa80470022293428183aa838727ac52d881114020fd40fa88130022291c1388a5917e6070c0328a4c83871e545e240658022291c25081f914ae09c45f98065038507e65f28ef70959070e51e80111436140c52386af095e0b5c52485b1094a1eec43d88f302b6119c01c832505520c7c14d406586d6235433e87251dd21e82010c021140207e476f8011148e1b9450981c314a60194526820104aa0fbc3e3814f03fe288459388cf14f62a3447b881514b21f946e0855106c62ccc2288bf908c60e6c23344638f8e) (q (ReplayFast.packedGroup 6 0xef441043c589d60f1216fc04705bd0ba62e482e896b30ef473d4b578f523ac21cbc3bf072d2d4e3818ca49183021446042f18f460bc2568c5c715a128ae1108a2a85f30efc17c4b518a562f8a30ac3ef0c2929361df8cb287131f641c443db8b920f6a0e1c087038512de2e684b68c9b1e8c52e45d18c9a17422ecc64d0bb1174e32685d28457193411545d78c9a175a29ec64d0a7914ee326853a8c93193432446478c9a191a330c661149919963328a4c8cc7198c526465f8cbe2932334c6691499089e1138a4c841b0834526421184222932109c213149918ce3198a4c844b089452645bd8b7a29322e1c5c31499196e32d8a4c8a5f14bc52645398a72293232ec65d149914d629a8a4c8a6714cc526463b8c76293231ec63d149918de31b8a4c8c6b18d452646398c722932296c52d1499086610c8a4c843b087452645cb8b96293210fc21f149917262e48a4c91631cbc4584b4988122c325a1c4ab0d992afe1fd8abe96830d345e8471380060082372c6e50e250e8e24785cd0745212e781884a94971014525474b8956355a002c0050e952cf60288bf896770dcc7544b35979211b2597c9b315061004308878a965b097c1478d9e93a71a0414789d2964f0dac12f839896430a3c27c43ad86ba0eb258fc2211f652c760258aba962702ac0ba420b84163a0a586c34d09852c066118bfc95f319b47348cf495ef15fc256898695df0a545ed8bfc95cf03cc3088bc695cb19f40064adf891e33cc577857a95bb19e43d045738ae60e62568c4ab0991071e1b381c695831d5440048678b7e219a55ac7c90cfe1d3c3784ab1852a249c2a98ec495470d3438c874f0eed2a7e3de84b8889f17342274a9b8d022a6a144c9a9141a0a240908c9495370dc43d044f589ea12bc6d74a97852a250442583bb007231d254ac3fb1a5d2a2608f8956950f02340454a85852a13e253cc3e5071529de1d086c094e7305407a8cbe94db00c408b4a57894a1ea45f78e0d1559293e49e8a9d1985292e1a284c3041e0cd2515c34b17e927fe2a787a089730fa425c49f3851e1b3a4f8c5bf0b35054e01c81528b8b2e0c09f85c5149527b629b8d8c93cf03941ff8a8a93cb360c2cf49e3883611b24edc61b0fed1e2e5d287e08d5f1e2c3c88a3488af1abc22b46198d5e18624e9cedb14ad26d63578c7287370e6c52b45bb8b76295a171c2e314ad26b659e8a5691c71abc47149a79c4e295a4d2c6af1a91268e7d28a56932b37c452b49879c9a295a4a4c94914ad26167a48a5692e71abc79c495d95ba295a2c8c59114ad25065bd8a569267274c52b491d923a295a493cf2914ad24665978a56922f310c52b433f867e295a1c1c38314ad241671d8a56807700ec52b483f907e295a47dcd1f14ad23e65b98a5691d7311c52b48d592e6295a45dcda114ad22de6ce8a56916339d452b48af9976295a447c98714ad1a9e3538a5690ff304452b487d966a295a43acb4914ad21a658e8a5690cf276c52b4297852e295a149c29314ad1b1e3638a56851f0a3c52b44ab8956295a3abc75714ad1d763ae8a568eb71d6c52b474f8e9e295a362c6c514ad1a063408a56852b0a5452b46ed8d5e1bb23afc6af0ebd0a6e357829a8da31b4452b46cf8d9e295a365c6cb14ad1b363668a568d931b2452b47558eaa295a42bc6af15291a1635786848cff19fc52b46798cf2295a258c6af09611d8e3578762895f1abc257484b94da295a421cecb0ac5209e1fd87d490471c643f2482186aa0fc460747178e2e1dd240dc5fb1641205e1f28f4a8f5f06a40ad450b8a1614fa3c1c4a9120a0a223b4c0e91a21031606281de8e9b09540da47318812130c1a587de82db01440b6472180062e1a38fc3ff0c2230ba36ec0571e221b72049c093098d1c5620f8e5c8dcb119448d46dd8b8e2fda1a2c46d068a1f7a34fc7cd08121fa2333c35707ce0e12321c40706a2086c3ef435188da0d443ef46198a6e021c3bd8ddd026117be0258dea835b0a340d645eb8a9e17042bb4593881e27e22c4c7650ff116061b6871486c305ec1b04157824a07a40ab456d807a21020dac1b518a1156e08a839c8a5336cc236451d8de611bc34c4513851a394c5fc450383ee2b4227cc057055513d602b85c1027e283c798817089cf15542cd8b3b0c7e2d4a0efc5f103bd136e4988a9905f1135602383570f7e2b12269c2731c5d13262ab81390b3d09ee24c827b1ee61aaa261c46d04421f7a25cc7bf079e29940bc817b13691286110846c891322fc4518e5708c7152c2a48cf71c3a3e2222eca2d153e33d20afc15f01863422227c51d168e372a211ce2d025221ca208c27f1289103671883cb951e08c2010c02114b90c6e18d86f0875b1ee4562439781ca348a1c6c62302f2163c4a088688703164c25640eb81d626b21b1c8bb07150d7e30d8d4e8693345c3f042e58a6e1dea16cc2d104910b5e2a787a106d60b1a14cc17b1055099e39f88b084630d5c12a83e3070908b61b38aa4844700844ef420197b62fe20fac3d306360b320dbc4eb09de1cea09ac007001604d413e80f902d506d64ff8ca082930a346b441139cc605c2065c1130196380c2bd40cb86ce044c1cc80cb04ce1a7c0b285530445032e089836707320e5c0fa814902ca11440da8e03028215dc04585bf0b9a135426980cb053a02cc0db83b91631) (ReplayFast.packedGroup 6 0x70c0b58a5f000627ba52fc13f141e15c20dcc3d9027e283c16a83f507ee06e450a8287088e11242b88d15011506e60dc80031446112c52f4a79854a0d3c5fc486d8d421df2425c37316b6155c14881408e8f042447643338666390a1b8c34f09fa14e43a34311809637f20d6c371051a098461d81ad06222ccc1a1844917e60b423a3c02d13051b761ab8d1e84bb08945ff423b88e61c3463c413b827628f453c82170476041c655423b94f234c43a38a7114263734529884b0cda04ec51e86dd1492291c2a1886d0ae208ec12e8b41140229647188967088210d452e84d5144121b653c8217027628f402b886d17fe2c065fe844107722f6c6864a799a621d1c5388a131b9a294c425866d027628f436e8a49049627ac21a8a2114f2291c2a180f30b8a232426a82f494f334c43a38a7114260d5c6e68a53027628f4425855d14f20354691823b04ba2d045008d1f14b129e609d8a3d0b9a32ac59c822505222d042288d0c90db10f4587816a8e8f04ec51e86dd1492015c698824b160236c409b8a13148e10f45878d2d02d6035407b89eb180624ec4698ed10b8b0d5c53c413b9a62092c42584b3095e04ec27a813f086a10f47818a0f14422c3c0b9816b0b4a17e406a8031148e306c2b8800d142627ac2208bfd0192388421f804706ae0f943028a5d011a171430d838b0f7e176c46488d111ca2b8c55383cf0fee15ac0bc87450e8e11c457a42f5888229720fcc4a517de3834633413b9e060bd409d8bfb03f10bd621e8b0f1e0605cc5248d450b96291c2a18d31087a2c3c781816b088229742d280d50496212c5fe8435011a288417a8a5910da294c138826d04c2284c50089e906ae0f8c4f5838b119223444728aa71afa136a17acbfd069634c421e8b0f1e0605ac0188be518422fd417a81bb1a5d351621e8b0f1e0605ac25985d1141e1ae26a0cb0b147934c67888f030a5211a41574d2f997601f2696c057106605ca695c4411a192ce65878b1f167205ba691c6b9148d347e1f18e0a9a3b294c5098a3d1492291c50089eb01e606d2425cdb31095345e52e8d119006296a687c5cb148d34365228a58962715f45898e549a1719fc37386ca8b3716f42a7859a9a1313f4108808a9a0f17e4679c801104633cc3314d0185aa10aa67ec80119e72fe444883230dc133c627e85350cc1339e29a86688a3b14743f24cdf906614fa667c32b064e2112666c5c9198714cc3344cbb89d614b433281e50c9532e65b18664996f172c5664bff90662ffa659cb1f0fbd2e262a5812b0b150da61b48403171127ce33c8b4713e60032657c1bf00560702656c28f00192d7e1398b5e993f007464f4cab80ae17340ba4ca981661df4288807c994f14b424e4bf7844e084c0458bb58eae0a4c4ae4ab186da3c724f2c0471769249e3cf836d13c9164614a892717ee2ac42c88e1b0aa60c5c59980131b9a0d4a163c00700160404163857b0b92127a574c41b18dd156e57489d514e2156c006431386260a6a652c53309c1289e1498a2692670d9c14a8e1b1265327e38686fb1c11326614a88b6992b1a3c07880df197d324e1b58398838f09c4004804b0bde071c155833b05352c0607c81371601050609b80f71a2a05040454911894a26c44db893d122224d45f78d5f176e047c77e4c8f8ea2330431e833699130874045486984fe047c4344c838d46141c3ba4c818c6a2b0231dc2130c76198230cc34f0c312d76419853316b931de046808297cb2f946444c738a461db2637cbfd044e14a2636c8e509b531a60bd817d14fd319625686c898b709a414a8343054d31260f186629487089c521459b8c72166a623c755118d0a2e18182fd01420a2a622c5c30cbd310e1098227011530f6319865e986b14cc26f4c338a721982616c41b14c5276e08f89db0b392a3e54783a6984314e45fe4aab8f722aaa60fc0550551305e599877a98230ffc2934c0f880a0d1411387de981b122c6564beb8be219225f4c5330b8607625b1c22704262d8a5b5cbf316d5299e2a88a6697c705ec06b81ae921324244aa47178e9e1c5a5f0c09f054927c62a789f0978b106c1ce490389060b8e481891a85af0b8c16b40db86ae036c1c34bb78a8616a42b2448b89162f824bcc979148d1f36296866889172fa45348beb083e10841ec84f3178a2edc5f1824b170e1f2c3e487cd0f621e541398261001a02d42458a21148e280450989eb147a0d5c079838b1192233c47283cf079a1ef40bc817d05660ae45378a7f00be11e42b64c0b930e0a545b884ac97ef0a544ae4bf1901229625f5cbb70fd92fa61388be297cf150c64b8c1e97cb089c5fe4be38f961e546e186a497c32e1c5e7c003145d2f2620d8c68978b1f243e58f090f2a32a43514117833a045a5decdc30d552ede3e58dc28beb14d426c45f38be617d43d04bb38c7217e42cd4b9d8a6a089c3304b9b8a66135a5cbc2711ee12e3e1388bf2971b153c6804b858a72290a5c1c27110e92dfe33c892893e312ac4f848238cc602bc32f43db8c723302174c2e907b6208a5bdc5330ef92de6340828f1685137626f84dd0a0e13c25b9c3db0fd1076632f866903b2089c5b1c08b16521d5c3bd4b6190662d76112866889b70fa454f40838f56020a211c3bf09b50e361bd842283db07b41c64527877e149a032c3bf00c92b9e1ff8ae69043)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x640978a3d0b520dbc510813b145e284c3cc879d094a15fc4b9804b0eca28040018a5d19f205ac4f5842b01aa3afc12d86dd1a6e294c30d86ab136a2002007c5a909fa1b5c252857f12e6012c0a7811f02c62fbc49f894312562a0c45f89131246099c007406789fa00040978a3d0dae0064252857f12e6012c500813b145e000c52e814f00ce05d40b585a50b96047c5238bef127e250c4958a83117e244c49182671cce284c007c5430dae12942bf8973001e38c4529806d13d601a42378563182a12fc3bf851910a2225441285e106b219d448f406d8a8603cc5db85670c2211bc52d803715fa0294036804909e1019e36b8019094a15fc4b9808d001e002409d8a2f0006297406a81090ae2348c4f582870b5205240b1844b07762884215827f04b6150c2b28d371262239454e8a4f0d7e1b040e7867500ce1d0c14c884484b718440f7caff14b505262d4854309fa12942bf897303de047c5f7893f150638fc5db8a530c22296c33180810c6a370a097c04b027628bc0018a5d003215fc54284b1034e20cc5fc84fd0bea00cc0ba406b843227aa000c06b025e0524006804b04d60ccc0008d0904b6069c52c425b868637620d3c13b1e490006025813b145e069c5298747143e3d0c00041a7947a09ac02581a7025e0ccc4c689eb0032291c2a185a908ee096c152827f052a28b4736897501e62a0c50985631f06184452d425b825e04ec517834300261a4c52c41a7809601ac09d8a2f0d7223b4000831106863d0a0a4c12f00d604ec517800314ba001c1b98137089611445fc8453131a01441a08149034e1ae458c819909d6284424f8b4c834f00642bf813b145e000c52e8b3b052a04bc5fc84fd147a04dc1a08051148e17440b880d505ba294c50f8f42829304bc09b813b145e000c52e8451131a27ac5fc84fd00a2112c51080191032291c0a4824b04d2284c60180f3159e17120a4c13b145e000c52e8bf9025e114427e84530e223d0a097c06b027628bc0018a5d003204bc09b844b17f22884028834113d205ac4f580d501f2348c5098001180624ec4698acb0b8901ae09d8a2f0006297459e806a825f003409d8a2f000629746ff8bf880d7002c146888717f1012631a86648003000427e821101160ccc135829102922cec00640018002000c5fc8a5c8003284c1798001052a2cec4434001906628f42e58a47010a052400c80011bfe294c0068137167605ac13f80d51cd900064198a3d003212940018a5d0b96291c2d2808502920d0404682d5008e053c1cf8687143e09b452c82a50dae09fc024811f02d6112c4f480d5144227ac0358d37176e073c498893b153a234c35f86c10b8a19d43a1885d108a21dc454812f0002096a035c61114b61c840d34049868209b4152827f143e296436b8019094a150c2d2808502922fbc6908a4f128e250c39f890d1262248c35f878f0cea01240b5844b13d2035451089eb0ace2edc64b84790bfa2ea463480c0809316940428149068204dc0b1800d00d60124059846f05750bce0f78137010a05246ff800c85bb359c736824b15750b4e27e8668857f325c64881c3912a36120dcc057106630d20a0c261129904ce4f680350e2103f60be817915e901ce4f687110a6e2ccc43640678f1e1e1c1e74019949204fc03385c7003212bc14a8a0f16e20cfc00640198282292403385c10b8e16940e181b901fa04fc2d1861b03ca0b4c1b98b7110960a4409980d501f2000c51e8a4714ba27ac509844b0ffe18fc0fe860514420afc4b1895b11a61b8c54185c50366006403942d3949204fc507800d149204fc0a085a30096003c0f2861b1492019c2e085c70b4a070c0dc80fd027e283c0018a3d148e29742258bf90ffe18fc51089e913d607f415f895b1506258c3a38073948e181450980f316fa2e9407983570c0a234c47786e30b8a06cc570817b079a0b7403942bf8c0a07f440a865914b2204c28a8b33057d050652480670b4a070c0dc813f141e1e7c2a0855716b60034148804b1cce33e40018e51142629744f5844b08a603cc3028a210aca24ec4698bcd0b89019e524813f141e0c1403384c90019019e5248305027e283c0068c0905a60bcc78281671e6e155c5ad829509ea27840578215011a035413f81d713f6079c0e181b901fa000c2578a13148e29744f5844b1bde1ffc3028a210282294c03386d31d81019e3368357008e12bc25186bf12fa25d446986e3150622fc1c5824b04aa094412c818700ce36d452c430594920bcc1698f0502ce27ec3c042bf857e296a179ca49027e0ecc71e42d3949204fc0b98c3100ae01446098b5b05220a54169808a8387292409f85f90386304c5ad8291052a07bc4f0808b1a5a0b4e0f284af185507be02884fd02e5070e52485f9027e30c417984fd076627820dcc13b145d050615781ef09c104ce78285f9027e155c0a080d31c4207742f88beb0896066207ec3d91ec203f409f813b140e04cc50e844b088e1124519808b00a2070c0b98ecd0bf104ce07e813f141e04ec1e383e3060a27bc4fa40fd87b204fc5078133078e0f7c1f083dd01fa3a7c4f78a1481fb03f47a382d281fb280c07e8ea2826706e4099800314ba112c1838389144504ce09f8a0f07e2281450a813313df212c74b800c87e3112c4f783f10006285a4f7c13f0892111c04580510896) (ReplayFast.packedGroup 6 0xa9c53880c316e20074517800314ba0e6c10084ac803b0a541b38e1b16660a9c138893319322ff422080a71a36297464e841b14b61df44028cbb0e75003e5008a59052a00044ef8a13008e003c0108a2f086a2bbc1a68a21147a250415682a71c020d5c01c80590882023452e802d07c6092c2a78b71003a373400685b914a6090448c888f0706128c39e8033071603542bb40338f7e232446888e515c6245453287f705660ae430f852108e61302016c96d095a261c13e401d8b7a0072010c0030786008200ec295069a2f945b889411c0211ac00683bb17fa246468d85990cc1003e509804714b20a544ef8a4712f20044517843515de0d345108a3d12820ab41538e0107c60d5c2db83bb0072092c02c8441023e0e2c0468a5d119223443df88e515c6220455383cf079a05540e482b3057220dc4ac898f0e921fdc5f38c910ca618b2000c00f14b2000414a80368003000409d8a2f001e01d452c800314ba00642bf84b10066007451e8057006e0a4402984530059019e60180f3030100b65998711011600b44eb4053801e296400e8a3d006e0a34148800100ea00642bf84b1006604ec517800314ba114c0c380691666022c1378537117a27b200ec001001e007452c8075003215fc258803314a625cc500813b145e28841ee800314ba12cc16784a500a609fc148828d145a25d44bd88bf125618740338a1308a62ccc045806900a2291c2e882dd1126319c05b8c9e80d30d9c09d8a2f0006297422986b9019623b43fa8e0319ba0034218813716321f1c0cc87a109de215a033ca2d12f624ac4ba88bf12fa234c36a84a50cda09541ab81a51cae0e2c38686fb016e248441a82b70471014e000800f003a296403a813b145e000c52e805306ce304c0258a7900620ed40b58bf9042a10ac5318aec80a704ec517800314ba2cec00c857f09620004007801d059e296403a803314a625cc5008a2107ba2fe41dd808d00a2047c7c3824b14e2284c02986f30e16020452d405386ae1b54252845d034a259c472893d1a9616342c7830d0f12188c6028126803b296403a80190afe12c40198a5312e604ec517800314ba06e451e801d00a62fe41dd80510a72047c7c382d3049616942e581f9148d014e09d8a2f00062974609804b14f20dc45fc4037827628bc0018a5d155e2fe200ec27f14a600642bf8973140204ec517800314ba1294516897512f62a0c45f892b17f214e416985a50b96291c2a1889308ee32846338f410e1a1bec2b180b7003a093c2ee8a7e806700dc0298033006e0a4468481ad027628bc0018a5d17f201441a78539077217bc3be80b313d21c9403e4053806e0a4409d8a2f000629745fc808500e500de0d6813b145e000c52e8b3b1b9a00340258a78806706b4510813b145e000c52e80190afe00cc5fc808500a20d3c1dc81eb055e27a4509824b1b9a00dc2e886b9163205ac0cc80af0be61a743be403793d227ac0b98171015e0354691877d0c0a1bcc3918e7f14b500ce00c857f0f3a0dcc60983b7168e373402585d10d5200cc0b8402d8a6e2132007c13b145e000c52e844b000204ec517800f0eca000c52e8bf900a200b4005813713d200dc529827100cd00de0058137000e1a1c13e8c1b00d205aa016c13b145e000c52e8bf900a200045008a2107ba003c125832d003215fc5388dcd1426294c0238703006e0034016803100a605ac0ba811f0b4a069c5ff85cb147a291c68e8543170211dc0ce81c512ce25c44b7842d127a230c55387d9162a0bac17785630bba0ae4280894e80a704ec517800314ba01a45fc403794023734529813b145e284c0018a5d17f201445108019141e047c01b86dd01aa014c0ba8069902a13f2029c04707ba0cb40348a3d1636150c02940698b4a1c0c52b88151a1d00de120813b145e000c52e828d17f21b2c3fd875b0ffe28bc2c48a5b102a13f43b286650fca14bc569400f800204ec517800314ba00642bf800f1826114403a8037052a13e459d84ad00d2003201bc13b145e01d40018a5d17f201443b28037001a02b409b89e900cf10ac3fc81ee806f00dc529813b145e000c52e828d028100de00c857f096225cc500813b145e01d451083dd00ce150c2ae800314ba304c5fc8051065a1a1c01b8053142602b4507851301620e640b184d91022296c3e38afa815b3dc40064075827628bc001806d88962972029c70304aa38c44b888c305de25bc55389670cda02341ab86dd158a035407a80f30f8631fc4f5847d0a023adc0294067827628bc0018a5d17f2014403382aa80d31a0448e82d880cf291c09d8a2f000629745fc8051051a0034691813700d205c2007c13b145e000c52e800f17f100de51e8a530e06362c449400f803215fc000812f095a28f40258a01001e0a544c382a514a602b4051806709d601b42ae849b0e8e00dc50980d50e9901b609d8a2f148e08d4034c8150b95019e025800f052a0a94051813b145e000c52e80190afe04bc256891d001213c40338a471a46125a033c007010a04ec517800314ba003c14a844b033600642bf8001025e12b448e84f11402261c529804b054a02b42ae87471426095403a8d1c801f069c27e800f148e172c11a400f827628bc0338367142613f40438001025e28f402580091402000c52e801900d2003c0ba80d50ae205244f5406986ce)) (q (ReplayFast.packedGroup 6 0x12220b8c41d140219a438582550b7a117452441498c322ff201bca63006e296a04ac537118100de52e880517c90076000802d002601d4029803714b60074054803714b629645238a1313be28046868a5d052231bc62183d90842102421f83b317fa27ac51080e506ae1efc36e809514a6122c3f28dc30aa21e8434e82ae806f00dc52c40cf8b7a2baa054c0a9019e29642208d16819f110452e80a914b620140678bfc825f05c450040a99426277c054812f1402110452e8435144234fc4f583e517fa023430c8a3d029205566068a52825f107c3958c7d08822ff414580af0fe502a6768844114b229743a08a1306ae277c076804704fe069c529848b015228f42db86d707662ff40468a4518de108420f89eb140207bc1258253049a12e4474893512ee1af4360866b0f1a12943d08567149215542378bbc81532ff450980ed034e294c6f68a5d0f7e0d5c04680551c96092c1368a0107c634341c58c6f044e14d44648421016623944f5807d079e299427584ed02fa05e415982b914dd014e03a8053002601d4000802d015204bc5238a1312f22ff44ef819b088210d45108155034e294c0d68a01011a07240f741ad84da2f840d641ef94260d5c52e83e31a1a0e2c63788c911a2108447289eb09b6073e0308479007e20e20e4c02d002601d40548a13025e291c00089790336055452c8441086a28840d38a5314ba1d043df835717fa0234023824b054a029c04f80ab035a28041298d0d18de10844f584db11ce270c3fb861b0cc906b620f8e46834f296450986dd003a28020aac43514420d5c5fe815517b6294c69f8a3d0cda1b5423b89eb02c60f94500836318fa107c395824b0515066e2208bfd024f049c52d418780c631a20b8c41d13d5058e1f1825506c5050637c87090dc904be0548075002600b400089df025e296c5098bfd088210d40468a5d144205046958bdb1a7e298c51e89eb07b2107c500814914a605563918d1b0ef9052607283570cda095436a838b004631b44644141886a28841ab844114ba1efc5fe843f18de089c1ec8421083e27ac50080e5055a025652e8047015601543348665147a16942de861b149202543f286f3026e29646068a5304aa2e440d24137894a1d043fb89c9138e24ac49181370b0d04be03a8013025e00b209bc78d05e104be5fe8441024f2974402810190062964067c5390ef61df4373845680a7014c51e40b7900a2972054c075002600b42208a5d0152092c134827114e2097c5008a530cda02dc52387f50f4a154c1ec84030836288452d87bf0e16200c52c80cf0fc226dc4b5869719ea11bc51e8579100a1722067c7f50836296c67489eb0aa6182c2bd82c7184222d2065c5ab0e16383a05bc00113be01d40548a7116e229242d5827114a6092c01684410c9a29741b383bb17fa047c0fc8a3d17b62c0452c8803015b2ba452d40a980260a9a03ac01300ea0a9c517800314ba00044ef80211426112c0088a470fea032c1b3802d04d209c4538825f0862154c3e387a1134a1f9203ac00113be28bc0108a1306ce0044523800314ba0a343d2839908a609a400089df145e0044523802114261fd40018a5d019600b41388a71072607fc2a980cb06ce1f1c75287a110ae13bc0cc83b90b01004e6d9801280e718dc33240138002277c51780110042291c509836700e6386c0098b3314b101ce146829d0f4a3372009c00113be28bc0088a470042284c3fa8367000629740658e1b0896004c21887c700e608b463887a50a9e3bea039ca2f0006297400089df0042284c1b3844b0022291c06587f508621f1c1dd876508a20d4c40a8a710726033c3f2898b058d00b600089df052a003c3b2802d145e000c008802114ba291c50980cb06ce26543fa8e1b08962fe4039801313f602c421887c70b2220543f286651a161cdc31c850d00e901ce4ef8a2f0022291c3fa800314ba0d9c5fc82950896032c0398a5b086209a41528cdd014e02ac638880f0c7216f4330407393be28bc0088a47000629743b28f830f8e164440a87e500e616f416b402d920a00b451e407f806a2fb2039c2951a161cdc2868073077601d66fc8af080e7304c4b080310f25014e21f8bfd17f62f62016c001001e00b421a8295096601cc529805300fe01d41b38cdd087a04540808c71001a153c340824915361bbc1684075805a2804259807314a6277c509825500e901fe1258001096601cc5298053001e00b450089df088201d43fa841b1a2d01d621a8a21088229743df8a530db21c0c509835707c6345c03a88c9119e239454687bd079e321c34c8d3f08e611ec63489ea80eb284c1f18357071620240728eff18dd01ce14a8c0b17fa373405440538002277c523800f005a280421a8a21052a014c2208a5d00e6039c03f8d1680e7284c1b3807312de2a9c65088031492296c5b8841b167d01ce628824b17923442034c8d1119e2a9c5468db680a7291c1ab825507c625e45c88b52806f200c52e40338be617da016c4411a2e1d9400ec41f1a1a31ba007c2950002277c52c800f18b60d0c5098047004228bc21a8aef1c72250415682a71c02288451e805916e2302c1dd84411a36292463884ad14a6033c52e86cf0f7e1cf400e86210bae1fdc2bb89c3148e25e45418ca0803b0d0c5f282f70ef9003e52c8295001e0d9c4ca8e1b1666) (ReplayFast.packedGroup 6 0x1e443c68f2d1c0d1c4612a870b127624dc4698a8d0f0a381a06dc0ed077e036a1a8c7df044e0d42065c40101951bde1188a208ddf100c58646e58e1211f43068d8f0d2d1b0609683aa8d7b11dc2d980d68d4f201c4644367873204142184005894a0d5433680470fde0fbc12a86151eea232423d8a99153a0d9c1d586bb05060a14095800487370e6c15640d781e6035a341c5af01ca3042099c085026227b40998de485971a0c16586f081bf151c06f85648c4722fc33686ff1ab60d743dc88a30a8215d22c4ca430b110fc63e4862284db09b4500431187e2280216ac31114010b3616a82cc866f0cdc50043198632280234ecc0f14011a6e6238a0085170a2c500469399162802345cce51401194e3538a008c9b20fc50046238e2a2802310c8c714010d161a28a0083eb0b540fa413585aa04d20dbc2d5036d18667c68a008beb2704500407780ee28022f9cc191401046608c8a008bd3252450045e59bbe28022f0ca6b140117763998a008b7323e450045919d7228020cac2d5032913fe27f8a0084f309e4500424385aa090a2c4cccb14010cd619a8a008b0f3184500457197be28022a6c7dd140114de16a89d680df01bc500407d85aa01f2165c2cb140114a616a87388a430b5439d451385aa1cda164c2c9140110a62148a0080f70b5403d42d185aa0b4217fc2ff1401140639a8a0085fb0bf4500430386062802218c2d5086110ce16a843289f71c6c50044f98e5a280227ac72b14010bde17b8a008827104c500440b88162802131c263140109d613a8a0084d309a4500441d883a280220bc4171401139651f8a0089c331dc3ef44db8bf2198a265ccd30fc11326191875e898f0e7c1f2838c86cb337c33243078f3a268a06bc7b90c2215ac49d893511a626dc18385c481830d940bd80d70a9603044a3858c897f03941df89a0860f0c1c34588b2860f24d44db893104a2096402387b906ae22cc56286f90e120c1a25cc089041e35b217dc2fb1401126e56884ab16f22c1c006449794962802243c5451eaa21e449040c382e6030c0ba4483844a33ac50043a38f3614941d144639a121f3222ec9c50fed115e0868f4d17610ba62a782e88477145c11d44539c26161a212c4251401114619782ee88970d7456244498c66198a1e5c3cb16a5111e2998b6282c70d5c0b144418e4a320a13bc277140110fe4658a00887b1c9c5004281850225121c4c533071110d631c8d0684db09b46ec442d898e365c25f442b8a8604a45cc85ab1355107e3d9835d07d628345ee83ce880b1ecc38587e087e3101410f8191038201bc3ef43e187f639aa1efcf4d07390f7629988330ef627ec33443c7956628021e1c68100190eee1cb80e51d310ee63d58d7e876f0d5c1f28e6a876b09b450043b38ef63a4c29e8d1b010e02ac1cdca410535026e33986f68127026c04943899a1219821c1c35d14c90ba62998c3d05d10dce6a6863915aa132c32f437188122dca1b7cc2914010d9e3d58a99153a2d9c35f43598f52129449e8a9d19da3d021a9c5150cc90d1e1a38a00869316c42c5431d880a280218cc71b191d0b3618e82cd06321b2a1a1c41f14010d060728a9485c70b8c243415b8082131c04d815a867f24f42a48ac50bca2d5a199c82b025a2112186c5bd15a9080e37d870d112907c60f8820310b10c1e2a3854514fd003e0078a1a860b0fa43df8dbd0f7a31a2179c5450bfa158a178c20d19110b76684866885b314cc65342d7987214f2167c8d3117e30da080c26102010a461488a46857b0dec15dce2d13bd0a461488421145d0a762dc89de851b15ec146857c852328bc1488a5514c6343214cc01314350a5612a8698852328bc10f87e913f21e5c3e487cb09e21fb45c5898b0a22199407f81df03810a362a785d6850f3d6c5e2427d8f2a1fa2137c29317a109ae3c6846284bf17245cd425b8a9e16f42bb415d8b92299a00fc483003e005c0ae4241821a32aa11cc0510fbd08d64568844845b19f41ba87a084032b642ce41ff962619a20fcc7b50f6e246a0f7c60d1935072624587e8835b122c56e41a78886310c332419b8b7a35320b8c3670f421f940b887a5134a1a6c2bd417186ce002c1238af0829314cc32f41018cfa28a205ec7ad127a2a74527861d0d7e04ac5d440b78f96154467f40ad817a04a42a640a980c2017c029c35d153d00b601683cf0bc617a41a4402d91d2239445289b10bbe1f8200ec745057222744778a648027004c03a8053052200740938a5d0152310c0168269053e09bc05688030a5229645fe84190a7232a2016c0750152049c00e8013005a2ff452e8bc90202296a054c127003a014c1488075002600b45fe80b714b6343405489e2816f02dc093c44100e9007603a8441003900de2e28a20803b0004016801300ea014c01b801c815302bc471403793be02a401b8bfd181a049a01bca5d142609fc529803702e2296c210841f081227ac5008a2101ca09543df85c5119221940cd81491479061e0d981af00c2061a0cdc0e504aa17144678a8d119223941ab866d0daa069401181630df613ec6348dbc82e329745238291029228f4257880507b209fc62183b917fa10d40468539144205c44f580e50336033c524419b86ae1b543d9866d008e28b44be897511a623bc4518bd7079e29942a4854b04a211940bc82bd09ca))) (q (q (ReplayFast.packedGroup 6 0x6e451e400580ea012400284f10a5a29240398bcf14ba00dc52d84a50daa069427c81d501121d6419b41d59a1213e4336852d008e366c3bc873d0d7625ec49584630f9a199452385a506bd069612a8a8f174501d6024800509e201cc5178bcf14ba1d5403a88c915320f744a2827f095a1b3a03ac61509f21a6a002cbcf14ba1d44660863d1666001433f87f518c900165e78a5d198218f430d803714b628bc0398a4900ea286c1aa87cf0ea21b6c02387650cda12c40dc8a3d0daa001418c84fb059614e432d88910116288418d87b90f3606941418489127e3d045238d230aed06965168d05128901265e78a5d145e18d402481a513be004452385c9029106962998bcf14ba18d44198a39071101265e78a5d0c6a1f440248a4700e6172c6794073979e29741118a2e809328f423b855d00922324486807301aa25e407989eb043204fc52485a903aa199428a853906222f3c52e81a50daa37da188c3110fbe2882188c231083a0d1c3e341d58c6a17c452e81bf179e107420386f6827f18cc26d40739262232451e8477006e296c1808ca11442292403989df0e2a00442db8a2f0ad60c4430889ea80e71554319803714b60c0451085f90b3a04fc50d83551516381c1f98737062228ba024ca3d0092277c49e80731442075411283590c8627aa1acc03714b61d941ff80f306b2186c3198a491e822ddc00743598cca14e43ef41d58fae2f3c52e81a5086a1b543368359149101ce02489df008e00dc52d87b906ae01cc5e78a5d0fa2069421a866d1efa2922039c357006e296c1f3804913be01cc1188387068e03cc4f5841d1b3101ce02489df044a00dc52d87b907ce239454c847714f626dc0ea80131436087c12a834d00e5087e30687090fc1075653d89b7119e2a344688aa7006e296c1f384770bb61b9463381a514ba075433186331492150c65085a90e35075623b85a50bf229242a1871b194106963e88c8080e729ec4db88d1154e0d5c3dc83e70f8e10744f583cf12ae184407988b302f215a437c84868093239454c84770bb6011c01b8a5b0e2a004407685b7145e004c50d83550e4e27ac10f8311083a28841f387b9060233141e78945079a0d6c4678177030608cc0e088891056016c232803f108100de3b287d903aa176c606884b08c2161c529803700e6080c4e6881e806f012452e803713be069452381d50f96212c5a58a1306e6161c3998a2107c6328c4688aa711921efc4bc8c0d14a6176c2998877088e19b426a854310ce292243bc4b3127a0d5c02386690cca16942e1861b1492150c1608b150246325c504873b12fd01ce0ea87cb10962d2c01b89df14260dcc0d289790b0e30345298255148e01cc51e89eb08ee16dc54a806980d223444678aa7151a1a2434b486d8eae1dda433c6331889108607380e5141501ce0ea87cb14a2212a01bc84b044a00dc210807285d3294c5248e19147900de17485f903aa212c5ae87cb169606942c38c0d13d6294c5098a49147a291c12a80f3194224ec39988d3006d01ce42581d50fda11b4594877300e51cce425840906a10ba60ea8c0d1096161c3e58b4b034a08945ae84490cc618dc59484eb0cd214e42f882e913d617b65298a13149228f4523825501e6328449d846d11a6102401b42e988420704657807a834b212c0ea8c0d034a2d742e580b6834b0ba442581d50f961fa420483d914a227ac3f286f31696161c60689df14a6284c5108a4904aa03942e288cf151a0dcc0d28a3d0b92333459b85ed088d069607282550b8a233c54688d1110216c40d280e50eca1ccc1c6800e85d3075460684eb0b7a0ba45c6484b80922f3c52e4753856e2eaa0eac04914ba1d4c5e7415f83aa057c12d814a88c7172c23147539b820d343be852d14d21f9218dc75306351f1e112846c8f0b2324472838287ab0d345bd4373802638b2178c66f0df61a4207ec3cd1b7a0acc07e41a785720c12040c3d908421e1454540498102012431a8dc0809301245c281a682e32ca45bd40499096012431a8c5d010101263e3804910021dbc0404049945e219c024801102e2277a024c867009205c627e86648093020443380870f8e2b04425872909ea13c402482f102e2291c3f483d5121505c63e38a81148e1fa41b9855102e23402433c7c719fa1992425c7190101009e3ce8027180120fe33285090a2520662a785bf1cbd1c863dc88e9136e0f341e787e1056605f40bc8720900f1ea448847fb81aa04145ba89ea8feb14cc43f47f399022972344c78d0d12159a26ec5c700ae22ec25584e709b91f760798a9489d313a445c479f80a2030c72c479590761e1e1a1846c820f041c4f5426593d63ab413243ef87de1e1a249c493122d113e247844f01f6154c68c479384c228923c7c3fb1e951e1e1fd8291852227aa062c0c50cc91e1607289ea8f0316b472d46178b92111c661459b843e27aa27bc36b1df5115e24785cd021a225c22b43738b3616f41b984ae82c3058430b84f71d8d1d3621e88ae8e93153c433426d907609b23a3cb7915a2003239fc1091e191cee3e089808e730c8c684473787fe27aa39ac92d14991cce1a68a968bab19a433286330ba91cb63a78b1681c714b4071472b8b7a2e32393c0ed0c220ffc2b58acf14991c8641b8ab88e3729cc26a45738ae61aa238ac70b08ee03b412a87111db2) (ReplayFast.packedGroup 6 0x9541ab800f069a080c16d84eb0f961f9437982f1071603545a6849f005200d415742f18bb61efc46488cf11ca2b8c4ee83831b7a02a43de82b9056605dc0bd817905de3874485861b0fee0c2428d860910dd0b6e5518a63081228841a683570f7e0d0c12a8eff07b2011c01b8dc109e22da43bb84f30a0e1cf42bd80d50716232446788e515c60e0c6de80a90f7a1fdc15c82b302f605f4634861f1c3a15b2101c797092107ee3df88e515c60e0c3de87f705720acc3bc403d8f7e232446888cf11ca2a341c18dbd0f7a0bc4159817b02f205f470e86990e1a0b6c3f88203007a07ea3bcc8251311147628e8b4c80d31de451e87c109d6303401b876514a6291c007834d06aa01a45b486a70a7a0604057878680d30d541a68037148e16cc23b84f503023bfc034878512f101a627a82550de601a43bac355173e0e2c1f18774830309540798b7507f606023e0c7790f962d2c50947a99426106c7084785842e11b23bccaa30ef213c420d872917162da23bcca3d1426291c6068a5309e2161c01b87290d4e2df449d88d301e609542e287dd0eeb28842048b0d06e6277a353ceff0fd9080e42c8af50406331a2cec6930d9d05562a785bd05221672036c44d137e022c036880b14361d8c51e81551962370439184f514a61b5438d863f0b2612b45098a610d9e1a9c30a4155947a1a4c36a81548ec726fc599844d011601b402a84f907361a4a3b0c5cb020e15da0d8c929036117ae08385ea8ebb100c264475b850a32323acc5b117a5192654c893d1ae9078e2a7874913e21d2c0f189cb0c910136026810302e91d5633f86f70e361b4414884ac8ea3015429a806f01651cde29a80b28993132438d47338c7a022a106c66310460834045421d843a19920cec19d1a0110c60ce8430845706741154433833a10ca08ec19d023901f60ce807c80f3067403c4199833a06620cbc19d032d07060e089ea837b06f44f541bf837e27aa214c42913d5083610689ea843b08744f54209841227aa037c06f13d5040e08189ea822304444f541bb837627aa10dc21b13d5085610a89ea842f085c4f54415882a27aa203c40713d5109e21389ea883310644f540f781ee27aa07fc0ff13d5041608289ea80e301c44f54191832227aa0c5c18b13d5063e0c789ea831b06344f5445f8fde117a324c7ef0c911c863f787628e3f1fbc3b0464b8fde192a38dc80114b918f631e8a5c8def1d6c52e444d889a2972222c44514b9110e2218a5c8c7f18fc52e46458c8a2972372c75d14b910ee21d8a5c8db71ff452e46c18eb2297234dc75114b91a4e3aa8a5c8d171ffc52e46438fa2297231cc7cf14b9188e2df8ad681fb0fa407e43bb87d61c821d2c6d30c45014e1f48052869f0e944ed4133869e04ca016c7b7005902a61f480a8803b1f0400e433f8f520cfa09bc7a3026d0e361cf838c82470efc1dd40c182460302215c7ad085518d61f38aaa8c3316ac7074245848a2caa2f2c3bf13cd0b0e30282c2866f1f0419b41d5891607522f0c7ad0d810e264198388897f0ffc25f42c78aa60b1a2c4c5a914ad15c6079871e8a171f5c550420b84d2082a27cc34f05c913a61388dd889cb1eb45c44345906633c2145c9fb051509ee18e8344822b045413d40eb8b6e03aa244cd9b0c3104c61a78130875f2c0c1d744358f9210d21b9c37b06e5121e20b869289071c6455a446586162c22231c871145d113e052850a887f1e944c544358e3a3c8a0a6c14d19f631aa217c03714b10e8e1d1844e883b2bdc00c440b8c2610ba201c63514b90fe601089de87e7291c00889de87bb0f9c52389790c062aaa1edc1af0366018463443c78a5a22d21e2c2af073200a456d425f8cda33d434b8a3d08de097a0d3c35d136e23a41ec8417083210141c189eb0c26069a1c8c7cb16950e1e12a83fd17462aa420242c381ce07dc0d9423f847e157469182c286bf13b41e242ff8afe12cc02b8d411bb2083e5fd820f1f6d076e23f8dd703b60e1216bc6ed05fd0b260ae85c9091e2cc427883c50f362d3a148c63914b909de1a687c684eb0394076829084c7284c50d8e2d1515082e20b883b05f506c616b8774827b15442e585768003000409e8a5b023329643fc8119145d04f621285e10d262b6a08cc7d9101e162468b400184ea10fc52d8001145e105c1058a5d100a120a000c275087e296c13185e513d60d7c0868a470c2203541b5827714a6000450d846100060fe452e81191b36274c51e84af036228841ae87b910260b2452485f90c722ecc2d0879b027a36fc22a42c988ee16a44cc41b186d6102c16487d309ca15c41eb86f300b605dc55681b10dc625c21afc27504c6324a13ac275183609a41cc427595b609d46cd804b055d09de13b868b18360e643ce83c6838b07144f543598f5a0d7445243518eae0c7c36743378df62282188cadb1e9a0c4218dc9a9133e205a18cc58508060b847a6431198760032165c9eb083a06fa161c23f1c8a031c1c88a6c850f0fac510422388060d4210cc27508360a1c012802b0403153441d8b6505f507566e187e4824f18cc10085f680eb1d3c3104005945e00143fc4073879a0f3c161817d09d100161bd8a2f14c20012024c3e70f0a199a002cbcf14ba0124039800507b617e431c84f10a5a197a002cbcf14ba00140938a1a800b01cc03a84b1000a)) (q (ReplayFast.packedGroup 6 0x1eb4523861b0c7a100c58a8199023e081418380f901a5081631e8013040a20f426b40d38f361e740698306848b16a423b8543150622fc65082f31f423252078c0f108cd06a600c8037145e291c00889df0db228f452c818d0026286c52480911c22284c20787d910c2294c3818b8703ce06a4335866d040a1c6c37b883e840b004c31e84d70dca1bdc0a682d1011601440b58c1b07260e3c1228248835316a423b85431a6606a45d740f18b5211dc3d6854311e623d454c8a83117e0eac65082f31f421a3c09580f1197d02463d6832d14a61c0c0088b0304aa0ef430a83551192233c54c89dd0bc20bac177809100c2017c1d483ab061608cc09588548123294c30a8a7b11ee207c51088cd05660244102418d803228bc5238a530022277c0c682038bf21ce20c6c01113be004c21480011426286c5ac88c914c203cc581803714b21f64524854316ee28f40c6820308fa12041b3841314410d9e02383550cda2b1454c8d590e7627443e1812b05d30a0c53f420396b2232402383550a8619b456286d3119e2a344688aa7153a03cc2b3868f0ad21bd438087670bfa1aec41785831ab21f120c6c833170e063438d886d0422198a0c6cb87080617d43f24019945e0fcc5238877031a17e41488c090afe00645178a5314b600145098a7104060ba451e881114b213f442086e085d315fc00c85f9052212cc4088a5909fa17b442086c10d2621e422a42038f32202c1b38f60831b004c52d8a2f14a60fdc43f8a5914360014509818d0c22080c1c48a3c84072924259884308a612b436a863d08061a4c4d68b330b2d0636524854314a61c2c035810517fe28f425685a90b12063433285150a5a0ba4349820288a716a423b85430e16210c44186d50f621e1a0c6c7ad0c3618f432d8b33031a28841ae87b9110e19b42528452910f1a4c3bd488399a21f822c4c73f02ea05bc08f85890d26269c367800d053e3dc243fc811145d203602b88331aaa34b20c6c80d073a06fc0c68a7090ef294c43b8a2e90f312bc3e044fd89fa30ca43bc3f300260004509800594b6001450d42cf928e0b3c49f483f907e1f9226bc6cb063e11521c4c533037212c41c484d7182d210640588410bd921c62c483a111251b862f683230dc21154437c1e11a5920062e58cb710011886349862086ff11dc2a18047175e34cc347837f0fb639a2212ca5b170e10943f4486d90661b946848ce70115210e2a185a91085104e5c384130fd1210e38584771086385a432c6390d3617b226cc4b109b10e2604483888e732e1c14885ed0e72198a430ca1314b621365c384270fd11d5631c875488532e1c21487e890970c7c0454841864626fc04542e585ca1332169c5cb05a520f63728d08871318f41c447dd869a1f7219ac46d088a0cd2414c52f0cc9207e5c386ae9003198c10881968dd31ba437388ea8fff0a0c43247fd8c1e018c2388c970a3224d428247f381da1fca3fac225027d1fce2118cda8a4b149402b85368fe302a416144a1965212823f7c34d099d1fb620c821708da111459447e38d1619923eec6930ef61f4e29c84cc8fa3086c23647cf8a2201e23e5c2271a791f261a584cc8f8317e431e8f508f0f1a4c38d42db8a2e0b6a3bcca7f18d21f0c6de47718b7a292236cca5914a61b6451e47478c7e175a38cc679115e14a437b86390d8f1b242f684ac862700246b083130bdd155e2ab8b5f0019124e249874684df09bc58746c58b7a166c41e81c48d5f10543f44681823e1d22169c4330fbe14e4169464194f625ac6b2461f886601f43ef8539145517b6148871a861b0a4418645d3825a070a2e6ca8b053116fe52380f313be15b43578c5315ce29ec3c489b7116515b669289de8a3711dc06b44eb86461c841cd84d180a21332267c59b083211b2266c4450886022a248ca5b147a294c509840511060e9a234c5331609118e18f829a87c7118c4ef42f182661fcc278420382661c6a0f1c77b055e14e402c419394b629244ef87b30c3104ce321863909e100d61438a5a801f00d40078e9480d328841f18a12806b003c5c3869308d6106c77f8343088a2ca4221808b05ca303438d87771d261dec38c80ab09e218fc29b82af006a00c45a685ec801f003c0348dc1162d01a6007806902662ca4172877b01160a4c36784d1144d04ce0f08085001e3034178841b1dfe0d0c2048069006e04cc3cd85510aaa1b24234846b17fa1dec18484cf09a214dc7168c3113bd04ce3e58c62801f01a43a7800f0a561dbc5a284f0822f13c40c98828801f04cc1788b690fc61ca420d8eff081201a408b800f0b9a3692007c06915de00dc00785bf03c5003e60682f11dfe0d0c1ec803704061d945298a49001e277c12a8122822f2bbc3a784f10d8e1b142a88b41099a1e840638117028b00241bc413385e2106c77f840900d200dc577813309561b1c1848b41057504ce0348b690ee20bc43f187290eae1d3c606841b068600dc2488133028a376402b884d0a6d0516278808b0ba61554320814510c10cf619e886c89af1d5c3638bdb0115124626b8dd109bd05160a2803a876f1a0461242f19a860bc2184ca47149228841db8a1285e301a469d84f10a561ca45b4406980d2080a16dc70d0c12018c239886e840730b45094069981a01a401b8765008e294c51e8a6307b210241a18eff1442) (q (ReplayFast.packedGroup 6 0x14f4057838102d908c65178f4300090856113821514b213d47194215945e2054002403b8aaa18fc01d4103820603dc0064209842a0824045422794b628bc409800481e316cc664407190ae1e82002c005038a11ac0028071044e03c417a81c508363bfc1ec8e2d1426286c1018872844f001403882f501e2294c0e2841b081228841a1803714b2284c1068e2d148e0a441e58a3d0b86198a078c00500e2294c4ef8731038a3bfc51082250f2a04ec3d480f1148e172c33182910f3e1332078c255006e296407985c50dba233c5468b53147a03c46968bff0c7a0a446a941c58f961332062c1c5018a0702106ca211492284c50d8a4700d2036a0e8ca491426286c3f98a4680e301c452d41bb984e0a6a0dac5f90419067e11385cb0f3d06363218551139636ec0cb85f68197039c30885b708ee132a038ca53000a01c40098299087611142668a2117f6023411387b906ba06340cf8a4902521eb43e583d9036a06ec20b80cb148e07441d8827f0cca14bc05582c7046108d61e683cf056611940bc8234846329c415241d18f72235c46c88e707760f3430982d0836b04bc2678a131c5a0be44cf8230833f053c0468a2100260a643e583d9036a06ec20b81510352291a0a8c70b06ba1ee4073861107761f8449a89b1137a26ec47283610dc60f341e78cd9056e0ae41598a9301fa21640cf847d104a15ac12b8151107106ee1ec8a2106ba1ee45098e2d0866011c25f85e50406232453d8a47153223944db83a9079a22cc10f81ba836b133c5098e2d036906ee119830b0df201ca0dac08d022628f40da85bd104506d61f38047029e0d743dc8a4712f216dc23b8ca31a6a2c441ad88c911a229ec09288d711ca2a9c4db83a9079a206c10f830b11150636002843b14421ee42668227088a2fec52980710026277c3e3834507b228f40dd8a4905d61e7c2e58a470a8611dc0c682f30c22284c441870b082d06365298a3d08ee150c14c87ad07b2001421d8a2106ba1ee42228bfb025e133c3858a13110609542fd860d15f21f7452c86d9079606d407a80e1031906ee0028071099a17e44114071800a0bd403841418d8211a2038c071029e18f4148814b000a2fec2018a530876133434586db14421ee40a081bb14920a6471681290f5a0d7426781990196291c2c08a71060e07442e484f900aa0cb452c82a5074a09fc46b83b083a31ee452980050c7a2fec26780cb148e0a641ae87ad0252023430d8a3d066229643ee866d0daa387c25280230a9621ac2c78d7b104a251c142885903d205e40e84331947a29c4113861b14a60cc432d833506d62c9c2b787a1048e0a9a19ac7a5001a380c4fb898286630a643d6832d074a129449f858e865b29c4196828f06610cb661f83c30d950c1e2d88e4b147906ee002843b144205041f58a530e161ee4266808d00e218f45fd81bb053208141ae88d714ea239c4d98231079a1f8450982b9099e184c07e41bb852229220a0c005099a01c40a087cb082e38b20a0c005099a089c21d8a2100e20a4430d8a530376292414c820502521eb41ae88d711ba33844958a4709ca162c2a4814114260b2e20b855a828329d416586670dfe05020ddc005099a089c03882910b4a29242d88ce7147901c652980050c7a0bd4183870b08060a4421d84cd0db628841f587b905d60cd43e589df044e2fec529880d0f3e172c32d8a470532292451e8bf50a8611dc43888830c2201c40dd84f1065a308a19ac005052218f417a84cd05d610ec51087b9060e0fac36d840313be089c529870b17f61f1c406879f0b96196c5238299149228f45fa854308ee220c308841900e206ec50984f118460694196c67f02990c1e529800500b6284c31e869d14420a4426682270f9604bc17589df05e720343cf85cb148e146c51e42eb844e16943cf89de85970f9c3dc8a7511ce26cc18083cf0fc203540bb81a305950b763db87b512050b4615c80fc8493105c1128334848b14d45b0420588763e445cc4203823e04a40aa8a48835316f40d441df82521d642d887ae83530a440aa815f0cc5063665f837e82270a442e18109973a133207cc63d0cc5016e00089de800b0a64517800513be00661e08712800b00642e58091000a006465b8a2f006e296407c832d170e1fa41ec87e50de6294c50982550c2a28ec46789dd151a0bbc02d8109033a044c25b800d134e26fc4364113803200142e58739145e03e45c387e50de600dc52984ad0db233fc34c879b08de15f435c828f0eaa1b4428986e50a120b72084c5cb196e01ac08386af037a077c33140f9970e1f943ec8429084a104c79d850114260fe427884031002242a002c299000a28bc1cf89df07c61c4a069c3f9145d001600c8a530b96004c0028a13012304347b74019803228bc523801113be080c00c8a2f148e00444ef80131436063401b8a59170e29240488a1301a620cc02b810915f603e40898a2f148e00444ef83451a1221bc0454113970e0c8c38d40f980ae20cc009863d101a197426c80f88213001c084811281f3342402b829313f60ab2078cb870e3621b4108886e81a700645178a470022277c0098a1b006e29640c68a4901223844509840f14420d743ec886107ea0cb45298703170e28f436c85a9035203c44388245127e264c069871b0e7a1b943b68d0906a5034e0098a1b1492) (ReplayFast.packedGroup 6 0x33d4347824f08de20b4118423b86ba020a118c5410aea15ec2eb80d50afe06bc0be8898845f10fc4c5873d045e035419b83da8457215c34282471b3d089e20c821b88da086c2664215970e00845a5801e81e331542718de91979007e529802d00420014078801e83fb284c1fd82550cda0a6452d80130576277c0eb870b034a182c0fb80e511a2233c53d8847154e2a344db81b302e61a5c3f0806100c6157416e401f803e07c65098299147a296c00982bb0349007e259801e83af284c14c8a5b00260aec5d1401f9426095433689df0532296c00982bb0e160ff45d188c911a2233c53d8881154e2a344db869702e6157400f80d901d202dc3dc87e10c0e1ffc6d6401f83ae02dc02383ad1cfe177c303865700ca149c00f8121120222620ebc43b14421ee432a87e082e725e452385b50c061e2a078c02d0042001452980f10286284c1fd82550cda28f44ef829900260aec14e86d500460d5455f85031192010454c80828287008477f8445099a2fec3e840f1942603c452c829906aa050c00982bb104d050e5098b8705ea0aec20686af144104d65098299057625e45cf40f1942609544ef829900260aec078855d14c60fbc77f8081024623245248a9908860bac544862281e30d544ef8b8704aa011c3368979148e1dd42da88c911a2193c54c8aa714921804642844305d61c6c39e843b099a0ea41d58a21011a0a14092833715e900b65298005004204d401680f11e7a19b43f686ef147a296c200860b14421b541a6870b0f721f844d889b7153a25ac67a8aad0d1e092c523846f1aba04342e08f71164e29240068b1d145903c60c3802c817f095430281810f2203c2016c005005a203c52d8021142600b405f8a531c6225ac4b7891512ce04ec3988a2114321b7404d80d501e6037414c8a47026a28f452986d30cda00140a181730b8229242528781067e21ac70e417382e600820a1ca47147a16942d68e510aed02fe00289fd012f04c4010402d94a6284c09a8021000a28f452c8299069a00b41fd809714b61c2c1d3860b12d626dc3f087b9016f10ec510409794a6284c01082551692288404b8cf50de638ca04bca53000a0d54010834d005a060452383fb0daa095409a866d12ce25c447288d30eea03bc06e80970b4a170452484a5067e08ec4358a7f0ea6315a04bc0b7028500b61aa86d5008e19b4098878514b60f64203870b074e0694510802d12ce25ac3dc88e5075a26dc1e683cf0fc20ae405f86030caa181c41780971131068622284a10999061e0108b87169505b609d82210f3d04d6529816d14b20014010814f026a1ea44fe41358276286c09a825507f638c41aa897111a60e2c06a80f3163605ce58f84cc82db008402b813b015d04d6098813b00ae02bc79e41319dfe1f243c240af869a05ea010c021145d025e54e8a2d127a239433684a504760d7419f83a10b1a163c3c4854b0ca20f3463c847b0ea501fe03185170a0901c617681a107a101b64288951008a18c404b86588043001457680210033277c00c82988043001440a802100da01c4523810d00fe04c452c407180da28f40028021170e29640098f61081e05b451080af042a0fd40fe8a5302e628f452c807102632ccc0f0813105420a8c09a41738c0a035460d87fb045e24ec49b86e3151a0b6c55686fb07b501c605780050c0a15745c380131ec2103c0b68a5302e6012c56d8399049603c41d985410d3601c20b9c013150204c4115845502d605d418f85d11ed20a92098c1e103ae05aa036ca59004202bc002805700da291c58d810d0482272c6d48dc1026208aa036ca59000a00845c380131ec2103c0b68a21015e00143028a5300ae0a643d5835d0026008410a83f503fa05ec19d8b3313f607840b9806d02d61694585829b01aa150c1178565126224ec39d86e3030d01fe0868005170e29640098f61081e05b471987291b822d3424f800908c601fa0cec5e1164905ee49c839a82db1a4c38d8a8103ca2ccc04588871d260a4c5e8853c826b0e6456d804b02d627ec152406d842a015c15682ab166629c40eb81348043284c01089df042a294c00280af15da2054509825502da291c14c83af119e2a345c38a5914c606740bd8693134e01b41e989bf0d72120c599851d0b2d05ee52c825505320ebc4678a8d170e1d8c51e8cf50de61f920b6ca1302da0a641de835503020f8451e8a4909ba3d0a0b6c299142603cc3028255008e0fd40fe83bd14760ebc1aa8a591192234453d81811532211c47b8a3d15c206cc030805f0ec6288446689d102f205ec1938b22815f089c4268a2f142600844ef8a53042a284c12a8a2f044e2e1c002823105320ef430a88c9119e2a64546894504fe02bc2ae81070fca17ac3798dc1169a272c2378b1b0d2e12b4336859c815f28bc14c83bd0c2a232454c8957023e25144678a8d127a09540238b87148e02bc259816d050a0a0c0f88a491a820b44360869b05d62f2c62642eb8c7e19146e08131011507c61de861511922a644ab8a7b11ee0d545818f450a8617840958a091056209466781f108cd0b463368b870e36186c0f28b330eee1bcc6e086910c7e1ad45248f451a9d05b652380470d26137438d84f91492186c0f2808b1e8a353c2518350815f0a6451e8c670d26269c38d810303ca255c4a28b33023e09fc4438e930b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b1434b84bd0976055c470815903e606ac056884505da0ad448d404594a6284c010803d000a1ecc14c83550092291c0018a2f008a296202fca531426008401e80050f660a641aa8049148e004c52c870b0fb209540238003145e19b402f81fd13be075c0f882bb01ca232446888cf0b9211a41ea8a9d15c62b144408a8d0e7a1b9c0db854104be0b9c66684a3096232940f386c3069e054a02fca53142600143d983550092291c022c7d9008a0b4c13b40498e1603cc4598aa91c0d00f65098a5b000a000c51780490452102451083570f7e294c52c800f0cda291c01b802107f60a64009803d13be0aec072808103ee268446488d111ca1354423838301520f3c15c81b302fa1824056891a807b001414c8003145e29641a68a1306ae1efc529800f0cda00dc01083fb04aa011c02f8a3d0daa00f43ba80d501de01fc38686fb060a23a44b588a50d2a150423785790b822924252886b19ed01fe00287bf14a619b400e8cf512ce25ac47283cf060a068c239807e80bf149402b854f0a6e12c4583404994b6294c52c8037142600840028003145e003c05f8a3d0c0a03cc1fd82550532004c1aa877500ce23244688a491532211c02489df1c5a16d41618f6700be020a024c34d000a1cc46a0805716820bfc510853704fe00c47b5402194a6284c12a8005000628bc52c829900260d341aa802114b6029c2cd80dd148e333451e80bb16aa01244648a211532101c26187df13be14e417c87710cd102ee66682bb0b96041c3e6857d18f605d2024c00507fa0d54529825516aa0e1c0d280491b8a23242f182b3153223946258a0d115602ec0e582c481bb00140018a2f014e166c52c8a130042296c1fe87b314a61c2c14c8355069a004c06e82bb08da101c510818117fe28f40b181cd12ce25c44b588e511a626dc53287bd1c0e087c3f082b901c203d42fd8a7e839b294c0028003145e166c5ff8a3d08ee0d34236840714420ff43d9870b06aa095402386970cde19c410c80e101ea20ac44481cd1362087c3f085fb1235073647281fb079e073462c421984aa11dc3858697052a1c443448ca10b4a2924331816f1ada16641a8416394a611dc5098255008e001433684910daa2be42af81628303166c15d8a1301aa040c7038b5d11a2233c51e8aa7151a0e9c650828f149222dc2fc813f0f9a13c206ec005000628bc2cd8355069a294c12a8b55070e23242fd860d15320374510840709861f7c4ef85390e2a0be43348a3d0b86292206eca5304aa0d545aa88c91532001450680491b8a0ae405d81cb19c5029e0108a5b008b20140024021800a000c5178a591dfe298a00fc5f1037d0016010801f0142284c0538181003e00840028a5301ba203c009837301ca0ffc52c8a1b04c623244688a7b1102211c4db8397016e03940fb86b307fe182c0d78355008e1ee45f1863502fa102c37986f90c422254417866d10a20eb444c86bd0b6a2efc7b3808f00890806088800c814f277c010801f014e00144078180814f296400981a1068e1334028817b055e0bdc31040a184d220ec20b846d0876133414580a1014e082c3758200842b09a427f858504322b6a0c3cf8113c9060652d801f00420d0c74a415198ee13320a1c12f10761e1206ec021003e01c6097883b0435007e06e80051e7a01c401080dd003e0014349834d0eee3a4c3bd81b70266148426680ab0e3619fc04282af0c8e2ac453840dd830e01c204bc693048101c65098097030201c41fd8a5304aa001452d801305320aec385860b1b92235c0a1407194a6007c010800514b60a641aa8151016e291c1aa860b0e160fec12a87b91cfe1f8406a80ef01ba26c44de89b911ca230c03882b70572085451e82db0ef1085602b8b1b195636a45fd826e8303025c5298a1304aa004c14c821503ae0aec0c0421594b600141158a47020e0852115c021016e296c0028a531d02035410acc1d003e00840028693069a221c74982e50eee14f409981b7088a308c58f871b0b2a191a0c0c8c91532050e52d801f004200144078a590d260d3474987770a42104445b4097804202dc509829906aa050c1fd8a5304aa025c4ef80e50716232454c800500260aec0c08a470246292400f8021001e0d545298a590e06011c00f8021099a0eac046811f042a1d2436c4181868223444af8aa7108e22044648a9907f60954091835501ca07dc30285b503020b0c5df8f4f1ece055c642805f00da2b0c1408824812f008404b87311441025e01080970276284c1ab8151148e008422284cd17f608840288537044f001c0858964842b0d5c1fd8255070a28c432088c911d22a6411a894482a30fec5298255003e0084002855d0302019c51e8a491a82015c0a8416d82da13320a8c4ab12960bfa00fc215000a007c79e402d813625dc133401f804202dc10a8a5b000a008400f834d044e182c01689df03ee100414c87ab14a61c2c33687b90fc226c44de89b7075a1b8c4b5854117c60544523822b0c8618e4278823109e614ac749822f0ef908ae00f8a53000a0084336802d13be085452d8299069a089c0a88a470802182c0fb870b0f721f844de86e317c61eac4d883ad0a8226dc4b5823100420d3400982410d821a6c1cd822b009e2b6c3d041518802182c38587b90fc226f437182c300be0542120c4f9099908c651e86d50046) (ReplayFast.packedGroup 6 0x1ca0a9c005000628bc00e809c8293284c52d83f1042904d641d84ce818b09a441d8417051611b205dc34318dd01ce1198072816b04ac1994039800a000c00e8039145e027662f8a5a8073055c01c407581fe080201cc005179e296401c8b5d044a172c3e680750b96001433181e50c961544681407596ba172c11287cd1719017e27d80748073296400e805f0532004c4ef82cb142638b41aa809d0a6605642e483d502920ffc0728e770c2e333431981e7149212c409484df00722f0204eca1313be00746cd8a3d013a02ec05a8a4901ba166c23640bb818a292405ac5bd01761caa04eca1306aa277c71680050f4e1ecc529855d0cda1b542578135149202d404e85e507fe23244678a9911ca2b145468e5702a613845104153941a26a40a983ce816b294c36a866d06aa00143d9801d07b204bc18e80b501ca288446488cf05be2a644728a8d097e25141e78e5702a70484141817d113504d652986d50cda0d5400287a70f6616c409484a51af2385414182f90f76236c464896712461da435d874504d503761ff838c818b00741ec838d025d02762a785bd013902ee29681d8816b0f6418a812e813b355c3624023800a201452d800500462fc201ec00f17e1008e00e80050006161c517402188363cd47af401d80420014401803d14b6157400e8a3d00421d9436c8005000628bc52987030532004c3d38a371426008c12a83ef06aa01fc04e89df057603941c282cf11a2233c4408a8d0d321a44237878d033629242d881290eb212d42c6409d800628bc1aa855d07de1d9411285cb0e6219a43318a210c3602741c580d5162502763df87a71192233c4728ae313ba02a43fb876b05dd01fe77f859b0d4e1fa44fc8a691716031201ec02102ae296c529801d147a291c23b80210eca1b640028003145e1c0c14c8023016a0dec03f841b007a1f2c2db87df19ae288447487bf06ba0fa405483cd057202ec07e81f3065e0104291809c8177183c28c8504816b00140018a2f00260a64523801d147a00845298a1304aa2d4c1aa896712e223944698135044a1cc451080690f7e0e2c1e780d501e605dc77f81be803b037452d8005000628bc00e8a37003a004c14c8a5b017600140018a2f0042294c50983fb06aa008c1b88a21016a054c07283bf071a26843408a4882a717244ef8225093634b4624880c816b1f5436e82bb01aa097200ec00505321e9c0098a5b017612cc0018a2f00421d945298a4702c60dec20d8f61007a039c011859314421efc1ae83e9003a09f40a98a490a8616ac09481651262336c1608c970bfa12043f48799167e02d465f8eef008905963d38a9911ca24f46ed83830f7a1634159878282a7106c00280bf02a61e5c53e401d81760fa414c835d000a1efc0738f610026294c01087030cda00740b28a490a8616ac1ac899911d2120423e830482cb0014529866d06ba0fa40108703003a1b4c259857f0b8605944b38de30d1e092c12b847d072a0c1449388e9094625dc5c9416594a619b4002874106ba1efc3d388e5153a2b8c02483cf17261fdc2a28179094e24243164163948e004c14c8a5b017600140018a2f0042294c509825507f60d54079838b1192233c54c8a8d1c62008c0b182bb044a20cc02b873117fe34b40618a21023a047c7b68d6082c700140018a2f01760fec14c816513be3acc52485c302c6288420487cb0fbd05960018a2f044a1cc46968c4f1441058e18d88691419055e401800482a7170c255874b16860e7414f894a81e310645d040dd800a200c01040bb804200144018005000628bc01180bb14b63bfc5b940c58a22031205dc005000628bc52d80230d4e3bfc2cd80210eca294c03f82990026284c12a80bb13be04d446488cf15322a34718827d017e0be452440bf91d61ba45a183210e3d02ee517824512d234b203fc41913aa03c452d403d8f52296a011c02110120012010ca59004200f405f8157148e008c1a68b2d0f4a380c2bd83c7078a0b1c0b2402382a6294c03f80bb147a19b406e86d5004600143d184010042055c52380bf0f661c2c01e82990ab6088c510835d034e00744b588a519ea1a3c127846f04d6066c5244157817628f406e800500fe1ecc529870b02a6100406540bb817e055c05d8a4682b3166c6664157807a02fc06e814f000a01fc3d98a530e161f640a984010c22064c3f08be90b8626c43d18ae3029211a430d873d0fed054e01e80bf0fde008206ec0bf13be008401e80dd0122291a06ec03d16ba28f40108277083201fc3ec86ef006a089400287b314a61c2c23b8611080a26dc4b58aad165a054c52485a901b9054e60d85f902de1cfc09c800c81bb150c44140bf979e001205dc03d006e0014299846907aa17240db86e7199a197c17382130336192a053c2230a66111c2348aef0eae19940f2845e8123172c048407f807a017e2178a5a80931efc225404587d21d4c1c1403d94b2001440280050042296c0018c2d145d008652c8005007a1ecc529870b0fb200845098255000628bc14c801306aa0124523805f008a277c0eb82bb119223444678805070e24f444089dd151a17fc3098617147a029c3c6807f0d21029e1fd804701760764053852d18860a4c19e88b70a4102ee2de80ad871a2922053c6170f9a198c30d8b8d149204a41a4407f81ca0d541fd8255008e)) (q (ReplayFast.packedGroup 6 0x100c770800c824703440cb40319436017c069805f014a09840cd8123006208fc0d18ead101e1e8452c830b0265048e12589df04c20b2c1fe82050246203c5248a5906161a4c0d88133044718fc38d42058596092c4ef82bd04c208140d981a303b230740d8c26106161a4c16381b0840b2e8c4648a9905b6077e1028a488337277c02f82bd014a077c12786f304ae088c0cd807484af03943058635016d088e12a824f183a09840d98693058e269c0ec41df85ce30720eccead0c86272c00685d7031e18fc2fb419b934e1a4c056413f84c2041c09e8076814b2f3c52d80a51da502b6130824f034a1b9c0b7852880ef069403b8216814b029402f837b100a0894056802300b6172c15a827701f632cc21940ad8592172c130824f04fa088c3348663027e14e43b78637095a022c14b86ce814b029452d401f8aa2101c0c8801f13390296196805f057a0ff40528a1b13be200c52c81d9100a077c0b2819b0159077e19e8c4304c2056458b8b690e9e14e410b808b0c6e198c2de80dd81ba29220ecc24b14362e8c4648a9906aa20140ec816503362e6452441d984c205640b1859b0616097458b8b69056a01d43a78539042e01ec0c3c18f03790296196805f0f660af450d89df014a201476985e514f626dc468888111922a641fe824f0de61f84130827d04aa28f41a68295030e29242de8448830f04a40c381de814b017c1968ed3057a286c12789df04aa0d3405289a7051e1dbc40281d919720e0412b421d880e06440e040a584c206940b1827d06160d543d98047001a01d40c788050b36096c0de8a4900f602945cc821d0ef6236430d873d08b906562038194865b296c0118ed2845b1f5c116431385a20032002c31300090c9e6b58004863b2b9400243198aae001218ac493000906c60d8800486231c64002430b86be00120eac1d500090b261648004860f3de40024027804e001217fc31900090bde21a800485eb0c4400242f3883a0012176cbf300090bae1b4800485cf1d3400242e5954a0012171cbb500090b7e1d1800481c7038c00242dd8ae6001216dc81900090b4e22b800485a313dc00242cf8f260012165c3b5000909b61368004858f3bc400242c58bd2001200ec01d08590b063298004856f177400241c98392001215acdcd000908b611680048203040400242af89d200120d6c1ad00090ab65bf80048557007417142a39c6e0012150c48b00090a7e2208004838f071c002429597ee00120aec15d00090a2e5148004850327cc002427d96d6001213dc717000909e65c7800484e72b7c0024271972e0012137cb5f000909ae2f7800484d322c4002426792ba0012130c6790009097e46a800484bb21f400242598b76001212bc8fb0009095643a800484a32614002424f915e001208ac115000907ae0f58004848f1224002424589a60012120cebb000908ce4cd800484632d44002407780ee0012117c5f3000908ae7958004845312340024223898a001210fc37d0009086e797800484332b24002411b8236001210bcf0900090856548800484273b14002420b9d3a0012100cdc3000907f66f9800483f7344c00241f19bce00120f0cb950009075e13c8004839b349c00241cb981a00120dfc01d0ced06de1b7800483672d1c00241ab957a00120d3c71d00090696354800483470984002419384e600120c0c01d090905e6392800482eb1cbc002416f892a00120b2c6a10009058e24c800482b31a8c00241578d4a00120a9c6ab000905263568004827319f400241358cf6001208cc43d0009035e3918004819709c400240bb891e001202fca130176017a062c00505c20f7a05dc005021a19e45a38b9700e72c9c006405f800a2e0c0028679168e09c471a828f0f4a00341b6839880b700141d18679168e1d8402d8ead095a0a3c47d405b800a17040838217097205bc6b68bfb02720a4c7624039800a0ed441d84d1055d00ce32184030aa200ca015c0050cf20d7c4d682f0804716e4002401d8d0e001601180050072291a002c05b000a000c517801d00be00ac0a48a5b01760af2015c05f00b600140018a2f003a1ecc14c801310760aec20b80c50b2209a406580730c2228841f687e1136223941c182b104160bf4288802b00f2021e043808508bd032e00e805f00b6004c15d8005000604d4517405f800a000c517801d044a056400e80011426294c0028003145e1ecc14c801306aa0464079861107fe032c510815714b22d7451e847701ae16942d48a4900be19b436a868d06c615142a3825104b2054c37c88a682a73ed4459405f803a00140018a2f044a058c02f815282c704fc73b415396d20cf4296845f03c2079462640cb803a001400180cb145d046600e80050006050c51740cb844a09ea02dc01d000a000c517805b0b3604bc41d846c80e700140018a2f003a01cc5098223023101ce4ef80050f66294c0018a2f02ae179452c8a7b136e22cc37983d50ada28f423b872680b7016c0028003145e007434e405b9442294c0a9861100b6284c07983010c6a232437c870911ca01cc14c405b87da184400287bf14a6000c517801d00b609a420b8299107603143f080cb136228f454c88e513520e0c13f82b10a9a082c17e804f00aa1f3a062c005000628bc00e86f3018905663ca8a5a80e70d5c1f280050f7e007418d83830616) (ReplayFast.packedGroup 6 0x317c0aa83fb006e0a8450d8003148e09843f280bf1d662922015c419020a0312014c02b179e296c00380291da500ae52d88031426296c5e7800714b20d3414a80e301a202b4029811b00560aec052826b00fe12b41a8845f010a18dc0c5807b0cc606f408181691481014e0038a59069a038c27882c70e5900ae5e7811b144213bc5098a5b000e296406880ad07fa0d34071829505c6048c052826b0056117c07b8053022d048e50d8a3d0006291c00389df0ada17545268eb31a6a145446488d11492047c54c88e5122a18cc2aa85a307061ef425182b3051211e401f84c08237296c50980d1000e296414a8a1b0006291c130850b056a00ac0d289df0ada11bc28787270439034652c834d000e286c0018a47014614cc5bd8b5d07fa0b1c4ef8cb910ce186c39a8a48819b0a842018663107a1c6a064c2a102ea1f9202dc15518be0a84001826100b609646218445099a2fec06680c90456069c2788403048a00342ac8ee103590336137807d00aa1cda064c1a303c1031e001826104de20cc02b8bff0187030c08e40a780be098406581a50a1a025c05083111c961332014c0cb04c2069400180a7069a086401481ea812f1a4c04b8533046209ec178400f8232003a056c00304c2075a052c34d01c609dc135861e814714cc1a381190ef9025e04b82610d260a7c099409784c21a4c363407f85c6117c0f281b4809b20ec3a884cc807b166c41980570186013400681a31641001e003809704c207c404f8f2514b100ee20a89f8800f025c0e58a591e4a01fc01d80971426072c0018a4714360d540528605147a16cc16283fb01e6046c0ba853b040200f402d826101460aec58780071492174405680671862092c10c4007858a034400384cd00fa28aa051ca2114260fec0018a4701e618141aa8817178e30bc464878911ae23942668945011a08d203fc0970006291c5098a1b06aa0294302803b147a16cc16283fb01e6046c10082610a160ad4128846f0ad624ec4698f4b16b20aec3988a2e8077284c03f8a21014a0f940018a4701e6181450d8355007a025c063811b040200ec18482bb077a028a01dc26104de00ec0688b79019a0032063c003148e169c2da8a49062a277a052ca13007a025c50d826102aa28bc53080a5075e0c1c7a140a591922a640648f4280ff000c523807f0c0a284c01e80971436029452481d10a86169c4ef88210147031c517407f812e10541348a13007a0984162805b04de0554069820902460804051807e82470a843f5411b849e097c125846f1eca0e2a019c3830f7a0ae401940d18aaa06b201ec03d012d0296130826f16f20c64052800c812f296c04b8ef281931044064409794b6360460e82610d260d3404b8777058e1b2432182230959032613086930d95028e130850b032200340e081a3051e028c15340c782aa016c587800304c209bc18a8057015a05ac08e80c7019206b2056c2a1088a053202dc6e500b502961bb81ac813f106c0e68f351eba0db40fd800c80ff01ec045818b0381017e065824e806706fc48d402b869a008e1358cad0425003e0db850f0605001e00381448007008c0018261001e172c02f80030046003c2e5821f0066072c65b8bcf03aa1fd4256802a801f01fc01181cb14b2003c792407f804601de0e58bf080bf07540888403023608440c6806a80a7034406681bd02d6027c03d402b89de0034140828f0346014a007c023001e00ac150800304c20b7c0d9813104b201f429d8a2b0999014e38f8317054d00ae162802380a6296c03f80a500562964011887e80b70a4c133402380fe029403b805f06f6008c001805b08660712052c02300fe296c02f837b00ee3074052800280ef008c03f8076814b0b7c00182610d260c2c36486cb026612b42e0854f13fe0edc166837901f630242bc863f04fa13c40b286f080ef02944058261036601dc05681a31d5a2b1c3d040a590161a4c03bc2610d92000c16f81b3134e0294256402380fe01dc52d80231839046e2a8850b045a046c00640778006172c13082df0596008c09182b700ee04fc2a88643080606342fb808503a614fc330412384c206cc165864d00ee142c00641118806198a052cac713fd014e029800280ff000c052805385e600ce16f80038026000a015c2c9005500c60b181110519000e01882610006296c01980d302aa06cc0918e3300fe06b41008403132e014a0aac2a11e0101fe001803114b601fc019837b04c206cc09181ad1c6608044cb815506f20a3c15a8e3482ab0344063890b0e8e272a091c26103661544756820104b901fe05d82ad04aa08042a88b4d047e06b2019c03114b600cc5094053921607740914033854209840d980cb049e09440d382170aa233541894003814a0a841628a1b00062f3c4ef819702aa1f943f4807f02de28f410084090576284c13a80331442292409485b105f208f44d788d703e600fc4738052832f029401ec03d179d05be1508b4a82ab0ab40ae8269024f069c27840338aa216f409340318fb200cc018815500be029412582bd1436034c4ef8ba3119206a454c81de80570984185802b05e221942564155859600ce01880a50066095413081b31c6a0694147816f1d5a00340cb84ad02aa04cc06687a0832f098401580ad0d9100ce01880a504aa09840d98e3500ee0a3c32185510066))) (q (q (ReplayFast.packedGroup 6 0x23444ad8bc7177e04944238aa7007500a600a815518be277c509821514920a642d780e507f607dc29340238026074200dc0131012296415d801b002a035c5318c5f1d5e0f6477f89df1426286c5238a210102232446888e5108e1fc200dc0bb002a2fc415080d7179605645a28028802b296c0018023002a006c112803d05a60124124843b00b6100452384b10c22013c52c8705144229243dc85430fc226dc49a883317fe301c5d640498036200c024403d803600f409d80030046089441980050029016e01182251066014e1488662800b015c5ff80050185013e0118b5c8093008c5ae8a588037005401e801b009e291c4ef80e70092014c52485ab0a86015630882eb0142288420087051be9014e0278023022501260018023009e296402984b10091013e401801b0046013c52c40538a66170c31d8b290efa219c163404f800609e41058469009b0c84390401b807a008c00a801b13be284c523842107fe18440268013057501365238a13022629242d5854316da02da024c0230a66028c00a814107aa07f4621817900fa199404a87328037200c3d9803d004600544ef8a591426291c210853307fe0dcc2e688d114f62a9c4db801b1166292437985c30c7605c201ec003007a12c402480230b92086c02a84cc8093008c1648ed2807b008c1648ed30b920a44084403993be004c131402394b6008c09d8023002a00e4524803d009a0b4c52385431e8a182c17f8a210f720b4c52380cb04e206ac157822906721bcc1938049110500f650983ff05320b7c1aa8a4700ce092c6ec834d183900e652d8023007a0054011805704da2014407803914b101361ec840105c22754243800c807b171c02b820f055d00e6001813b03420d34219844d0735008e52d8003007a008c4b9801501960bac01c89df148e292414c8a210036150c1ae83ed0f7224c456286190cd61bcc0ab404988de069201cc0cb020200e43ce87a5073100f652d80150046277c5098299149207dc34140238046296a01dc545058615ac030806300da23f40c040238046032c7258805099900e6065828a8047004c00180150c1612cc15d821514260ffc4ec89df1436291c0fb8ba704c60d542da8727185e2efc3c485470a8a234453d806511ae005c42389b7024a0b0c20581af0302023c47f88850476061200ac0150046296c01c81131066166c00980f9101900e65ae8ed2804703c400a8a5b13be00ec009803914b2008c401843b0226083201cc0130b360b2429983d5058e19943198039041900ee0518a590b36200c0264015802a296c0098c1d0067000c02b80ae802b03c4009803b0066157415d801514b6277c5098a21006a286c30180ed0b6a011c50c87b907ba328c5d38c2f1e9e1c3c464854511ae239466286de802b0aec01d803314b6277c5098a2101da16d4180880f11a229645538015045d00ee52d8805087500e60ca82b50006065401c8439001a2fec02782a9086e0a6a01cc1910fae13bc20383750fbe0d2c60f824307ad00ce0118a46805304d42784023820201d405d82730af6154c15a401588de3a2a001c0130005004644f8206800f23145f740038006001c5238029002a008c0b78593145e00444ef80390066080402f403381920a8404b84030e362a04372853f1a121992011c0150192000c13080330072012401980391436284c1aa80470046001c01480150006291c13080cd0bf212b401d8a2f14c22d644648a99075209fc366403b800e00a402d80148073001c00a802901920a8441980cd040213c43f3824f0dee068c17b81f5058900ce5098007002a00a402d80d28047001c00a802901920a8404b800302aa00ec3f28a2f07e6080454080cd00d6100c1b24015800e0054517802914b6025c3fc4015800e00a40538029000e296c00a8023088a10ec01c8bfb08661f1a011c023006600540038225005201fc3328053007901fe1308291095a1a2c364403d8052001c38d807f0cc9008e0198007002a08940148097080619942278007044a00a42018665099a02ac0588a410046040c0c34033800e00f400aca1b14260d540018a47000e00a404b8a5913be0aec00a8a3d0b6e00cc30883ff0bca1c9c5738a7b08de1e244db87e10de61c141604033802a284c4ef82bb0066000c0148007148e286c2cd843b14420f9c06d8a490522199404280538266142402940858052001c2f6807f8dee133429784f080a7000c130822b0a0e056200ac029000e044c2598a13000625e415d89df14360d540238a4704c229240e885430b5604a4211860d16de10ac25184a90d9a241c13f88fd0c4a34e400a81808067286c1aa8029000e000c5238643080610ec51087b907ce08dc6518a491192155447283cf02ee17da014c00304c200a4064807f00660126100822a806701fc51e8007179e00a462f815502de284c1fd8003148e03cc50d835500a600dc52c82a10bb61fd434f87e51492288437985430b521ff401988c912620e2c2b3824b08de0942019c7a711ca00cc02440458b52150c1fd80f31e96268446488d1025623945538d7d008901fe0038bcf005205bc0298155044a031a029c9df000e00a45e7803714b2055462f8a1b0006291c50982bb06aa0fec52688c9119e23940298a3d0d3e28843df831b015208d40f980410a460cbc42d40539426277c0038bcf0052) (ReplayFast.packedGroup 6 0x17e452484a50a8604dc0168627004600a446489310066171464b824d060a29fc63488e90256218a014ca9d0085008e2a180f307f60d545e3860f0089007e0648225000a172c011819f003b14fc334401798be344200ac00b001e004452c8017002900460aa8a5b1006000c0088225000a296400a834d04d6038c0bd849d00a201ec00e810302d2068c33182a703ca212a00ec003069a05ec0288029044a007415a81bd03ba063c04582c706462c5a00ec149054e0b1c18f81bd0316117a00ac03d14b100462e585eb020e272c112866303ca192a007c0130006277c5098005147a002c257846114360aec0078a5b006e317c0aa8275039229642048a2100061efc36b874107f60d5402385cd071a268446488d114f6292408f8125024223945718915013636f43de87f702fa186c3168c410b42254c28c85a5031220aa007c0031426286c1aa82bb13be001451e800b095e003c0f3859b0bca03941ff8803119223440248a59153222045248011002a291c2b68dd5003a020a00ac5bd02be1682008c6330cba0b1c5b4400f9006000c5098a1b06aa0aec4ef8005147a003c2f280e507fe23244688a9911020e345248011148e15b4393801d08f2020a008c00314b2002c15d8a1b000a12bc0088a21141a047c0674011801616f43ef85390cd1003e52c87b31426286c1aa82bb13be011c0028a3d0016118400783fd002a291c4bc856d149a232446888cf1532239455389dd1036007c5108a0d007233141e787bd0242060c0088459111a017404c825315720bba00fc003149a234444088c915320d5423087df09c234d44a2808d1baa04943ad40158006296400783fd008e001451e80151492129409485b1003e288420f8a0d134202e446b88dd01d2239c49587bd0b1a163c2a4862b08b1007e3ef89a10a7203545b4801f058d017e2e5810703fd016e112804f14b101660018461099a05441d4808d0eb63752027c34d099a14e43f1877a80831f4c123403d80060d1c08c8247001e04ec16582d501c614e4153807905ad008e3fa81d4803b07cc65a4017806e029200ac5bd0a9e3b3c33182650c6604e40d1827c801f091c29c8143025e2ff4007400b807a008c50980150d3e317c0348041000a002c2bf80170aba17440b640178d3e288462f8005147a0a640098155148e005c00e808d099900760a78765000a0074279853b088a13345fd8051044202cc113807c802f1a7c5108c5f000a28f414c8155029e000c02385ad094a01641ab84cd011a005c46e88d1164a03bc22d40438006129436b8a771c5500760018047002e234436b84a5005a00cc00184a50b5a147c36b804f121a357c00e85310085013e001893d017a0a1414183a10c5100ce0778032802f000c36b84a5005a16b428f89151256357c3c0861d002e010c155884f0e0e0164424832905661d0c142830f13221db2005c0410532004c01e802302aa317c34f806914420a840028a3d1426013c3e4800301e615741ab8047099a110c028805b126224ec54c88d30b8a092c152827f05360ec40058009023e0474611405b800616cc079860506ae037c5d28c850aca15ac2a0847908e21d4c1e688e914f6171412581bb0549016609681ec809f291c00182a1000a12bc5248ea10c7e08043f24041800a28f4509846113be0a7401e8c5f02aa09d41fd81f70d3e288401cc00314260a641aa80130576277c01c8bbb1192010401f8a99047501261aa810e807b27f400a403384a61712018c00310760b2c09784cd00a201bc15286ed05f5005600d802314b2005409d8032802b004c0018a1313be0dcc0028a3d053a008c52d8a1b06aa00541ff80e503ee17945dd88c9007e2a640a840158006296c509802314b200541fe8a1b06aa277c1b98005147a0a7421d8a210f7200c446488d114f62a644408aa7136e013c01e8a470bb225e410681730092180c7a78ba701d6206c0f786fd0a821e3417483b8809f000c1aa89df06e6001451e829d0de61f840a886571ba901260018a1307fa286c51e829d13be12bc52385d912f208345d38e8b0a8212f463a859e807b0d3400287770d3600f415a81a3032603fc0ec8217051900f60a481570076058c09c807503b100c60018a5b1426008c52c801507fa286c4ef8373000a12bc5268ba304c6291c12580d505da00ec2a889cb0062175c0ec863f001611140a3403b858e085c0a44033800600141a683b30d3613aa00ac12f001f00540074029800610dc11c839a801f001452c834d001d008e03b8d808037072c52c400f8596003c52c401580060d34002812f023208bc165830302c60bf403786ed00b20aa2002c0150036008400d813b0006006c01482251066008c00a800502a900a600d813b0052006c00180570f9205ea014c809003600cc52c401b802a032400d841b07220a8c278401b8026000c5098015003607242048a2106ae055462f83fb008e008c523803714b2277c21082bb1436098c26388c9119e29ec5248a9911ca2b8c1b089dd0136044c4d48cc50e821efc14282830fee02a41e7817d0c5a254c4a889551056225442e82530e0e1142011c01501920a840ae81270fc9006e00d80150482027c00a401b802a055401489df148e18140118015003605540148c5f096615fc0098a470c0a277c2da8a1307f607dc21082bb1436098c617835500ca)) (q (ReplayFast.packedGroup 6 0x3d0400e401180220862025cc1b001901265e3801c808b2ea4001404388e20072020c673000500fe306801c807b17ec00e403b8a86007201cc283000500d63588002806716a400e403180ae0032017c0f5003900b62b1801c805712bc0014029894a000a013c61100390096079801c80430044010822e804700340018533106606e432f82910961008616c8246803f003400182cb009600bc16b82a8803b291c008c01d000a2f3c00c8010803b00145178a5b10220074002800d14b200645e7810b01f60c7435c85cb056a09f40ab84030222197c68481670ee60b3a00ec005145e296c408800d003229642e5801d159a0ad200ec00d003204f42e582ed04fa085c6774015802a296a00cc0051e4a005400d8a5a802f000c0068a5904e2071c03940159026002a008c2a1006e003e3f2801f0401003600c800b800a28ba004cbcf000b004c001800b000a0034007800100120894010802b147a286c17f803500221eac510835d0f72005452c86d70e0a005c52484a5005a007452386110b52150c3f088831362201c23888e50a4603f200ec009001602440074011801e002c0108a5a801f286c0088005147a005452c89df001e0034004800b05d6028451082870e0a1ee400e8a490c32291c4ef8a490252001451e85b1001a00240e28445099a110c235814b004604cc36d88288047000c0028a3d094a002c1758a2106ba032c00687ab003e06642c080230c36163c4a388df11de0ec41e6827f056230fc17a40238006003400580050e3613244da813509da04540a98adb046623c41cc401f800613bc3ae401d8006002c065800d000a12bc1868291003a291c00f80e70b6e132402a8445026a15045588146802b003400a80098022000c006800b000a032c4078a5904160d341d986c105360c9c01180090431008e001800b04160034002834d07661b0414d80cb05da00ec321855105a1007e001800d0016001425787990f2e18e41cc85a30ebe0224429401d80060034148800b000a12bc2f687990f2e11141cc88530b4500561a6800b03d60054235804e802b002c0028b351eb900360068011801605bc52d400d8022200c006401190062014005800514b2032c176820b069a07ac00881e3004a009c1724011809a000a007c0f100150036001800b04e2032c0028a59038e0c7410c800d021a3dbc1b582dc8017004c0018011001e284c0238005147a002c50d8355002a016c36b802307f6007c52380f3003a292425285430b5200a452d869f144200b401888c912620e2c0198bb7192e09342fe882f18d229fc4aa812b000e217c49f403180060fec25285a90dae011c01680310a8603cc49e8a9d00862fbc7a08743025a0e8415f86bf099a24ec33a808d11a600cc05a40318a8603cc1aa80471e962f1c46485fd0c1e24f457980068053000c2d48543094a1c143088b2f0ffa28d469b893f0f6a1edc2e98bee803b0044005800f0039008e02d801514360d541128047000a28f462f8a5b07fe007c52380f30c22005c52485430b522edc5738931153a010c24b8a210f721d9c51a401f80060014257830d033e133200ac00314360d541128047000a28f40aa8a5b00b61d9436b803107fa1c1400a8a47003a292425285430b52134421d8a210f7200b400f8a350bf618344178955000e251c49f894311a6237c54188a3124624945eb8567049624bc095885f02fe0ec413f82850d6e0a9457a832518e5001e0038d4e803f000c2d48543094a053c02380d501ea03840b5811f17de385449f89430cea26cc4898bd50fc2213c2b0877e803b089400bc29109b50056112800500bd0046009800313be003c0028a3d1426286c15d8355002a03940088a47002e296c62f878f1192234454c815104a6073a00bc00313be001451e8011148e16dc00a8a1314360d5415d800f0e4e15c423c88d702a100460018a1313be00540728a1b06aa0aec0028a3d00221b5c0078047001612bc1868203149212942d88d79050a0a0c00b83fb177207a40f9883710b2256425f8a5b05421a7c3f28a210402030401685db104a24843178253007e018423a858f127a20c200bc203097e027200aca1314360d5415d89df0016003c0238005147a055421d8a5b14420f9c00a8a470b6e007200ac0030016055452d8a13001e10ec51083e714360aec0028a3d00221b5c4ef8047095e15741868203149212940388705005a268400185b1094a1ee41f3804701d2005443d890d13621f840b0894711be056c11d40118026284c0058a59006e296c4ef8373001e001451e8461143600441fe801701ca17944688aa7003e291c2b687270c22206c40e84710b7e273437e8894803f000c509800b006e296c0078005095e0c3406e40179426002c52c803714b600441fe8a1b06aa277c1b9800f008e001451e843b1442005c523856d003b293446488d1153222046628058802f000c007843b1442284c0058a59006e296c00883fd1436277c1b98005147a12bc230830d0406292425285b11342277c1018a59006e296c509837301d2036400a88c90792273c40e40158006011c54c893d0c9233142c6858f050615243178eb512b100460058a590082003e009800b000a28f400782251436284c0088015002e200c52d80c90eca1cc4510801f148e008c043801c8047000c07987bf0dae1d041aa80470b4a) (q (ReplayFast.packedGroup 4 0x36001800b000e013c2138bc2800f00640018001001a296401b8007000a013a003c00300122964003805f01960184025831d002200c44df85ce801b000c0348007802e000a000c0010007004c001800d000e1d94004800f8542003a006c00b102a001e00d80038016296c408800b0012296400a8a5b1436284c011802b147a0074001802500b2009c4688aa700ba292402d8865001a015c2788b3301c5000e005800914b2008c51e8a1306aa29845818047003e292401d8033005200f40248051005e00b447a88d7127e243c026802114421ee44e8800300720cac41a88cd12b2024c00380350bce0d6447483ce805b002c509835514c22c0c53a8a8313660ebc032802d049611bc021814903f22ada01ec00b001200a4019803b14260d545308b03008e00fc01e87db008a235c49f85e1009a001c0e18953008234a403240458016284c1aa8a611606011c53a88a300aa018c0224021801226fc2268a870005007e004806700b6014a00ec021023208bc6cd801e800f001c00e4003833a000a006c7c100190016002843080d30414006406780d60032032c1db00390006000800c80c711fc00e4061801a071c001405f84e2003202ecbb70039016e2fc800c80b32d6400e4057800a139a02acdd7003901467a7801c809f3d84006404d8006) (ReplayFast.packedGroup 1 0x600040048019001a001c3b2804f0016003c002400b8006002c00385931785)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488056 : (runProg 6 (evenMask 217) (s2488056,get4 s2488056 0) p2488056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h95 h110 h116 h122 h123 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488056 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3258 u123 123) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,(R (R Z4014 u60 60) u124 124),Z777,Z777⟩,Z1520,Z2340⟩,⟨⟨(R u7 Z305 7),Z3437,(R u7 Z305 7),(R u7 Z305 7)⟩,Z928,Z1732,(R u121 Z2529 121)⟩,⟨⟨Z476,Z3633,Z476,Z476⟩,Z1126,(R u37 Z1914 37),Z2765⟩,⟨⟨(R Z620 u5 5),Z3805,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1302,Z2177,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z801,(R (R Z4062 u60 60) u124 124),Z801,Z801⟩,Z1542,Z2388⟩,⟨⟨(R u71 Z362 71),Z3477,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1002 84),(R Z1763 u97 97),Z2586⟩,⟨⟨Z496,Z3670,Z496,Z496⟩,(R u71 Z1174 71),Z2029,Z2788⟩,⟨⟨Z657,Z3840,Z657,Z657⟩,Z1349,(R Z2221 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨Z159,Z3334,Z159,Z159⟩,⟨(R u65 Z847 65),Z4133,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u95 Z1586 95),Z2421⟩,⟨⟨Z410,Z3531,Z410,Z410⟩,(R Z1044 u5 5),Z1840,Z2619⟩,⟨⟨Z531,Z3719,Z531,Z531⟩,(R u84 Z1220 84),Z2064,Z2811⟩,⟨⟨(R Z702 u110 110),Z3881,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1400,Z2253,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z264,Z3390,Z264,Z264⟩,(R u84 Z894 84),Z1606,(R Z2483 u110 110)⟩,⟨⟨Z450,Z3581,Z450,Z450⟩,Z1085,(R Z1870 u116 116),(R u37 Z2719 37)⟩,⟨⟨Z574,Z3763,Z574,Z574⟩,(R u57 Z1251 57),Z2135,(R Z2856 u103 103)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z3958,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z1504,(R u37 Z2284 37),(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3272 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z785,Z4022,Z785,Z785⟩,Z1530,Z2344⟩,⟨⟨(R u71 Z330 71),Z3445,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z940 u3 3) u20 20),Z1749,Z2544⟩,⟨⟨Z480,Z3647,Z480,Z480⟩,(R u7 Z1139 7),(R u101 Z1934 101),Z2770⟩,⟨⟨Z628,Z3820,Z628,Z628⟩,(R Z1312 u58 58),Z2192,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z805,Z4072,Z805,Z805⟩,Z1546,Z2395⟩,⟨⟨(R u71 Z366 71),Z3491,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u84 Z1019 84) u116 116),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z503,Z3699,Z503,Z503⟩,Z1186,Z2048,Z2793⟩,⟨⟨Z665,Z3861,Z665,Z665⟩,(R Z1363 u31 31),Z2225,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3338,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z859,(R (R Z4144 u60 60) u124 124),Z859,Z859⟩,(R u95 Z1591 95),(R Z2432 u103 103)⟩,⟨⟨(R u65 Z422 65),Z3563,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1054,Z1844,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z541 u67 67),Z3725,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1224,(R u57 Z2076 57),(R Z2829 u39 39)⟩,⟨⟨(R u7 Z707 7),Z3885,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1467,Z2260,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z284,Z3401,Z284,Z284⟩,(R u84 Z901 84),(R u95 Z1634 95),(R (R Z2487 u110 110) u128 128)⟩,⟨⟨Z454,Z3593,Z454,Z454⟩,Z1097,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2732 101)⟩,⟨⟨Z587,Z3776,Z587,Z587⟩,(R u121 Z1268 121),(R Z2142 u58 58),Z2862⟩,⟨⟨Z759,Z3965,Z759,Z759⟩,Z1508,(R u37 Z2294 37),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u64 Z3279 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z791,Z4030,Z791,Z791⟩,Z1534,Z2348⟩,⟨⟨(R u7 Z336 7),Z3454,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z948 84),Z1753,(R Z2563 u58 58)⟩,⟨⟨Z484,Z3654,Z484,Z484⟩,(R u71 Z1158 71),(R u101 Z1941 101),Z2774⟩,⟨⟨Z635,Z3826,Z635,Z635⟩,Z1322,Z2200,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z817 1),Z4077,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1550,(R Z2408 u39 39)⟩,⟨⟨(R u71 Z370 71),Z3505,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1023,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2598⟩,⟨⟨(R Z515 u3 3),Z3707,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1205 u20 20),Z2053,Z2797⟩,⟨⟨Z677,Z3873,Z677,Z677⟩,(R Z1367 u31 31),Z2232,Z3105⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3352,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z873,Z4154,Z873,Z873⟩,(R u95 Z1597 95),(R u64 Z2443 64)⟩,⟨⟨(R u65 Z430 65),Z3569,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1073 u69 69),Z1851,(R Z2646 u123 123)⟩,⟨⟨Z564,Z3752,Z564,Z564⟩,Z1228,(R u121 Z2096 121),Z2834⟩,⟨⟨(R Z728 u31 31),Z3941,(R Z728 u31 31),(R Z728 u31 31)⟩,Z1472,(R Z2270 u124 124),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z288,Z3422,Z288,Z288⟩,(R u84 Z905 84),Z1723,(R u57 Z2497 57)⟩,⟨⟨Z458,Z3613,Z458,Z458⟩,Z1109,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2748⟩,⟨⟨(R Z596 u92 92),Z3783,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1276 121),Z2152,Z2889⟩,⟨⟨Z768,Z3999,Z768,Z768⟩,Z1512,(R u101 Z2317 101),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u64 (R Z3286 u60 60) 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z797,Z4034,Z797,Z797⟩,Z1538,Z2353⟩,⟨⟨(R u7 Z342 7),Z3463,(R u7 Z342 7),(R u7 Z342 7)⟩,Z958,Z1758,(R Z2567 u58 58)⟩,⟨⟨Z488,Z3663,Z488,Z488⟩,(R u71 Z1167 71),Z2023,Z2781⟩,⟨⟨(R Z649 u69 69),Z3833,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1338 u92 92) u122 122),Z2214,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z141,Z3329,Z141,Z141⟩,⟨Z833,Z4108,Z833,Z833⟩,(R u95 Z1582 95),Z2414⟩,⟨⟨(R u1 Z392 1),Z3524,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1032,Z1828,Z2613⟩,⟨⟨Z523,Z3713,Z523,Z523⟩,(R u84 Z1213 84),Z2057,Z2803⟩,⟨⟨Z690,Z3877,Z690,Z690⟩,(R u95 Z1384 95),Z2241,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3384,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z884,(R (R Z4162 u60 60) u124 124),Z884,Z884⟩,(R u95 Z1602 95),Z2457⟩,⟨⟨Z443,Z3575,Z443,Z443⟩,Z1079,Z1866,Z2659⟩,⟨⟨Z570,Z3757,Z570,Z570⟩,(R u57 Z1244 57),(R u121 Z2109 121),Z2841⟩,⟨⟨(R u71 Z740 71),Z3951,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1500,(R Z2275 u124 124),Z3158⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3430,(R Z295 u69 69),(R Z295 u69 69)⟩,Z909,Z1727,(R u121 Z2516 121)⟩,⟨⟨Z469,Z3617,Z469,Z469⟩,Z1121,(R u37 Z1910 37),Z2758⟩,⟨⟨Z602,Z3789,Z602,Z602⟩,Z1282,(R Z2167 u122 122),(R Z2909 u128 128)⟩,⟨⟨Z772,Z4008,Z772,Z772⟩,Z1516,Z2330,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3266 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,Z4015,Z778,Z778⟩,Z1527,Z2341⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3439,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z932,(R Z1734 u33 33),(R u121 Z2532 121)⟩,⟨⟨Z477,Z3635,Z477,Z477⟩,Z1128,(R u37 Z1915 37),Z2766⟩,⟨⟨(R Z621 u5 5),Z3809,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1309,Z2179,(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z61,Z3318,Z61,Z61⟩,⟨Z802,Z4063,Z802,Z802⟩,Z1543,Z2389⟩,⟨⟨(R u71 Z363 71),Z3479,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1008 84),Z1765,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z497,Z3674,Z497,Z497⟩,(R u95 (R u71 Z1175 71) 95),Z2030,Z2790⟩,⟨⟨Z659,Z3841,Z659,Z659⟩,Z1355,(R Z2222 u123 123),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3335,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u65 Z849 65),Z4134,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u95 Z1588 95),Z2424⟩,⟨⟨(R u65 Z415 65),Z3534,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1046 u5 5),Z1841,Z2620⟩,⟨⟨Z535,Z3721,Z535,Z535⟩,(R u84 Z1221 84),(R u57 Z2067 57),Z2813⟩,⟨⟨(R Z703 u110 110),Z3882,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1406,Z2254,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z267,Z3394,Z267,Z267⟩,Z895,(R u64 Z1619 64),(R (R Z2484 u110 110) u128 128)⟩,⟨⟨Z451,Z3585,Z451,Z451⟩,Z1088,(R u37 Z1875 37),(R u37 Z2720 37)⟩,⟨⟨Z576,Z3764,Z576,Z576⟩,(R u57 Z1253 57),(R Z2138 u58 58),(R Z2858 u103 103)⟩,⟨⟨(R u71 Z749 71),Z3961,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1505,(R u37 Z2285 37),Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3273 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,Z4025,Z787,Z787⟩,Z1531,Z2345⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3446,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z944 84),Z1750,Z2548⟩,⟨⟨Z481,Z3649,Z481,Z481⟩,(R u7 Z1141 7),(R u101 Z1935 101),Z2771⟩,⟨⟨Z629,Z3823,Z629,Z629⟩,(R Z1313 u58 58),Z2193,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3322,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z808,Z4073,Z808,Z808⟩,Z1547,Z2401⟩,⟨⟨(R u71 Z367 71),Z3500,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R u84 Z1020 84) u92 92) u116 116),Z1799,(R Z2592 u122 122)⟩,⟨⟨Z509,Z3701,Z509,Z509⟩,Z1196,Z2049,Z2794⟩,⟨⟨Z667,Z3866,Z667,Z667⟩,(R Z1364 u31 31),Z2227,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3339,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z864,Z4147,Z864,Z864⟩,(R u95 Z1592 95),(R Z2434 u103 103)⟩,⟨⟨(R u65 Z424 65),Z3564,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1056,Z1845,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z544 u67 67),Z3742,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u84 Z1225 84),(R u57 Z2080 57),(R Z2830 u39 39)⟩,⟨⟨(R u7 Z716 7),Z3887,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1468 u31 31),Z2262,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z285,Z3403,Z285,Z285⟩,(R u84 Z902 84),(R u95 Z1635 95),Z2488⟩,⟨⟨Z455,Z3594,Z455,Z455⟩,Z1098,(R u101 Z1891 101),(R u101 Z2736 101)⟩,⟨⟨(R Z593 u92 92),Z3778,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1270 121),(R Z2143 u58 58),(R u64 Z2868 64)⟩,⟨⟨Z761,(R (R Z3977 u60 60) u124 124),Z761,Z761⟩,Z1509,(R u37 Z2296 37),(R (R Z3209 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u64 Z3280 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z794,(R (R Z4031 u60 60) u124 124),Z794,Z794⟩,Z1535,Z2349⟩,⟨⟨(R u7 Z339 7),Z3455,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z950 84),Z1754,Z2564⟩,⟨⟨Z485,Z3656,Z485,Z485⟩,(R u71 Z1161 71),(R Z1957 u110 110),Z2776⟩,⟨⟨Z638,Z3827,Z638,Z638⟩,Z1331,Z2201,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),Z4078,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1551,Z2409⟩,⟨⟨Z386,Z3517,Z386,Z386⟩,Z1025,Z1818,Z2601⟩,⟨⟨(R Z519 u3 3),Z3708,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u84 Z1209 84),Z2054,Z2798⟩,⟨⟨Z678,Z3874,Z678,Z678⟩,(R u95 Z1378 95),Z2234,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z185,Z3372,Z185,Z185⟩,⟨Z881,(R (R Z4155 u60 60) u124 124),Z881,Z881⟩,(R u95 Z1598 95),(R u64 Z2445 64)⟩,⟨⟨Z436,Z3570,Z436,Z436⟩,(R Z1075 u69 69),Z1855,Z2648⟩,⟨⟨Z567,Z3753,Z567,Z567⟩,Z1232,(R u121 Z2100 121),Z2836⟩,⟨⟨(R u71 Z733 71),Z3942,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u95 Z1475 95),(R Z2272 u124 124),(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z290,Z3424,Z290,Z290⟩,(R u84 Z906 84),Z1724,(R u57 Z2499 57)⟩,⟨⟨Z459,Z3614,Z459,Z459⟩,Z1117,Z1905,Z2753⟩,⟨⟨(R Z597 u92 92),Z3784,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u121 Z1277 121),Z2158,Z2901⟩,⟨⟨Z769,Z4001,Z769,Z769⟩,Z1513,(R u101 Z2320 101),(R u64 Z3214 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u64 (R Z3287 u60 60) 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z798,(R (R Z4047 u60 60) u124 124),Z798,Z798⟩,Z1539,Z2382⟩,⟨⟨(R u7 Z343 7),Z3465,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z969 u67 67),(R Z1759 u97 97),Z2573⟩,⟨⟨Z490,Z3665,Z490,Z490⟩,(R u95 (R u71 Z1169 71) 95),Z2025,Z2783⟩,⟨⟨(R Z651 u69 69),Z3835,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1339 u122 122),(R Z2217 u123 123),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z152,Z3331,Z152,Z152⟩,⟨(R u65 Z840 65),Z4110,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u95 Z1583 95),Z2415⟩,⟨⟨(R u1 Z398 1),Z3527,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1034,Z1832,Z2615⟩,⟨⟨Z525,Z3715,Z525,Z525⟩,(R u84 Z1215 84),(R Z2058 u103 103),Z2804⟩,⟨⟨Z695,Z3878,Z695,Z695⟩,(R (R Z1391 u92 92) u123 123),(R Z2248 u60 60),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z247,Z3385,Z247,Z247⟩,⟨(R Z887 u20 20),(R (R Z4165 u60 60) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u95 Z1603 95),Z2466⟩,⟨⟨Z444,Z3577,Z444,Z444⟩,Z1080,(R Z1867 u116 116),Z2700⟩,⟨⟨Z571,Z3759,Z571,Z571⟩,(R u57 Z1245 57),(R Z2112 u97 97),Z2843⟩,⟨⟨(R u71 Z742 71),Z3954,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1501,Z2276,(R u64 Z3161 64)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3432,(R Z296 u69 69),(R Z296 u69 69)⟩,Z910,Z1728,(R u121 Z2519 121)⟩,⟨⟨Z470,Z3619,Z470,Z470⟩,Z1123,(R u37 Z1911 37),Z2760⟩,⟨⟨Z605,Z3791,Z605,Z605⟩,Z1288,(R (R Z2168 u110 110) u122 122),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z773,Z4010,Z773,Z773⟩,Z1517,Z2335,(R u95 Z3252 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u64 Z3267 64),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z780,Z4018,Z780,Z780⟩,Z1528,Z2342⟩,⟨⟨(R u71 Z320 71),Z3441,(R u71 Z320 71),(R u71 Z320 71)⟩,Z935,(R Z1735 u33 33),(R Z2537 u97 97)⟩,⟨⟨Z478,Z3637,Z478,Z478⟩,Z1129,Z1931,Z2768⟩,⟨⟨(R Z625 u5 5),Z3810,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1310 u58 58),Z2183,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z803,Z4067,Z803,Z803⟩,Z1544,Z2392⟩,⟨⟨(R u71 Z364 71),Z3486,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R u84 Z1017 84) u92 92),Z1773,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z499,Z3675,Z499,Z499⟩,Z1182,Z2031,Z2791⟩,⟨⟨Z661,Z3853,Z661,Z661⟩,Z1361,Z2223,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3336,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u65 Z851 65),Z4136,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u95 Z1589 95),Z2427⟩,⟨⟨(R u65 Z418 65),Z3536,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1049 u5 5),Z1842,Z2632⟩,⟨⟨Z538,Z3722,Z538,Z538⟩,Z1222,(R u57 Z2070 57),Z2817⟩,⟨⟨(R Z704 u110 110),Z3883,(R Z704 u110 110),(R Z704 u110 110)⟩,(R (R Z1418 u20 20) u60 60),Z2256,Z3129⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3395,(R Z269 u5 5),(R Z269 u5 5)⟩,Z897,(R u64 Z1626 64),(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z452,Z3589,Z452,Z452⟩,Z1092,(R u37 Z1876 37),Z2722⟩,⟨⟨Z581,Z3769,Z581,Z581⟩,(R u57 Z1254 57),(R Z2140 u58 58),Z2859⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z3962,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,Z1506,(R u37 Z2290 37),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u64 Z3274 64),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z788,Z4027,Z788,Z788⟩,Z1532,Z2346⟩,⟨⟨Z334,Z3449,Z334,Z334⟩,(R u84 Z945 84),Z1751,Z2560⟩,⟨⟨Z482,Z3652,Z482,Z482⟩,(R u7 Z1148 7),(R u101 Z1937 101),Z2772⟩,⟨⟨Z631,Z3824,Z631,Z631⟩,(R Z1314 u58 58),Z2194,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z809,Z4075,Z809,Z809⟩,Z1548,(R Z2404 u39 39)⟩,⟨⟨(R u71 Z368 71),Z3501,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z512,Z3703,Z512,Z512⟩,Z1197,Z2051,Z2795⟩,⟨⟨Z673,Z3868,Z673,Z673⟩,Z1365,Z2228,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z182,Z3341,Z182,Z182⟩,⟨Z869,(R (R Z4150 u60 60) u124 124),Z869,Z869⟩,(R u95 Z1594 95),Z2435⟩,⟨⟨(R u65 Z427 65),Z3566,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1070 u69 69),Z1846,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z545 u67 67),Z3745,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u84 Z1226 84),(R Z2086 u33 33),(R Z2832 u39 39)⟩,⟨⟨(R u7 Z720 7),Z3888,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1469 u31 31),Z2264,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z286,Z3405,Z286,Z286⟩,(R u84 Z903 84),(R (R Z1658 u92 92) u128 128),(R u57 Z2490 57)⟩,⟨⟨Z456,Z3595,Z456,Z456⟩,Z1101,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨Z594,Z3780,Z594,Z594⟩,(R u121 Z1271 121),Z2145,Z2882⟩,⟨⟨Z762,Z3978,Z762,Z762⟩,Z1510,(R u101 Z2313 101),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u64 Z3284 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,Z4032,Z795,Z795⟩,Z1536,Z2350⟩,⟨⟨(R u7 Z340 7),Z3456,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z952 84),Z1755,(R Z2565 u58 58)⟩,⟨⟨Z486,Z3658,Z486,Z486⟩,(R u95 (R u71 Z1163 71) 95),Z2011,Z2777⟩,⟨⟨Z644,Z3829,Z644,Z644⟩,(R (R Z1336 u92 92) u122 122),Z2203,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z827 1),Z4105,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u95 Z1580 95),Z2411⟩,⟨⟨Z387,Z3519,Z387,Z387⟩,Z1027,Z1822,Z2604⟩,⟨⟨Z520,Z3710,Z520,Z520⟩,Z1210,Z2055,Z2799⟩,⟨⟨Z681,Z3875,Z681,Z681⟩,(R u95 Z1379 95),Z2236,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3375,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z882,Z4158,Z882,Z882⟩,(R u95 Z1600 95),(R u64 Z2447 64)⟩,⟨⟨Z440,Z3572,Z440,Z440⟩,Z1076,Z1859,Z2650⟩,⟨⟨Z568,Z3754,Z568,Z568⟩,(R u57 Z1239 57),(R u121 Z2102 121),Z2837⟩,⟨⟨(R u71 Z736 71),Z3944,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u95 Z1476 95),(R Z2273 u124 124),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z291,Z3425,Z291,Z291⟩,Z907,Z1725,(R u57 Z2503 57)⟩,⟨⟨Z460,Z3615,Z460,Z460⟩,Z1119,(R u37 Z1906 37),Z2754⟩,⟨⟨(R Z598 u92 92),Z3786,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u121 Z1279 121),(R (R Z2164 u110 110) u122 122),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z770,Z4002,Z770,Z770⟩,Z1514,(R u101 Z2322 101),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u64 (R Z3289 u60 60) 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z799,Z4050,Z799,Z799⟩,Z1540,Z2383⟩,⟨⟨Z360,Z3467,Z360,Z360⟩,(R u84 Z997 84),(R Z1760 u97 97),Z2574⟩,⟨⟨Z491,Z3666,Z491,Z491⟩,(R u71 Z1171 71),Z2026,Z2784⟩,⟨⟨Z652,Z3837,Z652,Z652⟩,(R (R Z1340 u92 92) u122 122),(R Z2219 u123 123),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z154,Z3332,Z154,Z154⟩,⟨(R u65 Z843 65),(R (R Z4111 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u95 Z1584 95),Z2418⟩,⟨⟨(R u1 Z402 1),Z3528,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1038,Z1834,Z2616⟩,⟨⟨Z526,Z3716,Z526,Z526⟩,Z1217,(R Z2059 u103 103),Z2806⟩,⟨⟨(R Z700 u110 110),Z3879,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1395,Z2250,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z259,Z3386,Z259,Z259⟩,⟨(R u84 Z891 84),(R (R Z4166 u60 60) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u95 Z1604 95),Z2470⟩,⟨⟨Z446,Z3578,Z446,Z446⟩,Z1082,(R Z1868 u116 116),(R u37 Z2703 37)⟩,⟨⟨Z572,Z3760,Z572,Z572⟩,(R u57 Z1248 57),Z2117,Z2850⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z3956,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,Z1502,(R u37 Z2278 37),Z3166⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3433,(R Z298 u69 69),(R Z298 u69 69)⟩,Z915,Z1729,(R u121 Z2523 121)⟩,⟨⟨Z472,Z3620,Z472,Z472⟩,Z1124,(R u37 Z1912 37),Z2762⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,Z1290,(R (R Z2169 u110 110) u122 122),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z774,Z4011,Z774,Z774⟩,Z1518,Z2336,(R u95 Z3253 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3268 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z782,Z4019,Z782,Z782⟩,Z1529,Z2343⟩,⟨⟨(R u71 Z321 71),Z3443,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z938 u3 3) u20 20),(R Z1737 u33 33),Z2541⟩,⟨⟨Z479,Z3644,Z479,Z479⟩,(R u7 Z1132 7),(R u101 Z1932 101),Z2769⟩,⟨⟨Z626,Z3816,Z626,Z626⟩,(R Z1311 u58 58),Z2191,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z804,Z4070,Z804,Z804⟩,Z1545,Z2394⟩,⟨⟨(R u71 Z365 71),Z3488,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2590 u116 116)⟩,⟨⟨Z500,Z3690,Z500,Z500⟩,Z1184,(R Z2033 u39 39),Z2792⟩,⟨⟨Z662,Z3854,Z662,Z662⟩,(R Z1362 u31 31),Z2224,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z178,Z3337,Z178,Z178⟩,⟨(R u65 Z853 65),(R (R Z4137 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u95 Z1590 95),(R Z2430 u103 103)⟩,⟨⟨(R u65 Z421 65),Z3545,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1050,Z1843,Z2639⟩,⟨⟨(R Z540 u67 67),Z3724,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1223,(R u57 Z2074 57),Z2824⟩,⟨⟨Z705,Z3884,Z705,Z705⟩,Z1447,Z2258,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3397,(R Z270 u5 5),(R Z270 u5 5)⟩,Z899,(R Z1627 u31 31),(R Z2486 u128 128)⟩,⟨⟨Z453,Z3591,Z453,Z453⟩,Z1095,(R u37 Z1885 37),(R u101 Z2729 101)⟩,⟨⟨Z583,Z3775,Z583,Z583⟩,(R u121 Z1265 121),(R Z2141 u58 58),(R u64 Z2861 64)⟩,⟨⟨Z758,Z3964,Z758,Z758⟩,Z1507,(R u37 Z2291 37),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3278 64),Z35,Z35⟩,⟨Z790,Z4028,Z790,Z790⟩,Z1533,Z2347⟩,⟨⟨(R u7 Z335 7),Z3452,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z947 84),Z1752,(R Z2562 u58 58)⟩,⟨⟨Z483,Z3653,Z483,Z483⟩,(R Z1151 u31 31),(R u101 Z1938 101),Z2773⟩,⟨⟨Z632,Z3825,Z632,Z632⟩,Z1320,Z2195,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,(R (R Z4076 u60 60) u124 124),Z811,Z811⟩,Z1549,(R Z2406 u39 39)⟩,⟨⟨(R u71 Z369 71),Z3503,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2594⟩,⟨⟨(R Z514 u3 3),Z3706,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1198,Z2052,Z2796⟩,⟨⟨Z675,Z3870,Z675,Z675⟩,(R Z1366 u31 31),Z2230,(R Z3024 u60 60)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3351,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z871,Z4153,Z871,Z871⟩,(R u95 Z1595 95),Z2439⟩,⟨⟨(R u65 Z428 65),Z3568,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1072 u69 69),Z1849,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z546,Z3746,Z546,Z546⟩,(R u84 Z1227 84),(R u121 Z2093 121),Z2833⟩,⟨⟨(R u7 Z723 7),Z3889,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1470 u31 31),Z2267,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z287,Z3410,Z287,Z287⟩,(R u84 Z904 84),Z1712,(R u57 Z2493 57)⟩,⟨⟨Z457,Z3596,Z457,Z457⟩,Z1102,(R u101 Z1901 101),(R u101 Z2746 101)⟩,⟨⟨(R Z595 u92 92),Z3782,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1274 121),Z2147,Z2888⟩,⟨⟨Z764,Z3979,Z764,Z764⟩,Z1511,(R u101 Z2316 101),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u64 (R Z3285 u60 60) 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z796,Z4033,Z796,Z796⟩,Z1537,Z2351⟩,⟨⟨(R u7 Z341 7),Z3458,(R u7 Z341 7),(R u7 Z341 7)⟩,Z956,Z1756,(R Z2566 u58 58)⟩,⟨⟨Z487,Z3661,Z487,Z487⟩,(R u71 Z1165 71),Z2022,Z2780⟩,⟨⟨(R Z646 u69 69),Z3830,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1337 u92 92) u122 122),Z2205,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z87,Z3328,Z87,Z87⟩,⟨(R u1 Z830 1),Z4107,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u95 Z1581 95),Z2412⟩,⟨⟨(R u1 Z389 1),Z3522,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1028,Z1827,Z2607⟩,⟨⟨Z522,Z3712,Z522,Z522⟩,Z1212,Z2056,Z2802⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,Z1381,Z2238,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3382,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z883,(R (R Z4159 u60 60) u124 124),Z883,Z883⟩,(R u95 Z1601 95),(R u64 Z2451 64)⟩,⟨⟨Z441,Z3574,Z441,Z441⟩,Z1077,(R Z1865 u116 116),Z2653⟩,⟨⟨Z569,Z3756,Z569,Z569⟩,(R u57 Z1242 57),(R u121 Z2106 121),Z2839⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z3945,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,Z1498,(R Z2274 u124 124),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z293,Z3427,Z293,Z293⟩,Z908,Z1726,(R Z2511 u33 33)⟩,⟨⟨Z467,Z3616,Z467,Z467⟩,Z1120,(R u37 Z1907 37),Z2757⟩,⟨⟨Z599,Z3787,Z599,Z599⟩,(R u121 Z1280 121),(R (R Z2166 u110 110) u122 122),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z771,Z4005,Z771,Z771⟩,Z1515,(R Z2325 u110 110),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u64 (R Z3290 u60 60) 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z800,Z4053,Z800,Z800⟩,Z1541,Z2385⟩,⟨⟨(R u71 Z361 71),Z3469,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z999 84),(R Z1761 u97 97),Z2577⟩,⟨⟨Z493,Z3668,Z493,Z493⟩,(R u95 (R u71 Z1172 71) 95),Z2028,Z2786⟩,⟨⟨Z654,Z3839,Z654,Z654⟩,Z1341,(R Z2220 u123 123),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z156,Z3333,Z156,Z156⟩,⟨(R u65 Z845 65),Z4112,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u95 Z1585 95),Z2420⟩,⟨⟨(R u1 Z405 1),Z3530,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1041,Z1839,Z2618⟩,⟨⟨Z529,Z3718,Z529,Z529⟩,(R u84 Z1219 84),(R Z2060 u103 103),Z2807⟩,⟨⟨(R Z701 u110 110),Z3880,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1397,Z2251,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z261,Z3388,Z261,Z261⟩,⟨(R u84 Z892 84),Z4167,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u95 Z1605 95),(R (R Z2482 u110 110) u128 128)⟩,⟨⟨Z447,Z3579,Z447,Z447⟩,Z1083,(R Z1869 u116 116),(R u37 Z2710 37)⟩,⟨⟨Z573,Z3762,Z573,Z573⟩,(R u57 Z1250 57),Z2124,(R Z2855 u103 103)⟩,⟨⟨(R u71 Z746 71),(R (R Z3957 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1503,(R u37 Z2281 37),(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3434,(R u7 Z304 7),(R u7 Z304 7)⟩,Z917,Z1730,(R u121 Z2525 121)⟩,⟨⟨Z473,Z3632,Z473,Z473⟩,Z1125,(R u37 Z1913 37),Z2764⟩,⟨⟨Z611,Z3801,Z611,Z611⟩,Z1291,Z2170,(R u57 Z2919 57)⟩,⟨⟨Z775,Z4013,Z775,Z775⟩,Z1519,Z2339,(R u95 Z3257 95)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488056 ok2488056)
