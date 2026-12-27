import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2077240 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506497) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 14362001487) (lf 2886000675) (lf 2886000675)) (lf 11953940561512599404548) (lf 108203214782563847118569510)) (node (node (lf 112710479126669) (lf 3457383) (lf 112710479126669) (lf 112710479126669)) (lf 26940786647049) (lf 909391) (lf 7449927727)) (node (node (lf 5704425477) (lf 14362001415) (lf 5704425477) (lf 5704425477)) (lf 12819226791) (lf 53332287348761) (lf 141304224653533)) (node (node (lf 85837127537679366701088780) (lf 13087637548) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1531963) (lf 122610245099679) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3440973) (lf 1409359877) (lf 1409359877)) (node (lf 3020234789) (lf 138552693194836) (lf 3020234789) (lf 3020234789)) (lf 8486466157489704943750) (lf 15638257893)) (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (lf 8560118005452542083208) (lf 5704933395) (lf 7449944113)) (node (node (lf 30238650343447) (lf 102264782405656) (lf 30238650343447) (lf 30238650343447)) (lf 91880723694654925561987088) (lf 53332555816989) (lf 14093884496544365527102)) (node (node (lf 4228128799) (lf 116560447045686) (lf 4228128799) (lf 4228128799)) (lf 1024059) (lf 12986944728738600517712) (lf 3178785))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 774711505958748292) (lf 139654889193596) (lf 774711505958748292) (lf 774711505958748292)) (lf 1695949) (lf 15906726059)) (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417261) (lf 48933972254741) (lf 811091)) (node (node (lf 7895918115861830975622) (lf 102265050841116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550856883) (lf 121510733455517) (lf 3195139)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (lf 69823350956063) (lf 6913040483) (lf 3244331))) (node (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (lf 100616656707747) (lf 7315628109) (lf 139104127639781)) (node (node (lf 10403094675) (lf 11274616839) (lf 10403094675) (lf 10403094675)) (lf 1062946280693858444) (lf 48934106587207) (lf 17181769912)) (node (node (lf 828750302635278484) (lf 11274813480) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437512784544503480342) (lf 53332690034775) (lf 3227913)) (node (node (lf 53330676293649) (lf 14227767363) (lf 53330676293649) (lf 53330676293649)) (lf 4362592289) (lf 13134568226422340206660) (lf 3424567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195205) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 15301640271) (lf 12013838499) (lf 12013838499)) (lf 15369674949) (lf 127008828350631)) (node (node (lf 112711552966797) (lf 3359083) (lf 112711552966797) (lf 112711552966797)) (lf 10920940888539839889416) (lf 1958095) (lf 69826438291503)) (node (node (lf 117108525670547) (lf 15301640199) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 8255168603) (lf 16980476124)) (node (node (lf 86322065875085) (lf 117659287601196) (lf 86322065875085) (lf 86322065875085)) (lf 105015911211163) (lf 9371954918370892693662) (lf 3408153))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 6778331173) (lf 126458199326806) (lf 6778331173) (lf 6778331173)) (lf 15637995657) (lf 15638257833)) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 10994520702001000833058) (lf 14430150867) (lf 1657385143260479568)) (node (node (lf 47832447049751) (lf 10201194520) (lf 47832447049751) (lf 47832447049751)) (lf 97318457409680) (lf 53332555767837) (lf 141304358756543)) (node (node (lf 6375596059) (lf 126456051843126) (lf 6375596059) (lf 6375596059)) (lf 4362444829) (lf 12986944727638820388896) (lf 3227941))) (node (node (node (lf 581639) (lf 3473755) (lf 581639) (lf 581639)) (lf 1026915284316102788) (lf 1794255) (lf 1071986469458690218)) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (lf 90673421184014633310388236) (lf 12544182333624451366932) (lf 1859795)) (node (node (lf 48929945346069) (lf 10469629980) (lf 48929945346069) (lf 48929945346069)) (lf 12550824083) (lf 123709890928797) (lf 3285391)) (node (node (lf 1318945) (lf 1597504) (lf 1318945) (lf 1318945)) (lf 69823216672815) (lf 15504023779) (lf 3178801))) (node (node (node (lf 10268778629) (lf 3490145) (lf 10268778629) (lf 10268778629)) (lf 127005875314855) (lf 15906513101) (lf 139104127590573)) (node (node (lf 14161207443) (lf 12214255623) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 103367511432038939215151126) (lf 17181769912)) (node (node (lf 1269787) (lf 13892911144) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 53332690001951) (lf 3162383)) (node (node (lf 88521357631641) (lf 15033172035) (lf 88521357631641) (lf 88521357631641)) (lf 565315) (lf 13134568226422339960868) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 16912449615) (lf 15235080355) (lf 15235080355)) (lf 117111747289221) (lf 1071984270166769830)) (node (node (lf 385041) (lf 3195245) (lf 385041) (lf 385041)) (lf 101716705222823) (lf 12396644407632502292496) (lf 140203773485231)) (node (node (lf 117108525670533) (lf 16912449543) (lf 117108525670533) (lf 117108525670533)) (lf 35737416605737) (lf 14832853147) (lf 69827243663423)) (node (node (lf 121506572181645) (lf 138550008840236) (lf 121506572181645) (lf 121506572181645)) (lf 104466155389082) (lf 53332690051105) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 126458870415456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1044949476048404616) (lf 15638241449)) (node (node (lf 3288473613) (lf 3539315) (lf 3288473613) (lf 3288473613)) (lf 102815948431523) (lf 14430134419) (lf 1657384043480219696)) (node (node (lf 87421443301523) (lf 123155503644696) (lf 87421443301523) (lf 87421443301523)) (lf 450611) (lf 68725718556749) (lf 140203706269886)) (node (node (lf 86441664369572614550798358) (lf 12482797626) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11658900736126495326236) (lf 141302345474257) (lf 3326247))) (node (node (node (lf 1630343) (lf 3244381) (lf 1630343) (lf 1630343)) (lf 56627600613411) (lf 1925339) (lf 68726792478821)) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (lf 130303739125925) (lf 121510330785941) (lf 8523800679)) (node (node (lf 10330573015638421454868) (lf 123155772080156) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 169328146415636) (lf 139103053717709) (lf 3416479)) (node (node (lf 53330676293663) (lf 14362001472) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309487) (lf 15504007331) (lf 3375413))) (node (node (node (lf 11342585993) (lf 3391845) (lf 11342585993) (lf 11342585993)) (lf 6715398561535624495238) (lf 15906611405) (lf 1135037413930598572)) (node (node (lf 1677893651) (lf 524295) (lf 1677893651) (lf 1677893651)) (lf 7449600047) (lf 122609976533143) (lf 8389615675)) (node (node (lf 10404369013426501148690) (lf 125355600674856) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 828762948696850582) (lf 105784551419033653416149022) (lf 3293455)) (node (node (lf 123705863938201) (lf 15435874371) (lf 123705863938201) (lf 123705863938201)) (lf 1614019) (lf 1062975421309026468) (lf 3326269)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 2751766563) (lf 117661971955796) (lf 2751766563) (lf 2751766563)) (lf 1630279) (lf 57731273498665)) (node (node (lf 9961593105864873607174) (lf 3375473) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128105521160357) (lf 1008921229322190992) (lf 1144045712428351662)) (node (node (lf 1237015) (lf 85772107743256) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 999920078253867162) (lf 69826438225983)) (node (node (lf 990878240020267148) (lf 12214362166) (lf 990878240020267148) (lf 990878240020267148)) (lf 4362559533) (lf 53332555800657) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 138553766936676) (lf 95119098552453) (lf 95119098552453)) (lf 745549) (lf 7315742763)) (node (node (lf 5435957257) (lf 3195259) (lf 5435957257) (lf 5435957257)) (lf 129205167055019) (lf 48933972369429) (lf 974899)) (node (node (lf 118209782161559) (lf 139648178307096) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 123709890978005) (lf 17249050849)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 35738356211759) (lf 1153045214564941984) (lf 3457321))) (node (node (node (lf 22541666164741) (lf 3244383) (lf 22541666164741) (lf 22541666164741)) (lf 56628540137507) (lf 6241787981) (lf 8389501005)) (node (node (lf 1543675923) (lf 10200743943) (lf 1543675923) (lf 1543675923)) (lf 792728653582860428) (lf 120960574963860) (lf 7986798647)) (node (node (lf 101715631349911) (lf 139648446742556) (lf 101715631349911) (lf 101715631349911)) (lf 11437260579116744491030) (lf 9298167940976811344076) (lf 3547567)) (node (node (lf 53330676293661) (lf 16912449600) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866527) (lf 55531981545509) (lf 3506485))) (node (node (node (lf 9887652997286160605188) (lf 3539301) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1384489) (lf 1695823) (lf 7449960551)) (node (node (lf 46731190542357) (lf 1105999) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 122060220711062) (lf 114248139091603012690067514)) (node (node (lf 102815008776339) (lf 100067101294636) (lf 102815008776339) (lf 102815008776339)) (lf 12416639145) (lf 140202833862871) (lf 3391763)) (node (node (lf 1008894837821472912) (lf 17046683715) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1613893) (lf 65428391780391) (lf 3375425))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 548869) (lf 548869)) (node (lf 87650737709102135901454371) (lf 14362992726) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 14295867589) (lf 128108608643239)) (node (node (lf 112711552868493) (lf 3506535) (lf 112711552868493) (lf 112711552868493)) (lf 57727112224777) (lf 1712335) (lf 8523735087)) (node (node (lf 83418980732527781374738436) (lf 14362402902) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 53332287332377) (lf 140754468831452)) (node (node (lf 88521223397525) (lf 11543371820) (lf 88521223397525) (lf 88521223397525)) (lf 4228341803) (lf 140202699579551) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 24741763391493) (lf 139652204838996) (lf 24741763391493) (lf 24741763391493)) (lf 15637995717) (lf 15638257893)) (node (node (lf 1302663) (lf 3506545) (lf 1302663) (lf 1302663)) (lf 8560118009301034107016) (lf 6107619411) (lf 7449747505)) (node (node (lf 47830836387863) (lf 10201071640) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526761) (lf 68725718605909) (lf 14093884494345342271550)) (node (node (lf 6375612447) (lf 117659958689846) (lf 6375612447) (lf 6375612447)) (lf 532525) (lf 12986944728738600517664) (lf 3359011))) (node (node (node (lf 73735) (lf 3490135) (lf 73735) (lf 73735)) (lf 1026915284316102818) (lf 1679555) (lf 16040943843)) (node (node (lf 9731940489) (lf 3441021) (lf 9731940489) (lf 9731940489)) (lf 3288703019) (lf 51132995510293) (lf 811059)) (node (node (lf 7896026205551422750854) (lf 10469507100) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388643) (lf 139103053766813) (lf 3227907)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 7181475939) (lf 3309867))) (node (node (node (lf 92918464454789) (lf 3408225) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 100344827939109294114897932) (lf 130307900350637)) (node (node (lf 12013707411) (lf 11275395112) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 47834326425623) (lf 2097336)) (node (node (lf 828746454143238280) (lf 11274838056) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107957927) (lf 69825498701915) (lf 3178765)) (node (node (lf 87045020344130017658339344) (lf 14228676692) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356162593) (lf 13134568226422340206628) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 15302516836) (lf 15235063971) (lf 15235063971)) (lf 14295801989) (lf 1071984270166999238)) (node (node (lf 918820095555379332) (lf 3391851) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940892388331929608) (lf 1712209) (lf 110621361574202983892762670)) (node (node (lf 86321931657349) (lf 15301927012) (lf 86321931657349) (lf 86321931657349)) (lf 3288719405) (lf 104576584825608357357961242) (lf 140754468831452)) (node (node (lf 121506572230805) (lf 123156845821996) (lf 121506572230805) (lf 121506572230805)) (lf 102816351084699) (lf 9371950412022486253726) (lf 3424537))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 55528088969221) (lf 138552827412566) (lf 55528088969221) (lf 55528088969221)) (lf 15638077637) (lf 15638257833)) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 10994736874783114616866) (lf 14698586323) (lf 1657385143260479536)) (node (node (lf 84022336846697872777953286) (lf 13892780056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 97318457376912) (lf 68725987057741) (lf 140754603065566)) (node (node (lf 4228112407) (lf 138550679928886) (lf 4228112407) (lf 4228112407)) (lf 368669) (lf 141302345490653) (lf 3211559))) (node (node (node (lf 1122439) (lf 3490139) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 1925327) (lf 1941613)) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (lf 97318390292645) (lf 12544200348022960848916) (lf 1859763)) (node (node (lf 48930482233367) (lf 13892812828) (lf 48930482233367) (lf 48930482233367)) (lf 837769598262853778) (lf 139103322218701) (lf 3293443)) (node (node (lf 53328528793629) (lf 647232) (lf 53328528793629) (lf 53328528793629)) (lf 69823216672799) (lf 15772459235) (lf 3211569))) (node (node (node (lf 11342520453) (lf 3514795) (lf 11342520453) (lf 11342520453)) (lf 100617059360931) (lf 14832738501) (lf 130307497500845)) (node (node (lf 14161240211) (lf 12214919222) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 103367511405016791359471638) (lf 8523849851)) (node (node (lf 50029859676187) (lf 116559507521576) (lf 50029859676187) (lf 50029859676187)) (lf 7010591510958326464662) (lf 69825498701855) (lf 3211535)) (node (node (lf 123705863954589) (lf 15033983072) (lf 123705863954589) (lf 123705863954589)) (lf 581699) (lf 1062977070778040516) (lf 3244349)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 16913129596) (lf 15235113123) (lf 15235113123)) (lf 125907840311429) (lf 1071983720075411622)) (node (node (lf 647185) (lf 3211631) (lf 647185) (lf 647185)) (lf 101716168335497) (lf 15101206733) (lf 140203773452463)) (node (node (lf 702645114753925252) (lf 16912539772) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288703017) (lf 14967070931) (lf 69827243532351)) (node (node (lf 720662262378037388) (lf 139649520484396) (lf 720662262378037388) (lf 720662262378037388)) (lf 102816283967642) (lf 53332690018385) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 95119098552483) (lf 138553498501216) (lf 95119098552483) (lf 95119098552483)) (lf 127556637982856) (lf 1908905)) (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (lf 129204227498147) (lf 14698569875) (lf 1007735)) (node (node (lf 100615582834835) (lf 125354526933016) (lf 100615582834835) (lf 100615582834835)) (lf 483379) (lf 68725718556701) (lf 17249067261)) (node (node (lf 10805829787) (lf 13087752250) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 141302345375905) (lf 3375401))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 1053962173398220994) (lf 8389501029)) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (lf 130303739125901) (lf 117112149942421) (lf 8523800663)) (node (node (lf 10330573011789929414664) (lf 125354795368476) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1499191) (lf 121510330736797) (lf 3449251)) (node (node (lf 18143888220177) (lf 15033172032) (lf 18143888220177) (lf 18143888220177)) (lf 105015911309471) (lf 15772442787) (lf 3391797))) (node (node (node (lf 11342651529) (lf 3424613) (lf 11342651529) (lf 11342651529)) (lf 8486285992611741450374) (lf 14832738445) (lf 1067481769849749676)) (node (node (lf 46730922074131) (lf 1105984) (lf 46730922074131) (lf 46730922074131)) (lf 91277957943850287122169894) (lf 122060220809414) (lf 8523833451)) (node (node (lf 102815008792731) (lf 126455112319016) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 105785658223678075989245982) (lf 3326223)) (node (node (lf 123705863938193) (lf 15436636262) (lf 123705863938193) (lf 123705863938193)) (lf 1630403) (lf 1062977070777794724) (lf 3277119)))) (node (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 123159530176596) (lf 55528088969251) (lf 55528088969251)) (lf 12027664488512300269574) (lf 7047274537)) (node (node (lf 1187975) (lf 3408241) (lf 1187975) (lf 1187975)) (lf 6789194545579406164104) (lf 1728595) (lf 7449976913)) (node (node (lf 17044108140563) (lf 92369177608216) (lf 17044108140563) (lf 17044108140563)) (lf 4362477609) (lf 1810525) (lf 14093884496544902529118)) (node (node (lf 990879889489035404) (lf 13087719478) (lf 990879889489035404) (lf 990879889489035404)) (lf 4362559517) (lf 53332555800609) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 139653278580836) (lf 125905692598437) (lf 125905692598437)) (lf 745539) (lf 109412288176133265261609002)) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (lf 129205167022243) (lf 51132995625029) (lf 1007715)) (node (node (lf 118209782145171) (lf 92369446043676) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 139103322218715) (lf 141304291885280)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 35738356211743) (lf 1153045214564843680) (lf 3506473))) (node (node (node (lf 22541666230281) (lf 3277151) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 7315529805) (lf 8389500973)) (node (node (lf 5570224147) (lf 10201653272) (lf 5570224147) (lf 5570224147)) (lf 1062946280693907620) (lf 117112082825364) (lf 7986667575)) (node (node (lf 101715094462601) (lf 94569274638376) (lf 101715094462601) (lf 101715094462601)) (lf 11437512784544503578662) (lf 8265136760400524181660) (lf 3383707)) (node (node (lf 35736342700049) (lf 17046683712) (lf 35736342700049) (lf 35736342700049)) (lf 1144019321196232862) (lf 59930430971973) (lf 3522869))) (node (node (node (lf 86321394720901) (lf 3359079) (lf 86321394720901) (lf 86321394720901)) (lf 26940786663461) (lf 663631) (lf 8523735147)) (node (node (lf 1677893637) (lf 1695879) (lf 1677893637) (lf 1677893637)) (lf 11745452199) (lf 999917328870719638) (lf 2072701)) (node (node (lf 120409073868947) (lf 102266124582956) (lf 120409073868947) (lf 120409073868947)) (lf 12416639129) (lf 123710025162911) (lf 3473683)) (node (node (lf 1335331) (lf 17047249022) (lf 1335331) (lf 1335331)) (lf 55531042086981) (lf 108203214782563847118798918) (lf 3408193))))) (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 15033172047) (lf 11208532131) (lf 11208532131)) (lf 15369609413) (lf 131407277777095)) (node (node (lf 95118293049477) (lf 3539303) (lf 95118293049477) (lf 95118293049477)) (lf 10920688686960707141640) (lf 1695943) (lf 69826438324327)) (node (node (lf 86321931657363) (lf 15033171975) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 1794139) (lf 17181941996)) (node (node (lf 88521223397517) (lf 13892943916) (lf 88521223397517) (lf 88521223397517)) (lf 94905178124557991190806554) (lf 8265145767599913156766) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 123159664394326) (lf 55528357437477) (lf 55528357437477)) (lf 13356277897) (lf 128108608659625)) (node (node (lf 1433735) (lf 3539313) (lf 1433735) (lf 1433735)) (lf 1400875) (lf 5839151123) (lf 7315529777)) (node (node (lf 47832447000599) (lf 10201096216) (lf 47832447000599) (lf 47832447000599)) (lf 97318390276241) (lf 53332555767885) (lf 141304358887647)) (node (node (lf 2080595991) (lf 123157516910646) (lf 2080595991) (lf 2080595991)) (lf 532509) (lf 12986944728738600452128) (lf 3391779))) (node (node (node (lf 188423) (lf 3539287) (lf 188423) (lf 188423)) (lf 1026913085091496068) (lf 1794253) (lf 16040943787)) (node (node (lf 10805715085) (lf 3473789) (lf 10805715085) (lf 10805715085)) (lf 3020251173) (lf 12544200349672429731908) (lf 679987)) (node (node (lf 1253401) (lf 10469531676) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 123709890928845) (lf 3252619)) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 6778806307) (lf 3391789))) (node (node (node (lf 9731907717) (lf 3440993) (lf 9731907717) (lf 9731907717)) (lf 100617059377319) (lf 14027432133) (lf 139104127639725)) (node (node (lf 14161191059) (lf 11543085063) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 52232641372183) (lf 1900728)) (node (node (lf 828750302635278472) (lf 13087604776) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015777091751) (lf 53332690034719) (lf 3260685)) (node (node (lf 87046200935750735069642768) (lf 14362001475) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4362477601) (lf 13134550210374361710628) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 15435874383) (lf 11476983971) (lf 11476983971)) (lf 15369543813) (lf 1071984270166999206)) (node (node (lf 918828891648401540) (lf 3457387) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940892388331913224) (lf 6510223437) (lf 140203773485287)) (node (node (lf 117108525703317) (lf 15435874311) (lf 117108525703317) (lf 117108525703317)) (lf 3288719401) (lf 14967087323) (lf 2089087)) (node (node (lf 88521223348365) (lf 125355869110316) (lf 88521223348365) (lf 88521223348365)) (lf 104466155454634) (lf 1843297) (lf 3473689))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 6778363941) (lf 139652339056726) (lf 6778363941) (lf 6778363941)) (lf 127557309087940) (lf 1908965)) (node (node (lf 927837191354318982) (lf 3473779) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736881380318609451) (lf 14295916691) (lf 1657385143260282928)) (node (node (lf 84023517438318590189256710) (lf 116558433779736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318323159184) (lf 53332555702301) (lf 140754603065534)) (node (node (lf 6375596055) (lf 139650191573046) (lf 6375596055) (lf 6375596055)) (lf 1024045) (lf 141302345490641) (lf 3227943))) (node (node (node (lf 1237127) (lf 3178845) (lf 1237127) (lf 1237127)) (lf 25841275035683) (lf 1794243) (lf 7315742821)) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (lf 130304007577771) (lf 12544200349672429617172) (lf 1728691)) (node (node (lf 48930482233353) (lf 116558702215196) (lf 48930482233353) (lf 48930482233353)) (lf 417829) (lf 123709890863261) (lf 3326211)) (node (node (lf 35736342749209) (lf 1695808) (lf 35736342749209) (lf 35736342749209)) (lf 96111964126363120197550110) (lf 15369789603) (lf 3244337))) (node (node (node (lf 92919001391241) (lf 3539297) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 15906480325) (lf 139104127393965)) (node (node (lf 7748434236364146507923) (lf 12482723847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 103367511432038939215052822) (lf 8389615723)) (node (node (lf 10404368998033204142098) (lf 117659019165736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552530086) (lf 69825364451415) (lf 3244303)) (node (node (lf 123705863954585) (lf 15301640259) (lf 123705863954585) (lf 123705863954585)) (lf 680003) (lf 1062977070778040484) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 17046683727) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125908377182341) (lf 1908841)) (node (node (lf 385031) (lf 3285391) (lf 385031) (lf 385031)) (lf 128105521160359) (lf 14027432081) (lf 1076488969238724782)) (node (node (lf 954846693886673028) (lf 17046683655) (lf 954846693886673028) (lf 954846693886673028)) (lf 4362477613) (lf 14967070875) (lf 69826975227967)) (node (node (lf 990879889489084564) (lf 102266795671606) (lf 990879889489084564) (lf 990879889489084564)) (lf 855786745484361882) (lf 53332690018337) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 125905424130211) (lf 139653010145376) (lf 125905424130211) (lf 125905424130211)) (lf 127557309087880) (lf 1925227)) (node (node (lf 2214731785) (lf 3449251) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 8043744303020015894674) (lf 974947)) (node (node (lf 118207768879251) (lf 126454038577176) (lf 118207768879251) (lf 118207768879251)) (lf 417827) (lf 105181121531399715726917660) (lf 141304359002337)) (node (node (lf 10805829783) (lf 12482895930) (lf 10805829783) (lf 10805829783)) (lf 35738356244535) (lf 1153045214564942032) (lf 3408169))) (node (node (node (lf 13745036271621) (lf 3342685) (lf 13745036271621) (lf 13745036271621)) (lf 56628003282983) (lf 1679437) (lf 7315693645)) (node (node (lf 7674638256168252833928) (lf 3506559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304007577765) (lf 121510330671253) (lf 8523800631)) (node (node (lf 10330573015638421454856) (lf 126454307012636) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638307581975) (lf 139103053717661) (lf 3482023)) (node (node (lf 53328528777241) (lf 15301640256) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866551) (lf 8634112179769926238370) (lf 3424565))) (node (node (node (lf 6198790635083801870468) (lf 3457381) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322021408760414342) (lf 15906480269) (lf 1135037413527748780)) (node (node (lf 5704425491) (lf 1597575) (lf 5704425491) (lf 5704425491)) (lf 11879702695) (lf 122060220809366) (lf 8523833435)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 855784546461073558) (lf 123710025195735) (lf 3490065)) (node (node (lf 123705863905425) (lf 16912449603) (lf 123705863905425) (lf 123705863905425)) (lf 1728707) (lf 1892455) (lf 3326271)))) (node (node (node (node (lf 873787397950718084) (lf 3260747) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020202019) (lf 125358553464916) (lf 3020202019) (lf 3020202019)) (lf 12027736546106338197510) (lf 7047258153)) (node (node (lf 1302673) (lf 3441009) (lf 1302673) (lf 1302673)) (lf 8560118009301034123428) (lf 5839167571) (lf 7449976881)) (node (node (lf 30238247673875) (lf 94568200896536) (lf 30238247673875) (lf 30238247673875)) (lf 3288670225) (lf 53332555817045) (lf 14093884496544902529086)) (node (node (lf 1302559) (lf 12214460470) (lf 1302559) (lf 1302559)) (lf 483373) (lf 53332555735073) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130181) (lf 138553901154406) (lf 125905424130181) (lf 125905424130181)) (lf 876635) (lf 16040960235)) (node (node (lf 5436088337) (lf 3375485) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 46734814781461) (lf 1007699)) (node (node (lf 118209782210711) (lf 94568469331996) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 123709890977949) (lf 3162371)) (node (node (lf 12819095707) (lf 123157785346106) (lf 12819095707) (lf 12819095707)) (lf 69823350956087) (lf 1153045214430625952) (lf 3522857))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 88859811084653856798556166) (lf 6241755205) (lf 7315497005)) (node (node (lf 82814444134824463330082835) (lf 10469212167) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1062946280693907596) (lf 120960574849172) (lf 17248886969)) (node (node (lf 101715631349897) (lf 100066832859176) (lf 101715631349897) (lf 101715631349897)) (lf 11437512784544503578646) (lf 9298167940976811278492) (lf 3178761)) (node (node (lf 53328528744465) (lf 1695811) (lf 53328528744465) (lf 53328528744465)) (lf 1144019320927797406) (lf 57731139018789) (lf 3359031))) (node (node (node (lf 95117487743109) (lf 3408231) (lf 95117487743109) (lf 95117487743109)) (lf 22542605918217) (lf 647239) (lf 7449960495)) (node (node (lf 5704458261) (lf 14227767303) (lf 5704458261) (lf 5704458261)) (lf 12819226795) (lf 53332287348821) (lf 8389615709)) (node (node (lf 981871590655615122) (lf 11543248940) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416524441) (lf 140202833862815) (lf 3522835)) (node (node (lf 2617548835) (lf 14227767375) (lf 2617548835) (lf 2617548835)) (lf 55531042021381) (lf 108203214782563847118798886) (lf 3440961))))) (node (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 15034081376) (lf 11476967587) (lf 11476967587)) (lf 13758931077) (lf 131407143526567)) (node (node (lf 112710479093893) (lf 3228009) (lf 112710479093893) (lf 112710479093893)) (lf 10920940892388331929636) (lf 1827023) (lf 69826438324271)) (node (node (lf 117108257235091) (lf 15033491552) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 6376104027) (lf 17181941980)) (node (node (lf 121506840682651) (lf 116559775957036) (lf 121506840682651) (lf 121506840682651)) (lf 105015911276699) (lf 9371954918371161129118) (lf 3375385))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 2751766533) (lf 125358687682646) (lf 2751766533) (lf 2751766533)) (lf 15638077639) (lf 1908967)) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 58827831894059) (lf 102157552558725185994768402) (lf 7047094321)) (node (node (lf 47832446984211) (lf 13087473688) (lf 47832446984211) (lf 47832446984211)) (lf 97318457409704) (lf 68725987057749) (lf 141304358887615)) (node (node (lf 4228112411) (lf 125356540198966) (lf 4228112411) (lf 4228112411)) (lf 1024065) (lf 12986944728738332016672) (lf 3178789))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (lf 1026915284114751620) (lf 1925325) (lf 15772442795)) (node (node (lf 11879456909) (lf 3506557) (lf 11879456909) (lf 11879456909)) (lf 3288703013) (lf 12544200349672429731860) (lf 13651140118577370775602)) (node (node (lf 13745439023113) (lf 13087506460) (lf 13745439023113) (lf 13745439023113)) (lf 12550824099) (lf 139103322218709) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 548928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705567) (lf 7181492323) (lf 3457327))) (node (node (node (lf 92919001325701) (lf 3473761) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 14832771277) (lf 139104127590605)) (node (node (lf 10403111059) (lf 11543830572) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 103367511432038939215151174) (lf 17181769912)) (node (node (lf 828750302635262088) (lf 11274936360) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015777091735) (lf 69825498701911) (lf 3293453)) (node (node (lf 87046201075363972919820304) (lf 14362894422) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1441187619047604256) (lf 13134568224772871192612) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 15436734566) (lf 12013854883) (lf 12013854883)) (lf 125908377247941) (lf 1044962122311188646)) (node (node (lf 253969) (lf 3178861) (lf 253969) (lf 253969)) (lf 101716168335525) (lf 6510223377) (lf 131407411994799)) (node (node (lf 117108257235077) (lf 15436144742) (lf 117108257235077) (lf 117108257235077)) (lf 4362477615) (lf 14832853203) (lf 69827243663455)) (node (node (lf 121506840682645) (lf 126455380754476) (lf 121506840682645) (lf 121506840682645)) (lf 104466155454618) (lf 53332690051153) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3227987) (lf 10000343173) (lf 10000343173)) (node (lf 6778298373) (lf 125359358771296) (lf 6778298373) (lf 6778298373)) (lf 114362498449544) (lf 15638241449)) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (lf 102816082665643) (lf 14698602707) (lf 1657385142991847472)) (node (node (lf 84023517546408279781031942) (lf 117657945423896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466419) (lf 68725987057693) (lf 140754602934462)) (node (node (lf 6375858207) (lf 12482773050) (lf 6375858207) (lf 6375858207)) (lf 1024029) (lf 141302345490593) (lf 3309863))) (node (node (node (lf 1368199) (lf 3195229) (lf 1368199) (lf 1368199)) (lf 30239321546787) (lf 1925315) (lf 7315742765)) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (lf 95119232770189) (lf 121510330785989) (lf 15168323762)) (node (node (lf 10330320810210796666888) (lf 117658213859356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 303125) (lf 139103322218653) (lf 3350935)) (node (node (lf 53328528793625) (lf 14227767360) (lf 53328528793625) (lf 53328528793625)) (lf 96114251527134608856825886) (lf 15772475619) (lf 3309873))) (node (node (node (lf 10268844169) (lf 3375461) (lf 10268844169) (lf 10268844169)) (lf 127005875364007) (lf 13758931085) (lf 1135037413930598604)) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 118211661586583) (lf 8389615707)) (node (node (lf 10404369013426501156891) (lf 123156577386536) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855785096552530070) (lf 69825364418591) (lf 3260687)) (node (node (lf 88521223381137) (lf 15302418532) (lf 88521223381137) (lf 88521223381137)) (lf 811075) (lf 1044961022799544484) (lf 3309885)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 17047347326) (lf 1351717) (lf 1351717)) (lf 8412670172895966150788) (lf 7047274597)) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (lf 101716168319113) (lf 15101206673) (lf 1144045712696787118)) (node (node (lf 954848892909928580) (lf 17046757502) (lf 954848892909928580) (lf 954848892909928580)) (lf 3288702993) (lf 14698569883) (lf 69826975096895)) (node (node (lf 990879889489084556) (lf 12214337590) (lf 990879889489084556) (lf 990879889489084556)) (lf 532539) (lf 53332689952801) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 126459138850916) (lf 125905692565667) (lf 125905692565667)) (lf 127557309071496) (lf 7449976939)) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (lf 102816082649251) (lf 1744981) (lf 974931)) (node (node (lf 100615985504407) (lf 138548666662936) (lf 100615985504407) (lf 100615985504407)) (lf 417811) (lf 105181121517887267174711324) (lf 17249067233)) (node (node (lf 12819112095) (lf 13893058618) (lf 12819112095) (lf 12819112095)) (lf 69823350956091) (lf 1013431976714698912) (lf 3424553))) (node (node (node (lf 22541129293829) (lf 3211615) (lf 22541129293829) (lf 22541129293829)) (lf 56628540153895) (lf 5436448837) (lf 7315693613)) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (lf 130303739076749) (lf 120960574963908) (lf 7986798679)) (node (node (lf 10330573015638421438472) (lf 138548935098396) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 65425170161703) (lf 139103053652125) (lf 3514795)) (node (node (lf 53328528777233) (lf 15435874368) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866543) (lf 1876069) (lf 3473717))) (node (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 1946361877) (lf 1695751) (lf 1946361877) (lf 1946361877)) (lf 12819243183) (lf 118211594469526) (lf 8523833403)) (node (node (lf 120409073885339) (lf 139649252048936) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 140202833862875) (lf 3358995)) (node (node (lf 1008894837821505680) (lf 16913031292) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1859779) (lf 56631493189671) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 6778298403) (lf 126458065109076) (lf 6778298403) (lf 6778298403)) (lf 15503909063) (lf 1621353597059760168)) (node (node (lf 1433745) (lf 3457393) (lf 1433745) (lf 1433745)) (lf 8560081976655523119240) (lf 6107603027) (lf 7449944145)) (node (node (lf 47830433718291) (lf 100065759117336) (lf 47830433718291) (lf 47830433718291)) (lf 4362477585) (lf 68725987057755) (lf 14093884496544902398014)) (node (node (lf 2214846487) (lf 13893025846) (lf 2214846487) (lf 2214846487)) (lf 483357) (lf 53332287299617) (lf 3522847))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 139653412798566) (lf 125905692565637) (lf 125905692565637)) (lf 12175328519692063703106) (lf 15906726115)) (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (lf 1053944579064422562) (lf 51133264076869) (lf 1007667)) (node (node (lf 6715326495144419672198) (lf 100066027552796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840787) (lf 139103053766869) (lf 3187075)) (node (node (lf 14966579355) (lf 125356808634426) (lf 14966579355) (lf 14966579355)) (lf 69823350956079) (lf 1859683) (lf 3195179))) (node (node (node (lf 9740061023700435124228) (lf 3342687) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 88859811120685952352403462) (lf 7315497029) (lf 110016824868412175078228012)) (node (node (lf 10134659219) (lf 10470088732) (lf 10134659219) (lf 10134659219)) (lf 1062944631225090188) (lf 1761367) (lf 2097384)) (node (node (lf 720660063086346376) (lf 102265856147496) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437512780695877238806) (lf 1826911) (lf 3211529)) (node (node (lf 53330676293657) (lf 1597519) (lf 53330676293657) (lf 53330676293657)) (lf 4362592305) (lf 59930162274341) (lf 3408183))) (node (node (node (lf 95118293082253) (lf 3424615) (lf 95118293082253) (lf 95118293082253)) (lf 57727112241161) (lf 778319) (lf 8523735143)) (node (node (lf 5704491029) (lf 14228185172) (lf 5704491029) (lf 5704491029)) (lf 16040452267) (lf 48934106603545) (lf 1711436586065690716)) (node (node (lf 1286173) (lf 11543273516) (lf 1286173) (lf 1286173)) (lf 101717040758936) (lf 140202699612375) (lf 3178773)) (node (node (lf 2885984291) (lf 14228774996) (lf 2885984291) (lf 2885984291)) (lf 11953868503918561476612) (lf 108203214755541699262988326) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p2077240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22cc4054bbb85ca0d6a5dcc0fd01fe078a3b0c8b30ec12ede3198073086d2ed620c84e6976717443674b4d87ea1c1c382850f16992ec627b84f9095e161a5d7ca3f0db226b25d6ca2d0db626b25d5ca690f652ea61d389da903f207c21f4ba78e761b8a5d2c2290c3a0a325d1c5c10c3220f45be85e29743192c3844b9f86620d7a5cec55509b12b561b8836f06022b525cdc8650b512e66319807308652e5e29384c6972b014c5c44b938d7a131a5c8c121023a1d125c7c229171b0cc41a84b8b84960dc2569c3510d8a131a3dccad30f712e26125828a95cb049436d835c8f930c843e4809890eb1bfc3c8cae510e91e2e45a878a8eb31d643c8476b8ed602625c3c5c10bf5294e08684d88eb71d6c36d812514a52e1631386de9707022416f47558eaa1ee23dbc8b50f6d2e0639c8a3496ff0a341f38a6394c61eda40dc81b087d29fe0ab87b911421e32419ca7f10652df656687b496f704e427b4b798b2205425bbc37906dd2dd6029828c96e703f45b8c50303be05425b7c5e50d8213225b6c13906dd2dae1d9836c96d31ce45b3c62d0dbd2d9610b835096c703f42644b61880a17aa5afc407006a11da40ec26106d9088e111828c8e9310fc3a4881c96bb0224170478f90d61e3a5adc40d0bdd2d6633b84190c2529ee15a82de83db07b453d4b5782720dc25aac5c9083e188c3074b538c4e2cb25a8c6d904ae0d6a5a7c045008e0d7a41ec61904ae0a1a124c8cd1079090e121800f04912d36238864108a52d2e0708b498a2205f239fc0990ed21cfc41384908fe71dbc44a87f28eff18bc11e82a082070024081873d116e1dfa5a3c5c90812188c2f74b458aea12bc2794b438956135a5a0c5cb0bd52cfe08784da902f100440b88b7100d2cf639f8817087d2cee33f85670e412ce645d8740966f0c7c24786b0966b18f434b830505fe0e32596c41f15da1b243074b238daa0ef433f861b14912c0605b80b507cd21c60df85150b0d1c8e24e84e88e431c8c3598720906b1ae435f871e8fa722d441a47518daa0f0c1ae470b80ae02b40c7c17307a60e3a02bc2af1659015602b8b01003e014c0128021004602bc05a80b70172046402a891b031e25d41d38057160225820c7c96111c625a44b2818f06f6257419883a512760d443e9839707461d444af895b0ff62bdc1f383b3071a0e3c1578b22831f058c0b286e50c2a189c316897312e217042f288710ea2226c1d2893b031e1abc358867f0c9625dc399870a960301545708b0112452cce20485ea9663127c29184ca965f19fc3544b0180aa2b8405b80b5004600845804819903210fa596c3d107192c0631986e506f2247c1988b0106a12cae399870696530f5c1ec80ac964f265c1ea89da964b15e43974b2382e602b2590c2b107252c7e1d9838e963b043458dc555163312a426c4b178cfe1aba58ac5670e3d2c4e0d98af5871e0e4c0db8af496230c8c0564b0f87aa0dba586c37d161718cc3734b09821a057a583c6c909b12c161d1839712f52ad629385a890f72ad443d4b0394fa1322580c7d30ea21fec1f383a7077a24dc49c8aff8e661b7a55fcabf07cd2bf61d3893695f704340b14af987460e9c4c84af786920d1c00e4af585fa02b2579c5c90bd52bc633485ec8f3723043cd4aef95a210cc21a840509312bb620f84f695d708341ca4ae994d6179256ecadd15912b9e1be86e495cb22844624ae3881217ba570c37d15bf18cc3724add886a10cc201849895b7007456cc3f107e610ca52fc35114be179256bc2f715ab06dc0564ad38eaa1f5a568c483090a10d23cec7590f392b3e44d8acd918221c2565c4ab09b12b2621a843308ca105a563c49d09912b1620f860e8f2722ec3c947c591821f12561c6690e092b0631686e4957f29443fd47bf91761efa4f1c9e300391ba639c86e8957b23fc4ff80ac90e722d443949b3936623bc00e4abb8c421b7a55cc8cb10c12ade53287b2956b233444c4ab382a21f763ee88cd0f0d2ac63408679155f026421f876b11762062556c36d06e207040a04aab8a921362554c5550e0d21a64358868917f22fc4608862954f12a427b4aa594e2226a551c6ab0e362a864658898953f2a6c2fe487f916a21fa3f3c7590fcd2a7643788cb919a232a54dc87f116a2342312c5c90c4a183254cc1bb01ce04fa54bc67f0d552a562b385a29527157c38d4a91895213d2547c5550e112a3646887e1916a1f82545c4e915132344420c8b510812a1e25586ce950b192c38247db8eb21f6a541c4a909e52a063e98a7f91821e2253ec7570fb129ee0fa80ac914f229c3634a798132017c3b488b70eb929de03f82e08ee720543a7c0990e9e1dca53ac20d04ed296e1fc84c89073296c26347578eae20e2539c05301a90afe17082dd040e0afa538c8c1117d29be1bd86e294db12cc3674a6b90de29a6466887a94cf1fe4532c8cd0fb9298e45a87fc8e8b002404c874111761daa3a1c0090e8a1d0a530c5e314bf1f5c52ec8a110e9200e3ac880294b71fec52cc8c11065295e1fd87d5801210fc3a188b310351d4e3a987d494ab05dc1c94a538fba0d72528c8c10fa51f263b488b70f91293e1c482dc949b07cc0f580ac9497081c15e844f889e0072524c2570bfa1b0c1ad4a4784b61a042fe4a45825215a41dd84e90d8a0d72296c48d0a5a16a2521c40909ad) (ReplayFast.packedGroup 6 0x311600d80191365310e00d8019110d30de1bf86e2916f006c45b4add84a62b72589c73913a52b761278b9095b31f9442184ea87531ac43db889c8737189c4aa4399873624f41cc894087370e6c1d4897a94eb04641258b5293f71b541ad49f78d1a182a4f9c96712c61d124f7c1bb01ce050a4f5c07f05b1279e517821f13c727a450289050e89277e34685cf0c910dae192832306d5272620a803f0cde0b824cdc349182a00624c0c49701a9259652887de928f172c367492786920d1c226490f866a0cdc3a148bb91760e3a485c17307a60e42481c34107aa0e3247fc06301a905e61a484ad026205e407648f98a22233646688f5868e0e4a473c93b0452254a46fc33106b9236e198835a919b113445d88c186920e4a45dc17b089922e64ff82b1056a004445bc019115522d601c808a9167273415a8011139a0ac415a8019111922c65778ad8915f028c58948ad8db630da00ec9070039227e489889e912b236c44a489191d62242446c8f3111922ae47f89e29117240c4454889921e2222443c8df110d2206485888090d7245c435485d91c62172427c8e7109d114e47d84528fef23e43fb43f380a20fca454c30515b922860278a7488431214210441d88fa107220dc47d083510761f5841c88370fac20d445391ea114a00dc01b08a50046008845280330064229401d93d6007244fc9f700392256493801c9123266c00e488d93920072445c9e7003922264f9801c910f251c00e488193de0072435c9fb003921764b2801c909f260400e47f793be0072226c44d00390fce1f9801c87eb0fd400e4443888600721f8c3f100390fde1fb801c8e9b1fdc3a647f58fee1fd23f8c7f70fe11ec63fb87b08f331fdc3cc409990ba0262004c85d00111d9e42e87668e8f22543a34765912a1d92253c8b3094d212e45988868f5b22cc3d647a991661ea23c1c8b30f05204e45988128df322ec37c4819917620623a0c8bb0e81212645d8890901f22ec4274809917620223b4c8b70ed1201645b880e836320140d840dd900a03723dec8050f79208645a88208f8f23043e347a391821e8a3bbc8c10eed1db6460876c8efb21ac3be477990d61de2060c86b0181210e43588428f4b22843d2477b91421dea179c8a105e5211e450889e905f2284440463b919a18ea3cfc8cd0f3d080e46682028ee323343b846f991721be2363c8ad0d8d209645786c6904722c4363482191561b1a3e3c8a90d8d18ee444863a8f4b223431d47a3911618ea285c8490a151e7e423850a8efb212c28544a7905e129a231c82108c51dee41184628ef3209423142f38f8e0bca101c7a304051dde3d2820283631e7c0d840dd8efa03723bac77b01b91dc63bb80dc8edb1de406e40c18eea030204cc77101311da63b480988e971db404c40098e9600223a3c74700111d363a6800895bb1c9c31e869695b32b6456e4af7889a2bda602c31b18092e460228b908e170d043854a458db6291259ac48916692c4e0548b1295932b645644a79808629e261bc4ff186d291e36c8a4694f7199453d40578682015a3a8c3390ea1097e023825e82570114095425d808e0972253c3ed094d10061f484008d171204345457388fe15ca2b8c47f0ae10ffe1f483fe80bf010c02f405d8086017220ec0490839106e024841a892311ec248412f808a04ba096c045025930062418c0098830f543984075809601d224cc483093105060268140828701340a1413f809a04fa53ac2fb14e909ce02782728d2b122434a4271809e09c213bc04f04ed161e2438586896b0fd425a469789121a5a34cc4890d3117561fb85d48b17121c2c54585890e16122c4c4870b1110861f9842084eb013c13a4bcb85fe2f2a5a5c18b169521c624388709533013454c4c3f892e02b261ec67f187717042fe4c39883e182a61bc49d024a13a23b7c76f01312ce60048b390f011fce24686a8879b1c74355830d0e361aac0d7831d0fe60f323a0c74100111fa646687e895af033c56b4c3582760dba619c5e318631b0c1a848a7919a229a617c0f50e8930b6158838c98570fe42624c2985660852613c38905b130962af84f2984704f41b74c218a1a1cba239c47108e60b7260fc04d009e0dd260ec13909f1306e077834f16ea059a1b5cbd3015a0d04026804f06d52f4e4db8bd298331b243244c178682305615a838c9827246c1148932982318f43964c0f981e02620f1c09903c6303e3b488b70f4116ee24384830b75205e20f84f8887f205c21f4c0d967a201a605c1191813014c0af4c078496095c5aa898e980b0c3418e8c03879e1fce3f980988edf22543b74c0188ce12625ffc6770c212ff6114898c97f70cc45a84af78a222fe40c9808515ed2fe6288838e97ef26f44e2856713752fd603f8192882f0fc420b4bf3883e13ca3dcc3510f720a1a5f8c08504720b7a5f7c6c1097a17925f6c13509e92fae24e84c697d31224242861097c710645f14be78a1a13ca5f2c46b08ce10b2549c67715252f8e1fc842c97c308b4110897097bf04dc1b74bdd827205925edc6b50bc52f6624e84ea97af17243054bd5823213d25e9c8ef01592f4608c8bcf8abe13d25e6c49d16c52f2e32282bc979308f42f64bc784660ac416c4bc5856208525e1c4a30ac2139a5e0c8c30dfd2efe375871e977b01fc0f7819a8e7b22dc39e80089017)) (q (ReplayFast.packedGroup 6 0x22de4ff88b6971704645c541d380b6074c0ab4d1586260c6c4be4d1387960f243b5421b8436178a688c05b03b6055a63fc6b118fe123c3b54d0f99e2131c67cccfb19f134363a087430ed619f440d4d0b8a3a168a684c04500860552683c47b09021aba682c3f507ee1b3a681c30d05da0bc414385df0d551fbe00487ee9a0311ec23f85a699ff0164016828c99fb123429285a099f7131c22e84c899f31d24429853499ef0fb41f484c899eb188c6454cf3932632c451d4cf1893e141c2634cef8ace04ba060c1dd01811e7e24f851d0ac61e7a59cc49d09422ce40974ced8ed21dac40387410942131c264845d080133ae0d081a30e3d079e60781e699d3120423f871a8183016c18e848f0181332e37b856b199531fe35886ab091a31fa673c6f7078a1a0c38e4ce599a617a41fd881899bb2c5c66e4cdf92d2337a66eccdd12bd338e469882f0bf5208641088d099c3195440d4cdf8022006c00c885c99bb0e5c4b04cdb876e325258bcb1719b5327664e86ae99b7270c66cc39713b1335e33f86d10e3533562d386a30e41334e32685c30bc5334624f851d098d333e35785970e41333633d864d0d55332e1e3871e99930bbc12f4cc7880a188c2f54aa38c3619fc5514cc5818e0caa661c5e3050e16fc125860c9983029c04e832a997b2a843554cb38cc21c2258bcb17188b31144dc48b7802222da622c397139d303660683fe962f311458b4c818bca21e443b87db0eae0d443628b62962f2c5c6404c6b82320dd2632c9cd18c9310e0088c4297fb08845fe4b6f808a010c0a94b178e0e03f46598b1318ce23c44e389cb135e140c37b8333162e0c3418e8cbd0c2a18b44ea822906a21f443ec87d711961d5c52e8b6f07f6189c4eb85c10cfe1b446354c9f993e13da65ecb17062625f418e830d0666319c37b8b130a06272c4e388f101fa32c44ea82290c3a0d443e887d90fae0924465875714ba2dbc1fc83fd197a274424e86d30ace326427488a7078e047c2e28744997b0ccc1a887d11196319c37b89cb138e23c439c84df1982275c62d8cbd078e1d2a660c41f086610b406687090cda126265ec5c10cfe1b4465d4b178666319c37b8b130a06272c4e388f101fa2c5c30a862d13aa08a41a887b90fa21f643eb88cb0f1e1d5c52e8c7116de0fec31389d70b8219fc368825518d7178c38d864d18e52c5e1998c670dee2c4c28189cb138e23c407e8c6b13aa08a430e83510fa21f643eb88cb0f1e1d5c3aa8a5d108e31c45d28b6f00a60fe41fd8b1713a212743698c99114e131c1e283c70b8614745574b17886610dc20f848b162e275a65bc4190cee182a635ccb118d532ce399873901fa0e5c47689b1136a26f44e28503160a32cc5fb89bb0da6329424e811f024632dc36981df063608a430e8a7f00b2016c65e8cb50e960f9c3418cbf8ff2232c3904cbd9026243c3a183510f721f441288249083a139a659c50303be26d44d888ed063603f426f8cb30c2a18b44df822914fe016402d86271382170433f86d1197632d41f387f90ff6232c5288c5b0d7e0d4265dc813121e106c1a885fb197320bc3eb4cb3960a32cc65bccb1137d32ce26f850303be26d44d888ed063603f453f805900b632cc35c86bf066a0cdc48787470f0a32d41f387f90ffa232c3c5871f16e215ac0974cb5877e0f043a54cb381fa0c6c0ef850314fe014c114861d06a21ee43ec87d704961e3c3ab8a5d108e2dc45b7811907f22d4c21b89c109162c5a53fca7f174932c63348708995f170430c85e2995b19543584cab844a178a654c0df0281329e4cf801b002200644484ca5893a140c5b884e9194709243c34ca1959e1aaa64fc13d0b0e13ca64ec869114503e628180f90a52131a64dc30104e5326637b8b14992f172431085ec992b1bdc62d4c9386d213da648c6210b9231f420f8b550c16013c1b4826f04da2bb434b84b1089e18f420685ea991f182c30783030d2d3236143828d0496014c30784330b7e0fe42f24c8b883e17245aa860b06061a5c138863d040a17b2640cc811241322607a81010fa9321e38d8c859512139a641c51d0a4a207a640c397124531fe33d8818962b1b4c58a4c7d8c4e1b9262dc6d10cfe1c72622cc5b188a276263dc74b1026107263bc6d904ae186463b4b79824a127428187d10fb209243c7875716f131e612b8c778b8217fa63acb8514792de64568b79098d318e01b819a988b316c63189ae8f2f004462243858d560aae33b8c5682db02643b787c30f2e0aac0b6838498e7158c2b58aae98e3016c0ee815698df055c0a8805b1721318e62d892318c60f0c636cc670e0d1dc6250811d0ee1314e0088c5298c7318c3834c6b873a25f2634c4a1098d319e39989da98cb006c00c80111119318e19c8b130e66276c36a86f718c61f84468871f189f1c742af85670cee19fc4e889d7083e189c6274c6395ca2d443a8835b13a229d44eb4c618a4a16a262fc6d504a61a0c1ad8c5d951a1c7262dcc5b072e270a62dc3971242316c3834c5989f213dc3928c5898b71ce439989bd138a077c36a83bd06360f9c3fc8a6514d2232c59189c11896189c35f88350e3a157c5fb867718a13166364860a98af189c3064c55891a2aba629c0190036213a628c41f189f182c626c6c909e5312e572835b06ba29d44dd4c49956e0a1a623c41f085d) (ReplayFast.packedGroup 6 0x26fa6acc9af1b9e1ccc1cc86e5138a35ec6ac8dea9beb1bd45574deb938a26f4390856b0ace0c6c30a88ed136a189c4e086d10b8235dc3578899114a29a44018d7103c20f9a6bbc31b091e165c6bb8d709af70c6c30a88d7119e234c3de8acd105e211c6ac86af0916189c4e086d10b8237ac1148ba50bca014c6bd4d598cfe35626bcc6e50c4e35e26f9c655155d35e66e78733138a26bc1de86d50dca18544e0867f1af218cc4af82570bfa221443f87e711a22d4435f8c5a9be319fc36a888510fe1f9c4688c5b0e421afc2af835d1bdb046427c429b80a60c2414d4d79877a1aec2e08c5b137e235c469862f0fce20bc591895e89c30e644d78dcf0e6627144de86e509c2265463e89c10cfe1b5430a862d0c6626fc4af85c10636095c6bc85fd0b3e29a444c86ae9bcf173c3674dcb821a372a6f1c10f09b600cc0b144e1873226bc6e787330dca13846f389c5137a189c6f14de98a7e13626f1c615138219fc3688ded1bd2157c390863311ae234c4af8803108e0c6c6f14ded9382185420c8deb0c5a18cc44289bf12be200c2e0831b07ce167c6e24de7938a189c4e0867f138a26f41de89950c4e270436883bf0782185447689b1136a379c44c8ded083237ac316863310fe26fc4af88d10b820c6c6e28ccd0b2631546f7c6f50e3537b636884df0c2a23b44d889b51bd2157c3168633137e257c2e0831b0d5e33342478c551ae21bd443f88d10e35379e4e289bd07660ef44ca862713821b441df83c10c2a23b44d889b514d2232c6f58de90abe1c6c37986f518aa379c18d8db49bd7270430a84190bf618b42e089be9bd313e454181391372140c4904de78d761acc4de8dc50bfa1064125836d06e61b341a283430272327c27989b31242143428189b9153f102c26b44e18c2a27144de88ed136226d44dd8bf70da613f428089b9124218b43138633137e27044af85c10cfe0c6c54f89951bce0ecc1e083bf09c2234c6ab86f30dea3154357889914d217f4125836d0d9a0d141a189b3167f102c59f4c55891e3152270c67f0b821b4c41788470bfa17ec3578ccd04961384247848d06da2abc19786f510421c6a6f3c67f1676379646b88d31006211c6f1c3e70b3e1aba54fc67f0da60ef412b8a9f16753786092850115ca1b142744ddf8d82179a6eec555128132be1148cae9bb713a435e8b149bb310642764dd78c1e08146aa4dd58c521b826e7c9af074a2c144a087050cca373a6e2cdc50d5d374e1f38a6711bd2036200874d1019374632b86aa94a7077c0ec892114a625026e7c9b70e0e19b46dc4dcd94b2131a6e5c3a51281372644d8acd1ab9371e0ef83e69b8b21ec2fd4dc38d7a355a6e0cdbd137d1fbe3f783b09b7f14a424e84c709ce296441f4dbd842e088464b866912f536ee07e8b79171d36e62a187969b3f0c1434a43998732367a2a5c3a312f50e666db89af136e152c2a7853b0f2e19941cc4db78e721c12640c0fd190136d6319895e9b6718b42f54db1882a00ec2f94daf8cee19fc69b89c0994713a465181509b5b186c12b867f06be16e42fe4dab8e721b7a6d4c4a90d9d364e4db853f1b25369e0ea81509b4b2d4453383e69af3186c18d867f1af1368e399872c9b43151c6cfc7390e0d367665e8d569b371ccc3714d99846e08fc2274d978b9235526cac6cd09b1364e2a88796822f05940b181ef022d364642387fe9b1f0e844d74d8d8e82204420d4d7f85f635fa6c5c0fb1606055c3c48a5114b20d440168b629b1308bc1a84b03804600945814d879b0a227c616c347185936161a48175071d360e0ef811d0e821d7c6c183e70ffa20043c5886902ae169c05c805e9b070b9418f8b909b032b946a988ac9aff083415e4d7d86620ef41ae4d7b87f210ba6bcc6d104ae0ef46bc4d779aee0f9a6bcc3e70bfa35de41787fe990308a464086c30d822c0e581835096d7092c5b54d75883635ce409881a990308a46404d718bfa17ec12a87729adf0e944ec4c3f8f1e21a40a88bd10b451dce3b9841a8b7b095c5a886010b7320bc3f1457d8b7216f42be8c3e9adb1afc38e44a5894612943ea4d6b857608526b4c343068a0fc26b3c123023e1d126b2c2250626195c5d1433b86760cf43a0480987fe20243af4d63881217bc6b0c6c909b52a8655086a89abf1a443964d5d8452178a6adc8470d61356631389c09aaf1b4c2b3871a9aab183c3058303860609c26a9c8430fc9354655086ae9a9f03f42634d4d827612c45764ac789fe2b1a6a5c73716cd350628185271a821bfa6a4c4ff17d52ad6281848f03ba2ad2558c6b10d56123c2468ab09a8f107c305860f193e0c0c22886969a8b0f0c19c8c99151a2b926a1c503172d350646187d3099934fe20f8a249a7b128426441ad833e06b42d1433f867e12843e34d3b8d161aba33ec30d0cf934e640d85c50e8515be40d8813155e15bc20d4d378ba209b43064d3587861c7232cc6590dfd33fe67f84009a67209c248421b8b8a086a698cb6f19ee2aba697c98311ca25fc5574d2d895e1b3a695c6790bf5088e02c822295bb0d6c56e835c9a53094c1ad4d2783b61d2a692c5cd07ed348e02c822b0519348604280409a3f0a340fe828a8cfb19f43554ce599a6339432a88189a3b195432685df103e1d3425080f30991346e42685349a33284c00d80110032227a68bc55f0e3d))) (q (q (ReplayFast.packedGroup 6 0x1abc355848f091a321c3b4874b110a223c3ed87bd191a35dc143828d04a201643a180f1197535de32589af074a25045828dcf07c61b7437d89b7042e08a44df865f196217cc31a846b1b7131266e78733138a0afc52989af0b7a0ef44ca88730f6e31244e086d10cfe21fc3a98399137a0f8c1bd892103be0f0418d84df11da26d458283a5128232346b8805b1c022e9428189bf137215546584c8d9b9e0f8c36e85bf0d8617044df86690bda17ac10b840906a203f44dc4c878da219fc247848d1ae21aec2e38c730e3516f64d78dcf057e294c18d84df07c61b7439989c5073226f447689b50b7a0dec4908dc70ff21fec3fe87ff11962b343db88471892270433f86d118b61c8435786bb0ad635da624c9af1b9e0c6c1f186dd0e66107c6e08c91191a26fa2dec31b04f2271447689b5132a1b541988c8703a207842de8dff113a23446c189c1191626fc1148ccf0cee18441258c4906b5372e2cb86ae9b071b5426f867f1be2316c35d8d708b7b1b5420c841f138219fc2de4c8786621b5418d8da507ce27043fe841f1bfd294e6e783e30e6627144d78399137a23b44d889b512be0df41bc8921132a077c36a83bd0662372c4dc850301fa294c3fc87fb0ffa299453488cb14a21e2c46d88df190e0d440ab811903fa008c27c855f1b05294e1de81df07ce327418f8a529b97373c39989c5135e0f8c1bc8995077a1b541cc837d0952364c20c841f138219fc6e588d3105e17ec1d285c1128226fc2aa8a429b97107c4e0867f0daa321c44287e70e422f4446f4d93895213dc54181c30b0e04fc29f80df09b1321e20c841f138219fc5e1cc5b0d7617ea529c6d511da26c44da884d10da229446b8cd50abe15ac2b188ef0b52294c33f867b138231cc20f85251bf9294e38e86a90de6118463948ef8d463154379871c909b0cc44d889b50fb61d643f388db11be312c4e08259172203ec1a8802302ad128e124884110c2234466a42bf87c6373c39989c5135e0e644de89bb17ee1b4c15f841909460c6c4af837d06f224844ca8501024a0ef446f8d5309d9128e47782bf084217d420c8dcf0e6627144dd86d307322fdc1f189af137a23b44d889b51b26128c4dc849d09ce211441f824910821ef452c886111a2376c67e83bd07820efc4ca837906f637044af8921051a03f402d8cd11b91128e4dd83991b9e1ccc5fb88ef057e10846c98419138a1b4c1f186dd135e26f437d88ed136226d425b8a53077a0f041df899506f20dec4af892103be372c43285a70b460e94245848f091a1da442685370dea2f0c2518c87108a20fc33b869b0f7a2b346e0828d1986014c4df8409086d37061f1837912be08a46e04dcb83be1b4c3a9884109da139c3628e0100b601640a38d6704320d42529cdcf0e66271436989af073226f447689b1136a376c42084e709361af438f88d710060f9c0ec8ddd14a5364e6e78733138a1b4c1f186dd135e0e644de84fd0a0226e4490837b132a0ef470287e111b6092c6c9860d0cee37943904d93935e173c6c98dcb160d38166e78733138a26bc1f18399137a1404490837b132a0ef427e89b90ffa22741f381d90b3e25043588e038aaa2e8215fcdcf0e6627144dd86d307322fdc1f186dd135e26f437d88ed136226d415f837d06f6257c4ca831b077a37fc3fe88d11bb60f9c59d872109fa07644e0867713722504305810d0aaa2c1a6ffc3bd06361edc3f0887310fe236c591824b1382183c2e489bf045232326edc7fd10ca227446883e70e422c540e881e10d0619ec37a8aaf18fe315423085a0857f1b4c4de89210a020afc18d895f06f226546d7c331077a049457284658fca1f8442188d11bb50afe4de89210a02077c5828dff07ce0ef44ca837912be0e944a082bf00a6380443285a70b46122c28d842d006601d406480c319ba066c20480ef14fe26fa15fc9bd086a10cc24584650b4e1264433809f01a601fc42386af0d6219dc33f8daf0c96270417082bf0c1600fc2e582449c031edc3c58157069e0a326ffc9210a021ff4400878b0f6e21a42d385a30916146c21a805302aa055c09280ef132a0de44af828d174a085c66e8d63137d37f654189b89bf713e427b8bb10d9a07146114a8b86da0dc41d9811915161c826fcc86110da232c40187210d420f9a6fbc3f90bd533863348ce09beb0f9c6c886ac9aa30efc341830f1aa21c826e4c6d31af22abc20e86f30cf6321a6dac6f31be935e640a88130e9e32d434187209ab312742734ce18476325a64ec3bf061e0f9a1f1c399135e373c39989c5137a23b44d889b50dca18546ac862d0c4e18cc4df89c112be170433f86d106360f8c2b3856309c2123c6e286af08363724409864d19c1138618d86d10cfe17041df83c1196a35c44098a69083622646e28ccd18a90f8e4d78dcf0e660e64372863312be0c6c4e2862713821b4433f862d137e17046ac83bf07820ecc6bc89950c2a13844de88ed136226d464e83e31b6a3154379864d154536d636886f50e36233c469882f1ae217f4251824b0f8e0cbc1b643e3873226f44d78dcf193a0c6c39989c5077e0f0447689b1136a1abc1f1889b0e362b3437986f51be6357264ec48f03c20c7c64e85a687c723544698869108e169c1f186ae9ab31b946ac8db49bd712a426b4d7b8cfe316c39086f318e535663728d590c5a) (ReplayFast.packedGroup 6 0x19141ca4e75857a29520a0c0e702812a9632985270d562a9437f4a93883e30e454984f29b3b185c33f8d9c9ce71f1c4678d568d131b441df86890e3939c632586ac937711a424c41d983b214a44dd4e118dd6194c7084e6f89fa149c2b386eb1186219446886ff0b421a6c6ab4e6d959e178a735c46d082d39a624e8dc29ccf264439989929b871b5c2b38dc30cfe092c5454e6593aa0c544c64dc38cfe1b4c7278dc310fe0464468836f07662cea731c41f0865398617e82bc9cbf1ccc3704e5d8ca6396272dc6d51a261dac2b5871e9cb3170430b85e2937726ec2d148bf8dd6159c72c8d570d461a7445f4e59919e235453888690dfe1a942d04e578cd217ca728c6530dd6394272ac6d112f5394637f86d11ca1394e24484870e55394633f88bd14d2393a6e1c5670cfe393c441887f108623446e184e89c9f170430b85fc9c9b13fc4e84e4b9c96393450d85011431393628184ff1449392e496893109fa24ba721c44109061214721842c83773154351863a828306ec0a04e498aee1cba723c6d1118a211c45e88cb0c2e19fc59785930e3539160b0802f02c9390e01984169c8325ac4b784fd12d938fe1a183f29c7b003400b824485430a7406582a09adf0ebc6b740e9868a0db4182837101d21b3c36585cf06da1c9c34b4c439296310a71dc3410b9218843078c8f0c1609b431e86450d9e325c2f5839501d600fc1fa4e398d7a1c6a71bc62b1c6b107c3084e3389361af468b85189c630bf418082148697006c1a54e2f8966038428c4e2d803200440894e2b92f208844ae434b80320044229834b1a09382e705835e9c532e4c37f4e2784520cdc07883509c4b132436085e09c47177c68e849f0991388629085630b4534e62e18d389c3f04e45534c3189ae13641fc80ef1862179270ec73d100e0ffa22fc5e50bc6117c1ff41af85ce16a42d180bf035e1d2a70dc2e905ca17f270cc21f0e85385e11485e8860717245aa83031871385605c80b50b4d384e39b86de9c23185c6e04e0f8c661b7a706c253049e1d12705c27d02a538261fc80530865381e5328a6906be17fc702c1191c03106427b4dff8af213cc27c84b1027e07043974c59883e31626fec3990b5613626f8c75911ad3796180827095731c7c55c85a29bbb12a45418aa70732070c26c8dd58a1a161a65eccbd0e39373e4678acd0bc137361458ab706c137263298d929b83316c33f8cbc9b7b211c3554c5d8daa183c305824b0cee317446d4db9821a13726c9c2291745360e31486e49aef192c64b4d5d86360a1a670c6530bd1324e31086e4991b15a42b08aae991704641b84c8786f218bc3704c4b86f23752624c6bb0dfd30f632985e297ef122c2164bcd8c3a08a41434b87855218ea582c3370e812ace1bc8ade94a71a0c33d8aae9387127407e8b969383173c34b49bf8c5218424ddcdcd10c52136329884c93732a6c300412b81b204aa45fc6ff117e16824dac4f506e20c040e283da9363185c368867f170d25ee30b8c3c909b17046ae42bf857e21344e148ed88121372426c3a7135d16f61fc85e08a970d0c136837487c72acc46f439989ee13cc0e180df027d0afe1f18dcf0e6627144d78399137a0afc2de895f06fa0de4490899503be1b541de854b13762fdc28081251bf2169c3538dd28a970f8c2de895f06f226541988dcf0e6627144d783bd0daa0e644de837d1242077c15f89b50a9626fc30b89c11896107c3ef87e514ca1f846c98a510f1e21a43fc88d113720f9c64e80fd0a060c7c66a8d890d3f055c2b58a788a97373c39989c5135e0f8c2de895f06f226541de86d5073226f41be892103be1b7447689b1136a152c4e0869f062a0c7c187897b0cd208ec2f983f9081226e407e8503109a20ec46b84cd0a4a35ea34fcdcf0e66271433f89af07c60de44ca83bd0daa0e644de837d1242077c36e88ed136226d46e983e7023204843fc87ff14ca232c42388db18b61c8412d86f30dea157c62a84f50d5a1b24258864b0bda2f2411a89b28a9716f44af89af19c2152a2dec2bf1b9e0f8c36e873304f2186c30e89c1137e16f434f8c9119151a7e2e489af1b9e0c6c13c83e30dba1ccc4e28399137a26ec5fb86d30d3e1d4c3f087d314a6235c4018bcd0392077c490837b160a26543348dbd077a0cc464b85eb11be0d4411b811901de3554212815e979b373c1f186dd0e6627144d78399137a0f9c1d183bd12f62654334837b0bd624841fc84090a022f344dc4a53873226f44d78dcf0e6627141f189bb17ee1a7c3a985c90dba1c846ab83bd0d7e26541bd8dc1160a24841a8866901fa17ac20489b88d3f23b44d889b510ca23443908d57077a0f041df86f30dea265462a837b1242077c28085a68b7b373c15f861b138218744df85c907c61b7439989c5135e0e644de88ed136226d433b86830d3e182c20c841f13762fdc3698b050cd217ac1fc8409137213f424e84e7107e09244208a5910c2234426285a719fa14740e881e11b910afe15f8dcf07c61b7439989c5135e294c18d85bd077a2654624889d074a250464389c1083e324464686770c1618443648c92991b1abc355848b0c9610d42168709006615542358416990f26bc6e782bf14a60c6c1f18399137a1ccc4e285bd077a26541bd892118922c141d188d1113a0efc1e084df11da26c44da867f0da2)) (q (ReplayFast.packedGroup 6 0x3bf477582b1071a0e4c0de82d71e1e1b247888f13042e3c6416e84271e3e162c792864b1e113c867908a329e133c2477b4f258a9216da78fc0cd1e3d3c261d98f091e4728cc5208f21947228f459d8a9d195d3c261d38b0993a6276c4ea89d71e123bfa4c0cedf13ad109e775834705620e3416b8f15002a3bf41c981bd1e320b743258f13040a085c3648f11001e2c8478783b31de63c5c2458469003618f421384330c26185478f89811612240c77b8f2114663c8c5204f21874e274c4ed8f2113ad2c2610b83b313de2c247928f2b92ea3ca61d389609e4b2e8c7928f27874e275a792cedf06363b6c3588d911df13b7e4ea89971dbe21325d1c9d906362e8a791ca3d1e43159c33f8aa09e3f192c1d98b290e163c1c7854f1d874e25d278dc97112ee38444b94427884e18342104f1995ae0bdc05680cb01a63c5478bc437085e189c2104f139dd61b241a382b1071a0b5c7888393037a3bf400a82d91c62085456b80ad0196034c78986e50c4e10842178f1589a6133c0cd4f1386ca27bc584837e9e230ac41a38adf04662f1c14882149e1f08dc77682de9e1b152439b83d707aa1b8c526819b021a0dfa785c9d913b627544b089d70dd6316c784ca9d10993c1e78383a7063625d2783c3a7174725d44d58a39174628f2782c1bd15ae0bdc05680cb02be059c1b389ee9e070c6c4b74f01874e28aa77fc6eb16293bf62548eea9df33be41f34eed8cc63bb277dc33115c93be60ef8afc85af0ac400a800f16420d1c044807f00362ca42e988f5037a1c2c1ee8e31060a0b5c3244ef794560e9c4e84ef586360f9c3fc87fb11962b3459d8e5d14753bce00a800f164215543848ef18cda199400d4eef85620d1c00a801712162ab41e8820513d602b2776c66b00353bae00a800f16420d1c76c801b0ba61b3a771cee51dc53ba61d389d49dcf0bdc1ee4ee59dca187430d8a369dcb25c430b89729dc725bc4b6897112e617a454e8b3a9dc328e44d58a3d0bd23b7e1988ea716a13b7626b818b09b53b6e51983a713a53b66201855309ad3b5e205811109b53b5631686df16aa32441b48c589da71ccc768c70508e21c1a767c9db0e6e274a766c195033203140464ecb878627ea590c177124e2c82711c0fd1b12388c1a840f381e631a2186c31d061a31ca34dc6f50ac61c6c34d85a09d9332cc3848667194d3b1e33f8ca09d8b2ce42fd4ec38d960e32760c177032d38a604282e094e329645388e289d7f29645694ebd855e0b6275dc177071d3ae6320838c97db12c45f645db893a352439184c5028e177c2ed828c9d6f0e9c4d54eb58ede1e140974eb394760ef44d34eb1868212a45538a83193e01344388a870a1a0e541098e869d5f324450e4ead844e08643a14c0f833e094c0f2cc0f03c93aae41a8b50978b0d1c2e8823317893aa6064829e9973186465c4ea78fce21e26bec6d51af932e62e086d904ae2e3c65c85fe9d4b05dc0cc4e8f82ee146273fc6c90bd539a66b085ea91df2ccc2048d6088f711ec4774d0f89fa39a2663ccf71a1d15be1f5856e939310444e44b3987d63a3a3b8c3ed167119d6079877082f7004c0bd46718ba6331a196c671088e19d2193c327013e0cb2270c61b09c1376e2b38dda879b33a41e64ced99ee33b20ddc47b03752a2e3698a8a9563341c5584d0f88fe343a2b7c47f0add34362408d0c835f34040d74d038c3a340a4e4c039139138ce35b8e329c1b1b4c73f4a538902294a62ac47b18a9323623f8c8c9bc3011c7064dad8db63782524c6d91491359e36a8dac960701146b34aa382022c0a2ddc6d1154515f62dd857c98e711fc63948b195a222c2747c47f1d1d3a1e3648e86909b186c4264e1d87d23872252c3ed09492ce60228b3893e723844f94ad585422b52751c3790dc90c0e31183029387140c4e14771867a1dc2721ce4315a1363e1bc8d829ad70e9c6c74cc7868e35aa3cfc6f50f3d314e2e48cc6915f027445749f78b9e27da45ac98518a51e5e4db879682f3041c0bc446f88de22d2210c05108413a4e50b80111d2533ce1d383a319e629024c0c07f130134ae24f84a10e9a34aa750c20d04e534ae40a881f083634aa6aec61b1ab93a7e3de82868eff019c3bf82a305ea09da74ec86f0bc93a6e15a83929d33102426d4e9786fa18cc03981671162034421a4e958cca1c126d3c1250a02369a2dec5bd09ad3a4e50b801b003221aa0ddc6a5037539de3fe83e6859713cc27c86c90d9a12c409f8a991872323c0e08e7680fb01f4006803f00620b2c168838f01aa11dc0c3817c9cc313c42174513838a144c2c348bb8ace36020bdc17b0692005c0068451117639841c94e918cd20b82550caa10e413a365d086aa8ee719fc30b8e831d1221bc439848f14d222744d88e8d0ee53a3e2b385631ae93a3632b830b0d552d06204863116813a2e330870494b716fc3608a5b0bdd388e10f8e229d13195c7418acf165d2ab61508aac84cb0d0413283d106d93a1e26b84d9007a037c1fb4d5b8c96356a742c6cd09e53a0e11686571cb1196e32989a70c96196c64b823b12f13a060ba81989cff159c58a86bd09cd39f61b881c106d939ee53585fa86e712d43674329809a013c1b9407b80f6064a150c04d009e0dc214ec29d05420ca273cc32500c608e4151481d86862072373c7370dcd21ee43d86aa9cef) (q (ReplayFast.packedGroup 6 0x30b42e983b306c20b7432482f7191221d434c890313030e9c4c04bdb956e20f243ac361056223d40b98bdb10e9322615888f502e60b5c3ad8c8886c30b5c15888f502e61d6c1b0896105ae0ac400a800f16420d847718f0f1dc236ea771c015001e2c8415882d71e1e18744ea4ee1845227526ddc3610c9600540078b21185a0ecc16a82b105ae3c3c06589d70856240c76f4ce1845228da1b0c3a705a90d661b086b906b11c9e1148ee881a70b5c158872705bd032e00a800f16420ac416b8f0f084e2a742e883471dfa0b6416f82151cd60bd419580cb01a632f6313843699133ca416a4bdb8ba2109c00a800f16420d1c00b826d1ded2ed666987489623233c38e4a7381fa149c28186ff1192230c3ed87d315a5277e1a38bb28e4f0b5c16a87270562240c10b820b05ba0c244ef8ef30c4e34da4efc9030c3a194c60b8649076619dc5d486ab0dd6226c65e8acd17b51c9e11982b105ae0b74660872710eb0ac416b82dd002a003c590801b185a277c773472783f60d1c158842705aa085c00a800f16420b5c16e84550e4e18741198017071a2b5c17b83a70656265c06580d310ea33841fc8c47096a2eca43ac65310f221cc3ed88c316211c9e30e86530d761bbc37685e310f20e9c3ed89cf11e2272c4e3899719122e3a1b9c51b10e90b5600a800f164211dc77882b105ae0b5416c8217178e25d47878a390c960d1c4ec831b06e628f4784857d14810dce23b82b105ae0b5416c820b040a0d1c1b98903166a315a1b9c34705620dcc1c68015001e2c8423b8ef105ae0b5416c820b040a2f1c4ba8f0f084e39ac51c8a211356315c31e8b350d26006c5948a4d08d207bc0648a33126e36ec6238a2a86e70ac400a800f164211dc77882d705aa2f1c4ba82d90416081410b864b1e1e0dcc239801b0c7a29cc481872694e725d44ec831b147229042be8c57147915f630e8ec7195d0dce1a382b1071a0b5c16a82d90416081410b8bc7002a003c59084771de23c3c2138a210c96005c0cd80ef022a29cc2be8b35176a3bbc1b94bb58e4e25d22bec3d70e6e15f2539c38d076625d44ec831b1472187416c8217176a240c59489ab171e1f5c3aa884714e52ed64ba89d90c96290459a8bb514563bbc3934bb594660c6c51c861d13ea2844488849d0da63c8427e85671bb621045da86128e4f315c5d142d5801e005459082b105ae3c3c23b8ef10c960d1c16a872712ea1d6c0b98392952f11c40cb472786121c9c51c44eb893a049427547278c3a0ac41a38229184a1c9c1438ee1049621cc10a889d0ba228f47848a9714811c9e11487b30f6a29945668caf0bc628f42df86b5042a092c13688db135511de00a800f16420ac416b8f0f068e0b7c16e821704661c9c51c89751e0e28f47858477184b0ecc6164c1b94d2232c4d88cd70832309223bc015001e2c8415882d705be082c60d821705ba0c247878a39046625d44ec83471e12290477189ab0cfe170430e842714423c343d987d10ff220c443788990bca1abc1fc84769837192400d447789160f9c0e484770a3615345198ef90b3e0dec60d8ad29e1b0b5c15882df042e0b741848015001e2c847878a39046625d44ec83471e12290477189ab0da219fc4fa8911041629a44658e4f18b61c8412a86f30abe0e34385864915ae02bc069801b08aa31cc519854d0b6d3b8e1de8ee29e1728f418482f90d323c26481838d13560ecc7714f0785ae0ac416f8efd802a003c5908427041608141a380171def189c307841f06e53bd653e8b8e9de70be434b47278e120ac400a82d705ba0b7c1198347071a0bdc19580d30196082c213800f16423c3c00b8557082e006c32487050e4e1a643678c4709693bbe1bd8b569dd71cf43ae4ccf8ffa227466783e69dc720f455b8bfa9dc30a1c2f1824b0b7e0852539c2dd05b2192c10b86b1051a122c539482990521242699cb3d1a652f1607a874c96232e3c37f80ef0a36066a584c3a7132d0b5e16b8c2c953b098c5e2475b802a2f1c1928b108b6b0b7416c864b042e178a2c5c55308ed10ae5d486eb18b63704467831b159a39744ea4427868e0ac400a800f16423bcc77e8eeb0d920e341c983b305ae06f47878f111e26085c1028f1905ba192c53184270392061c0c184dd07f21d6c37186df153a10ac2c58ef70b6a3b6c5848ee312ed2c267918f271dea2c223adc34705623bac1c986c9071a3c4c10282d7002a3bf40de8f1905ba298c2138187030613741fc8f11001e2c847878ee50c96085c1d98ef31dde2ca41ea81ef0eb63b847938ee50eb63b847838ede9ddf00541a38ef305623bac1c686c905ae3c4478982051dfa0e4c0de8f1905ba298c2138f09030e060c26e83f9001e2c847878ee50c96085c1d9873b03e23c2c777875b074e3b82784ca9d0e7607c452683d106fd2a7659483d503de0dfa531c627170a22a43064427884e014c15883471dd60e3416b80151dfa0e4c0de8f1905ba192c78982170d923c440078b211e1e0ecc7798ee5153a2ca41ea8f0d00de1d6c5d1898106363b6c1468a631df11d6e4b6897112ea25cc4ae891b1cba0cc43ad886e953b00540078b21068e3bcc77e8eeb05620e341c981bd05ae3c3c3648f111e26085c78c82dd084e3c7c1d9858b1e4a3c244b7896d12e225d44bb89731dfe2a7472e4f09802a003c59083471de6) (ReplayFast.packedGroup 6 0x380c4958c41142e159c28085db091218741148c1d14261bc445f86ff0b7623244618a0f0f7a36ea60ec2290c3a380c4958c41142e159c28085db08f212244e6831b03be15f42d18a0f10da218c3de8acd19861b7460e45db9c0624ac22084791d8e282c3298a130e721ccc50389cd142e140418d81df0da6159c2d1886110da218c12487bd14b2176c729855513fd3b1e7018279090a02842418ad18c5a2b42754ca070e723a5e7088a12988311e42438489188139ae70a8aae9ca7192c32987091425380e23c84870912380c718ca1718831ccc6208d6b1425380e1bd8e1114261b9460ec4790e72281c3168a0b139a0c6c2208397057e0d0460e8d0f0afa380c4ff4e29979a086c12f4e11874e27326c8c10b00d2059a60ec627141d2f5e24284871839112e1bd8ac088831104224844b18860e944e64bc791a2333a054c0a909e511e623c89cc961717141014ad1885a2b442068074936f083413840a9890a02a42438bc6930b2fec5468b3a88f3121c2448bd7133e11e450b8c41136d11e623c867f0c360c6c1d38a13130a2a14355498588f20e9c509889b159a2c2c382864b0cd232bc50547739b221aba23cc3a7141e284c4c283b3076e0efc1e082bf17ae267c1a087731416187418d89dd11ee11e4224844b08820e941c787050e0e310c0b4864b0aaa22bc4ff8a071c221ecc3db879f113a31fa708c77314160c6c5e6824b0c4e2fa24c2ca13141e11242258441130a281c1d288af18851dce31087729943195440f498594262f5c4cf831b09120e8c4c287050c9619a4505861d045232843db8dbb90e6189c6614ca186361ff46e3892b06f6189c3704bd784f20d4c5eb80ab9942283c31380aa99430ef418d84490896110430d867f074e2fec1d28a130fc2310c45788d1199e281a5ebce53142d2f1e27c84b1027d2ede216803300e926de1cb89b6952f02d40e8876180ba1d843a549fb989a184a485c1e10e9d0b3e167839291f3095c1ac48f5847238a219cc3391d9502ae24280ab0912182c5f485d104e121d611482888f2f12140508483085a2b4420580748de3112422584870882122437886eb0f2e310450b481d81b20d7a039c07315a11dce242848917ad0aee19883bd13f50a6619e811d06bd098635581bb0d51085628d85551a9e27fa046c875121602344e68215046b0a644ed4215802a271c4e588f1019625f44eb88af13a60d1c33f821506f209841328a97103a2f1c05783b313aa185c7418c251d1221bc18588f8842b275c33f88af13a6271c4e588f1019625f44cb821509be0aec11a84550aae1c2433389d51d06309443783170616232c3b983cb1af50aee4eb867f0e1a271c4e588f1068e174c15d88f5071a05cc1d9818507ba19241718e310c96198410b89d51cb2185c612886f1d120c5c47cc8cb11f1085638688af068e003c2108633042a08d42e982bb11ea0e340b983dd15be027c71882971161085631985570e1211b4234842c811b242c43a808d04292d362a18e8e964339ac2168ac9019a26ea046c70d068e02343848557164208d42e982bb0c9206141c6408d915e0234590c0ab01521c3455983dd185a2c2e1d18984915f1ce42a78706830b0c1434c408d868e2c8411a82bb071a23d40b980cb0e1a003c33081851cd6023455983dd013e26ec31986df176e1c04457408d8e1a003c046809f03132acc1ee4185964208d415d88f502e60d1c1c685d30d9e032c386800f002e15542548aa91616023406181850312027c1ee837904c2059c5564b0b8952108458589bb00e203443198f1508652c2e2548421001e2c2c2698f150c6610d474b807103f12c861a38ed10aae1ce4384847508da11a458586cf0422082c109838d072605cc26b8015001e005c3198bb7022a066c0fc8ad71d512c2e5858ade862b0c546124b0b86fa1b7445784a9084210b2457c347001e005c08a819b115e07e415bc0c9086d08d60658347001e005c00d81770a860e4c3848ecd041a0adc1098673178e2a1c1be8114842b242c1a3800f002e0a540658215053228ec2e682350c5e1b3c2f686670cc2006c5438b2115ce045214cc7331c1d0a562448487142e1ccc39542158bae242c61c87331da61c1433985d3042a1b7c14a86e2842b242c1a386cf07462614733899316162d3410a82990dbd2c2e3998b0a99130e8c4bc4c398746264a612c6571849242e4ec8a130196242a612ce830c2e32825e3c2350c5e0a7247cc48d1af521d62e88a9d04c618a45f4860d1b060de43ad887513211d6e2e88347002a003c367875b0e663b4c3468707169a23e400d475b868e1d6a590c44502ee143c766475b966a1d6a54bce7d04ca02b2485c3a3132121d61d189d88eb717441a387090a1e155c00d82bb11ea1924347838d02e60f72393c6271871032e06582d6885706ac0a843619d8e396216bcc2505ae0ac41b0890b0eb6240c16a8015001e2c8478787270856192c16e8309074e27544eb8e1113b51c9e10b82d90e4e3222215cee50df63cac1d3842b13ad0d861b082d5002a0ac416b88751b762f1c56b8ee104661d6c16f8173152d3b8616a88751e512f1e5e38f289b7721d416a86fb05620b5c1c881730eb63caa644c3091e3526061f3859f0d6121d600a800f16420ac416b8f0f05aa30b41d9898086c30b5400a800f16420ac416b8f0f0036))))) (q (q (q (ReplayFast.packedGroup 6 0xe6a140c279000a3c0c36a89a50da628943688a310e1a34fc3138c91145e08a430e828117ce327a140c6b90d9212a43078a1b049603f43dc400580e61b4c36a86d10e1a16340028503074e0a0450f8a191342189c20f8d4d0dca32441d283970746253415f898706820b54455800b0e1602740328bb1086610d41b48367007a101c068838d11da2bdc45c4281874e0014281858d0da61b54368870d05020e943d68717095228ac2aa894e8f5b114429f843c8e2f09fc3d6855514561c5c51e47ad84fe25544a78717883e327a140c58d028a0a0436983a7095612b4254807314560e941cb83a30e12253c15f89890cda199416a801111150a0636986d10e1a1ad435c8a4309ae13641fc80ef072e0afc1408717144e09f6114827c8e2f2bb420f8c7d1bba0d9c75842818d6a1ae46708a3704fb0d443eb8a5d0c3a1792050c73b157500161d3827d0502001436986d1014233845148a1f0e2b12a452140a184fa0014114858d0da61b54368870d0e2a269c5138a1d09520e5c15f834101421b3a38ac2210452085c13c870d0c42172464b85ef08da1c543348661130e38ac45a8c8f082a2a1c0288d688e2b1c3447d463994522c6450f427d8636077c07e80050432089c11486b70eee149428e87150ff61ff43ff880114b21e2c423886919ee2d8c684815102ae31c46808401050609f4403880b167a1cf465a811b19da1a1c17986390cf91c560ef80fd000a0864113822907ce0efc1e0871510da218c433875914b2211c684815718e20a0c6838cec8e2b077c1f3871707820efc38a83a701fa0a040028219044e08a436986d50da21c3468085a7125620ec41b8759108e1eb2495c0fd0da61b54368870d091e33b448688e91202324448447ad83be055c14186ab0c961c2447d477783be1adc6a7883b0fa6200c432894a850300140ef86b70a360e943bb80fd1a9e20ec3e988030eb221940ab85a3050224aa3bbc3a7000a08a413c86d30daa1b44386827f11f611042aa894f12aa324447340058746001213fc9ab1342155449f421588a221c42c381c5071e0e441a082b512f1001618d83a7000a03dc07e80ef0da61b54368870d042a1ddc28d827f11f611042aa894f12aa24fc4a984838c4e3b543724441943e1eb450c427f800a03c407b80fd01de077c241831b0da61ad45d2861d179a010c02d83a7088209fc6e387fb10022b3443485e519a616a42d184571c3a0934639427f8e2e168c4318867159a211c13f8d07101632d24a5c5a312571c5c1f347778b1a1b4c36a86d10e1a1ddc2eb8ba5179a014c125807311da28a450c89890c4e2e1426c873b160e137425584ad0e12183c2058ef100a22b6a476cb19143e25344d08627083e183c2198ac90d9200e464f84f30a2a06623bbc7771632287c3d6ceaf1341085600280f101ee03f40ef848306361ed43dd87b70f1e21a43fe889d072e34041f383a70e2e168c2d3848f04291dde50c88ed144d097e0508d46800b077c241831b0b1a09e436986d50da21c340a286b9072e0d441d382bf0fb21f5c3a983a30f1e1d5c43487550ffa34240a88c711a020f9c08c83b3077e0f0438b8cb50b461e0c3d6851b025e001412f8287179a1854676877711f728ac51e89ab192228e23bbc709090a122437284a906fe13d41a08871071d12264c38cb11439121651386691311120e35c805901f6055c540835088bf168c22c85a6888327944a289e1163627d221eca2112ae154c2a08d188877155429f855118850a565158b19144109fe35a845e842b11641e083bf0e2a077c6848acd0da61b5435a86b9196a1dbc3b480990ed6202c3c18853111e1f0c097853702aa10ec21e8741055a0ffc3bb827f0bca197c35540a986820dc2050c5d10d92107c5768a83193e01342868e8680e701cc14a86d10daa1104507407380e6281c4e68e1114260e94457894a80e70284039892a8143120c5078215133e02a42808125139a0a542418a0f042a267c1de80a1090a12244df824b015223ec232c56708c9120e05489cd052a028424284830c6601cc49581df0a0210d47518053133e04941de81551be22cea4bdc51b0e1101ce050863300e502a60508ae10151121e56786a8815302845598a03090a121c05447738ee60f9a4b4cacd1d0523ee4cf8295057627323cbc7390dc51bc632a8c72852b384414a8a128bb71bcc37a8d75136116ee3a6881488f303c407d874c88930a4416c40a1814225a2220c99f042b02844b482690c522fa2091c085033102ae12b897a814309e423c80a1133e38445098733139a02ac50b40a188f23aa44e680a117ae24ac2428487150627fc281858d08f2048c50b80fd08821124244831b0e7613e464f81190d92126c5b887270f121e345078a59108e186c33f82151d19048e3998e96814311e424384891c62280c701892b0bb614042dd851b088211e413c80a109061e5c50586f10c3a08a436e86270246283c47d8f1709ba044403a48fb8b82159c47d83f9081617946b4886f1b86232c47bc6bd19ad1e5e2c684850142120c3168bb715dd1bc63cb8e428247176c2b386d31c0624ac28085bb0a3609e44ee88f713fe03f4293851d0a4a273418d8ca519ba0464091834106de0ecc6e387f90ffa232c3c587211a22294a2edcea908f116ee23c8ea91c0609e424280a1090616ec5688a0a8b77) (ReplayFast.packedGroup 6 0xa4414789eb08922ca40428d8696fb34645bac57f095e2fca224c68d0b9e0ad4224860c96132c244d54ad195a20e9c5ba4a0780e61ccc76987070e0a19945be8543140e0d2a5becb7d17620e945d9c9970db2275a5d8c93f0db225525bec73317092dd64cb86db13a1281e03987050cca1c1c06585430022006465386d9170a22224dfc5430597199474941c180e6001415b89db074a25645308397057e22bc51a8379135a1b6451f83a313262a7436d8a2d122e0b2c0e0886b010a08e45038a230a06283c4df819715ae06dc16c82af07b907061a4817509620e4c15783dd038a070427a42cb800a25644578a35135a1b6451f89930c522a7436d8a2d028a36144358085140e288c2818a0f05950ade0a282b706fd2d961148c3c964321c427a447381120b64239803b03352c6e2548edc95a326ac36d8a2a856f0adc5778ad115ef2be44ec83ad12f92bbe15f8d6b19b12b4603982b71502032c002834114c20f5460f838f02ee27fc6c28d0500ae2b443968c17170a1a52568c073000a2984540834107aa307c38586dd159d104e3358412959f01942038495086d2b16088841109b9104e11f84130be52a066b78957074e250a530cba914810ade0a282b706fd285e0398bf9003200442298d04856f001450b83a3074a0adc39c8a5f8e0e3b4438288af0a76310c332893c942f276c6338ed30e0e1c1450b8c650cca19044be8903073a0afa50bcc210a860f54509c94314170e7c15f42b78df600141d18397057e0adc73389930e0e3b4438283d51206308432088b4856f01cc0028397057e0e941d1805714060f541e9891712b228d4056807f140e288c2818a0f0e0e32c438489bf14161b743368197082e034415b4a0f81fa00144ac86b70d72146c4ee85431a9e3a4c41d8a7b0fb62d92505c9590e0e26fc36e819703320344064803d086d281e03989590196245c2aa8709137e199433681991d260424088844c94070e5c15f8341183e30b437d83a3074a0e5c15f838f071a26fc5fc89dd13fe399c5e5872d132527fe0398c171336004468249dd9da6155c4ac49bf8df61c1c38487331cce1994336895902ee3a4a4bdc55508760ad449e48ed8bce1dde1fc84dc85ff00bc26e427d8aea190a002c0050daa1b4417f89a912ba18a413e89970cb736ac75b427d8daa09f417f89a101fa00144ae86d113521adc35989a50eee26ac2938d430fa6230c32d86fe8eef1b5413e82ff1342269436889a9000a257431486d3134626743868145132e1ddc1cb851b0a520afc49f82cb8e12107c165887111da2c84035843311f700f401c819891db17246598c8e85ff1b4417f800511f50bfe36886d50da60014476828105fd1dde28186b71a9e1f4c432883b0eb2200c07e80050d72077c64e8b710eee362c0ab81ad063e29e217fc627000a363c36886d50da623b438686e512c20e5c4af8341083e25ec36485cf15da13cc1b4836710e218441ca82ff0d2d25ee20f83410e4e323c307864506d20d941ca8871102d09f636a89bf04fa265c4bd8549139b0e9449f497b84fa1b5400286d10da623b44d4870d028a25ea13ec6d10daa1b4c00288ed0e1a09f24dfc6d10daa1b4c00288ed0e1a051458c84a904fa26a420f839884fb23ec313827d04bd23ee559897284bf189c12f48ed92da28a46c789a2890712a435a86b91632135c07783f914bd0016369800511da120c47d83738d6a1acc4e889d504521874495865301de178c1b98b1891f71b4436a86d3000a23b44eb870d137e2e142c6873911f526fe313899713a2097e254825e8907001436986d50da2275c4cb848313a1267e12587d70eaa0a224bdc41f1bb9252e10b8d7692571ad435c82290c3a194c530835091f728cc5158281135523b600286d30daa1b4438686b70d6a1ae44eb899713a2273c07e8c9113aa08a430e83510fb21f5c140875714ba274c6a185e30a062764325897b1a9d1c0e2ba853d0c8712bc747463994fa0d421b1c6b506c515ee30e85e286c7195c30e8caa800b0e9c00242818c4e09f636f86270dca3534140862704f90a06039841f168a189c3088b530c1e190c02685d107ee00442038493085909f6039841f1a9a013c136836304de0da468288170af616b405680650869001636986d50da21c3435a86b9050200144898a2b147a26ac18d827d0c720d443eb875514ba107c1cb82bf0e06189c51c861d174a38242f24703883e324c5aa83651c7518e607780fd052909f638682170452088451c89910b92188464b8663083e323a002c281000a1b4413e8a310e7218e45b38a368c731b44369827d0c72001451887390dbe185435a86b904520d443eb8a5d0bc6192c3814717872e0afa31cc0ef01fa18e213ec00504f21b4c36a86b904fa1c5c6f588ed1436269478180fd090628bc69f82290c3a0d443eb862708661d545ba4717800a1b4c38b427d800a1b4c13e871791da289213ec00504f21b540a2827d134a0dfc3cb427d87f2001438686b50d721c5c07e88ed192209f45174717800a353438b88ed8e722e123d6cb7d0bc91c5e50d84a9163200f400e834317650e6e1d2894e85031b4c36a86d105020e6c5158a3d13560c6c1d289570a92153429e8a211a32173c38b8a3919262aec2d58b5506d2205a38bc0fd0d7208a430e87b90496189c562439b8a9e1b4439c86df074a)) (q (ReplayFast.packedGroup 6 0x2bfc5684b2d86fe366c77043638aaa36e2149c26d0c1d0a06069800505020a4c1b1892306f604e436b8b2c86c70d8c1498ee106f604e4596cb0f15dd0d8e00287330dae2cb2149ccc3052600141b186d786f6366a1b1c92f0dae24d2140c627050200141b189228cb701bc32d479780de02b232dc1ef02cd0a0606982811dc20d8e1bd86e48503001439986e106f62cb2069c28113ba00143cb80d306fa360a069c9dd0c4e196c4ee836301a636ac1d38a408cb7277431386d513ba0d8c32d80d293bb2ebc36886d513510d8e4ed86d5132d034e3138bff000a1e5c5d686e5122e2b6c5ff8bad0dbe25dc18d873b1c8a28ec11483a512b2187435a824b179a1ed4566839706c617942f189c513260fe432580d30e1209c44ee841f180210b2722ccf517592ffe3138bff000a1e5c5d686e50daa23ac56dc41f16a61844307813502b6173c2e88adb086a10cc34b84071803027c24c4bff8c4e092c36a895d063600143cb8bad0dbe1cec35a841f19ea269c114861d179a1ed456685e50bc60fe43258709086610b40378c00975b2eb436a86d313451e5e49c86d5123d10a6125841917fd0a06214879713b61b4436989d705022742649c10511191e5e214879719263b845308aef15022bdc1d386d303e2032c515813902c23914082889e9dc30014495479788521e5c649c429000a0dec49c8ee10da60a0449744298852324c37149bf874a0e8c3838ed10e0a25644df899299270dec0028ee108522e12596c3a507460e5c48c891d1242032c1a087071da21c142a18665192524ae57e892288532cb40028ee31dc224ac09c86e515ae10a40288165000a3b8477986d113b60e941d1839712b2264c77889c49de7275c1d283a3072e25544c782bf1de307bc2244eef977a1122776c9d1074a0e8c1cb894f13120afc08685551dd32ef41a082a108913b8e5968c7c925724ac36886d314513b8649c86d112692cb6002837b0dba24e436886d3126a24bc770836706ca2cb2770c923074a0e9c1d18397123224dc48e892106820e3c16a8c171b0a05dc44a80111dbb19b42ab8708989b1cd43954a138c56107c626860e9283284c1d2839712813b66009800b11113b36009800b002a244c1d3888c9d97273c763c3a7144126ce1cb89b29d63150c2ab8ca69d5f19842f84ea98732136a74bc3d506820dd2746c4b7087610f2743c0ad0b0613d273fc195033206d406281f89cc70e3c0a083749ca712a476c4e438aa214fc7494e3f868a38fa71dc0110032006c4454e318032004400d801c9c5b19ac629440f882a103c2298e2b8032006c1f84e118032006c008888896cb1ad45b24e038b9a1b3a6fdc40b07e12b162a98ac4961f0d045874df1996225f26e1c40b09b936ee1a086ce92bf0e5c4af4cdd99ba25ca60ec04d00a213da149c3a7183907061498434800b070400286e290af215c2b94d778c6625da5cbc7070cca252e2a188b69257370c51f44838b9208ec2f7400583822b7c0028df11b7637c424186b70d6637ec6bb80fd0a060e9c2938b97132e258441d87d30db224ac3ed88c313ae27545c6894b0dfd37ee6f8848303823ca41d389970db21b6c37289d70c420dca6f8c483038237c43998c7d1a8d37c60028483038226b436c8c7d147d370e36b8a2c890700142418a031b770e9c7674b819752280e5018b811481280e39987371465120e0e086b70d66120c07e85031406149c5cb87d3074e230c37f865315822752501c4830382280c3998dbb13b2189c5778af906820f5448180571d420db2507c36f02820e3a501c50301fa001435c891712ee290463383a506360e8c4ac839713260afc2248a0300fe0ecc5078dc719e61fec1148a5106a1120e0e084831b7618b431386fb16ea0e9c36b89cf06e625826ddc1c10dc935de1d389ce890700146bb86e50c2a18b43138dbb0e6627644ba8a3d14720e9436b822914562be4577848307aa305c21e4dbb800a25dc5208a3b147e319c11486d7074a28b44ac8555090535de5118733144135d651886d91349351e51e86d91355350e4d086d9143d34461fc8f169a132a1c683c66718c9337636c895c99b328dc36c89a6987b15446324c1f983e30f2661c9d10dae275a652c51b09b9324e00c845300223412620c4ab19bd307e36c8c1e987b26a436d8a28983b30745154c1f8dae268a60ec6d714792f865f08bfd12b52fa628d85a497cf102473f8a428eb7152438a407380e61d6a065c07301950b5e03982d681a701cc0694bd780e63bc25dbc0731dd92ca60398f0488ef01cc23b42d580e60b52213c073084d2bd60398e2c869701cc1a54ad780e637ea008c073002100660398018933701cc4cd436b80e60daa00dc07300352b560398ad6949b01cc5944a0780e62b520f6c07303d91c2e0398af4889301cc38540ad80e602b215bc0731499070615b83790382112457b8733176e265c36c8a0713ad2ede39983a312f21b644c78a078c521b7a224c1c1056e0de45038aef056e0de40e08a0716121b645ba862908921b7a5bacf271479112603981c10dba0adc1bc8a071502032c568844916ea0e9c5eb8b7d11192dd65ba8b7d80d6101c7314b7580e6032c6c38bb7113d11260398a8101962b445be83a717ae2234042823908922dd46324bd79b0a2ede258872917e52df6039891316fa1a342e782b50c1a) (ReplayFast.packedGroup 6 0x12925cec1b707b92d2e390871d0ada1afc35d86f306ba179409383fd14ad2b5e0bb8d46859f05d4167819295170d6c1ae81271bc126561fe85e491ef29944658eaa8cb70ef41db8994894b12c45d7411785c602b2061c0c3022e0dec13c8d770dc9045e54581170186276c25280c312ee276c1bd8a3f00a601bc37289170c5a28ec18d8ba50f6a2b341cb8e83138a11244c9411786f631f406189db022e12961d28958822f0dec08b84a502ce042c4358397138a0e8c16b8992894b07bc61c891708920f6e1cb89c486ef21ac1cb89c5019630e2194c83f0492296443084c51a2216a218ac40d060708fc18141f794d2232c2fe86bb19ad05960fb81648187030c1bb8ade84d723dc2744211821e22320ecc67f0629058e0868b9c8153013402780a3014a0ca405483da822f04cc08281628187045c4e9837b0dca189c1d28951072e0e8c4de898b01860b5c68b41179e220dec372862703b2045c10889d10ace0dec372861512c2275c31689d5045209ac4d786f719ae233c5668e590c962a3c4a0426b93ae17044b08229068212944378e591d061794325897d07f2015c17d87090d320f4c29f855118ca22cc1c986491696358208bc37b0dca07644e78117135e1bdc199862706f61b944eb867f0c5a27542e0826b13a21274739426b8b8204e456b8419136221f443f87c711a2126c5e78cd6822f07641bd86e50c4e0d044e7837b0dca275c08b89d11a1e18b44ea41d994de1cec1bd86e50c4e0764135895f06f6196c776c3a5127534462458d1097d3192c3528be90e1109ae0ec8211151609aa5b5c24b17992a2e1bd8c7c894b19fc53488cb1c9e2dac59d426b8e2e0dec372862d0c2a09ac32d837b0ace0d041d282fb12a623744a4895511ce0ecc2e0831b0cfe2cec2be88d7119e234c326865510061ef4566884707ce2f345d285e50d5e092c12880250b3e1294545465b86820a84086865a84d70dec776421186f604e42548f0b1bc6041c108826a9e270e9c51c4f1186f62e9a0ecc37b0dca0764313837b12d61b944b98f1112da127431689710b82343c1978341057e1bdc4108cda9e2325cc1bd86e5022e2b5c15f841919b618b44698b9512e107661bd8c7d03b12e5641789b083b30dec37286151e263c4448689f1141a287c514839709fa127418d8567057e07641a089550542063c17d83b307a2376c05687b7108207bc391811901522e540b24f1186f61b9438b8f1106820e6c78a8f19874a253278ac56709fa12740ec862d1a1e254a788c37b06821b9478a810b020a0e8c7888989130e343c316898c9e2b0dec1a082a10cb7063c17d83d10cb602b2789c37b022e1c5a56bc37b02722b5a788c34101960a8468240c38682032c0c7805705420bec05681ef0186059a787cde709b230f629f8c3c9e1b06ac2744f078a2e12d25bdc4b716f53b86057844896f7379c78384d88a27144c1c749b582e63b82135c13909522dec4da836e84230d0409c84a901520a8468282110d9d045e1a081390542326c054836f002e003c13583d3015a1e5c08b4f0b82722a9c25484f509b2136c28684250b0e06e40af4f0988160102783c43b129930260e48c089a870d046a14d0b8ac6342a5bdc6cd1c7e2dea782ca9b0e4136fe07f8dbe9a2f042c082801c8d6b07a435a44fb89361af468b84fa8d131c74344868518e53bf635d870f0bf93a862e3868516231f1c5884c9b868202a464d836e85f70d041c6836d05f63a8277bcbbd01593bce05e81e29de30f842d14ee387d60fb44f2856709cd3b860f4819296cb150c5b24e458aae3a4a6a1ce451a853b0e022804909d91e5e025879697eb004c0ba8bf5015939161ba820d071935d61d183a51279351e2a181949a870dd41c682fb04e534b629480ff17d5036606c81029a4331ec66ec5671ab131ee23e8c7a99b3232c12483eb1c1a2792661c0851155021e2ab808703352ec60e885a281870f4c056806101862ec46824c1f8cf6320a5ffc1050216227a5e0c1050216222a5d9c105021622aa5d8c17503252c861a284b102762c840764b9b8d6e0fe401984c5086a1f4c2458b9a852717441494baf82ea03b20ecc0ff03b102062ab808103351ae6008801b0d712d962ab8010965b192c3348d150d612bc6085806103de057a4ffc45313fd2b9e278873095a310542f8c23f0be11c9651a86d314490ed652086d314550c0e0858d20850308ec57840d3876a0afa002c2810606034c0028ae1123e1b6449a40d38606001431480d315ce248a35cc01911291ad60f780ac81a70c0c06983a70c52001457f8ae1126d1ace1be8ac0869719941a545f984e20bec17a83011b0e021411f82d886e7262c3328e3086070a041818cdd01a62b445968bb306e6336411480050d6a1ae41d383a51a8e2ec43998aff0e0a2c7445786150c96350c6ba85e3063621e443987db0f7a22741a88bcd051a2cdc35580f50202011c02e85f90eba27c44d4824f0e790dce5b38733074e351a181c0d305022b4426f870d0d66189c57f872506062ebc5c2896113aa2764767861d06e6194c5b28ecb10e6149c5e04725883e189c3078611170a1b2439284f2975f034c1408ad1083e189c57f8bae93ef056c56443038c4e107c4fb85c90606083c1028d2d0bde101400d4baf95022bdc57783a705aa09c46aa82fb06023b0a568cc1f0c4e))) (q (q (ReplayFast.packedGroup 6 0x265444544b586620ef425a87f71082242431b442991b633742148720921304141a481751b0a0e4c15a82af173a064c0ca80890a860062420c47d0902280466e8a890e411fde5a789008c6f0c6c19883bd0c6e1fdc114861d090a0fa41f78cd91d391fde06589ed1102007c3ca886110da29941248803148a0f9c0f08a8a8c6f0c6c06583bd13ca289c44582290c3a3b243ca44b587462f844bf88e5130626344c48485893a0cc41de831b0c3a3b246ed87b70ea61f844208bcd174a2e3c5228253049e2a8c70a8c2e82b3030c02183a30df6175c0ac84fd090a262418a84770e12222c2ab8543097105661de8159019632c427085570a8612e410a862d096912e61a481751d36006225ac3f31b2e22220acc3bd07460cc44bf898313120c6c10a898f157617245ac87f907ce07240e881e102b212d400b810502ea09040ca8701192d12d6427834700e61b3c62b84b5041a29520acc01f021601a4545815f02321192021c3bd074630e425c86370fee0ef418d8043077a08540ac831b019630e40a28c8913ee08a430e801f1aa221e446b871f0e422a5c35d86f50ff617941f383e907f607440f08a528fef2f844c68eab131e39cc08c861d11be1f7c3f088d1152d18de61c84b90c6e0ef418d821502b23714021c0450086011c484861d1b9905660658c39141a05643fb4dc5877a08540a280cb187232244fb801f0f2a21844368a651146094c46d49f787e6222463e862713ee39ca3cac7950a361c24091866d0cca05dc008479580d2021408585a30b420724245819b02ce155c2a18795002132260658c39110228dc0acc10b18fa39cc0ac89a2980f29445668ef2934702140cd81930aae150c43881730022199415a85cf05ba19247738677071a1c845468bd48c6f0ef41d18be1131a18dc4c78e730232013418d88df1d4e196e3f1824b0eaa2f3225cc3bd0972032c2708cf51112085610a8bfa89c332c42a18557010a08fc53d801089730ef41d18cf5180e263c46d82158cfe1f8446887208257030c4d0893f0256030c58485671346157c5f68563133a266447482150766196c38c831b1912269c30e83a312f2032c448810b1cd63a1420c841f13521704270848f1b89085638b89a317da23ac4ce8999074625e46f680cb134e2244114861d003e042c10a8879110a339478888111cd6106c4d889a91bca3a9a10ac31b11d6267447481450f7a228c5e6824b04aa3a9c4d4412b818604ac58484fd134637dc1d9865b18720c6c64489a7074625e40658891003e042c735832f097222147888871042a3ac409144b98c3a08a4475899d133223a43ed87bd179a092c1a880f50972130475389a90b8215f412885e50c9a19543a6886f103e1bd44534ea798fa189c56d4e6b91d60e341c782b5055e05cc7588ef69bef13f44d1899d133223a40a283a3072e25e415f8ded019630e44d388910452265600f831b0c3a354443c88d719a61c7c3908a970d761bd434187fb0bca0f9c1fd89949aa3187418d880311460f9c2cf8d50952f2b34528871f106a1aec753835091470c6c40187bd07ce2a5c5d2412b818604ac4d38df71612187418d83bf078226744cc88e904523c2c28d85250a3a1c243258c7f114a226c45187bd159a21a45d28cd31cd53c2e114865b0c3a0c6c1d98d85077e0f044ce899911d23bc4430886d10c6219c3ed87bd07462964566884715a62e944bc8cd301de03d40808bef00a6032c262889107f20fec04280411e160e441c68169065e1e7c62a8d390d5e1c443e34f119d0a106420f89b113513c2e15a82d11d621c22714c61d0cae3a0c7144df7961223ac4ce899911d20e8c114839712f20afc065831b0c3a3b246fb851b0e1219b43328ca702ee048c4488927020a36141c9819505fa2e726fbc0cb0b4637dc0e48891020a0d240ba8393032a0ad47584ec990c221b443188cb10062b3438f872107ce1bd434181e119ca07443b54df7810a042c2d185a10392122c0cd80691d62059c3cac66514f61c1401f86dd086d04ae0618df71612196c1d981451912268c095851b1d9232c46598177071e0e4436683471d1e0af405385888257127432d83b31b0a0f044cc88e91de22184431824914b21c8c26380f5020204ac3c0874103f622441d189790f2a32c2644c65b1bda32226fbcb09074625e43348397057e37b438489a30a363ac424e85cb056a192433b8721119e29643168df7098937b633480cb18721c2444887959d6208fc0ebc08514f505c620c8dec816714a407f8d47098e1e543a584a103ae05c42d480b3030130ee12b8c3a9de708a45c780f50202130c69c85e49adb35b41ad4ec58de61c3c76249959216207a115c22b132927ee4658a6513f52f5619786cd17aa0d724fdc41f102e04644fd4b5989fa159c53282491196236c66e8b590e413aae30c8bfb0b821f7c5288acd171e3a9e26085e48c6f0ef412b861917f617043ef87e30fc22b3441788d1195e17942ff85fd1ac218dc1fd8b3893f70d641ae824b0d7e20d438e855f0cee27ea739c81715da144e43886cd0a25048e085812296b3092c5ac431580d20c5261cc1051871358633f87209a8f03fc56984c709423ab2485c1d11215344630586110b7e092c2f08ea711b52d3e0228465169d343e2d18ef30b41324e0858c9298730d2409a84a48b7716ec20e4baf8692) (ReplayFast.packedGroup 6 0x23cc4b08997042a275c3138cf5083e3a9c4ea824b0452187446d80d90fbe1f8c3f287e1135e1d5443488d110ea2f3454b80531a2a1e54564442992c2265c2af856713a20ce42f389d68087119446f402789fa299412488cb085100061d280431e3a010c49d80c3004e157c2b3896d17da25744b581450946179c2c88595077a25cc00087df0fc61f8452c882f11a20e8c62d8cdb12b61aec35e82bf098a032c42e84e112e23b941fd8ec4800316442ca81e10ace15ac47089671afa0aec12d825912161d2c45188150f061ea4418883b14d21f6c00044a392ba25ac2af856712da2fb42b58563028a128c2f3c62719ea31f420f8aa3102d128e1de88e112ce25cc25187e314ca20bc3fc83a307ce32744ad895f063e032c3a5885d1026138420d89b112e1128e4b9896d1afa0aec08c825b04b213e427a8419095e128c469882f074626c44ad868912bd128e4b9867f077a23844b18c5b19b61bcc15f8c5509460c7c3b98ee5132a166e1d1895a89470ef4470896312ce1d2c6bd88130f061ea422a8cdf09461fe43fd8a6914a200061d1800089470e8c1f3895b0612032c15a866510ba021416e446394a636d438e4027808624ec061895d077a25ac470896312ce17dc4b984a303a207843518e410b36167c67a869d12e21f7c3f08acd11a20e8c390871f097e1a0c35d865507f6118c3b485e70ec6009c03c46a3877a23844b186a30fca1f8443488d119fa12fa351c9730c4e0ef4470896312ce0aec34e824b12da1a8c4308cfd097e23544218cdd083231ec308860f05c62702351c249119633746bc841c8d43127467e85a1091612fc46788d514b2210c2628be319b912fe390871f0dea294a251c0430bee25cc4b580c312ba0ef42518e410c4e33d420f89710d3a1f9453287e110d21fe446883e70e422fa433b86a30d42344425f85a48d3b35f453a82ba894725cc4ae83bd0c4e1a74292851d09461f9453287e110d21fe446888e799aa0f9a251c973077a23844b18d7d057604641258b5312da04a425187f91002232c43487210b4e123c52944a387ce3274251831f1a411a764ae83bd1572168c35d86bd0dee218443688631bf20afc53288cb1006296456682bb0e420e8c1f384c7049619dc4ad869d069e184448485e30d1326544b845f7808625ac061895d06620ef4470896312ce051433f872111ae233c46a88d310061f6c3f38acd108621a441783a31afa0aec12d82590d1207440f0890b0e9620543c187a911ce000427e8cdd19fa17dc6da87c6800304b420d800101ea26c41188b8c91cf1274250812c914723844b3874b0f0622244f9812d02022faa444c0f518d11a261d1895b0bea0f9c4af8be90196242442e810b09c202144b88ee50b8239642f0821707f201a4020465b91ae1f9c46f4043874a010a305c1bd02f9121633f831b0ace15ac1f387730ff2123c2468a69119635c435d868882570c6c33f8cbf07cd010e0958043090a182c1d389568673222419c86bf16a1182e2af8567129e2fb41de83a3127a1fdc4aa831b0c16254c63e8627102e27ec02687b316d62b6a305c669192e08fc11b8886890b010c09580c3129a25144a488dd077a0e9c1d18957127a05644aa860b129e13f432d895311ce121232dc49d09fa18842e4866919622d642f5851b106230aa305c3bd072e0afc0ac8955063633d44a98c7d0c4e39cc08c804d11be196c56d410393f61fe2021c043020604aa19cc67f0c36316c4448a9b1491040e1d387f70e7631d206cc6f706722a3438f4073869229b2021c717008604ac06180730abe159c50c87f7143e0e8c4c380cb083e189c45184f280e704ac02189fd13c223f41de80c30636085450f80d9143201cc50e82290c3a0e8c4c380cb12122ecc455801f00d2040c3ef87e314ca1f845668755108e1fe44688ddb19a62f3414683e70e3e167c1298b0103a21bd46f986b082070ef40a28d7d11b60464093824f02be040c0e48abf171d01ce2e486210c6e01cc30583a3130e24244ca407380e60e8c4558909130d03661de8215143e0c6c4f088fd028a30e467a8a1d0746261c0658bb31156007c4d181c91ba60f9c3fc87fb14ca294446d8b8f049e0362444c7e111a21f8c41782570c363bf462d4043808604ac444871691471b246aa4889877a0e8c2b3856b0ac611fc061831b111224044f28989019624245e0888b003e138451382290c3a01a4506831b0c3a08a41de81451afa236c08c825302be228c0e4887907ce33943fd878114a204b407a8b8e91131fdc1d1855f018630e44fb8889083e39cc63e8627154713cc0ad86c91592003c6aa4a0183921c2c1f381870ffe356c384488998721fdc18d83bd074615ac2b1847f1dca263c51b890d13e2338406588891db201a45008a0d8fbe1f8c53287e1159a1d543fc88d1199e33945d2868316021daa500c10b003e0c6c2b5856308fe157c1de81451afa236c5ea811904a62bc40af88a30e1622940c38ba118fd27de67a8840932b032c27083f29083263c06584e111111fde18d83bd17f619fc30d87e1178d010e38b8043025518de31085c91576042c206806915e63c5c2f787011376034463144b5959210d4219800f080e30041384159877a19fc39088d711a61f9c4178b2280870ef406181450746010c0ac84b509fa280448089e51312289c06589090452)) (q (ReplayFast.packedGroup 6 0x1b245b384090c5a1da4599436381860004255834b007227442b38961132e0d8c07784d30ba627545c787d102f223dc4eb45d381b2275c3108af30cc2341a1b1c0c3069600e44e8856712c2265c000879d13aa08a434489af1932233c566894106c62a3c30e85d28f3b25844cb80d913ae2aec310840911de1da638084dc8d1308a406c89d70c3a05e4437842909ba1c242e9c3f90c9617a2214c4ad09561b342aa855112860eac4be88b30c1505e63648a651196236c390824b055500e6000834b12c2030c4cb84a900720ecc1e189af02f203bc083810f111a0d1c26189df0b9a084c4eb89d5072a32e44388419150505e62548b190a7e154463284a3167e22340bc858717d900e61a589610186000458e8997007203bc083810f111a250425484c313be17344eb89d50d1210a201cc34b12c2000458e8941163214fc2a88c6501862c744a184a90072265a2cdc9470692223201cc4a3075600e44be44a38ba6130a01cc4db01b2275c787834900722232213c4a913b21bac25183c3135e12a44ec810d09b2136c28d85530a822bdc37f88b3084e192c3b444a38662128a213cc39084e22321a5c59b06963c723b4c085007e0b7a3b1c427021a1b3425584ad0c6e0fd4562808500220ad41c98b29149e0b64325803f194a1bfa2cdc34b0b362a0231bc4270d9a12ac25683f5071a2b1415a80108b3718dc000834b01860e9c5778af9084e043448986a309b2136c2a985410972166a351c913084e043436486cd095612b41fa8ac5010a004415a838d072606f45948a4f07ba0b6432586630602085c5318ba28c6f00041a58af90e2e043425484db183a30e4213859b9dae0fc21a5c0c306960004776895f0d42166a1a5c6370002030c1a587170d460e8c6ba83a5129e159c0ac89550e26277c3b184d9153e041c44347638e26277c21d8de706922cfc44347138d9a12ac256860b12f60ad4384866d1885182e1c6860b07251a8e1de816306c6155425583f90e12192c23686a10d451b1e45a8cb313191a8e1d186a28d430d8c2aa870908da058c25586a10cca114a351c98911ca25fc4c188b5063632cc5f0898d0c3a17a443c8873100622744c08dda8697000406188eb074625e41d2893f02c62a3c35084ab0cda0d2a350c16306c6109c484840b07e91a2653288f717a223e231bc0c3000218dc58e83a30fee0e944a08b1d095224f44aa89df0d12041c08788868d1312a44ef8b1909b62dec21d8349110e00e601c803f14f519c63168b328c6f2c744e644c3868e1b3a251ca6511960d745e88bbe816718642e082290662294456684a30f8d009e3658a168003000405989d90186009c4e781450e76265c4b086eb075e149c1e483cb11e2271c4e584c30ac61c645b389d5045218743298aa50dfe0c744618d1310e63392261c5270dd623c44e58b6713aa08a430e86530dfe232446188c70fb621cc4348b8f0bd2130468740b38002273c05989d109fa159c01383b30186265c1e189af12c20f241e581450ce2275c31b89d5098603fc77a8d2c8987187411483cb079219c427e88f1138e272c261851b0a4a1474384864b180e20fc44d8cdd18fe0c7463d44c389fa159c1e483cb0986343c124886d0e4633743de835518f60c741434637939e274424e84fd12c2030c47889c7139605142e48689083236fc27389430492361426186370a360fcc6598709068e199c367838f0a2e3192344c6210b92375c6478661192d19c627e856711e2271c4e582570c3607dc3e8886110de22642618cfd0a36147477989d50e1232c43258d1518fd02ce00089cf004e0ecc0618997078626bc198896107920f2c47986890ac61c6438985f713ae186c05989d5045202ac2e0888510fa20bc36387db159a128e5f78b8e8167275c30d899704ae157c4d7833111e2271c4e58ac10c5a128c4a180ff016614a430084190ce102ce07f855f0662221443e888314d21f6c3f3879d14b221a444c8b8d06be02cc10b81190b2613d459686c90bd919c627c84f30232056c24d835f08661f7c1fc8a590995128e4cb89d704ae2fb447984a309f213cc742815b095e0e3421988a1080a10341f88c65040e19c2251c61b08322654300897d1a2a128c442468989be00044e780270766030c4cb83c3135e25841e483cb11e6179c4eb85f78c4e33d47538c7d083e12d40ad8069102e2bb443886cd09622bac1fa45e791e2271c4e582570cfe186c0fb87d110c222642f38b2f0d5e192c68a831d185a1d2c3b487a10bee2ee45f445f791e2271c5c68b8f042e3ab44ea80d70c5a223420685f28bcf19fc247848d0e9636d44098cd7083626e2261c86110621f442d08d0f091e351c3a541f78cfe07da251c2211d3d009e000802701861cec4b0899701b208565c289d681b30ce410a40278002273c06c89610186265c07f80270abe159c4e8833913ae25844cb8cf513f62754214c7d1171d009e00080c3004e00044b080c3132e08544eb80d9139e03fc4798cf51d4e27541258b8f12ca236a06cc00112860004061842901b2009e4e88997139e13f4021812912c223c44e3821513ae189c01387d110c221bc25185bf0b922754114861d171e179426185a1091e1a82251c627093a13f4251824b11b61f943f0884311a2337465b87208947189c62b860f0cee1064642872081b300040618429139e) (q (ReplayFast.packedGroup 6 0x2d8c02f85d90ebe229c37988188df31b1419a833716c60ff43a0875f0f02017c0478cef1c2911fe271847e8d43155c2a188b71172199416e450997ea066c0428894896b1bec16a85570a8612e435c88950cca0ad45f844578dea158c38f43ed87da0fa44f08b6312490ca602288fd16e62362171c6f50ac63bc438f40b387f6115c49681df0b51000600080b314c1030e31685f30bda103469240b38186000405989db074a0e8c1cb895913261a844e241798c5217440bc412784ae3572059c0011446030c4d689db0df628d450a89f9122a0e941d1839712b2264c4e282d5121221ac2708a3b15c225dc18d861d045202cc51684fd093a049c1dd83b907c20b8c3e887d704921d5452e8847050e20f46698355096a13a2171ca2d093a13f42708a3b0452187400f8331142a27e448a8b8f01ea01a417183290a12205c14345f78fee2f62284c4fd0f6a1eec3db8acd10d222746698795096b15846728c55112634ea194c83f06522b34292888685c7095c41e87b30f762994534886906be31e42728794824f13f42708a3b0452187418d801f142a27e417187d10fae1d4c53282490eaa1ff446f88db148a0a340938b011bc10b8e19884e114760c6c114810309fa1874085801f122e28544fc8915171e03d4441884510da21e44528cd300d21e542b4856119ca2044449841d17b204640af8af103d202b41718c551a75040e5ed8b50816727142708a3b12ee08a4511861d063626b41988917016601a425a8a3f04ae170441e87b90f6a130408144b59d4e189c20f84b4816727142708a3b12ee08a4511831b135a228c1d983bb11de137c4e284e1147625dc114861d14461bec4d68a35122e1ed43dd8acd10d2334c3ca85f7147e02cc28486f910ad23be30e8917050e20f41258ea7147d228e2708a3b0452187418d810b11461f443eb875314ca1d543fe88df051a0f9c08c8c089147138451d82290c3a0c6c51a801f142a27e45c780f5110621b43ca88a30fc629943aa87f9051a0a1c1f38b0103463782451cbfb11be28fc08c8e72910f1474779488390061f9c1f388db03a207846f0481786aa093c2dd8bd88fef204420e477f801e1dfa3d4c67f14d2232c5e1477f8c5e0df43bf47a18b963aba3cec5cb0cc22f223c8c4ab1bd11da633282b514f60b6c192808a8ec7199471d471190e61f4c6ef84c48a2706f41ee44f989ee144c27c468982ee150c09145d38b9619842f6450f83fa097223fc3e708fe16a2271c56b1761134e1f385a905d211ea261c10107fa109c53e84cc88ff0b9423d442983c20f9c05f85a8884f04046c4434b81ea34f219cc48108fe1c82108c8470d5d083633f8c2482f3098c307400195c20002050c3231d79000600089d3014205661d38a328143028400080c313a60e8c4c58397074a26f43508950814300040508eda80730ef401c40a18002028451286fb1436274c4b780c3134a0ef4483890513d2281419883a313160564517822901b228c4781861d072e0e944de895105aa242400e801f02f207240f783e71ba61fe43fd87fd025229944658acd0f6e0aec5458ba50496093c05c8b4b140219dc3658c5682f3021437d82d51a2e064c0cd89ef02ee155c0af8e31006229ea0acc00113a625bc06189a5077a0e8c4c5866901b228c42e48c9718a608dc11f8397003a26f448483490e121b3c287855a821f1f7c081cacd0bc9028600089d30186137c37d896f134a0ef41d1898b01b228c47818397074a26f44a882d51872345c00e80a1020607244d1855f1a7e13ca081c3bd1ba6046457640a18df60b5461c801d010a345c4d283bd0d9a12bc05081c903d20f9c2c381028143064c0cd81730aae38c433282b505ba3b9c1c6403986720562000c0010696258401c89d90dd6043c108817909b2136c28d83f9014227540fbc6530c3a1bfc3c88e1682f3030c4cb89d90dd612a44e88567041a07dc0bc420d8952276447988bd075a25f4540876315dd043e1a589610186265c4eb8257007227640008331041a109c4e8810f0422134a213c20d0186265c4eb821109b63a641fc89d5045218642e085e510de21cc4618427150108460868a80841b2764061899713ae12a44e8810f03ef0f0c4d783b313b223cc57b8637075e250a087ceff151a2fea01cc1f700720d2c0618997000208341e189af021e277c2148107042110a626c8f0f0a7e15442148c64821f0d2c0618997000200e40fb820d078626bc19889d112c2275c12b85d301de041c087888d09862e3c65c87d114ca1a24271835e898727542e684c28ba70d2c4b080c3132e275c12b8001007207dc106833113a2134e26d83f91d32275411486190b8217944378a6514d21a241af84e318f108360b18961132e08342698107021e22344ef894089a7265c4b0820d02c61364787853f0aa231944a0842989460d241b1cb3f111908364e8898513ad07de00084ad0d9a1b241a5803913a2159c4b080c3132e0d8c1d983c3135e174c08784d109a622340fb838d0e122cd41068c5683ef275c21082570852275430d81f7113218b45f38bf71659174e4cb83c3135e0ecc25586cd12c2174c4ea842913ae1c4426e870908da3ae4632471189561b34364855118ca189c1c68645057226dc3064429878626bc198849b0d1221bc2148ba1195d1a2630c85c114d2229c3888c3a8ba7) (ReplayFast.packedGroup 6 0x131c35e84fb18b6107c4c7429d92b623944bf81df072e0afc28180fd06a60d041bc818f0152099405680af0a12296425a8217053a263c33f853711ae234c4018759105e0f9c0ab829b0612014c12582a31c9e18bc7324537930623944bf81df0a0614dc28d85250e12192c353429d86f218a4134829c8d4f19fc6bd87210b3f0c3c2c78df48b2b32741f384630ad6335229bc4c70d7a316c6c7898e8a13260c472897f0ff6218c467847b993a0f9c6858cd50ad6118c23d8c60896b077c28180fd14a2296447c8351049a149446b88d50eb221a45b8853702ad0b8e1d1898311ca25fc0ef8397057e140c07e831b1b8e1fe43fd87fd0ffe200453288cb14a229643c5884710d22dc40ab8c7100b209341a68bfd04320a0c1718add12f10b8e4c1897f0a060d4c15d851b0e1232cc32586670d5622d4341867f02f62c0c4208c9113110aee2718771098d0936668835115a61afc41a85250e3a07462b58a52831b1d3460f41018b9617b202ec6fb00020e941d183971232247415f82d51dba01741d983bd1b0a247c44a8341182e3aec008405d80020e9448c83a3123a0e5c15f8edd049a24cc37d82d500ba085c1a78c13096a1c240db82e30c9619940c681830d72040472584af1d1e18cc2c08ea303f20e6404f83250192107c13b829e820314140e4822f043e085c48e88d9124a24a4080852503a20c2418f830f05b20a9415d88cf11aa2964566886908fe06742b581f90b4e032406886a70c6638941fc843688ff36d45578a530b861e8a15dc30f063e0c240e488d9124a24a46bd89350c52118c0ce856b03f23354064886105460a7c532837904960aec48f41d18a0a072446c892512520f9c3fc87fb0ffe09244658a59108e38cc26483f90bba2cdc66686b10d5620642458a530cfe20440ce8935083a07e466e80c9188e24ba080c101193a0f9c18f81d1119e235452c88691112138c3a241d18a0a38cc26387d310ca2402080c7f90ff6232c52c8e33098d02ce336870880bb017400083a512320e8c48e8397057e093449986fb05aa23644928929020207240e881e107ca0b8c28d85570a8612d425c891b112a187400f80b30b2a167c6a888a511ae1c4435842e38df60b54384866d0cca1ae40bb8197010a0b4c460889481670f940f081d111b2249447c88631136233c05982e3097e294c6e5410180ba00041d28919074624741cb82bf049a24cc46c8925125211fc7258101123612d43198709036e3a8c325866d0cca247c35c8b8d095e1f5c1cc8a5d083e396449a41018636187448483e70caa19343fc87fb119629445668a9706a2158c3618335066e207c115874c80bb00041d28919074624741cb82bf049a24cc46c8925125203bc08081b7096a246c30e850903a2078402e84c10b2a354443c88d70bd21c4632a84be8a1300041d28919074624741cb82bf049a24cc07781b7096a246c30e831b01ea040446c8925125211fc1f384c10ff21fec4658acd152e17a42f285630caa34e2126c6fb05aa32c427085570a8612e444a405d87ca07840e881c90df60e9448c83a3123a0b5446c8925125203bc08080f5036e2b5c28d8557096a1ae425c891b0c6a225427080851266064c30e8169049a21844338ec90f3e211c2cb8cad00b9093630e88d9124a24a4059805d0dea158c171849f0efa235202ecaaf103e01743a688d7049a1ef45e640b38166123432a86b10e22227202ec61d14a6206440f8ccf0ebe1d343db805d1a3d11fe0008397057e236449289290a12247c1988883171a1f443ec875314ca232c3ab88690ffa0d6c6688c9d07ce0c7c66a847f0ad623be292846291070e8c48e83a512322364492892901de06dc28d84b51106246a0dbc7090cda199435c817715ae066403f82d303f206dc1c8488381ea040418d88ef1106123c43685a88a1300041d1891d072e0afc1d289190682063c47b851b19621c2428489330c9619b433280ef0d7205dc1c982d1059a0b4c0cb81f90192242448d894f86f2242e31982a292130c6c30e83e70ff629445668c3291ef236449288f711f21fec43188cf193a0f9c685890189c611ec2d448f994a23afa47bc6fb074a24641d1891d05aa2364492892901de040428485570a8612d425c891b112a23bc0058ee08a13015c1a0818f0df60b5438485090cda19940fc86b900fe3a92477c31b07ce1fe43fd87fd1002232c52c87b710d20b8c27185a9091a294c38e86bd0de6131440c881b0ebe202c02e8ba50801239e01180fd0452016c451c21919d902e60118d4f0b521dc405c821914f1134e07e8cd103be353c27186bd09a5224e58081568d0b1bcc53288cb06b61c74342825c8d0f1bcc1de86870e3a235c40187e717760f9a443c3bd0fa21f643a98a6511961e3c3fe835b02ae0f9c1728b0108c5215e529871c90a71e1c3c588cb0ffa21944734781845e140c07e81df02ae214c3fc88cb1c661e02429c1df0a0603f40ab8b71045e087c64e8a7900be046c7754851866a0cdc40bc7410ebe017a269c4d30e391e5635e86f3198d0a6e0ab829b07cd1be64a88397137a03f4483890513d228145c68351134a1afc362844919f62d8c05783fd121e214465a85350a0e1c7a29bc6f90f29115e22b853710a61d24379871f0e3a15ac343876e901b008c3fbc1fd17211e563628335066e2d8c012880c8f03)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c270827b1d650a0e2478e15050616a213dc74f04f631fc6668ca084f7187453c40938a0625e41a0836f06ea0e341bc8d7f12b618d402d8d2f18aa318202ac00307be0e8c1d283bf07820ef41d9805d03be0e5c15f850301fa000452c83ed00aa24fc1a08093091e09ec3c6878b108e21942d485a70507146c38c8e710e1109ee2818b7118e204645bb893a8237252446e8a5914a2140c07e88f906a20a6c28d86c519622d8c1fe895281270e5c15f894911ba296428180fd0236024413d405580060ef41d98397057e015447481ff11c9015602e8397057e000c1d98d850002140c52c83ed077a03f402a8093015e123c14180cb1dba07fc448801f010a0a6c10b8a7b1d62329c0bb838f032e1b340fc81b91d1d0a6e52c8cd114a223e41a8851b0a4a0cbc35f86c3121e1c241c6881b0c960a9433d87a28507296428180fd12f20d040c7838f071a07e40bb82830536146c3848eb9116a35fc333836d06f22f8214dc1df0a06131c2d4849b10da1b3c3ac864716e235fc635428386820e3c0bb838d1b0a296452880fd11f20d4428d86c50e0e1c245b18eb913760fe445a8d7f08ea0db40cd86dd022a00bc21b4055872e0afc1d98d850a0603f452c8cd1077e0f041de80550196046c0ff8891003e1384759821f133a29641df83c10a0632d43b587bf1a3a0aa43a1847f0a4a03ca0ffcedd01960d0460b838f02ee27fa08dca5919a2294447c83510a36149419786bf0d861c24529838d19d2192c15287a3155d01561cb82bf14b2140c07e898312f21d3c1a0838d054a01540488ab312b5024628180fd0452089c451405594b2334452888f906a2146c2928c830d7e1b0c3848a530c961e8a001c05d03be140c07e83a50746000c46e8949128a015446b88cf11a6200c3ed87590fce20bc64e83e716e2055c18d831f03fe085c1a6802301220aec49f409187ce0c6c49d815700a60c241bc8d8f05360a8c4aa824b0c5e19fc727895280ab077c4a2894911ba140c02a87fb10c60f9c685831f09f501560ef89451292237428180fd14a22964668811b127e0cc41f1811d171a0a0c048831f091e0f9c3fc87fd100229943c5886906b6055c63885a903fa015429287430e82206c3d58684850703f428181df07c6048408e833119a20b8c14187f90ffa29943c5835b02ae07f401187430e9a2e4439e86870f4e206c64180b90461046e0ef850301fa046c18f83e70ffa1e2c638827a82370d4c28180fd14b229444a288dd049a046c13dcab31275063604881df0a062c040ab87870f161a144328c83085102e61fd84cc800701740ef8397057e0a7476e850301fa00040c6827b0006235c46788d511a6200c3ed87590fce29644348c9d07ce2dc40ab83ed1a020c6c05b81ff069a008c05c82bb8fee0d6a05cc1df0a0603f40ab8d0119a22dc413d80b883ff03f45c684b48007017407e850303be063413d8397057e0a7476e80010672000c18f848f07ce1fec3fe87ff1002294452c878b108e21a41f68cd116e2055c63885a900aa146c29287090c9637d4358867f0cf6206c425890f0c3e0d4410f85dd06961d0a001c33901fa140c0ef827b000607fa13dc04507c623a2001c1df0a0603f4001899919ee0cc41f18121106220ec53288030fb61d641ad8c9d07ce2e340ab827b14f107fe19c81df0a0611ec0ef850301fa294452c824d069a0b8c0ff83e3023a048414187f90ffa29943c5835b02ae07f401188168507140c07e8cd10672077c64e88ef0a1107fe171850301fa334419c81df05061ff43ff88010f1621a45b88157017302e428d852519621c244d3866509c6329a05cc0230a0603f415d80b903fe07f4187868305e50a0e171850301fa334419c81df193a142428d852519621c2423189a70cca15ac1418ca68a13077c64e83390a0603f426984c7099a21b435e802d0eb21a7c38f42e386720c6c113811b1b8e299c56e418d80ba077c1cb82bf053a3b7428180fd00020d4c17182a1031a235c46788d510061d6452c8869193a0f9c5b8815707da3404184831b00a612d410b834d0172146c2928cb10e1219944a7850301fa33444b88cdf09c705dc3c040b983be140c68084e301710a861a080cb03be02bc18f844907ce004c00582a10ffa0de43c58c7110b9063619c835303be140c07e818d07d6001c67b883110761f4c12488030eb2219466e8c9d07ce2dc466a856b1d69063619c81df0a06063423dc7fb10c611ea27dc5950a4a12342d4418d94a229640c642e386521e2c3fe83e706362acc470418d8a0603f41cb82bf06820d4c14e824d069a046c559850301fa334419c8edd03be063428d852519621c244b8864b0cca14dc66f856b050705dc4298780831b131c266849b0d7a1b3c62d871d0e3e25cc341867b0b9231cc1fd89708237140c07e8cd10672077c18d82270432371c3fe87ff10021e2c423886916e2055c15d82830a361494384864b0a6e1aac08d818c853b0e8c4c1897f03be140c07e82e3053a25e419883e30a12294427d835111ae200c3ac87e70a1f32741f3815706b602dc406450983be140c3fd87891126142227dc0fd0a06077c1f18119066222ec4c48121130623944bf8a5114b20d4466884fb0a361494384864b0a6e024418f848f07ce37d43fc867f0cf62994641835b0f62143a29bca5308c6167c25f44fb8a06) (ReplayFast.packedGroup 6 0x2d9c51c400380063c64001800700ba0ecc1de83b7134207fc15f405d800631140018a1b000224b402e89a101ae392c50c813f824a010a06bc0010006286c003805d01ae268476e892d027e0c240ce81d70e12199445b8177095e14642af858104620e6420c841f143e19fc78289b0846305dc56b819900fe07e20ebc0cb0a861a8425c8cc2829f19fc30b8c5b1af612340a7419d8582287424486690476150c45c82da829f1bcc35d87210de239b4354413f9436077c1f38dd30ff204645328a69119618cc34e8a1f09f219fc20c87211362157c50e84f50d920a0206bc9a1066224b40ef896b06fe0c6c6d28c7d143d01760038edd00060d0402b818f157a01fc02e896b06f20c9435087090cca22dc0bb809107260324168890a80bb001c0018341031e015c55e807f015e0d4c76e8a1b000224b406b8e4b0a02017409f82c1042e08a453d894b091104fe18d8a1b000224b46e387fb14a21fe446581df13c223f41a886bf106a316c38e85630ad6110452986551211035e18d8a1b1b8e1ff43c58341031e015c55e80af02fe077c4fe89e111fa1bec06b8567143201740a881191ce6287c30d848480bb0c6c50d8dc70ffe211c3fe87b70ff62b343fc88cb01de0d3c07d805c81af200443487f91196117c22b85a280bb032c4fe89e1164222ac2708a1d0c3a2f34666824b00aa316c38e8a1f0cee189c71a40558d761bd42f285e30caa3032003c0030746261a001c003000e0ecc1de83b7134a0afc1d283a312a207fc4c540078002000c49883a507460e5c4a8898b057e3b7400387fb0fbe21f43c487b5119e015472580d7134a35f408c814b029e0f9c257805d1e05035e76e80cb120e1124559807f046101564a88edd120e01544d283311afa047409080d70392076c09f854302ee024413d8708827f032c48389e9140a38c425c805d089e25bc00f8adc81af0cc407e890513d2281464e83e71e060c7c02e85050a8605dc7198463196233ec6c589e710761f6c5c6405d8196241c71884b9033a08e4227405592a23b7406580fd120e24144f486fb06821124057807f00ba07240e680911c6212e40ce8635089e085c11f801f047228bc4b7861d19020fec25f80550fb21d5c6638cf10d7a215a02ac3511c4e1afc19a871d0d06278a003c0030746262c1d28951072e0afc76e8001126203f45288a59000e392c27f8055134a2e3410b813f033a150c65880d7145e13e4739814f083228c45ca88d281af085c09f819d0a863a3c08c80d703922b5c2788398833b032c4838e31097229ec042844e829f39cc27a8a310abe358206bc9a51afa1f7406b413f8196241c25784b107ea075c71840d7842e2694498890513d228146e98d7d029e0c2418d830f063e1f8c011805f105e29e43af875d033a201420d81171c62150c6588a2f043e26c43a08a3101ae04fc73941178cca0ad416d405589fe0e8c4c583a512a20e5c15f8edd019603f4483844900fe045c02a88d710061ef4559823192de3c0c1f381c9029a02445d28e31097228bc08dc4e1089d045e03f80cb00ca032400e809109710156483844900fe0d0476e80cb00aa146c3848cb10cca38c404884af01a21b3c2ea8d3f0c4e10d202ac907089201fc1a08edd019601541a8821714f638c42a18177012212bc6588e3301a21b3c26585d507f2311a02ac6bf0d8a316c2658a3107f234fc3138432800f296452880030746262c1d28951072e0afc76e8001126203f448389e9140a01544d28331171a001c46b88d310061d643f3884715ca35f41ad8a25023a04840fe811b0392076c1f282310a361c246588665145e38c41178091095e3a3c4f1807f0b02045a118c90513d2281426384cd093e00b456e873d13c61e9c34182311a3a1774355411b993a0f9c0ab831f00462e42003c0fd14a22e3452c89511dba241c4828a05000e0f8c6be81c903b607343f2878f02a6046c28d87090cca38c40bb809104f7021416988cc8237008c07e84c70d7a1c7434188e714f1001e07e8a51171a29644a88edd120a27a437d8119024a047451280070a361c246588665145e38c410f850502ee38cc67d8535045e1d3442a400794b2032c26380070d7a021438f801d0abe0d2425c84a50a8638ba02ac0030746262c1d28951072e0afc76e8001126203f44838341089201fc02a88d711a6200c3ac882f00ba07240488e310cca29ec38482170127146c47c40918a863b0202ec3e702a20c24781811906f20dc41258269146219fc7278a2f04763a4202ac3a313160e944a88907072e0afc224807f03fe29645288edd01fa1bec003851b0e1232c43328a2f1c621be40bb82170452065c4b78ad50192253a003ca5911f2131c10b849b0d7a29ec38f8e310abe2d32001c00300ba077c28180fd0002001c46b88cf11aa234c3ac8a5910d2211c1948b7102ae0fb408c81df0a06340407e8a5919a20efc1e083bd07660e5c15f83a507460f7c049827b0506046c49f809112760d045bb400780060f7c1d183a5077e0f041de83b300ba077c1cb82bf0a0603f40008055107e1e243da886311360ca45b881571a16340408c8283196a1e0c003809304f624fc1a0836f06ea0de4125893b1a862f344a986691962314c097cbf90ab5001e1f5800719ba04ba13dc3b31b0a140c0ef82831a02342c1df83c1077a024c06581ff1122)) (q (ReplayFast.packedGroup 6 0xe7c01688310fa629943f488cb10ca332c673871d01b21c7c33d89970ac631543a8835b023a16a40fe81dd02d900b64be86f712c2085c28180fd11e2271c4e58cd1098e13340798d49022a126c36083f9005a274446788d511a6211c0c689d5043e34741fd85dd0e9a1d0c40f87cd0cf61e8c6668c3f054e0774190418d8c5e395a07cc0011246274c0a789610a0603f447889c7139603e4418883b0fa6232c3ac8865031a250c0ea8e2102ae16a42968023091e067402f86f3167a1d720c6c75707020d344e982170df623c44e389cb0002248c0bf808d03ae1c24325817b13aa087c117822d12fa0ec476e86650fd61fb43f88c650e861d940c685050942207c37985c3104906363e98865106e140c24683fb0b521dec0ee807882f718bc3308cb10cce31940bb817b111a063436588fb0bdd0636330866718ca05dc6588393031a0bf41c741d7842e155c2a181d303a22754116897d14f612e4042888c83a318bc2e940f98002248c4e9814f12c2140c07e8cd1098e13340798d4909361af436083f9005a274408a88d511a607440eb80f91285075e1c086fb13a623c44e3817f03a61c2432581d713aa087c11687ee83af211c10b88f1138e272c31785ef196217244be89d7058e0b1410e867f0d5a1e943a6848d103d074601683f9042e23c44e389cb0c6a1e844ea821f14ad053e10b86fb0a0603f447889cb045208844ea897d0cd2325c4eb867f03a213340a783f907021e84384894103a7155c2a18c6483a319fc30d8831107629a446587591676316c3908c710d7615ac6b8414f8442140c07e88f1138e131c0798d4909361af475689d10e3a1fac46a83b101f3075461f40598006273c02c896101f21f443ec87d70fb62994465875714ba2acc4cb83310002248c46f811913a603f408a85291286149428d850319a21bec4e389cb11760d6c4e8824b03a226bc384808d029e192c16081d713aa32cc3338c6502ee12bc719851916c6157c0e9871f100e1bcc59e41d79cb22d4c4eb41d393aa32cc3338c6502f6223400f840083a31bdc64a871d13ae19dc71b414f92fa250c37d89c713960e0438483b11dba32c433287ed13aa31943a481770de6170c7198822822b140c0a740f992c2000449189d30df6140c07e88f311e2271c1a88b8d065e1afc3628333132e26bc1bc826501b2235c467875914b22b3447c80f916c6146c4a18709031e023432580ad015e0454160818d13aa0ff472c885113ae054c1348c8a831b32cc3338e7518c9045619986fb11e2271c4be83b119621fac4ea83fd121d036662d8d8f13ad016600180011246274c4e7850301fa23c44e389cb01b201641d5839d128626bc08a83510fa21f643eb88cb0f1e1d5c52e8c7119a2053c28d85250e12192c0ce86bd031a362c0e78591097d067638e81d10e3d063635d86bd0de615ec21f8b62829f131c6a4849b0d7a274438f8c5b0abe2fcc4eb41158006273c06c834106260b04000892313a6140c07e86c3029e1f1456688f90a361c24325857b13aa32cc3338c6502ee05ec1c7839307a20a9415e82c9001e01dc08a8198829f1afc4678c4f1069036613c800106fe265c06c8c7d13ad0166000892313a6140c07e88f1138e01644d786f706660d443e887d911961e3c3ab8ccb192a326438e8c7119a2294c4eb89d10a4a13341fd8c9113a9016628180fd13960e041a0805906a21f443ec87d711961e3c3ab8a5d18e2334406b84c7099a126c35e86cf0e3a1c7c62d86830cf615ac4eb8d310b920fec4ea40d792fa1bec4e389cb0a3614a42928cb1076227543f6861d1769017643487570a06131c6a485a309362f3c4e84059868225f428180fd11e60174224894303aa14a402c88f90f12074a02ec38112fa1bec47988f1138e02bc02c81c903aa250c1d88edd019601fc3f58091121e12e400f8d0480b30e044be86fb0a0623c44e380590a3614a465883b113aa01743f54059866e0cd435f850301fa23e455c878910c6233c2b1856b02ae16a438e8059091a3432003ce1502a9000e00380031d95017607e86c5121e01641fe815710662d8a003c00315de000c0ac805d077a000c1d983c1077e035c1d389ab06821cec1ef8007190e0de46258a3906de0db45ba8119049619fc5b98e4f105e1e32003c3a71e3a001c1d38a11122227d40ef850301fa2d9c51c861d14fe016402d876b0e96243c1a887d90fae1d5c52e8cd119c9035e000892a80bb000c0ac8a810002000c49580fd0e760e9c28181df13ea284402e80d716120cc41f1814f11ae200c3ed87590fce143c5c6414f874e0cc445d8a2b01fa077c28183e302420474508891113ea053c5c68b671472362410f87410e861d34408819d147a06343fc8a650d3906363d581df193a06343b5419d8c2e316c37986f50836206c64187a9091a21842d4414f81fa077c28183e302420cc43ec87530eae21a43fe8cd109a6149444340d780021cec495805d1e3a2bdc76683a701fa0d0464383791472312c5ba867f0c2e170406b88d711a61d644178b71171617f206bc3a71472284448889f503be140c07e8c5b0d7a0a84224832501ae085c4f58a77056a192c33784551af61a9c41c8c9c81af316c35f86170cfe0d443a9814f061e333a02ec3a7122227d428180fd06363be43fc87fb0ffa232c5288a590f1631c412680078452) (ReplayFast.packedGroup 6 0xafc1a08a8115f2244c1d983bf0782305c14d845505063b846da429b9d763462141c911142200e44d58397057e2a041d280fd12263b841e083bf0cfe186c18d817b0b1a32d43b5874f1016203c42f882d09221abc44c88a5113629a446587bd14b2335c1418507093e15b42658d710b8233fa141c5351a9215c2126c61b06363574146825504990a0617082df04f70abc195424d80b61cfa10ec53d0a9a12e20e8cf1d03a22dd401c8b0883a33c745ba81d102f60e9c07e8ac1142227d4488831b072e0afc1a0867f0c36051438680a90b1a28e40ec85c10afa08a44c8864b0caa2a0423b821d03ae092c12a8e7d06da0ecc1e882b7015a2fd4057889f155a007c26f8cbb10561d2c118c491039a1dca10ec47719360d0406f889f007a00bc01a803b05be0b8415a82af198217540568ca9092e10bc27786ce831b186c0c641d195823c7438680a902f60e9c49b8a3d1472058618d867f072e0afc1a081d102c20f441b6824b03af393c5d58bcc83a307644c88a8101962ffa0e4c417085d06e628b839282c307b40b08167026e1e5a0cec3eb07de17ea0c6c2250cae0d820bdc70d096e000a0b6c46d008103b60ba8e7f1d0203b4044814f896612e2097ca891069046e258813b09e9045667c8b9280b30ce456e80590d7e396a06cc78b1ced016619d8adc8013150c32140038006273c00480590e76036407cce0f12c10366114802c80b3000449189d313b21bac53989d90ca61cec016cb6713a9009e17685fc801300b400480010006009c4d780590786035e4cb8ab312c101664a0822913aa085c110897d0cd203e40e985cb0c5a17b2013c9d30766248c4e7850301fa23c44e389cb070201644a181d50a52035c01389d5043e08bc11680d914a20d3408a40d992c2272c3c4886302a2055c2d481ab091e29e406c8ade822b140c07e8a5919a2131c26680f31c461af436083fb0e861f0440d867b0f460bac154402792c2085c1d983ab004e37c206cc3c902d9009e0e8862f075625f40c68281185a11ac01340d7842e23cc114822113aa25f43348cb10c5a030c2f98349080a04ba02cc38113a60ecc37d8923139e140c07e88f1138e272c0bf8d8501ae258402c808d13aa075c446821f045e08b4384897d0cca19b40ff808518ca265c282817701220cc41e583c9071e07243668e8f037207e4057876b17221e4c3a0815102de12843b6878881af23cc114822101f227544be81d30196046a02ec66d18c900b600189cf0002274c01685291286146c00483b300ba258406c89d5029e1bec49180fd13a636140468709111a192c08a87d714ba39644eb862900d6035c4cb8b7913a2107c7398433153200f473f40d78682035a08ac351171a0cbc4cb80d7871a3ae40ff837904ca0af202ec003139e274c016851d0a4a002400089230a0603f44e5805d13aa187464084bb01ae26bc37b8333078a0f1c1a887d10fb2229c3c787570b8631c469840d78002248c4e985030c3a32041fe851d0a4a146c1d980fd11e2271c4e583810e120a6c32587890f6a226c4678c711a0604543eb8a5d01ae339418987ab1a2638a208ac351171a1afc48783cd0cf6206a02ec003139e00044e9802d0a52250c28d80090df62c5c65989d30766000449180fd0e1232c43338c6502ee0e3c1c886cb065e1b341a0834717960d4474789970abe2de41e583c90bce274439389d6805b000c004800113a6273c49180fd0a0623e43c4802d12c204544a181d502a204643198ea300ba265c3ec8b8c822b0ecc08a814f935e0f0c5598996822b248c06c89d502fe03f428188f910fa1bec47889c707023614046888d003e045441d88370fb629741a88b8d065e243c4cb87eb06f20db41d882691d06275a08ac503099a35241fc89d10c6601ac2198419083e26c44eb40d980b226bc1ce897d047632c40e881d280b318bc37d8d85011a22343ce823d03a605ec384402d939e248c07e89d30a0623e44318789076609e402c89d5005a250c4a081d502a2168c08c856713a22b041bf8ed51a85016607e850311f21e2463888cf1136218c3da88f1138e272c30e8c8107fa0fec6818059107620dc3ed8a5d06a2334c361890f0af61a6c40d40598a0603f447889c71396334456984c71a921f643eb849b13a229746728c3f039e1daa016c9cf124603f41d986fb00b226bc199839d06a225f43ec86690eae13341fc8b17005a074a02cc92301fa361406c883b0fb60d445c6832f132e0e341c781ff02ee01640e98c650cce1c2202cc8f30cc2016415c80c3007e292a06cc279099a0fe402c81d30e12199c6328177071e2b041a0837e80b31984016c5cb1b65002600189d3000201644e78923069a00b428d80f912c204544d786f7073a25f465889d5043e08bc06c88cf14b2258437b821f045e03644678acd11ae1f9c469851d0a4a140c47889c7139634740a7874d001234e464187af0f8e19ec3d284bb054e178430b825d15be236c0b6c379132d053e19f85d90695036628180fd11e2271c4e5871d01b21c7c33d89970b22320c1f1811d0e9904564e9802d0a52250c28e85250a360d3410b86fb11e2271c4e583810e1202340bd89d5043e08bc11683b10fd61fb43a1874909421bcc2e1867b162103e611482211be22752016c34d13a60004491850311e2271c4e5814f12c203e44d786f7073a))) (q (q (ReplayFast.packedGroup 6 0x2252148cbd70e1103b6076828f8aa60a2e2a084b88093012402385fe8507191c10985d484fb146c6a4426f81d63c1a10ec011003634120d4c8cb14ca1a0c1298d6c834b232c53281a9034a20d41ae403594f600d410e424d893a093203ec44500f906e631681b8831b0c4c0c6426d847a1dfa01cc6d10071075e36c81d6849b1adc695407d813a01f2033c6eb00cd08c630b8360844f01242b7421d888e1da2108c6d10f5107b61f78d3883cb185c74441db800a0f8a0ebc619187507063158b7c81571b44055419f809231ea0c7c341031d05ee3168be682e3150c658414d800a237a0a5c00511b504f6026813d015904c60ed831f07cd045662d85c11b9d019e37986f50d7a0452019c171033e00cc033862f02f607041d38a3d1b1e26ac57c8a8115de08ec2418c9707f211b43318d190a7a09f41de80fd02f616345158131029605320cfc17b00ce2da40cf41cd86fa1ba20cfc19f00ce00cc317817b074e2be45408aef04761c0c0dcc913037219ac3318d18833f070401980670c5e05ec2fa842101fa16347808ab31d6e0ef41d3819f0262316a0e0c03303820df449541c19582019a0dcc5f30186101425c419f91ae1d6409284ff029638240a9414b8296233a033c06702e305ec019814f8c6636aa099c63f0ba904c619883bd0266360206ece051361019e5778f13006605ec03383a701ba04c451e86291b1e26ac198814f170a31f40b8819f1b021c8451588d70fce1a720cfc17b0b1a1c342af81331456107c6288a130c0e0a3c1488c8f0c7a191416d8af882e319dc3878d811456107c6288e370b5a07020a7c331006618a40a688d70fce2b9434e8a2a829b0cc407e817b0b1a1c7438f86770cf6157c6288a2b093a13fc57283a50fbe2964663413794a22964711413181ba03f44fa8911006619fc55989ab066204c409b8d810e42235c46987db0fce20bc1a88d8906ba26c410f811d1b1904de37a86f30d7a0cc42e086170cfe03f450889f502f616342af8133145604dc3e8883110de22641a8814d074a19542ef8b3d1a36132a0a6c5e10d561aa41fd831f1a6504de53287a902e20d72099c33101fa13fc57283a50fbe29643ca41318662170462d88d7119e234c3f387c7105e0d74572849b136204647008a2a81bb00cc1de8ab31355019e019806706fa2bf2033c03302f60e9c49b8d83147a07644c88a8105ae2ffc0f8816700ce053444f403382f600cc047c739074a0e8c52f403381ba0e9c4ba808f028a00cc1d18991026218842e48ac106fe2a04577834102662bcc2f782d10cd6198c68c81b90d9d04ce16a8405081a227c0a786ce826303f41d189910636244c50889f5122205ec51c861d072e0afc5408137174a348c029805b026204cc4d58331171e259456e41378452187407e831b0f661ed43db88cb14a22b3471383510d7e1b0c19a871d04561d0c3418e77039a349a099c497089100ce04783a712ea03741d983b7077a0afc4d5834100662be45408c171c5a0a6a019c3b7057e0ef44d58341076603f418d891302f628e430e862715f22a041f082d5182e0a6c249813100a629fc27f8a2b1a9a107c2218033085904c63138435197a107c1fc8a2b09fe3202096c24f0e85023e1d38975063628444fa891101ba05ec49b8133074a2be45408aef03e20b545ff81371356023c51c86210b9235542fc860d0cee067c08c88df025a192c64b823f113e361c098830517e9067e16a8bff02be067c11f889f06920b3a0cfc5c90c4210942f7412d85aa07c43f187e1108e234435687210916157c2db8315043a227a047c331063605ec2c681e503ae1954326808f0dea207c0968bcd174a093c029815f0232237c3ef8a51171e109c5e2412d86621ecc3da8a6514a2236c5c78427049e2f12047c17b0b1a075c32a831b07ce08a430e8331033e023c5808ba50f661ed453288cb14a22b3446d88df0e3e2e3c2138bef049e03d445387471a721e142b6812c83cb1fe43fe8a650f6e237c6058ba483af08a430e831b07ce075c0cf86bb0bc621bc53288db181e237a0cfc33118be0794675819f0cb5075e18d83e70c3a2c0405e83a9174904de16a8bff03e2244c1bd8ee902ce087444f8061089104ce48983b3076e0ef415f89ab06f60d041b6836f04de09b409b813303da227c056806102ce0e94085895683a30fa41f785e0829b05d410e819481bb05ec2c681d1074e25d448889f51422244c51e831b0072186c33f89ab06f60e5c49b82bf01fa2be41d28a810506075c22480af04221aec35e814d04aa03740e683e70ee61ffc22d8dbc829b17f4442887d10061ef452c83e70516053467d40dd8636186c10886bd0d7e10e407e867f0ed61d3c3a5879310be05bc1188351044e086475680dd08c2116422e86ab1542226c2b8814b94b22b1a06ec0fd0cfe09342b8812b0e42235c46780dd14b2052c6a7424d9a922c0c06e883a84631f443ec88cb0eae1c843ca84ff0ae1084633f8c5b1b82234c22d821083af0e8c33f861b063605ec2c6824d0d761bcc37a8449167a20640578827111e075c12a82310ed5075e30d81d70bfa197c43d424d874619fc30d831b02f6163462d8dc111ae234c40187bd108e0f9c35781cd03b60934114822704320d3441488490e82197c2508ea085070e9c0e88975147a00e44d5891113ea28441bd8937072e) (ReplayFast.packedGroup 6 0x4c602a8eb68257140409f40c187360e8c2aa898902560304097c08d0e2d04ae2aa84ab1dba1d8c38440c19dae0a9c009888a803b1c240468edd0cca00743c88e30811f1c345d683bd074e28ac021c1250a02010a03bc3a7147901663868055175a00cc0548145134228641de81250652016416b8e4b0ace04ba02cc14f00710156559803981520514386808f052601540ec8ddd0832107c01c896f12ba0ef402c837f158101660ef897312c623844b389711dca26c4108887f0ff222644688131193a35ec2468655165d00e602a80a9028a023c149870d03b2377420f8419025600e41bf8ac10dca108c6f585550e2e077c02c83bd13990166772870d13ba0c6c6e387f90ffa1ffc4008a65119608443db884713e224344d48a371a4606a402c80af00b6030459b82f316fe01dc325898f042e0a020ecc29300aa023c386825f05260154254808f025602a40a2870d03b218b45b3871505a63a642a8853f0aaa1c046d88af51c7e251a0ecc0a9011e04ac02a8293028a1c3438b84a9183a0d0436781d90aaa394c38482a70c7e032c33941d9868207642ea8017001e084c08987910c1507661a084510c8e182c1c980e116410156054814503b20dfc63e812b052602a40a281d9011e0adc25b842100ea015438686fb077a3acc4d48229074a09fc384831b0c9608c20ecc2bb12be02a4095829303b2238c0a283a3074a256c49d85550c4e1b9416a80cb0e120d941a682a685770a4c0ec8b850c4e04ac15d85d708122bcc38086670cd2290c25583a30d8d0aee054834b03be0bfc0ec85f50636371c3fc88010492232c434833906c227b451385010ace383458a845f083a1bcc15d436185fe0d2c054831b1b8e1fe44658339100221a43ff88470492077c0ec85f50c3a33341b085010ace383458a8cd908be0aec20e43618c3a0d2c095829305fe02a418d8dc70ffa1edc3fd8acd14a207640a2839707360afc1148bcd0aaa0b54384824b18620d363648a6286970a4c0ec86270dca2e14047812b0152051448382e30aaa0e5c15f82d50e1222a41b28d3718ae1b2415342ff81520a4c09581d9028a0ecc1db82bf05aa0d041c7814106ea013c2a5838d07460e9449e897b0e262dec3678a9f01c20fda0ecc08f02560a4c0548145084201d417f805511c625c44b981d912b60e9449d895f0aaa032c38482a71dba199462040559dca12dc1a5800501520c6c6e387f90ff61ff43ff824911962b343db884706720d342808b3b162a3b8c6708a370de6348c02a434d867227945148a2718b608a46918ccd00a90d2e7818a31145e15f432583a5151e254217fc0a9028a0ecc1db82bf06820e3c0a08d4285771bd46b942b78e1a2eb44b7896d12ba14042b38dae80eb18b403a4039946200e44d242938006023e047812b81520514386812b074e244c0028033144212a41498ba706fe2bbc1d28af715020d340658ed706ce0bfc44f4293874e00140198a21015225d40958145067e0a4c51c82bb147a0c6c1068991056e2bba17fc109175d0b2620f8aed09e60e6454c81c31baa39fa149c4a9183a189c5c2841f15da0bfc1648293027637ea19fc4a90c5a2b045b384090e2a1d6c1bf84db0b5616c408d833b886e00bc089412b8e1a0cfc1a583a715ee0cfc51989750152000c5158397057e2a041d2856703be244c19d8a3d069a0ecc095434d8196305c31b8e8d054d01d62048433085a033403a8031005e358a1a5c73b17090cfe0548145067e0dfc63e83a705750cfe19483a715de0adc57b42ff886610b406680750b620bfa194c3a706510cee3868bad146625d45158a3d1356140412b83bd024a11941ac42d78e1a0b5a19bc73b0dbd0ca63868a21076a00ca15dc975057628f2188c617022904be2328ae5025e36b2179c311044a2dfa171c3a512a1000e002870d00050b5e392803314350b560ff83410aaa0e3c384838d02823ae46bf837485a712a460e8aa71506327c09d850d1bd62a7c1f88d691c050b3e2e385fa859312a45418dfd0dbd0b1e0028002827f001409f41558e2e0e944ab854912262bdc0aa80cb057a12b444f811104720214163819a856f0adc54042a7854e136215bc5491226055406583d307a20af415b80ad095a01fc44f82c58222066a0aac6370589007608481110039036606c8154858f066456a8c26858b032c15ec54915560a9e26b8a9f02120fc2102c00500663b2a0dbc03f07e102a60db80a90d6602a415381b7057a0014386800116d2001438680010c5a10241d38a3d157617245a38af3058a14e42a285b11a3210dc331863d00620904102860c858b36e454042bd836e02a4002870d00022da40db80a9074e25d422582bb807226aa054c1b7015200143868001074e023c51c40a9836e2b840db82a7074e0014386800101520af415d80050e1a00041cb82bf011e2bdc540810d0a922aac58c86a2857b0014386800114de0dec39c8c7d147905862558ca6815306dc1d380a9000a1c3400081610577023c4ba416184520c6c01c82311356192c6db40a9800a1c340008a6f06f602a439c816112e90a9e0db800500661c3400083a7011e2882151c00500010a865e88720836f0e9c0db8936853b19842e58670836f0014019892d05420e5c490808f000a00cc49683a3074a247448c80cb053a06da150c555074a246214ec1090222)) (q (ReplayFast.packedGroup 6 0x2be439983a31552261a031c22f1c3100260018063072e27141d18993074a256453080fd001222bc51a8edd03be140c0488a3b00ca08a418d890907ce192c3fd80930e110196031800300ca26b4559897680cb018c0018a61074a25641d18993072e271476e8091147622bc51a850303be03f44fc891500120cc40ed8065023a048405483e70ff61ff44008a5114b21e2c4348b8d084e33440ab821f0e861cf442c875d0ae6385402f40a980c6000c53083a512b222bc51a850301fa077c00481db0242019419883a313260e5c4e28edd012228ec4fc8a15122a0c7c187812f01321f0c154821f0402060c1a84091819605c427084b910d5020e0cc80c50329018e0318733028a0e5c15f8155026d019609281da80c7002425b814515de2be41d283a71226255c07e8063010628ac27f809106820f542248ebb071e305c6c3814104de34640328e971a8636ec24a84070c0618242184091828a26ac05481251466077c0ed4083922602441a083d500ae112475d8c171b0e34640328495080e020a048c9ab06620242031caf915de0e944ab80cb01fa00144898009028a036451981df0a06018c4d581db0232049451586331c1e316409f8239010a01ac0508277053e0c241928ef9015a29343fc858302e6071c5328bd50e1504fe0658d87113e1ca425884f480c7244c1c0834107aa11240c78ebb182e361c1c780631a3104be0ef850301fa00240ed811d02420cc4187813f0e962e342138e1881b3051409780a8812325d418d89ab001212dc0a280911466077c28183e71b4a1fe43fe8a3d14ca1e2c5c2862718b2107c08c8a9916e203641ac835d01de014c1258e7f08662d5428d8b9b1591062e37f86bb0af5060e4b2814a82db150c1b9415587aa055205cc525017104de7078c3681830514054c7371c260304371409192ea1cdc4d581451bfe10646a58a3918ea2d442dc8c7680130e941f083df001213fc24e8003074e02a452089f9142a24541d98959115e28d400280fd07460e5c4c989c5185a07fc6c2886b135a1384092833116f228ec5b98ca306a21e243c68a59026e211c6a78b630b1e1774358400982da02a40018a2d074e290450a8915076605140c1870101fa280c39c83a507460e5c67989591326271461686650cda36140ff886b1d2626b400f80850a0a00240bb809107720eec1988581072207e415280af0e961dac3c9816f0316087c5c687d10fb22c2c3c7835516e5062e00189f9142a24543a18b910cea1e1c5b941838152000c51683a714820ecc0a283a507460e5c3848959132627142a785570a863a4c60b82b507220e3454c88710d9a13d20b6c00301520e9c4df8a4081531c5c1d980a902da1ccc0aac34102a905b605481451b362bfc060c63306fd02a600183a713ea284448880fd000a0ecc0b680c1065e1b341ef83e115022bbc57b8341135602a424e812502a2328c3c4878d0abe294452c88470e5e1cc45c68d49140619dc10b851b0b1e1ab47478e23037228e2054c3a701822bbc1a089ab07722a041d98af71b0e007c1f083df065e05b407e8145015209e41bf81830f1229445c78ac11471060e13c89f5142203f40a88c6f06aa08643dc8c7d15823b92054c3a701822bbc54083b315ee361c1a089ab145602a41dd83b9003e0f84366832f02da284407e818306a21f643c7886902a2055c08c8a79179e38520c1caef15ee2a041d383b31b0e02144ba82390142000c0608341135628ac05483bb0772007c1cb83a507c21b340b6891301fa060c3c387890f1629644328cd100d618cc0c580af091e02b42d4858302e6146c27a81b5032d062e00f89f5142224443b5874f0e961e4c42f816f0ae619d42d387430916087c21b840d1471060e5158a11122605440ab811914f202bc74340c1874e244c1d98a8115de2bdc75d838d071e361c15a82af02e6021468c80ad00ca1254203807d0082062c0c180c116bd020e623842f0d2a2b9c6a140638106060c031416d8a0613fc054413f83be1f6443487570f1e1f4407e8003063604fa0b0c48f0b510556396870718423b44382863d08a605520acc49f098d055600c821c829f18741128286815328ac0548a32827f1dbc42d8cd102ae33dc2b985a714f2009426486bd0d8206ea041c08306f20dac47a846911fd018e03f806306f20dac11c816d16b904be1bc812e82630684215412f8c661b9a060c2cd01a902a639b8b24811f0ab458540598332065403f870a80ab3a0404484b880730d6c1ae825b04b22e4200ec5011529000e0548145007218cc00e800309521b7c02a80590e2a3a642a8853f0aaa1c045a08af480b3007405481450072000c559870d00aa053c6ee841f08321bec2548c1d00b20e5c1d282bf011e03044a9408f8df612a460e808f12aa03062aa808d054d023e1de89b10cfe221443f87e711a20a846be4059807200740018ab300aa1bec2548c1d072e0afc1d2893f011a12dc49f827f054d015601c80550e1a18cc19b40558072007400184a9183a0e9c1d28957025e0af2001c0390c6608146d58002803b01640478da10df600e43868055175a02a409883bd003a010c060401d8df60b8c2aa83a313160e5c00e82be8263016404786fb0072015447589cd074615544bc8397057e02343848edd054e19940b0408f815200e402a80590262023c0ac83a702a9) (q (ReplayFast.packedGroup 6 0x99c03b426384c601da1a6c41f00ed0d2e3498076868b1a3403b433f8d1e01da19dc5d100ed09a613480768673181403b43378c5601da194c62700ed0c7e3118076861f17d445042738bea09ca17fc5f50d290bce309807685af184403b42d58c1a01da169c60f00ed0b462fa8698859f17d42ea42cd8b9e01da13ac5c900ed05962fa8420814717d413a404d8146026c025804d15f60592163c37d002a004c005888d000621ac72f8ecc857b005400580130006019443542ad81360144025800b1161077600a800b00262234001886b1da63b320acc52302b1061e0c38390800f077400342a581f63622027c0150016004c446804f070226ca149c051009a2a9a027c8eb014a028c04d804f002a002c026801317a63a5c48b82238006223203bc9d700ee0a945188223131e000c51f87351da605e4149870482f311440bc42a596ea0af41528934830b114430586cb0c92061434c8391014e2d22152c2a50b1a001415687051da20b1c4eb8e11074a150c4aa42c793ae2dd41d18665131d062e463887703150b163ab8b92857b3c9c51e82a513ae00241d28a1f0aaa2552152cb75054a1c1a15dc00515fe000215bc74b155e018c66942ad8e660002155c28b0e0d0a964eb80030e6628fa151c14315e10a86377851f0dfd0a4e3328e1085230214162428b8e722cac00042238746275a110c3ad13b108562c680050582053c57b80010e661b5c4cb8d650429053e32b861d0626248c00282c111e2271c1458cab10de21e443988cb0fb61ef444e8e27073a053c11189af04421afc19a83310e821eac1488af713b6265c63381548523195c30e818d19920f32110c6570c3a0a2c65588790f7a053c125822112460c4c3ed8873113a0b0457b835101de037c07e8b2b139e276c0c686ab160e0aac4eb428b8b1a195c30e892304420b043618af705221f44437828b06a217a40ff80ef01be1dda148c2490b82275c2df86570c3a0c4c14887d70eaa211c0a7824b07090a462e085c50d821b0c4918221000a23c44e3835101de03ec06f80fd1656273c4ed8b1913a214042b3811e8517248c11087d1075a0d444ec80df1655047e27484e7023e16ea140caef15ee032c64980cb033606540428175111909fe00284af09e62d142bf800084ef047c2fb4023824a03f41988005106220ec53287db0eb23bec1af835102a6054409882ed1c16008c05a8a7884df12c409a84f684d705dc0cc8059010a249a104ce3d041206da12fc40b080638aa12dc05d12f9091e229801b002200641f883f509ad090e3698249119609aa120c68104aa1802119c62d04661b242e58c3d148508ce2048b3315c6198401d8c3d09b9089637b8d34843b0dec09c8b0e843319ac3318c6484230884143420b8e721ccc0ff42078b1a1cec5b3420581ee369a02ec66500b9080600285c10c3239ec65741a98352250a0ffc2c713b507ee070838e808723cc76b84a90c6e27441d9804283eb35144cb41db8dda194437f41d98ace13b20bcc1791b3e39220e3c679059d05e62bb8c4c820f032c0608111111903960018a23001224e206fc0fd01ee273c2aa8942807705e43168179007608242e68b3303b21984684403b81be25f401d888d02120eac4a140df82f2076c01d823b046e223406f80e5020e038c1bf807514862d9c0e38421067e046c28681f50ce2172c632855113b21cec1d087291a8626ba0fac66b0cc600620e3c5c90d9d05e601d817903ea091a0bcc21703b627540e3837d124609e400280ef11e2272c0fd823312fa0de44cb8331171a1f443ec87d714ca1e3c52e8e8313ae05e45c2841f13a2049477d835f05da09743d781ff0a02054409881dd013107fe5898af683eb07d40e341db95be076a0fac03b0466223407080e302122a044a0839305a21c2429f85511165076e01d88f3038e076c0fa85550a7e15444a1894118ca0eac4be8d9903f303840718e9a83eb32cc658870912fa0904333839d0756081c1048c65135e29544a140ab8aaa1354055894283b7071c0ecc03b15022bdc08482371119071e01d8243048a38f4103820b0412071c06586cf150e13441488aee838f1b3c54384d10c160a444d783a113b1053e189814e83731c6c39082e71b6906d608881a982122232055c9d30e1a0a8c49181d510da146c00e89d109a2146c0bf888510da274c386814503aa06a405585a50abe2a0c27a8419083e037c4eb89b113aa18b45b3873b0e0236c408940ab93a2235c44289d31396271c2458593091a02ac5c28b6713ae27542ed8cd681571c3439d87010aa214fc63281b50c66189c316896113ae275405589b1132e106464f41b5885a106420f89d7136227542e58b328353134428d888510da274c2d485a30916157c54184f50832107c06f89d713622754316833a818304240604183800625f209fc3d5026f290400189d8820307d400040938e621cdc2c2406580ca024c08087330e0a1c1c33283a50875040600487331e3203b676e8b970e09024e78e8ab315de024c54040c1869203b2054c5411d49024e0548065019603040808633026e08e40428092826f032c09f84ad07ea0fcc09b413f8196136c26c846b05160fcc1f881378096026c458412f810a01044e482b505b104060888109074e227a06cc663020103161a28c3481530024763409380d63c22032cd750012) (ReplayFast.packedGroup 6 0x7b20f1c01703c5093600b824c882f005c3e44411802e35ea204c0171bc1100e00b8c028803005c58143f7802e35c20f3c01703cd0fd600b8adc87e3005c67243ef802e20621f6c017103d0fae00b874e878f005c3b54099802e02621e2c01710350f0e00b874a876f005c602439d802e2e421c1c01714f10dc613483b6865729bc4cb411382fe044a05dc7bd0eb2016c0a98157023202ec5c4837085eb30a415982f505be01fc1954343923a00244be4311869a13ca16ec0c70e0d00e636c80388317194c0c541a58daa0692120c61b0481076636981d8844b1b5411242cb8b1a1cea15dc58d0ab90a762c6855884c3163424c42478b1a161a122c58d0b0907ae2c68588806707ac01942158aea00ca103c53d0065080629d803283ff16c401941f58b6600ca0f9c497006507c62d78032839b16b401941b58af200ca0c4c5ab006505ee2a6803282e3124c01941338a9200ca08ac1f10065041e0f9803281c3153c01940c78a8e00ca060c739006502ae39b803281170d3416940179396005c1d38a10802f272c0018a15002e1ccc1b240019cbe1b8439c8000802f005c1d389ca802f284400b87390dbe1ce4240847d0c6618b404540179422120423e80171c1e2d9c045c96714122a1410040438c66073415d40178e660002005ca8f1dba0b2a000c0050002005c072800300860e9c1d18397074a298473382bf12b22a3c2aa8edd019603043328e9310d6044400540778196088c149405d853a01743808667148612ac123405d853a1024316817b1cd22a3c2a8853f15e9010e00b80050002039400183a512b22aa453040178066005c021820713a9010e4ed801713b21bac39d800511e2194c02e861d0742010c1a98365109a19fc4378873119622741e64043802e0014000803313b60174540814f12fa2bbc06581ff018222344918043132d017600b873b01f100de0da8dc31119005e37d803303fe005c1ce83ab057e250c2aa823313aa08544b0808d036a0a4c26e84ad006b102c44640178066276c0ff89c711e20014000892312fa005c2aa8035057e1bdc01b850502e212ac54789d50c96135c14983f900ba1b3c1a1899703ea0f0c4e8831100ed017637b85bf067619fc30b81150bc20e0c1e383c510de21cc44e8260806f07fc12d8a8e806b155408387090016017200bc97d03fe00140008941006a19a402e853f09562a7c3c881790226005c71780e107260e3c15781c507ba16241b581330d9d00d60ff87090aa214fc61e88b3046600d408b82dd006e022c04f809d01560d241a3888c81570ab41c68189048900d60ff8033000a00044ed823313aa1c2429f8551116630f428d89231286075407b8035018e1f643ed8869015600744e884a909b6128c205810f0692266c5908e9b05ee144a063c351171a0cbc4cb82ad071a182c02b83d3001a0e640278245018e29ea01ac8b3042e08a453d8961018e11bc0458035001a136c366860a802f005c0078112806700cc4e943e78cee0f32019c3a700650e661928323009d020e1a6839880eb020c03a819487cb0ad433182de87c705cc02743a98c622d6a171c46b08ce10da163c33b150e0ab2032c27900c909be1a6826e842321f44d8416d86260842019c00514660b1c50d816d162600cc501416d858e286c519800513a600cc51a83a905c6262c76e8b2b02da1c121d4c3a313a50b1e163800313a50cb64b4887c858f28cc50182c68593095c5a88ab71ab90b1e5548951074a274a15ecc1b06dd02de12b8331000a0d7c5fd81ab107a21d417380b70ec10ab600b82b10196182a135c2c10659002e005826a84bf002c12f420980160822153c00b0d6906de00581b680b3002c02c429380160a9a111c00b0c6d030e00580c283bb002c77741c9801635a20bcc00b124d043e00583f081a7002c1fb40ad80161132052c00b07e9026e0058a4c80eb002c385405180161122027c00b0159013613a831f0bdd012e208858a802b15ac67585a28027002c00488ab074e227c0a283f507e2000c4358b2b0aaa044c26d400b809618cc0258279002a002c009888d058e0af444a404b802a004c005822301a600540058013009e0a4c44586db10ba02940ee809b00a2012c026889500ea0494440817906ca095c2e08619093210bc1fc83310452043c1af417980160054009805101a6013403a8881014a013c42e886b0e66223444f82ad0636194c6c98328809b034c052804d02f21b7415641798026002c00a80a5111a21740ee804f01360144025836516ce22041d484990b8208a4217812707f21eb2069c09b014a0774028804b00160ab424c862d0391029600a800b0026029413c888d057a000c44a886b0e6e2c32052c00b002a004c446800310d61cdc1b2800b002a004c446800310d61cdc42e8b671102013c0ee80a501360c6c19582c9113e05e42298d65109e09141148331022e034c08142c98636372402741798bea05e20c2c5f503090a0e2fa828280ef0b2403b41338bea04ca136c5f504d90f862fa8c9a85f717d417d43c18bea350a1dfcdd700ed0ede31280768383070403b43b58e4e01da1d8cc5700ed0ea62fa8ee487372a7403b4385952601da074c0e900ed0dce62e807686df31f403b436d9aaa01da1b5cd4d00ed0d9e629807686cb2e1403b436196a601da1aecb5500ed0d66576807684cf))))) (q (q (q (ReplayFast.packedGroup 6 0x19624f815512ae01946cd41558df62a02032c943000625640328733150101961b2815516ce254c0328a811276250c18d837b089e24fa0aac49f099a2a04399815512811336032837e893f2564001894280cb2b7c1be891912860194001895886ef02ac37141ad991a356427481ad033d048e088810906ed02b60bb833b0196048c0564021926e0024510401b8c320082009c01b002511863838ed11d16080463240198c5a2d6a009c0190022004c44a42f785fa0bdc16c4075892e223202ac07500a90b0624f85ec8273118409c421b843604e201bc2c1006d1116222813886770cec09c40b3816604e2159c2b30271132656881388887110c09c405580aa04e2025c04b02710f961f2813885eb0bd409c42c7858e04e2156c2ad0271002e005813887330e6409c44c7982a04e21cdc39b02710a46148813883f307e409c4219843204e2097c12f027102860508138851f0a3c09c40d981b204e2048c0910271016602c8138897f3a6c09c44b9958604e225acedd0271045e08b813889671a2409c4315862a04e2253c2c115f1048e0918138894b2fd409c44a3897204e2181c303027112861608af683bb077409c447388e604e2065c0cb0271104e2098138893f2edc09c44998b6a04e224bcc2d027101f603e8138864f0b0419344939cf204e2244cd870271121645981388907305c09c4481977a04e223fca7b0271015e02b813880a3014409c407f80fe04e2191c32302710ad615a813888fb199409c447b8cc604e2042c08502710ac6158813885bf0b7c09c4089811204e223bc66b027111d6336813885c30b8409c446f8cd204e211cc239027108fe11f8138864b0c9409c44698a8601d2196c32d1ca90abe157813885df0bbc178814a85b30b6409c4077827204cc03b402184ae075c11488850fb61f9c3de8b8f0042005a189c3131ba10fde28d8160818f031c38442e98d620ba435442418c3619fc247848d0ace15ac1fb85c718e62ce41204465824a13fc0a944639476000c4ea4461822a2bbc14080cb040e05ec25c888c88bf12740928ae509fe2b6211bc237027110c63a1802a83c70d34194835903c60b4a20ec6d91c0d0ce62e0882119ad08ee11d8138838b194c0e242e388d60b8c19c842e878f15a478643bb8a5619621a1c09b0e610cf62f8813885870fe42548ea8849b149c37f42238a4e312210dc2231dad08361eb838c839f204c1e141bb8dfe1bbc10d41a589fa1312090c5c107f6093206bc3bb078502fe2b18dee804f0bc40134033806610c201bc9cf027200dc0e788f1138e248c1b78d9b0466276c4ea8aa90182063405f80d6806f04e455485551656276c0f389d5138e23c400286fb0516030436e8923029e25847518997017e06944e88d45025626bc1d9808d1b0a00da05fc0050cfe083474185c103ca185c18b830b058621bc43c8873091a29a44658121113a26c40dc841d0376158405f41cf939e073c0f0c04312c1073e09c86e318ce3454119836f041a275205fc67f0836205440981cf165e1aac05f848d07d60f2c20841cf8c9e197459c8def078906fe5328bcd067a008418e80628363163c3544121839e0f2c09041a58952020c3c88342811f14540df824480c729941988441029606ac1e383c30f7e1d04031808e82c307840b04121824206942b581b0876f2b5c0858178851306ac1db402b8dda1bbc1e24021804200ac144433d867a207222cc6ab08b21aa21a1c4a9068511761e6845b8d561aa41738459817e105a19bc3a10799098e19b826286870d341ac83431505115e16686ce827304e457b442584ae21345358e548687070c12343018a06008c4e141c58dd622fc6ce418384ae110209cc139028a1bec0e2897d0686261c1d28aa9127904e64be81390602071209cc45712f2247409c895b12fa2bdc0c1899316563b4c38283a5127a150c45a863d0cc2368c5f083b30849115e537891c88a70d94227ca851b25113629f8b4286031bec57c41c58306399a09cc63306fa04e472f844c82732be44be41018272387c2548de309ea38fc5b68b5702020c040e28796889b060c4c940db81b604942534215842a146220ac0ab14dd0ea62868244807b00f40e4427b895a0292025c415010a010405483e5002219ac0258b8316ba033413d433b820a361404d83d707b207bc5fa42638676098c04541e38496046422040bd817a078c2d141fb81c607ea11ec23d075102f605e85a286ab092c1aa8dd905ad08ae13a85ec817b02f42d040b582a202d40a9421b83b6086c37f86bb0bc208ac1fd841e8893140c29380fd14e61afc31c8b92858b140c29380fd0452194c0c582c514e5111663384439d2a390c3834441800a2e7a21fc33110ea302c1af443b8a863912080cbdd0272040450344398216041443544378262100a218c107009d10ae0da872e853f01c414f4429865210da076c9cf0006288c7658733139e3b2c1d183a5130e03b44a6407582ee01d2188c4a906210b6e1ff880b0789017e404805e85670acc33282da884b0cc416483648843030436f41e783ce08cc4e741e783ce108433483ab12f9079e25b820b0842198421240b5816a079a212c94303a61c1a210c233016f082c3824017802e02da15bc017056d008e00b80228373005c0dc441f802e1f5201cc0170071019e00b8066883b005c6da41ed802e) (ReplayFast.packedGroup 6 0x42047c115054e07bc04b809b0682129c1578391028a2c2478e8091074e2444051808f068619dc00d834a814708a4051834b0d960ed2051c61d0d9a0cbc09382570b8210743d9409780060022046c0850141020604686cb010211440f7811503d2002c1a183b50489025604d8d5e81233c4c4ea408d854e07bc04680090136357c39982a7057207bc04680090136020436586490c960d1c1a08091012a09ac04280a10146025c18389d512c20c246c940a18472028204bc0a3060e0c241d38a391b2625d204ac26d08f6028c193830681230d04584408d8e1a002a040c2a70d22002a03bc6910685015615784dd071a06dc17b4047851e0152013c0c106c9002e00584b70012000c03b820b004e0d92022c0450e0d009e03b8027018200243688003008e1c1c024c0e107560192023c0c105560116382820104b5009e004867f008a185c2e086d100ee002c25b8003004e1bcc37a820b150a011c155851b009208a4117821f010221f4534887f14b22b3444c88d103a2178459786ab07f6123c1f787cb0642025404b841f0372164c4444081808a0024001800b096e01dc105867f0101012633f86170b821b4472c823110de21dc4398a69119621a444e80491362067470d8b2f18aa123c246856b08220fbc0d088110b4613f420d40478cfe185c3688e83065a30940f2886f008e0c2c18b848d049229a446589b1033a089c1f78c55082220440d5841b09fa1c8a013c67f0006009c469882f096e082c040c6e306560df40eb8960804f000c4788003096e082c542867f0da21c6c2b5871d1aae009c6578080804f185c2e086d110de21cc534889d1362009c597841b091e073a040c67f0c2e17047418e5903a21784117821f0102226422d40818c2e17043688a691362048420d88a7160a204203bc04500160024001800500c604dc3758653049a22f446188c514d2232c439884700ee170430b867f1d0621340248cd718b62cbc355856b004e123c20b407780c60b2c1b240638012000c4ec8009008a018c03b8003150204546c8813880ef194c375800500060dec1be899712c20ebc30e842500ca2bbc08a8139010a0a04006810b136a146c103817b0dfe319445e88c9059a29943de843f065201a4125815f0116050a031c3ad026d017608a8064808b118c5b380090006079c16589d9075e088403283150271002e031800b008a002400189d90466118a022c06300160024022800306ca276401bc00500ee00dc02e4077800a25042aa828a80bb017415585550556154429f8c3d090a115c256860a80bb1b341a4834706c5011600480030016051402e8063008a09e400289d9132e0dec0808a6f13a203040c68077135e0d0415585550aa214fc3808c3d090a0ab425f818501ce0f8203bc567000a1bdc19983390936058c1cf8064808b1704198867f1ace011400d405d8016002400181e113b1002e37d80090006002c4e7815502660454140402d95de00cc540400b80ba018c1b280090006002c01640638012000c4e7405d8df60b2a01fc0cd04c1002e33f86d10dd6194c2e086170016178443788731196230c44e871b03621bfa005c6170b82194c33f86d10dd60fe41f4800b0dfe394445e88c5118e391c0238a691196211c43481c5002a17ec38d8c5b017e1aa4558841b0b2e204c0d7400b8a3614bc26e810d00c90026530800913b60e8c005804312ee18740488a3a8017185400089db0df602041a980e500160dfa004c03f0012288c040833106a6018c49c89db00ee09e418d837f0dc61b94165832904ae0e8c09787b90452017451d407793b60024511897700ee002e52083a3072e0e944e280650aaa002c04684ab052504be07780f70f22002c0324077807e1bec1658d770dbd018e0048a23175229044ed83a513b60014032855507460a2c221403f8012288c5d48062806704cc0658077052609ec088808505221374019803f05ed048e088812e80c7290450182dc8013018c0048a3b17022d9a004c063001224e40408ba91482280c021836512ee276c18d844e80c72ea452080091272276c4df8005008625dc1d2806502460a2c28d87010876058403181671475018e04082570c6a276c18d833113f2245400d85c1179a0e5c33b87b300c6271451682b5183210720b0c0091272276c040804312ee0e940328005137e048c145854308761c0428d84b506a60ca4166809114760584516834d01160db41df820f05ea0aca0b0c229059a18d44ed808106360e94032800912720d4c4fc891509be018c143828d0496014c1d8833f054e0e5c4e280cb094610e4435815f010a26d40a14063866213f4261814b0f661ed43dd8a65049229644348a45072e22240b0840900c5052e18d82530772052c55b8bcc81230e9403284b501220f6a091c3a313b5002600489da806f0e8c1d5803700c902064d682eb05de020449c83a30012288c0328a61072e048c4e2834108d2002a0b3c39714c2271425a809081030bbc4d682eb088a01945308397138a032c1a0805100ae063c21c846903de020403f84a51d2611fc435803106f6059a222c3a305df0bac03289ad14c2319c55482ee85d726b417583af14810bae17582ef074a082a177c9db14de0392175c3ab074a1112172c2ef0d560b94173814a840712a41ac41bf84520cc453285c5049e052c10182eb037d)) (q (ReplayFast.packedGroup 6 0x28e3948008813f0f5400440178452005a04dcec3023d025e5b780b4812b1b44120409386ae0d52048c139150100b6250802c81131b6c22f4077868e0b1a011c4ff004501b61408a8080c30fa416d405f8c3a0c4a02cc23705810096012805e80ab0d1c15640518682115a009c00301bd002e009800a8097172c03b4047882a002a019cd9b0015008610e800a80270df41bb40118aa202ca001c097000600841d28065074600cc23e84750026150c595400380420e8c008847d00060024019c7330e09004604b83a3072e0e940328021057e0cec00880cb00662d9406980a50d9d00ce5958021874a01941d383a315de0084019804b1356011c02880550022002c04d809507c60e3a02ac0cb17fe01fc036848103de0c940c980d502ee119c68c40478022032c5ff83b3077a2c7c14d800902e6022404a838d09120a9c027819b00c2011a028c3a715de0e94032802100220e8c0658bff00a2120402c8173009e025400540519e3a0e9c18d83a3074a2bbc0108033009626ac19880650022032c5ff80030012025419d82a7113e02144da8193009e05dc0308d1908ce11ac18180411472085c08184288097019400180cb17fe028c44f80850022002402881dd12060f54030829b008f119c03e846b008100ce57783a500ca008400883a70746131c019813f135500ce1d183a500ca2bbc06583a7088e1144251889f010a0ad40108011097e05cc0468f1d009600cc04f84c707660d4c19883dd04e20b24023404b95de085c11483e50121011e1668345076100ce1d2806507462bbc0108011098e026c0054021874a01941d18aef01960e9c01084b70156011c44f808500aa10f415a8033014e02740b9818f0722064c04d8b9c80670e8c57783a7004212dc1d28055087a0ad431a892b015a28ac03281330a02077c28d80cb0156011c44f8085122227d40468f1d009628e401985a9003a168c00485610ad2024c62a814b135500ce1d383a3074a01945778021019602ac023889f096e015421e82b5010a02340258a391e3a0c6c099892b10c221b453288030066371c4d583b3090501561d183a500ca2bbc06583a7004202ac023889f010a0a440cc80550192034406780d7019602ac023889f010a02a415a838b0712346403e812281af0e9403283a315de032c1d380210156011c44f829100aa033c04280d705b1015606580210156011c44f808503320a440d9804f1b2a0152025c23f0095035e1d383a500ca0e8c57780cb004202ac02381b709b902b61d18aef074e00841d28065019602ac023889f09523b5a023c349008d02ae0888109113d00ce49583a700420cc4002822900662e343eb875501560d7c1ad8119024a0f7c515883d040500ce05583a713ea24ac07d80d7122203c4056822900660a12055c35304f20dfc12b836e806703843da8a51171e03bc3dd88690662001405583a7004212dc49589f515de0e9403283a306be04941ce8149052a0fdc01940e1874e008457783a500ca0e8c1988005049e0d6c1d9821b091102b61988005028e02b4096835e81af0cc4002831907be0fd2056c331000a02ac0a3805b01ae0532055c3b91a51028e6c283d107a60a9c2524095855e0832049c3d50905023e0da8008810f066c032408186ce319203dc4411aa6076203bc47b0991018e2a080648063103419e401186920d1c008810f07e622340188b9910b900c61d38011068e0d241a0889f0746002c399831b112212e422988808023004425080308023002c040810b076e021c39980110e0a304404d838700f500c6031803101c211f438287330015018e3668b3e8063021408589b50102064c1c5808d06820d1c03b804f00c600c41a481b7047e066c2888387011e024c14e84730612265c4ec896113aa194c6c98329159d024e049800a811f000c004804f011e024e055842b0545023e02780850216066c0c98511053a111c233808f05fe119c171408f80060024396873101263984578407780c600c41a38349036e021408580810336064c288838b136a027c03b801102f611cc23382f900160d0c1d48e6102bd01de0858085136a02040cd8193068e0d2403181b70016111c04f838b0a221b2c3488077012a02b432483a90e022c6c14e4063810a042c040819b032614441c586cd05be11c4008847f011e028c03180ad813e01dc0c48094811f023c0858085136a013c03080410102064c1c5808d06820d1c13882df0336144423880110c7a0b64184864b0d9602b44cb89611b260bcc21182d4815b042c042808103260e2c16f819b0a2211c4008847f070e1b340518003001202ac60840a3967e0a72047c0850102042c0c9838b05be066c2888471002211ec23f8090811b0e6411c82d881030a9c047808d094202045b280a2811f020404780e1074602b2070c4b3096a0042056c08f0102074c051c0050555023e1a0808103de0a9c08a81e9003e0d1c3668381011e265c4e388f113b22584005809b075a0abc0c380a3015a2754008845501c20a4c4e740e18c3a08a400586cb028a033445e88c914ca1ef400b834b06ca0ed404940cd845202fc5c780f50a4e187432980050542076c0dd841f10de21e43de81be817f194c3eb875314ba230c111857a811f002c0f782a70136023c0c384a7055d023e0478081054e129c051c085055e08fc05682df08ee) (ReplayFast.packedGroup 6 0x7dc46188c507f20fec4398847085210cc2bd8cd3091610641a686c10d620ba44e8831d191a13f42734027803e1bec06b8364803f0054491800b12c212dc00f820b1d9e27643758653075e0174011806d0a3607fc37f81f711860fe44398caf00d210a200fc0151246002c4b0861d003e27641b2884d10de21e453287db0f7a29bc00bc8f1132e0cc42138016803f0054491800b12c2011c4cb80271aca011200ac0150ca6276432584b7016d00560058961045212dc00a89d90416007c6578364803f03f443c88770fb61d5c383851b15a6140c0248044802b002c4b080fd04520b1400f803913a200541a887d714ba32bc1b7401580162584114861d000a23c435f86c306660cc42bd89af132e21bc4398015119622741e6867f009a0af201cc01f0016258416280fd0452187400289c711e213fc64083fd07f6019c5c78351132e0cbc3618335121e15ec415886f10f221cc12487590176227424882e908020f0c0a881a30e45007e0058961058a1bec07e81450452187400289c711e20dfc00f83fd07f600e44e8849d09fe019c713835107421afc3618335121e1284577857b0f8221bc43b887304921d5c44e8159083e19f4154863b0cf219ec04d8ecf013e157c05a406789fe03f4114861d000a1f443ec87d704921d5c52e8159195e15ec1f8827703d900e600f83f90016258407e82290c3a00e4657857b06520d342df86c308660b4c1a88053133d00e626f801f07fa0514005837f12c208a416286fb01fa00144e388f110de21e44398a6911961f6c44e8e2706a20e8435f833515de1d3440a841b00720d4c30e804d136200567678014809b1b241b283b507ce3b3a00fc14500160dfc4b0861d04520b1437d80fd000a271c4788c811c2e13fc437887910ee21cc4e88a690fb61d5c44e8e2706a20e8459886bf0d861b1419a84a115de132c29880390d9212c42578055014a007c487874d083e1f0440a867d0552106c31d81c70cee0ed201cc8cb06a6187401c8ecf0dba306c1e6834d06b219dc1b482d680730d9460d8015811e027c05a400b8c66002c00a806713b200e44cb837915c22bbc250834101d2027c132849713a20314611804f0926223201ccae1066201344ea806713b2194c0058527002a00144e388f1124603f42818301074229c426189d10fbe21f43c48863156a00e4035835b029a092c08c836080d703f429386530a0629c44318ab511361e243ef8449043e0cc426183a1000a04c420182e705e20b9417686ad0bba0a6424684311a8100e630b85c10072291c21b40678c6612dc03340158c6612dc00a89d900cf082c36f4015801601344ea8005138e23c437d85270ca61bac06b86ff161a22f446488c3118a231c4918a6511961f6c3e98873108e21a407e850307422b4c00a8cd1156a350405c80f30942177415b8a5305ca117438e402389420242005c633009a27540058ab31246265c07e833100ce0224054802301c20e6407280df00d6015444680850142013c08381f301a901ae03580c980aa2232054c6df096e082c04bc3af13b1022611683510fae297474180270441019e25b86df04162bba011cab3132e0cc4005892301fa18cc02689d5000a271c05489d1093a13fc0118b631a9e0fe404485c102ca10cc02984650f0e299412488a715ca22b437e80670766157c4ec8c670169022605489d1093a002c4918ab3132e008c27f8d4f0a362d8c1fc833101fa18cc002802706ca0e6c4ec8ecf0dd603240448433085a01ac0b881f5039a2234085851903f23192044c12509fe106408a8089108a0f241e58759012d032619886c90d9a0e3c1d9837308320222054cab3132e0cc40058633009a275400284b70dbe082c76789d901520e6c06486cd096212bc05284bf03823192064c34d0106048427940a98ca61bac30b85c10cfe02a460d886f113222f42f086a90dfe0fe424584bb085a1f1c20c821081531b3424d838f0f8e0ecc4678c5a809b18bc02680c915c2248c054811f13b235bc57784a101862acc4cb812313a2036436484af043217b206cc0d9024e10140848c64824f17cc10c810982120852091c33101fa001426f849d09fe008c0b28b631a92296c1fc86fd114e10cc3c3805308c904860c481f10215047e06084608153079c4ec80c9009a18bc1d68d6f15de1b7c55980d7018602a43658349068e08f444640a987260e3c17e830f0152013c1cc829e8187037c0728219018503a649184df0602270c4cb87d306f20d04737809f141d032611d81e7094101360f3804d094208ea026c275047a18bc115804d08da03a41a6835d04c60ed4133888d0c7a12c463280c9014e13ca074c3f915c2248c07e8275047a27445638023132e09a41b88379190e07240748aac822b0d347268419069a13ac4e8407b8a022acc4cb812500f5044612d870882071e4410540f5820603d4446410f82fe0aea086c17f02f901960cb8064821706540324107820e0192084c20700c901fe03f8064820b06440324085810a0192081c10b00c90406088806481f7155403240f5820a0192078c10900c9039e2a9806481cb05dc03240e182e6019206fc17500c9035e38682ca81a31c3412340cf8e1a07aa065c70d05a10326386869680131cac00440b58e5e0022059c72d001102b61a2800881570f5c00440a987b20022053c57f0011))) (q (q (ReplayFast.packedGroup 6 0x193432a892301ee006c3578ba51a46122c029805b085e0fe42f2887914ba1f6c71383510e86107c06386bf0d8a0f0c0b585650a42142a00dc87d03ae265c0068923001e1954326864b10c6271c47886a500362a1438480c10a36075418685a48037319c382400f801203b44cb800d124603dc44d805f119e08a4002861711e232bc43c87db14160e7c1a886bf079a319c04f8707090630f2006c37b0065002e36f800b18ce025a005c00901da003400589d5001e248c37286df01ae006c4e88019132e0de44b0818d003e12ac088401f801203b426c84d7007a1b3a00dc00901da12a458c8a9f0d9e038c08940198a02159c09282430f0e0812007c0170dc9003600589d50dca005c006800b13aa170430b86e5000a17ec20c892303aa1b7c04b851b001203b429f8c67001e27442548a8309ee070c068400f8a0200742b388611196090c6ab8b3b0232049437b83b3132e26bc1bc83c0801b1b9400480ed10fa2b344428759001a002c4ea8e83002e248c1d789d9187a00644b0801513a212a400786de803309e4505837f022e11fc02b8cc4802f23c40a2837d06f6258400d8996801f21f45668e83110a1f6c00480ed01ee0ebc4ec8c3d18ce1c04367832f06a208a41cf8961135e045c15a832301961922006c00b13aa170430b800901da085c01d800d07f2003c20c800515d217ea007c00901da00ec00684cf001e10d400b82970dc9005e00582090d9d00565598043132e0814491400f801203b401d800d08d60fe410b800b13aa170430b89c711e2122c13080af013a003c32a85e510de21dc4398a69119621a444e86af0ca627640028e1b0a7e00544e88a830dbe0344633401588d6146c12f810f0c6a32342d281cb0372319c36f400f890e17a2006c4db09520594219842d17ca00fa005c00901da08cc6b74009803227641d780150032003c00b800913aa2d9c250862d0b9a007c0b2800b01a610340428433085a00bc0ff81f5010d002e00f89d10016005400c89d9001e005c00489d516ce3b3c250867f0c5a1b94365800d00461bac002892306fe03f41d089af01be015c1c783b307a61c7402788cf020e01fc52c827d00c9007e00c89d9001e005c00489d516ce3b3c37580150cfe18b437286c90b7e002c4b0861b000a007c010837f0276046c27b855f0832338c38d4021801a003c00c8022803f0064250800913aa005c2e680d3081a003c00c862d0b961b24209823f18ca049c0728aee801f002c00489d5002e00644ec85cd0d96005400789d116ce2b0406b801f00420dfc1d683a1135e015c04f827306ea0e3c1c6813b027a0394061848501a6125403e4021803e006400489d5001e27445b380d71582002c00b862d0b9a172c36586c90b7e258400a861b089603d44cb833104ae10743d9816d15de008427a80a7014631941c7841301be2232010c5cd026a056c069840d047e0214020401f803235ba007c01913b20ebc00c89d90012275400b800f0fa60e844d78e6f09be173436580150016007c49183ad0602265c02b809f04e6398a00fc00f0fa621944188a6914ca13f400c89d90a4e00244ea80170b7e002c4b080150c36001447881450896265c12b8183148e17fc09484e50179003e00a84df02ca00644ec85270012275431689c3001e248c1fc8ac1085a10cc037815d04c22f940364017802e128400cc00903ce275200bc00913aa079c577800913aa18b400a800b12c212dc00b80ff00320d2401089d90a6601cc10c801f0bd60ad41fc86cf0c92126c07584cb072a20c41d9830514ca032c5fd8b268043082c25c4019802e00244ea80190c5a223411b85ed08de35ba00bc00913aa00643168021002e03940bc839305622232010c00913aa18b41a480df097e01cc00fc21916c2319200ac00913aa09d40f384a115de35bc00a8349068e007a00ac275063e005400b80e507260ac400fc88d003308fc00c401784320164018888c802b09d403980df043212fc040400f893a0692004c00b12c212dc004800f195e213432580b713b1003e00480151246007c00589610c3a12dc437887910e629943ed87bd1186005c1a9837b001e2764105832a801f194c12680211ad5002600480151246007c0058961045212dc00789d909422bbc293818b0eae009c0fb86bd098a13f44e8834d04de09fc0644027896e0054491800f15de276401383a1003e1284194800b12c20fe402280530072265c1bd834100ae027c5ef879680730fec1fe82290a4e062c4348843017e194c30e8005138e23c45c780cd097a130445e88c91186231453287bd10e6211c1728875051a15ec669824b063a16fc04581ad13a1003e105836480130054491800b12c212dc478800f13b2082c1b28a6f132e359400d87070cee19fc38280090a1a096a007c01f002a248c00589610452187437d85270ca602fc577800f109a21bc43c887314ca1ef446180170dfe0dec010c6eb013e0bea007c00b12c208a400f852703161d5c00a892300d2003c19480390d7a01141fc8407098a13f44e8834d004209fc1b682cd18c9011600589610452194c01c86bb0af621cc44e86ed0d7a009c194801f0a4e062c421861d000a23c42148433091610641a686a90d620ba44e8868b063a13f427388970ad20faa01cc32900162584114801f0a4e062c42186530c3a00144e388f1049a) (ReplayFast.packedGroup 6 0x2bbc250800501e20404003888c800b00042508aef1ade00144ea800901da002c0078c65081e039c26e400f8096015413d859a8017018c5654007868e001a002c00113b2002407686170b82194c0058633075a003c36f8ecf0022230c4628873108e0ebc72e85e1042e0fe40028455091a005c3588165061212a46f584db00c6041463284990c820b82002c00113b2194c2e086170022230c43985e107f20024076800b1566265c1988ae1124623243ed82a5075e22f400289c707fe202c0158aef114e006c24d80e709ad0046007800b0c66002436f8ecf1566265c00089d915c2248c32985c10c2e00144e388f107420a8400886bd0dda0064340801314ca0924534801d002a17fc12c801f1cba17841178060803f0fb423c8799066221e452e87db075e0a9420f811d0eea05340d3816e803b271c004800113b2002c3198ae112462acc4cb800f0dbe3b3c32983a10542004400c8681135e0cc430b83ad04f2170422a852b091a35bc00d83f90bc221e443b88730fb61de444e82a50d6202c403c83210ece1f3a00dc00f001618cc00480ed0dbe3b3c00089d9075a005c0b284a91bd6136c03180f102020322009c00113b20044376800901da002c3198653074226bc00786df1d9e0a8455989970662185c57083ad12461704437889900260ebc72e85e108aa123410b83f90d620c2400b8165095237ac26d8063020a121416c40198dda0cc432985c10c2e006444c87f30025006632985c10c2e0014532824914d2291c2fd8419002a115424686a911362b342f083f9002f10cc216807104c1005637686bd000a00ac1f688130fea106c2808efb078e0f3a008c00f001203b400089d9001618cc32983a1135e1b7c76782a11566265c198861715c20eb449182790b8200144e383bb0dfe146c29780150cf2004444c889b114e2b3424d85bc802b0cc400089d90ca6001400480ed138e0f140098a65114e126c06d8a9f09b2053407883b300e9004e3e8886f054a01842f040118ca61bfc1dd82a10742185c1d685c10d52123c2cc859d00221e1c4378e5d0bc20d3c01281568023185c35585c1000a299453482e51c9e0c8412c87cb0f7e2e1c1f7400f8016000400480ed005a035c707400d83521362005c00113b2194c30b800511e22584657886f10e6232c44e800b0dd6109433f8336801700044ec8961074226bc006809f05f6258400089d9074200344d785d7001203b41bd8d6f075a002a006c00113b2194c657886f14ca175c47889971dbe364c144818280170dfc1a0809f000e120c1e0838f059e36a40a040078562015407283928003001c000800901da08cc4ea800d0c662582003c001001203b4119801113aa00344b08ab3132e004c4e884a90016001c4d7400b8cfe089446b88d30fce20bc06e8750800f004c4e88001001203b41198011000e275400689611566010c33f800f00161b2c141838d072606f454c8a910a2a0342007c00901da12a411989d50002001c007822d01f61c2458c8a9f04b603c40bc80e5111a2a1c10983928027000400480ed0466004400389d5001a258455989970086248c007822d0c2e19fc478856702561404092801907960f2412180fb11321c243258458800f002407680010466275400689610182383a000c32908420ca4000801512c20de44cb8331001203b402189230022079c4ea88f1002e1e1c3e8886110de0a9400989d1024a159c0958501040a001c1e583c901f6026438487af0c96067c1c1807b02a6097407785c503fa23b2009c329000200544b08379001203b402180130021005e1948001002a25841bc8997001203b402189230022299400d89d10952005c0f182cd1879006e4658249000a04942b38501003613a433b8e388037092453281250ace04ac0498440802f12a40418b18802b004400b89af0dee079c4ea8015029e0ca4491800901da1874002801b0fa21f643eb88cb10d2297400f87090a3603ec61e81d5059a00744e884a90709007e325825b1c2e0fe4226401b935e0ccc00480ed03ce27541148a0b06a203ec07787910221005e0f389d5002200540a78329000209e41bf800901da0d9403b80170e12096c25581031b762a7c06981fb06d638bc1e980ce802f0d0400480ed01f614fc61e8051090612fc25683d30219005600480ed006e0d92009c4a904060c4404181c30f220342008c00901da004411989d4802308d44b08c67001a0d92007c011001a2584559899718ce0024076800d12c2010c491801313a214042b3812504861e1c4378015001e3962009c33106a612a400b835101de004c26c40178b82185c3e887d714d229744d885e508320b0a008c0f9001b002407682290b82185c478801b001a1e6c5288acd141615ec74185e5150a192c32a83f901820044384844d18ca146c00b892301ee389c0ea8351065e0cd425f8e1d02d200a40c040178b8208a400d800d159a15ec5428c670cfe005c019401b8c2e006c6578873113a21e43ed886f119629a400480ed01f608a400289c711e21c2400f870704b6030463387910cfe2cbc077809506a21afc38d401f801203b407d818d18d9006e00480ed001f03ec5d0400d8fbe003433b867f18ce02cc1d98bfb132e027c505400d91361ed443e8229000a170430b800901da271c47885fb0bfa075c20c825104aa265c007800d0c96)) (q (ReplayFast.packedGroup 2 0x14000800901da002c12f840b001a2b2c6b78aef094203c403b888c801b000400480ed0016097c6b780628017002c006400f8156027c138400d800a000400480ed1ade2bbc2508077081609ec006400b800a0b34000800901da133c3678aef094201dc1a48034800f03c4080888c800b000400480ed1ade) (q (ReplayFast.packedGroup 1 0x319403b82cd015a0ec4007800709b5003e366827b07260e3404281bd011a003a006c00901da0014005800109ba135c6b78aef094201dc080827a8017) (ReplayFast.packedGroup 0 0xc0058005000200240768365001a00b46b78aef0942035c0738063090a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2077240 : (runProg 6 (evenMask 217) (s2077240,get4 s2077240 0) p2077240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h28 h30 h56 h58 h64 h90 h96 h100 h108 h122 h123 h124 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2077240 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4116,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1735 u36 36),Z2619⟩,⟨⟨Z288,Z3789,Z288,Z288⟩,Z982,(R u37 (R u7 Z1974 7) 37),(R u56 Z2813 56)⟩,⟨⟨(R u26 Z460 26),Z3923,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u71 Z1172 71),Z2230,Z3198⟩,⟨⟨Z674,Z4004,Z674,Z674⟩,Z1447,Z2421,Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z875 26),Z4138,(R u26 Z875 26),(R u26 Z875 26)⟩,Z1817,(R u124 Z2675 124)⟩,⟨⟨(R u71 Z322 71),Z3830,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1020,(R u57 Z2074 57),(R u56 Z2866 56)⟩,⟨⟨Z499,Z3944,Z499,Z499⟩,Z1203,Z2333,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4041,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 (R u26 Z1507 26) 30),(R Z2456 u64 64),Z3469⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨(R Z911 u90 90),Z4167,(R Z911 u90 90),(R Z911 u90 90)⟩,(R u101 Z1889 101),(R u101 Z2736 101)⟩,⟨⟨Z360,Z3875,Z360,Z360⟩,Z1076,Z2132,(R u57 Z2926 57)⟩,⟨⟨Z541,Z3964,Z541,Z541⟩,(R u121 Z1274 121),Z2362,Z3319⟩,⟨⟨(R u71 Z748 71),Z4060,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1563,(R u57 Z2490 57),Z3521⟩⟩,⟨⟨⟨Z178,Z3758,Z178,Z178⟩,Z945,(R u37 Z1913 37),Z2784⟩,⟨⟨(R u65 Z418 65),Z3899,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1128 u94 94),Z2172,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R Z595 u108 108),(R Z3984 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,(R Z1366 u28 28),Z2383,Z3353⟩,⟨⟨Z778,Z4085,Z778,Z778⟩,(R u30 Z1609 30),(R Z2562 u58 58),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3633,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z845 65),Z4120,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u100 Z1752 100),Z2636⟩,⟨⟨Z293,Z3801,Z293,Z293⟩,(R Z994 u28 28),(R u101 (R u71 Z2000 71) 101),Z2824⟩,⟨⟨Z473,Z3927,Z473,Z473⟩,Z1182,(R u37 Z2290 37),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z683,Z4009,Z683,Z683⟩,Z1487,Z2433,Z3433⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z879 26),Z4142,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u100 Z1854 100),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1044 u5 5),(R u121 Z2093 121),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z512,Z3949,Z512,Z512⟩,(R (R Z1232 u96 96) u120 120),Z2342,Z3247⟩,⟨⟨(R u7 Z720 7),Z4045,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u30 Z1514 30),(R Z2461 u64 64),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3738,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z916 u90 90),(R u101 Z1895 101),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1099,(R Z2141 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z550,Z3969,Z550,Z550⟩,(R u121 Z1280 121),Z2368,Z3324⟩,⟨⟨Z758,(R Z4066 u96 96),Z758,Z758⟩,Z1571,(R u121 Z2516 121),Z3545⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3762,(R u100 Z182 100),(R u100 Z182 100)⟩,Z952,(R u101 Z1934 101),Z2797⟩,⟨⟨(R u65 Z428 65),Z3905,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1139 7),Z2193,(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨⟨Z599,Z3989,Z599,Z599⟩,Z1375,Z2389,Z3382⟩,⟨⟨Z785,Z4089,Z785,Z785⟩,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4128,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1756,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z305 7),Z3811,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1001,(R Z2033 u36 36),Z2847⟩,⟨⟨Z484,Z3935,Z484,Z484⟩,Z1193,(R u101 Z2311 101),Z3226⟩,⟨⟨Z696,Z4015,Z696,Z696⟩,(R (R Z1497 u94 94) u125 125),Z2439,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z887,Z4148,Z887,Z887⟩,(R u100 Z1867 100),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z337 7),Z3841,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1054,(R u121 Z2106 121),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z520,Z3953,Z520,Z520⟩,(R u57 (R u26 Z1239 26) 57),Z2346,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z728,Z4051,Z728,Z728⟩,(R u30 Z1524 30),Z2475,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3745,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z921,(R u101 Z1901 101),Z2758⟩,⟨⟨(R u71 Z369 71),Z3883,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1109,Z2150,(R u57 Z3010 57)⟩,⟨⟨(R Z569 u28 28),Z3973,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2372,Z3331⟩,⟨⟨Z768,(R Z4071 u96 96),Z768,Z768⟩,Z1590,(R u121 Z2529 121),Z3563⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3776,(R u100 Z186 100),(R u100 Z186 100)⟩,Z964,(R u101 Z1939 101),(R Z2801 u120 120)⟩,⟨⟨(R u26 Z443 26),(R Z3909 u96 96),(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1149 7),Z2214,(R u57 Z3112 57)⟩,⟨⟨(R Z625 u5 5),Z3993,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1391 u123 123),Z2404,Z3388⟩,⟨⟨Z797,Z4093,Z797,Z797⟩,(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z866 26),Z4132,(R u26 Z866 26),(R u26 Z866 26)⟩,Z1765,Z2651⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3826,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1011,(R Z2061 u120 120),(R Z2857 u120 120)⟩,⟨⟨Z493,Z3939,Z493,Z493⟩,Z1199,(R Z2325 u125 125),Z3231⟩,⟨⟨(R Z703 u94 94),Z4036,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1502 30),Z2446,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z902,Z4156,Z902,Z902⟩,(R u37 Z1875 37),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z341 7),Z3867,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1064,Z2121,(R u57 Z2922 57)⟩,⟨⟨Z529,Z3959,Z529,Z529⟩,(R u57 Z1248 57),Z2356,(R u124 Z3302 124)⟩,⟨⟨(R u71 Z740 71),Z4056,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1558,(R Z2484 u108 108),Z3512⟩⟩,⟨⟨⟨Z155,Z3753,Z155,Z155⟩,Z932,(R u37 Z1907 37),(R u56 Z2767 56)⟩,⟨⟨(R u1 Z389 1),Z3895,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1123 u94 94),(R (R Z2166 u108 108) u122 122),(R u57 Z3014 57)⟩,⟨⟨Z578,Z3979,Z578,Z578⟩,(R Z1362 u28 28),Z2376,Z3339⟩,⟨⟨Z774,(R Z4077 u96 96),Z774,Z774⟩,Z1595,Z2551,Z3569⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3783,(R Z268 u5 5),(R Z268 u5 5)⟩,Z970,Z1958,(R u56 Z2807 56)⟩,⟨⟨Z453,Z3919,Z453,Z453⟩,(R u71 Z1165 71),(R (R Z2221 u108 108) u123 123),Z3129⟩,⟨⟨Z637,Z4000,Z637,Z637⟩,(R u124 Z1429 124),Z2414,Z3403⟩,⟨⟨(R Z809 u96 96),Z4101,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1712,Z2612,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z833,Z4117,Z833,Z833⟩,(R u100 Z1749 100),Z2624⟩,⟨⟨Z289,Z3791,Z289,Z289⟩,Z986,(R u101 (R u71 Z1988 71) 101),(R u56 Z2815 56)⟩,⟨⟨Z462,Z3924,Z462,Z462⟩,(R u71 Z1174 71),Z2236,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z679,Z4006,Z679,Z679⟩,(R u30 Z1449 30),Z2427,Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z876,Z4139,Z876,Z876⟩,(R u100 Z1847 100),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z327 71),Z3831,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1022,(R u57 Z2076 57),(R u56 Z2869 56)⟩,⟨⟨Z500,(R Z3945 u96 96),Z500,Z500⟩,Z1209,Z2335,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z714 7),Z4042,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 (R u26 Z1511 26) 30),(R Z2458 u64 64),Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z912 u90 90),(R u101 Z1890 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z361 71),Z3876,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 Z1078 30),Z2135,(R u57 Z2927 57)⟩,⟨⟨Z545,(R Z3965 u96 96),Z545,Z545⟩,(R u121 Z1276 121),Z2365,Z3321⟩,⟨⟨(R u71 Z749 71),Z4063,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1566,(R u57 Z2493 57),Z3524⟩⟩,⟨⟨⟨Z179,Z3759,Z179,Z179⟩,Z947,Z1931,Z2786⟩,⟨⟨(R u65 Z421 65),Z3900,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1129,Z2185,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R Z596 u108 108),Z3985,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1369,Z2385,Z3372⟩,⟨⟨Z779,Z4086,Z779,Z779⟩,Z1614,(R Z2563 u58 58),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4121,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u100 Z1753 100),(R Z2641 u123 123)⟩,⟨⟨(R Z295 u69 69),Z3803,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z995 u28 28),Z2011,Z2832⟩,⟨⟨Z477,Z3928,Z477,Z477⟩,(R u56 Z1186 56),Z2299,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z685,Z4010,Z685,Z685⟩,Z1490,Z2434,Z3434⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z880,Z4145,Z880,Z880⟩,(R u100 Z1856 100),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1046 u5 5),(R u121 Z2096 121),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z514,Z3950,Z514,Z514⟩,(R (R Z1233 u96 96) u120 120),Z2343,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z722 7),Z4048,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 (R u26 Z1517 26) 30),Z2464,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u101 Z1896 101),Z2753⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1103,(R Z2142 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z553,Z3970,Z553,Z553⟩,(R Z1282 u90 90),Z2369,Z3325⟩,⟨⟨Z762,(R Z4068 u96 96),Z762,Z762⟩,Z1572,(R u121 Z2519 121),Z3546⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3763,(R u100 Z183 100),(R u100 Z183 100)⟩,Z954,(R u101 Z1936 101),Z2798⟩,⟨⟨(R u65 Z431 65),Z3906,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1143 7),Z2194,(R u57 Z3106 57)⟩,⟨⟨Z603,Z3990,Z603,Z603⟩,Z1388,Z2392,Z3384⟩,⟨⟨Z788,Z4090,Z788,Z788⟩,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4129,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1757,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z306 7),Z3820,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1004,(R u100 Z2048 100),Z2850⟩,⟨⟨(R Z487 u90 90),Z3936,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u56 Z1195 56),(R u101 Z2313 101),Z3227⟩,⟨⟨(R Z699 u94 94),Z4016,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1498 u94 94) u125 125),Z2440,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z891,Z4151,Z891,Z891⟩,(R (R u100 Z1868 100) u108 108),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u7 Z338 7),Z3854,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1056,(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨⟨Z522,Z3954,Z522,Z522⟩,(R u57 (R u26 Z1242 26) 57),Z2348,(R u124 Z3291 124)⟩,⟨⟨(R u71 Z733 71),Z4052,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1553,Z2481,Z3508⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z370 71),Z3884,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1112,Z2152,(R u57 Z3011 57)⟩,⟨⟨(R Z570 u28 28),Z3974,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1341,Z2373,Z3333⟩,⟨⟨Z769,(R Z4072 u96 96),Z769,Z769⟩,Z1591,(R u121 Z2532 121),Z3564⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3778,(R u100 Z187 100),(R u100 Z187 100)⟩,Z966,(R u101 Z1940 101),(R Z2802 u120 120)⟩,⟨⟨Z444,(R Z3910 u96 96),Z444,Z444⟩,Z1151,(R (R Z2217 u108 108) u123 123),(R u57 Z3116 57)⟩,⟨⟨Z628,Z3994,Z628,Z628⟩,(R Z1392 u123 123),Z2408,Z3390⟩,⟨⟨Z799,Z4094,Z799,Z799⟩,(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z4133,Z868,Z868⟩,(R Z1787 u36 36),(R u56 Z2654 56)⟩,⟨⟨(R u71 Z319 71),Z3827,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1017,Z2064,(R u56 Z2862 56)⟩,⟨⟨Z494,Z3940,Z494,Z494⟩,(R u56 Z1200 56),Z2329,(R Z3232 u64 64)⟩,⟨⟨(R Z704 u94 94),Z4037,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1503 30),Z2448,Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z903,Z4157,Z903,Z903⟩,(R u37 Z1882 37),Z2722⟩,⟨⟨(R u7 Z342 7),Z3868,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1067,Z2122,(R u57 Z2923 57)⟩,⟨⟨Z535,Z3960,Z535,Z535⟩,(R u57 Z1250 57),Z2358,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u71 Z742 71),Z4057,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1559,(R Z2486 u108 108),Z3514⟩⟩,⟨⟨⟨Z158,Z3754,Z158,Z158⟩,Z935,(R u37 Z1908 37),(R u56 Z2768 56)⟩,⟨⟨(R u1 Z402 1),Z3896,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1124 u94 94),(R (R Z2167 u108 108) u122 122),(R u57 Z3015 57)⟩,⟨⟨Z580,Z3980,Z580,Z580⟩,(R Z1363 u28 28),Z2377,Z3341⟩,⟨⟨Z775,(R Z4078 u96 96),Z775,Z775⟩,(R Z1603 u96 96),Z2553,Z3570⟩⟩,⟨⟨⟨Z284,Z3784,Z284,Z284⟩,Z971,(R u37 (R u7 Z1962 7) 37),(R u56 Z2808 56)⟩,⟨⟨(R u26 Z454 26),Z3920,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1167 71),(R Z2222 u123 123),Z3158⟩,⟨⟨Z644,Z4001,Z644,Z644⟩,(R u124 Z1430 124),Z2415,Z3407⟩,⟨⟨Z811,Z4102,Z811,Z811⟩,Z1729,Z2615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4118,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z1750 100),Z2626⟩,⟨⟨Z290,Z3792,Z290,Z290⟩,(R Z991 u28 28),(R u101 (R u71 Z1997 71) 101),Z2817⟩,⟨⟨Z467,Z3925,Z467,Z467⟩,(R u71 Z1175 71),Z2276,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z680,Z4007,Z680,Z680⟩,Z1473,Z2430,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z877,Z4140,Z877,Z877⟩,(R u100 Z1848 100),Z2677⟩,⟨⟨(R u71 Z328 71),Z3832,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1023,(R u57 Z2080 57),(R u56 Z2875 56)⟩,⟨⟨Z503,Z3946,Z503,Z503⟩,Z1220,Z2340,Z3245⟩,⟨⟨(R u7 Z716 7),Z4043,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 (R u26 Z1512 26) 30),(R Z2459 u64 64),Z3479⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z914 u90 90),(R u101 Z1891 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z362 71),Z3877,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1081 30),(R Z2138 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z546,Z3966,Z546,Z546⟩,(R u121 Z1277 121),Z2366,Z3322⟩,⟨⟨(R u71 Z751 71),Z4064,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1568,(R u57 Z2497 57),Z3528⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3760,(R u100 Z180 100),(R u100 Z180 100)⟩,Z948,(R u101 Z1932 101),Z2788⟩,⟨⟨(R u65 Z422 65),Z3901,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1135 7),Z2188,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R Z597 u108 108),Z3986,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1372,Z2386,Z3376⟩,⟨⟨Z780,Z4087,Z780,Z780⟩,(R u30 Z1620 30),(R Z2565 u58 58),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4122,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z1754 100),(R Z2642 u123 123)⟩,⟨⟨(R Z296 u69 69),Z3806,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z996 u28 28),(R u56 Z2025 56),Z2843⟩,⟨⟨Z479,Z3929,Z479,Z479⟩,(R u56 Z1189 56),(R u101 Z2304 101),Z3211⟩,⟨⟨Z689,Z4011,Z689,Z689⟩,(R (R Z1495 u94 94) u125 125),Z2435,Z3436⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z882 26),Z4146,(R u26 Z882 26),(R u26 Z882 26)⟩,(R (R u100 Z1865 100) u108 108),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3839,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1047 u5 5),(R u121 Z2100 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z515,Z3951,Z515,Z515⟩,(R (R Z1234 u96 96) u120 120),Z2344,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z723 7),Z4049,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 (R u26 Z1518 26) 30),Z2469,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3742,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z918,(R u101 Z1898 101),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1106,(R Z2143 u58 58),(R u121 Z2944 121)⟩,⟨⟨Z564,Z3971,Z564,Z564⟩,(R u30 (R u26 Z1293 26) 30),Z2370,Z3327⟩,⟨⟨Z764,(R Z4069 u96 96),Z764,Z764⟩,Z1574,(R u121 Z2523 121),Z3547⟩⟩,⟨⟨⟨Z184,Z3764,Z184,Z184⟩,Z958,(R u101 Z1937 101),Z2799⟩,⟨⟨Z436,Z3907,Z436,Z436⟩,(R u7 Z1146 7),Z2195,(R u57 Z3110 57)⟩,⟨⟨(R Z621 u5 5),Z3991,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1389 u123 123),Z2394,Z3385⟩,⟨⟨Z791,Z4091,Z791,Z791⟩,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z4130,Z859,Z859⟩,Z1758,Z2647⟩,⟨⟨(R u7 Z312 7),Z3823,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1005,(R u100 Z2050 100),(R Z2855 u120 120)⟩,⟨⟨(R Z490 u90 90),Z3937,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u56 Z1197 56),(R u101 Z2317 101),Z3229⟩,⟨⟨(R Z701 u94 94),Z4034,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1499 u125 125),Z2442,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z894,Z4152,Z894,Z894⟩,(R (R u100 Z1869 100) u108 108),Z2700⟩,⟨⟨(R u7 Z339 7),Z3861,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,Z2112,(R u57 Z2920 57)⟩,⟨⟨Z523,Z3955,Z523,Z523⟩,(R u57 (R u26 Z1244 26) 57),Z2353,Z3293⟩,⟨⟨(R u71 Z736 71),Z4054,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1554,(R Z2482 u108 108),Z3509⟩⟩,⟨⟨⟨Z152,Z3749,Z152,Z152⟩,Z924,Z1905,(R u56 Z2765 56)⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,Z1115,Z2161,(R u57 Z3012 57)⟩,⟨⟨(R Z571 u28 28),Z3975,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1358,Z2374,Z3335⟩,⟨⟨Z771,(R Z4073 u96 96),Z771,Z771⟩,Z1592,Z2537,Z3566⟩⟩,⟨⟨⟨Z188,Z3780,Z188,Z188⟩,Z967,(R u101 Z1941 101),(R Z2805 u120 120)⟩,⟨⟨(R u26 Z450 26),Z3914,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1161 71),(R (R Z2219 u108 108) u123 123),(R u57 Z3117 57)⟩,⟨⟨Z631,Z3997,Z631,Z631⟩,(R Z1393 u123 123),Z2409,Z3397⟩,⟨⟨Z802,Z4099,Z802,Z802⟩,(R u101 (R u65 Z1703 65) 101),Z2594,Z3612⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3666,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u26 Z869 26),Z4134,(R u26 Z869 26),(R u26 Z869 26)⟩,(R Z1788 u36 36),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z320 71),Z3828,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1018,(R u57 Z2067 57),(R u56 Z2863 56)⟩,⟨⟨Z496,Z3941,Z496,Z496⟩,(R u56 Z1201 56),Z2330,(R Z3233 u64 64)⟩,⟨⟨Z705,Z4039,Z705,Z705⟩,(R u30 (R u26 Z1505 26) 30),Z2450,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z906,Z4160,Z906,Z906⟩,(R u37 Z1885 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z343 7),Z3873,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),Z2126,(R u57 Z2924 57)⟩,⟨⟨Z538,Z3961,Z538,Z538⟩,(R u57 Z1251 57),Z2359,Z3317⟩,⟨⟨(R u71 Z745 71),Z4058,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1560,(R Z2487 u108 108),Z3515⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3756,(R Z163 u36 36),(R Z163 u36 36)⟩,Z940,(R u37 Z1910 37),(R u56 Z2769 56)⟩,⟨⟨Z410,Z3897,Z410,Z410⟩,(R Z1126 u94 94),(R (R Z2169 u108 108) u122 122),(R u124 Z3096 124)⟩,⟨⟨Z589,Z3982,Z589,Z589⟩,(R Z1364 u28 28),Z2379,Z3351⟩,⟨⟨Z776,Z4082,Z776,Z776⟩,(R Z1604 u96 96),Z2557,Z3572⟩⟩,⟨⟨⟨Z285,Z3786,Z285,Z285⟩,Z973,(R u37 (R u7 Z1971 7) 37),(R u56 Z2810 56)⟩,⟨⟨(R u26 Z456 26),Z3921,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u71 Z1169 71),Z2224,(R u30 Z3168 30)⟩,⟨⟨(R Z647 u69 69),(R Z4002 u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u124 Z1440 124),Z2418,Z3410⟩,⟨⟨(R u1 Z814 1),Z4114,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1732,Z2616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4119,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u100 Z1751 100),Z2633⟩,⟨⟨Z291,Z3795,Z291,Z291⟩,(R Z992 u28 28),(R u101 (R u71 Z1999 71) 101),Z2821⟩,⟨⟨Z470,Z3926,Z470,Z470⟩,Z1177,(R u37 Z2278 37),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,Z1485,Z2432,Z3432⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z878 26),Z4141,(R u26 Z878 26),(R u26 Z878 26)⟩,(R u100 Z1850 100),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1038,Z2086,(R u56 Z2878 56)⟩,⟨⟨Z509,Z3947,Z509,Z509⟩,(R (R Z1230 u96 96) u120 120),Z2341,Z3246⟩,⟨⟨(R u7 Z719 7),Z4044,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u30 (R u26 Z1513 26) 30),(R Z2460 u64 64),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z915 u90 90),(R u101 Z1892 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z363 71),Z3878,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u30 Z1087 30),(R Z2140 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z548,Z3967,Z548,Z548⟩,(R u121 Z1279 121),Z2367,Z3323⟩,⟨⟨Z754,(R Z4065 u96 96),Z754,Z754⟩,Z1569,(R u57 Z2499 57),Z3540⟩⟩,⟨⟨⟨Z181,Z3761,Z181,Z181⟩,Z950,(R u101 Z1933 101),Z2796⟩,⟨⟨(R u65 Z424 65),Z3902,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),Z2191,(R u124 (R (R Z3103 u108 108) u123 123) 124)⟩,⟨⟨(R Z598 u108 108),Z3988,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1373,Z2388,Z3378⟩,⟨⟨Z782,Z4088,Z782,Z782⟩,(R (R Z1631 u28 28) u64 64),(R Z2566 u58 58),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4123,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1755,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z304 7),Z3810,(R u7 Z304 7),(R u7 Z304 7)⟩,Z998,(R u56 Z2031 56),Z2845⟩,⟨⟨Z481,Z3930,Z481,Z481⟩,(R u56 Z1191 56),(R u101 Z2307 101),Z3225⟩,⟨⟨Z691,Z4012,Z691,Z691⟩,(R (R Z1496 u94 94) u125 125),Z2437,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z884 26),Z4147,(R u26 Z884 26),(R u26 Z884 26)⟩,(R (R u100 Z1866 100) u108 108),(R u124 Z2688 124)⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,Z1051,(R u121 Z2102 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z519,Z3952,Z519,Z519⟩,Z1235,Z2345,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z725 7),(R Z4050 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 (R u26 Z1519 26) 30),Z2471,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3743,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z919,(R u101 Z1899 101),(R u56 Z2757 56)⟩,⟨⟨(R u71 Z368 71),Z3882,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1108,Z2148,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z567 u28 28),Z3972,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u30 (R u26 Z1305 26) 30),Z2371,Z3328⟩,⟨⟨Z765,(R Z4070 u96 96),Z765,Z765⟩,Z1577,(R u121 Z2525 121),Z3550⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3775,(R u100 Z185 100),(R u100 Z185 100)⟩,Z961,(R u101 Z1938 101),(R Z2800 u120 120)⟩,⟨⟨Z440,Z3908,Z440,Z440⟩,(R u7 Z1148 7),Z2211,(R u57 Z3111 57)⟩,⟨⟨(R Z623 u5 5),Z3992,(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1390 u123 123),Z2401,Z3386⟩,⟨⟨Z795,Z4092,Z795,Z795⟩,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z4131,Z864,Z864⟩,Z1763,(R u56 Z2648 56)⟩,⟨⟨(R u7 Z314 7),Z3825,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1010,(R u100 Z2055 100),(R Z2856 u120 120)⟩,⟨⟨(R Z491 u90 90),Z3938,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u56 Z1198 56),(R u101 Z2320 101),Z3230⟩,⟨⟨(R Z702 u94 94),(R Z4035 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 (R u26 Z1501 26) 30),Z2444,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z4153,Z897,Z897⟩,(R (R u100 Z1870 100) u108 108),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1060,Z2117,(R u57 Z2921 57)⟩,⟨⟨Z525,Z3958,Z525,Z525⟩,(R u57 (R u26 Z1245 26) 57),Z2354,(R u124 Z3296 124)⟩,⟨⟨(R u71 Z739 71),Z4055,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1557,(R Z2483 u108 108),Z3510⟩⟩,⟨⟨⟨Z153,Z3752,Z153,Z153⟩,Z926,(R u37 Z1906 37),(R u56 Z2766 56)⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,Z1121,(R (R Z2164 u108 108) u122 122),(R u57 Z3013 57)⟩,⟨⟨(R Z572 u28 28),Z3978,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1359,Z2375,Z3337⟩,⟨⟨Z773,(R Z4074 u96 96),Z773,Z773⟩,Z1594,Z2541,Z3568⟩⟩,⟨⟨⟨Z247,Z3782,Z247,Z247⟩,Z969,Z1957,Z2806⟩,⟨⟨(R u26 Z452 26),Z3918,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1163 71),(R (R Z2220 u108 108) u123 123),(R u57 Z3118 57)⟩,⟨⟨Z635,Z3998,Z635,Z635⟩,Z1428,Z2411,Z3401⟩,⟨⟨(R Z808 u96 96),Z4100,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u101 (R u65 Z1704 65) 101),Z2610,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨(R u26 Z873 26),Z4135,(R u26 Z873 26),(R u26 Z873 26)⟩,(R u100 Z1799 100),(R (R Z2671 u36 36) u60 60)⟩,⟨⟨(R u71 Z321 71),Z3829,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1019,(R u57 Z2070 57),(R u56 Z2865 56)⟩,⟨⟨Z497,Z3943,Z497,Z497⟩,(R u56 Z1202 56),Z2332,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z710 7),Z4040,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 (R u26 Z1506 26) 30),Z2453,Z3467⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z4161,Z909,Z909⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z344 7),Z3874,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1075 u69 69),Z2128,(R u57 Z2925 57)⟩,⟨⟨Z540,Z3963,Z540,Z540⟩,(R u57 Z1254 57),Z2361,Z3318⟩,⟨⟨(R u71 Z746 71),Z4059,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1562,Z2488,Z3519⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3757,(R Z164 u36 36),(R Z164 u36 36)⟩,Z943,(R u37 Z1911 37),Z2778⟩,⟨⟨(R u65 Z415 65),Z3898,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1127 u94 94),Z2170,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R Z594 u108 108),Z3983,(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1365 u28 28),Z2382,Z3352⟩,⟨⟨Z777,Z4083,Z777,Z777⟩,(R u30 Z1608 30),Z2560,Z3574⟩⟩,⟨⟨⟨Z287,Z3787,Z287,Z287⟩,Z980,(R u37 (R u7 Z1973 7) 37),(R u56 Z2811 56)⟩,⟨⟨(R u26 Z459 26),Z3922,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u71 Z1171 71),Z2227,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z652,Z4003,Z652,Z652⟩,(R (R Z1441 u90 90) u96 96),Z2420,Z3412⟩,⟨⟨(R u1 Z817 1),Z4115,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1734 u36 36),Z2618,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2077240 ok2077240)
