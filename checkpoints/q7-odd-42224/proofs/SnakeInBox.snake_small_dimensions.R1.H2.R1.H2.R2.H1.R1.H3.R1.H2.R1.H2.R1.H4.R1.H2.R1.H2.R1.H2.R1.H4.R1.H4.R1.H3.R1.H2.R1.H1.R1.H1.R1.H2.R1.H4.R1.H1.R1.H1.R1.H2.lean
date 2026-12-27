import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2476087 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131952938975276) (lf 155653) (lf 155653)) (lf 30239724216359) (lf 5436448837) (lf 62129856929839)) (node (node (lf 112711552966797) (lf 16913129596) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 52232641470487) (lf 8389615723)) (node (lf 84022336846697872777953286) (lf 104465954168998) (lf 9298167940976811344028) (lf 3178801)) (node (lf 10805829783) (lf 1613893) (lf 62129454243913) (lf 14362402902))) (node (node (node (lf 2483200005) (lf 548922) (lf 2483200005) (lf 2483200005)) (lf 8486285992611741450374) (lf 647239) (lf 140203773452463)) (node (node (lf 3288604689) (lf 16107995248) (lf 3288604689) (lf 3288604689)) (lf 26941055115281) (lf 119311441764553) (lf 572024230805094462)) (node (lf 18143619768341) (lf 532509) (lf 123710025162911) (lf 3195211)) (node (lf 35736342700049) (lf 7822338331541218279556) (lf 132506789388457) (lf 13892780056))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 101553310987325458780586000) (lf 132506789224625)) (node (lf 1812127763) (lf 106114751766673) (lf 14967087323) (lf 3252619)) (node (lf 7969822190145161576584) (lf 69823216705591) (lf 53332622835744) (lf 3342687)) (node (lf 123708011454621) (lf 468418346611163204) (lf 16040943787) (lf 117658213859356))) (node (node (node (lf 92918464454789) (lf 16107724912) (lf 92918464454789) (lf 92918464454789)) (lf 3288703013) (lf 6107603027) (lf 679987)) (node (lf 5704425477) (lf 417829) (lf 68725718556749) (lf 3211543)) (node (lf 121506840682637) (lf 4362592305) (lf 61029942616135) (lf 3219847)) (node (lf 24741763391493) (lf 8560226109437932765320) (lf 139104396091621) (lf 15302197288)))) (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 7315497029) (lf 69826438324327)) (node (node (lf 385041) (lf 131955623329876) (lf 385041) (lf 385041)) (lf 16040468655) (lf 531476438915366934) (lf 8523833403)) (node (lf 100615582834835) (lf 106115288719529) (lf 53332690034775) (lf 3277119)) (node (lf 12819095707) (lf 46734412128261) (lf 57731273269289) (lf 15436144742))) (node (node (node (lf 10000343173) (lf 1695802) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 1695943) (lf 9372022478413690945710)) (node (node (lf 9731940489) (lf 139653412798566) (lf 9731940489) (lf 9731940489)) (lf 62125695639569) (lf 119311441666201) (lf 140203773386943)) (node (lf 13745371906056) (lf 1024045) (lf 140202699612319) (lf 3178833)) (node (lf 87046201075363972919820312) (lf 98530627489893313900199942) (lf 1080992019110232232) (lf 138548666662936))) (node (node (node (lf 1630343) (lf 138551351017536) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 132506252353741) (lf 1085498367919390896)) (node (lf 84672462880915) (lf 132504104607913) (lf 1810525) (lf 3350935)) (node (lf 10404368998033204142098) (lf 69823216672799) (lf 1013431976714764496) (lf 3342691)) (node (lf 1335331) (lf 110514274869385) (lf 62129722712109) (lf 131951865233436))) (node (node (node (lf 110511187435657) (lf 116561655005256) (lf 110511187435657) (lf 110511187435657)) (lf 130304007577741) (lf 1744981) (lf 1876181)) (node (lf 117108525703317) (lf 34638307680279) (lf 139103322218715) (lf 3244315)) (node (lf 990879889489084556) (lf 869299194036617376) (lf 4353927054535982596134) (lf 11274616839)) (node (lf 95119098552483) (lf 876621) (lf 139104396091565) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 116560447045686) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 14027432077) (lf 110621361574202983892762670)) (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 122609976533143) (lf 8389501021)) (node (lf 118209782161559) (lf 101717040758936) (lf 69825498701855) (lf 3195205)) (node (lf 14966841503) (lf 125907840344261) (lf 7047028777) (lf 17046757502))) (node (node (node (lf 11074117765) (lf 1867834) (lf 11074117765) (lf 11074117765)) (lf 468396903785332744) (lf 53331750395977) (lf 62129722499121)) (node (lf 10805715081) (lf 106114751783085) (lf 1008925627905638600) (lf 140203706269886)) (node (lf 88520954929289) (lf 1564735) (lf 9371954918370892693662) (lf 3244381)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 7315742819) (lf 100066027552796))) (node (node (node (lf 40134925950981) (lf 14227767363) (lf 40134925950981) (lf 40134925950981)) (lf 96218878664867) (lf 123709085524113) (lf 974947)) (node (lf 5704425491) (lf 483379) (lf 68725718605909) (lf 3326217)) (node (lf 119857371898002) (lf 106115691372703) (lf 1013431976446263456) (lf 3342701)) (node (lf 11208532131) (lf 128107132035269) (lf 13429734148749316948012) (lf 100066832859176))) (node (node (node (lf 7379382255801213173892) (lf 139651399532616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693907596) (lf 50583239802948) (lf 974903)) (node (lf 17044108140563) (lf 531458844581576742) (lf 139103322218709) (lf 3277089)) (node (lf 4228128799) (lf 869299194036617376) (lf 130857454854342) (lf 12214919222)) (node (lf 125905692598437) (lf 1679555) (lf 130307497500845) (lf 11543273516)))) (node (node (node (node (lf 873787397950718084) (lf 126456051843126) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 15906611405) (lf 132507192058031)) (node (node (lf 1187857) (lf 15302656096) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 118761685827734) (lf 2089087)) (node (lf 118209782210711) (lf 483357) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 53328528793625) (lf 125907571875973) (lf 132506789404873) (lf 100065759117336))) (node (node (node (lf 1105927) (lf 17046683706) (lf 1105927) (lf 1105927)) (lf 128104447402149) (lf 62128917192777) (lf 508966138500743216)) (node (lf 14027071633) (lf 132504104607919) (lf 1794139) (lf 3187075)) (node (lf 6789122479188201341064) (lf 35738356211743) (lf 53332690051105) (lf 3211615)) (node (lf 106113677893785) (lf 44535120453701) (lf 7449960491) (lf 13087506460))) (node (node (node (lf 40134926082057) (lf 1867843) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 8265082710607389065360) (lf 1007699)) (node (lf 1677893637) (lf 3691405347) (lf 68725987057749) (lf 3244303)) (node (lf 6241361941) (lf 140200551833775) (lf 13060772241828601151522) (lf 3309935)) (node (lf 24741763391523) (lf 119311039013001) (lf 132507057873069) (lf 109962437656616))) (node (node (node (lf 24740957888517) (lf 1867983) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 121510599237829) (lf 7986798679)) (node (lf 47830836387863) (lf 105015777091751) (lf 139103322218653) (lf 3227943)) (node (lf 4228112407) (lf 680003) (lf 1071984270166769830) (lf 1105987)) (node (lf 1368103) (lf 1794243) (lf 9298240007368015970476) (lf 13892943916))))) (node (node (node (node (node (lf 286725) (lf 138550008840236) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 6241787981) (lf 69826572574823)) (node (node (lf 918820095555379332) (lf 17047347326) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 47834326425623) (lf 8389615707)) (node (lf 84023517438318590189256710) (lf 104465954168982) (lf 9298154428528259072156) (lf 3309873)) (node (lf 12819112095) (lf 46734412161093) (lf 62129454243881) (lf 15033491552))) (node (node (node (lf 4630683653) (lf 1597498) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 778319) (lf 9372026984762366017742)) (node (node (lf 5436088337) (lf 16913301628) (lf 5436088337) (lf 5436088337)) (lf 62125695672361) (lf 119311441764505) (lf 572024230804963390)) (node (lf 13745439023113) (lf 1024065) (lf 140202833862815) (lf 3244363)) (node (lf 53328528744465) (lf 8412670172895966150788) (lf 128108474212521) (lf 116558433779736))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 101553901283135817486237712) (lf 1085498367919587536)) (node (lf 10134659219) (lf 132504104607917) (lf 14832853147) (lf 3285391)) (node (lf 7969822190145161560200) (lf 69823216705583) (lf 53332488618016) (lf 3195235)) (node (lf 106113677861009) (lf 468414498119122952) (lf 130857723322538) (lf 123155772080156))) (node (node (node (lf 92919001325701) (lf 16912449603) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 5704933395) (lf 549504032302579762)) (node (lf 86321931657363) (lf 303125) (lf 105181121531399715726917660) (lf 3227927)) (node (lf 121506572181645) (lf 4362592289) (lf 61029808365639) (lf 10201653272)) (node (lf 2751766533) (lf 8560262138234951729288) (lf 132507057823949) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 7315628109) (lf 69826438324271)) (node (node (lf 9961593105864873607174) (lf 138552693194836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 531472590289027094) (lf 8255266875)) (node (lf 118207768879251) (lf 106115288719513) (lf 69825498701915) (lf 3326271)) (node (lf 14966579355) (lf 11953832472922519257092) (lf 7584161865) (lf 16107233392))) (node (node (node (lf 11074084997) (lf 14227767354) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 1827023) (lf 1974385)) (node (node (lf 10805715085) (lf 138554572243056) (lf 10805715085) (lf 10805715085)) (lf 91880723694654925561987088) (lf 123709622493337) (lf 17114710238)) (node (lf 17593863946248) (lf 1024029) (lf 140202699579551) (lf 3211601)) (node (lf 87046201075363972919820304) (lf 98531217785703672605851654) (lf 1080992018976014504) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 123709085556881) (lf 1085498367650955440)) (node (lf 1220629) (lf 132503030800529) (lf 53332555817045) (lf 3178761)) (node (lf 87421711769747) (lf 96111964126363120197550110) (lf 8302034753247350751392) (lf 3178861)) (node (lf 2617548835) (lf 114912455614601) (lf 68727060930637) (lf 138548935098396))) (node (node (node (lf 110512261177481) (lf 15302459464) (lf 110512261177481) (lf 110512261177481)) (lf 792728653582860428) (lf 51132995625029) (lf 1040503)) (node (lf 117108257235077) (lf 30239992635415) (lf 123709890977949) (lf 3178785)) (node (lf 990879889489035404) (lf 106115624272048) (lf 4353900032388126785574) (lf 11275395112)) (node (lf 125905424130211) (lf 876635) (lf 132507057627309) (lf 100067101294636)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 127004935774371) (lf 14832738501) (lf 132507192090855)) (node (node (lf 1302663) (lf 131955757547606) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 122060287959238) (lf 68727664902236)) (node (lf 100615985488019) (lf 4501284809600976371738) (lf 69825364451415) (lf 3227973)) (node (lf 8191210140627843104918) (lf 112713432342661) (lf 132506789404901) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 15435874362) (lf 13221601413) (lf 13221601413)) (lf 468400752277372936) (lf 62127843418185) (lf 508967238281003088)) (node (lf 11879456905) (lf 132503030849709) (lf 1008925627905638552) (lf 140203706269886)) (node (lf 119307817394327) (lf 35738356244535) (lf 9371950412022486253726) (lf 3277149)) (node (lf 106113677910169) (lf 8486430125394151096454) (lf 8255283307) (lf 10469457948))) (node (node (node (lf 22541666230281) (lf 14228676692) (lf 22541666230281) (lf 22541666230281)) (lf 129204361732267) (lf 132505178546321) (lf 974931)) (node (lf 15944596496389) (lf 417827) (lf 51133398294557) (lf 3244301)) (node (lf 1286173) (lf 140200686117047) (lf 1013430876934635680) (lf 3211631)) (node (lf 11476967587) (lf 114912455598217) (lf 13429788191944845393964) (lf 11274764328))) (node (node (node (lf 7379454313395251101828) (lf 14228774996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1062944631225090188) (lf 50583239802900) (lf 8523800679)) (node (lf 30238247673875) (lf 531458844581576726) (lf 123709890928797) (lf 3326241)) (node (lf 6375612447) (lf 106115221553312) (lf 130857454854310) (lf 475143)) (node (lf 125905424130181) (lf 1794253) (lf 139104127393965) (lf 13087637548)))) (node (node (node (node (lf 1409359877) (lf 138550679928886) (lf 1409359877) (lf 1409359877)) (lf 127005875298467) (lf 14832738445) (lf 140203907735727)) (node (node (lf 2214731785) (lf 138553498501216) (lf 2214731785) (lf 2214731785)) (lf 26941189365801) (lf 999917878962077846) (lf 69827243663423)) (node (lf 6715326495144419672198) (lf 1024059) (lf 123710025195735) (lf 3260743)) (node (lf 18143888220177) (lf 125908377247941) (lf 132506789404841) (lf 10201022488))) (node (node (node (lf 73735) (lf 13087801408) (lf 73735) (lf 73735)) (lf 101716168335497) (lf 53331750363153) (lf 132507192107217)) (node (lf 14027202705) (lf 106114751766697) (lf 6376104027) (lf 3195139)) (node (lf 7969714099905612644488) (lf 69823350956087) (lf 53332555735073) (lf 3244383)) (node (lf 123705863938201) (lf 40136939708425) (lf 4501501009324950700074) (lf 10469629980))) (node (node (node (lf 79790579942186610048679940) (lf 1867971) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128654404575394) (lf 8855378520966094717072) (lf 1007667)) (node (lf 46730922074117) (lf 3691405331) (lf 53332555767837) (lf 3260687)) (node (lf 88521223397517) (lf 140200551833759) (lf 15638241445) (lf 3342703)) (node (lf 2751766563) (lf 128107132035209) (lf 139104127639781) (lf 13892911144))) (node (node (node (lf 9887797121271134789636) (lf 15436734566) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228259887) (lf 121510330671253) (lf 7986798647)) (node (lf 47832447000599) (lf 101717107859607) (lf 139103053652125) (lf 3309863)) (node (lf 6375596055) (lf 811075) (lf 130857387475110) (lf 13422878792)) (node (lf 25841275035683) (lf 1925315) (lf 1957999) (lf 116559775957036))))) (node (node (node (node (node (lf 286739) (lf 139649520484396) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 7315529805) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 117661971955796) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 52232641372183) (lf 8523833451)) (node (lf 84023517546408279781031942) (lf 101167352037526) (lf 9298167940976408625308) (lf 3195197)) (node (lf 14966595743) (lf 42336097181701) (lf 7047274569) (lf 1867783))) (node (node (node (lf 4630814725) (lf 13422362682) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 909391) (lf 8855513644349823500462)) (node (node (lf 5436219409) (lf 17047519358) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 123709622509769) (lf 572024230268092478)) (node (lf 18143619751945) (lf 8389140525) (lf 140202699612375) (lf 3260747)) (node (lf 53330676293657) (lf 1630279) (lf 132506789159081) (lf 117657945423896))) (node (node (node (lf 1237127) (lf 15302393920) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 123709085556937) (lf 1085498367919587504)) (node (lf 10403094675) (lf 132503030833297) (lf 14967070875) (lf 3293443)) (node (lf 50031738724379) (lf 69823216705567) (lf 123710025212113) (lf 3228003)) (node (lf 123708011454617) (lf 468418346611163144) (lf 1941613) (lf 15302098972))) (node (node (node (lf 110511187370117) (lf 16913031292) (lf 110511187370117) (lf 110511187370117)) (lf 3020201997) (lf 6107619411) (lf 2072805)) (node (lf 117108257235091) (lf 3355738132) (lf 105181121517887267174711324) (lf 3277079)) (node (lf 720662262378037388) (lf 35738356162593) (lf 61029808136231) (lf 10469212167)) (node (lf 3020201989) (lf 8560262142083443769480) (lf 132507057823917) (lf 131952670539816)))) (node (node (node (node (lf 1335429) (lf 109963377180726) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 14832771277) (lf 69826438291503)) (node (node (lf 1187975) (lf 139652204838996) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 531476438915268630) (lf 2072701)) (node (lf 100615985504407) (lf 101717107875993) (lf 69825498701911) (lf 3350935)) (node (lf 12819095703) (lf 11953868503918561476612) (lf 7584161833) (lf 16912449543))) (node (node (node (lf 13221568645) (lf 14362001466) (lf 13221568645) (lf 13221568645)) (lf 216195324652584968) (lf 1958095) (lf 62129856946257)) (node (node (lf 11879456909) (lf 139654083887216) (lf 11879456909) (lf 11879456909)) (lf 91882494649641645491191824) (lf 119311307448473) (lf 17114710206)) (node (lf 17593863929864) (lf 8388976669) (lf 8265145767599913156766) (lf 3342673)) (node (lf 88521357631641) (lf 98531217821735768159698950) (lf 1925227) (lf 92369446043676))) (node (node (node (lf 22541666164741) (lf 13422362691) (lf 22541666164741) (lf 22541666164741)) (lf 58827831894059) (lf 132505178579089) (lf 1085497268139327664)) (node (lf 1677893651) (lf 132504104607889) (lf 68725987057755) (lf 3211529)) (node (lf 120407194837147) (lf 96114251527134608856825886) (lf 1013431976714764448) (lf 3195245)) (node (lf 6644080675) (lf 128107668906183) (lf 68727060930605) (lf 139648446742556))) (node (node (node (lf 110512261243017) (lf 131954818023496) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907620) (lf 46734814781461) (lf 974951)) (node (lf 954846693886673028) (lf 34638307581975) (lf 139103053766813) (lf 3211553)) (node (lf 1302559) (lf 106115624272032) (lf 4353927054535982366758) (lf 11543830572)) (node (lf 125905692565667) (lf 12175328519692063703106) (lf 139104127590605) (lf 11543199788)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 15906480325) (lf 140203907735787)) (node (node (lf 1433735) (lf 138552827412566) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 999917878962077846) (lf 16980484317)) (node (lf 118208171532435) (lf 532539) (lf 69825364418591) (lf 3342661)) (node (lf 1318945) (lf 125908377215173) (lf 128108608659657) (lf 92369177608216))) (node (node (node (lf 11074183301) (lf 16107044922) (lf 11074183301) (lf 11074183301)) (lf 468400752277356552) (lf 62128917192781) (lf 508967238281003056)) (node (lf 14026940553) (lf 106114751783081) (lf 977398781112287384) (lf 140203706269886)) (node (lf 119309428007061) (lf 69823350956091) (lf 1843297) (lf 3342685)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 7449960547) (lf 105563585773596))) (node (node (node (lf 40133852274697) (lf 14362001475) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498147) (lf 132506252353681) (lf 974899)) (node (lf 1946361877) (lf 417811) (lf 68725718605853) (lf 3162383)) (node (lf 2214830101) (lf 140200686117039) (lf 7181492323) (lf 3244399)) (node (lf 11476983971) (lf 119310502109321) (lf 132507057873125) (lf 105564391079976))) (node (node (node (lf 7379454317793297612932) (lf 14362992726) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1062946280693858444) (lf 46734747664404) (lf 8523800663)) (node (lf 47830433718291) (lf 531454995955236886) (lf 139103322218701) (lf 3178789)) (node (lf 2080595991) (lf 565315) (lf 1071984270166769830) (lf 1105978)) (node (lf 125905692565637) (lf 1925325) (lf 9298240007368016167116) (lf 109962706092076)))) (node (node (node (node (lf 2483101701) (lf 139650191573046) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 8707854109071898083468) (lf 140203773485287)) (node (node (lf 3288473609) (lf 139653010145376) (lf 3288473609) (lf 3288473609)) (lf 62125695688745) (lf 122060220711062) (lf 69826438225983)) (node (lf 7896026205551422750854) (lf 3959791645) (lf 140202833862875) (lf 3342663)) (node (lf 53328528777241) (lf 125907840311429) (lf 128108608430249) (lf 10201096216))) (node (node (node (lf 188423) (lf 109964048269376) (lf 188423) (lf 188423)) (lf 97318121808009) (lf 62127843385361) (lf 132507192107185)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 6376087579) (lf 3219847)) (node (lf 7969822190145161576596) (lf 34638576148527) (lf 53332622934096) (lf 3277151)) (node (lf 106113677893777) (lf 44535120453641) (lf 16040960235) (lf 13892812828))) (node (node (node (lf 79791760533807327459983364) (lf 15435874371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128654538793122) (lf 8855446076609906966672) (lf 811091)) (node (lf 5704458261) (lf 3959840803) (lf 68725987057741) (lf 3293455)) (node (lf 121506572230805) (lf 1144019320927797406) (lf 1062977070777794724) (lf 3252619)) (node (lf 3020202019) (lf 8560262142083443769540) (lf 130307900350637) (lf 116559507521576))) (node (node (node (lf 95118293082253) (lf 16107823216) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 990910679573102740) (lf 7986667575)) (node (lf 47832446984211) (lf 105015642742935) (lf 9298167940976811344076) (lf 3195179)) (node (lf 6375858207) (lf 1614019) (lf 1908841) (lf 1105999)) (node (lf 30239321546787) (lf 1925339) (lf 62129856929895) (lf 117659287601196))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214288438) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 6241755205) (lf 69826572574767)) (node (node (lf 253969) (lf 15302557780) (lf 253969) (lf 253969)) (lf 11879702695) (lf 531476438915366982) (lf 8523833435)) (node (lf 87421443301523) (lf 855785096552431766) (lf 1826911) (lf 3211583)) (node (lf 10671579287) (lf 46734143692805) (lf 7047274537) (lf 1867911))) (node (node (node (lf 2508919334607006007301) (lf 647226) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 26940786663461) (lf 1712335) (lf 9372026984762365821102)) (node (node (lf 2951695242168969035784) (lf 138553901154406) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 62126769446953) (lf 123709622509721) (lf 572022031244836926)) (node (lf 17593863946260) (lf 368669) (lf 122610245099679) (lf 3342667)) (node (lf 87045020344130017658339344) (lf 56630687899719) (lf 1080992019110461640) (lf 15302066200))) (node (node (node (lf 1368199) (lf 126456722931776) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 132505178579145) (lf 8892402629997261095088)) (node (lf 10403111059) (lf 106114751733905) (lf 122060556427418) (lf 3326211)) (node (lf 10404224882845128286226) (lf 69823216672815) (lf 123709622460577) (lf 3260771)) (node (lf 123708011454609) (lf 468418346611146760) (lf 68727060930667) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 97318390243469) (lf 5839151123) (lf 2072789)) (node (lf 86321931657349) (lf 1499191) (lf 123709890978005) (lf 3195163)) (node (lf 990879889489084564) (lf 106115691389105) (lf 4353927054535982596166) (lf 10470088732)) (node (lf 10773096719422698307588) (lf 745549) (lf 139104396091597) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 13893025846) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 1302673) (lf 15302574166) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 122610110881991) (lf 8389615725)) (node (lf 118208171548823) (lf 106115288604825) (lf 53332690001951) (lf 3178821)) (node (lf 14966579351) (lf 117111747322053) (lf 62129453998121) (lf 16912539772))) (node (node (node (lf 10000375941) (lf 15033172026) (lf 10000375941) (lf 10000375941)) (lf 468400752277372964) (lf 1712209) (lf 62129856946225)) (node (node (lf 14026940557) (lf 139654889193596) (lf 14026940557) (lf 14026940557)) (lf 97318524526761) (lf 123709622395033) (lf 17114579134)) (node (lf 88520954929301) (lf 11658900736126495326236) (lf 9371954918371161129118) (lf 3195229)) (node (lf 106113677910173) (lf 127008023060679) (lf 7449976939) (lf 94568469331996))) (node (node (node (lf 40133852209157) (lf 13423370312) (lf 40133852209157) (lf 40133852209157)) (lf 10994736874783114616866) (lf 132506252353737) (lf 1007735)) (node (lf 46730922074131) (lf 450611) (lf 53332555816989) (lf 3227913)) (node (lf 120407060603027) (lf 106115691372719) (lf 1013431976714698912) (lf 3244397)) (node (lf 3615787041520735256611) (lf 128106595147913) (lf 62129722466349) (lf 94569274638376))) (node (node (node (lf 6198790635083801870468) (lf 138551887888456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707655931444491223180) (lf 51132995510293) (lf 974935)) (node (lf 1237015) (lf 279253416822489110) (lf 123709890928845) (lf 3244321)) (node (lf 2214846487) (lf 106115624206496) (lf 131407143297191) (lf 12214255623)) (node (lf 95119098552453) (lf 1695949) (lf 139104127590573) (lf 105564659515436)))) (node (node (node (node (lf 1597603) (lf 15302311990) (lf 1597603) (lf 1597603)) (lf 127005338443943) (lf 13758931085) (lf 140203907735783)) (node (node (lf 927837191354318982) (lf 139652339056726) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 122060287959190) (lf 16980476124)) (node (lf 118209782145171) (lf 483373) (lf 105784551419033653416149022) (lf 3211591)) (node (lf 53328528793629) (lf 117111478853765) (lf 128108608659625) (lf 94568200896536))) (node (node (node (lf 13221798021) (lf 16912449594) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 53331750395921) (lf 508967238012370992)) (node (lf 11879587985) (lf 132503030849705) (lf 1008925627771322520) (lf 3162371)) (node (lf 119309428007049) (lf 35738356211759) (lf 53332690051153) (lf 3162463)) (node (lf 88521223381137) (lf 1646665) (lf 8255299691) (lf 10469531676))) (node (node (node (lf 40134926016521) (lf 14362894422) (lf 40134926016521) (lf 40134926016521)) (lf 95669055742114) (lf 8855446076609906966728) (lf 1007715)) (node (lf 46731190542357) (lf 3959873587) (lf 53332555767885) (lf 3211535)) (node (lf 6241394717) (lf 140200686117023) (lf 6913024035) (lf 3285391)) (node (lf 1351717) (lf 128107668971721) (lf 139104396091627) (lf 13087604776))) (node (node (node (lf 1155085) (lf 1867855) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 50583239688212) (lf 8523800631)) (node (lf 30238650343447) (lf 531458844581478422) (lf 123709890863261) (lf 3211559)) (node (lf 6375596059) (lf 581699) (lf 127558852591782) (lf 12886007872)) (node (lf 1026915284114751620) (lf 1794255) (lf 8855504637150434525356) (lf 11543371820)))) (node (node (node (node (lf 4630585349) (lf 12885426234) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 663631) (lf 131407411994799)) (node (node (lf 5435957257) (lf 15436906598) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 123709622509781) (lf 572024230805094494)) (node (lf 1253401) (lf 532525) (lf 140202833862871) (lf 3162443)) (node (lf 53328528777233) (lf 125908377182341) (lf 132506789388489) (lf 109961363914776))) (node (node (node (lf 319495) (lf 116561118134336) (lf 319495) (lf 319495)) (lf 128104984289445) (lf 62128917192721) (lf 132507191877809)) (node (lf 1543675923) (lf 132503030833321) (lf 4501428942933745877018) (lf 3227907)) (node (lf 7969822186296669536392) (lf 34638576148511) (lf 53332622934048) (lf 3318163)) (node (lf 123705863938193) (lf 44535120437257) (lf 15906726059) (lf 116558702215196))) (node (node (node (lf 79791760605864921497911300) (lf 15436636262) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1417261) (lf 5839167571) (lf 811059)) (node (lf 5704491029) (lf 3959840787) (lf 53332555702301) (lf 3326223)) (node (lf 121506572230797) (lf 1581121) (lf 1892455) (lf 3187075)) (node (lf 3020234789) (lf 7969930299079227113608) (lf 139104127639725) (lf 117659019165736))) (node (node (node (lf 95118293049477) (lf 16912449615) (lf 95118293049477) (lf 95118293049477)) (lf 7449468971) (lf 1761367) (lf 8523849851)) (node (lf 47832447049751) (lf 855785096552431766) (lf 8265136760400524181660) (lf 3309867)) (node (lf 3468267126628559306774) (lf 1630403) (lf 7584161895) (lf 14228185172)) (node (lf 56627600613411) (lf 1053962173398220994) (lf 69826572574827) (lf 15302230060))))))
set_option maxRecDepth 524288 in
private def p2476087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c2a8850706360dbc402c33113b620e2281c0bd083601f428147af8d1a11a422782c313e2169432685d9143d0e8e1be83a28edb2804402866b0cfe1fe43b687f30fe2113c31583b709920cac3d781c111c61a4c2d685d10ffa12942a885070a421a8c4a88a1786620dba2e8c45f0e2611cc20480e10ba20e2c4ea874e9403285c500832b0f5d285e234868d13e2113c1618a17143f0c6c1958a1d9046238c3d94a1b808a010c3b3892d0ec5283e19587b09403113c3fc876d0fe613ac4718615141e0b345004a0f8ff21fcc507859f0ffd28660ca836e93e30fbc1fb89f102a6140a4f8c44f058610ac4f887bd0b4a07041b98551095e0c4250bc6150bb219224fcc4a513f1285618783729427249404b82b106dd284606e8998927f012c1f2471388be11c2236c46d0812198c1c585b10e221c3c38987610ebe1d7436686b70e9e001c2e881fd045e08c4154805c923f001c20486c707161c3438a489787021572441c18d0191207632c86928f57042c24b461f83e215722a2c3030602043448f449b8cd619bc338861f1106219c3c887ab112e20742cc84a912ba0ebc0888545061625cc24d8069043a24fa507c64b0c9a10642de83fe941b06e40e2850094170cc44fdc5fb0d41257625483af141613f4454c4c10925187e33588a88a8b12bc1d7895d14160f944d983ff0a8a114430f89fb0935282e209840d07b928261a8834f012d27e628f855108a227e2503c38107b9281619888d09407077c3f04a0192a2249429186b293ff037c4cc4903858e240a1adc35906b6025a4fec111028127ee087809693f3249435749f7863620a24fac067017927ce18d87d293e310b4213864a93df0c6c3cd49ed88be122a4f5c3f107f213f2282c31b105d140628283f30a0127a602280490939279e164837093cb1dd404b49e38636207a4f0c0ef0a0e125a12cc5c104b1277e035824893bb1194284848693b719fc35149d980fa06dc0b549d78ebe1adc00349d58eba1c4a4e9c2790c69274606e80df034d273e07d8128939b01b412449cb8b2a15c24e4c4d90c7210e42008682938f03cc09446cf8eba1b3a4e2c6170ae1241e184890693870c8c42547278e4e0fb24e0c2cf05e926fe21d83c4937b035409649bb81ba04b24dcc06d07c526de2aa8557118526d626c8472934f012c4d349b3875e15c24d8c65908e526be07b80f3119126b621c83c693570b9433084729353141c24e49a783f208ca4d2c0fb0cfa0bca45cc2c10562025a155c2ab1172022a4d1c19d0a851b5e36b808a9343062c0a8499f810209ca4cec08b0e521d7c36a499b84320c024ccc45f08e5265e06b898c932b10e42a14117822e0c124c9c6711039264639183ec931f14e4093498d833a26224c5c38108ed262602c812c915319b44544987862a20e24c2c0dd08e9260e06e82e493030b24326497f82620902108c21106011c960f082348d870fb4361872492fb020413a433d84020cf4178497b8516075412e497980b204a24bbc637078217ec1d2857a92eb163c21c83c492e704441824971875e16542bb48d18cf623424b7c03d007e0bd24b6c4190b7e0ffa4b5c1c3058e25a618783708e131b6c3ab870892cf07d40f6801892cb147c1d84963821e125a4b0c5d70c85257e309857092bb146c249495b821a025a4acc2cf05e5255e2e28692856f0adc04b49558cfe1a4a4a9c065072e0f8a4a8c2cd0572025a4a7c0b70512025a341c6930cb21a0c340847308e20fb4070894d87161c7c3af870e8d731ae438f83ec92971d8435d4949876a16741d8494788be12224a2c3c3013e0f02353c66108e91a96353864f0d49250e32a865b0d4524c615d8930928319dc1a082f2925b12bc496493f8a42025a3eac7d5062a1f4a49ec6030c6524ee1d7849c92731c841f649378a461aba49ac807062e1faa499c51f0d5d24c60f48240925f136423b492d837604ea364c3ed0d921c9a495c50d0d4524a619083150f65249e18f83150fd924961aa8357012d248e12481d10495248626c8542923f085404b491d857e07c4125491b86561f9a48cc219048d1c6e3ab871a922f0ebc24c49158c32191a489c37303060daa488c2110609243e1a986ac921b00641be837f07c5242e3388909859e0bc2483c215069e0bfa482c2b5042a0922481c2b5012d0c76196831d106d24062f282c3089e1932373c7610dcd23fe0f885a3048923f625680e5027d23ee26d84768dfb1d8437e485390a6006247cc45f08e923de4118775003123d642281c5113123ce25781c5028123c61a086a291df18142fe88ed81160fb436b87610e4123ae2cb857291d3061c063811a91cf08142b448e58bca0b1413a80af0c99238e27b84eb07fd2386025812a91bf19ec2b4865f05e9237603e827491b71c7436fc08b0d921b7a46cc07d0179235e0ea822291ab0b0c1b748d3836a071c04b48d1840a0bc245bc67b116d233e22f8662919b09d413881d304b9232e2d082cb049602d432648c9800e022c35d87610dad231e00386c18d821afa462c2cf05c9230e00383ed0d7e23063ae8722917f001c36486c6917b21bc45dc31b104922e636a875f0e011b8e0df81b1012d1af60e0836e87f70fec00c41018dae1b6435e86c10d761b8c00381fd020122de10285690cbe0bc245ac0fb091522ce10486050ad122c6244866105e5) (ReplayFast.packedGroup 6 0x17143d987c487b728dc28182bb062228bc26482bb07b60b040e0868306d91ac633f89ab08e611dc349802503b6118c23085cb11851a0e16783310f06129435843db8f420f6c06e84a5133221d2281ca2f0382140c51443db859e1e843ed8a1110ea0f6c43c4503838213ac26484690d1a140c34187790f061af23d9c5a30ab91e0e1988925059e0bcc18d80ef0f3620d441c89a50cfe20b435089170c0620ca3bcc2cf094a0dbc19886b186361e6c4d2882c8d07109c21487a101ba11cc23b845f070221d425288790b460f72281c45100d6140a1e5c9f10d1a11a450683cb08db19c450f89930ee2203c4fc43cb87ee1a342348a0d095e1a0c15d877905820ac414c83cb146e12bc3468469141a132418d88350fa61dd42c6809708da20e429185510d6215e621785fb0c6d11b62c6831b10420b3c4b784af023e0edc33f869308da20b40878521092a0e941d7878310650f6e214842b092a03bc17a81f9040a25c443d43cb895e1a342348a0d06620d9c3d98779012e249451b8191031a154447983cb07b60b3c18d8a230af220e23d9c045008623ca341c6830d1a11a451e4783840a180c2b6446d859e1c4c4cc80e101a20b8c236468387ee1a0a3bec31b10691a0e18d832b0f660cac08f868312ae286a341c31b0d1a11a43418331095e28344ab8779124a201441a88071072141c16782f105e619fc35081f901de17ec301892d106620c42ca8551079615d23bcc42b084e1542341c4af141a114403485030982154201cc32913c60fdc1db84c900721a0c3f887f70fd620043cb80dd118a11cc23b865908c2009434985c70edb172c4a683ec8d07132434186530ce21e643b1c0dd08e51a0e346846907de14041db84c913161db43bc81af0d060a6415d82b10ec6025a341c68d08d214043bc8161032a0edc264831b0f3620d44178821104e037449089ab086a075c51386828ef3132418d83b712ba0a6415d879b106a201c4178821104e1f4c06e858d135611cc23b802503b6118c48f47638efa1de43c1878b0ec61dac06e858d135611cc23b802503b6118c3b8891f859e25bc48f89c892bb262c18d8369062225742d188308edb1a342348501037a0b0403e8a2b0ed9262e346846907de132446c862d86620c6c3ba879b106a201c41788210ee6209c49280dd059e0bc41798839135611dc33f86a1004a072c349862d0c0e24840d189ae91b31a342348501012206f4160807d12ae059426184fd07ea10644664039865200e44f8468f809604ea01cc68d08d2278c506832907ee23645168a3f05760ac401c815d8ce228da01cc299023e0edc26485050072012c18d8a37106a1f4c4108773104e1634119868f106207e41028a35105900e614c868d08d20fbc519811f076e13240ae804500721df43bc80490f061e2c3b8876b0d1e1e04254813b07be032c4c5415d89920c6c14c811f0d1a11a41f78501076e025c51b88350fa620bc4108773104e1634347882d0952043c09d80cb02ba11cc23b81930cb22724283852b0a7a20e4316869e8d1f16344cc868f05c608d2347c58d059e1c4c4cc89c9003e0344171868f08d928fe4f1868d08d2236451eca0d06dd28ee14e82a914730d34384c70901151b6e3ab86da946f0c6c4034a3592e220ca519c40d08b928c621f82a90c6d28b646c868d08d22834160836e91b31a342348a0d0992236451682bb06ce28c40228043028204e425480cb13321e02518c68d08d20fbc4928a24945b23645168a2f86361dd2516c68d08d228341f7892506e60c3c512c9930662288c18d8807100a0b3c1788a0103f225c441848d98d1a11a42808a0d058201a403e876d817a103427e84c302ca1a3423489570a010fde26483f711b21db41618a24945706f4035889786220da23b6c4c90eda0fdc46c88970086012c346846907de0cc4515892513260c6c403879b105e20843b9882710720b3c17882f301ba26ec33f86a1118a11dc0d18283039600944d74a2b89921db41fb88d9112e1a342348501058606f40358a2986220dca46cc7eb0f2e037446281d708e611dc32c83810d2617143ff859f0ab9225e3b683f70d1a11a41f7850109920b0c46c8897144b2894188836a944f171413a4a258b4a2576264831b0f36201c06e88c508e611dc0eb865907021a4c2e2855d1061255e26480cb02c626ac23981d70cb2255c13a48978586257451287710ec6037446281d70f0e11dc2f2859f112d289619889250ba3264c31583b70ba2288c2cc83af0636201c41c82cf0af30bc433f86a103f217ec2bc495d8b4a257402387710ec6091406e81d71189236616181bd11b12576198892512ba264e335899292bb0c6c3cd880701ba0b3c17888c503f2075c12243f793e21db44ae806900da0fdc3468469141a23522e8c31b1042201c41c8a01105a0b3c33f869f08be1a4c33185b50ba125764ae89f186361fb24aec4690eda27c434684690a02283416188d906de0fde08f868d08d20cc41fb8a230b322572511c31b100e1f4c419849b859e23421fbc4690d1a0fbc18d849a87df0fbc1fb84fc943f19bc33888128937126c3ba892489371a3424d8805140320bc41c850d1059236622988d893e31a3450687af859228523b6c46914021db43d789f10622287c0e08a2186560c6c3d94a1f85860dca4f8c2c3089e1a3408f8a0d095e)) (q (ReplayFast.packedGroup 6 0x231407080d1000e1b1c35d870d0ec21d243708559119e040a37cc1d704da0a3404b81890df2059a38fc31b13260cc440388390fa60b3c33f88d10d421c7c41946eb8a6a2854047892513260cc42e2831b100e20e441088270fa60b3c33f86eb106a255426884e105e20bcc46888050d4207f40bd85ff07da1c8c390875d0ec21d1439c851708be156433146eb8bca20c2364c03913c6285404789250ba314144c9833104be00e426c831b100e20e44108773104e1f4c33f89550b8a201435086f50a1614442d780810ba2289441a88250b1a172c4ca86eb01c21b222e8c99309b20c6c41c867f0d4217ec4aa85c51446174422c88310b26191a3d6c31b106117d60b4816b0dea0624062835d02a20a341f983fd07f209ac4b385f48f43168441846f582d209c40c4828d06b9023e048808f00fa27640b480cb01c605441fe84c5119a1bd428286f986e604d42a646f58b8a136437c46b789b226aa0f3c00703ce1adc3af86f48df320744da42c58506072c26884e10a2e1cec39c875d0ec21afc37c8721000e0fb40f1860904190ace16282b3012d1b060a480070d821ba23cbc3ed0c1e1c843b0875280730ca401c89f0805f019c4fa8143083600bc0424039807228823c9c11906051ac626086ae87b7106420d8270807300e41ed89e3063620a435846bd82221252358c7750d7a0b0c15d82b105821e4c3cb830b0f36037441a8153012e24dc358479783821af415882c106da1e4e1a8831b0ecb20a44f246bd8eca1af23b6c76d12a91ac626488210ee6209c41c87d3143a16b43584765863613ac26488290eea208c504807d0eca1e6c06e89ab03ae09d44b6826a8ecb07041f7c30b06e50f6e01c89e30eca0f6c51782c105621a3423483ef0992025c50481af0f260db21edca2f0eca278c01c84c907b60dac3c9c309061614143c1c9ef01ba0c6c4108773104e1f4c3bcc9b50cb21a4c3b6c5cb0b8e1baa3b2c9e3145e1d94161877c8ecb00e44f1868d08d213241ed87650cfe0c6c41a86930b8a1db4506830b06d11db6417868d08d20fbc4f584c90f3603744d589b508ee075c22f838112fa20c441684fd0aba13042cf8593076612dc24947658d1a11a41f7836f037a06bc31780970efa1ad630d86ac8d1f103420c86488c5f0c6c41c43db8d1a11a41f788d91411045606e89aa820317942ae4039865227c451b89e302020f6c01c81151441140e2d08a28822b22ec0a982cf0ce213244b7831b10521dd44118821104e1e6c50e80dd0b5a26ac239847703ae196422f83830d2620b437585c50fa60aec4ab826d04ea094c12a807d02be01fc08a4101946e00e418d882509920c6c195868d08d2278c50683db007220a43ba8a1d0b5a140c14c82c305760ac416088350fa6025c0808839124a24da080c58b0ce20c6c4138821059e25bc08f867f0d2604042e5882d0dd6129c290810f01960b8c34745038ce2288418d8823065620a450e8775059e1a342348a0d06e60c3c28186bd06620bc451181f90c3a1aac4b2857a8a071324338831b0d1a11a450682cf1442255c1b9830f0fa60cac4148a1d0b5a209c410896f023e20e4281867f0d261d9441a858b0b961ad4375882d05c6129c31783310d791a3e09d849500960e9411a8631078918be17986a101de18bc34747658cfe0c6c35e837306620c3c3508a230e3f17ec322859310611a3e34782348dd726ac23981e303b6118c23088c28d6b162c33882cf12de040414e82a90c5e1a7c1ddc5150a2623b2080c671059e25bc22f871313320e1c06882e3046a08bc02b83bb0402122c07f81010115140e26485c50d2619fc43388e30bba22921edc32907b627c2280c32913e10f6e0ae868d08d214044f183ef09920c6c3ba850305860aec15882c1012e06bc1ed862d06220db21edc5030532132401c831b104a278c16188350b1620bc21c86370bf618e42e585c50a7a141c34684690a020fbc3ba82c10562025c0d7816d132a0aec3e9880710620b3c4138773104227ac08f83db0dd6043c0c984c3029613f44b383f50826267c2ae825d0b5207542bd8977074a0e1c35a8975107219fc285869d0d920bc411489aa8dd7141c18d86b31401140e264831b10621a34234850113c60fbc281879b01ba26ac239847703ae19641c086930b8a09d42ae807d02c21bac18883690662262c2c98a228dd70c6c3cd80dd08ee0e044d581d708e6196434985c50aba1684316836e8a071a3423489e3023e283428183db06dd0fde1fb808a8d93034434985c705c60fb439187210eba1d8435f86ed000e27440fe805704611a0e29e83b9090d0f6e2648039063620943e9882f100e20c4167882710421dd44f1868d08d214040a983ef066223644928a2305e60bc441c880502f607e433f850b0d421a4c2fd85af0af615cc1d28593106a26542e5897507da015c38f83db034d140e3468469141a285208ac019012e0454064446d8116069c1fbc6d507b71d7c37543cb8bca187a01cc32909920edc4f183f700720f2c23683db0fe21fdc3f987f910021e5c06e850311c616b44d5847308ee196423080250eda1a4a236c67108da0cac0e087b087b713241ed85038656140c3c987c90eca1edc3dd87ad01ba26ac23981e303b619642318461000e1a4c36385c70b961b22281c32b0f2603744d5847308ee075c32c83810d26) (q (ReplayFast.packedGroup 6 0x1a84306827f018312f406049018d1205ec480494b8daa1b5c38783d908c611cc23a840707151b76344872312821b040d583f70dde1bc41a188c70d42118c306860b0dba198a360c17102e61a8a1fbc3f70355030606086c0929315543a24941884a108c34f472386f21c8a49cc053055210fc0534931824e04b4411804d0dae17d438886e5126204122e7c6890a2224022e4c2a310ca17242e7874490cb18e431a843510c924de34483430c0e1a82498c46308e611d43edc4d707151c863ed8720925b17ec2b94721801e005c00a872092570034076491f8c0619cc34f491d818a03b2482c461099611ca480c3450d451dae007876a91e7066409348e986e60db41a888b88faf003c3eb48e383be1ffa46dc03d007604a246cc3a50bf615c246bc4430d721ca2467c5bd0c49230606b84db08e522ce344886090f71a243db42898512189243ac4cb09ae1c9a433c43b086220ea432c5ff0e89218633a892a8f6f19cc3db485f8d8a1c641d5485b815e09ba3f9c00f0fe5215e217863890a706240c884c6909f17a434b483b8a161444476482380a6068c096481d80b2163c11a480f802a1d1a402c46308e509fe34486a1062609fc2dc808b0eb2183a3fcc43511d91bfe28383a50929001e00386ff049d1fde1a0867705ae1e0c3c582f08fe7005c00a88f68faf005c00a874c8f7301644ba476b802e1daa3c5c2010f151e8625e86c08f1707f43f54789870e11da3c0c1fd03b208c23bfc42111b60eb208ec67705e1031e0c380c702391dee15d89688eef0b4c16a88c680c3018405e476b802a1d7a35dc67d0d7500663c580188ecf1e3c3dc47618eee1d823afc77f10a51d763c0875e8eaf1e243ae474d8ece1d5a3a3c7870e991cfe3c887468e431dac39f470d8ef61c32214c4290f410dfe024837e87ff011c39043b588520ed21d8c42907610ece21483b2875b10841d643ab88420eaa1d4c42107510eb61bb83ac87570ddc1d543a986ee0ea200bc01707fd003e00783fe802b00541ff401990c200623dcc86500311d8641d80188ebf215c00c475d90be00623abc7b900311d3642d80188e8f219c00c473f8fae0062386c84f00310fe61fc801886ff0dfc00c43f187e200621bec37d00311c2e386870a8de71c3437946d18e1a1b42045c73f0115001e39f80068dbb1d5c36e45598eba156238cc75d0e311b663b086d88e8b1d8449c43d98ec20f623a1c7610e991cbe3b0872e8e231d8438847058ec21c1236ac75f0da91cde3af87368ab31d142ac46dd8e8e156236cc7430ab1022e36e808a8dab1b5404546c58db2022a003c6c5000d1fc61538a3a8a8b0c342a247eb807a26ba3cbc4250f2d1f261bd89b68f670c3c3d947c38cf622ca30fc5970c3d1eee25689528f430dfc4a4478385ae25023bcc5a112391db618489048c23167c480420f807e083a105c03f0415083601f820c8ab30dec2ac4443883e110a1c5c3750715183e212860e8a33109430845178846146222dc4230a2d0e361ba838c80bf00ec02f405d8076017202dc03b00b50eb602083ac875701041d543a980820ea2220c41f0881041601e8104820700f4081442d885a253a1d0c37d074101ce021807280df010c0374071808601c2213c42708b51166213845888bb109c22e4457884e115a08ec0450239046e022811a8e430a2c46b4221808e0882312c42d0c49087e023821e8447011c111452f885614ba311c42d0c45189e21686268a6710ac299452d885614b2298c42b0a610ed61bf83b487630dfc1d84629885a18a21d9c37f076501d6021807484b30a3c12c4709808a23a236dc9250db51bd626c878287db163418d8821104e1db433f869107da18d236dc5230af31acc2bc854e811f023c51046c99066161441246bf8a3e153235dc45f01f6122225ac3af13710fb62ff8603096a23041f6462d8b5e1a7a2fac6db011517460818503800e252c37042c586561f0a0a8c4d90ef1023e4fb82c513c611a401c808f02a20dba268c66b0c5d0fb626883ec896b1d1435f82e503c6076c003855908c6198a1a5c709069505461a78351141201f40b4816b018a03b40a8800d006a0ff43d042c593ee28dc04789e31452174404789e300720b141b789e287b31aec00342c588d20b14492835706aa01f40b4816b018a054407683fd001a07bc3d042c586621a3416285f5010201f4167867105e218bc0fc89db0a0e15342a7845b07b223fc3d642c5859e19c423482f105e618bc33f86a113b6141c2a6854f089e12d423f831b084a17ec33882cf0e4225bc29a88210f36037407988c5058a25542e288310a0619122e8c9e3146e0dbc01c89e3011e1eec36485c50dea01f42e8862d0f7711a4492835706aa01f40b4816b0636032c062882f0d6e054407681d707fa00343d0c25d04d518b633883310c5e1b2433f86a10b8a17ec37a807d0636171441784d90c5a1e8432243ef80c20902047c9f7011d0fb627083ec811f278c1f7808e8f6f180c35047b380ce24c2047c9e3011e0dba3a4c20504611c8e1bd86628e430d24179817b13b51c7e2c688a08df318cc31c85ff055223b2375c25504d91b2628284d90636255441c46c789b21a4a047c9e300721b2418d808f124a2854375871f13260cc408f8807107220843b987d3106a0b3c33f82f105e6234440286a103fa141c0bd85ff0df2) (ReplayFast.packedGroup 6 0x207411a822f0d22014c3b5497782de05ec29f433d85ae0cf24b7c2d701ee1fea4b6c97902de26224b2c65d0ad52576161808e92af0bb4119421b843615ca4a4c31b097925061a086a091cb0d0418947038e060ab246ec0a10259182e30586a090fb066407b812a90e717fc350486586d21e4c45c480f86a60c0a400c4e10f17172c3494725824608c236dc37906ea11c216fc2df071518064b7876e8bdf236c3ed88ec897b00143e987e70fc20c5c34b85ef0f9d09fe1a98932828b17f42b34005828a222c3d48837000a15f42c885870b1a228c43788a711560c5442480dd04fe22bc33583c310361e3c44082d1062e0b9440181d705862394504836e87870b5c1a082f1134a07e44b8889484ff185c4e283a5075e225422f866f090e122c28380fb0d660d4c40d4005828a1ea4445878f106e22044008849000a0f0c33580dd05a20c5c172860104fe200c18c81d710360b0c3e588a306de179446e8a0884ff1a24315887f10c61e3416b83410f06234435182f101e6141c0fe820104fe014c411812d1136259405080a30a9e0f6416f844f078e21ba13fc2d706820bc410081fd0d121a8c4a6878301e609fc3f586d70bea0134373873d025a05240ce895687872124457831710060b0c4ed4345809a1c920ecc1d903fa08ba126c2f10f160bca002c7a9111622ac002866b0d1209341a289010b9e1b04351889b0256141c28a80590a9a2254252886e849b19ac49b868910fe037416882e512ba0c640f181db129212f2002c7a91116037442488af0f1e2204002816d062e200c45c89da800b22bc42489e511161ea442488ab115e0934002889b062e200c451878f110221fc431878d08ea0264160836f06620d4c40d82d7134a234417982f1112a229c0fc82010f1625c43bf804d05be0f0c43744758db6284a002c8af109221fc431878d08ea241441182d1062e0b94401831903ae078c0ed80050f9509363c788810ce2206c1a9836f053209340b688b90af30c5c401424d8ce2206c1a9866f112a093444d851f0af120060a2868b862a20da327c235039608ca300c66b129d16ee0ce8126841f083c11940058b7607ec00287270d7222fc387846307162612002c1fb10de241445185ad0c02001431a86370dfa17142178391010210722ddc6df12921a2c393424d81ba11d4411890505a20b9445181db03c6075c43f88630f1a193c32886530cde19b44c28895114e0e0440081fb10de0e2c2ca83af0e1e272c2ae86b90bf6171412685ba900320044a5400588ea07ec34c887f0d16203c00287cb08be23ec26d819d05be0e2c29f870f0e6e145a407c2770f1e220443f868b0c02001431a845f0b8a225429284c7029a22e446e809690031dfc3dc47fb867e0bca3b5c6350c720a0c4ce84408dfb220400b800f002a1d9a0a2c14510561a5c18b87fb0bde221a37cc8730ed505160a2862d8cca1e9a0a2c1450bdb19944184145828a037434b8665114217a416888e305c9066e029819b025910ae21585c98bc217b443e8017001e005400c442b914221e42f38017001e203a19ac5e91315093e3378946834b20042f087fe828b10ac06e866b0b1a1a244a0893712ba236c4a786d70dbe1d040d2897706620cd434b85c50a72051414c836e834b1634335893711b6253c344894112ba1b5c3ed89050df2069412783310d2e1714432829906de14e63328844849f19ac2c6894f0d12236c49b894112ba1b5c3ed86f90c5a1984482819d0dce25b40a485c90dfa1a8c35083130a7217fc12781db022925de3ed89410d461a844a6845b0bfe117c4bb414591b61b7c39686d70fb61a2431c8635133e11042ff89890e8a05141fb442b81ba163434b85c50cca229418a8845085617ec4f2863488571ab4355890f06ae10ac188837305a20b9447187871171279614c89db86e60dbc1a9831093b30d241a386d693a305e409341a180a6068409649c9929a11cc4b3c96912cd26e6117801d046526de02c823090171c8c16b880a935f107c2128636933f100c2008476931717bc450497d883e108c2a04475886a135c31c82dd881211da0fdc29d00b210e411982830c6d001614e88db120a1f6c23a8969000a0b7c0fd866305ba231c4eb89910e1e18044c541fb853a07ec4be42df809a009411a41fb83f607341174005853a001400082df0cc625f64be85b50b6218d24bec29d0d722644387897d131718dc21c838a92fb18142ac497792d21d124b6c00500020b7c4a4496988e6101c23a49678d861ccc271495d8cd6014c09680a3014204a441180890fb6253c46d858d0c7208cc31b82350b5e180c0e5895d0cc20b5c16f8475041e00941ec86f692bb072c3ed868912ba25943a183d9004a078423b840b0ba5259637b873912ae083a4aec1cb08c603cc331820f0db21bda13fc68912820d04468827e828b11840a284d3129a12fa4abc689068226943518931929a116a3edc37906ea11d237cc12d009a262446d86d50e1e1fdc49889990fb623e2316c905128211cc23a84d70a7614e41ba86f90c5a1d124a9c665114925262c689050e46236c36b86c512960f6438c805912f210e41e383c508c603d41c183ad1292198a4a7c6890d822404093494d88c212ec2394939834624e236ec45f08c6140e2818104897b236c344872312821b744c481271202252c1a189370d46)))) (q (q (ReplayFast.packedGroup 6 0x2d405d824885f30be41b740b1816201ba401c1a51006179445544038a7e100c2a04ae3813e18da570c8bf0e392b7e184830093ef0aec047488186120bfa43cc3a7090d05664fb887882ab05640aa853e90f32204332887895bb196448f4adb94e6264256cc1d5043d26f60ce89bc95af03bc2464ad582120c12569c4830ad52b460ef822e85b70b6c07982f4823b0b5c08e4acf84c2231217bc88701ba1e9a177c2f70caa0bba45ac45f1169194632f865105e127864f086a295931b6c06883d89387270c457427383da2b241394acd8cfe2182564c5dd15912b2e2f985df002d2b262f88016937f015c4df411d86820472563c0cf100924d612f8934881f192c2078644958b0ca440d4ac38bae1a5a560c6a3050a1a7a55fca37157b206c53bc665102d29d651b881a820b17d4372810494e7078c0ed88c694e3178c2ea86fc86070c2c1814a61859e19ec10282f4925b07e449645eb8bd6176437e49c980a629823edc7db139127ae1bc89ea94a701544df49af857e29c236ec3790db9252e3ed894a8ed726bc3b549c9884627224f5c65d13d50f0e33b83c294a30b3c4c14a4792fa29da433c42310cd1ac61fe86b08ff31094528441f883e1fe2458c67d1161232601f88c8944b19f451249cb807a272a1ddc423077507ee2c781fa9077108c41d4a2b8cf228aa506c309141916fe00685be90531a1c52946dd807a1b72002c22500091f5e2cb87d680570c2401547f3853a291a3bfc59514e51bae2ee86ea87df0af41f745db80821dfa2e4c59914e90cd62ed85c8834b0cd40d2442990521fca024c04908510ed602483b4876701241d946eb83da1baa55dc953115d05162308463117e0512393c1d50441051638e87270752051255cc0fb0b752ade21c858107812ad62c083a7145728ac2454ab384322ac2556c2c715290fbe0f783ee941b2ab45068a089563165c2bb4aaf91821f2a015c76d042a0ad4557802b04850ec602483b0955f0244038876c8f2728243c98096955b0dac1b682b512292a362c0860315192aae21d8540955310ec1e34aa78cfe1a7a552c0ef13d92a8e022804706092a8610a835906012a7e0f7824a92cb25942454579863615e254ec1f304952a6e33f87b695331ca42214415882a0e8a54bc34110f51ad61aa86b4952b01ac12543cd8ae60f342bd4a9381b2013c0964a918a3a1aba547c6130af500b601683a28167090c05982468faf07cc0f5837f0aed1ef63de87d6951b0e9c33a850d0ace195c34f4a8b8bb21baa52eca5d05e92a264d88692950f213c2648542950b10e429e4a838c0615a2183c10d060d2a0608488fc94ff0444251849894fb132434b44cf899e142c29e4a7b8c420d543564919861a246253cc30d021a050253bc27b0a8614fc052817d0d8924560de891494eb184c4d947758c2615ca364c6130c89041e083813888eb11d42f6883688eb20a43ba86c908ea20d42c6857f10621f4c4198323103e0ca43f682bb0cd220ac510808f032a06bc0de81b9012e1e6c10b89bb009623fa48ac1af012d11d623a86118646207a23ac8310d9215f423a88330b0e1f4c16483290fda17940f88611020209b42e0828f04ba075432683d311fd184616485e503e2191c080826d07a609143bc830907fd11d61af88290eea11d416186110bca20bc334882b1442023c26c8195035e06f42a18097085e2452539c971129226ca364c8250d92162c2c88831106a1f4c191881f059211d4538c5e503e2187c13a8a6f806619a420b83a094ab027404f8638942b132425e442d86a60db41b58a5508591ac626086b1142a1aaa536c01f071929ae2c989c494d3147c3554a67813e026c2a04a6592ca121a531c2cf134929860d1812a919308040fe88c894bf137429e4a5d845204a252dc67b01f60e9c17a86610915296609480cf01b60f624abc95702552426102833b0cee242252bc4cd132129560c0830294a7144c33a86030d3d291e2c18a4694a3181c2ff88ec949f117c526c0dd136900a60148035048d24f621c8581127916fe0f7807f04ea09ac2df825c949707e42b64a4394861fb2524c057087a2912523c6050c6d29162c083a70789290e0f681f511ed290621c8540947f1264249818f0186046a51ec7b70cae159a51dc1df046928d6283854094670e9c2b64a2d8d0a28b2517c45f090d28b634388ec892b03bc24a4a2b8cba159a513c6870d3d1fe621f87f8944b03ec4d286610911263606a898c94470e942464a1d874e159a38ac38b117e1c5250dc4390b1e18da50ac3550c49284e32c898a941b06f4500c2c706e52076151881c93f3104c2ae49f183da07d41fd49eb8ca6117c231856b05970f6438b83a8856f0b2c15b49e58d1220da069c04d01a604b24edc65b0d41256e1858a0906020c0c10e895a939703e407a88c885b30b6416d83d8933b0814119498b8cea143434f48d98cea121c46c869e92930a4c10f48ef887e068c49048018b6a198a3b5c6390c6a10fc21a88ee8deb0d0445943ed85ae0d0446842e1897a0b842be85910b1a2524415879b1062209441a80dd07da20bc191881f0c2211d619487ec87db136435b832908ee075c1c081010fd90b8625e894910561e6c191881f01ba209c3b988290eea0ca43f6808f05320b0c16088b9106a05b437a882f08ea20e433f866b10020fb433082e108e6) (ReplayFast.packedGroup 6 0x121c32c865d0d462b9c2b5477180c6039c0db8139035a025a0dbc067036e04e23abc5e5056609d2393c28b0e4d1cd653382348dc70ddc1bc88550a1a121a35fc98b0ac6198a034c03d00821232021c04300d11a2e286824e89c7136c4ff442d833e2aaa210c7350eb613941f5860e86b71434517415d8842217a008c42d0ce200440ae881a80230d6c2718353002210b433787c702220c0a008c42d002218464f787a8885b0d6c27186710c2210b453b4611802218b2216c3530616011c21644e389c615164228afb09c7199457b444b89c621021adc66b114a19ac41c866b0cca134218fc2cd0c990c160e181b3012d0b160078015002e1d1a13fcaa306b61512034c069012d068618682190609004600882c50cda19c418f81a10fc609fc40c41a1858a004418f86710342047c3e7851f0c2229d428f86110d161dc4355893314f6187430b8925100e112c18c87b08d17199c3458a0f10351a2e24f81c109e61afa308c3530d5d01262bd80490ae50b16162866d10650b16162867110110b161628af68bef0c6c30844ef8d162122162c011034219ac08f82c509de147c33389330d56187430b85bf13d20d64225835a8b7f24a43f4444b89f21b8c34b86650a9e112c05d80af0bee05ac0b485bf123900460d0831f0cda19c441f87cd10320d4c1848211085a004400487568f9b20fc338831f03421f543e688148fab20fc33887d5063e068432987cd1022211c526881a908f19c40d0831f107e1f3453b47c78f8e2252419c847062a20ca404c809062a201a3f4c81f06321ed2277c66f09de210237fc0ef0dfd1f563ea866d0cce29aa3f1c66d0cde22423eac7d50ce21f8c333881a8fc7068418f8af90fc608641a9830905fe011408c815906d51f8e57c831f03421f3e50f87cd84320d4c56f45058a0a22823c8c669106114162c5886a89df19bc271c3151059134618d88ae863f19ac3c8899303422bbc41c8319141a1f32162c987109507ee4f987e6834307ec4f981fb0cd61fa40d086710fa20d4c33787df0cda1f8c32986550fce0c7c35785250e420b1433387dd01ba1d8c17287cf0be629f2162c1fb0cca1f9a0fdc1a109a20b140fd83530ce2205a0fdc1fb058a13444998b00858b19c40d081fb09a20b141af85050072138c44e893289c719bc27184ef1109141633881a103f61344162811f0a0a11a4548835306aa1dc446982e095230b140d081fb09a2141419584690cde047c49987c103820b82282c6710a0a22761a98669102114164998af489a31344162c1fb03420b142828671160224cc1a988168a0b06840fd82c50cd62292162c2c50ce219bc332850489c719bc3368a1f11220d4c4878a910c3a138a282c81b04fe2252271c00f002a005c3ae42c58cd6199445741fb8ca629a40fd84e3149a0b12271c66d09c6227c27188a309c62b2c28244e3913a138a4dac99710dd23062648762913b07ec53486530cca2aba282c1fb14d219ac329889d11821f320fdca6903f603742828653136907ee0fd8afd03f6228c0fd8b031597068453480dd0ce219bc3298655111e205c1a9890f0d5e187429282e50ec61f3c26486970be62b2c00a800f0e8d07ee0fd84e38cca226a0fdcb0314d20374338866f0cda06845848b070cca206c43784e303f622aa40ec1df10392c263368665114d2c1e53484690ce219bc0d0811f0ca6199440d88950f1e25c410e89150ec62c162648004960719ac55d4af58cde1f1a535c2df114d29a63a788870cca27164458843863620aa3a7c74f0fab19a43d642df863620ca0fdc1fb05be1ee23e3c31b10591d3e334872b8cce228a271c617121d11f63e5839b863220da18fc61d121d0b7e41189890332176a10dc39b0be215720d0c7d5034214e44f141a1864620fc29a8af5034219bc3368aef04360b7c28f831f11421aac30b889e863f19b433782df063e1994453861714d10c7e18a883485bf29ac447421b95de20fc29a8af5034219b410d82df063e229c4558599075e271218fc83f094a2bbc28f866d0d560c7c22786170a9213e419087c6863f20fc29a8af50342228216fc665114e11f4455421b8cde19b444a8a1f1122224c2cc8617089e086c4b086ab108614742f38015001e1d720d0c0dd08d2047c32982a70b1a0c84191831f03421d8c4c2896909920b7c4c4819500090b7e16f871113aa1cac398874f0882138c31c83eb0ba52c06337888e94d70ec44488a6b11252bd61918af511460c54333882a95eb199457a48438c2e1664321483f907e210c18a882e907f2be43298aff107e037429c89b510912bfe57a866515f52bf6336889e95f70c54418447d875e29aa1cbc39708f92be63338af795ea278e4f1884895eb0c8c3454af38b2216344364af18bce111c3214aef8cd6212c3358986885b10b44874047808a011c17f4aed913a13e43e64aeb8cca21ba574c17902552b9e0fc890386620bfa3e7ca0311c61f3a25dc5430976145a0acc15912052b2e0ac8aca84e70564139479382b21e4a506c159141924560ac891492b705644ad42b782b20ada432c15910c923a60ac88e8801f0564007401582b2005245cc1591171005e0ac801694130564504435b82b20d6a492c159124915160ac854485670564159495182b22542469c15911a5025e0ac80968dc70564371439d8be207d41ce855c95cb)) (q (ReplayFast.packedGroup 6 0x1b262af8ab485bf1b2416f4247848e0b7a467c55f119d0dde2af8376925b24b416f495f92be0b7a4cdc99b05bd26be55982de906720cc16f486790ce0b7a475c8eb05bd12d625a82de8343068416f404980920b7a393c55f0e4d24ee49d82de879b0f3416f498f95620b7a4b8ca8f05bd1f5e3eb82de8d63157c358495b935e0b7a48bc9b305bd1dfe3bf82de8b93172416f47758eea0b7a46cc8d905bd23ee4ad82de87870f0c16f461f8c3e0b7a479c97105bd229e48b82de843b087416f4217842e0b7a2b7c56f05bd084e10982de875f0ebc16f46198c320b7a310c62105bd187630e82de8c27184c16f421984320b7a2cdc59b05bd165e2cb82de8b3b167416f45958b2a0b7a2ccc59905bd0ffe2af83fe8443157c11046258abe1892111c55f044515ee2bd82de8aeb15d416f45738ae60b7a2bbc57705bd15c62b882de8c47157c31146178c2e0b7a1dac55f076918a62af86288b4f157c2d343b38abe0eca2c9c59305bd16a62af85a88bab1754321478f85921684326478786de0db415d8310882310442134765845e0274118474980b21d2235dc1a314c9025635d80fb131d024e07b88f2811b02343328786811b023418d878e811b024c04680950ec9227e00b825c818b031420b42df85be229c332889e88f701b408888fb120e0c1223cc47908f6050a4d8c09b0789268e21f82a90c71245621c84cf13b6143426f8541085a065c3fc8adf0c6d04ce1828133120d092e036830f049523ee25489fc84ff25ac13f48f180c62a72305c2c30c151cde2f08696868b0a8c1a24177868e05da320c68911e1182e1b789150c36191432486b30a0e10bc3208a190a810efe26d867101ae04b409388fb120a26c429f89a3077e027c07b801f08020e2c38787370daa1ae428b83470c15268e26d89a296070dcc1b6835102b12bf621d853c8d93166436448658b2219bc10283a710ca2b6c4ee856d0a1e197c2ab85550ca20bd414280fd15f920e62d88662848f01b42ce8246827f01b4251830d022229fc4888839027d269e02c89ba9343168c4d34417898a2682019c033082e0e8a580c29d055217d2085c10b09312bf64df88ed0dae10c41ec80510789040e17a82f102f2040a41fc675107d2bee30282030ad92be602b8af5855208ca4a0c6891281296607d845f09161aec17a89a503fa0814100817d02ba0eac0298a590e2d1e2606d8788822716240894aef85520a744764ae988a6192a573c50d0919159e2fe85669573035c55c4a2b94561232448c45f049e121c07e889095c3122424380ff02b92b7e34f86a504f628b2347c5a10d1d2b760bd8958902b167c40a4adb8cde0e9c2c2856a956f05c45744385809e0e141e34423886610f421145e38bc6193202ac055014d26a607d889490bb26a4520484d81de25621bbc37706ea213455b885c95b3078c4624ad7885e18ca565c2cf05a2201a19ac3350856175c4504ac98bc6167c3214ab58b820a3c3124aaf88c211ca555c7cb09ee226a4e8c17113a12a8e3378a2e8713036c1c44a3d882e28f254cc2f105e6082410387ea944b14345124a1f88062a642a045678aaa159a496c677125900ee020803b0789278634489e10f050e5e232848881d703ac1cb45818c0616042b3437d806e0df24f4c051143d20862c2886a90172084344880a9327072c462489d82de1b0432d82f287130e2423b41778c0e080448c417582ee05d44a182f2828b117c0a244958cf61252329c0e1159112d62ce84b4828b194c0a244238846264a3cec03b0f391e5e00887968eb71b6c44e464f8cfe193a212c4250eb5219633c89e8808f011c43248478ce6211a507c673141d0b8633c8ab483eb08941704009801207d21adc67506b509fe186827e896b12a425a49c18022270253dc67914f50576020815c92b300444ac45eb8bd217aa538c5e114e12a561458ad892cf163411941198c6a18dc2028440808b011408c80968c9f1a14343865912cd083e327820e8227016411940c98226052c06442b78b4a0adc54a8096952310cc1dd4a8d80ce050a1bdc37706f6159a53dc45f10f128ae34e8a2a925b047449686a094ef009423b4a3d80660e82082c03d02091d5e06d8a3c83eb07d43ab468f8bca19321edc3db08361a3c535c28f1199259e4b389b0940f281c238499f81ba24145638ada8ad30a042b4405f88ee150c096809f133e0efc221805f0e5b1b443964a6594ce04aa526c1f90096091251ec04d0259214626b84350a851e7600e80dd00a601640ed894a86f30de41ba8851130a1e7250fc0571191283e3018a3c8847109421186a493d316241d38a6493b71434542479793c22562391c8630cfe1c8a3adc41f0c1e1e5c3ad84370dbd269e1cc855c908f180c42349938ff228b4350480581a220124c3c5d70df1125610285870ada237c1d28494926709e413e891993b60bc247ec23311a726e402e489d81be26ac239846314e50bbe01e803f05dd224657083aa90cf15dc2b881d112911f5605087d490bf219c1e048558cc61a6c2b448478ad2195c48f483f95ba122241cc8fd01d60dfa419c2190b2e1f5c48c47b18b0a0e9c3d84819951a1c323d8cad70f61205622983e49013269c0a047e994ce08ca3f1c3950b3e0f723eac0a50a811dc600480630ee20abc0f7821504811f3e34486a08f9b0f6437b820a8f63) (q (ReplayFast.packedGroup 6 0x158c4c544078006143420342ef80060d0419d83310a1a0bbc203c83f0afe0bb442342ef8a1a1f4c3cd881f106a0c3c1648371032a14fc41884c90e6d021e322806d12462b4202dc06d095a050a001ca250a1a11fc33882ef0dc622c443086a5128603fc07e86590d0e1a142fd82f1090e07e414183a50aca15d4212857d0a7a021c36a808b13f228b436586fb080e0f1c4f4805b00060832043c50d0ce2218434382ef08fe1b8c3528685116203fc4a182f1050619642438565084a14f42a081f90bf60e942ba857d01fa2b340438a67033e0f1c20386c30fee1ccc272846f070e264c4634b19814614f2043c0870a1a11fc37188610d4a1f5432c86870d0a121c21283ab0a7a1c5c38c87450eaa102c31c860e962f10e454287f9080e0f1a3f4c50d0faa1fa258ac1c506e11f5628687d4933b0a944ce4183861220bc0c181b502b20daa589c3090592060c1b54915824e245409440d983c6036446240a9815e02a41f04af5844e18e2419c05315e906ee22781bb095e154a131c331093506de31b82630c65032608480e3036e032404b41a1834204244194b118b0a28720dfc1bf012d2ace28e8ab29613026450c47b18a1a1ec20c1c9db038e20ba055c27504da02ac0c18b0894d729ac13842b385661922587c1b5038e025a4c3c5e7130d0a8622a85508537081402c874902261e040f0829b05421bd2586c3ed10552c2e0e0836e8a8f11542a38a8e96130a3404b4a578b4a295a583c51f0d5d1c6e38d873c8bab184c2ea448b93aa1fda027c3a708722914245848d009e119c28788c70d892c062fd8570922b026c1fb4827904e24520a8c82702a10efe41383be90cb209c4324aef904e2c0256fc82715dd28e64138ade91af209c46b48c3904e230a50cc827143127a641389e88c9f209c327499f904e267a082c82702091e76413879c945b209c516434b904e0d2a236c82708d9051641381448557209c1554875904e21d2464c827119127664138a389397209c4e543f7904e0fda126c8270499252e413894a9323209c4ec48ed904e23b22f7c8270bdd1ae641386b88d87209c3614745904e1d1236fc8270dbd17d641385f48daf209c36b408b904e022a36ac8270da91fde41389908d8b209c36247f1904e1fda3f5c8270fe11f2641387c88deb209c3f545d1823a1e0c37a81fd0ba108860e88220960726bc10c811707612bee2c587d895f310e41e083c700ae176a573c4390c0624f4131863694cb0c5c3fa456b863220aa0d9c1b314c90bae32f82eb0ad52b86164836a9593145c413873b0e721c643a283a90acd1af625386bc95330ebc25283dc951b153405c854894af113c3264a47895e07142a943bb8cee0eea1dfc19d077d224633e8890943319ec54c49e18cee27823d8c6730f6128263398a1893f319f4570408d86be02324fbc35f13ed22760b8889c8e9316243a441778cee05da3e6c03f0f9905d633b817491330c3c44c41b3861606ca43cc67910f1160e2c18afa8b1f163c57c46758cea2b9a2c0c6730b0125f62d2897c92ff0c3c546410b8952042a163c1c3058d190633b864088f70c2c23d482f8612282229ac44715910f2e2d083ca81d712b407544b18a6a12c225bc535096d12ce29a84b289ff14d427f44fd8a6a13f222cc53508b1117629a845c88af14d422b452f8a6a14ba296c5350a5914c629a85308aa31544417454b8a9620ba2a7c54f105d15362a6882e8a93152441745538aa620ba0e3c1c7105d06c60d8882e836b06d4417451b8a3620ba275c4eb105d13a6274882e89cf139c41741c5838a20ba24fc49f105d129e253882e894b129441744af895e20ba2a3c547105d115622a882e88a31144417444f889e20ba290c521105d148e291882e8a3b1474417451f8a3e20ba224c449105d13de27b882e89eb13d44174445888a20ba279c4f3105d06ee0dd882e837f06fc41744f989f220ba255c4ab105d13c6278882e838307044174961883227e243fc61312c121de1d78576904f21dc332887f0636209a4bec2c9139924b64be8a4709ba295a02ac43b00a90eee350869f068e0eea15ec34112590abe15e82af012d2266182821512fe241a417c82f06362262568c29304452ad62fd857a953b084c1234a8d83862a324e6c30f139906ce54e81b312a1042e1d7810a9567185c3554ab18c26170a4e9c59b0592175c309864493570c140a04607868e181c4e9890a827f04fc1d98a7e830329f44d5411b823606340c0836e953b29941b5834f06092a3e4ed837084ff0d4c13f4a658616226e1b68373059a276a44cc89b0cca22623d0c2d101c2037c06880070f420c4a525c2a315a12866301857f074e292c2af494180222502506c30d133525760868096850f03ec3c140b786da0a1c0c080b7012d0b1e16389f4811b02344ae4a09811a2c0a23dc08d08f504ce04681328c170234305437d811a0df24fbc08d13ed0ade04682b6860b02341824159811a05623c9c08d0f2527f60468a0c93e302344f848fb811a23ea474c08d11d122e604688b887f302341fc490d811a24321fdc08d07f50fc604683f0811f023404749db811a2822492c08d12490ace04682b292a302344a84097811a025a4d9c32b1155240e143821e8a0700f428145bb8a221b0429f40d581aa16ea2afc3a70b0a180c17080ef1206283a144c55f0511) (ReplayFast.packedGroup 6 0xecc0aa8239047e0c3453f80e5090e00bc15083f90e7e0d4c17f810d08df0d4c18686af06e214b40e242a1809205540f58482805f121c0728049076629fc2218155005e1d740f4846e805f1a640728049076629fc0aa8239047e0c3424481c50956119453c80e9005e0fe429982a10abe0062150c1c5162a0a844ed402f838a055411f8049061a07a40f585a7162a276c22a802f0aa51226024830d0f61121e024815503e6120e0d985a688df1ff4233c317105911960e284ab0285110e221886881cb042407284308887055411c830d104a2b54221870d03d22992221c15503de1fd4194866710dd10de48389aa88630c344838305027110b60aa830d046e019c4ed82fe83c3021420d81e0884b01b4257814082ab0554417442190321cfa0aac1551131102e186837114f20562203c3a70b0a0fa6336896487730bf41b4413d860a0c344bf895d02790e5e0338a8e85df0ecc53f80e5056b1d7438687b10e7d0126024806711f5012610c830d12e628341a980110662068402485fb114a1f3c418404984320122156c30d06d1093e3d688a2846b07e44e0422d842621da106c0ef138107861f984490a9e064429941cf86361ea20e6c1c50f5d009e3e28665004d055e07e812594e61b12013ca210f95000e013800306821e4203cc06908da14fa013c15d05ce0b3c3388601004e000c1a383490676143409288491116138c12787cb05da06e403c815708be07842868aa30e460cc426b84cb039a23b410688ab039e1f9c2c887e8841b163c3f3830f06d907863428801131507360e683ab13161c5c342874480f30574013800306760494424888b09c61f2c0dc8331080e01e445587e7039f0c3c4f341cd8d36198c21281ce824b000c1a081cd024a20aa0e6c32b0ce2143455382e7059e1804013872300060d040e684d91055057600183410f3619c428681e1154e17ec00180fb02ba270424683a703f20e942bd41e18ce2009c28687a901f62704244848d03f219641d2898b0bf615942bd41cf8b6a0eac38c87f682bb143407d86bb091a14342b183470692057421285610aca11ba0e6c003068e0d2419d850d0ce2255429f80690a7a16bc236843101f60e5c4764155856a0c12092c67f00060d1c1a4850d0ce2117c26c856306b61afc551806902b901e6001850d0ce21982013c0030682009c3e9800306760d0440f800306620cec1a08125004e01e43cd830f02a9055e034845f08e21a0c4fc40798ce2055c09282ef00060d1c1a4833b0a1a01e43ea8069087e132431c85c50d2d055e001834108e905563e9881f15c220d2034cb190a7d009e09282ef0d1a000c1a38349067614343388069004e16342c8815513221b54045815d13f21cbc394875902ad055601385910ce211fc37182ef000614343ea8a6702aa262c32c86870d0a122424382ed075608b438b81cf0e890556338850d14ce1f5401385910afa000c2b182ef0bf61a6c0f0822d039a11940aa41cd890e198c1d581cd0b6a1b6438b41558a1a299c3ea867100060bbc2be85fb03c208b40aa81cf886e073c29e41558a1a299c3ea867100060bbc2be85fb03c208b40aa80a30a7e073e26481ce83c307e41768a230ae9073e0ef86650e3e213c3ff415588ce117c2868a670faa1644338806908fe1b8c177868d000605543988719075619d41768a730459009e338847f0dc60494177868d00060d1c1a4833b0a1a009c03c87e9055210fc17686370a7a18e412784890b5e102c23286c30e66055203cc50d00d211fc371807902ba27e44ee8a130bfe1fe420f84030a7a137c23640798a1a01a423f86e3104e11b45204027804e1434338806908fe1b8c09282ef0d1a000c1a380790fd2299c17681fd049e1224246865908ce262c0e787170ea60eac307842d15fa2aa41f48421004a22fa0e7c1e307b1055629e8541033e139203cc50d0ac601a423f86e3068e0d2419d89910daa1c040aa81cf0912121c07e82ed00f226e411983d9077a073429e85410cc611b426f8a2c839f1b142338a7282ab0d241a386d50e021b2c4c8833b0a1a05744fc867508ce0bb447e807984560ab40f0878107b1009e338850d0006158c034812505de1a341a38349067601e44c886d501161cbc3948759004e0bd4118822f01fa05540ae89f902af28bc4ee86591316183c1f4820d0886055a0aac50d00d2022c3ac847f0dc601441ec8155090e196432e898b039e16e430741558a1a01a423f86e309060ef429e854108da133c26f8a2d0e8a200451c402780060d1c1a4850d0ce201a403c808b0eb211fc371812505de1a34176824f0912123432c846708ca262c0ae860f07d2009a03cc50d0faa1cd2013c003068e0d2419d850d13d208d43ea89910daa23243978701055a083403c8155004e0ee40abc53d02ae1502106c46d09ca14fa092c0030692143423f867101f61b8c2b184890d760bd4233812501b22322092c50d01f619c424683a50006158c17a81f905de122432c898b0bf615d42be8347069201a435d808b0df60574232847f0dc608340e587e514822c5c09288c48fcb1f943f0859b11411f962cb85930fc90bbe001850d0ce20bbc07d85630912123417a86590aca262a177c0030a1a19c41778661840a161c212846f0ac71984174848888df11bc17a44258a1a1974212848688df2b4c42a44258cae))))) (q (q (q (ReplayFast.packedGroup 6 0x26e410340d3908a04f410285870ce215b42ab865f0f0a216410285870ce20b6c17a80fb059619c4102865f05ea1944198855710b20a6414e82a90dea2c2c1b787c5032a034a165c11313720b2a091c123024200844ab827b0de904264688331108a042445044078c5a18421efc3af0aee245c0fc85fb12310f6e2f982c307b6213a1ebc34107da0ebc08e86a103f22ad21e0c41f0c6e150c154846c871310e42fa883b11da1bc452084cf034d0d264ed836a806b00d44cd429f85320a7c326827d8bca0322125c63904fa18ca06dc0db10ea24141c485ee83e3168c0f8824a82ff0f1453683c082eb14441a4897702ea22740bf43d189d60df21dcc44f148d07b60f680c886ff005c007801506fd0e5e0f880c88123192c207845915ca024405a838f9246088a1bec37d09ea2aaa1bec6fd09f21ef216ec5cd0c69028e05189b0813713743c5401f88721d144768717075a25141e2801f0136248416e4069958201a436b43758aae07fc54141018202032218ac8e90191081e102867b11ce237c2ab86f4809f0e9c529867914b603ec1038209009d0c3616180c8860f1c64362425984b2095c145857285ff0c6441842ef8e56221a16ec37509160e32163c49f09250af62858a26856b132c23842ad850a15a2150c281041506fe0d881be82bb05743d24297862e20c2144c317106909fe34482bc84b710f431c40c9819219943ff41d38b1a180c0e9423f8afe180c33887b70cb6283c17986ff0d49083610688a683a708140e941e983320d240f4423d895e07140a14239898a062e0c5852c833f18e40cf8197055504ce1ec8132845b16dc4004227900a0f643298a77118908463e18209066e19420fbc8d312cd07a607b81750a2205fa0f0c84d0271074e423850709290746319827d0555070e5808632836b141c43c40218036008411840a58c6a0294319418781f627020aac299046504fe37082a9044e1b5c08180ff05e904f6338858711cd04ce4c8824c812b02544cc413189c20b72097c95106dd04462c889b682130db4084836a816f02dc1b54109836a2542075c195137500d610c859d006903a62048405078d039631a863304f6029605282aa819315e43f64085889e1522031c59d0459018622f850d11b101265878370806f061c263403586120d444ed815913bd00c601a80370032207c01b830d0222244400c83170b7e1fbc01887710ec100de18a830d02222444493892900621dc447b40358032112a018c30d12e60854064402f80c62a7a00cc155003208f4186842d02620e5a00cc30d006e25cc01b830d00b605640178155003203a4077810900c200c4024803507f21d74345846f0e7d0126018802f00c200640748109061a05540a181b9009207cc3ae84e30e99012600c830d028606e4018802f00c203a408480ef006e01240aa80e512fa09fc15a81ef010a1f0419387fc81cb00644bf830d027a0554074810900620df40308049076a00dc02d81590492169c1ef845d07e60fd41f881ef08de0d3c311825b052d00c6030801900920ed401b830d00b60564124802f08d2055400681d303d603942d28031027a25fc1a78aa1052e188c1fa83a308ba0f7a018c037061a016c0ac824901ca16940aa81eb003203a4024812f0061039601b830d00b605641508248810b02143d888a4810b1a2c4384061838a20ba00cc037061a018456a801880c300dc017846900c225f42588b1280c305540f58133006e0c3402d8159009200c61b4833106a6084200cc133006e0c3402d8159049200bc234804902aa006454781f300620f5c25884550b4d00663ae8133006e0c3402d8159049200bc024866d02aa006407789ed074e1c342d188e903ed00663ae8049061a0bfc19883530e7e23dc459887b16260062018c03100c100de10a8305105d00be0178085006e03943af81090862038c2b587be81cb00bc3b68155061a00d4218810d02b2025c12482fd12d500de042876d060a05541868037006a10c4086815907720922042c155061a0744491815900b70d44183403780b612ac01b80e5009204fc1fd875d010a0b241448019121e1082042c03700b612ac186824903f20394024813f0eba1c34186840701de10c440782ee80b700dc0728049027e1db4182830d01d229e4077815912460924386875d03f2101a01bc049027e0ed4072876d060a0c3425687bb14f224340ac8922805f01240aa830d047e08e4017847b0b4a168c1da803701d612b4540805b07be078404281e90092070c1988211914a228443d88308387070c15641e993b6117410883f083c3012423d83b5095a0f7c0e2845113b6102a074c30d086d0216186835305fe084408683f908dd016e1868a81095a168c0aa8239047e0df41e8838f03a607a40f0805b06a6084202dc47b00b6070c18289db052e17ec452888f10621a244c5405b861a016c0748085058e2a3a0f0c30d038a11e42a940eb805e168c4434037876a00dc01a8887095a03ac232897f07be103422e402f82aa08e411f8049061a110c017848303c207cc01a80310b4e10c413f8111111a22143d881c5162a050c4ed854713e907860aa8239047e0124186875f03d207ac4b985a7110a09fc44687b1038a2c544ed89fd08aa0784163448380920c34084811705fe203c4428331111a20ac3d8868916261edc444402f8092) (ReplayFast.packedGroup 6 0x1bf42ee89f1160e1aac49286c90176216a020c62b0cca229458380410a3e24941aa83670d56154405786c9119e09c2042c1410186050a020c37306da0b044924021804202142c3820501ae08cc05f829d055208c4089867106f615b446f804102f2055a06bc0850116013408f82050b0e19c406b856d025a18dc1de81f70e5a046206bc021010a0a9c06b85391091035e026808b038a0a6450b8112817f048c44a4021810a022c026811f040a161c3388113027a15b446f865f008205e406b813f15de1b9401083a7020602fc07e4021822608142c3867111be05e4096856d0082013408f808b027e0a7436a86cb0456017401088c4827f04b431a86370b960ef4220872d03ed04b61548ae281fb0ef431b822b1189035e34687c70ce2161c10280850ada0104119829d0226237c0bc82a90d8a08c41bd80fd14e5027e0208337054e18dc119809f077a035c0fb4085810a0ed409683290192224c045804d09360cc41918147108104b6280812d0efa04fc026808b0ce2161c1028a33064620f40e2877d09360cc446a413f81160134257844f0fc6126c19883230116013442288f511a904b63be812d027e221a096c6710b0e0814519808b009a0ca406485e5027e21a4257844f0b3e0f94096864c827f0ca406486710b0e126c19882051466022c026832b064604fc0a3c1c511a904fe01c87b5037620f2042c3b50116013410285870ce2021444a88ab146621bc257844f11461f8c2cf888b07ca04fc0258849053e08ca09fc45f146621bc257844f0772167c2648a06810b0214084c109114102161028671010a242409f811d105a161c5198824827f04fc1f6882c827f14e4045804d0772132427884f9004e27fc586408592a6048c09f85e10116013410285870ce228cc4358335095e13a428e8084827f19940458667110e1a5c26484f913fe1f12091c665111d044e2c388b681af1b3c362408b840a161c33888df06f604f42b688b7007a05e42ab808b066e035c43280fd090a044c15382a506ca1b5450f4113937208cc4638a670d89035e2c388b70116081446f86710ada0cdc19d8179007a08142c3836301ae17d436f873d0e3a034c1d483bd06c208ca06bc99d013e015c069871b0751034e25d8540811704f432f8587116e081446f8179007a19c4026811f0116034c117876504f617d437280d70006040c05f8ace81af161c45b820501a608bc13d87650116237c0bc803d062e2762069c1df011704f42ab865f0b0e22dc10288df02f200f4338837b009a047c06981d7045e022c57786e501ae040c05f88c481af05e401e80fd028d034e08980c901a604f42ab8587116e081446f8179007a19c42b6837b009a047c091813f01fa051c06b822e828f09ec15486c5118e008456c413f8b0e089409f829904f60aa436f871d07520edc21c85a90c66171413a8a6f0ab9035e09e85550cae161c45b820511be05e401e86710ada0dec026811f01ae03f409f827b055208ac36f81470e3a1d441d484390c6603a42e941478636026c3f582bd15bd04fe50d8637075210fc38e86d103ed035e0f1813d0aaa155c32e86570cbe161c45b820511be05e401e86710ada0dec026811f14e60f6437486e101ae040c18d809b065612143e48147099a12fa096c04b02a9048e41a831b0211044e06986650225022e117876504f6022a089c0c902262bdc51080d30bca0c6c2c388b70662013433881b90c1602343178003154e141c4e2882d09461252089c587116e0cc4026884905860dbc0dc847c8213199445540d78ce2042413d813e81a7093c2c388b701a62114199883081a7034c34c868d0b0e22dc1988205027a155446f8179007a013408f80d71496042419882990fd60dbc0dc83190f89042650d82330c6a18dc04f840503ee174c3a186cc81af08142c388a101ae0dbc14c82c311c608ba06bc6b50609034e45283ed10610136102858711be101c338837b01ae034c2b682db007a03dc09e8557116e0b2c13d82ef07521d2402c804d021226b4012820681af08142c380fb11bd034e20380d301ae08142c3867105b6237c1bd813d0ada22dc2ab804d8b0e081401e82cb04f603dc08983a90e2e1c741ec86df009a008446e411384f603dc01e82050b0e1d2414d81090246022c1b289888213028417189888117022c38140d7840a161c338821111be0dec09e88b71066035c01e80f70cae155c2aa805902261d24091812d053a0fdc1038025078e10cc31888ed09aa1a4a06bc587040a20cc33882db06f604f42b688df0aae010416583a901ee0a7418340d381a619a42c38205080e089433882e70212218c3c6888b15fe212409e865d0aae155416d88b711be15b419880f705960a6413d80d70f96070444b40d781ae066c239896909a617ba084c66501a5036e1f6883481a72bfc20387ad01b6034c102858711be22dc174822505ce0c4408440db81a608142c3867105b622dc46f837b027a15b401e80fb01ee155c2aa82cb04f60bbc06d83a885df1c5c38e83d90dbe008441140db916e09ec45188a1040a237c14d80c901b6068c21d8a8681b7081446f80f7007a081c36f80db05dd034e10285870ce2034c16d88df06f604f42b68833007a03ec07b855705960a7436282070e3201341d48231087200941e340d38b0e19c40698211854e0814108837b1066)) (q (ReplayFast.packedGroup 6 0x60423b8aaf004a076c213441b8bae0df44e987e114fa20143c286db01c20bdc06e81b3157e05d42e88830866b166c4c040c9866a1be44c384ed064e032219ac6650c560cd416284ed0d2e037c20d8327061a06ec27bc1d7030113b627686968627166457440c18d120c4c06086a289eb01f40b444e58d4e0b921fbc50701de24ea00dc0230036120a104c20907ed126624c818f09c91146171822e828701940738142836313341b0857b08e20ec2035c06b08a201f405e405f86c2017c26a41658a9a2a340d88096815f02bc0b5415382a613fa041c1530105009e0b2802682d305a4013416782ce009a0d8c1b1004d13ce27c802689e313dc01344eb89d6009a0d6c1ad004d06be0d7802680fb01f4013416182c2009a0b1c163004d01fe03f802681cf039c01341bd837a009a0dcc1b9004d038e07180268103020401344ed89f6009a0afc15f004d05360a680268297052c013415b82b6009a0a7c14f004d0d7634c835c89cb1a6429744e18d3214c226fc6990c51137634c862686c31aac1b044d58d5e0d82269c6ad06c113463598360899f148c1b044cd8c3a0d8225fc52906c10d5e1ab836086ab0d541b0435986b20d8225dc52506c112d62958360895b18841b0435386a60d82255c61b06c1128e30a8360893f185c1b044958d520d821c7c38f07ed051632e814482eb19dc0ba448d91b62452245c67d14b11226335869e890f0d1c499404980320122242c67916210ce633c83388907162c4d643758ce60dd223ec30d106911ee33f86a085d71954175427387fa09ca01ac309006903261fa80c885d3164c2ea4147828e0ba2015c0190055016e185805a8823175c55841f383e62682057c0af082106fe0df8026807f14741b0403d807a00fc4e0876e845b08b4476447987fe0842239c42f127d11c628f836088a70d7c47a830f06e60f16418831704d50e2625c87a708721e1442c83410f0624dc2e78641087e027c07785070946127444383a510be0f141c18389017629521e5c407079501a6265806882d705ac013431f88a60c7a1e9c3d30c8d11be54a85c288cb0cd453888aa88c30c5c41b445d8656222a225c8950006206a224c4ed004d0f461e8802688870df443743df8cd60f7a220c32b10dd087610e8572887f0d044f0413d8a3604f21bec37d09d20a9439b8296887720c44478287102d10b62c387e086fb10b41be443783be2312219c5d715622a544b84431894e14844b1442d8cca10b417f8026885b13e4561442b8592295a1bec42b0d2e1a341be83190bd910ae315842a884f0e0c46142ad855a000c56242ad86522252045c17501160ab434e849a87a3054c1e842d7865221ba157ca3b0fcd0ab630080791582183432b82ad0d490556157815501ad052616b845b0e721b9c3a281490b722392179c3290fcd05be0b782f288432acc1b0441f80061f7a207c317065220da206c01101fa2274520440b82de2562203c1a314aa26ea202c1db03fa231439289c087df1d54362851914610e661cc84b4821712a408543ed89e6009a1f3c0df120909ee2198636838307040134279820618d413c827b12150f6e30383cb855618e20dbc439036d09ce12a8272877b0cc454d43b58cd624da0f8c26b03e1042e2ce806d00c6042c48643a98d02171c363401d803a0654047439d92ee23221c7c5db0f7211b21b3c0dd10450d961858315060a0d3c13a836a86c720cc37a43618c5e2aea19dc4490bc5012616485a1061200ac02440ab86e602ac1b540318062204a19cc58914390cde129809684930e3c1244333918e066436242218e4e0884108432384aa170a12fc2d712ee1fea064c3db019107c60f880c8805f00bc064425984be0962159c2b301910c8653580c8815702ac06442af855e0322183c61f0191023604680c885eb1e1c06442ef92b60322174c68f01910b2e1e580c880130024064421b84360322161c39d01910b062f580c8857f1bac06442bb87de0322139c27301910ad654580c8808f011c06442b18ef60322153c8b901910a9642780c8811f023c064429f8f66032214dc77901910a0e47f80c880fb01f4064425384a60322128c251019109a613480c884cf099c06442758562032212ac255019109c612f85f884df177c064426d8bba032203fc07f019109ae15d80c884af097c12b4231919a0322108c26f0191081e13880c88103020406441f78be203220f7c5f30191074e13680c8837709d4064419b8bb203220abc5e9019105560f780c8828f0afc064413f85820322067c0cf138d04f6253854c80bf0a54312401d81ba1adc26c89bb003a017a084c77d021104be3be88aa82470ca408cc9f70191044e2a8854d081a109a081c283050a242a07ec17d15b9035e13580c880d31184285868707ce19ac2dd8069120a0ad4542871100460e2a061c603004102ee35c874b0ba5027e3428872809b013418d888a809b19a418d88a28083081408e804109a2081408e895300830b5c4688331004217ec3564021808201340458021094e19c40898331027a125432b85070a3e148434f88a5115a027c42581c5025d027e456835f0642270c57687368083013408f82050b0e19c402081130672027c2b64041809a022c01084a7040a161c52580c903a6125428f884b0c5e18ac25381c5008222bc451851f0f5615342a886b1081a) (q (ReplayFast.packedGroup 6 0x1a5c0a98297106201dc0dd826b054e1f840b6871f133e29cc41186c5086a10241254077822a11dc0128ac70c5621643c2807702c201f412c87e10e3e267c0ed8939086a10244288383049606644a5425990b21e14112826b105e079c1b788170396047401b425785fe13cc34b424989f60b1417f84ec848f00fc019423d92961bd44bc423b892a153a11bc48d0d82049a11ac57f0c060b7210fc315035e06f41538348842706f404b420d86d60db413a8b0e83ab071c50041a186b20c020cec07d012d066e19884d2831f0d4c2694139806e04e20c6c0590905061e266846f0af502d62b880b507610616166837082830e6c230810a8273127c269410b8372039a083c35306e1039e185831480531f9c43788a30b46039c0858107005104de552813a820f168c083410b8fce21bc2d18877030a2252073c8a30fce21bc0fc82191036042c44a813701ce086440d81f90b4619a403689c101de00a44458aff09c621240dc830f0281039e10c881b0426085c0fc81870cd201b4257888b15fe2124271830f060a270407780e70271061e10c881b03f204de0c387a88217086440d88a310c61e3408587a9031a1284252888b09de04dc0c7418d8432206c0fc820c823715fc2c6858b0fce21bc08d819b0f5206340fc82191036061c44a84a50419066e2c5886f114616343f3857f023615f4014c02909dd042e1cc810a805301b40d0881b095e0c3c0e2823d084a02140778235048e00a40f58766831b15fc451857d0b1621bc43b88950b1a1f9c0c2c7a915fe212401a881b030a19bc45a83a50aed046e2c5886f0b1a1f9c451857f0afa063443b8895020e1ea43378aff109200d440d80fb131e0e944f68184820f21dc44a866900da0684445881b15fe046c424830f060a2734271824702b21f5c0718106831b162c437858d0fce228c2bf81f9042e084c10c881b031a01b457f8849061e0c140f889c101de04e419380e781ce06460718766831b13bc3d4857f0b1a1f9c2c5886f031a063e3d482191036085c0fc89c1121603bc07d8331112a206c0fc893b08c220dc08e84b5012e06f417a418d8afe16343f382191036228c431878d026e0616334888a826f2ae41df411b842e21dc44a8003095a23aa064c2d1106d02e64038003105902de1be8460816302c413e862b016e0ca413e40b788ca0c9c27540b188320df445180b10b7a02dc16240b18162221c435837d114602d444780b914f6141c1b040b988321084162819b064a00e205bc32b09d502d6238836081630fb427380b106560b02058c3ed06fa0cb4451406f88e20b1a032c7e70042206a022c29509be0924033803786ae0d5404b401588420052019c35309a900561bf85708017002c24f84d306ae25441aa809706260d4c1988361002a130425d82a5076215ec0fc890b12690056005849f09a60d5c4a88355012e00541a9803306fe005c2b8857b0b36087a019c37d0016127c269835706c214b41a9895106aa025c00a86670cca274c2eb8ac3086619240a9848f092202d405c8abf06e60c4409d80cb01ce038c1fd8323005b280c46240158bce1134324400f831e00da005c00f02ae032400583af074a199c332837d110e0d6c233400f801e199427d400b801e0fcc33380c90cca16642bb85710bf61864022800b00660c3c10f800d074600b431f8014805b00b409b83e0806703242cc85710c32002c18285fb001e199c1be837306da254431e8331031a064427c893b00ca1a2441584e31059002e02280c90b3215c430c8577001e199c03782c9001608ec11b8913056d002e333837d01921664332800f07e615c4058863b005a12cc2bb804500de0b2400886190bf612e41db862b07c21054019800b023612742838527012e026405e819510161a7c2a084030d0a235a058c0c90b3215dc333800f0ae20114037866506fa13e434b833509920752037c61907e619942cc837d043e0c44009800d074602c418f869700de13041f183e1096618fc08d893a816318f431d837301620f82022c0c90b3215c430c8577001e0fcc332866706fa06cc02286970c7a18ec01684b3016e067424e8185012e0bfc0de419d85f2226a05bc2fd05f602da016c3dd005a0f92022c1b30c5a03242cc85710c32003c333837d0992112434a84c1033a0c7c02284b30a0211cc2a14045808a24ea0eac42f0a8606743d34015802a0cc40328689106100561b5836f060a0c42007c0c90b320754007800b04ae257c00a84470bce2bc418f8697066a186420983e100de06cc10f857684af0754064859904ae15bc578837f0bae104416f82590619095e0ea800f019216643ba8393002907560648599051607543ba825683ab16640ea856f08222bc400b428b819216642b880c90b32184c12bc017088e0a2a032c0110d41003e33380c90b3213fc03282570eea003c1c9c0c9088e1664145c5e70c9a0c3419384ec84af16641c98447001e184c2eb84110c8a0a2c12b830c872716641be887f001e179c1c983350c9a190c481856f036612cc1ee4065819216641be85c9075e003c22385e709da0e4c1f0804b00ca14064de862c89ff19943a340c98cce0322213c2c9083503260648665084e13ee17f84f988921a5a213c29702ad106e18781b906e50326332886b0cca221c33280c90bae274c2d68a7d0db61e143f088050836) (ReplayFast.packedGroup 6 0xa163ca4300050b161e1800282030404001429b8536000a141c283000509b6136800283d707ac00142c18ab6000a15dc59f000507de0fb800285730e7c00142b78aba000a13ec27d00050ad62d080028567199400142a58722000a14fc39500050a5e2d180028517232c001427f84fe20da069c3ad0bb61c640d1873b01a50a26100829d12cd0a1e195839a84eb0cac3d4420f8dee1b5c02982a9041d09be16a80d105c9098e0dc831b08fa023a060c7830682240406042378cd6193c11b425f8f421f6a12dc5fb0565039e0e280e684b30aa412d4257888621b2127c8a9049312642494025922e009443b829309b908ae32083f70f0501560d1805484270df409280c9130502de05b8288826719ac167840501b204ca0b7c199034614ec0b7420d8ed20c2401e41a5861a06920cdc19b031d07be01b836c83cf1bd40948a4d13810486077812110b90786266857283a30c340c5c26306dd03de1fa84cd01ee13f4268818b02cd06460dc8019061e0ac440d8331006e242c03381f903c20a7c15d819083970cc45848036838f0cc401b890b12b202641ce41c384d6106a0d6c1a5027e06b415341b3835e084a0d6c037035e0db20d2c36b06e606f401b4013802624aa0d0c2b906e1066e255818586160d4c182818502ca025a0cbc4bb1275061e0d6814d02cd05c64bb850f128d05be0e8863882b30b3c13c846d02e205ba083c4f5123a05aa06fc30901be041c0ac8183899e00ca0c0c26b02c5031603e84f5018a05aa0b2c10d0605058e0e0836e82c31334269415780fa05ac27a80e3026a105c0b24155838a0c2c1a9836c82a70c3451441498bf6134209ec215034104de4bd8210824b18b43d440f7875e061a079c313027103b629e873b032e145a06fc35306122c3c10a8300819f0c2c58a409583820d4c184837102b2133c26a40038006093a043c05912da2944067812480ef09ac18483688007000c2a2405f81ba260c08a84e505a60b5426b8714807f0374234811f1046078c0ed879d0d8a26ec4638195160a2012012c5bd122d000e0018025102e0c2441882ff062e087a012c095052e00fc02f80770f4e07a40018225004a17141af8157034a021c4188a970b3a09fa02fc2ff0006025402f881706120a5c10f40958cce221a02fc29705ce01dc3d3803f0006089401285c506be00440ab81a504de07bc1628695106225bc043808b111e12ec02f84c70e1224ea045c0dd0129021e3c2886b0a0a10e413c83ca80ef000c4188319011500fe14b800308a6009413781ef058a199c274803f0006114c0c188170f4e01dc418843b0d120d04252879680ef000c1be8453004a09bc0f782c50cce0bdc0c188170f4e228446284b9044a171400888590f0a21ac282827910620bfc3448341050e1e0c4b7811d0c82250421180f3039605241c281e6807f00fc26a84c710a600dc1aa8831038e0c640a7807d02d603b4005c00d04ba0552001c2970fc2002c01285c50d1a00443c281a50cce221c0018087023e037406f881700ee208c34a883105fe00141688195037a06bc4c189bb0eae262404b81db045609dc31a894b0bf6173c0c74077804a09bc0f782c50cce1a34274807681bf00443f0800b004a199c4438003010e037408f81a50b8a21643c282e7059e0364462831103b6297407b80df104609e411e40df804a09bc0f782c509d2083417f885303820a9c1b94087804a09bc0f782c5034a0d7c34680110f4e0d9440b808710620c6422480df07121a241eb886a81bf06e425d84d50662214c01b8959054e01f4077837302d604d424b408789d2071409e40038cce221c3f0868d10b2223c22f8003023e03743b184c900ee138c4118831000a0b440ca81bd035e260c3ab8127012e076c13b89ca80ef047c17f81c1000900b606e82cf091601644e7400380221f84005802504de07bc1628667110e223c22f81a502ae17143c287a706ca205c01684e3000609e422481b91062010403b83b7010e037c1b084d50bf600dc31980990a6e27e206fc4bf098a0a9c27a803706dd021e001835f1332097c065807902d6141c03e803709a901de43585ab076210e40e1402d86ca205c3f0800b004a09bc0f782c5034a055c2e284e9038a20c4020802d095e15342838641007d00b62d583b104fe15c401f85fb15ae153a005c71f085a002a012c66704ae01dc44382490b5a0ff41fa801110b21e1453e802d114220140438181120a11dc012869702a6022c3f08a030e3e076c1b288c3102e20c421a84090706214412f833d0c7202844a5408780ee221c06f808701170f1420d408780ee221c06f81b9019600b453e824906be021c14b8364810f1f8438f88a1023e16b442c8785102e021c2fd8021099a05dc03481750781021e40b87e1114200442e18a95010e15ec2b983a50b560f341d783cf026e223a043c0c30336126a016c88714fa01dc08f835f0022002c043802d01be06cc40b8acb084e1f84010849b0bf60cc404584d2810f15f4216882105920064187808712f900b6443807704920ff41fa818103ae1a5c0d98153102e0584213802c80ef0a5c03b88a106fa221c17b824907fa0fd4152815309ee058618682b503a606ec129816102c6057c03e807f012e0dbc44183fa80ef221c3d382f7049216b41fe83f510b21e14315825714fa04540eb8ac708ee)))) (q (q (ReplayFast.packedGroup 6 0x222c03f88ab002e225401687a902360c041af81b901e62014389899902e20e0401180cb038e031c41b833d00f2141c26884cd095a009c0e481ed044e0adc36b85c51345009e3a7888b06ca0e944f680ef04ba009c261815f06da13f410382c307e2052c1534027804e064c0ce40f390c61e343a7888b00fe22ac44a802d0f52046c18083b70992135c41b833d018e032c46288f903ae078c0ed83810716224415b870f01fa17144d186d4818f06e40b3816b0472020403e803709a21334256810f0df9005e18082ff122e0bf40f684cd03f22704077819706da005c056c2a5056d01fe24f80f3059a04e2039c0130e9e022c008835f00d2136401c832b007a1b6c18d8329013620d407b833507521f4c0a880cb01ba20944ca8133032a11fc047816702d612c405680c700fe01cc09d879a826710e44ca853d02e6022207bc32b09b20c6c01e8329013620d4402835f00721d3c3e981510196038406e81c70f3606e4047816b04d20a9c040818701ee10a2069c43900b21ee443e828901a5043e0c38096811301441d6871d0e321bcc1f78089034d01464ba89bf00a20e3c0d38201053a1bb450d82d9050a0bc204dc49f05f209f4186864481171d3c00980ab0116204440d8329010d022e009806901360c4c045832901720edc1d885710bf6127c084811b036d02e61128028811702ac043889509c6064404587a8815712b40f0409b881e08941af803d0136010c17785c5021202ac19584db0052046c4ca843904f2067a055c22506be02ac0c880290f52046c21c80dd080e09e431c8093055502ae26c8119151206540dc80dd132a1e7a04dc313044a0edc48b84ad0052021e19581b3023101a63a789c480c70b3c33580dd03d20364462882303b608f41a3824c804b05340b440138566004c57b401f87020ada009c40f004a1d3c03180b900260094055808708fe1d3c0878335007a04bc00f888b00d2026a00fc03d0e9e210c034801e810f1d3c189832504d60c3c1838087048628f41fa8136815712a41d78248802700943a7801300c717140fb826d06da255426c86f8802719ac3a7880b0026010c031888b0f52206c41b87e701b2037441187f080c719ac01e880b1086136418d880508ea1e6c40387d306ce04ca009c74f004a0c0448b82fd0526018c18282ff07ea00340098273057e13f4153813f010606bc17a818902cd018e192826b060e074c15285c1113d010e3a7832504d60dfc1834025881e010c2e280630e9e056c25c827d004a171408f835f0cd61d3c055888b0f1a218c40d82d5106e21bc08d831903861f9c206894104b2056442887f88087103c02180b988960c6c05c408783e2021a021c06309720ff41f98043010e026e23f866b0e9e2b2c0878335101600f4097801f1116206c3f3886f106e04743c1840d0682190419e868903fa03bc04f85070f42127417283a5045225d200fc66b10161d3c33f809b0156171c18d803d100e1f4c412840d02ee007a087c74f05f207bc19581b9011a210a043c74f062609ac1878086808712a41808917075e0bf44538293021e137402182f7012d021e18383230741018e3a7835f00c613240ae85c512aa00f41bc888b0f52206c508817508c222543a7888b01ba171413e82d5004a046c16e8279080e10e404383da82bb1d3c0ae814f06520c4c0f7415d80c613243a7835f042e057406a888b1422225210bc74f0cd6202c03184c907fa0d7c10b8305096e093c19683a5066a035444587a9103620dc3f3886f0f12294c3f840d58072210a031c3fd07e6018c06a827105f20ca40f7c27f10350356031874f01aa17140adc0ab08950356031827d0b8a1d3c01284b701aa02ae33f86c713890096180802480c71d3c0558063029f0ca444587a910361f9c06e843680c71d3c05582ad0cd60c7403184b7065203561a4881a80c70c4c48b81f300c617ec1fc814f098e141c34f8aa713c902ae3a783fd0156057414881ef01aa07d40d782a709c2131c0ad81bb0642081c54a82c10ae5035619580d51352206a148c3fd0e9e0c4c192826b060e06ec0e98a3d12f615dc1e4828281571d3c1fe821706220c1425b800f054e0dac055835d05220b0414a400f8a4e003c24b432d959619ac3a7880b05f20c3408081d710ce0b941d289c501a2037419687a8820304041bfca3d03750c16180891705fa0a4c18243738656222c3d489b50fcd0c161808917075e0bf426e8867152a0c340e9421787fa1d3c192826b060e06ec0e98a3d12f60bf20f7c41f0fa1078610b8304836306c418081e083ab071418781d503dd0db60fb826d0df90d962bb89490ae10d8641b831902150d6e195810a86b32074437415d82ba1e6215ac2b502110d2621f8836866b0cd4084433b8652070a19acaf315f50a5614a8572865b2afc4f7831b08ea1f4c4128773137e04ca001c78f00050c9e19d800280930124001427384e6000a192c397000507c60f88002860f0c1c001421b8436000a0f6c1ed00050ba61748002864723c4001431f9606000a18ac96100050c4e2cb8002860b23ac0014303935e000a180c59500050bfe3bf800285fb23cc00142f98b26000a177c2ef00050bde40a800283e707cc0014147828e000a16fc53500050b2e16580028013002400142dd95d6000a16ac80300050b0e1618002857f0afc00142d38fae) (ReplayFast.packedGroup 6 0x171413c876b080e0aaa011c00707fa074c15b825d0d920e0414684d111f212ec44a4021800e0c9414b82cb04fa074c1ff825d05060a3c1e9401d800e09ac112866d076e0d7c26c86db06360464043803d100e1e6c0ca8277149e037400e853f08ea2a244828131075223bc07e883b159100560bc89d880230c9414b81f70159002e003866d0b0e036420282050042126c53082db020605e437a83d9118e014c0d18707046624b4304834c800f0acc57b82870016001c0a0800b000e0ca4085400b95ee00cc1cd80330f52001c00583530046091c00a8095038222ac0b087e702360f4437e801110de20740124011802a22ac008874f11160c04152844500a22a642a788950a0e133c5178097074a02a42bb841d03f2292c1b640238f5200d401187e70e9e222c06e886f1312065402c812912da222c3d480dd05ce032417281e303b6001436e88c0806b1d3c44587a910c61e341db807f006a22ac3f3811b008e0d140ef805e808f0c0402881b30e9e222c3d4803501ba0d4c06482e503ae12f426480171332130444a893b05fa0bec0234051895a0872019c32b000e002c1a9835f0e9e0144030816100da0ca4012c007004a00ca030c3290e9e0de4011809b005a01a2028c00700160d4c1af874f006a01a4028824702c200e419481c1004a153c22281f50e41014601a807f0e9e0de4016c31b004f20d43cd87d30ee603740a8400b850e2bfc4f1800b0e9e001c17381c1004e00b44458125106e21bc06e82d100461f9c02c898303c6076c4b681290dba28543b1402d8e9e01a4091802a804f002c0e0800705ce00d4013874f0056049406e87e7106e218c3c683010cd612f418b84c900ba045445581e303b6253c402811b076a0f64107402b95fe00b2013c74f15fe222c3ee801f81aa07d2005c74f000e2bdc00f800b06e6008e10c8313060600ac18483b10f260c7c013400b8cd62bdc00f800700d2002c3c688630f5220dc06e82d10b9e0c5c17281d7004622ac10f83b5061200fc3f3402785a602ca005c4d90e9e2bfc194800b00720c6c41287d30f36016407581f4803f2bdc3a78007006a271400f83010cd61e3443187a90fce20dc06e82d10d1201842e7889505ca00fc48b834313f5007e3a789c5060219fc36385c50c22136408a80dd03ae007c49740078566001a00ac49f05f2009c22782df05d20052021c0bb0d0a20e2011c74f05f20c34009c27d0201001e003839b0656001a005c9550b8a010a003caf7000e002c207801303820d7c3a7809b035a0c44011806d004a015c2a784af00a101b627584f107a200e437c4023899a09b40114057838200942a64051826a02ba012c1c1099e0314153803702c5008e23781b0800f2bdc2078a750016004c008802300d201443f388630f1a0b3c0e08025115605dc41b83410d121e0c08e8641013e24040fe87a1118a1f6c0f18463000e0302012c9e50049014616781c106be1d3c33f8039011a023c19a8299027e0a9c0b68601063620d441287d303ea05dc08f806b0f8e117c331806d00ae01cc028855880e707f40ed822e80db0e1c07088f880d7129c290811280af1b4c37786c50352015c21e82a904b2029c2e5807a804b0be4186827d06de282c322402395ee0edc005874f0022004c0e08025004612bc194888b0f1a218c40d87e703be01ac455811b0546231406580e101a2076452582af117e07e4025871d05fa04ec1d58aa5112901ae1dc844f05d20f42012c30100161d3c008801300460174012888b0f1a218c40d87e7115605dc41b83410d1208ac3c1811d0c82027c05f80ff090207f412f40258602017425781c106be1d3c421808f054e10c41af81c10e9e210c04782a700721df414c831b0fa620b42c6806d00d607dc1368269004a10a2036c2c704ce038c0b5406b88be19fc15b838111b21c4c283869110ae152a02ec44f061a09f432640518b8e17fc31a40238026002c011812510360b1441b402383820d7c3a78023005b00e40fa89f280470c043a780231021002e0058af6804f127c05a400b80a200b4013840f002602ac0df874f04d60c9417a804306ae00dc0fb826d00fa035c005889f09d6041a016c02d15ed01460e1833b08c100b6189801303de0704194874f02322712013caf70026009c05581bf076e02e4194802984d606040358036804f2bdc3a78013038200a401388110246206a014c1c106260c3c257806d010a050c48681eb1539009e1898023076e0894091802880471d3c41587a30682298c1ef8884802f0c5427e401385662bdc1598a750116004400980730fce005c43784610e9e222c3c6809b115610e401184e309b61d6c1f380ed1329008e04d88ab08721d3c445859110c61e34167835f0046265429e80fd00a2117c01687130a120e0c41b833d08da009c15480bb0b5e286a028c59101a6022402883eb075a1c6c28b4023813622ac21c874f11161644431878d059e132c26b807908be20dc19e802300b901e63a7888b09ae132c04d88ab08721644431878d059e20dc19e802315f211ac02ec027017616c42d98662804f268c1168632804703f419f840b1481005e3f388630f1a1d3c44582cf00220edc180807f1156046c00b81df0546292c13788c513060abc0ec81f901c2275c2b986cb0bf604b402e40178e9e222c00b889509c6218c3c687e70e9e)) (q (ReplayFast.packedGroup 6 0x6ec2e281f70c72092c0198457055602f40cc817b11c1010e003843904d60c94002857f06ee00f431580431036013c44a80450b8a0db431984bb0291011600381bb03a601f404086c909a212ec25a83370df9010e01e8a37000e10e41358325044a00142bf83770c560d7c18d804f105a010c2e28633006617ec28384d08087001c0dd81d300fa020436484d1097612d419b84288067001c21c857f148205bc29e402d800e09ac192830f03720ac401b806700fa09041ff80d680270acc009402183a2001a009c011002600b4010819b136500860dc8021025d00b60088013050e103c0848007157e2b2c0dc802d061a0dbc19888d103f500b60038005061e0ad416483710122128c0224013881e0014008804308d200cc009805508d2004c1bc8053005a22aa029c353061a0dbc0d984ab031d00ce0218469000a00cc195886f0f52265c009891a808701744d9800500ba014c220845d008609f40028309056a0c940a3828b0436116202ec01100a604bc1a9827d061a0dbc0ca81b309561924268842f1469014e019874f08b9010e48d898d04e900ce00880290211002e00580068053069418882b5004b00940094017901a2a5c4124011856629a400b801108c219fc2e686c68023001c00b8603002200a4019836100c900ce14381c28053001c00b801106b60cac18d81c313e6030c4034017881e001c5348011000a005c185835b10de22ac16a87b1112a20dc18c8007061a0c2c00c81b906d2276c1a7835100fa08c41108009057e045c1fd401788d200a401987e7002e001a019c35f0656098a014c007000a0c3c08482b505920c94165827d048628f423c4011800e0014029857f0066001c534801100a619cc301857f06f60af4173805d00b610e449e8029007618dc3d487e705520a7406e8059031a0dd44b689790d8a03a41c386dd0eee010a02ec309050e087a029c40f00220b9c534846900260de402d80290f521f9c06e896d131225e40ca8837097a0b442648983100a1e244cc81db0a0500a6234831b00561e6c3e98195134d00460038a69000a0d7c00886030afe014c01e805b087218dc0148a750186001c339840d090e0aaa014c0a1013a24844dd87a8802329a4234800506f20044194814f05ae206c3d488ab15960ad416480dd0051004601e84690026004402e881a80230d7c008405d88d20de43d480630fcd004e00281090592004a02dc0051179015e00388790cba0ce2005c04100150156195886f0f5226343f34013864a042415a8012808f011c40d4053800e15fc019c32915ce21ba014c007118a075c0f281dd04ca098402a8a19068e079a012c0070592001413e82cb064a06ec15c81d300fa0ffc0388244800b0acc002400f84f20292002c00f07360012007c32b000b003c230800503e21f9c003810b002f005c40d400f8652003a00ec2a30469003e003800f000a00742c384af03820d7c3a78025061627140478299054e016c0868808804b28dc0078033000a0074257835f004a29a401c8056804b001c06180da803b0ca40f889f2800b00942308025001e00a4455801d006a0014028c35302c6060c1534005800e0b9c3d4866d003a1f9c2c3874f1116037443181c106be180c32783750d42274441b800505a224dc2648983046e20144cc81e30a0500d600387e710360c4401a4029803a1f9c3a780331116077c109401d88c2001c0e0801d006600a440d88ab008f2a5c41b4025801e009400fc74f03820d7c00f4035818606b2012c00f0652009400e89f280670aec02e4025865207043a78025023200aa012c74f0fba001c01e81c1004a04242bf866d06be00a433f860315361a7c0be80330b8a0392019c325052e0adc14f8842804b054c13e842a801f103c007402186a60c2c0d08184801f001c007806906be07c401280210f1a218c3f3881b00ca161c24d8a61020605e401988ab018617f4020834d0fd61c1c385807310ea089a019c5fb04fa0c3415d8644804b042c007402386d205941534021800e01a426c81f103720d7c36d89f30b0e00f4047831b053211f44038151040a1142007c00f08c20ca4007c007001e007403483b700461e3443187a90fce20dc2c382d11306078c0ed8021115600940198763028a27ac204840115e900ce0ed81e301ba11a426484d7097a0e2c0ca81b30e1e26ec093827713ae03c43ce4025800e037423b898509ae0512010c00703b6078c0eb85870cda0edc13e830d0576008415b85cf070200fc4c2820313d5008e00e83b709b21b6c402831b0f361f4c3b980dd022a2a24497813103c6076c38a402186a619141b784ab0365007614b826b064a0c241218aad042a276c0d98076801f103c003806906be003c008881b0fce005e02088368023001c33684d91596180436d831b100e1e6c00587d2801f001c234829704d60c94008801d0f520374007801706da1bf40f981d3056e06ec12a83fb07fe094c1c0807d050606cc04b83d50792052c0b38a3f11f22252007c0070972037441b881b10c61e34192826b044a0d7c010800f021215fc54b8093004a001c0e981bb04a21b2403e8097006e12fc268400f800e0c94165827d0702074c0dd88f908ee0ffc128807d112a1324141809707aa003a010c00709720ff406e88371036218c3c68325052e089401081090afe2a5c0498023004b) (q (ReplayFast.packedGroup 6 0x4e0018abc801f0014159800710de01943f388950bf6081400740118002002c0ea8008801b11c4253849280070004004800b00060ca4003803300220cc400689f280230cac003857f038a0d7c0b1874f05320a9c26784d10bf618dc21780d50a9d000e194832b000607141af81ad157e004401b835502ae00e41f6888900421f72008c0110211000e0e282b5061e042400189e6801f001c2c2866d074e0fa417582f115b60cc432e81b509a100260058001000a004c09280150012037c00782b306b21f9a007c2b307360142004c0150026002c000800902120df400787e6802b00540098016802b004c1598837062e001c000866d00160014009812505661e34431886f10362b2c41b896f003200540c080348033001c1af8331006e072c178809904122a4a00ac0130566002c41b88ab062e00a2009c32b0026002c000832900a1004e1958329000e00040e0800500160ecc0d6831105ea0464565833113de0c6c403882b134a01bc4164011861a058a007c00506a60122001c2c9000a00dc22a80030c9602c411d400b8002002c0088013000e003c30182250cda00141d982b310de019418588370d12282434f80bf0a0e1af2007c0b7056622ac003830d0566071433680151036033c41b8689001d00560c580068027001c008800b0002005400e8007002a030c54d83310656004c51b401586520cac003867f0cda1df4003830d002a058c5658a05157d00460058001002200240038005024a161c33682b30f1a21bc00d839b0031006e00380590c060dec1d38a4500ae29242b385831521006615989e5000e0d7c0928005056621bc02c878d0b0e180c33686a1123e2adc3a7888b01ba26ec498873d0e822bbc3798637087a06aa004c00100120acc2304009800a089415988ab061a005c0e0816302a60d444ed845500fa02f40048074802f0acc1cd4015861a003c0b1401180160004195801e801f09f4198835113b61a8422a825a801b126c51b400b800e19b400080050022003400586030afe00543ec83a705c2003c50740158016001c18780190afe180c0e2866d000a0dec00a83a710520b842c08a0f0ace15b42ab833105da0a841b886f7053209ec3a24015802e001a005c10906fa002c0e687e680170ca400381c50566002c01380070afe180c33680050cfe008c3ec83a70f6e0b84007c56d05da1f441858a0880170acc084800b0fce04244f9800b800e0c3413e82b5028e002c00c830f064a00bc19384550486020c23c400d8022003c006801505661f9a00ac0070c06049400a82b3000e0014437881b0612282200ac007000a03ec17082dc801b0ca4006400f801a0044000810906fa0bcc003800106fa00143368b130652049412b881b01f616141d382cf14562692006c007000a0044336835f05660034301857f06f6003c3f387d90ed21e5423d83a710520b8424285670ada03ec07c85570502082c05286f70b961d12007c007000a0044006866d056615fc301800f024a21bc1d382e1141e15b407780fb066207e4440881a801f004400680010656001c002867f123e145428986030cda15fc23d833104d60dec1af81c106d201dc106800f0f3220341d382e1090a15b407a855706360a043e6834b01462a4a007c0070382180c336847b066209ac1b4820d023219fc2bf800506be003c2e385cb07761fdc4ea88bb074e10f40bf4011800e00040088015004a1f7c00d8030804b0094194800705661f9c00c8046804f039c0234025800e0acc25381c5004a039c3f3881b05620cc411f40258c561d3c0e2800506be008c3ee808f027e01ac1534023800e0ef4158401b952e20b200ac0150566103a00ac01505660a1a00ac001056600440e080150fce1d3c01587dc802b001c0e082b30c060d7c3a7801510c61ea444580dd0c9e12243db894d066205f422d80770e72206c3828a97065d005613581c106be023c4214011801a0004084837d081d00360038011000204241be80150b0a246c003830d04fa0ad41658147064a19141938381085e11541e3804b0536091418483ff0526088c108800d010500561be801a80230424000837d03f6002e0a38455056a070c0c089db00490006159800b00220004143801480370014220401586a6103c009c1b90616008a000c013002a002c003805b000a0ddc00081cf000e0b442bf84390076013406e898306361f9c3f9896d007d0006003857f087200ec002837705ce18ac1d987d30f3620dc0c687b90fe6009c1d38001105a006c4c489791046066407786d5093a1c3c2838a5f0719006e0038059019a0b8c0908111139204ac0ff83328003000400d898912f2208c0cc8104802b0a1c0058011081e0c241a9826b06d204f40d9400b8566004c008835f001600b401e80410086001c40d80650fce181400a4043800e10e401e835f13e61fcc51b8015802a001a020c007000a20343ec8041104900b6143840f005900ce194832b0059002e0038013002200141af803d06ee00cc02184390016001c3cc87950fe60056102804114c2126c2c780148017001c2bf800506ee00cc005881b00ca1f9c302820514c203642028362801700f451b8007000a0ddc1af800b13e5010e002835f10de1e7c406800b0fb100ce143840f00b61844003843904d60c94112857f007a18ac002835f008600dc04c81bd00fa) (ReplayFast.packedGroup 1 0x2b30006000427740038bee0006000800b0012055400380010012002c00283b300060044009800d001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476087 : (runProg 6 (evenMask 217) (s2476087,get4 s2476087 0) p2476087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h50 h58 h60 h64 h90 h93 h122 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2476087 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4013,(R u1 Z5 1),(R u1 Z5 1)⟩,Z922,(R u37 Z1906 37),Z2810⟩,⟨⟨Z293,Z4129,Z293,Z293⟩,(R u7 Z1146 7),Z2183,(R u57 Z3110 57)⟩,⟨Z514,(R (R Z1389 u89 89) u123 123),Z2378,Z3545⟩,⟨(R u71 Z736 71),Z1712,Z2653,Z3924⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4051 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,Z966,(R u37 (R u7 Z1971 7) 37),Z2850⟩,⟨⟨(R u7 Z342 7),(R Z4154 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1194,Z2251,(R (R Z3233 u64 64) u191 191)⟩,⟨Z547,(R u30 (R u26 Z1512 26) 30),Z2415,Z3663⟩,⟨Z775,Z1760,Z2686,Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1017,Z2033,Z2904⟩,⟨(R u1 Z398 1),Z1222,(R u101 Z2304 101),Z3322⟩,⟨Z597,Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩,⟨Z800,(R (R Z1839 u44 44) u164 164),(R u101 Z2742 101),Z3972⟩⟩,⟨⟨⟨Z179,Z4096,Z179,Z179⟩,(R u30 Z1087 30),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨(R u26 Z460 26),(R u30 (R u26 Z1293 26) 30),Z2346,Z3424⟩,⟨Z693,(R u30 Z1608 30),Z2600,Z3868⟩,⟨Z876,Z1867,Z2790,(R Z3993 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,(R u37 Z1911 37),Z2817⟩,⟨⟨(R u7 Z305 7),Z4136,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1165 71),(R (R Z2193 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨Z522,Z1425,Z2383,Z3610⟩,⟨(R u71 Z745 71),Z1730,Z2657,Z3930⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4055 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,Z973,(R u101 (R u71 Z1997 71) 101),Z2858⟩,⟨⟨(R u71 Z361 71),Z4161,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1201,Z2258,Z3257⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 (R u26 Z1518 26) 30),Z2424,Z3689⟩,⟨Z781,Z1787,(R Z2698 u124 124),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4077,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1021,Z2051,(R Z2909 u128 128)⟩,⟨(R (R Z436 u89 89) u105 105),Z1226,Z2329,Z3328⟩,⟨(R Z621 u5 5),Z1572,(R Z2482 u128 128),Z3774⟩,⟨Z811,Z1848,Z2757,Z3976⟩⟩,⟨⟨⟨Z185,Z4105,Z185,Z185⟩,Z1118,Z2117,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z479,Z1353,Z2358,Z3445⟩,⟨(R Z702 u94 94),(R Z1653 u94 94),(R Z2616 u179 179),Z3899⟩,⟨Z891,(R u37 Z1876 37),Z2794,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u101 Z1935 101),Z2832⟩,⟨⟨(R u71 Z321 71),Z4142,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2214,(R u30 Z3178 30)⟩,⟨Z529,(R (R Z1444 u90 90) u124 124),Z2392,Z3633⟩,⟨(R u71 Z751 71),Z1750,(R u60 Z2667 60),Z3938⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4059 u50 50) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z994 u28 28) u148 148),Z2022,Z2875⟩,⟨(R u71 Z365 71),Z1210,(R Z2270 u124 124),(R (R Z3261 u125 125) u128 128)⟩,⟨Z577,Z1553,Z2433,Z3745⟩,⟨Z788,Z1813,(R u37 Z2706 37),Z3963⟩⟩,⟨⟨⟨Z157,Z4085,Z157,Z157⟩,Z1050,Z2055,(R u57 Z2920 57)⟩,⟨(R u26 Z450 26),(R u57 (R u26 Z1242 26) 57),Z2335,Z3359⟩,⟨(R (R Z651 u69 69) u93 93),Z1585,(R Z2486 u128 128),Z3817⟩,⟨(R u65 Z840 65),Z1856,(R Z2776 u50 50),Z3982⟩⟩,⟨⟨⟨Z189,Z4113,Z189,Z189⟩,(R Z1126 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z494,(R (R Z1363 u28 28) u155 155),Z2367,Z3472⟩,⟨(R u7 Z713 7),(R Z1657 u128 128),(R (R Z2641 u113 113) u123 123),Z3906⟩,⟨Z903,(R u101 Z1890 101),Z2798,Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z952,(R u101 Z1939 101),Z2839⟩,⟨⟨Z334,(R Z4147 u50 50),Z334,Z334⟩,Z1182,(R (R Z2220 u105 105) u123 123),Z3211⟩,⟨Z538,(R u30 (R u26 Z1506 26) 30),Z2408,Z3645⟩,⟨Z765,Z1754,Z2679,Z3943⟩⟩,⟨⟨⟨Z88,(R Z4064 u93 93),Z88,Z88⟩,Z1000,Z2028,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z369 71),Z1217,Z2276,Z3318⟩,⟨Z593,Z1559,Z2439,Z3752⟩,⟨Z796,Z1819,(R u37 Z2716 37),Z3967⟩⟩,⟨⟨⟨Z161,(R Z4091 u50 50),Z161,Z161⟩,(R Z1072 u69 69),Z2059,(R u57 Z2924 57)⟩,⟨(R u26 Z454 26),(R u57 Z1250 57),Z2341,Z3385⟩,⟨(R u30 Z671 30),Z1597,(R Z2511 u50 50),Z3824⟩,⟨Z865,Z1862,Z2783,Z3987⟩⟩,⟨⟨⟨Z264,(R Z4121 u50 50),Z264,Z264⟩,(R u7 Z1135 7),Z2154,(R u57 Z3013 57)⟩,⟨Z500,Z1372,Z2371,Z3501⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3913⟩,⟨Z917,(R u101 Z1898 101),Z2803,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4015,(R u1 Z6 1),(R u1 Z6 1)⟩,Z924,(R u37 Z1907 37),Z2811⟩,⟨⟨(R Z295 u69 69),Z4131,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1148 7),Z2185,(R u57 Z3111 57)⟩,⟨Z515,(R (R Z1390 u89 89) u123 123),Z2380,Z3550⟩,⟨(R u71 Z739 71),Z1723,Z2654,Z3926⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4052 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u37 (R u7 Z1973 7) 37),Z2853⟩,⟨⟨(R u7 Z343 7),(R Z4156 u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1195,Z2253,(R (R Z3234 u64 64) u191 191)⟩,⟨Z548,(R u30 (R u26 Z1513 26) 30),Z2418,Z3665⟩,⟨Z776,Z1763,Z2689,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1018,Z2034,(R Z2906 u128 128)⟩,⟨(R u65 Z415 65),Z1223,(R u101 Z2311 101),Z3324⟩,⟨Z598,Z1568,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3767⟩,⟨Z801,(R (R Z1842 u44 44) u164 164),(R (R Z2748 u113 113) u125 125),Z3973⟩⟩,⟨⟨⟨Z181,Z4099,Z181,Z181⟩,(R u30 Z1091 30),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z467,(R u30 (R u26 Z1305 26) 30),Z2353,Z3425⟩,⟨Z696,(R u30 Z1609 30),Z2606,Z3896⟩,⟨(R u26 Z878 26),Z1868,Z2791,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,Z938,(R u37 Z1913 37),Z2821⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4138,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),(R (R Z2194 u44 44) u171 171),(R u57 Z3123 57)⟩,⟨Z523,Z1426,Z2385,Z3612⟩,⟨(R u71 Z746 71),(R Z1735 u50 50),(R u60 Z2664 60),Z3932⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4056 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,Z982,(R u101 (R u71 Z1999 71) 101),Z2859⟩,⟨⟨(R u71 Z362 71),Z4163,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1203,Z2262,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u30 (R u26 Z1519 26) 30),Z2427,Z3690⟩,⟨Z782,Z1788,(R Z2699 u124 124),Z3959⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,Z1022,Z2052,(R Z2910 u128 128)⟩,⟨Z440,Z1227,Z2330,Z3351⟩,⟨Z626,Z1574,Z2483,Z3810⟩,⟨(R u1 Z814 1),Z1851,Z2767,Z3978⟩⟩,⟨⟨⟨Z186,(R Z4108 u50 50),Z186,Z186⟩,(R Z1123 u94 94),Z2122,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z481,Z1355,Z2359,Z3469⟩,⟨(R Z704 u94 94),(R (R Z1654 u94 94) u128 128),(R Z2618 u179 179),Z3900⟩,⟨Z894,(R u37 Z1885 37),Z2795,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,(R u101 Z1936 101),Z2833⟩,⟨⟨(R u71 Z327 71),Z4143,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),(R (R Z2217 u105 105) u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z531,(R Z1473 u157 157),Z2394,Z3635⟩,⟨Z754,Z1751,Z2674,Z3939⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4060 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z995 u28 28) u148 148),Z2023,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z366 71),Z1212,(R Z2272 u124 124),(R (R Z3262 u123 123) u128 128)⟩,⟨Z579,Z1554,Z2434,Z3746⟩,⟨Z790,Z1814,(R u37 Z2708 37),(R Z3964 u93 93)⟩⟩,⟨⟨⟨Z158,Z4086,Z158,Z158⟩,Z1053,Z2056,(R u57 Z2921 57)⟩,⟨Z451,(R u57 (R u26 Z1244 26) 57),Z2336,Z3375⟩,⟨Z652,Z1586,(R Z2487 u128 128),Z3820⟩,⟨(R u65 Z843 65),Z1857,(R Z2778 u50 50),(R Z3983 u93 93)⟩⟩,⟨⟨⟨Z190,Z4115,Z190,Z190⟩,(R Z1127 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3010 57)⟩,⟨Z496,(R (R Z1364 u28 28) u155 155),Z2368,Z3475⟩,⟨(R u7 Z714 7),(R (R Z1658 u94 94) u128 128),(R (R Z2642 u113 113) u123 123),(R Z3907 u93 93)⟩,⟨Z906,(R u101 Z1891 101),Z2799,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4048,(R u1 Z37 1),(R u1 Z37 1)⟩,Z958,(R u101 Z1940 101),Z2841⟩,⟨⟨(R u7 Z339 7),Z4151,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1183,(R Z2221 u123 123),Z3226⟩,⟨Z540,(R u30 (R u26 Z1507 26) 30),Z2409,Z3647⟩,⟨Z769,Z1755,Z2680,(R Z3944 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4066,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,Z2029,Z2888⟩,⟨(R u71 Z370 71),Z1219,(R u37 Z2278 37),Z3319⟩,⟨Z594,Z1560,Z2450,Z3753⟩,⟨Z797,Z1822,(R Z2722 u181 181),Z3969⟩⟩,⟨⟨⟨Z162,(R Z4092 u50 50),Z162,Z162⟩,(R (R Z1074 u69 69) u93 93),Z2060,(R u57 Z2925 57)⟩,⟨Z455,(R u57 Z1251 57),Z2342,Z3386⟩,⟨Z680,Z1598,(R u122 Z2582 122),Z3825⟩,⟨(R u26 Z866 26),Z1863,Z2784,Z3989⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4123,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u7 Z1137 7),Z2161,(R u57 Z3014 57)⟩,⟨Z503,Z1375,Z2375,Z3505⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1678 1) 37),(R (R Z2646 u113 113) u123 123),Z3916⟩,⟨Z918,(R u101 Z1899 101),Z2806,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4016,(R u1 Z15 1),(R u1 Z15 1)⟩,Z926,(R u37 Z1908 37),Z2813⟩,⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1149 7),Z2188,(R u57 Z3116 57)⟩,⟨Z519,(R (R Z1391 u89 89) u123 123),Z2381,Z3599⟩,⟨(R u71 Z740 71),Z1725,(R u60 Z2655 60),(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4053 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u37 (R u7 Z1974 7) 37),Z2855⟩,⟨⟨(R u7 Z344 7),(R Z4157 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,Z2254,(R (R Z3235 u64 64) u191 191)⟩,⟨Z557,(R u30 Z1515 30),Z2420,Z3666⟩,⟨Z777,Z1765,Z2692,Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4073 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,Z2048,(R Z2907 u128 128)⟩,⟨(R u65 Z418 65),Z1224,(R u101 Z2317 101),Z3325⟩,⟨Z609,Z1569,Z2463,Z3769⟩,⟨Z803,(R (R Z1843 u44 44) u164 164),Z2753,(R Z3974 u50 50)⟩⟩,⟨⟨⟨Z182,Z4100,Z182,Z182⟩,(R u30 Z1093 30),(R u57 Z2076 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z470,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2354,Z3427⟩,⟨(R Z699 u94 94),Z1614,Z2613,Z3897⟩,⟨(R u26 Z881 26),Z1869,Z2792,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4038,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,(R u101 Z1933 101),Z2824⟩,⟨⟨(R u71 Z319 71),Z4139,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),(R (R Z2195 u44 44) u171 171),Z3158⟩,⟨Z525,Z1428,Z2388,Z3613⟩,⟨(R u71 Z748 71),(R Z1737 u50 50),(R u60 Z2665 60),Z3935⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4057 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z991 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),Z2862⟩,⟨⟨(R u71 Z363 71),Z4164,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1206,Z2264,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u30 Z1520 30),Z2430,Z3696⟩,⟨Z785,Z1791,Z2700,Z3960⟩⟩,⟨⟨⟨Z155,Z4079,Z155,Z155⟩,Z1038,Z2053,(R Z2911 u128 128)⟩,⟨(R u26 Z443 26),Z1228,Z2332,Z3352⟩,⟨Z629,Z1577,(R Z2484 u128 128),Z3811⟩,⟨(R u1 Z821 1),Z1852,Z2768,Z3979⟩⟩,⟨⟨⟨Z187,Z4110,Z187,Z187⟩,(R Z1124 u94 94),Z2126,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z490 u90 90),Z1358,Z2365,Z3470⟩,⟨Z705,(R (R Z1655 u94 94) u128 128),(R Z2619 u179 179),Z3902⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),Z2796,(R Z4001 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,Z948,(R u101 Z1937 101),Z2834⟩,⟨⟨(R u71 Z328 71),Z4145,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1175 71),(R Z2218 u105 105),(R u122 Z3201 122)⟩,⟨Z532,(R u30 (R u26 Z1501 26) 30),Z2401,Z3641⟩,⟨Z758,Z1752,Z2676,Z3940⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4061 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z996 u28 28) u148 148),Z2025,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z367 71),Z1213,(R Z2273 u124 124),(R (R Z3263 u123 123) u125 125)⟩,⟨Z588,Z1557,Z2435,Z3749⟩,⟨Z794,Z1817,(R u37 Z2712 37),Z3965⟩⟩,⟨⟨⟨Z159,Z4087,Z159,Z159⟩,Z1056,Z2057,(R u57 Z2922 57)⟩,⟨(R u26 Z452 26),(R u57 (R u26 Z1245 26) 57),Z2339,Z3382⟩,⟨(R u30 Z664 30),Z1588,(R u57 Z2499 57),Z3821⟩,⟨(R u65 Z849 65),Z1859,Z2780,Z3984⟩⟩,⟨⟨⟨Z191,Z4117,Z191,Z191⟩,(R Z1128 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨Z497,(R (R Z1365 u28 28) u155 155),Z2369,Z3488⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1666 1) 37),(R Z2643 u113 113),(R Z3908 u93 93)⟩,⟨Z909,(R u101 Z1892 101),Z2800,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,Z961,Z1957,Z2843⟩,⟨⟨(R u7 Z340 7),Z4152,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1189,(R (R Z2222 u105 105) u123 123),Z3231⟩,⟨Z545,(R u30 Z1508 30),Z2411,Z3651⟩,⟨Z771,Z1757,Z2683,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4067,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1008,Z2030,Z2889⟩,⟨Z386,Z1220,(R u37 Z2291 37),Z3320⟩,⟨Z595,Z1564,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3754⟩,⟨Z798,Z1825,(R u101 Z2729 101),Z3970⟩⟩,⟨⟨⟨Z163,Z4093,Z163,Z163⟩,(R (R Z1075 u69 69) u93 93),Z2061,(R u57 Z2926 57)⟩,⟨(R u26 Z456 26),(R u57 Z1253 57),Z2343,Z3388⟩,⟨Z685,(R Z1605 u93 93),(R Z2590 u113 113),Z3854⟩,⟨(R u26 Z869 26),Z1865,Z2786,Z3990⟩⟩,⟨⟨⟨Z287,Z4125,Z287,Z287⟩,(R u7 Z1139 7),(R Z2165 u105 105),(R u57 Z3015 57)⟩,⟨Z509,Z1384,Z2376,Z3519⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1692 65) 101),Z2647,Z3919⟩,⟨Z919,(R u101 Z1901 101),Z2807,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4034 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,(R u37 Z1910 37),Z2815⟩,⟨⟨(R u7 Z304 7),(R Z4134 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1161 71),(R (R Z2191 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨Z520,(R Z1392 u123 123),Z2382,Z3608⟩,⟨(R u71 Z742 71),Z1727,(R u60 Z2656 60),(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4054 u93 93),(R Z61 u130 130),(R Z61 u130 130)⟩,Z971,(R u101 (R u71 Z1988 71) 101),Z2856⟩,⟨⟨(R Z360 u136 136),Z4160,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1200,Z2256,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 (R u26 Z1517 26) 30),Z2421,Z3670⟩,⟨Z779,Z1773,(R Z2694 u124 124),(R Z3954 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1020,Z2049,Z2908⟩,⟨(R u65 Z424 65),Z1225,(R (R Z2325 u105 105) u125 125),Z3327⟩,⟨(R Z620 u5 5),Z1571,Z2479,Z3771⟩,⟨Z804,(R (R Z1844 u44 44) u164 164),Z2755,Z3975⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,Z1114,(R u57 Z2080 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z477,Z1341,Z2356,Z3443⟩,⟨(R Z701 u94 94),Z1637,(R Z2615 u179 179),Z3898⟩,⟨(R Z887 u50 50),(R u37 Z1875 37),Z2793,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,(R u101 Z1934 101),Z2829⟩,⟨⟨(R u71 Z320 71),(R Z4141 u50 50),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2201,(R u30 Z3167 30)⟩,⟨Z526,Z1437,Z2389,Z3632⟩,⟨(R u71 Z749 71),Z1749,Z2666,Z3936⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4058 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z992 u28 28) u148 148),Z2011,Z2863⟩,⟨⟨(R u71 Z364 71),Z4167,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1209,Z2267,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z573,(R u30 Z1524 30),Z2432,Z3743⟩,⟨Z787,Z1799,(R u37 Z2703 37),Z3961⟩⟩,⟨⟨⟨Z156,Z4080,Z156,Z156⟩,(R Z1046 u5 5),Z2054,(R u57 Z2919 57)⟩,⟨Z444,(R u57 (R u26 Z1239 26) 57),Z2333,Z3353⟩,⟨Z632,Z1584,(R Z2485 u128 128),Z3813⟩,⟨(R Z833 u145 145),Z1854,Z2769,Z3980⟩⟩,⟨⟨⟨Z188,Z4112,Z188,Z188⟩,Z1125,Z2135,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z493,(R (R Z1362 u28 28) u155 155),Z2366,Z3471⟩,⟨(R u7 Z710 7),(R (R Z1656 u94 94) u128 128),Z2639,Z3905⟩,⟨Z902,(R u101 Z1889 101),Z2797,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4044 u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,Z950,(R u101 Z1938 101),Z2837⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4146,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1177,(R (R Z2219 u105 105) u123 123),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨Z535,(R u30 (R u26 Z1505 26) 30),Z2404,Z3644⟩,⟨Z762,Z1753,Z2677,Z3941⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4063 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z999,Z2026,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z368 71),Z1215,(R Z2275 u124 124),Z3317⟩,⟨Z592,Z1558,Z2437,Z3750⟩,⟨Z795,Z1818,(R u37 Z2714 37),Z3966⟩⟩,⟨⟨⟨Z160,Z4088,Z160,Z160⟩,(R (R Z1070 u69 69) u93 93),Z2058,(R u57 Z2923 57)⟩,⟨Z453,(R u57 Z1248 57),Z2340,Z3384⟩,⟨(R u30 Z668 30),Z1589,(R u57 Z2503 57),Z3823⟩,⟨Z864,Z1861,Z2781,Z3986⟩⟩,⟨⟨⟨Z247,(R Z4120 u50 50),Z247,Z247⟩,Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3012 57)⟩,⟨Z499,(R (R Z1366 u28 28) u155 155),Z2370,Z3500⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123),Z3910⟩,⟨(R Z915 u90 90),(R u101 Z1895 101),Z2802,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4050 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,Z964,(R u37 (R u7 Z1962 7) 37),Z2845⟩,⟨⟨(R u7 Z341 7),(R Z4153 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,Z2250,(R (R Z3232 u64 64) u191 191)⟩,⟨Z546,(R u30 (R u26 Z1511 26) 30),Z2414,Z3661⟩,⟨Z773,Z1758,Z2685,Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4070,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1009,Z2031,Z2895⟩,⟨(R u1 Z389 1),Z1221,(R Z2299 u173 173),Z3321⟩,⟨Z596,Z1565,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨Z799,Z1831,(R u101 Z2736 101),Z3971⟩⟩,⟨⟨⟨Z164,Z4094,Z164,Z164⟩,Z1076,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨(R u26 Z459 26),(R u57 Z1254 57),Z2344,Z3390⟩,⟨Z687,Z1606,Z2594,Z3866⟩,⟨(R u26 Z875 26),Z1866,Z2788,Z3991⟩⟩,⟨⟨⟨Z290,Z4128,Z290,Z290⟩,(R u7 Z1145 7),Z2170,(R u57 Z3106 57)⟩,⟨Z512,(R Z1388 u89 89),Z2377,Z3524⟩,⟨(R Z728 u143 143),(R u101 (R u65 Z1698 65) 101),(R u60 Z2652 60),Z3922⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),Z2808,(R Z4011 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476087 ok2476087)
