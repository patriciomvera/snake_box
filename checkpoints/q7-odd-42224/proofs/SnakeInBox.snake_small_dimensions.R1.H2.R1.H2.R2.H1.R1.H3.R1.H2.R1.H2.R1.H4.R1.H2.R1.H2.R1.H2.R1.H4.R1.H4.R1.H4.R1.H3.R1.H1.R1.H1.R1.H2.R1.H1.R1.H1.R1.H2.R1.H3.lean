import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2483662 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 102266795671606) (lf 286725) (lf 286725)) (lf 123708011454609) (lf 876623) (lf 62129856929895)) (node (node (lf 647215) (lf 139651399532616) (lf 647215) (lf 647215)) (lf 129205167038635) (lf 51132995510293) (lf 884828)) (node (lf 117110136283269) (lf 16174686353) (lf 1008927827197329612) (lf 3342663)) (node (lf 414348759850450956) (lf 4362469408) (lf 130857454854342) (lf 85772107743256))) (node (node (node (lf 1409392645) (lf 109963645616186) (lf 1409392645) (lf 1409392645)) (lf 10773348923200854310916) (lf 7315628109) (lf 140203907735727)) (node (node (lf 5435957257) (lf 125358553464916) (lf 5435957257) (lf 5435957257)) (lf 130303739076749) (lf 122060287959190) (lf 141304291655872)) (node (lf 118208171548823) (lf 30239925518358) (lf 123710025162911) (lf 3244383)) (node (lf 6375612447) (lf 55531042054213) (lf 7584161865) (lf 131951596797976))) (node (node (node (lf 319495) (lf 117660629778496) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 1695943) (lf 141303419314385)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 1008925627771322520) (lf 3260687)) (node (lf 17593863929864) (lf 103916399665325) (lf 53332488618016) (lf 11543085063)) (node (lf 18144022470681) (lf 8412670172895966150788) (lf 8255299691) (lf 131951865233436))) (node (node (node (lf 10268844169) (lf 15301640259) (lf 10268844169) (lf 10268844169)) (lf 96768164659336) (lf 132506252353737) (lf 1745077)) (node (lf 10182728842672787832836) (lf 11216124835161333678124) (lf 6510321749) (lf 3309861)) (node (lf 10404369013426501148690) (lf 17114341551) (lf 1876069) (lf 1105999)) (node (lf 87046201075363972919787536) (lf 468418346611163144) (lf 7584194605) (lf 139649520484396)))) (node (node (node (node (lf 1204357) (lf 109963377180726) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 1794253) (lf 62129856897071)) (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 50583239688212) (lf 8523825246)) (node (lf 30238247673875) (lf 3691405347) (lf 53332690034719) (lf 3260747)) (node (lf 121506572230797) (lf 17248559293) (lf 1071984270166769830) (lf 102264782405656))) (node (node (node (lf 11074084997) (lf 117660227125306) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 14832738501) (lf 1974385)) (node (node (lf 2951695242168969035784) (lf 123159664394326) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8707655931444491223180) (lf 119311441764553) (lf 3195139)) (node (lf 118209782210711) (lf 12282282134) (lf 140202699612319) (lf 3309933)) (node (lf 423355959239458838) (lf 55531042021381) (lf 132506789404873) (lf 100066027552796))) (node (node (node (lf 1368199) (lf 131954281152576) (lf 1368199) (lf 1368199)) (lf 12282290339) (lf 53331750395977) (lf 9445818464107209818288)) (node (lf 5570224147) (lf 1433767) (lf 6107586587) (lf 3227927)) (node (lf 119307817394327) (lf 106115557138589) (lf 141302345441441) (lf 12214255623)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 16040943787) (lf 102266124582956))) (node (node (node (lf 7379382255801213173892) (lf 16107044931) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127555161342088) (lf 8855446076609906966728) (lf 1007707)) (node (lf 99516339626131) (lf 132503030849709) (lf 6241820749) (lf 3326247)) (node (lf 102814874558611) (lf 17114292407) (lf 486445941139456036) (lf 14362001415)) (node (lf 106113677910169) (lf 119311039013061) (lf 7315497005) (lf 1474627)))) (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 11208532131) (lf 1794243) (lf 69826438291503)) (node (node (lf 1433759) (lf 15435874383) (lf 1433759) (lf 1433759)) (lf 486415151055323148) (lf 990910679573102740) (lf 17114718431)) (node (lf 47832446984211) (lf 103915996881045) (lf 69825364451415) (lf 3211601)) (node (lf 6936696433977169445004) (lf 565315) (lf 7047274597) (lf 109961363914776))) (node (node (node (lf 13221601413) (lf 131953878499386) (lf 13221601413) (lf 13221601413)) (lf 12148056197) (lf 14832738445) (lf 508967238281003056)) (node (node (lf 14026940557) (lf 139652339056726) (lf 14026940557) (lf 14026940557)) (lf 1433647) (lf 119311441666201) (lf 3285391)) (node (lf 7896026205551422750854) (lf 67074169126938) (lf 1843297) (lf 3342703)) (node (lf 14966595743) (lf 125907840344261) (lf 16175145189) (lf 13087506460))) (node (node (node (lf 40133852209157) (lf 1695811) (lf 40133852209157) (lf 40133852209157)) (lf 15503646887) (lf 53331750363153) (lf 1007699)) (node (lf 10403111059) (lf 35737416622125) (lf 14967070875) (lf 3277083)) (node (lf 972861642219094152) (lf 851282596235411612) (lf 9445746397716005126304) (lf 12885426183)) (node (lf 35736342732817) (lf 8486430125394151096454) (lf 7584194667) (lf 109962706092076))) (node (node (node (lf 112711552868493) (lf 13422420040) (lf 112711552868493) (lf 112711552868493)) (lf 32438613270563) (lf 6107603027) (lf 8523833403)) (node (lf 99516339658901) (lf 12953460909) (lf 105180088500219139439820828) (lf 3178801)) (node (lf 120409073901723) (lf 17114259615) (lf 1062977070777794724) (lf 15301640199)) (node (lf 106113677893785) (lf 8560262142083443769540) (lf 130307900350637) (lf 1695924)))) (node (node (node (node (lf 873787397950718084) (lf 139650191573046) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 5436448837) (lf 132507192090855)) (node (node (lf 1140957193) (lf 17046683727) (lf 1140957193) (lf 1140957193)) (lf 130304812884139) (lf 47834259308566) (lf 141304358772929)) (node (lf 87421443301523) (lf 1499191) (lf 105785658223678075989245982) (lf 3277139)) (node (lf 8117414155484147122316) (lf 1614019) (lf 7047274569) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 109964048269376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229502117) (lf 647239) (lf 132507191877809)) (node (node (lf 11879587985) (lf 139653010145376) (lf 11879587985) (lf 11879587985)) (lf 3154468903) (lf 123709622395033) (lf 3326217)) (node (lf 144128933447761928) (lf 103366643761306) (lf 53332555735073) (lf 10200743943)) (node (lf 1302679) (lf 8412670172896167502018) (lf 1925227) (lf 117658213859356))) (node (node (node (lf 9731907717) (lf 14362001475) (lf 9731907717) (lf 9731907717)) (lf 15637733541) (lf 101553901350691461298487312) (lf 679987)) (node (lf 46731190509587) (lf 62126769446957) (lf 6510321755) (lf 3244321)) (node (lf 32437673631771) (lf 17114341563) (lf 7181475939) (lf 1597575)) (node (lf 53330676293657) (lf 57729259987013) (lf 7584194661) (lf 123156845821996))) (node (node (node (lf 918828891648401540) (lf 123158724870216) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218878664867) (lf 1744981) (lf 8188166236)) (node (lf 117110136316053) (lf 132504104607917) (lf 123709890928845) (lf 3178821)) (node (lf 981886983952621714) (lf 1144016572148727966) (lf 495453140528414758) (lf 16107044871)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 130307497500845) (lf 15302295652))))) (node (node (node (node (node (lf 286739) (lf 105565330604086) (lf 286739) (lf 286739)) (lf 7084274890716363292816) (lf 12175328519692063703106) (lf 69826572574827)) (node (node (lf 9961593105864873607174) (lf 14227767375) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082649251) (lf 50583239802948) (lf 2089087)) (node (lf 7822122132367603810436) (lf 132504104607889) (lf 1826911) (lf 3162443)) (node (lf 88521223397525) (lf 4362469408) (lf 130857454854310) (lf 94568200896536))) (node (node (node (lf 2483200005) (lf 12482895930) (lf 2483200005) (lf 2483200005)) (lf 11611185315) (lf 14027432133) (lf 140203773452463)) (node (node (lf 3288604689) (lf 126458065109076) (lf 3288604689) (lf 3288604689)) (lf 130304812884109) (lf 118761685827734) (lf 141303352131776)) (node (lf 118209782161559) (lf 3691298838) (lf 140202833862815) (lf 3277151)) (node (lf 2080595991) (lf 46734143692805) (lf 132506789404901) (lf 139648178307096))) (node (node (node (lf 581639) (lf 123158187999296) (lf 581639) (lf 581639)) (lf 10846928735012479320070) (lf 1827023) (lf 9445818464107210014928)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 1794139) (lf 3293455)) (node (lf 88520954929301) (lf 103916399665309) (lf 123710025179297) (lf 11543830572)) (node (lf 35736342749213) (lf 1630279) (lf 7449960491) (lf 139648446742556))) (node (node (node (lf 110511187435657) (lf 15302418532) (lf 110511187435657) (lf 110511187435657)) (lf 127555161342116) (lf 123709085524113) (lf 15302557876)) (node (lf 86321931657363) (lf 11216124826914795126800) (lf 53332555767837) (lf 3326245)) (node (lf 87421711769747) (lf 17114341535) (lf 59930162520133) (lf 1695879)) (node (lf 88521357631641) (lf 468418346611146760) (lf 7315693645) (lf 12215287862)))) (node (node (node (node (lf 1335429) (lf 12214460470) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 1925325) (lf 69826572574767)) (node (node (lf 1695889) (lf 15034081376) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 14832836821) (lf 8523726942)) (node (lf 47830433718291) (lf 3691405331) (lf 69825498701911) (lf 3293515)) (node (lf 88521223348365) (lf 17248559281) (lf 130857387475110) (lf 105563317338136))) (node (node (node (lf 13221568645) (lf 123157785346106) (lf 13221568645) (lf 13221568645)) (lf 12148121765) (lf 15906480325) (lf 62129856946257)) (node (node (lf 9731940489) (lf 125358687682646) (lf 9731940489) (lf 9731940489)) (lf 8707709976289488486540) (lf 119311441764505) (lf 3227907)) (node (lf 6715326495144419672198) (lf 1531963) (lf 8265145767599913156766) (lf 3211631)) (node (lf 10805829787) (lf 97926090784102505085681668) (lf 16175145191) (lf 102265050841116))) (node (node (node (lf 1630343) (lf 139650862661696) (lf 1630343) (lf 1630343)) (lf 15503515811) (lf 62128917192781) (lf 9445818464106941382832)) (node (lf 3025491222364862709779) (lf 16040452263) (lf 4501428942933745877018) (lf 3277079)) (node (lf 720660063086346376) (lf 106115557073053) (lf 9445746397716005191888) (lf 12214919222)) (node (lf 18143888220177) (lf 98531217821735768159698950) (lf 130857723322538) (lf 105564659515436))) (node (node (node (lf 24740957888517) (lf 16107724912) (lf 24740957888517) (lf 24740957888517)) (lf 127555161325704) (lf 8265082710607389065360) (lf 1007675)) (node (lf 117108525670547) (lf 12953460911) (lf 51132995575837) (lf 3195179)) (node (lf 120407060603027) (lf 17114292399) (lf 468429893160960036) (lf 14362402902)) (node (lf 123705863954585) (lf 128107668906181) (lf 110016382146554406048989228) (lf 1597620)))) (node (node (node (node (lf 1335443) (lf 125356540198966) (lf 1335443) (lf 1335443)) (lf 11476967587) (lf 1925315) (lf 110620845065368920025317422)) (node (node (lf 1695903) (lf 15436734566) (lf 1695903) (lf 1695903)) (lf 130304007577771) (lf 1761367) (lf 140754603065566)) (node (lf 47832447049751) (lf 12685058197) (lf 69825364418591) (lf 3244369)) (node (lf 8117288054694580748428) (lf 581699) (lf 57731273498697) (lf 10201194520))) (node (node (node (lf 11074183301) (lf 139650460008506) (lf 11074183301) (lf 11074183301)) (lf 15369412773) (lf 15906480269) (lf 508967238012370992)) (node (node (lf 10805715081) (lf 125359358771296) (lf 10805715081) (lf 10805715081)) (lf 3288719403) (lf 123709622493385) (lf 3293443)) (node (lf 1253401) (lf 67074169061402) (lf 53332690051153) (lf 3252619)) (node (lf 10671579287) (lf 117111478853765) (lf 15638241481) (lf 109961632350236))) (node (node (node (lf 40133852274697) (lf 1695939) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 62128917192721) (lf 1007667)) (node (lf 84672462880915) (lf 62125695688749) (lf 122060556427418) (lf 3326235)) (node (lf 972865490711134344) (lf 12953542839) (lf 9445746397715736690848) (lf 12886007872)) (node (lf 53330676293661) (lf 8486466157489704943750) (lf 7315742821) (lf 13892943916))) (node (node (node (lf 95118293049477) (lf 13893173320) (lf 95118293049477) (lf 95118293049477)) (lf 58827831877675) (lf 5704933395) (lf 8255266875)) (node (lf 117108525703317) (lf 11879686289) (lf 123709890978005) (lf 3260721)) (node (lf 120409073868947) (lf 864793395251757214) (lf 1892455) (lf 15301927012)) (node (lf 123705863938201) (lf 7969930299079227113608) (lf 132507057823949) (lf 14228553812)))) (node (node (node (node (lf 1089541) (lf 105565599039546) (lf 1089541) (lf 1089541)) (lf 55528357404707) (lf 6241787981) (lf 140203907735787)) (node (node (lf 2214731789) (lf 17047347326) (lf 2214731789) (lf 2214731789)) (lf 130303739125901) (lf 51682885550102) (lf 141303419248833)) (node (lf 100615582834835) (lf 30239992635415) (lf 123710025195735) (lf 3277149)) (node (lf 8117414157133615890572) (lf 1630403) (lf 7584161893) (lf 123155503644696))) (node (node (node (lf 1105927) (lf 12885549120) (lf 1105927) (lf 1105927)) (lf 8412526040113556504708) (lf 778319) (lf 141303419347177)) (node (node (lf 14027071633) (lf 126459138850916) (lf 14027071633) (lf 14027071633)) (lf 7449468971) (lf 1008925627905638600) (lf 3162383)) (node (lf 17593863946260) (lf 106115557187765) (lf 53332622934096) (lf 10201653272)) (node (lf 14966579351) (lf 7822338331541218279556) (lf 7449976939) (lf 123155772080156))) (node (node (node (lf 10268778629) (lf 14362894422) (lf 10268778629) (lf 10268778629)) (lf 15637815463) (lf 123709085556937) (lf 67076786634802)) (node (lf 46731190542357) (lf 62125695672337) (lf 6241869909) (lf 3277089)) (node (lf 32437539397651) (lf 12953510063) (lf 6778806307) (lf 13422362631)) (node (lf 53330676293649) (lf 44535120437257) (lf 62129722662989) (lf 125355869110316))) (node (node (node (lf 918828892453707908) (lf 125357748158536) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082665643) (lf 51132995625029) (lf 999532)) (node (lf 99516339626117) (lf 132503030833297) (lf 123709890928797) (lf 3227973)) (node (lf 1286173) (lf 1581121) (lf 468430992672604198) (lf 16107233392)) (node (lf 106113677861009) (lf 8560262142083443753096) (lf 1080994218402152652) (lf 15436513382))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214362166) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624773776) (lf 1695949) (lf 62129856929839)) (node (node (lf 1187975) (lf 14228774996) (lf 1187975) (lf 1187975)) (lf 1053937981860438178) (lf 50583239802900) (lf 69827176546398)) (node (lf 7822230218758660702340) (lf 8855301943827497320592) (lf 53332690034775) (lf 3195211)) (node (lf 86322065875085) (lf 4362469408) (lf 1071984270166769830) (lf 12080840728))) (node (node (node (lf 4630683653) (lf 13893058618) (lf 4630683653) (lf 4630683653)) (lf 12148056227) (lf 14832771277) (lf 9372026984762365821102)) (node (node (lf 5436088337) (lf 131955623329876) (lf 5436088337) (lf 5436088337)) (lf 6936768500368374268044) (lf 122060220711062) (lf 3162371)) (node (lf 100615985488019) (lf 30239925518358) (lf 140202699612375) (lf 3318163)) (node (lf 6375596059) (lf 55530236715013) (lf 128108608659657) (lf 94568469331996))) (node (node (node (lf 1122439) (lf 125357211287616) (lf 1122439) (lf 1122439)) (lf 10847144907794593103878) (lf 1958095) (lf 9445818464107210014896)) (node (node (lf 5570207763) (lf 139654083887216) (lf 5570207763) (lf 5570207763)) (lf 1433771) (lf 6376104027) (lf 3326223)) (node (lf 84122774184073) (lf 103916399599773) (lf 141302345474265) (lf 1474567)) (node (lf 35736342749209) (lf 56630687899719) (lf 16040960235) (lf 12081004588))) (node (node (node (lf 13490069641) (lf 15435874371) (lf 13490069641) (lf 13490069641)) (lf 1044931881714614408) (lf 132505178546321) (lf 1040507)) (node (lf 99516071190675) (lf 11879702701) (lf 6510321741) (lf 3211559)) (node (lf 102815008792731) (lf 12550856879) (lf 59930430971973) (lf 14227767303)) (node (lf 106113677910173) (lf 128107668906183) (lf 7315693613) (lf 12483723322)))) (node (node (node (node (lf 1597573) (lf 13893025846) (lf 1597573) (lf 1597573)) (lf 3422855203) (lf 1794255) (lf 69826438324327)) (node (node (lf 1302663) (lf 15301640271) (lf 1302663) (lf 1302663)) (lf 59926672416811) (lf 14832804037) (lf 17249067247)) (node (lf 30238650343447) (lf 3959840803) (lf 53332690001951) (lf 3342667)) (node (lf 103914386137229) (lf 17248559265) (lf 1908841) (lf 10201096216))) (node (node (node (lf 10000375941) (lf 125356808634426) (lf 10000375941) (lf 10000375941)) (lf 11611185285) (lf 13758931085) (lf 62129856946225)) (node (node (lf 10805715085) (lf 126458199326806) (lf 10805715085) (lf 10805715085)) (lf 8707709974640019669132) (lf 123709622509769) (lf 3252619)) (node (lf 7895918115861830975622) (lf 32438948806682) (lf 9371954918371161129118) (lf 3285391)) (node (lf 10805829783) (lf 97926681079912863791333380) (lf 15638257865) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 12282355879) (lf 53331750395921) (lf 9445818463007429755056)) (node (lf 10134659219) (lf 1958063) (lf 14967087323) (lf 3195163)) (node (lf 7969714099905612644488) (lf 103915996946589) (lf 8302034753247350751392) (lf 12482723847)) (node (lf 35736342732825) (lf 127008023060679) (lf 1941613) (lf 11543273516))) (node (node (node (lf 95117487743109) (lf 17046683715) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 8855446076609906966672) (lf 8523833451)) (node (lf 117110136283283) (lf 16174686383) (lf 6241820701) (lf 3260715)) (node (lf 120409073885339) (lf 17114292383) (lf 486444291670442020) (lf 15033171975)) (node (lf 123708011454623) (lf 128107668971721) (lf 132507057873125) (lf 13423247432)))) (node (node (node (node (lf 1597587) (lf 126456051843126) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 1925339) (lf 110621361578709332567638062)) (node (node (lf 927837191354318982) (lf 16107044943) (lf 927837191354318982) (lf 927837191354318982)) (lf 95119232770189) (lf 51682885648454) (lf 141304358904033)) (node (lf 84022336846697872777953286) (lf 12148056213) (lf 105784551419033653416149022) (lf 3342673)) (node (lf 8117414157133615939732) (lf 680003) (lf 7584161895) (lf 13892780056))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 15369281669) (lf 1695823) (lf 508966138500743216)) (node (node (lf 11879456905) (lf 126458870415456) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 123709622493337) (lf 3326211)) (node (lf 18143619768341) (lf 549471593488007194) (lf 53332690051105) (lf 3187075)) (node (lf 1302683) (lf 125907571875973) (lf 16175145161) (lf 13892812828))) (node (node (node (lf 9740205138888510980100) (lf 14227767363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8486322024707295297670) (lf 101553310987325458780586000) (lf 811091)) (node (lf 1220629) (lf 62126769446959) (lf 1810525) (lf 3178785)) (node (lf 972865490711117960) (lf 12953542831) (lf 9445746396616225063072) (lf 548871)) (node (lf 35736342700049) (lf 1646665) (lf 59930565189677) (lf 116559775957036))) (node (node (node (lf 112711552966797) (lf 116561655005256) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 6107619411) (lf 8255135803)) (node (lf 99516071190661) (lf 16174686381) (lf 123709890977949) (lf 3326257)) (node (lf 981871590655615122) (lf 1144019870952046750) (lf 61029808136231) (lf 15435874311)) (node (lf 106113677893777) (lf 8560226109437932765320) (lf 132507057823917) (lf 14362771542)))) (node (node (node (node (lf 2483101701) (lf 12482797626) (lf 2483101701) (lf 2483101701)) (lf 55528357404677) (lf 6241755205) (lf 140203907735783)) (node (node (lf 2214731785) (lf 117661971955796) (lf 2214731785) (lf 2214731785)) (lf 103915460010125) (lf 122060287959238) (lf 141304291786976)) (node (lf 118207768879251) (lf 3691397158) (lf 140202833862875) (lf 3162463)) (node (lf 2214846491) (lf 1613893) (lf 62129454227529) (lf 125354526933016))) (node (node (node (lf 73735) (lf 13893107776) (lf 73735) (lf 73735)) (lf 1368103) (lf 909391) (lf 132507057856721)) (node (node (lf 14027202705) (lf 131956697071716) (lf 14027202705) (lf 14027202705)) (lf 7449468967) (lf 1008925627905638552) (lf 3211535)) (node (lf 13745371906056) (lf 106115557187757) (lf 53332622934048) (lf 10469212167)) (node (lf 1826975) (lf 8412634141899923931268) (lf 7315742763) (lf 125354795368476))) (node (node (node (lf 110511187370117) (lf 15033172035) (lf 110511187370117) (lf 110511187370117)) (lf 11879620745) (lf 132506252353741) (lf 1876181)) (node (lf 46730922074117) (lf 62126769446929) (lf 51133398294557) (lf 3178789)) (node (lf 50031738724379) (lf 12953510047) (lf 7181492323) (lf 13422878792)) (node (lf 87046200935750735069642768) (lf 468418346611163204) (lf 62129722662957) (lf 126455380754476))) (node (node (node (lf 647185) (lf 126457259802696) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 51132995624981) (lf 999516)) (node (lf 117108525670533) (lf 12953460881) (lf 123709890863261) (lf 3211591)) (node (lf 3394345040695296950284) (lf 532528) (lf 495453140528185382) (lf 17046683655)) (node (lf 123705863905425) (lf 647245) (lf 1067481769849749676) (lf 16107602032))))) (node (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (lf 8265006124671624741008) (lf 1679555) (lf 69826572574823)) (node (node (lf 1302673) (lf 14362001487) (lf 1302673) (lf 1302673)) (lf 1053944579064430763) (lf 46734747664404) (lf 8523825262)) (node (lf 1237015) (lf 3959873587) (lf 69825498701915) (lf 3244363)) (node (lf 121506572230805) (lf 12953559217) (lf 127558852591782) (lf 100065759117336))) (node (node (node (lf 4630814725) (lf 116560715481146) (lf 4630814725) (lf 4630814725)) (lf 15369281699) (lf 14027432077) (lf 9372022478413690945710)) (node (node (lf 5436219409) (lf 139652204838996) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486564) (lf 123709622509781) (lf 3187075)) (node (lf 118209782145171) (lf 12282290327) (lf 122610245099679) (lf 3342687)) (node (lf 6375596055) (lf 55531042086981) (lf 15638257893) (lf 12080873500))) (node (node (node (lf 1237127) (lf 126456722931776) (lf 1237127) (lf 1237127)) (lf 11745419427) (lf 1712209) (lf 8892402629997261095088)) (node (lf 1812127763) (lf 16040452267) (lf 6241869851) (lf 3277077)) (node (lf 119307280507029) (lf 106115557138605) (lf 141302345441489) (lf 1474695)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 15906726059) (lf 100067101294636))) (node (node (node (lf 13490135177) (lf 15436636262) (lf 13490135177) (lf 13490135177)) (lf 127554490237064) (lf 132506252353681) (lf 1007723)) (node (lf 117108257235091) (lf 106114751783085) (lf 6510321693) (lf 3227943)) (node (lf 120407194837147) (lf 12550856863) (lf 486445941139456068) (lf 14228185172)) (node (lf 123705863954589) (lf 128106595147913) (lf 59930162339885) (lf 12886376512)))) (node (node (node (node (lf 1204359) (lf 116560447045686) (lf 1204359) (lf 1204359)) (lf 2886000675) (lf 1925327) (lf 69826438324271)) (node (node (lf 1433735) (lf 15302516836) (lf 1433735) (lf 1433735)) (lf 59926403964965) (lf 121510330671253) (lf 17249067231)) (node (lf 47832447000599) (lf 3959840787) (lf 69825498701855) (lf 3178833)) (node (lf 121506572181645) (lf 1153027620096835744) (lf 62129454243941) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 126456320278586) (lf 11074117765) (lf 11074117765)) (lf 15369347237) (lf 15906611405) (lf 508967238281003088)) (node (node (lf 11879456909) (lf 131955757547606) (lf 11879456909) (lf 11879456909)) (lf 8707709976289488437388) (lf 123709622509721) (lf 3260675)) (node (lf 7896026205551489900678) (lf 67074169126954) (lf 9371950412022486253726) (lf 3309935)) (node (lf 1319071) (lf 117111747322053) (lf 132506789388489) (lf 10469531676))) (node (node (node (lf 13745036271621) (lf 13423370312) (lf 13745036271621) (lf 13745036271621)) (lf 15503581351) (lf 62128917192777) (lf 1007715)) (node (lf 10403094675) (lf 1450033) (lf 14832853147) (lf 3244315)) (node (lf 972865490711134356) (lf 864795044787617948) (lf 9445746397716005191840) (lf 12483354682)) (node (lf 53328528777241) (lf 7896134315035445444742) (lf 62129722712165) (lf 13087637548))) (node (node (node (lf 95118293082253) (lf 17047249022) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 5839167571) (lf 8523833435)) (node (lf 86321931657349) (lf 132504104607919) (lf 6241755165) (lf 3309867)) (node (lf 102815008776339) (lf 17114259631) (lf 486445941139210276) (lf 15033491552)) (node (lf 88521223381137) (lf 128107668906121) (lf 132507057873069) (lf 1474639)))) (node (node (node (node (lf 1597603) (lf 131953610063926) (lf 1597603) (lf 1597603)) (lf 93469629776035) (lf 1053962173398220994) (lf 110621361574202983892762670)) (node (node (lf 1187857) (lf 16107823216) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 51682885648406) (lf 141304358904001)) (node (lf 84023517546408279781031942) (lf 103366241058964) (lf 105785658228184424664121374) (lf 3227987)) (node (lf 8117414157133615939724) (lf 811075) (lf 62129454243913) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 663631) (lf 141303419363505)) (node (node (lf 14026940553) (lf 131956428636256) (lf 14026940553) (lf 14026940553)) (lf 7449485359) (lf 119311307448473) (lf 3350935)) (node (lf 18143619768329) (lf 12550758555) (lf 53332689952801) (lf 3219847)) (node (lf 14966579355) (lf 125908377182341) (lf 1080992019110461640) (lf 116558702215196))) (node (node (node (lf 84122371432581) (lf 14228676692) (lf 84122371432581) (lf 84122371432581)) (lf 11879637157) (lf 101553901283135817486237712) (lf 811059)) (node (lf 46730922074131) (lf 35737416605713) (lf 53332555817045) (lf 3211553)) (node (lf 1269787) (lf 12953542815) (lf 6913040483) (lf 1105987)) (node (lf 53328528744465) (lf 44535120453701) (lf 7315742765) (lf 117659287601196))) (node (node (node (lf 918820095555379332) (lf 117661166649416) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736881380318601250) (lf 102157552558725185994768402) (lf 8255283293)) (node (lf 117108257235077) (lf 106114751766673) (lf 121510733455517) (lf 3350935)) (node (lf 981886983952629915) (lf 1144019870683611294) (lf 495453140528414790) (lf 15436144742)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 132507057627309) (lf 15033860192)))) (node (node (node (node (lf 4630585349) (lf 13087752250) (lf 4630585349) (lf 4630585349)) (lf 1315075282931302404) (lf 7315497029) (lf 132507192058031)) (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (lf 130304812884133) (lf 999917878962077846) (lf 141304291786944)) (node (lf 100615985504407) (lf 3691397142) (lf 140202833862871) (lf 3211615)) (node (lf 2214846487) (lf 55530505183301) (lf 7047258185) (lf 126454038577176))) (node (node (node (lf 188423) (lf 116561118134336) (lf 188423) (lf 188423)) (lf 56628540137507) (lf 1712335) (lf 132507057660081)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450159) (lf 977398781112287384) (lf 3244303)) (node (lf 17593863946248) (lf 106115557187741) (lf 53332622835744) (lf 10470088732)) (node (lf 1318945) (lf 8412670170696942895236) (lf 7449960547) (lf 126454307012636))) (node (node (node (lf 13490004101) (lf 15033983072) (lf 13490004101) (lf 13490004101)) (lf 15637815461) (lf 132505178579089) (lf 1876149)) (node (lf 46731190509573) (lf 11215908654132681342992) (lf 6241869853) (lf 3227941)) (node (lf 10404368998033204142098) (lf 17114341559) (lf 6913024035) (lf 1695751)) (node (lf 87046201075363972919820304) (lf 468414498119122952) (lf 7584194637) (lf 131952938975276))) (node (node (node (lf 647199) (lf 131954818023496) (lf 647199) (lf 647199)) (lf 129204227498147) (lf 46734814781461) (lf 8188166236)) (node (lf 117110136348821) (lf 16174817457) (lf 121510330736797) (lf 3227975)) (node (lf 414348759850500116) (lf 532512) (lf 131407143297191) (lf 17046757502)) (node (lf 123708011454617) (lf 745551) (lf 1957999) (lf 17047126142))))))
set_option maxRecDepth 524288 in
private def p2483662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23ce16188f284ab012412a452d888614b21dcc39907710ef61cc83bc877f0e641df4625888a1892297c4430a5d14ae221852a87a70e6c1e943cf87360f3a313c4450c4d0f461cd83d0858f0b1c5014995830e26520d9c04703652a26303897c950f274433e4a858a3e153a541c46f021e125a4ebc3cd13ad1b0636080828d531aa40024a8180b2098253fc5cd054d29f6303868694f709fc1534a7989c219e253bc3a107b924de05c893694eb147c23084ad0a9529ce2708a3b13a90ba617d82e9012929c62e4828894df13844a4470585e60252379c4030c261c1439b872a8db71bcc39686da94db016c0a94a6b80c228640aa8431005a01ea534c123093d1d3e412874e94cf199433f4a658bea15c2531c9610606119c3244a6180c2052a52fc5b10c9929762d887c094b7166c2b44a598a2614444884a578d2e18743224a5394a6020a52ac76b0a06127a529c6bb0e6a1b52528c5f51461293e044808706f11b0639686c0949b142c4fb4a4b885e1402524c06f0321291e2fb8648920b27dc3bf893910650f061cc83c0903f207c48287aa948b16a430e864a9487019405f4a41820e0c8251fc3cd093928f62ec86809477194433c4a398caa11fc2b54a37823a128251ac5cd0d0128ce1ce8a14946308bc2b84a2f89aa281a516c429085e15c2515c5b10ae128a62ff8686944f133424e49098bfe2422512c06702a924be1c781b9125d288e1ae835b0129288617e892e943f0dbc1b88094943b048c0a94a1b878a284a50cc061017d285e222843f0c95285633e86510905284e2378498942317942f088bc941f113c31a4a0d849e188c2c14a0b8bc21a02504c2510651281e332867c8e9f1d3c04a4a05820e140c2504a038b920a12500c223049609f410b49ff82d206524fec24f0c3e160a4fdc30113f3019413449f78cca1a22352c7350d4a001237dc7330df527d62ec89f389c21a024f8c06704d127be083849893db18742c049eb8cd627a6273867c8e1b1c3420149e78cbe22fa4f2c5c50c95278e22883e093c31f844efc66b129524d649a824d0651277633084c0938f17342f289c693b716c445f49d986920c5a4ebc06707ed2756270848493a70f342c049d18ca21212356c10d02121ab24d9c3a11365273e28184a4939b043c18f49cb878a15ea378c24902590b9e17b82e701290b7e16f86f1010527260e78540938f0abc3f049c585b20e1235ec6bd0105270e2ab85769383020c38787350d7526fe0e98384937b11bc24249bb889e15024dcc12706511c1e3838402936f07341bf49b588de120a4d9c5570acd26c609184a2935f14d409d4929925215aa4d6c3a1125526ae27189a98742122238dc1bf07091c2638d86b188061ac438449a780ea0aba4d2c2c3042a0a224d1c67f1343193c2b4499f82460ca22d2c3cd0b4a161a4cec5e111c5266e01f8041064126662b489978c9e19ea4cac0cf099e05d24c9c5d90cf526460df837e931f0bb404a405d80ba0ecc1fb498d8b6a1932177c30305de0252381c46501291a9e35387030805262e2ab85689313114c31a498787a616b41e749858cca19ea4c1c5bb0b7e159a4c0c46f092d25fe1ef80a107b925f62ab857892f719c419749798ca61a224bbc62105da192a160c2cb058209a24b3c2f112cd259625c896492eb194c33e4973859209a24b8c6070c5d25be1e684a492db05a4069496b8e0a100a4b4c36b06da02524b3c22304c125960f9814c92730d5449c49638a161a220d5c1ab12af0ce40d7895692c30d841b1809492bf09a4108826a92bb09f4153495b85da09a24acc2f5045e09aa4abc2c501292556113826692a708ac17a826a92a30944133494f879a128a4a6c6651297179433d49498cd619f24a3c6510cf925161788943845609aa4a0c249065124fe2ab85910ad524f600c839907360fda49dc2a5054e10cc03b493986ae025249bc2bf126b06bc04a493385d609341344931887e11041fc492f85d60252496c26b04d2084411d492b88de121a366c7370d9924a632a8486924f0bc41158260924b249417882f5109124963e582ff0fbd248e25b80e702a1248627184888dd71cdc375491f84561f6a42bc857003124763b3888501292356427875d11a91bb640f874f00311b46368872d0dd9246e25c81ff02a5246617f8644922f16cc1198266922b0bfc32549138c121804488c08308061af439b8704825b0ca40dc812c921f138c486c1d30a79242e2d38582836706cc068812a9213140c342490784a2161a482c4fd09ea105a481c59110f6240632f87ec91ff13b433e48fd88de23ee276848491f3173447bc4d50d011b1603782ae8d6f020c35b86c491eb139c29e48f3842a0952478c39d090d23be180806104d123b615782ab04260a22475c1d906fd23a623385508303074c1bf417f846616c4180826b016e1932035c18102fe01ac0ad81590d5b001404186a90e6e1af2355c0050d5a1aaa473c08701120dca472c00508061aac399870691c719ac33d48e188ce0c0432546b5800a1adc35a48df85ea191246ec0a311b7020c17186f18d761cd437848d9868a0cdc15548d783ee079c04a48d5844a08c400c48d38b56094413448d18742120a209c4130031233e12086090af1233624b8659063d232e46588bb0b2a22f2465c59b0b222302464c8130b36205a463c2d906f9) (ReplayFast.packedGroup 6 0x1aa25b1c4d916c319a433e4b5f89ca2d762ef868096b7193c2b34b5983ea288a5abcb4d0acd2d4e2e88b5296ab0b5442f891116a7199c33d4b518c16180c4884b4f839e23d2544c58f15112d36327867e96970fcc5a4c39d0acd2d1e30e858a968b128c24e81bb019a04aa214c42907812d0e53e864f0aed2d062378494951719542bb445388a62a2a59fc5dd0c612cf60fa8b3b85fa0e3a59cc233062d2cde3358800966b07241bf42c385860854142498f8602263a599c39d07e52cc60d6812a948f194c343445f86120c2c35442fb85f6117c5234b2f86921eaa596c2f9068e0e3a595c5670caa120a063c331018e16f619783310b7a057c369870c9653136c33e4b17868e2c5a593c7a706961f1258cc7bf01f62c62592c7a901f61ec22dfc5bf0cb5244e31a863108a6112c4894b238aa20fb42a74b2189da281a58fc4e10cf92c7645c8881116211842568554963721e41e688a896331efc0748732962f0e3c17b8960833b06741bf4b1581f603a439f4807861a201a589c30f08e6196a588c66b11fd06760ce8330961f0adc3794b0d8ab2159a585c307021a0c7a584c6550af52c1e30d8692960b1c1c2ad86aa95732ae44884b0384a6160a394c307066917ae2f584030e512c0623884828c1f183c3434aff8efa21b44884afd8ef221a44884afb83aa0e12384c6030d0d13c638484f095f30d241a387a495ef068c1984af58f7603a407d876e95e713a4578c5df0cf12bbe21b843b0a752bb61ca839109052bae4cd874895d310dc21e862e91e303544784ae7911a21843b88910956b014c0a046c58d8a288a556caad071d19ce32886730cea2b3c38645db8b9e2ad42ed870a8c2f1cac30b49c18c6218d415e89c108a92b9628186888d4b22143524ae388ba1542570c897002e003400a801895bf08f42bc4add88c2154256dc229134e005a56cc0e901f61e3a56bcabd060e201256ac5090a7918ce21b843d0c652b4e20d841909112b4620f8488959f121420e8486899711c40ae84dd158a132a566cac50a292b2e1ca8391090d2b260e2837e958f1c7c28a4ac588e213142424ac383421a22560ca5303bd2afe21e843b0d092af61ca83970cb52aee338850f0d112ae63058686956f121c1d486a8956b173c2b783a70e152ace1ce8038956317fc2c14aaf846e0c5a11cc2390ae12ab61ae82ee820b002c0824aab8c0e1a12554c0cf0209173e2e785590ad12a9e23884d709091a9600686a4954b140c24b4a8d907a2a32479c00d11e500f601f803d02792a8e22b86a70e1d2a3e3f88a8e9543203400b800d002a1ec254fc0db09c6121254ec67112c52a6e3388a7c95330e842b5444988a211245494a978dfe0f2254ac5570af525ae006896a9527141c28789108a6f14dc31a40cb88e604240654987801a261a548c47309092a3e00b8015001a1cda546c017002a00343b346d182be1b4413a4a8b889624424c3c015002e1c624b5c017002a1bb2479c017002a1cb2352c0170d4921be281853c8d9f1b3c0af43a387461222435c2d90c69219e1a2806f0549218e23386950aa9217e16a85d11221216e33289f706fe0df433e81a1098a145405188578d6e1c9a429c0e7023605bc0a5836500c2025214bc29b052e00e2427c059017d20de283850b0e1a1ac435f86b5100f156c32d416f823205bc06947eb8d0219ec26f84ef0cce1c1a267c4cf06711f3e442827d05020034352c0150e7d088635286ab0dba1c1c2f18220835702340d540198ef600623b7c76f0fd51e3e39d878e8f631d2c3e747678ea61ec239bc7470e6d1cfe3b388568e6b1dac39a47338eee1cca396c73f0e591c963b987248e3b1dfc38e47198e861c6238bc75d0e2d1d8e2208986882f1d8c20b439b80960e6a3acc04911e50f4e22083d2879f11041e743d188820f4237bc7630ded0f2e21c83ca879310e41e443c788720f1a1e5c39307950f261c983c8878f0e4c1e344178eb2105a00bc017082d00360068416802b005420b401990d600623f5c85f00311e3e3c780188f9f201c00c47b1906e006239bc7eb00311cd642d80188e67219c00c472d8f620062392c86300311c7643780188e331f3c00c4717909e006237bc85300311046208801887370e6c00c4407880e00621ccc39900311bd637b86f48dd31bdc37446e38dee1b8a369c6f70da51ae637b86b888071c9420140838e4a020a002c72500091abe39686ae88ef1ccc23b46e78e661b9a36fc7330dbd1b2639986c88dff1ccc37f470b8e6e25aa354c7370d511aee39a86ba8d871cd438e44778e2e11da35fc71908ed100e385840281071b0c04146bb8d76020a359c6bf0105001635980048d5f1abc002492f808e24ba356c03f0d591bce21e86f28357024c0d549fb8b6a27ea518c5a71461207e412881e80bb12dc02e498b8b22262a4c3c39b130d280e183831e92b316c44ac491780ce245a121c0410485045601f8114848b01041224477872a11da30ac43d0c29115e21b8456875b0e441d64613887a184a30bc43d0c2d146621d85188a2b10ec28a45178876145a1d5c3910755015601e80548797010c1e543c980860f221e3c043078d115621b845488b310dc22c4117807e045a4fec5ab13f90eee1cc83ba80d30114034446b887e11aa236c43f08d911a621f84688263011c098412b808e04aa097c047025d)) (q (ReplayFast.packedGroup 6 0x298c40c86710fc6061c0c5831701fe03a44078b250cbe09e440987c70bca29e20c5c7e3031608ac3e3418b8e96203453188190fc608cc138418782d61d2c40681e505de07e4408880114c620643f18671030e1f1c0c58b3904e1062e07f8b1f101d061e115831703160a920c1c16b030607d43a5880d12ad060e0b4816b03061f8c4ec8c1f055505ae0b5821305f2061c3a5880d127201bc0cb88d902da17dc2f78aa082d71f8c0c382130e9620345318b2d1032293c34d881102d603fc5aa880e82d71d2c406819b032a276403a8073036a0a5411482a1012a1ec4166816b0b962a82109c213103220343a58a628427084c0c38c1d0f8e30644084c1f844a276260ec69b11d2306e28189f698332534503881309c219744074bfb8b3e133e1d08bb0861f138424442138e96203410989391001084e406874b14c6084c17f838f0d3620644088671163e203c07f87e284271f1c0c3874b101a066c0ca82130866109c53181b510321d2c40682ef012a0b3432385b104e325344094213830e06540ab819b0f8e1d2c40680790012006c1098961127220040bc84c3103219c44058749100a0cc41388b77130a0c3c35585e90e0d084e0c381b50329061e3a5880d030e1f8c26784fd03f22fec17782f90606084a5fdc4cf0e5f07e434d838e899f133c40788110e5e20641ac8b37163d298e34b8bfb050e0794177472f8fc6061c26a831714ce08ac32f88130bca1f1a041c0830e5d133e33087e2855708c43d84287871e0c0c4b04213836a0c5c0c8802f00f1061e3f1818704261f1c26a874b101a03fc14388190cca197c5e58812850f1a5c1ac8287081610542e385c914c61402143c2c5050d061e0c384d512920ce44004213899e084c59b842f0bde2a8427a881109ee203c2e68a788427306417c818f05560abc1098c1a899f306417c818f099e307415544cf885e17bc55084cf183b09f460dc7b101d21f8a60cc0fb0fc5045e09f81410186045a60bc6651766261433e85e309b22442600cbff042e0b141ba4a5394a60772558c23d15612f9614085ef0c32172a55ec16d09a520de55e88368c6701043194853801e214a065c0d701952e36024804b0b092d562708a06906f10ec41b4ab985ba2d524e0cabf157118ce31989c0922718cc4894b5187223002224c43b08912b6e21e8b5088a710dc2294a598876296233ac34d15b5132e33a84ca952710ec5494aff91322bfa57ec89515f924d65f9893484e30c3413848f38b4e23ca378c0110de12ca62fb8b8c950319a459440cb8616032a4d9c2f3150124c62c989b2805700ac498405f8b66017a5c8c5b317c906ae04381aa964f16a45c84b1595f22c9a56cc0ff1629261e0788ad892d71f4c4c34763904a25aa0b7c0e702dd0f4e025876287a3012c1e9433580960f42138c66b04e20cd2607c89b001a303a60ac2810671304e04380610262054a608c4f309f2005a393c7270a2d303e44d8017002a1c725e7c5570b2615a2362c3550672084c142417382e6004c20a8bcf06710d2e1a586c495172a2c24c4bb984a22ee2606c2fd177d2a061168a8087cb12941f284a085a71774169863081d703f4075873698172cf45114bb98b4e161a096cbf302590f3e02583ce8b2f165c3038bb8952b164c54a46f180261bc231bc2510b0a18dc1314c0995ca1292603c6650d0d301609384a49533164c2ab8a9888a311440ed854098070d140b481989397164c2ab89ca98030e7c1d288e497ff06e41944bfd8b9a19125ecc7bd01f62f625fdc38f06c22e2a5fcc4ed0cfd2fde1a48b3c97eb13d42694bf3808e01241944bf189ce1a02014c263005209a25f7c2f300b22fb6116826a96132c2424c405f80be0ed41fa4beb8bc226125f4c20f04852f9e308868697cb017c5f1c23504d52f86215864c97bf17344c24bdd8cca29f25edc22504621c7247dc0db11f52f6639280e90f792f5e1fa8bd588560f025e9c84105b21f5a5e8c6f50e192f3e1628284979b13b45e5c5e50cfd2f262ec85570b1e15a25e3c34d062d110e22284430d252f162e286269787155c2c785788057101421f844100560fc25e0c06704d52efe032826a977b094c194402b80560f0205ac263016a099a5ddc66513d123ce11a82270736161a3dac7b511e52ee61e2850b0aee193c34245898b5a0f342c44bb7858a0b2616482168257005400b839b0e6a147c252849d095e04aa53dc5ef14f52ed64e886789767199c2e9867a9763121c32a8566975f195c2b44bad82360ca25d5c21504c12c162ac8b0497530bf45114ba78236248a5d2c1230956128a5d1c697148a11944b04ba1874213b450a4b6189be2d825cfc5dd0f912e7608f8152973718742c14b9982aa06b40a846b38dce1aca5cbc2b7056a15e25cac3a1090d2e4e15782a50bde0a225c5c1f517152e4630c89d2971f0bfc1314b8d85ea269a5c5c1e501292e26254849c970f06540c8843100f11c0e5228b7d0e052e1604f80a10c692e0e0f8838e9703168c4f64b5b96b619ea5bfc51f0d2a1a4a5bec61d037a1a4a0b3c16709a52dee2da864a96f301941fa4a3b9476120a5bbc6670bae19ea5bac1d907092dce2ec898496e31f242f2882c928f13844a389d496df1394488485f85ba177c42f4b6d8e3e145a5b5c6570af52da6270853c96cf196424c4b65821e286a354c0d701ba) (q (ReplayFast.packedGroup 6 0x10c5098768983b01cc39f4af781c603bc39a40c795ee031a600c251044a3002096c01302593066128861d0b15304608e896c9753003400b8ba8981f0e74323844707b9302e2328a4497ef07ec4454bab84a224dc13441e983f607a404a48df8b56237a045c5a709620f3403385a5129e0fdc125811d01152ea600a878e8243053c0aa812100c202525d1c1ef01292e6e0068015002e1c925c5c12106e504ae006812a96df225c4694b598c8602f43224b4d97e621ca4aac24912a92c9619a89b080af015c0aa4b0f80c62c3a58bc06301292c3e0f78154955b16ec5874a9f8a36303a2c5c58b07a6160a49cc4f312712a464c988b29497292c45e859f10fd298e20e83dc949716842cd887a947f16ac5cd493989f2129c49c800d002a0e6c24e4a23895a154a510c015002e0e6250fc61d16fd110e2568a3e84a7147c221412d84a604b250bc61d0b52190a502c5a913d9263e1d9849092d3011c02584a292c30cd424e4957916624c445a45cf8a82131428c402b8056173a29dc02b0a7524ee0158a20850f00ac1434939805630421a5c02b06950aae01582aa926f00ac5d4412b805604aa49ac02b174524be0158c0a920b00ac5ac470380561c0a46bc02b1715226e0158b16912f00ac4c74675805619d2447c02b15590036015800c802b00ac00a48538056214a173c02b05cd005e0158016911700ac5114885805624da439c02b143d21460158968907b00ac4b0480d805624ba405c02b12090ba601582e88fe300ac49a42ef80560bba3afc02b12ad1b860158938812b00ac04a44058056235a05bc0b7017a09a216ec4f51579081e1e183de81170ed41cc402b80560b7444d808b080a20f2015c02b0cd6264c103888e85bb081c16e888e886b176453c42dd96e600aa002c0050dc2087a045c207111e00ac2ec867b0ca6199c334808a85270cc41be819d0cfa131c55c408b80561764045880d10a21d7c21a859b063e0df41bf8b5b0d02067c16e82d5083a2442045c7f10526022a400c06904c10a4e149899300551f4e1e284948f6b03ec0398198881f177c206c4ef0d011016207840d080a0d643b147498a16260237bc6511555111607889d8887f13543a4408b8cbe223a015c445087e00ac44b808b0c8e114417f883c88a30b3c1be408b81161fc2221c4a70939022e2288897111600ac206808b081e10142d885b5111e21cc221889b100225343e9822b101624ec3da8ba1110a03e408080ed00d201dc37b8261042a0aa249dc22b011603c407480fb069a01a437b8bab054d202e206840f080a0c5c1a686610f6a2e844424443912e1a542214749837e1542228c74910161142449c1db0d6d114644b858d0b6216ac2da888f112621cc2ab88510ebe10d45d98b3508a21364272837d0e1a1c2c5cb871f0e561adc30a81db014e15dc29f83c50a31114659a8bb30aae21443af84350d0219f422885e30cd224445cb837c90cf1384412c3a11429202e298874906f600ac44b843f088a1a0c3508649100316c417a888f129a1f4a3a4c02b112e10fc222883d05fe192434b869b11361d2444547b184320c5a3a4c665163e1d223cac22d005a0aba3a4c7491109182e11583168a9312ac24e4545874215ba149c40d081e101433586650ec60da444d40938432262a015c897052600ac3f882f50b9a024c4718824812708ac206809301160d041528549127600240ba85448a930d041158545030a0c5a2a2c34106711106061832085330b5c4884293912e1f4c20784050bfa0a4c41e85cd05310dde38582d105ae1af214dc68306ed00ae2e68897081e101401587d30bfa0a4c41e82998b6221443af8435087e11141be82cf05a20b5c32589850d0219ec5bb889b0cd21a544458b3516dd0a4e14985b105fe285a149c5cd0d2e1a6c44d888b0cca197453c8884840f197c3f8402b8f62225c2e6829310ce285c0158697101500ae1498a1705320a6c305827d0e9217d4442888f0aae1734220843f0b2224c42b38873073a00ac1fa80670fe222142e6840d081e101410386950a92151444d880114ce13b43da42078f2a22142e6840d0126022c20784051116292c1038a791002194454f87b490cf225c2fa888f0c161ec42e68867101a281441e858d0aae0a2c44b8851086a16d44398567073e19ec5d986530cd21c3437a831d06fe0df415a80a305c528162e683591015232618581090641219e1b4880a8f63224c44b85cd0b561ec4405c985113520060cb819b02d203ec37b47b1888227b23a4c6610fe11c16183831c8c17209433581828b9f0cfc59e89388a772ffc1b2809485d7281434442ab80220aac15f82eb036a1c12175c27d068a0ce2155c27d00220d14111886706722edc0da809485431ff453e87fa852b17642b74271832a066405680788427035c548418b8c56182c2a0853b03ae2a4a0b5c16b0cc2203a0b5c16b102e05ec32f881311921764109818b103219e457984db04e20c5c06a80e9164a2ec41d08809052a29f440a4295849616b410b82630b060bac2e4862484e3202c3a488050432089411885690b9e15bc3d8855b0e1a0ea406086b48317197c409816b1192205c2ec818b10221d2c406869917ee2582109cb370cca0d6440c418b89c22d345da856901aa061e10c89d88307173433d416b830620040b581f9102220343a58b8b02f6) (ReplayFast.packedGroup 6 0x254e4a6865f15cd1b6e582856a8daf300c03a8c7c8c6f10b464941dd83ba339c298866519622c8436d41dd8cca2afc67385310cca2c8450384db09d20df41bf8b7705ae0b4456181dd14a61b5c3aa870a89bf32fc0e8c66503a2339c29884df19621b6a26fc29919d5074614c879719ce228467587f30faa32c4452853b03a2203c4d884de8a7716d44a944df913a32c4452866510aa220c33d8a070b9a178c2e984df0e1a27dc28986e90d0e17fc44e822b101e1d944418875079e18dc4518be713962fa435b823d104e025c29d46378c6e237a5f4cbe717d2272c186824299d725344504c7b932622920e8c68b18ee0df41bf81d1038631ec46d4b0189b62c0214ccceb111a21843b88cb1053133ae5908ce70a6232c4332894d0db71a1c1be837f056e028c56182e30db60772674c00f000e1e3a673c68306f6250c22b879692a7019c4a94ac7957e1c2c563868899cb0c7418f8241047e1ab2671c4e90bd515d62ba832299c30d343054cdf99be1e9c1a287c499bf0d0c1a087a499bb171c19c41b3894a06cc2694aad930a281c21084c51559336e2f485d70e19336611e832299af15742bb48e191c202525b3c10f16cd0bae33882eb1405335663a849096cf2d9c4e64495898a11d424a4c6f821e291c637832299a70aac56c498f81ee263a616c03707311abe3578c2c97d30cbc4e58be717d1334607b801880af03dc02b40438cc21e5a020c043008215ea523ca47139932e6256833491a3176446884e91971333e0cf8ac30ca60c7a666c1a5034625e418f4cb586fe0df40518cb48a8b167c2a249d78b5a275a0c5c6030315113621e844c8e2b2fcc38a4cb3868a32ca582c3971609309e1a28c268a772fcc29d46378b5618da61ac0071869315e0088c5693af12c44eb42878d2e0a1a4aec34112b931f61a28c7c8f6b0d343da416b869205aa665c1fb14c130860788c2099930d1c3054c75885a31d2663c06104c1330602381290129237625c8cc090b732c443488950ef20a66332868708ae14c414c837d056e216a14cca0709b613a433289f70d0e0df41bf8513056e0a6446e4cc593261f6a661c107142532c63328687196219ea660c067195132fe32f878499670aac6594cbd89d2178c33c4cbb8bf217c45474cb9874216745d8856701ae03745824c95838a325265bc2bd0de532d60d08a52996706540cd816900e60062658c62d06f932be1078244995b0e441cb856682c716d444b8bbf049a098a092c12502c52efe2da8897177e0252655c24904c532a60f980f102a9329e0308154967f0b6459f4ca58432326c5698ca38bba262a630c5cd131526c6257812318be26c44a08c60936312bc4d84ca18cbe327e3de87db193b08ac5e344c988de1f4a0b0c4c908e6058264dc22b044a08c438c4c9985a20a6222bc45716aa1fdc64bc94d1593197c459445796aa1a0c1bd89430f3621743b688890cca1a1c5648a070cf60df41bf84db10be028c22b4c9583aa1af2558cab10e09324e01883ba992317d43264c8f86860c5a646c65f11792b4e118822500311c565ff889704c11ae607480fb0031115e15b88da80ab12242a0814101422b4c1ed845700aa1ae438a429996ee0a62645c6fb075531ae238847302bd30be30682448cdf19bc283868886ef2cd41bb4bc781e22f1a1bbc37706f9250e6178c6b1285322659a8b7705320df24a1cc2f109622e445384e10ffe197c45f868110ce17942ec888106fa1f8446280670b6a0b3c4a14c8581ca03d438e4c2f985e3214643c6610fed32166178843113e19943b6888902662c84343837d06fe028c15b8ac314a52d0e3038b42987b088c1258264985f30bc3308c3c985f2d54617883e95632ac43434b0f81e22c3c5cc80949907197c3ed4c8181aa0c5a63fc7fd10d716742ee844f10d5270e2c889c28707076c1c180a70a811a2e21e843b0d15081e1338587009a081a229cc7f0671113622986130de61cc422686b69557181c5554c7f836a05d2557c0f5155d31f60b48c15002931ee15a82b7148e0c724aec22912b931e615e831c9823038c60848938392224a63bc03f00820c8a63ac03107792b6e3328af315b531ce35786c701c1316e0518c5a98e30af41224c6f8bfe08f42c24c6d8fb60e843e8492382462e9462f8941124531ae33087fe87cf0f9c19a4aab8af2193c5554c6981ca046c0a846f78dee125a491c92301ee0e6a61dc3c51875254612885a711e62542633c04502a131964c0849b078a21d2631c3c50a1630ea1dac0670b6625541fc83f7076a24f408d815301761fc22cbc5970e2d318607280f5073509b6136821698bf048c62ec151029e02cc3f84c5b814e14fa62cc72b0c29315e111826105ca0bcc04a416382c6034a62ac24d04c1314e338868698a30894118876e989f2e844594c4d86fe0df405182d114a5312e2ab8b96989308941188766988f197c4224c45844a08c439f4c43844a08c439a4c4181ca03d439a4c3f89620cd44e789f6987b30bc3f34c3b892a30e63288688986b016c0778c34985f27dc6178a06986f01840f7814a986b052c5d1c1e3174530860718c20981319446044c338ce21a22618c23d0af530be29a837e985b1b2c08a4c2b8e921f5a614c3c50f652c5e0228b16984f003c0b48a490129309607280f50ecd308e4d98736984303bc39b4c1f807e)))) (q (q (ReplayFast.packedGroup 6 0x3ec074871c85c723b4037809482cf14a40b342b980960ac6252876a841f147c292419989fa13d420b415f833202b40ca405980b208b401c412b85c604ac43688990efa057c10788c482bf04ac17187ff02560b8c4db87c302be0ac43f080d519c10ac6171812b0cbe22fc43688990efa10fc4618629136e1f0c47588b902be0dfc3f081c504560d345948a8117660ae445884591102110c5938a9e82bf0b8c095886d11321df41bf81c519f504de2608960825704dc0af812b056223ac171874d06fe07146778a8117660ae409a8c0313010ae62378acf135a2b2c383870b0dfe1c7c1e4851716810ac6473865f0e1d04ae475812b026e0ac415c885d11121db421f8c1911690ae6158815f026e1a54475846f05c604cc1bf81bf038a33bc60f8a8117660ae44c08b41026a0e4c56789ad087e1b3654b8706856323ac1588ac90ce50ac609b815f19de0dfc0e281bf11d604ac171847902661a5415c8981168204d41e189bd09aa0ac416a8b81140a1dcc25f886310e50b5645d865f0ff50ac60af837f02660b8c09b88eb037e071467786950572260409a82b085732a0423c85030a2e131c39184d513610ac6095869506fa0b3c09b8c1f19de0dfc0e281bf0c5211e40998acb137a33e426a82dd098e140c34886cd09922e5c2c6864b08ce11843ae887282bf04dc3b4888710b21fd432f88ab02be083c457415f826e21644438769087e22b447588a90ed604ac314869510e611642338877142e0da42e688e3105104ae09b812b11d61fdc454885d11121db4408865f021e22cc1bf81c503aa2d7419182b506f904ae09b88eb05c626dc1bf812b038a075432f8cef183e0df4540815f0572204c3a5880516ba083c21f82b1102e205434a861d16fa16ac470415f86fa0b3c09b876b10b222ac107843f16ba22bc456845905621a54381887682172c14383810b0dfe0f245094137826e239c09b89b70256057c3394137826e1d3c47582d48e9f04dc32f84930a3e1c3c3a6874f0886292c40f89930bb2193c65685670742207240fc869112a116443f474f918222443ba8865041d1d362ab859106fe0714020837d15021d342ec875515d232b455c474d8b22155c0208869112a10fa387c8bd0ee22184446820e826f197c2498629026e23ac42e88890eda22cc21f88b508b221e458d8a0488b323ac1d0859f15022854274837f1766075438386a70dfe1c3c1e5845907b910fe2ab859106fe07140ea837d172e2d7209bc13702bf147c50f85250d2a0da45bf86210a3e2c1c66089b706fe06fc47484d51292207a09bc8eb026e057c16ac85d11121db410788b682bf147c09b865f092610fc2218a4b06fe0df454081c503aa0b5432f837f03aa07141be8cff037e26dc3e08817117a21fc3ef815f07421d3450a82ab09aa1ae4659443f826e197c465837f06fa2a040e281d5087e0b565a9875505aa2b9c4c985d90ca62ba46568aeb041d10fe1be88690ef2225446088bd18961b3209bc62911d6197c249843f0e9e16ac30e89ed0b060f0c58d823d026d10fe32f8a1f136e10fa09bc8111166167c1d0837f064604dc1ef474f91d62b5c42e88890eda22cc2ab85910e9e0df221fcb7f087e2644411443f8c42147c34a8493066a129402381b9012a33c423387bd0f660e841bf843f14292b5e47588b4956f036c47e4aa187f60f4c1f94a7588ca2632292c5250949288e25283e50669149665c84a0836714940d948e78fde1d143f4820f0ff9215e34a8a7490471a54230851f144520761bf81c506fa21c43ad887f05aa2bea3a7cb970d990b76540864f0aae157433e8ce30cf504ae339812b06fe071416e467391d61fda16ec37d0fc631dc3f787e919fa1ff2095c53105c604ac3fa837f06fa2a040e281d505721f8a095c7a70d2a124c28f837f037e2b8c339851f09260b745bf836d02551b460878a028d9b0dfc1be81c503aa33e446d46a98d522ada339c6950a3e0dec3a68b7f02be186c310874b06e610140da8ae317ea2a82263cadd097e153a15cc493183e043c5b38a83064610e428b82b510ad083e1bf837d038a33f20afc66b060e2b5c63b831f063a2c2c198832f02be0df4540867b02120ae410784010da1057e183831f063a2c2c1bf837d021204d415a81d5192a1adc36686730662057c63584c709091b4614686d08e9b0dec414881d0e9a208c475882b06fe0df40df81c519fa20c434a8b7f1a020b340da88e70e9d340628f86930f56186c571881f09a61d8a67fca8105b231f45bb82d115f92b8e27e8ae299e3101447484f519e204ae30d812a99fb1d545408ab899f70df467ccc7d1502326267bc43908762d0267ac59b167d33ce238848499df10ec6774c93910e324a678c40509fa23a2677c4391682221a57dc75515022d4c55c8afb1221290e44b8a4299db035407d89bd0e69339e2ec8cbf8cbe1ef2649c8590ed2244263ec4e917d1300e28b8a130e3e1c8c1c9870b09d226c25f4c5e90d012f4632f8a1091f723fc32888fa96bb2a045d9895312212b0e2f18680957f140c54149b1950219f43408a1515da199c20f86b092a713a41d38a148eab13a45ae42e38d160df41bf80a3038a1994503898505c61a1c26d84e90b760adc3a287e912210b8e1bf81c506fa028c3458cb10cca281c4c2868709b613a415b85bb12a6236c171875517a1) (q (ReplayFast.packedGroup 6 0x1f72191c6c30f7e0f6c09b881508be138445a81f9064611f423d8bb10bca17643ee88c10d362cb2191c4db09d2146444888650eea0c8c32d831f0ab6156408488e507520374243432389c2136c191851910ca1dd4184830b060e1aa441786e506b2230c6388686864721943ba8323063a0434084810f06120c1c354882f0e3e0d6428a89791185117e09b881507b61b0c3df86f901aa0c5c10c8a3908be0c8c18e8107060e2ebc41785e512da326a22fc4830df2037428c88650eea18cc4618a670d0e21742ec8563057a184c32d845f0e5518ce1d083a70a322244432877706b20d8441e882f11ae025c1838b0b100e0a1c32d831f0d5a230457d8563056a18ca37cc51910ca1ddc4de8485091222b432c8471074e0e8418f831d10fa041c11e86f911860d8c41e893b167a01943478a2304d11be6533868710ba176465b46c387b6036c2768137102a1b0c24284890cb20e8418e887d047a01944fd89271631183e53c856509110f6e3cf866111460f6c28c860f0f7e1be44f488b48df307fc58d838e8d871ddc3708b11105d183e1ed879f03e203c4222838f04ba2cf4406814a8a3319ac332882f06b2230a1edc3db116a1a644618665152e1a6c4c988c087b70e3433088a3152e1ddc1ed88c306b20a1c417866b15f50f6e3328661163e228a050c4e301b6050409d8921154e274429e89c907b60284086801f08320eb437c86c30d761a9c3078518963713b417f82f11633230450587dc960f025c22a4afb886a23024e4c4e31391083e1d486aa826f083c09b8353105d2ba649b838e8533046c072806706b607a40a541378cd604dc11582330fba252c45d4137853204dc57487be826f04dc10784450de10a6614c8ae996222baa519c22b1176115e2f287dc8533083c3df8b1913b104de33088a3041e0d4c4178a33026e276458887be826f083c1af88c306a620bc335829915ca04da14cc0d508ad04de1898777041e0d7449d8a331116197c33082990f7e2c64497824904c6098403281370d3616da519c20f06be230c16a822b129a1f7222bc66110ae228a14cc20f06be230c0918c3f041e1ddc44581fb0246054c0318b24841f211c22b88b505321984451812b0f3e28cc091820e9467211c16a8661114604ac3cf8457116a22b42378a33097221f42cf83a1090613b43df8c9d0fba2b5e2f28b5a94671984451884705aa04ac3cf829908ae22d45a68061146632a443e8ba10f7d28ce095879f00c20f4446e84630f7e0fcc2768a328e6719840e842999186211c33088a30256197c14c4457908e14c4399845715d51cce46188470e662ab63cf812b15d51cce39987bf0cc2228c27080f1193a2ab418b83430cbe1012399c4e70e6608cc1158ae911751cce0bd873301ca2b5a399c84703a605ec57d873301ea2b5e18b866111462b5c1b4834e95f72a14167838095d719844514ae98fba2b8e2f2868095af13841a08949105d2ab60788a21044a08c43994aa58bca2fc254fc4e70d02176454bc65f11752a161248cc71699288608d8c371699287e44887750d6719ac183837d06fe0c74197819d056a028c3598cae940b03fc07888a302561e7a4f6c5d90b3a159a4b0c3c516cd24e603385ad04cd248e03384ab124523a65bb8c7d15021c1a085c5590aae042a216c031085a0f02473c38f03f61b82010c02101861aaa3a7c40f0e9d23860a180cd16610ebe1d983af144122a63ed893f0fb90846108858a910f13a4241487380a6075c09f43a381ba0e8a431c3430f59217633385d30cf1215e2768a868e271bec389482395b21eda40fc4650c9518b633289f70d0e0df44c2862d15592076330878484db0c1c18e832f047a09b2402c60119ad1d3e5b0837d06fe070c55c46738b360a5230ac9fb10e50aee19782bb0d0d08ee20484150bf904660048013023208ec072814a8a53092462b45178b623242098c009005a04c4665428582d20a1223ac8450f96277c40d4443808e319a21dcbb316ee1f6a202c67d0d0219ac5b842938cd60a4a146c66b0cf60cbc0ce837d05660a3446d439583fa07a44a14393878a16642bd41ad82fe06b412942d1883a159a129c6610f8906b60bf81ad04a619843394083887a020c30a42538d2a198446387fc835b06b41688672835b05fc0d682d10f8a1f8c298868306fe07140ea87f5021e0e4c101874504a610e421d849a87270e4c1ca849885a319840bf42538d821adc39182530cfa19ec66d8475098a125a129c6510cd2145c24b420385a20df20d6c2530cc21f14099837b0cc2129c28f89690ffa178434084d50a5206b434982cd080906b6253851f094214a42a581ad0405094e28f8253160e24e442b8a1f066905fe095817f0faa23ac44f8695118e22920bfc12b02fe1fca0d9c5f30c9905fe0d9812b0faa2fcc4398369104e19ac33d85e102fe22920d9c12b03661fca0bfc5cd02fe110a0d9c12b0faa23ac463812b113e203c09988a50e9e209c18389cd113a147c50f8b07136e0dfc3db81bf15c6208c352833509ea06ca3a7c12b114a227c40787d502661d3c44e810f06fe06fc32f84430d0219ec26a8651154a131a3a7c4930256147c5bf836b06da24740428cf10e9b26dc3db470f8bb22282294c4a7150914961288b46840702ec1014459844e098a221c5e511410a161b58285067110fe33088a4882f) (ReplayFast.packedGroup 6 0x11c007871d0a3e0ae201dc011000e003c024803b0ea60cec1a486ed16221cb201dc0c3008a00440038047001e04ac39d814d018600ec3ae84ed026a26d2024c011001e001c024876702561cec0618045008e03840a6c72d130e07cc0a540e1818600ec3ae84ed026a285201dc12b0e76012c02287570ec200ec0088007001e12e4070872d0e9e13b43bd8a1508c22cca070c73b008a0044023898712c90126237849308f2030c3958011000e003c0a6872d03f212f4674810f1506126428181df0092038438e86990a9e154425f83ed07aa08e40cc40e18186001c0078011029a1cb439584bd19d2012454181f908de1d5c3b0803b0a220eb434d877b0562234407042b18186001c0078011029a1cb439584bd19d2043c024866503f20eb434d877b15e62a0c288846f056212621d6c72b002233a454185110cca140c237810f0932124c23c80c30a9e131c25f877b07aa2bcc15842398e562a0c26285030eba1bcc3bd810f0022001c00784e905621c7434c854f0aa2111c1f482390c5e17fc5c68575026d08e60088007001e17342f085d90e3208e43b942b18ef61cac52387570ec2180c30386cc8333030c024872b0022001c007814d0e5a12f46748a830a0607e43ae849319da066c0cc8b230d32281c3bf4199800e26d41ce875d01860214025804507ea116c4a28078809305340088007001e1cb426a849319da012459c87728093030c0a68011000e003c39684bd19d2077c26a8199136a01243bd849319da17643d889a280930e7402482b10b6a1d72158c72b16ca0e842d1877680931cac025804905621d745b283ad0eed0ac6025804508c20fd20efc011000e003c0a6872d097a33a40ef80d505610eb630c858485631634024804504d20bfc59c873083bf1cac541850308de043c24c80c3000e003c008872d03f20dec29883db090a121c567813b027a13541ec809d003e1d740ef86f30db21dec37d859b0759053655b873b01c2030c022804703fe052c48d80d5135a1d7209ac3a101c1030e3a38011000e003c3b7874b0e7e030c2718135029a0ac406a89bd0ed612c43ae89ab01c10ac60088007001e1dbc15887bf026a1fec1ce874b0e7e030c271804b008a1d8401d804702960c5c0df82190cbe150429e8773088e106428183a107520ae43ae89bd0a0a0fd406c8b050b1a15a42f28c9a8563004400780070e961cfc3b780c309c605ec09a808d010a01140238767040a243c28182b1090a03540a542b18096011c23782b081871cac0088007001e1dbc3a5873f09c204d409987470b4a0c7c3fd80c3004a1b1a3fdc011000e003c3b7874b0e7e138450a46c789120ea4070c65f0ee5030e2708a8702661d8406180e113621b1a2d2c72b0eae00ec32c830906161214241802518e512f60f880450022011c610814a826b04d40088007001e12f43b5814d0ede1694254873f09c225d22d2c5a50e8d1d0e0258047139d04d60088007001e1dbc3a5873f026a12f40238b690a060ae209ac747026a16964ee814c826b1d1c0088ce90ff604d43958109000e003c3b781d90ea6071c25e876b029a12a439f8049008a003c2d2826104d208cc2d685b50ee6329409b45a5808a01244938743154e1d8401d82cf05fe1dec2d2880704ce086411987730bba24a42b4863508320ea458248078eae00ec2d685b3026e1dcc2ee89128b4b01242cd85950ee616943bb47fb863e1caa25ec14d09261d2c25e47dd9316009c2b3414d829a25a43b545a38b461dca3dfc011000e003c19d83490eeb1bb44f5872c829b00440a68ce90eea1cac4ba89cc8f3f00142b447758022001c007876f011e023404284e1123a1d2e33087468e5f2a0c08789ae888704340e3813a829b004400780070e5e1cfc3b78045008e05340a98443037e07c406a872d09c6012c02389bd14aa14f20a6c011001e001c397873f0ede012c02280470ece1d2c0a680d518421cb448784e30a0626f424f876a8e9700440468085040a3084221472f8e5e1d1a398c7730b361dea397c0f908851cae5f9874a8df3198448e41dd82560772379c69b15b91b9600b82888c67019c5fb86328d8702741f046ad80c22d32354c4e10c1d185e22f8b53130a1a04272870b0c2d18ce2588a1c8c270e3c17b86e08a2b0cfc22c81f50dc111661c783030dc1115e23280890b6a192c5e28a748647016c5f142d58492116209bc7fb026e0b543df83430646211c50283170cc2228c22b82d50f7e145445a82190cbe237464e88bb10fa1f7428cc5e50a89115e1918aad108d0b5633088a309da2a1c34080d505aa08cc51942d5826e0c5c1a0845705a914561918847155a14643ee822b026e0d0428a88c1178e198432f83170f7e228c45d80d509ce183e2ec8bb48a3314544608323108e04dc2f08a9f0f7e28141a18661062e197c54b88a30432232c27089a28a2b0c8c423889110ca1dd428a85190fba2bac59a8cf88a330c8c423865f0cc222ec451812b0f3e219c29d887c8a2b0c8c1be8846826f0c8c4238137102a287c417445f8cd2136433c444d8c261cc4283850f089a1bcc272854103ae1ada065c15b01950f6e086813b034223320e0c10d038204ea191c2d506460d1c3ee85e5067620bc33583490f7e2fe45754323952e2bac28c85610d861efc19188cb05fe1cbc45a84e114f2183c2f280d51992))) (q (ReplayFast.packedGroup 6 0x9ac31e80be8f771db414388430d2e091c178879b0fee0d1c15780ad0ed51e6e3b682870e96210a3b6c7f7117209b43dd86611642227a3a3c2871086091c19e826d0f760bc43fb822b1992198406a865f113e0d5445984ed0dc2021c3a3838f06b21a743d888d68e8f0a1c421824705e20cf43fb822b0dc209b43dd8661113e13b405682af0b9a299c1ac88b884db091c143884302f609b441582ab0fee091c57a8cc884db19ac3a3879b048e0a1c421817b0fee08ac66480d515ea1db410a8927009a04f4083894104da20423b6c247050e210c1158cc902f62bd410b823d04921c1440847478eda091a0afc15f0e8e0652143c7f70fb222dc143879b048e198464e889f0f76197c2768a3d11651f66143879b048e1fdc3308c9d0a76227c3dd865f189e21e23b6cc9d0fed18762da8bc08b032694154431384561fda156c2810be20ab2143c2870fed091e3fb88a30f36091c42182878256222a123c7f7048e160406a8c87113e1fac3ec872b0cbe2bd43b688b2848f230c3ec88b30bca091c04988b30fb217943f58c87113e2e3c2da861d10f1091e3fb87d90bca0c4c2c080d5190e227c3f5876d0f762bd44c2824711721dbc143476d8bca237a2c1c23d171d0c4e3fb83130b0324143fb87d90cbe22cc2f287eb05fe127c2c1859f10f216044c288b88b031a5c2c045838fd60bfc48287f70fb2197c45985e5190e227c444876d11ba0c5c10c8c510a8a15bc2b480c110f20ea41d38b0509b6299c2c188b891bb0d2446e49058fee1f6432f88b30bca321c44f898b0432276446e472b844a092c1588b8e8e27092c395445588320eac389845491e7166c4d0899291cf036c46fc4ed17691fae45b87f70fb21784451879b130a19ec45c866b105619840bf83591085103e2cd867b0c9e159c2b48681081e1fac01384ed1915040e0058013062e198408148a38fee228c56448a984961cc2451c7d90bca1fdc45188a891bb226c3dd48d7935221e2454c7d9118622cc2f288a89187197c3fb48c183f6329a454c7f7118222a440886810cf619ac415864f0ca6235c1a188c30f75235e18b88d70432296c45b48d7862e08644c588470e55234e14381fb0e95234619d87fa91970bfc3fd48c389da222a460c7d90fee325c45c48bb8cca0c1c5908a03130a2a0463e80c6915322a43fb87d90cbe252c45948a9915219ac4a18369105522d6030826a915322a43358353105522a63ec88a90f761fdc330865f113e2f3445948a98fee22a408d8c51088922a63fb865f116622a4456cccb0eb122a63fb87d90bca228e07880f90f76227c44dc4ed0d01225e33589928a4b14942db8067079d224609185a6911f124c1e786d89117198444f44a9811a1a4a09ac2b102690f4625483d0910b07a40a943739246011c5d242bf8d2619145ac81bd0ea60afc5a6837290fb16342c884c690cb20343af485180c21d62423c23d063920f608f8094897b28a425e42c980a6278a141c283059120be17e8a1888a7004c13e82ab08a5205633087fc800f001c5744633800e18ca406c00717ed184e00386128a2b001c28a4459800e116214cc00705310e560038394875f001c1d7480b800e2e8a30ac0070c29201e0038c2c8ff7001c47342e3800e0b8a3dfc00714851ec60038bbe82c7001c0b1477f800e2c3a1dac00707691dee00389368117001c04541e9800e07a2090c007024116de00385b68b53001c2d4402b800e00aa143c007050d0d2e003834a8b07001c2c14777800e24ba3b9c0071209160600385808edf001c46b476b800e226a3b0c007112d1d7e003888e85cf001c1734399800e0e62208c00708211d76003893c8827001c2094407800e101a3acc00711151d5e00388848ea7001c428474b800e20f2174c00705d10bbe00382ee8e8f001c3af46e1800e1b8204ac00701291d0e003893a8e1f1c3c452473b82561cfc33087368273013409c45738b6a11945bc4457878a16645a142118ae6115a09bc211026d1cc649c81368e5728fc09b47038ae622a237cc5731445149629281368de72ac409b46ed98de04da36ccbb9026d1b3661e8136840f081c09b43e78ae60f9a363c951026d189e5de81368c47300409b412d825a04da045c08b026d187e48581368c3b15cc4ab4619981604da301c8df026d16de5b781368b5b285c09b45ab93ae04da2d4cbab026d169e50481368b17162c09b45a597ca04da2d1c96f026d0a862b982a08b13280409b45878b1204da2c2c8f3026d160e49a81368b031c0c09b457f93a604da2bacb27026d14165be8136898f295c09b44bd960604da24fc9fd026d116e506813687db28c409b43e9948a04da1ecc907026d0f464a78136849f093c09b43cd8afe04da125c24b026d0eb61e68136866b187c09b42b98c4604da128c251026d0ac62d5813684ab169c09b42398b5a04da0efc5a9026d06662b98758829b15cc12a41358b0a04da070c583026d030e2c38136811f160409b408d8c3a04da042c57307a1012e2b98626809315cc2db40478ae60cd2022c8d3026d00ee17f864880230bfc52f4007800e1d1a007c4db19e5001e042808f011a1be4061804b008e00ec3b5800702561cec257849f0a06147c4fb877e800f00ec3b580c3010a011c3a980450d06001c19582b90a06202a003c011000e003c3768743186501163b58011000e) (q (ReplayFast.packedGroup 6 0x22664fb88a6911b06dc4c8883e8d4b06dc41f8991019e06dc0de883f0682223419c827d0ea6224c352489585d21922449cad91491223641f852d099a057c352c1810f6d07b60f68201012906de1ac81759836229a067c1b709a2033c1a0860a819f2654067815f02e9030e35280c290771d9442a874f114a060422886a51075222e47584f48ff71fec5c1882713d61eda444c465129a1d2c453488391c6209a43cc5e5131521c623083f890bf119c123484388ce1d6241dc4670c911a962fb85ef0d491fde183837d06fe028c14642c5858a02523dac5b50fed1b5e03282648d1b19343468646868b148c34887610c950a5e1b682a284f70cf430982010dc1057e155834515b2057c41d86d70e7e08dc3da807302ca210c3ab82af054a10ac13d829701660252421c3450f9e1d5c152483b855606540cd8169183920be21085bb0bd5057e0b6815e9057134429643ad875a2e240ef882e8fdf0eac353c6fb085d103e32f87f2813b0274353407d80fa103a3f5c07d1175113603e844c8e9f01f43a7461780fa185a050c07d01411ace03e86b28f3f01f4474479b80fa2a8a146c07d05190a4e03e829285bb01f416e479380fa336a3b9c07d11c91db603e8b5c8db701f436d476780fa3392386c07d19691c2e03e8c988e0f01f446d437780fa0dda378c07d19111b9e03e8c4c8d8301f458246bd80fa224a35dc07d14a50b7e03e82de8d6f01f460b46b180fa2d42357c07d1571031e03e80c68b7b01f42de46a780fa2b02345c07d122117ae03e85ea89e301f427845db80fa176a201c07d080519d603e86a68c4701f4358461980fa1c2a293c07d0e19137e03e86b6898701f4360443d80fa1af221cc07d0d7510be03e8706844301f4110434b80fa217a035c07d00d50c6e22e855485cf1b6412889b9079d068e01f81a30d5d0b8e32b831b0af509fe23183f282170aac1a5835d0eb201bc152827f0bf61024217810a84531dcc0b3c38f06ba0b9a085c179032d030e17482ae800b059c0788401000a030c2e680e901f61d9c114834d0cbe21142ec8925109229ec33a82af054e0614037818f04f2134c2938094818700140b380f1080203a407d87670556206c06a88410cbe21143788803060e11bc24385630cd6196a002c0f102ce1e2c20080e901f61d9c06a8c4705c60aac40d866b041220d43a8859b000a0b8c2cd82ab10360824125807d0cd620d43a8800f1762133c65e83a9107208e4061884102162c4c3cf42e38556206c335834d0452082441a8925109229ec5948a8d0986197c422843d109610e4311880314f20b8a21cc209106a1d4421c443d8cbe2114155881b0cd6082441a87510e2610e621c80058aae262c5d88b13004e001221cc591188d0b8e03e830714ce13a45858705139a314c61982bd159a1c8438f86e7185e1c2a0b3c0f10802059c2e680f1025603ec074878f0556238c3c4416781e204ac07d80e90f1e0aac3c481670cd60bd43d0865f13261e720b3c0f1025603ec074878f055608a423c84df0f460d3415382af134e09e413f818f0dca059c17144018f0604ac3e543ff8a3e12bc24e43fd89c20d7c1ac8b370cf9022e119891e81031384202407f83da025203ec40107fe0ff4040807f00fa226430c808a886f197c0e843e988c60804123408b9112223443c8889111a20ac4418439086e022c3cd88708117022c41588830eda1182045c7eb10e21a2c04583e90a0a1d82045c89f01161a64345408b8fde20ec3f58871113e222c44a840100fa020403f83fd07fe20ac4418cf7192604ac3c9884315ce10f421c808b0b2a15f411e8916913f20ac3b688828fd720ac441840107fe0ff4040807f00fa1fac44cc88915cd222e34a868a9113197c3f748799086225230cc5910c31210e21e84370bb2166c317468b8d162262417c4610966146c1d68575075e0fc230cc5570c3120ae33087ee9023153c05d854a8fef118432647eb887210dc3cd43358a9615540d88201012a0bbc19a864a8fb312e40ff85548143073c050440f8bb2103a15dc67105751efe04387be8e8f16d43a347bb83f620ba1cac08907291a8e2d88a508d3b12dc4c745318a621a72350c5310d4112ee29884ba898314c426042058a620812280c5310a01154e29886a288d714c4235446d8a6211b2234c53108d114b6298852c8a5714c429542478aa6091a2a6c54d048d15462a882468a9f153c123454b8a96091a2aac555048d07f60fe82468403080412341e783ce091a0f5c1eb048d07b60f682468a37146c12344f589ea091a279c4f3048d07fe0ff82468a87150c12344a7894e091a257c4af048d12b62568246897312e4123446788ce091a2a3c547048d118e231824688c3118412345218a42091a291c523048d147628e82468a3f147c123445d88ba091a27cc4f9048d13f627e82468d2b1a5412344fb89f6091a0f9c1f3048d07de0fb82468d371a6c12344b5896a091a34cc699048d07e60fc8246896712cc12340c3875a030a3cdc59f14ed1db62708aee8e8f0bfc4f84619887210f42bb4313867a184c1aa876e85470bcc172809484db214402242478e8e20ac3358247116e230c5484247848e0c4c136428794ea318430c426d8f3602243dd876d050e210c34b874704da091c17882a30fee0d1c3b581030c7b02b45c942a385e2234c0fd80610546) (ReplayFast.packedGroup 6 0x229c436877d0ace18fc5d845058aea14143e145758cbe22fc64e85e50fc1141632f88bf0cc2229c436877d0d6a120c244847108e6035451c80df04320c5c2ba87e10a76141446245758bce17542ba46b58cc213b445346a58b3e0e842b384cf0c7f15bc58686550ab6008c06c84830d6a137427585268c7b1984453865f117e167c1d08a1509da1f0c64e8ad70fc118e627684888bf70af4041458389061224238847301be28e42bac21b0ee514ae30c8c588a0b21b43be8c9d068e1f0c3a7884a88d71984453445581ca0fa608d88ac824b046c0718c37024a02521ebc34313fd0cde07780e30e390b062d3811b0d8d0afe2cc83c50aed0a6605887f2835b07dc04a407f895a01fa0d2c6650cfa27a426a846715ca15420bfc4d50aa104460f981548187147425440b18cbe02c43ea81a5107e33ac45380c302fe1e5a061c111114206b405887d5018633ac45385e5056219ec4cc866b04321414413836b0ec222d404a41ad8186044405887d5034a20fc67588a7011a22842c6859f02fe21d43cb8337047606b414c84a90a0a14aa14cc5ab0aea10ac2fe41ad80ce118425c864b07f61d845ea80f51731069645080b10faa0f5c0588359104e19ac450894b0fa901fe230851f07d20d8403f8246822306b441f82990186044443a85b5114216442ab81a50c9a192c2e685ff131615e410c8582834b06b441f81a5022221d406184650e9506b60d281ad0f2e02c40bf4299834a06b43cb80c301620bfc0bf883e850f0c0410841ad822221d406181ad08ca0a1c22a8b4d114d0a1e061811110ea06b445085b508aa229c14382990c7e18e415f429980ce16d430e895f04d208640a6898b0c422ff2143c11110ea030c0d688a1016222243ea41ad8266044443a80c3035a229c0e8883f0b6a019c17f87471782257c3258c4505820a640a641ad835a02440888875114216442ab80c3016216d4033828708d6099c11e8371029a002c2bc857b0bfe0f0c5eb864288d70bfc41f82cf00ce311438d8118850f019c2da809112be09a41b8814c835b044443a88a1018616d40338761035a09ac04a8219050d06b62da89768223030c0588111113a06b441f82ff08d623442fd84af03fe18f42a784d5080918f6281851f113117ee06181ad107e11ac17f88d1104e19ac3fd89e906921eda235c1ad107e0f54088889d08d6011c45080b10faa1e5c2f28bcf043217ec260849d168a140c4ec8b4f0f6d17ee05887d5114211ac40787970bca2f3c10e8219035a20fc06183d50222227417f804710aa150c19d894d104e229c18383ff0e95150e1c78317168a23842a184a487ff025c3b341ad88d6228405883ff035a1e5a1ffc8a10b220f540238111113a02c43ea85570eca215409981d1114e1794101867b0ace19a41cf86f107fd06b63ea894d035a229a235c8a101621f542f2894d0cf6229c3358369104d09ce281890d0a3d069622a88a68223044422a88a1018618a405887d5114e0f141ea85910aae1d944e5823d06d20ca44138107169a15dc6328499012e0af432c865106620cbc0d282730105115645080b1129a1f52088c8a1101e02c43ea876508aa08fc1e285910aae17942b3867b1766194433486b10222126222ac9cb1141030e45080b10faa22942ee80c3104e11544c288a688ab11541ac883e88ab229405888c70fa90f5e4a688a683c3155c04b859b0bba262c2b386350432087422a83d707aa2a54024823d016901ae0f0806a82eb0d8c3a5874304020e3a067c7590402001a061c8a5016226743ea40b1819e030c31e80b102ea197c0db870e816302c441f4337811a077c15f40b1819e0cdc058863d084f08ac12882b105ea098a058c0cf0b9a08ac2fd863d0cbe1c3c17a82af0c161e5441d88750e9a04cc64e86a50f6e02c4213846b0ebd1d363cb874d04562b640378249100120ee2fd863d019e1734061822b0cbe1c3c17a85b502c60a9c32282630122085453845fb869a1edc2fd88a51076220c0c08460910720ec2fd88a5019e1734432c2f5131920ee2fd88a5069a1edc31e80cf0b9a21d441d822b136e1a9241dc0c3104e0d343db89eb0bf6229431e875f936e119c5a68437114d1a962cc82f50f2e145c32488a103a217fc2ab88a7169a018456f82608bf717ec067463d8186209c3b28855101e18f41a683470f6e20fc3a787650fed18f640780cf066e18a406188270eca18f43fb883e8c7b0be411580cf0b9a0b1459645fb8c520cde32f870e858b0abc15380ad035f06bc1624313912e209a114c409082a17ea0dbc2f504560d1c432875f02061d641ad863c82eb0d3411440cf9106030e06188a7019e20fc0db87b702ea09ec2738a6682eb033c41f817505f217340e6c3410456184c15780ad0dc105d6067883f0cbe0c4c38781750f6d06de0678313107d05d606188a714ce139c067827b107d033e06188a70cbe07443a68a2f02bd030e1a08175019e12a41b6875306b20da4174883f01861edc115837f037e07340e9879708ce01842a8831704c226540cc833881871d4c037815f06b220fc1b6834104563274061888b0f2d05d61a0828b06da0dac3a98359107e05d43db82ab00de334c1bf837d037e0b3c4498c27066e326c1524175914a1d9442a83590e9e20fa067c341019e22340ba86a50a3a114c3a988930f6e1a440db883b107d))))) (q (q (q (ReplayFast.packedGroup 6 0x7a42038749036e051408f8743012a046c09b8493010a09241da861d0eee1a64136805701e61aec39286550e5909b606a826d0e4a0064354873e84db03bc136874c8eef124c04288190e3906de1af81b702a51d2609b8547071609340f4823d0932041c4004407826e151c1c5824d0c8208f43d1883b020e047c0a2874304d6163420383c51611101e1c5824d1076047c04a85470c82046c3d18249047a04dc20380f70e91101e24980850732104c20884070e2e15cc57083b515121c923a4c54707160934320883b028a047c3a1826b0b1a07a404a811b026e1e8c24980850d06092411e874910ea1cfc30e88188e93046c08380d5161226043a489bd0a0613542a684630e2e03bc3bb483b8a8e0e2c12681e91001206601a83f30a62118a3d1c547071609340f487a3100321440a947a38a8e0e2c126864101aa092408d81230e6a2bdc07b87b910ae2272320c1e9118220f40a7438b87161d7a2a3c80d026e190425786990d3612e425a854707161d641a98061143209841358249064e16340a580d5005a1e8c40c880110ea229422b88a690330cdc071866514fa0062400c8fd0eee1f0c5a187c08f4722bc4588a9b10511dde47e8c288eeb03dc31246418eee1e8c1c48137101a0bfc469875906a60184130826b04920c9c2d886410296286401686250cc6115422287748c4b011c5d286248f471ddc17f861c8eef0d7c298474d914a22843db86558bb22fc2312c0e70b531cd438b8c630e3912661e283930caa1262136c0d5128d04de128877b0ebe21443bd826d04a21d64044813708aa0894118899f06be189209bc21904a2267c1af87a3044604dc2ff85a90b1a0b043bd826d06a61d343bb87ff0ff71a1c4d08671173d1e8e128899f06be0ca408d875903f602242d4858d05821dec13683530c4a00bc116884f088e1df42ff87fd0c5e1e8c45f8c5310591e8e3ff85dd0d0e19c43e4477d84a2162a312c4130c4a162a3bbc82d0fb61d9e50888e28e9b1dec136874c8ebf2144130474d84a20d4c418889106be231433886870bfe162a2d5c57b0b551c8e0fe81eb01290b7616e865a8e37118c12346bb81ce334235ac5510a9e118425f4643896618fe23085548c7b102422e8551037a14ba315c4b9144910863308436814719943d381330f5e293450389850842028c3d681ff0c561f0434d863d060e280c6198511018d18f63d687ab0ada1162315c7a70b93264c65f40a38cca1cf43d7862d06fa0dfc3438611199e028c35d457f88c2190a2bac6610ec915b62b6833b10c515b6597881a8a0b198445044cf80ce12dc0aa41018a16316a076c0ed0202101a235c69b019d04f62f28cbe813b04ec04e813c882f188c391416b8fc605ac3d443cd8d3624621ddc45d07750e9e2fa8602842b11840f984b90aa907361e68646836f019c440412f8ffe044608887a3025e04ac235412f825e212c0db83490cbe1ddc1a988bf106607344ec841704921d641c582610156271c47141cd909604bc1a988330cbe22fc11589e0836f212c0db8353025d06de42587c3106627ac335812f039a231434d81b70cbe1f8445f8bcd08d50736335865f132622fa097c46b13ce133c1d08881025e04443d1812b042a212c2e685e50bb215b43f08925118a1f0c0e687b513d620ca10ac1110f4604ac42585050f8600ac4718832825f04443d18819099e0e84440812b109614143e183490ada0e9c3f088e310660d5c10a821917b60c544c58239025d0d5e17e86e0825f05a4362833901a60d5c2e4857f025d085608887a30256212c1a489d901aa105c5da84e103f21a6c462899d10661b840c2c06508c602fc1308185042a0ce21d3c1110f4604ac42585050f860ea41d3877d1992035420b800f176a0aac23d88330cd60c1c18f865b02121b022b6c84b069217342f285d90fc22494462822b054e33242da8b8f082e06641254505822223ec3d144cf82221e8c267856d0a0a1f0a2b6c1110f4604ac425877d06922c042ba80d501ba035c18b8cc904321f842f2856d0caa221c3604575891224ac26a84e103f21464462869b163914662cd85d91761133e08887a30a0a133c3e1450581b618e2267c1110f4604ac4258349099e035418b8cc9043214643f044cf8b3e133c24485e50bb213843f088c503f20f7634d8b2c81070f142ab83a10992284c4e58577126225fc1ee81a7057a260c315808288a3111c3158b4a840b138c34041118c7a22040338661114e141410281110f8613b4228411181e20442228c63d0d6a22021fdc5b508c20fea102c63d1102141431f8661114e197c45f845107520e9c03385750f86138c42e871b1732055434083950bca081466487e08e3721b43be80d5190a33cc242820908e61dca282c63d110212e42828661114e15d43e184e30d6b197c45f86810bca17643f0853b118915d633088a70cbe22fc078857514f219ac4d088330432323a282c63d110212e42288661114e197c45f856513e5114631e88810cc2229c22885050c7f019c2c6865f117e16442cd88c50c7e1ad41258c8517320554363c39501291ad632f88bf0b3623142c8858d00ce1cc41348bdb0ec203945cc463f849e256a282c4b9096213844da88b088a318f444085050c7e1f0c033865f117e159c2b78557043208e4222826b08a2212a31fc63d1102141432f88bf0cc2) (q (ReplayFast.packedGroup 6 0x31a4072814b144206fc0fe87b30976138c4378c04815f0a7443f839711020ed40578717150a2d341b482f3104226743e840af920202ba172c2e518a902be019829d10fe0ed41cb88810d5a07a4024887b04ce09ac12680af06e20a8a057c55710fe1f4418285dd015e1fb42b380f515650ed610c83b50e2e089c111887b19461f421cbc03310720a74658887e871719843f6429d853a1fb219bca8506022d3214ec8d5053a16c419b838b01ea1c5c1248714871700cc41c81330cc21c540e88111169a0c9c61b814b06d21ecc0fe89eb10410cde01988390266018419b429d806620e409987ed053a01844808337969a1ccc440429d806620e4099825f0e2e197c118826b0cc20c040e88b4d0221097e124822504cd084602d8bec83d31664481418d849a0252035c24905aa2ffc3b0403390a206344cf818d00d62eb4019406b84be11e40358227044a198a09bc467009100ce0c6825f026e01ac019873704661c9410c8ca515321d1c38b4033831a097c09b806b043208c411a8033045a1fd43fc82110f8a041c08f8a1b0e861fb413485b519461ff20c6c327049a07a412f821102a601ac18a835306be04dc3ff87e50ce229f43fe8a6f0319097e12f8337053a0e2c39f84550fe50636257818c8717097c03580330422047c3a1832704d10a7619b806b026e0dcc1cb829d046200cc1088107023e1d0c134823d0fea12643f643378ef6257a14ec29d096a0e5c19b813706e61cd41f482ff00320d7c1c543e9872e0a7425a8269047a0cdc09b83730e6a1c5c24c810704220d7c312429d872e0cdc09b8373126607a414e8b9d020e1d0c4af82690e2e1cd411e8498872f04dc1b98085066e24cc0f484b700ba2e743ae874312bd097e09b806b0b1a097c31985b50b6602141cb83e9096e2e9c21283f3088e0a74083843906be11b439a80190e3a142c37b446d8cc201ac10c813704460d4c23684eb0ffa17743f086070ff513ae45f88bd153620b2236c98b117e25c445e4439826e18cc04284b707e6118c3ac44258b660e74330813700d6086449f87f887d3097c2da85b3114a22840358219179204da1cbc085046200dc01987f3096e1a741f488c107e61094236425f80d609641cb825f087201ac62287f2887304dc08d89b906be22741a988a7104e318c338818d14fa229212fc3370872097c275835f0e3913ae035822506be1ffa12fc439066e04dc0238ba5072e01ac0d28683066e04dc0238ba509d607fc25a83e9173a03cc12f84110a5e157422b80188abb07fc34d885f0eb1097e0ff806b04be04dc111822700921a6c3ac84670a8f29ac2aa44eb98c604da21cc137008e2e941cb806b046200cc1af83e90fea318c3ff4407961217ec54543e983fe12d40aa439780d621d419b83970e2e0ed611887ec872f01ac11287ec866f046c0738210853b0d6c442421186b607a40a541a598861fd20c6c75905fa01ac1ad81e910a2052c019846b0d36210c50c829d031a18f2035c1a5080e08f409b81b7042201ac319833710fd01ae0db8137034a01ac203823d115e0cde2ca83e8842306dc09b81a500d6101c11e859904220fa44574211826e16640db81a5101a151c428814b01aa054c203823d06e612bc4a383e9114906de1af812e834b0d7c097813706be06dc40684070492151c428815302960bfc30e826b0b6203540d2877504220ed20d2c1b7101a101c124854710a2054c0a5806b0eb212bc57b81a50f71084602380d50eea12ec10882bb928e2282108cc09172a0a62035c80d0a8e2144203823d036e001c1af8137042209b41c3826b066e01ac44088c51396276a035c2bb066e20342a3821104da0d4c1cb883100d621fa1cbc2bb036e203409b84070a8e08441368759047a0e5c4e581a50f650e5e42881b7101a001c1c3826b0b620aec32087bc85770cdc0db880d000e101c2a38851029608443ac8249049a30d40c680e30f76210c00c406b880e08f409b880d10a2272c19b81b7000e0e1c135806b14ba1ef2035c671026e101c11e8547101a21440a582110b2e035419b8759012e0dec09983930cae0e5c2af855d0c8225ec198815d02b20aec3bc843d08722bf437586d509d601ac13a4641836e20340d287588c7b01ec218863c8b531ff42d887f88b2f21440db880d0a8e054c10884b505310cde42881b7101a001c09b835f080e151c0a98211096a0e1c135858d047a0cdc1f488a6866f20342a3821104da21440db8007026e0d7c203814b070e09ac2c68759012e0d4c06a8249047a0fa444083371066165c3e1457d878a2c243e983930afa069c32786090662137c0ae87268b2f0f1423784990fa620142be84cb159e069c3048afe87d3181c53e864f0af109b603384b902a5084609b81b7101a001c1af826d07d21d641a983870422231454e883087d3124c2a3880d07d21d6403084bb02a50fa61f484068a8f0c9c203c1b7101a001c1c3875e87d320341af813704921dd41f4805b064e052a1f4c49306be04dc1f485a88717165c38e426d86be04dc1c5875f047a09243ac832704da332a1c5c1b7101a0e1c003426d8b2a09b42858aaa84db32143ff41b78a8e0e2c12681e904da101c0db835f116109b60918800836f101c2a3838b049a190406a81e904921d240db811b04da1c5c44080f70d320ed64a3887484db151c1c5824d0c82) (ReplayFast.packedGroup 6 0x163434187f900b2047c083874509261fb409287fd0a4a1d844e583c5047a2a2c24d850d169a025c030840704c216ec04941258fda1fe402c862910d601243e28251169a045608f811b00c226cc2948736817b1fcc02c811b0266017c0e880bd064e04540928c22806f15cc01b87b0822b1f143ff8059008a017c3fc811f0236041c3a28493022a1ff430a8525053a055e2c98082824b02f4030813300b21fcc022805f03a21ffc3fc8107023e046c29487c5022a1ff430a871314360a7208ac59b0bba0b644e28537130102f602c87f300be047c05e809480bf047c08d8107008a124c06080670b660b044aa80850e6e08d402f818d04cd030624983cf0fda286c36c40bd826607441b787fe80b301641b487e5017a29bc3f940bd8652092402c8b4d00e201841b487e504a208f43f4804502660c6405e8737003603dc0a884b70fda1264060815b0346157c1c940c18726195c3278330817b0ca41248059169a01c40e98061012e0da43f2804504a208f43a281330632030407380d3174e055c3f6849911ea143408a86cb09860e04159832d0ca60cca02cc329049a00cc09180bd06520924126873700b2016c07b83670d8e052a088cbad0e6d02f607380d3036a02541ba839510a5016602287ff153a1f92022c04504ae12c402c8047112101660228257095601644dc824d017a0394092811102471fcc0ee87fe8223016402289b9049a02f407283050246129412b84ab0d1e0a6408887a680b3011409184a5037a095c25582591282096c39f8411022214b439680591699096e022812304b2049402d825f186a096c0df81d3029603d43d3425f808a09344cf411184b2138c092804504ae12ac0ee8123094a044413987fe822309cc088425784ae06fc12dc37f0249095e022812302a6019c030899f049a094412b809484b3011409184af133e093412881a50fe202541368257837a011c53441a580c207f40a94177878615ea092c04500661f9c09189410066169c612837318be20fc25784b11072197c4338844817b317c2578123024a034c60281b509a220ac1b4817680e31e9c02ccc21186d01161c58045002609243568059034a1c5202cc397115601c402c8045049216442ab84250fae0e7405e88ae80e3011412484250fae0e2c5ff8397115600cc4208525115e166c21c404580b20e5c455838b006621040228071175a1ab440382670b1a1c544578439071601c45d686ad00b2201c38a88af04ce0e5c12c8059071601c45d68399006a1ab4403826704c20fac3ab815480e301640388399006200d4403838b008a0a2c1cb8033169a095c12f825b0fea19841dc8423066e0c5c42781ef069d0cde1b4838a84d7119c05f42598c52012212bc38b169a021c02c8071100e0e5c45582510aae01141ce8163115e163c05ec5dd0acd01c61288059073a0e5c455838b0012046c1b483b5169a0dc4030826b081205dc0388257077e058c05e88ae84af039c069407180b20e5c1c58b4d00c209ac211842b012e0944042823d008a0a2c45580331082096412b868d04be22bc2c782d90bba1142022c059072e0e2c3eb804506d22eb45a6806105e609ac1ec807084d700241de8ba7078101c6205842b00e21602022c7d700b20e2c4038399008a26cc5a640458fae0e2c3568045115e094402c839d072e22ac05ec58f0aae17642b3404580b200c41ce839711560bd4022861d03d2155c2b385cd055e02f43dc87f50cc20d0444e8b11105102f617a826105ca0c9c61a4059817a22bc13587d707160cdc3fa8c9d169a1ee403080590e6a046c1b480e5029620a44f581fc80b303d402c433784460cda135c26b017a22bc2da887705620e5c45583e90bca24c205ec397115609ac1e9858d071600cc420862907ee1f5c5e985dd08aa01240338b4d017a025c11e845187aa155c42c8769178615ec2b386350c0218241e3845108321bf438084b70972186426f86bd113a135c56a40bd87162eb4314826b072e1154024806707ee0f4c5a683690fea310c13080bd07e612dc25c80811139115601983f70fae21041cb88ab04d6163412884398b1617fc59f43f787ee0944212c38b175a1ab45a68bff136614a439a43f78c5209ac1cb88ab0716012403387f506e214a42ec8c4107162d34305866106822274414866b14f207f4315405980da01621f4c7f50cc222721dac3b5071509ae1c583e9169a018412f82f304d60f6611587f484bf0f641c58b4d072e1f5c12f83f7001210921fbc38b169a021c45587d707ee22bc3b080610e6a24b408d8c6901ca052c0fe866109750fde0308877006621041fb886b0e6a07f408d814b01ca1fd212fc38b169a018412f87f4884b01840438877072e22ac019884107ee22bc3b081a504d50fde2ee83f710d607f40aa84b5126222721fbc0f50fe90f661e783d887d30e2c5a683e9115e0e5c455803310820fdc1288731175a06921fbc09700ce0f5442c8769010a155c2c783f707ea12dc25c8447017a02dc44e826b047a08642bc857b0c120f1c37e87010bb6137c35e85090a7d0fa61c58b4d0c2a15cc0428250876b2bdc510405f972202f402f43978cbe1fd21c5c033108222c409984210fe90c164cf824d024902be0198839026602bc0308b4d110210843f640af815e00cc41c890102660e2c0e88881169a21d408d80470fda))) (q (ReplayFast.packedGroup 6 0x2c542a140c18aae018c3e3813308020bfc36f86ff0c8a19342ff84470af215dc11f80c107422a641f1801d043d030603187c70fa20f1c230872f137902262e987db0ba21f7c2e687c5011628aa040c51f022a119c3a5407189d22b42031c7c500c61f440ad80710b3e022a038c14b00e2018c3e8815b0432039c040846b01161f7c1d0829480e30204038835f0fc101c6038810702b6039c3e28c9b024e30aa038c08100c6039c23c832901121f5c019807104a1022603187d118c60942031c0810112018c036408981020d7c3f083530f9219c43ac815b01ce11e40448a7d0fbe11943e2808b0466051406080650b6a27ec2ab842d07ea08f40bb408980da0202031c08106be1f841a987c90ce21d6453e82870fbd016623784b90112018c02c88f102a9056e073808106a61f240ad8b111629056e0ad87c501020d7c3f083530f921d6410081fb0f0607d43d2818d0fbe039c27180db0cbe068a0c6c6710319056e040815b000e02041af80e70a6213843e283170cbe03540d1c7db01020d74073816313521f420adc08106be1f841a987c90ce2056c34d87df031b1f1432f8cc482b7001c040414b82961f120abca070fc1054658887c88297020419d87c90cd6039c47f8b14828f021c03441458b1a1d640368c0d0b22022a0a1c69b0f6904de05382de822b1a5c1b081ed0aa1044611e897d04a102063e280810cc21f52073c2530fa902063e280e708021f2c23c808103ba1f841b8836f162e0da43e4834f0efe29bc25c40818f9610040888c9b00ce03dc32f8c690fc20da404084b882230c5c06a800510ae1e92073c7c50fa21f2c07380f7825611e421b40e788021f841b880450e82320c1d08157008a124c29287df0bb2265c4f640c98192043c23b40c18eb20e3405dc4650f7d024e253849c80e3011c26084a280db094411c835d0eb21d0c4fc405f91de2d3202ec5b50175016604a8b1703fa09fc0a983c31985015e02b80590126017c02e806d03490176049805f00ae07f4030805900ba01143f9846f0ff212e43f6806d029603545ca406d80c2021c29482a303fa046c08a873704a22fbc0368137017d017e02b809303fa0184043805f00b204cc02e81d10ffe01143f9846f0ff2124c03887fd0a4a1d842338085017e10b42b987ed078a02dc06089ef029503060228147005a272c4a08737047a2eb205bc1fd00c202fc0aa8547031e1552038c7c5008a124c02b80590ff201743f9809300e2166c2ee84930ace2cfc2ab85ff0ef9024e02c813300ba074405b405f80b204cc02e81d10ffe1fcc3fc80570d2a1ff42cd805f169a1764022849300c20bcc03882950ace08642ab825104c101c6030839d07421fb425c84631541017e02c805d026607443ff80570ff21a543fe859b0fe617643f487c508760b6433d8a8118fa18d432786190ace1c445a683a1160d017602c8057008a124c02f80f701ce03cc39b80710126047c0a1852900ba030408881370ff216442ab80850f8a12d40a283010ffa01242ee8b4a828b02fc535854700f61534204868f0a5d04de231813682230164060805d00e2017c07b80e70e6e024c08f85290f8a092423c87f900ae09a4167830103c21ff2060c07100be03dc07387370126047c29487c5049201643fc8045092616dc2c587fd0bfe33d202ec0590ff201c402f80f701ce1cdc049811f00b9024e0388057096a06943f8815280e3017c07b80e70e6e082402c87f90fd2011418c804d00ce01840a287ed169a189c3ff85570b260f1461d8511152a15dc1ef86110c1a0e7c12186e90a4d017e02b84b500be01840388095023e07ac0a7407180be016c1268071022209341118279042d01c63e2836f0ffe01644a687f880bf015c25a80590ff205445cc8155023607f402f873700bb14a402e405f80ae12d45cc815503fa02540a8811b00b21fe4005805f100e08b424887c506ca13543f2866b1795017e02b84b5173205540fe809500b21fe4172805d8f8a2d344a687fe80b3024c02f807100b6015c02c84b501ee054202cc05900ba16cc3f6804500e2016c16083c50b1a015c3f487f308de32c406087ff099220140d380bd01aa052c0fe8b4c817b2b3c56280b98c322db202ec05900e2016c11a800900ba099c12680bd054602543e280b90ffe0da4092c99d0fc902f602c8087196202de5a687fe80b301c4004856100ae1ff42d48059023e07ac53684b506e2048a038c0710cba02da05dc067097221c205cc057034a12d405bc1dd0fe501c602b8745008a1ffc05b823d0492094439b811b06d20dc45a687e5012e01840fe81a500e209b425a817b0fda07a43f9846f01761ff4233876112b202e403d80be81770f145b5857c817315843fe85a90ec217cc34640b7975a1cdc4a0805f012719743f94057817a197402b405d86460b5439b40598ec201ac191873680af011402b87ff0a1601640838c39092d015e5a680570ff2011402c811f092601741288525022a1ff43e2859b167e17fc070405d80c21fe402280bd00b2046c249808500ba1fb44e5823d022a09a43e2830118fd017603084b700ba0fe439b8249016d015e3fc8045017a016408f811b09260f4c0498067096e16d411c87fd169a02e4267805701e61cdc3d3852903a627143e240b9896e019c05c80bb07e60e741d9893f0e6e08645424093808a) (q (ReplayFast.packedGroup 6 0x1c8438f84e509c20324104433782a603340aa433383fe0cb61ee806286471c8c18d43058b9e14fa0bac69902e90bee16e878a85f30bec03142e586da309a16bc66517ce18b2146c2d705190b76210878485b717d4031417182e20a0c04a42b78c6a0adc317421588c2085216cc0570fc50b56120852b057d08be2d9822f1781061e0c384e5140d061e183866b11c62d8c0c342cf8606191a159c4610fb10a76095879c85271e64095889c850f211c1314285845e018a13fc95f029909ce2d08a0e833f06840cf88cc84bf0df416b8b770dce137c5b08793081a149a052c0a50d8502260df808884bb118434a854a842b1c8c12341238fce231c091415b8ff2167c3f641238ffa1f9c12e82150fea048c32e87f90bca253447186810cf61ffc3f284d50ca61d4c1bf89cd08ce06fc3c284b502b5048e3fa87e90e8a1fcc5408c7d0246140c4c081130e160df2091c7f302561e1412e87fd02461a5463e8a810fea11bc3f48745095202141be837f00ba1c2c3f681a10fa508563f3825d0632097c3fc865d0fe6048c095851f0d2a1e1434984af0c42128410a8b8a84bf097414585610bca097c4a6866311c61a043ff84a70fca135434a88110ea509763f4874504e21fcc32e87f90bca080c22f825d0d0109c64f985e90bae2d8c1bb426796c6080c37884e517d1097e3f4874500c625342f282030d021ffc33d851f0cd2097627286f084b70e7426a8b5684b313945784257801e105c56640dd94ca018a06bc0dd01ae1b02129c0d709d21b02126c5d9141d090e095878484670be40314223867a018a10ac36b0ea61c8c42f40eb81d61e9a107c3ef00d107ee0fd87e28413054430c41fb80ae1e120f5c541098a14fa0edc1c903b610f20f4c0430f0907862f385d50b3e0e845768582836b129c17541ad88e2137424141a983ce06b20d2c4610775068e16d8988831b19c4379410d838e04320c3c0c7140505de2ec859b16b5056e2aa868f0a99029e053879a82af165448941518b8216fa086c10d199a143c0d440258756009400f8140829719ac18387f70cf6177c14940638f8a198403187d4828b00240bc413782560742093c62f056e0b7a08cc59f149a2a4c2838687085e0af430886ff11920c741e583090d561ac402883de822b217433c85e30a4d018e03187c48103199c334842e80ff0c2c220406380fe1f343a080810f961004031874f09da23fc3ef8b610d022854333841f073a17ac2b08c6d00ce060425c83fa80c710043e5812b01aa11e43d281150cbe0c5c3ed81d10432326c11282310fc2018c2028479050a05a40b98c1108161f5c1b58271136a202c280862b18d9018e06a80630f8e1d0426a848109c224fc0f986b307ae1f2208ac0630f8e1f343a08cdf15021f24183866b06fa0674359867b0cfa0d2c23e82dc810301fc06a865f0fb602042ec8681090213b433981870f49020632f87db06f601fc06a80630f8e1f7c49280810f4a2be44ec8219022a14541c787c90ede0c1c335849f0aae1c0c23f865a822b1a6c34b84e102ad02061bd89250fbe01fc06a80db0f0602043f081510676234418b869b193629343eb811d19961b82040c07f01b61e0c276837b124a1f7c32f869711a2101203fc08114e601fa073c74304ba0462045c631026e18ba03fc7c510ae020403f87df0116039c54087cd0f4a2be418b80e901f61c64104865f0fb610ec3aa867b0b36146421789a107521b7c10f408b843223cc04540e780fe1f7c04087cd0e821f2c200874f0f4a07cc33d87c50ca20014243862b01cd01fe03f87e10102261203fc11500fe03061b081ec80ff01fc3eb869508f2018c3e380c10f0626f426a8abf0d69030608a82ff0d2a1d2c23380b70972030208ac07f0fae1a540408401176a1354276892b0f4a0854073c0e718d901fe34a80810a3e01fc20084af176a1354276854f03e61e9203fc69500fe03063e8808117f60452044c5030a99020609380810ba60452040c08908f2020403187c7001e1f3403885eb0ac207443e58741085e03043ef8783028a211c3a34145811211e4040800f0f9a01c42f5856103a21f2c3c189250fbe31b4244830f09da1a6c0ff8b15071d022604484e10fc21f7c04087830f9a1d040078071061e27544de842f0bd60e741d083a90aca158c23987d70dfe1f4435583c70b56018c3e3823d047e02342c34089811219dc4e840898e821f3403187c70fc2003c038842f0bd60304040878301121f243e288ff0f4a0514083875301e230da0a2c063063e1f1a060c65906120c2c1078486811302043c185cd018202243e240c180c61f1c18387df0d2a1d0423085ad0aae1fdc3e5807f0cb611bc3eb40898ac2018c3e387410fa231b42cf892909121fdc10c84ed0f9611143d240818102003c06040818b72174433385bb01121f7c1ce81450fc20c3c3ef8133080224ac24487d709aa02020a2c1330802314c3428489061e1f2428184d509da1a6c3d281f9157a154422e896a818301c40998401025617343e681270fbe17ac492856101821a6c0a18c6d091213b43d28b1503f20e3a060cb550fc203043ef81278bb204563ed80e78cbe1f12060c0710f9a10bc09984010b9a18a417f85eb01820ac426340c180c61f1c099840105fe21f42b08697018216d43e88c6d008e258454c8489061e1f143eb821909da) (ReplayFast.packedGroup 6 0x1a6c15940ab819a261405540cd8f4e033409e80e6819b1e9c0668ce70f8103363d38cbf0b9a1e9c2f283510f4e055406a82330f4e0b144a3832c81571e9c3e1835f09c202ac3c080cd069e040c2f0820e869f0dec4a4856c841f234c3e041038f8627cc1af40cd81561e043e1835f09c21e9c58a88d30032339c34040ab8f860d7c1fe87c306be13843d380ab027a1a02055c7c306be0c6409984e10f4e2c54178815506a2040c06a89bd176a1ee42e682a7053e0d3c0cc872d04c2098c06683e70156083c251435f86be1f043d3835902ea1eac4ce80e686bf1e9c1ac874b06be1eac10087a90cd60cb4183865f0f7a16442ab85e50ace196c23d867e836711740d941ed8d36129c279851b0a9e07b424e8047093d0f9626f879285d31b84100845884ff0cec465411382260c7a134c791025621d2043c27f04d100de0438a750ae600dc5ea40c5818a1afa172c01705c900d6247803508510a3e2c8859b07a600620b2c37503120594174828e81b311cc06c848487bf0bc41c7429d853a2282172c015001a1cec3c7429d853a2112002c0050f59018e1728062845f08bc03142118422018a145ccbb00c502de14580b6852f0a5c031415f82be018a1d3c3a700c50f7644a806287b3334c031427b84f6018a1ebc86500c50f4e2138062858b0b1403142ad855a018a1e0caaf00c50efe229806285470a8c031416782ce018a1ddc3ed00c50ee63668062876b162403143ab8b4a018a1cfc60300c50e5e309806284770a2c11d43958a2e018a1c5c28b08e90e06305806286ef1a8c0314375982a018a1b9cc9d00c50d9e29d806285570aac03143519992018a1a7c79500c50d3614586c482e70a2c0b9434b94f6018a161c28b05850d1e3b5806286831f3c03142c785160b1a174c2e900c50cf64b38062862b25640314311924e018a037c06f00c509e613c806280f70a2c03d42818502018a17bc5f100c50bd614585fc80e701cc03142f185e2018a03cc28b00f10bce476806285530aa4031407580ea018a157c5f900c50a9e1538062853f0abc031428f91b2018a13ec28b06a109de2f78062846f17dc031422d853e018a115c34100c508161168062837b08dc031418585e6018a0b8c2f500c505561158062829f0bdc031410b869a018a073c34700c500ae14788e304ed0066434802b0f82039c00c87a1029e042c4248353102e205445280db09da1ff45da833b038223f4038800f13a2197c0ba88bd118a2174563414f80561f0400c87a10ffa139c0e7865f0cc222f445280db030a0c3a085c01906961e8207acb6707861bb200cc7fd10d21de40aa8849102a229400c827113e6018c2e68170803305544248815114a077446280f510fe12e4085801881eb1ff421f87fd00561f042768825191900663fe8ad3029e08e4398845b04961c8c00c80f50c55042e3fe865f117a00ac3e081551092042c4628661114a13b400480e5040a0c5c0de882510fd08160aa88490ffa042c46280e50cbe22f40a78661114a08641158063142215144cc887f0b1a18ac22d8722837b1ff40a7823900ce116c391862b066e0c4445480188217042c3fe41558ffa039c01587c10676055433088a509da06f40ba8a67118906f63fe8661114a055401582050f81053e3fe802b0f82053c330889b1149053e0a787a10b9a1ff40b88bd100c505c6073834104562abc18b80e5003209f4229895d06720bcc0b8415581ce17341bd833b0cbe28440318925067a2abc4ae8018829f1ff40aa814f109105560738155117a00ac3e0886906760c5418b83530cc2035440b88a509da12142448659075206f218ac02b0f8208ac3308063114a2844473428792ba018a0dec3ff0dc106e62ab82be830b0ea402a40e781ce20c2085c65f0cc204dc45240e78ffa00ac3e0866116222292015c0e70f420d3c1b388c50ffa0d2421f8665030a14c40158b3d1062042c3ab81af06e6018c53c822b14fd06161b388c50ffa199432f81f9021606e40318a110cf213540c289d907ae2b4a0c2c7fd0cbe07e408581b900c628441a4843f06ae1b8445e80d50d720c545fd818510fd06e63fe8cc905561ae2085c3670ffa197c1a4837b01ce1e84418837300c62494664822b0d7203a407d8bb702160de440b8a4f037206f418389cd0e0a0a1c457823d07ca01a449343738ffa197c3b343678ffa039c3d08815114a04ac424834906b220c45378174869f21241a5c12b069d053e095843e81cf039c07887fc81cf1ff40a7884903e232741a4844500c62ce456988bd1422039c5c1836702ea0d2a1b3c53106b20d9a0a7c8690ef21ff464e806304ce053a1a5c94d1189053e3fe8c9d00c6053c25a88a50696216c40b88c514422b4c18b865f068628441b3c8e310610d2e0a784b5114a12bc457846f03e618ac43f87fd193a018c099817b0ef2216c46282030e1a1f4c24b86b3020e20c461b8752829f053c45e81558cbe1ff20a7c34b03e60554030805b0ac2053c3fe8c9d0cc20d9c18b8b8701a22b4a1b3c8a510d21de41a48343109220c409b814b118a2d3440b434b86960d3e40a88a4869715841a5815500ce292c43f83a10ffa327403184e10bca2d5a1a5c8690ef207c442487fd193a09c4031433d81ca3322024c26104c6019c02442a5854a018a182c04510050826336870883d7043c182854103d6)))) (q (q (ReplayFast.packedGroup 6 0xe2633087e6870b07dc1b9855084fb1d845bd41b984ee0f720d8c5ff037202320c8c4610c8616d42a581b105021d844f283ae82f705ec13e407b82f601ea03bc17b00ed01260c88048832f065c0244193832601220cac1950091042e085804883cf079c02441f783ee01221bcc4fd00910dce27a804883c7078c02441e583ca0122037c06f0091063e0c7804880e701cc02440ef81de012207ec0fd009103ee07d804883eb07d402441ef83de01220f8c1f100910cfe19f804886930d2402440e381c60122074c0e9009103c6078804880eb01d4024437189fe01220b6c16d009106260c4804882d305a4024436f8d0614c21b6c6830d410dae341837886d31a0c296404b8d06012a1b1c6830a5d04be349812e86c3148c097435f8d3204ba1acc36d025d0d3e1b1812e868f0d84097434386de04ba1a0c371025d0ae615c812e86630d64097432f8c3604ba046c08d025d0c06348812e84eb0da409742578d2e04ba05ecacb04ad027656580bc807b00f404e4037860200da015c02b04e90c4e2ab87dc85cb0e241974131806604c216bc3910fdd09362ce824c842b12e410a42c582aa0cc2035c5b100d5050e17f814284471d5c162403f84460e5a010c03f00410ad60b88394826f04dc03141dd83ba018a155c063107d0aa64478044835306a402442818a3a04ba12ec0b90cf904a60948521094107ee22e8be083ab0dac09741d18ea604ba0e2c06309c219f45b189f3142a194c3338391083e0dfc1be8619038a04ac0fd41c593360c7415a81da82cb06641544063881e018a060c3430091018e0b2801900c60304097829904ba1a520b2c8c700c7018c3cb8165038a00620b2c06302ca1e5a0e2c0c1025e1fcc14c83730d2a0604024416590aa1d943f983730e9e01220afc2050071018e450816500320c4c14c837b0aa600643f9822b018204bc42a87650ea60dac1b6874f0092057c1ec82ab03ee01bc27a84fd00c60d04133873e82cb0a64060812f11d61a52060c0c1081e33aa060c37b0d060a6434f86290d42059406041838502172a060c0c106f60a64341869f0c5221543b2837f05ae07540e2870706f903061bd8299104e19c433e86830d3e18a442a81d10ac203020b2c01905321a54097866503061fcc00c82990d2a04bc21b80190fe604cc0b289b700910596115815f09ea13f40b282e485771a5409741758a3e04ba07cc17501f20d4433088a1142227ca07cc17501aa03e415d41758ff205d4330812f114219941a380f111fe01221a3c35114222612136c2ff0d3609b2159c6650d36119c1008ae50aa21a1c26a85ff14ce1734159434596aa228219bc26f11420d2419d8049162220b2198c0e705e20a92143c3bf05e208a4143419b83360122197c759070e119c32642cf88ca0b3a191c4f70091040e19d8102861b0c4417889a505490ba644b87e48567119c1818648852f036c3f94295905a22ac3688812851b12d4191426f908a04dc450426d83fe0e3a00bc5590baa15a200ac0db0995003600b800d002a0b941cd805c84cf0a8c10282a484bb1d9442a8266847f048c3f140ff81fe0122117c99d060e0a341be415d8ee6129411f8a4082b319ac19783310cfe09bc0ae815907c907860f086a4841f080c1bf89b70386097a061c0c3025d07ce0f9804883f3018419b8c12837f1354273849101e703cc024419d83ae2e140a0413d8556012202cc4b900ce2e7402c411389f6012207bc1f90093012407b87b682071a6c17440f78cc21e9a072c41d09e103064c286650d0e27dc262882e81731254278841b14c5017e178822e8093017c02487a716e632fa024c7c301ca03043d6812b0f0203dc3d587a7045601241e08155076a02e207bc7a700be19ac2e440c18f4e03941ac87ab01ee1a64060834681ef017c33587a719ce29e2072c05f01ca1f0c46387ad00be26741ac87aa81cb2fac02f40a381aa120418b82190529017e3d380a30f5a04ac3c080490f820ac439e80f70f86017c07287a90d2a1acc3d584a90ea6119c1a240e581461eb4095878100921f0415887af0e7a1c4c02f87a90d6609c43d581710422055411580b98e5a039418b405f8562094402f40a380921f0415882ff01461f0c0468697098e0d6432585cd0f5619ac3a58a7908cd028e5aa87c105fe012415880a30157199451440a38d362f7c322408182e21ed202cc0590129012608189f3020602ac3d6812b0f021ebc39e80490f72021409e87a901460204340867b150213a43298667022602e44c0810700ba09b43e081bf0d5e0e1209ec0ab0f5a11e40ee87c30206238c1b487aa810302ac3d6847903ba040c3d787b31852132450986810cf62a040d384e90cce02e2024c7a7020601243d98931197d01263d380ab0f5a040c09587810926238c3d583d5095e11e43d781dd0d0219ec3e184d509d2193c040851f04ba1bfc51b87c1078e1654463857b047a326c14b89170091040e3d3810301561eb40958781027a197c67387bd0f8220941b387b28207040c2f287bd0cbe1e9a081c7a70206155c65f41038cee040c3d587a709b613a4589819d0cb20c3410782b3090e008c49f8cbe85670ea465f420f8f4e136c27487af0e7a1dcc2e98cbe833b02ac3d687af033a16f2081c5cd01561eb409587810f4e337c6508155062e17641e080e50f821cb40b88286819b) (q (ReplayFast.packedGroup 6 0xe8456b4075896a0da4079811303e60aec321831b0a9e01d463a83bd06c20a0466f81450325003615d8461048e15541b0828106f223e4006832f07b904a61d0859f17f615bc2b38b0d0046156c33a86dd043d047e09e81690e6d04561ac81d5022a066a081c2cd06b2025207cc25703be0d1a076c5cd0285033601a80cc819723e42a540c78102019c47c819107f502f61b0821480cb0bfc158835f00c902de0f781e30133075404a4075822612d407983f2801f003c3fc4063809605b40cb86e0809707d4370402f80160a24133400f80c6211401788bd001e039c19d804a801f018c422800f0f3a03e4017c063108a00bc34d807500ef0bfc1f5407580c621140178103105a198458888a080e30d8c2aa402f817a003c3ce802f00c6211412b827f105a27ac12b834903e20e3c1a782ee805f018c4228257068e00bc18183ea805f018c42281ff0666095c1a3834f0606119c50c80b7095e04c403d843308621924016c3010aa100561b880750335003e0318845001e204c00a866111422c440164015802a003c409802f00e2018c422835f0d3622f43328a7d0132124c1a489f7041205541a882510b4e01dc06a8311020e068409c409980c621141a48133025a2f641c0407180c6211401780150d3622f4007881300c621141a9804b933a20b2017c00f1026018c4228661114229bc016c3531059003e007802d105a19840318845068a0cc2007c063108a00b4416833b002a1a6c1af8665009603dc0078317044a01c4508867909aa066c0ca802f02d21c92038c063108a0cec0de86e10e4a01bc0b48048801f0054016882d00c6211433088a106be1a6c45e88610ee2035400786e1012e301c4fb8adb034e068409d404b80c6211400a835f0d3622f401688610ee2141433284ed01b6299c2e885df0382003c24289c10a4e072c369814102c202640be402d802a018c422802d06be012c3308b211141012e0318845002a00b434d88bd0cd60d7c53e832b063204cc0258063108a05541a882f117b203ec1258bb70622098c01fc36b0472051a016c01500c6211443089eb005a018c42283490cd622f41b7899d02aa0bc433088a114f2173414f806f068d00b60c38256802b018c422802d067620b40738767018e00fc0318845005a0cec07382ff002a0ac40258065811a192c233834680970c6441683e7114206d414a401580c6211417f80c7007e00b41a4833b01ce00541f485b5028603b42e2895f044a019413182cb00960d1a00ac82d060e011c00a88a100e227344554071894e0bac1f6401590f6011c41683070cd621843b883e709da036c55b83a30196005433f80711156175c0ba815c81db018c42282ff105a19ac1f485b5028617142e688f904762e6c0fd80ed17f22282076c4b301da1242063c813018e00b43308336818f018c0db8844807f00b4031884506920cec4f5882c805b00fc01680bd96aa141201fc03f005a018c42281b71026018c4228861066220b4335830713d6238c5b1831f0bd2031a01fc02d00c6211401f8331068e20b40a789eb03ea0e3a01fc02d00c62114332803f102627a4050c16703ea1d6201fc02d00c6211452680bd105a00fc031884510c21dc43308355114206ac05080cf83ea025205ec8610ee2314c3378155062e198406a88a114e60c3c270841f0b76062c2f5402d80c62114067802d07bd01de18b866101aa228457980bc805b018c42280f7040206bc0aa8351058a088c016843300ed033e067881300c6211406983470dc20f9c28240d384022cea067c063019e2112031c66100c6034c16888610ee20476138820e823704a40b140d386f6034c330829c81a719841bd825f04de0b440698813023a047c08d839b00c2052413a8327105a1c544ce88bc829308c41128724823b31741a0814914c20e6a069c06306f604cc12f82d110c21dc4138822f105a030410183170e1a08c4112872502d2034c083811d119a22aa168c66106f60f84137806305a22c4413a882c87c3018c1bd83e1080e20b4115829d02aa327c18b80d510ad0f8643087710e9e0b461bd8c9f0539097e07880ff05390456037809480a727dc281854f0aa2129c25a84670fea1e143ac86e10fc61b443f2403b8b321a6c3c2805307c2111c01d40a594fa00643a287e9081a1fb42cc83c5149a301c34485ff0c1a1844281851304be1fe42ab811512fe02941d087f3096a0dfc3f381ff0d3628bc2a7425f82661d143f485b105a21f9c12f837702e20b6c60742d197be0f3208ac5130a22296426f85e305a20452206c493010a258c02e840b94fa00620a4c14903de1fc2204c0f1062d101e3b887f71025101647185d9102e21a43bc814a88030f1c4e143fd8e8a1fa40a5408f811e04bc1e743f980e603bc0cd43f799aa066a1f9c3f306d10fd620c82d687e731d40cd43ef844a32aa1b1c8f9048e19242668363060104be0ba812e87db05d404943eb81ee0d241c74347869e0d1c04a43e98b6a118434d8914806b12e4033862b006a0fea1c3c2b104a2098a1adc75906b60e1c233804b0c950f9e43087eb10590f960f8838e83bf077c40f43d9908a0e840bb43c1811a04d20cbc06f032d0efe28181070b450ed60ef857e86d303cc08984908377128c0dd8368875f05a41ba40bf80ca118c03780be87370d0c04a439781e2042c1c043958556) (ReplayFast.packedGroup 6 0xd43308122808b118415d808d076a09f447c83610a9500e62f2867b0cd22b8c5bb8cad01ca2b5a01ac9b7022619841fe80fc8057003440e803d006a00ac16c40358cc20032015c319047e00f4007802b006a0aec00c8177072200de3a2874e806b00f4015800f001a1fa43a2874f00321fdc01a87e50fda030c0a78557008e0fb43fa839317662d8416a4035896a031a015c075001b00f4155800f001a00d40488269005605d425685e5118e006415d846111ee152a015c03d006a003c155800d0256024413485e5052600ac1a1812900320aec2308039010a1a0401b84d509da01f404a403984a202345ff827c805704ac04885e50e721e343c3811d12a6080c3cf8bb315020dfc20186ff0e1a067c3778b410e161db41e4809b10f20a4410d802a806b00341558035095e05d400780910072006415d80cb00fe011405182ed042901164ef88208073003c01e8091006a00e42f28493008a05842cd88090eb621344cc814b0e9e086441080f1010500e62498045047d00d601e800f007202441a1872300b2006415d809d006a051204ec3cf015e037a02cc343132601643358275104100e64638019057608fc01c8091025621dc404875b109a047411780f110420304101879f062e1c3437f8219168221e41e440918b3e04b2041c0c1062d00e6230809100ba09f4042808c801b00f4155800f010605d40068039013a006415d824302aa0d041a187b1012a09a4233882509aa13b40d48550813b003401e82ab0256003c04180390c52090c0aa834106860a8c04a8147021606a40378381053e0a9407d80e90452171c3c78ba9027a0de40bc819680730aac09587390f1a1e1c06b80190fee0aec3c4807f025e025c2ff808d0b22155c2bc824101760dfc0e1876c801b003c01e80830556003415d8019092601140ba84af146e051c2ec859b03e60e5c3f183fd0fca337c09e873701de01cc02d82050072096c0cd400d8926011425781750556027400c81710146032c03f800d09da2094404875b0fee2082006c175095e07cc006854f09aa2092065c1fd10bd028e23080cb0f69003600c80bd09260114257817503e6028c006854f00fe20243ad837306f21fdc3b1409d895e05d4155859b0bb202741d08ba103e6153c26a8b2a813b1764249804511360e5c3f183fd0fda026604c87e481070aac09580830576006404e85d911c61e2413a80d782561ce43c6874f017502760a383970139020e155812b01ae1ce414980d9026a00640b8824302aa0a3c1e9808304d2058c2da846117fe192c2ff8110826b04ac094c5d911c609d43c440d9855604ac39c878d017613b43a788250d02006413485cd010102ee095878d0e721e1c3c2815501b200643fb81710f12337c0e881f700de02ec14f82690b9a04a206cc12b0f1a18a42ec840502521e2413481d103ee061405f40d78556036406b40598e46016402240d981b213b44128a3d003228d404080af02f903661cb8056801b07cc25c800c81af035c276882501b205540a3801906ce1d6c40487f710422a1c1158c8081b3035c2768a3d003205c441286810fda17343da40d7872e027400c80a30fd21d143f1814b03a21f92051c17103e601bc030826a813b17642cd8cad11c61f9409487ed013307cc1ac81d5054602540378463143101f60f383610d6900f601e80d904ea0e2a01ec389001e036403e878b05561794473800f01b2179403e878b10060aac09a88390ea205fc15d88e30032206c3f3859b0d02254c06084d509b6028c06b847b013221040878a8307b602740d0803c813305d425681930a9a079c0fb809883431814169419388c607420c8c9530bca084c59589a310ba19e41d4821b0cd21dca0bfc00f01b201f43c58803055604d441c85e5032221042f288e31506206c28181d506b2273404a865303ee118c0bf8678832305d4256819100fe238c40d419183ee1c6a09ac7510742167c2f28b010a8a2fec5958567043a094a081c59b003101f63f3866100f901fe081812e80fb0aac0c9807f008a003c41a813507aa12e4033819100fa1f9c4248c69012231240b141358926003c3a88839079e167c1ec8849010606c412881348327036415d801907b220e43f3816182c213b4505407f90060aac06c88350ea2003c03f84ed03c220e403e84b900ce21242da846101220fec13e876103f60cbc17a87b480ff01fc41c819182c21f9a03fc00f0bca1d442cf83d9074215144248219043a2cac5fd8b011262159c27482b10d82081c11e807e81b30e2406c4075801e12d403a836900320e740bb4187904a20e206fc2510781036615580d90576061c00c40d98fce0aac0b384ed001e064442480d910721184040836711f209dc11b878b151a036c14089bd0a9612b442040d989da0e8406c878b01b6122206cc59f09da0e844da88350ea20c140948483091206b406c85d30cb2037c51c822104160c720c8c2ab030f061c0b3418b81b6183a0c3c835001e0f6403e40d78b36176428c80d70acd05f6046839e82530e84580812909d228ea0b3c2ab0fce00160858005070105860f980f10c55057644b8788829f13bc56140c381860eac0ea8a8f09f20a320a4c8250fd9051e2768a3c817b0cbc0974091812202f20a2c4b90c7d03f63f28cdf03aa0d6404a806f03ee065c0cd80fd023d04e606a819a825b))) (q (ReplayFast.packedGroup 6 0x19843fa800f0b2200342ab86650fce1fa43f683c5057e18344db825c8147003402384a718361272029c37f0fcd00ee00c8053007501fe0ff80cc80a70034013833303fe1a6c332867d09aa014a01dc0190d36009c0b8800d0cca00ec25983e91212028a01dc0190cc21e14006800f004e19843f687e90e8a199403f846b015e2c540a7867b1766173406187f5078a272c6038c3b0bfe0af401d8a588187011c00684a715ca127203fc6610fc61fb403f80c3018f25843fa40c3801a06d405bc7e5015b0acc370407f801a0ac403f87f5079e1bb203fc2b1004e003425381b5015a1f940f6807e815f11ac0b882b1070e08b417240ad8d3613e422e8334814f009c04582ab001a199409987f313d202ca045cb550019021e51381bb093901de125833c80eb015c3f3405583e2021a013c027001d010e34d8076807b30cc1df8a02804f179400fc9850019005e24f8120801b010c00f801701160034007803d0cc202b400c814706f61d94013403d801a007c0458043002e003c053803d003217644f98cad08be198451e837b0eca01541a880d501d203ec39f81b702d605040ce804d0622092c2ab8074814f095c0534043801a010c00b808b001e007c05780ad84ae02b2059c3970f2e027607f8350804f073c27389bb0316009a045c01f001a02cc007800d003e005c05b81b7013a0dec04580908183066c0ca8073023d01560e3805481171f8c2cd85d90fd21d143358307161619e402a808b04e6113c15b862f03d621cc16f408b8e8a17643f18b0b0cd610d43f98259060e117c3f6808b00e20c7a045c59b0aae233c18985670116180416b405583ae14e402a409d8ffa2c5412b8233013902de00f800d008602ce4f4866b012102be32a801880f70d1c030826100f6054a021c017003e003400780af0086095c00c80b306620572059c019112e02dc0f88b1501e6021c1a3801508d201bc3dd40af801e005c00f800d09c2010c12b8a3d003102b60aa82f101ce0e3c1988347044602b405982c50b8e0c3204dc3ff068d020658a82f107c9010e58a82f10139005e0078017154a003200bc01f015e026c007800d014e095c00c803d0bba02044f98043195a15d400b4081801e007c04d80a704ae00642ee83490812003c04d801f014e095c01e8219133101c6083810f07a21fd200bc017089e18bc15b8616802f02042f2845f002e08740bb8bb316be0b5a00bc0810bca068c22f89a1002e01c406082590c32071c15b843c8183268c29c80708177079406740b9811a0bfc07c40af801e0034552800d001e007c04d80af0032177443c89df04320d2418b89f301fe02de1988826808727cc02140af84ae2a94053c0a705fa0d1a053c349013b0e3c0fa83468137007c00789df0121004e0098104812b2674048c3310fc901ee083807a810f03cc267407d92e6021a00fc01f001a003c048809500fa23ac3c24095801e003400f809100fa015a048c01f001a003c3f3807d8cc2179403e408189c2064202bc057047d01ee11e832480eb233c22182df02ad007e00f807511d6003203ac01f001a003c03a807a80ff0eac547407b810220740c083970122173400c874505b21fa40a587e500f60dc4191807f151d024623c81e917e20e5c471868109aa01ee079807b0fc9020615581c500fa17342e985e302aa00640b88a6f10ce02041cb810b0f120a7c03781d08103138457681d3137e15045b180a680ff0cbc0c1407b99be01ea03ac01f001a003c03a881d0bb201f203ac5d900fa01d432a839701e61fa43a282d90fda052c03387e50102337c09e837106462a3c24683af06ea104c0c4815e80eb17643148655072e03cc3f4874500ae101422f824d0fca01fc0e4807480fb27cc155407596be1aba00fc00f001a01f41c4801e804f176422f859b16ae268c42e802705ae01d422581d7038e01560938634803f0034155809102ce073c06d84e10282015400f830e81231384041ca3d001d01f63c5807d0729020666f80f300f501fe66f89bb09aa01ea03ec4e113ea00643f38367030d01ee05b811480eb117c2a0885d07ea2d5a038c45f134615bc2b484e50ab21a9c012405982da2a3a022c1971552066a01ec103001d0036007800d06be0d1c1008071008a179401e801908ce23dc2a8403d807a011400785e500e200341a381b706620d7c069817b00b201ec253889b0161016602c800e808b00f4038800d068e0804198835f00ea119c1238551065a122c0224075801a0d1c198835f00e901ee47b881080eb006400780d301ce0ba2038c00d068e08041a78743036e0cc4007835f02ea0c04069803d00ea05ec02c801908ce0fa4324807100f6198425f407b8e862864098843300f50166069817b00b2264c329866b166e273441440598bca226c0588059133a1e2202cc20100b101d6006834706be034c1808281069e0cc400780e705d2006423382f903722a3a02cc4b503f101163f28b11053100f6006834706be034c1a787430662003c1f58b150bca00e647187e4806b05e4114829e8057198416c400d801a00ac4db803c801b00343308035001e003423c80390b36164400c815b0966011201ac035001e003423c86610fd21f8c02c85cd0bb2174c00c82bb010205f43f6815b008e0fb43fa83c5017209d44a487e480b31f8c47182750fc900d601e802b001a) (q (ReplayFast.packedGroup 6 0x6400b85910aae00842e985cd001a1994002836d00060c6401d82ab004e0b740ec804117ce007429e8541088e112433083d70fd900760078005001a07642f185d309b210bc5ba8b350d6e1b2404f8101022d000e011800f003a16442ab800d00021994002803b0556009c00182fb072e030c2558a67169206fa001c01d00460004006803b0556299c33087e30e8a000c3068c0680470034000802305f6003c2f185d3003a1994002802700420e5c3a2866f17ce18640ed837e8047003c00085d30bb200742c88557001a1994002803b0556009c020802117ce19843f18003021a0df41c187068043000401d8394803b007c00bc00f0b9a176400c8001001a00141b6802701560e7a000c0010076215400ac6610fd1000601d80150002009c58a8005001a02841b787f3004e2c54050835305e200ec1a8815501f603a439f824907de1d641a5821704f218ec03782f2802b00040138661001a1994002800f162a005c050836f003a0d4c3f28abb011200540118a670bc60084002866f0019008e006800506a61f9400a80891576136427280218d16025c3ac401d804e2c5405082f1001a094415884bd00521d641c680eb0e6e01bc02480d10651000601a8027002e00040b54017813a1d12000c017000200540018042802b2ecc0074003800a139426c800f0aae003452686650076188c21786fb0dfe000c011865b06120c2c3558015074a0144010893e802b003c2c8800d000a293401d83c7004a0b8c49f801d027d00061bd8017010a0034002800f0cca009c02184d509b2014c000859f0d1214d400a80d501fe04ec03887ec802b00541a887e4802b006458a83ab009600540ca835100b1008e06480c50275000e002800d0a6a27da000c085000a010c26c84e5001a003c52686650076007c2e98689085e14cc29a86fb0dfe0f2c000802505920462000c5270dea1ba4371842f001a199400786890006000432b856b003a00860118140800300340008c79180d0006000800d000a003c08680270d6e0914170804f064202a4010814080070034002800f0cca00ec0138055043e000c106883680ab003c2b586db0cae042418f4053801a0014086866500760c1c6298a0300a6170c0a881090e5203243674053801a0014629870518660af42264035800a00340138b150076203c526889d05e201543f9835102aa014c01a88270e0a280c619823d020e140c37c826280ab00ec0138085114a1fcc1a8872b1045014e013800d09aa063c53385cd053d00d601d8027009600d200bc0270076005c0598784802f005c029800d004e00ec00280b3149a03cc0f88027162a001400687f500aa12ac023808707ed014e01d80530f2d005e013803b01661e14013803b016600140068a4d00a603cc0f88005004e00343fa80810956005c1b74053814e0012021ca07001900fe14f806f0dc100ee0458004806b1fcc09e88230085001601d800500fe0aac0138b15001e003401a826d16e6229201ac005007600d401f87f280870aac58a819b032a01cc0b4873e807f009c01d8005055601fc021835101d203ec041873e806b00ec00287f30076001405782ab004e0bc403f80f7001a010c1a88155114a03a407d805314ce1cfc12584d500ee2edc1318035007d02be002803b05561c3c34d8298814701cc39b40058146003401d8137000a1f9a051c07f01ee009c58a8085003208cc34d838e800b003401d8137014601fc0138004814701fc0428043003100d6013810b05e20d440aa80e90eb20d740378035032d020e01380e7050d01fe03f803b0fe6003403f803b0cca028c00780b10d3631ea03fc4ed00fe028c0068027001e299c2e685d900321a6c0aa82f101ce088c1c7407f814601fc041801909da003405780ed14cd02be276800f0f0a1fb406d89a880ff01fc051802706660064041c147001d01fe051800f09da020c00c807f0291028e006803b16420aaa044c611180d00ee01d8085801e2dcc006405397ba003201dc0530112006425a806707f60ecc01381710b6a003c006803b00ba0f0c1ce808501460d9c05783b907320b643a287f70fca05bc24f829a815f155c2c8893f043230c413240a3804e0d9c3f3408980a6022433080a3015e003433280c3814a1fd2051c0a3015f032c00640a3801a011c60d8548811300ec1c4408580a6198418c803b05b20e22029c00d0076009c00c817101460f5423085b500a60224042866105f61fd407a87e2810b11e404240898b6a11841ea802702e211e41d68085801a003c2c885570cca1a2460385ff0c1a191c2e686790ace0c4c262841d05ad014e00c80a30b6a12cc230800d0076009c0b88053011219843f480850c59022600c803b0146014c2da84b308c2009c0b8808507a61f9a042c00d001e155c2c8808507e20e742b385cd0156191a029c4b3004e014c0aa811a80a70eb424985b5096611841ea800d004e05c43f48a2f00a602bc006800f130a2d845d9814f0b9a10bc32386ff0bfe1002029c7e500a6022461940af801a199434485030a9a0d940d440a38076006406180a3015e198406640af801a0bec23c80ae8147198405182b1094e003433287e30d12140c60384a10bfe041c66c80e0819b0ac41e7800d05f61fd437687e2818700ec00c80c3004e0f4c00687e701971fa431640c3801a0bec23c80a3015f) (ReplayFast.packedGroup 6 0x78003000a002c3a287e9000e00040e2805705b20044042814b03e61f9403b8cdf027a017403883af014500060068003000e071400080090032004c15d800300960694027401380060772000c00d00320004005801502e2012c03582110731000600280030032005c00a81710096028400081a5009e018c15d400180160004042805b0062059413240118fd200da006c00500ea002e0078005000600aa003c7e7000b003c0028033012e0014003800b012a1f8c1af801f05e2021413d87e5060e07fc03d8b11096a1fca005c7fd03fe00540084005800e06dc0008005012e001c02387ed0f0a1f8c00580130fe60fb4063400b80021f8c3c280050fda1fa40068097000e03dc048899d060e2c54001834701361fcc037801b00160e8a008c2ff06be0d1c23380110c9623e4016400d8002006404b800706be00143f687850b32005417f8087036e1f8c006801d018e000400287ed0e8a1fa402383ed0fe60a5c19884ed00421f941838158803b06dc3f18091003a1b443fa401d86be05d405e8347151e119c1c2400d812e0032003c007003a000433280a4803b001c01180070032025c00a801d000200143f6878512c21f8a011c001000a115c3f6402183962ad200ec69b08d600041ad803505c9003634d804b009e0e7422383e3009a00ea003c0970fea003400c80150cca0074003867d09da027a003c69b01ee000c3f980210fc6001c4c285cd05c900863f487eb016d00760008019002a0014023801700960f341ce85ff003a008c01980030041008e33287850d0a140c04987f3052e18e200ec69b009e119c00a8081162a1d6400e401f80020bc40428b15068e0184037826103320a9200ec01d003d008600080050032005417f80850096005c131863702c9007e002801905fe021400c80150079007600082ff000a2c5400b804b010a0a7c00f82a700de06640348264800b003c002400d97ba0002002c00d000600143f9801389da2524048400d940e000c00284ed0fe5002e26a8044800b003c000800b001a06dc332840b000200140a1846b0d3600d41ad400d8002002c00680130032178401c8bdd0661004e00187e901ee050c230869b11f200d40118551151e0a04024809c801b000400280f7005e00fc5ee80188017002c006834900850036005809f002600cc270800d14160062009c05f00150036000802500ce0bfc03e400b801e002c0208b1f0cd61f92005c3530042010400580270052001419f873702d20d34000833f19ba1b8419c82c706620b3c33282a080170124002847900aa001419f847909c200740058283002602ec0cd800d181a01e200ec35700a10036006801d0b9a10cc09c8bb480a300040028355029a1b5c3704049811601240148027082101260b68415000a0cfc37082fd0dae0b0c19c402186a60082020c00f013d0086000800505e202141aa86e1027a053436b4001801e0084020800100ce01ca020c00300560084020825100a61d6402c8049016901060368021801e008201ec0170081008603f802100061fcc3a287e9014e00f4028801916221f94198874f0fcd00f603f87450fd2008405380650fce08fc01e874f0031019605380650032000c3f984ed14161fcc02f8785052e215a03fc02100062c843f94077827a337c06083f901c61cda028c2b100a101761b98379151d00be34d84610466005c3264021814e0174010802e80a3023415d808e807b023415d8076805f1f9c11f87e3010a0ff43f28cdf06b20744151806f053e01fc140837302da134a015c2ab04861f9a010c0a700ba0d7c0328019004202540404021814e01740328019007a0254053833100a206a400182f1010a2c54041834f068e0084015806f054a00bc37283730089017602e800300c707743f3405d80ba014c3f1818d0fc90176053803d00ba02b4044405d867e018c041403d814e00f402e800305561f9c11f87e30e8a04ac3c286b301310176053803d00a206a405c83310032049401fc2f1017e0d1a01ec0a7007a000c15580530fce08fc09582dd10b6021400b806708c201740b881cd04c900f601f87e30fca1fa40018053007a027402f403d8f0a03d401e87f4807f029c01f8bdf0286022201fc03f00c701fc19f837300c5015602a8500814f003c050c0a1000607143f340a1801e025e04b80a1013d014615c8050814329bc048409f80061fca04bc00f013d010e07880428107000c04282f1012e020a01fcb15010a0bc401f409f80062d543f9409d8fe61f8c3f587e48083010404bc637053d01461278050802b005400c408b867e05ca044cbeb00310006154800080230044000408783660002042c2850001017e02f800081070eec000407f85160002035c06b000101de1d3800080e70b040004071855a000202cc2e700010156516800080a7095400040518c3e0002027c2b50001012e1bb800080931614000404396720002020c0dd000100ee18a8000806b17b4000402b85ee0002014c2270001009e11a8000804b16bc00040238be60002010c2af0001007e1db8000803b15c4000401785b6000200ac5b10001003e32f8000801b0ec400040058b660002001c65d000300340028bbb0002000c01d80150555000e00f80210002000c18c803b055600ac000800f0bb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483662 : (runProg 6 (evenMask 217) (s2483662,get4 s2483662 0) p2483662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h59 h60 h62 h64 h84 h92 h95 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2483662 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4034,(R u1 Z6 1),(R u1 Z6 1)⟩,Z804,(R u37 Z1880 37),Z2807⟩,⟨⟨(R u7 Z316 7),Z4113,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1058,Z2135,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z486,(R u84 Z1227 84),(R Z2376 u126 126),Z3651⟩,⟨(R (R Z678 u30 30) u142 142),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),Z3939⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4053,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z887 u20 20),(R u37 Z1913 37),Z2841⟩,⟨⟨(R u7 Z341 7),Z4134,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1121,(R (R Z2219 u105 105) u123 123),(R (R Z3313 u124 124) u126 126)⟩,⟨Z526,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2415,Z3753⟩,⟨(R u7 Z714 7),Z1726,(R u60 Z2664 60),Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4071,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,(R u101 (R u71 Z1997 71) 101),Z2902⟩,⟨⟨Z387,Z4158,Z387,Z387⟩,(R u71 Z1165 71),(R Z2275 u124 124),Z3386⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1531,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨Z759,Z1763,(R u37 Z2714 37),Z3976⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4091,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R u84 Z1017 84) u92 92),Z2054,(R u122 (R u121 Z2982 121) 122)⟩,⟨(R Z461 u26 26),(R Z1204 u20 20),(R u62 Z2341 62),Z3495⟩,⟨(R Z625 u5 5),(R u95 Z1588 95),Z2541,Z3919⟩,⟨Z783,(R (R Z1843 u44 44) u164 164),(R u62 Z2768 62),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,(R u101 Z1891 101),Z2813⟩,⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z496,(R u57 Z1250 57),Z2386,Z3666⟩,⟨Z687,(R u95 Z1636 95),(R Z2645 u123 123),Z3944⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,(R u101 Z1936 101),Z2859⟩,⟨⟨(R Z360 u136 136),Z4140,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1125,Z2251,Z3319⟩,⟨Z538,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2424,Z3816⟩,⟨(R (R Z728 u31 31) u143 143),Z1732,Z2679,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4075,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z945 84),Z2022,Z2909⟩,⟨(R u1 Z402 1),(R u95 (R u71 Z1172 71) 95),(R u37 Z2294 37),Z3425⟩,⟨Z579,Z1538,Z2480,Z3905⟩,⟨Z768,Z1788,(R u101 Z2742 101),Z4001⟩⟩,⟨⟨⟨Z189,Z4095,Z189,Z189⟩,(R (R u84 Z1021 84) u92 92),Z2058,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z472,Z1212,(R u62 Z2346 62),Z3506⟩,⟨Z631,(R u95 Z1592 95),(R (R Z2563 u58 58) u178 178),Z3923⟩,⟨Z790,Z1855,(R u62 Z2773 62),(R Z4020 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z840 65),(R u101 Z1898 101),Z2824⟩,⟨⟨(R u71 Z330 71),Z4122,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1100 u30 30) u150 150),(R Z2165 u105 105),(R u95 Z3257 95)⟩,⟨Z509,Z1331,Z2394,Z3690⟩,⟨Z699,(R u37 (R u1 Z1666 1) 37),(R u60 Z2649 60),Z3948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4061,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z904 84),(R u101 Z1940 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z364 71),Z4146,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1129,Z2258,Z3324⟩,⟨Z545,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2435,Z3825⟩,⟨(R u71 Z740 71),Z1750,(R u84 Z2686 84),Z3967⟩⟩,⟨⟨⟨Z156,Z4082,Z156,Z156⟩,(R u84 Z952 84),Z2029,(R u57 Z2924 57)⟩,⟨(R u65 Z424 65),Z1184,(R u101 Z2317 101),Z3446⟩,⟨(R Z596 u92 92),(R Z1551 u126 126),Z2485,Z3909⟩,⟨Z772,Z1814,(R u62 Z2755 62),Z4005⟩⟩,⟨⟨⟨Z289,Z4103,Z289,Z289⟩,Z1028,(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨Z478,(R u84 Z1219 84),Z2351,Z3545⟩,⟨Z641,(R u95 Z1598 95),(R Z2590 u113 113),Z3927⟩,⟨Z796,Z1865,Z2786,(R Z4024 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R u37 Z1906 37),Z2833⟩,⟨⟨(R u7 Z335 7),Z4130,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1111,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3300⟩,⟨Z520,Z1341,Z2408,Z3703⟩,⟨Z703,(R u101 (R u65 Z1692 65) 101),(R u60 Z2655 60),Z3952⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,Z908,(R u37 (R u7 Z1971 7) 37),Z2895⟩,⟨⟨(R u71 Z368 71),Z4152,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1141 7),Z2267,Z3359⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1498 u89 89) u125 125),Z2450,Z3895⟩,⟨(R u95 (R u71 Z748 71) 95),Z1759,Z2700,Z3972⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4087,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1000 84),Z2035,(R u57 Z2928 57)⟩,⟨Z447,Z1197,(R u62 Z2332 62),Z3471⟩,⟨Z602,(R u95 Z1583 95),(R u57 Z2493 57),Z3914⟩,⟨Z777,Z1821,(R u62 Z2764 62),Z4010⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4107,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1050,Z2117,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z482,Z1223,Z2366,Z3632⟩,⟨(R Z651 u69 69),(R u95 Z1605 95),(R (R Z2616 u59 59) u179 179),Z3931⟩,⟨Z800,Z1869,Z2798,(R Z4028 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4035,(R u1 Z15 1),(R u1 Z15 1)⟩,Z805,(R u37 (R Z1888 u5 5) 37),Z2808⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4114,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1060,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211⟩,⟨Z488,Z1228,Z2382,Z3661⟩,⟨Z679,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z3941⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z891 84),(R u101 Z1932 101),Z2850⟩,⟨⟨(R u7 Z342 7),Z4135,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1122,(R (R Z2220 u105 105) u123 123),(R (R Z3316 u124 124) u126 126)⟩,⟨Z529,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2418,Z3754⟩,⟨(R u7 Z716 7),Z1727,Z2674,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4072,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z938 u20 20),(R u101 (R u71 Z1999 71) 101),Z2906⟩,⟨⟨(R u1 Z389 1),Z4161,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),Z2276,Z3388⟩,⟨Z573,Z1532,Z2468,Z3902⟩,⟨Z761,Z1765,(R u37 Z2716 37),Z3979⟩⟩,⟨⟨⟨Z185,Z4092,Z185,Z185⟩,(R (R u84 Z1018 84) u92 92),Z2055,(R (R (R u122 Z2998 122) u124 124) u126 126)⟩,⟨Z467,(R Z1205 u20 20),Z2342,Z3496⟩,⟨Z626,(R u95 Z1589 95),Z2547,Z3920⟩,⟨Z785,(R (R Z1844 u44 44) u164 164),(R u62 Z2770 62),(R Z4017 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4039,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),(R u101 Z1892 101),Z2815⟩,⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1076,(R u122 Z2155 122),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z497,(R u57 Z1251 57),Z2388,Z3668⟩,⟨Z689,(R u95 Z1641 95),(R (R Z2646 u113 113) u123 123),Z3945⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z901 84),(R u101 Z1937 101),Z2862⟩,⟨⟨(R u71 Z361 71),Z4141,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1126,Z2253,Z3321⟩,⟨Z540,Z1447,Z2430,Z3820⟩,⟨(R u71 Z733 71),Z1734,(R u84 Z2680 84),Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4078,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z947 84),Z2025,Z2910⟩,⟨(R Z410 u137 137),(R u71 Z1174 71),(R Z2299 u173 173),Z3427⟩,⟨(R Z593 u92 92),Z1540,Z2482,Z3906⟩,⟨Z769,Z1791,(R (R Z2748 u113 113) u125 125),Z4002⟩⟩,⟨⟨⟨Z264,Z4096,Z264,Z264⟩,(R (R u84 Z1022 84) u92 92),Z2059,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z473,(R u84 Z1213 84),Z2347,Z3519⟩,⟨Z632,(R u95 Z1594 95),(R (R Z2565 u58 58) u178 178),Z3924⟩,⟨Z791,Z1858,Z2776,(R Z4021 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z843 65),(R u101 Z1899 101),Z2829⟩,⟨⟨(R u71 Z331 71),Z4123,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1106,Z2170,(R (R Z3258 u123 123) u125 125)⟩,⟨Z512,(R u122 Z1333 122),Z2401,Z3691⟩,⟨Z700,(R u37 (R u1 Z1672 1) 37),Z2650,Z3949⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z905 84),(R u101 Z1941 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z365 71),Z4147,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1132 7),Z2260,Z3325⟩,⟨Z546,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2437,Z3854⟩,⟨(R u71 Z742 71),Z1753,(R u84 Z2689 84),Z3968⟩⟩,⟨⟨⟨Z159,Z4084,Z159,Z159⟩,Z958,Z2031,(R u57 Z2925 57)⟩,⟨(R (R Z436 u89 89) u105 105),Z1186,(R (R Z2325 u105 105) u125 125),Z3449⟩,⟨(R Z597 u92 92),(R u95 Z1580 95),Z2486,Z3910⟩,⟨Z774,Z1817,(R u62 Z2758 62),Z4007⟩⟩,⟨⟨⟨Z290,Z4104,Z290,Z290⟩,Z1032,(R u57 Z2074 57),(R u57 Z3123 57)⟩,⟨Z479,(R u84 Z1220 84),Z2356,Z3548⟩,⟨Z644,(R u95 Z1600 95),Z2594,Z3928⟩,⟨Z797,Z1866,Z2791,(R Z4025 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4050,Z35,Z35⟩,Z871,(R u37 Z1907 37),Z2834⟩,⟨⟨(R u7 Z336 7),Z4131,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1112,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3310⟩,⟨Z522,Z1355,Z2409,Z3746⟩,⟨Z704,(R u101 (R u65 Z1698 65) 101),(R u60 Z2658 60),Z3953⟩⟩,⟨⟨⟨Z88,Z4068,Z88,Z88⟩,Z915,(R u37 (R u7 Z1973 7) 37),Z2896⟩,⟨⟨(R u71 Z369 71),Z4153,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1145 7),(R Z2270 u124 124),Z3382⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1527,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3896⟩,⟨(R u71 Z749 71),Z1760,(R u37 Z2703 37),Z3973⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4088,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1003 84),Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z453,Z1198,(R u62 Z2335 62),Z3472⟩,⟨Z605,(R u95 Z1584 95),(R u57 Z2497 57),Z3915⟩,⟨Z778,Z1831,Z2765,Z4011⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4108,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1051,Z2122,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z483,Z1224,Z2368,Z3635⟩,⟨Z652,Z1606,(R (R Z2618 u59 59) u179 179),Z3932⟩,⟨Z801,Z1870,(R Z2800 u126 126),(R Z4029 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z808,(R u101 Z1889 101),Z2810⟩,⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1072 u69 69),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z490,Z1232,Z2383,Z3663⟩,⟨Z683,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2643 u113 113),(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z892 84),(R u101 Z1933 101),Z2856⟩,⟨⟨(R u7 Z343 7),Z4136,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1123,(R (R Z2222 u105 105) u123 123),Z3317⟩,⟨Z531,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2420,Z3756⟩,⟨(R u7 Z720 7),Z1728,Z2676,Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4073,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z940 u20 20),(R u101 (R u71 Z2000 71) 101),Z2907⟩,⟨⟨(R u1 Z396 1),Z4164,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u95 (R u71 Z1169 71) 95),(R u37 Z2278 37),Z3390⟩,⟨Z574,Z1534,Z2473,(R Z3903 u26 26)⟩,⟨Z764,Z1773,(R u101 Z2729 101),(R Z3999 u26 26)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4093,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1019 84),Z2056,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z469,(R u84 Z1209 84),(R u62 Z2343 62),Z3500⟩,⟨Z628,(R u95 Z1590 95),Z2553,Z3921⟩,⟨Z787,Z1852,(R u62 Z2771 62),(R Z4018 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z819 1),(R u101 Z1895 101),Z2817⟩,⟨⟨(R u71 Z327 71),Z4120,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1080,(R u122 Z2160 122),(R u95 Z3246 95)⟩,⟨Z499,(R u57 Z1253 57),Z2389,Z3670⟩,⟨Z695,(R u95 Z1642 95),Z2647,Z3946⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4059,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z902 84),(R u101 Z1938 101),Z2863⟩,⟨⟨(R u71 Z362 71),Z4142,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1127,Z2254,Z3322⟩,⟨Z541,(R (R (R Z1468 u30 30) u31 31) u157 157),Z2432,Z3823⟩,⟨(R u71 Z736 71),Z1735,(R u84 Z2683 84),Z3965⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,(R u84 Z948 84),Z2026,Z2911⟩,⟨(R u65 Z415 65),(R u95 (R u71 Z1175 71) 95),(R u101 Z2304 101),Z3443⟩,⟨Z594,Z1543,Z2483,Z3907⟩,⟨Z770,Z1799,Z2753,Z4003⟩⟩,⟨⟨⟨Z285,Z4101,Z285,Z285⟩,Z1023,Z2061,(R u57 Z3116 57)⟩,⟨Z476,(R u84 Z1215 84),(R u62 Z2348 62),Z3522⟩,⟨Z635,(R u95 Z1595 95),(R (R Z2566 u58 58) u178 178),Z3925⟩,⟨Z794,Z1861,Z2780,(R Z4022 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4045,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),(R u101 Z1901 101),Z2830⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4124,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1108,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3298⟩,⟨Z514,(R u122 Z1334 122),Z2404,Z3696⟩,⟨Z701,(R u37 (R u1 Z1677 1) 37),(R u60 Z2652 60),Z3950⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z906 84),Z1958,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z366 71),Z4148,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),Z2262,Z3327⟩,⟨Z547,(R (R Z1473 u31 31) u157 157),Z2439,Z3866⟩,⟨(R u95 (R u71 Z745 71) 95),Z1754,(R u84 Z2692 84),Z3970⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4085,(R Z164 u20 20),(R Z164 u20 20)⟩,Z969,Z2033,(R u57 Z2926 57)⟩,⟨Z440,Z1191,Z2329,Z3469⟩,⟨(R Z598 u92 92),(R u95 Z1581 95),Z2487,Z3911⟩,⟨Z775,Z1818,Z2760,Z4008⟩⟩,⟨⟨⟨Z293,Z4105,Z293,Z293⟩,(R Z1046 u5 5),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨Z480,(R u84 Z1221 84),Z2359,Z3551⟩,⟨(R Z647 u69 69),(R u95 Z1603 95),Z2613,Z3929⟩,⟨Z798,Z1867,Z2792,(R Z4026 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4051,(R u1 Z38 1),(R u1 Z38 1)⟩,Z883,(R u37 Z1910 37),Z2837⟩,⟨⟨(R u7 Z339 7),Z4132,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1119,(R (R Z2217 u105 105) u123 123),(R (R Z3311 u124 124) u126 126)⟩,⟨Z523,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2411,Z3750⟩,⟨(R u7 Z707 7),Z1712,Z2659,Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4069,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,(R u37 (R u7 Z1974 7) 37),Z2897⟩,⟨⟨(R u71 Z370 71),Z4154,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1148 7),(R Z2272 u124 124),Z3384⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1528,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3897⟩,⟨(R u95 (R u71 Z751 71) 95),Z1761,(R u37 Z2710 37),Z3974⟩⟩,⟨⟨⟨Z182,Z4089,Z182,Z182⟩,(R u84 Z1008 84),Z2051,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z455,Z1202,Z2336,Z3488⟩,⟨Z609,(R u95 Z1585 95),(R u57 Z2499 57),Z3916⟩,⟨Z780,(R (R Z1839 u44 44) u164 164),Z2766,Z4012⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4109,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1054,Z2124,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z484,(R u84 Z1225 84),Z2370,Z3644⟩,⟨(R Z674 u142 142),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3937⟩,⟨Z802,(R u37 Z1873 37),(R Z2804 u126 126),(R Z4030 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,Z809,(R u101 Z1890 101),Z2811⟩,⟨⟨(R u71 Z320 71),Z4116,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1073 u69 69),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z493,(R u57 Z1248 57),Z2385,Z3665⟩,⟨Z685,(R u95 Z1634 95),(R (R Z2644 u113 113) u123 123),Z3943⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z894 84),(R u101 Z1935 101),Z2858⟩,⟨⟨(R u7 Z344 7),Z4139,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1124,Z2250,Z3318⟩,⟨Z535,(R u95 Z1384 95),Z2421,Z3757⟩,⟨(R u7 Z723 7),Z1729,(R u84 Z2677 84),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4074,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z944 84),Z2011,Z2908⟩,⟨(R u1 Z398 1),(R u71 Z1171 71),(R u37 Z2285 37),Z3417⟩,⟨Z576,Z1537,Z2478,(R Z3904 u26 26)⟩,⟨Z765,Z1787,(R u101 Z2736 101),Z4000⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4094,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R u84 Z1020 84) u92 92),Z2057,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z470,Z1210,(R u62 Z2345 62),Z3501⟩,⟨Z629,(R u95 Z1591 95),(R (R Z2562 u58 58) u178 178),Z3922⟩,⟨Z788,Z1854,Z2772,(R Z4019 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z823 1),(R u101 Z1896 101),Z2821⟩,⟨⟨(R u71 Z328 71),Z4121,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1083,Z2161,(R u95 Z3247 95)⟩,⟨Z503,(R u57 Z1254 57),Z2392,Z3689⟩,⟨Z696,(R Z1658 u92 92),Z2648,Z3947⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z903 84),(R u101 Z1939 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z363 71),Z4143,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1128,Z2256,Z3323⟩,⟨Z544,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2434,Z3824⟩,⟨(R u95 (R u71 Z739 71) 95),Z1749,Z2685,Z3966⟩⟩,⟨⟨⟨Z152,Z4080,Z152,Z152⟩,(R u84 Z950 84),Z2028,(R u57 Z2923 57)⟩,⟨(R u65 Z418 65),Z1182,(R u101 Z2311 101),Z3445⟩,⟨(R Z595 u92 92),(R Z1550 u126 126),Z2484,Z3908⟩,⟨Z771,Z1813,Z2754,Z4004⟩⟩,⟨⟨⟨Z287,Z4102,Z287,Z287⟩,Z1025,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨Z477,Z1217,(R u62 Z2349 62),Z3524⟩,⟨Z637,(R u95 Z1597 95),(R (R Z2567 u58 58) u178 178),Z3926⟩,⟨Z795,Z1864,Z2783,(R Z4023 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4046,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z859 u89 89) u113 113),(R u101 (R Z1904 u69 69) 101),Z2832⟩,⟨⟨Z334,Z4125,Z334,Z334⟩,Z1109,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3299⟩,⟨Z519,(R (R Z1335 u89 89) u92 92),Z2406,Z3701⟩,⟨Z702,(R u37 (R u1 Z1678 1) 37),Z2653,Z3951⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,(R u37 (R u7 Z1962 7) 37),Z2894⟩,⟨⟨(R u71 Z367 71),Z4149,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1139 7),Z2264,Z3328⟩,⟨Z551,(R u95 Z1487 95),Z2444,Z3868⟩,⟨(R u71 Z746 71),Z1758,(R Z2694 u124 124),Z3971⟩⟩,⟨⟨⟨Z178,Z4086,Z178,Z178⟩,(R u84 Z997 84),Z2034,(R u57 Z2927 57)⟩,⟨Z444,Z1196,Z2330,Z3470⟩,⟨Z599,(R u95 Z1582 95),(R u57 Z2490 57),Z3913⟩,⟨Z776,Z1819,(R u62 Z2762 62),Z4009⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4106,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1049 u5 5),Z2086,(R u62 Z3166 62)⟩,⟨Z481,Z1222,Z2362,Z3613⟩,⟨(R Z649 u69 69),(R u95 Z1604 95),(R (R Z2615 u59 59) u179 179),Z3930⟩,⟨Z799,Z1868,Z2795,(R Z4027 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z885 u20 20) u26 26),(R u37 Z1911 37),Z2839⟩,⟨⟨(R u7 Z340 7),Z4133,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1120,(R Z2218 u105 105),(R (R Z3312 u124 124) u126 126)⟩,⟨Z525,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2414,Z3752⟩,⟨(R u7 Z710 7),Z1724,(R u60 Z2661 60),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4070,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z932,(R u101 (R u71 Z1988 71) 101),Z2901⟩,⟨⟨Z386,Z4157,Z386,Z386⟩,(R u95 (R u71 Z1163 71) 95),(R Z2273 u124 124),Z3385⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1529,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3898⟩,⟨Z758,Z1762,(R u37 Z2712 37),Z3975⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4090,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1009 84),Z2053,(R u122 (R u121 Z2981 121) 122)⟩,⟨Z458,(R Z1203 u20 20),(R u62 Z2339 62),Z3491⟩,⟨(R Z621 u5 5),(R u95 Z1586 95),(R u57 Z2503 57),Z3918⟩,⟨Z782,(R (R Z1842 u44 44) u164 164),(R u62 Z2767 62),Z4013⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4110,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1056,Z2126,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z485,(R u84 Z1226 84),Z2373,Z3645⟩,⟨(R (R Z675 u30 30) u142 142),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2639,Z3938⟩,⟨Z803,(R u37 Z1879 37),Z2806,(R Z4033 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483662 ok2483662)
