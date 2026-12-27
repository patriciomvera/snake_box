import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228185172) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 140200551866527) (lf 68726792233005)) (node (node (lf 95118293082253) (lf 105564659515436) (lf 95118293082253) (lf 95118293082253)) (lf 1333091880732508196) (lf 128107668906181) (lf 3162371)) (node (node (lf 117110136316053) (lf 2080835) (lf 117110136316053) (lf 117110136316053)) (lf 35737416622125) (lf 48934106603545) (lf 3195179)) (node (lf 12550643867) (lf 106115288604825) (lf 6778806307) (lf 3309923))) (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 24741763391493) (lf 106115691389089) (lf 202317522370608)) (node (node (lf 1433735) (lf 1474639) (lf 1433735) (lf 1433735)) (lf 32438747504683) (lf 5167947789) (lf 3178761)) (node (node (lf 84023517438318590189256710) (lf 2080847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 123709622493385) (lf 3440955)) (node (lf 8117414157133615939732) (lf 104466222637210) (lf 61029808136231) (lf 3375473))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 125906229469349) (lf 55531042021381) (lf 2072805)) (node (node (lf 11879456905) (lf 125356540198966) (lf 11879456905) (lf 11879456905)) (lf 11068532859376786292772) (lf 5839151123) (lf 3211543)) (node (node (lf 13745439023113) (lf 2080992) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 68725718556701) (lf 3342663)) (node (lf 14966595743) (lf 106115557073053) (lf 136904835915945) (lf 3539321))) (node (node (node (lf 79791760605864921497911300) (lf 12080971816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707747) (lf 126457260597382) (lf 8389615675)) (node (node (lf 46730922074131) (lf 109964048269376) (lf 46730922074131) (lf 46730922074131)) (lf 4228243499) (lf 1761367) (lf 3178785)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 140202833862871) (lf 3424597)) (node (lf 10625612834976808796176) (lf 34638576148511) (lf 1941613) (lf 11275395112)))) (node (node (node (node (lf 9518817198302440767492) (lf 1835143) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6644080675) (lf 9371810785588751483038) (lf 7449960551)) (node (node (lf 253969) (lf 116559775957036) (lf 253969) (lf 253969)) (lf 1333091880732491784) (lf 8560262138234951729288) (lf 3227907)) (node (node (lf 117110136283269) (lf 15034024008) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605737) (lf 66526426865737) (lf 3391789)) (node (lf 1286173) (lf 9150418326558640242840) (lf 106993846205060452603936802) (lf 3457381))) (node (node (node (lf 4630814725) (lf 102264782405656) (lf 4630814725) (lf 4630814725)) (lf 10773096719422698307588) (lf 869299194305118368) (lf 202317387923504)) (node (node (lf 2214731789) (lf 15302295652) (lf 2214731789) (lf 2214731789)) (lf 10994736874783114616866) (lf 663631) (lf 3178765)) (node (node (lf 118207768879251) (lf 136353669906516) (lf 118207768879251) (lf 118207768879251)) (lf 797232803100295312) (lf 136904298930377) (lf 3326271)) (node (lf 2214846491) (lf 106115557187765) (lf 1612349146650951718) (lf 3482023))) (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 125906229436549) (lf 117111478853765) (lf 1876149)) (node (node (lf 14027202705) (lf 105565599039546) (lf 14027202705) (lf 14027202705)) (lf 103915728511147) (lf 51132995624981) (lf 3408153)) (node (node (lf 10330320810210796666888) (lf 136354877866086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149973036711958) (lf 15101305045) (lf 3162443)) (node (lf 12819095703) (lf 139100905971885) (lf 128108474212521) (lf 3391869))) (node (node (node (lf 110512261111941) (lf 11274838056) (lf 110512261111941) (lf 110512261111941)) (lf 127005875314855) (lf 40136939708425) (lf 1711436586065690716)) (node (node (lf 46730922074117) (lf 125357211287616) (lf 46730922074117) (lf 46730922074117)) (lf 11879702699) (lf 12617996333166656897046) (lf 3359011)) (node (lf 7969822190145161576584) (lf 106115288719529) (lf 17114587295) (lf 3359063)) (node (lf 106113677910169) (lf 106115691405487) (lf 68726792478821) (lf 1474695)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 175926223028272) (lf 13503516619794991923246)) (node (node (lf 385055) (lf 136350985551916) (lf 385055) (lf 385055)) (lf 97318121824393) (lf 876621) (lf 3326211)) (node (node (lf 30238247673875) (lf 17047289928) (lf 30238247673875) (lf 30238247673875)) (lf 4362477613) (lf 123709622509781) (lf 3359031)) (node (lf 51129505521685) (lf 11584834533905444192282) (lf 59930162274341) (lf 3408231))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (lf 99517145063587) (lf 565315) (lf 811091)) (node (node (lf 3288473609) (lf 2080948) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 1712209) (lf 3162383)) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 9150562459341049888920) (lf 3440961)) (node (lf 2080595991) (lf 103916399665325) (lf 130857454854342) (lf 3539315))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (lf 25841275035683) (lf 125358554259588) (lf 3080313)) (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486540) (lf 12544200349672429731908) (lf 3522841)) (node (node (lf 10330573015638421438472) (lf 17047683192) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 105015777091735) (lf 123709890928797) (lf 3293515)) (node (lf 18144022470681) (lf 9298010295745849426076) (lf 1049465172316979368) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 15033761832) (lf 110512261243017) (lf 110512261243017)) (lf 127005875364007) (lf 48933703852041) (lf 208915598770268)) (node (node (lf 117108257235091) (lf 13422362691) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 122060287959238) (lf 3326245)) (node (lf 32437539397651) (lf 136901614297257) (lf 1013431976714764496) (lf 3178845)) (node (lf 106113677893785) (lf 106115691372703) (lf 7315693645) (lf 12483354682)))) (node (node (node (node (lf 1089541) (lf 16912539772) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 175926222913568) (lf 7449976913)) (node (node (lf 1187975) (lf 12483723322) (lf 1187975) (lf 1187975)) (lf 8560118005452542083208) (lf 6241787981) (lf 3482023)) (node (node (lf 47832447000599) (lf 15301640271) (lf 47832447000599) (lf 47832447000599)) (lf 4362477585) (lf 123709622509721) (lf 3506487)) (node (lf 88521223348365) (lf 11585104749883086422042) (lf 1603340847750348836) (lf 3244399))) (node (node (node (lf 13221666949) (lf 136349643374616) (lf 13221666949) (lf 13221666949)) (lf 99517413531813) (lf 1613893) (lf 2072825)) (node (node (lf 9731940489) (lf 109963377180726) (lf 9731940489) (lf 9731940489)) (lf 1417261) (lf 123709085524113) (lf 3293455)) (node (node (lf 7896026205551489900678) (lf 15302656100) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416622757) (lf 14899970202) (lf 3178821)) (node (lf 6375596055) (lf 139100906021037) (lf 130857387475110) (lf 3424633))) (node (node (node (lf 40134926016521) (lf 136349911810076) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137507) (lf 98531217785703672605851654) (lf 25233924184)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 12544200349672429617172) (lf 3326235)) (node (lf 119307280507029) (lf 104465954168982) (lf 1576312102153994270) (lf 3244369)) (node (lf 35736342732825) (lf 35738356244511) (lf 7449960547) (lf 10201653272))) (node (node (node (lf 24740957888517) (lf 17047027752) (lf 24740957888517) (lf 24740957888517)) (lf 8486322024707295297670) (lf 119310502125705) (lf 17114710206)) (node (node (lf 99516339658901) (lf 15301640259) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 122060220711062) (lf 3424553)) (node (lf 102815008792731) (lf 136902151184565) (lf 1013431976446263456) (lf 3277151)) (node (lf 123708011454621) (lf 105015911309487) (lf 7315497005) (lf 13422362631))))) (node (node (node (node (node (lf 286727) (lf 14362001415) (lf 286727) (lf 286727)) (lf 1335331) (lf 140200551833775) (lf 16913375460)) (node (node (lf 95118293049477) (lf 11543273516) (lf 95118293049477) (lf 95118293049477)) (lf 10920688686960707141640) (lf 128107668971721) (lf 3187075)) (node (node (lf 99516339626117) (lf 13422420040) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622121) (lf 66526426882121) (lf 3260715)) (node (lf 12550660251) (lf 136902151184553) (lf 7181492323) (lf 3375461))) (node (node (node (lf 2483134469) (lf 94568200896536) (lf 2483134469) (lf 2483134469)) (lf 55528357437477) (lf 106115557105825) (lf 1657385143260282928)) (node (node (lf 1433759) (lf 14228553812) (lf 1433759) (lf 1433759)) (lf 32438613270563) (lf 7315628109) (lf 3211529)) (node (node (lf 84023517546408279781031942) (lf 117661971955796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318390276241) (lf 136904298930389) (lf 3522875)) (node (lf 8117414157133615939724) (lf 855787295844155546) (lf 1612349146651181126) (lf 3408241))) (node (node (node (lf 188423) (lf 12080873500) (lf 188423) (lf 188423)) (lf 125905424130181) (lf 97926090784102505085681668) (lf 2072789)) (node (node (lf 14026940553) (lf 136351656640566) (lf 14026940553) (lf 14026940553)) (lf 11068532859376786292748) (lf 1744981) (lf 3227927)) (node (node (lf 18143619768329) (lf 136354743648356) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 68725718491165) (lf 3408201)) (node (lf 10671579287) (lf 139101174472877) (lf 128108608430249) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 100066832859176) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 126458200121478) (lf 8255266875)) (node (node (lf 46731190509587) (lf 116561118134336) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 48934106488855) (lf 3211553)) (node (lf 7969714099905612644488) (lf 101717107974313) (lf 123710025162911) (lf 3473749)) (node (lf 10625612834976808763408) (lf 11732417495893935505438) (lf 7315742821) (lf 11543085063)))) (node (node (node (node (lf 1106053) (lf 15301640199) (lf 1106053) (lf 1106053)) (lf 2886000675) (lf 9371810785588483047582) (lf 7449960495)) (node (node (lf 385041) (lf 117659287601196) (lf 385041) (lf 385041)) (lf 97318121824421) (lf 8560262142083443769480) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 125357748158536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 26941055115281) (lf 48933972287513) (lf 3440941)) (node (lf 18143888236557) (lf 9150449853405433495704) (lf 1876069) (lf 3506533))) (node (node (node (lf 78582687194285503361908741) (lf 105563317338136) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10773348921001831055364) (lf 869299194305052832) (lf 1007715)) (node (node (lf 3288473613) (lf 15436513382) (lf 3288473613) (lf 3288473613)) (lf 10994736881380318601250) (lf 647239) (lf 3195149)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 864788446912544912) (lf 123709622395033) (lf 3350935)) (node (lf 2214846487) (lf 106115557187757) (lf 131407277777095) (lf 3359091))) (node (node (node (lf 1237127) (lf 10469531676) (lf 1237127) (lf 1237127)) (lf 8412490009117514285188) (lf 125907571875973) (lf 1745077)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390243469) (lf 46734814781461) (lf 3424537)) (node (node (lf 10330573015638421454868) (lf 138553901154406) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1396146124410372118) (lf 16980386013) (lf 3195211)) (node (lf 14966579351) (lf 139100905971869) (lf 136904835670185) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 100617059360931) (lf 44535120453641) (lf 208915598884972)) (node (node (lf 46731190509573) (lf 136352327729216) (lf 46731190509573) (lf 46731190509573)) (lf 11879702695) (lf 12617969311018801217558) (lf 3178789)) (node (lf 7969822190145161560200) (lf 106115288719513) (lf 123710025212113) (lf 3408215)) (node (lf 123705863954585) (lf 106115691405471) (lf 59930565189677) (lf 12214255623)))) (node (node (node (node (lf 1335431) (lf 16643981319) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 175926223028256) (lf 140203773452463)) (node (node (lf 647199) (lf 138550008840236) (lf 647199) (lf 647199)) (lf 97318121808009) (lf 876623) (lf 3350935)) (node (node (lf 47830433718291) (lf 14227767375) (lf 47830433718291) (lf 47830433718291)) (lf 35737416572945) (lf 119311441764505) (lf 3408183)) (node (lf 51129237020685) (lf 11585104751532957909034) (lf 1603340847750594628) (lf 3457383))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (lf 125905424130211) (lf 581699) (lf 811059)) (node (node (lf 5435957257) (lf 102266795671606) (lf 5435957257) (lf 5435957257)) (lf 95669055742114) (lf 5436448841) (lf 3211535)) (node (node (lf 118209782210711) (lf 136353804124246) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 1827037) (lf 3473729)) (node (lf 4228112411) (lf 103916399665309) (lf 130857454854310) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 117658213859356) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546787) (lf 1630279) (lf 25233924184)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 8707709974640019669132) (lf 12544200349672429731860) (lf 3195163)) (node (node (lf 88520954929301) (lf 17047715964) (lf 88520954929301) (lf 88520954929301)) (lf 105015642742935) (lf 139103322218653) (lf 3342667)) (node (lf 35736342749213) (lf 1564735) (lf 1117020815994978472) (lf 3539325))) (node (node (node (lf 7379454313395251101828) (lf 125355600674856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6715398561535624495238) (lf 12101460473106039095364) (lf 139104060407996)) (node (node (lf 99516339626131) (lf 14227767363) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 122060287959190) (lf 3309863)) (node (lf 1270031589472165906) (lf 136901614297241) (lf 8302034753247350751392) (lf 3277149)) (node (lf 123705863938201) (lf 140200686117047) (lf 7315693613) (lf 12885426183)))) (node (node (node (node (lf 872488965) (lf 2080775) (lf 872488965) (lf 872488965)) (lf 24741763391523) (lf 106115691421881) (lf 7449976881)) (node (node (lf 1302673) (lf 12886376512) (lf 1302673) (lf 1302673)) (lf 8560118009301034123400) (lf 5436448781) (lf 3490053)) (node (node (lf 30238650327059) (lf 15435874383) (lf 30238650327059) (lf 30238650327059)) (lf 97318524526761) (lf 136903762043081) (lf 3522871)) (node (lf 121506572181645) (lf 94905178124557991190806554) (lf 1062977070777794724) (lf 3285391))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 95119098552453) (lf 55531042054213) (lf 2040037)) (node (node (lf 11879456909) (lf 116560447045686) (lf 11879456909) (lf 11879456909)) (lf 59926672416811) (lf 14027391120) (lf 3326223)) (node (node (lf 7896026205551422750854) (lf 15436873830) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416622741) (lf 1810525) (lf 3227973)) (node (lf 6375858207) (lf 106115557138605) (lf 128108608659657) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 138548935098396) (lf 40134926082057) (lf 40134926082057)) (lf 56628540203047) (lf 98531217821735768159698950) (lf 16712016057)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 121510599237829) (lf 3391773)) (node (lf 88520954929289) (lf 101167352037526) (lf 15101321431) (lf 3342673)) (node (lf 35736342732817) (lf 35738356211759) (lf 8255299691) (lf 10469212167))) (node (node (node (lf 9887797112474236461060) (lf 12081004588) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1384489) (lf 119311039013061) (lf 17114579134)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 1777753) (lf 3457321)) (node (lf 10671595675) (lf 101716973658265) (lf 1013430876934635680) (lf 3318163)) (node (lf 106113677861009) (lf 105015911309471) (lf 68726792429645) (lf 13422878792))))) (node (node (node (node (node (lf 286739) (lf 14362402902) (lf 286739) (lf 286739)) (lf 2617548835) (lf 140200551833759) (lf 15906668716)) (node (node (lf 94568470126724) (lf 109962706092076) (lf 94568470126724) (lf 94568470126724)) (lf 1333088032240467976) (lf 7969930299079227113608) (lf 3195139)) (node (node (lf 117108525670533) (lf 116561655005256) (lf 117108525670533) (lf 117108525670533)) (lf 3288719401) (lf 48934106505241) (lf 3309867)) (node (lf 12550627475) (lf 136902151184537) (lf 6913024035) (lf 3391845))) (node (node (node (lf 2483200005) (lf 12080840728) (lf 2483200005) (lf 2483200005)) (lf 55528088969221) (lf 7121298999747529801888) (lf 1657385143260282928)) (node (node (lf 95668115996806) (lf 14362771542) (lf 95668115996806) (lf 95668115996806)) (lf 58827831877675) (lf 6241755149) (lf 3227913)) (node (node (lf 87421443301523) (lf 15034122324) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766673) (lf 123709622493337) (lf 3211583)) (node (lf 8117414157133615890572) (lf 103366643761306) (lf 1612349146651181094) (lf 3441009))) (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 99517413499013) (lf 97926681079912863791333380) (lf 2072757)) (node (node (lf 11879587985) (lf 138550679928886) (lf 11879587985) (lf 11879587985)) (lf 11068532857727317475340) (lf 48933972369477) (lf 3277079)) (node (node (lf 18143619751945) (lf 138553766936676) (lf 18143619751945) (lf 18143619751945)) (lf 34638307581975) (lf 1567303803253391388) (lf 3457353)) (node (lf 12819095707) (lf 139101174472861) (lf 136904835899593) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 102265856147496) (lf 92919001325701) (lf 92919001325701)) (lf 100617059377319) (lf 1646665) (lf 2072701)) (node (node (lf 15944596496389) (lf 117660629778496) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 47834326425623) (lf 3244321)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 140202833862815) (lf 3490133)) (node (lf 106113677910173) (lf 11732412989545260630046) (lf 8389501035) (lf 11543830572)))) (node (node (node (node (lf 1204357) (lf 15301927012) (lf 1204357) (lf 1204357)) (lf 6644129827) (lf 1581121) (lf 7449927727)) (node (node (lf 647185) (lf 15033794604) (lf 647185) (lf 647185)) (lf 92919941079177) (lf 8560262142083443753096) (lf 3285391)) (node (node (lf 7822230220957683957892) (lf 136352864600136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288703017) (lf 66526426865689) (lf 3457325)) (node (lf 51129505521691) (lf 9150449853405299277976) (lf 59930162520101) (lf 3539301))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (lf 10773348923200854310916) (lf 869299194036617376) (lf 1007699)) (node (node (lf 5435957261) (lf 16644472952) (lf 5435957261) (lf 5435957261)) (lf 96218878664867) (lf 778319) (lf 3244301)) (node (node (lf 118208171548823) (lf 17047388244) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 136904298930329) (lf 3375425)) (node (lf 4228128799) (lf 106115557187741) (lf 131407277777063) (lf 3391859))) (node (node (node (lf 1368199) (lf 109961632350236) (lf 1368199) (lf 1368199)) (lf 8412526040113556504708) (lf 125358554284229) (lf 2039929)) (node (node (lf 1204243) (lf 109963645616186) (lf 1204243) (lf 1204243)) (lf 6936768500368374268044) (lf 51133264076869) (lf 3473689)) (node (node (lf 10330573011789929414664) (lf 17047535718) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1396149973036613654) (lf 15101304989) (lf 3244363)) (node (lf 14966841503) (lf 139100905906333) (lf 1117020816129425608) (lf 3441021))) (node (node (node (lf 110511187435657) (lf 116559507521576) (lf 110511187435657) (lf 110511187435657)) (lf 127005338427555) (lf 48933166964745) (lf 208915598884956)) (node (node (lf 86321931657363) (lf 138551351017536) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 12617996333166656798742) (lf 3227941)) (node (lf 1269787) (lf 136902151184567) (lf 123710025179345) (lf 3490135)) (node (lf 123708011454623) (lf 140200686117051) (lf 68726792478765) (lf 12214919222)))) (node (node (node (node (lf 1335443) (lf 16644104312) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 1441187619047604256) (lf 16040902830)) (node (node (lf 647215) (lf 17047060524) (lf 647215) (lf 647215)) (lf 6789194545579406164104) (lf 1486246156383649858) (lf 3416479)) (node (node (lf 30238650343447) (lf 14362001487) (lf 30238650343447) (lf 30238650343447)) (lf 4362477609) (lf 123709622509769) (lf 3424567)) (node (lf 10478164982626875818004) (lf 11585104751532957909018) (lf 1603340847750594596) (lf 3359083))) (node (node (node (lf 13221601413) (lf 15033630744) (lf 13221601413) (lf 13221601413)) (lf 99517413499043) (lf 680003) (lf 679987)) (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (lf 102266259734699) (lf 5436416017) (lf 3244303)) (node (node (lf 6715326495144419672198) (lf 138552827412566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840787) (lf 1810587) (lf 3522881)) (node (lf 6375596059) (lf 139100906021045) (lf 127558852591782) (lf 3375481))) (node (node (node (lf 40134925950981) (lf 15033663516) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 56630687899719) (lf 25233924184)) (node (node (lf 82814444134824463330082835) (lf 15033909306) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488437388) (lf 12544182333624451366932) (lf 3244315)) (node (lf 84122774184073) (lf 855785096552431766) (lf 1826911) (lf 3178833)) (node (lf 35736342749209) (lf 35738356244535) (lf 7449976939) (lf 3383707))) (node (node (node (lf 7379454317793297612932) (lf 136350717116456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8486285992611741450374) (lf 12101460469257547055112) (lf 140203773386943)) (node (node (lf 117110136283283) (lf 14362001475) (lf 117110136283283) (lf 117110136283283)) (lf 16040452267) (lf 118761685827734) (lf 3326247)) (node (lf 1270046982769172498) (lf 106115288703145) (lf 1013431976714764448) (lf 3162463)) (node (lf 106113677893777) (lf 140200686117039) (lf 8389501005) (lf 12886007872)))) (node (node (node (node (lf 1409359877) (lf 2080903) (lf 1409359877) (lf 1409359877)) (lf 55528088969251) (lf 106115691421873) (lf 7315529777)) (node (node (lf 1433745) (lf 1474627) (lf 1433745) (lf 1433745)) (lf 8560118009301034107016) (lf 6241755205) (lf 3514795)) (node (node (lf 47832446984211) (lf 16643981391) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 119311441666201) (lf 3359035)) (node (lf 121508719730837) (lf 105015911211163) (lf 1892455) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 17046896664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692598437) (lf 46734143692805) (lf 2040021)) (node (node (lf 14026940557) (lf 117659958689846) (lf 14026940557) (lf 14026940557)) (lf 59926403964965) (lf 5839167571) (lf 3358995)) (node (node (lf 1253401) (lf 16644833400) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 68725718556749) (lf 3211591)) (node (lf 10805829783) (lf 106115557138589) (lf 128108608659625) (lf 3473785))) (node (node (node (lf 79790579942186610048679940) (lf 17046929436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811120685952352403462) (lf 127008023060679) (lf 136904768684216)) (node (node (lf 84672462880915) (lf 17047175226) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 121510330671253) (lf 3440925)) (node (lf 119307817394327) (lf 855785096552431766) (lf 17114603743) (lf 3375445)) (node (lf 35736342700049) (lf 35738356211743) (lf 7181459499) (lf 10470088732))) (node (node (node (lf 9887797121270329483268) (lf 100067101294636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786663461) (lf 128107132035269) (lf 140203706269886)) (node (node (lf 99516071190661) (lf 16643981379) (lf 99516071190661) (lf 99516071190661)) (lf 1450033) (lf 48934106603593) (lf 3506473)) (node (lf 102814874558611) (lf 136901614280873) (lf 6913040483) (lf 3342687)) (node (lf 123705863905425) (lf 140200551866551) (lf 68726792429613) (lf 1105999))))) (node (node (node (node (node (lf 548899) (lf 1835015) (lf 548899) (lf 548899)) (lf 2885984291) (lf 7084410014100092207262) (lf 1957999)) (node (node (lf 139271) (lf 11543371820) (lf 139271) (lf 139271)) (lf 1333091880732508168) (lf 8560226109437932765320) (lf 3219847)) (node (node (lf 117110136348821) (lf 117661166649416) (lf 117110136348821) (lf 117110136348821)) (lf 4362477615) (lf 66526426882073) (lf 3375405)) (node (lf 837756402579759250) (lf 136901614182553) (lf 7181459491) (lf 3424613))) (node (node (node (lf 4630683653) (lf 100065759117336) (lf 4630683653) (lf 4630683653)) (lf 55528357404677) (lf 869299194305118384) (lf 202317522141232)) (node (node (lf 1187857) (lf 1835188) (lf 1187857) (lf 1187857)) (lf 32438747488291) (lf 7315496973) (lf 3326217)) (node (node (lf 100615582834835) (lf 125358553464916) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 119311307448473) (lf 3277119)) (node (lf 1302559) (lf 104466155389082) (lf 1612345298024710182) (lf 3457393))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (lf 125906229502117) (lf 125908377215173) (lf 1876181)) (node (node (lf 14027071633) (lf 17047142454) (lf 14027071633) (lf 14027071633)) (lf 11068532859376786243596) (lf 51132995625029) (lf 3326231)) (node (node (lf 48930482233353) (lf 17047519332) (lf 48930482233353) (lf 48930482233353)) (lf 1396149973036711974) (lf 1567320846287601692) (lf 3490121)) (node (lf 14966579355) (lf 103915996946589) (lf 136904835899561) (lf 3375485))) (node (node (node (lf 110511187370117) (lf 105564391079976) (lf 110511187370117) (lf 110511187370117)) (lf 127005338443943) (lf 44535120453701) (lf 68727732019293)) (node (node (lf 46731190542357) (lf 15033958464) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 12617996333166656897094) (lf 3277089)) (node (lf 7969822186296669536392) (lf 136901614297269) (lf 17114587351) (lf 3539285)) (node (lf 123705863954589) (lf 106115691405495) (lf 7315742765) (lf 1474567)))) (node (node (node (node (lf 1335429) (lf 15435874311) (lf 1335429) (lf 1335429)) (lf 87650737709102135901454371) (lf 35738356162593) (lf 61030076833839)) (node (node (lf 253959) (lf 125355869110316) (lf 253959) (lf 253959)) (lf 128104447402149) (lf 647245) (lf 3293443)) (node (node (lf 1237015) (lf 138551887888456) (lf 1237015) (lf 1237015)) (lf 35737416605713) (lf 66526426767385) (lf 3522861)) (node (lf 51129237069845) (lf 1531963) (lf 55531981545509) (lf 3359079))) (node (node (node (lf 11074084997) (lf 109961363914776) (lf 11074084997) (lf 11074084997)) (lf 95119098552483) (lf 869298094524989600) (lf 1007667)) (node (node (lf 2214731785) (lf 16912908412) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 909391) (lf 3326221)) (node (node (lf 118209782161559) (lf 15034138710) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 136903761928345) (lf 3408193)) (node (lf 6375612447) (lf 139101174472891) (lf 128108608413863) (lf 3424627))) (node (node (node (lf 1630343) (lf 10469629980) (lf 1630343) (lf 1630343)) (lf 1368103) (lf 125357748953220) (lf 25233924184)) (node (node (lf 1543675923) (lf 12482895930) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 51132995510293) (lf 3490073)) (node (node (lf 10330573015638421454856) (lf 138555109113976) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437260579116744491030) (lf 16980353181) (lf 3260747)) (node (lf 1318945) (lf 9298023808194401632412) (lf 1117020816129425576) (lf 3473789))) (node (node (node (lf 110512261177481) (lf 117659019165736) (lf 110512261177481) (lf 110512261177481)) (lf 127005875298467) (lf 44535120437257) (lf 1711436586065690716)) (node (node (lf 99516071190675) (lf 17047224384) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 119311441649815) (lf 3309861)) (node (lf 32437673631771) (lf 101717107875993) (lf 123709890961617) (lf 3539287)) (node (lf 88521223381137) (lf 106115691372719) (lf 8389501029) (lf 12482723847)))) (node (node (node (node (lf 89070240841860) (lf 16912449543) (lf 89070240841860) (lf 89070240841860)) (lf 93469629776035) (lf 1441187619047604256) (lf 17047609518)) (node (node (lf 9961593105864873607174) (lf 12215287862) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123428) (lf 5436448837) (lf 3449251)) (node (node (lf 47830836387863) (lf 1835087) (lf 47830836387863) (lf 47830836387863)) (lf 3288670225) (lf 136904298930391) (lf 3473719)) (node (lf 10478164982626875768844) (lf 11585104751532957843482) (lf 1603336999258325028) (lf 3211631))) (node (node (node (lf 11074183301) (lf 125354526933016) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 811075) (lf 1666398938913718322)) (node (node (lf 5436088337) (lf 12214362166) (lf 5436088337) (lf 5436088337)) (lf 102266259726498) (lf 12396576851988690042896) (lf 3260687)) (node (node (lf 7895918115861830975622) (lf 17047404630) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973625493) (lf 1826971) (lf 3547567)) (node (lf 4228112407) (lf 103916399599773) (lf 1071984270166769830) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 125354795368476) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 98530627489893313900199942) (lf 25233924184)) (node (node (lf 10134659219) (lf 125356808634426) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 12544200348022960848916) (lf 3277083)) (node (lf 101715094462613) (lf 104465954168998) (lf 192420910841886) (lf 3211601)) (node (lf 18143888220177) (lf 35738356244527) (lf 7315742763) (lf 10200743943))) (node (node (node (lf 24740957921293) (lf 138549740404776) (lf 24740957921293) (lf 24740957921293)) (lf 8486322024707362447494) (lf 12101460473106039078920) (lf 17114710238)) (node (node (lf 86321931657349) (lf 1835075) (lf 86321931657349) (lf 86321931657349)) (lf 12819226791) (lf 999917878962077846) (lf 3408169)) (node (lf 87421711769747) (lf 106115288703129) (lf 1013431976714698912) (lf 3211615)) (node (lf 123705863938193) (lf 140200686117023) (lf 8389500973) (lf 1105987)))) (node (node (node (node (lf 2483101701) (lf 85772107743256) (lf 2483101701) (lf 2483101701)) (lf 55528357404707) (lf 106115691421857) (lf 202317522370640)) (node (node (lf 1302663) (lf 13423247432) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 7315497029) (lf 3547567)) (node (node (lf 47832447049751) (lf 16912449615) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 136903762043033) (lf 3391803)) (node (lf 6936696433977169445004) (lf 104466222637226) (lf 61029808365639) (lf 3342703))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 99517145063557) (lf 55531042086981) (lf 2039989)) (node (node (lf 10805715081) (lf 15033876534) (lf 10805715081) (lf 10805715081)) (lf 11068262641749675245580) (lf 5704933395) (lf 3522835)) (node (node (lf 18143619768341) (lf 16913268860) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 51132995575837) (lf 3227975)) (node (lf 12819112095) (lf 139101174472885) (lf 136904835915977) (lf 3506553))) (node (node (node (lf 79791760533807327459983364) (lf 94569274638376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96218610196643) (lf 117661167575174) (lf 8389615723)) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 990910679573102740) (lf 3522845)) (node (lf 119309428007061) (lf 104465886920854) (lf 15101321375) (lf 3391829)) (node (lf 10625473221738958618640) (lf 34638576148527) (lf 109412288176133265261609002) (lf 11274616839))) (node (node (node (lf 95117487743109) (lf 102266124582956) (lf 95117487743109) (lf 95117487743109)) (lf 26940786663433) (lf 114912455598217) (lf 140203706269886)) (node (node (lf 117108257235077) (lf 16912449603) (lf 117108257235077) (lf 117108257235077)) (lf 26941189365801) (lf 66526426882133) (lf 3522857)) (node (lf 10537361555) (lf 136901614280857) (lf 7181475939) (lf 3514795)) (node (lf 123708011454617) (lf 140200551866543) (lf 59930162339885) (lf 14227767303))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x255627486350691 0x255e12d860d0b49 0x2566118823f002d 0x256e1e081f90855) (w 0x1eda4aec7110691 0x25863e4895f8f96 0x259633589638ca2 0x19aa4b3c11f0691)) (q (w 0x1ecc3a649698cc2 0x25ae00484950d12 0x1cd24b6c7cb0ebd 0x1ea43c4496f8d3e) (w 0x1a26345868892e3 0x1f14359468b8012 0x25ce00480970d0a 0x65403c817102de))) (q (q (w 0x1eec3984975832e 0x25e620989778f72 0x92e00680150495 0x1e3a388c7d50e21) (w 0x25f63c1897b8faa 0x88c12b85950b4a 0xdd4213497f8afa 0x260e38887b49303)) (q (w 0x1cbc4c2c7cb0f91 0xb4410982b6930f 0x1a743b2421385aa 0x1a7621c84d485a3) (w 0x2924c4c69f0f81 0x1ac417498b83ea 0x7a40fd80a4931b 0x25c34986ba931f)))) (q (q (q (w 0xb5235dc7410d27 0x14ec33449918102 0x1694319834a9327 0x1ac43e186a0932b) (w 0x18da350c09700c2 0x150433647ab8f56 0x266627f8906932f 0x1b224cdc7d50f8d)) (q (w 0x141c483499d8f96 0x268612b85a4933f 0x106238ac7bb0e29 0x25ec3da49a383b2) (w 0x16ca4d3c5a5134b 0x1eec3dc49a98b7a 0x1c6e34f871a9357 0x1e8a4d6c12706b1))) (q (q (w 0x261c20c49af930a 0xd6c0e481369363 0x1f143a549b386ae 0x26d604b84950d66) (w 0xa623d0c7d50f41 0x26de2e4837b0482 0x26e6297851d1265 0xdfe1bf837b10e9)) (q (w 0x26ee322864b1255 0x26f61bb837b10cd 0x1c0e36b879b0e05 0x1e1a4dfc7f1002d) (w 0x1fec4ac47878f76 0x270640080a492b3 0x24f24e1c4ff0ca5 0xdec45649c58a56))))) (q (q (q (q (w 0x8e444749c7870e 0x272e4b687b69393 0x1f1438049cd89aa 0x149c07881668e03) (w 0x27463db8654939f 0x1c224e9c0f501b9 0x1f1436947098f96 0x27562a0866e8da7)) (q (w 0x1cd639a89890ca1 0x25dc20b4989882e 0x27662a0867093af 0x13fc4edc4bd09a9) (w 0x277e228848893bb 0x1e124f0c3ed0741 0x27963d189e38f96 0x1e124f3c31f0149))) (q (q (w 0x1ea4386495f92be 0x1a7c36f470d8f9e 0xc7c132829a8dbf 0x27ae130835a93d3) (w 0xbb44f6c1bf0149 0x27c63bf87d093df 0x27ce13283ef06b9 0x27d63c487a90ec5)) (q (w 0x19e21f5c3eb0149 0x15f42cb49f787e6 0x27ee3d487ce93f3 0x1c36163870d0cd5) (w 0x15044fec6610cd9 0x280639a841893ff 0x1062501c97d0b4d 0x117427a4a0592ee)))) (q (q (q (w 0x282634a89d0940f 0x1944505c6990f79 0x9a414c4a0d8f12 0x28462028358941f) (w 0xa6236dc7cb0db5 0xac41674a138466 0x14bc2e5865c942b 0x286613280a4942f)) (q (w 0x1e3a50dc3e706b1 0x84414e478f8f42 0xfdc05247a18536 0x287e2148a1d87ea) (w 0x288642181f3114d 0x285a511c6451075 0xff41ac4a17870e 0xabc1f4839e944b))) (q (q (w 0xfae1f483ea944f 0xe92514c1f302c5 0x15842ba4a2b8562 0x28be1178294945b) (w 0x292518c5610cf5 0x2502519c3ff0802 0x7ac0e081bf0cf6 0x7ae50286528383)) (q (w 0x1a5634a875f09a9 0xe821fcc3f9073d 0xf541ca4a058762 0x1d2c24a4a35865a) (w 0xfe615783f88e97 0x28de0bc83fb0741 0x194a51cc2b1073d 0x1a5e39886970f72)))))) (q (q (q (q (q (w 0x28ba514c52b1451 0x1eec3b04a3b8642 0x11ca51ec7cd0ec3 0x13a251fc4750166) (w 0x2bc20b4a41897a 0x170c22f4a438162 0x1f143424a4588c6 0x29262be8594948f)) (q (w 0x1252525c12f140d 0x292341c6830e92 0x13c23a4c0c505de 0xfcc33d4a4d88ba) (w 0x19c2248488949f 0x294e13485b494a3 0x2924cdc99b0e39 0x4b42794a558256))) (q (q (w 0x193c4b0866a94af 0x1c9a52dc5ef14b3 0xf9452ec6b70f36 0xe042164a5f812e) (w 0x1da2530c1fb064e 0x95c14247698faa 0x299612b828094c7 0x299e2ca862b0cd5)) (q (w 0x29a602180450695 0x29ae33589870821 0x262a536c66107aa 0xf04213842f07ee) (w 0xc442fb8a6c9317 0x29c612b834694df 0x16ee22e85bb0b69 0xd6a539c50f0cb1)))) (q (q (q (w 0x114c2dc4a75825e 0x29de31384730c0e 0x29e6337862b0b29 0x1efc53dc77f0d9d) (w 0x29fe32c814b14fb 0x143c5398a7d0299 0xf7c1a34a7d80b6 0x1a1c359809704aa)) (q (w 0x44408a80090d0a 0x1a343a74687865a 0x1d3e3b9868d892a 0xd5a540c2210511) (w 0x56c14a4a8384c2 0x2a1e2848654950b 0x2a26097836f06b1 0x2a2e285805b02a1))) (q (q (w 0xd62546c3d306ad 0xc4420c4a8f825e 0x2a4e21d89da9523 0x2a562cb863109a9) (w 0x13d254bc43b0b31 0x15f42c94a99825e 0x2a764f186f69537 0x2a524cec99d0ebd)) (q (w 0x104a3c2c75f0f0a 0x1d3424a4a9f83b2 0x1e1650487848e9b 0x134a37cc7bb0df1) (w 0x2a8625e86551396 0x5440a580570d0d 0x2a9613483569547 0x1952174c2e90569))))) (q (q (q (q (w 0x1f0c3584aa79306 0x1bea554c0970eaa 0x282c37d46998d32 0x1cc438a8a708df7) (w 0x1ace35980968e2b 0x1b2a34fc69f0da1 0x17bc33546cb8f76 0x1b3e4f886ce8da3)) (q (w 0x164c3c4c9fb0f11 0xc7405249fb8cd6 0x11542d34a0b864a 0x2ab608c83489557) (w 0x18a2557c2611365 0x2ace3358ab1935e 0x134a55ac24f050d 0x2ae63378ab7947a))) (q (q (w 0x25ca54dc43b1535 0x134a55dc1150222 0x14a432e4abd8c5a 0x2b060388488957f) (w 0x10ec26a89f50b25 0x1652561c4bd09fa 0x18cc3378ac58f12 0xef419f4ac78c5e)) (q (w 0x2b2e1e9835e9593 0x27b23e4ca090f91 0x27b61ad835905ee 0x15f45328a9d0b29) (w 0x2a761b383589413 0xcfa3a9c7530929 0x145c2794acd86ea 0x2b461be833e959f)))) (q (q (q (w 0x13424f9c36913e5 0x1ecc35249cb9396 0x2b4e088814c8d4b 0x2b563dc87bb0f49) (w 0x1cea56bc1190299 0x1a04004473b8f66 0x7bc0d246818f86 0x5f40d04ad98102)) (q (w 0x2b76158821695b7 0x19b256fc5090f09 0x1edc3284ae18f92 0x99c30985b295c7) (w 0x2b9e25e84ea95cb 0x2ba6336862d09a1 0x1eec3e587cd0ebe 0x19c23afc7b90f6e))) (q (q (w 0x32a3b2c76513e2 0x25844fe47b980d6 0x258c33849f18ca6 0x2bb63e4867095d7) (w 0x1da43da4aef8bee 0x2bce097816895e3 0x29257ac4b90af1 0x279a57bc403080a)) (q (w 0xf4c53849e7864e 0xfc41f780a495f3 0x14ce29984f087df 0x43257dc1c90149) (w 0x49c0b04afd806e 0xd5c0958a1895ff 0x12f42694b0186b2 0x2c1609484f29607))))))) (q (q (q (q (q (q (w 0x2c1e31884cb0b2d 0x12f427f89cb0ca5 0x29418e842a9397 0xe042174b09943a) (w 0xeac1f6842a9617 0x2c3e040819e961b 0x20d2588c4ff125d 0x1e6c35b4b138a1a)) (q (w 0xf8c52e80968d6f 0x10a23cdc305062e 0x27f252ec3210712 0x181c3134b1592c6) (w 0x1f544ae4b178962 0x1ac43e186e092bb 0x181c30f4b19812e 0x25864b086689637))) (q (q (w 0xfba58ec07102d5 0xd5258fc3f3103a 0x13da1aac04b009a 0x2adc3364b21825e) (w 0x2c8e2b0867e956f 0xd62592c5090f91 0x143441941338266 0x1a2436a4b2789fe)) (q (w 0xe62344c1730012 0x1f543d546d582e6 0x2ca60be83a08f57 0xe8258ac5411629) (w 0x2cb61db8b2b8302 0x1c724f7c0c513dd 0x1cdc391471d8faa 0x1ef44b885988e47)))) (q (q (q (w 0x2cc62aa867e965f 0x22599c0630529 0x291c36046858d0a 0x1adc04b4a478012) (w 0x2b0622e8ac08d6f 0x2cd625e811909d1 0x19b259bc45d0b61 0x15f42d24b39957a)) (q (w 0x19f458b85769677 0x2cf650e8565162f 0x1d259fc2f50565 0x2c4449240758092) (w 0x9e602682789623 0x9d2139c04d04e5 0x13413b4275809a 0x4e6025813884ef))) (q (q (w 0x4ea09ac04b0269 0x12c09b413b8096 0x1ce0248072826f 0x4825a0c3fd0cfd) (w 0x10c09141218086 0x156625685588247 0x115a25bc4a9096d 0x11c22c4457808e)) (q (w 0x116e023845a88b3 0x17a02ec04100b9 0x104030405f8082 0x110e218844280c3) (w 0x18422abc4ad0aad 0x10c42224611895e 0x162621b8588888b 0x26da12ec04504b9))))) (q (q (q (q (w 0xda44f449b780e2 0x29462938a5093d3 0x1a8259ac5011669 0x13fc55046a18082) (w 0x2aee0218aba9543 0x1e6a580c36f1601 0x1a44004479b862a 0x2634780088d23)) (q (w 0x25a015c69b0055 0x1ac404b468f8d6a 0x25e35c80968d37 0x352358c6bd01a9) (w 0x1ba410740d58d7e 0x12563a88494841f 0x177a2c4c7810b11 0x1eb431b45df8f2a))) (q (q (w 0x1ae63d786368d6b 0x1ac231bc7b10c6d 0x1f5410746b18faa 0x177e3ea85de841f) (w 0x1e4a35ec7a90e89 0x1ea43d346bf8f52 0x1d163bf87468dd3 0xaa3a3c77f0ed9)) (q (w 0x1f2c38f402b8efe 0x1ad63e586b48e3f 0x1c3a35cc7bb0d71 0x1cdc37f470f8e6e) (w 0x35639b80d48dff 0x1a6a39bc7c30ee9 0x1f14355469b8f86 0x1a163e286848d57)))) (q (q (q (w 0x1cfa3a5c7c50e95 0x1ecc361473f8f66 0x1bb63d986ec8d87 0x25a004c77b0011) (w 0x1dec24a40978ef6 0x1a9e39586a6892b 0x1b1a357c72b0d5d 0x1cac36c46c78e56)) (q (w 0x1bc639586f08db3 0x1ca237ac72b0de9 0x1cac34847298e56 0x115e21984568d23) (w 0x116a22cc43308b1 0x12ac22b445b8866 0x1166255845888af 0x5a22dc4ab08b5))) (q (q (w 0x1fec00b472b809e 0x1db63f280168ea3 0x5a3bac7e1002d 0x203400b477b903a) (w 0x1e063ee80168eff 0x5a3c9c805002d 0x1fa400b47959002 0x1ea63fa80168f4f)) (q (w 0x5a3d6c815002d 0x206400b47af8fb2 0x1ece40480168f63 0x5a343c0430d0d) (w 0x197c3a64185830a 0x1eee338866b0a86 0x1eaa3e1c5ef10e5 0x15fc3d547c58b02)))))) (q (q (q (q (q (w 0x1f561fe83a68f97 0x1f76281850f1065 0x1f763ee899f105d 0x1f963d785070f25) (w 0xd62400c60305a9 0xdac2128a0b0256 0x292404c3e70756 0x17944da499f80d6)) (q (w 0x2041664b43860e 0x36c09d4b45876e 0x9541a34b478386 0xa225a5c32d1693) (w 0x26c1944b4d8446 0x18e431f88ae969f 0x12ac35d845a96a3 0x94c10d82848d77))) (q (q (w 0x2d56186862896a7 0x19cc47483bf1151 0x2aea5abc5e10be6 0xf7c5a54b5984a6) (w 0x2d6e2aa867a9697 0x10425acc25516b1 0x114c27b4b5d8612 0x10f621e847696bf)) (q (w 0x10425b0c5f3152d 0x1c0c1544b63862a 0x2cd4469470382e6 0x40c07987ac96cb) (w 0x2da632288ac96cf 0x134a5b5cb51129e 0x1dc1634b6d897e 0x28c44464b6f8616)))) (q (q (q (w 0x155459a8b719116 0x4443584b738cf6 0x14c14246b1897e 0x52c02b8aba96eb) (w 0x16c1444b7782a2 0x10bc1928a1e96f3 0x250a5bdc389143f 0x19141c44b7d8c82)) (q (w 0x2e0631c8b6896ff 0x95c5c1c57d0b4d 0x1a3c39f8458970b 0x155c39b86e0970f) (w 0x2cd402b81af03c2 0x29ec3a3814d0296 0x1cde08c85010e32 0x18825c4cb51129d))) (q (q (w 0x10ec2cb4b8b8c0e 0x2e3e3748b8a971b 0x18825c8c2f704e9 0x76442a49e593ca) (w 0x229c51888b09727 0x2e5e2088b9587a6 0xd6c0e480d7026d 0x88c2ca4b9986ae)) (q (w 0x2e762ae867a9737 0x19e25cfc9e30e85 0x1040a64b8b9716 0x43c1af4ba18086) (w 0xd6a5d2c24f1747 0x181c33c4ba789de 0x2ea6208862107a6 0x2eae2f1857f0b29))))) (q (q (q (q (w 0x2512085c0d90215 0x290449a4bad8c76 0x224a5d7c5550ac2 0xbf4186842f0776) (w 0x2c6e2f08b1a9763 0xcfa2cdc2470b35 0x10e401e4bb3848a 0x2ede21f874a976b)) (q (w 0x13525dccbab0b32 0x1a1425f87ab0b1e 0x2a522c7c21d044a 0x163e2c78bab176e) (w 0x2ede26a84410d09 0x163c31a8333066a 0x160458387aa8b1f 0x86c1444bbb843a))) (q (q (w 0x2eee1998bba977b 0x2efe21a84370f55 0x48a5e0cb1903c1 0x291e25e84bf148e) (w 0x2f0e18981dd082d 0xc0e18183d70821 0x2f160ea83d90825 0x13525e3c2fd0501)) (q (w 0x1d2a5e4c4350862 0x1eac1cc853f0bba 0x1c7425f817109a6 0x12742a343999792) (w 0x156425e89dd09a6 0x1a6c35b87710ef2 0x1a343b985468ab3 0x134c24e84d48ee3)))) (q (q (q (w 0xa025e6c74b1797 0xa22128c2510412 0x189a5e7c0530052 0x1f142224bd185ca) (w 0x1a0c34887390666 0x164431047c58ea6 0xc1417182e70502 0xc544eb865897a7)) (q (w 0x2f5618a81ea93af 0x1dcc35b860b0d19 0x125c26c45478a8e 0x2f5e31487738932) (w 0x275e1ec81d513ad 0x2f6625484af0c4d 0x2f6e0218041029d 0x22da5eec5850b4d))) (q (q (w 0xa225dfcbbf065a 0x91c49c4bdf828a 0x182c3a64be1911a 0x182e342868b0d66) (w 0x2f8e07981030f5d 0x2f96140801f050d 0x5423b8cbcb0ee1 0x26fa5f3c05703ba)) (q (w 0x16525f4c0f30206 0x5041434beb843a 0x506129832f0696 0x2fb618683151101) (w 0xe225f7c3d30cf1 0xbf4217842b07e6 0x2fce2ae857697e3 0x18a44538bf58962)))))))) (q (q (q (q (q (q (q (w 0x22925fbc5e1062a 0x225c2b08bf9966a 0x19dc4fb8555114e 0x18825fdc7b50ed2) (w 0x226c5fd860717e2 0x19cc2f088b117ee 0x19643de86e90c9a 0xd625f8c6450a1a)) (q (w 0x156444b84e9021e 0x7641e983d5097a 0x7ac208838d114a 0xc545f38b970606) (w 0x1da4326840d13ae 0x1edc4b6896f0f6a 0x1f04450869f1742 0x1a121c6c50d0cb2))) (q (q (w 0x18cc31587570732 0x1dcc02984b70416 0xa04160859516de 0x88c314828916f2) (w 0x21ec4218b57061a 0xe3444d83c3078a 0x2fc445086411152 0x1ed45d08bc90c8a)) (q (w 0x1f0434f86ff0e1e 0x1ba43db89e312da 0xe3628686590f7a 0x28741c480bb085d) (w 0x187a1ccc67913ee 0x226c1cc860717ea 0x19cc0d285e117ee 0x2f7a1ccc8a70fd2)))) (q (q (q (w 0x2fb443d81eb0446 0xe641e283cd1136 0x22c442186411152 0xe3406f80e70c8a) (w 0x1ba43e086ff0c9a 0xe3628686590f7a 0x5421ccc2fd0855 0xa225abc05703ae)) (q (w 0x191444c4b978616 0x2fc60ec81ea97bf 0xe365b5838d17bd 0x13ec5898a2d164d) (w 0x2fd6322882497bf 0x125c25b438d871a 0x2fee0408a1c97ef 0xe361c689bb1145))) (q (q (w 0x1dcc2a38b6d0c15 0x1aca2a3c6210c52 0x2ff63108bb905ca 0x1d5c35984b717a1) (w 0x2f465fe85f10e96 0xb94554caa9096d 0x1a2a5fec6210c52 0x38426a4bff866a)) (q (w 0x16443a98691097e 0xd62600c5f10bc6 0x30161b08c0387e6 0x301e1b083f306ad) (w 0x2eac5dc85f10e95 0x45460288c49773 0xf841a44c09821e 0x3a45dd868a9817))))) (q (q (q (q (w 0x1a3c359858f01c2 0x30361b088c48b1f 0xb04161822100f5 0xc3424885e7054a) (w 0x17e62fc8bd68923 0x1d4a5ebcba5050d 0x1ba4349896d0bf2 0x1aa424887b70f7a)) (q (w 0x25bc18189d70d36 0xc345f881eb03ba 0x143432c87c10e1e 0x15c21f8bfc8923) (w 0x2de414082890b32 0x303e18685f30446 0x1a3c34382550695 0x9741434687865a))) (q (q (w 0x198c21f87529823 0x160410e8bbb0b2e 0x2eee349868f0d16 0x10345e18acb0715) (w 0xa2410282869597 0x2512609c68b1787 0x30244a94c158c92 0x216c07381d114fe)) (q (w 0x305e28688af077a 0x18b43318bcb0ea5 0x1ed4349858f1833 0x275c3db89e312da) (w 0x19643e0869f17ce 0x30042a3458f8a1a 0xa022a3c315043a 0x1bfc2a38bab17a2)))) (q (q (q (w 0x1ba43db89e312da 0xc545f889d70f7a 0x19643e0869f17ce 0x95452345478a1a) (w 0x10ec143821d09aa 0x151c02d8a7d16f2 0x1edc4b687c10dfe 0xc5428689d70cb2)) (q (w 0x14c11282888a8f 0x1bfc2c78547148f 0xc5428686590f82 0x23fc40b84908a8f) (w 0x151c60a4491923e 0x22bc48f88ff102e 0x2c5a2a3c83b11b6 0xcfa2c7c565038a))) (q (q (w 0x864127810f1596 0x7741448287029e 0x29416b8bbb00ae 0x247c47f88170b1e) (w 0x38406f83151032 0x24fc4a9883b01d2 0x251460788930102 0x37c0d081a50c92)) (q (w 0x247c40b864d0a8e 0x1a7c37f896f0f6a 0x1ef437487b713c6 0x275c32c87c1115e) (w 0x143418a8bf110b6 0x1a2a2a3c83b11b6 0x3840748145177a 0x224c0ee868f0922)))))) (q (q (q (q (q (w 0x151c1e383030832 0x275c18a8bf110b6 0x25bc48f88ff102e 0x1f0446d88af0dfe) (w 0x124641d850d0cb2 0x1a3a2a3c4570b4d 0x1244495458f83ba 0x22ba248cb6b071a)) (q (w 0x2c22565c42d06c2 0x291c5ac4b17967a 0x23141968349068e 0xc9421583d307e6) (w 0x224c1dd8b17014e 0x247c47f8817181e 0x243a523c7111032 0x1aec0298bcf08ea))) (q (q (w 0x93c12a8b590b76 0xd241a389351296 0x23141968aad14e2 0xc9421583d307e6) (w 0x23fc40b8b17014e 0x14c22ddc819123e 0x15dc2bd84650ac2 0x179c31484b1096e)) (q (w 0x1acc34d87550e96 0x303421445e78bf2 0x10a22fcc3d307be 0x24d25bcc3f306c2) (w 0x10ac08c82ef1646 0x2cf450e814d014a 0x2cf640c80a700ae 0x2cf42f385f91691)))) (q (q (q (w 0x224c5bc88c5065a 0x23fc40b892b0b76 0x23b4388883b123e 0x15da2ddc945127e) (w 0xca4064810f175e 0xfcc1b08acb06b2 0x17e45a588c48bf3 0x224c5ab85e705ae)) (q (w 0x16ec1de83bb10b6 0x23fc40b892b148e 0x1da4388883b123e 0x1934457893f11da) (w 0x1f0434f86ff0f6a 0x1d143db89e312da 0x19643de86e90f7e 0x24ac41d89530a1a))) (q (q (w 0x243c258843c8b77 0x28b42b085150aee 0xd2413f893516b2 0xf4c1968347155a) (w 0xd84215893f118a 0x247c47f8bb10776 0x1efc3a287b50e22 0x23b44a9850d0cb2)) (q (w 0xc34449831705fa 0x20ec49585bb115e 0x6b4196834884ff 0x30245bc8a7f118a) (w 0x22bc32c87b50e22 0x254c286827f182e 0x9fe495883b11da 0x2c5c19482ef0cf1))))) (q (q (q (q (w 0x29c50e893f0856 0x205c0a0868b0d0e 0x1c4440c891f11fe 0x1ba43e086ff0f6a) (w 0x38428686590f7a 0xef45bc88c501d2 0x50645780e710b6 0xc342158bfb1125)) (q (w 0x302a21ec81905fa 0xcb421e81411812 0xef40d28b79118a 0x37c07388af10b6) (w 0x1ed4388895304fe 0x20ec495850d0cb2 0x1bac116414191da 0xd1c5ac834884ff))) (q (q (w 0x86c1298280887b 0x179e0298a808b77 0x25aa2fcc5bb0d16 0x12440a046879796) (w 0x5065b5838d11b6 0x21821c6c6090b45 0x1042248c8770c8a 0x5042484a2d92ee)) (q (w 0x23e440589b48283 0x37c34e4a479232 0x2e845e489b48d3b 0x1a3c376822c9503) (w 0xa1c1448045040a 0x2f6454080e9028a 0x19ac2fb85f50bca 0x25b44c286e90606)))) (q (q (q (w 0x7744b786ff0d3e 0x7ac3e087b70f7a 0x143432c8a5b13ae 0x2faa4ebc3150cc2) (w 0x12bc30f4acb8b02 0x29a43f54b3d8952 0x10d421884d09693 0x6b40d4839a96af)) (q (w 0x14f42fa8668975f 0x2b2416584249763 0x3cc08187b28597 0xf7c4da4bbb90aa) (w 0x15c029843d07c2 0x6dc0d88394977b 0x18d425f8bbd0246 0x1ce422284d513ba))) (q (q (w 0x2f243a986830d8e 0x21020d8c0530a1a 0x15125dec3bd0776 0x143c48245458e9e) (w 0x2f4617e86208e9f 0x2041b083ef0595 0x2f9e0ee84188597 0x24044da4beb8626)) (q (w 0x19244a34bf19036 0xb2e16581a497f7 0x226a600c32d14e1 0x89454a4c0993ae) (w 0x30364f1896d0882 0x26d2607c05b0889 0x197c29e81d505ce 0x19ac33884190822))))))) (q (q (q (q (q (q (w 0x20c0d24c1797d6 0x5024dfcbe9137e 0x19643db898512d2 0x19244744be98a1a) (w 0x275e4eb85ef1837 0x1b5631a84bf0da9 0x30763ed884b1369 0x307e3a685810d15)) (q (w 0x5440a58a8b0361 0x275c5f441b18a1a 0x2c244a349d78282 0x2fa60d28081101a) (w 0x2fa2610c3e10879 0x215a5f4c1a70c92 0x2fa65f48c238c92 0x2f0c144868104fd))) (q (q (w 0x169a13fc057062e 0x19245234c258c62 0x30a6324888e984f 0x2efa5f4c0df17d2) (w 0x1fdc441884b0596 0x29f40d58a8a8597 0xcb408a8c0a94fb 0x302e1ef843c9517)) (q (w 0x302a615c57f0b25 0x26d2605c32d012a 0x302e605832d1842 0x19643db898512d1) (w 0x1112616c50d1843 0x1b8c39c81e114fa 0x2e843a586830362 0x246253ec50d1792)))) (q (q (q (w 0x6ac0a64c2f8c92 0x6c453e805303c2 0x2f243a586e31742 0x6a41ca4a7d8a1a) (w 0x78431a81ad0353 0x6c453e86e309aa 0x14345e48ba10e96 0x1b545e784d48363)) (q (w 0x2f0c14482a9045a 0x22c0448057062e 0x6c438286ef0dae 0x150461784950d1a) (w 0x1ed438e87110cc2 0x10343e0869f0dfe 0x17d42fb85ef0bca 0x19643db896d1792))) (q (q (w 0x2614330866d0a1a 0x6c628686590f6e 0x309c35a830504a1 0x1edc3458be90666) (w 0xb2c3a687c10dfe 0x9463da80df177a 0x114001822d0509 0x94436ac0410007)) (q (w 0x1f0437f84950dde 0x1ed406f8bbd0596 0x15c18b8c1294fb 0x30bc3a68a7d010e) (w 0x17943e086ff0992 0x3a407085f50bde 0x17dc0738bbd0596 0x19643da81b101be))))) (q (q (q (q (w 0x942264c6610a1a 0x132c222805b0006 0x125437787c10dfe 0x2ef416586830e72) (w 0x38407487b501be 0x12dc313400381ce 0x53c1cd805b05ce 0x5cc0918305054e)) (q (w 0x1a2c6058c2703c2 0x1a7c38e871117d2 0x10343de86e90f82 0x1d5c37186c10e9a) (w 0xb2c34686d70e96 0x19643da80df177a 0x272c26886350daa 0x1bfc24a86ef0006))) (q (q (w 0x3843db896d0f82 0x39c5de82cb01d2 0x143432c87b501be 0x21e043827e8007) (w 0x2042158a1d17f5 0x2f6444381a505fa 0x21c00187fd109e 0x3a45de82cb0992)) (q (w 0x6c406f80e701c2 0x17942f785f70bea 0x1f0437f87b50cc2 0x143432c87bd0dd2) (w 0xb9416e82808007 0xcd425f86b4810f 0x275c0018c2c8247 0x158449640038282)))) (q (q (q (w 0x141c49289230aea 0x160435a41b189f6 0x3cc3ca42518666 0x12642a2427f8206) (w 0x192449342a78c52 0x6c461082cb8bde 0x20da001c1410006 0x198452d81b18c92)) (q (w 0xf640d484128993 0x13245ef883c8353 0xc9458b44c99062 0xc26444cb85fa) (w 0x302445140038282 0xfcc265895a8993 0x21ec1e088b116f6 0x1ef4374864d0bee))) (q (q (w 0x27fc42187e90cd6 0x1edc4c28661114e 0xc264850d0cb2 0x209400188a30282) (w 0x192446b40038006 0x2d9445944c98bf6 0x132e2aa8b790ac2 0x188236ac57f1735)) (q (w 0x232c3f78315182e 0x1ba43db8985119e 0x1f044b788c90f7a 0x20a4468850d0cb2) (w 0x235a36bc0030282 0x1b5c39cc6490bde 0x184236bc0030282 0x181c182867d15f2)))))) (q (q (q (q (q (w 0x15dc258861f0c52 0x125445984cb0f3a 0x237429e8b7911aa 0x19ac338862f0cbe) (w 0x2642265c8cf1196 0xe6458b4887864a 0x91c44388dd143a 0x132c2f08a5b11ae)) (q (w 0x1c443b487bd0dd2 0x150442387f10f6a 0x1edc4c2866d11aa 0x91e468850d0cb2) (w 0x2044df81771611 0x1a440d281a10406 0x39c0708753108e 0x134c264802701be))) (q (q (w 0x197c33388dd0ebe 0x1fbc3f882470c5a 0x132c4b688cf1196 0x1edc4c287bd0dd2) (w 0x19643da87110ed2 0x21fa0bbc8d10a1a 0x1c4426581770bee 0x1edc4c287b50ed2)) (q (w 0x143432c87bd0dd2 0x150459c417791a2 0x5dc1de884701ce 0x26144b681410dae) (w 0x234428686590f6e 0xc44c80031052 0x5060bf81a08007 0x5de484845d125d)))) (q (q (q (w 0x5fe30085ed0ea5 0x91e1f083df0d1d 0xe6644f85bf1155 0x7460b781d10329) (w 0x2c0a264c5d90f55 0xc544d144cb8a02 0x199e35e87628bb3 0x21ea36bc50113b5)) (q (w 0x1c623f8c8430782 0xeec50f48878e8e 0x17dc1868ab292b7 0x1b6636c87529323) (w 0xe4c1ca85d702e6 0x164c31884d08baf 0x5324dfc43b1347 0x9ca4ebc4d5133a))) (q (q (w 0x16d42d889db85f2 0x29f62fe8b9a943f 0x2be64b887cf0cd5 0x1882581c257050d) (w 0x2fbc1a349af935e 0x2c5e12b85a50c0e 0x19c25b2c3bd108d 0x15842784b799362)) (q (w 0xcbc198868496f7 0xc342f98a08979f 0x44c4b94bdf8446 0xd941ad4117822e) (w 0x1b562f586d497d3 0xd5c1ac827114a9 0x30261b583ef14ab 0x39602980e502a1))))) (q (q (q (q (w 0x1aca546c24f1519 0x65c0d9807d0d56 0x10e4242407d832a 0x27964f285929817) (w 0x2dea609c61908e5 0x8541594b7b8a2e 0x2ab44438b34982f 0xbc61788c16910f)) (q (w 0x305e342873d08ad 0x30b625e84bf0b4e 0x30be17b82f90cf1 0x1f32618c6e90e65) (w 0x19844624c338d72 0xd8c5574c359166 0x30de51888d2955f 0x764269899d0295))) (q (q (w 0x164c4fa84d0933b 0x19dc17d861493eb 0x1daa61cc55d0cf6 0x134c2738c3b92da) (w 0xc9c2174c3d897a 0x1882620c1f5187f 0x12f42734c438be6 0x5ac06b813a988b)) (q (w 0x1a6c354807a988f 0x312e50584269893 0x2262626c26f06bd 0x10e42c94c4f8c7e) (w 0x25843274c51890a 0x199c23b49618c56 0xc401d82988ccf 0x315632f866a98a7)))) (q (q (q (w 0x315e1838b43136a 0x134a62ac5e518a9 0x18ac3344c598a76 0x294a62ec59318b7) (w 0x2ac43384c5f8b82 0x7941f78c4a9563 0x18ac2c94c4b83ea 0x318e35f876298c3)) (q (w 0xa02632c5ef0b31 0x25b42684c67862a 0x164c5cf847298d3 0x31ae0e78b78973f) (w 0x1042636c62f0cd5 0x3a43424c6f87a6 0x31ce0a68c7181c2 0x2b9a4f2c5ef13c9))) (q (q (w 0x25aa63ac11908aa 0x13aa63bc5e9043a 0x72c09a4c798c6a 0x9541298972826b) (w 0x31ee3bb855692e7 0x2d0a63ec3830cb9 0x235a5a1c3190bea 0x19aa63fc87f0bfa)) (q (w 0x19ba2f6c65f0bda 0x26942d44c818c5a 0x320e4af8654934b 0x18cc2d24c859492) (w 0x14e2643ca7104ae 0x31843354c8982f6 0x2c405986289917 0x7d40f280a4991b))))))))) (q (q (q (q (q (q (q (q (w 0x32464d58650991f 0x1692649c7c10ca1 0x236216ec2dd05b2 0x59a64acc4f0cae) (w 0x5a264bc16b037a 0x106264cc36f0256 0x283a64dc1db0632 0xfd433c4a0f86de)) (q (w 0x257c2ca4c9d8c26 0x2b7e21d8ade993f 0x328614086fb0ca9 0xd724e7c127139d) (w 0xfbc0528ca38256 0x32961c08327063e 0xa5260fc57f183d 0x327c32a4ca7849e))) (q (q (w 0x164a655c6331953 0x32be26a8cad8c62 0x32c632f85e90cd5 0x13e2659cabd0cd1) (w 0x5c3c9872b0096 0xbcc17b8216996b 0x11e623c845e996f 0x90c119872b0b69)) (q (w 0x54191824c9973 0x26cc14c829b001a 0x13c1ad84ef08f2 0xd6c0e480a50cba) (w 0xd5c2d982fb009e 0x9a431f863b14a6 0x30414c44798b82 0x2bf40b544ef852e)))) (q (q (q (w 0x117c14d852f13de 0x11e4093812f00d6 0xbec0e480a509de 0x16cc1ad8357009e) (w 0x9a431e863f14a6 0x150426544798b82 0x32ee2d784609367 0xb60b2802d02d1)) (q (w 0xd6a65ec07302d1 0x70c09b4cbf84de 0x330e037829c9983 0x331631e863f1145) (w 0x27fa663c3c7067d 0x17bc5244cc9930a 0x238c18888889997 0x2394188888a999b))) (q (q (w 0x1f5659f87d4999f 0x215a568c23f15a1 0x134a668c77f01e6 0x1d9607385410eca) (w 0x2b4263ec52918f9 0x172c63e4ad18206 0x334e121829c98fb 0x36c6604cd580d2)) (q (w 0x335e134835a9983 0x1a6034844b090d 0x13aa243c78f0c41 0x8ec14e478f984a) (w 0x33661918063184b 0x336e2f78af91995 0x3376132840306ad 0x337e025804d06b5))))) (q (q (q (q (w 0x2ba64b6898515d1 0x1f343b087871345 0x1d1c3c54ce18cde 0x15040738ab899c7) (w 0xfd46474ab9897a 0x19e2672c42f084e 0x40c6684ce787fa 0x2e9c22f4cd190ae)) (q (w 0x2e9e62f8269009e 0x317e1ad81c906ad 0x19c2674c57d1555 0xc7c6474ceb930a) (w 0x21ea676c4270852 0x199c2684cef8786 0xfbc09980a48ccf 0x117e027845e87df))) (q (q (w 0x19a2678c5f71289 0x16f42da4cf38bde 0x17cc67788ae99eb 0x8ec5994cef8bde) (w 0x33de1f383569667 0x330a67cc43b09a9 0x9a467a4cc3864e 0x2dc05a862499eb)) (q (w 0x33f63be855699f7 0x4ec0b44cff8d26 0x19ba680c09b00d6 0x31a43a147898f12) (w 0x14406f816698d3 0x13ac23a84d5021e 0x1e2c3b4874505a2 0x15f421d85970f06)))) (q (q (q (w 0x340e27e8455097a 0x10ec2d38c6309a9 0x15f425e845509fa 0x26762a0899c98c7) (w 0x3416556871b0c6d 0x1d043a984570719 0x1dea1c6c4bf0d22 0x6940d0808302fa)) (q (w 0x313c46c4d07876e 0x1186027846091b3 0x2912231c04f08c5 0x13465d4a45809e) (w 0x2f8e07c8be2989f 0x1fc213fc10704fd 0x11c35d47f1977a 0x32ee27f8a408d77))) (q (q (w 0x335223cc37108f1 0x17240344cd58b92 0x2cce1918b3280d3 0x31d2358c3310d61) (w 0x16f465c4c7589fa 0x292e28e8a4a9973 0x30724f6ccdf13d9 0x24845f84c1d909e)) (q (w 0x2abe00a8aae97e3 0x25ca08bc043022d 0xf046254973808a 0x182e257860a9897) (w 0x1562616c6311859 0x2f645fe4559895a 0x2ff618c8c5697b3 0x16da3e2c4310f89)))))) (q (q (q (q (q (w 0x1ac22dbc04d009e 0x4c55746b181c2 0x2676073899c955f 0x185221ac4351859) (w 0x1145ec4c2d813a 0x315e035816097b3 0x60429c4d098702 0x34361178adc9a17)) (q (w 0x343e11a82450f61 0x77a5a0c5551681 0x320c5cd4b199632 0xbcc2044b9b8afa) (w 0x102662f8357042e 0x2bea5d3cba70cb9 0x10bc21482ed0182 0x26146594afb8092))) (q (q (w 0x10ec6704c8392da 0x15c0a74cb38bfa 0x344e04182d49a23 0x345621d8509195d) (w 0x2fca68bc2ad0599 0xfa41d14bf38a9a 0xfa61f6839e8747 0x10a450e80c917e5)) (q (w 0x2fce3f681f919ca 0x231a672c2191591 0x1eda5f9c8bf17e6 0x2db268cc6591906) (w 0x3a46064b6d81c2 0xedc0c08a2a981b 0x346e18a88709457 0x118a68ec31510c1)))) (q (q (q (w 0x347e24684850b7e 0x250c690c5ef129d 0x27e64af89f89a47 0x12da686c2631a19) (w 0x29d2692c6850eae 0x18cc1a34d2786e6 0x31340ab83569a53 0x1104632415784de)) (q (w 0x50c1434c4d844a 0x34ae0e784168287 0x33b2696c1b70295 0x31061d68c4107d6) (w 0x34be19881110695 0x26d2698ca0d1491 0x280c54d4d33861e 0x1952501c57d08aa))) (q (q (w 0x2cbe284843b165e 0x344a69ac2391599 0x95c1a64d138476 0x34e6093835a9a6f) (w 0x19a269dc0f91591 0x17bc69ec4d1147a 0x1a9402f4d3f8876 0x156663885589a83)) (q (w 0x19aa6a1c1f10849 0x25cc1a54d458bee 0x35262a186709a8f 0x17d43384d4b8bea) (w 0x353e22a84e69a9b 0x261420881a917f9 0x8a26a8c71d12de 0x1d02004c0090dde))))) (q (q (q (q (w 0x2cc31346ef8d22 0x35561ea84109aa7 0xdc45d34d578622 0x111e22384de974f) (w 0x356606180c90535 0x21526adc031089d 0x19ea2a7c54b0a9e 0x4d42784d5d8ace)) (q (w 0x357e1e98b9c826b 0xe826b0c56709e1 0x53a6b1c3591982 0x14545264d65836e) (w 0x359e06f814c949b 0x35a63e68d230cdd 0xd5a6b5c60719cd 0x29142d94d6d86d2))) (q (q (w 0x14343a74d6f8b72 0x349c2d78a988e9f 0x17042e584608b5f 0x335e1b78cd69a4f) (w 0x5aa6b8c9af0cd5 0x1b40524d7383de 0x35ce0368d729aeb 0x295666f8af714a9)) (q (w 0x284a6bbc5ef10ad 0x2bdc5804a1384c2 0x2bdc0994cdf99be 0x28bc3d64d79814a) (w 0x35ba517cb330646 0xdbc66f4d7b8c26 0x3dc07687ac99bf 0x35fe0f781611afb)))) (q (q (q (w 0x36061ed83070821 0x5940b5812d133d 0x90c11987ac933f 0x2b16562866a9b07) (w 0x361649485251279 0x13ca4e2c9c51219 0x357449945678ace 0x36261348ca49b0f)) (q (w 0x172508c12b1421 0x337a02ec475147e 0x1eb251fc3f314c2 0x1dea6c5c231047e) (w 0xc2444a8235048a 0x1eb26c6c2190512 0x1ca6c7c0ef01fa 0x6fc0b0802f805e))) (q (q (w 0x2b9c4014d918136 0x2e1a6c9c043008e 0x76c3474b878956 0x3dc3d34d9583a6) (w 0x366618484189b2f 0x366e1af8215073d 0x440be8b0f0149 0x35d60248d749b3b)) (q (w 0x13b6021804709d9 0x2c626cfc4551099 0x2e445f44da1815e 0x92411b87b29723) (w 0xd5450c835c846f 0x286634b84108493 0x32ec6d1caf10ca5 0x1ac0f781609b4b))))))) (q (q (q (q (q (q (w 0x8c411f87929b4f 0x3dc07687b29b53 0x2d41808b189b57 0x1eca6d6c4130822) (w 0x1a526d7c231047e 0xc8c05246958876 0x36c611782950636 0x33aa102c2050b4d)) (q (w 0x27b26d9c7b70bde 0x2fe0b38165017e 0x15f453e4db5825e 0x36e61d888929b6f) (w 0x1eb26ddc29f042d 0x1240b34dbd81fe 0x16f465c8a0e9b7f 0x49c0b345bd84d2))) (q (q (w 0xc440f54a0f81de 0x2a1c21d89f89973 0x223c21d888493f3 0x370e22085969b83) (w 0xd1c1a4811d12e5 0x2de05b8b189b8b 0x16d42d8821113b5 0x1bbe377845893b7)) (q (w 0x327a6e3c035089d 0x1141a64dc98c56 0x95c6744dcb8086 0x373e17283469b9b) (w 0x370a6e8cbe500bd 0xec2444dc3844a 0x8d450a4dd393be 0x375612b8b3a942b)))) (q (q (q (w 0xf361e583cd10f5 0x2eca27bc12d09ed 0x19c01e4bb381fa 0x12f425f81209baf) (w 0x10ec63484729bb3 0x1b0e361812098d3 0xcfa6edc239067d 0x325c0524ddd81be)) (q (w 0x19426b9c0f91ae6 0x377e42c897992f2 0x3786573873d08b1 0x1dea633c25718cd) (w 0x331a6f1c0ef01fa 0x1cec2214cc781f2 0x2e9e2e08ba69bcb 0x5426f3c4bf0f55))) (q (q (w 0x17b46994de980a6 0x1a9e353875a9a67 0x37ae118823f0f5d 0xe6a4aec62f12b9) (w 0x1dc455e439b853e 0x37b608187b08ee3 0x13ca6f7ca2b16cd 0x3a46f441318262)) (q (w 0x37c65b388589bd3 0x37ce462836310ed 0x1aca6f6cded10b5 0x192449c4df583ba) (w 0x8d44d687ac9bef 0x5a6fcc891048a 0x3f41ab839f042a 0xd564d68355067e))))) (q (q (q (q (w 0x217c12282350ee9 0x8c411f876c8eeb 0x36e23bac7750472 0x2b2c15543b5876a) (w 0x13fc2694db98daa 0xecc41f4dfb897a 0x362c43a4dfd90ca 0x38062f78a9a9bff)) (q (w 0x2b9a6eec2191bb9 0x13f46a74af195e2 0x10dc2d14e03897a 0x14f43a54e058866) (w 0x382611c8cc69c0f 0x250a705c857111e 0x1e1c4d58a9b150e 0x241a706c66b0f9a))) (q (q (w 0x1052707c4611642 0x1342708c1db061e 0x1ec2709c53f087e 0x2be46324e158462) (w 0x1eb257cc43b0bde 0x365a122c245046a 0xc446214d9781da 0x32b665684d69c2f)) (q (w 0x1f343b08787195d 0x38662f7843b0cd6 0x52a4c3c987132d 0x16c55446cf8d9e) (w 0x12dc3124aa980ae 0x387602d82869c37 0x387e0be854d0341 0x684041817d0f4d)))) (q (q (q (w 0x2aa2710ca2b034a 0x1040a381450ee6 0x10c421b85928ee7 0x216c0798dec9553) (w 0x30465e18c109bdb 0x2c622c7c1d50b1d 0x1b3c4cb4e23835e 0x67a367c1d901ce)) (q (w 0x45c6394e25873a 0x1bfc5f58bc30d66 0x12da08bc96f0d3e 0x2a4a5e1c05f0d4e) (w 0x2fae06f8a9389fa 0x307a6fac1d51be9 0x32bc2c980e101d2 0x2092713c50b0876))) (q (q (w 0x19a21bec38706fa 0x1eb2714c53d0bf6 0x3682715c1a50106 0xecc5954da18082) (w 0x194a717c85b1c5b 0x18b43b84e318a1a 0x34346c7833e8ee3 0x38ce11c837b0762)) (q (w 0x38d61bd86491c15 0x7aa704c37b1c11 0x2a0c6684e3783ba 0x8e41b1833f0c92) (w 0x43c5734cd18762 0x38ee267814a9c73 0x38f60ee8319082d 0xcfc07e80ef0f61)))))) (q (q (q (q (q (w 0x8e41bd83b51a1a 0x39c0a543b59126 0x2f3c1a44e3f83b2 0x36046fa813f1c83) (w 0x76c20c4e438826 0x391e18a82869c8b 0x10602080450fbe 0xa52724c63109ad)) (q (w 0xddc69d4e4b80d6 0x34d61dd8d349a77 0x34226cbc0f91b2d 0xef45f94d0983f6) (w 0x28561d88a1497e7 0x2e1a507c365141d 0xd944d64b87808e 0x2b0628e8ac0935b))) (q (q (w 0x382a6d8c0131b61 0xd941aa4e0b86f6 0x38ce31f8e3286ab 0xa70fc3b71c3d) (w 0x28ac683400384f6 0x147e28f85ae9a0f 0x36722d7c1c91b21 0x10dc60f4d91876e)) (q (w 0x36761db8e20983f 0x2b0205bc4a9016d 0xc046994ac18b86 0xe3625e838c9a67) (w 0x104c20880b51c45 0x388e32288969c43 0x32b621f85f11959 0x18a2715cd7d1c55)))) (q (q (q (w 0x19144544e4d816e 0x14f47134e4f8c82 0x39462f7850b1a7e 0x23e2729c3631549) (w 0x395621884370b2e 0x22441d88df906a9 0x17ec2c9435586ca 0x395e70f82449bf3)) (q (w 0x169a37ac6f50f3d 0x3852022c047008a 0x13ec0b24e15847e 0x396e1e98b5c9cb3) (w 0x1eba2ebc4a30bad 0x5a07ac10901ea 0xc4c72241098076 0x36f60788dbc9cbb))) (q (q (w 0x2ab272fca2b04fd 0x343c4494c7998f2 0x1c443b48c789a1f 0x160c2d14c798232) (w 0x224459688589cc3 0x2d167128b449cc7 0x1a7c37f8bd70299 0xecc1d8884097af)) (q (w 0x210c1db887a9c4b 0xf1c42f4e659c4a 0x26143684e67907e 0x4de51b81369cd3) (w 0xd3251bc3c71bb5 0x9843d645a18b42 0x96c12c8aba9cd7 0x2a3a12cc3470692))))) (q (q (q (q (w 0xecc4294e6d86ca 0x73c20c4e6f91a6 0x4400587ae9ce3 0x2a4c0c889ca9ce7) (w 0x11744524e758876 0x140c3274e779156 0x39ee515887c9cf3 0x307c2cb8c770b25)) (q (w 0x39f603780ca98ef 0x20fa73fcc1f0b2d 0xc640f54e819656 0x3952742c50d1d07) (w 0x2ff400386490452 0x194c3db898513c6 0x353629e8d4c800f 0x1a6c37580e9000e))) (q (q (w 0x143432987b7130a 0x1f0434f8bdb17aa 0x3a1428681eb0ca6 0x192466888c0800f) (w 0x33462f785928d37 0x1a6c6144e55983e 0x17bc26786708d37 0x2ba272ac69b1caa)) (q (w 0x3954742c53d087e 0x1a6e4c289e30d36 0x1a6c5ea8e251d01 0x3a407086530f6e) (w 0x1c04783dd0a1a 0x18fc43a400787a6 0xcfc31f838a811f 0x197c24f868c8d37)))) (q (q (q (w 0x19b43388ae916ae 0x250a24fc98512da 0x2162574c6490c7e 0x3956712863f1656) (w 0x200a740ca3111e9 0x3a1e40d88071462 0x3a2632485ef148d 0x1e1e980071ca9)) (q (w 0x2ff2744cd4d1d11 0x2f6c5e48e8b9a9a 0x1edc34f896d130a 0x14340f586530f82) (w 0x29fa747c0071d1b 0x1c2868e8f036e 0x29fe5e589b4800f 0x1e1e980071ca9))) (q (q (w 0x19c2747c16d1409 0x32c44da853d0bf6 0x2dc65b888948bf7 0xb6c72a850d03d5) (w 0x3a32003c3d3000e 0x1ada746c0e707ba 0x1b245ed81510162 0x39c1f28727093e)) (q (w 0x18b44ce4e918a82 0x127c39746cf8d9e 0xf9474887270832 0x1b3c0db85411d1a) (w 0xb6c0f5499d8a1a 0x1f24cec50d133a 0x65c058801b094e 0x1d9c34f86df02a2)))))))) (q (q (q (q (q (q (q (w 0x39c4cb8671157a 0x129e36780430a82 0x2c400d84a100f9 0x1d840a8819709b2) (w 0x1f4c3e6869f0dbe 0x10c2a080e7094e 0x2af44cb401b8d9e 0x1064397896d130a)) (q (w 0x6e2a080e70036 0x19c41ee83191d11 0x1c4cb865f0a82 0x129e31f889080fb) (w 0x1f4c36f8e8f0329 0x39c1e984a700fa 0x1c1c7899d0a82 0x5b45028b7080fb))) (q (q (w 0x2af62a086db032a 0x6dc0a4802100c1 0x1c9c35283e50112 0x135c218868d0e9a) (w 0x5b40ca86dd0ec2 0xf4c2538a051a9a 0xc542a080e7071e 0x142c4cb862d0cbe)) (q (w 0x1cbc20c807d0d92 0x267400d8501157a 0xf4c00380e7071e 0x6cc0558a5e80c3) (w 0x1f4c36f8195032e 0x1cbc20c807d00c2 0x6c2808e87157a 0x1c2a080e707a6)))) (q (q (q (w 0x132c55e401b871e 0x1862a080e712da 0x1cbc00d82db0831 0x1e1e9800700c2) (w 0x14340f5801b8622 0x1f6300867080c3 0x2542055c63f1279 0x14f424f41498c7e)) (q (w 0x1ddc3bc84330e96 0x22f20cbc55715ce 0x28c449941b39462 0x23f454e88b6893f) (w 0x22c04483e4894f 0x14f43008b788113 0x24f4591893287cb 0x18fc30389510c03))) (q (q (w 0x8c62480ad0c4a 0xe7c14f82c30582 0x28c442a40ad9d0e 0xe3c1d98e6f10ba) (w 0x52431f86008d93 0xf6c1ee80ac8c03 0xf4c36487330dd2 0x2b620c872f0e12)) (q (w 0x1ea36ec63f11f9 0x22635787290112 0xe3c05686dd0ea6 0xa7c16182c10046) (w 0x1c241e986c9073e 0x2402056c4190e5e 0x1d2a36ec8f71d02 0x155c57387770866))))) (q (q (q (q (w 0x14041ee8b350232 0x1d4c01180888e4f 0xa7c25382c30582 0xf4c1d0839f1982) (w 0x15545204089871e 0x216454e810f0cf6 0x2241d9885d108a 0x2b427085010e4e)) (q (w 0x26142f683e50bee 0x1cb439787690e12 0x4f4030801b0832 0x2de2030c00707a6) (w 0x1504003801b0bee 0xb9c310400780c2 0x22c1738e1a8037 0x2b6178835680c3))) (q (q (w 0xe9c1f2c5370cf5 0xb02394c35705e2 0x1c3c34582c30046 0x1de63e387d30d62) (w 0x1de42f68e070ce1 0x80c59f86008ef3 0xe7c0b6829f0ef2 0xae436486dd0742)) (q (w 0x163c6fa8e870bee 0x33fa300c1d91d0e 0x1da43bccb351b26 0xf6c0ee81d50f8e) (w 0x31224cbc50109c2 0x2a0453482c301d2 0x1c6c387896d053e 0x1dbc3b5839f0d3e)))) (q (q (q (w 0x3074393862f0766 0x265c2f68d4d0cd6 0xf6c30085010bee 0x103c0ee81d507a6) (w 0x177a300c00703b2 0x1a0c115865f0b0e 0x1bb43ab80611c4e 0x1ec35686a90d56)) (q (w 0xb0431280230936 0x1d843c386e90586 0x1f4c3e687cf0e1e 0xb8417385f70f8e) (w 0xb04011807a80c3 0x1e8c00d40238586 0x1a0c35480230e12 0x1842f68d4d0037))) (q (q (w 0x3a1c36e8a5f05c2 0x1861e985f7071e 0xd9c5418ad1002d 0x1fac3ef83b31652) (w 0x8ae01f88130fb6 0x126e17385f7135d 0x4da00dc2e10035 0x22dc25383b31652)) (q (w 0x17b46a6801b1096 0x13841158a5f0936 0x4f430085f700c2 0x7540ec838f07a6) (w 0x6e003840f03ba 0x2b2030ce2d0fb5 0x5240d9849f06ce 0xf4c364839f0156)))))) (q (q (q (q (q (w 0x303c0a640ad8572 0x1a2c07081130dae 0x140403d86ad0e76 0x14f425084d080f7) (w 0x88410d807b026f 0x1d8416182c10446 0x1f4c3e6869f0e1e 0x13a203dc501097a)) (q (w 0x155c3b486f90286 0x2243bb87070e16 0x17b4338853d0e96 0xb8c28084bd00f6) (w 0xe3c0308a5f05c2 0x13841d08cc1094e 0x2b42fb83d3027a 0x330417883a680c3))) (q (q (w 0x21641b38a9d06ae 0x138403083b3108a 0xae400d8601015a 0x7540ec83d3027a) (w 0x6e003840f03ba 0x3952030cb2b10b9 0xf4c00381d90036 0x1ee29e807c8037)) (q (w 0x22647a88031369 0x17b403d8e2d1839 0xf6c32987b7130a 0x7740ea81d907a6) (w 0x2b600d850d000e 0x8a0d9c3d31655 0x214a115c7530d5e 0x6cc1b3cb931462)))) (q (q (q (w 0x1841e9800703b2 0x6ce00381d907a6 0x26142f6807b0455 0x1f043db82e10e1e) (w 0x1f6c32885f714be 0x2b40d983b31096 0x7740ea81d9071e 0x2b600d8007081e)) (q (w 0x1d4c35785f70045 0x1f0438788b70367 0x1edc4c2807b0bda 0xaca115c50d0ca6) (w 0xe7c15c822b1b36 0xe8409e84e11982 0x6ca115c1dd03b2 0xb8411583b31096))) (q (q (w 0x1ec3938a5f05ae 0x1c3c4c28d930bda 0x1ed43e087b70ed2 0xf4c05684e10ca6) (w 0x7740ea81d9071e 0x6c2868007081e 0x6ce7128b2a815b 0x1de2115c1d906ce)) (q (w 0x1ed43b4822b09c2 0x7541e983db0ca6 0x6c286800703ba 0x2cac3ed422b815a) (w 0x35dc31042e19c4a 0x1ef437481b30c92 0xb8452f82e70ca6 0x7740ea838f0456))))) (q (q (q (q (w 0x2b400d850d081e 0x1841e9800703b2 0x1c0ec80ad1c4a 0x368c622400787a6) (w 0x39c2a08c3c8037 0x24542808e2d109e 0x248425684ab1462 0x1e1e98007122e)) (q (w 0x2abc1b18df1067d 0x29fa030c8751bfe 0x2b615282a318e2 0x2b416181370045) (w 0x1c3c0ee8df50d56 0x19ac3e687610fa6 0xc4433589b10cc2 0x24cc25e85010bee))) (q (q (w 0x23f433088911462 0x8e0c4891d1026 0x8e41b180f3067d 0xf1c0c4887500c2) (w 0x19943248d22826f 0x2f5c07481168367 0x1d842808ab30ee6 0x1f4c4b784190f9a)) (q (w 0x4dc0d983150cd6 0x4f40118a311266 0x204c47e88d90cc2 0x8e49e88c3123a) (w 0x1f343b084cb1b0d 0x216407389ff0a82 0xf4c31f88d90046 0x23641ea83d907ae)))) (q (q (q (w 0x26d2011c149000e 0x261462a8bfd1c6e 0x353428686530f6e 0x143432987b7130a) (w 0x26d45fe8be6822f 0x261462a8d4d0367 0x8ae3e087b712de 0x232c46787ef022d)) (q (w 0x30da08bc0070046 0xf4c0db81bb1b4a 0xb86011850d000e 0x1ef437487390c41) (w 0xb9c16d850d192a 0x8c00382e1022e 0x245208bc00711aa 0x309a170c4ab188a))) (q (q (w 0x14f418c8a5b0bca 0x1edc4c2866d0cd6 0x7ac330850d0ca6 0x353461343198a1a) (w 0x38c43db898518aa 0x774330850d14b6 0x45c1eb83d90632 0x206c11541178046)) (q (w 0xf6432989011242 0x143408b88dd07ae 0x2fe2003c0070046 0x222011c7c70ed2) (w 0x197c0d94089922a 0x2a941fc8614822f 0x347443d8e6506e2 0x18ec45441b38622))))))) (q (q (q (q (q (q (w 0x6dc0dd8da48633 0x103e2e58abe86cf 0x126e5498c3b1c05 0x2e9a24fc1ad1a59) (w 0xb82207c371081e 0x357c45342e1895a 0x1c4588007094f 0x132e3228934800f)) (q (w 0x21dc5ea81d91c5d 0xe7c17a86151ca6 0xf4c51884ca8b0f 0xf4c6ae45df800e) (w 0x229a2efc5df125e 0xf4c2ef88a51462 0x179611182808bbf 0x2292300c645114d))) (q (q (w 0x2ac45346258c8a 0x1c31f894e8157 0x3692354c007115e 0x231408c86ab96b6) (w 0x1ab6003850107a6 0x93c18a814317a9 0x43c1ac835f1be6 0xecc2c341438682)) (q (w 0x774741458791b6 0xf5e1eb8cfe8d5f 0xf4c1eb85870cfd 0x1c42d891f102e) (w 0x38fc6d286af0aaa 0xd9c34f86ff0286 0x1aa435689c30f82 0x140400383d3115e)))) (q (q (q (w 0xbd430a41438bbe 0x50c32284a686cf 0x1ef43748e168287 0x129e1ea88c487af) (w 0x22c22c3c7a51c2d 0x1aa64a985df8c8a 0x3452003c143000e 0x6520a1c65512be)) (q (w 0x34ca0cac1d901ce 0x2862356c41100f6 0x75474546c98622 0x261436bc4130822) (w 0x1b763e087b712de 0x1c0a383c50d1279 0x5cc1ca42bb8576 0x37d434986d31832))) (q (q (w 0x44409f82d903ba 0xd1c54584130822 0x1c744b7896d0692 0x1ed43e087b70e22) (w 0xcb428680070ca6 0x10445e28e8a8e07 0x1c26003872d0f8e 0xb7c10584930575)) (q (w 0x1c0c208866b0222 0xd1c54583950726 0x25bc4c28dcb0692 0x1edc388871d177e) (w 0xcb432987b50f82 0x82e2868661000e 0xd3425582d919fd 0x1c4408c8c79166a))))) (q (q (q (q (w 0x138428087691b26 0x1ddc6388bcc8577 0x6d42ee820d0aae 0x7742ac8df4836b) (w 0x104419782d903aa 0x25b4556834d0826 0x1f043db871112de 0x1c3298da50f6a)) (q (w 0x2862106c1190a02 0x29bc46142d9862a 0xecc1e3889111b2 0x1b2443f42df90b2) (w 0x82c364887c8957 0xf1c28680070956 0x1ab473244ab8766 0x754423896f130a))) (q (q (w 0x377c10587c10f6e 0x212c3ed884f0ca2 0xb7c00384ab108a 0xecc38188da8417) (w 0x23fc42d894f118a 0x82e1058817123e 0x1b4c0568173072d 0x2f140ee83011bea)) (q (w 0x25bc3b084130822 0x1f1c3e987cd0e3a 0x2b633080070cd6 0x2d720b9cc71176d) (w 0x29bc43142df8d2e 0x26146368aac8957 0x1044396872f0e22 0x6d22acc3110bee)))) (q (q (q (w 0x1d1c1c983951b26 0x12b421b871f12da 0x221c68287130e32 0x138408c832d0692) (w 0x6d63308501097a 0x8a21bc3fd06ad 0x1a4c745877d0aae 0x8e0038d810822)) (q (w 0x143432983070455 0x104448689030ff2 0x8ae003841303aa 0x1964256c0070db9) (w 0x22b4356c50d0bbb 0x1b4e45087e7113a 0x32d236ec1bf080d 0x1c2e008800b0026))) (q (q (w 0x104a393c6630ee1 0x25dc7184739930e 0x5d23b8c0070826 0x353408a81110db2) (w 0x1b6c4c28349032a 0x18bc32f86610e22 0x104c39c872d0e5e 0x247447e894f0a82)) (q (w 0x1dc40ec80071186 0x257c54d417583b2 0x1b661038392832b 0x1b6e2468a450909) (w 0x2de239cc0e71365 0x25743c147738bde 0x13e454d8e0d021e 0x19244a18461121a)))))) (q (q (q (q (q (w 0x1b4227cc63f1292 0x1c444c283490c5e 0x164a3bcc72d0e5e 0x1c443c38e410882) (w 0x37d474587c70f9a 0x104c2088d8103aa 0x1454279810f0ef2 0x230c4a4857d09f2)) (q (w 0x247447e89431a46 0x192432280071026 0x12b227cc63f0ac2 0x18bc59e8aa91692) (w 0xc1c5238a5b0bde 0x7540ee8c551a9a 0x261437484130822 0x1ef4388896f13c6))) (q (q (w 0x19643da87c10f6e 0x13e428680070efb 0x353471344f98c92 0x1fae4b689e3130a) (w 0x5144b88761195d 0x17ec23a87cd0f9e 0x360471e81d50d76 0x1fac39787430826)) (q (w 0x51628580070876 0x250c69188c3121a 0x11d6409891d11fa 0x293423a850d0ef9) (w 0x138400384f90b3a 0x1584324863f0c8a 0x252c526890e88eb 0x2f3c12c85e11a2a)))) (q (q (q (w 0x1ec400c8d131c86 0x224c5158ded1c3e 0x360417e83111bea 0x25bc4b689e30822) (w 0x21dc46d81cf0e22 0x1f043db820b10b6 0x1c0c35787710f6a 0x1434329817505b2)) (q (w 0x205c48f88ff128a 0x158423a894f118a 0x192431f8645000e 0x201c2ee893e84b3) (w 0x1c1c49e88f7122e 0x96631f864504b2 0x1e1c4b787cd0dad 0x19c223ac0070f1a))) (q (q (w 0x1cc44c286cb1c76 0x13e600384130e5e 0xf1c34f8d67067d 0x1a8444887d306c6) (w 0xc441838e8b10ea 0x204c003841116c6 0x1b3c42c88fd123a 0x3a2c5ec85a68d43)) (q (w 0x1ccc4bd89850dd2 0x774350872d0e5e 0x86454d84f903aa 0x164c220843f1492) (w 0x204c48e88fd08ea 0x80c5b346a18afa 0xf1c376833f0452 0x2164448858f06c6))))) (q (q (q (q (w 0x764188830710ea 0x25bc209841116c6 0x1a8426686710fa6 0x13c42798453021e) (w 0x243410c84410a2a 0x15f454d8a490b26 0x250c2b08259000e 0x11d432486451a46)) (q (w 0x18fc409891d11fa 0x1b4451e8e50860f 0x10ec2c9862b0c62 0xc1c4a48a4d121a) (w 0x23f44a18d2308ea 0x19243228813123a 0x1772183c5610c7e 0x143440588f91232))) (q (q (w 0x2cf45548bfc8b1f 0x11420885ef1a9a 0x25bc4f189850dd2 0x1f043db87bd12f6) (w 0x1dc471881d50f6a 0x1772022c0070afa 0x143448d880f11f6 0x164c21d822a8d43)) (q (w 0x296c2f7862b1552 0x1f043db896f13c6 0x1143508a4d0cb2 0x1584183850d0b1e) (w 0x1772115c63f0c92 0x24f447b8917100e 0x8ae31f822b0e0e 0xf1c04082391001)))) (q (q (q (w 0xbf4188885b1126 0x25bc209841103b2 0x196466e8d790f82 0x143416c88771be6) (w 0xd04115894f1032 0x191431f864904b2 0x966456822b800e 0x22a444f85ef0289)) (q (w 0x1f9c450889d112e 0x29342d5865d06a2 0xbec0528c2d0b3a 0x2b3c0e4804f0cee) (w 0x18ec5188b7b0a2e 0x8ac270856104b2 0x1b4a0a2c22b114e 0x51611581450c9a))) (q (q (w 0x253a0e4cb511159 0x18e45be4259975a 0x8ac0e4425984b2 0x12c458d41c9828a) (w 0x15842bb86770ce6 0x210c4538553079a 0x10440e781d90622 0x1ef44b786e90826)) (q (w 0x143445786590f82 0x1c11581450392 0xc8c0408e7c828b 0x28cc0e7869b0972) (w 0x236427c8def165a 0x15640da81191122 0x103409e88c30416 0x216440a8665000e)))))))))) (q (q (q (w 0x24cc25e85010eca 0x8642be8593028a 0x11d454d890d1492 0x250c47e8813123a) (w 0x220e4c63f0c92 0xccc4b780ad16c6 0x1b443d587d3066a 0x1d9400386610e12)) (q (w 0x2ca46db8060815b 0x23641fe83b31cc6 0x164c22081c9015a 0x4f44a4857d1492) (w 0x204c48e84751286 0x14043b2885911fa 0x348c0a28933097a 0x18631f86650c92))) (q (w 0x20417e8e571689 0x2cb4519841103ee 0x224446c87791bde 0x82c2ac81b50232) (w 0x205433280071186 0x19244a181451266 0xe4c63f10b2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66498742336049359281397801),(3,46733606772761),(4,163421384845592134983488684036),(13,4464535452587035107398),(17,29232419171378376235457628886519526547827888095238),(21,129659803073003585993244677),(22,7969822190145161576581),(23,900812295524974729),(32,162738995732487),(34,37783396438949292082208793),(46,6653284008937552151285808593305604),(47,9740205143287027277828),(48,5172583969358002870726506433749017),(52,8449545644995675234437),(57,900812294115631236),(58,900812294652502148),(61,1711436583582408749),(62,1711436584052170797),(67,1333126515751460900),(68,64681442446477639754694672),(71,99517077585960),(75,14942214005766452543494),(85,1835128),(86,766328594854304220746509043202640193609445743070604738564),(91,24482445096286304323436550),(95,7969822202789545296020),(106,130869245464505973024653331),(114,84628054184646193965113349),(122,7859128216003466666008),(132,887299847174111366),(133,7822230220408129495172),(139,4237577169922159561787197415239810013039108102),(144,10256777031044749778962),(145,15385134050510079746067),(152,999917878961954963),(153,968378385838825631),(154,65289927250954462520598674),(155,5030567475357463155829600143999016),(156,963870386419859607),(157,963870386419851410),(160,8117414157133615890579),(161,841835800705053561331783376916),(162,1148536108184248345),(164,17047134328),(171,8523251546599267180693),(185,534980375038277396597455464525083279769606),(186,76171477040484063732015129),(187,1040454672580264008),(191,15053106174029034176557),(194,842262201163104388),(202,13909331476968385454153),(203,567647815056508834670498021224019227033622),(212,96725650673923516201844767),(216,99516003680280),(217,5050911784078920685570412740223004),(218,37782141979266044318375961),(224,10805829785),(228,42373706358469897880096717327690858521),(232,85837127659277656353087508),(245,544983937785921568),(258,13208332681418425802787),(262,168800160331001833631274062365300281778182),(263,124825206662251983023669283),(265,71333560170801135491588236),(283,1031447472118210706),(290,9150400307211321622648),(291,119686534117683002794442758),(292,57430765657765662059315344),(293,1026915284316102803),(296,15385134052159145861155),(300,8322482276),(302,10847144912193109418018),(313,819750800968704162),(314,1035923583082487970),(315,1035927981531660455),(316,1035927981531652258),(319,815240603533221972),(339,7464194161232266050682603872583708),(349,8376850593566936852058976729374736),(357,954862635194359892),(360,3514709),(364,544983937786036265),(366,1612345298024538159),(367,4464508418343209115689),(368,1540348726211158095),(372,102266461061291),(376,11544125607),(385,1441187618846269481),(396,16711581796),(426,614075690361886853051016216620),(435,16040902827),(446,136901614182424),(447,833265447134494760),(454,3991973603156920127684993695284996168216526852),(460,1121524412400320584),(461,94906986175694842240581658),(465,7121289991997915218074),(474,623991602165811931402925473836),(486,139100905775148),(491,1697917539436732461),(498,17114316955),(500,1148524020469555370),(501,869299743993495686),(503,64986884076261718455615622),(508,846779546565206189),(516,628931575259332240216985731235),(519,1121523315909255337),(538,7261357679448126950716917101412356),(539,1148520721666203814),(542,51509167028041400470556865141441429508),(545,11953868503918762827780),(546,11953940561512800755716),(547,8449599696438547783828),(555,179226167279687),(556,179227241021511),(557,179227241136199),(559,14362935495),(560,15436677319),(561,15436792007),(570,883926970117922283029488934918),(572,1121523313090568348),(579,197369720045616),(584,11275305000),(586,1824016128436437058),(589,31133566520765790011596820),(591,10330573032681254363156),(595,9297978736455878959163),(597,55012323461460085367480360),(598,933444571689337494025453903878),(603,1513254010118275088),(612,15237560105068705497138),(613,117659891892310),(630,1540282755513507847),(631,8560118005452542083217),(635,8191327264457341788313),(655,9187528014428556943513),(665,121510532145350),(674,32039965692530637859733532),(675,108210888596570013224730662),(679,16980353052),(683,23488880670),(684,37782141889194051502448665),(691,140202229817494),(707,1891572323413663789),(708,14905446649199623692322),(717,8707908163811694518445),(720,93695846661227923003334678),(727,495233748711197223085636001940),(731,130857454854279),(733,10920720216006859235363),(734,69823915515782244624121992),(747,3501383072076983150992491961482987023464890386),(748,1441187617638162457),(750,2535600808545470194351363647021062),(751,2081021),(754,10920927381589718278182),(755,10920688689159931633669),(758,208915598762029),(764,65968943047493840774076926791644233734),(765,63140865351073540909036793534190059526),(768,2072800),(773,2251535652839837332216208691347460),(776,1648378493627318318),(786,16980295766),(795,1945622115810689074),(819,227807566732857324108715163656),(832,14351864145614343290884),(833,1751958534398509122),(834,14499438098204019703812),(835,3791270978097012573465708502519887170860269572),(836,163418362162067680691423854596),(837,14647012050793696116740),(838,1806001729926955074),(839,14610172612439680614406),(840,15089733908562725355524),(841,15089787958356128956422),(842,126034243333491482748854292),(843,21542936664),(844,3481897),(846,12544673261168609632338),(847,3547417),(850,3252489),(851,2760969),(852,2080892),(853,77076031308164558779752470),(854,309521582963686220847120588806),(855,544983937785733137),(856,15237393441090730926099),(857,14462598659850004201478),(858,1878068121400131634),(859,14794640053176776130566),(860,1896082519909613618),(862,3481929),(863,3481959),(865,14647102120587623063570),(867,3350807),(868,544983937786036269),(872,208915598884965),(873,9150395777218045812761),(874,1603340297994346537),(876,94905178124557991190765603),(877,65289890402512759688601736),(878,7084410014100092207265),(879,3547421),(884,3481969),(886,3252517),(887,252561531298705554139634515972),(888,3350821),(890,3006759),(892,3449129),(893,3088681),(895,3547433),(896,3219755),(899,1117015858863579161),(901,14899273814),(902,37783433354926297895436300),(903,3547437),(904,3383607),(906,11843273600171703156777),(909,3547447),(910,3383611),(911,3416379),(913,3547451),(915,56494705144209626574077248577504247828),(916,9408695264337758445740),(917,109412279795844),(922,2629753),(923,6308044813994540255788253755678740),(924,12544348967910376710169),(925,3252549),(927,3252551),(930,3514697),(931,3514711),(932,1076457628526428294),(933,1769972932907991106),(934,1783483731790102594),(935,954873080286224409),(936,900808995714924616),(937,1837526927318548546),(943,13909408032113864384580),(944,3449173),(946,37782916756040584928665625),(948,3383639),(950,774708206148550700),(952,544982288518348825),(953,4612140932571649671200),(954,815242252061605928),(956,11843372700804451852310),(957,139648849559684),(959,1026909785281298532),(960,729668911339962396),(962,36573732682008922880770068),(963,3449189),(964,1607853794636169308),(967,886468435086334971407040299030),(969,963859390498111574),(970,954852191243370580),(973,23576378033474275484352518),(976,8560118009301034098824),(979,98966919331972),(980,864780198695960640),(981,1860053722890649650),(982,1116981777828708472),(983,729666712316706840),(984,1134996176338190460),(985,123156175143044),(988,62870636635070971071570060),(989,119697676230353639839383581),(993,1026913082406707240),(994,4605269958905565391576549078794448841039986692),(996,25569468504),(997,15237560102869279588402),(1002,77077839386373590229467290),(1006,963880281621602393),(1010,64683508779089959310008409),(1016,106115556016156),(1028,58337570702943275355152518),(1132,12483231802),(1194,846844682090604492249562013718),(1195,1612345298024587311),(1196,7379512873936181411912),(1197,77076142272406910624071814),(1200,4612231013362572165208),(1201,3121273),(1202,68727665008748),(1203,11437373172956055093279),(1204,208915598770235),(1205,262466865186185459019685085188),(1206,3416405),(1207,3547457),(1208,3481957),(1209,1582191373794258791636246970105860),(1210,25942680003081725013854013281011702741382419578886),(1211,3088705),(1212,66524816064544),(1213,3383655),(1214,2941285),(1215,33249445000048514215288873),(1216,7121298999747328475305),(1217,3088695),(1218,3416445),(1220,544971293200875552),(1221,631407757495534894384887865478),(1222,7379458817544633778200),(1223,869290396399902854),(1224,563017028999684137),(1225,1711489362825265260),(1226,108210298332287598609088534),(1228,7896107249999589056584),(1229,3121467),(1231,4381532844222661455497714086346886),(1232,13208364209366475661353),(1233,881516070650809633275095195716),(1234,1697917539570991142),(1235,1697917539571220518),(1236,1071983720276500646),(1237,3449209),(1238,855784546662293651),(1242,262466865186185465617560240134),(1243,8449514108801221181593),(1244,977391630326628438),(1245,12147720276),(1246,833265447134036008),(1247,881516070650809633275095195721),(1248,954858789118541908),(1249,206716306907221),(1250,1117012014868136008),(1251,101716168220792),(1252,8412530542063915925548),(1253,544986138285875268),(1254,13909241395078958186516),(1255,64382716314359581811826824),(1256,27918278744),(1257,959366236768223379),(1258,14020088513050138288157),(1259,217903139613466025860607934472),(1260,1711436585125978141),(1261,8560329690579020873893),(1262,12544330953511867547668),(1263,574473094970082794893887996036),(1264,1148524020469555354),(1265,3416421),(1266,4612181469918313087024),(1267,869292046204256390),(1268,8560158545546373832840),(1269,828762948092846230),(1270,828762947555868816),(1271,105015240040582),(1272,563016480049528891),(1273,869295345141883030),(1274,267425577478563626761878913092),(1275,140203706032311),(1276,4464575992130372706340),(1277,4612235516962333802564),(1278,208915598639163),(1279,1711436583582261277),(1280,66524815949856),(1281,32644797613785568709779494),(1282,855786745685713050),(1283,1040450275608436886),(1284,32644797613767974040444964),(1285,869292046472691846),(1286,2924665),(1287,7969817698090406273160),(1288,1148519072331456665),(1289,70126146975197199200444552),(1290,8707705475438841536675),(1291,136902687924377),(1292,544983937786036272),(1293,869297544769233046),(1294,1148524020670529670),(1295,8560329690579020873890),(1296,98966852280348),(1297,99516003876888),(1298,1148520721666203798),(1299,869298094726308013),(1300,68009493651589786521206920),(1301,102815948365981),(1302,207262304419888),(1303,5030493195932348730587519055364216),(1304,140202833797310),(1305,1148522920890466438),(1306,11585104753182225391642),(1307,6789217065776767541396),(1308,855787295844180131),(1309,58337459977440638203617416),(1311,1148524020133863577),(1312,12617996333166656921622),(1313,1441187619047350281),(1314,128107467563177),(1316,1603340847884836900),(1317,1040449724912951449),(1319,140202632290487),(1320,8560248627436069265541),(1321,1044962120432017577),(1322,9408879910273145839760),(1323,999917878961758361),(1324,563017031751663704),(1325,563017031751606360),(1326,41209982844859937989801820802660958360),(1327,193137688850243785514731831302),(1328,869299193029795985),(1329,10920936392636995239944),(1330,10920936392637465042980),(1331,14021128846213328445476),(1333,4612235516959917588528),(1334,4612172442925231693872),(1335,562985691509088301),(1336,11437445230550093021225),(1337,206716306792473),(1338,968375087236694169),(1339,7464738892631176723610981282381872),(1340,114861087508179586625798180),(1341,3514649),(1342,13134644785966536302633),(1345,855785096552456355),(1346,455615133428830169469295992983),(1347,206716306890825),(1348,968378385771602073),(1349,1396148323769114649),(1350,101167351193639),(1351,968378385838825625),(1352,175926222888992),(1353,12544240881519320178708),(1354,881516070392496665598372380692),(1355,13134568224771998818340),(1356,972895730301067417),(1357,13134568225872584286281),(1359,1441187619047448601),(1360,544986138285875220),(1361,231995117137153169779511935739441618283707478631825412),(1362,1040435979876753577),(1363,20871848024),(1364,195720318328899),(1365,13208332681419566948390),(1366,11437373172956055093273),(1367,7896030721796641939608),(1368,563009333223882800),(1369,563017030879019056),(1370,1333157302144147464),(1371,37783433282890696774795284),(1372,309521886043736399437541646361),(1373,1582191373794443236556237485244420),(1376,8523364146487770816665),(1377,32644723813298474989461524),(1378,4612235516962333802532),(1379,4612172462718655553572),(1380,7121271974300132548756),(1381,1603340847750127651),(1382,7121289988698977632404),(1385,84628054247692739853574152),(1386,3088753),(1387,84628054391824420939399176),(1388,66497856833785376866992273),(1389,66497856896837421186056339),(1390,842268249215500451),(1391,4464566976134219333652),(1392,563017031751532632),(1393,3407993),(1394,1148545463831879849),(1395,12617969311019002544150),(1396,12147687524),(1397,68727597793372),(1398,563016481123303512),(1399,563016480049528877),(1400,13909241396178671157270),(1401,65289927187904618030112904),(1402,8302034751047320469649),(1403,1148522920622030982),(1404,4612235513112969158692),(1405,7121289990347640987785),(1406,7822230225905956069522),(1407,55617339931263982684496008),(1408,7010586999660439797894),(1409,10920936392637465042952),(1410,999917878961709203),(1411,13134536690778379681813),(1412,631407757643095328478094033030),(1413,7121289985950198530201),(1414,9408708775136103604384),(1415,56825896815999337094086801),(1416,1008923978503233625),(1417,1008889887535603797),(1418,563016479579529245),(1419,886458769287655812822064316457),(1420,193132549993065123368197554182),(1422,65289410679062857581273236),(1423,106115691372688),(1424,8191327264457341984921),(1426,209465085960265),(1427,963853891261898837),(1428,855787295844049043),(1431,4464598510128509558820),(1432,140203706007647),(1433,6789181034780523896965),(1434,12617996332616766644249),(1435,1071984270166909129),(1436,114860497212360430954651668),(1437,1612349146651205670),(1440,1148548759414038623),(1441,309517955927918916181304786950),(1443,117659959255191),(1444,170436516528135),(1445,1396148323769245737),(1446,10920927381589718278152),(1447,797232803100295327),(1448,2039932),(1449,10920720214357323309064),(1450,1657384041869320233),(1451,1531274456747122755),(1452,1582191373794258791633498526580740),(1454,1441187619047579689),(1455,999917878961684551),(1456,13134536690777708666916),(1457,175926223028265),(1458,7121294495048188510236),(1460,16980574328),(1461,1015928),(1462,12544200349672429264915),(1463,90673421170501635002310673),(1465,846828062902737954519361355801),(1466,10920657160113913798661),(1467,3122224120148755144278218918196238449356472324),(1471,9335169495721661759640),(1472,2072696),(1473,1612345298226036774),(1474,13208332683067693391913),(1475,3763460089245669244944),(1476,16912449656),(1477,1657464863356452912),(1478,13134536697925339783204),(1479,233662260805680),(1480,569510151031485099876788936854),(1482,14429880383),(1483,10920675176161690656776),(1484,7896035226495579521173),(1485,36573991003988746660323369),(1486,17114603710),(1487,267425577478545607964517515332),(1488,1261056275853246471),(1489,104465886920727),(1490,104465885880343),(1491,1121523314231533737),(1492,13578244930325969379376),(1493,195720251220004),(1495,94905178111042243969425439),(1496,1711436586065502285),(1497,6936804533563640979589),(1498,6051198665896525602885),(1500,118790096313828094459265060),(1501,1008905833206161436),(1502,869298644078395420),(1503,1860086709849972795),(1504,193137990638882247014594248710),(1505,24483552076567813023670276),(1507,1333162799232499748),(1508,1531272257522393108),(1509,12544182333624451440660),(1511,14499438109751106387972),(1512,202322018680940),(1513,111232096331939019871346729),(1514,544983937785864224),(1516,911156512715398862081391575056),(1517,1261056276323049479),(1518,1612345296145399843),(1519,463926290647719977),(1520,1008905833407086636),(1521,815240603533221912),(1522,1333091880732508165),(1524,824258248752439446),(1525,12544457061998149673033),(1526,105564659392553),(1527,17114710079),(1528,9371423412789482602512),(1529,7121271974851029213238),(1530,16979787800),(1531,1513254009849815056),(1533,17047134308),(1534,7707625157974313791026465851293702),(1535,119988322832710093093519364),(1536,11437445230550361497641),(1537,1148524020201087126),(1538,1148524020133961878),(1539,1148524020133961894),(1540,8523265057397478129798),(1541,7969930299079226622021),(1542,126034243333491479996997637),(1544,732949363068065809792615391240),(1545,99136012876524698640891972),(1546,138550612820068),(1547,212947450041573385342862540804),(1549,105565263790144),(1551,30529029751918534737313796),(1552,563016481123270715),(1553,99516272115740),(1554,70124486732196270763475077),(1556,99517345857580),(1557,1603340848153272388),(1559,17114194087),(1560,3023169),(1561,1715938534814793778),(1562,1135009372893569078),(1564,17114644705),(1567,7121289990348245041297),(1568,7121285486748617646214),(1569,1657385142790258733),(1570,12617996333166656921670),(1571,4381530368342877992108847482986632),(1573,58337460022478833164984454),(1574,13134644785965663854597),(1575,128106528039079),(1576,7221072671868525058069826462589026),(1577,8560176560494236450949),(1578,25502392427),(1579,55616823422429918951276689),(1580,12544781314024360525844),(1581,1711436585126092892),(1582,114861087508179586625798212),(1583,101167352037535),(1584,1603349094557589572),(1585,31133566489239492302782484),(1586,1603350193599184932),(1587,10920936398135492943908),(1588,250091696476507760027194957894),(1589,5940414601067699380272),(1591,175934678769712),(1592,118780098020886115820675078),(1593,65304004585526153747135320181203599366),(1594,103366957998189880329822233),(1595,484582861731567022869406422241806878031876),(1597,26307452958),(1598,1121520015763841193),(1599,8412553061708635938874),(1600,1711436585126035539),(1601,126035128867282862048190484),(1602,4464598511229095051300),(1603,108210298332287599078989865),(1604,122060555935901),(1605,14021128846213328445508),(1606,202317387407369),(1607,869290396399935622),(1608,3448953),(1609,3539065),(1611,7969822189595405746312),(1612,65288746528717261757423752),(1613,175926222757905),(1614,140203236270255),(1615,1697916439925375012),(1616,4464508408995950936100),(1617,7010591510957521100953),(1618,58337423101966889293914246),(1619,6789194545579271716903),(1620,4464598510129382096932),(1621,4464598510128710705188),(1622,107606942186586264648130580),(1623,881516070650809631075870474260),(1624,208915598762085),(1625,309521885785499997353873580077),(1627,105015105847459),(1628,544983937785896992),(1629,12618117933655130808342),(1630,4381495706021261492624337459609732),(1631,1040432681274597526),(1632,117658147291287),(1633,70125113998062017867710609),(1634,2039892),(1635,6789217065776431997081),(1636,1878069769794969629),(1637,1603350193733672996),(1638,954868685662224433),(1639,963875884916981809),(1640,1603350193599430724),(1641,70126146975193350909526149),(1642,8449514110450958409861),(1643,1040432130579177622),(1644,8560118007651766509701),(1645,563017030543646756),(1646,1148519072331587753),(1647,1148518521636069520),(1648,309521886043794948981678317636),(1649,2924887),(1650,7121271974299662712869),(1651,140203705983159),(1652,13208332683068834390054),(1653,229256563884124),(1654,58337681405931763667280006),(1655,869298644011819109),(1656,1135032457738616877),(1657,1711436586065633372),(1658,1040457421293019305),(1659,869297544769233062),(1660,102762421305909871135760404),(1661,1657385143259897873),(1662,27381194782),(1663,3505232680066530541574),(1664,4381530368342878032642343640907921),(1665,4381456082568430915963916080717860),(1666,302086991478316143573624832025),(1667,76774906955189633609343124),(1668,7121204404911619604625),(1669,122060556165277),(1670,1040434329870999715),(1671,9297974255401676275756),(1672,84628054184646193696653329),(1674,881516071130456509336536031252),(1675,56826007564026570526187660),(1676,37783396461462342618226708),(1677,123156577132593),(1678,98967321321521),(1679,75263602228335191608819848),(1680,1135043453593165925),(1681,1135043460841013357),(1682,1643063366544856558554850835611652),(1683,136904835653801),(1684,1396170314471628838),(1685,1441240395807178800),(1687,1396146123604959251),(1688,544994935452770340),(1689,63140865294125578576088808254804836358),(1690,869294245496037524),(1691,11437445230550092947478),(1692,828762947891437715),(1693,869294244891959449),(1694,309521886043754414385807376452),(1695,309521885785499997353873653833),(1696,14647039066893768007684),(1697,58337681405931764137042073),(1698,208915598884909),(1699,421963096293697819982762478461981328277508),(1700,1711436585125912605),(1701,208915598516253),(1702,208915598581837),(1703,103366958029716727928602697),(1704,39556538327808695674283825198311376573608136949766),(1705,1657385139233234953),(1706,1441187618846335024),(1707,1441187618846335021),(1708,8560230603689764896913),(1709,125357748953225),(1710,17114521790),(1712,140202229817542),(1713,64684541958910217108775064),(1714,84628054283725385901481992),(1716,1039945804476967102555913912412),(1717,140200283398255),(1718,869299193969451174),(1719,1071983719269867686),(1720,563017031013466160),(1721,4381498181901819741783397713903750),(1722,905319193217540233),(1725,9408879926765283516582),(1726,9150314730021503279224),(1727,5030493192607359946244923663122552),(1728,175926222970927),(1729,9150616477794412150904),(1730,1117012014868136020),(1732,69822587350213336656715910),(1733,9150400305012298367096),(1734,732937276724955180582960439304),(1735,9150400301163202388088),(1736,463042169349179571497212215443),(1737,1540348726211158023),(1738,119686534126683053747314694),(1739,89070979195029),(1740,1441187617906696224),(1742,66497819971831223402340500),(1743,7379400247656378327068),(1744,23575750731575332442406921),(1746,4464535452587035107350),(1747,55616823408919120069165201),(1748,7896021708000048857174),(1749,1008895387510186133),(1750,6490564211461995222667346533613574),(1751,1008905833676054674),(1752,55616971036922052972101768),(1753,207266331271260),(1754,7969961814929762885780),(1755,13134644787066249257001),(1756,7221275663808132390701008557531177),(1757,91270472294443),(1758,9150544416351278243960),(1759,7969822186296669536391),(1760,8412616112100734443564),(1761,13134536697925339521029),(1762,421964591918609231565097876458729044574212),(1763,125357748953229),(1764,1697924686732369956),(1766,108202661339699891323461673),(1767,11437481259347111985199),(1768,6004246896784072951436411433779209),(1769,574473094970082794893888233608),(1770,13208364209366676987945),(1771,60755754297986471634763909),(1772,10256772556582583205911),(1773,6936804533563641110676),(1774,846777897162416149),(1776,970648357720847341953768554518),(1777,1144013822027309205),(1778,14647093138680357363716),(1779,15237560097920403259411),(1780,84628054382809525573066757),(1781,6678482553739794333720),(1782,9297974253752610160668),(1785,9297992278594801811496),(1786,118477608307068424572575750),(1787,15033868388),(1788,13134644785966536564804),(1789,12544330956260780974100),(1790,6973684503757633945628),(1791,9150400302811999830056),(1792,13134644787066249584713),(1793,12618036868861838139465),(1794,196819964190787),(1796,815246651652546713),(1797,68915450200581002192322588),(1799,569519521424157798756376035400),(1800,11806208975237772714001),(1801,102762421305909871135793181),(1802,9297974257601974780028),(1803,1657385142790397997),(1804,37783433323423093421056020),(1806,10920801280799883444249),(1808,6490606305352450596378669937262598),(1809,16980033590),(1812,14020088513049668526157),(1813,41210530464962942217978345482055991416),(1815,9298014799895299325980),(1816,206716306890777),(1817,69822365980275053864099960),(1818,6678482547139234070556),(1820,12618253038345417039942),(1822,1441187619047415825),(1824,973114565064578500976355360772),(1826,1441187618107924497),(1827,1333101226581344264),(1828,12544231877068844466196),(1829,55617081717386495296479377),(1830,7464194143701107442617580316196870),(1831,2072676),(1833,1040435979809628329),(1834,7010605020653803634716),(1836,6789122479188201341017),(1837,1441256888481456169),(1838,1441187617638162449),(1839,6899897530218219479124),(1840,1612349146919657542),(1842,103916398542876),(1843,6973684503756694421532),(1844,229256563998821),(1845,74960153085638142573183096),(1846,968378385771700377),(1848,175932665503792),(1849,89070643503128),(1850,841835800446736092254993391645),(1851,905332938588864598),(1852,206716306907209),(1853,6899902028320287932460),(1855,7220787906364788011589790918033412),(1858,15385147562958430838861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19841118e5511b1 0x1cbc4c2866b14ce 0x250c729887516c6 0x2242105c63f0c92) (w 0x10445b18311026e 0x198436887d312de 0x72410583fd11b2 0x14043b2885900c2)) (q (w 0x250c6918475097a 0x204c48e88fd1266 0x1c09e863f0c92 0x8a030c665028a) (w 0x1de42098e3d03aa 0x1042011c0070232 0x6cc31081379862 0x23641fe86790c0e))) (q (q (w 0x29242c98441015a 0x1d9423a80070afa 0x225c28084bd0bde 0x22b431d88a90046) (w 0x22943f388a1113a 0x2362056c061028a 0x1884330860719ce 0x1ccc4c286e90cd6)) (q (w 0x218468e8b630e5e 0x225c05688ab081e 0x18ec45485ef0046 0x22b43f388a1113a) (w 0x5140038061114a 0x1692011cb6b0156 0x1da44bd84e9174a 0x2b0c3158e1880c3)))) (q (q (q (w 0x116457340ad8bde 0x307c3a681130e7e 0x155430380608367 0x12b2030c67b0cf2) (w 0x12b20e4c14511ea 0x10440e482bb116e 0x1da44b782e11b26 0x1ed43e081d503ba)) (q (w 0x143400386530ee2 0x22920e4c023028a 0x305445741dd8996 0x832115ce4f0417) (w 0x247c47f88c502ea 0x1dc20bac64d102e 0x227444b820d03b2 0x5d432287e71142))) (q (q (w 0x8c0a281c903ba 0x23d42ee81dc82eb 0x14340a28803122a 0x5cc6fa41c98046) (w 0x1c9c16e82510246 0x1c54f87710822 0x1ed44bd857d097a 0x25b45e487c112de)) (q (w 0x5ce28686550f6e 0x8364a586451155 0x202c47c89190959 0x8ac36986530c92) (w 0x6a15dc50d0c9a 0x1cfc3bb84590aae 0x2a4c5e4874d0e96 0x1edc4b684bd1796))))) (q (q (q (q (w 0x65c6d243078ca6 0xb846588307027e 0x1edc0ea8769130a 0x11432987710f6a) (w 0xff471740458a1a 0x1dc40b981d911b6 0x364c17080450c8a 0xaec32a87b50ed2)) (q (w 0x14340e4814502ea 0xff444c41978046 0x12f40cb806102e6 0x364c170857d008a) (w 0xaec32a87b50ed2 0x14340e4814502ea 0x28dc44940618046 0xb6418888771be6))) (q (q (w 0x5ce322885b0822 0x4fc16e8cff1b49 0x1abc3b8841103aa 0x25bc1708d9300c2) (w 0x1ed43e0876912f6 0x1434003857d0caa 0x51401181c90576 0x5cc5578dec80c3)) (q (w 0x1f040ec887712de 0x1914329877105b2 0xd042868007027a 0x15d425c8530827f) (w 0x154c33a8af70aee 0x8341348d6f173a 0x1934261813d00c2 0xb6443088af0fd2)))) (q (q (q (w 0x210c0e780070a1a 0x11409f877103b2 0x8c0ba81c90576 0x11409f88a7028a) (w 0x8c0a281c90576 0x19244a1400782ea 0x1162ce86148047 0x1c4a8863f1161)) (q (w 0x206c356895280c3 0x18400389011242 0xf2003c0070bbe 0x320a030c0630476) (w 0xbd433f40638a76 0x2ab209fc3ff073e 0xaca0a2c6551306 0x5f459483a507fe))) (q (q (w 0x5d62b48c8882e7 0x65e10980810149 0x22b20e4c3631bb5 0x83600389290c96) (w 0x1882159c0071145 0xaee1888e1719e2 0xace31f863d0565 0x81c155420d841a)) (q (w 0x45c25282c3058e 0x17b42fb86710cd6 0xb863258928822f 0x1f5217ac233052d) (w 0x2bd43a743079982 0x100436489c109f6 0x1584518813f07a6 0x1c0408b4351800e)))))) (q (q (q (q (q (w 0x37d44b7870f130a 0x194c1ed87c10f6e 0xd4449185070ab2 0x7640ea88510766) (w 0x29bc4688a01039e 0x103445d8925199a 0x222447987ff1226 0x45e10680071256)) (q (w 0x228a0eac3fd1ab9 0x29aa08bc007022e 0x19ec66685f707a6 0x1984444840d0ac2) (w 0x1c49581d511a2 0x75608b8007124a 0xd6433c830711a1 0x1b2433583d30cc2))) (q (q (w 0x4f41b18aaf0bee 0x1edc4c281171112 0x75449185070ca6 0x228c10680071256) (w 0x17dc3384117800e 0xf6c180841083ab 0x1f044b78a90860f 0x6b46b243518ca2)) (q (w 0x11d61b08356881f 0x1eda252c1fd1281 0x19443da87c11aa2 0x198463f44ad8cc2) (w 0x223a27cc66d0ce2 0x25922a9ccb10bda 0x15a632c85599b92 0x35ea2c7c3d51801)))) (q (q (q (w 0x174c2da45dd84ce 0x220411188668bbf 0x12c6df461591d2 0x1a6e2fe8a668ceb) (w 0x2324350c5fd12d1 0x1ab647488ed1102 0x34019813b1a11 0x1abe1308db08067)) (q (w 0x2e1a2f2c30d0bc9 0x1aee27484e7023e 0x32ec273811d0ddd 0x34c2364c4ff097a) (w 0xabc1d146cb8be6 0x2ff21d1c3b7191e 0x1b3e208841303a6 0x2da369c6091cc1))) (q (q (w 0x1b5e31086290c1a 0xd1c1c9824f1b75 0x1c0619687230e36 0x1c0e1cf83670cf1) (w 0x1c264b689851671 0x19a2391c73b0eb1 0x26d22f4c65f0bd2 0x34da393c317060a)) (q (w 0x1984464472d97de 0x1df61d988488ee3 0xb261d082c9074d 0x18de31b871b0695) (w 0x1f561968a8b1a8d 0x116402b8c730e79 0x95c12a81bb170e 0x1c441a58aad04a6))))) (q (q (q (q (w 0x13ac59a87c10d3e 0x46425e87b50ed2 0x200633087aa8fd7 0x18de2be82570c6d) (w 0x164401c317050d 0xb1c2508598901f 0x2b5431442c78bfe 0x213e18886590943)) (q (w 0x352c4da8bfd1c89 0xf74367488798aa 0x22ae6c08d4b110e 0x48245bc5070ca9) (w 0x4861a58347036e 0x233e674897d1491 0x32f23c4c5fd0f11 0x7ec1f548fb805a))) (q (q (w 0x36da48ac42f084e 0x4a427a47898f12 0xc1418b86b69237 0xd601a8450925f) (w 0x13fc2bf857d0365 0x86c110896a8367 0x17b403d874c9293 0x1c42e182989297)) (q (w 0x257e4b0859492bb 0x1e6200dc4ff0035 0x261453c47999a82 0x44c377497d93c6) (w 0x1a6a089c4e909ce 0x139e4c289e30446 0xa240d682e31b41 0x1bfc4b784110502)))) (q (q (q (w 0x315415386708d37 0x1ba43db89850bee 0x68a153c6510f7a 0x2a0a1d1c3b70746) (w 0x266c33546ef86d2 0x6342eb4983872a 0x104c4b2866d01a6 0x26141a483950352)) (q (w 0x1edc388871d12de 0xf5419687b50f82 0x369c66f40d38cc2 0x337a0c6c36f024e) (w 0x175e1b782611c96 0x540938b9106b1 0x139c4e8498786ca 0x266e21c8598932f))) (q (q (w 0x24ee4a68c391275 0x322a4a6c0ef15fd 0x15046fd499d8bfa 0x10a41f889e6935f) (w 0x110434549b1885e 0x94c151820e9367 0x75c688420f8b02 0x28c60b886b083af)) (q (w 0x2d522f3c30d0bcd 0x25dc6ab4a378bee 0xf4c1a449779386 0x1f044b788aa947b) (w 0xbd2455c7b7130a 0x19466942f584c2 0x29361c08914948f 0xfaa377c3e70ddd))))))) (q (q (q (q (q (q (w 0x29a62178429064a 0xd5a535c51d15e5 0x13740b54a7984d6 0x27cc4c744db89b6) (w 0x1376038812f14d6 0x351253fc0510529 0x13f40564a818cc2 0x2a461ee80b6815b)) (q (w 0x1f044b7869b0831 0x17bc4b24a9d8ca2 0x1bd637a8610955f 0x2454214832707d5) (w 0x259255ec381075e 0xfcc40e4abf8cc2 0x12c5f487e8903b 0x1fa2561c04d0fda))) (q (q (w 0x39cc00389c10c96 0x27c04c80131586 0x20741af4ac38142 0x1fd43f6804d0096) (w 0x13d43f2435f9586 0x1fb62a08ae08fcb 0x4c008800b0f65 0x13fc27a88048feb)) (q (w 0x44321881d8f2a 0x13c009800b0096 0x4440e4ac389f6 0x13c009800b0096) (w 0xfc455481d89f6 0xd7c567c7f70ffa 0x1e0433a83770f52 0x1fa4080816303e6)))) (q (q (q (w 0x12402584fb103a 0x206400580110026 0x443f286511586 0x13c009800b0096) (w 0x2c00887b309f6 0xa42c946758026 0x16c53147e59a62 0x32840588284903b)) (q (w 0x365c1bb81608163 0x124009804b0fd2 0x191440c4a6383e2 0x1edc4b687391587) (w 0x26bc5614ad19c62 0x12c1bb816101be 0x1f643fa81ff0092 0x19d43294ad195a2))) (q (q (w 0x1e042a687f495ab 0x2b543db896d15a2 0x2bce009800b0022 0x17bc3b6859b1019) (w 0x2c00885e10bee 0xf4c2d0459b8026 0x181c2db867d1276 0x12c423d859b0c3e)) (q (w 0x443bd85750aee 0x46438880130016 0x1da459a85550ff6 0x14c4241846506be) (w 0x191440c85750aee 0x2cd4275855515e6 0x7e45318e730232 0x25b43748ad10f02))))) (q (q (q (q (w 0x1ed43db87bd0ed2 0x4c005801115aa 0x1fd433a835f0c9a 0x11ee25e84e10986) (w 0x4c0258be31451 0x1e02241c7d90092 0x2c00884831156 0x1fdc3fe803f0026)) (q (w 0x194a01fc00706be 0x120e33a835f159e 0x20346e685df1021 0x25ec027804d0c92) (w 0x194c01f87fb0f6a 0x5841bd87e10cea 0x12402587f503e6 0x1934241878117c6))) (q (q (w 0x1ea400387d906be 0x4c005801108f6 0x1584385403f9586 0x4c00580110ef6) (w 0xfe01f87f5100a 0x1261f683e513c1 0x2702025c191029d 0x28404f803f0c96)) (q (w 0x12d4313403f8132 0x13e52e842a809b 0x278201fc03f0fd1 0xfb433c40998752) (w 0x2862ce8460813f 0x173a0c8c59d0b99 0x1674231435f8b3a 0x118e2d8893a88c3)))) (q (q (q (w 0x24ea23dc5b51275 0x16e449d44838b66 0x9e62ce82788b37 0x9da13ac59d04e9) (w 0x16fc49d42778b3a 0x16c62e1893a8b43 0x24ea2d9c5c11275 0x16742e845ab8b56)) (q (w 0x9a6134893a8b6b 0x24ea2dbc6131275 0x117449d45ad8b5a 0x9be137893a88bb) (w 0x24ea131c2631275 0x9c449d426784ce 0x9b6136893a84e3 0x24ea2dcca071275))) (q (q (w 0x294c49d45bf94ee 0x170e572893a8b83 0x24ea0bbc1771275 0x287c49d45cd9812) (w 0x174659b893a8b9f 0x24ea23cc4791275 0x292c49d45df993a 0x19d6686893a8c27)) (q (w 0x24ea385cba71275 0x35bc49d415782ae 0x1f8666b893a8fb3 0x24ea3f4cac11275) (w 0x2a9449d451f8a3e 0x1fde4d4893a8feb 0x24ea3fdca551275 0x32fc49d47fd9b12)))))) (q (q (q (q (q (w 0x20364ed893a900b 0x383a2dec5bd1275 0x33d449d48118b3a 0x26a6729893a9033) (w 0x24ea4e0ce331275 0x257449d43b5876a 0x1c0e2ce870292bb 0xd9a2eec5dd1275)) (q (w 0x16744c343678b3a 0x16762ce8c389277 0x1e9a01fc03f1029 0x44005803f0c7e) (w 0x4600b800b8026 0x2112009c13509e9 0x2f7200bc8b31cf6 0x88c597403f88ae))) (q (q (w 0x29600580a4826b 0x262a1f5c00b07d5 0x2c3a444f58016 0x20560058b008e93) (w 0x28ca459c00b1439 0x2c58449878016 0x276e0058af69317 0x20224f0c00b13dd)) (q (w 0x2c50548098016 0x616005818493df 0x256a2e6c00b0b99 0x2c647495b8016) (w 0x282e0058c4a940f 0x33b21f7c00b07dd 0x2c6524a1d8016 0x279e00589e6943f)))) (q (q (q (w 0x267a514c00b1881 0x2c4c7499f8016 0x1ff600587fc931f 0x65a519c00b1ae5) (w 0x2c48a41978016 0x4260058108922b 0x29321d1c00b0745 0x2c5344a4b8016)) (q (w 0x137600584dc949b 0x26c2529c00b1579 0xc9c3dc400b8016 0x24540f489ee9363) (w 0x31405241e9949a 0x31621482eb037a 0x6f63b4897b0f1d 0x11545738ce31535))) (q (q (w 0x1e3e13380a485d7 0xa2248ac4b1146d 0x9a44ae4a55861a 0xdbc3fa4a5d86de) (w 0x29a609589ee94c7 0x10b253bc8b30cf5 0xebc5254aa5963e 0x2af602289f69497)) (q (w 0x104a1f5c3eb0741 0x5a21ecc3d903a6 0x144c6da4ac1931e 0x27364e686548a27) (w 0x2d8248dc45d1235 0x180449f4ac38446 0x24fe2a08cb28c03 0xca2567c2070011))))) (q (q (q (q (w 0x320426b42ef85de 0x1e2c3c382d10f9a 0x23ea194c43b0b32 0x2c7c1ac48fb8256) (w 0x1eda568c3651a12 0x7ec2e64ad589ce 0x23541fe872895cb 0xd9430086611282)) (q (w 0x25943004729914e 0x229c31f893d0e52 0x1ca644686010bee 0x2354160829f07d1) (w 0x25943e086610e1e 0x8642fb830d0ca2 0x223430083bd1a76 0x229c31f893d1282))) (q (q (w 0xcfc10c8a9c95e7 0x24f40c48871122e 0x1cd46aa4a9d8c7e 0x1ca445f88d515eb) (w 0xc24453863f127a 0x194449e4af7911a 0x88c6fb4aff8c7e 0xe7c054829f057e)) (q (w 0xc1c1e983dd1632 0x25bc3878b5d1b32 0x2bdc1d98aff0f82 0x62457988e70612) (w 0x4f44468917100e 0x229c39488bf10e2 0x1f62a1807c857f 0x15042a1c64b1249)))) (q (q (q (w 0x17dc30086710e53 0x180444687b7130a 0x194445382bf10aa 0xafe453863f127a) (w 0x1652579c6710c01 0x215257bc33f0432 0x278c57b83b30e52 0x198446a862b06f6)) (q (w 0x2bcc3358ae30c02 0x258c31f893d0c02 0x229c15f863f127a 0x1ca61968800857f) (w 0x20063308b251a89 0xafa579c649114d 0x180457989390bfa 0x98c4ae42bf911a))) (q (q (w 0x2c062fe8aea95ef 0x150431f893d111a 0x40449280f910aa 0x37dc30088a7057e) (w 0x139c57142bf914e 0xa42a08de495c7 0x16543388d4b0f76 0x18ac4f189850b26)) (q (w 0x2c2632889650f6e 0x1bbc0b686b1117d 0x45c4b588e70132 0x192c014849d124a) (w 0x23542c985950ce2 0x250431586610cbe 0x245c47b880712ca 0x17dc15f88350cca)))))))) (q (q (q (q (q (q (q (w 0x278c3da8203111a 0x24f432887b7130a 0x37dc30088a70c7e 0x1c1534117914e) (w 0x2ee43cb46b1861a 0x1b546db80870c22 0x249432489390446 0x278c37486210c96)) (q (w 0x1f043db87bd0dfe 0x17dc48b88f70ca2 0x229c31f893d0c02 0x45c438888d061a) (w 0x24e45718870822f 0x166a11bc2371b5e 0x1fac31081770c0e 0x328465587a5049e))) (q (q (w 0x194c1118c91026a 0x22fc49c830d17be 0x2b341b0864910e2 0x1c47383bd1592) (w 0x20d447b88070e0e 0x24f444685f7057e 0x150c30088a70c7e 0x229c42a8bbb114e)) (q (w 0x192c4534117822e 0x39c2a08d1882ef 0x20d40bb89250e0e 0x24f444685f7057e) (w 0x45c30088a70c7e 0x1bbe3158ca8822f 0x180431f8a591279 0x2640be82368fd7)))) (q (q (q (w 0x1d9446a894110aa 0x17dc3f5862d0cc2 0x45c300893d111a 0x239c453863f0e0e) (w 0x45e15f8835000e 0x125c2218723096d 0x229c08b8542846f 0xa1c02b868e822f)) (q (w 0x5dc49242bf8bf2 0x24e224bc0070887 0x1ac66f454395e6 0x1c1e0938a248bf3) (w 0x24e4391cdb30ca1 0x249442a86490a82 0x18fc3258e09127a 0x180424b8835022e))) (q (q (w 0xff43814497914e 0x20445989408fd7 0x281c0cc8d16911b 0x223416641998782) (w 0x6245dd8199084a 0xc841ba82391a6a 0x45c24b88e70782 0x22361ba88a68333)) (q (w 0xc841798a07085e 0x125c47381170782 0xbcc0cc88a685e7 0x6644468a1c8333) (w 0x45c24b88e70782 0x109c1f689408333 0xc841d588a706ea 0xbce24b88e7022e))))) (q (q (q (q (w 0x223619083bb1301 0x249445381011a69 0x19443db898513fe 0x235424b88e7022e) (w 0x18040cc885505e6 0x26144ff8442892f 0x125c41a8a730f6e 0x215417988d51212)) (q (w 0x2c22179c6010332 0x2bcc49c84438bde 0x245c47b82f308ca 0x2ac0cc88550c02) (w 0x135c3188cd08333 0x25c466842f38876 0x27ca24bc7630c56 0x24264c78265150a))) (q (q (w 0x2924c0c06b1549 0x109a18dc3230636 0xeec21781fb163e 0x4a503c8e7022e) (w 0x4e22e85cf002a 0x245c47b80d315fd 0x3e454e45cf8c02 0xd940cc8117078e)) (q (w 0x2c4250ec007106a 0x2d8c32c83d31cda 0x1f4c3e6896f1356 0x22fc50e885513fe) (w 0x1c68d85cf106a 0x18fc49e8601124a 0x281a2e7c19910e2 0x239c1b0811714d2)))) (q (q (q (w 0x281c5898a5a940f 0xd8460186491272 0x24f43008661124a 0x24e62e788e70c7e) (w 0x2a8c07084cf18ed 0x19a429d8003039e 0xe3c2f78c4d1596 0x2c4c6fb86611762)) (q (w 0x245c47b8807106a 0x1f0434f87b50e22 0x19443db898513c6 0x6644388939117e) (w 0x180431f893d124a 0x334565896a871f 0x2eac3d985ef189a 0x331c10c823517c2))) (q (q (w 0x21541c783771766 0x278c4c28bb113fe 0x239c1dd86510f6e 0x245c47b88070b9e) (w 0x198449281170572 0x21c431f893d0c02 0x1984557438f8332 0x25041c788a68b9f)) (q (w 0x201e1bb8bb2871f 0xfb445383e50131 0x2661c788d51282 0x180457585ef0a85) (w 0x25bc73881a487cb 0x19443d987c10106 0x36ac56c89871652 0x150442a8a2b076e)))))) (q (q (q (q (q (w 0x250408b83e50a76 0x346c300838f11aa 0x239c00388350332 0x5dc05589250132) (w 0x2ae1d581e88133 0x45e04c859d1241 0x2620bbcc7d0131 0x7a632e81998a5a)) (q (w 0x2621c7c5ad06ad 0x146c00943e58a52 0x32443d240138b42 0x14a622e847a8a37) (w 0x189a296c54b0131 0x148404c4543862a 0x7e60fc80988a43 0x262291c5230131))) (q (q (w 0x149404c45178a2e 0x7de0fb80988a4b 0x2620f9c1f30131 0x158404c454b8aa2) (w 0x15762ae80988aa3 0x2622afc55f0131 0x158c04c45618aca 0x15962b580988ac7)) (q (w 0x26225cc4b90131 0x15b404c456b8ade 0x14ae29580988adb 0x26228ac5150131) (w 0x144404c45198a32 0x7fe0ff80988a23 0x2622a4c5490131 0x156c04c454d8a9a)))) (q (q (q (w 0x7b60f680988ab7 0x2620f3c1e70131 0x7f404c42018402 0x15be2bd809883fb) (w 0x2622b8c5710131 0x15dc04c45758aea 0x15ce2b980988aef 0x2a04cc5790131)) (q (w 0xdac26e400b86d2 0x7ee0fd89b089bb 0x24222bcc51d1235 0x87c107457b8702) (w 0x16763308982841f 0x168629581ff0add 0x2c82300c6451141 0x18c45cf47b38aa2))) (q (q (w 0x18fc450483598d2 0x21c62a8808890ab 0x15c2453c2fb0089 0x187a2b8c575018e) (w 0x246448e85ef0a36 0x12bc25486470c7a 0x248228dc601123e 0x17bc30f487190e2)) (q (w 0x180448f84af0952 0x12be32488a08953 0x215448e84ff10e1 0x24c247851b1226) (w 0x13c4249808d012a 0x1424044890308ba 0x24c04684fb09fe 0x244c249848f012a))))) (q (q (q (q (w 0x196442a891d0a36 0x246425487a51356 0x45c42a891d095e 0x12e410080988113) (w 0x10b409689e6811b 0x145403881ff02d2 0x2560f680a48127 0xa7208bc2411391)) (q (w 0xc9e1938cc3131a 0x123e41180071101 0xab40cd8175032d 0x20f41e382cf05aa) (w 0x3cc3d78a2b046a 0x5d607c80070206 0x20ec33087011925 0x8d441383d50c8a))) (q (q (w 0xcec1ab41979072 0xc0cd82d3042a 0x104420c83d3039e 0x28ac11a83c70e6a) (w 0xbf408180f30f5e 0x130c41c882102ea 0x18fc0cb800701f2 0x3cc3d78a2b1052)) (q (w 0x65e00380f90206 0x355441384051505 0x20dc36887d312de 0x65c18d86490676) (w 0xbf4322883b0cc2 0x28ac414883d02ea 0x1c08180f30f5e 0x259441c417581f2)))) (q (q (q (w 0x28ac41486610c7e 0x1c08180f30f5e 0x288c0ba85e101f2 0x5d607c848f000e) (w 0x32bc09180290011 0x15f44b689e31492 0x48c0048594832f 0x16c429488e50366)) (q (w 0x3454714844111c2 0x25b44f18985195e 0x193c3da87b70ed2 0x143413d88df0fe6) (w 0x80c13180890cc2 0x23ac4768a2b1192 0x65c3db419b8c7e 0x237c3f9819b0c9e))) (q (q (w 0x1984286827b0406 0x18fc4758a2b1192 0x37c3228c1b11da 0x123c07981030f52) (w 0x65e07c81751056 0x192447685ef11d1 0x65e0ba81970c8a 0x196400180630f6d)) (q (w 0x85a031c4c30a1a 0x93c1a286890736 0x15c0a682870222 0x2d2c5bb8bc1016a) (w 0x1a7c37f8c0d1516 0x1f043db87110e3a 0x80c1968e310f6a 0x66e044850d0cc2))))))) (q (q (q (q (q (q (w 0x43c05a8ab506b5 0x1a7c02b814d02a2 0x178403140b58dfe 0x29404081f705a6) (w 0x48c34286b3034e 0x854137826b0afa 0x198410188df0fe6 0x14346068a2b1192)) (q (w 0x15ca0a8c0891056 0x145425c863518b2 0x16c5e088e1175e 0x15440fb814d0296) (w 0xa7c15680a5021e 0x2e6462f835b0812 0x1c7c3308151042e 0x1f0405a869f12da))) (q (q (w 0x23240cd88b51c62 0x6243f988df1456 0x22406f882b0a1a 0x15cc29d8b6c82a3) (w 0x1b9428a84b90d16 0x52c02d81e111c2 0x43c2a881f7029a 0x317c1ad8409014a)) (q (w 0x1fcc0c480df1732 0x6ce10188df1056 0x387430784350d0d 0x15f409182dd0b4a) (w 0xb5c0d9824f04de 0x1bfc05a81510122 0x1ed43e0897b0d3e 0x22d433082031c62)))) (q (q (q (w 0x237c51588c90336 0x25b460681890fe6 0x22406f882b0a1a 0x18fc475850d13a2) (w 0x191432488ed11d2 0x8d40cb88670676 0xf1c0ba882b0f52 0x3cc08180f9091e)) (q (w 0x10bc1f889ee8123 0x270a05aca0b0852 0x12e42424151945a 0x18cc1a185a68337) (w 0x7860518b4e8367 0x25d210ac4ff1149 0x22452f42dd8112 0xd0e0448aba8677))) (q (q (w 0x1eea1a2c0890f35 0x2245a1439b8112 0x124e044868e8813 0x2d62254c0890e99) (w 0x22404b44af8112 0x146e04486b2812f 0x1a4a2d2c0890d6d 0x2243a946018112)) (q (w 0x1a1e044874a8c1f 0x1a0a344c0890d19 0x22424a46838112 0x1a360448bb8892b) (w 0x1f122a2c0890a89 0x2244da468f8112 0x10f6044843c8d27 0x91a359c0891781))))) (q (q (q (q (w 0x2244b942478112 0x1b960448bfc8d6f 0x36521c6c0890719 0x2246e247018112) (w 0x1cd60448c1e8e3f 0x34ca3a5c0891b59 0x2246d0474d8112 0x1e6e0448e208ea7)) (q (w 0x17ea3d7c0891cfd 0x2244b545fb8112 0x5fe044817e8f77 0x12b23e2c08918ed) (w 0x2244a444ad8112 0x1b3e04486ce90ab 0x1f52438c089110d 0x22439347d58112))) (q (q (w 0x221e044894a8e4f 0xa9a450c089125d 0x22406942a78112 0x1a6e044869a81a7) (w 0x110a455c0891155 0x22435844438112 0x22604482be8d63 0xafe25e84fd09a5)) (q (w 0x24a245fc0af0d65 0xc5420c48d58c7e 0xa9c173887091cf 0x1ef44c286e90c42) (w 0x10640d685f70f6e 0x4041bb8164854f 0x1b458f8a8e91ef 0x4bc1b581ff02d2)))) (q (q (q (w 0x23ee04d88fa9207 0xb22484c5071245 0xc6c200867f038e 0x244e0fc842a8593) (w 0xc2c1a14917875a 0x38745a9822105fe 0x246612b805b103a 0x194248dc5fd1a61)) (q (w 0x22ac32845598ab2 0x18ac64f8650923b 0x17bc64887cd0cd2 0x7b410080a4923f) (w 0x9fe13f8b0e9243 0x22ea492c55d1259 0xfb41fe88e3123a 0x23544dd87ff11e6))) (q (q (w 0xb323ffc9250cf6 0x9fc6c8839d0eea 0x10440e782fd062a 0x28ac0408e5f0826) (w 0x1f044b787ff10a2 0x261c1f688e30ca2 0x19ec1e9840107fe 0x235449283b10572)) (q (w 0x2ae1bb80aa84ff 0x14ca13fc27f1259 0xd8405a47ff88ba 0x2afc46840b5878e) (w 0x9fe322892b04fe 0x2352479c6071ae1 0x22cc213427f84fe 0x24960f6820113de)))))) (q (q (q (q (q (w 0xf5438ac71516c5 0xb2c13f492f865a 0xb2e1b28cc684ff 0x8da13fc27f1375) (w 0x18a4646802108de 0x88c18682890b32 0x7b44f349398be6 0x24f61ba84270852)) (q (w 0x1e9437f89e31271 0x24e664887c10f6e 0x19424a0c9631501 0x2afc4dd49399272) (w 0x249c13f88890be6 0x279c100842e9293 0x13ba4a5c3f71166 0x11945c18191049e))) (q (q (w 0x864113823708ce 0x1ba452485930c52 0x1edc3de897b13c6 0x29c32685f30f6a) (w 0x329c1a744678afa 0x5a40b5810f067a 0xd3e1e9841f083a 0x25ae13f89391111)) (q (w 0x25ce1d483ed1279 0x1ef44b786e91751 0x238c66686510f82 0x9fc44485f312e6) (w 0x2344496896b10da 0x9fe46a89271292 0x19721c7c5b5071d 0x5aa468c5cb07ca)))) (q (q (q (w 0x14ec2bb48d583e6 0x9fe324827e9293 0x2924b5c6611321 0xa9c208497583ee) (w 0xa9e32887c112de 0x16f63f081270b79 0x18a23f0c27f1145 0x1ba44b88599046e)) (q (w 0x260e28b84f0846f 0xecc56d498d8aa2 0x17bc4b08cd09323 0x3bc0938ad09363) (w 0x27260ff816a936b 0x268e4b689e31345 0x2c1c503c21f0f75 0x134426c84bf01d6))) (q (q (w 0x24b2505c96d13c6 0x18fc4a8864b150e 0x38244ce8894943b 0x10ec3af854110ba) (w 0x24b42848649128e 0x278c31f89510c96 0x183a511c7b7130a 0x38c26886910a7e)) (q (w 0x30ac3188581004a 0x10ec2c98d150b32 0x19144a9453f8a12 0x287650e8a230d23) (w 0x281a511c5410d21 0x27b2503c5ff0bd6 0x14ac48844a5894a 0x129252fca1d14b3))))) (q (q (q (q (w 0x193a252ca6b025e 0x19244a38a699b66 0x2a16348863f12a2 0x2a1246ac0f911a9) (w 0x297c46a885d1446 0x1c4325892d06f6 0x302a52fca1d1222 0x258c4a84a858972)) (q (w 0x21742a086710c7e 0x1c452f84fb11aa 0x24b41bd8a1d1222 0x19244a385ef0c96) (w 0x186462849638d22 0x304c54d46198962 0x25ec4f187450b46 0x10ec3da87b70f7e))) (q (q (w 0x32ba50ec4550afa 0x297e4f1896d0bde 0x39c2a085ef1905 0x237254ec963107a) (w 0x2a7442e8a2912d2 0x20f400388ef06ea 0x254c2f7898512c6 0x18fc4a889d10c8a)) (q (w 0x14340a44a9d97f6 0x258e4b1883d153a 0x258c54ec64b1259 0x2a8e2fe867092c7) (w 0x15ba55ac0071539 0x200a55dc1f30a56 0x1de45b1480380ae 0x2b261128b748ef3)))) (q (q (q (w 0x6041d1808107d5 0x1eea1d1c3ab0a9a 0x18ac2c98dc3087e 0xfae2f48acb0cd2) (w 0x3ac2208e491b85 0x4441298684959b 0x94e5e78e41068e 0x124c1a1873f007d)) (q (w 0x188a01fc119022a 0x2fcc4224ad18c22 0x22fc0a64ad9912e 0xc4c581414b8296) (w 0xc4e18f898e829b 0x1df245fcb651191 0x350a3bec8bf0752 0x4646d248bf86ee))) (q (q (w 0x130408e84e895e7 0x2bfe2958b1c8983 0x14a2581c5ef1845 0x7bc6c8452984c6) (w 0x2ca44c383ff0802 0x124a584c3b701da 0x15ba180c30f0602 0x12e404c4b0f8972)) (q (w 0x1b72589c1fd1623 0x1b764ed898705f6 0x29258cc4b90149 0x18143394b1b83fa) (w 0x15d2302c2b90a5a 0x357433b85710dba 0x70405246dd8a32 0x14446b04b1d83fa))))))))) (q (q (q (q (q (q (q (q (w 0x2c962ad84f29647 0xdbc14a857b1301 0x2cae0ff842c9653 0x1ff658f87fd06de) (w 0x185c596c2690fb1 0x298c1f987fd013a 0x185e134836f14ea 0x2c7c1b7857b0859)) (q (w 0xa4450f47fd80d6 0x14ac0c842918ffa 0x1c262a087088ffb 0x193a50fcdbd1251) (w 0x140c22a81bd0f6a 0x10b464c89e6966f 0xc4c2bd4b3986de 0xd4c53080a48af7))) (q (q (w 0x10746514b3d8256 0x2c1b78b2913ce 0x99459e4b298af6 0x14ac0b44b3d9652) (w 0x18ac4d34b3f80e2 0x18345f849a78c9e 0x1b4c2d48bcb0372 0x1da44bd896d1a9e)) (q (w 0x193c59b87b50f6e 0x33f25a1c455097a 0x16a40dc860d0c02 0x1da44bd81bd1a9e) (w 0x2d0c4884b4588aa 0x2c7c05380df049e 0x5840b484fb06b2 0xa4430b8a3f1652)))) (q (q (q (w 0xdbc2bd8b3d167e 0x2cf40b4819912a2 0xa441b7857b147e 0x2cf40b48525125a) (w 0xa441b7857b147e 0x28fc28c89369653 0x2cf41b7829102d2 0x5a2148cb290af6)) (q (w 0x2c7c1ae457b8a32 0xa441b7828d00d6 0x664601895086bb 0x263c1ae816906de) (w 0x64251fc36f13e6 0x2cf63d68b298466 0x24dc496849b128d 0x4340ce85750aaa))) (q (q (w 0x18f431d800b0c7e 0x49c2328617167a 0xa4401b80df147e 0x2ce41f983530536) (w 0x5ac51f812b13ce 0x2c7c59c410d86de 0x1ac58f88148937 0x2cf40ff810c967b)) (q (w 0x338c2be8b8c821b 0x43259ec45515ce 0x2cf46c24b438332 0x2d0c4998d831286) (w 0x43c093810d09f6 0xa4410c8617147e 0xd744c7857a821b 0xdbc086812f13e6))))) (q (q (q (q (w 0x7fc2958b38821b 0x27cc4c781608af7 0xfcc2bd4a3f86de 0x434486807112a2) (w 0x2cf61f989508af7 0x18ec29784611ba5 0x1c426e85cb0c7a 0x2562297c2910c2e)) (q (w 0x14bc0868291136a 0x14bc086889f0af6 0x27cc560410d8af6 0x185c32681908a5f) (w 0x3c451f457b821a 0x8cc2bd4959824e 0x14940b5457b8522 0x90c0c849b583fe))) (q (q (w 0x434326829113e7 0x15ec0084ac18c2e 0x24b22bdc9591582 0xdbc4acc1271806) (w 0x185c59487949583 0x27cc148810d0c9a 0x193430b857b1582 0x2bfa2bdc291021a)) (q (w 0x24b24f9c03703fe 0x14ac24284b919be 0x185c2bd84dd08c2 0x15ec2e489f308a2) (w 0x15ba4f9c36f0522 0xdbc0ff84db89b6 0x14ba23ec52708fa 0x12e424d452f86de)))) (q (q (q (w 0x1184293848503fe 0x27cc23e861709ba 0xd4c530447d8af6 0x126e4f380a50536) (w 0x263c1b7852f1932 0x328a26ec52513d2 0x1e844f383f187e2 0x15ee148836f0422)) (q (w 0xdc51f812b0935 0x11f44f4829106de 0xa2c1b7842c8937 0x126c4ac879493d3) (w 0xdbc23e857b09ba 0x9944c789e888fb 0xcf4458449b8522 0x126c1f98291147e))) (q (q (w 0xcf6132898f0016 0x263c19e83530859 0xa441b782650516 0x4412187fc8517) (w 0x43430b864d0522 0xdbc1f889e70536 0x19343fe433d8516 0x279c14d810d0c2e)) (q (w 0x8cc145836f07e2 0x34e419e449b8522 0xcf6145836f0936 0xdc09382410f4d) (w 0x12e455242418522 0x1dfc6818751090a 0x86408487930482 0xa2c1f889e708fa)))))) (q (q (q (q (q (w 0x14bc093861708c2 0xdbc0ff816b006e 0x2c3a01bc291067a 0x2ce40058b1f033a) (w 0x2bf41b781ff02d6 0x11f426180370462 0x7fc0b5852f024e 0x6441b78291067a)) (q (w 0xa4430b80370466 0x279c14d810d0c9a 0x2e145836f07e2 0x2c09785190a5d) (w 0xd740ad89808017 0xa44005829306de 0xde13280a48017 0x30920adc1fd02c1))) (q (q (w 0x8c414c424180ca 0xdbc0ad428b84c2 0x325c58d816a8523 0x13ec27f890501fe) (w 0x241c2a888108527 0x1941b784fb0526 0x10dc19182e88527 0x227a19ec21719be)) (q (w 0x1b2c442435d847e 0x1d44119822f1216 0x2ed2117c21906ba 0x2ec44f859301fa) (w 0x15f4442832b0be6 0xd74508831a86bb 0xa4c32787b713c6 0x242c14c829d04ca)))) (q (q (q (w 0x17e4326836f0322 0xa4e005822f1222 0xa4e1498649113d 0x175a174c2e9042d) (w 0xa4c3a88261067a 0x8be1b78911045e 0x714052806b0521 0x34e41ac80dd04ca)) (q (w 0x227c093836f01de 0x1ed432841c5845e 0x1eca148c97b045f 0x192445242938a32) (w 0x33540648068867b 0xd76295848880d3 0x22921f8c07108c2 0x9a44ae8d391b52))) (q (q (w 0x17021f8c36f07e2 0x3f4452447d88be 0x193c0ca89228937 0x7f40b584fb0a4a) (w 0x17cc0f489330936 0xdbc14588a4832b 0xa2e49b8cdf00d6 0x49c0b080ef1149)) (q (w 0xdbc0ca879303fa 0x24c4445806b120e 0xcf4145893719be 0x8e4452419588fa) (w 0x1ac0ca8323053a 0x24dc1b783f119be 0xfc60fe81688517 0x248a23ec63f1149))))) (q (q (q (q (w 0x24ca26ec8a50c96 0x12e466f452f88fa 0x291449b852b090a 0xa2c326819100e2) (w 0x1822bdc33d0a5e 0x1abc3c9406180fe 0x17e466f8c5f1666 0x170649b836f1a72)) (q (w 0x385a2bdc57b04d2 0xf4c3ec8607026e 0x24c41348a63026f 0x333c44588e5067a) (w 0x121230bc00b0af6 0x36a414a80c90a56 0x1c45228cdf114a 0x14bc32686170322))) (q (q (w 0x24dc69c828b067a 0x14ac30c46cb86de 0x278c3748b3b0c52 0x1ed43db87bd12f6) (w 0x126c01e47518afa 0x283c2428793017a 0x22943a8864f09f6 0x1b2c1278261051e)) (q (w 0x185c0c8807119be 0x15ec4458ccf0be6 0xa2c52289370016 0xcf4498852f0c9a) (w 0x18607e80608517 0x15f42f7866113f5 0x234c297c1dd0937 0xa2c21c833d1262)))) (q (q (q (w 0x35ac59d457b84d2 0x17bc2c9878312f6 0x15ec3f583b9126a 0x15f4127828b0872) (w 0x24c4445893704d2 0x276c651457b867a 0x15ec14a8b330636 0xdbc2fc81090022)) (q (w 0x15ee445828b126e 0x3422789cf08a1 0x15ec227ccdf00d6 0xa2c19e893706de) (w 0x24dc1b7844e88a3 0x151a227c28b067a 0x1f340ee88870e7e 0x164c3c1878712f6))) (q (q (w 0x119422489230be6 0x93c228843911ea 0xcf449882690afa 0x776145844f0022) (w 0x654224c47d0321 0x114415c833d03ba 0x27841ab419584d2 0xa6414a848102d6)) (q (w 0x4401c85f90212 0xdbc49b81951a72 0xa6419e84490516 0x34e42fc828b0212) (w 0x7761b78937032a 0xbf40ee813706ad 0x34e42fc8109052a 0x23941b78451032a))))))) (q (q (q (q (q (q (w 0xcf449889370016 0xc4409b41098516 0xcf4498800b11ca 0x1704445836f1506) (w 0x14ba09bc10904c2 0x98421b88d30872 0xdbc49b828b0212 0x42619e8931026e)) (q (w 0x42209bc5191b69 0x1ac1f841959512 0x7340508b2083bb 0x7744f680a5167e) (w 0x146453a826504d2 0x654084812f06de 0xe4431783968213 0xa2e0b78692832b))) (q (q (w 0x206422a8af1150d 0xcf6270845f113e 0x90c03480370531 0x16f450984610f4e) (w 0xdbc19e80710b92 0x49c087810909c2 0x1abc3d340378256 0x49c1b7806b1666)) (q (w 0x276c33f43918256 0x1e9c1308d58872f 0xdbc2938a510916 0xbd43d3444980d6) (w 0xad217ac36f148e 0x337c21b82170722 0x1e9c4f5823319ba 0xad61b788b11a72)))) (q (q (q (w 0x12f43278b450f69 0x13ec292889f1146 0x29c0fe81dd167e 0x9a43d3812719be) (w 0x22b415a824f04c2 0x4241b788b10c76 0x15841cb42b58fce 0x16f404d80451162)) (q (w 0x90c1b7829904ca 0x8aa1cbc2b500ca 0x228c51288991002 0x149444f88b1115a) (w 0x21ec0ee80690332 0x9941cb831b014a 0x162c1b782f50532 0x13842308243001a))) (q (q (w 0x42415a80650b7a 0xa663438c7a8487 0x276c12442f59796 0xbd406f816103fa) (w 0x25b470186d30372 0x1ed43db876912f6 0x12f419e8a871162 0x115444e836f1146)) (q (w 0x140c15a80650b7a 0x22b42e4889f0212 0x59a124c2430b8e 0xbd20b3c52501fe) (w 0x25b406f8e030da6 0x1edc0b0876912f6 0x2a1c0d381c10f6a 0x59c4518249097a))))) (q (q (q (q (w 0x227c45684550a06 0xdbc12185c90b8e 0xad403285bd113a 0x13fc01b41678212) (w 0x59c084863b115a 0xdc32388a2806f 0x59e66f88b0806f 0x14941b7816b03fa)) (q (w 0x22c41b78cdc8487 0x4ac0e081648493 0x90c0358249014a 0x59a0e0c52506de) (w 0x27b40b4424380d6 0x90c292836f03ba 0x123410c899a8493 0x227c25c85b112ba))) (q (q (w 0x1e944f189ab1cf2 0x181c2f98e170f46 0x138423c87d9115a 0x149401b88a90212) (w 0x1abc43d826101f6 0x3c43d382490256 0x90c1b781c101fe 0x119c32742b582ce)) (q (w 0x112417e889f0a06 0x98426188a90536 0x92409586af10f6 0x70407f80f10f4e) (w 0x11840b3824306de 0xdc08484e1056a 0x3fe31e88ac81e3 0x121214dc4b90321)))) (q (q (q (w 0x1184292819109b6 0x3fc078864d0536 0x9240a98167056a 0x13841b781c10486) (w 0x1b6a078c0370212 0x10ec44f852b0972 0x2cb207fc06b0872 0x164c70b857d0c0e)) (q (w 0x1edc3de89e30dd2 0x17cc27084ff0c9e 0x227c06f80ac8383 0x18e4468816b115e) (w 0x70445642438332 0x7f4035836f0486 0x3c4451816701fe 0x42427080371152))) (q (q (w 0xa6c06540ff90f6 0x9a40e0ccd900fe 0x7f409383910f4e 0xdbc04d86af0636) (w 0x1edc73c424380d6 0x58406f8cf912da 0x14ac456889f0486 0x22a41b784fb0332)) (q (w 0x3c408488a3097a 0x3fc0fe806b006e 0x318c44f424982ce 0x37c127826911a2) (w 0x7740b583910486 0x1ac0fe80ff0492 0x22a407888a302ce 0xde084836f006e)))))) (q (q (q (q (q (w 0x27b2078c3230381 0x14ac03940ff8136 0x3bc07f816102ca 0xd94095809b001a) (w 0x1f0437f8e4681ff 0x24dc02884ff0caa 0x59e29584f302d2 0x12f4622858305e9)) (q (w 0x25ec4b68aab08aa 0x1edc49b80df0ed2 0x2a1c28c81610f6a 0x244447d80730a12) (w 0x28c13a800f02ce 0x240409581a70136 0x93c0e681bf10f2 0xa142c681228137))) (q (q (w 0x19844b28e290f8a 0x1bfc4f189850876 0x1f043db894712a6 0x244432c86490c8a) (w 0x58427d852b00a2 0x1dec6f18019005a 0x4ac127809b100a 0x21e4480881b01fe)) (q (w 0x28441fd88dd037e 0xd640958be906ca 0x284454e83650256 0xd94508814906ca) (w 0x26e1b280be805b 0xa14052805102b5 0x2fe1ad824f04e2 0x155c0d781bb0825)))) (q (q (q (w 0x43c65d86870eee 0x165c251857f017e 0x1bfc4b689e309a2 0x1edc25e876912de) (w 0x2cbc49b87b50f82 0x24041b285190cb2 0x14243c280df13f2 0x2fe4a8843b0432)) (q (w 0x1eec07188d510b9 0x15425185810afe 0x3634268859700a2 0x1edc37f896d13c6) (w 0x12f432c8b2f0f82 0x36d404d8937024e 0x10ec3c280df017e 0x240440d83650a12))) (q (q (w 0x1cf202ac21912a2 0x2fe48084590d1a 0x26c6f1821117d1 0x2fc2c5835e81ff) (w 0x363422980511ba6 0x1da437f89e315ce 0x19543da87c10f6e 0x49c097893709fe)) (q (w 0x162c26180ff021e 0x154488821912a2 0x14ac01688790c7e 0x21e401680551222) (w 0xb2c44a40558c7e 0x254c2a084e710ba 0x12f44b684d10c8a 0x195449b87b7017f))))) (q (q (q (q (w 0x13ec52c843b0a32 0x288c42e40ff92a2 0x36d406f80f909b2 0x1edc4b680bf126e) (w 0xd94284843b0cb2 0x129417b8d74825f 0x59e1b28e6d14ea 0xbdc0528d7507e1)) (q (w 0x114c71c41a786a6 0x35d40fe819b02d2 0xf4c16c41bf814a 0x19c1af84888383) (w 0xd5c138826b0ef6 0x43c0938ae708a6 0xd644a884ff06ca 0x2fc21c81bf0382))) (q (q (w 0x19543da87b70ed2 0x24440b3893709fe 0x25442c58365025e 0x21e431f805501fe) (w 0xd9409b4055805a 0x2a7402a8bfa817f 0x3fe2d5867680ab 0x4be2ae852d0aed)) (q (w 0x541308a2f19bd 0x19403480f0826f 0x8ec52e846106de 0x254466f810909c2) (w 0x43401b88ea80d3 0x184325844c81e3 0x254466f80f10c92 0x1863d680690f5a)))) (q (q (q (w 0x25441b785f9026d 0x584077803680d3 0x1840938cdf00d6 0x434475895106de) (w 0x7f466f406180d2 0x18643a806112a2 0x66c01cc03902d5 0x11842958cdf03fa)) (q (w 0x424270836f14ba 0xda034c06512a2 0x3c608688eb01fa 0x19144a18d2305d5) (w 0x24a401b81090c92 0x58427d8525021e 0x23ac1b780f102d6 0x1a44868065021a))) (q (q (w 0x23ca078c1fd10ea 0x253c3ec88d90cc2 0x13841b78645086e 0xdc13489510212) (w 0x3c440c89430be6 0x224408688eb0622 0x1384030806908be 0x19fa034c8750212)) (q (w 0x1a466f40f18aba 0x10da034c87512a2 0x25441b787071cd6 0xcfc32283ce826f) (w 0xdbc3d68d8f031a 0x59e09b810d12a2 0x254413082e90bad 0x13ec0ee418d826e)))))))) (q (q (q (q (q (q (w 0x12f43308541156e 0x59c01b41c184b2 0x1a408688eb031a 0x5aa034c06110ea) (w 0x37fc456416783fa 0x363c0ad418d80d2 0x49c006858b049a 0x37c0e0400d802a)) (q (w 0x77429281611252 0x35fc42c800d03fa 0x1ac0c68015024e 0x25441b7810919be) (w 0x18443a88d900d2 0x233c1ae890c801b 0xec4a184610be6 0x93c134828d051e))) (q (q (w 0x1c1c21b81371b06 0xdbc0348219001a 0x21d44a8810909c2 0xd5a006c0611122) (w 0x21d41b48269167a 0xec10688ea8077 0x20e201dc00d1072 0x186475800d041a)) (q (w 0x18418f8abd12a1 0x2ae201dc03b10ea 0x10b2034c5010bfa 0x2cf46b641378402) (w 0x10b20adc87500c2 0xfcc04ac137012a 0x56c132836912a2 0xee43a803b00c2)))) (q (q (q (w 0x1861b583611049 0x4de448863f10f5 0x69a0adc64910f5 0x22145478a75005a) (w 0x13fc284888b0212 0xd94440813709f6 0x1984368418d891e 0x2614732887f0383)) (q (w 0x19643af87b70a82 0x1924449888f1b82 0x2214284887b0c8a 0x28454c41cd826e) (w 0x3f4077876d04de 0xd9405f8a750a32 0x37c549888e83bb 0x3192106c33f0c92))) (q (q (w 0x1924449888f1b82 0x278c10682190c8a 0x222c32c87b712da 0x2214284836503ba) (w 0x21ec24781cd026e 0x7763278136839b 0x224c42087090f6e 0xcfc32280df0122)) (q (w 0x8360c6848f06ca 0x1dd4038852b141d 0x846247820d10be 0x2104121c52b1465) (w 0x100c43f8d7513fe 0x224c016898507fa 0x9ec1b288950c8a 0x6340ee87b70422))))) (q (q (q (q (w 0xa02124c881091e 0x9241ab824f17da 0x7743e086ff0422 0x123c1b2820d0432) (w 0x63435541dd831a 0xd640878e6d1116 0x225409b848f06ca 0xff412183ce831b)) (q (w 0x28440c684031aea 0x123c1b281dd112a 0x2c7425c812e83bb 0x22540c6840313b6) (w 0x69a097c1dd091e 0x4bc0e6418d8a56 0x192c43d412f90f6 0x4be0978889034f))) (q (q (w 0x19ea0e6c5b10a51 0x2cec13441dd8aba 0x279c04a420d849e 0x8462ae8a4e812b) (w 0x109a097c895025e 0x1a740b540c5818a 0x14ac04e806d037e 0x35d453541bf897a)) (q (w 0x17bc0ad888e8487 0x93669d88408493 0xcbc19889b309a9 0x369444542598c6a) (w 0xf4c1ee8d5d0aae 0x4dc097887d0692 0xcc46f34275912a 0x1edc4c28cb0851b)))) (q (q (q (w 0x1842147c1370ca2 0x35d43108b8505ae 0x4740b1872708ae 0x5e406a810f0236) (w 0x1f8c73281a102da 0x3e4442812f10fa 0x12a439f884110f6 0x35644184950f3a)) (q (w 0x96406a896910fd 0x14ac14784a90f76 0x297c5658885098e 0x56c4478143189a) (w 0x25ec44187e303e6 0x26144f187c10f6a 0x14ec4b687bd0dd2 0x320c2a088410a7a))) (q (q (w 0x21f442f86510f6e 0x3561248137025e 0x21f444a83ed16e5 0x19443da8769025e) (w 0x123c0fc8063026e 0x150442080d51046 0x92432887b71906 0x3702031c13710be)) (q (w 0xdec26a8aff02b6 0x19ac43d862d032e 0x21044b6898503e6 0x123c32988ab0f6e) (w 0x21f444187e31102 0x4dc0318249025e 0x8642b4811681ab 0x1bb41144117826e)))))) (q (q (q (q (q (w 0x297c25486ef0882 0x223c2a98d4d0cd6 0x1edc1018649130a 0x3cc0818e310eda) (w 0x2ef469d833f1046 0x4dc13d88831082 0x18c08b80d506ea 0x1c244e840638492)) (q (w 0x18e43d813700c6 0x15046328ce51081 0x278c4c28671099e 0x223c2f7864f0f6e) (w 0x37c09b83750c92 0x102433540d580c6 0xcb43308d550352 0x220c3f18e6510fe))) (q (q (w 0x1ed438e812f10fa 0x1edc4c287c112de 0x34c4c8887e822f 0x4dc441853b03e6) (w 0x46e06f812f10fa 0x225408d817309f1 0x192419f87750462 0x9ec06f8841022e)) (q (w 0x2614247837b1102 0x220432988ab0f6e 0x21f444187e301aa 0x3560318137025e) (w 0x45e6148a69026d 0x18c19880cf04e9 0x21f432987b50e22 0x1f1208dc137025e)))) (q (q (q (w 0x1a1c3bb811b189a 0x1edc4c289e31962 0x1f8c44181370ca6 0x223c29e8063099e) (w 0x217c440811702b6 0x94142411781aa 0x37e43e2401d803a 0x133c2f7895e8237)) (q (w 0x19543db89e300c6 0x1edc4f18c65026e 0x46a0adc1370caa 0x208a08dc631097e) (w 0x1f1442080e11a76 0x46c268853d0a82 0x25b408b88830fc6 0x217c32a87b713c6))) (q (q (w 0x9410c813701aa 0x208a0b9c06302b6 0x65e07080e3049a 0x19bc0d4c65f0951) (w 0x16440cb82498d16 0x8740b984cf087e 0x26140ad8219004a 0x220c3f186550f6e)) (q (w 0x4dc06a885f00c6 0x18e43d8c29022e 0x15d206ac1370a12 0x34c32841178a92) (w 0x5ce322887a82b7 0x21f40b9815b1125 0x56e4418137025e 0xcb44b285f50959))))) (q (q (q (q (w 0x137a0cbc66107aa 0x3744143424d8202 0x9d61ee834884b3 0x255c12d83db1a51) (w 0x2f4212dc97b0e22 0xf6c6e7428f8c0e 0xad62ed84c88537 0x22542a6855d1a15)) (q (w 0x220c3f188ab1082 0x56c43f812f10fa 0x4dc32881731126 0x56e5898986825f) (w 0x31820b9c1d30d25 0x17bc3db896513c6 0xba621c82cb8ca2 0x15d42b785611631))) (q (q (w 0x2c401f42eb9242 0x2f3c173821d0696 0x115c39e82530d0a 0x95c6ea8b851a5e) (w 0xbde29589c884a7 0x24c21682ef0cf9 0x22542a8808d1166 0x208c445837703fe)) (q (w 0x221427d850d09fe 0x191444980d500c6 0x22240978881026e 0x2344594063834e) (w 0x24e28a85511aba 0x294a031c06310f5 0x1adc1a540d58626 0x4de2888b24825f)))) (q (q (w 0x25d20d3c03b1185 0x2d5c50542ef83ce 0x17fc2f5896d0876 0x278c2f985928627) (w 0x15f428186550f6e 0x10bc1fb89e6867b 0x191442143538852 0x1984557885686b7)) (q (w 0x18a1aec35b10b6 0x18fc421435f8786 0x109a1aec35d10b2 0xd4c4c783f5063e) (w 0xdb432e431f8702 0xd5c17c804486a7 0xdb445883f313ee 0x1a9c3530732))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66498742336049359281397801),(3,5704785945),(4,163421384845592134983488684036),(5,106115154387097),(6,1116993323170463784),(8,10872832132),(9,75263565276285953167786086),(11,6715348961458999623708),(13,544987237797503046),(14,1333088032240345093),(17,136351589531748),(21,129659803073003585993244677),(22,6752323574879898247233),(23,900812295524974729),(25,4340913555048982131126227610738821),(26,125358554259597),(27,824257699197952065),(28,65289263105105319632633989),(29,136351723749416),(31,3991973598836543706267232717907113371662073860),(32,162738995732487),(34,16040444007),(36,140200686092475),(37,693274532771876569179268227080),(38,1657385140911210513),(39,5030515483991691649145729809907864),(42,9371770247693338878017),(46,6653284008937552151285808593305604),(47,9740205143287027277828),(48,106115288719384),(49,1409068),(52,309521885785477477703784570905),(57,900812294115631236),(58,900812294652502148),(61,1711436583582408749),(62,1711436583045275677),(67,1333126515751460900),(68,3300600133066815493287998084172159690492493830),(70,999917878022512785),(71,99517077585960),(72,7084364962158684577836),(73,140202162593985),(74,7121298997547835400350),(75,1823983139865886726),(76,122060287901856),(77,7969817698090406297748),(79,140203706032315),(80,13423403111),(82,11678236816),(85,869297544567824537),(86,4612140929824212983828),(88,89464975159887706387152913),(90,869295345544568989),(91,24482445096286304323436550),(95,968374537346556052),(98,7121298999747529728151),(105,113945870729669070262067255),(106,9334921798841332474009),(114,84628054184646193965113349),(120,17114710206),(122,7859128216003466666008),(127,1148546012983910502),(132,100616656592982),(133,7822230220408129495172),(134,869295344739098744),(137,3813566279774654318039936206666412908846563332),(139,122060287942816),(141,59153181363718793474801831285553676292),(144,767606847874486693312988381202),(145,15385134050510079746067),(151,51508923611887848492175651336876064772),(152,999917878961954963),(153,968378385838825631),(154,36573990994972750305927209),(155,14430150806),(156,963870386419859607),(157,963870386419851410),(159,1148539963388158127),(160,8117414157133615890579),(161,841835800705053561331783376916),(162,36573253062146761549037593),(164,17047134328),(165,46524764862987405681015556848033628166),(166,89464310973525958196338696),(168,4464503925738899488816),(171,7010586996361904955494),(173,77077212327689370178379929),(179,7969822186296535294088),(185,2150123604822722750294883674750982),(186,58035117770003944061804588),(187,136902688121001),(191,1837537374759305261),(194,102815210102916),(198,60755569920634221036290201),(200,1117020815994978407),(202,1414164371814563866),(203,37783396272296312915288070),(204,16711884953),(205,7969898772232433442952),(211,136347495350312),(212,1783494180170465346),(216,99516003680280),(217,13208332666024256495639),(218,37782141979266044318375961),(222,124825391300854247118389270),(223,465562774214884617573800294764203907670101),(224,208915598712891),(226,60453043250254894217355336),(228,6936800029964013740180),(230,968384432145981542),(232,85837127659277656353087508),(234,208915598639149),(235,84628054184644544429211665),(238,2089150),(240,97318323159199),(243,10805829789),(244,136904768422041),(245,544983937785921568),(246,12953329823),(249,10805813401),(251,10805813393),(252,12953329821),(253,7674714822310257369228),(254,10805780625),(255,12953329817),(256,12953329809),(258,13208332681418425802787),(261,16912449636),(262,13208693008427788386405),(263,1022569000003632902621381337123),(264,17114341559),(265,71333560170801135491588236),(266,963869284424687701),(277,1015908),(279,3375225),(283,8620291507128921894876293739184132),(288,70124486732196270763614341),(289,532374972204375226847826526361),(290,9150400307211321622648),(291,14610105065593773359110),(292,63140865368406817005429460091120173060),(293,1026915284316102803),(294,8117540287062857916569),(296,15385134052159145861155),(297,2194765611098959631999663781142547876599447844327285374980),(300,732940295017587030204640067600),(301,1860043275315372079),(302,10847144912193109418018),(305,92919941062758),(307,96218610196582),(308,100616656707686),(310,96218475946086),(311,100616522457190),(312,100617059360870),(313,819750800968704162),(314,11437274089915626545174),(315,819750800968704103),(316,819750800901554279),(319,14228562004),(325,2150123604822501389363800002658310),(326,15237560097920403300371),(327,202326179979372),(328,2941049),(329,1148536115768516761),(332,477433792404406302),(333,11437481260996379426863),(339,309521582926738688953276538886),(345,16710639641),(346,1860047676180676658),(349,13577938670708035428397),(351,12544200349122673844244),(355,107605466447052119063502884),(356,9408911437119402385577),(357,68727597736004),(360,3514709),(364,544983937786036265),(366,3166831053069703132748883200831401373210902534),(367,4464508418343209115689),(368,136351589531732),(372,108310284935269),(373,9408830388270639095982),(375,11678261405),(376,11544125607),(377,881516071277998931781018525716),(378,6896281737245131670415812564598804),(379,7416460413524660879496),(384,14610114067294798987270),(385,1441187618846269481),(387,1441187618577834029),(393,69288220313027234383694908344546598918),(396,16711581796),(397,97318390276254),(399,1148524020469407897),(403,574462515688375871042698674200),(404,309517654545131344501689057300),(413,19042721724462630468452358),(414,36573806527533112722227245),(417,163424709612943488351884935172),(418,2324550989006577582086),(423,3456909541808766084312813706835200330976124978),(424,66524815925280),(425,9187451432342023209032),(426,614075690361886853051016216620),(429,16979820572),(430,125354795032604),(431,139101174472748),(435,16040419431),(446,136901614182424),(447,833265447134494760),(454,487301465229116226523973276949975228530692),(455,591805767120020445554191818920),(460,1121524412400320584),(461,14611532742963090702365),(465,106115422855325),(474,623978303760381189603921281068),(486,139100905775148),(491,1697917539436732461),(492,1441187618846138397),(498,16711885001),(500,1148524020469555370),(501,517288350901207519254389596864458958979078),(503,7932969247590541803664),(508,846779546565206189),(519,10330573032681254363144),(538,7261357679448126950716917101412356),(539,1148520721666203814),(542,6287710403957583072697317876432900),(545,4612231009512469315613),(546,11953940561512800755716),(547,8449599696438547783828),(555,179226167279687),(556,179227241021511),(557,179227241136199),(558,118210990497894),(559,14362935495),(560,14362927207),(561,130857454583910),(570,869299193969549478),(573,127556637737062),(577,130857454321766),(579,197369720045616),(584,11275305000),(585,1783450743219552262),(586,222658218786882),(587,1535796200665292868),(589,563006585048694843),(591,10330573032681254363156),(592,207265190248496),(595,9297978736455878959163),(596,217710416461890),(597,55012323461460085367480360),(599,163424709428498565612926271492),(603,1513254010118275088),(604,14027399313),(608,12617996333166656675859),(613,117659891892310),(622,14362001492),(627,1878069770868596777),(630,1540282755513507847),(631,8560118005452542083217),(634,77076142272404161912217757),(635,8191327264457341788313),(636,14020552419000424833116),(648,14564384981),(649,7933059319583089041556),(650,14564384969),(651,16711885015),(652,14564384921),(653,1765436344710070278),(655,9187528005630316191846),(656,14564368585),(657,16711885013),(658,14564368537),(661,14564270233),(662,2072797),(665,121510532145350),(671,59157542131308132142980326755477463046),(673,1657385141381111849),(674,3911128624576359579676),(676,1810645),(677,14832803997),(678,1810589),(679,16980353052),(680,17114587351),(684,563016481123377188),(685,1827031),(686,2089183),(687,1826975),(688,17114587295),(689,14967038111),(690,14967087313),(691,140202229817494),(692,4612231013362706350116),(693,14832836817),(694,14967054545),(695,120960776274080),(696,122060556402833),(697,999920078052524192),(698,122060556402848),(699,122060556337312),(700,968384431072108646),(707,1891572323413663789),(708,14905446649199623692322),(711,11437445232199628939305),(717,130855172620390),(718,4612172441275964211226),(720,990906280721260697),(722,1805968741356404742),(725,131407277514854),(726,131407277252710),(727,495233748711197223085636001940),(728,128106594902118),(729,136904835407974),(730,1049464070926041191),(731,140203772993638),(732,972895730502123622),(733,10920720216006859235363),(734,8449433037409784758374),(735,7464738872983770971631822370799664),(737,1148545460073734246),(742,869295343665283174),(743,68727597735995),(744,1071984269093052518),(748,1441187617638162457),(750,1148535564469084262),(751,140200685985894),(754,1333121018059104294),(755,1333090231464960005),(756,1711436585059000412),(758,208915598762029),(765,7707625164925969295193463742136326),(768,1841997538375368710),(770,139103523274797),(773,2251535652839837332216208691347460),(775,224307486228546),(776,1648378493627318318),(777,968384433085423718),(778,8412580083309285474341),(780,7221072669752793914042861887438929),(786,16980295766),(795,302088503152099492075334344726),(819,227807566732857324108715163656),(826,842268249416818790),(832,14351864145614343290884),(833,213862125764674),(834,14499438098204019703812),(835,216061149020226),(836,220459195531330),(837,14647012050793696116740),(838,14500744178934093463588),(839,562166743030464524734323716443822037712900),(840,17047134332),(841,32039338422149743168847878),(842,126034243333491482748854292),(843,21542936664),(844,3481897),(845,1072075720836780154240993820696),(847,3547417),(848,1711436584656003117),(850,3252489),(851,2760969),(852,2080892),(854,114857251049329201851498560),(856,309521582262651387704519131161),(857,19344510362924130330869766),(858,1878068121400131634),(859,163424709428498568361369796612),(860,1896082519909613618),(861,56826565858344053000806811550511120400),(862,3481929),(863,3481959),(865,14647102120587623063570),(867,3350807),(868,3813592142563889999606603900427650984375795716),(871,7708107968794513469805570184945670),(872,208915598884965),(874,1603340297994346537),(875,7464194160323911249295026306613254),(876,94905178124557991190765603),(878,9408839397669856608409),(879,3547421),(882,940872211592954338601718759430),(884,3481969),(886,3252517),(887,4538444037067868143652),(888,3350821),(890,1328622920084013102),(892,3449129),(893,3088681),(895,3547433),(896,14610114065644726231046),(897,1148522371202113639),(899,9408681751889541537939),(901,1121506270660337766),(902,37783433354926297895436300),(903,3547437),(904,3383607),(906,3800322047248498573353),(909,3547447),(910,3383611),(911,51509349569727833335590680667038547972),(913,68727597736028),(915,32039338422151393174601734),(916,15237573608719084118071),(917,109412279795844),(918,93701159931524692765384726),(922,3726688201035088969732),(923,6308044813994540255788253755678740),(924,12544348967910376710169),(925,3252549),(927,3252551),(930,3514697),(931,3514711),(932,131403519107230),(933,792301272474811057277298212870),(934,7707625157369481941825281084080134),(935,954873080286224409),(937,1697249090063535636489),(943,13909408032113864384580),(944,3449173),(946,37782916756040584928665625),(948,3383639),(952,864793391426134080),(953,4612140932571649671200),(954,815242252061605928),(956,37782658398028115369861142),(957,139648849559684),(958,851279839670779932),(959,1026909785281298532),(960,729668911339962396),(962,36573732682008922880770068),(963,3449189),(964,37783433332437439970910249),(967,761200156850913382),(972,13540234422471194910724),(973,792310339529215201428124139526),(976,8560118009301034098824),(979,98966919331972),(980,864780198695960640),(981,1860053722890649650),(982,1116981777828708472),(983,881443836152347388885768126468),(984,1134996176338190460),(988,62870636635070971071570060),(989,32039338422143145293692932),(993,1026913082406707240),(994,59153181363716072838296355213930446852),(996,25569468504),(997,15237560102869279588402),(1002,51508923621792879963710693824400588804),(1006,963880281621602393),(1008,1736788),(1010,107598862544213225643982853),(1012,7933005282983690838118),(1014,4612235524108286861341),(1016,106115556016156),(1018,855785096552456294),(1019,1071982616738316390),(1021,9408668240538890272870),(1023,995414279334731878),(1024,4612231000716443344941),(1025,1333088032240377873),(1027,7121289988699245977733),(1028,7121285486199130292377),(1030,8560181062994285076582),(1031,1333105624627855377),(1034,855784545856987280),(1036,1031433178601300070),(1038,89464311009554755215458329),(1050,2190750328890856913545230352433220),(1063,4464598502981348368429),(1066,262466260354246198488297783302),(1080,7708107968794144530410048858595334),(1091,14611532742961547198509),(1094,869299193835266217),(1104,1805970391362158598),(1107,16040583271),(1109,113945870481970540329541638),(1113,140200686117008),(1115,206716306907161),(1119,58337681405930114869600409),(1128,136902688047273),(1132,12483231802),(1139,175926222856224),(1147,65289853441459620326613142),(1153,7969961824276283056281),(1156,7896161293195117494297),(1161,869299194305052829),(1162,1657439570226421801),(1163,869299194237943965),(1164,6003848280394318659732448968122391),(1165,4612231010613926928420),(1166,37783396272296312646639622),(1167,563016480653541412),(1168,12953436321),(1170,9408708775686396289185),(1175,463906499706937385),(1180,544991085886545961),(1181,6752323574879495544935),(1182,869299194305093801),(1183,309521885785481981305291120669),(1184,68727597391917),(1188,122059750637661),(1189,9408708777335932256425),(1190,55617340025843423485517960),(1194,846844682090604492249562013718),(1195,1612345298024587311),(1197,9408708773487171707040),(1198,60755311598653848641806438),(1200,4612231013362572165208),(1201,17047134377),(1202,68727665008748),(1203,11437373172956055093279),(1204,208915598770235),(1205,562993937846214697),(1206,3416405),(1207,3547457),(1208,3481957),(1209,1148524020402397353),(1211,36573216159653064411111469),(1212,66524816064544),(1213,3383655),(1214,15385147566807594008612),(1215,33249445000048514215288873),(1217,136904097587398),(1218,3416445),(1219,140200551866512),(1220,544971293200875552),(1221,77076142290416910214611088),(1222,140204444410054),(1225,1711489362825265260),(1226,108210298332287598609088534),(1227,4612231009513542885417),(1228,7896107249999589056584),(1230,14021128846212858413101),(1231,534855083523274103454310801556),(1232,13208364209366475661353),(1233,126034501646459158531842116),(1234,1697917539570991142),(1235,4538444038167513989158),(1236,855784546662424678),(1237,3449209),(1238,855784546662293651),(1239,102763306898245296610058260),(1240,107599010176711510360522820),(1242,7859182271293690118280),(1243,8449514108801221181593),(1244,977391630326628438),(1245,12147720276),(1246,833265447134036008),(1247,881516070650809633275095195721),(1248,56523960567554251311480934),(1249,206716306907221),(1250,1117012014868136008),(1251,101716168220792),(1253,544986138285875268),(1254,4464508429339667759124),(1256,27918278744),(1257,959366236768223379),(1258,14020088513050138288157),(1259,217903139613466025860607934472),(1260,1711436585125978141),(1261,140200551833744),(1262,12544330953511867547668),(1263,574473094970082794893887996036),(1265,3416421),(1266,4612181469918313087024),(1267,106114751733918),(1269,828762948092846230),(1270,828762947555868816),(1271,106114751766686),(1272,563016480049528891),(1274,267425577478563626761878913092),(1275,140203706032311),(1276,4464575992130372706340),(1278,208915598639163),(1279,1711436583582261277),(1280,66524815949856),(1281,32644797613785568709779494),(1282,855786745685713050),(1283,269901456376331069369736019972),(1284,32644797613767974040444964),(1286,2924665),(1288,1148519072331456665),(1290,8707705475438841536675),(1291,136902687924377),(1292,544983937786036272),(1293,869297544769233046),(1294,113945058982869930598899785),(1295,9150314727822211350612),(1296,98966852280348),(1298,1148520721666203798),(1299,869298094726308013),(1300,869297544769118365),(1301,102815948365981),(1302,207262304419888),(1304,124824727087445609443172371),(1306,11585104753182225391642),(1307,1657393387718156329),(1308,855787295844180131),(1309,58337459977440638203617416),(1310,1396220891536703510),(1312,12617996333166656921622),(1313,1441187619047350281),(1314,128107467563177),(1316,1603340847884836900),(1317,9334921798841265365145),(1318,7121289991998519222432),(1322,1333090231465050120),(1323,999917878961758361),(1325,563017031751606360),(1327,126035128835755465431875604),(1329,855784545856987238),(1330,10920936392637465042980),(1331,14021128846213328445476),(1332,563016480653541464),(1333,64987179224166896868991112),(1334,4612172442925231693872),(1335,562985691509088301),(1336,11437445230550093021225),(1337,206716306792473),(1338,968375087236694169),(1339,140202632290448),(1340,855785096552505507),(1341,3514649),(1342,13134644785966536302633),(1343,6789194545579406163977),(1344,208915598368813),(1345,855785096552456355),(1346,7969898772229010817093),(1347,206716306890825),(1349,1396148323769114649),(1350,101167351193639),(1352,1643036129143503411737708472762374),(1353,12544240881519320178708),(1354,881516070392496665598372380692),(1355,13134568224771998818340),(1357,13134568225872584286281),(1358,17047134292),(1359,1441187619047448601),(1360,544986138285875220),(1361,1711436584656273453),(1363,20871848024),(1364,195720318328899),(1366,11437373172956055093273),(1367,68727665008741),(1368,563009333223882800),(1369,563017030879019056),(1370,139650123964441),(1372,309521886043736399437541646361),(1373,990906280720965785),(1375,68727597793339),(1377,13134536690777708666921),(1378,4612235516962333802532),(1379,4612172462718655553572),(1380,10920927377740957687813),(1381,1603340847750127651),(1382,881516070392514679995069865989),(1383,163421384956286111873895546884),(1384,911234489611508778457467584558),(1385,84628054247692739853574152),(1386,1697925785773776937),(1387,84628054391824420939399176),(1388,869295895366516764),(1389,66497856896837421186056339),(1390,842268249215500451),(1391,4464566976134219333652),(1392,563017031751532632),(1393,563016480653156393),(1394,869295344202227814),(1395,12617969311019002544150),(1396,12147687524),(1397,68727597793372),(1398,563016481123303512),(1399,563016480049528877),(1401,36573474427592991599681561),(1402,544971292999606320),(1403,60755311598652749063069798),(1404,4612235513112969158692),(1405,7121289990347640987785),(1407,7416419872882147139732),(1408,563016480653541421),(1409,815237302850527260),(1410,999917878961709203),(1411,13134536690778379681813),(1412,9408681745840482754707),(1413,7121289985950198530201),(1414,9408708775136103604384),(1416,999917878022242449),(1417,999917878022185105),(1418,563016479579529245),(1419,886458769287655812822064316457),(1422,11678261401),(1425,140202162692294),(1427,963853891261898837),(1429,869299194036617369),(1431,4464598510128509558820),(1432,140203706007647),(1434,12617996332616766644249),(1435,4464575984432985718806),(1437,1612349146651205670),(1439,7416419872882147139734),(1440,1148548759414038623),(1443,117659959255191),(1444,170436516528135),(1445,1396148323769245737),(1446,10920927381589718278152),(1448,2039932),(1449,10920720214357323309064),(1450,1657384041869320233),(1455,999917878961684551),(1457,175926223028265),(1460,16980574328),(1461,1015928),(1462,12544200349672429264915),(1463,90673421170501635002310673),(1471,9335169495721661759640),(1472,2072696),(1476,16912449656),(1477,1657464863356452912),(1479,233662260805680),(1482,14429880383),(1483,10920675176161690656776),(1485,36573991003988746660323369),(1488,1261056275853246471),(1489,104465886920727),(1496,1711436586065502285),(1497,6936804533563640979589),(1503,1860086709849972795),(1505,24483552076567813023670276),(1507,1333162799232499748),(1508,1531272257522393108),(1511,14499438109751106387972),(1513,111232096331939019871346729),(1514,544983937785864224),(1516,911156512715398862081391575056),(1517,1261056276323049479),(1519,463926290647719977),(1522,1333091880732508165),(1524,824258248752439446),(1525,12544457061998149673033),(1526,105564659392553),(1527,17114710079),(1528,9371423412789482602512),(1530,16979787800),(1531,1513254009849815056),(1533,17047134308),(1535,119988322832710093093519364),(1537,1148524020201087126),(1538,1148524020133961878),(1539,1148524020133961894),(1542,126034243333491479996997637),(1544,732949363068065809792615391240),(1547,212947450041573385342862540804),(1549,105565263790144),(1552,563016481123270715),(1557,1603340848153272388),(1559,17114194087),(1561,1715938534814793778),(1562,1135009372893569078),(1567,7121289990348245041297),(1569,1657385142790258733),(1570,12617996333166656921670),(1571,4381530368342877992108847482986632),(1574,13134644785965663854597),(1575,128106528039079),(1577,8560176560494236450949),(1578,25502392427),(1579,55616823422429918951276689),(1581,1711436585126092892),(1582,114861087508179586625798212),(1587,10920936398135492943908),(1589,5940414601067699380272),(1591,175934678769712),(1592,118780098020886115820675078),(1594,103366957998189880329822233),(1602,4464598511229095051300),(1603,108210298332287599078989865),(1606,202317387407369),(1608,3448953),(1611,7969822189595405746312),(1612,65288746528717261757423752),(1613,175926222757905),(1616,4464508408995950936100),(1619,6789194545579271716903),(1621,4464598510128710705188),(1622,107606942186586264648130580),(1624,208915598762085),(1625,309521885785499997353873580077),(1627,105015105847459),(1628,544983937785896992),(1629,12618117933655130808342),(1634,2039892),(1635,6789217065776431997081),(1636,1878069769794969629),(1637,1603350193733672996),(1640,1603350193599430724),(1645,563017030543646756),(1648,309521886043794948981678317636),(1651,140203705983159),(1653,229256563884124),(1655,869298644011819109),(1657,1711436586065633372),(1659,869297544769233062),(1661,1657385143259897873),(1664,4381530368342878032642343640907921),(1666,302086991478316143573624832025),(1667,76774906955189633609343124),(1668,7121204404911619604625),(1671,9297974255401676275756),(1674,881516071130456509336536031252),(1676,37783396461462342618226708),(1678,98967321321521),(1679,75263602228335191608819848),(1680,1135043453593165925),(1681,1135043460841013357),(1682,1643063366544856558554850835611652),(1683,136904835653801),(1684,1396170314471628838),(1685,1441240395807178800),(1687,1396146123604959251),(1688,544994935452770340),(1691,11437445230550092947478),(1692,828762947891437715),(1693,869294244891959449),(1694,309521886043754414385807376452),(1695,309521885785499997353873653833),(1700,1711436585125912605),(1701,208915598516253),(1702,208915598581837),(1703,103366958029716727928602697),(1705,1657385139233234953),(1706,1441187618846335024),(1709,125357748953225),(1710,17114521790),(1713,64684541958910217108775064),(1716,1039945804476967102555913912412),(1720,563017031013466160),(1722,905319193217540233),(1726,9150314730021503279224),(1728,175926222970927),(1733,9150400305012298367096),(1735,9150400301163202388088),(1737,1540348726211158023),(1740,1441187617906696224),(1742,66497819971831223402340500),(1743,7379400247656378327068),(1746,4464535452587035107350),(1756,7221275663808132390701008557531177),(1763,125357748953229),(1770,13208364209366676987945),(1771,60755754297986471634763909),(1772,10256772556582583205911),(1774,846777897162416149),(1776,970648357720847341953768554518),(1777,1144013822027309205),(1780,84628054382809525573066757),(1781,6678482553739794333720),(1789,12544330956260780974100),(1790,6973684503757633945628),(1792,13134644787066249584713),(1793,12618036868861838139465),(1794,196819964190787),(1796,815246651652546713),(1797,68915450200581002192322588),(1800,11806208975237772714001),(1801,102762421305909871135793181),(1802,9297974257601974780028),(1803,1657385142790397997),(1806,10920801280799883444249),(1809,16980033590),(1812,14020088513049668526157),(1813,41210530464962942217978345482055991416),(1816,206716306890777),(1818,6678482547139234070556),(1830,7464194143701107442617580316196870),(1831,2072676),(1836,6789122479188201341017),(1837,1441256888481456169),(1838,1441187617638162449),(1842,103916398542876),(1843,6973684503756694421532),(1844,229256563998821),(1846,968378385771700377),(1850,841835800446736092254993391645),(1851,905332938588864598),(1852,206716306907209),(1858,15385147562958430838861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac303897f00c5 0x227c04988b08723 0x1c4c3c88b16872f 0x15f4330832d0d6a) (w 0x1c0c1c886788787 0x22c41e188d907da 0x2dac66285ef097a 0x22a42e588610c9a)) (q (w 0xe5c452865d0b8a 0x225c44f865d0732 0x23453b439186a6 0xfb40608916872f) (w 0x1f5421c88d9091a 0x1ce45b684d11086 0x29c38d896d181a 0x2cd4052876f0ed6))) (q (q (w 0xe5c2aa85610aca 0x12f408c82eb0a76 0x229445485df0a02 0x22c4009863b198a) (w 0x2274326839916a2 0x20941a98897113e 0xe441c18861070a 0x1f9c5b682488027)) (q (w 0x30344c2896d113a 0x278c2c9843f1596 0x262a124c5ef0afa 0x1fc404e80a303f2) (w 0x14ec2a082eb1086 0xfc39642eb80c6 0x255c4018ac90c0e 0x1c4c3c886f71baa)))) (q (q (q (w 0x22921e1c57d04ae 0x22c412485010126 0xbae17588b08493 0xbac12483c31161) (w 0x209444f889d0fce 0xd4c44b8bdf070a 0xe441c188610026 0x124a009cb51198a)) (q (w 0x4c18c42498e7e 0xbae1d58a268027 0x16dc18cc4871ba9 0xd4e1ff86790c0e) (w 0x15740adc15b0cf5 0x34742f78a6d11b2 0x22a43268b6b1162 0x225c44f8a170c76))) (q (q (w 0x1c412865d06e6 0xe46009889b198a 0xe21a9c35311b1 0x122c4ef8489018e) (w 0x31e4ed83568073 0x31c44b892f06a5 0xd4e2f788b1185e 0x19e40e38367074d)) (q (w 0x225a0e3c9870cf6 0x71c44c892f1422 0x71e4588353014a 0x347c1e98d2b14d5) (w 0x181c258896f0cf2 0x2acc21c88970fa6 0x126c49786d11ae2 0x1b42f788b10cc2))))) (q (q (q (q (w 0x172c4308d1d038e 0x1c4128399113e 0x2dac31d88a9198a 0x196c32680131136) (w 0x121c59d41c78722 0x10dc673824f0c0e 0x18bc734872e86a7 0x19e41e9871516c6)) (q (w 0xd4c44b83190c0e 0x34742f781c711b2 0x196c1cc85cb10c2 0x18ec5b588a90722) (w 0x4c44d88b1113e 0x12c42b740138c9a 0x18a429d8b1d038f 0x261437483ff0ce2))) (q (q (w 0x29b4397873311b2 0xdf44308d1d16c6 0x193445883d3027a 0x134424b8d3e8633) (w 0xd4e27e84bd0876 0x33442cc801f0e69 0x1af44b884c108ee 0x17bc3ae87630ed2)) (q (w 0x18ac4f18cd0803f 0xc443148ab30f46 0x2a4c06f8d9d00c6 0x1f9c2b784b1003e) (w 0x14ec27e85ef0876 0xd4c2a088430a7a 0xd4c2a0884303e6 0x16ac18c865c86cf)))) (q (q (q (w 0x26346ae86770142 0x22c400984650aa2 0x155451085748633 0xd4c1b3853b0a82) (w 0x2dac2f78319114a 0xc66009864d198a 0x21842d989c70cb9 0x1b443e9896f16c6)) (q (w 0xf54330864d0936 0x19345b583191132 0xc660098cc50876 0xd9e51489d51085) (w 0x12f4452898d1161 0xd9c44c832d0f56 0xd9e2be85ef070a 0x19ec216856113cd))) (q (q (w 0x198445888d907da 0x1e0c3c387cd06ce 0x193405085b51536 0x17bc0ff838508ca) (w 0xa3c21643679152 0x1e1c1f687a50cf2 0x198466888b111b2 0xdf62f7843b0c56)) (q (w 0x5aa1c8c53b0add 0x13f4061801f17d6 0x158425888a5014a 0x15d42b785550aa2) (w 0x177c337853b0a7a 0x10ec3f387cd1162 0x13d200fc5ef03fe 0x15d4421856113de)))))) (q (q (q (q (q (w 0x3fa1ccc53b0a82 0x13f4452898d0aa2 0x10ec2ef839919c2 0x18c458865d0026) (w 0xdf400f87871586 0x17bc1b385b310c2 0x226c1c281ff0cba 0x225c5b58cc50632)) (q (w 0x7e45480130c9a 0x22c41f9838f13ed 0x4c232864d021a 0x3fe00f83730cba) (w 0x5ac3d180df0d29 0x15bc25880c30c52 0x12f427e83530a76 0x347445281fd0bde))) (q (q (w 0x2dac009851f0ff6 0xdc1b9865d198a 0x11942da864d1162 0xdcc32e88a90026) (w 0x7c07f889b006e 0x3fe1d58062803f 0x43617e830d0856 0x209200fc199003d)) (q (w 0xacc44d4199800e 0xd2419688988567 0xd0a18cc3d307da 0x25ec4d089950b0a) (w 0x15da1b3c2570e22 0x13a423b85550962 0x1e0c3c587690e8a 0x134429d853d0f8a)))) (q (q (q (w 0x4ba1b9c43b097a 0x33440d784b50c66 0x25c4274814f08ee 0x1d8c3b4869f0d7a) (w 0x7e41b9875d0ece 0x3a407080e71086 0x22743f3805b13ae 0x4be21d8119097a)) (q (w 0x19ec2e185610129 0x22a204ac5b30706 0x254430863b025e 0x227c29188a309f6) (w 0x229408c831907ca 0x22a204ac2b30a2e 0x1dac31d89e31c02 0x148c451809518ea))) (q (q (w 0x145c45283e5113e 0x38429e8734812b 0x134466880e90633 0x12f44b689e31526) (w 0x1c4c04a43738876 0x18ec4548b5106e6 0x148c45184fb0fce 0x145c45283e5113e)) (q (w 0x2541088896812b 0x280c2d640958566 0x27dc45485ef049e 0x18ec5b5865d06ae) (w 0xacc326836d07e6 0x2daa1b6c0950026 0x1dac31d88a906e6 0x141432687e718ea))))) (q (q (q (q (w 0xdb444b80950026 0x4be389812e86fb 0x2dac2d9837310c2 0x141432687e70cba) (w 0x22a41b688970026 0x254159837d0c76 0x1f9c1b9812e86fb 0xe0c4308b510a0a)) (q (w 0x225c31d88a906fa 0x25400982b306da 0x17bc41a412f998a 0x263445484530876) (w 0x14ec258863b16d6 0x22cc10085710132 0x18f4451850b0cf6 0x4c159864d0aa2))) (q (q (w 0x4e09788a5012a 0x18ec009801f1049 0x181c5f78d288027 0x1c444bd85a90b4e) (w 0x25608d84d0803f 0x1d0c4f18c0d0235 0x142c21d866708ee 0x303404a411b80b6)) (q (w 0x142c21d896d13c6 0x4e00988b0812b 0x4be0fb84b90ae5 0x2262159c9870cfd) (w 0x181c09782b30382 0x1edc4bd89850b46 0x22a42be86510f6a 0x114c457854b0c8e)))) (q (q (q (w 0x4c456855109e2 0x191c22188a8825f 0x4c45688af113a 0x39dc44f812f1086) (w 0x227c27d855109e2 0x228c28388a50a1e 0x22c400988ad0a1a 0x22b428688a30c86)) (q (w 0x127c0a5412f8026 0x38a42a087bb01c2 0xa9a1b6c985181a 0x4c456889d0fce) (w 0x2dc427437d8622 0x25bc0d58307070b 0x1f0445581eb1b4a 0x154445289c309fe))) (q (q (w 0x17dc188837d000e 0x4c456889d0fce 0x1944456438f8aaa 0x181c67d43998026) (w 0xf4c1ee867f0d26 0x104420c85ed1a9a 0x25bc4c286e9060e 0x17dc3e087b70f7a)) (q (w 0xe3c1cc83a78622 0x22743f3837d1162 0x1b0c180437d9136 0x10641ee874c8603) (w 0x1c05b438f8826 0x1044153862907ba 0x17dc18888ab1972 0x25bc18387bd0dd2))))))) (q (q (q (q (q (q (w 0x183a153c6530f82 0x1d2c300817f1a92 0xc3e208830f0bda 0x6be0d781ab12a9) (w 0x1d921ccc5f70c41 0x21dc41f84bd0bee 0x21d4593886f1042 0x8f611e80628757)) (q (w 0x1d5470e8bf70c45 0xd0c34083050c1a 0x10c2f78acb0b26 0x2b24401857d0222) (w 0x1c49143c384ae 0x1c41b43e59066 0xe5e2ae839687e3 0x37821fdcadd0f59))) (q (q (w 0x78a204c11918e2 0x225a0f1c5a50dce 0x154436e4449806e 0x4c32988ac889b) (w 0x11466488586889f 0x119e13485b109dd 0x14c223cc45d09e1 0x252c49e447d8972)) (q (w 0x12162f98b548903 0x18a243c30d1885 0xa446ea43c98792 0x12dc300875a8913) (w 0x6c624481b08917 0x2092246cbf51075 0x2f9460b41b18362 0x1ed445b448f9c3a)))) (q (q (q (w 0xc14124449792f6 0x11c2478457022a 0x26842d489950b0a 0x1c444bd8d2f1c0a) (w 0x1a4a124c2571006 0xd9c01484770966 0x16c70e881d060a 0x10c08a85830a1e)) (q (w 0x38144d088030492 0x25ec37f8745132a 0x1ed43e087bf0e22 0x10e0d882570ca2) (w 0x141c24b8aa71329 0x6c402182570232 0x22fc10c8bc68087 0x8ba0d8c3bd1a76))) (q (q (w 0x1a94249422f8e22 0x8bc1488c868493 0x11544d28e788523 0x11ac124825886cf) (w 0xc5431382870166 0x238a247c04707b6 0x8424bc9dd0c8e 0xd14123868b003a)) (q (w 0x25b43e086ff062e 0x349224fc6510f6e 0x189c5f285f50166 0x1f0437f849f0c42) (w 0x127e32887bd0dd2 0x1a2c00e8029092d 0xa1c18b8345048e 0xd9c08e849f050a))))) (q (q (q (q (w 0x25b424488e511d2 0x26842c28e050f6e 0x26540db848f008e 0x1ed44bd85a9045e) (w 0x1f0437f87bd0dd2 0x10c09e82910ca2 0x1924451434584ae 0xddc59543678c8e)) (q (w 0xa44ee83671152 0x10c08e868b003a 0x1edc4b683d30912 0xd144d085851c0a) (w 0xc5c24982fd050a 0xa441178995036e 0x1f0437f8287060a 0x1ed44bd85a9008e))) (q (q (w 0x8b200ec2570ca2 0x1bb400e81210002 0x228418284930d8a 0xa14143830d062e) (w 0x26842c286330912 0x8bc4ca81b7008e 0x1bfc3da897b0b52 0x4f414886510f82)) (q (w 0x1372000c04304ae 0x762368469139a 0x96218bc3171aa5 0x17d423584b70d4e) (w 0xd1618b86210c4e 0x187425b849912c1 0x187c2fa872686cf 0x381422b84e306ce)))) (q (q (q (w 0x1d6c3a089a10b06 0x1bfc1a283050c02 0x11c021813d0f82 0x1ef437483170b52) (w 0x1ed44bd8995036e 0xa4411782570ca2 0x484067801c860b 0x2284362830508aa)) (q (w 0x11c0db8001068a 0x16a44ca86330c62 0x25ec37f86e91342 0xa443da87c10f7a) (w 0x4f412b8651045e 0x122411540018086 0x191444d40018002 0x11e1bb895a803b))) (q (q (w 0x35e0b480d702d5 0x1afc2d484530a65 0x2e5414841b78e2e 0xf54477422f8002) (w 0x8be324822e8523 0x8be1178489128d 0x6dc69b810f0acd 0x2c742ba83d304ae)) (q (w 0x15446ae867705f6 0x10c0008519045e 0x21740d888b08003 0x95c3e086ff0522) (w 0xcb43888a7107a6 0x1edc4c289ff0f6a 0x7e2cf801e8087 0x6c66ec86c70c1d)))))) (q (q (q (q (q (w 0x2ec40d8801f0d69 0x261412b834b0c12 0x2efc021813d0f6e 0xd0453883e10cc2) (w 0x419687b50e22 0x207c08c8852803f 0x10c1e089128087 0x19f42a8856113de)) (q (w 0x20f44018bf08087 0x430486ff04ae 0x226c1e18c1a8363 0x18c0d880431056) (w 0x27fc00f8bb11502 0x1f0437f80010c0e 0x1ba43db898513c6 0xd2c5a5858f0f7a))) (q (q (w 0x29c41f083d304ae 0x1ed45df832d0e22 0x159a00fc3410cc2 0x6c647188e50a22) (w 0x6c40218d4b0d25 0x18c08781191006 0x3d422341b19502 0x1eec41782030a42)) (q (w 0x2f944078825023a 0x1a4c41988370a76 0x1544368866d0e4e 0x20c4021867d1a96) (w 0x2a0403181b11056 0x198430382570c12 0x1edc4c287c10dfe 0xf4c5a48b4b0b1e)))) (q (q (q (w 0x1c441a58a7107c2 0x1ed45df8257065a 0x251a021c3410cc2 0x20f449683c30c8e) (w 0x1f0437f80010086 0x1ef437487b713c6 0xcb438882570696 0xd0433087b5177e)) (q (w 0xc40394043803e 0x137c0b1847f0186 0x14942a580fb0ade 0xc447b88428063) (w 0x1ce3f081ff0a4a 0x238c42481f30061 0xd2c087827b00e6 0xc619687b50e22))) (q (q (w 0x4842d384e50f55 0x1bc411680050412 0x183c1408be50d82 0x2a046a5861b0d0e) (w 0xc4368866b18aa 0x2efc00f8043027a 0x1bfc4bd80010cc2 0x163c3db89850f82)) (q (w 0x1ed438882570696 0x1aa2002c32d0682 0x4303800501e2 0x1ed43888a7107a6) (w 0x4bc412401f865a 0x10e00f86508063 0x642039c2cd00c5 0x30e14a829700e2))))) (q (q (q (q (w 0x18a06ac0d51495 0x270403140f1855e 0x1e6c0dd829881eb 0x486296844c823b) (w 0x15d20c8c0e71541 0x285403141b18a32 0x10ec3af8a86836f 0x38456942098a12)) (q (w 0x1a2c207849281c3 0x88469b830b05fe 0x207448c8e1d16a6 0xf8a116c25700b6) (w 0x169c22b8b350376 0x1cf40038633065a 0x2220ddc2e70e4a 0xd2c08a83430616))) (q (q (w 0x88434282e70376 0x22610d82571a5e 0xd342d3811908ad 0x1a1439e80891a52) (w 0x95c69782210436 0xd2c5e781ba8113 0x21c029803f1a6e 0x8b404482850162)) (q (w 0x25ec3b480010a1a 0x34bc3e086ff0d3e 0x95c71887b50e22 0x14e05a8062807f) (w 0xaaa02bc057172d 0x18a044c2bd12d2 0x2d7c0d940ab8156 0x2c65388d37021e)))) (q (q (q (w 0x33dc50d83a90189 0xeec03140b587ce 0x6ce1e38062822b 0x18a0ddc3b700c5) (w 0x8e40314221864a 0x8be1918062845b 0x18a11ac23500c5 0xec403142398476)) (q (w 0xa161dc80628477 0xf3a148c2b907a1 0xb5403142978572 0xabe16780628557) (w 0x18a15ec2d300c5 0xae419542138426 0xb3e1908062859b 0x18a158c2b100c5))) (q (q (w 0xae404240838106 0xb4e18e8062810b 0x18a156c2ad00c5 0x204031407f80fe) (w 0xb5651d80628103 0x18a17fc3f900c5 0x20240314305961a 0xc5e4f780628617)) (q (w 0x18a18ec2b917d9 0xae4178432192b6 0xc8e502806285e3 0x18a192ca3900c5) (w 0x28ac031432b9a0e 0xd1666380628687 0x18a122c24500c5 0x3824031434d9c56)))))))) (q (q (q (q (q (q (q (w 0x7260e4806286cf 0x1ab21d8c2b90c29 0xae427c43b78572 0x92e15c824a8773) (w 0x18a175c2eb00c5 0x13c03143bb949a 0xf0633a8062809f 0x18a1e1c88d00c5)) (q (w 0x201c031431b8636 0xf3e5d98062878f 0x18a0f0c2b903c1 0xe8c03142b99612) (w 0xf4649280628747 0x18a164c2c900c5 0xfec03142418482 0x11e023806287c7))) (q (q (w 0x18e4ff80911091 0x1eea048c3f111d1 0x2b2c615853d01c2 0x278c04a8c0d14f6) (w 0x16c28586f70dfa 0xc543b940e18876 0x6dc05d82bc87cf 0x11040748a9487e3)) (q (w 0x246048892681d3 0x22d445d8007104d 0x8ec08a88c887f3 0x12fc07184d287f7) (w 0x113621d87c4888f 0x11ae41780071209 0x11b641d80071255 0x4a13ac11f04e9)))) (q (q (q (w 0x18040bf44898c7e 0x94c12b8ac882ff 0x123e196843c84a7 0x2b12185cae50615) (w 0x2b6c1a644938bde 0x2c721a6c3431afa 0xfb4214449785f6 0x17dc55f88470efa)) (q (w 0x216c20681ff0642 0x122442c884306b6 0x1df41e883ba8643 0x1f6c00f803f108e) (w 0x38c4421840d1096 0x122442c8321103e 0x211c5408114803f 0x7c41f89730902))) (q (q (w 0x207c71887b7130a 0x216c24488590642 0x45200fc84306b6 0x314423803f9282) (w 0xfcc6038c03016a 0xd6c42d801f108a 0x7e24488591086 0x44238607013d)) (q (w 0x194441f8845000a 0x216400f837506c2 0x210c1ad885b0912 0xcbc3d5400590ba) (w 0x1f9412984c70012 0x34c454d8593051a 0x25ec388850d0afa 0x278c3e086ff0f6a))))) (q (q (q (q (w 0x61200fce310f6e 0xd941918325079e 0x94e1fe88431cca 0x29d2146cb031085) (w 0x4240168e6d031a 0x26dc061418d86ca 0x20fc3ba82c906f6 0x168c12782570c0e)) (q (w 0x2c1422b83a70b4e 0x18ac0d485510e7e 0x19c4335885d0a7a 0x119428c884b0fb6) (w 0x25a442387b512f6 0x211432887b7130a 0x1c40f84e1031a 0x21640028849051a))) (q (q (w 0x19fc42e418d8912 0x1c44058832187a6 0x181c32887b512f6 0x2c624488590002) (w 0x210a197c55110b9 0xa9c71a418d831a 0x1f6c19780b1107e 0x1c40f85191096)) (q (w 0x193c3db89e31536 0x2124146884d0a12 0x2c62448859000a 0x2c4422829310b9) (w 0x1c40f818d0142 0x2c642180051092 0x6e429e865f0531 0x380c57386710cd6)))) (q (q (q (w 0x1ed43db8769130a 0x212c4268d9f0c9e 0x122442c84ff051a 0x32ec3038b40831b) (w 0x2894127810f134e 0x25a43358847086e 0x1ed43db8769130a 0x216427f828d0c9e)) (q (w 0x207c1b2885d0912 0x210c0028849000e 0xa1a0dcc0b110a6 0x146c18a8bd5015e) (w 0x2be00082570536 0x2cfc0e786e51401 0x43c057883f06f6 0x9d434382991976))) (q (q (w 0x19ac29e862f0cbe 0x1bfc4c2818d0ce2 0x1f043db87110ed2 0x6e442286530f6a) (w 0x1f6c058885309fe 0x2124003881f1096 0xa342448859000a 0x6fc05240059086)) (q (w 0x1edc4b687b50ed2 0x2c61b2894c815f 0x16002835b10b5 0x105c52181ab03bd) (w 0x2f3c3718d37000e 0x95c5f2828714e2 0x6e61ee8692831b 0x316a0dfc6630f95)))))) (q (q (q (q (q (w 0x26144f18a7d0bfa 0x3f4032816a851b 0x1e04077833e854f 0xeee2b08316874f) (w 0xf460e685790021 0x25b454b8ddd1a29 0xea4024443793c6 0x2a0442384579086)) (q (w 0x12061ad885b130a 0x77c045861119f5 0x12540d686e70f3a 0x315420884190d12) (w 0x12662fb83111a9a 0x217424c84811091 0xd6c42d80051096 0x1edc4c287c112de))) (q (q (w 0x216432887bd0dd2 0x12442e44818912 0x120400388490efa 0xd6c42d8a81108e) (w 0x19443db89851086 0xc12024c48910b2 0xfb4490867b0776 0x210a182c3e901e2)) (q (w 0x7fc02343bb8c92 0xd761dd835c808f 0x214a1f4c457108e 0x1f6c2aa832f0d92) (w 0x1424488591096 0x35c3ff813a88af 0x1004036856f02d2 0x4fc33f82b3163a)))) (q (q (q (w 0x18a430384b108ae 0xc545658c4d0c42 0x1ba44f187b50ed2 0x14ac42280050f7a) (w 0x216c2f78437109a 0x216442187b706b6 0x4fe003881f0912 0x20fc11683c1074d)) (q (w 0x19241e78857027e 0x122442c8651000a 0x211c12988430476 0x2124003881f06ba) (w 0xaca09fc04907d2 0x113425b8457014e 0xfac345853d0eb2 0x1ed43b4884b0fb6))) (q (q (w 0x278c6268acb130a 0x188430386290f6e 0xc543de86e90bde 0x18021d3c35b10b6) (w 0x29c20b83490356 0x1c443ed82b30642 0x19443e0896f0f6a 0x1302159c48910b2)) (q (w 0xcbc22b88530a12 0x18443cf82b30aaa 0xcc425f829b056a 0x31343108607074e) (w 0xd6c42d85ef1596 0x278c3da87690e22 0x19443de86e90f6e 0x211c1298845000a))))) (q (q (q (q (w 0x122442c804906ba 0x4fc1bd883f062a 0x2124003881f1086 0xeec42b885d07d2) (w 0x22c02c8c10800b 0x16624e85448093 0x17bc65882cb0ce2 0x1edc4c280051096)) (q (w 0x215c24488590ca2 0x2144321864710b6 0x17f46104005800a 0x21941ba8898827f) (w 0x17bc2a083ea84a7 0x2b2c37a825c8567 0x278c2f280870daa 0x88c3e087b70dfe))) (q (q (w 0x2764002425d8be6 0x1edc4c285ef00a6 0x2fec4a9865115aa 0x1844220879880a7) (w 0x17cc2288599191a 0x95436a8223000e 0x1ba41408a650512 0x1edc3de86ff13c6)) (q (w 0x52423286510f82 0x1c41e8055118e 0xc24111864b125a 0x9564a3896310f2) (w 0x1a4215ac6510291 0x240440d82b51156 0x20f44b18055118e 0xc86325892d000e)))) (q (q (q (w 0x12c40038abb1079 0x1dec0418dd6865f 0xfac10c8439019a 0xcbc29d891f18ba) (w 0x65c31488dd0686 0x5d432289530bde 0x1ba418a8321000a 0x1edc3de89e3130a)) (q (w 0x1544638255056a 0x192c4968007107a 0x251c480881b081a 0x5d60a4896310f2) (w 0x237412ac66119e5 0x1edc4c283a3056b 0x12190c1490ca2 0x119448083210886))) (q (q (w 0xc8629d814912a6 0x258c43c80531539 0x7e400240538292 0x237400189ff03f3) (w 0x21e432887b7130a 0xcbe0a4892d12c6 0x142a084470565 0x20f4286832f0746)) (q (w 0x278c4b689011036 0x21e432887b7130a 0xcbe496814912c6 0x254c190864b0156) (w 0x1edc4c28541056a 0x192c49681490ca2 0x7c40a042b592a6 0x378c3bd82b5000a))))))) (q (q (q (q (q (q (w 0xc84325832f078e 0x9520a0c11512a6 0x52432887b7130a 0x9dc29b847884ab) (w 0xac41758217074a 0x24dc28e825511ba 0x1406f8541135e 0x50411a8d3b067e)) (q (w 0x192c496832f06ee 0x1edc4b680530642 0x5244b189530ca2 0x14e4778645022a) (w 0x14ac17b8afb02c9 0x191457189528283 0x21e44a3817500a6 0x4d2029c14912c6))) (q (q (w 0x34ec19741658bfa 0x1664002853b0432 0x240440d853f137e 0x19443db89e312da) (w 0x24b428489470876 0x17bc02989110292 0x251c325892d02ca 0x21e44a980531222)) (q (w 0x26c20b2c14912c6 0x244421d850913c6 0x254c32887b700a6 0xcaa029c9470292) (w 0x150400280f903e6 0x1c41e80530a76 0x237432887b709ce 0x594477881b032e)))) (q (q (q (w 0x258c43c894712a6 0x14e54e89010292 0x5260b28ab511dd 0x20f402a8053118d) (w 0x258c0b288ef0292 0x14e45886490c8a 0x85a02ac69b0f81 0x14dc2bb4149855a)) (q (w 0x5d62a5800482cb 0x14ac0388c99015d 0xab61a1800484ab 0xad61e8844b0fd1) (w 0x352c43883dd0d9d 0xc8639887cd1b02 0x10ba07dc0fb0009 0x3402195c2cf06be))) (q (q (w 0x12197c06b01ae 0x74c187433183e6 0x26141838413153e 0xc3e3e087b712de) (w 0x9ae052826b018d 0x14a1a1c64510ed 0xc4c29f435b944a 0x2a1c1cb886a8627)) (q (w 0x26ac4e1886f0a32 0x142a081d50f9a 0x5bc0bf435d90ee 0xe4c1ca866f0542) (w 0x5fe33087210f9a 0xef408a835d011d 0x20844338053077e 0x24c400886a86bb))))) (q (q (q (q (w 0xeaa049c86f00a6 0xd7409e809309c2 0xef41d4887710ca 0x193443383bf022a) (w 0x15040ea4093811e 0x13fc32987b7130a 0xd745408dfc86bb 0x13fc32987b7130a)) (q (w 0x27c21a1c343011e 0x21dc432835d8a82 0xd0c1e48e670476 0x21921a1c08f09fe) (w 0xe5e047823b162a 0x14242a8815b10d5 0x21bc003882109f6 0x15041cb829715de))) (q (q (w 0x14c047840d10ee 0x4840c483430126 0x21bc0038821081a 0x48604980530686) (w 0x208407c80bf0955 0x37f41e58877000e 0x21bc09080051cce 0x21b2049c0930686)) (q (w 0x1d32049c0930c96 0x26141ee841900fa 0x1f043db830f12de 0x4863e48a8080fb) (w 0x23a0adc4550379 0x41c002408f8c9a 0x6f61828052820f 0xa5e44b837d115d)))) (q (q (q (w 0x1ce18d823900e5 0x14a0eec1dd00a5 0x14642b942398aba 0xc3e33d8052860b) (w 0x21b21a1c0131159 0xa2a1cbc867000e 0xa2e1c983950542 0xe8e2bf85eb0b29)) (q (w 0x10ec21f84410d1d 0xeae0ff8b0a874f 0xeee28c856314ad 0xf2e58e8519133d) (w 0xc4a1f4c227140d 0xc4e284896d13c6 0xb1415182a50f75 0x134407580e30326))) (q (q (w 0x1c3c16889dd1c26 0x14242cc878d0f16 0x228a0c9c4bd0876 0x143448442c581ce) (w 0x22a468a889e87d7 0x1edc4b689e31146 0x1d3c16284138caa 0x6c62ad81b0882f)) (q (w 0x6ee0dd81f30699 0x7ce1bb83a90851 0x296a1a6c46d11d9 0xc445788990cc2) (w 0x8162c28204888f 0x1d3a225cb2300a5 0x23c422144578c86 0x2332236c457121e)))))) (q (q (q (q (q (w 0x11b400281810b9e 0x115c487855b0a72 0x191c09e890b0fba 0x115e3a785490e9e) (w 0x1dfa236c54d0009 0x24ec1224479824e 0x59e03681668903 0x59c0528c2f018d)) (q (w 0x14c475802d0a56 0x31e1b2800d04f6 0x243421d84fd09a1 0x150457484bd018e) (w 0x24ec1228345000a 0x24a41b2800d04f6 0x1d845b4894f0c96 0x127605f8932818f))) (q (q (w 0x198424e80c71ad1 0x1411d854111b2 0x24ec1228345067e 0x253c2c5827b06ca) (w 0x24a4574800d16d2 0x120419f40c78c96 0x9ec1b280c7022a 0x69400240c7801a)) (q (w 0x338429d8541034b 0x7f405880b91a42 0x26c27d87fb0876 0x236433080c7024e) (w 0xd9419f82450e0e 0x2ba4325892900a6 0x26c4e28b69129e 0xd9419f8245024e)))) (q (q (q (w 0x59e29581668173 0x10ec27e8d2319c1 0x198424e8167121a 0x8ec00288d90a82) (w 0x14c3fd80b90366 0x253c1b2864b1252 0x31c574858b16d2 0x31e1fe80528173)) (q (w 0x54c212435586aa 0x284460283f3062e 0x182a0a9c11506ca 0x2b34656833502de) (w 0x1d843c38393032a 0x35c43e387cd0e3a 0x348c14f83150da2 0x9bc0ab821707a6))) (q (q (w 0x37c006881311fa 0x253c33085410406 0x2a1448641578b16 0x56425e8a9309ae) (w 0x2fa4499846102aa 0x24a406f836514ea 0xa4c49941598202 0x28648680a1057e)) (q (w 0x10d42308a8509ad 0x1194295806d0486 0x2b340ac824f0142 0x1f344bd87610f0e) (w 0x24a406f88130f8e 0x3e400282030202 0x363c13581fd013a 0x55c4ff800d06ca))))) (q (q (q (q (w 0x14c016826b014e 0x3413d836511d6 0x1408089290a82 0x2e407c8d8f046a) (w 0x2da44a7835511b2 0x340a98052801b 0xc92006c0230172 0xf4c1ea88d90476)) (q (w 0xbac13b821680db 0xfc4052409d8562 0x9b41d281830c06 0x8ec32482b107c6) (w 0x8d4322800f002a 0xf5402388ea802b 0xcb414f839300a6 0x1f1c38e800d1186))) (q (q (w 0x15043248d230cde 0x2364330864b1252 0x14322894f002a 0x2d8a050c235068a) (w 0x11c029406d80da 0x1b405cc8eb008f 0x28410b826310ea 0x1f4c4b7800d1186)) (q (w 0x15043248d230cde 0x2364330864b1252 0x8d41a28005002a 0x325a00ac645129e) (w 0x16c4120831b0a56 0x2b3c57c406d80ca 0x21d4036890d0046 0x28d41c98b6302e2)))) (q (q (q (w 0x1f1c3e9871d12de 0x363c40988fd13fe 0xf543308019002a 0x1ada011c00d1186) (w 0x74c0ed8281189a 0xc841f386f90f0e 0x33415c80050a82 0x8ec19f8219048a)) (q (w 0x23f418a8a6d11b2 0x14c00688c31026 0x16c414e406d91d6 0x2941a9806b121a) (w 0x49449985dd0636 0x1eb40b680dd0252 0xcb41ea80230b3a 0x3d400288d90a82))) (q (q (w 0x1b443a8367045a 0x192457489291a46 0x230c47580530c96 0x199400a8d8f001a) (w 0x1e1c1d385988047 0x18c42bf87c70f9a 0x33440984930da2 0x2ac46c406d8cc2)) (q (w 0x864325892900da 0xcfc3d689431a46 0x8c08a83c70c92 0x5633280151b1e) (w 0xb3c011c603036d 0xb2413b406d813a 0x32dc022840b036e 0x85c1d281830c06))))))))) (q (q (q (q (q (q (q (q (w 0x2364158832500da 0x164c014838d0e52 0x1e1c6568a4905e6 0x1f1c3e6897b0ec2) (w 0x348c2a0857d0ce2 0x192400280df15d2 0x1eb41a2833f0406 0x5440988fd048a)) (q (w 0x192c494800d1186 0x116322894f079e 0x1e3437f8c670171 0x8641168ccb10ea) (w 0x114077833f15d2 0x253c00a800d1186 0x1b6400440458c8a 0xa43e381710e3a))) (q (q (w 0x126c66d86d10b3a 0x24bc57486610bde 0x23ac46c83d5065a 0x6cc08a823b000a) (w 0x19144a78015008a 0x34461881311fa 0x253c6918a6c8013 0xdfc18a8645002b)) (q (w 0x3446188d90c92 0x116004837711d6 0xaf4036c0bb130d 0x2761588325036e) (w 0xe7c15e806d055d 0x374087877880db 0x261c1ce807f0f5a 0x14c03688eb07a6)))) (q (q (q (w 0x1fe03f81848143 0xc8c03f81830149 0x2dac1bf88c30142 0x1b4078809d1b1e) (w 0x34004837700a6 0x15040dd800480db 0x2e2c029407f8a76 0x1fc67587a3013b)) (q (w 0x23ac675872f18de 0x1fc17e800906ee 0x1b41558d2316d6 0x19244a180450c8a) (w 0x52022c0090672 0x8ec1e488d9062a 0xdfc00688c3008a 0x1924004837711d6))) (q (q (w 0x2432486028013 0x1042004c2e10c8a 0x3618484e70e5e 0x564758a6d1185) (w 0xe41e8878f18a5 0xdec4dc87e9192e 0x11742d88d8f00e2 0x2da01cc933039a)) (q (w 0xf7451b83210d62 0x1e946cc8411060e 0x202c47c8c910e62 0x11672789450612) (w 0x14a036c09f00a5 0x30cc335407f863e 0x2861c381e8813f 0xd1a055c3b30009))))) (q (q (q (q (w 0x84402940b987aa 0x11d4062835881eb 0x2cc402940c586c2 0x54e1778004824b) (w 0x42440c84e108bd 0x74c21f848a82af 0xd4454d85930c52 0x5662be85f30622)) (q (w 0x19420b6c5250499 0x1a4a0b7c311145a 0x22640c1c32d037e 0xa140028c9b1c26) (w 0x1f044b787b5079a 0x61632887b712da 0x1f7c434819710c9 0x12ea0dbc87510ee))) (q (q (w 0x143c22b41bb817a 0x2631f800883d3 0x240a0fec52b1625 0xd8405a42038a56) (w 0x8461bd82a6816b 0x83a10bc6450769 0xcb405c420f8666 0x90627f8da48173)) (q (w 0x2ae2019c00b0065 0x140457942438a02 0x6be0d681ae848b 0x50a0a2c5070289) (w 0x13f41b941438a12 0x22604482a8849b 0x52a135c0070e6d 0x2f2417a414b9742)))) (q (q (q (w 0x44e276811284db 0x2ba13bc41b069d 0xfcc02940af963a 0xa4e1f68052850b) (w 0x14a14fc5b700a5 0x100c02942a7880a 0xabe1fa80528553 0x14a158c3f700a5)) (q (w 0xffc02942b98802 0xafe33e8052857b 0x14a164c67900a5 0x5f400240538cee) (w 0x5e60bc800482fb 0x120bdc17b0009 0x3e400241818302 0x3ce079800481f3))) (q (q (w 0x12076c0ed0009 0xf1400242ef877a 0xc7e1d6800485eb 0x120f8c1f10009) (w 0x7d400241ef83de 0x6760ce800483eb 0x12081c1030009 0x3dc0024105820a)) (q (w 0x20e041800481ef 0x12040c0810009 0x7dc00241e583ca 0x79e0f3800483ef) (w 0x12190c3cd0009 0x68400241b38366 0x68e0d180048343 0x61a002c19f0009)))))) (q (q (q (q (q (w 0x62404241878312 0x6260c48290810b 0x1ba430f860700a5 0x6ee0dd81a4833f) (w 0x15d42b881e70149 0x205415480a48523 0xcce2ad89828647 0xcd602988a7061d)) (q (w 0x3ce08180f30f51 0x60423682390a71 0x12e404080ca8673 0x349c199434580de) (w 0xd3e31f889a8667 0x19e03380f702d5 0xafa1aac2a914f1 0x141456b43678c0e))) (q (q (w 0xdfe17e8ca686e7 0xe1e07d817509bd 0xcd21c6c0c70591 0x2040d2439d8472) (w 0x2040d143a581e6 0xd3c16588ea874f 0x10ba1d6c8e90876 0xc3a0f8c38103e2)) (q (w 0x146409d43b3850a 0x2921dac16b02c2 0x10ba1dec2b1055e 0x243a1e2c1f905de) (w 0xf1e43b8945026a 0x142441743c9929e 0x25b40a143cd8e9e 0x243c32a80e70f6e)))) (q (q (q (w 0xf8e41d894f128a 0x14a1f6c32d0289 0x11447443f18ab6 0xc4c4e840459182) (w 0x156c04c43f38a12 0xe1c6e381a487eb 0x3c6078839e87ef 0xff604180f70349)) (q (w 0x2d321ffc2850859 0x100602d8a730df6 0x1f9c44e81970685 0x10161e981dc8807) (w 0x251447c81971181 0x109625388da8817 0x279a21ac55b061d 0x3e419f44578abe))) (q (q (w 0x5740f789ec88c3 0xa5417e8a1882bb 0x13fc541815507a6 0x55608489eb04c2) (w 0x98628c855f09ed 0x98c0a1895d121d 0x19244a281590be6 0x25b44f186e91b02)) (q (w 0x1f043db87bd12de 0xc44500865103b6 0x37c40b8155118a 0x385449580fd0f62) (w 0x3e4080837b01de 0x8ac2f9814282ab 0x37c32a87b712da 0x404495890f0a12))))) (q (q (q (q (w 0x12e404281fa8903 0x279c061825f014a 0x2cfc0e6812d0c92 0x12040ff837b0c9a) (w 0x385407e87b101f2 0x30e0aa88ed01de 0x2cfc09d81cb0ae9 0x4b60ff800b0a56)) (q (w 0x4b44878a930455 0x195429d87b712da 0x30c49a84ff1542 0xdec080892b01be) (w 0x30e0aa88ed01de 0x292096c3d30591 0x5e41d041558102 0x41c04841799cca))) (q (q (w 0x604002410781f2 0x3c20e5c23b0102 0xae40bc40f1857a 0x2940f781ca82f3) (w 0x8ec078810702f2 0x1944455840d0122 0x250c11588f91016 0x26b43bf41cb8c7e)) (q (w 0xd9406383cf064a 0x24411d81cb1182 0x1fb40d941cb881a 0x49c27f877f079e) (w 0x250c73683591262 0x235c33087e10c7e 0x2441b2822b0396 0x13fc1ae41cd881a)))) (q (q (q (w 0x2d8c439425f8212 0x27f43e9896f04be 0xf4c04887e10a82 0x36c72c425f881a) (w 0x21cc002877f05b2 0x382c04081ef079e 0x29412f81b3020e 0x7341e982a70552)) (q (w 0x72c46b863f1286 0x103404883650456 0x6cc083833e839b 0x26ac4e18930864b) (w 0x27f412f87cd1cda 0x73411a83250a82 0x18fc4a1822b06ca 0x235c20680910fc2))) (q (q (w 0x72c46b840b0396 0x199431f89431016 0x14641fa41cb8456 0x72e32581ca839b) (w 0xd9404d806708f1 0x2c41388d74846b 0xd5a058c3651a72 0x2ac063839f05e2)) (q (w 0xcc4295823484bf 0xbc61548356846b 0x59c11a83550149 0x250c022802d06ca) (w 0x41c43981cb0c7e 0x2a3416f4235881a 0x144c49885031942 0x72c02283650612))))))) (q (q (q (q (q (q (w 0x18fc4a1840d020e 0xb7e43982351216 0x142432c805503d5 0xc2409e82df0fc2) (w 0x242c31f89430396 0x48a02ac873046a 0x215424a8d4f0b12 0x12f418185ed023a)) (q (w 0x24c43b4896f130a 0x14f43da87c10f6e 0x14245708659017e 0x192c46b87e10cc2) (w 0x86410d833f0156 0x4f447c880b00aa 0x72c022822b06ca 0x18fc4a1840d020e))) (q (q (w 0x15643982351216 0x43c09489551261 0x5f41d080dd07a6 0x47411f82310efe) (w 0xc1c03d85ed067e 0x1da44b789850156 0x1f043db88d70e22 0x14243298a6f0f6a)) (q (w 0x202c1988aff1216 0x4f408381cb11f2 0x1f84206805506f6 0x57462b8322817f) (w 0xdec1ac809b054e 0x37609088d68137 0x48e08484ff018e 0x93c59b8aff1215)))) (q (q (q (w 0x7bc09187f506ae 0x26c087812b0646 0x72c05f88c10212 0x1541bd822b0fc2) (w 0x192c574840d020e 0x154325809080ab 0xf4c1874055881a 0x2fe06389a88137)) (q (w 0x74c4c2807b0531 0x2b840f587b70cbe 0x24c412084ff1386 0x31c1ad8e6d021e) (w 0x23e4184804506ca 0x150420680910396 0x192c3f08645128a 0x59c485404580aa))) (q (q (w 0x1dfc12780fd166e 0x2a0c1ab810f024e 0xd6c0848a63102a 0x114439837b018e) (w 0x116206864b0122 0x76c0e9807b0d25 0x1f4183865f130a 0x270c34b8ae10f6e)) (q (w 0x230203dc54109fe 0x19144a28045123a 0x11640588f900aa 0xf641a481710601) (w 0xcb403d8a351aaa 0x1f6330800707aa 0x4247368e5b10e5 0x230420680911262))))) (q (q (q (q (w 0x1c743e9896f00fa 0x15041dc87c70e22 0x19144a2804511ae 0x72c02a864b0fc2) (w 0x26ac4e1880b11f2 0x150402283b90f9a 0x192c3f08645128a 0x11657481cb00aa)) (q (w 0x235a02ac201187d 0x23a4149807d9282 0x24631f8943008a 0x10a40f087490591) (w 0x23a4048893d084e 0xb4c4904091808a 0x2482083c4270852 0x48e02288e9055e))) (q (q (w 0x49e21782210779 0x23a404881070246 0x7d40524091808a 0x31614280c48247) (w 0x235c31f803f1285 0x11447480910752 0x1ba42fb809c807f 0x18fc4a186510f7a)) (q (w 0xfc1ba8873061a 0x10aa048c04511d2 0x5e418b80a503ea 0xc3a04ec2ef01e2) (w 0x10ac18b81298abe 0x11447481150257 0x5c614f82c882bb 0x230407888d70086)))) (q (q (q (w 0xfc1ba887306c2 0x23a408a863f1286 0x23a40ae8921008a 0x37a2048c091008a) (w 0x249c286835d0d66 0xd2421e810f026e 0x1c4434f8a8b1696 0x202c32887b50f82)) (q (w 0x29c1ba887311f2 0xcb40a28931077a 0x2441e9829311ae 0xd84460863f1286) (w 0xfe02288e9007e 0x372048c1ff0281 0x18fc4a185030526 0x1fc2d783171216))) (q (q (w 0x3e41bb82ef067e 0x114474803f106e 0x5ac28c893081bb 0x16bc05280c101ba) (w 0x7fc21482ed0122 0xddc177833f00fe 0x20dc07c804511d2 0x30401740dd807e)) (q (w 0xbbc06e842e805f 0xfc41b81ff06ee 0x203206ec04511d2 0x13ac0ea84550616) (w 0x235c25e8769130a 0x117c2a087b50f6e 0x249c327835d1262 0x174c08784fb0a32)))))) (q (q (q (q (q (w 0x5840b589b51216 0xcfc06e81ff05ee 0x114474807f06ee 0x18fc4a1803f106e) (w 0xa2417e842e8283 0x7fc32887c10dfe 0x21cc1bb833f0432 0x20dc02288e900fe)) (q (w 0x14431f8943007e 0xea403e407f8282 0x18fc4a1807f022a 0x250a03ec04511d2) (w 0x8a03fc63f0ca2 0x24c446b83bb062e 0x26146fd89ff03aa 0x114474866512da))) (q (q (w 0x1dfc06f863f1286 0x249c2a080fd01de 0xfc41b807d0202 0x1edc03f402381ba) (w 0x19144a240238046 0xc3a011c8a90046 0x8e42ba403f8526 0xef418740458a56)) (q (w 0x14b40ff81b080fb 0x3c15b807280ff 0x376149812a80e7 0x5d429280fb07ed) (w 0x3f61ee8e4c81df 0x7e4149831f0851 0x10b409489e68283 0x43c127815a8253)))) (q (q (q (w 0x56e063835b06ae 0xd5a03ec08d00f9 0xa141b4892104ca 0x5862af83b282bb) (w 0x5740d8c3ff13ce 0x11b42ba415d86d2 0x78622c8c448397 0xbec0f7c2b90149)) (q (w 0x6b417287528437 0x10642f282890c42 0x3439786f70f46 0xc2411185fd09ce) (w 0x18fc47588750457 0x4f401183430012 0x3c40bc81548463 0x198429d88c9034a))) (q (q (w 0x1edc4c289650ce2 0x3e401185ef0ca2 0x556198889b0366 0x15d40b1855b168d) (w 0x5560aa8230846b 0x1e9429581c70909 0x247c64888e10a76 0x8fe0118331075a)) (q (w 0xade29282e9070d 0xec411f82d38fc2 0x8c4011886702aa 0x8fe21d82ca82ab) (w 0x2cba16fc023113e 0x5e405242e58bde 0xb9446682e981e2 0x1f340d289690102))))) (q (q (q (q (w 0x17bc48f8c910a76 0xd2c00b42e58366 0x120c041872b049e 0x334067860708c6) (w 0x11343108633034a 0x2aa454d89690a76 0x3a14374804119a2 0x278c4c28a5f1346)) (q (w 0x1edc3de87110dfe 0x142432c87b50f82 0x5e2f783150876 0x63412c83dd0491) (w 0x29c241825704b6 0x188413980a50c0e 0x1ba40788179055a 0x2334388896f0dfe))) (q (q (w 0x29b43da87c10f7a 0x1fe447888b90ca2 0x89419f8365002e 0x3e40d982e50432) (w 0x193409e85d305be 0x5e01185ef062a 0x336156817d0f4d 0x334067cabf1131)) (q (w 0x11b40d281a10106 0x8c2f782310662 0x9262e78898831b 0xab4124425b9cca) (w 0x63407b80ed0f4e 0x636118802304b6 0x14ec3d281c70c51 0x17bc18a891f1922)))) (q (q (q (w 0x18bc51e82be838f 0x14ec5a386690ab6 0x20408781a5000a 0x5e46ba80a502c6) (w 0xd94295833101e2 0x1607c81b3067e 0x12dc3088c8d0299 0xa6c34387570f2e)) (q (w 0x17a4334843f0c5e 0x18a43108aa918ba 0x12c41c883150bde 0x278c4c286e90c52) (w 0x1edc3de87110dfe 0xc5432887b50f82 0xcc429584650bde 0x9260d982e8829b))) (q (q (w 0x2041248c3512c9 0xd940a6846d034a 0x6cc0e38219067e 0x5c295818d01f2) (w 0x55433283310bde 0x8a200bc2310046 0x942c086830dd6 0x334452f80259856)) (q (w 0x278c43487c3152e 0x53628480230876 0x34542cc80250b25 0x3a140a640258876) (w 0x21ac28486590f6e 0x53600b82310046 0x20431589930349 0x278c4c282490b2a)))))))) (q (q (q (q (q (w 0x199432881b70f6e 0x1dd20c6c1b30c9a 0xd94016833f0162 0x3e4698818d10c6) (w 0xa3c06540b18366 0x35d404084b9000a 0x1c444c286e902f2 0x1edc3de80f10492)) (q (w 0x218c32881b70f6a 0x2c410c833f06ca 0xcc443080f90366 0x5343e1864d0cca) (w 0x5541188023002e 0x16118802305a6 0x5e01185fd0ab1 0x261437486d70931))) (q (q (w 0x1ef41a883dd12de 0x19440b787c10f6e 0x86419f836510c6 0x21a42fe8311002e) (w 0x218404980f90fbe 0x55411880050456 0x267200bc023027a 0x19643db89e3130a)) (q (w 0x1f82058c43b0a12 0x218400b814d8c96 0x8c0aa80050456 0xd3c4754005827a) (w 0x5560028b6a802f 0xc120c6c01d11d9 0x14ec22f84b10ab6 0x93c268847b0b7e)))) (q (q (q (w 0x27e43c28281160e 0x16fa0dbc5090876 0xd2412781ab016e 0x2d2c05c80431312) (w 0x92446d8425065a 0x231423681a50102 0x6dc10c833f06ca 0x25b44f187450dd2)) (q (w 0x1efc3de87110dfe 0x195c3da87c10f6e 0x174c487843b0a12 0x8c3268331027a) (w 0x6cc07c8817062a 0x18a46468bc2836f 0x1ef437f86e90512 0x10fc22086510f82))) (q (q (w 0x2920e3c3150b32 0x70c68787b10292 0x58c040808301b6 0x14412781a50342) (w 0xcc4144828108da 0x1bfc0d980f9062a 0x12c4303854281b7 0x5262ad809907e2)) (q (w 0x1b242ea85f10531 0x2dc49a85430c52 0xd2408781ab0b72 0xcb45a580431312) (w 0x20412488db084a 0xd94462846d034a 0x864112821d067e 0x1c443b486e901b6))))) (q (q (q (q (w 0x19443da87c10f7a 0x6cc0db84650a56 0x22bc40b88ff01f2 0xc540118331027a) (w 0x12c425086508087 0x19cc2f082390aee 0xc54021854f0642 0x140aa818d0662)) (q (w 0x2de32188ae8087 0x10c3f040db8c96 0x14248800501b6 0x8c2f983c68087) (w 0x119450681c681b7 0x17cc111813d01b6 0x23b4457814d0046 0x36e0218155000a))) (q (q (w 0x1144303823900a5 0x55406d8023003a 0x1600284910086 0x20e4021c63f0685) (w 0x55600b80db800e 0x58e0028343029a 0x6ae2f7850d0ad1 0xc15683a50491)) (q (w 0x9f459d41b78366 0xb24303829f0c42 0x18c19f838b0552 0x7dc05280f11192) (w 0x6ac10c81b703ce 0x26143748ceb0a76 0x1ed43db87bd12f6 0x1934261850d0cb2)))) (q (q (q (w 0x226c0d985ef1056 0x8c0b1889b029a 0x2b2c08941ab800a 0x6ac4764113990a) (w 0x40c00841ab803a 0xab41d381a501b2 0x92404081f708da 0x1edc4c289691052)) (q (w 0x17bc41281b30ca2 0x130c0038bf5069a 0x6de32588248207 0x4160d281050199) (w 0x29404081f7074e 0x226473280f102f2 0x1edc4c289690387 0x5d409785ef0cb2))) (q (w 0x40c3f081b70c96 0x8c00281630356 0x71c4dd88ae838f 0x6ac08187e10c86) (w 0x40e011800502c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,544996034964021289),(1,66498742336049359281397801),(2,1026926279432282140),(3,5704785945),(4,99516070953004),(5,106115154387097),(6,4612140917728041345065),(8,10872832132),(9,2039988),(10,614076294640067977311995519024),(11,12885884992),(13,544987237797503046),(14,16980115520),(15,11145299326751744223047959579625779201849000402950),(17,1867876),(18,484618585139676218515294850295521033420840),(21,129659803073003585993244677),(22,6752323574879898247233),(23,900817243528798345),(24,12080840793),(25,529896673720650313291829190789),(26,125358554259597),(27,824257699197952065),(28,41210692783669356498794097655818272854),(29,136351723749416),(31,14899749051),(32,162738995732487),(33,2039928),(34,120959769247897),(35,106115020038188),(36,732949363068151381484204531729),(37,693274532771876569179268227080),(38,1657385140911210513),(39,5030515483991691649145728937426988),(41,1949918),(42,869298094524932241),(43,10920675176161690722321),(44,3911128624575889817628),(46,6653284008937552151285808593305604),(47,9740205143287027277828),(48,106115288719384),(49,7707791073072111377418139315167276),(51,65289410679057909309022236),(52,309521885785477477703784570905),(54,15973490875),(57,465521676242143196477459046444),(58,900812294652502148),(61,20771641821128611310829243581725908998),(62,122060287844545),(63,139102650900633),(64,79724055724060),(65,77524495597596),(66,77524428496925),(67,1333126515751460900),(68,940924499442613724076392620066),(70,999917878022512785),(71,136901345738792),(72,7416460415725764550804),(73,103915996905512),(74,69288544831580892699687180014222254086),(75,1823983139865886726),(76,122060287901856),(77,1818687),(78,7121298999197571579932),(79,4612235516962132344882),(80,136904768299161),(82,11678236816),(85,103916399665180),(86,4612140929824212983828),(87,7646966128089480353562075813568597),(88,4612231009513341788205),(90,106115422937269),(91,14295662716),(92,1396151622572630054),(95,842273747780313190),(97,623976489928857850098068955181),(98,106115490046133),(99,12819325111),(102,6899893016721308876828),(103,837768495127011436),(105,113945870729669070262067255),(106,1139516821147558041),(107,7969822190145161552008),(109,83570937471041),(110,869298094726185004),(112,404276223280259360679686396929536562503686),(114,84628054184646193965113349),(116,881516070392496665596224806917),(118,84122639949852),(119,68916630931832553533022236),(120,103366643802156),(121,7084364964907463475228),(122,1581239),(123,84122639835164),(124,99516071190556),(125,117108257234972),(126,500913590004077135889181273322039164469254),(127,106115557187628),(129,8412580081101940531228),(130,36558090502852743005573489895586234396),(131,869299194305118252),(132,100616656592982),(133,7822230220408129495172),(134,7121298999196162334761),(137,2182529576029539434772245727333081180227116807284047683588),(138,106115557138476),(139,122060287942816),(141,20771236185315939186819436293623324678),(142,53171270002046201483275128001089699846),(144,563016479780855853),(145,869290396399943708),(146,15973466207),(147,7121303503347157041196),(148,869299194036560032),(149,869299194304921644),(150,1949759),(151,12080324633),(152,999917878961954963),(153,968378385838825631),(154,36573990994972750305927209),(155,14430150806),(156,963870386419859607),(157,963870386419851410),(159,4612231009513543000109),(160,106115422945308),(161,102763159265753608359583764),(162,4464503913093844582425),(164,13577776533977979953193),(165,5679292585813892295045844341800980),(166,1482836),(168,4464503925738899488816),(169,11678261276),(170,105563317796949),(171,8449509606301105332326),(172,4103821698726792848940152714929576014300446726),(173,1022594996521017125468273041481),(174,12953510057),(176,12953510047),(177,1026926279432011804),(178,120960239009947),(179,905324690440093841),(182,990909029164687513),(183,66524816064557),(184,12752117862),(185,2150123604822722750294883674750982),(186,14832803868),(187,136902688121001),(188,102815007866908),(189,10671579164),(190,102814740275228),(191,571695147480755868290649956702293539815430),(192,12550627356),(193,562163253320182900539251601772225792966662),(194,1551026930389963514018104326362154202425509028862584143878),(195,837756402512576541),(196,9298010295745848385565),(198,12885917760),(200,4464526444837889875993),(201,1349342103276880772371079734021652506273357830),(202,1414164371814563866),(203,37783396272296312915288070),(204,98966247743553),(205,7969898772232433442952),(206,121508719665180),(207,233661119955024),(208,8117414157133414563868),(209,8117414157133414498332),(210,8117414157133011845148),(211,136347495350312),(212,1783494180170465346),(215,103374594954741094015049759),(216,869295895434567840),(217,103915995889692),(218,37782141979266044318375961),(219,14295433240),(220,2150123604822722826868173108805638),(221,66498631718650705507155996),(222,106115490078764),(223,15237492545575058890802),(224,208915598712891),(225,8117526758112771801116),(226,60453043250254894217355336),(228,6936800029963745132588),(229,122060287508508),(230,118211459940505),(232,85837127659277656353087508),(234,208915598639149),(235,84628054184644544429211665),(238,190),(240,846849518089057878094811668552),(241,19344510362924130062434310),(242,106113677910044),(244,109959283679257),(245,544983937785921568),(246,12953329823),(247,105015911235728),(248,7121289985950198472732),(249,7121298999197572530329),(250,106113677795356),(251,10805714972),(252,12953329692),(253,7674714822310257369228),(254,122059280818321),(255,12953329817),(256,12953329809),(257,968384433756758169),(258,1612345296145391651),(260,4612231009513811648585),(261,16912449636),(262,13208693008427788386405),(263,124825317383255969222696995),(264,7969808684294551576709),(265,71333560170801135491317804),(266,963869284424687701),(267,56523960549531054762672172),(269,131404458844304),(272,106114751537196),(277,37782658398018768581394456),(278,99517145063468),(279,97318121644076),(282,544758905995162014924124881032),(283,8620291507128921894876293739184132),(284,223),(285,103916399665196),(286,125905424130092),(287,563016480653484105),(288,544987237797502998),(289,37783433354947741056475161),(290,4464535452037144829977),(291,14610105065593773359110),(292,842272645784633372),(293,1026913085091373101),(294,1032479775422504269218633162758),(296,15385134052159145861155),(297,869296995079503912),(298,513179209902585804634870296739745175887957),(300,732940295017587030204640067600),(302,113945354135285854189756457),(303,6899911046516269490204),(304,118210788843673),(305,92919941062758),(307,96218610196582),(308,100616656707686),(309,770025001708277362223801901076),(310,841831266753556112111304949780),(311,100616522457190),(312,100617059360870),(314,11437373174605322534943),(315,421986028052827891151355782431221270110258),(316,819750800901554279),(319,14228562004),(322,12953575607),(325,3501383071578177821898116451357111458084290566),(326,15385147562958698946601),(328,999920078052245532),(329,12953575611),(331,1135012671428919341),(332,477433792404406302),(335,16040452198),(339,12819292319),(340,12819292335),(341,8707709976288884260908),(342,102815276302364),(343,12953575599),(344,12953575583),(345,63145550647117942292135851344181477382),(346,8449577170191120539750),(347,7859002094870854410268),(348,12819325087),(349,13577938670708035428397),(350,12819325103),(351,15973728446),(354,954862078995406869),(355,107605466447052119063502884),(356,1949886),(357,68727597736004),(358,864788446912315437),(359,106114751733804),(360,3514709),(362,58337459959424590225145900),(364,544983937786036265),(366,3166831053069703132748883200831401373210902534),(368,136351589531732),(372,846779543946887196),(373,106115422871596),(375,106115557138460),(376,101167352111270),(377,881516071277998931781018525716),(378,139101174472732),(383,846779546565206060),(387,1441187618577834029),(391,1818814),(393,69288463701942478093005484225485578246),(395,106114751643692),(396,2535551294268739962488431715598340),(397,97318121750572),(398,105556404969513),(399,106115557187612),(403,574462515688375871042698674200),(404,309517654545131344501689057300),(405,9334921797191528087596),(407,534854781291855228594036088977),(408,10805780508),(409,136904835784873),(410,1818727),(412,1531932),(413,19042721724462630468452358),(414,36573806527533112722227245),(417,1474680),(418,60755016450745369478135836),(424,66524815925280),(425,4612140932573126369353),(430,4612231002366516092957),(431,139101174472748),(435,14899724399),(438,1405402411622089256258435954265205310593543857693591523273951712296966),(441,84628017435285878737109000),(446,864790092890693677),(447,6789163017631221293095),(450,164714611952690303911318889305536223969286),(451,972894630654976028),(454,15973441719),(455,63144820480364654344647227107858186246),(459,954868685393428505),(460,1657393389731446829),(461,14611532742963090702365),(462,103),(465,1603340297994346532),(467,66497856775236931906011164),(469,869298093988061337),(470,8412580057465192259648),(472,8412580081103282741285),(473,14899749047),(474,455616946485482163241080733832),(475,114857251049329201850613805),(478,12953575568),(480,842266049990410284),(481,869299193835233324),(482,869295895300407324),(484,5111781307295857667787318436208685),(485,7932928709695397634196),(486,7822320290749328597077),(488,7933005268139209949286),(491,1697917539436732461),(497,41875712469367665424217902270917550109),(498,963886878691082305),(499,4612140932571649613856),(500,32946955124063851241422854),(501,963886876610732057),(502,4464503913094113058841),(503,7932969247590541803664),(504,1949911),(505,2454421653738217894541208372617222),(508,954868686333870134),(509,851279839670779948),(510,66497856775236381344890908),(511,869295895434625184),(512,36573732614434585961635865),(513,810716656765984823),(514,63),(516,3813566278777713033836862957217107513436184582),(519,10330573032681254363144),(521,564564738362081324644709367828),(523,564564738362081324644708884505),(538,1761470),(539,8458230325794783838391926069567561),(542,6287710403957583072697317876432900),(545,4612231009512469315613),(546,11953940561512800755716),(547,9297996781646552965221),(548,810740851927425078),(549,14430150854),(551,25234407512),(555,122608499957929),(556,179227241021511),(557,179227241136199),(558,118210990497894),(559,14362935495),(560,6936804533563036999708),(563,60755311661705892692369510),(565,954873082366459969),(566,1810460),(570,869299193969549478),(573,127556637737062),(574,74961407666921881294012561),(579,1657385142790234153),(580,249),(582,10201563160),(583,6287710403957730669167905689698308),(584,11275305000),(586,222658218786882),(587,131404458631321),(589,563006585048694843),(596,217710416461890),(599,163424709428498565612926271492),(603,1513254010118275088),(604,14027399313),(608,12617996333166656675859),(613,117659891892310),(627,1878069770868596777),(648,14564384981),(650,14564384969),(652,14564384921),(653,1765436344710070278),(656,14564368585),(658,14564368537),(661,14564270233),(662,2072797),(671,59157542131308132142980326755477463046),(676,1810645),(679,16980353052),(684,563016481123377188),(685,1827031),(687,1826975),(693,14832836817),(694,14967054545),(695,120960776274080),(696,122060556402833),(697,999920078052524192),(698,122060556402848),(699,122060556337312),(717,130855172620390),(718,4612172441275964211226),(720,990906280721260697),(726,131407277252710),(727,495233748711197223085636001940),(728,128106594902118),(733,10920720216006859235363),(734,8449433037409784758374),(742,869295343665283174),(743,68727597735995),(744,1071984269093052518),(748,1441187617638162457),(754,1333121018059104294),(755,1333090231464960005),(758,208915598762029),(765,7707625164925969295193463742136326),(770,139103523274797),(776,1648378493627318318),(777,968384433085423718),(780,7221072669752793914042861887438929),(786,16980295766),(795,302088503152099492075334344726),(833,213862125764674),(834,14499438098204019703812),(835,216061149020226),(837,14647012050793696116740),(838,14500744178934093463588),(841,32039338422149743168847878),(844,3481897),(847,3547417),(848,1711436584656003117),(850,3252489),(860,1896082519909613618),(861,56826565858344053000806811550511120400),(874,1603340297994346537),(879,3547421),(882,940872211592954338601718759430),(884,3481969),(886,3252517),(887,4538444037067868143652),(895,3547433),(896,14610114065644726231046),(901,1121506270660337766),(902,37783433354926297895436300),(903,3547437),(904,3383607),(910,3383611),(911,51509349569727833335590680667038547972),(913,68727597736028),(916,15237573608719084118071),(922,3726688201035088969732),(925,3252549),(927,3252551),(930,3514697),(931,3514711),(932,131403519107230),(934,7707625157369481941825281084080134),(943,13909408032113864384580),(944,3449173),(948,3383639),(952,864793391426134080),(963,3449189),(964,37783433332437439970910249),(976,8560118009301034098824),(979,98966919331972),(982,1116981777828708472),(983,881443836152347388885768126468),(988,62870636635070971071570060),(989,32039338422143145293692932),(1002,51508923621792879963710693824400588804),(1006,963880281621602393),(1008,1736788),(1016,106115556016156),(1019,1071982616738316390),(1023,995414279334731878),(1024,4612231000716443344941),(1063,4464598502981348368429),(1080,7708107968794144530410048858595334),(1091,14611532742961547198509),(1109,113945870481970540329541638),(1128,136902688047273),(1132,12483231802),(1139,175926222856224),(1162,1657439570226421801),(1165,4612231010613926928420),(1166,37783396272296312646639622),(1167,563016480653541412),(1168,12953436321),(1180,544991085886545961),(1182,869299194305093801),(1183,309521885785481981305291120669),(1188,122059750637661),(1194,846844682090604492249562013718),(1202,68727665008748),(1203,11437373172956055093279),(1204,208915598770235),(1205,562993937846214697),(1206,3416405),(1207,3547457),(1211,36573216159653064411111469),(1212,66524816064544),(1213,3383655),(1214,15385147566807594008612),(1218,3416445),(1227,4612231009513542885417),(1228,7896107249999589056584),(1230,14021128846212858413101),(1233,126034501646459158531842116),(1236,855784546662424678),(1242,7859182271293690118280),(1245,12147720276),(1246,833265447134036008),(1249,206716306907221),(1251,101716168220792),(1253,544986138285875268),(1257,959366236768223379),(1265,3416421),(1266,4612181469918313087024),(1267,106114751733918),(1274,267425577478563626761878913092),(1280,66524815949856),(1284,32644797613767974040444964),(1294,113945058982869930598899785),(1295,9150314727822211350612),(1304,124824727087445609443172371),(1307,1657393387718156329),(1312,12617996333166656921622),(1314,128107467563177),(1322,1333090231465050120),(1325,563017031751606360),(1331,14021128846213328445476),(1332,563016480653541464),(1337,206716306792473),(1343,6789194545579406163977),(1344,208915598368813),(1347,206716306890825),(1349,1396148323769114649),(1352,1643036129143503411737708472762374),(1353,12544240881519320178708),(1357,13134568225872584286281),(1359,1441187619047448601),(1360,544986138285875220),(1361,1711436584656273453),(1364,195720318328899),(1366,11437373172956055093273),(1367,68727665008741),(1368,563009333223882800),(1375,68727597793339),(1377,13134536690777708666921),(1379,4612172462718655553572),(1381,1603340847750127651),(1382,881516070392514679995069865989),(1384,911234489611508778457467584558),(1388,869295895366516764),(1391,4464566976134219333652),(1392,563017031751532632),(1397,68727597793372),(1398,563016481123303512),(1402,544971292999606320),(1403,60755311598652749063069798),(1404,4612235513112969158692),(1407,7416419872882147139732),(1408,563016480653541421),(1410,999917878961709203),(1416,999917878022242449),(1418,563016479579529245),(1422,11678261401),(1427,963853891261898837),(1431,4464598510128509558820),(1434,12617996332616766644249),(1437,1612349146651205670),(1439,7416419872882147139734),(1443,117659959255191),(1457,175926223028265),(1461,1015928),(1463,90673421170501635002310673),(1471,9335169495721661759640),(1472,2072696),(1476,16912449656),(1479,233662260805680),(1485,36573991003988746660323369),(1489,104465886920727),(1513,111232096331939019871346729),(1514,544983937785864224),(1516,911156512715398862081391575056),(1517,1261056276323049479),(1519,463926290647719977),(1530,16979787800),(1535,119988322832710093093519364),(1542,126034243333491479996997637),(1552,563016481123270715),(1562,1135009372893569078),(1571,4381530368342877992108847482986632),(1574,13134644785965663854597),(1575,128106528039079),(1578,25502392427),(1589,5940414601067699380272),(1602,4464598511229095051300),(1608,3448953),(1613,175926222757905),(1621,4464598510128710705188),(1624,208915598762085),(1625,309521885785499997353873580077),(1627,105015105847459),(1628,544983937785896992),(1629,12618117933655130808342),(1636,1878069769794969629),(1645,563017030543646756),(1653,229256563884124),(1655,869298644011819109),(1664,4381530368342878032642343640907921),(1666,302086991478316143573624832025),(1668,7121204404911619604625),(1676,37783396461462342618226708),(1678,98967321321521),(1681,1135043460841013357),(1688,544994935452770340),(1694,309521886043754414385807376452),(1701,208915598516253),(1702,208915598581837),(1709,125357748953225),(1713,64684541958910217108775064),(1720,563017031013466160),(1728,175926222970927),(1733,9150400305012298367096),(1735,9150400301163202388088),(1737,1540348726211158023),(1740,1441187617906696224),(1756,7221275663808132390701008557531177),(1781,6678482553739794333720),(1800,11806208975237772714001),(1801,102762421305909871135793181),(1802,9297974257601974780028),(1803,1657385142790397997),(1809,16980033590),(1838,1441187617638162449),(1842,103916398542876),(1844,229256563998821),(1850,841835800446736092254993391645),(1858,15385147562958430838861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5421e84af06d9 0x15c2dd8281010e 0x1a7c37f89e3181a 0x1f043db825d0e22) (w 0x19643778cab0f6a 0x17f4698891f0a1a 0x88c64887a50732 0xc7444d814d010f)) (q (w 0x58c08188df0fe6 0x634002882b0046 0x36640a382888357 0x8ac273872f0dee) (w 0x71e1848223132e 0x123400389390045 0x8c0818163038e 0x2182081c1ab000a))) (q (q (w 0x58e41083970c96 0xc3a002c0050206 0x156c1f88575092e 0x3c40f7830e8207) (w 0x238446483fb03fa 0x247c1d68b150762 0x1504011889b002e 0x6ae2ad87e1000a)) (q (w 0x1edc4f189850565 0x2a8427f80e30caa 0x237c3f981ab11ca 0x1f842a08023002e) (w 0x6ae44d864b000a 0x39c28685ef1a31 0x79e00b81c78a82 0x226c0d5882b029a)))) (q (q (q (w 0x2b420a6c023000a 0x1e5c02f808b0166 0x84346805f8d46 0x1ba414486d50b32) (w 0x1edc3de86ff13c6 0x19545978b9b0f82 0x862f9822309fe 0x1464045c52d0205)) (q (w 0x53432288ec8167 0x13fc53441039136 0x32cc31589f4829b 0x15d20d5c5fd0876) (w 0xc3c17d8b1d0a5a 0x15040a641ef80a6 0x82444e8442829b 0x8263f085410686))) (q (q (w 0x229468e840502a1 0x87608187e10686 0x22ba104c2090045 0x87428c82090116) (w 0x2b0c5ec408b800a 0x1c3c3c38281058e 0x1f4c3e686f70f46 0x75414681db03a6)) (q (w 0xc24111854107ce 0x13f40d542098bfa 0x824004421d897a 0x150439142098046) (w 0x40c00282090457 0x82604580230fc2 0x2daa118c4b10131 0x39d4265425b8412))))) (q (q (q (q (w 0x9ce322890e84bb 0x25bc4b6825d11cd 0x142432c87c10f6e 0x1aea12ec02304e6) (w 0x1a942aa825904ae 0x23146c08701061e 0x76c1e98817062a 0xbe40928cba84af)) (q (w 0xd641ab80af021e 0x1bfc12b8365005a 0x28041e9876912de 0x13fc0a887b50f82) (w 0x1c49a8651097a 0x974322831508ca 0x1ccc3748148805b 0xf4c17d8411163a))) (q (q (w 0x156c28c8053061e 0x82412d8315005a 0x22c3f08103000a 0x12341158154805b) (w 0x8c3f0802d000e 0xb02016c103000a 0x1c3c3c380151b72 0x1c143e987cd06ca)) (q (w 0x14404b887102d6 0xa240e781d305c6 0x1bdc64d84190bca 0x88c00684e70e5e) (w 0x40400488fd1026 0xc542f783430c7e 0x40c00280230a4a 0x2f4c0b9400d805a)))) (q (q (q (w 0x239c0208d4b113a 0x1ba437f82cb16c6 0x1f044b78e5d0f7a 0x19443db89851962) (w 0x340028023002b 0x36016864b0206 0x192c00680b70059 0x541a1400d805a)) (q (w 0x1f044b785d8802b 0x54246812f089e 0x157c04c40158c96 0x8c00680148083) (w 0x360028103005a 0x4a00ac5cf1051 0x110a016c00d011e 0x1460118869047e))) (q (q (w 0x10e429d816d10c1 0x1f842f782cb15d6 0xb443a800500a2 0x342488023001a) (w 0x2bfa002c00d02c6 0x9ec19880f9137a 0x15f4204826c801b 0x1ca41288a8b037e)) (q (w 0x25b43b48711065a 0xa7c148402d897a 0x7c2ad851507e2 0x5c46f87f311ca) (w 0xb4122401f8a76 0x1fcc19c88c9003e 0x34415850d11be 0x341fc801711c2)))))) (q (q (q (q (q (w 0x232200fc7e111c2 0xb60798063055a 0x72419c8771003d 0x1edc4c28ceb005a) (w 0x20ac28686590f6a 0x238444d81b3001a 0x1401183ad0bde 0x9200fc7e1002e)) (q (w 0x25b44f189a30a7a 0x237c22140258876 0x7c01183ad002e 0x143468c401f8fc2) (w 0x8a016c54101ce 0x9941784051856e 0x226c325801e80c7 0x3444d401f831a))) (q (q (w 0x110a006c3ad11c2 0x8c006854107e6 0x7c00b88df0fe6 0x278c29f400d800a) (w 0x22e54387b712da 0x363f0800d0319 0x150449f862d0355 0x8441308748811f)) (q (w 0xf4422e85d1053a 0x25e038852b0b62 0x156c1f8821b061d 0x142450e864e816f) (w 0x226c325800c81e7 0x40e325889a801b 0x268c2c982270631 0x14342fe8b2f0286)))) (q (q (q (w 0x1edc4f1896d0876 0x5c3f9818d14e6 0x50e0fb8b10824b 0x50c05b8c211191) (w 0x50e00b855b0a2a 0x7dc25c89490cd1 0xae40a280a50c5e 0x261418783d3057a)) (q (w 0x9143db88c90aaa 0x5c28686511842 0x17f40a188e50bfa 0x494470850d11da) (w 0x20ac00b88b50fc2 0x1914011801f001a 0x237c47684431136 0x20ac00b87e1024a))) (q (q (w 0x74011801f001a 0x97c1db41258206 0x226c3db8363130a 0x49400f80050cb2) (w 0x5c286801f802e 0x4ca0a1c00d1056 0x50c3f04133854e 0x141c00f401d803a)) (q (w 0x34415801711ca 0xa44154830e802f 0x49400b855b0a22 0x74321801d02ea) (w 0x6340f3882a802f 0x8c00680170fc2 0x241a1400d8206 0x20425c87b8802f))))) (q (q (q (q (w 0x5e4078831b014a 0x227c00ece650662 0x229444c84ff004a 0x278c4c28aa912d2) (w 0x17bc13d86510f6e 0xdec0d98460803f 0x39941744103845a 0x8ac081801e824b)) (q (w 0x50e08188ae803f 0x39d42f181b912f1 0x1edc4b68e130116 0x360464d84ff097a) (w 0x5264e187c112de 0x2bc2af82b9061d 0x2e2057c23b01e2 0x2e646d8af506fe))) (q (q (w 0x5241398071015e 0x1c44457822d06f6 0x23fc40b89c30f6a 0x24d4462814309fe) (w 0x4a00fc017003e 0x4e13d803b0012 0x29a2057c103006d 0x4c27f80af0a82)) (q (w 0xdbc12a41038212 0x6520a1cb1d0212 0x236c1e987af040e 0x38c075818f0f76) (w 0x13442f182171352 0x10ec29f8a1d1526 0xdc031814304e6 0x1c744b689e31c26)))) (q (q (q (w 0xdbc32787b50f6e 0x42400984ff097a 0x40c05788ff102e 0xd12009c7e1003e) (w 0x7e12481f7045e 0x94412882908d6 0x20b413d85ef0382 0x123432987b7130a)) (q (w 0x13fc012c91d000e 0x20b4246882701b6 0xf943f080070fae 0x1e0c0ad88d8815f) (w 0x10ec27e8a9b0936 0x17bc468846b0e16 0x123413d803b06e2 0x2e8c65d40eb800e))) (q (q (w 0xc3c3038555041a 0x25a441480c7071a 0x1edc3b4897b130a 0x1c32785ef0f6a) (w 0xf9405780eb09fe 0x1f840038013091a 0x123401288268027 0x9600387d7105a)) (q (w 0x1c8a050c3330141 0x2be19885750a76 0x2baa04bc37b012d 0x156c28c80af0a82) (w 0x4c00b87e10bde 0x3ae19881ca815f 0x36044bc81d30a35 0x178c2f886871936))))))) (q (q (q (q (q (q (w 0x1f0447f896f0116 0x138408488c50ca2 0x2dc05c4103902e 0x40c487807103fa) (w 0x22bc116837b0136 0x19443da871101d6 0x424462855b0a32 0x1f8400b80af09c2)) (q (w 0x8c002800d0026 0x2be06d87e08137 0x20941e6801f1051 0x1234012891d032e) (w 0x1c41387d7105a 0x66a00fc7e1015e 0x93c21c85a708a6 0x1e1c14a857d0b26))) (q (q (w 0x1f34037846712f6 0x19c427d83cd0f8e 0xd8c2f7854114d2 0x96003848d0332) (w 0x20405bc6030555 0xc6c05280250366 0x8b41b1813300c6 0x4c057801f0332)) (q (w 0x343f08023000a 0x5f46c540138136 0x7e055833f0342 0x27c06882270e69) (w 0x19841ea859d15f2 0x14f400f88d9065a 0x243410e80ad0a76 0x17f419880f915fe)))) (q (q (q (w 0x12f431f88130046 0x14ac6238b3e803f 0x157c635802580e2 0x2cec30c8ab08137) (w 0x93c1318a450afa 0x28c1668295053a 0x946c78d011b16 0x18fc2fe8aff01ae)) (q (w 0xaea04fc0710a56 0x2a8c3e786e906ce 0x73c20a83d30046 0x25bc3c3809b013e) (w 0x1f4c3e6890d12f6 0x150455183530f8e 0x18fc49988c3003e 0x141888343138e))) (q (q (w 0x2e2400680230bfa 0x7c244803a803f 0xcfa00fc00504f6 0xf6c548409b8156) (w 0x13fc0b781eb109e 0x2c448388b90ff2 0x8ac19880f915fe 0x1c188829706f6)) (q (w 0x2fc466409f8bfa 0x296c0a18661038a 0x18c08484ff0c9e 0x27c058803706de) (w 0x7c00680050046 0x10dc05588da813f 0x205c2f989770116 0x13fc32a87b711fe))))) (q (q (q (q (w 0x73c65c40a3926a 0x30c051890f15fe 0x13fc462829706f6 0xf5c32740a3926a) (w 0xcf4134859b0c0e 0x13fc232843b08be 0x243c0a18656815b 0x28c1b78063015a)) (q (w 0x7c04f893509fe 0x7e011800d000a 0x27e6b8862b13c9 0x8441e58cb70f59) (w 0x146419880f90147 0x37c05140ad9b16 0x1e1c20a82f3039e 0x1f4c3e6896f0ec2))) (q (q (w 0x1464056854103aa 0x28e1e983111b16 0xc440518367013d 0x10ec2fe8b050142) (w 0x2bfa04fc55b0a32 0x2f62051c33101f2 0x169c20a8e1103a6 0x186415f845307a6)) (q (w 0x164c15d843f0c0e 0x25ec4b787870dd2 0x1f1c3e987cd0f9e 0x17f418881d51562) (w 0x2b62a080230afa 0x243401c80710146 0x253c1a189c7013e 0x1384050800d0046)))) (q (q (q (w 0x7c28c855b000a 0xa5a01cc7e10026 0x26a04fc4e10212 0x247410c88cd01f2) (w 0x1fe44788559032e 0x1504580409b9172 0x1384084809b0146 0x7c04f837b0bfa)) (q (w 0x8c00680b1000a 0x5bc04580fc8137 0x1c2f9831106a2 0x142432a87bd0dd2) (w 0xdec06183cb05ae 0x231447f8817052e 0x56204fc4e10212 0x28c04b8d811936))) (q (q (w 0x38544b789e30dd2 0x1f043db87bd06f6 0x27c4878651052e 0xe404d8817118a) (w 0x156c28c8109160a 0x14011801f09c2 0x7e00987e1001a 0x246c161821f0111)) (q (w 0x1d342fd84590152 0x4740d787050036 0x32c41c784950e7e 0x26147428307110e) (w 0x1c443b4896f0e1e 0x194c3da87c10f6e 0x1f5c416882700f6 0x1c24680b10bfa)))))) (q (q (q (q (q (w 0x31c0558d628073 0x296c0a686611052 0x2c9c01c8363164e 0x1406d882507ca) (w 0x1f840098007091a 0xe6006801f0046 0xf6c1ee84cd0709 0x5bc48e82cb06a2)) (q (w 0x209c2fe80070e46 0x1c24687d7105a 0x1ae45ff875880f7 0x110426284b7043e) (w 0x2ac43e68cdb087e 0x1a84330813f0936 0x97c2b988290a76 0x17f43eb882d02a6))) (q (q (w 0x15f4003848d0162 0x119c03780ad0622 0x37ac05280a70972 0xd8c09880630266) (w 0xe42ad851500f6 0x209406d80b108d6 0x8c009801f091a 0x343f08007000a)) (q (w 0xcd414f84068027 0x6040bd8053061e 0x7e2a782390a72 0x5e003801717e9) (w 0xe63328273113d 0x10cc554861d08e5 0x10ec73a814903d6 0x1d143db89e312da)))) (q (q (q (w 0x18e27f864f0f7e 0x12e40cd80350f71 0x1c42958b1d014a 0x226464d8182806b) (w 0xd416b818501e2 0x90418d8453023e 0x25bc2aa855f0036 0x1edc4b68e130f82)) (q (w 0x364c0318039097a 0x13fc32787b50ed2 0x5c0038bf50c4a 0x8c00687e1000a) (w 0x14ac0f7889d0026 0x1da46c980630072 0x189427f864f0f6a 0x4c5fa8023002e))) (q (q (w 0x191400687e1000e 0x4c7118013003e 0x1f840038bf50166 0xda00bc013001a) (w 0x1c5fa80170c8a 0x14009800d0fc2 0x6e5c08012802f 0x181c188812d02a1)) (q (w 0x19443de86e91c2e 0x5c00687e10c4a 0x4e00980230036 0x156c18783d302dd) (w 0x3400b801b0026 0x5e32583428027 0x144009401b8026 0x1f9c48e401f8036))))) (q (q (q (q (w 0x3400f801b113a 0x192c009401f915e 0xd400f8448806b 0x4c0db800d000a) (w 0x192c20181c2803f 0x2274455403782ea 0x1a7c01b81d917b6 0x7a4329864b0f82)) (q (w 0xb2c21884428073 0xe4232803700a3 0x2aa402c899c806f 0x261455185ed13c6) (w 0x192c1be40398bfa 0x34011801b006e 0x22ba01bc01f0026 0x22ba01ac037006a))) (q (q (w 0x7dc08240378c96 0x399409283a10102 0x26144b48899018e 0xc444b844f0f6e) (w 0x4c32585ef02ea 0xd400f813d0046 0x113c01c87b6806b 0x8c00984c30062)) (q (w 0x192c01a801f027a 0x81430840358026 0x11bc23482290c3e 0x14420786ed0f3a) (w 0xe6c53384950052 0x17bc6a582cb10e2 0x1ed44bd87e7113a 0x1ef437489e30d3e)))) (q (q (q (w 0xb6c3db89851962 0x1f044b78419153e 0x76409e8031089e 0x7641a8864b04f6) (w 0x8c0098005006a 0xdc006801b003e 0x1600986430026 0x2631f80091071)) (q (w 0x145403e400d8686 0x11dc2aa82308027 0x9343b58743166a 0x2434298805b0876) (w 0x24cc2808813027a 0x7e149809c8037 0x9ac2c087470811 0x14045568d050e32))) (q (q (w 0xa625e81190c6e 0x119401483d30255 0x204c47e87f103f2 0x7e401189330036) (w 0x46a00dc875000a 0x2642ba84b10a76 0x1d400c843c8053 0x15ac04a80cb0e26)) (q (w 0xd6053813d0a76 0xd40d28337016d 0xef418b8081078a 0x7e401183d30562) (w 0xc3c002827f0fe2 0x23f40fc890d0052 0x198400d855b1026 0x9fc00f88d9065a)))))))) (q (q (q (q (q (q (q (w 0x8c4a7800d000a 0xa61a1863f10ea 0x156c0fc85150395 0x198400d8029006b) (w 0x253c00f88d9065a 0x141a1863f04fe 0x58418b400d801a 0x7e142842b0037)) (q (w 0xd0c31f80c51185 0x3600287f1001a 0x15bc0d0847f0469 0x149407d80ef070e) (w 0xa60ba800503f2 0xa41c48127009d 0x7e43f8864b0c7a 0x3400f8029800a))) (q (q (w 0x3600281f90fe2 0x92c2d7802f0769 0xcfc1e280910852 0xbbc0fc80f906ee) (w 0x16c0708a54803f 0x88c40988fd121a 0xbe011894f0bfa 0x2cd201bc29303b9)) (q (w 0x6fc168840904da 0x1e0c3c58769041e 0xe61968501097a 0x133c204897d0ed5) (w 0x1a6402b40598a02 0x1640a586cd0d26 0xe8c2cc8acb087e 0x6d41ef83e10072)))) (q (q (q (w 0x10345ef803711b2 0x17f4111881311fa 0x24cc2808119129e 0xbc232803504fe) (w 0x122443a801f1072 0x8c1a0834304fe 0x230a006c00d000a 0xbbc0628ad906f2)) (q (w 0x36002800d0686 0x15bc4da847f1ab5 0x149407d836b070e 0x32017c17503f2) (w 0x6c1ff400d802e 0x3d4462401b86d6 0xde14981f2806b 0x78c34580e305b9))) (q (q (w 0x83c1f0824707be 0x9bc6c781668073 0xe446184750b9a 0x10ec145890d07a6) (w 0x2b341d18599087e 0x1c3c3b0878716de 0x1f4c3e6871d0dbe 0x198433787890f8e)) (q (w 0xddc563803711b2 0x20e411185fd03fe 0x1420680230012 0x262a0881311fa) (w 0x243201cc1150379 0x24cc2ad82f30026 0x19bc3e687610f0e 0x24a407385410486))))) (q (q (q (q (w 0x248421540138cc2 0x2364691801280af 0x2400280230072 0x21d44a789290686) (w 0x2cd202cc00d0086 0x156c4be89330ed6 0x2364149830f0aaa 0x88c49485410026)) (q (w 0x2341f740138bfa 0x24cc138855b0a2a 0x236433080690f12 0xd8414280b508ea) (w 0xca448680131186 0x39c02c82230bfa 0x24a42a083430012 0x8c0218875129e))) (q (q (w 0x12a004c00d000a 0x3608c83730a0a 0x312004c0170011 0x259c38f4013822a) (w 0x313444c88a5065a 0x278c55487b50e22 0x5e2f786510f6e 0x14ec2ad85190521)) (q (w 0xe244518ceb002e 0xabc18b80a7085e 0xf4c14982b1077a 0x1edc3f881f90c9a) (w 0x5e2f783410ca2 0xc5c310855f06cd 0x5c215804b85fa 0x19442f787bd0dd2)))) (q (q (q (w 0x8c43087f103f2 0x141a080290012 0x1661bb8014802f 0xe41588317078a) (w 0x18c02c810680c7 0x8c00b80390fe2 0x226200bc009000a 0x19443db87e11992)) (q (w 0x18e25c85a080b3 0x1a6002829300b1 0x41c1c481ff01b9 0xd04326805901fe) (w 0x2400b800500d2 0xc5c2588040802f 0x1494086842b0c52 0x3fc083838903fe))) (q (q (w 0x1ba44b488990526 0x17bc3db87bd130a 0x1061a0864d0ca2 0x1662928239022d) (w 0x2400280410045 0x5200bc861002e 0x8c00b8039008e 0x24d200ac009000a)) (q (w 0x11c4574017886a 0x560028015091a 0x17f41a0801f019d 0x1a601180050526) (w 0xa4c0348abf1051 0x1a600280230bfa 0x14ec3d289150b41 0x227c111891f1922)))))) (q (q (q (q (q (w 0x17f400287e1026a 0xd0400f82b70046 0x1d600280230012 0xa2436a8c4d00bd) (w 0x1e9437f89e30d1a 0x194464887c10f6e 0xbf450482230bfa 0x4d441282ef0856)) (q (w 0x7e411185fd1062 0x1a403a81b7105a 0x8c00a8009000a 0x1a62a0891e80bf) (w 0x1a203ac55b0275 0x2402f89390446 0x1d202fc023002a 0x13ec04c816901ae))) (q (q (w 0xef406480c114b6 0x10a421786610562 0xdc1bb809310ca 0x17c41081ff10c2) (w 0x241a080050046 0x17e0ff8044806f 0x14ac02f87ff1269 0x193449583c90042)) (q (w 0x17cc186848d11fe 0x21dc011801517be 0x1640028009006e 0xdc246800503fe) (w 0x7fc00d8896802b 0x10aa00dc005008e 0x209201bc1f90fe2 0x1400d88270026)))) (q (q (q (w 0x23c45c401b802a 0x13ec292852b0fc2 0x16661a8aae808f 0x540028293050a) (w 0x225a02fc0230012 0x85452d401f803e 0x198457c889f0406 0x10a43f082ef1132)) (q (w 0x7c030802f0282 0x140ff80150012 0x17c011801b0446 0x15bc2a4827e803f) (w 0x225c45e8047029a 0xafc2ad80f503fe 0x28dc31084b10c0e 0x17f418684e70f46))) (q (q (w 0x24011805f003e 0x7e002801b002a 0x7c017c0f510c5 0x2c9a00fc015000a) (w 0x11c415f82370ab6 0xa0c303807900ee 0x1bdc6b8870d0f9e 0x265c3308a8112d6)) (q (w 0xbbc414824f09ce 0x209406280b508ea 0xa1411185fd061a 0x8c00f8821104e) (w 0x6c00a8009000a 0x560028015006a 0xa4001853b19d5 0x141de82010526))))) (q (q (q (q (w 0x2552001c0230bde 0x156c46985070232 0x2340f4401b8aaa 0x80408b401f89f6) (w 0x16c0068a68806b 0x144429088d3119a 0x71c13f801f006a 0x261400189690036)) (q (w 0x1edc38887690d3e 0x4f432887b50f82 0xa4c1e980230bde 0x111c02c8005077a) (w 0x4f400280230526 0x1ef2001c009002a 0x157c32c82bf171e 0x1f8417e83170a1a))) (q (q (w 0x360028029006e 0x16200dc64b0081 0x1f8400d88970072 0x14001800d038e) (w 0x8c2f78009002a 0x3fc17f80568007 0x1ba402589691132 0x19643db87bd130a)) (q (w 0xc1428013025e 0x2401180050bde 0x4541c44003802a 0x2482006c42d0856) (w 0x218200dc00d05d6 0x26144b488650072 0x21bc283864f0f6e 0x232014c5ef0ab6)))) (q (q (q (w 0x2afc43240358a2a 0x8c00285ef0526 0x6c4b488648073 0x1ef44c286e90096) (w 0x4f432686510f6e 0xa401c83b30bde 0x2400180050046 0x21c49c4003802a)) (q (w 0x103414988cb0fde 0x32443e68969061a 0x121c30382c90bfa 0x8c0028c910f4a) (w 0xa600480150006 0x1da4274862d1cd1 0x141c32887b50f6e 0x15542ad886f0232))) (q (q (w 0x25a401f88648073 0x17f432887b7130a 0xbc01180050072 0x2400280030052) (w 0x3943ea4003802a 0x6c0eb81cf11b6 0x13041e98037001a 0x1c443b4869f12aa)) (q (w 0x46432a87b50f82 0x156c18b89350a0e 0x4f432685550abe 0x36462887711fe) (w 0x3a408781371255 0x278c21e8349044a 0x1edc49a871112da 0xcb432a81450f6a))))))) (q (q (q (q (q (q (w 0xef446d80a7003e 0xc3c47f83d30526 0x14462800d0037 0x2400188770046) (w 0x4c457400d802a 0x360018005001a 0x10042ca86310225 0x88c18685f30bce)) (q (w 0x1f0437f87b50ed2 0x141c32a87b713c6 0x23fc2aa855b126a 0x2400188770046) (w 0x2312006c00d002a 0x341d988770036 0x8c00480150006 0x13f44174003800a))) (q (q (w 0x20e431e81771062 0x2610084fb065e 0x22006c381065d 0x3441c88330706) (w 0x212004c20109f6 0xa542d88279001e 0xc7c215400f8196 0xf141a1401383f2)) (q (w 0x6e15889e7002b 0x112c0c48c4f05a9 0x287c49487a10202 0x1f343b0878705e6) (w 0x348c29d819d0cde 0x14641e5857101be 0xa4c46c8661055e 0x279c1d5806b0702)))) (q (q (q (w 0xef40fe890d0562 0x1400182390086 0x6c00240298046 0x34f42fe81148037) (w 0x10ec00d85410686 0x342928929097a 0x243401489330012 0x20e41c083ab03fa)) (q (w 0x8c11c80430076 0xc15889e704f6 0x236433083bd0402 0xd0a004c0050526) (w 0x51c015401b86ea 0x10fc34284d9044e 0xb74145851b0316 0x74415182a50542))) (q (q (w 0x28c436f8393072a 0x1f1c3e987d10e3a 0x15040bf866f0ec2 0x17f4196866101ce) (w 0x541a1811505c2 0x204c47e801b00aa 0x236413d8043034e 0xef44f38009014e)) (q (w 0x141e982930562 0x260ee80030046 0x10a421381ed0e91 0x6e29b83a6802b) (w 0xa62fe8c211131 0x226444f88010fc1 0x2094012800d0a4a 0x1fc44f383c50402))))) (q (q (q (q (w 0x140c1ae402b80aa 0x229444c889f0fc2 0xe62328050805f 0x3201dc4fb0019) (w 0xec576403f8a4a 0xee0a685411066 0x48201fc201007d 0x3c19340418fba)) (q (w 0x37ac23284b900de 0x4e441489d30082 0x279c01d827f007e 0x234a007c5fd0402) (w 0x18bc3308c35028a 0x17f400789650077 0x84a007c0550312 0x2043f889e70c06))) (q (q (w 0xa4c15883bd055e 0xa2020c0050006 0xa61ba83810062 0xa4015803b155d) (w 0xf2c0ce82908057 0x1541e284470a32 0x1044f3802b0052 0xa4c1e980090046)) (q (w 0xc15882af050a 0xae11c8005077a 0xee1ba8381088d 0xe4017803f088d) (w 0x8c01d8055022a 0x9ec2e78252805f 0x19c40cf87ce8073 0x15c404c853b0962)))) (q (q (q (w 0xec28c84468077 0xbc01c8055022a 0x2400180230bde 0xef410082850526) (w 0xbe0158239000a 0x15d42bb8d0908f9 0x61c29a80d90c96 0x804326800f168e)) (q (w 0x8c01480550312 0xb4047882e801f 0x146428a851104fe 0x624007803b09f6) (w 0x24001802900aa 0xac4142829307a6 0x141de8201055e 0xbc01185fd0472))) (q (q (w 0x22ba004c1dd0056 0x24002800306ea 0xa61678036801f 0xac44f383c5115d) (w 0xb600488ae8057 0x7ec017c0330109 0xa542d6829c8067 0x3cc02981930432)) (q (w 0x24d447f88170be6 0xfc487892b0472 0x514246806b004a 0xcb410083d3126a) (w 0x279c462829311b6 0x4540158b890562 0x24aa012c3bd00aa 0x243c389853b0626)))))) (q (q (q (q (q (w 0x7f413b85750c96 0x205c011806b0a32 0x45410088c511fe 0xf8c1f48ade8073) (w 0x23fc40b8023121e 0x20ec49580e70c9a 0x43c0888137006a 0x19543da87110692)) (q (w 0x156c01c883b003e 0xac0168115004a 0xef446d8055065a 0x2e2446283d30526) (w 0x8c00280030012 0xf0c4574025801e 0x9400280030012 0x10a417788ae8057))) (q (q (w 0x7fc094402d83f2 0x1da452089ba8073 0x141c2aa86550f6a 0x1524495403b9712) (w 0x12c42bb853b0322 0x19543de86e90c46 0x141c21682fd0be6 0x46401d82bf0c0e)) (q (w 0x53a01fcb89115e 0x321434f821914fe 0xbe432a85f30f82 0x73c4908423053e) (w 0x46401d82bf007e 0x22bc49e8b890a0e 0xb401c883b002e 0x231400780250056)))) (q (q (q (w 0x8c00280030012 0xe002800302ba 0x2600283770685 0x2432286390711) (w 0x423d40098006 0x1c441a3824f10c2 0x2662000c32d0f6a 0x117c0008655150e)) (q (w 0x190c02986070fc2 0x7f42e9889700fe 0xa4c1e988990472 0xc004864d077a) (w 0x19345bf800506ee 0x3d40ee80030012 0x11f42bb4001800a 0x108411c852d0ae2))) (q (q (w 0x190c1c08383077a 0x42c0d2400983ba 0x104c1a1400f874e 0x2f4039800f058a) (w 0x15dc2f084fb0a2a 0x108429686730ae2 0xa4c15883bd055e 0x190c004855b086a)) (q (w 0xe045fa837506be 0x2600180050002 0x5e44b83ed1149 0x22012c3431132) (w 0x4a004c0030c0a 0x9b2009c30f08ae 0x46425e8cbb037e 0x1da44b6832d07c2))))) (q (q (q (q (w 0x1edc44b88a50fc2 0xd0c1f586550f6a 0xda41ba82c5004a 0xbd4129838117ea) (w 0xebc011800104f6 0xc004841b086a 0x60018643000a 0x262a781650345)) (q (w 0x1f84430889d0041 0x88401182fd114a 0xc5fa81cd000a 0x8606480050402) (w 0x26428a85f3082d 0xd0c01080170ab6 0x226414283d30c86 0x2ec00482210046))) (q (q (w 0x804000842f0192 0x140018293077a 0x5600a82c88013 0x1400a86450011) (w 0xd0a004c0010006 0xc0048021877e 0x22c44f402b800a 0x1f8444e87e719de)) (q (w 0xbd45fa852d00c6 0x123a016c643077e 0x218444e88970bce 0x1ed43e087110dfe) (w 0x5c2ad801f0caa 0xef4053802b005a 0x22641af83d3050a 0x1400483af077e)))) (q (q (q (w 0x260ee80230006 0x5602a83bd0029 0x7fc006856b0065 0xbc06540178016) (w 0x7fc006806b0ada 0x364684400d8016 0x3429c8187168e 0xbd40ff832b002e)) (q (w 0xac45fa800b01aa 0x2400a841d077a 0x1fc00280030002 0x4a4001800517ea) (w 0xc5fa800103fe 0x52005c0050012 0xd444f400d8042 0x22743f387e10116))) (q (q (w 0xef400680250ab6 0xebc17a83bf07a6 0x4a400a835f0be6 0x240d8800b0046) (w 0x190c00280030002 0x107c0ee40038006 0x400480150006 0x7d41de4001800a)) (q (w 0x10a2001c427085e 0x48a002c3bd03ca 0xe6417e842b03ca 0xa4c03681710c0e) (w 0xb3c0f84009863e 0x1418b400b8fe2 0xe3f880030442 0x6940d080830199))))))))) (q (q (q (q (q (w 0x362f082aa800b 0x4a00ac58b0001 0x218444c80138526 0x7e3238000802f) (w 0x2010c6410001 0x5422240238c92 0xae1198000804b 0x2016c7f70001)) (q (w 0x8f4000402f8b7a 0xd60ab80008067 0x200ac0150415 0x3fc0954001856a) (w 0x99c01640398526 0xac57b402d853e 0x1c406b80670022 0x460fc83810a56))) (q (q (w 0xb3c01483450779 0x22640188c208053 0x5400980290bee 0x4601681530022) (w 0x270c069801d1131 0x1c4128001114a 0xa5c44b889d115e 0x4400f87e11136)) (q (w 0x1cc236800e8003 0x13c15883bd0102 0xb40a9801f0fe2 0x200444f40078026) (w 0x3e45188af002e 0x413d801f000e 0x1c007800a800f 0x1e000827b003e)))) (q (q (q (w 0x1f84005c1991135 0x4600f8007001f 0x259418d80810019 0xcc3178179024a) (w 0x10e402e400d9cca 0x20c07b8065007a 0x116c58287a70032 0x9ec27085190ab6)) (q (w 0x1a9439f8033027a 0x1b9402686928027 0x3400988a504ea 0x12a434387970c22) (w 0x22746a68d8118aa 0x25bc3da87110fce 0x1d143db89850f82 0xf043de86e90f7e))) (q (q (w 0x142432984031132 0xa5c44b88af113e 0x4400f87e11136 0xda000c001000e) (w 0x157c00d8317077a 0x6ea003c7f103f2 0x1c2ba857702be 0xc1c4846d008a)) (q (w 0x22001c1f90fe2 0x2afc3de88990dd2 0xe00185f70ca2 0x141fe80ed0f4d) (w 0x226423682ad1cca 0xa5c0058331032e 0x1f9c45780031136 0x7c4518897113a))))) (q (q (q (q (w 0x248401c40018002 0x261414981d502e2 0x194458a87b71132 0xe00f88a30a82) (w 0x22bc001891d1135 0x444b889d0fce 0x8c1a180210046 0x3c001c0f50003)) (q (w 0x1c40174005803e 0x1cfc0f04007806a 0x35340d684a90532 0x13fc500841118aa) (w 0x1edc3b4896f130a 0x229432887b50f82 0x347444e84650c26 0x1240ef4009800e))) (q (q (w 0x1a0c24a86e10de6 0x2f5462a8d4d035a 0x1f0437f896f0822 0x142432c87b7130a) (w 0x4f41a08009113e 0x1c68e8861113a 0x7c3f088af1136 0x2600080050006)) (q (w 0x9c012873b0351 0x272c55085f515c2 0x184c4528aeb09fe 0xa1a005c89d08ca) (w 0xb9c171862708de 0x198419d86ff0dd2 0x76c0e987c10f7a 0x196416c875f15c2)))) (q (q (w 0x2c44f850903d6 0x226c43085411a3a 0x1f841a087e7115e 0xc0048007003e) (w 0x840118001000a 0xe7424480230686 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h48 h52 h56 h58 h59 h63 h64 h109 h120 h122 h123 h125 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3922,(R u1 Z5 1),(R u1 Z5 1)⟩,Z804,Z1595,Z2773⟩,⟨⟨Z287,Z4002,Z287,Z287⟩,(R (R Z992 u28 28) u52 52),Z1858,Z3317⟩,⟨⟨Z482,(R Z4101 u63 63),Z482,Z482⟩,Z1184,Z2227,Z3519⟩,⟨(R u109 Z635 109),Z1437,(R u57 Z2497 57),Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,Z876,Z1638,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4023 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1025,(R u37 Z1912 37),Z3351⟩,⟨⟨Z515,(R Z4130 u63 63),Z515,Z515⟩,Z1219,Z2260,Z3593⟩,⟨Z701,(R (R Z1496 u89 89) u125 125),Z2613,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z905,Z1732,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z366 71),Z4044,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1098 u30 30),(R u57 Z2080 57),Z3424⟩,⟨⟨Z548,(R (R Z4152 u48 48) u63 63),Z548,Z548⟩,Z1341,Z2348,Z3651⟩,⟨(R u71 Z740 71),Z1540,Z2682,Z3864⟩⟩,⟨⟨⟨Z164,(R Z3981 u26 26),Z164,Z164⟩,Z945,(R (R Z1814 u97 97) u103 103),(R u57 Z3112 57)⟩,⟨⟨Z444,Z4067,Z444,Z444⟩,(R u7 Z1143 7),Z2170,Z3469⟩,⟨Z593,Z1421,Z2414,Z3710⟩,⟨(R Z782 u48 48),Z1565,Z2753,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3926 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z821 1),Z1603,(R u56 Z2807 56)⟩,⟨⟨(R u7 Z304 7),Z4008,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z996 u28 28) u52 52),Z1868,Z3321⟩,⟨⟨Z486,(R Z4107 u48 48),Z486,Z486⟩,Z1193,Z2237,Z3528⟩,⟨Z652,Z1444,Z2511,Z3780⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z885 u26 26),(R Z1655 u128 128),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4028 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),Z3372⟩,⟨⟨Z523,Z4137,Z523,Z523⟩,(R Z1231 u120 120),Z2266,Z3612⟩,⟨(R u7 Z707 7),Z1527,(R (R Z2619 u52 52) u59 59),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z910,Z1753,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 Z370 71),Z4050,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1104,Z2124,Z3433⟩,⟨⟨(R Z567 u28 28),Z4159,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1364 u28 28) u59 59),(R u109 Z2356 109),Z3661⟩,⟨(R u71 Z748 71),Z1544,Z2689,Z3874⟩⟩,⟨⟨⟨Z183,Z3985,Z183,Z183⟩,Z952,Z1822,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z455,Z4073,Z455,Z455⟩,(R u71 Z1158 71),(R Z2193 u59 59),Z3477⟩,⟨Z597,Z1425,(R u109 Z2424 109),Z3716⟩,⟨Z790,Z1581,Z2758,(R Z3904 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2832 u63 63)⟩,⟨⟨(R u7 Z314 7),Z4014,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1002,(R u37 Z1876 37),Z3327⟩,⟨⟨Z496,(R Z4113 u63 63),Z496,Z496⟩,(R u56 Z1197 56),Z2250,Z3572⟩,⟨Z665,(R Z1468 u30 30),Z2560,Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z892,(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z4033 u26 26) u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,Z2011,Z3382⟩,⟨⟨Z535,Z4141,Z535,Z535⟩,(R u57 Z1251 57),Z2273,Z3616⟩,⟨(R u7 Z716 7),Z1531,(R (R Z2641 u113 113) u123 123),Z3841⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,Z918,(R (R Z1763 u97 97) u102 102),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4056,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1126,(R Z2138 u58 58),Z3439⟩,⟨⟨(R Z572 u28 28),(R Z4166 u63 63),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1373,Z2368,Z3668⟩,⟨Z759,Z1551,(R Z2696 u120 120),Z3878⟩⟩,⟨⟨⟨Z187,(R Z3992 u48 48),Z187,Z187⟩,Z961,Z1836,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z470,Z4079,Z470,Z470⟩,(R u71 Z1167 71),(R (R Z2217 u105 105) u123 123),Z3496⟩,⟨Z605,Z1429,(R Z2482 u128 128),Z3742⟩,⟨Z796,Z1585,(R u56 Z2765 56),Z3908⟩⟩⟩,⟨⟨⟨⟨Z35,Z3936,Z35,Z35⟩,Z864,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z319 71),(R Z4018 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1020,(R u37 Z1907 37),Z3335⟩,⟨⟨Z503,Z4120,Z503,Z503⟩,(R u56 Z1202 56),Z2256,Z3578⟩,⟨Z689,(R Z1472 u30 30),(R (R Z2567 u52 52) u58 58),Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3957,(R u65 Z70 65),(R u65 Z70 65)⟩,Z901,Z1712,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z361 71),Z4038,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1076,Z2055,Z3388⟩,⟨⟨Z544,(R Z4147 u48 48),Z544,Z544⟩,(R u122 Z1329 122),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3632⟩,⟨(R u7 Z723 7),Z1535,(R (R Z2646 u113 113) u123 123),Z3860⟩⟩,⟨⟨⟨Z160,Z3977,Z160,Z160⟩,Z932,Z1788,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4062,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R Z2143 u58 58),Z3449⟩,⟨Z576,(R (R Z1390 u89 89) u123 123),(R (R Z2407 u48 48) u63 63),Z3691⟩,⟨Z770,Z1556,(R u37 Z2712 37),Z3896⟩⟩,⟨⟨⟨Z264,(R Z3998 u63 63),Z264,Z264⟩,Z969,Z1853,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z478,Z4091,Z478,Z478⟩,(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),Z3510⟩,⟨Z628,Z1433,(R Z2486 u128 128),Z3754⟩,⟨Z800,Z1590,(R u56 Z2769 56),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3923,(R u1 Z10 1),(R u1 Z10 1)⟩,Z811,Z1597,(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨⟨Z290,Z4003,Z290,Z290⟩,(R Z993 u52 52),Z1861,Z3318⟩,⟨⟨Z483,Z4103,Z483,Z483⟩,Z1187,Z2231,Z3522⟩,⟨(R u109 Z641 109),Z1438,(R u57 Z2499 57),Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3941,(R u1 Z41 1),(R u1 Z41 1)⟩,Z877,Z1646,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u71 Z330 71),(R Z4025 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1028,(R u37 Z1913 37),Z3352⟩,⟨⟨Z519,Z4132,Z519,Z519⟩,Z1220,Z2261,Z3596⟩,⟨Z702,(R Z1497 u125 125),(R (R Z2615 u52 52) u59 59),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3962 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z906,Z1734,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z367 71),Z4047,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1100 u30 30),Z2117,Z3425⟩,⟨⟨Z551,Z4155,Z551,Z551⟩,Z1355,Z2349,Z3653⟩,⟨(R u71 Z742 71),Z1541,Z2683,Z3866⟩⟩,⟨⟨⟨Z179,Z3982,Z179,Z179⟩,Z947,(R (R Z1817 u97 97) u103 103),(R u57 Z3123 57)⟩,⟨⟨Z447,Z4070,Z447,Z447⟩,(R u7 Z1146 7),Z2179,Z3470⟩,⟨Z594,Z1422,Z2415,Z3712⟩,⟨(R Z783 u48 48),(R Z1577 u63 63),(R u56 Z2754 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z823 1),Z1604,(R u56 Z2810 56)⟩,⟨⟨(R u7 Z305 7),Z4009,(R u7 Z305 7),(R u7 Z305 7)⟩,Z997,Z1869,Z3322⟩,⟨⟨Z490,Z4108,Z490,Z490⟩,Z1194,Z2238,Z3530⟩,⟨Z654,Z1445,Z2541,Z3782⟩⟩,⟨⟨⟨Z61,Z3945,Z61,Z61⟩,(R Z888 u26 26),(R Z1656 u128 128),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z337 7),(R Z4029 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1971 7) 37),Z3373⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,(R Z1232 u120 120),Z2267,Z3613⟩,⟨(R u7 Z710 7),Z1528,Z2626,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z913,Z1754,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z386,Z4051,Z386,Z386⟩,Z1114,Z2126,Z3434⟩,⟨⟨(R Z569 u28 28),Z4160,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1365 u28 28) u59 59),(R u109 Z2358 109),Z3663⟩,⟨(R u71 Z749 71),Z1545,Z2693,Z3875⟩⟩,⟨⟨⟨Z184,Z3987,Z184,Z184⟩,Z954,Z1825,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z458,Z4076,Z458,Z458⟩,(R u71 Z1161 71),(R Z2194 u59 59),Z3488⟩,⟨Z598,Z1426,Z2463,Z3718⟩,⟨Z791,Z1582,Z2760,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2850⟩,⟨⟨(R u7 Z315 7),Z4015,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1008,(R u37 Z1880 37),Z3328⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,Z1199,Z2253,Z3574⟩,⟨Z670,(R Z1469 u30 30),(R (R Z2562 u52 52) u58 58),Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3952,(R u65 Z66 65),(R u65 Z66 65)⟩,Z894,(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z341 7),Z4034,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1072 u69 69) u117 117),(R u56 Z2023 56),Z3384⟩,⟨⟨Z538,Z4144,Z538,Z538⟩,(R u57 Z1253 57),(R u109 (R u101 Z2304 101) 109),Z3617⟩,⟨(R u7 Z719 7),Z1532,(R (R Z2642 u113 113) u123 123),Z3854⟩⟩,⟨⟨⟨Z155,Z3972,Z155,Z155⟩,Z919,Z1765,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4057,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1127,(R Z2140 u58 58),Z3443⟩,⟨⟨Z573,(R Z4167 u63 63),Z573,Z573⟩,Z1384,Z2371,Z3670⟩,⟨Z761,Z1553,(R Z2699 u120 120),Z3879⟩⟩,⟨⟨⟨Z190,Z3993,Z190,Z190⟩,Z964,(R Z1839 u52 52),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,(R u71 Z1169 71),(R (R Z2219 u105 105) u123 123),Z3505⟩,⟨(R (R Z621 u5 5) u45 45),Z1430,Z2483,Z3746⟩,⟨Z797,Z1586,(R u56 Z2766 56),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3937 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,Z865,Z1633,(R u56 Z2863 56)⟩,⟨⟨(R u71 Z320 71),(R Z4019 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1021,(R u37 Z1909 37),Z3336⟩,⟨⟨Z505,Z4122,Z505,Z505⟩,Z1209,Z2257,Z3579⟩,⟨Z696,Z1473,(R Z2590 u113 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z902,Z1726,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u71 Z363 71),Z4041,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1080,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3390⟩,⟨⟨Z545,(R Z4148 u48 48),Z545,Z545⟩,(R u122 Z1330 122),Z2329,Z3635⟩,⟨(R u7 Z725 7),Z1537,Z2676,Z3861⟩⟩,⟨⟨⟨Z161,Z3978,Z161,Z161⟩,Z935,Z1791,(R u122 Z3093 122)⟩,⟨⟨(R u65 Z424 65),Z4063,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),Z2154,Z3452⟩,⟨Z577,(R (R Z1391 u89 89) u123 123),(R u109 Z2409 109),Z3696⟩,⟨Z772,Z1558,(R u37 Z2714 37),Z3897⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3999 u26 26),(R Z269 u5 5),(R Z269 u5 5)⟩,Z970,Z1855,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z479,Z4093,Z479,Z479⟩,(R u71 Z1175 71),Z2223,Z3512⟩,⟨(R u109 Z629 109),Z1434,(R Z2487 u128 128),Z3756⟩,⟨Z801,Z1591,Z2770,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3924,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z814 1),Z1598,(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4005,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R (R Z994 u28 28) u52 52),Z1866,Z3319⟩,⟨⟨Z484,Z4105,Z484,Z484⟩,(R u56 Z1189 56),Z2232,Z3524⟩,⟨(R u109 Z644 109),Z1439,(R u57 Z2503 57),Z3776⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3942 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,Z880,Z1653,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4026 u26 26),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,Z1032,(R u37 Z1914 37),Z3353⟩,⟨⟨Z520,(R Z4133 u48 48),Z520,Z520⟩,Z1222,Z2262,Z3608⟩,⟨Z704,(R (R Z1498 u89 89) u125 125),(R (R Z2616 u52 52) u59 59),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z907,Z1735,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z368 71),Z4048,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1101 u30 30),Z2119,Z3427⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,Z1358,(R (R Z2351 u45 45) u48 48),Z3656⟩,⟨(R u71 Z745 71),Z1542,Z2687,Z3868⟩⟩,⟨⟨⟨Z181,Z3983,Z181,Z181⟩,Z948,Z1818,Z3158⟩,⟨⟨Z451,Z4071,Z451,Z451⟩,(R u7 Z1148 7),Z2185,Z3471⟩,⟨Z595,Z1423,Z2418,Z3713⟩,⟨Z787,(R Z1579 u63 63),(R u56 Z2755 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z830 1),Z1606,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z306 7),(R Z4010 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,Z999,Z1870,Z3324⟩,⟨⟨Z491,Z4111,Z491,Z491⟩,(R u56 Z1195 56),Z2239,Z3531⟩,⟨Z656,Z1446,Z2548,Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z889 u26 26),(R Z1657 u128 128),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z338 7),(R Z4031 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1050,(R u37 (R u7 Z1973 7) 37),Z3375⟩,⟨⟨Z526,(R Z4139 u63 63),Z526,Z526⟩,(R u57 Z1248 57),Z2268,Z3614⟩,⟨(R u7 Z713 7),Z1529,Z2627,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3968,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z915,(R (R Z1759 u97 97) u102 102),Z3052⟩,⟨⟨Z387,Z4053,Z387,Z387⟩,Z1123,Z2128,Z3436⟩,⟨⟨(R Z570 u28 28),(R Z4161 u63 63),(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1366 u28 28) u59 59),(R u109 Z2359 109),Z3665⟩,⟨(R u71 Z751 71),Z1546,(R Z2694 u120 120),Z3876⟩⟩,⟨⟨⟨Z185,Z3990,Z185,Z185⟩,Z956,Z1827,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z467,Z4077,Z467,Z467⟩,(R u71 Z1163 71),(R Z2195 u59 59),Z3491⟩,⟨Z599,Z1427,Z2466,Z3722⟩,⟨Z794,Z1583,Z2762,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),(R (R Z1630 u30 30) u64 64),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨⟨(R u7 Z316 7),(R Z4016 u63 63),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1017,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3331⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,(R u56 Z1200 56),Z2254,Z3575⟩,⟨(R Z675 u30 30),(R Z1470 u30 30),(R (R Z2563 u52 52) u58 58),Z3801⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3953 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,Z895,(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z342 7),Z4035,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1073 u69 69) u117 117),(R u56 Z2030 56),Z3385⟩,⟨⟨Z540,Z4145,Z540,Z540⟩,(R u57 Z1254 57),(R u109 (R u101 Z2311 101) 109),Z3619⟩,⟨(R u7 Z720 7),Z1533,(R (R Z2644 u113 113) u123 123),Z3858⟩⟩,⟨⟨⟨Z157,(R Z3973 u48 48),Z157,Z157⟩,Z922,Z1773,(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨Z410,(R Z4058 u48 48),Z410,Z410⟩,Z1128,(R Z2141 u58 58),Z3445⟩,⟨Z574,(R Z1388 u89 89),Z2382,Z3689⟩,⟨Z764,Z1554,(R u37 Z2703 37),Z3881⟩⟩,⟨⟨⟨Z191,Z3996,Z191,Z191⟩,Z966,(R Z1842 u52 52),Z3257⟩,⟨⟨Z476,Z4087,Z476,Z476⟩,(R u71 Z1171 71),(R (R Z2220 u105 105) u123 123),Z3506⟩,⟨(R (R Z625 u5 5) u45 45),Z1431,(R Z2484 u128 128),Z3750⟩,⟨Z798,Z1588,(R u56 Z2767 56),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3938 u63 63),(R u1 Z37 1),(R u1 Z37 1)⟩,Z868,Z1634,(R u56 Z2875 56)⟩,⟨⟨(R u71 Z321 71),(R Z4020 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1022,(R u37 Z1910 37),Z3337⟩,⟨⟨Z509,Z4126,Z509,Z509⟩,Z1210,Z2258,Z3589⟩,⟨Z697,Z1487,Z2594,Z3824⟩⟩,⟨⟨⟨Z87,(R Z3959 u63 63),Z87,Z87⟩,Z903,Z1727,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z364 71),Z4042,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1083,(R u57 Z2067 57),Z3401⟩,⟨⟨Z546,(R Z4150 u48 48),Z546,Z546⟩,Z1331,Z2346,Z3644⟩,⟨(R u71 Z736 71),Z1538,Z2677,Z3862⟩⟩,⟨⟨⟨Z162,(R Z3979 u63 63),Z162,Z162⟩,Z943,Z1799,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4064 u63 63),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1139 7),Z2161,Z3454⟩,⟨Z579,(R Z1392 u123 123),(R u109 Z2411 109),Z3707⟩,⟨Z775,Z1559,(R u37 Z2719 37),Z3898⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4000,(R Z270 u5 5),(R Z270 u5 5)⟩,Z971,Z1856,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z480,Z4097,Z480,Z480⟩,Z1182,Z2225,Z3514⟩,⟨Z631,Z1435,(R u57 Z2490 57),Z3757⟩,⟨Z802,Z1592,Z2771,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3925 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z817 1),Z1600,Z2806⟩,⟨⟨(R u7 Z303 7),Z4006,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z995 u28 28) u52 52),Z1867,Z3320⟩,⟨⟨Z485,Z4106,Z485,Z485⟩,(R u56 Z1191 56),Z2233,Z3527⟩,⟨(R Z646 u69 69),Z1440,(R u57 Z2506 57),Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,Z883,(R Z1654 u128 128),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z334,(R (R Z4027 u26 26) u48 48),Z334,Z334⟩,Z1034,(R u37 Z1915 37),Z3359⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,Z1225,Z2264,Z3610⟩,⟨Z705,(R (R Z1499 u89 89) u125 125),(R (R Z2618 u52 52) u59 59),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z908,Z1752,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z369 71),(R Z4049 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1102 u30 30),Z2122,Z3430⟩,⟨⟨Z564,(R Z4157 u63 63),Z564,Z564⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2353 u45 45) u48 48),Z3658⟩,⟨(R u71 Z746 71),Z1543,Z2688,Z3873⟩⟩,⟨⟨⟨Z182,Z3984,Z182,Z182⟩,Z950,Z1819,Z3166⟩,⟨⟨Z453,(R Z4072 u48 48),Z453,Z453⟩,(R u7 Z1149 7),(R Z2191 u59 59),Z3472⟩,⟨Z596,Z1424,(R u109 Z2420 109),Z3715⟩,⟨Z788,Z1580,(R u56 Z2757 56),(R Z3903 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,Z833,Z1614,Z2819⟩,⟨⟨(R u7 Z311 7),Z4011,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1000,(R u37 Z1873 37),Z3325⟩,⟨⟨Z493,Z4112,Z493,Z493⟩,Z1196,Z2243,Z3534⟩,⟨Z659,Z1447,Z2551,Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3948,(R u65 Z64 65),(R u65 Z64 65)⟩,Z891,(R Z1658 u128 128),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z339 7),(R Z4032 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),Z3380⟩,⟨⟨Z529,(R Z4140 u48 48),Z529,Z529⟩,(R u57 Z1250 57),Z2269,Z3615⟩,⟨(R u7 Z714 7),Z1530,Z2630,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3969,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z917,(R (R Z1761 u97 97) u102 102),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4054,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1124,Z2135,Z3437⟩,⟨⟨(R Z571 u28 28),Z4165,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1367 u59 59),(R u109 Z2365 109),Z3666⟩,⟨Z758,Z1550,(R Z2695 u120 120),Z3877⟩⟩,⟨⟨⟨Z186,Z3991,Z186,Z186⟩,Z958,Z1831,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z469,(R Z4078 u63 63),Z469,Z469⟩,(R u71 Z1165 71),Z2205,Z3495⟩,⟨Z602,Z1428,Z2472,Z3724⟩,⟨Z795,Z1584,(R u56 Z2764 56),Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3935,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1631 u28 28) u64 64),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4017 u26 26),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1018,(R u37 Z1906 37),Z3333⟩,⟨⟨Z500,(R Z4118 u48 48),Z500,Z500⟩,(R u56 Z1201 56),Z2255,Z3577⟩,⟨(R Z678 u30 30),(R Z1471 u30 30),(R (R Z2565 u52 52) u58 58),Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,(R u37 (R u1 Z1678 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z343 7),Z4036,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1075 u69 69) u117 117),(R Z2033 u48 48),Z3386⟩,⟨⟨Z541,(R Z4146 u63 63),Z541,Z541⟩,Z1328,(R u109 (R u101 Z2317 101) 109),Z3620⟩,⟨(R u7 Z722 7),Z1534,(R Z2645 u123 123),Z3859⟩⟩,⟨⟨⟨Z158,Z3974,Z158,Z158⟩,Z926,Z1787,(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4059,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,(R Z2142 u58 58),Z3446⟩,⟨Z575,(R (R Z1389 u89 89) u123 123),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3690⟩,⟨Z769,Z1555,(R u37 Z2710 37),Z3895⟩⟩,⟨⟨⟨Z261,Z3997,Z261,Z261⟩,Z968,(R Z1844 u52 52),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z477,(R Z4089 u48 48),Z477,Z477⟩,(R u71 Z1172 71),(R Z2221 u123 123),Z3509⟩,⟨Z626,Z1432,(R Z2485 u128 128),Z3752⟩,⟨Z799,Z1589,(R u56 Z2768 56),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3939,(R u1 Z38 1),(R u1 Z38 1)⟩,Z871,Z1635,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4022 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,(R u37 Z1911 37),Z3339⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,Z1213,Z2259,Z3591⟩,⟨Z699,(R (R Z1495 u89 89) u125 125),Z2606,Z3825⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z904,Z1729,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z365 71),(R Z4043 u48 48),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1097 u30 30),(R u57 Z2074 57),Z3410⟩,⟨⟨Z547,(R Z4151 u48 48),Z547,Z547⟩,(R Z1335 u89 89),Z2347,Z3645⟩,⟨(R u71 Z739 71),Z1539,Z2681,Z3863⟩⟩,⟨⟨⟨Z163,Z3980,Z163,Z163⟩,Z944,(R (R Z1813 u97 97) u103 103),(R u57 Z3110 57)⟩,⟨⟨Z440,Z4065,Z440,Z440⟩,(R u7 Z1141 7),(R Z2165 u105 105),Z3458⟩,⟨Z588,(R (R Z1393 u89 89) u123 123),(R u109 Z2412 109),Z3708⟩,⟨(R Z780 u48 48),Z1564,Z2722,Z3899⟩⟩,⟨⟨⟨Z285,Z4001,Z285,Z285⟩,Z976,Z1857,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z481,Z4099,Z481,Z481⟩,Z1183,Z2226,Z3515⟩,⟨(R u109 Z632 109),Z1436,(R u57 Z2493 57),Z3763⟩,⟨Z803,Z1594,Z2772,Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
