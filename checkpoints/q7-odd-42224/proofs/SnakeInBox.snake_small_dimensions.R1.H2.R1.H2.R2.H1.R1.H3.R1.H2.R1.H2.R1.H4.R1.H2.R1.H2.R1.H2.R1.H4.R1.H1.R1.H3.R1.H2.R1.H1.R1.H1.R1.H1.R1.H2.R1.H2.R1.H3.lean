import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1191667 : Store4 := (node (node (node (node (node (lf 286725) (lf 4228243495) (lf 68725987057749) (lf 3342663)) (node (lf 14027202705) (lf 864792845361676440) (lf 136905372803303) (lf 11543830572)) (node (lf 8117414157133615890572) (lf 46734412128261) (lf 9445818464106941382832) (lf 102265856147496)) (node (lf 29139809902597) (lf 132506252353741) (lf 3178761) (lf 16644571200))) (node (node (lf 581639) (lf 26941055115281) (lf 139103322218701) (lf 3473749)) (node (lf 46732801187861) (lf 103916399665309) (lf 1958123) (lf 15033171975)) (node (lf 12819095703) (lf 1477224663142137864) (lf 208915598770268) (lf 105564659515436)) (node (lf 3154436131) (lf 121510599237781) (lf 3424537) (lf 15436677192))) (node (node (lf 110512261177481) (lf 106114751766673) (lf 140202833862815) (lf 3457381)) (node (lf 1261025489527685140) (lf 35738356244511) (lf 139104396091627) (lf 102264782405656)) (node (lf 53330676293649) (lf 1925325) (lf 141304359002353) (lf 109963242962996)) (node (lf 8560118009301034123400) (lf 123709622509769) (lf 3522851) (lf 2080847))) (node (node (lf 1302663) (lf 103366442524820) (lf 9445746397715736690848) (lf 3219847)) (node (lf 10404369013426501148690) (lf 35738356162593) (lf 140203773452463) (lf 102265050841116)) (node (lf 1306066984232058915) (lf 15906480269) (lf 141303956119745) (lf 14362820666)) (node (lf 129205167022243) (lf 1794139) (lf 3473717) (lf 131956428636256)))) (node (node (node (lf 872488965) (lf 16040452267) (lf 68725987057693) (lf 3457353)) (node (lf 1234000593027235859) (lf 172627486793770) (lf 136904835915945) (lf 12483354682)) (node (lf 4228128799) (lf 14228750533) (lf 136904835801273) (lf 11274936360)) (node (lf 3557138469) (lf 132505178546321) (lf 3178765) (lf 14227767363))) (node (node (lf 1630343) (lf 35737416572945) (lf 121510330736797) (lf 3211615)) (node (lf 117110136316053) (lf 139100906021021) (lf 68727060930667) (lf 16107044871)) (node (lf 18144022470681) (lf 128107668906183) (lf 140754468831420) (lf 13892943916)) (node (lf 1384489) (lf 118761551593620) (lf 3195163) (lf 17047289928))) (node (node (lf 24740957888517) (lf 8855301943827497320592) (lf 9371954918371161129118) (lf 3457387)) (node (lf 101715094462613) (lf 4228341791) (lf 139104396091565) (lf 10201194520)) (node (lf 123705863954585) (lf 5436448781) (lf 141304358969569) (lf 14362771508)) (node (lf 58827026571307) (lf 119311441666201) (lf 3457321) (lf 15436775508))) (node (node (lf 1187857) (lf 516135) (lf 1925283) (lf 3441021)) (node (lf 102265185861787) (lf 1441187619047604256) (lf 1974385) (lf 10469629980)) (node (lf 1368227) (lf 909391) (lf 3195139) (lf 16644522042)) (node (lf 59926672416781) (lf 1558297154291458074) (lf 3359035) (lf 16108011632)))) (node (node (node (lf 4630618117) (lf 8781505959783715651750) (lf 139103322218715) (lf 3195211)) (node (lf 29139004465171) (lf 104466222637226) (lf 136904835670185) (lf 13422362631)) (node (lf 6375596055) (lf 963883583378350214) (lf 136904768684216) (lf 123156577386536)) (node (lf 99517145063587) (lf 8855446076609906966672) (lf 3211535) (lf 16107044931))) (node (node (lf 22541666230281) (lf 91882494582086001678942224) (lf 9298167940976811278492) (lf 3408225)) (node (lf 116560313417877) (lf 139101174472877) (lf 8389533805) (lf 16912449543)) (node (lf 53330676293663) (lf 8560262138234951729288) (lf 141304358887647) (lf 15436447788)) (node (lf 1333091880732508196) (lf 999917878962077846) (lf 3440925) (lf 15033172047))) (node (node (lf 112710479126669) (lf 20669964324) (lf 12986944728738600452128) (lf 3408241)) (node (lf 7969822186296669536392) (lf 140200686117051) (lf 1957999) (lf 15436283928)) (node (lf 106113677893777) (lf 7315628109) (lf 141304224751857) (lf 16644472884)) (node (lf 58827026554915) (lf 136903762026697) (lf 3391789) (lf 17047388244))) (node (node (lf 3288473609) (lf 136902151184565) (lf 23891640356) (lf 3383707)) (node (lf 51129237069845) (lf 7121298999747529801888) (lf 1657386792661942320) (lf 123155772080156)) (node (lf 29139809902627) (lf 1958095) (lf 3350935) (lf 109964048269376)) (node (lf 11068532859376786243596) (lf 122060556427418) (lf 3408193) (lf 16644964464)))) (node (node (node (lf 1105927) (lf 35737416622121) (lf 139103053766813) (lf 3211601)) (node (lf 46731190542357) (lf 104466155389082) (lf 1630363545496281130) (lf 14227767303)) (node (lf 12819112095) (lf 44535120437257) (lf 208915598770268) (lf 138549740404776)) (node (lf 98967590576290) (lf 186923151433748) (lf 3457297) (lf 13422420040))) (node (node (lf 79790579942186610048679940) (lf 132503030849705) (lf 1576312102422429726) (lf 3514795)) (node (lf 118208171548823) (lf 139100905971869) (lf 68727060930605) (lf 85772107743256)) (node (lf 53330676293661) (lf 745549) (lf 140754602934462) (lf 17047060524)) (node (lf 101716705222823) (lf 123709622509781) (lf 3178785) (lf 16107823216))) (node (node (lf 9961593105864873607174) (lf 169328347742228) (lf 9445746397716005191888) (lf 3506545)) (node (lf 32437539397651) (lf 140200551866527) (lf 140203907735787) (lf 17046896664)) (node (lf 8265006124671624773776) (lf 14832738501) (lf 141304224686273) (lf 12482797626)) (node (lf 102816082665643) (lf 136903761928345) (lf 3178801) (lf 2031830))) (node (node (lf 82209907429036952849055752) (lf 106115288604825) (lf 16040927463) (lf 10470088732)) (node (lf 88521223397525) (lf 5167980613) (lf 132507057856721) (lf 138548935098396)) (node (lf 3557072931) (lf 53331750363153) (lf 3482023) (lf 14362869824)) (node (lf 8707709974640019669132) (lf 53332555816989) (lf 3522881) (lf 2081016))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 53332555767837) (lf 3375433)) (node (lf 7674638256168252833928) (lf 1116998273120665752) (lf 132506789404873) (lf 12080021511)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 9445818463007429755056) (lf 105564391079976)) (node (lf 3557105701) (lf 132505178579089) (lf 3211529) (lf 138551351017536))) (node (node (lf 1122439) (lf 62125695672361) (lf 123709890863261) (lf 3490133)) (node (lf 46732801122309) (lf 139100906021045) (lf 16040943787) (lf 15033491552)) (node (lf 14966579351) (lf 128106595147973) (lf 141304224653501) (lf 11543273516)) (node (lf 127005338443943) (lf 120960776315076) (lf 3473689) (lf 131954818023496))) (node (node (lf 110512261243017) (lf 132503030833297) (lf 140202699612375) (lf 3506533)) (node (lf 1261021641035644936) (lf 4362592303) (lf 132507057873069) (lf 105563317338136)) (node (lf 87046200935750735069642768) (lf 1925339) (lf 141304359002337) (lf 12080242740)) (node (lf 8560118009301034107016) (lf 136904298930391) (lf 3375401) (lf 2080975))) (node (node (lf 1433735) (lf 101167217803412) (lf 9445746396616225063072) (lf 3375485)) (node (lf 102815008792731) (lf 1441187619047604256) (lf 9372026984762366017742) (lf 105563585773596)) (node (lf 11208532131) (lf 663631) (lf 9482770506746634698944) (lf 123157785346106)) (node (lf 1053937981860438178) (lf 6376104027) (lf 3506485) (lf 16644833376)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 68725718556749) (lf 3490121)) (node (lf 1220629) (lf 172627486793754) (lf 128108608430249) (lf 12885426183)) (node (lf 2080595991) (lf 1630279) (lf 140754200363224) (lf 13892911144)) (node (lf 3020201989) (lf 132506252353681) (lf 3195149) (lf 1753155))) (node (node (lf 1122313) (lf 62126769446953) (lf 139103053717661) (lf 3244383)) (node (lf 117110136348821) (lf 106115557138605) (lf 8389501035) (lf 16107233392)) (node (lf 35736342749213) (lf 8560262142083443769540) (lf 140754468700348) (lf 116559775957036)) (node (lf 22542605918217) (lf 120960574849172) (lf 3277083) (lf 14227767375))) (node (node (lf 9887797112474236461060) (lf 8855301943827497287824) (lf 1843297) (lf 3211631)) (node (lf 101715631349911) (lf 11732417495893935505438) (lf 132507057627309) (lf 116558433779736)) (node (lf 123708011454623) (lf 6241755205) (lf 141304358969537) (lf 123157382692916)) (node (lf 32438613270563) (lf 136903762043033) (lf 3522857) (lf 131955623329876))) (node (node (lf 1140957193) (lf 516119) (lf 15705358498) (lf 3473789)) (node (lf 119857371906203) (lf 1441187619047604256) (lf 1657386792662171728) (lf 13892812828)) (node (lf 1400995) (lf 1712335) (lf 3227907) (lf 138550948364346)) (node (lf 11068532859376786292772) (lf 14967087323) (lf 3277119) (lf 2031846)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 123709890977949) (lf 3244363)) (node (lf 46732801122323) (lf 104466222637210) (lf 1080992019110232232) (lf 13422878792)) (node (lf 6375858207) (lf 1035941177416278150) (lf 1153058409375531192) (lf 15436415016)) (node (lf 99517413499043) (lf 1744981) (lf 3244303) (lf 2031683))) (node (node (lf 40133852274697) (lf 97318524526761) (lf 9298154428528259072156) (lf 3440993)) (node (lf 1237015) (lf 139101174472861) (lf 7584194637) (lf 16912539772)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 141304358756543) (lf 131952938975276)) (node (lf 1333088032240467976) (lf 122060287959190) (lf 3490077) (lf 1884239))) (node (node (lf 112711552966797) (lf 20669964308) (lf 1585320401457250336) (lf 3441009)) (node (lf 7969822190145161576584) (lf 140200686117039) (lf 62129856929839) (lf 131951596797976)) (node (lf 123705863938193) (lf 14027432133) (lf 141304224751841) (lf 138550545711156)) (node (lf 58827831894059) (lf 136903762026649) (lf 3457325) (lf 15034138720))) (node (node (lf 5435957257) (lf 101716973658265) (lf 23891312676) (lf 10200743943)) (node (lf 51129237069837) (lf 565315) (lf 1657386792527724592) (lf 15436316700)) (node (lf 2751766563) (lf 1712209) (lf 3416479) (lf 12885549120)) (node (lf 6936768500368374268044) (lf 1810525) (lf 3440961) (lf 138554572243056)))) (node (node (node (lf 73735) (lf 62125695688745) (lf 123709890928845) (lf 3342673)) (node (lf 29138736029701) (lf 106115557187757) (lf 16040960235) (lf 14228185172)) (node (lf 10671579287) (lf 1477224663142154308) (lf 25502392428) (lf 17047027752)) (node (lf 1368103) (lf 186922681532436) (lf 3358995) (lf 116561655005256))) (node (node (lf 79791760533807327459983364) (lf 106114751766697) (lf 123710025195735) (lf 3539297)) (node (lf 86871620378758) (lf 139100905906333) (lf 8389501005) (lf 92369177608216)) (node (lf 35736342700049) (lf 876621) (lf 1153061708313116862) (lf 102266661453876)) (node (lf 101716168319113) (lf 119311441764553) (lf 3359011) (lf 2031695))) (node (node (lf 1187975) (lf 103915996881045) (lf 8302034753247350751392) (lf 3252619)) (node (lf 50031738724379) (lf 864796144299262110) (lf 140203907735783) (lf 92369446043676)) (node (lf 1335331) (lf 15906480325) (lf 141304224555201) (lf 109963645616186)) (node (lf 102815948431523) (lf 8265118743802991411352) (lf 3375413) (lf 16913186940))) (node (node (lf 9731940489) (lf 136902151184553) (lf 131407277777095) (lf 11274616839)) (node (lf 121506572230805) (lf 5704851525) (lf 9445818464107210014928) (lf 17046929436)) (node (lf 29140078370853) (lf 62128917192721) (lf 3514795) (lf 123158187999296)) (node (lf 3288719403) (lf 68725718605909) (lf 3547567) (lf 17047715964))))) (node (node (node (node (lf 1335431) (lf 91277957943850287122169894) (lf 68725987057741) (lf 3408201)) (node (lf 1812111379) (lf 1531963) (lf 132506789404841) (lf 12080701492)) (node (lf 2214846491) (lf 117111747322053) (lf 141303956185305) (lf 11274838056)) (node (lf 2751766533) (lf 132506252353737) (lf 3227913) (lf 17047224384))) (node (node (lf 1237127) (lf 35737416605713) (lf 139103322218653) (lf 3539285)) (node (lf 99516339658901) (lf 103916399599773) (lf 1941613) (lf 1884167)) (node (lf 14966841503) (lf 119311039013063) (lf 139104127525053) (lf 109962706092076)) (node (lf 783718705347707014) (lf 990910679573102740) (lf 3490073) (lf 16644636744))) (node (node (lf 1155085) (lf 132504104607913) (lf 140202699579551) (lf 3539301)) (node (lf 1261025489527685128) (lf 4362592287) (lf 139104127639725) (lf 10201096216)) (node (lf 106113677910173) (lf 128657491869900) (lf 141304359002305) (lf 13893009460)) (node (lf 1400875) (lf 123709622509721) (lf 3408169) (lf 14363033684))) (node (node (lf 1433759) (lf 103366241058964) (lf 1925351) (lf 3391869)) (node (lf 120407194837147) (lf 175926223028272) (lf 8855513644349823500462) (lf 10469531676)) (node (lf 11476967587) (lf 647239) (lf 9482761497348356702400) (lf 15436562490)) (node (lf 1417261) (lf 6241869851) (lf 3522869) (lf 138553498501216)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 68725718556701) (lf 3539273)) (node (lf 29138736029715) (lf 105016045559963) (lf 136905372803273) (lf 12886007872)) (node (lf 4228112411) (lf 1468216364241534982) (lf 140754200363192) (lf 116559507521576)) (node (lf 3557072901) (lf 8265082710607389065360) (lf 3326221) (lf 15033172035))) (node (node (lf 22541666164741) (lf 62125695639569) (lf 139103053652125) (lf 3277151)) (node (lf 98966516727957) (lf 106115557138589) (lf 7315742765) (lf 2031623)) (node (lf 35736342749209) (lf 7969930299079227113608) (lf 1153060608667254972) (lf 14362705964)) (node (lf 26940786647049) (lf 122610110881991) (lf 3326235) (lf 14228774996))) (node (node (lf 9887797121270329483268) (lf 1482805) (lf 12986944728738600452128) (lf 3285391)) (node (lf 101715631349909) (lf 106115691405487) (lf 139104127393965) (lf 14362542104)) (node (lf 88521223381137) (lf 7315497029) (lf 141304358904033) (lf 15436513332)) (node (lf 58826892337187) (lf 123709622493385) (lf 3195179) (lf 16644735060))) (node (node (lf 3288473613) (lf 319511) (lf 7315431461) (lf 3506557)) (node (lf 1286173) (lf 175926222913568) (lf 1657386792662171696) (lf 116558702215196)) (node (lf 1351717) (lf 1695943) (lf 3252619) (lf 17047175226)) (node (lf 11068532859376786292748) (lf 14832853147) (lf 3350935) (lf 16913318012)))) (node (node (node (lf 4630814725) (lf 26941189365801) (lf 139103053766869) (lf 3342667)) (node (lf 15944596496389) (lf 855787295844155546) (lf 1925227) (lf 1105999)) (node (lf 86441664369572614550798358) (lf 1035945575865442438) (lf 1153058409375531192) (lf 131952670539816)) (node (lf 99517413531813) (lf 51132995510293) (lf 3260687) (lf 16912449603))) (node (node (lf 40134926016521) (lf 106114751783085) (lf 1826911) (lf 3473761)) (node (lf 1677910035) (lf 103915996946589) (lf 7584194605) (lf 2080775)) (node (lf 35736342732825) (lf 8560262142083443753096) (lf 140754603065566) (lf 16644407340)) (node (lf 1333091880732508168) (lf 118761685827734) (lf 3522845) (lf 1884367))) (node (node (lf 112160656195725) (lf 169328347742228) (lf 1585320401323032608) (lf 3457393)) (node (lf 1269787) (lf 140200686117023) (lf 1648379043718479918) (lf 16644243480)) (node (lf 123705863905425) (lf 14832771277) (lf 141304224751809) (lf 17047126068)) (node (lf 10994736874783114616866) (lf 136904298930377) (lf 3522861) (lf 1884374))) (node (node (lf 3288604689) (lf 136901614280873) (lf 195720318058532) (lf 10201653272)) (node (lf 10478164982626875818004) (lf 581699) (lf 132507192107241) (lf 131951865233436)) (node (lf 29140078338083) (lf 62128917192781) (lf 3449251) (lf 13893107776)) (node (lf 8707709976289488486564) (lf 53332555817045) (lf 3473729) (lf 17047617648)))) (node (node (node (lf 188423) (lf 62126769446959) (lf 139103322218709) (lf 3391829)) (node (lf 46730922074117) (lf 106115557187741) (lf 1941739) (lf 1753095)) (node (lf 12819095707) (lf 1477220814650114056) (lf 25502392412) (lf 98967589650476)) (node (lf 2751782947) (lf 1531274456545656852) (lf 3375385) (lf 14362935368))) (node (node (lf 79791760605864921497911300) (lf 97318390276241) (lf 140202833862875) (lf 3391845)) (node (lf 1253401) (lf 1564735) (lf 8389500973) (lf 94568200896536)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 140203706269886) (lf 105565196386356)) (node (lf 8560081976655523119240) (lf 136903762043093) (lf 3391779) (lf 2031823))) (node (node (lf 1302673) (lf 846777897163456660) (lf 9445746397716005191840) (lf 3449251)) (node (lf 10404224882845128286226) (lf 1144019871287591070) (lf 140203907735727) (lf 94568469331996)) (node (lf 2617548835) (lf 15906611405) (lf 141303956250849) (lf 12482895930)) (node (lf 129205167038635) (lf 9150593986187843240088) (lf 3391797) (lf 2080982))) (node (node (lf 14026940553) (lf 136902151184537) (lf 16040911047) (lf 11275395112)) (node (lf 8117414157133615939732) (lf 46734143692805) (lf 9445818464107210014896) (lf 94569274638376)) (node (lf 24741763391493) (lf 101553901283135817486237712) (lf 3522821) (lf 15436611648)) (node (lf 4228259887) (lf 51133398294557) (lf 3227973) (lf 4228259887))))) (node (node (node (node (lf 1327238) (lf 12819243183) (lf 53332555702301) (lf 3424585)) (node (lf 1812127763) (lf 34638576050203) (lf 136904835915977) (lf 12482723847)) (node (lf 2214846487) (lf 13691846853) (lf 141303956054201) (lf 109962437656616)) (node (lf 29140078338053) (lf 123709085524113) (lf 3326217) (lf 13422362691))) (node (node (lf 1368199) (lf 62126769446957) (lf 139103053717709) (lf 3490139)) (node (lf 117108525703317) (lf 139100906021037) (lf 7584194667) (lf 1884295)) (node (lf 1318945) (lf 128107132035271) (lf 140754468831452) (lf 11543371820)) (node (lf 1035923583015338118) (lf 120960776315028) (lf 3522841) (lf 138551887888456))) (node (node (lf 24740957921293) (lf 132503030800529) (lf 8265145767599913156766) (lf 3359083)) (node (lf 1261025489527668744) (lf 4228341807) (lf 139104396091597) (lf 109961363914776)) (node (lf 123705863954589) (lf 1679437) (lf 141304358969585) (lf 116560312827956)) (node (lf 32438747504683) (lf 136903762043081) (lf 3424553) (lf 123159530176596))) (node (node (lf 927837191354318982) (lf 4228177943) (lf 1892515) (lf 3416479)) (node (lf 120409073885339) (lf 175926223028256) (lf 9372026984762365821102) (lf 109961632350236)) (node (lf 1351843) (lf 778319) (lf 3187075) (lf 131953878499386)) (node (lf 26941055131661) (lf 6376087579) (lf 3359031) (lf 17047486560)))) (node (node (node (lf 2483134469) (lf 16040583343) (lf 123709890978005) (lf 3162443)) (node (lf 46730922074131) (lf 855787295844155546) (lf 136905372803241) (lf 1105987)) (node (lf 4228112407) (lf 127008023060679) (lf 140754200232120) (lf 14362673192)) (node (lf 95119098552483) (lf 8855378520966094717072) (lf 3162383) (lf 1884227))) (node (node (lf 40133852209157) (lf 62126769446929) (lf 8265136760400524181660) (lf 3342687)) (node (lf 116560313385109) (lf 139101174472885) (lf 68726792478765) (lf 2031751)) (node (lf 53328528793625) (lf 8560226109437932765320) (lf 139104060407996) (lf 123156845821996)) (node (lf 10920688686960707141640) (lf 122060287959238) (lf 3391773) (lf 1753167))) (node (node (lf 95118293082253) (lf 169328347742228) (lf 1585320401457348640) (lf 3342703)) (node (lf 101715094446217) (lf 106115691405471) (lf 1080994218401956012) (lf 123155503644696)) (node (lf 106113677893785) (lf 5167947789) (lf 141304358772929) (lf 131953475846196)) (node (lf 58827831877675) (lf 136904298930389) (lf 3375405) (lf 138552693194836))) (node (node (lf 2214731785) (lf 170428463366166) (lf 23891640388) (lf 3539325)) (node (lf 18143888236557) (lf 106115691421881) (lf 13577312605488510795824) (lf 14362574876)) (node (lf 24741763391523) (lf 1827023) (lf 3326211) (lf 12885450816)) (node (lf 11068532857727317475340) (lf 14967070875) (lf 3375425) (lf 2080998)))) (node (node (node (lf 78582687194285503361908741) (lf 35737416622125) (lf 121510733455517) (lf 3178833)) (node (lf 29139004497941) (lf 103366643761306) (lf 7315742763) (lf 1695879)) (node (lf 10805829787) (lf 1646665) (lf 2072701) (lf 16644374568)) (node (lf 94569275629730) (lf 186923151433796) (lf 3326223) (lf 2080835))) (node (node (lf 40134926082057) (lf 132503030849709) (lf 1576312652513787934) (lf 3490145)) (node (lf 2080579607) (lf 139100905971885) (lf 68727060930637) (lf 2080903)) (node (lf 53328528777241) (lf 630851) (lf 140754603065534) (lf 138550008840236)) (node (lf 1333091880732491784) (lf 122060220711062) (lf 3440927) (lf 16107044943))) (node (node (lf 253969) (lf 169328347742228) (lf 123709890961617) (lf 3482023)) (node (lf 32437673631771) (lf 140200551866543) (lf 1648378493627121710) (lf 138548666662936)) (node (lf 123708011454609) (lf 15906513101) (lf 141304224686305) (lf 105565599039546)) (node (lf 10994736881380318609451) (lf 136904298930329) (lf 3457327) (lf 16107880560))) (node (node (lf 5436219409) (lf 136901614280857) (lf 195720318058532) (lf 10469212167)) (node (lf 10478164982626875768844) (lf 1613893) (lf 132507192107217) (lf 16644276252)) (node (lf 3020202019) (lf 62128917192777) (lf 3457285) (lf 116561118134336)) (node (lf 8707709976289488486540) (lf 68725987057755) (lf 3506497) (lf 16913465468)))) (node (node (node (lf 319495) (lf 35737416605737) (lf 123709890928797) (lf 3424597)) (node (lf 46732801155093) (lf 103916399665325) (lf 15906726059) (lf 1753223)) (node (lf 14966579355) (lf 1477224663142154248) (lf 208915598770268) (lf 102266124582956)) (node (lf 3154452519) (lf 1531274456545656852) (lf 3408153) (lf 123158724870216))) (node (node (lf 110511187435657) (lf 132503030833321) (lf 140202833862871) (lf 3424613)) (node (lf 18143619751945) (lf 4362592315) (lf 68726792233005) (lf 98966247473176)) (node (lf 53330676293657) (lf 1794253) (lf 141304359002361) (lf 12080144436)) (node (lf 8560118005452542083208) (lf 119311441764505) (lf 3424547) (lf 16912449615))) (node (node (lf 1433745) (lf 103366442524836) (lf 9445746397716005126304) (lf 3187075)) (node (lf 10404368998033204142098) (lf 1581121) (lf 140203773485287) (lf 98966515908636)) (node (lf 2885984291) (lf 14832738445) (lf 141303956250817) (lf 116560715481146)) (node (lf 102816082649251) (lf 9150562459341049888920) (lf 3424565) (lf 15436873824))) (node (node (lf 11879587985) (lf 136901614182553) (lf 1071984270166769830) (lf 11543085063)) (node (lf 8117414157133615939724) (lf 4899512325) (lf 9445818464107209818288) (lf 98967321215016)) (node (lf 3020234789) (lf 123709085556937) (lf 3547567) (lf 131954281152576)) (node (lf 3154468903) (lf 53332555767885) (lf 3227975) (lf 3154468903))))))
set_option maxRecDepth 524288 in
private def p1191667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a428e45df84a6177c48f851c935f02cc21a83b283c7128c0f149ad831e076c0f945fd8cb617f22c2c65b0b0922c61ec849100860cd212ec27504b91996458866493570f0c1d949a984a621441cc46158812147219ec6150679269e04f85a4934b0a7c13249a3891a0f5428549a1818a250c176499f830606da2d2c5a5018d265e4cb80970b4b169431c899d8bc6094a4cdc41507e1266604580c6932f025c0634995855a09724c9c3d90922010c198499188020e624c7c48d07aa144a4c0c33308fe00ac4c0498d816e02d42b6498b8306095a4c4c2fb08dd22ee15a825e8b9322ec2e44915922a0e624c3c561130b0f0c28749838abe20924c0c19b036925fe24784b10fe925f628d88c790b613ca147c0e3051d1906320846e8a331464320c8c70c8116862d0865d0c66259a4bdc8bf0b4925e6258851a8b4f19742d0457f8afe169a2c8c59100b125de1278853018d25d613f882c92e702ac1304971890e142a409c05303f115ce2b985f08af315e42e4463d8aa2154c3fa87e70456100c40982ec8ae715cc31e45c78cba171a4b7c09912a125b6434845492d7154441c49698aa61f9a411c2eb1046171a4b3c37708a9184e309833c92cb04d4173461d8c3a25524b1c5c90cae168a4b0c8b70b89257e17d847692bb04fc060495b879614424acc40312a9255e25a847092ab0bec1cf49538796143a4a8c137129f00dc063494d87ae143a4a5c0d5024e03fa4a4c09f0735251e05988ca928b18e42d24943904616824a0c2a703ba07e20aac14902a924fe1bb831e927b089c25c893b857e24e628d883105c918f631e8470926f04fc49ac86d0a35183e1ba837b067a012c307865f0b1124ce04f825892630fb407545eb8b2a19342f5492f855e242a496c88d0dc508e611c80669257119c003492989b614d2493c4c1124b131c1a24923861e0eba2b3c5670c1e0cf2490c83d0a35247e32e8668923b0474074411f823e0fbc224491b813e094a40ac81508e524660c18750922f137411c8500922b19a430fc65d0c3d20a641482649227076c1484911838a0a42487c00d001611ca486c4a50a5d242e2a285288c23184419e48df8156237a484c29f052516ce25285268af715ec2d9490785ae0b6403349058a86240e21f85389203076c14b48ff814e237a167c3b50d3d0b3616682ce9093212414842338466019a47ec42b11f70aa429548f984fe124428a48f7891a142a47ac42511e70ae4295480589222012478c37f08c523be21588ed856614aa475c3e707ca114216ac2d305aa019a474c1c102c6070a473c40108a923962aa850c91c721441cd48e18a7e142a46fc42b074d2376234834491b7214412b48d9856214aa449c193112516be33385ae91af151c28548d5894a0fcc29348d3847e132428148d186b60d6429348cf89b614da466c4c90a4d217612c85dd90ba1772465c30f076921762b9885c919312f428d48c391860d4a463c6570cd523161e8851091870ccc198830507210d860f981f506c20152167c2cf00cd230632086570c4122fe31c866c917b081c08c8066917715e42f048b986d60db419945b58afe16d22e9c6570ba5194632888b78cce18f245ac19104bd22ce23b863d0ae6194427948b18ae618c422a427384e60f64457c4910a2122b61ec851086a70ccc1988353061122ae20480f69153132429448a782ca065a452c43f076516a633085a8914717c42e8c6670ba12286355800690bf1abc003461d88aa217c30e489f87e60e9a44ec89904a9226e3428006913317842bc864108e5225e40485f0912b1a0400345cd8cc21732449c2b704bd20d641a85ae8a2b0f6428a427984fe09e43c048918d361eb4033488f8d1a001a31fc65d0c7d1a263448006911b0abc2954245848a0702445c73d0ea615543a848898f8e1f442a487cc910f10fc29a488584ee143a441c11f01d522061ac830690ff0ef428743a1874214aa43ec16704bd21ee02c833d0b2219843084879868610c243bc5f905d921d620f83a690e710ac2954871857a21be21a853890db20c4176486b889e21a62fb86378c7218da433c27710cb0f4c2884863889e2186332885f8cce18c242ec5f105d9216e417865090b3100c09c844e8237046c05d4857826a0bb242ac4a50a5117962bf85e490a71774333859e90a320ec2f1484f881a14720aac15500cd160602c803d0b1e197c2c0484d81560992425c2a104c921260ed80068b2f18042b8c0590ae2165a423c409089d21160bd8250809f013c0414157831209420a5c14b02ae019a409c8130731210e04582609083060c128483f827e0b9a41ec5750cd120ee2bd86229073123c413483790620b9a41ac6670be120ce09f82e70a3a20c62f8882f8cce1992416c3d30a1d20ae1c5845e9053064c003482784ea14322f3c6710bcd11ae0b3846a904b123c28648238cba17ca410c0f701ea012440fc0d901ae15b600180590ad219842c8456b800615b42b5481d88e2206e2f088198cae190240bc18908e2205632085790bc209422fcc57f0bf1204e2f888118cce1872407c05d00be0b6a406c41d0a4d10ce1a184328aeb15d42ef480b8716091c280456f800615c42b748098cce17720a3c153028e019a403c7150e9e201613a851090070bec1cb480182ca001a3ffc419085a0d12203c375080e11523fec22705c9) (ReplayFast.packedGroup 6 0x1bdc3a88099055e14ac2ad85590fc604a43f8421585ea085436f86e30d361be217ac7570ed61a6c39d4215813201e43d387830ea609c428785610abe1f9409487f280f304cc03c417d911a1d02099c0990aaa154c2a887710ef61dfc094c403026e16844a840798132142c28789e1006e01e409b81290266278c231837302fa030c2d185bb0a4e129427c82f5044613ca0bec373006e08540be82670a4e129427c82f5044606d427985c70ca50bd63bf82710e9d085601b85c30c06045418f832105ea0d9417e8941033e08540da417d803a00dc04c85e9038e165c18f860d0b96045439f804905fa05f400b473f92b209c439f874313b925663b7877313b901e628789e1006e142c04c80c70b3e204403c895913c5277e04c8403073e0bcc22a836313be0b1c4ee4115833a05bc0d94079813200dc06385a30b6e16742f485a708c611741b98435063e0c8417e89e50042149c27c835706d601a403c82c9058e165a03cc5b7063e008403c80d7022927962db8037063e0d9417a8579003a02dc03c82c704ce06d40d9822102de250203cc1c700f1278e3a582710ef501e62db831f0b2e0884023807893c31dc413887408b2f0d942cb830c8c7b18f4338495782fe255a4ebc22709e5263621f87f88c7b275c31e86f70df21bcc243850b121f14fc37d463d8c7a1bf438087090e0a1aec38c8717057e259404c81350bde17c42f985f50bd216bc45b85a70b760304063898d121e27744ecc1cb05112636112804700e603dc20187110aa6118c1c2898d0e2918f631e86d70daa1b44243850b0f6714fc36c463d813204d431e871f057e25942f985a701821cb44a387308c7b04d404c821f05da17cc2d380c1016618f43ec875991961faa31ec099026a087c17685f30b4e03040638031005a171c31e82bf0586099c3ac875d128205bc0d8463d826a026410f82ed0be6169c0638031005a03042f885ef0bd218f43ca87bf13b21daa31ec7b3026a02643b284870c7a142a3d9c1350132087c17685f30b4e031c018802d018217dc31b85f1102217bc2f481c70f6606740b781cb0b251ece05b80b513be199c2a9850b090e1ecc3c7894093bf02642018455073e0d8c179894093af275c36e86e10d721b6c373821f057e00dc17285f30b8e1a5a4ebc9d70dfa1c0438487050e0e1aec15f8965013204d42f785f30bd2169c06080c7005e00cc4ee815b0bfd27760e3894093af276c36b89d70da9276e04c81350eb7276c15f871f0eb6087c01b82ed1286031a4edc2e70bde17c42f985e90b4e0304063802d006e00c43c387990e4a1d6c4ecc1c71282163e0ce816f0396163a4ebc6bd0d821b1c10f82bf05ca17d42fb85bb0c6e1b444c786cf0806275409c845506ee1b4a4eac55113a71204285498f8aa6118c285837309021b4c4c6c4b509e51a6e15785550a551a5e0bf81b68cf306740b781ae8ce3184423387c8838f071c14446678f1a1ec4350856c87170e2c2a684628cc30874254887a8cbf0e2c2a68502853715c4317424188c614cc22d4235853608d4120828e8cbb12c438a428f859a0a3c033465b83061b6a32bc1db0c2119562b584bb0c2519260fb84c30689191e35180068c731acc00346278cea001a308c69b000d182e34f80068c1319e400346078d6e001a2ffc67d000d17ee349800686db1a5c1a2431586da0c52188c36d06210c4e1b683128bdb1a5c003430d86ca0bd418645ad8bda16b22c6c5ed0b19161e2f685868baf196c2ff45d58cc21842001c6610005162e330858a80b3197c02c41618bf6058200bc5fb002d172e2fd85ca8b8317ec2ea45938cba164a2dfc65d0c0d163e333858e87d318e41f445bd8c72182a2cdc6570b35081632b820480f3195c03c45778cae15da2ddc6570ca916de32b8608893319c424c45998ce21662044c6710111126632384988b37192424c43e98c4e0fa2102c5d7040905862e081608b3316ec0b045938b7e05822c7c5bd02c104562db81148113166c04440798b3201e202cc58f00b115f62c98058802f15f400b45778aee005a31ec53f0c790b2e11582ca928300744c6460f86c6183a2c0c01b0b0113961e388ca89af13144a044d586d213521bec36306f911261b484d688730d9c21c430385e60c0a01ec01b007900ee00d803a8073006c01c430d80420c3221bc367086d0e3e2ae898e86d70dac1c7438d86d60e321c8c36b072102ee01280ba86e30dc427241a5804e06920d3c027034d0dbe1b7844889c70dc427144e786e2139a223c36f088d078e10481e2926303ec498411f86de047a08dc025023527461c38066939f153c45ec43f08b916562ca80588bbf10342ef456988021472001c56900050c7617d831c8bd319c42f4407f80fe22f24e6c43d0a71272e2a68902848710fc1c283c108b108de121823700cd013e01f804e93930fac29c435f86ba0d7c0fb49c7887e14f248ac9150a3927160c186ba93870d541ae84fe9383126c29b42d185a20a422dcc0590b1e197c2dc45df8142177a326c4d109e117ae1b7836b08c10b2e10d822d059617ac02c45958c9a16521c4c3ed0525013e1c4804e937f120c26d8500937b207412a49bb8d4e001a195c35906aa0caa4dcc027005211fa4dbc43f075d26d605086b89367022c1294433868210ca45fc18908e1188e31188bf0a4126c61bb84f2923f)) (q (ReplayFast.packedGroup 6 0x1b4c296c48109b61434177853681df17842e985db0bd207c4077828a81fb03f43fb87cd0daa1da415f858f013e094c40485f112ca180c17282e70dee1cd4115813f05761fc43f184c90aae14b22c7c0fd0ed20afc16f82830f761b543e687f70f261d4434187350c0617bc2f985a70fb21fac38f858f0dee04d404c875b01821a2c18780b30fc626341d8471f857e180c2f985a70bde1eec3c982b90a561fe42a187e310861a2e09f85e9057e071c4ae80c7005a00c44ec89408d0703f43fb875105be1eca07ec0fd0d061f3c36b876b013e0afc12988090be20b9417387db0fda08ac09f87f30fca12042ae86878786142a341c68b0ebe1b0404f86830d0e1c7c48d821f02f6202442e85f1027e0b943b182bd0eda240c3b046878eba1a1c29582bb12361b8440481350be20b9c17682c5059623343b3468b857e1a2c3b789db1236211439549db857e20242f8860305ce0b943968731027e08ac39789db0e651dbe35e86030be22024422468b85be0934140868b0ede277448d86ed012e094a4eec2bf101217c44b282e705ca1bbc379813f04561bc437a89db878627523b7c2df049a0a0434582bb0a56154c29f87d1057e027c12988090be20b9c09f87e68d170afc365876f0d72028412988090be20b9c17286d1027208ac36786d30aa624b207ec0fd0d1526062a487fa921f121c39fc3c70a151a2e3f684670c71168624087ec823f0f1c34540fd81fa168415d873f023e1dbe15d876e9127119c313411f857614ac2a88553121e141c4ed813f057e277411582eb130217cc2fb85a70b7e18dc4ee811f13c20f1c3a488930c1527863a088930bf527763a788931141276e3a588930c8d26063a388930c21243e15d85510a7e154c15f87d10fba1f9c3f787f5027e08ac29782eb094a17cc2fa85f70b4e171c2df85bb0c6e13b408f84f309a21ea41b9830f090e260218ec037063916862d080fc911b1294231845d06e613e427987f5087e1f5a07ec13301fa1cec34188f281fb223415f80fd05be243c15c871d0e8e0a0430185f30bee169c2df86370e921d341e383c30e821d2c09f811f0e9e26be2a8892d89021432487c2bf0a56154c29f8551121e17cc2fb85a70b7e18dc4964959827e047a496c7d10fba1f9c3fa83c7027e047c3d440fd81fa2232494c16d04bd223635f82b90edd03f644685530a7e15443b680fd0ea9047e01b8377129e0c841ca845481fb0ae415f890f0be6169c49487dd0fce1fbc09f830f0d16022c07e811b023e0ec2494c2bf121e17d42dd82b90e721f9c3d487f50a5e087c1bb84a509e5243e301872f0e6604fc11582ea911b0b7c47986718502143a301c21f05c9168616f8603111a168436b86bf056e14ac28388930c4d16862d086710df21dac04c8135057e0b9c2f985a7129e1f6c1e387a68ce319c439d82b70a56141c44986888ce319c428385530a7e243c36f88930c11243e15f89650be2204433c46718ce218cc36f4671857e026409a89650be6169c4a7852b056e1d041e387488b431d1c2d087ce8c070b7c3018671111b1fdc3a887b385061dce449885e8ce319c436b86bf056e1dbe3d9852a8ce319c43b5873b056e1cfe29586838a7e1db2338c6710dbe1be415b890f0a5519c615f8099026a25942f985a7129e19c434187db0fda1e9c345c94701811a0e15f89650be220442a9853f0cf3026431e87e68cef26bc227467185be143c28582810c66194e3f684870f4d18ce15b852a8c071d1c3e787cd0b430adc295853f0fa1167601b893e826719c42d081330dfe1c0436d87190e2e167434d87028b3b1aec04c82bf026a25942f885f30bee20442d38637018e1c3c1e383c30e0e1c44201845506320e7a099c5a10ce204cc39a87370e3a1af432986dd13b60f1c39641338b4219c409986d70d821afc35c86d50b3a1a6c361459d8f6616741e386cc8b3b0afc10f82e50bee18dc363859d0d9e168e1e186cc8b3b1b44201813908aa113c1bb84350da624a436c41338ce2163c3018115822a1564099411585ea1be408a83c70fb504ce17a8133022a0f1c33b417d857a14e2099c92d0dbd045608a81330f4e1ac43ca87bf0f0615840be87e4822b04543d386b10f2a1efc0be87e507861f6a0bec0370132100c09b873e822b19dc1e186790d16045401b817c822b04dc2018099018e16742cf85a30b4e17a42d788110af218cc07b839f089e011c1798367111a1a0c08a468b826e100c04c868b0ede1dcc3b880370e7f25442ce859f0b4617a42d7857901ee011c08ac11510420b1c0e346798ef622343a546778ef222343a4458f843e163c3b486f7057e02644ed82e50be21f6440883c10fc618f620183988b1f18f41ea83c70dde087c04c813505da17bc2f885f30bee17a440885a70c6e031c060802d00621d843e9858f13bd18f610f89db0dc219dc37486e50dce0afc01b82e50bde17cc2fb85e90b4e171c31b81c70dde0f0c378813f0eb60314047809d0cf202dc4a0856b06f218ac22a84530c1b0fd421c45a18ce218f4306873f0b421bfc38187190d361c5a39fc7350e6e1c74329c69b0e41183636b86bf0d861a6c36a45a182521684301c7810fee1d44157852b0b8715143fc45a1842a15642adc7830a961fea2acc5550a7e1e121b2c17f08e10856287850b090e1df4138874c825308543c087a50fee) (q (ReplayFast.packedGroup 6 0x4ec2be4775805a06140db415d836e05740da44b3827e0bb2236c4b3094e11b419e856f011e0e6a3b7c22b05c917f62fe857c8ed71eb41a247698702117a3b1c4c9099a1ee41a2475d857a14da3adc44f086a14d23abc0310276031a3a2c13905cd1ca600e801b01891c7e0b682648e170d8c1b484f08dcb0adc15c86dc8407086c1008203036211b427646e186c60d9c229434b87320d2c1cd46c185e60e6a2c7c12d05820b9a099c12d02220302023c0470e321c5c360858f0a561b8412682b7057204ca370c2df0e1a1aec37f82810dca143c37087148d371c2c1a2458f8e1a1b0435d87030d361bfc04f871b0a560acc12986db0bc6251441d86370e1e163c38881370806269c0608455073e113c0598319086a0ecc1e387068dc31b04370871f0d761c3404f8253101217c4385844b027e0f6c173871b057a149c29c84c1098e110c1a246e1891a1b842854721831a11ca372c6c10a1e1b8438386e50e3f1c441e1870e8dcb027c12988090be2178c31b813f06ee0b9c22988710e351b861e3870e8d8314fc38d46bf85661b6a35ec37d08a50b26115813f05920bb230ec3770c39092e45b811e80cb0fd41cc405d80ca017412546b988ce217a345c89704a11a0e15e84d10a6d159e0f881eb0096073c2b385888cef1dd41a24667803a006c0614659830611c2328c5dd04a5192e129813f0c7b225c173460f8cee03022e1c8b70c0916ce32284728b4725bc04c84030b3e20444aa4577894a0d922adc7450689151624d83708a5b04fc09a86f089f308ac09f82c905d5112632884ec866318dc32c42f5813218f2164c5f70c6e17cc2df85a712b10b1e015833105ee11ca143c5b308e1093e11184b506ee22ca110c56f07ea0ffc19e41c786e6117a08ac63708a903f64b682e881b30f1c2438510808f03f402387cf0dae1fdc06c81150dae1f3c0c187db013e09542f08819038d079e246873e838f1fb4487811f0f4d04a604f82550bc617844a285bd0af2022401b894f036624fc097819f0b2d047e17d8472822b1e0c3a982710a1e047c15582ad022a1cda08fc7830ea609c443e863881b3156c3fb404781fa011c3ab87690ebe1b0417a8555013e1d843b6852b05661b842c78763080626a2023c0fd008e1e043e686d501b20af43fc854511b21cd429582af05661d4437b844901e71f8c077c9030fb1036636a87cd0f0203643fc80ef0fe214ac15782b30ea21bdc3ec87eb0c66136c44387e281df236439a86d50f761ab43c982230a560abc15987510dee05ec42285db0bd2071c2d9811e81b3170c3c04089806204f40634079806e06da023c0fd01de01e406c82bd0ab214ac29384a5008e1a643c487ab0eee1f4446c872b056614dc0bd86ed012e093c2ed85e10ba603cc04482230f96136c3e4408985920b1c2be81f103d6012414381cb0ad6250404440478ab2149c29582bd049a027c48d85db0bc617844a2883b0c6e174c2dd812905620acc0f3817b008e0884224852d09f20f0c3ee87d7119e1f52296c7e10fce14dc26d87de889305ec48d85e30c6e20ec2bd89450bb617a404f81370806269c06080f5005a00c413389df050e1662110c2b30c05011e2f484a5058e0b2415e822303e207ac14381cb0442011c02485a305fa199c30783c30f161ebc34e856c85fb02d404442218df614dc26884ec83cf1ce436e8539086a1cb4481872f026e100c2274129894a0a043c285370a1a143c26884f50efe1de42758903078e1dec1bb877081b31564094852b0a4e0ac415984a501b21a643c487ab0fa21cac376817b012e093c2ed85e90f92071c08f82230a5a1f2a08fc097049e17842e985db0bd207c40f580470092072c40f828a81b3149c29582b30562027c48d85db0bc617842f489451076047c0bd81c70892180c31980d909f103ce110804703e103662e9828b0512035c06c81cb01e608840f3864b07860f543c587af0d3a1e742be80370ad60bf42bb464b8cce1f4c016857705fa0f1c3cf44f98a4e142c325846309f21f5c4e787f48c971f844ea87de81e7129407981f08c67246c2f1883b013e18f2301c6f50df614b437944499236176c2f4817b0bc2174c2f1883b013e129411181f10892180c14580f381e60e62307c88d0a15180e37886fb0b1e1bba224c91b0bc2174c0bd822303d6072c0f885e30c6e20ec4a285db0bd2027c22480470092168e09b89df0181112648d85e10ba605ec11181eb039e07c42ed85e9038e16ec2f1883b013e1ba437289a907360fd41ff80110baa183c325844909dd047e39c872d0dba047c397858f8786273a08fc7310e5a25bc09b811f0e49085639489250e6504a62ac824d0eee0a0429384a50a1e246c2f088190ef20f1c3b8818312bd01e62c7855902521a6c3a3871d0a560acc36f8115042a01e2094c58f0ab21ddc390873d0a560ae408a82150251163e2c7873d111623622c7c5590c6503be361869b0aaa236435e86bf108a17842dd80ef057a1b642938537094a13442c786d3044613b22c7c4db0da103be35f855511b21af436588450bc216ec2ed85e90d9219cc36281c70da223b435c80a101de168c201858e8b47178c2bd85db0bd203dc02389d9104103be2aa88d90d7a05ec42280ef0a55163e367858f0da6168c4ea458f8446168c4c740ef8da2155446c86bd0db2149c25280ef0446) (ReplayFast.packedGroup 6 0x8ac0d848a98aa222a2567c5c904a12b36262852895970ddc18d472185fe1c823e1c7c306892b2645787dc946b22d43034433896228d20a9c37106260e1c230845902a610ca563c29103b6217a194c3b706520eca562c02500520ed2188c0290621037e10b80de958720bc290437986f2050422a4ac192b2290a320c2fb0c812afe29c8535041e0dc41a083430936149c29482b9085d2af625a89e9827e0ddc4f44639916a18e2474c37711d12aee23d8534875b0eb429a4ab988260fc255bc5370a6a04942234665881204e43324ab587520e9c17b83f30c81220644083a891d304dc204866490b712c442d88e895670a841304ab1813210343118398955f0a8c1494aad8fe614fc3fa4aab8ef2089c3964aa99552089c2ac878295531cdc29f8738954f1ddc113872a954b1df4113873095472a7c3c285470efd0bc6178821102892a8629f850c91d312c423841a791d2069a4dac2b3136a095a54fc54b0abe1fd254ec401072d037e2ca85ab01be0a2a54dc13f129d2a6604d802f018d2a5e05385d88dd71bac1a249278f7a249a54ac48b061e11fa45fc2b510990d3625a88be860711cc238834d06052a4e1d3889d8746022c17b889c80ef07f422a844f00ee044c2be4a918a82233a547c179031a000c0488252951b10b4263852e9517136c544414582a205121eec30f07b905160a28066951310fc2a68534950f136c29a81250a6d114e039806f08a52a1645b83648ccb1994290463d8c7a094a541c3bd0a212a0611f84fc94ff08c41734a7d82ea28e22ecc3bd074d08c616182c50ae201642ec851d07ee1014517833d046229ee257851a94f30f0c30e8a63091212441894a77905e15a253ac811132129ce04d808d0005294e2478a5294e320bc44f4661845e12dc330456d833e06742b6489f84a6227c28e4a2784e2289a537c481034929b6258886c94d7111405d4a698802113a533c3d514c5069626d88cf08fe119c10581a494cb0ef409146898d121d92531c5490a152986047809d0005297e2a483cf0a1e0a0452ec0ab10e9296e24688d694b3060c40ec81d1081295e05383a4915b09fc4564a5584fe256a529c5470a19294623785c30635293e2588a4d85f61004320c6410a41292e46089889493151c41c494d8a92253245dc1951175291e2448510948b12dc2904a438a3a146c1a883f70c2529062f88809108128fe17282ed13da0b0c0a0887a947b152c4164a3b812e04d44bb489f8116227a47bc3d111ed28e62c88003011a094a51bc5f1116e19662588658918f231c2904a358306216c23b4a33830606c2462c491118928c6254851a945f198428d486390c61472423c137108d28b6244847e92fb12c44be48af878e22ba515c51b0a3a15c41fb835109560cf2503c4b1140d28a617b846e944f152c287468988ce1a22512c37708a5048e1da83af024602ea511c86908a5288618a83c70625162602c8589009521de11782ec85d70bac4f384ee8c6b18d418d463b90ee18ea4a8c09712a122660c188991081287e244850c943b14d429b8435057a114c50dc86905d5286640482528ca304e40508650942f225c1294a1587a225c2509c35d0a55284609f82ea941f0fcc295425984b2214c4a84a0d877a142a505c3cf0a15194e17d86529413154c4ff4a07830626f2502c4c50689280e24e84ce8ca7027c3294a0185f620524ffc3cf0a1d0cc6201837702720cc24fec5530d0d27ee26889f98a7e14da4a6c2771299258e0db896301890cc622a833109e527de250853693eb14fc28746358b6e18d24f9c22b00f1220644083a693e3234418349ef8bf220fa4f6c2c502620b9a4f5c13f134d27a617484f313cf16ec2fa49d1877a0eba236c27508d90836105820d0a6d25562a4898491c70bec4aa88c108ed005604d8247018e167c404881104aa00544a44247801600344714239848e08e24c0c55d0a1612042468312830b061438c84890fd918761e189b688db065414f825e830b18744c0818487fb273c2d385f310ad06162d087f30c3a02643df87950d621fb424387a705f6194c4f38643030a18942bf89d0830b0bec04c839f023e0ff40c2846c93cf25144e8c9cf0f0627443ed48e391c609524e8c9d10ea5043607a80f7021a01342c5859093cb175c309446d88de05cc23649d184e22612329c183113918763f28403026e0264329861d0e31194e3f285a30ca5183e4a286370c1d187624784910fe618743d3446388ba118c22089d093c7103c21e845c90db21b429049e1813e26444efc6250bca246a499c377006e12c417d846f0b860c82490c4b103062484499485b903219ac28d44eb8a36216c27549dd8962060c28d883d04a1276e200851d0cd2187c4014365897a0d924ecc28b010e16b6144828b092e037c2d6833c939f026409a894e931b0fec4c6851c917b15241e188bc91cf1f7c4c387d490af08ac42b4861909e21841bb813711cd263e2a5850c90671004419498d8cd2187c1cb48d98f6223624b7c79f061e1f4a083c1070222113a082c2c105ce0414145496d89b214d23dcc43f0f712566255851a927f1ad43cb887a924b1aa43c8887a91b31a843c6887a919b08a4459c13b05d9223637882b50e5d222e417897890fb04bc05b80c49087042c145482185e60e5a40fc6670d8221ea3dcc3c108b91ece11386fc8f5b)))) (q (q (ReplayFast.packedGroup 6 0x54411b415582a205520a5c1510295019e0a88066828f05440a34a2b82a200fc0034181827e1f043cb86b5030609440c086230bb615d42f88219045217a43348105145519e62ae85c993ba1fd22d2c7850e361fbc57e8a5905761bec04b81350b4a142c4ea84870fea1ea40c185c88b4b025c12985e31076169401b87a9142a0f5433c87d094b314a42528a5895fb154c2a887e70fea04fc12042d195e20c6c0bc80b505a20c3257dc21d05c92be63f784670c0d2bd650b87d095e3027c4ae485190a211da570c415084e1ef24f8c9f107452b3e2ee891a9497027c46d8ae080fb01f404081c093bf1c3438387190cba292c23b499d93be11da307c60f13392b0e2448a8295270c3c0914a078912121c383467788ca120c18783af06560fac3de44298dee284434444178dc6105c21484650ced22761de889d0bb114663bc8183140e12c404584710a32176250bc183013e194c12a87a70f3e178c41d89908c9319243d14a1182a200fc42f4997826a265a502c9dd0fc126c61f98183152526960c182511526247e2ba83f3123d262e240868692ef119c45049498116027c0eb45c984aa17244f94901830600dc32987cb045606da46ec7c510ef194c3ce484b8ca61e7a2d0c5a10fe51ed623287bc8c93194c3e541b7959e06da31dc097142e215a311c68b05d917b6016809b12ed138e3e686f708561fda19dc42b082a109c37541d78fb617643e74161866e0cec00181d702c111de17d894888931fac24787e886bf122413f8864869b00342c042f182f228e216ec14110ed0b462b78600859b0fdc33042a58972146a147c13f045618ec512424184562904176423585f612c4311839682e3290c0468170846704dc4cb42118546098201dc03b0b0a15f20fbc3b9075d07ce055884a8363065445f418f82fe06c20b1c183036505463da84670bd90516112887a81ff12d407f4101869a2b5c32240ff88920d3207cc3d507860c42067c275116900fe233803e815f043c060405d8f961d3c36989e10fc100fe46e83410ef60a9400281db15ea017411a82d1135a07dc0f9835f094a132c1ab816d0326138c06782cd02a2020c080808b015e00fc38d874d1316178440c84770f920bec3d040cf83b60a9457a8005046a07cc0c9816311ba07dc1ab835f0ef60bc4108828f028a020c08080cf015d017646e82a5000a076c57a8af101f201fc02e818f046607e407180fe80bb017438940f983b62be202ec05d0c921fa202ec1a911ba26c43bd82a5000a076c57a84e91202064c0f981f904260174252835d06ae269412f8291052e03e405282dd05061df436887c9140a22dc23782fb0f4209043ef84011585281615e85f114221f7c45e87d4920328144804ad1959e2b42480c2a512261d3415e877d0d161dba46ec90111b928160c1874c90a7214c060424187aa090228cc3f30a3126c648089b1140a2bea07fc35d01fd2bee23387ec95ef0af44894af38ca61ea24d8c1db15ea0a944d8477b88ce1dea119c005135a08f4119477b8ef61faa577c71503061d3a409c7f109621fda2b9c5730edd1dee3bd83d115dd0c5619a832d090e0c523bdc77b079e204a51bca370edd1dee3bd83d3102519260ed82a505220a5c08e8af5000a240411b86488ef70a943bd891295371c4411587e08ef70a9457a81db0ef626c60b381f88ef700142528afb15fe047411b820700ce08f40ed823504260af454d8af315fa022c3bc89b10ef52a6e1de8aee93630b942f985f50b4e16ec54d89b115ed2a6e38a86d315361e8a57fc1db054a0a5a57ec00515f601fc57a8901054a040421488dc8ef71c443a58aed0ef52bde57b870695f72bd40ed82a515f3059c0f94af78e821dc41158aec95eb240457a4a05899a281257ac05311b919260fb84cb0c912bce0c988be95df24044098aef11b90b76103823505b9204e0ed82a51102204c1d180fb052d204e0ed82a5060e0d6c0b3881295e30a944894aef860a10a41d1485d812e04d442e4aed94820b92575c275143d2ba629f8a13942614a2573c7350a921ce2572c6b50a921a82571c7850a921dea56cc7f90fc615343f84a7395b2030c53985908d7f1c4438c84030d7d21e61a0887884b3025c12c4901854a039c4804ae1813e0e62127c2fb049d2b7e2ba866911912b76280835709f92b6e1f5853495b304f401880c48c8312f43204a2f877a299447b8a2e95af17940ab475f81ce0a4a32bc49f05210b060c182bd0f121eac34c81810be212cc4668219043e1cac42085750cd2256428d851d097610241fb86ed10f60b043af82a50cae0a422dcc3f710f50606404825082e306040b8856a88bb10fc1e2845c828716e40a14ad58f4e2b543f289610ff52b5616487f292c315243ed8687087e0f0c3f68abb136d257e4b0895e8b4316842854a2f93a60c4a49fc50b0a1e123c14048c3882a149a301c4a5099211c40c4873882a7017c0a945eb953e180a127c17f049d0bf604782fc8adb08bc51741538052054a03bc6e100ed091e00f856c8147028c12344638bd6118a45cc8b9118524963e0893e853b1edc49240478352011a147c29d051d29be2a38a6e930300a44c049a38aba268a2cbc48111ad00860108596842b1d8c10a4a3d84fa28f2569c0a50c4d1d8e26287628f7b1ef41a24a218052288218ac02906290c4e014831295a3) (ReplayFast.packedGroup 6 0x17f6285893f09121fa2175c2df017a093414040df80ee02f417580df060718d4100c3bd079e1f4a06fc07701be094c12880970402060c38c42018302105c32d40df85d613a41c98077011217842ba8579103216ec2f986910d621efc38c80df045623343b781830eea28cc09689f3060608042fe46918d2204d435284a50d7a08ac11386fd082e1b6a35ec2e509da0af44fd46a58a4e2034215852c8d2313a417682e7153608ac11382bd101a1bf44e684c5099a1a6a175c2df00ee022405e824d027e0a0431a83bd07a21f6c34e87af0faa1e7423283770aee094c04b86ef067621cc20b852705522aac2528689143a0afc26882ea8c6b142c2b3c4890922141e18981230fa9105e15d8872830306240c186fc80ef022405e824d0a7e152c28385470a9201dc2b3841700ba06043e38619923615d42d24181817a01dc04485470a92093429f854b0ace141c0c0841700ba06a44f087ab0d321e24254857504a6094404d8179096224dc28d822f043a19bc301ca390bdb17e44f644a9827e17cc33482dd14fe12ca20bc6b10f7e1f6c3f987e50f9e04fc48d87ed0bc615dc4a287a7128e2bc203bc0890a9614fc03b8aa30f061df43bc84b10a3619bc2f282530116025c20b85d880ef02242a485470a0e14fc03b87e50fc212c41f1c51b0cde0d8e2f280b784a6022c55a4077830206a404485470a0e04fc25480b70f221aa43eb80770fae1fa435487910f6e02f452c8a930f4502de254813f0a0e16942d3857504a6022c05b889f0cde19b431b85f907c60d8c1b387af08a217261f985d887c70874117813f13da17241bb872907c5176e31784388b9302f42e486a50d3a2a4c34845c984a6023404d8251017a16442e4878705e117260bc80030f162a4c3c745a58cd225e2254c13f0112151c283853f017a1ac43ca87bf0fb61fcc25487a706ee15dc12982510116026c046894902f20ea42b783f305ee180422a830d0c6915de1bb85e30aea18dc2f989ed05ba0bb410e83e38ae218bc512845507c610e2254ca930fd905c60b884a88acf2b8c3c189e10eed12a638c89e10e1905c605e824d027e159c02e89e104561eac34c8789126e12cc31184a90be22024417817104a5159e3f987cf04562b3a0c0c0890a9614fc0c08703154627743c14181811215242a3853f03021c24382867b0e221c5438c865d126e146c1178227043a198c33786fd0bd217e42f2825304a2026c04b865b02f228e4082868907ef00fc2ff4113822628920c0c0890a92151c29f818106cb28143f241818112151c29f813f01be21042f185750302251431b85f30cd200dc46682ed05ce147439486e1018a0864115840507ee043c3c8895910f50606044853f0a8e04fc06f85e30aea18dc2f98669119a0bb4173851d043208ac20283f70f6e1e444ac85d5053a186408986bc81bf09043f940b7896629c42f8408983021ce42d280890fce037c38d8845016e17843fd881906c9037e3f787dd09121a1a05bc5a501121f9c0c08739108a178440c80b70fa2255c57940b78aee2032044c5a501121fec05b871b13c21fbc3ee87d10912283205bc0890b4a1722044c5a503021ce43e086b5011209ec3c2813f0fde1f74244890f0a161ea41de87d1013e246c4d489eb0bb6178c2ba83f308060fd401985e9128a17cc29586fb15e20aa413580b7016a1a2406f82e2811316940c087390f821e5c38d817b108a178c2f089451076174c30187d1013e26a41a5806505ea02241f986fb0a56149c15982a9094a1e14344821f027e17b42b3460383021ce438d88450bc220640bd85a512ae1fd447b87a90c06149c21582590df516960c087390f821e5c35a85a504f61e1458087fb15fe15743fa84b9044e146c33785f90bca0bb43fe8251027604b41618a7d830e29f257fcb010ff616943ee87ef04f61e140d4850715fd2c062d2827b0f0a060439c85530aa21f9c3fa813f10eb089c31dc1890c4516960c087390e3616940bd88450f0a15d410f86690c4604fc3f385530aba1fec15287f4830306043f787dd091218ec487850b0f520ef44ce87d08c77141c31d87fb160215743fa84b10a3619bc2f2891b04a61f44045809710ea1bea580c7fb0a0e06043f787dd04f61e140d48aff8f821e5c35a80bd0fce04fc4f087d114ca0c3c3d48a5900ef094c128889f0116026c04681790cde19b42ec856b0bf218dc1f984b300ee0b9a52cc13f0bc615d44a285f30cd212cc173826b04621ffe01980c48c77060413d87850aa61f9c09f863b0fa2027c3ff891a8c77060413d87850aa61f9c09f87ef0a0e1f7405e8a65061e18ec37d809704a61ffe2f18575128a17cc060867984d60b9a31dc2bb085614bc1d184cd060d060638d81810b4a18ec2e4c7dd0fde1fec33c85c90d0d19e63fd87dd0fde1f9c4f087d1077a19e231dc2b114b1169638d8555153e27743fd41818e3616943fd863b03021bec04b82530aea19a430a87ff0fcd06063c281810fff1ffc3f74af38ca61fd44d187a88fff19e41e783d515e61f4233cc50b0b9312042e4463b8b4a1fec3c2871b0cf21bec04b863b04a61fd42ba855d0cd218543f346798b4a1c6c3fd86790ff61e140c0c6b70fce28ac0c0868882a305443ff403f82a200fa3bdc1510ef508e60a88238868b05441a2407f82a201fa483c151120d0b560a882d4846f)) (q (ReplayFast.packedGroup 6 0x22403b80c3051e01e404f855914a614fc2a58aad0d621e543c187db027e22bc00a87a706ee11dc17d86250c4217942bf85b705a2095a2acc0c3051e01e404480770d6a1f0456487fb0f5215442ac8aad07c704fc04f89eb04a626a401985e30aea0fd44a286370be62bc451284b3022210e410e829a851f022403b820b0a7e1f6c56187ec84171fbc56187dc81130224147851915c60f8c444891b0aea17cc334851d08160fec10585470a921f84388876f1462233416182c511b114662b0854b0fcd0f8e1f185470a921f844ee871087c71c6c35287dc851f0224147854b0a8e0f8c4f085170f9605c43bb43e3851e151c2a580890a321c3c1de83e28a33167428c8aa28b3b167411586a50fad167652084b2851f112c044851700ee1c6c3f787dd01b21ea457a87dd0fde02f45328a83061612043fa8183096216742e18470811301dc06180890a7e152c2a387830e321f6c3f68aad027e03641158ad50f4e01e401b83bd051e10d41d981830166258a2bbc6530fa1082e061871b0fce157449087f48187030c4b487fa818714fc2a487e481131c6c3fd8afd0ab101e63e8853f0f9d01de03b80c300f2027c48d85e3107602244c8820b0c6a01dc0618079013e246c2f1883b011226441058576811301e448d85e31076030c03b8089041617ac31ac48908ee1e822f5c0770186022410580791236178c41d85778aee1a1c23b879e8aef11dc3ce420b8922183c285408980ee030c044827b00f2246c2ba85f30bc620ec17a809f13520fcc105857708ee1dc22bbc079064b246c2ba85f30bc62514578813f0cf1082e248873f0a161f6c37787d50a560aec154872d0ef2180c3eb84db15222a1c4dc823905b626fc1058325145901e6061827b035201e403b87770f561a643c487c909121f14343873f0f8e1e6c09f85770f9e29641298251013602340bc856b158219bc2fc857f096627b417381fd04d61ffc51c457780f2030c13d87770f92122403b87c50d0e1f1c09f873f0f361a643d580890bd615dc3e584db150e26e429a823908862b74232876a8bd701e404480770367094c128809703121bb439582bb15d214a429584c5025310641a240c380f201dc05e824d0186142414081290e1e1c34343809f13521c441f984010e321afc29541298366027c48d85e3107617ac4c881288bd706cc061850900ee183c43b8687109504a60d9809f0186246c2f189450cce20ec4d483f3017a0934140850900ee112c17a826d0e7e285c29582b10566060437381290bd509b63ed88ed0ddd06ce061850900f201dc3d586990f12060c42087c50bc61784343873f128a15e43e3879b006e21f40d9819f04da0674539460f878e0f543e94603844e12ca0bdc17b043e06da280c3d50fbd030e03c80770a16030c386891b0bc61c4c41d8477140d030e05e824d050201dc2858079011214043e4891b0ca6060c2f087a11032123423887e9094a12d425880c28a0302f4126828100ee142c03c80890902121c32489dd05d70b7c10d80370ca61f3c42081830bc206dc40c822308e20bac395433b923615d42f985e3128a027c09f89eb12ba005417382dd05da043c0fe858082e313a422581708607060c23884a50a4e1f6a143c183036d096648080df8f361e9c04f891b030617844d4881907e60a1a03cc077017a037c03c827b0ef2058e1de863480f3022403c8509077a0f44188879d0e1e1f5401b818304a217842bc8819036611c40cd847f09b6058c116c4b10fad058e03c83bd0faa0f443ce870f030609442f0881908e21294232807704021f6c12c833b0a4d01e603c871300f2058c3ea80770a1602f40918313091a1fa20b1c9dd00f2022405e824d0502060c12885e11032255c23884a501871fb4116873080f301dc285824d0902121c03c8aef0e2a1e8c12880370bc617844a285791032058c239826d05ee0ea404580c28437060c128881b060501e603b850b09021a0c10d80770a16121c03c871913e210ac20e83f30db61c4404b81370c1d01e60c1821b00ee142c24380df011202f412682510bc215e440c8303025e01e4111828108e21294091847b110e1f94116872e86071e9c3b8895708e21c94175c4a5045b0ac4485421b80ee142c24380bd0f3a1c3c01b89dd03061c3c1268251036e1784111881905021f6c396847105622152097c037045a04f4097818304a206dc2f1821b0b7a00842ce422d806e060c12881b70bc608b410d89450b7a18dc062859d144a044401040df80ee022405e860301be14241de83d106220bac18187d70faa233c26d82bd145a14d40dc84350a020dcc32d45fd821e16e206fc60305be01dc05e824d0bfa1a4406f87128b93022c2e440df934a037a352c18304a2247c44e469180ee142c30180df049a120438a8aef04a215d433489b10a39180e06f8077017a1a44181813f0d4a0ef41e8879d06ee16942d385750c7e12c44be872915320944237851b09d608bc10e817905e619bc1b486028d4b02f403b86350d231a441e883cf01be13a403b808913ba1c1c32e87110a3604fc1bb866f09d617e4268875d05cd1a4606f84e90d0727741f1c65d07c513c62f085750b7617cc278868305c9037e16f8077011202f412680df05d617f428483bd0fae1f5446784db150e0af44dc8535047210d428083730402196e09f8a2305cd) (q (ReplayFast.packedGroup 6 0x1b5a1b4c48909220c4a1b2c7cd06770fcc20483a7014e1bda181c3a305f3105421387b485e7119c44742eb93ba1b4a168c7cf0f4e0b060c18a0085671334216852e8563150c29a428f898a1ef2143c419085a1ef212ccadf02ad095622187bc84671504295422d884e0d12110c3050689086e409851a842b0eec33b83a684170eec187848b075e119422189790f7a19bc182832b0bca26cc1d24015802a1fac00a86b88403106c1e688f083ef13641a241c38782248a0d9c5430a9a1fca0bdc7d902a710fc0fb4137884210443de412f89b6120c27d410b89ba019a044c15300cd01e63fd87d10fea082c3f34077894e0882023c0890f51005603b80150a1e011c0bd8077002a14342448487090201e408589df0c9204bc4ee86530f9d04be3d389210f35042e03b8015008e1434244848113fe037e1b2871080f301dc00a80470a1a1224243810b090201e42878517040206cc2f1883b01be11dc386877705d61f2a06fc077002a14342878047090e080428b80df140d042e3f387a913fe0222023c047025e01dc00a810b10fe1fb44f087c8821704bc3ea4047825e01dc00a850d0a1e086c02388250922070c10a810b10fe0a1a085c44b017a0f6c3f4837702160ac4080872c821714a42958873094a0fcc3778097026e08cc129801b005e178c2f089450af618dc40c80c101ea11342378471010e042c1f382f302f2000c3148438842b070c10d801500ee01e43bc887f0eee21440d941c3808e01dc00a850d092204bc3d04047808e04bc0e1822d042a0acc3e486330de508b60e18047025e01dc00a850f077a1c4c01b823311de1bba0e1c12f00ee005428781c3078e1e820e1c077002a143c097822d008e1f2404f89a90386100c15986ee845b0f443d04047802a145c03c80770a1e02f4381877910fe0f1c3bb8771013e26a401b83f30806269c29586e3024e0aa4023421b825e1fba10cc7a909221c6a10ac317002a14ac1f980770a1a124c3f782150312292c3e441c3802a14ac1f987c90e26027c1cc818311b504be2258077002a14342448481090e04bc10c89df0c92285c0e142198a2e01dc00a850d090e04bc24482190112120403c81b30bc620ec10d84770e19086e044864905d6194c3bb412f80ee0054286850f0912120410c83bd025e1c3c0c182510bc22064238822d0fb504be387818304a2178c2f08945103211c42528527085604bc4a886f4843301dc00a850d090e120403c8a070f521e8c4ee821a838727743e740898aee1c6a03cc077002a143c03c808902f709540bd899d0f910226044807900ee005428684890902121c0e1821913fe277c00a80770a1a01e404484890902121c0e1821913fe09644ee864884b3096438c41c3890e12043d38a0713ba1e8a044c07900ee005428b808903861fbc12a82878366178c41d84770f9109564ff87de8387145c044831700f201dc00a850d091212040e1821913fe06cc2f1883b08ee096438642198e222a6c01b828683871c6c3fa803704560a1a044c07900ee0054287808902f714043d0408980f201dc00a850d090e281c3cf89ff01bd01e603b80150a1a02f4126844b02f606a44128491011209540e1807900ba1fca03cc13f06ee08644f087ab0f121a6403c42198f9e1efc35883e2838705ec0d48077002a20942868491011209540e181b30bc6086441d84770f9506ce00a891b0365095e29584c508321daa12ac79b0f320cec3d1408980ee005404482418a1e0ef43ea4219827e178c2ba86370be6289443882e6838702243f7417b811204fc03b80150a1a1fbc0e1821902f6278438682c103061a2c173417b892609040bd899d0e1905ee09f8037134e265c0bd87cf0e561bb415d82148483037c383421589d214a429584f509822b6c10a42198386022409f8077002a143c1de87130f4200dc0c18a3b0dde09440db817b0bc617842ba822904321cb44a28637103217cc33484170e52031423982f305f21f6c28e89590dc217f417341c3811201dc00a850f078e0f443e48713013e27840c182550bc6178441d881907320fcc18141718832044e262869a811301dc00a850d0912120424380890226192438a411380ee005428684870912120404481710a2e0964384867b140e0f8c386408980ee0054287850d09020ef43eb8077002a143c1de850d091204fc120870e802b044c04480150a322b8a044c77d0a961fba00ac1131546005404480770912070c12b854b0ef21ddc4578a4f0ee1095e3e88ac90417293c3d441c384162a0c2a587788227022403b811303861fbc52987e88387044c0e180770112095c444891b0bc620ec24485110c1e11dc3d48a530f45044e00a81c300ee02240898257841608042a4851109121f7a0e1c015011206a403b80bd049a112c09f89e103861f443d587890d32294c02e87c5095222bc2d385750f362a64129825106ee0234258817912fa146c2b5822f043a19bc2f6857c8387022403b820b14a6070c3eb8a83091211220e1c08900ee231405e81c30a0a122428341c3802a16942ba825102da094c04d863f0b4e022403b88c5027e2a0c3ce872906ee12c40bc897d0a3611bc2758213045e087433782f306d2070c51c85f900560b9c08780c48227186444440798962216c4be851b031a05e4117821d0cde19b42fc85e50c6e0b9c0898a38802b) (ReplayFast.packedGroup 6 0xf241e287cd0f4a1f8c17d89db0fee15043f883770072202440888b704a2094c1cb846f0e4205e4049807680730054302863106360c8418680a30c02175c2c3862b0072015c1bc860d08a500ee0098af900761f8c56c85430a9a1fdc40989790cde19a42f2863f04a6022c02780b90f49013e01a80130fd6122c02740b988de0bdc17d83a90f99013e0098af900761f8c2a187f715b200d43ec87eb002a1b54187804304160d4a01dc03b00261fdc02782590e69013e00987eb006a112c2b28af909b61fdc3ec80150daa1abc11f81310bbe276c37b87a51196013c54a80b90346019a098c0130fd6112c2b287f70fb2005436a87cd0676147433785e504a6022c10a888080772be400987810d5a1eec2a087f1019200ec39a40c9831212d443a822704a204c40a081390bc215d42e988190be607c423a80d7040500ee064801315f215043f887eb0fb21e0435687bb03ca03c4089803b0ded044e09c86510142100c117821d04a6178c2ba857b107617cc07b839d05ce0d3c008810c80770aec01d40f1894a133426287bd08860ebc185830f0f4a0ddc17d8a508193004c57c85410fe21fac3ec8781002a1b543e688ff0dee04e443a8735060603240788689057e0b9c2f8880904a6022c2328ae1074d03c6153846515c214ba064c4cd098a1ef41838443124500ee01d852e806b004c3ec80150daa093438b80c90f4a00d43fb891913ba210440a8ad90aea0bdc17d86690f9a147430a83bf07e6295c37b40db857e1a22064c0130e2e1f6400a86d5079200d43fb89dd10822b642ba8669016f14742b48364806b004c38b878115f2150401a87f080771194143401395f20054009803b0faa1b4413f83cb016e21fc4fa88f90f921fb43d0895513b61f7a05bc0150da21f541e585470a9214fc3f487df0fda12c44bc866f0bca03243d089db016e1f22064c0150da21f5413f88ae8077004c00a848900761b0c13c895b0ef100ee009848915f200ec06480db04fe0f2c28940db802a224a064c0c9007612242a385490a7e295400a86d70d9e1b1c36989db12f212c4365866f077a0d8a064c03b121e122401d830f078e165c47080150a92232c06c827f0d921b1433986d70d9e1b4c0658979031a05e433785f90bca0b744f6825301921b2c04980030b22035e1618afa819329ac4e8403b802a1b3413f8a1f09120054366827f10ca1f1401d879d15421f6c2a489db0fa500ee2448015115a1b32009caf9073208b4009803b0e261e8406487ed0306205417d86a50f9103263d083130e260f2c4fa8183102a0bdc17d87c9076a03241d4403b85e6004c57c8399045a0f2c06b803b0b2e1c5201dc399045a0f2c01d809113a602441e5824d0f462bbc3f08815087e0bdc17d87cb105a0ea406489aa8123151c2a487e080770e64116803b0796036c2d08399045a0f2c12680910aea09444e98aee81230f2c33489d30121036e2a387f30f461a944ed87ca81af2be4009803b073208b41e584e9006a1c64383865d12f219bc33485e50c7e094c237808b05ee0bec1d4870c8197094406585750be619a44f6851b059a1472065c2510c4615d409881410be619a4172851b0a3a28c416184b70b7100ee1cc822d079627544bb822d07320f2c01d88e113ea00d438380d70e2210fc15884df08f61a6c1d88421019622f206bc67b0e0a14fc1bb81130d120afc0c081b705761b6c09c87450bde17c42fb85e9101222dc31b828b0512094c1288721010a036c06b80f102be15bc2ed8450836f14fc57484930a5106060c086fd04a2089c27841138a7e06dc0c082a715d2044c294403b91c214fc221803a836f09442f084f11032089c23886fd094a05361538528806b08ac5768269095100861bb818304560bec08f86450c8617e42e585bd1466267c18d8269033e00d40a6802082e31b6c0b886fc807711e429a401f89261cba009caf9073208b41e580130e26007c3f689dd14b61fa200fc0130e262be4116839907961df40c182510bc216ec18b88e1091a20543f484a90456007c0db800d0456060c385803a80272be41cc822d0796121c18788e114de0b0400987030f0627743bf42c1861e121c1e5847f0582037e29883ae80272be4116830f14de0e641e5848711c20b04009854901bd004e1e584870582232c059830f14de23841268013155a2bbc12885750cd2024630a851d0dea0fcc2008a970f95004e0cd84a90e121c1433d871912f2198c33785e70bf2179413782dd13da094c12882c3057e15f4009818102f21a242b5809301221c3436d877b0bfd12a60c18ad08583121c1e5850a845b0e64387822d07b20f4c3ce82c10f8908b638787d509d61e741888a6f08ca1f5c254853f0306205412882fb0bc21f1440c8471094a149c461822c89d71f5424388e10fb6277446b87d6895327743ed4399802a093414086d10d9a0e641de83c70d961b1c00a89c51401106e5078396873327d41cc8547090212a2101c34f002216220a6c13105c5013e0a6804e80df106c3de403b845606dc40a82510aea17cc2f085bb0af20054311876f00de0424101803a895321fc00a86cb1542144c36b83c3078e1b3c4ed86c6892713141a244778bc6178441d8819072e113646a846e87c70f0c4c089b68783225c17143a5878610fc4fe82b108f626da168c2d10e310e6600a86bb05d6))))) (q (q (q (ReplayFast.packedGroup 6 0x15440f3450593de19ba280c22b05ca13ce44585f089e30a8414f86dc80f301e40f944eb8912142a108c2a307420842270c3770cb5135e13a8a0889870ae40678610896f089c4f444af843e208c34b4189844e0622255c3b702360fc2254c8bf0ded120e4a7802d011e15ba23cc4bf095e0cf223bc29f158d11d61fd891488bb28ac37b4453853e2122228c135012e18f2226c5f1107d103e247850a86070f3c18143998aba1fbc4c587dc80df103c03743038aba274a180c36902450bfe29084f307e60dcc22c4183826a215c3d982ec82c305fc1cc414181320bec4e7859f10220e6a04ac301073d005e04a801681fb050407e406b830615ca00dc01b00d504f62e68160802f0bfc00b4073827a01ca02ac34100a901ae0358302865709d4195417186ba05c2159c2bb056503e607c898082270a8c0894425826a026406041c787e6071a20dc99904c90ffe1e1851087af0f544b843c9891e1574413433b825a0cea03ac5f90bca01d21d8c52b076214a21e2c4c1077f10441a243b1898a104437543af884a23ea0c5c1350132062c427439d825a1eb21ccc95f13e50e5e0c086f2831725ec06040499062213a00bc049031600bc00b85b286f710842934379856a0b421bac40b0ba90dbe1fd851c86cb1c0415086da81e30a8c0784145842e05121b1c23d0e210cee09d8590866721ec255847085f304fc04c840305f10cae1508638805b02740164317807e1b7a09bc1370db501ce2f985f70b4e18dc03980c681fb08bc1bd80fc860f033c2368894860700242c442f985da20d407a42f382b6217a027c04f0e2d0bbe03c826485d700dc34b42d184ea0982166c4910e7d0b062d48590828b29ec0a2402d805a031a0c4c18910b909e62958a1304db0e24217425587fe0dd422a40b9817214a2095c12b0e71069e13281650c0d04ae489860680eb0b9417380d700ea04ac0d3423d819e191a02fc7fd0be220240ab4055898a0a9c0ee84d703ea08f402a404387a6010c248899306660c1402f41a78b222a3c1284081819e182a03ec57504a1017e1c8805f0102069c03e4237896a0ddc4eb422d8dce22bc3774215844e286c4b3420b90d22162101c4c1068907c615b88a882f302a40bc40eb852203ac14b41c388ca1faa0dbc63712ce1d02075c11d01d5064e15c82bb0e3900fe01f889a83231544546852b0a521064260855a831b029413b82608303029413b8ab280e701cc22a417984ee084209bc3f70df904c60c9885e8253053415384cd098a14ac20a8344823f0aa429585290cae0a1a068c02301a1044e153871c81e30a7c39b40cb8546097a064c1910c2102e62608128816f0c4c1db40a38c6e259a050c36f076d024e17d8811072d01e60c8885e80af210c4ec404f916a217a01dc0130ea9005623283448027004c00a87ea8073008439a4035888614f2010ca110ded005635c8013802600d401c8021002a0f2c3ea403980ae005600a86d1004300e413e8953004200e451e804f09121204243807907ae00ec3eb879d0f8a1c3c17d86590c8620ec1cb84010fa500ee01c804f090e122401d8021147a0b4203cc03900af09f4287404f807209f44c78020807700e413e8021147a145c4728a1f090e1e7438787c505f6060c08f864310760e6c1cb80a107e609b201cc021002a013c01c887f0d96263c2448487138a1b1c08f82fb0c8a190c2f2883b00761b5c43f86cb130e2a74367403b802a26d420d4039802a09ec35d80390dae00ec24082ea8077005401c86d704f62714027890f0a161a1c36383bd0d9e1b2c200803b023d00e600a827b138a013c010890f0d8e00e4284801504f61aec4e2812308f627e4177890b094a207201cc01511c20ef436582fb023e11dc32189b50071013e00a86cc804300543ee802107961b62010c0150042143a01dc8c1100500e641d8a0f100500d6009854b0fde0054009854b0aaa157c2b080350db20f641e98078806b004c54f80150a9600842aa851109121fec4ee871a804309f436c40138026005436a87d900760f143f183c90f4a0efc3e680350fd62be401087f109b601dc4ed87f7124e149c1f9805710061cd456b86248043004c00a86d50fb200ec1e287e307921e941df87cd006a1e041bb82fb13b6008401c87f7102222dc22688028077004c3ec87eb15f200ec3f18a8b0fe2004c57c80150daa1fac3ec803500761f8c02787f7087e12c44bc866f0cd2179431f8253011602e40e187a4809f10fc35782b109be13840aa813708b900ee57c80130fd6013c3f884db00761fdc01a80150daa024c05b866f0bca21040ab87170e6a1214540409395f2004c3ec80350fd6136c03b84a50a3619bc2f281570e6a132c26187bc80ef110c29a404f80261e0435687bb0f2600ec3fb80cb09d21f643f58af9049a204c48c8979031a05e438b866f0cd217e42f2863f05ba035c4f682530b22022c00180b901261e9410587cc80772be401a80130fb21fac01d87f109b614d422189270a4e0fcc02787cd00ae1cd40c482510bc620ec40187a5061e1194241832b0f79015e54384db0d5e119411b89c30f79013e17c8526807700d400987d90fd61e0435687bb15f2032439a846500761f3407881130a4e0a1c37b403b95c227c41d1830f11a209541d7403580261f643c080150daa1ab43c987bb15f200d40d4803b077e) (ReplayFast.packedGroup 6 0x2f41c9805d008202f41c9805d13c2246c3f187b10d461e343508575012219a429c853709ba1f4c222806700d2020a020c7510e96151c09f840110de218a007c04100020af416182c5001e15243c986ad0f761d4448d857500b317cc3348058801f112c481809d146215941b7851b0b0e07bc3a487af001e198448d813b0bb9003e3d7800e80a308e4247850280830b0c162810b00020b7c05e82bd0082036c140854d12060144038810d07260e3c3a488dd0e1d043603487930d5a1eec041410b857a1fc42bb87d680830af42a68903000202f41c980db109e147428d83f3094a01442a6853709b214e422089cd00e208e4020865f091e1ef2028c0050c1501062a68539088201c411c80410cbe123c37b40418702153429b84dd0a72110448180710472051c32f80510716010424783de81b70af42a68903013b19bc2f2891b0e9102560a38423105501c62a685390a6e1104085405986de28c42b2887b0ada22ca000c00101b5012e13a88ba808308e40204031839e072c530826a80030af400083670f7600c43d8813f00961ba404c81ac80971eec01887b105420a4409f869506ce06b4045880104c900c63e085770f5d00b61f78882801f1e2c34e887a8007102c0f14001800604d409f8001057a13c409584f1021a244c01c860b122615dc32340018002000c170813f027604b409a82bd0586161c2ca857d0ae2164431684370b0e045c0f78293052203540e28059006205bc0ce81eb0b32173a005c1ed03d6003c025400180060b8415e82c3026a04fc09d812d0b0e0e7419d85870ae216543168437001612e408b81ef05260a4406a81c5006200041b78a7b0aca1752000c001097219bc2e081ed0b12102c1a488c68017161c0f2800b005a02741498291012a03540e2815b0062016623c836f00b219b2018c03106de29ec1ba85208063198c33782fd0b8215ac0f6800f03d500b63cb83070f21000e0018071005a07f4001840d00620514087818a8063103404c866f0b6a03dc0f48ab0800700b400182ed0be220bc152803083df1e4c3c685790f2d077e34787930e0a29e43c541af84ea1c4209ec7e3138e1f6208bc2850542156437d86f10aee1bda018c00305da17c453b803081bb2b640774031857a00b400182ed0be220bc11482470b0e045c53d836f05860b1406e886d097e00c206ec02d00060bb42f8882f057a161c08b8a7b06de102c16282c3057a08a4123803190f600c417685f30b8e03744d0808b035d045e00182ed0be229dc16282c3005a000c17685f1105e17d428e82bd00160a440f2809d012a077c002829307e607bc034806701c6045c37886ef117a1bda04ac00b027a0a42001c02d043e07f41128227058a0a740a28095000505161b7814503c712fc29040958cde19b42bf86370e5229a422a85710c5e186c21c8339131a0df418c847280170a141b282a10df61bd452486f6800719b415e85870452091c2b882930c5e035421b805908f2027415e82290522091c2c386690c3e19bc00580950005027638d87e70fea0f243fc4095813a0252001c663057a08a414980d505fa0a442c38591048e0794001815b027b078c199400b838a17042bf800b011602742c4813c853b0b1401681fd044a089c1fd840b028a19ac0f7c401057a161c2b8864f08160fec20082bd0452091c148833d08f2071414e400b838a0304063801b03de002c0bb89408667191c42f85490a6d0a7626a859a828b087c112822714f6249414e8307028a1ab4524867a860f1e4c524870485971f64524870e84cf20bc46442478f1a1e5c3c589cb0f2108a614282a10ab21bec37a89cb0de104f638f81ee805b0af4016813d0be208a40fe82ec827b026453a813c84530074016413d881a16bc07a80d512121ce4086c72f0e5a2b9c481401d803a01c602482ec803b062c00e840d0132213c33786690afe16d430f80c701ee0e7c0388009069e043209bc13d026d00b616182c5005906b653a863114d1020e1b7824680b30fec1f4402d80b20af401687290b3e29d42c3402d80b20af409e813701ba13c4041866f0cd217e42bf861f05da0304063802d0d82099c0d68229128109ae23a834b10f508a648885928107016409e8137045203741b7813d026e020c2cf88110d82091a041c36f129e020c123c959097621ea114c0dd04560bb42f885f3102220bc2d3836f1462159440f413d89e20c1c01c40dd8eae250c4664059858a0162041c7930f2e1e2c3c887870a8e079a02cc229011615bc09b809d011e0a142b9866f0cd219b42fc857f0c3e18fc17687290b2a16442d580dd00b20cdc123857f0e5209ac041813c80b315fc39480590c2e0a141658637072a2084199845506fa00dc239c26b01890cce2bf87290b2229842ca862d086e05cc1f48332872b0e5413584728ae715cc25dc40b097614822b9c2290a3a0dbc15e84010ae6161e35686b50d422b94481869c8ae725e42b945798f1615de2a489028ae7256414e887b124a23643c9878b0a8e240a114c08b0ade04dc46685f30b8e08a401884f1134206be133871f035d15be27882d1007115962058a4488e703140d68472810706b406240418082020a2b0c469068915663b082a10ddd14c622886f68a3314ac5668ae08a230a8c297450d832a0a0a23bc4770d11059e0b389ba8a1312cc45181ea8a0f)) (q (ReplayFast.packedGroup 6 0x152434383c3087e187416c82d70a6a00a423d8088801f0b2c03283e306c5000e001800f0fed014e41b851a801f1bdc15082b50e6a000434488330fc624f456c87f10dee0b7c3ec8053087e1abc0074053800220cc06e87e280630b9c172812d0039000e3fb8001000620cc01887bb0f261ab437b87d90fc62b6421f854d127a1cd402980570bd20a2c14480d515721ef424a805d0be220bc10d405d8d5a1eec17380d70676173417981d480af00042f7866305ca163c00e40538846014c02b821a80631fdc000883300621f8a02bc6630cde17a42fc828b12960b9a018c003006203ba007ca8909b2083c16d8147023a003c55c87bc80630a1416f87d9087e14d410782db0206048437b86af028e10fc29a86ad0f261eec000805d0276015c018849b011e1ae41b8408f95161faa02bc2e5127617bc2f885e70bd220bc144836f0a3a125c205887b00ae07fc1374031887e1ab43c987bb000200c428e801d07e61fc43dc8a8b016d00c610986ad0f261eec33186690bd2187c14481c503f616440188735026207d202ec00105ce17bc2f885f30bd220bc2d3836f0a3614741a885ad00ae023c060400380061a22005c35d08bd000e001800b0fee01743f18065800220ca02ec44b00022b6401c8227097224e2007c4230ed1002e16b87f70d5e241c000800b10661f8a005c7d90dee1abc21f81470a6a134400587f10072089c25c82e50be217d441785bb0a42071c277400b828e20ac209809503ed000e37b829301c60a445638001001e000c17382e5027e002a00ec56506de15b2005c735044e2b62001c5f10ba220bc3fb87bb0f261cd4001836f14f60cf42c685690d5e071409e8ad90412089c25c806700d2002a007c001001e04fc079400f85ce17dc31b87f70fb2240c29c87e3086a29a2006c7f714ea1f8a000c00100ca003c3fd80f10aa22ab4061801d0eaa027c006401d8002003c3fd806501e2030c2a88aad003a100c04c813f0002003c3fd87c1057a0afc16182c50d122abc06a805c803b03c4007801d0df6000403280c3001e1fec2a88aad0a46129415e82df057e1a243af82910cae1f0c0e284cd0e722aa4284816d02fe032c13a871a803b003c0578755013e019400087fb0ff2030c2a88aad001b28642f8859f0c620074161891b0bc620ec00640af8002019407880c3027e003c3fd8551155a1f0415e82bf05860b143448aaf0a2203541f980db0df6026402ec0af0b6216bc2d3861f0be218c4063839f05ba215c02e40db8ff60a8c1488aaf01f6069a057c135013203d2032c00f07260af400087fb057e1db43ee80db00ca00ea006c13f0f821ad425982dd0019019655782a300ca039c50980af0a51036e00782bf0eda0b7c00087fb057a02f41d786fb0132036c3aa891b0bc220640788687130a0a040d482191312129407040f1801e1fe2070c52707e626a206dc2a30a56284c2948411015f195c3e14083887e26aa019ca250066020a007c013001d0036115800c813b0994286826081070a6c21c4071898e10b42934065854609e202cc4a304120dc2028ca130a52126c3de4041857223cc294849b050d003e15f800e8037131c1bd400f801e006c3a4873b0ea20af40008753120a1d2c29f8539086a110c02082a902261b7c1058602808314fc57485291382156a00dc68900020af400d87db05460a443ec853f13f22ba429584a307120d1200dc00f00a20af402c82a3008214fc00d813f0fc5006e0078059057a0a8c020853f05220b7c05e801b0506032c0b2885e8037003c02c82bd0546010429f8051003500362ca862d00ca031c21c8a250b0200341cd401b83520af455780d50fc61eec16182c50036026420180470b6216bc2d3861f0be218c4063839f05ba01764b3834c80371eec0d482a30522071455786f7026e1d7c17780e30c06089c045885f126217c42f981e1068a24342e885a7068e07b400d80c680b3014400086b10f7e1f9416182c5027e016407882a10c06089c37c85f30bee026420182f90b4e18dc4ae8073089e021c1f382c101c1016600087e5057a02f414980d502361fdc02c871905921e9c27287ec80b30cac23686f90e6e089c17c405180020af402887db0a860a8c50985290a560a4424f83be80a3000415e85771206150c3fb4047880603d2020c2910a7214dc509844309460d12007c2bd0002003c1c980410fe61d3c3eb876705460a443f88aad13f22ba40be852b0946110c0234041857a0004007805900821a242a381e70a7214dc221844509ba136402e85470ea61a143a587410ab6019c57484c707060aa402886df0b461bfa02ec5470a6e136426d853908861fb41518ae9068901663ed87490ec215041518233142614a41c4820280830af4000800f0d121d4400082bd072601043fb8541054614ac08f826c808301043fb404782a210ba020c5410546284a007c1b312061f6c3a487d70ec20a8c5098529078a08ca000c00f0fba003c3fc800f00021d544f087e705be1e5c3e086b5072602f416182c5123615d402c87f5008206a4140838f008d01062ae871b091e1a1a00ec109015d003e15f800f058a0b0c020801d13c2246c3d8878d0d4215d42f98669146215941b7856d1166236200ec0410002003c16186890e861d2c09f84010a3a19bc2fc86030e3a007418b40418002003c15e82c3058a) (q (ReplayFast.packedGroup 6 0x1f54020c549087e0f0c30e8687120a0ac4189820f0a8a0c9c294846105460102028c05101e20032008c2df00220032028c00d0a92000c09a800100a201cc043807f030a1fcc533822b01721e9a043c0490e3101ce09a8001104e01240c2405185be004607080f9015d003602880030f261eec3568099026a000417385ef0be217cc2fb85af1022169c31b800d0fe203d42a187e3084a031c42c8407080601cc0238087022203dc4b3839f07ce10e4008810a801b15042a6800c80a3000c02887e308061e4c3dd86ad013204d400080e50fe203f417385ef0be217cc2fb85af0b4e18dc02380f7084a031c4b3844f020e101c00480b507ce10e4085c62b0c5218b42c2856b0baa165401e81d1034205cc2cc40e58006014407287d90fc61abc076839302121fac26d8a8700ee249c2178355138604bc11c87a50b461c5a084c52b0a4e249c22183f10a720a3448e40e58fc60264000800d0be21d1202ec3b706520c4a028c7d90006023c07a8905087e0ac409a82df00a2007c21084110f7a137c3f540518002039402882a705461cd402e8227078103d609a800100921fda00fc01f0a4d039e00d843f12da24141a280e588220fc4146852a81730b8c4a189ce80ff000c09a80010091002e1c084db090a2b7429d84fb00fe002a047c7d9011e1fc2024c04905cd01c6071804f80521872001c013000500e647d852700e213041a2807708860fc426e853901ca0b6a00fc905087e007c08c82b1041e0b6a00fc905087e1ee440782b108be13dc01c40038006007c027853f0ea1013e00f804f0e9604fc36f800300020b7c05e875101720b9c2fa85f70b7618dc07383f312ce1d04067874881cf04fc16f80bd0a56149c0c984a5044e1d24067874106ee13bc2688a1c819f0f1c16686708173000c00f86df0e9e01c402782df03220aa405c84190a4a0d1426c896d0a6e049440782db088e081c283838d09fd02e63a780bd0a4e13042ad80b909b613d44708a2100ae1d2205cc0770e91015e22184aa809f007c073875080730d5c1b5401f800603d400f86f70a7e0004378852d0dee000c01c82e70bea17dc2dd8637009e1b9437780570db60b24373890f0de5015e13a82370459013e27486f10a5a0e4c2958a1307e610bc4b383eb0dce2afc48786ee80731bdc37a8a490de60204377402b893a0d1200fc00301ea000416f80bd0172007c29f87e30fe204fc17385f1116e00ac38b82830ee6255c39a402b800203d400f80030a7e1f8c09f82e70bee18dc2f985a70be222dc2f785e901721fc415c81a9009e033c3d281090a5e00ac08580390e6a1a2415984c50f7a015c1f880d50515042e1c980bd03ca1fac2458a0306ae0d6c19a83dd065d00ae01581bb083504260e18286819f04fc4b383f3121a262202bc4430fb1010608c82da803f000c05c82b911e614a450983f30832129402080cf00ae042c084822b021a007c09f84b30bea17dc2dd863709da13443ad410d84560794267849b13f214d40928435088e043c487810d0fbd043e3cf810d827e21ac259410987e61c4434d8171027e126c084860282171d8c50140578002042c08682c900ae007a086c4a50e2212dc0b8410b8fc21c543b1813f006e12bc39940cf857200041c9823d104e2bac0678491157e22842fd843509c1010647983f300021f8c020813f05ce04262fb86370eb502e615c854100e202e411940f58006150c47a86f70a8623d408580f50dea042436d80570dce0f5c379410b8a861b9436e8ae9076104262a18aeb0de503d62a188f501f218743774003800603d4081c75302060c943f241038d660b7c05e87db01c61fda07dc54d048503d6001808901e2036a079c54713a6120426d83ad08fd03c600980e681df26141e184eb0501039e16f80bd0d0a1d24071c549130a29e414040e18a9203e4537848f09b626e44678a2d1016068c48380df950e0b6a06ec54907aa298c28784910501036e03280d780261d2a05fc0130e9902de18980af8c3a1f52044c0130ea1017648d875080af12d40b0400f846e1e9a001c00f000600044b087e5027e015c02e87f3045613e417387a70bde17c42f388b70fda121c3ed83c7061e0ed4059826f134206ac163405d8006151c007805d03ce1f6a02ec00f0006151c02b81a912c20e4c05e87ed13a602041ed4057801e000c4b087e5027e1e543df80010e3209d452487f305ce17c42f985f7116e16fc31b82550fb622bc3d3837712ce0fd417d89890636129c4f2830c801f003c00180570112017404ac1a9000201943c687b10fc22a6c3ef82e50bde17c42f985e7105e16fc518856506de184c2eb830d063a1e7c4b783c7121e121c1da80b304de066c06f847e811301943e9405d83520174040c54713a6120426d83ad0349017603287de80af003c001800100ae017428087d680bb000c00780010a02152430e8687087e2aec3f44057835203e430e8a6f0fa9003e00780030db62924377805700ca1bc2007c0030002003c15082b50d1220cc02e808100ae1cb449e87d68103223449e87e080bb292416583e30e21003e001800f00ba015c032836280af000c1c9854903be015c34389850c3a1a2413a871509e60004384867b061610fc1e1854905ce0b942c78127003a22f4230866907e60dcc19385bf122a1c1c05f831e80bb020438740578aee) (ReplayFast.packedGroup 6 0x11bc0bb83191282031203bc7f10d5e0b7c3f18ad900fe1fac26d880b001601dc1888385122e2a1c033407789b6233c23f8907041a037a005c4db0d5e10fc03b896d00161ef2037c43f01f625b4037407f80821fc203cc17b0f99013604b82530aea17cc040807f0e8900f630189e7046d00e6000803d007214fc026872b0dfa10ac04a872c809b00f401c8079009a14fc2158527094a205a026c0010a7e013421586ff0e9202561de82cd13e101e6000803d007214fc04a804d91e610ac261870c807300f439a80790ea2055c02687e3000203b428b84e305be15d42f986030fe2150401c87d880f301343f180010f9a03b428b84e311e615043f886030bea16ec3ec88df077608dc3d2404d80021f34076851709c60b7c2a188fd008f007c3ec403d808e00f40268079016d02be27982c505860b74047866f0bca094c128809b05e1028e404882f04a61724290408f89660b741184079807a011c0268079011b004c3a94079827e01e404780af011a0ef405c80a3018712f411389368173151c207408d8e121c1433d808d0dfd02be3d7878b0e921a7404640a38e9e1e443db86a90119023e00087ab0d321e243a3808d80fe0202026c13f0002013404687370dfa292417384f30e650236000804d027e02343e78719015609d452488c50fe61e9c10a83f303ad0236000804d027e01e2026c2bd057e1a2402682a10e1a0a44453884c808f00f439a87f7008e0222040c4b30be22024417825104a629ec0ba8187011a15ac521407f858a0b0c1128231107a02ba023c0010f9a04fc0238689057e01e617382670be1011e03c8716807b000416f80bd007a023c03f812701461a2400080470fca1f1c397893d01221f84247850b00cb0ef43e940478002011c395841f117a1cb2023c5490002011c3e78087141609d42478080808f152400080650172282c49e8046817300043a384bd02ae15d4334851f0f8a0fcc45e40658a9220e413a893d00c9028e000804d014602de009871c8147000402680a301ad02be53e82508147049c2a480a3015e107c50588bd091e1d2402f87d6815f152400087c50c3a0f0c1b4850a8147152400082bd05c215dc29b84d10f8a282c247874901fe1f5a047c7e30fee1cd40518689127a023a051c7170fee1cd400087cd00f209643a840818fe601260808752808312143f5403d80020b7c05e803d0d12010404080490e1a1c4414080868093035c04c8001017a15241e78a0b06d2048c02382bf0e92017c3964047891e1ccc02480468133000404ac0130e8d020601e80410002020438687110156107c2ec870e81031a2400082751492019404080870fca24f439740878a9227fa040c00111121f1c4c287c480cb02443e589ff0fc1010600087cd0fc6107c009875101561f641dc83a6807b000416f80bd007a0104032807f8e1a297c388406580020134028c05100ca1f9439784b900e7089c49a4065817a152450583cf0acd014600082df0e561d1c553863a809b0a8413a825f12e60322020c03d0002010438687150e220c0c3894041800201040008013008d012624782590fe5011e3a3874b0e9e0f3c2478a6280830a8413a8a4912e61f2a01ec71700021f3403c808880631f3405987d90772229200ac3eb157d003629f80e7074a0102004c4430765000e04986308003000c00687e7002a1fd4000871b05921ea43fc80bd0fde1f741e38a928003000c00687e7027e00543fa800105ce17c441788090ff206a401887fb00121bec024891b0ea9002609f800105ce17dc31b82550be6169c2f885af0bde000c3cb87c10132100c02380f710b2031c09980fd12ce0f9c004803d0b02160c2c585d5009a12b40e484d30931012613a82b9146900c600187e705be145c4f084010ac61d54290897f104d003600187dd001a000c01d400d8896000c00a87f50ff21e5c3e086b5000200c4061800d0092140438d4049878609d440283ff0f5225fc4c4403180061fe44c282750e36000c00a87f900621ea41eb87ee8063000c3fa822b0f2e1f0435a8001006e0ff437d88f50ff61dbc2f885f3105e169c2e3856514620dbc0da815d0baa0cf40cf833b0905005600187f9000600ec0018001002a1f9c09f80650ff615444b581f10e361ce410f82e30be6171c3ee81e705d61ea200ac003073100464188520801b0004322863f0bf219a4018400380220034001807f0fa500360288011001a000c04c813500020b7c05e804901b6040c29f80cf002a01cc201808105ce17c42fb8a19036d0206009874e80e7000403940158a7e120407984db135e02040dc807715ba0052024c003009201fe09a800105ce17c440882f480930144008800d000601fc04380490186036404a81ae810f243c575808680ff01440068a49010101460018051000211443a6407388a21d2a028c05100220034001813500020e4c3ef8073080614fc55f843500fd021e3cf871107fa1f8203fc86b05cd0126008800d000604d4000853f05ce012403f87e50bee2ab420180a280a31f54028800d0a8e079c00880030f421c4c2d187de80ff1e7c03287a680e71f7c03287ec80a3004c0068a490e990046006854900060b7c05e801100a203bc00084510e91014605e82df001a004406e80b68023014400685490006004457583d7074a1e740a0870e80230044028800d05be)))) (q (q (ReplayFast.packedGroup 6 0x863a7874b057e0082019c00b00620034236874905be11b41de80b9017a1a1407180330bb20ea41ac803f10f210c4221803507da274414c847d03b20dc2019c46d017a00fc056403180021f14000803301161f3c386800b001a004c000874704ea292423682d1115e1f2c34482b50f360afc3768031026a259444485f706ee102408a403380021f3c3e2800d00160004386803304a615d433485f30f121a643d580bd007204fc25982e7057a08c404780690f96151c29c8537088a13744484039849a0b7c03887c6806700043a38275149211b43e5868900021f1415f80010f121a643d588af0f3600c4444813f06ee138417385ef0be617dc2f485a70c6e0a2c14480c7026611544758439080a00cc31481d30ba900c6000850f130a0194010c50512f1002e0058021001a00e43ec875100021f342a087f10a861f8c28b80bd00621a2415f883f0be616fc020808b012e1bdc27182bb0079010615f864a8063284437b8531012e0a9c00087cd0a861f8c09f85410fe202f415e82c3058a010457081dd08ca0a5408d802d076600c41db4041854e1eec35680bd0a5e01441f0844307e2094c08d85e30012251431b83bb018e00cc3d240398042003416f80bd056e00e4045809c807b14bc1d383ab00a20eec17b80570f4a0c2c5654039801a00043e680210e2e065401e82b70016150c3f1813f05ce17bc2f885e90b5e010434487d900720a2c14480d5038a0124028852f03f20fcc02280f680a3133414740498886266a01cc0390e2d010615b8195017a07cc02a885f15c21f6423381db052e03ac08d800900ae00c61dd831280431c5c006802100021f3409a86f703620222010c7f700161c5c3c987bb0d5a003401080310ea20104228842880631fdc0ca82e70be220bc01887e300021f3445f86150ded00c617385f1105e112c4bc8ad880431fdc01887e3001a00f43a882bf0d12008400682bf0d121e4c3dd86af0d5a094c2f185750af617cc33482ed046201b4455845c80630034000803d0ea20afc34480310042214c1294021812e0082020c2e70bde17c42f48809105e0a24145825304a2147428d815f092e02141f2809b0ca9002e006800b00021f3428c82a70d120afc20b86f7056e11443a8400b80161f6201ec2bd057e11da00bc2bd057e114c344400b8e2e003404487f700021f3435780bd0016204c00b8135007a1f8c204802f0a421a24337829f0bf2001c57b8744807b10fc0be80528073005c3e6400b832a1f34357823f00161f8c00b80ed005e1a2414f800702d205ac1b08467135a0a5c03d811b005a01740de402f857e18544188744802f0654254400f88120042005c7cd00f201bc0058312801b00e400787170db61bf400b87190e1e14fc09a80010e1a0b7c05e887f077a28bc14088e10e2a089c00687110c0617d42dd802f140e1c4a017c3770c9a2872006c53f083a003400f40178072003c36d86fd0e2e00043868017044e12e40c185f10bea20bc2dd852108121c442a483cf05fe10fc38740178e2e000438680bd0e2a151c517870e801f003c00b804100a200bc01e8049005e1cb40c48748809309d426b804913ea23143968689057e0004113879d157a019201ec04d005f14fc00080bd059a011c3cd87ab0d321e24395803d0e8e025c01787c713fa0da430e403d80020b343cd8275130a00f43e34051801e005c01c8001017a1bb402386ee809314fc13a821113e901060078017008201240098748809b00043e24049817a0264023c3bd11c20da453240418a7e292457587e8802f003c01c87350dee010400b402f8c0617cc2d385f70c6e17d409a8967080e0fe401740418fb201043f186030bea16ec2f888b700021f3425a82370f4a0eec023808b14520ea2023c0490c0617cc2d38046809300043e686030bea16ec11b87a5077602cc3ac402f944a089c06380c1026600cc01780b508720b0c31586290ad617540d081cd09a60812023c1350181010609a80010f9a150c018841d0a5601041518751012e214c0ab404180021f3420e854305be011a00bc0010f9a1fc402087d90a821abc084841515c2249c26c896d09fa111411c400f807201dc00b8049009a014439b800f03121d4a007c6030bea16ec00087cf04ea231400740518812004439387230cfe014438e809708a2094c50c85750be219a4047405188120044000872b04ea231439284b111d1004625c80110c05013637c80c30db90126000804d00a21f3c39b87e5010e09d40244051826a0004028827500e61cac043872e809b1bb436e86f1010e09d408086de802f01dc00b87f31492023200bc0770002005c395873301720ef4396401780ee01fc0408091000202543e586a90f221edc026880707a2005a04aca49013202e41de87490d3a1ebc3c5804c8123123c24887910f6e005e00b87a2810300e400086ed0dea151c247850b077a1bba03fc001012201fc04087cb14161f82040c001017a0b7c04080e100ca02e2040c08111ee268c3e34081862602043e38a650fa50206505861d0f8901fe05e848f06d21f2c53287d680cb01943e3407780721cd437b87f700ee01ce25e813500e501de3fb8735097a00e437b87f100ee1024290866f0cda17e431b8745057a1fac26d853d086a211a00bc4bd08121484334863f0cde15fc09a886d042e089423880170cca) (ReplayFast.packedGroup 6 0x253443380490a8e006c1b4801480371d9400f87ed0fd6003c01680410efa01243f785470fd225e433785f9057e011200ac3d3015209dc0108880801f010401687ef0fd6003c3ef87d500171524004800a801f003c39880410efa1b443b2801f0fda0afc41f85f1105e005430a86f2802b006c016400f80821df436887ef0fd6007c3f6802d002a1f7c3ea80090fd2003c00886f307e6005c2ec401580821df43f787eb007606a401680150626054c3ea401f805a01043f787eb0a7e00fc3ef841d003e1f5201fc0430fde1fac016853f00921f5400483bd0fd2237c01f86f2809309dc41640438fde1fac29f802d056e14ac2948ae9082a124a01fc7eb00821df43f7853f0eca04e401682bf0e622a9417485f10bea22dc2dd82370f420f444428957007500b63e4802d0fd601043be87ef00021b443f6853f04ee011a016c7c900861fac020877d0fde0004368894d0fbe09dc3b282bf0a3600b433787e90bf200fc022c76f0e25010e25280430fda00b425887e8805b01043be87eb0fde0004368894d0fbe09dc2a3802d13b61e82021c7eb00821df43f780010da225343ef82770eca0afc29f8aa113ea149c29483d907e60adc15c87a10e621bcc09c821508921c4c10f82e3012617c2020c04104e21faa00dc0ab0035010602287e900820abc3f682ad0de61f543f787eb0a96239c023887f00861b443e488610f41011602487df008a1b443f5894d0fdd012602286d100820abc3f682ab0e620ab437984090fd6157c01687a10a1e0f4c32087c8808f254c3ea40458fd6010415686f311ce157c02282410f9101164c187130abe1f542d181e70f41010e1e3850e8083059c12f403f880209cc52987a1046a1fa201ac409027229b200dc2b50069005e05580a50f920004368401593461c4c3f7817f0da20f543f484b5002a289c3a680170f92027c4de40158fd21b443be80010f92006c3f68a850be217143b78269002900ee00386d0806b1a9c414403187960ed2016c48d0a2900861af8042802f006c00b8021011215245058a15092200b451e87d5010602ec0908576805b021c2a48a1501160f3414080a7019a278c1008549005a1e0c3bf873d13ba1c0a016c02d0ab611a444d402d84a615d433487ed005a197428d402d80920af415f817d0d1200b429b80590531005e00b80218a9a23dc03787d8802f006c00b80210a921fdc40983cd156900864e689f7079a08841d440178036010402280470076011c0d482bd079a112c3fb87810ea21fc435787930d5a1eec409803f002e00c401a868905ae0554508846300421bda023c1a9057a0f3422585490a661fdc3c087510fe21abc3c986ad0f76204c00b803100be00d439a868905ae241c0aa8a11070e1bdc22d802180ea0fcc0104035927625e4331866f0bd217e403a8105006a0b9a022c041057a011c2a483d7008a1f52024c77d146e1fa2023c7810ea21fc4409806b0e2d01160a983cd07520bdc1918a630fee1d443f884330e2d01061e6854f00820f5c53187d50c3a0c8c1d4404185a6153c1e686af05aa052c1c38461087e1f6200dc3cd083a006c1d3403f8ea21cd408087f0807725d406e401b803600ec2a1841d101a0f341d18305005500ee1e6841d0c0e006c1d183050ac1006e00d85530a861fe200dc41d079a0d0c19f801b101a14ac26782b7054e105c01d843d13c6266c056814901d1006e2ab880d003613041a283cd083a155c1c28459087a10ec3ee403d84ee097c0c680eb068611aa01cc1bf038208fc0cc4035845e08740a1403382720bb2018c0070da900be1de83a2802b088c0c740038272100c0018966801b0094068400b877210fc1d98ac502a6002c4818535101e04841078066801710fc481853505ae128423e8370800f0054006800700160004386802f056e004c37f402f8a7e2ba4294852b098a105434d40158016001c00680150a7e105c01780bd008e00c434480350ddd00c629f8128805f005401780bd008e1d22017c53f04ea065415b89f50742097200ac031000214fc01780330d1213a400a87470dda00d615f8450802b14fc15b8aeb15d214a429584c50ed6104400a4033800214fc01786ed054e11b40a68ae90a561d1c262876b13920af42284031800214fc01782df0f9622a4264848f01720a9c29388d3009a0d5422b8507085e0e3440789c8805f0aec15982570a51001e00b870f0062002c1de80170e32001c344867d05be02f415f80090e2a25e433785f912ca0b9c36d813f0e22297407140098a8e28ba003c0170e32002c01882df017a001c37f82810e1e021c388867b0e0a1c2443f85470e2a197405180af0899001e00b800b00620034387867d017a0ef41fb829f000e076c48980eb05b202ec00440178026005a010c66f0a41005e0058031001a005c01982bd007e1a24010802f0e9209d4524804b118a14b401a82e70bee00f401c403f8016003405e846d0e920b641de81630a6602ec1d940178d661d4c13a8a49010e23143f980170fca1e9c3ed84e1150610d41b489d08067002c018800d00661a24010802f0e9209d4524804b118a14b401a8039057e0b9c2fb803d8c6e1bbc3eb879d0812259a01cc00100c900d652387d4805f021c13a8748804302f41de816301721524010802f04ea0c04541402f8e9600bc36f4021806a0de401040358156)) (q (ReplayFast.packedGroup 5 0x14323800306ae0d6c35788b10d26006c355827f06820cfc031800b0912181c1b8800f149e1aca001c6af000a0084001867d0022191c00a888f000e19d4005801989120022007c9f50796003a005c6af04fe001444786070d56018c02d802700461a3c34a801910ca07040df8aa10c2209240b681950d661a1403e800a800f00140038606802b005434f403b804e008c357827b038208ec0df80050a96209c0cc401d89ce28b43534015800619f4357827b002a152c0048017943e1aba00ac011067e018401480250141004634f80170d6d000e01086af00460014008888f0c0e000c00a867507b200ec00b894d06fe0c5417b801c80771abc002888f002a19d41ec805b0052008c45c86af090e002200ac6af00c6018402d802900460004448830507a20cb41aa83a280070014008888f0052009400182cf00b6018c030800111221abc1de869e8007001400886070d5e018402d8023004a19d401c8003129a09dc069800d15a60562001c0210d561a4c342800313ba1aca001c0050022223c30380210d560d04357853f0a4e10b400a84270c12191c0018610807300cc357403585f60072008c6af0d6e004433a802d00670f2c34f402d8d5e09f451e8023004a034c0068a27029e02c2015c37107962ada008c0110d261a7c3578029004a0f1c1da4011817a1abc35b80210d5600a4002869f0c3a299432386111266194c00886b28037006c35b40218d6e007e01486af003629bc004401d91321a1200dc6af0a8e009c0118005035220e4247801b111e001c33a827f0071006e357848f004e008c13d8244802f013c3574015882210841b64011925e1a12007c53f156d002e2f9866913da00740054009817e00243f5400b946215941b78a3e8013003c020877d0d4e1fbc00487c900021b4413b894d03021f7c37984030272005c3f6800b04c20a7c39880150fd229240088712802b003c020877d00121f2400086d104ee002c130829f0fde25343ef86a7002e1fb40c086f3154a00d2005c0410efa00243e480010da21a9c0078277002a097c14f87310d4e01043be800f0fde00243e480010da2005c3f6894d0fbe0604379840304ee011c2a387e9154a002a00ac25b0029005e13b82a301960056400803c801300243ea4011897a087c436400b897201043be85210cde17e4007801100660e5c3684009801600243f6400b801e1fbc151853f0a562ba4294841500550026020877d001e1fbc00a86d100161f7c09f803b00121fa411584b10036005c379840910d9006e3f7800f002a00243f484b1077a2ad200ac277015225340c0817904c6176443c846a801f1fac3f7802d001e) (q (ReplayFast.packedGroup 4 0xc31386af001209dc009889a802b1abc01480250061002600280030c4e1abc4a9860a800700142ff860b002a001402d806300c2224435780030612005c2fd801d0012228200ec0050022191c2d186090002223c329889b055a0bec01b837706421814494824a802f1abc1e38016802b0014305805b00c601844488001111e17fc00886af000600a4011827111360c2432985fb078e00541a9401780221abc001805b0052008c2898015865a12341c84009925a0022007c92b00110036516800880070044001835706b61abc0148023001a1a4c19683c70d3d0036001835b06ba1abc031806100b6003400a8890801b003400286470006129435780010d1a003c355801b098e132c33e81970d661a040bf86530802168c34288e30c1209c40458994801f000c0028647001a003c35984cd0d021abc000868d0aaa093c33e827b143e0022007c4a5149900363578675006619d40028647001e19f400b8611003a1a4c006802d0d6d0076001835706b61abc014802307b20cb2006c005111e181c33a8003094a1abc00f86ab007208ac1988609006a09dc569800c802f000c1ad835d0d5e0056017869e801f1abc031806100b6003c448835f0011003e357801b0682018c0148027003a003c357801b04fe0d0419f80630a9600b400b802a801f) (ReplayFast.packedGroup 2 0xf0002006c0d480050022191c35780630052009c00c800d0942139c01d888f0016001c3134001800a000430586af005200941de83b480030014031806100b6224400180090c1600144478001002a189a004c6af000a152c3034003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1191667 : (runProg 6 (evenMask 217) (s1191667,get4 s1191667 0) p1191667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h113
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R u59 (R u57 (R u27 Z3003 27) 57) 59)
  have u63 := (R u59 (R u57 (R u27 Z3012 27) 57) 59)
  have u51 := (R u59 (R u57 (R u27 Z3014 27) 57) 59)
  have u43 := (R u59 (R u57 (R u27 Z3015 27) 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s1191667 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1146 7),Z2341,Z3651⟩,⟨(R u71 Z370 71),(R Z1441 u91 91),Z2678,Z3902⟩,⟨Z704,Z1730,Z2910,Z3983⟩,⟨Z878,Z2051,Z3351,(R Z4076 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1194,Z2369,Z3712⟩,⟨Z459,Z1532,(R u113 (R u101 Z2738 101) 113),Z3925⟩,⟨(R u71 Z748 71),(R (R Z1844 u44 44) u52 52),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4002⟩,⟨(R u27 Z928 27),Z2156,Z3434,(R Z4109 u51 51)⟩⟩,⟨⟨Z186,Z1222,Z2418,Z3780⟩,⟨(R (R Z569 u28 28) u44 44),Z1556,Z2781,Z3944⟩,⟨Z778,(R u101 Z1892 101),Z3292,Z4022⟩,⟨Z1021,Z2254,Z3486,(R Z4130 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1337 u89 89) u122 122),Z2486,Z3868⟩,⟨(R Z625 u5 5),Z1614,Z2850,Z3964⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1941 101),Z3309,(R Z4057 u43 43)⟩,⟨Z1067,Z2276,Z3568,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1171 71),Z2345,Z3656⟩,⟨(R (R Z410 u25 25) u41 41),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2682,Z3908⟩,⟨(R u7 Z713 7),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3098,Z3988⟩,⟨(R u50 Z882 50),Z2056,Z3372,Z4085⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1199,Z2373,Z3752⟩,⟨Z482,Z1536,Z2755,Z3931⟩,⟨Z759,Z1852,(R (R Z3206 u122 122) u125 125),Z4007⟩,⟨Z970,(R (R Z2167 u105 105) u122 122),Z3443,(R Z4113 u63 63)⟩⟩,⟨⟨Z264,Z1232,Z2432,Z3806⟩,⟨Z575,(R u27 Z1565 27),Z2794,Z3949⟩,⟨Z791,(R u37 Z1909 37),Z3296,(R Z4026 u43 43)⟩,⟨Z1027,Z2258,Z3512,(R Z4135 u51 51)⟩⟩,⟨⟨Z334,(R u59 (R u27 Z1359 27) 59),(R u121 (R u113 Z2532 113) 121),Z3876⟩,⟨(R (R Z646 u69 69) u73 73),(R (R Z1630 u30 30) u64 64),Z2859,Z3969⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 (R u7 Z1974 7) 37),Z3319,(R Z4062 u60 60)⟩,⟨Z1092,(R (R Z2299 u41 41) u61 61),Z3589,(R Z4158 u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1177,Z2358,Z3663⟩,⟨Z446,(R (R Z1495 u89 89) u125 125),Z2693,Z3915⟩,⟨(R u7 Z723 7),(R Z1813 u97 97),(R (R Z3102 u122 122) u123 123),Z3992⟩,⟨Z892,Z2061,Z3384,Z4095⟩⟩,⟨⟨Z158,Z1205,Z2379,Z3759⟩,⟨(R (R Z491 u66 66) u73 73),Z1541,(R u50 Z2764 50),Z3935⟩,⟨Z768,Z1868,Z3245,(R Z4012 u51 51)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2218 u105 105),Z3454,Z4118⟩⟩,⟨⟨Z288,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z2459 u64 64),Z3827⟩,⟨Z596,Z1583,Z2806,(R Z3955 u51 51)⟩,⟨Z798,(R u37 Z1913 37),Z3301,(R Z4031 u60 60)⟩,⟨Z1036,Z2263,Z3528,(R Z4139 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z1433,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3881⟩,⟨Z659,Z1653,(R (R Z2884 u52 52) u64 64),Z3973⟩,⟨Z866,(R u101 (R u71 Z2000 71) 101),Z3328,Z4067⟩,⟨(R Z1102 u30 30),(R (R Z2325 u105 105) u125 125),Z3615,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z1187,Z2365,Z3690⟩,⟨Z453,(R (R Z1499 u89 89) u125 125),(R (R Z2722 u49 49) u61 61),Z3921⟩,⟨(R u71 Z739 71),Z1831,(R (R (R Z3179 u58 58) u61 61) u64 64),Z3997⟩,⟨(R (R Z915 u66 66) u114 114),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3395,Z4103⟩⟩,⟨⟨Z162,Z1215,(R (R Z2408 u43 43) u63 63),Z3763⟩,⟨Z526,Z1545,Z2768,Z3939⟩,⟨Z774,(R u37 Z1875 37),(R (R Z3260 u123 123) u125 125),(R Z4016 u63 63)⟩,⟨Z1001,Z2250,Z3469,Z4125⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2482,Z3831⟩,⟨Z605,Z1595,Z2834,(R Z3959 u63 63)⟩,⟨Z808,(R u101 Z1936 101),Z3305,Z4051⟩,⟨Z1051,Z2269,Z3545,(R (R Z4144 u43 43) u60 60)⟩⟩,⟨⟨Z360,Z1437,(R u113 Z2621 113),Z3898⟩,⟨Z679,(R u50 Z1724 50),Z2897,Z3978⟩,⟨(R u50 Z873 50),Z2029,Z3335,(R Z4071 u43 43)⟩,⟨Z1127,Z2333,Z3619,(R (R Z4166 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1149 7),Z2342,Z3652⟩,⟨Z386,(R Z1445 u91 91),Z2679,Z3903⟩,⟨Z705,Z1734,Z2911,Z3984⟩,⟨(R u50 Z879 50),Z2053,Z3352,Z4077⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1195,Z2370,Z3713⟩,⟨Z460,Z1533,(R u101 Z2742 101),Z3926⟩,⟨(R u71 Z749 71),Z1847,Z3199,Z4003⟩,⟨Z950,(R (R Z2164 u105 105) u122 122),Z3436,Z4110⟩⟩,⟨⟨Z187,Z1224,Z2420,Z3782⟩,⟨(R (R Z570 u28 28) u44 44),(R u27 Z1558 27),Z2783,Z3945⟩,⟨Z780,(R u101 Z1901 101),Z3293,Z4023⟩,⟨Z1022,Z2255,Z3508,(R Z4131 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1338 u89 89) u122 122),Z2487,Z3873⟩,⟨Z628,(R (R Z1627 u28 28) u30 30),Z2853,Z3965⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1962 7) 37),Z3314,Z4058⟩,⟨(R Z1072 u69 69),(R u37 Z2278 37),Z3569,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1172 71),Z2346,Z3658⟩,⟨Z440,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2683,Z3909⟩,⟨(R u7 Z716 7),Z1765,(R (R Z3099 u122 122) u123 123),Z3989⟩,⟨(R u50 Z883 50),Z2057,Z3373,(R Z4087 u43 43)⟩⟩,⟨⟨Z141,Z1200,Z2374,Z3753⟩,⟨Z485,Z1537,(R u50 Z2758 50),Z3932⟩,⟨Z761,Z1865,(R (R Z3207 u122 122) u125 125),Z4008⟩,⟨Z973,(R (R Z2168 u105 105) u122 122),Z3446,Z4114⟩⟩,⟨⟨(R Z269 u5 5),Z1233,Z2435,Z3820⟩,⟨Z578,(R Z1577 u63 63),Z2795,Z3951⟩,⟨Z794,(R u37 Z1910 37),Z3297,Z4027⟩,⟨Z1028,Z2259,Z3515,Z4136⟩⟩,⟨⟨(R u7 Z335 7),(R u59 (R u27 Z1360 27) 59),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3877⟩,⟨(R (R Z647 u69 69) u73 73),(R (R Z1631 u28 28) u64 64),(R (R Z2880 u52 52) u64 64),Z3970⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 (R u71 Z1988 71) 101),Z3321,Z4063⟩,⟨(R Z1098 u30 30),(R u101 Z2304 101),Z3610,(R (R Z4159 u51 51) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,Z2359,Z3665⟩,⟨Z450,(R (R Z1496 u89 89) u125 125),(R Z2696 u114 114),Z3916⟩,⟨(R u7 Z725 7),(R Z1814 u97 97),(R Z3103 u123 123),(R Z3994 u51 51)⟩,⟨Z895,Z2117,Z3385,(R Z4097 u60 60)⟩⟩,⟨⟨Z159,Z1209,Z2380,Z3760⟩,⟨Z493,Z1542,(R u50 Z2765 50),Z3936⟩,⟨Z769,Z1869,Z3247,Z4013⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2219 u105 105) u123 123),Z3456,(R Z4122 u51 51)⟩⟩,⟨⟨Z293,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3828⟩,⟨Z597,Z1588,Z2810,Z3956⟩,⟨Z799,(R u101 Z1932 101),Z3302,Z4032⟩,⟨Z1038,Z2265,Z3531,(R Z4140 u43 43)⟩⟩,⟨⟨(R u7 Z341 7),Z1434,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3895⟩,⟨Z661,(R u37 (R u1 Z1666 1) 37),(R (R Z2885 u52 52) u64 64),(R Z3975 u51 51)⟩,⟨(R u50 Z868 50),Z2011,Z3331,Z4068⟩,⟨Z1123,Z2329,Z3616,Z4163⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1189,Z2366,Z3696⟩,⟨Z454,Z1528,(R u101 Z2729 101),Z3922⟩,⟨(R u71 Z742 71),(R (R Z1839 u44 44) u52 52),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R Z3998 u63 63)⟩,⟨Z917,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3401,Z4105⟩⟩,⟨⟨Z163,Z1219,Z2409,Z3764⟩,⟨(R (R Z540 u73 73) u91 91),Z1546,(R u50 Z2770 50),Z3940⟩,⟨Z775,(R u37 Z1876 37),(R Z3262 u123 123),Z4018⟩,⟨Z1010,Z2251,Z3477,(R Z4126 u60 60)⟩⟩,⟨⟨(R u71 Z319 71),Z1331,Z2483,Z3854⟩,⟨Z609,(R Z1600 u91 91),Z2837,Z3960⟩,⟨Z811,(R u101 Z1937 101),Z3306,Z4053⟩,⟨Z1054,Z2271,Z3563,(R Z4145 u43 43)⟩⟩,⟨⟨(R u71 Z361 71),Z1438,Z2626,Z3899⟩,⟨Z685,(R u50 Z1726 50),Z2906,(R Z3979 u63 63)⟩,⟨Z875,Z2031,Z3337,Z4072⟩,⟨(R u7 Z1132 7),Z2335,Z3620,(R Z4167 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1151,Z2343,Z3653⟩,⟨(R u1 Z392 1),Z1447,Z2680,Z3904⟩,⟨(R u7 Z707 7),Z1749,Z3095,Z3985⟩,⟨(R u50 Z880 50),Z2054,Z3353,(R Z4078 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1196,Z2371,Z3715⟩,⟨Z478,Z1534,Z2753,(R Z3929 u51 51)⟩,⟨(R u71 Z751 71),Z1849,Z3204,Z4005⟩,⟨(R Z964 u91 91),(R Z2165 u105 105),Z3437,(R Z4111 u60 60)⟩⟩,⟨⟨Z247,Z1226,Z2427,Z3783⟩,⟨(R (R Z571 u28 28) u44 44),(R u27 Z1559 27),Z2788,Z3946⟩,⟨Z787,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3294,Z4024⟩,⟨Z1023,Z2256,Z3509,(R Z4132 u43 43)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1339 u89 89) u122 122),(R u121 (R u113 Z2525 113) 121),Z3874⟩,⟨Z629,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2855,Z3966⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1971 7) 37),Z3316,(R Z4060 u51 51)⟩,⟨Z1076,(R u37 Z2285 37),Z3570,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1174 71),Z2348,Z3660⟩,⟨Z443,Z1476,Z2690,Z3910⟩,⟨(R u7 Z719 7),(R (R Z1791 u43 43) u51 51),(R (R Z3100 u122 122) u123 123),Z3990⟩,⟨(R u50 Z884 50),Z2059,Z3380,Z4089⟩⟩,⟨⟨Z155,Z1201,Z2375,Z3754⟩,⟨(R (R Z487 u66 66) u73 73),Z1538,(R u50 Z2760 50),(R Z3933 u60 60)⟩,⟨Z764,Z1866,(R Z3208 u125 125),(R Z4009 u43 43)⟩,⟨Z982,Z2201,Z3449,Z4115⟩⟩,⟨⟨(R Z270 u5 5),Z1288,(R Z2457 u44 44),Z3823⟩,⟨Z584,Z1581,Z2799,(R Z3952 u43 43)⟩,⟨Z795,(R u37 Z1911 37),Z3298,(R Z4029 u51 51)⟩,⟨Z1030,Z2260,Z3519,(R Z4137 u60 60)⟩⟩,⟨⟨(R u7 Z337 7),(R u59 (R u27 Z1361 27) 59),(R u50 Z2560 50),Z3878⟩,⟨Z652,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2881 u52 52) u64 64),Z3971⟩,⟨Z864,(R u101 (R u71 Z1997 71) 101),Z3322,(R Z4064 u63 63)⟩,⟨(R Z1100 u30 30),(R u101 Z2311 101),Z3613,(R Z4160 u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1183,Z2361,Z3670⟩,⟨Z451,(R Z1497 u125 125),Z2700,Z3919⟩,⟨Z728,(R Z1817 u97 97),(R Z3104 u122 122),Z3995⟩,⟨Z901,Z2135,Z3386,Z4099⟩⟩,⟨⟨Z160,Z1210,Z2382,Z3761⟩,⟨(R u27 Z496 27),Z1543,(R u50 Z2766 50),(R Z3937 u63 63)⟩,⟨Z770,Z1870,(R (R Z3258 u123 123) u125 125),(R Z4014 u60 60)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2220 u105 105) u123 123),Z3458,(R Z4123 u51 51)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3829⟩,⟨Z599,Z1589,(R (R Z2831 u51 51) u63 63),(R Z3957 u60 60)⟩,⟨Z802,(R u101 Z1933 101),Z3303,(R Z4033 u63 63)⟩,⟨(R Z1046 u5 5),Z2266,Z3534,(R (R Z4142 u43 43) u51 51)⟩⟩,⟨⟨(R u7 Z342 7),Z1435,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3896⟩,⟨(R Z675 u30 30),(R u37 (R u1 Z1672 1) 37),Z2886,Z3976⟩,⟨Z869,Z2025,Z3333,Z4069⟩,⟨Z1124,Z2330,Z3617,(R Z4164 u63 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1191,Z2367,Z3708⟩,⟨Z455,Z1529,(R u113 (R u101 Z2732 101) 113),(R Z3923 u43 43)⟩,⟨(R u71 Z745 71),(R (R Z1842 u44 44) u52 52),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z3999⟩,⟨(R u27 Z919 27),(R (R Z2142 u41 41) u58 58),Z3432,(R Z4106 u43 43)⟩⟩,⟨⟨Z164,Z1220,Z2411,Z3776⟩,⟨Z546,Z1553,(R u50 Z2771 50),Z3941⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),(R (R Z3263 u123 123) u125 125),Z4019⟩,⟨Z1019,Z2252,Z3479,(R Z4127 u60 60)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1335 u89 89),Z2484,Z3861⟩,⟨(R Z620 u5 5),(R Z1604 u91 91),Z2841,Z3961⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z3307,Z4054⟩,⟨Z1058,Z2272,Z3564,(R (R Z4146 u43 43) u63 63)⟩⟩,⟨⟨(R u71 Z367 71),Z1439,(R u113 Z2632 113),Z3900⟩,⟨Z701,Z1727,Z2907,Z3980⟩,⟨Z876,Z2034,Z3338,(R Z4074 u51 51)⟩,⟨(R u7 Z1137 7),Z2336,Z3635,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u71 Z1163 71),Z2344,Z3654⟩,⟨(R u1 Z398 1),Z1461,Z2681,Z3907⟩,⟨(R u7 Z710 7),(R (R (R Z1761 u66 66) u97 97) u114 114),Z3097,Z3987⟩,⟨Z881,Z2055,Z3359,Z4079⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1197,Z2372,Z3739⟩,⟨Z479,Z1535,(R u50 Z2754 50),(R Z3930 u51 51)⟩,⟨Z758,Z1850,(R (R Z3205 u122 122) u125 125),Z4006⟩,⟨(R Z969 u91 91),(R (R Z2166 u105 105) u122 122),Z3439,Z4112⟩⟩,⟨⟨Z261,Z1227,Z2430,Z3801⟩,⟨(R (R Z572 u28 28) u44 44),(R u27 Z1564 27),Z2793,Z3948⟩,⟨Z788,Z1905,Z3295,Z4025⟩,⟨Z1025,Z2257,Z3510,Z4133⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u27 Z1358 27),(R u121 (R u113 Z2529 113) 121),Z3875⟩,⟨Z635,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2856,Z3968⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 (R u7 Z1973 7) 37),Z3318,Z4061⟩,⟨Z1079,(R u37 Z2291 37),Z3572,(R Z4152 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u71 Z1175 71),Z2356,Z3661⟩,⟨Z444,(R Z1494 u89 89),Z2691,Z3913⟩,⟨(R u7 Z722 7),Z1799,(R (R Z3101 u122 122) u123 123),(R Z3991 u43 43)⟩,⟨Z891,Z2060,Z3382,(R Z4093 u51 51)⟩⟩,⟨⟨Z156,Z1202,Z2377,Z3757⟩,⟨(R (R Z490 u66 66) u73 73),Z1539,Z2762,(R Z3934 u60 60)⟩,⟨Z765,Z1867,(R (R Z3209 u122 122) u125 125),Z4010⟩,⟨(R Z991 u28 28),(R (R Z2217 u105 105) u123 123),Z3452,(R Z4116 u43 43)⟩⟩,⟨⟨Z287,(R (R (R Z1309 u25 25) u28 28) u30 30),(R (R Z2458 u44 44) u64 64),Z3825⟩,⟨Z586,Z1582,(R Z2802 u114 114),Z3953⟩,⟨Z796,(R u37 Z1912 37),Z3300,Z4030⟩,⟨Z1032,Z2261,Z3527,Z4138⟩⟩,⟨⟨(R u7 Z339 7),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3879⟩,⟨Z654,Z1633,(R Z2883 u64 64),(R Z3972 u43 43)⟩,⟨Z865,(R u101 (R u71 Z1999 71) 101),Z3327,Z4065⟩,⟨(R Z1101 u30 30),(R u101 Z2317 101),Z3614,(R (R Z4161 u51 51) u63 63)⟩⟩⟩,⟨⟨⟨Z61,Z1184,Z2362,Z3689⟩,⟨Z452,(R (R Z1498 u89 89) u125 125),(R u37 Z2710 37),Z3920⟩,⟨(R u71 Z733 71),Z1818,Z3158,(R Z3996 u60 60)⟩,⟨(R (R Z913 u66 66) u114 114),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3390,(R Z4101 u63 63)⟩⟩,⟨⟨Z161,Z1212,(R (R Z2407 u43 43) u63 63),Z3762⟩,⟨(R u27 Z499 27),Z1544,Z2767,(R Z3938 u63 63)⟩,⟨Z771,(R u37 Z1874 37),(R (R Z3259 u123 123) u125 125),Z4015⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2222 u105 105) u123 123),Z3463,Z4124⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1313 u25 25) u30 30) u58 58),Z2472,Z3830⟩,⟨Z602,Z1594,(R (R Z2832 u51 51) u63 63),Z3958⟩,⟨Z804,(R u101 Z1934 101),Z3304,Z4050⟩,⟨(R Z1047 u5 5),Z2268,Z3540,(R Z4143 u43 43)⟩⟩,⟨⟨(R u7 Z344 7),Z1436,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3897⟩,⟨(R Z678 u30 30),Z1712,Z2888,(R Z3977 u60 60)⟩,⟨(R u50 Z871 50),Z2028,Z3334,Z4070⟩,⟨Z1126,Z2332,Z3618,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1193,Z2368,Z3710⟩,⟨Z456,Z1531,(R u101 Z2736 101),(R Z3924 u43 43)⟩,⟨(R u71 Z746 71),(R (R Z1843 u44 44) u52 52),(R (R (R Z3183 u30 30) u58 58) u61 61),Z4001⟩,⟨(R u27 Z922 27),(R (R Z2143 u44 44) u58 58),Z3433,Z4107⟩⟩,⟨⟨Z185,Z1221,Z2414,Z3778⟩,⟨Z557,(R u27 Z1554 27),Z2773,Z3942⟩,⟨Z777,(R u101 Z1891 101),Z3291,Z4020⟩,⟨Z1020,Z2253,Z3481,Z4128⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1336 u89 89) u122 122),Z2485,Z3866⟩,⟨(R Z621 u5 5),Z1606,Z2843,Z3962⟩,⟨(R u1 Z817 1),(R u101 Z1940 101),Z3308,Z4056⟩,⟨Z1060,Z2273,Z3566,(R Z4148 u51 51)⟩⟩,⟨⟨(R u71 Z368 71),Z1440,(R Z2645 u123 123),Z3901⟩,⟨Z702,(R u50 Z1728 50),Z2909,Z3981⟩,⟨(R u50 Z877 50),Z2048,Z3339,Z4075⟩,⟨(R u7 Z1141 7),Z2340,Z3645,(R u7 Z1141 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1191667 ok1191667)
