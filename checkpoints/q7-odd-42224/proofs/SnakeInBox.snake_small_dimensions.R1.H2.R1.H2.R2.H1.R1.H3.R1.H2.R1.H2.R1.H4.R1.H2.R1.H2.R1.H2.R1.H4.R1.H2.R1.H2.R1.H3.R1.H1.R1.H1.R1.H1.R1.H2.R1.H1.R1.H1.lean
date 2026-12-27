import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2462515 : Store4 := (node (node (node (node (node (lf 286739) (lf 1564735) (lf 17248886969) (lf 286739)) (node (lf 50031738740763) (lf 15906513101) (lf 3326211) (lf 50031738740763)) (node (lf 95119098552453) (lf 139103322218653) (lf 3359067) (lf 95119098552453)) (node (lf 97318390276241) (lf 15638257833) (lf 116561118134336) (lf 97318390276241))) (node (node (lf 2751537157) (lf 1441187619047604256) (lf 17114816731) (lf 2751537157)) (node (lf 8117414157133615939724) (lf 14698586323) (lf 3408153) (lf 8117414157133615939724)) (node (lf 26940786663433) (lf 6510338141) (lf 3482023) (lf 26940786663433)) (node (lf 169328347856932) (lf 9224444023324234498218) (lf 125359358771296) (lf 169328347856932))) (node (node (lf 1140957193) (lf 112713432342661) (lf 1153060609606910140) (lf 1140957193)) (node (lf 53330676293649) (lf 696393) (lf 3391789) (lf 53330676293649)) (node (lf 1053944579064422562) (lf 15772442787) (lf 3539327) (lf 1053944579064422562)) (node (lf 1515701) (lf 139104127393965) (lf 1515701) (lf 1515701))) (node (node (lf 3556941829) (lf 1044949476249747652) (lf 17249067261) (lf 3556941829)) (node (lf 55528088969251) (lf 68725718605909) (lf 3473729) (lf 55528088969251)) (node (lf 11745452199) (lf 108203214782563847118798918) (lf 125355600674856) (lf 11745452199)) (node (lf 139101174472891) (lf 974947) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 872488965) (lf 69823350956079) (lf 1900728) (lf 872488965)) (node (lf 14631010459) (lf 15906611405) (lf 3514795) (lf 14631010459)) (node (lf 125906229502117) (lf 139103053652125) (lf 3342687) (lf 125906229502117)) (node (lf 3959857203) (lf 1049465172316979368) (lf 123158724870216) (lf 3959857203))) (node (node (lf 92918464454789) (lf 1441187619047604256) (lf 9372081034554964132026) (lf 92918464454789)) (node (lf 4228112411) (lf 12544200348022960848916) (lf 3195163) (lf 4228112411)) (node (lf 10920940892388331913224) (lf 141302345474257) (lf 3449251) (lf 10920940892388331913224)) (node (lf 103916265447589) (lf 68726792429645) (lf 126459138850916) (lf 103916265447589))) (node (node (lf 14026940553) (lf 117111747289221) (lf 2089087) (lf 14026940553)) (node (lf 123158188531868) (lf 6241869907) (lf 3375413) (lf 123158188531868)) (node (lf 6936768500368374268044) (lf 13134568226422340206628) (lf 109961632350236) (lf 6936768500368374268044)) (node (lf 12416622761) (lf 1957999) (lf 12416622761) (lf 12416622761))) (node (node (lf 99516339626117) (lf 876621) (lf 17249067201) (lf 99516339626117)) (node (lf 55528357437477) (lf 68725987057693) (lf 3227973) (lf 55528357437477)) (node (lf 16040452263) (lf 131407277777095) (lf 116559775957036) (lf 16040452263)) (node (lf 103916399599773) (lf 1007667) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 4630814725) (lf 12953575611) (lf 8389615707) (lf 4630814725)) (node (lf 10478164982626875768844) (lf 123709085556937) (lf 3244301) (lf 10478164982626875768844)) (node (lf 56628003282983) (lf 9298167940976408625308) (lf 3424613) (lf 56628003282983)) (node (lf 1482931) (lf 16040960235) (lf 138551887888456) (lf 1482931))) (node (node (lf 9887797121271134789636) (lf 9445602264933595545776) (lf 208915598884956) (lf 9887797121271134789636)) (node (lf 35736342749213) (lf 120960574963908) (lf 3522845) (lf 35736342749213)) (node (lf 58827831877675) (lf 1153045214430625952) (lf 3391869) (lf 58827831877675)) (node (lf 828761849185206420) (lf 13429720636300764741676) (lf 1884262) (lf 828761849185206420))) (node (node (lf 7674638256168252833928) (lf 1026937276964839556) (lf 14093884496544902529086) (lf 7674638256168252833928)) (node (lf 11476967587) (lf 14967087323) (lf 3506485) (lf 11476967587)) (node (lf 8707709974640019669132) (lf 128108474425541) (lf 126454307012636) (lf 8707709974640019669132)) (node (lf 11585104749883086422042) (lf 1648386740300103726) (lf 11585104749883086422042) (lf 11585104749883086422042))) (node (node (lf 98966516703364) (lf 1925339) (lf 17248821441) (lf 98966516703364)) (node (lf 55528894341157) (lf 123709890978005) (lf 3244363) (lf 55528894341157)) (node (lf 35737416622125) (lf 1071984270166769830) (lf 109963242962996) (lf 35737416622125)) (node (lf 106115557138589) (lf 2056419) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 13221601413) (lf 17114325179) (lf 16980599019) (lf 13221601413)) (node (lf 121506840682637) (lf 6107603027) (lf 3260687) (lf 121506840682637)) (node (lf 15503515811) (lf 140202833862875) (lf 3309933) (lf 15503515811)) (node (lf 1466531) (lf 16040943843) (lf 126458065109076) (lf 1466531))) (node (node (lf 148437157003280) (lf 55531042086981) (lf 141304224653533) (lf 148437157003280)) (node (lf 35736342732817) (lf 120960574849172) (lf 3522857) (lf 35736342732817)) (node (lf 102815948431523) (lf 15504023779) (lf 3539325) (lf 102815948431523)) (node (lf 1515687) (lf 139104127639725) (lf 1515687) (lf 1515687))) (node (node (lf 3556941843) (lf 15436677319) (lf 1153061709118554334) (lf 3556941843)) (node (lf 15235113123) (lf 16846151899) (lf 3350935) (lf 15235113123)) (node (lf 7449468971) (lf 1044961022799544484) (lf 98967321215016) (lf 7449468971)) (node (lf 9224227824150620029082) (lf 131407344877742) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 153933775536136) (lf 7315497029) (lf 3195139) (lf 153933775536136)) (node (lf 99517145063587) (lf 123709890928845) (lf 3211601) (lf 99517145063587)) (node (lf 35737416572945) (lf 57731139051561) (lf 126455917625396) (lf 35737416572945)) (node (lf 139101174472861) (lf 1728691) (lf 139101174472861) (lf 139101174472861))))) (node (node (node (node (lf 141839281831940) (lf 35738356244527) (lf 2097384) (lf 141839281831940)) (node (lf 10404224882845128286226) (lf 14832738501) (lf 3350935) (lf 10404224882845128286226)) (node (lf 99517145063557) (lf 139103053717709) (lf 3277149) (lf 99517145063557)) (node (lf 106114751766673) (lf 15638241481) (lf 125357211287616) (lf 106114751766673))) (node (node (lf 2751602697) (lf 175926223028272) (lf 17114816699) (lf 2751602697)) (node (lf 8117414157133615890572) (lf 1794259) (lf 3424537) (lf 8117414157133615890572)) (node (lf 26940786647049) (lf 53332690051153) (lf 3359091) (lf 26940786647049)) (node (lf 169328347856916) (lf 1941613) (lf 126458870415456) (lf 169328347856916))) (node (node (lf 3288473613) (lf 125908377215173) (lf 1153060609606779068) (lf 3288473613)) (node (lf 106113677893777) (lf 794697) (lf 3457325) (lf 106113677893777)) (node (lf 11068532859376786292772) (lf 1053968771944571042) (lf 92369446043676) (lf 11068532859376786292772)) (node (lf 1581241) (lf 1135037413930598604) (lf 1581241) (lf 1581241))) (node (node (lf 5704687637) (lf 936859236700815496) (lf 141304359002337) (lf 5704687637)) (node (lf 29140078338083) (lf 68725718605853) (lf 3522881) (lf 29140078338083)) (node (lf 12819226795) (lf 108203214782563847118798886) (lf 1376296) (lf 12819226795)) (node (lf 103916399665325) (lf 974931) (lf 103916399665325) (lf 103916399665325)))) (node (node (node (lf 4630585349) (lf 69823350956063) (lf 2056315) (lf 4630585349)) (node (lf 14631256219) (lf 14832738445) (lf 3547567) (lf 14631256219)) (node (lf 125905692565637) (lf 9298167940976811344028) (lf 3490145) (lf 125905692565637)) (node (lf 3557187619) (lf 1925227) (lf 125357748158536) (lf 3557187619))) (node (node (lf 92368641532036) (lf 175926222913568) (lf 2072701) (lf 92368641532036)) (node (lf 6375596059) (lf 121510330785989) (lf 3326235) (lf 6375596059)) (node (lf 6789194545579406164104) (lf 1153045214564942032) (lf 3187075) (lf 6789194545579406164104)) (node (lf 103916265447573) (lf 68726792429613) (lf 1867876) (lf 103916265447573))) (node (node (lf 11879587985) (lf 125908377182341) (lf 69826975096895) (lf 11879587985)) (node (lf 123158188531856) (lf 6241869851) (lf 3391797) (lf 123158188531856)) (node (lf 8707709976289488486564) (lf 13134550210374361710628) (lf 116558702215196) (lf 8707709976289488486564)) (node (lf 12953526441) (lf 69826438324327) (lf 12953526441) (lf 12953526441))) (node (node (lf 117108525670533) (lf 181426532859980) (lf 141304358772929) (lf 117108525670533)) (node (lf 29139809902597) (lf 68725718556749) (lf 3342663) (lf 29139809902597)) (node (lf 8781505959783715651750) (lf 1071984270166999238) (lf 123156845821996) (lf 8781505959783715651750)) (node (lf 139100906021037) (lf 811059) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 10000343173) (lf 106115691405487) (lf 8389615675) (lf 10000343173)) (node (lf 88521223397517) (lf 123709085524113) (lf 3162383) (lf 88521223397517)) (node (lf 11342766243) (lf 1826911) (lf 3457381) (lf 11342766243)) (node (lf 12550840499) (lf 15906726115) (lf 139651399532616) (lf 12550840499))) (node (node (lf 95118293082253) (lf 9445602264933595545760) (lf 1711436586065690716) (lf 95118293082253)) (node (lf 4362346527) (lf 120960574963860) (lf 3178789) (lf 4362346527)) (node (lf 10994736874783114616866) (lf 6913040483) (lf 3416479) (lf 10994736874783114616866)) (node (lf 846776247694688404) (lf 13429788191944845393964) (lf 138553901154406) (lf 846776247694688404))) (node (node (lf 3422773267) (lf 1630279) (lf 14093884496544902398014) (lf 3422773267)) (node (lf 15235063971) (lf 14832853203) (lf 3522869) (lf 15235063971)) (node (lf 8707709976289488437388) (lf 130307766132933) (lf 1277980) (lf 8707709976289488437388)) (node (lf 138001528610971) (lf 140203773485287) (lf 138001528610971) (lf 138001528610971))) (node (node (lf 116558702747780) (lf 15705260236) (lf 1157564759124213952) (lf 116558702747780)) (node (lf 55528894275589) (lf 139103053766869) (lf 3260747) (lf 55528894275589)) (node (lf 35737416622121) (lf 1908841) (lf 116560312827956) (lf 35737416622121)) (node (lf 139101174472885) (lf 2056403) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 11074183301) (lf 17114325167) (lf 16980599003) (lf 11074183301)) (node (lf 121508719763613) (lf 5704933395) (lf 3293455) (lf 121508719763613)) (node (lf 1035923583082487970) (lf 17114603743) (lf 3342701) (lf 1035923583082487970)) (node (lf 12550824099) (lf 16846282987) (lf 1736788) (lf 12550824099))) (node (node (lf 1433745) (lf 55531042021381) (lf 141304224653501) (lf 1433745)) (node (lf 53330676293661) (lf 14899888326) (lf 3244331) (lf 53330676293661)) (node (lf 129204227498147) (lf 15772459235) (lf 3359103) (lf 129204227498147)) (node (lf 1466535) (lf 139104127590605) (lf 1466535) (lf 1466535))) (node (node (lf 29139004465171) (lf 1646665) (lf 1153061709118554302) (lf 29139004465171)) (node (lf 8338730055520019054755) (lf 14967070875) (lf 3375425) (lf 8338730055520019054755)) (node (lf 11879702695) (lf 1062975421309026468) (lf 109962437656616) (lf 11879702695)) (node (lf 9224227824150619963546) (lf 139654017663150) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 32437673631771) (lf 5167947789) (lf 3227907) (lf 32437673631771)) (node (lf 99517413499043) (lf 139103322218709) (lf 3227987) (lf 99517413499043)) (node (lf 11215841098488869093392) (lf 15638257893) (lf 1474612) (lf 11215841098488869093392)) (node (lf 103915996946589) (lf 137454121795762) (lf 103915996946589) (lf 103915996946589))))) (node (node (node (node (lf 1335429) (lf 35738356244511) (lf 17181769912) (lf 1335429)) (node (lf 10404368998033204142098) (lf 15906480325) (lf 3449251) (lf 10404368998033204142098)) (node (lf 125906229469349) (lf 121510330736797) (lf 3244383) (lf 125906229469349)) (node (lf 864788446912512144) (lf 15638241449) (lf 1572928) (lf 864788446912512144))) (node (node (lf 4899086345) (lf 175926223028256) (lf 16846250171) (lf 4899086345)) (node (lf 4228128799) (lf 1744981) (lf 3490073) (lf 4228128799)) (node (lf 10920940888539839889416) (lf 12986944728738600452128) (lf 3252619) (lf 10920940888539839889416)) (node (lf 1387137825643986964) (lf 68726792478821) (lf 1835104) (lf 1387137825643986964))) (node (node (lf 82209907429036952849055752) (lf 117111478853765) (lf 1139548160517701820) (lf 82209907429036952849055752)) (node (lf 123705863938193) (lf 1794139) (lf 3522861) (lf 123705863938193)) (node (lf 11068532857727317475340) (lf 1876069) (lf 94568469331996) (lf 11068532857727317475340)) (node (lf 1515689) (lf 1067481769849749676) (lf 1515689) (lf 1515689))) (node (node (lf 29139004465157) (lf 1044945627757707400) (lf 141304359002305) (lf 29139004465157)) (node (lf 55528894275619) (lf 68725987057749) (lf 3547567) (lf 55528894275619)) (node (lf 16040452267) (lf 108203214755541699262988326) (lf 138549740404776) (lf 16040452267)) (node (lf 103916399665309) (lf 974899) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 4630618117) (lf 69823216705583) (lf 8523849851) (lf 4630618117)) (node (lf 1286173) (lf 15906480269) (lf 3178765) (lf 1286173)) (node (lf 125906229436549) (lf 9298167940976811278492) (lf 3514795) (lf 125906229436549)) (node (lf 3557187603) (lf 7449976939) (lf 126457259802696) (lf 3557187603))) (node (node (lf 9887797112474236461060) (lf 141300197695649) (lf 1711436586065690716) (lf 9887797112474236461060)) (node (lf 1318945) (lf 121510330785941) (lf 3440925) (lf 1318945)) (node (lf 32438747504683) (lf 1153045214564941984) (lf 3219847) (lf 32438747504683)) (node (lf 846777897163571364) (lf 59930162339885) (lf 138553766936676) (lf 846777897163571364))) (node (node (lf 14027071633) (lf 1026937276964864197) (lf 69826438225983) (lf 14027071633)) (node (lf 1335331) (lf 6376087579) (lf 3424565) (lf 1335331)) (node (lf 8707655931444491223180) (lf 13134568224772871192612) (lf 123155772080156) (lf 8707655931444491223180)) (node (lf 11585104751532957909034) (lf 69826438291503) (lf 11585104751532957909034) (lf 11585104751532957909034))) (node (node (lf 117110136348821) (lf 1794253) (lf 17249050849) (lf 117110136348821)) (node (lf 55528894308389) (lf 68725718556701) (lf 3162443) (lf 55528894308389)) (node (lf 1450033) (lf 1071984270166999206) (lf 125355869110316) (lf 1450033)) (node (lf 139100906021021) (lf 679987) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 13221568645) (lf 17114341567) (lf 8523833403) (lf 13221568645)) (node (lf 121506572230805) (lf 123159329734856) (lf 3211535) (lf 121506572230805)) (node (lf 11745435815) (lf 1576312652513886238) (lf 3539301) (lf 11745435815)) (node (lf 12148170915) (lf 16846266603) (lf 123159530176596) (lf 12148170915))) (node (node (lf 95118293049477) (lf 1613893) (lf 208915598770268) (lf 95118293049477)) (node (lf 53330676293663) (lf 117112082825364) (lf 3424553) (lf 53330676293663)) (node (lf 10994736881380318601250) (lf 7181475939) (lf 3441021) (lf 10994736881380318601250)) (node (lf 846777897163456660) (lf 139104127639781) (lf 2064508) (lf 846777897163456660))) (node (node (lf 5570256915) (lf 21878079559) (lf 141304358985919) (lf 5570256915)) (node (lf 11476983971) (lf 16846135515) (lf 3359035) (lf 11476983971)) (node (lf 3288719403) (lf 1062977070778040516) (lf 138548935098396) (lf 3288719403)) (node (lf 7010609527555859234970) (lf 140203773485231) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 116560313360516) (lf 1679437) (lf 3162371) (lf 116560313360516)) (node (lf 88255274378863047984037892) (lf 121510733455517) (lf 3293515) (lf 88255274378863047984037892)) (node (lf 35737416605737) (lf 57731273498697) (lf 123157382692916) (lf 35737416605737)) (node (lf 106115557073053) (lf 2056371) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 13221666949) (lf 1144019871287689390) (lf 16980598971) (lf 13221666949)) (node (lf 103914386137229) (lf 1522266157712302098) (lf 3326223) (lf 103914386137229)) (node (lf 1384489) (lf 139653010940122) (lf 3285391) (lf 1384489)) (node (lf 1482805) (lf 16040943787) (lf 138552693194836) (lf 1482805))) (node (node (lf 1425552) (lf 11953868503918762827780) (lf 141304224522429) (lf 1425552)) (node (lf 4362346513) (lf 6510256201) (lf 3309867) (lf 4362346513)) (node (lf 129205167038635) (lf 15369789603) (lf 3383707) (lf 129205167038635)) (node (lf 104465954128038) (lf 139104127590573) (lf 104465954128038) (lf 104465954128038))) (node (node (lf 1946329093) (lf 128106595147973) (lf 1153061709118423230) (lf 1946329093)) (node (lf 1351717) (lf 1810525) (lf 3408193) (lf 1351717)) (node (lf 12819243183) (lf 1062977070777794724) (lf 116559507521576) (lf 12819243183)) (node (lf 9224218816401005428890) (lf 139654017630382) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 32437539397651) (lf 7315628109) (lf 3252619) (lf 32437539397651)) (node (lf 125905692565667) (lf 123709890928797) (lf 3277139) (lf 125905692565667)) (node (lf 97318524526761) (lf 128108608659657) (lf 125356808634426) (lf 97318524526761)) (node (lf 139100905971885) (lf 8523800679) (lf 139100905971885) (lf 139100905971885))))) (node (node (node (node (lf 1327236) (lf 69823350956091) (lf 2097336) (lf 1327236)) (node (lf 120409073885339) (lf 13758931085) (lf 3482023) (lf 120409073885339)) (node (lf 99517413499013) (lf 139103053717661) (lf 3318163) (lf 99517413499013)) (node (lf 1466419) (lf 15638012073) (lf 116561655005256) (lf 1466419))) (node (node (lf 4899282953) (lf 1441187619047604256) (lf 16846119099) (lf 4899282953)) (node (lf 6375612447) (lf 51132995510293) (lf 3522841) (lf 6375612447)) (node (lf 10920940892388331929608) (lf 141302345490653) (lf 3277175) (lf 10920940892388331929608)) (node (lf 169328347742228) (lf 68726792478765) (lf 138553498501216) (lf 169328347742228))) (node (node (lf 11879456905) (lf 125908377247941) (lf 1153060608667254972) (lf 11879456905)) (node (lf 105563922071696) (lf 6376104027) (lf 3178801) (lf 105563922071696)) (node (lf 11068532859376786243596) (lf 59930162520133) (lf 98966515908636) (lf 11068532859376786243596)) (node (lf 12953526453) (lf 1135037413930401964) (lf 12953526453) (lf 12953526453))) (node (node (lf 46732801122309) (lf 1044949476249731208) (lf 17249067233) (lf 46732801122309)) (node (lf 29140078370853) (lf 68725987057741) (lf 3178821) (lf 29140078370853)) (node (lf 12819226791) (lf 128108608643271) (lf 98967589650476) (lf 12819226791)) (node (lf 139100906021045) (lf 1007715) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 4630683653) (lf 11732696719070832476190) (lf 8389615723) (lf 4630683653)) (node (lf 10478164982626875818004) (lf 1513254010118275088) (lf 3195149) (lf 10478164982626875818004)) (node (lf 1368103) (lf 9298154428528259072156) (lf 3391845) (lf 1368103)) (node (lf 3959840787) (lf 7315742763) (lf 1638472) (lf 3959840787))) (node (node (lf 9887797121270329483268) (lf 7121298999747529801888) (lf 208915598884972) (lf 9887797121270329483268)) (node (lf 2214846493) (lf 121510330671253) (lf 3490077) (lf 2214846493)) (node (lf 32438613270563) (lf 1153045214564843680) (lf 3375485) (lf 32438613270563)) (node (lf 846777897163571348) (lf 68726792233005) (lf 139653278580836) (lf 846777897163571348))) (node (node (lf 14027202705) (lf 1026932878649892996) (lf 14093884496544902529118) (lf 14027202705)) (node (lf 11208532131) (lf 104576584825608357357961242) (lf 3473717) (lf 11208532131)) (node (lf 8707709976289488486540) (lf 13134568226422339960868) (lf 125354795368476) (lf 8707709976289488486540)) (node (lf 11585104751532957909018) (lf 1648378493627318318) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 117110136283269) (lf 1925325) (lf 17249050817) (lf 117110136283269)) (node (lf 55528088969221) (lf 105180088500219139439820828) (lf 3195211) (lf 55528088969221)) (node (lf 26941189365801) (lf 1044962122311188646) (lf 1409068) (lf 26941189365801)) (node (lf 106115557138605) (lf 13651140118577370775602) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 10000375941) (lf 12819325103) (lf 17114833147) (lf 10000375941)) (node (lf 103914654638229) (lf 1728595) (lf 3244303) (lf 103914654638229)) (node (lf 15503532199) (lf 15101321435) (lf 3359079) (lf 15503532199)) (node (lf 1532083) (lf 15906726059) (lf 125358553464916) (lf 1532083))) (node (node (lf 112711552966797) (lf 55530505183301) (lf 141304224768221) (lf 112711552966797)) (node (lf 4362346525) (lf 990909030104334484) (lf 3457321) (lf 4362346525)) (node (lf 102816082665643) (lf 7181492323) (lf 3473789) (lf 102816082665643)) (node (lf 1564857) (lf 130307900350637) (lf 2080894) (lf 1564857))) (node (node (lf 1220629) (lf 15503794375) (lf 141304358756543) (lf 1220629)) (node (lf 15235080355) (lf 14832853147) (lf 3277119) (lf 15235080355)) (node (lf 4228259887) (lf 1062977070778040484) (lf 94569274638376) (lf 4228259887)) (node (lf 9224227824150620029098) (lf 139654017663206) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 270357) (lf 5436448781) (lf 3187075) (lf 270357)) (node (lf 95119098552483) (lf 139103053766813) (lf 3342667) (lf 95119098552483)) (node (lf 35737416605713) (lf 57731273498665) (lf 125356405981236) (lf 35737416605713)) (node (lf 139101174472877) (lf 1859795) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 13221798021) (lf 1581121) (lf 17114816747) (lf 13221798021)) (node (lf 6936696433977169445004) (lf 1745107) (lf 3457297) (lf 6936696433977169445004)) (node (lf 26940786663461) (lf 1843297) (lf 3309935) (lf 26940786663461)) (node (lf 1387137825643986964) (lf 15772442795) (lf 139652204838996) (lf 1387137825643986964))) (node (node (lf 1187857) (lf 117111747322053) (lf 1153060609606910172) (lf 1187857)) (node (lf 6510092321) (lf 794709) (lf 3326251) (lf 6510092321)) (node (lf 1053937981860438178) (lf 15504007331) (lf 3408255) (lf 1053937981860438178)) (node (lf 12953526453) (lf 130307497500845) (lf 12953526453) (lf 12953526453))) (node (node (lf 3557007381) (lf 128107132035271) (lf 1153061708313116862) (lf 3557007381)) (node (lf 29139809902627) (lf 68725987057755) (lf 3440961) (lf 29139809902627)) (node (lf 16040468655) (lf 1892455) (lf 123156577386536) (lf 16040468655)) (node (lf 9224227823600260169882) (lf 1007735) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 50031738724379) (lf 14027432133) (lf 3285391) (lf 50031738724379)) (node (lf 125906229436579) (lf 123709890863261) (lf 3490133) (lf 125906229436579)) (node (lf 106114751783085) (lf 15638257865) (lf 1523770) (lf 106114751783085)) (node (lf 139100905906333) (lf 205617131085926) (lf 139100905906333) (lf 139100905906333))))))
set_option maxRecDepth 524288 in
private def p2462515 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb40988477091910160e184048afb1aac356862b0afa05d42b7457d80c61ad433784d70b7a13742be8223017e08042c982070afd164e33784d7099e121c1b98129004e171c326843f0746164c1bf85ab0c8e16c22c9c66f09ae133c24385930c6e1ac235ac373070615fc2b7858f0ba205d40738027096d18ae03186b50c561adc21f864d0afe1ae62e882070d511ade1b98063074615fc2d585d101da133c2e382c10692163c19986af86fe16c2315c0b70c561abc22346b587061ace160858e8c571abc1dc83c10c56110a337c0e70cdd1ac62b585a10b12039c013837902511abe0ff85528afb18942be80ed0c411ab63558402896f12dc09446258c4a1742355c06308de11b423085b70afe16142d282070ba202fc354c60104491a9e07386208d4b082410584808d371a6c2f9857a8d470ccc1bb83488d4302fc115469f81d20d2234ec0bf016e153234dc46d0d330afc2d24697863a0aea1abc33906f60d5a34ac38308111a4e0dc836e86fb1a340dc837c8bf3070420443db838217e20b4c36b06de05a41ed46918386101a347c37b08111a361bf8408824b0084092468b80c6068a344c19501f606b233ec1750445098e12b82628a7b0afc2c4452d878209ca295c585038e15ea293c3a30691149617480bb011d14861f982b28a0f04e433e82728a030cec1fd44fd8336001a27dc18b031a11ea15bc289050a0ada27ac3f7056901460cb82190846075a014c02900a113be16b8427000e13960cd81dc89b30fcc15a44c587f20ada259c54301da153a07ac47508f612cc27883a901e912fe0f484ee8007136400144b989b212fa255c4d9095509ae283826a8073141c01c429d8a4a0a72257c52d095d11e62968478891f14b424744938a56124a24fc4e50971126e27284c4808b148402242cf8a7a0b3a1ffc52707fd0b3e28082ce853b13ec14e449789fa0a72135c4f504d5011624f80448073126c01c4493892600e2240c4970071000e240800289df065c277465b85f2196a10bc197042d1a1e0c6818b01d611ea342c0630ba111e623c80028d0700a4095414b8276052a26ac53d09a9182e025860a8d03109c0ec44eb8a7a13aa33fc13903ad19f621281d685170a24145814e8cf7174c0d34677832e07a433b4679832e19de212813d03ad19d607685aa8ce705f40c0803c8ce30f4c22d41db881a10c20eac1db07ea0752337c0ed0ad90b5616a82d703b1133620684cc87930f2422842d385a60b4415d466d81e2039c2b0466b8a6a10c2321c21b00790c3e137830e86230eac2d5430b862209b418544cd899a190c218466981ee04e40a44667881a114a23ac52b08ea000a274c52509d11996174843089ef13dc13546638346132e26580788367064c0f181b28cc311cc2034615856a0fe40d9443387d20fac2198533894e0d2225bc533096d14a62388406830708bc0bfc18302fe00f2263c4c70071144e21684a78c2a144a251c5290945122e24584a68cbf06ac203465d838a101a24ac4950071196e1f9833104fe0ac232cc37f0805195e01b8150890f121c25b41c9839219561c38408822f045c0de4653837e06b2039c01b00e512d623e8128845304a4114847d88fa12d2278c4f104d5194605b82248c9f071c203464d882e16da286c3830805140e08981bc89e7140c23fc26b08fe13ca276c3f309d9129628684a486fb0ce412b837d06dd192e1a483e7085d19260eb81d5084e022228ec0bf0bd210ba26bc063034d12660cb821103b1083e01c820f0932147426b43178672090c1be835885470c5c15182ba89db08fc158415f8096057c01e447788ee13b4135464786660d22322c40d085d190e294853485b70b6c18e4641882a073231fc3e707d20d2c2e4c5c9034118f61f4843089df00f410bc137042d12be277826a842f085c0eb4489891212ba31dc461088518e623186378636117231ac13903b918ce1838631853e0aca109c213007918be0f684428c5b0fdc159462b883609ca314c4610805189e09c814a8c4b1804115462386720d52310c22b0c3f18040d3461d850a0a0c21f461b882e10fa30cc40d075610ba30bc4130861185629085368c27090c1ac4611842a116a307c1a50c1b17241a5460b82ba00f2299c487099d12c624584b089871484261450f8a66143a304c1950359181e17480908c0b095c1b744a98a5a12a2260c5330981180e0f981ae833f08840cf86018b7a13722ffc24306aa0fdc15845118a5214422fec59508ce167a2fdc37b080517e60c881ac8bef00e413584950a5a13ba2fac271061917ce0e084068be30bf415945ef860e110a2f6c417088117ae17d82b28bd3172c115450b8a1a142a2f3c24b056d14ee29e853a8bcb10741fd45e3853e0fea2f0c3070889177e15083fa89a7122c2694523853e0aea265c4cb0a6612821f7c3ef0862148c29e852e89d7148c1f7449d89d6120e01c848309391776019803c8bb7039c0d045d981e206822ebc0c30079175607681a08ba7121429a44ff891213fa2e8c1890345173e2e582248b9b10c42e5c4dd0a6314cc29845178a7a145a23ec52909bd11ee001847d08f5172626785c78a42144a2e2c1890341138e24584e28b870bcc18182728b830bec21f430f84e20c3a242c485099916fe209842e8b7b14cc26544c7892614ac26345bb818a00f22dcc2430561) (ReplayFast.packedGroup 6 0x13642b18047076e16ac1d181fb0af6013c2d886a300a214442db85350c8906162d480ed0af1056e0a480db02b60612131c4cf090a171c29a864a809f028402782518d66166a027c33f0232013a0a5c3c90991011e0028087008e052c2da4047808e16d207bc05107b9013e1bf8604808f04e401981e9029e05fc0a880f7033610740eb815d030a013c02380d30142001404383b70b36110422284610612094413983a107ba098c35945cd8ae20b0c2ba44e58b6e10342e6822289b319cc33444bf829e05241d180dd06910efe2b186750af50ede07e803702a1028614f80a0806f0edc1df4033800a021c01b803304e6109425f43bf877e09ca050c005010e066c050876104e60d0421283fa896f158c2d5816786ee16c204ac2b1012a0ad2050c139000a021c0f4819b096e028407e833d02ce13641238273076e17740a844d9867a03f4158835b060a074e1db8272814312dc09c8005010e07a439f80a105620c1404a84e504e5028609c81e903360014127828505060a1c32b814f01a6182c05081d307f512de09c8005010e07a41b0850709b20c1401b805700da0ac414282470cae053c06e80f702da158c25b87638b560de42c744b78af6163c01384b7034d1d8611f830505611d7e122806b05691d7602f80b70c4118d6230841708820a2422145f58b7a14c431e81a289fb09bc2fa406580ca13ea043c1e9010e109c27e86348eb7015c31847598072147a272c42509c90766213808703b11c16366870509b51d5e2d685610eab01dc21841df832e0a7c291869705b6109c2ef82d103be036437247538042018403c475189a61c4221ac3a905ce10d23a2c40d0e2e191421883a905be17da10ec5bd0a62069c0d0870f0e89058e0de80db02c608723a7c0eb01be11ea3a6c64d05e610fa062c03b018917ae14f85ea8dcb0fdc3784153800a054a283c19b0a0d07ee0fd86e482370edc08d410183020402398c1c50e611d2e0a5856e8a5b1ccc2d2414b877214b208dc0fd0295035606a811a8d070ee4220430f85e20be41394293838a1952062c3d904b20a4c197832b018a0c3a080c1010d051d262378406828305040a646f185621bc415947478a461a5c13682d10ddd1d1638b87148e87108c10c845a8e830c1417a82728e7f0ad41598283049d03e607c8103000d045608a821b03791cf61cc83fa8a070664281439d873a077a1e6c3fd04120f34228473b8b6a1ce623085b68e6f161423785b48e6b11a42c2473388e21612354c3a909ed11a623485b68ccb1aa40d34391811207721b5c40d0cc905a619c837b06de05a41b5811907220d5c1aa801f000d1cc61c084088e5f0a7c17d86ee82cf058c0b380da8c1303fc304472d81da063402c81a48e2f103c1d2842e85c70b8c38b472b89a6069a23ac47509ce08f2306c2b30562015c11a860d034d1ca618d82ba80b7016c0d1423383420fac1a5423181da0d3a10ac2150466057c1184727881e0e9c217472588ce19721c3c381070e0962391c4a70c891c8616f82e7095d1c4e0d1871308611bd60e386f48e3f0b4418e45f180da17c238ec05700f11c6e1c284088e330b7c38bc41108611c56218842f04fa0b7c27840c182f20302265c4cb034d1c4e02b82dd05651c460d381a10e1f018427d470d892a120423c84fb00b2068a31fc1b70c6d14de076834f0c7e14da385c0ed034d1c2602b81a68e0f082410585f68e0b14ec333470389a606820a9c101006a054c0a48397028110a6136826f067e10a41fd468783461a1c0d340a5853e16e203bc52f0a7214ec27184d30dae1b6c38280eb01be01dc0d183e509f6120435280a5044901de02c807708f61c0a382c1a70342018403b84fb0e071a9411246fd844a1b5c35246c983de1b22249c3330dd50f2629d83c8891b1bf4366402d8926123401640c1818208aa380c29f05611bfe17982b28d4703b435146fd8c02068a37dc46d080d1be623684028def13ac264435d8496006c1ae46f588d2101a379c3130a451bc600e800688fb0bec2368442824f11f409344b5896a08aa33fc3f9056502d605a8224893b172c217436388ce101a09fc161027d0d860cd867e827f035409f4255811e0244054802f091e1252088c36306c2044424e82548ddf0ac41598521803a093a26cc4d905061482376c199000d13d612184f506b117a62f4843487ab0f5422d46eb89560eac29bc5c70a6e10ba374c10903f60f6a34fc5d30c2d12ae1d5869e810b07340e7838f010a12ac27b4529838614a2373c1c1032206c2057c07b015e023a372c3db0dc7041c07d80068dc305d428e46dd8dae1b7236fc1750d411b7636d85f70166082c11246db82e60824111436d867e04641b6418f831e073236cc3b104d6146236bc179017a08aa36ac55309e707ec2b742ef89e60bba369c0b304491b4605e84808d9f0cf41ad418f831e11ea366c0bf04491b2e27d84f08d93064432946c783160634075847b0d491b1605d82248d87041c00346c1840e19f20dfc191037e06ba35fc01b000d1af605982050449029e0b982030445029605280a708a51aee2be856280d301a408381b48d6f018c35c46b58582156a2bec57d0b691ac60e086948d5b001403a46ab80ea028a2bec57d0b35191e30081a08c57081c328462580be02dc312457d8d361aac2be85938d221612098c1470286)) (q (ReplayFast.packedGroup 6 0xa7c15d831b04ab0b0c2d2416982d2156a0abc1c50b6a055c04f8417054e06741f2840304f2095420b840304f20dcc26785c707c216942d583bf0a4e170213cc5a505f617041a9870084ab068c0d0805f06b5055e153809f07ca100c0ab81a30342015c02f80dd06620d6a0abc2a708060dcc04f80bf09a2133c24284890b8e137c115822502ae0d842b181750dae105c0ce83e10b560efc2b7834906960d541d182790aa610fc02f82dd04aa003404843618a1a0a421adc33b09660d5620b81ff0bdd0cee336866f0aad0cc620b83310b860ed41aa833b0a020d6c0cc824b000d0d561fb82ab06b50cc615c832586a610fa153c1c5013e119c13a82a70ac50b16161855a854f027c23385a5054e0b140ce83e5077e0682162c09f08c216d401783df090a14d421882dd05ce0b7c2d5871708fe0ffc1bb8240854f100401783e5054e068c0d0805701ba13d414842b385861642153c3df090a14d439d842f08620e8c16e85ff05230b0c2c7428f85fa0292145c033000d027e01785b68117027c05182d7011509de03582490571093616a827283a7004c15c401d8562007415941b985620acc30e8520805f0ff42d8802f02d71cc42b141698586157a0a8c38106fe156a017c16902a200bc08e816b0b0a06740e184090b560dcc1df818505ba0f940d2c4cd0341061614f83e107ca18c41588057046a183a086c10d04ae1a4a0b5c02f0e6e164a04bc2fb012e0ac20b4c169005e16120b4c3fd0a52070c34785a30d2a0b0c2c64167838610220a8c3fd0b62166c160858f03721a6203bc2c10a7900be03b802f07fa0f940b4825b004e054415281a50b46096414f82a3030a0d140e9816702d61c040d18663003a091c0038485017a02cc376833d04e6137c29a83fb0716109436d864503b615fc241827d0d82146c1d841d380ee0f7c16e8754830b0ff414f819d07c20f940c285a903420de4242860d0a6a021a0d2c1a506f609320d2c15100ee0694126833903a609dc24284df0a6a19140ed83a304fa0d5c1aa801f048e0a7c003819906da03f41fd839b0ade09cc39382c50db909de1f2875b0345074e1ef83e505ba0bf417c82f1086214e426981a10346176c06e805f0a8a074c1ab424d87ca09342428675034109360b4825b0ec6054403b853503b60b742d5824187c203b414f860c83bf121416e866a834b087c2248077085611cc201415182a205a61fe85b1005e05a40d2858f03730dfc20481b904ae0a8c1bf837106de0e6419f800704e609041488260834b16241be85a082d301dc1f280ed0342121426f85350c8a1c5c1d481db0b1e1b741bf825705c20b8c2cd8553053e1d7c204800703720cfc1b7407780ee16d20adc25702d101de03b83fd02b616c20b3c05700c605aa0adc02f0b4a059c380815a82cf00bc0b385a5054a11b432c85fb049a09fc30e8331083a02b435b857e82cf00bc0ce85a508da19642fd859b012f17ac397801d050a187432d8071012e111a03bc0770b6a0bec0adc3fd02a211b420185b106fe163a0a8c2c10b3501de2d2802f857e166c03b82bf05860c7c1fe844902ce0b740178151053e056a0a8c27105e605420adc28b060e16cc0ef8590805f02fc1f2805f005e068c2688485094a137c115812300f100be1f2805f091a112c16180bf034a056c268817502f21294244850b01220c9413b828f09f2123c3a9802e851715442a481df84ae1a5a0b3c3fd063e0b0c03b80bf07c20a7c159816700ae16342c886b90afe065c20e83fb0672162c3b180ed0c19059e1fe84490b720ac4159823500ae1ae42bf816704ae1a340db81de82cf06741f083e5030a16a40d284cf0b8e059c1a5415d803a1bb203bc2bf058602fc18f83fd089201dc14582dd05ce0b7c0ae848509be14d402886d70db61b342bf820104160a9c17fc7170bed0a9e2d485970b16095c0ef415d87ca06840d180ed02b90a2e215811d07be0f9421887570a7203b43814077857e0b0c1fe83df051616642c68077053e076c16e85b8851710ac18f821f0892066e23985fa82d718c42cc415d80ae18c40b5415b87ca191c11541518b3a1d042aa410d867e0fdc12b85230d2e0b4437240f7838a1c6a032c065034d033e20e8444810f0b740ed407581fe04340034067862a113a028c2070449013e2e48348809703b42e486a2808f088c2e586188067013c0f483c9008e07a409c8051006603dc13783d702ba033c033820106c2102c0028087076e1364050804b00ea0bfc13a404b827207a4002803300a2136407b80cf014209bc1eb815d00ce08041b083f1033603740a8815b0512012c355407582da12dc0028075051602b4051428b8b0a15ec310822b09ba16f42878531034210c41f5816b06960a9c2cd416b80c6165a067c1e9027200cc07b8067040209bc02883d70142052414580cf01f605ac35680a30b7609d634c859a80cf07a4019813909b2014407b827504de011c0508005010e0edc1eb815d00ce0f2607d83da80cf07a41df83c90746053c0b685850b56166c2bd84e5074a0b84278822309ba16f40d081a700ce13ea1e4c5630b5616c42db857b07431c8c351415d842204e40f4803302fe052407d80cf01ee0a2c050800502d6175c35540f783d200140438139006609cc2838341084a0f240a783a102ba013c07b43c9800a021c0f480330272) (q (ReplayFast.packedGroup 6 0x16c40258333071e091411d834b05320a6c11c84f704d6000c28c812f0765018e34c8053035e018c0ce846d0d66196405e85ab0b620efc2a984d7016e133c2e386a3074605841aa856e835f1a6c029415b88da17ca05ec301006102ce20681a508620fac29a85110695020e08381b280a7014c2da406781661b42029c0530ac601cc2bd8083088a1a2c26b818b01ba0efc07583570746191429c84e300cd020e2bd856308920824105808305d60b8405e815b0d6502f62bd85630b560efc26b848509be14d436b82fe80e7070434686b280a716d42b180730b6207042bd806300a611141c0868b09ae062c07583df00cf089436d86d70429014e2068699063e0824105808305d60b8402981790d4a1c1c24183cb066e14240fd8063081a019a029c08305c20bac1058209081a014c0d780bd0d4a1c1c24183370a1207940fdc0eb01be1d3c27d870d05361bda0f2c063081a1a6418f8067834e132429d8066835f020c170820b00c6103434c831f0456188426d84dd01d614ec2de844f0d1613ec282831480a7020c17583cb089a014a041c063081a10c42fa853909ba134c36b868b0d8e135a029c20b0412081c03183b7081a06bc05e8707092a0b8414c84a9086214bc29c82cf09a6020c029868a835f08ac31084dd01d610020d6c19303ca06b40d786090d7d01ce2b185b10b6a01cc0fd86950d6507ee2bd8063081a12dc2d583bf034e1214131844509be14d41d283a90412082c36b843105c217da039c40d00e615fc10382ed0aa607ec24742ed816e0bb2039c2a500e6123e2b784650d621aca232c4b7092616aa039c1fb00e504261c4840881a3078c08481ac80e7078c039402d8402081c2bf8191083a079c0164073808a01cc1ed402d83ae01141ed801b01a2001a004c00900590c8e0e0868c808b06440e081ae806310743174023881a02fc38881a709221a9403086d702f2008c26d84dd09c2147429d853103b61c541738727071a00c422783230089112e24285350e890f7e20684db09ba14ec29885f508a2191417082eb07961b64079840085db0bb41ef4445881a1324242853b09be14d422882250db61b5c32281db0166125413e838d05c212ba200c5bd0bea068c17086ca82f7131c0bd43ff86120fde1e08444858f0b1c2294075848601d430a43f18bb2174c30c410585421bfa081c1b1020a040a1f2c3e5053e1954291871b063a09b417986ee87cb0e1c20440e389f6038c0d040c78c620ad412182590e3e148a050c0a103d20fe41f982a1000e075c063813d04e50f8e05d82e907bd0f8607d8626847703bc11d43df8b9e076a00cc019049d0f760ba804687b30ef40b0423b84760d2a1ebc73f003f007c15a43c98e4212521ddc41304890ede17680650a72076a122c1890489013e1f483e7009d0ec62d680b90a9d0e6e269870905690e6603285388703039c30f867c86fb16cc05cc0650a720daa032c4d309c602e402dc065031a016a05cc6db01721bf21b8c2e90be90d861998377095501461b08050848b1bdc2e24161883a091206ac16101a90dbe0ba822a817302c405c848080cb1d3c03281a08467150429f84d30a1e08ca1b0c6010b890d6e07383790dd60eac1f580c486ab05d4353434981ce0d221a9c1e90afd0d262e286010d81040e0d881030e7d0cc60e0866084830cfc120432f80de001a154c2dd0c190a9e20f867084ef14cc217425f865e091e12f8258848b07ac220424182320dba110c50102ad0856059870c815f119420b80ae833f1bb40c2c3fb067a001a0b2c29f0ec1057e3808157848e09ca0aac3030776186a0a8c245000d031e1828276818b098c0d04013802601c201fc423032e0fea017c03f005e101a057c2150c21027e2ca83010a950266112821d09b900be04f8467005e00fc32a807b85221692017c02f013e01de23385a4805f0a4401f802f00f601dc15285b708ce09d203bc02f0bfa10241b9838300ee027c233855f030a168203dc07700f60dcc1c1831f048209d203dc03f081101de017873a807f071419882a70806055c04f83e307be0f9403b855d00c61a2c26484d1090a135427f84df0a6a02642b082c102a2156c15f855f0636067c12f832b065e0b7405682a9047200fc2188564807f0c6c1ef83e5082e18dc22c82010432086c321857f07b200fc18081cd039e0e2c2a1822102aa01ec1ad40998a1a1ad203bc2a70806055c04f83e5069202bc1a9859b0d16133c2e3809904b2067c03b40998856070c1b983e10b5609d4255831b0ade067c12f832b065e0d5420f81b708be0f640af80c502ca031c04d8099097d0d5618d863708b2031432143538a1a09420cfc31b05760fcc31f40af854e100c1a48373013e0d4c1aa83e50d16133c2e384d10912018c0ce83e10b6216d42d583bf0096105c1a583a30472186c16e82bf0b4a0c6c31b830108b2080410c821b0aa615fc1ec80b7033e023c057838b02f205cc1adc07f0bed0d560ab859a86a70a9c0ab809f06a60b04161859d0b2a105c31f4353854e14340ab809f0b0e164420b82bf0c7e16221a4c15706fe09420abc1570663070c2c2427985f606e20efc2dd0571055e0e28156830b0f7c1f280ed0342077c0c2415784f20a9c201837302ae09060ce83df07ca16ac2b183bf0342121429a843105ba090213cc2a7013e14342fd82590b1e) (ReplayFast.packedGroup 6 0x1054103802304b616c425b83cd066601ec010805d00f101ee11e834b01c204cc0c74063805a15fc1038023039216d42d583dd0ac500b60f1856f004616d420681c105261a342b184650b61008e0118449005a0a6c0168063004500b603d802d0046112412880b901a202ac2bf82550ae216240c4809d091a152402b863281a311b437c82fb0e02034419240b980f6008c12884490172070406d868f04b102e623686fb0bd60bec0d580d10885025e2cd811b000501ee03d802302d211b40ad8559005e000c04b855c80f701ec011846d01f215fc0ad80b9012f0a7c04b40b9863e1acc05c40f988da112407c825081a30fcc20c841b05c102f607685c4817310ac2b9809d013e15f2028c57b0b4a0efc05f8050805b008c22482070afe02e401680ab00c500b601182070afe02e4224802d017a02ae14f841d032e179419c825901560bec06840bd817a046e017857a817b000c2ae857304ea11b405e83d90a9615a405b811380be0d52031c06304e902e62c78251083a0a7c05c825481f3107414f80b90806065c1c085e506ce096205cc46d04f1011e30c80f1008e14e40b880b909c61b4a07bc18d02c5019e104820b0c3203c429c80b909c6134c115871100cd008e01185b4804f0acc2d34023804e0c540118449043e036c0cd8258810b027404240db853e148c34b82d105b200740cf40ab853e065c12c85230d2e0b44213801d0309016e26d84dd0a7616f4298845101ea0f2c38a4027804603dc01383150046036c2bf809d040e00bc206805b06f6158c2a982cf053e18c407c805706da052c2e8409d816e017c35c405b840e0d1412c8563069215bc167805b0aa60214111816d053e0a8c31880f902be03f401b813b023602740a640858312081c017840d09b6137426a853b0b7a14c40e786670ba2191430b80ab059a016404240db804e0c54011819701b60ce414f83fb084a0c3c17540db832e09642b182cf05d6034614f82a30a02057a013c02301ee009c2bd85630046070434782590afe0c5406d856f0dd2154c2d882070ca2034426d40db84b2081c36084db0b62034629d83fd04c5009e011857b032e07042fc80d106e6158c093810f037a08042c780db0ade009c05b867d02ea044c1144127824e009c2c741278382034406d856f016e05d4093822a82ef138c26986d70d4a03d6388874f00b21a1a06dc57b0aa607040d64023804616d2059c06b0145008e01185aa804b082c104870c80470c5406d8449004600941c082590e6205a2012c31501b6008c14f80250166163a012c31501b60094011829f081a00bc22480f508a60c4c29182590e620cec1cc818d0a8503d6078840d0a8214fc27184d30a62089438980b7031205842bf40258046112410082070afe065c012838104b20d7c39882c5034502e630c81770a721d4424040258b1e0a7c05980f102c2017c05b829f016603c4104820b01721374250822b00f200940bd40b981ca03cc07880f48167042419983750c1a0b7405981db046a0e6c29c4023881a03b401180b9042a06c42c442158046095405cc58f01da0de411b831f02c6103401782a5042a0b242bf8189047606940628335068e0bbc11982c6804703b4206802f0416082410b82550b12087405c84dd00461b5c2254217840e15fc2c7802701da085405b805f09950856206835b02c106c610e84dd0d99068e2af85a3038a045a0c6c0e501e603c405b805f044a137407ac5bd0a62068c322871705c6063407a41618ade154c17e816082d71d7403281790a720b8c383416183d200cc37883f3042e001c035803502c1058e05b805f0cc904be199860c81b7036c2da411381ba137c37384a30e39036e06d85aa81f30bf437840db81b60c5407c810982d616c207cc29f08920d7c1fe8259070215ec07c80b7036103e612c8523062611241c0829f043e06440e0840702120c9c07c81030e020074197824f0a06044c14282010cce150429f84e30a62089c30c816d0ade085409780d902c5036e06d858e836306c42bd40db862a036c1c6857a87330a7c17e8701003a001c12786ed006610a21c6c315053e112410f8331036317c42a940db86f2009c22480b70af6047410f81b101d2036a0d8c21f023a12d40ba80db83820644084856f036201bc00380fb067e046406d813902c50e0614f874686af00740384351881a0a640ed82350a720ad4245871c862b01cc13ec02f04f90b261f680c5034a0e9416482ee846f0de411b83a90a6d0c061d586e080e709f41fe859b0af601cc2d8427d8006166a097c019049e0a140a6405b881a00bc03285390a82191421882e308a209f41c684f100b6121426f812e8477105411d42ff88da1432167c40d059d0bb6158835107f50bae1f98425084e0b860ab82b0859f0b7417e84310732154a14dc1c50df60f92086c37f021906c637181b0810b09f4042429986ee0ccc1a584a708610a1e1bb849284c71bcc3334245805e0eea068c19301a1058e0cc8162847700bc12240098082002211cc1ff07fd08560f183e083f70e0c2ff4019850e00620f2c18d034506be044839c82fb05f401e41618b76028a097c67d0db1018e236865c8007000c029c2930d65000e2b1869900a611b4359850d0d321acc029846d0cb210ac25b81af00c615fc20a820703121a142d584c9099e03b426a85c70c82)))) (q (q (ReplayFast.packedGroup 6 0x8642818197022e0d8c14f871b007e1b941a1867709f9011e02881c50caa0d8c14f840708120e1c29184570a0601c42e6403b806a1c94023803b0302054a021c56300ce014439881c50caa096414f85230e36115c281807108c216d42b7857b0622010a038c191065e040a033c407038a158a032c6170ba61742031c4610cb9010e0e285b50b5603c414f840902120dcc0218333055210ca028c02b0b35012627884110e29010e1b983850b6a16ac18880f1018900ae01482bf0b4a119c160802b0cb2163a015c4670be600aa012c413004900ae2bd804309ba16f4342857f08460864015404380860894056846708060c6c12f8467080e1ca41f981b70055010e00185b7057e000c10080430c9a18e42d24043808616d2023c0cb0115010e014869900860804023840b084615fc34284850a6a10c416e83f308ce0c6c201872908be0cac1b482468087010c2bd4047840200aa021c0290d3207041b14029800616da002c0050caa045401e818100520a54140826f028100b603b85f28057119c31b402583121bdc2e8402381c611ea009c3eb0699000e01182930056008c012844900060434346400380560a7c01180250026112400183830a1a0294063830305e610e421b835d04e61bb42804003804a008c009802b000600b4028829f032e1794021830702ca033c378839300660f12021c197083a010c1a1800501b201c408283908087065c138839f072100b600180130056008c2f983db03220114197829f01a60fec20c841b086e13b4139402b84ea00960098003004611b401285f3012d009617d847d07e6106420d8021856208fc13940138b6a008c224821f002609d4330810d043e00840118013089209d414f8003004a05943af802d0056157c2ac856100861b3402380850aae0a2c2bf40438402081c033857f0aae065c33c803983b209ca015c02302ca0a7c152840d000600ac01c86cd09b6137426a853b0b7a143c29881db05ba18c438086f100ae08d402185770b5203d4017871507961142021c1db05be0b9c206802304b60c0438b870b0af2159c278826b06ee0ccc1e6803309d212f41a5857f01de01ea01cc08d054a10342ba85a30b4200bc07683a1050e0ddc19983a90ad6183416482dd05ea08ec1f7829904e615fc0c38235084a04f404a81dc80570a7c011875f02ca000c10082070afe065c0ec8273084a0fec1a08006804b0084009869d007200ac2af85590ac2150c07b836b05d2017c05c85f50a72039407984dd09a612c401286a10086024201cc013043e008c224802c8057004c34e802104ea0a7c20680630056151c2a684b301a20262015c275053e000c224803907c60804103857f0056094c02440638b420ec42bb404980720dac174852f0a72145c27186a100920df42bc404987fa0ddc1998365023e04841a840398aea168c03280ed06ee0ccc043402b832e0a7c291869705b61a02010c0130892087c1984013804600e4024801300560dfc32c8257004209040a84013853e0e0c2868243014a0a3c15a83290026099a015c049053e00e42bd84b70ac600bc01585ab077e0b3c0974049812e00e60118323004600e414f85f100060f6c02286b100de01242b185ab07ba0176003805b81f615ba024c1910382000c1008207037a15fc06a864880730674039402b881a16ac1df809d0afe081c04280bd0dae1b6c35e84c9090a00e429d85350a3e114438b83ce80430994130804900560ca40e9400380460a4c0118021000609d4031802101b6000c02d805d00a301442bf405d817e15ec02e856280c7018c28640db80b600840f3857f082a081c011842b0bf217cc1bf843d0d761c0412e852306261b3426d85b10a760ff42294063887610f40fd405d83d607b42b781130aa5016e00185a48043008c14980230042000c224821f005b11cc28640218b6a11240118003005a087c010810d0cc10086001802d00420a9402e805b0ac2018c36680f7008e02142a183530aad018e05f820704160824033857f0aae07a42a1836b00be02e429c80f301ca138c26984b10e1a1a84021860680b702fc206802f00c60ec42d480db00b61b3206dc20702ee15fc29c81e903b615b416e875b06a9018e01780630412082c20680ed043a05dc26e85390dae1d12068c0ed0aa20ccc1bb8177010f183429c808681730dac02f867a80bb10342af85a10b460174076833307420ddc1438163075215ac2a682c903d209142bf40ab8c020dba02ec0ed040e019c0bb857f0ad614e40f486450e2e01742a640638d9a1c1426e85310642076a016c2750007008c03182ff00460a4c011806308da1964016802f0006067425b83bf0ac6166c2d585b105f60ccc306829707e608ec2e0857f074607b435185530a2a017c395406380460a4c031802d004602ac2da8563059e0292055c063005a06742da85630b560efc206809d0afe081c0c48085017a069436b86db0d7a1324242848309aa14d40e786450e2e0b2c354409d813a058c0238160813b05dc033853902c2191438b805c80c709f4016405d875205aa016c57b02b60086039857b0046008401681a90d2900b61c184f503561a52010c023054a00b42bf841500c616d436a85ab0c5613742988717085e0b8c1d484f708ee13c425c84e706460a4c2b1862b09be128c26e850f09b614ec26a80b70b56) (ReplayFast.packedGroup 6 0xfe05480790a4a048c2568485034d00e6098807b007100b62098189005e132424284d509be14d402780a70182185c2df848109060b9c16f84f7066e0e3c275812d03a100a623d80488043017c1b8401b81ea143405a4005800a158a00cc1c1080e070400c802d0042006c15f80708037014c0a0801b0279008600c84610039006602e8018803703f4003401980320cbc3734019803206542c280530ca500660148191000a00b401f804500320224041801b053e0fec20f80210bf20ac40ab80da808b0a7c022865f005a00fc0448083008a13cc318811f05060ad2022c04500de001c02d83da810710842ef403f8106118401f80950c6a0bcc072c12f04e502260e08407003600b423080190c5a0cbc38081c1011217e422b852304ba034a00dc01b00bb03f402e401b83820644373806f0036001c07281bd0bc6115420340cf8832033a038c0710b0102be2da819d00fa16dc01585850a5607cc057407d8892000c03e87370d21005600a856e807f00fc2b7414387ee15ba065c0cb0add0506344856e819f033c2b74035806a15ba09fc2390add00ce019856e827b1b242b7413b830615ba09cc17f0add04de33c856e826319dc2b7412f877215ba095c1ff0add04660a7856e821f0f042b7410b877a15ba083c1eb0add03f6083856e81c3042c2b740cd83ea15ba03dc1e90add014e0f7856e803b166c2da802d00a616dc03e807b038e1a5400e407b8bf201ec2b786c9020e017203dc5ab081a0b940028563057a0c442c7842d00f61aba029c6f500a500b6016812b00f9014e0288584803b0af42c7400580a6166c00e86550009031609b856e810f17cc2b9408383fa15ba03ec1170b6d01a62d780030b0500de07e856e803f1a7c2e24019803215ba00dc0e1000d006603480030dc60b7400d857f0032007c05f873b0aa6104c01b85ab086214e427184b1093e06440e086e701821af436680a700ae0cbc1008495011e17e406681bd00fa0dcc087808708f100de37382af055a00dc1974019803201a201bc0c5084200da034c0690b09006e0c981e30366020c211832f027213bc00d406983de071c344864f016601a4361832f036901a60f78689023201a4003401584320052096c055053904ae059864e825303440aa4125881e1044278409d8dae1c3203ac383013a01d40d4840881f3036407c410981661a42077c0d300830a7c020404d809a190c22e40d78212013205ac3330b5500461d58010810f03bc092401181e20212007c011001e069a040c0d7087d002e10c800a809f081405a404182120aea01fc1fd0bd9002e084845c801303b402780bd0312132426784d5090e130c2e3803f0286051c1188087001604b40048041040a04c404081ce824f08f427484f0822f000c2c2411582120452026c117009a0452090c10908b1019e20a8066804b00bc012409f81ae027a08fc31f0619032618f80c882370c7c18e4119863e0c2a08bc32d0b49045619585a482270bc42d2410d86321692084c31b0b49040e17c85a482030bf42d240d785f61692068c4630b4902ce23885a4816311ac2d240a3874616fa041c06f01050286001852d0be5022606b81bc80c708140588224802b028400a4005803a101c08e806308921184002873480c7007420483870e36101c2db838100061cca00ec11d0396161400180270b6d005e2bf801d002d006e09c80330721005e2c280170036001c0318273078e109c09c80d080c70a141448700803b15fc2c2801b0b8602ca00dc395072e034200bc585003a005c1ca80d0802f00742c280a30422040400b801b011209b403183c6811300742c280a304220754080806b011104060ea810902020fe426282b705ae09ca080c1d707e6040a051c41d01a1018e0bf8148803b16141cb8101083a170c031819704221264051801d04e5028e1cb826d051a0f0409f808900d6028c11681bc820316141cb8109032e084408087008213092c14283c282070adc13983c305aa179a080c2890499035606a80d906b103ee15385b081f3188c2d840f78d1a16c207ac6590b6103ce18b85b081cb04642d840e387a616c2070c33f0b61036e1af838881b30dec2d840d5867216c2069c35f04b1004e078801281a308440cb81d6819f07dc34140cb83fe1782063c20504060f2430b40c5867a06641fd40b3883a07842378442803b0a8400e40ad8e1e069a052c18903a100d601a80b2813b0e0c27a4037806e1b3a04dc05903c902660178189082a13aa04bc3610756144a04ac4170c75023620f873d08b5022e20f83d4810f0eb40a3827b069d0216062804f07d609da03dc4a706c101ce0c485d880270eac30c85390a6a134c2888013034101c6001802b0b3d019e10681cd02b21142031c41d0885011e1bc84aa808703a41d583010dbe0f9c26e850f0699007e00f806d0c61007e14f830505ea01b40c88273083e0fec1a08007003e1b9a01fc0ed025100ee3ac83d0804f158c0318019800a158a00ac197006607a433b86f1060a0932002c047007e01440e2865506c6009c0e2840708120e1c29184570a060a7c2bf865506c6010c10f80050b4a0054032805f0586152200ac2dd0de100160e2840708120e1c29184570a060a7c38d865506c61bc416e806500ae0f5c15a873f0032005401d809b000a06ec080817d025500fe0288043038a)) (q (ReplayFast.packedGroup 6 0x15ec00182e705be16ac0028021000e0ff4199840d00ba0e8c1d280010afe04e4108800d038608ba000c5ab09e20074264853b09aa09ac25e847f002a0024003818900ce000404c402180060b0c02d858e803b03b405685d4801b01740168139042600f4062800d0231000624b800100aa013a00dc0150b35002e067800b08361d2c0108272802b0afc001c007000604242c240138cfe0574380401185a6003e00a82ba8013003c00480a1000d002600780070b56000c2c28005038e0024008840d05d2025c07b82908023001c0018585001e071c39b84068013003c00380030b0a0094004842b00660072004c585004a071c0ce85b5015e1cdc043800900da0fd4301400f805215ec00d80050b560eac07880070c3214e4269849b0e5a008c1f88013002201cc25d818b001e0de423a826904f6051c0a2816f026900a600380030b0a15ec002801b057e02cc1528038803701f4003400d80360752003c037000d00260148442800f00242c280070af61ce42f9400b805e110422180830e95002600285b50b0a002405f802b0b56002c180817501d20eac36f804307ce17a426e82e70982143c0928147008e13a4006823c8017001c00c857a8013002c00440398b5603c426b84cf0b8e0d8412886af080900262c28031001217ca01bc4690d21002e0058690806b070c09d403380da06fa013c0d3008100860138021088d00c6003857a805f04ac2a9402d8186154a014c3070aa5009e0fc8552804b07c42a940218612154a00dc0930aa50056224811a801702c42db400980ee16da003c02b0b36000c2db8007082e002c02280d1001204a41da804d04e5002600185b7000e00ac2cd8417001601141d180d1004e00bc0ba80e70b5618a41b9875d0011002e05f80030b6e001c017802702ea039c31080570056166c31980030b6e009c003802f0aa6017c02940078b6a005400580070aa6017c17480650041002e00a80bf0b6a000c2db802702ea1b7c1aa806f00e21374030805903160ebc1d385310051001e016802b0b36002c2bf807b006600c401a8006801716d400580030b6e00ac2cd80370b56092c00d838b004900de00a80bf0b6a000c2db808b004d006e00a85b50036185c17385bf0e320d1436c402d802a087c06480bf0b6a002c11a80030b6e009c015859b007216ac021802d006e022c2bf4039807216d4005802b0b36092c00185b7083e09c4376829f044100e62da800b000616dc015859b0072092c0124039802a087c06480bf0b6a002c00185b7004e00ac2cd802d007200dc2bf808b0b5500e600a85b5001608d400185b7004e010c2d54037832e00cc01c8249000d00b62da8015000616dc015859b04020864366857f09ba0624209801b0b7a0a7c38940158b6a002c00185b70056166c03b804d005a09cc1418014805b000c2db80770056166c005802d05ba0aac080855300be01942bf8219032e0232016c0030b6e01dc03c80d7007900960ab82a10842067a00ac27f0229002e00a800b0056166c00d81df0c2d006e00185b7004e14e427184d30091005600185b7004e15fc00a805f0aa6006c05f802505ba00c436f802d00dd00c6015859b05ea0c1413980030b6e01ec04d402d89ba14c431e40258056166c00582b88037005402f8553001600ac2cd8101057100562bf800b000600ac2cd80150b6e108c03b82b9056a0134080810307f208643a181af04e500562bf80bf000616dc01383550056166c01080150aa5002e00185b7004e04740ce805700160094016857f0036069c06e80d5077d006e00185b7017e009c1aa802b0b36121426f853505861a8436b87190b1e05cc01b85ab0e2e10d400a85f70036154a016c00b004a02fc02b80030b6e009c2e8808b090a16ac29a80a301f1009602b80030b6e009c0158025005a1742012c057017e000c2db802706aa00ac2cd857f0042154c0358033000d008600185b7004e008426e86a10d9a1b5c0b9820f0037008426e86cd0d42128405f80030b6e00fc013400b800616dc03b801b001615fa00dc0030b6e01dc015859b08060dcc02b8027023a06742e884d1099e12242e380310b1e143407a801b0b560efc351802506960ea41d2829705620b740808553016e023c048807f001a049a018c0030b6e00ac2cd803b00621c04089810304e500ee12d802b01de166a017c02b0b36105c01780030b6e00ec230874c8077000c2db802f05e600ec2bf8107012900ee085802f05e60a840ce821f007601a40958357020900ee0c4810b0746000c2db80270096118407a81b8805f00bc139810f060610fc0018738805f0274040857f0aa604bc00185b7008a000c2db802700be0e2c01786250ba205e40b984c9090a145c26f82c30d8a018c100858f0076118431480fb00360dcc088409d820e02741398003013616da04ec30302850206065813f01c900c603b80808017108c00540098aa6002404f80310afd026e10c813680d30254034408b817a121429a84df0e2e0304063822481130cf407f8612806f03cc01b80e1000d020e17b85528103107c071812080f3086c04540238136069c0308022809b044c0868421009901c6037822b07d21272037c0ab0bb501b60368552808301042db405d819a154a02dc1c301ed014e05d8354809f04cc05240498b8a03ac06f80a70d7a0272022c0d10101) (q (ReplayFast.packedGroup 3 0xb0c2c78001801a002c0018001065d00360188005800a1612003c117000b00dc08482c3000e001415f8586800f002400280d30386148c14f8409001e004416c8013000d00260068008800b070c0024009802a00240b3401580621612006c0090bf100060448000801701d4000400981b20002003c2ed0001001634a800080070e0c000c007022e070c0058005001200642bd85b50b5603b400080030172001a005c0070e92045a000c007022e0004004846f001500062da80090b56001400c80010af603b400f857f043e006c004805d002e084402e800d006900062d58005001200642bd80ed00420ddc04280090032) (ReplayFast.packedGroup 0 0x500a2002400180070002009a001c00500a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462515 : (runProg 5 (evenMask 217) (s2462515,get4 s2462515 0) p2462515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h64 h75 h91 h107 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u12 := (R (R (R Z3956 u56 56) u76 76) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2462515 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1553,(R u124 Z3096 124),(R u1 Z15 1)⟩,⟨Z615,(R u101 Z1934 101),Z3327,Z615⟩,⟨Z902,Z2371,Z3733,Z902⟩,⟨Z1220,(R u124 Z2682 124),Z4070,Z1220⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1627 u28 28) u30 30),(R u121 Z3143 121),(R u12 Z155 12)⟩,⟨Z702,(R u121 Z2096 121),Z3433,Z702⟩,⟨Z976,(R u44 Z2436 44),Z3830,Z976⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2748,Z4147,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z1751,(R Z3206 u122 122),(R u7 Z335 7)⟩,⟨Z778,(R u44 (R u12 Z2238 12) 44),Z3528,Z778⟩,⟨(R Z1075 u69 69),(R u121 Z2532 121),Z3886,(R Z1075 u69 69)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z2799,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩⟩,⟨⟨(R u12 Z454 12),(R Z1865 u108 108),(R u124 Z3291 124),(R u12 Z454 12)⟩,⟨Z868,Z2335,Z3617,Z868⟩,⟨(R u71 Z1167 71),Z2615,Z3993,(R u71 Z1167 71)⟩,⟨Z1530,(R u57 Z2920 57),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1562,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),(R u1 Z36 1)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u101 Z1939 101),Z3337,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z908,Z2375,Z3757,Z908⟩,⟨(R u57 Z1242 57),(R Z2696 u120 120),Z4107,(R u57 Z1242 57)⟩⟩,⟨⟨Z179,(R (R Z1631 u28 28) u64 64),Z3155,Z179⟩,⟨(R u7 Z719 7),(R Z2142 u58 58),Z3443,(R u7 Z719 7)⟩,⟨(R Z996 u28 28),Z2475,Z3861,(R Z996 u28 28)⟩,⟨Z1325,Z2770,Z4153,Z1325⟩⟩,⟨⟨(R u71 Z367 71),Z1756,Z3211,(R u71 Z367 71)⟩,⟨(R (R Z807 u76 76) u79 79),(R u37 Z2281 37),Z3563,(R (R Z807 u76 76) u79 79)⟩,⟨Z1123,(R Z2563 u58 58),Z3968,Z1123⟩,⟨(R u124 Z1435 124),Z2806,(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩,⟨⟨Z483,(R u37 Z1876 37),(R u124 Z3297 124),Z483⟩,⟨Z877,Z2345,Z3635,Z877⟩,⟨(R u71 Z1174 71),Z2626,Z4008,(R u71 Z1174 71)⟩,⟨Z1534,(R u57 Z2925 57),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1580 91),(R u57 Z3111 57),(R u1 Z45 1)⟩,⟨(R Z678 u30 30),Z2048,Z3375,(R Z678 u30 30)⟩,⟨Z924,Z2381,Z3778,Z924⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u101 Z2729 101),Z4112,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R Z272 u5 5),Z1654,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z272 u5 5)⟩,⟨Z761,(R (R Z2164 u108 108) u122 122),Z3458,Z761⟩,⟨Z1032,(R Z2487 u108 108),Z3874,Z1032⟩,⟨(R Z1338 u122 122),(R Z2776 u56 56),(R (R Z4158 u56 56) u120 120),(R Z1338 u122 122)⟩⟩,⟨⟨Z386,(R Z1763 u97 97),(R Z3233 u64 64),Z386⟩,⟨(R u65 Z843 65),(R u101 Z2304 101),Z3569,(R u65 Z843 65)⟩,⟨Z1127,Z2570,Z3975,Z1127⟩,⟨(R Z1472 u30 30),(R (R Z2830 u39 39) u56 56),(R Z1472 u30 30),(R Z1472 u30 30)⟩⟩,⟨⟨(R (R Z487 u73 73) u76 76),(R u101 Z1901 101),(R u124 Z3309 124),(R (R Z487 u73 73) u76 76)⟩,⟨Z882,Z2356,Z3665,Z882⟩,⟨Z1184,(R Z2645 u123 123),Z4022,Z1184⟩,⟨Z1538,(R u121 Z2939 121),Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u91 Z1592 91),(R u121 Z3136 121),(R u65 Z68 65)⟩,⟨Z693,(R u57 Z2070 57),Z3386,Z693⟩,⟨(R u91 Z958 91),Z2411,Z3816,(R u91 Z958 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u101 Z2738 101),Z4135,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1729,Z3198,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z772,(R (R Z2169 u108 108) u122 122),Z3515,Z772⟩,⟨Z1054,(R u121 Z2516 121),Z3879,Z1054⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2788,(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩⟩,⟨⟨(R u12 Z443 12),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z3258 u123 123),(R u12 Z443 12)⟩,⟨(R u65 Z856 65),(R u101 Z2316 101),Z3613,(R u65 Z856 65)⟩,⟨(R u7 Z1145 7),(R Z2591 u122 122),Z3981,(R u7 Z1145 7)⟩,⟨Z1496,(R (R Z2855 u103 103) u120 120),Z1496,Z1496⟩⟩,⟨⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R u37 Z1911 37),Z3319,(R (R u12 (R Z567 u11 11) 12) u28 28)⟩,⟨Z892,Z2366,Z3690,Z892⟩,⟨Z1199,Z2663,Z4029,Z1199⟩,⟨Z1542,(R u121 Z2944 121),Z1542,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1555,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z620 u5 5),(R u101 Z1936 101),Z3328,(R Z620 u5 5)⟩,⟨Z904,Z2372,Z3746,Z904⟩,⟨Z1222,(R u124 Z2687 124),Z4073,Z1222⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3144 121),(R u12 Z158 12)⟩,⟨Z704,(R u121 (R u107 Z2102 107) 121),Z3434,Z704⟩,⟨Z982,Z2437,Z3833,Z982⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2753,Z4148,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z1752,(R Z3207 u122 122),(R u7 Z337 7)⟩,⟨Z798,(R u44 (R u12 Z2241 12) 44),Z3531,Z798⟩,⟨(R Z1098 u30 30),(R Z2537 u97 97),Z3960,(R Z1098 u30 30)⟩,⟨(R u124 (R u91 Z1427 91) 124),(R Z2800 u120 120),(R u124 (R u91 Z1427 91) 124),(R u124 (R u91 Z1427 91) 124)⟩⟩,⟨⟨(R u12 Z456 12),(R Z1866 u108 108),Z3293,(R u12 Z456 12)⟩,⟨Z869,Z2339,Z3619,Z869⟩,⟨(R u71 Z1169 71),Z2616,(R (R Z3995 u56 56) u120 120),(R u71 Z1169 71)⟩,⟨Z1531,(R u57 Z2921 57),Z1531,Z1531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1563,Z3105,(R u1 Z39 1)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u101 Z1940 101),Z3339,(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨Z909,Z2378,Z3762,Z909⟩,⟨(R u57 Z1244 57),Z2700,Z4108,(R u57 Z1244 57)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3158,(R (R Z188 u67 67) u76 76)⟩,⟨(R u7 Z720 7),Z2148,Z3449,(R u7 Z720 7)⟩,⟨Z1017,(R Z2482 u108 108),Z3866,Z1017⟩,⟨Z1326,Z2771,(R (R Z4154 u56 56) u120 120),Z1326⟩⟩,⟨⟨(R u71 Z368 71),Z1758,Z3230,(R u71 Z368 71)⟩,⟨(R (R Z809 u76 76) u79 79),(R u37 Z2285 37),Z3564,(R (R Z809 u76 76) u79 79)⟩,⟨Z1124,(R Z2565 u58 58),Z3971,Z1124⟩,⟨(R u124 Z1438 124),Z2817,(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨Z484,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3300,Z484⟩,⟨Z878,Z2346,Z3651,Z878⟩,⟨Z1177,(R Z2641 u123 123),Z4010,Z1177⟩,⟨Z1535,(R u57 Z2927 57),Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1581,(R u57 Z3112 57),(R u65 Z63 65)⟩,⟨Z680,Z2055,Z3382,Z680⟩,⟨(R u91 Z945 91),Z2382,Z3780,(R u91 Z945 91)⟩,⟨(R u121 Z1268 121),(R u101 Z2732 101),Z4113,(R u121 Z1268 121)⟩⟩,⟨⟨Z287,Z1655,(R (R Z3183 u30 30) u58 58),Z287⟩,⟨(R u12 Z764 12),(R (R Z2166 u108 108) u122 122),Z3488,(R u12 Z764 12)⟩,⟨(R Z1046 u5 5),(R u57 Z2490 57),Z3875,(R Z1046 u5 5)⟩,⟨(R Z1339 u122 122),(R Z2777 u56 56),Z4160,(R Z1339 u122 122)⟩⟩,⟨⟨(R u1 Z404 1),Z1765,(R Z3234 u64 64),(R u1 Z404 1)⟩,⟨(R u65 Z847 65),(R u101 Z2307 101),Z3570,(R u65 Z847 65)⟩,⟨Z1128,Z2579,(R (R Z3976 u56 56) u120 120),Z1128⟩,⟨Z1489,Z2843,Z1489,Z1489⟩⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z3314 u120 120),(R (R Z488 u73 73) u76 76)⟩,⟨Z884,Z2361,Z3666,Z884⟩,⟨Z1187,Z2647,Z4025,Z1187⟩,⟨Z1539,(R u121 Z2940 121),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u91 Z1597 91),(R u121 Z3137 121),(R u65 Z69 65)⟩,⟨Z694,(R u57 Z2074 57),Z3388,Z694⟩,⟨(R Z966 u67 67),(R u107 Z2414 107),Z3817,(R Z966 u67 67)⟩,⟨(R u121 Z1279 121),(R u101 Z2740 101),(R (R Z4136 u56 56) u120 120),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1732,Z3199,(R u71 Z321 71)⟩,⟨Z774,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3521,Z774⟩,⟨Z1056,(R u121 Z2519 121),Z3880,Z1056⟩,⟨(R u91 (R u75 Z1381 75) 91),Z2796,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩⟩,⟨⟨Z446,Z1818,(R Z3259 u123 123),Z446⟩,⟨Z859,(R u101 Z2317 101),Z3614,Z859⟩,⟨(R u71 Z1161 71),(R Z2592 u122 122),Z3987,(R u71 Z1161 71)⟩,⟨Z1497,(R (R Z2856 u103 103) u120 120),Z1497,Z1497⟩⟩,⟨⟨Z602,(R u37 Z1912 37),Z3321,Z602⟩,⟨Z895,Z2367,Z3701,Z895⟩,⟨(R Z1205 u56 56),(R u124 Z2675 124),(R (R Z4030 u56 56) u120 120),(R Z1205 u56 56)⟩,⟨Z1543,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1543,Z1543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1556,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u65 Z22 65)⟩,⟨(R Z621 u5 5),(R u101 Z1937 101),Z3333,(R Z621 u5 5)⟩,⟨Z905,Z2373,Z3753,Z905⟩,⟨(R Z1233 u120 120),(R u124 Z2688 124),(R (R Z4075 u56 56) u120 120),(R Z1233 u120 120)⟩⟩,⟨⟨(R u12 Z159 12),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3149 121),(R u12 Z159 12)⟩,⟨(R u7 Z713 7),Z2117,Z3437,(R u7 Z713 7)⟩,⟨(R Z994 u28 28),(R Z2459 u64 64),Z3854,(R Z994 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2758,(R (R Z4149 u56 56) u120 120),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z360,Z1753,(R Z3209 u122 122),Z360⟩,⟨Z799,Z2276,Z3534,Z799⟩,⟨(R Z1101 u30 30),Z2541,Z3961,(R Z1101 u30 30)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z2802 u120 120),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩⟩,⟨⟨Z457,(R Z1868 u108 108),Z3294,Z457⟩,⟨Z873,Z2341,Z3620,Z873⟩,⟨(R u71 Z1171 71),Z2618,Z3997,(R u71 Z1171 71)⟩,⟨Z1532,(R u57 Z2922 57),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1568,(R u57 Z3106 57),(R u1 Z42 1)⟩,⟨Z652,(R u101 Z1941 101),Z3372,Z652⟩,⟨Z910,Z2379,Z3763,Z910⟩,⟨(R u57 Z1245 57),(R u37 Z2703 37),Z4109,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z269 u5 5),Z1651,(R (R Z3179 u58 58) u64 64),(R Z269 u5 5)⟩,⟨Z758,Z2150,Z3454,Z758⟩,⟨Z1025,(R Z2484 u108 108),Z3868,Z1025⟩,⟨(R Z1336 u122 122),Z2772,Z4156,(R Z1336 u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1759 u97 97),Z3231,(R u71 Z369 71)⟩,⟨Z811,(R u37 Z2291 37),Z3566,Z811⟩,⟨Z1125,(R Z2566 u58 58),Z3973,Z1125⟩,⟨(R Z1469 u30 30),Z2824,(R Z1469 u30 30),(R Z1469 u30 30)⟩⟩,⟨⟨Z485,(R u101 Z1891 101),(R u124 Z3302 124),Z485⟩,⟨Z879,Z2348,Z3661,Z879⟩,⟨Z1182,(R Z2642 u123 123),Z4011,Z1182⟩,⟨Z1536,(R u57 Z2928 57),Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u91 Z1586 91),(R u57 Z3118 57),(R u65 Z65 65)⟩,⟨Z685,(R (R Z2058 u103 103) u120 120),Z3384,Z685⟩,⟨(R u91 Z948 91),(R (R Z2404 u39 39) u43 43),Z3783,(R u91 Z948 91)⟩,⟨(R u121 Z1270 121),(R u101 Z2734 101),Z4133,(R u121 Z1270 121)⟩⟩,⟨⟨Z290,Z1712,(R (R (R Z3184 u30 30) u58 58) u64 64),Z290⟩,⟨Z768,(R (R Z2167 u108 108) u122 122),Z3510,Z768⟩,⟨(R Z1049 u5 5),(R u57 Z2493 57),Z3876,(R Z1049 u5 5)⟩,⟨(R Z1340 u122 122),Z2784,(R (R Z4163 u56 56) u120 120),(R Z1340 u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z3241,(R u1 Z405 1)⟩,⟨(R u65 Z849 65),(R u101 Z2310 101),Z3589,(R u65 Z849 65)⟩,⟨(R u7 Z1132 7),(R Z2588 u122 122),Z3978,(R u7 Z1132 7)⟩,⟨Z1494,Z2847,Z1494,Z1494⟩⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z1905,Z3317,(R (R Z490 u73 73) u76 76)⟩,⟨Z887,Z2362,Z3668,Z887⟩,⟨Z1193,Z2650,Z4027,Z1193⟩,⟨Z1540,(R u121 Z2941 121),Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1603 u79 79),(R u121 Z3138 121),(R u65 Z70 65)⟩,⟨Z695,(R (R Z2086 u33 33) u43 43),Z3390,Z695⟩,⟨Z970,(R (R Z2432 u79 79) u103 103),Z3823,Z970⟩,⟨Z1288,(R u101 Z2742 101),Z4138,Z1288⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R Z1734 u33 33),Z3200,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R u12 Z775 12),(R u44 Z2234 44),Z3524,(R u12 Z775 12)⟩,⟨Z1058,(R u121 Z2523 121),Z3881,Z1058⟩,⟨(R (R u91 Z1389 91) u123 123),Z2797,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R u12 Z451 12),Z1847,(R Z3260 u123 123),(R u12 Z451 12)⟩,⟨Z864,Z2329,Z3615,Z864⟩,⟨(R u71 Z1163 71),(R Z2593 u122 122),Z3990,(R u71 Z1163 71)⟩,⟨Z1498,(R (R Z2857 u103 103) u120 120),Z1498,Z1498⟩⟩,⟨⟨Z605,(R u37 Z1913 37),Z3322,Z605⟩,⟨Z897,Z2368,Z3703,Z897⟩,⟨Z1209,Z2676,Z4059,Z1209⟩,⟨Z1544,(R u57 Z3010 57),Z1544,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1557,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨Z635,(R u101 Z1938 101),Z3335,Z635⟩,⟨Z907,Z2374,Z3756,Z907⟩,⟨Z1235,(R u124 Z2693 124),Z4105,Z1235⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z1630 u30 30) u64 64),(R u121 Z3150 121),(R u12 Z161 12)⟩,⟨(R u7 Z714 7),Z2135,Z3439,(R u7 Z714 7)⟩,⟨(R Z995 u28 28),Z2464,Z3855,(R Z995 u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2762,Z4151,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z1755,(R Z3210 u122 122),(R u71 Z366 71)⟩,⟨(R (R Z805 u76 76) u79 79),(R u37 Z2278 37),Z3545,(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1102 u30 30),Z2547,Z3962,(R Z1102 u30 30)⟩,⟨(R u124 Z1433 124),(R Z2803 u120 120),(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨Z460,(R Z1870 u108 108),(R u124 Z3296 124),Z460⟩,⟨Z875,Z2343,Z3632,Z875⟩,⟨(R u71 Z1172 71),Z2623,Z3999,(R u71 Z1172 71)⟩,⟨Z1533,(R u57 Z2923 57),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1579 u27 27),(R u57 Z3110 57),(R u1 Z44 1)⟩,⟨(R Z675 u30 30),(R (R Z2034 u39 39) u56 56),Z3373,(R Z675 u30 30)⟩,⟨Z917,Z2380,Z3776,Z917⟩,⟨(R u57 Z1254 57),(R u37 Z2710 37),(R (R Z4110 u56 56) u120 120),(R u57 Z1254 57)⟩⟩,⟨⟨(R Z270 u5 5),Z1653,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z270 u5 5)⟩,⟨(R u12 Z759 12),Z2161,Z3456,(R u12 Z759 12)⟩,⟨Z1028,(R Z2486 u108 108),Z3873,Z1028⟩,⟨(R Z1337 u122 122),Z2773,Z4157,(R Z1337 u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1761 u97 97),(R Z3232 u64 64),(R u71 Z370 71)⟩,⟨(R u65 Z840 65),Z2299,Z3568,(R u65 Z840 65)⟩,⟨Z1126,(R Z2567 u58 58),Z3974,Z1126⟩,⟨(R Z1470 u30 30),(R (R Z2829 u39 39) u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨Z486,(R u101 Z1892 101),(R u124 Z3303 124),Z486⟩,⟨Z880,Z2351,Z3663,Z880⟩,⟨Z1183,(R Z2644 u123 123),(R (R Z4013 u56 56) u120 120),Z1183⟩,⟨Z1537,(R (R u57 Z2929 57) u58 58),Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u91 Z1590 91),(R u121 Z3132 121),(R u65 Z66 65)⟩,⟨Z690,Z2064,Z3385,Z690⟩,⟨(R u91 Z952 91),(R u107 Z2409 107),Z3784,(R u91 Z952 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u101 Z2736 101),Z4134,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z293,Z1724,Z3187,Z293⟩,⟨(R u12 Z770 12),(R Z2168 u122 122),Z3512,(R u12 Z770 12)⟩,⟨Z1051,(R u57 Z2499 57),Z3877,Z1051⟩,⟨(R u91 (R u75 Z1373 75) 91),Z2786,(R (R Z4164 u56 56) u120 120),(R u91 (R u75 Z1373 75) 91)⟩⟩,⟨⟨Z440,(R u107 Z1799 107),Z3247,Z440⟩,⟨(R u65 Z853 65),(R u101 Z2311 101),Z3610,(R u65 Z853 65)⟩,⟨(R u7 Z1137 7),(R Z2589 u122 122),Z3980,(R u7 Z1137 7)⟩,⟨Z1495,(R (R Z2853 u103 103) u120 120),Z1495,Z1495⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R u37 Z1909 37),Z3318,(R u44 (R u12 Z559 12) 44)⟩,⟨Z891,Z2365,Z3670,Z891⟩,⟨Z1196,Z2651,Z4028,Z1196⟩,⟨Z1541,(R u121 Z2942 121),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1606,(R u121 Z3142 121),(R u65 Z71 65)⟩,⟨Z699,(R u121 (R u107 Z2093 107) 121),Z3395,Z699⟩,⟨Z971,Z2435,Z3824,Z971⟩,⟨(R (R Z1309 u28 28) u30 30),(R u101 Z2745 101),Z4139,(R (R Z1309 u28 28) u30 30)⟩⟩,⟨⟨Z334,Z1749,(R Z3205 u122 122),Z334⟩,⟨(R u12 Z777 12),(R u44 (R u12 Z2236 12) 44),Z3525,(R u12 Z777 12)⟩,⟨(R Z1072 u69 69),(R u121 Z2529 121),Z3882,(R Z1072 u69 69)⟩,⟨(R u91 Z1421 91),Z2798,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R u12 Z452 12),Z1850,(R Z3262 u123 123),(R u12 Z452 12)⟩,⟨Z866,Z2332,Z3616,Z866⟩,⟨(R u71 Z1165 71),Z2594,Z3992,(R u71 Z1165 71)⟩,⟨Z1499,(R u57 Z2919 57),Z1499,Z1499⟩⟩,⟨⟨Z609,(R u101 Z1932 101),Z3324,Z609⟩,⟨Z899,Z2370,Z3713,Z899⟩,⟨Z1210,(R u124 Z2681 124),(R (R Z4061 u56 56) u120 120),Z1210⟩,⟨Z1546,(R (R (R Z3024 u27 27) u43 43) u60 60),Z1546,Z1546⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2462515 ok2462515)
