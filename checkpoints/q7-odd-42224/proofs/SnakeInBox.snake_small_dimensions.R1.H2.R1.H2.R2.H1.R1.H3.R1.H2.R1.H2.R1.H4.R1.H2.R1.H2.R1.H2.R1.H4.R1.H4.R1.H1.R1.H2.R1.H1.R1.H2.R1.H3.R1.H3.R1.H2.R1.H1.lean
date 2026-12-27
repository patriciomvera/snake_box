import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 8707854109071898083468) (lf 7449976881)) (node (node (lf 42334217805837) (lf 14228652116) (lf 42334217805837) (lf 42334217805837)) (lf 8707709976289488486540) (lf 9076798001593970114710) (lf 139105067180221)) (node (lf 5838659603) (lf 138001528610971) (lf 69825498701911) (lf 3244315)) (node (lf 12819112095) (lf 46734412128261) (lf 9076843046387410583718) (lf 3457353))) (node (node (node (lf 4630618117) (lf 1572999) (lf 4630618117) (lf 4630618117)) (lf 26940786663433) (lf 1008921229322191048) (lf 1666398940256026706)) (node (node (lf 1433759) (lf 2064451) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 136903762043033) (lf 17114833089)) (node (lf 10268893321) (lf 106115557187741) (lf 12986944728738332016672) (lf 3227943)) (node (lf 53328528744465) (lf 8412670172895966150788) (lf 128108608659625) (lf 3490133))) (node (node (node (lf 581639) (lf 117657945423896) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 1744981) (lf 974951)) (node (node (lf 14026940553) (lf 16644751446) (lf 14026940553) (lf 14026940553)) (lf 106114751783081) (lf 16846135515) (lf 3326211)) (node (lf 120409073885339) (lf 8523341871) (lf 15772442787) (lf 3375413)) (node (lf 11476983971) (lf 99135754527527676485861384) (lf 15906726115) (lf 3490145))) (node (node (node (lf 110511187370117) (lf 126455112319016) (lf 110511187370117) (lf 110511187370117)) (lf 33538124898341) (lf 972894631594852500) (lf 8523833435)) (node (lf 86321931657363) (lf 170432221659158) (lf 121510733455517) (lf 3244303)) (node (lf 6936696433977169445004) (lf 12953460897) (lf 1062977070778040516) (lf 3522875)) (node (lf 6778363941) (lf 1053962173398220994) (lf 139104127639725) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 6912532515) (lf 909391) (lf 7315529777)) (node (node (lf 86321394720901) (lf 15436611686) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 53332287348809) (lf 2089087)) (node (lf 118207768879251) (lf 9224227824150620029098) (lf 69825364418591) (lf 3391773)) (node (lf 14966579355) (lf 97926681079912863791333380) (lf 7047274597) (lf 3195211))) (node (node (node (lf 10000343173) (lf 1695879) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 6107603027) (lf 2023603)) (node (node (lf 5435957261) (lf 125357748158536) (lf 5435957261) (lf 5435957261)) (lf 16040583343) (lf 136903762026697) (lf 16980385985)) (node (lf 32437673631771) (lf 139100906021021) (lf 1859683) (lf 3424553)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 136904835899593) (lf 3424599))) (node (node (node (lf 1630343) (lf 12886179868) (lf 1630343) (lf 1630343)) (lf 10994736881380318601250) (lf 1531272257522516036) (lf 16712130775)) (node (node (lf 7674638256168252833928) (lf 16913268832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 14967070875) (lf 3482023)) (node (lf 981871590655615122) (lf 106115691405471) (lf 55531981545509) (lf 3506485)) (node (lf 24741763391523) (lf 8560262142083443769540) (lf 15772442795) (lf 3375461))) (node (node (node (lf 110512261243017) (lf 12886310956) (lf 110512261243017) (lf 110512261243017)) (lf 90673421238059478307651620) (lf 47834326425623) (lf 16980599019)) (node (lf 117108525703317) (lf 16711688361) (lf 139103053717709) (lf 3457297)) (node (lf 8117414157133615890572) (lf 811075) (lf 1062977070777794724) (lf 3326269)) (node (lf 125905692565667) (lf 5167947789) (lf 139104127393965) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 1958095) (lf 1657385143260282928)) (node (node (lf 112710479093893) (lf 13423370312) (lf 112710479093893) (lf 112710479093893)) (lf 4228243499) (lf 53332287332377) (lf 14093884496544902529118)) (node (lf 1253401) (lf 9224227823600260169882) (lf 1843297) (lf 3522845)) (node (lf 8191210140627843104918) (lf 125908377215173) (lf 7047274537) (lf 3342667))) (node (node (node (lf 11074117765) (lf 2031751) (lf 11074117765) (lf 11074117765)) (lf 11879653543) (lf 102157552558725185994768402) (lf 1859795)) (node (node (lf 5436088337) (lf 2031695) (lf 5436088337) (lf 5436088337)) (lf 3288719401) (lf 9150593986187843141784) (lf 3162371)) (node (lf 50029859659795) (lf 139100905906333) (lf 7181492323) (lf 3195179)) (node (lf 1335331) (lf 8486430125394151096454) (lf 1049465172316979368) (lf 3359067))) (node (node (node (lf 40134925950981) (lf 16912711708) (lf 40134925950981) (lf 40134925950981)) (lf 102816082649251) (lf 121510330785989) (lf 2040055)) (node (node (lf 10134659219) (lf 16913301604) (lf 10134659219) (lf 10134659219)) (lf 20670021668) (lf 53332555817045) (lf 3211529)) (node (lf 10478164998020239958042) (lf 1144019871287591070) (lf 13134568226422340206628) (lf 3424567)) (node (lf 6778298403) (lf 8560262142083443769480) (lf 7315742765) (lf 3506533))) (node (node (node (lf 7379454317793297612932) (lf 125356808634426) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318390292621) (lf 103367511432038939215052822) (lf 17114816699)) (node (lf 954846693886673028) (lf 16644571304) (lf 9298167940976811344076) (lf 3326231)) (node (lf 2080595991) (lf 1859779) (lf 108203214782563847118798886) (lf 3178821)) (node (lf 125905692565637) (lf 14832771277) (lf 8523735147) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 10201653272) (lf 872488965) (lf 872488965)) (lf 1384489) (lf 6510223433) (lf 974931)) (node (node (lf 253969) (lf 15033983072) (lf 253969) (lf 253969)) (lf 7449600047) (lf 136903762043093) (lf 14093884494345342271550)) (node (lf 1261056275853262856) (lf 33539064438813) (lf 53332689952801) (lf 3178785)) (node (lf 53328528793625) (lf 125907840311429) (lf 57731139051561) (lf 3375445))) (node (node (node (lf 13221798021) (lf 12886147096) (lf 13221798021) (lf 13221798021)) (lf 1400875) (lf 14698602707) (lf 2023543)) (node (node (lf 10805715085) (lf 117661971955796) (lf 10805715085) (lf 10805715085)) (lf 3288670225) (lf 6376087579) (lf 3252619)) (node (lf 10404369013426501148690) (lf 4228341791) (lf 15772459235) (lf 3457325)) (node (lf 11208532131) (lf 40136939708425) (lf 7315742763) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 116559507521576) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064422562) (lf 121510599237781) (lf 2040025)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 20670021668) (lf 53332555702301) (lf 3260685)) (node (lf 121506840682651) (lf 12953575585) (lf 130307497681061) (lf 3359035)) (node (lf 2751766533) (lf 1794253) (lf 7315497005) (lf 3424615))) (node (node (node (lf 42334217707533) (lf 1597632) (lf 42334217707533) (lf 42334217707533)) (lf 130303739125901) (lf 8191327264458147414166) (lf 16980599021)) (node (lf 2080579607) (lf 11585104751533025091610) (lf 9298167940976408625308) (lf 3473689)) (node (lf 6375596055) (lf 55531042054213) (lf 131407277777095) (lf 3342663)) (node (lf 1026915284114751620) (lf 13758931085) (lf 131407411994799) (lf 3359091))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (lf 3154452519) (lf 663631) (lf 7449944145)) (node (node (lf 9887652997286160605188) (lf 14362869846) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8707709974640019669132) (lf 1777753) (lf 16980484317)) (node (lf 5838725143) (lf 102816351084699) (lf 53332690001951) (lf 3277083)) (node (lf 14966595743) (lf 55530505150469) (lf 9076870068535266164902) (lf 3490121))) (node (node (node (lf 4630814725) (lf 1597575) (lf 4630814725) (lf 4630814725)) (lf 57727112241161) (lf 1008921229322190992) (lf 2056439)) (node (node (lf 927837191354318982) (lf 2064579) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 123709622493385) (lf 17114800321)) (node (lf 14563877013) (lf 139101174472891) (lf 12986944727638820388896) (lf 3309863)) (node (lf 10625473221738958618640) (lf 1630279) (lf 136904835915977) (lf 3539285))) (node (node (node (lf 1122439) (lf 16644243480) (lf 1122439) (lf 1122439)) (lf 58827831894059) (lf 51132995625029) (lf 974935)) (node (node (lf 11879587985) (lf 16913186902) (lf 11879587985) (lf 11879587985)) (lf 106114751766697) (lf 14832853147) (lf 3350935)) (node (lf 102815008776339) (lf 8523341855) (lf 8634112179769926238370) (lf 3391797)) (node (lf 15235113123) (lf 128107132035271) (lf 15906726059) (lf 3514795))) (node (node (node (lf 110512261111941) (lf 16644374568) (lf 110512261111941) (lf 110512261111941)) (lf 33538393350181) (lf 990909030104334484) (lf 8523833403)) (node (lf 117108257235091) (lf 170432221462550) (lf 139103053766813) (lf 3260687)) (node (lf 8117414157133615939732) (lf 565315) (lf 1062977070778040484) (lf 3244349)) (node (lf 6778298373) (lf 1679437) (lf 139104127590605) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 6912598055) (lf 1712335) (lf 7047094321)) (node (node (lf 95117487743109) (lf 2031808) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 53332287348761) (lf 69827243663455)) (node (lf 711652314142883974) (lf 9224227824150620029082) (lf 9371954918371161194702) (lf 3440925)) (node (lf 12819095703) (lf 117111747322053) (lf 57731273498697) (lf 3244363))) (node (node (node (lf 11074084997) (lf 14362402902) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 5704933395) (lf 2056419)) (node (node (lf 2214731785) (lf 16644636744) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 119311307448473) (lf 16711950529)) (node (lf 32437539397651) (lf 106115557073053) (lf 6913040483) (lf 3457321)) (node (lf 106113677893785) (lf 98531217821735768159698950) (lf 136904835899561) (lf 3473751))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 1531274456545771588) (lf 17114783975)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 14698569883) (lf 3514795)) (node (lf 981886983952621714) (lf 140200686117051) (lf 57731139018789) (lf 3522869)) (node (lf 2751766563) (lf 7969930299079227113608) (lf 9224444023324234498218) (lf 3391845))) (node (node (node (lf 6198790635083801870468) (lf 16644407340) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 90673421184014633310388236) (lf 103367511432038939215151174) (lf 16980599003)) (node (lf 117108257235077) (lf 16711688345) (lf 121510330736797) (lf 3391763)) (node (lf 2214846487) (lf 1614019) (lf 1892455) (lf 3277119)) (node (lf 95119098552453) (lf 7315496973) (lf 1067481769849749676) (lf 3375473)))) (node (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (lf 127005338443943) (lf 1712209) (lf 1657385142991847472)) (node (node (lf 112711552966797) (lf 14227767363) (lf 112711552966797) (lf 112711552966797)) (lf 7449468971) (lf 48933972287513) (lf 14093884496544902529086)) (node (lf 18143619768329) (lf 1548349) (lf 53332690051153) (lf 3359007)) (node (lf 1318945) (lf 117111478853765) (lf 57731273269289) (lf 3440973))) (node (node (node (lf 13221601413) (lf 2064391) (lf 13221601413) (lf 13221601413)) (lf 11342749833) (lf 14430150867) (lf 1859763)) (node (node (lf 5436219409) (lf 2031823) (lf 5436219409) (lf 5436219409)) (lf 26941055115281) (lf 9150593986187708924056) (lf 3187075)) (node (lf 10404224882845128286226) (lf 1135012671898615964) (lf 6913024035) (lf 3244331)) (node (lf 2617548835) (lf 8486466157489704943750) (lf 1117020816129196200) (lf 3539291))) (node (node (node (lf 22541666230281) (lf 12886278184) (lf 22541666230281) (lf 22541666230281)) (lf 129205167055019) (lf 121510330785941) (lf 16712130777)) (node (node (lf 10403094675) (lf 139653278580836) (lf 10403094675) (lf 10403094675)) (lf 2523196) (lf 53332555816989) (lf 3227913)) (node (lf 10478164998020239958028) (lf 12953575585) (lf 13134550210374361710628) (lf 3473719)) (node (lf 3020234789) (lf 8560262142083443753096) (lf 59930565189677) (lf 3539301))) (node (node (node (lf 1155085) (lf 16644522042) (lf 1155085) (lf 1155085)) (lf 103915460059301) (lf 119311441748167) (lf 16846250171)) (node (lf 1237015) (lf 16644374680) (lf 8265136760400524181660) (lf 3375385)) (node (lf 4228112411) (lf 1613893) (lf 108203214755541699262988326) (lf 3211591)) (node (lf 774711505958748292) (lf 15906513101) (lf 8523735143) (lf 3482023)))) (node (node (node (node (lf 2483101701) (lf 10470088732) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 53331750363153) (lf 1007715)) (node (node (lf 9961593105864873607174) (lf 15301640259) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 119311441764505) (lf 17114816751)) (node (lf 10330573015638421454856) (lf 4094009373) (lf 12986944728738600517712) (lf 3277089)) (node (lf 18143888220177) (lf 125908377182341) (lf 7047028777) (lf 3391829))) (node (node (node (lf 73735) (lf 13087473688) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 14430134419) (lf 8523800679)) (node (node (lf 11879456909) (lf 16644735060) (lf 11879456909) (lf 11879456909)) (lf 11215841098488869093392) (lf 104576584825608357357961242) (lf 3260675)) (node (lf 102815008792731) (lf 8523341883) (lf 15369789603) (lf 3522861)) (node (lf 11476967587) (lf 99135754527527676485877828) (lf 7449960547) (lf 3408225))) (node (node (node (lf 79791760533807327459983364) (lf 117659019165736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1417261) (lf 121510330671253) (lf 16712016089)) (node (node (lf 12013723795) (lf 2064632) (lf 12013723795) (lf 12013723795)) (lf 4228177943) (lf 12839352759550854397980) (lf 3326221)) (node (lf 86322065875085) (lf 1581245) (lf 130307766132933) (lf 3391803)) (node (lf 6778331173) (lf 1794243) (lf 59930162339885) (lf 3457383))) (node (node (node (lf 24740957888517) (lf 13423345736) (lf 24740957888517) (lf 24740957888517)) (lf 130303739076749) (lf 9076798002144061571222) (lf 16980599005)) (node (lf 47830836387863) (lf 11585104751532957843482) (lf 1826911) (lf 3490073)) (node (lf 6375858207) (lf 46734143692805) (lf 9076870068535266394310) (lf 3375433)) (node (lf 1026915284316102788) (lf 15906611405) (lf 1144045712696787118) (lf 3391859))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 647239) (lf 7449944113)) (node (node (lf 9887797112474236461060) (lf 15033958496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488437388) (lf 53332287348821) (lf 16980353213)) (node (lf 84023517438318590189256710) (lf 138001260044443) (lf 69825498701855) (lf 3326235)) (node (lf 10671579287) (lf 55531042021381) (lf 9076870067985174806694) (lf 3539273))) (node (node (node (lf 9592613182895642705925) (lf 13422362631) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 57727112224777) (lf 1728595) (lf 2023651)) (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 136904298930389) (lf 16980582625)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 15101305041) (lf 3375401)) (node (lf 88521357631641) (lf 56630687899719) (lf 136904835915945) (lf 3359063))) (node (node (node (lf 1237127) (lf 16912678936) (lf 1237127) (lf 1237127)) (lf 10994520702001000833058) (lf 12544200349672429731908) (lf 17114800375)) (node (node (lf 14027071633) (lf 139652339056726) (lf 14027071633) (lf 14027071633)) (lf 97318390276241) (lf 14967070931) (lf 3424517)) (node (lf 120409073901723) (lf 11732696719070832476190) (lf 1876069) (lf 3424565)) (node (lf 8338730055520019054755) (lf 128107668906183) (lf 16846282987) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 16912810024) (lf 110511187435657) (lf 110511187435657)) (lf 59927477755949) (lf 990910679573102740) (lf 8255135803)) (node (lf 117108525670547) (lf 1396180759831953430) (lf 139103322218709) (lf 3293455)) (node (lf 8117414157133615939724) (lf 581699) (lf 1044961022799544484) (lf 3277117)) (node (lf 95119098552483) (lf 6241787981) (lf 139104127590573) (lf 3441003)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 1695943) (lf 1657385143260479568)) (node (node (lf 95118293082253) (lf 2064576) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 48934106505241) (lf 69827243663423)) (node (lf 963853893275631750) (lf 9224227824150619963546) (lf 9371954918371161129118) (lf 3473693)) (node (lf 14966579351) (lf 125907840344261) (lf 57731273498665) (lf 3260747))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 6107619411) (lf 2056403)) (node (node (lf 3288473609) (lf 16913072200) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 136903762026649) (lf 139654890193120)) (node (lf 50029725442067) (lf 139101174472877) (lf 7181475939) (lf 3506473)) (node (lf 106113677893777) (lf 127008023060679) (lf 128108474212521) (lf 3490135))) (node (node (node (lf 22541666164741) (lf 13892812828) (lf 22541666164741) (lf 22541666164741)) (lf 102815948431523) (lf 1531274456747122756) (lf 16577781975)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 9224371956933029675162) (lf 3547567)) (node (lf 1286173) (lf 140200551866543) (lf 59930162274341) (lf 3359031)) (node (lf 55528088969251) (lf 8560226109437932765320) (lf 1941613) (lf 3424613))) (node (node (node (lf 7379382255801213173892) (lf 16912842796) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307602444) (lf 103367511432038939215151126) (lf 16980598971)) (node (lf 117108525670533) (lf 16711491737) (lf 139103053717661) (lf 3490067)) (node (lf 4228128799) (lf 1630403) (lf 61029808365639) (lf 3350935)) (node (lf 125905692598437) (lf 100344827939109294114897932) (lf 1957999) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3506559) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 53331750395977) (lf 1657384043480219696)) (node (node (lf 918820095555379332) (lf 14362894422) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243495) (lf 53332287234073) (lf 14093884496544902398014)) (node (lf 48929945346057) (lf 4094124077) (lf 53332690051105) (lf 3440927)) (node (lf 18144022470681) (lf 125907571875973) (lf 7047258185) (lf 3457357))) (node (node (node (lf 11074183301) (lf 2064519) (lf 11074183301) (lf 11074183301)) (lf 15637749925) (lf 14698586323) (lf 1728691)) (node (node (lf 82209907429036952849055752) (lf 2064463) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288703017) (lf 1794139) (lf 3195139)) (node (lf 10404368998033204142098) (lf 1564735) (lf 106993846205060452603936802) (lf 3309867)) (node (lf 2886000675) (lf 1646665) (lf 1117020815994978472) (lf 3178845))) (node (node (node (lf 40133852274697) (lf 11274838056) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022243) (lf 117112149942421) (lf 16712016089)) (node (node (lf 12013707411) (lf 16644882534) (lf 12013707411) (lf 12013707411)) (lf 2523172) (lf 53332555767885) (lf 3326217)) (node (lf 88521223397525) (lf 1581247) (lf 13134568224772871192612) (lf 3506487)) (node (lf 24741763391493) (lf 12175328519692063703106) (lf 7315693645) (lf 3359079))) (node (node (node (lf 24740152582149) (lf 16912957498) (lf 24740152582149) (lf 24740152582149)) (lf 95119232770189) (lf 122610110881991) (lf 16846119099)) (node (lf 1677910035) (lf 1531963) (lf 9298167940976811344028) (lf 3408153)) (node (lf 6375596059) (lf 46734412161093) (lf 108203214782563847118569510) (lf 3227975)) (node (lf 1026915284316102818) (lf 14832738501) (lf 7449927727) (lf 3506545)))) (node (node (node (node (lf 4630585349) (lf 11274616839) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 6510223377) (lf 1007699)) (node (node (lf 1302673) (lf 2031683) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 136903762043081) (lf 17114718399)) (node (lf 1261056276323049480) (lf 1423171021246398492) (lf 12986944728738600517664) (lf 3162407)) (node (lf 53328528777241) (lf 7822338331541218279556) (lf 136904835916005) (lf 3424597))) (node (node (node (lf 188423) (lf 109961363914776) (lf 188423) (lf 188423)) (lf 32438613270563) (lf 14698569875) (lf 8523800663)) (node (node (lf 14026940557) (lf 16913170516) (lf 14026940557) (lf 14026940557)) (lf 97318524526761) (lf 14967087323) (lf 3285391)) (node (lf 102814874558611) (lf 69823216705583) (lf 15772475619) (lf 3178801)) (node (lf 12013838499) (lf 99135164195684672269221896) (lf 109412288176133265261609002) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 123156577386536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 33538393350187) (lf 990910679573217476) (lf 2056315)) (node (node (lf 12013756563) (lf 17047683198) (lf 12013756563) (lf 12013756563)) (lf 7986470951) (lf 123709890978005) (lf 3162383)) (node (lf 121506572230805) (lf 1581233) (lf 130307766132901) (lf 3440955)) (node (lf 55528088969221) (lf 1925315) (lf 139104127639781) (lf 3506535))) (node (node (node (lf 42333143932933) (lf 1572943) (lf 42333143932933) (lf 42333143932933)) (lf 6936768500368374268044) (lf 9076770979996205891734) (lf 16980598973)) (node (lf 5838675991) (lf 105015911276699) (lf 53332690034775) (lf 3522841)) (node (lf 86441664369572614550798358) (lf 55530236715013) (lf 9076870068535266394278) (lf 3408201)) (node (lf 1368103) (lf 14832738445) (lf 1144045712428351662) (lf 3506547))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 6912548903) (lf 778319) (lf 7449747505)) (node (node (lf 9887797121270329483268) (lf 15302393956) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 48934106603545) (lf 1139548160517701820)) (node (lf 87421443301523) (lf 7010609527555859234970) (lf 69825364451415) (lf 3375389)) (node (lf 12819095707) (lf 97926090784102505085681668) (lf 1908841) (lf 3162443))) (node (node (node (lf 9463472261) (lf 13422878792) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929636) (lf 5839167571) (lf 2023635)) (node (node (lf 1140957193) (lf 117661166649416) (lf 1140957193) (lf 1140957193)) (lf 16040452263) (lf 123709622493337) (lf 16980582593)) (node (lf 1269787) (lf 139100906021037) (lf 8302034753247350751392) (lf 3408169)) (node (lf 106113677910173) (lf 98530627489893313900199942) (lf 128108608430249) (lf 3408215))) (node (node (node (lf 1368199) (lf 139648178307096) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 1531274456747122770) (lf 16712130791)) (node (node (lf 14027202705) (lf 16644833376) (lf 14027202705) (lf 14027202705)) (lf 106114751766673) (lf 16846151899) (lf 3449251)) (node (lf 120409073868947) (lf 106115691405487) (lf 57731139264581) (lf 3473717)) (node (lf 1351717) (lf 128107668971721) (lf 16040943787) (lf 3309923))) (node (node (node (lf 110512261177481) (lf 139649252048936) (lf 110512261177481) (lf 110512261177481)) (lf 59926403915789) (lf 1761367) (lf 17114833147)) (node (lf 86321931657349) (lf 12953395353) (lf 123709890928797) (lf 3326223)) (node (lf 8117414155484147122316) (lf 680003) (lf 1062975421309026468) (lf 3309885)) (node (lf 125905424130211) (lf 6241755205) (lf 130307497500845) (lf 3457387)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 96218610196643) (lf 1827023) (lf 1657385143260479536)) (node (node (lf 95118293049477) (lf 17047224446) (lf 95118293049477) (lf 95118293049477)) (lf 3154468903) (lf 53332287332425) (lf 69826438225983)) (node (lf 963857191810515078) (lf 9224218816401005428890) (lf 9371950412022486253726) (lf 3490077)) (node (lf 14966841503) (lf 112713432342661) (lf 7047274569) (lf 3293515))) (node (node (node (lf 10000375941) (lf 2031623) (lf 10000375941) (lf 10000375941)) (lf 11342766245) (lf 5839151123) (lf 2056371)) (node (node (lf 5435957257) (lf 15033172047) (lf 5435957257) (lf 5435957257)) (lf 3288719405) (lf 136903761928345) (lf 139654889996480)) (node (lf 50031738724379) (lf 139101174472861) (lf 6778806307) (lf 3522857)) (node (lf 8265006124671624741008) (lf 7896134315035445444742) (lf 136904835670185) (lf 3539287))) (node (node (node (lf 40133852209157) (lf 16644276252) (lf 40133852209157) (lf 40133852209157)) (lf 129205167038635) (lf 119311307530437) (lf 1144050661371723990)) (node (node (lf 1234031379621265427) (lf 16644866148) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 102266595197074) (lf 1810525) (lf 3178761)) (node (lf 10478164982626875817996) (lf 140200551866527) (lf 13134568226422340206660) (lf 3408183)) (node (lf 3020202019) (lf 8560262138234951729288) (lf 7315742821) (lf 3457381))) (node (node (node (lf 7379454313395251101828) (lf 12886425658) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318390292645) (lf 103367511405016791359471638) (lf 17114816731)) (node (lf 702645114753925252) (lf 12886278296) (lf 139103053652125) (lf 3211543)) (node (lf 6375612447) (lf 1728707) (lf 108203214782563847118798918) (lf 3547567)) (node (lf 125905424130181) (lf 14027432133) (lf 7449960551) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (lf 1035923583015338118) (lf 6510223437) (lf 1007735)) (node (node (lf 918828891648401540) (lf 15033172035) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 119311441764553) (lf 14093884496544365527102)) (node (lf 1261056276323049494) (lf 4094124061) (lf 53332690018385) (lf 3522847)) (node (lf 53328528793629) (lf 125908377247941) (lf 7047258153) (lf 3277139))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 14295916691) (lf 1126035161941164210)) (node (node (lf 9731940489) (lf 2064591) (lf 9731940489) (lf 9731940489)) (lf 3288702993) (lf 6376104027) (lf 3227907)) (node (lf 10404369013426501156891) (lf 4228341807) (lf 15504023779) (lf 3440941)) (node (lf 6644097059) (lf 44535120453701) (lf 1925227) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 109962437656616) (lf 40134926016521) (lf 40134926016521)) (lf 1053937981860438178) (lf 121510599237829) (lf 2040041)) (node (node (lf 14161191059) (lf 16913317990) (lf 14161191059) (lf 14161191059)) (lf 20670021668) (lf 53332555767837) (lf 3178765)) (node (lf 88521223397517) (lf 12953575601) (lf 13134568226422339960868) (lf 3522871)) (node (lf 55528357437477) (lf 1679555) (lf 7315693613) (lf 3408231))) (node (node (node (lf 24740957921293) (lf 1572931) (lf 24740957921293) (lf 24740957921293)) (lf 130303739125925) (lf 9076798002144061571270) (lf 9372081034554964132026)) (node (lf 47830433718291) (lf 11585104751533025091626) (lf 9298167940976811278492) (lf 3424537)) (node (lf 4228112407) (lf 55530505183301) (lf 135805726957799) (lf 3293511)) (node (lf 1026913085091496068) (lf 15906480325) (lf 8523735087) (lf 3539313)))) (node (node (node (node (lf 2483134469) (lf 1572871) (lf 2483134469) (lf 2483134469)) (lf 57727112241189) (lf 123709085524113) (lf 811091)) (node (node (lf 1433745) (lf 2031811) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 119311441666201) (lf 17114833145)) (node (lf 10268893333) (lf 106115557187757) (lf 12986944728738600452128) (lf 3211559)) (node (lf 53328528777233) (lf 8412634141899923931268) (lf 128108608659657) (lf 3473749))) (node (node (node (lf 319495) (lf 116558433779736) (lf 319495) (lf 319495)) (lf 58826892337187) (lf 8043744303020015894674) (lf 1040503)) (node (node (lf 11879456905) (lf 126458199326806) (lf 11879456905) (lf 11879456905)) (lf 106114751783085) (lf 14832853203) (lf 3293443)) (node (lf 120407060603027) (lf 69823216705567) (lf 15504007331) (lf 3244337)) (node (lf 15235063971) (lf 99135754527527676485877768) (lf 16040960235) (lf 3473761))) (node (node (node (lf 84122371432581) (lf 125355600674856) (lf 84122371432581) (lf 84122371432581)) (lf 59926672416811) (lf 990910679573217428) (lf 8523833451)) (node (node (lf 7748434236364146507923) (lf 17047715966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170432221659174) (lf 139103053766869) (lf 3211535)) (node (lf 121506572230797) (lf 1581217) (lf 130307497435301) (lf 3473723)) (node (lf 3020201989) (lf 1925339) (lf 130307900350637) (lf 3539303))) (node (node (node (lf 42334217674757) (lf 1695936) (lf 42334217674757) (lf 42334217674757)) (lf 8707709976289488486564) (lf 9076798002144061472918) (lf 139105067180253)) (node (lf 2080563219) (lf 105015911211163) (lf 69825498701915) (lf 3195163)) (node (lf 10805829783) (lf 55531042086981) (lf 8781695141208057757862) (lf 3424585)) (node (lf 2751782947) (lf 15906480269) (lf 7449976913) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x436022810c80e3010c03842a38546288a34cc40f0d3124a6022892894ab17cc529c52b0ae1294632683ad0af5293e21380fd08d90c36186809a949b18942b3421384260aaa35ac6b50001292e30686150be20ae449d49618f9e155a3b0c76f0ec11d6640687588187030c4b047f9901a1fe2524c24d0611291e33983088d6f04d400086b70e0129161fd83fd05011426339824f0611141e28485071275290e02b8718876f146c1db846a8e33026c0d186dd100a1c62520c64d125528fe2f6861288ff081c2f9857488f311e4313847e8ed707f416f46e38c9a0eb423f4345868a1dac04d430d8fd21b8a183c30d0c5e0c1a51ec4c109860c2a1d0c36b07411f5640687d494770eb423b4a3985aa1cac1134a37821211ea51ac427088d27e619089f8946717b43494a31897e12f423b4a2f87ea0fc41e442c185920b02516c619088d28ae213846e9453012c11444f98a6e15ea27ac4f907b213d2513c0f308f5289607984fb08f5288e2e38256944307bc2b14a1f83ca093413e4a1d811a06a40b446b1900a1ac40004a1b8512183a4acc0f502311b4e40086d28f5325643d44a1985a6243c22347918f220f5250bc491142528560ed859704592776295858d136627742a84a13823a28463a182d2941f17343434a0d89da117a505c433092e117a504c4df0999281e20d83be940b1ef42914a03883a02b430a44af895e16bc03483ce9403187422349ff81f203d447b49db83b60b523a2c37913b51cae3a2872a93fb127423d49fb81fa190c17049f9869204ec18349f78b5615924fac2c7057e028a39ec2bb0e7a026a4f9c19d13c127c60ce85228def1bdc40187bd13c312544f049ef892a271a37ec8030ded1b3636686fc8dbf1b7c04d49ed91ce1df24f5c743023927a6295856e93cf18b422e812308c5279604982828d931b24395472990061ca24f1c3f90acd278620c85228f171e2c1ea49df823a1cac3f986f893bb1f2c39349db8a56153a4ecc515022d275e1bc85950aad275626b89d084bf097c17b49d38aa6187c22449d1891e0de422649cf8cce273646e86a7111d271e0ce89c693970dcc22649c98926271e02c811c938b18ac2d68562938716842b1478d8bc6158a35ec3d50d7a1e3219bc203066e0b7a4e0c62d0716125c22e4259853e070412c46fb8f861bea4dfc3950ac926f618a890693770c9c12782829373166c20c83be936f14dc32683ad0b3e16024cfc6470b46267a4dac641040e0b7a4d9c58d040e089a4d8c2070b2608a23d2c4df136107ee40687a483eb07d400381fa8ed71b8c3f4876a936310d423149af8a6e0e442cf8564935b07bc1cd8564935710d422e480b901620343a049a98a7215824d3c0eb08c11e1e0308393079d1ace359878707a926962f985010c2d268e20e8614934316fc2fd82a905460c224cfc3ad12f618c42c04699831213242864697884e11b230bc6990c2e1a5a4cec66305ed266e47982d09333076c467479d90061e724cbc63f06760b824cac3910ac1264e2f9860c8f1318ac343470f875a1202365c78907a90d3e365870e869b0d341a780a293230cec447498f849a0c3a4c6c0e909da10cc22f4963868e258a4c5c5010d29262625580e90249261e4878448930b18d419a830a9307243c16b49818a6e15824bfc5e50ac51c26404870892fb1c2c1e783d1071a108a4bdc3ad0c9a11f24bcc1c1062125de3238649076525ae4b583ee92eb18942b149738c460c2a4b8c3910ac925be0f282bd041e08da4b6c74b05a925ae1e883cf0716108a4b4c01512cf0dac1b683ce92cb23cc2a949638692028a4b0c29b0302028a3a2c6c90e8d1c2e205840d07a1054e26b81530e161b1e363874505ad1c4636687108e731fcc39c42c18582028a4afc6150aae25763f687cb90121f2a4adc43508bd0fbe1e883cf07de0e824acc6c70f792526318853b129211824abc94d12aa20e2377c6ef0dff201c37f49398a461e6e49c879a92ab0ba44214953906e254617588628e63201c398494f929a218c1758852929b0bb4173888a929712bc25588ba9293038c00a47cd90061f324a3c5ab11552516257849f1181250e348894192621ee249fc33b0d2924f608b874d8e9a2034379493b81360f5436f88070f11113e318844f0ac91f063e187c0927320243dd4937886611f249ac9310fd51f6640187d88eaf1b343ab49338f9224c6406880a925f1f644018810925b19b431b47d58faa15c2495c5370b4215f2494c18501b2042a493c5010a39249629b857c924710cc23d492189da1a1a48fc8110ea3200c3a8491d915a1a9c43d491b9022246640187a8922f10d431b4915840e15c2489c2d30e971b343a54911886611da3a1c74310121bd2487c7a10e911fe63fc8620921b026c02e86dd100a1b3a485c64105c51b9e3bc86c381361b0c3734909811a028a483c1d305a124160f082d09207070410b490185d2215a47fc1db05a1229e25088a68f431b2c3d048fd850a0a040dd8258887b10f431b48fb901a1f5247cc80d0e9923de000809b0d6a201c36f46b980021ade35c86b691eb1544479c7470f9f1fcc3e748f190121e6a477c37f11db00041ea86b710021e2a475c6c70e8923a60a0830e91cf20243a1473d8dba201439e42ff864a0bfc14043dd87ba0052472c20b0bea15c2471c41709b2148a470c39108b9) (q (ReplayFast.packedGroup 6 0x1474291875109fe204434985f10a0a107449d4829823a045c02989ba8a271fac3e487990e4a165c3318a2d092218fc41485570aa21d441bf861f1022111c34a84d10a0a144c5254267941226441334077856601dc1364897892214440ce88969053165c2ab8363070a22bc02982b90459099e353890304ce2974440863f0cc628b452f887b12e627ec4da899705be220c414888892e7124443e8877103e1d3c3a8897311ce23c4408819903420b5434a86df0396076428a86b514c310ac2234a5f8cc628b431f849100b2166c20c889f01f203f4441864914be26d416f888903fa27b444385e50b3a14dc2b1857d038e17b416a880b0d2527b60ed837905aa27b41e04a5f80b2124440f87530ea225cc3c08811034226e434985f3107529763538a5b8d3e223a527c49d10f513e6009801100121ec2133c6a712061a7c440881f10d2124444782b50c7e198c51684f912e627ec4da899705be220c44480f303fa1e1c43d80590b3610645278a5b0d921e5405a822d04ce185252dc6f9139125ce3aa87510df620444e486950d2621ec27d85010bda17cc441882d111212741d685a312e513e63318a2d0c7e0ad443e8877103e06640d086c309f227ec4da899705be22bc441883b111203cc08981fd03aa1e1c43d859b137208b452cc72f0f0913e615a887d10ee1d4c3a8879510221a5434984ff0a0214642f685f30be2220c41688890f22176430a85870b36165c43d8887075a13e24c8c6a70d3e2642527c059132e03e4248883b149d295e4e3811c949f04744e389b8945b18fc10185f714470b7c48f869294131a9c41c4a0580621eca4ffc5d713ad271e3c086f892fb03d408b4977882e24ea377c4fb074611e2066c0cd026a1bbc08249738af6232e3188476912b067426b8491112a2682457c33b0c7e265c45182de8eef004c0088776912f047408b804d00a6225c26b8523089a100c1b188a3145a0b7a44bc897115e232c451882692d7016424a89b89147080c4514967802600443d949038d4e1a9444248bf847623da451c1ff1375227e08c874d132d0dee1bd844c91331d543cb846e912b106437e8a0491230ad430a48798c2a212e39487ee9077101437383aa905b191c32488be9057167429b85650ac60fdc037482981e607f43c348278c7e0b7a06cc18501b20112411c325011a09f240dc62d08bd20661268a470025142616685090021107e20f80c8901b0b84169880991ce1d3a403c6750999201623c847b0c9a0ec2401c5390c6d200616682cb07b51ffe1fd83f708c51f9e33a87e7061519c633883088ffb0c7c15f82c70ff5041e314897281bf0b3421b81070286037a3fdc963014604ec18347f385960c3a3f8c62d08c11fa631a84628aff15fc31285828fcf051c1ed47e58c6a0b2c3f1c36b08c51f8643f824f001221fc126824f00221ec23edc97d12cd1f1e3218976802b20b400a47c3906a1f0a3dbc8190f6d1ece41887b28f6320843d847ad90561eb23bbc81b0eed1db6413876c8d3b19ac48143e190520f821b6c04906d91436154869c873b10341ce4047808e14321d9c40d07650ebe20683ae876310341d843ab880a0eaa1d4c40507510e9e20283a687570d941d543a986ca0ea21d3c365074d0f8641183e08027004c1f0400980120f82008c01107c1005644c80148f87228c00a47b7907600523d9c89f00291ec643c80148f5b225400a4777909600523b6c89100290f6e1ed801486db0db400a436f86de00521ebc3d700290dae1b5801486e30dc400a46c18eda1b023b4c76d0ed11c163b687048de31db437846db8eda1b6a36ac76d0da90f563db83d481371edc04d40018f6e00023bac7b70eed1aee3f486ba8db31fa436c472190021c823b7c8010ee91b2e40386ca8d6b201c35a46c5900a1b1238ec8050e3905f63b7817c8e5f1dbc397473b8ede1cea012c80300491dfe401877e8e2f202438b46ed90121bb236ec8090db91d6e404875a819f1f0c06747978f861eb23c1c7c30f051c4e3f987128dd31fcc37440b58fe602d23cac7f30fe11e4e3f987da8f031fcc3c04715901a1c5225dc80d09751b8640686e08c431ff4310478f8ffe188238bc7fb0c4116f63f285bc8e2b1f842de47138fce16f2376c7e30b7910863e3842089771ec425d46eb8f6612ea211c79708450fb63c983ec8dd31e541f643d58f1e0f520bec71702f91b9638a817c8dc31c4c0be40cf8dda033a36ec6eb019d02d637480b481371b9404d46c58dba026a35fc6e101350096362802480031afc00046bb8d760002360c6c100011a7634e85bf0bf50ede24483b692cf259c4b549bb807a27fa4d0c48f138d267e20889a092930dc44a443ef92ce0fba486c03b121925de2438a4e91cb19044724903886a28223c3c49d133d14d62558786886317844dd420d807e0832211c367086110861b4853487130d8c1c4438786c60e1a02ec03b00b9016e01d805a875701041d543a980820ea21d3c041074d041601e8104873b0db44bb406f86d60e72021c04300dd01ae021806a80db010c036440b8816108a087c40b08410116022810e82170114085450d853e240a10ac0470429085e0238216881f103c286443f86de10fa1cfc36b073d17ee20885fa8bfb10442fe454386e2150a287c40f0a1d142e207850a87670db41d943af86da0eba1d8c36d0761) (ReplayFast.packedGroup 6 0x2ca63cb87488e571cac4c84b27873600d42b44b258d9a27ba591c46d14d2045a590c591040e17cc1718af30ae12c7e0ce8116963b0fd42b44b1b923e075258cc6a710dd2c5e0f481f107b92c5629b8580962703cc27d8804962318d422f4b0f89561182586c31106120c840a44b0b921e0b4a584c64909322442583c773074d2c0614f8b00930f078c16a401d803600744c34a4985962922582c2cd027a0c2a581c9fb15c61f1a580c1c104ad2bfe174888c95fb239c1694a7b83b629ec30f8987930e0b5257dc3a70ede1e2a53dc1db14f52be62b8856f040a1b9a57bc6fb0f82045c512851c8dcf1b9c1d34af5840e26d42ba8af38f261d4a578c45d15ab117c01b839e808b036c02247f18fe20fd440d404d809a04722e9c5d315a92bbe12a81c481ef03ec07b88f693bb075c15a85d713b92bb61c8856515d718c42304935926a1832574c6fd0f792b9e31e85010d212b96247844d15120dd449d47058c8e16042bd85b9854e085209ac2f705f216e409a87050f212b8e3cb87549287250c28d4ae18f021e7a56fc48714692b762dd87f895b70cec52f891f13f52b6619d89b5123e276256bc12f15412b562968a6a95a710ac38b4ad182d6046219cc0f906712b3e3c5852f0d712a6e3658ab3153624ea566c33b0d252b2e19d82fa959317c43494ac786ce0d8c2224ac58806102430641cd8a5e0732552c5370b3e158a53bca77154a24ea387c64d0e1d17be2f7856e91470b7c45182e0958714ec1b84ac18a76159a19cc33905c12a665458a990baa1b2a55fc5d50b9e15343c886c1157b10ac2244abb916e004c00480110f852ae627d8694956f19a433584f8956b2acc4dd86df0a0a06643724ab386860d0436f41cd839a1542558c19f0a45225e30a8897083a1b7a557c4d10a392ab61b783710c6d2aae15882950532089c2a6860e8ecf00043b34aa9882e135428d4aa7888e0f9c224471f8d6a1c7a552c36706c611224e5c64d0b3e272a551c5e50d0d2a8621484d109fe12ea0b7c16d02de1a5254fc409080e1a42542c6630a0a2a1244bc6150c1e105c44b4a9d8cc60cf454dc5f70d252a66545855706fe1b2a3c4c7890acd2a5600f8865152a218a54bc5ed0af92a563538852952717543c548af833a135c20c88ae9523001c0784a8f8f2a1d1a546c5f30c761a42545c5cf0a5a1542544c42909a2111a543c5f10b9e183a542c33f0d292a0e1c6859f0ac12a0609384fb099929fe025811c94fb19a42ee868694f7154c53cc96d0fa513e643f84f88eef00243bb4a77807a00ec08c4a75889200841f4808494e70e8c2f6857a94e31dbc1d382d50ade29be3c9874693bf277c50a4a6d8a5616342a84a6b83ae1542534c1fb0de5299e4ae860e915f22bc3094a658922135c2234a63856a21a252fc663105927b629b859d0ac5276633181d493a715ec2c082a70bf5272e1d68537136e15ec15385fb042a16fc0dc856293170cbc0b449738d22246e48d846a92bf0ad42eb841912bd259e26884d50f21105620d841500f122be3fa87c10a45225e2f886ca905b18f44c541d58c7617cc349401f803e22f442281d510e9144e35f876f07510e0607e842709221d043a481fb0df61e841c043ed840e14ac2b943eb85aa1d1c364805913620b543a487470df61e0c364849100ea01642cd89c9045226e40cc820310750e063e389d9088d099e2cc837913a5075646d888d0d461aac46488df116a228441982670e9e075447389bc84cf124419d86630c7e27ec4da899705be230c46b882d01e607f43c388ad00b2166c20c89ed11a214dc2ce857d0b0217b41d1869313721dfc40841d58676198c51684910c7e1d3c3aa88f90ea2239c3ad88f10df6225c40882d500ea1a5434981cb03b2141427f85f11052072428a8a6082a700c40b4401f803e21bc3538872816b168c2be401f84ce222c00f833b00ff1a8446e407d8012259a012c80905a9007e42188b1105e22ec44e888b0d421aa446e88c70c7e198c2488a2d003e26f43a08749004a24c437d85d10bb21a5403a8078803f198c51684910c7e22c4417889d10d60cb403f88f90eb224c44cb82df0d2a1a4c07a81ff09fe17c403e80530572068420e807503aa1bd437c88e7016a0b541f5801f11d901f627f863f05be07fc4cb80f901ea198c45780790392076403e8317033a054a0eac2b9083a01d437a86f911ce1e5416a821f0c29072604d830d0e6a1c0c123813505f501fe24886630c7e22c444e86f30e821e6403a82d5038e072c0ec8999115e20a42f287510d0e204431586950ace14544e5407989fe141449d407580a6068408e40258cc628b431f88b1105e22740e488f912620b7c34a869303fe13fc2f8899701ea124403a88af03aa009203ac2b500a6068420e811d0df202d403c807511d900964cb80f9115e1b0c0268791082e135403f8381004a0fb20e4c7eb0de60ad43318a2d092218fc458889d0a2607540e48829034222bc4dd8751113e204411286950a321852289c7250cc628b4248863f116220bc44e8513119e25cc40b875713f626d416f88c111aa07f44db88ab132301642cd822c92e71fac39286f30c7e22c444e86950d2614042f685f31182235429b8973044e08b430a81ff009a146441449738c9a161c2cd857b075a22aa44bc4d7033a28b4248863f0de61e643dc889711c6))) (q (ReplayFast.packedGroup 6 0x103c04e818300860492600c74305b1263e19281410cea20044c74bff895223822a6c9870a9a0b525fec2b9056201e22ffc66109fe1a442ff851a8ce30d2c3384bfb868e0c1a5fcc5f314cd2fde1bc895e97eb09543f94bf3828205925f8c69505321a425f7c67317870d1c1298308973b1cbc11647f38ce61fca5c9c67502820c2a523c5c3148d02260d6808902d128de21d8a3696eb016408d4b6983b2072c35c4b67886624445aa818d177600140854b5d83b614ac320820705c61d3c3a987cb0d921e4c5ae85528fe31fc41ce45738b1a15ca537c7570fa515ce2958641040e276c5378572952f07f454b4b5f908a0bac4464afb89ae109c2428a18900f05044034aef8c621582575c995072212ac5754a4b8c7e292a54fc05316bd257e0eb895e882b123c20a4a9b86ca2bea0a3c00b028d10462a08aee881b1034208857e868b16641a24a4b953e2a6a303cac51495100e201860695cb2e745724b5f883a2dd252cc59314b12d762c98b689557165c55548af892622ba4afc59b12bd2b861b18bc29573186455c44158b2a2b82203c407082910262048b5c92ef100c4bb4b21880e2d9a47bc03f11ed2bd631f8b2081ef00f407b47db8c822bd2283c4070a0d01e620380788e171c2c3ed4afb880e2bea49cc49312710e1e1b183868ff70c843fd48198596206256bc2b116bd19963328ad68fcb0b343f241478cea051a3a2c58b0e892bbe1658aee954319845504a838a6e2a0a41dc041107501f6459807c81bf038c06f439d8ce62e4a024c04907390ece02483b2876301241d8441f811a107a2f7c42908561b043bc8791074e17ba5f6c02505c529664d88a59077d2fae39782268c130ad43044be98c4a16a44b8486781fa219a469c24f061d219e43388d305c61d3c5f3c8e713b52f961c8846097c703f42458b1e97c3191452e88de97bf0df40f185529423284408b46098c2a244c3fb46078c12181a5d3c8bb08662302586c52b0b161542139c08b000a00e4015827304de09dc18580c9080205640a4418586220614586418f831e13142074b03868e0c3c0dd82568fcf14045814147828e0b34007800507be1f9c5d3830e97bb17941424bdb81da1eca5ecc37908912f5e49a86168dcf17cc2c48bcd17a21f243e6841d11f61fbc4f48bd70dcd0f1624083c508f52bee28084ff15f52f5e2eb82af0c1d2f561c889a98b5a26a258ac5a116291f663ec881113b11f563ea87b88a9b07442a64bd392e622225e8c5d7179a25744c943af80920eba5e7c63508ed2f360f085d7174525ce2c785f312e524e60ce84d7127227525e5c71310252f2629f82110af92f1e21b84628837106c2904bc588360f025e1c37706fa23b25e0c03700dd2b861bc841915c227425dfc33110d12ef60448160977326b41cd8bb90a7213ac27080089777118422f83f5073d2ee64d680ed0c62118a5dbc25711d12ed61b9841300960f325d9c3f308152ec619d8a5e975f17b42bf4bad94ba22325d5c8810d4e22f25d4c33b13b12e9e1508256974b18fc55986df0a0a1a525d1c52b0b1215425d0c5e50ad12e7e31d8a54973b0d9c1b1844a8c0f25dc3038714973715f41e28584973303a42558464809f013c08e4b658f16090c35f484d892616645b241f7800a003c0fb4777909a1dda5a8cb510a352cb630e869092e70e9431e84890a022cb430d861f12e52e5e45985dd0bc601f22c1c64d0b4e0eb42c14b9580b2125408e4ab9884a187455c84cc972719b433a8aba854b0a8415281c493c70ffc4f14b9186320be25b9cb7305c52e3e2248b8d8c3e153a2a6c54d157e10a42244b8b89a613fc28e44238f16108c32f87f89713106428d4acf8a5a2b3a5c3c5f30ae11ac626984ff0a350e1e3588771070d2e1622e837312cb259416c4b838e421afa5c0c28d051215c25bfc1d10d712df60ed855696f706b40d380a2815f02b4057861496f302bc055852090e712344394b778d9a046258cc4330932117a43ac5fb013e01b2246cb1910e90d1607e8059091a10645ba811b0de61be437e88f90d921e043ca87bd13f60f043068b5715561a3c281834496eb068415c811b0c2a1e5437c48f7840607fc47b4b73843a04625b8c18d02152dbe07983a308f92db634a89410a3924de21984990c922c2449b8b55031a117c25e840e944718fc2c0857b03fa17b45114b6b81d211925b4c641040e26c41dc85728f531ea428d4b678a0613f449d4b6586f229ea5b1c41307912d862cb81db044d2d7e2c885f50c252d762fb85f112752d6e20c858f13252b8657083c0925f24bc2ba47a98f5211aa4f4c5890c7617cc4f44a558b1229525acc6870c56158a5abc4190a4124f649e82e096ab11f423b818d16a703440854b398eaa1d443cb881116712cd60e9822c8f371e6c28e46c5966a1582042c6c50dae02125a5c5e516952d463cd8444968b197c5a24b4f884e11aa5a6c3bb0ade23ec3bd4b4b83da27b2549c5cf15252d26219845c968f17cc0ea86170cbe01e25a2c66112752d0e29e86369683137c22f4b3f8cc21a4259ec393134d25de20e897696770ab43094a6d83b629b259cc46d0c3a20b259bc3a308e12cd601c806e96670e041694b318832166c3094b2f8bae183a596c56f0fba1f643cb881108d6187457347678ece0c723a6c2e30e9a0462595c4d7084e111c23588f10f4d) (q (ReplayFast.packedGroup 6 0xabc20c89310dce0d0c5a342a5911217cc344887710fa207c194866d0596150412a87f3061204ec19a841f06a2172c14382a50b9a17740e38887174616241e187c917a20adc498835287e70ba4344888900da194433683290d4a0b2c003800f0766220c32985af07e610341ef854104aa1fcc31b8309027610fc1a884a9013e0a94119870a87e716bc43484ef0d0e178c1fb83f3110e0f2425783cd179a120c41c804b0fa603f45bb450d8d4e21fa237c1e703ca17aa20fc2a90bf9103603683290cda0b2c003800f00260504271830f1806070c48b82ed01e10f0e2eb8bcd0b12299a1a9c417168d0d3629f864704221694206857d05d22234180c6470a7e0b2c33686370d3e0ca433682cb133e0c021a5c9d70b2a1f343f784190c190c0629f82cb0c5a1a1c25f84ef002609543f985cb0bf20c2409d83508537168c528427b82ee045a118cbf91745042e003800f023e03c2063c8f9136902d632380b4817f203c349406d80da0c940068007131e093405f834d0596003c06385cd10ba22f446888db04f6287c13e8865037206fc14d867113f2237c31f810b0c46191c18488d7066a08c2085c5cd05d6042a118cc0d14d9042e422810b109a276c45687410e8e07ec3e78a6d11ae168c3c3858111860e8c243823085370034003898f018e2174446427b800e00344c7824d018e21741804231884e03f423740c7864a003412680bf05021ff4063888c8353243c4ed415d944a1a520adc29d0bf5031e126800d017e0c9414087fd059619b4184830f0536061c445869f06a101b603689e511b5030e2758168817f0034003898f064a024c13d881880db1914036800d0596279412683250952056c31683090c6209ec11881b902ba0c3c0c380bf0502031c06183591119031e2d1850d0af9030e12682cb064a01b4254815b0c5a0c244f2834b0596279403684a902b618b41268325061209ec31881a910ca01b4254800d000e263c16589e502ba056c316824d064a0c24187818704f60d3431881a9017e0a0406180c70a1e149c2e68335083e258c03283c311860d4c464441f883e220a293c4e70a4d031e06080c6883f0cd446488df06a7234446b89a5126629b2061c32500da12a40ad82cb049a18b4184827b06a600340ae830f030e02fc14085cd046206e432286310352001c4c7834d13ca157420983f3002616fc06183cf0b0a161c063841f066a03644c485b106970d2c44645b190ca0f0c46488c311ae14042f98bd68787231442388d90c86081c43340c792c62232061c3c30afa0eca05fc4a901860a6c05180bf018e0d4c2aec3d30796168c1d94231864a01b4254815b0c620b2c126862d061209ec0d4830f030e0574006827d054a030c3fe80a3017e08c21a9c45508a205a2118c0d913120bba0d4c24d0596079450f8231038901b603689e503510d360f48071050506a6355888c80db05744f28645059609340068007131e0c9403680e9095a2424318862d06120c3c13d818706a61574140827d038e06e406c85b1069a0d2c50e81a909d60494009804b12de2214441887b10a622242448419074a29622d8c2eb0d5d15760c380c30536028c05f80d902490d4e13d824d064a003450f82c5069a2332036c32500da2924316865902b501b64f2824d001a01b4180c7fd111906064c8841910f10576219849902b50556454859510bd01c62ef815c80db09ec32282cb049a0034003898f064a01b42c3835300e20a0413e85cd0aba06e40df85b112de004c27583f703020fcc04f80c916f60c04187863702aa10cc23283af0b0a17b444184830326214c43d8885083218343fb86cd107203f45ba43018c5a196c0ad418192c60d34411830102ca06040d748238c6e267c4114bd3875e16124b7c6730b7e18dc411c58508660eba13dc24d001a001c4c783250596024c046801312c60d342a087f30ce6061c1a882a5055209ec2e54353849a0034003898f064a0b2c0f28a1f1046024c00985410fe60a945e9406d849a0034003898f064a0d4c0f28a1f1046024c036801312de1fcc5e9c1870145194e442887b17a6223a1a9c00700e20934006832505de0d4c4b1808d0502194c06449e5801a001c4c783250cda13b4343885d8bd21784009465387e6043a322c6270ca6056a0aec5e70025056e126800d000e263c19282cb1212301c00988190a821fcc3398335030e18dc32289e5119a056c6058281038e178450f815b050217340ae83730c92191c5f0886110ba1aac42988870aae303e3e98c098e96276a0adc15f02b6117a466c29b1811217614085cd10ba218643085970b222332430c85f0b12218242ecc0f10ba216c42f88610aae24cc4d24c0f91a2235c2ab8c0d94de26d2605c24d064a0b2c00682a504fa30263fe835082bb11740ae846093cb0e446054909849a0034003898f064a0b2c60489e503d214ec1528c0b072e004c2ef87f30506061c4844c0b8a7607a422e856709d6177c00949e5981209340068007131e0c945dd89e508ba13ac0ae87f300252796126832505960034003839f07ee0fd41fc89e5050206fc061829b0ffa059418081870c6e19141a84c09849a0034003898f064a292440c83070cda13ac049813b08ba0fdc14089f5111922a62cb859b1151301e1c584eb08b9301602b8a069807058c0b380b9012d209e19d88268087) (ReplayFast.packedGroup 6 0x167429b882b0746289c3a9881305be2a5c30b41538832166c247826706f21d3c3be87bb101e0f041708b891552185c02b816b02a50c0642984fb0a02220c3248a3717660c04444887b0b460fba180c881091e0ed4280888309f6214c5d98419111227e4443859d10560e8c513875310260c02513c59b0f021e541dd8c25180d0c0629b859d0c920b7c18081fd10de28cc2be49f98832166c24785010a0a099c1bc8a270efa0eec15c89f8924b222c440885318d6220c49283e5890a3114081887b103e21dc63088890b462ebc3dc852107ca107462f8817102a1d5c3cb82df0a26080c2024c4590320b825d7c48511f207ec4988bae924b121462289250c8e2222635c88b10a62204324892510f62084634cc611112272c250888703fa076c01282de924b123c6308b5711121ee43dd88f91262099c16f8617110e07f42f6859d12490fbe4e583ad07de1b8a633c7c110222aa462fc6170d2a19842044149830e05225d9cbb31369247e3318827123e1a5221ec2cd0879099e247826697671d4440887530f26081c2c88c3503a90fbe23b81210c620fbc0038704944f123c62f455d80da318c1b643018b3a14dc324866d06520b7c51381fd0afa0c044cf836d0ac200e44f6415389a21022062c59d0a6e039c1ca8061130215742b28683176603140a94c17875e20aa1c7c3ef07a20f3c003838f182e08525d7c2df0a262ebc30b4c65859a04f4469801098c331844da4c638cda0ca455184e309de023c0f88431001131862f987511022185a62fc59704ce0de420c877d0fda0f0430983bb00ae17dc2f9883a894319242d184a098bb239c16a470188562862054c4d7189e111c38086bf0856067c09c85230152053a529c20714a5316e103882698b30a2416f4c438c52289a0eec1dd1885315e47c8c56944f18d451382e098af1b8c62ac0f305c1063e371897b0d3218d40c7464581ce19125e7c629179d005626f801498a721ec4408853146a2cac3d183a50e9622244ed882b110d31463ce87bd1711313e16a844708562da2303c4190c0d3136019839e9057191c2ce882a98671474619851a98970e8c60287189893241c4344c2d828230b22dcc5810af606e42dc4c478cb2222a622c3a5136a2b8c289482b8a6e1c142c08007037220aa203c4070775310e1c2855297772eec01c84609883121445d457191f624c42b8861b151912be257846c987f03ac3d84c3d80d20e442d683ce941b03a45064c3b81d61eca47ac61b11e930e629c85ca986f03a461b4b439686117c581c4df160530c60bb846c831f063c18541a582760692159c2b3186130de276833110361a1a557c4ff155d1f8e1b787e2986b186c3458570817f1c5c05f4c3381621c62618cb79045906960d28160985f17945604a338cc628ca616c4e302c52d3e28088c2946b135c51a441b833e106a289c501169d1016202851284cf1f2c47881db04cd30ae277809102d130a640b8c278e960b425a1c66916851ede274800900261eda612c5cd0bca298c30a49a78736269a611c5d9010209b2610c39b183f07c42b34c1d91be18f44614c119822213a60dc1ef03ce1eca4bfc1ed12fd306624d898c8f6f00443db4b6b89da2daa250c4a1075a1e1c2bf85810212048429e853f12d20f441e785fb071e305e04f840a982b16942d783b0975f07f41d18bae97b703945ed4c138bc201f2377c0f30ddd304627184ef00f930362ee8566909b2d54230401589d200520bfc4410eee213205cc16302ce05fc05c81ae98170ca41854c0786e6260200ac0110012004c00a4bf9801207ca1cbc39b072e2f5e1f08bb98022004c1b54b7191ba26de35088da80ff2dc403f89b711b501fe31f89b700fd2dee27084eb00f92dde551886896eb0e4c2324b71936e222a5b3c1b904292ce62498bd89637178c27c4b0389d213e257fc43316ce11f24dbc9b714ab1a8c52a4aef96e211da558c77f077522de1c88aef17fd10fe21988b6860310fc180406d887e01b2160c43f058101c621f807094cf10fc5dc4a59887e2dea004c43f0011004621f80108a1310fc28449f5887e27d23fec43f0ff91fee21f87fa802710fc0094963887e258a051c43f014523d647a82d094ab1a7c4464a2589c613e250fc63f111d27e6158883a936f26dc4fc4a1d812609f4522803502d127e631f88de8733179c0f883990ad1279621f8a3d002200241f08aac936f18fc52e498f909225be18b887292bb045c5128b569267117401b845e9213137c274807c91b300dc0198166919b14dc53e89d2918b131c31b48b7892e2382459c6690cd601f243fc90f05a921e62cb855090cf19b4343485f91aa230445589b7119d217645d884f09da236a1f2c51d07ca1482426c8bd10a213ac2708aba8eef13b426f84e90eed211e4618b19117920662808b388e8b1d143f9c95d0c191d0e19386868e17107455846e786360b4a338c7690639196e32f8976887f10fc4594645811e059a2d8cb030615149e1038a548a1f0c6c483450d963626d2257c61d151910fe28688b6883f10dc1b7440d82321d0c4ed43f3838208521a9c05b0da61afa1a8c1db04510d3607a82e2854b0d3457f82a505d221fa152c2e914b60ba444485f30cda0ca4352888510ee21f440f806d10d219441f98467054a10341f184ef0d0e178c4438589179a0f0c5e887c9056e)))) (q (q (ReplayFast.packedGroup 6 0x10d431686270c6a18c442984cf09d2037c27c87490f82157443d85a30d0a0c242e3825307e615f22aec50109122e22208c33b10de18b421283110e821f2441180df141e29b2188c58d0a5623ec3fc868d14a5031e44180c7075e104432940c78c620e442d4855d1329010e0628435005a220c280888b10a60c4422a8803110e276c3a08043018e2222401c925111212862ce89810bba2c6a188c02d110614044458853018a311c34c888703b612844378a5f102e203c3a587cb11fe26f44c7886916d630dc2cb83108d33214c49288890b3a10441d7839115d6157634184648943076c49288890b2e010c3a087c91046037c232886706230dcc2e6855681bf208c21b84350c5a18d427684e91092143c43487e10291010e313863111f224c416f861703fa17b42ae402d818a222c4298c47086619240168335067621bc336804301c603ac3d882cb071e0f9429d81c31112221c18885730d320e8c58440438c9210cc4298b1908c2137c27484f90a82010c44382cf0f62037c2078a36859f0dcc59e8039006621ec218895f10d1010e21989a70722010c3d8402d90a6311c062888b131a1924219802d01c603ac3d882cf10de263c331815d0e8223fc16c8887038e074c43485e509410b3e219838f07ca14ec4448887018e246a016c853188e0314445898d0c9210cc58c846109be13a427c8669005a21bc4c7866302ba1d0447f8887134e0e4440185dd00860b3c0de84a193da249444440438212010c51b415d91f224c40ae82e0805b2c6426f84e909f226344248649086600b43a085410a1e128443445418a820e3a250c461124a22245a182cd09421ec2016c43308c223e406382e1111203cc5a183e508f60b3420787b1030600b4092482386260c9c624470d96261a522aec0b517a5145e05a882282930c240a4830e899726bc1d78410894300cc01c843087cb14fc1c7c2cb125906a662a897a82a718cc4f240c58d5e22041c78883090a14044458153066a0cec437885306820d0c623811107ca2224062888709420ed426581a91469132e2cb81db06860d0419d886f07ca1214336881f10ee21f442483290996133c26886870b9a2f9c3d387ed0a26225c15c8404899712142808341068628cc61981fb0f8a1a5c289872f05b6101415c82268943214c2cb88811106121440f887d10f60ebc20c837904ce314c3be87bb0782290c5ab40c58c8e22044418427090a214c336881f10ee21f429b8c1708220e8c595846b109207ec1948b0514660314267836d14fa1a1c16585e30c6e302c26584f88823167429b86470b72274c2ee89ec87cb1214280866d103e21dc43e82070b2215c43a087990fd628cc51a84cf09a221244ed8329110e1a1c55185cd14c6225a1c7c8811116054c19a833b10de214c1a083431042311c32483e509f613fc3478a37094221ec1c788890822221c293847998121f7a208c8890b22081c27d864910de207c43b887d0b521044424851709ae15d41d184788a2f13ec3ef87d70fba23ec3a587570e2223c43e087eb05aa0b8c05481c701e6145c23d8c250c62158a23cc47908ee03cc090842505c60f3c3a7837311e2112a208c889040e28dc33688210652157423c8477179e048421c8309079e011c1c6839506d613e40dd84108abb16441d1855d0aea21a453189430fbd128627f84fb110221bc429881f10ee21f41da848f0832128444489f9110e167441583a3144e1efc38687470f3e02a4424855d10d21c260e982d48943166c24783b510de207c43b887d0ad6081c1d8847901e62d7417188870e9e1d4c3aa870911ce23c43ca87c1166202a4531884900da318c3d843e588ce22044458153066a0cec437885306820d0c410881f10ee21f462381110faa22241c7887b091e166c1f284cf09ae135426888490652219c2e686070fda1fbc3fa82670efe1f044438b57189620aa1f7c3a318090e3e33685a3139612841d6838f02420184371897b0d3218d421d897906dd0f964408853076a123c20c83ef0f761efc13383e5110d1f56336881f10ee21f410385f30b221f5443d85710e821fac49789930c26173453182b9064e292435f881f10ee0b544ed81c716d2221c06585a90f620e542b4492f8be6107420b86bf168a1dbc54683a7125d28ce3dc87990e82146c20e8c4f0d7d15c62f985708fab16442f9866d08321f5426784d710920ca443385cd14661d144434a33954630944348a630fee250e0e98bea8fab106424785f312860fbc30d87d482a7054c3574925976631821f7c48f17110c064d288170eae26d20a9c8810602135c445885310ee21f4623815309f61414280888317662224492887b091e10644fc83ef110e067c2ce882b0746289c3a987470f3e0b7c16a8a6103b223da492c8531396315c443891b8e82276a1f7c8891102214c1da848f083227e429188870f7e0f962ce882b0746289a0a9c8810602135c429888b07de220c2428a3502a631441f243ef87de222a180c8491116311c18089251466220c0a9c88110a63184444864702a621ec2d18baf0e82246c29b89db110d246e2d18647084e121448d81fd05be1d543a887971022144c53986169237168c32380b50b0217b41d1891b0c2d28ce623888b06020fbe492864902a621ec4108c6910a5054e440848f076a214c40f887718c210644448153110e) (q (ReplayFast.packedGroup 6 0x1ae443d87910e7e12742f886ed150e2bdc12181a1057509862d58ba081070b3c41c88850436214c248881f10ee21f413087990f461e7449886cd0f7a020c424819d1716047429188e30036107420c86d100ba197c35986ce81071e8433682f5062622140e3881f10ee21f41678839029a0a943b388670b9a0a8444381d103c60784434831d0c8a17843b187650ed213e435c86d9010612d421587910cbe14b431040838f3a1ef43cf8491082e0dfc29186e90342020a150c66d0b56177455185e309f205040a387b1054218cc46c8564854317742f184f9028219b4551830f12be0a8460547678cda071c27784e30db6070444381e110d210c4632808f0f6107062d581c084c30b3c41c88850436214c2488a89088e11345308adf084a187430f83730046220c32484cd102a204c3e0878704c2098e424819d0a462bdc20c8a4e84c319b417a8313110a207c43b814d0db6219c2e68261110e07440f0876684c31e5418981c7103e21dc43e85ab0aca2a8c29b88691112098c13081cf0be6184438986c1082e1e423c3c02306e6071c40f887710fa16dc1e1888703a223ba266cadf1106192424884470c3a11340ea869312c2250c44485ed0f7221ec47c837905be221c0fe892a84370c4c0e38491103e21f40ed81d3110e21a42f289ed111217cc10d844d099a0dcc17a83c30f12263c36dc4ef1449086e2f985910f321e8c3cf88fb12621b343ca89a503aa185c03a861b186a141457c821b166113360e98491103e21dc2238a6115be109430e8b6911061a4c3b188150db60c7200bc881099a005a36dc6490df606744f78a4f15ed005e36d8853110a0b3c41c888b05b21d243e0874112621e844b084d710921354267849115121d1c3e786fb11f221dc43e876b10de19b41948867054a1e1c2e68869101a2ccc16f80f301f2220c0fe80168ed7297c441876b12f11e1e44282cf1072222c16c87490f821d0449887a112c2135c4248331099e1d1c3e788f90cda219c3228aa30b9a178444389d7174613e443d88890f0e2ccc4414787887212740d446db910a0b3c41c888b05b21d243e0874112621e844b084d710921354267849115121d1c3e787390df6207c43b887d00ea1b4430d861d0cc6197c43789670652219c36d85cd14ea21e444385e510d2298c13644cd910224bc42982d50e821d243a3874b11f224c437d87a10f821f3c167883905c203e407988851116258426b884909aa133c2488a89062621dc43e87e705be220c0fe897910de19b443382a50f1e173412d80178f0e221c53e85e309f2050421c8ab9099a112427d80170d2a1dc432f86b28f0f27fc5d1887b0f0e222200bc66d103e21dc4438a7d0bc613e40a08147087213343d884fb002e317c1c481a116ad25e640f88770cc6276434a86930da2222428a85ed0b06047402a887a8f1f21a4424831310ee21f417a866d10ce0c743228aa30bc21d9444384f90d7a050432f852d15721e3a4b0c4911512207c43b887d088e2b7c30e88830d2a1a4c32485050bee17c44a1897710f6148c0d08ae492bf19b453e85e3176e13e2368c6930da21a524a1c44715be109430e88830d2a075424e84fb14762222497c219059e0bba492c7c10f4212442238adf0a3a109444184fb13f9243e06880f091ff2de408d48f781fa311245bc5e1049e09fa449cc6307b9208e2718bf2900728f427946eb86fe1132368c50508111a6657e87ba8ca714e42b1464589de15062f486868a2f1ad4368805c899706cc4dd44a18cc213fc34a436786ce0d8c2248892859f0b3c44744698b5215a42b1839515851156075894888232c2c55e40438b4a14fc02143ed80ae23da1e1c53918190e3e29c85dd14410e1e21a8b40862316842b2430195aa2d22167c88b05da00b2129c14109c619120e0c5390bba158a096c1b30419037e1c28987018f243c22640c5865230b2040c5f30785010e1088580805b22143578043005a222c42980c5188e020419d886f01be191c1f280c701c630fa063c66d0c8e0f94096888708be11845a184df09d2031c27c412d934e14dc3d882cd0c6d037e62380c5111600b40218081067621bc441885311120ecc10380df01c603ac3d8812d13b615cc3a088f9062211a4171412d910e14ec1c788890a0216443298571072216a45f48725079e071c51440df90a622241038c47018a222c01680430102220c230837301be221c0ed858d0a56154c3e488f911f60c44171846907d9037e23083910ca50206506888310a6020432380df01c603ac3d883e510de263c52f88170e9623fc16c8887038e132a06fc8530102191c506888308be11845a1869909be13a444384f903b6031c437898f1852297a063c541059a0b3c3d8408191060c044444043818a10dc21a862d0c4e109431a8631005a220c280888b10a611046238043066a0cec1a1834110de031c07480eb08a6115442487b10362037c250888713b61d1c3a587390f9e1e5404083090d0e267c0e085168103165c0ed881f10ee21f4189832710d2298c2eb826d112e18542ab88f5010201ec26986eb025a10641c340df910622241d982070822221c2c885710ca61fac2d488b716c63092063c33b10de0cd421a862d0c6a220c42980c7110e076c20888890b2e037c232837304a60c9c41188690e8e175c4b042538d0e0fdc52384f881bf) (ReplayFast.packedGroup 6 0x603f80008dab01fc47b46cf8d9e117a01dc04100760efa368c93111f2198c38689968d9f117449980e506d51b0624c864915fd1af60718c3a88ab0e442d6897108aa2bb2322c66d0e8503ae0758b748c4300e41b543ed872e1172028c05107d9186603f82ce8b9325cc42045438b92070c2a146078012004c556416b82d60b822f7c8f904060b7a2c9c8f902e20b820c7c37f0baa063a10dc5a1043514b6213852c84e70f641394153856a054a053c63f014d006601d8018880b19042024571890a28d21f9c48507e515260f48c2e8a5b18642f7452780fe29c2289c59b0c0d057603f815c84e7027413941538b1a054a266c58f0e8911a61a08a2c888718ec2b840a78676247a00cc0a700310da61b48ace885716245e84253864a094a202c58d14a50fce31e8512871f18ec293431180fe2fb215dc3310c890a8e19388b6854314dc188429f8082101214dc4ab16790a4603f82e084c701fc16f40438c8e010a00ac4e5002905561da815484c30fe46264231853e0fca10dc53712fd073630f844a835f2dbc4f4418f971a112a0c1c413079505ce2c9886282a7075c2eb8230829f23e44988827152e1a4a09bc03300dd008e2778022819f28ac5348118810f106449c401980320212041c087029d01761b483630aaa226a000c0010d5d007e49d887f1511000600f8001059e222c02e8885066a20e44408491103e21dc43e82f5010621240ce84d7019e04dc44381d103c607840a988e702e5054e43e86f50f76045c08e852302ee054a0b9c49111e22a24223844d14c2153430e861f06fe1ae4399878b0be21bb41488244826f214c26b819d0cda071c19a849102e62bf4189831b026e2dda0b9c87d0dea1eec08b811d0a4605dc00d8153883a10641a0890c826f07042d5866d06260c6c43482610bca25fc52483f512ea054a067c8490cda071c4408821110a076c0e98895110e21a443d85e5064e2a8c2d484690ad20b341c68802810719b417a8885066a20e44408491103e21dc43e814d06522c14041885305420a9444387670f6207440f181e110ce21a42f085e9011e13e425a814110460d0c1a0830b032618d44038183035e029436f89bb0dfe1ad408b813708561b7437a40839042076c0e98083110e21a436d806d112502e62f484f8803f000419a82cf110a220413184cf09ae2124445801f10a6017419482a10172221a00fc2cf110222140c782d90e8e1e543e786c90e92098c44584d71092134426a84cf0002007c1678839110a124437d80750f42207c43b887d0652219c14d85cd110e165c43c8a7b1516073430f8385155629dc3c586b902e605dc067418f91020b3c44282631116135c42484cf00020cd418982a310a6086c443805d017320e4442866d160a0a9443387b10b9a0b543a387cf1746275c444887b0b4a018c1c08883093a0eb40c783cf125200dc05c42a39102098c00082a3110e0b3c41c88850922165c268881f10ee21f462e86f500ea0b543a387cf15322aca151c31311020b3c44282631116135c42484cf0002007c14dca7d110a0cd41678839103e19b44338aa30bc613e40a0830b060e18cc31a82cb05460b5440384fb07020fac1a183410faa220c43d829b1111098e4428001059e220441c849118ba222c3eb87bb071e0b643a487a1088e2b7c21288830c9224bc4298263066a0cec437866d06522c1415282a10f620aec44342a186520a821c7c885110220e4445849118ba1eec37a801710a60e3c424819d022e148c28e80f30832140443d88830c9224943a482d4871f0cd402e88391116086c443831318ba1f5c3368b05054a1ec443f82bb8922113456f89d106e6220c43d85af00c612741e783a3075a27a4444421b86260a84437831510d207b410d81c10db50a862d5866d160a0a943d8838f03de1b6c150868680bb0cec43740238bc61a1a00bc21905dd00061678885002e20e444084911116000401184cf09ae135426888490106214c02e886f05a61d043a488f912621bec3b5405d90a6008c26b8849099e071c3368329054a1a1c2e682a1110e07440f181e110d219142f084f905762c2c02e42bb857602fe489881680bb078443481e303a2135c42483290922207c43b887d0c3a197c16984491672259c3a3854b0daa1b043ca80cb0f62023c41181931426280c02e408383a62efc041402395fa1eec4078b0b12c100064458885059e005c0e3888110720c4c01184cf0106214c05f886f0cc60c54434821b110e07440f182bb101e23c433181d103c60aec40787cb102e1d5c40984d109aa124440f887710fa2afc26686c100022b3c4b387230e2e17c438984430486153c2c4820d05bd1336569854915790aee248881f10ee21f434986950be214544b3893d01ea1b0210dc5ab0bca2d6205fc8850046135c42484d109aa133c18981c7103e21dc43e82f510ce0a94150888703a2078c0f0831d0ec61d9435c86bd0856197c29685f1017d020e0ed81d3110e21a4551866d003d008e44282cf1072124440f887710fa086c041886f0cc60c5418b80230f321e7447c875912621ef45428a9d0d261a542f884ff12ee265c16f80f50a4606cc0d081c8804721a43318853038e124440f887710fa2a24223844d14c22b7c26684250c3e0dcc0118883101e205440986490f2a098444381d113a22afc1bf854b0d82))) (q (ReplayFast.packedGroup 6 0x1862167c2cf0c6214e45818bfe859f0e444ca89710bba00b4581846482271a7c41082ed0a6e20e448186a509ca044c1678683132907062cc8852822714dc323887b092a10644478a1f104226b40e083a3075e10cc26586370dd221bc19d86db0de61dec36787510522310c27d851b16ae133c0898b4906e60ef20e0c5370c8e2c544e9822f0381186643d8619111e221444483b112e624dc44144cb8c921a242888619126e0ec42cc885309321abc60a883910f6125431f843310fa21dc3dc87c512621d2c366869b1092067408b804f023a0154265834113760b540e881cf110e2d2c43444cb81e611ec27d893111f218fc30b82df0bee132c16a46db86761b42367c07f093210cc32487bd10221a6c424819d0ecd1a6e41084ed0d9e0a945e4886f0bda19ee3318acc8b33186400b455983a6089a272c6af0cf60fb2000c6a50d3e0002239c473075d046e02a81a1023502e62f080b888a7276c3a387cf0d9216640ed852b0ae626c41dc85528003000444740d381a60c2a20fc6730db50cf63e5855286670ae4158893a859f14dc4d788e1135a079c20f42778a0211c20bac33f05f205d434a41f989be1eda0fac1e1062a0b420dfc963148d06a612787fd0501035e12a830880871dec4b5402d9116035c443804304ee01fc01a81a901c603a43d881e906661a9434f802d14b906a602182ee81af010c13b807f006a15140fa81f7175a1a2406b82cf111a144448140d781de0cc44464043846a222c45b807f04ee035c0f282ed10720c4c0e382d90e8e1f3c3a486fb0e8223e443481e7110e06c410c881f10fa2f34444804303520eb444180fd13f6122c08c811705c60a5411e80ab170608320d4c0d7001e00d413b82ed01de0c4c0e381b905b21d1c3e781e7110e21ec2ca81be81af22344458277006a1ec40fc81ed064e21bc44382770626071c16c87411262039442480e31072035c03f881f10ee29744818a9d033a1b7c43d84a909ca222419d86ed0352220a0fcc88b04ee00d43d880d703f21a145ff82770626071c16c87490f821bec072884901c620e406b80d110ce21ea149c33d05ee0a4c34942778ab221ec13b84530b52222a229c27708a606f429d855910f6265444688410bba178c27c888b0ca2245a229c69b10d209dc2ac887b006a071c3d880d701ca212418d82d90e96222c2298bfe8d3709dc01a81ed03d21ec407182ee84ef00d434d87b103f2039413b88488d37071c443869b129a20e410c855910f601fc40f887d03620794434888b05aa1d043a4874711f21bec3e78bcd1112010c1d6888301fa27ec1718295041a1c8c45b848b022e08f40d0809a84ef1a6c443855910f600d40e3827703ca0b643d8874901a2035c07186fb1072222c25484e5111225ec4418be3116d139616c874b0a5616245c28453911a13942298a5a8d3707dc01a88ef11d2222a2acc88b111a1a6c01a81c70ab20bb40f681e7107221a43d880d101ae0394424831b05b21d2437d87c110cf226c48145598d3601fc01a885310821a944428a5d11a620e42ac886709da114c59288488d3700d434d81f711d223be07482ee91d301fc07788d9911a234e34f86a5059d1a6e4438595076a00d40e382ed046a08bc16a87470f9e06fc4698848837f00d40e380e50f6207940df81bd10d2175c5e6855711120dcc02186470afa0ebc2198499169218dc27684e70d361aba469c2d50e921f0437d8839029a03bc06880d7113622de481888c91370ed4410819d092a2f8c5ab888309f61264402489392e6220a13bc03503ca1ec406980d501ca22344c7866d061e09dc34384df09d21f8243fc0d301aa1b12433ca7d15461a1c43481f30bc60c5418d81bb037a13e443788e9109115660e3885311161a9401a82d90e821d2c433845314fa2a8c34381f30bc615640de891709f1114e276845b08a62122433c6470c92222444180fd1005210631586690cd60e5c27c84e90bc60fb42b086551115208e1ec83df0bd5203624c8b48900f11b42358103053d09ee15a827a900723e43eac20712151e3e348861705162d1222cc0ed01ca1ec2229c8850d12186441c819d0f8a133c3b188830c92114c22c84cf029a1f7c3e288850d1204440ce89e110f61e3c28f84fb161211ec1d183ad01a222244f488870b521abc3418b2701dd1e3e43d88830fbe104c34486af0d0613a426f84f90f1e16bc2d185a910a622241c788868f1f0f241d183ad111227a4443853913291e2643586a710d105e60bc8290835323e421984970351194e2ef86528f0f07b41e1476b8bd2304a3b3c49512b906de0f18b7e836706dc0d985508dd707844eb460789aa1baa1f0c3e10c0d111e21484468c0f0044303427b8b2e075c113415189ae054211ec16d04f5060e0258182841f08f44ce41c5841e0712362c67311a504de1fc813685c31b142b1420b85be0b84105820913751d8e24589268e8b0e4441885ad14ce1d140f38bdb178e1f8a3a2c391089e25c4231853b17b51bb607e848b0dd91d0e25485a90e251cfe499845d07162f5a389c391079e0f24060806b005600a4576470d8cc604a45c846ed903227ea374c3e50dd10fb631686690cd60fb2374c92d059a0db236fc595092a1b7416c80550e921d1c3e087cf16ae238c54580788dbb27ac16c46db8cea0e5a36cc58f0b22215a0a7c63f029d) (q (ReplayFast.packedGroup 6 0x3ba1e3c66b0d4e2e5c35388ab0c5619a433583970ace071c316877707da273c336865d0b3e005421f83c711661004439884f118217cc0498ae70f12205c18a8c26900f19ac5cb45c98d4e22ea252c2b503a61cac28741f9939e19ac3348397118a201c2d482eb03f220f41f6880d0b921292403c6690cd60e5c40388c58cd619a431585610aca178c2f2881980262fe2403c66912121a9c00688bb07da12ac42144c5898a23122fac5f5055e184a180c43306011d9e2cf853713291d161d689268da32b143b3420b8c82082a1ecc63f0da1003e2d1800e8527190c40341758cc60a4a0b6c66302e905ae0b6816a85ff0f6417f45ef8c7e17ba375c4a90e89164e31f85928dbf18f440c44558956115200ac4a3002905de24a81768b3306ac2cc422b8b2208aa13bc63d04ed046e24a811a8d5f175c3754575893e15d233dc63f0cf51ab631f86de81d712ac07545118a221aba285c5110d5912ce28884b289ef144427b44f38a2213ca278c51109e112c628884b088171444205410f8a22043a207c511081d13d6288850a89bb144427a435389ba0d4a292c52506a5139e2738352894f129c1a946ab8d560d4a252c4a506a51aa635483528947128c1a94991814202743fd498f87f62c724c6c5dd1329262e2f188d4916b191c1d68580916307b4091487d916a21f435388b093030c6c482497b912621ea4bcc64915b6220a0a7c33b029d1ede1c884ab0f6d194e43f893d0ca51ff618f87fd04f925d613787fc801f19241d68705001e1a6a162c2c5057a028a4b4c647075a2d524b1c5ed0b0925862d689be90830fd41f883d288ab0e4403484551082079c0f783b3125e10cc071846092bf14ec1b8444f87222bb4227846292bb14dc31b48c78bfa14fc48b806c8aeb0eb42ba473f892e19321a9c353118d005600a873e929317745ea44cb8956132a4a1c3410bee286c131419b823a04640cd89ba8e3f209c4cb820d01ea1c7a479c32912412326496830a8ab30ad42ac4353920623221a8c31705ad071601a80ee82ef015450340ad840e01fc17189b502ee26cc1a8828b015a0d4a0a4c2cb04a20712036c00f049a01b40a446ed8a02144437680fd06820d0c238846d11120a7c21283b509621172434c4330c8e18da3f4c8f30aad06fe3f48089037d000e00188688353000c0d441bf800606fa272c00309c907de00181f68c43000c31044cb8006132a368c0030da1115600184548fc7000c3f142c180060b0249fc00314b124f60018b169273000c55648018006200249bc00313e91f9600187e486d7000c1b5437180060dc21edc00307b524be001896887bb000c1ee436f80060dba3fec0030ff90f5e00183d68ff7000c3fd480580062012496c00312c51ede00189488147000c051412b863204aa182c5370b3a159217fc3290f6d09ce001832507e20fec047813b02b227d450e828505fe092c182830304e6028a0b7c50502de1472495c4a908c1249e24b84768d372bbc23e456b85d61ec22a1c56b0a85048e091869a8dd31ba434d492594821a6a0a7c14f0d35247e5e4869a8437086c34d42a185421a6a1f2c3e50d3516e62dc869a9227305c34d482b90561a6a485c92b0d351b8e371869a919b233434d48618ad62182387c70f0d35160e2c1869a91ff2e6c34d48f794461a6a477ca510d3523a64e9869a91af260434d47058e0a1a6a46aca830d35234e552869a906b27b434d483193961a6a109c2130d35193e4d7869a8c9b25ec34d421184221a6a1d6c3ad0d3517e62fc869a8a7f14fc34d45798af21a6a2cec59d0d35192e325869a8c8f193434d45fd8c8e1a6a2d0c5a10d3516962d2869a8b4f169c34d45a38b461a6a2cfc59f0d35011e2b58046842f15ac10b45858b0a1a6a2bfc57f0d3515f62be869a8b03160434d457b8af61a6a2bbc5770d3516ce2b585fc8a7b14f434d45378a6e1a6a1d9c56b07650ec62b583b0801b15ac2d9400b8ad6193a001c00d0006002c3d888310d4e20d245fc90511e62f3244dc31705a522260d088fe910b0cd436ac48b0da921a63198801006e307a433c41d0572185234dc69b11ad0cde19c8075066e20ec4b5441b88321ac42ae850109b2148420d819708121e3c3094841895630f2410c32d15451ede0a08c028d9f135c367476788121e3c30747238be22b9426a84088d371a6c444470d8866126c22f46dd892a016436e45ef868217ba384c02b01911b7e331893e8db703e40ca81168d9f065c28e46a589ae27c234dc6a711a90cfe19f870c8c331a9c46945db94fa0e6c3d280088b3303a44c5427b8e96241a05ac5d70b2e02d453587d303a625b205ac88b0a56222429485d70b2e0ad441c81d30e121d1c3648795132209ec43d81fd016a17b430743f989d60e2c5cc41238a6e270a08fc123023e11f21d0c03307f20e821d2c0fd00fe1e643d188f903f61d2c36689fb05c628ac16a8119022e08f414a8b73003602ac486809b074a1c8c09645758876042423e412b8cc60be44ce8129025622fa086c0d1021907de0fb81bd0c4113961c9838b1771132e22a85ad187a26b40f3836c895f07f413143e9856a28e205cc0b910d108762ed826d07d2155a096c21d02590b3e31e81fb126212ba115c5f5040a15d20e0c2b90455044e352869f022616ac0e041138d3e044c35281c082270b3c34f81130d4a) (ReplayFast.packedGroup 6 0x23861968bdc919b14f42e548cb8e921d1c3d087cf171d23164c18570914f1eec4788570914717441f74129825e04a41f74897928a229c455412b841e04aa43ec50108851bfe35e88ba889f16b422741398dfe04e2435c43706dd20f621b839306dd1fe629f821111691dce46588b50dc619c60fe80f30f1d0bee33882fa828b0514183442f96d208d2080c42f020211b2346c0b10cfe14722ddc9310cbe2b74573451b9262146c1d48ae70ee6197c186451b8d1a1fe428d85ba8fe32c1407287f08b7716ec414c3a90ede0962403c4ab11c10ede0588427088a0edc14940d381aa034a3dac1ef12c102c6058851c85b707f416d8b370afd15b629b85628a3724c40fd85010c3e11ac30d856d15cd02c6058851a83bb076416a4143859a23240a180a2839b0e140e681dc8f5b18d432c84608f23167429b857c8f1f01fc17141c1826a0462029c0530381099630982650c191e362d68970885b03d41b440fb88d611c421680fb08111e2e49683088eff029410547778be624d44ec476d8c8e0eb451844db89b60f1c3da475f80ce08da0ddc1bb0c411d16264840e86a710d41a988e08e7b0e0416a472b83320f8a391c01514fa008c00847198c8e10cc3a246f188820002365c0010d871964089402585d620f200ac01500020094445419b90fa066a056c87d0159106e43e841a874b21f41d246bf90fa2a4a199c87d06651ace43e878e825721f4095469990fa23b2105c87d0415014643e8050803f21f400f401990fa0062340c87d16890da643e83688cff21f438c40a990fa02a2296c87d0a59153643e854c8cfb21f439e466790fa2d92211c87d0845197643e8ae08cab21f44b345c990fa2e921a2c87d068916ae43e8b46810b21f404240f790fa03da2a4c87d15f1144e43e8abe897321f444b44a790fa2ad2237c87d1145100643e8ab287df21f449d43ed90fa2a621f1c87d14ed0f5643e83d4878f21f4359430d90fa1b2a17dc87d0f210b9643e86c284bf21f4186409b90fa026a12cc87d0f1508d643e86be839321f4414416d90fa072209ac87d1375041643e890c804b273c0b68105026a071c3368873004a316a0b6c8b302da23540828015026a071c4e7866d0cba188c31586a910e622ec44e882f115611a443e859b091e01fc16a87410e9223e449887830f42209c33d8a85151207f42f6872307de1612082c8b3026a218c11a807f0cda21cc09a81ed10d60c5444e801503de079c1eb80cb02da1aa41f181c7139e1974311862d0c5615841c6833b04b20b5c3a08931176221f419d88f90eb224c417c82f7150a1ab433d81d5097209042f6890b0f2207f4378810505c9096645d811105a62ccc259874102ba23020b6c1350cd619a42f180110012004c3d885e503e60ba45cb4135802a04d4000c6a70001056e2e48880826b273c3368873067622cc315866b172e159c1c688ab0ac6161c1fa837313c6222c00a88bb04be19b443986670cd21974311813506260c5c18a884f10d6003435482850506123c20c836102b608e412c81650b0a049c1d182fb07761e043af4135916618ac3358b970ace0e3445585630b0e0dcc1f1801504be218c4e7888b105e227445d866d10e6197400686a910fa123c03f83ed157a2a24226844909ae109c1e3877b0efe1d6449887ef02da2a7409a8512878f01fc05f83c687db1e643cf89310f02297c1e3425f939e19ac31583ed05d22e5c4598563138a048c4f1858704bd0ab624984190d321a9212fc8ab0cda21cc32e867d0d5210642f9833b0cf6205c40987610f2a184c5ad82ad050a21ac18a825e87db19ac334862b111613e42d5878c878f2a74542841907760f0402b883a83f310642f98b5b04ca184a01ac35f02d1005633586690c560e5c0fc80350ace178c00a84f8806b00d40fc8015111500d601a84e907da19541e340358cd219ac1cb80350022004c3d886a711650f1e0fc86690cd60e5c46240358cd619a43168035001213a423141f983f20f1c2d68946878f07e4334866b072e18ac2b08565135a178c33f846f00220fb43b684a9100d07e6334866b072e199c311862d0c5610042b08565135a178c340867f08de0044231836d119a00b40fc83c681df053407744018cd219ac1cb862d0c56168411a85670bc619fc00880130012118c0fc87b1078f03bc0a6840083f319a43358397139e18b41f68463094e126c07189730f59005620086690cd60e5c46280150d4e07e41e344018cd219ac1cb862b0d4e249c4b786690cd60e5c316877708c603a420088c5002a1a9c33681c710e6218c4218bdb0a921e2418a82b50e560b62200c40112df1a9c42744018cd219ac1cb862d0eee118c31586a70802249e5cb85668803079c5ed43c7908619a433583971212279a0fcc6a910c619a433583970cda18ac0ce88070ace071c4b786dc802b273c3368015091a16ac2d4859d15b2215a00ac6690cd60e5c31680151212118a00ac62b0cd219ac1cb83c7029a10042b38441006a005407789270222079c0fc859f11550056334866b002213a41f688ab0c5619a43358397078e05342008567038e273c336865d0c5a167c00a849710e6230418b85f318522b9a493c62b0cd219ac1cb83c7029a10042b38035088203bc3b681110b3e16b40fc44018cd219ac1cb862d0bc619fc008801300120fb4231876d0956))))) (q (q (q (ReplayFast.packedGroup 6 0x1e54408854b0da10e4e3a5850e83db07b43c4436187ae0f6c278432d8a0630c218fc501126207ec57380f70c2e187428d846a85ff0cec4ce42018a6608045c342f3983e1e22152c3730c921264219884c84bb17f42ce857a842706743528ae9022d084618f8788837f190c1db41b18c6a18b421c843b0612292449c824f073200220b9c4850889056e42788bb10e6230418b88c482ab0cb43c4414f8a560de41bf852c82971dbc35f40eb81d6148a07bc4ff167d03ae25b8520816b1344222409794be220a040c4331105008e15b89a28017079c3c6400582b600143c480b5111622ac04088430016210c19786a90d42237427680eb1182025c00a83910c9e008c53e80f700fa2f6c0de8adb10e605042d840eb892e24ea04bc789119e078442186a90d42237403f84ed11822b6c439809707160b5405bc48b0e821d240fd86fb0f821bb204bc6a111ba0cbc35484ed116624842f585c3110a0c2406b80970c6a2f6c1c98462812f0c2406b8bdb0fc9020605a888b065e0014455815b09da3064074859903560fe40758097016e058c06c898880171a8446e88ab0d5213b40058873062a22fc467843f15b62302005c8ab065e1a8446e84ed0cda23cc0a58863056a0204467839100462e5c21f80f7086a002c4868bda829719b447988ab0d521a8446e882f113a13b405d88cf07222e5c37589aa816b056c00287890d4e21ec36584a9110e02d4189832910de07d445f87410b4624c452e869f1206052c2cb885305da24ec5d888828297198c365888703ea1d1c3e785fd0e82175c0f085510a52053a05ac4ed0d3e223c365888710f612a443b881f00fe18644818839016a214c05d893b11062b6c36a886f066a0a943f8845916ea1ec205dc07f0be602045e6852b0856162445f82b7055e09743e487d30f9a105c47d893102fa1fbc4f486b30d02100c27e80ba827f00bc07840bb8be60e9c3bc876f0176264c30780b3082e0b941a185aa817717442ec8a9b167e0962002c005117600145d5405d8b2a175c4ca40058f120014197832910de0c4c276805d111602ec3658886817720e41da859503c2175c45f81f5016a17f43a0874710a623e43e785a50aae15441b98529101a220c1d780fd0b0207f43c7405d911612b45b5811306e6221c2ca81e10bae1fa40fa4035892a210a003c46312c21192002c4f912de13b41da805d000a2484316801508c6098401a4005876a1a9c35084ed000e001453e85db01ee0e5c2ad82ff017630642cc83af012e027c2fd8873027e07f446e88c112e615fa09fc8dd1182140405340bb89da0ed43538007000a176c6018a7d01ee0e5c09f87e305fe157c2ad835f02d2025c05d80b70b9a1a841798237042210642c7887311ba0cec3bb40f789da176c53e87a508c61c8c009836e800f13b41fb83ff0ffe11942cc8960800b0ed441186a709da1e242f5800508c611943138433086e11cc25885990356058c00383dd012e02740a5835501ad001e0d581630b8216fc41185cd000e06fc0a580a105ce08542c281730f12106443182b50c2a1fdc39782070ab100162df85c3076a19e435386a109da0dcc130839f02d2059c2cc8005034e24fc1ac83610e8a052c5e182ab0c5218d458881fd1252106424184b109020e8c1d8821302aa0eec3c2872f0ab2218a02ec4f90d4e039407687b309f225bc3c4805d01ee06c449088730596233c5cb8355172506c6336801510e103de07680e90d4213b418a88cf11ba210c07b80150a76106449085cd0c12218c19d86d50eee230410886470cc61684492814f0bda1fac30640f78b0e0ed446788dd108629f42cd858f10c608440f3833b0daa0d74460823710ea249202ec1b101d21a8407b88730b2a07d43a387950f9e1d04498875911f207842a285d700ba2654586837d062a01fc41788dd108605d420c8615056a1c7a07bc1e10a8a06c4074807f0cda23cc16585cd0832165448f87410e921d1c0fd86fb0f9e1e5402e8995161a1854306837706fa14fc43482b7055e20bc46e88431182125407b491f83c20b5227cc96f0f1213e4445845901d2260c443859514ba10642eb80b50856214c2fe85a5054a247c43785ed03ea2a3c30649838d86222a27cc96f09da260c27c8c4708bd26560f0855689f30dcc27683b50f1218b42198435124213e444185cd110e0984244859503c2155c0b487d103261f045ab8501175a222a4c1c4ed130513e60118a7d09f1260e623846492e3198c0a7496f8d52240c445496795121a624b0c4330961035e33982cb01ad0d1e1a3830a92bb191c23b8bcf0c6218b42c28231061105f60cc834302f9251e19d866305f22a04356450792d20eb428386471462282a026c04d039124ee2198969070e141e3238506894710cc323815c86a7128c1a9493596420a4a0bec0f90b2614140be40c5818a039c4004805893620123a2c1890e89244602a81348e431c8411a490d8a760b2c31b40fb8c1e03ec306481b802a2572283c433092e206a07dc0b30cf903de2f8850701f60ee407b8118907b20f423247f98b4e1fe23c6c53b0f1921b627f8661155e2fc4058816f0cfd206e1d6864d121a24420ddc45f1036119421b81bb06111e263c4886c924f068409a447f8b2211fa474cc090f5d15ee29b857b11d216e42df8834921b0634207490b8b3a235a476c4df1355) (q (ReplayFast.packedGroup 6 0xa76192808f01ce1f8c0b4816109860a7400482730fc10a763f180e7064a023c0b08303053a15fc162429d8c5e18cc14e85ca858b062c46d428381ce023c19287e302c20c0c141816909860fec00484310c9a223215dc2c503d609f2129c62f04a60aec004429d853a0a023f1c1ab0fc3062c44547d98866125c5f245478c3e151c22442d786f20b5c4b287490c3e1e845ec47b787aa1cd218fc4850a02165c5fb85310fd61fd418f87c115510b965ef86988443099c3be8597091e0de420c83c100ae0eec3dd874f044217dc2f887ab05ca20ec32a855c8f5701fc0bc816b16ad0886133877d0b2e123c1bc84190782203c3f6874f03b601fc1a58b3101ee173c2ea822106660d0c13142978a0212142f98571052e067c3cc879d032e24c43de8ae7134a2aa41a086808f3722b44b988c28f1b081c38d85590e4e239c483461980fe186204bc33b0cc624c42518096831701fc17588d8808b03641878307031601123c4c87b12e60fe2060c0c1081503a607482888f0f273446f432b86560a220cdc6db02f6066c057810489970684057811c88cb005423240e38722132c0718437161d1c6e18d80050511183e15a81d318450a2e43981db06a10a2638d884e82f705ec30782890516098a3bfc9430cfa18523bcc21115820934165841f0f160b1c13f476b90d62c3a39fc4330e7d1c8e56c848c8e37212435388508def093c14046ed892a1bdc08e46eb90020c2a36ec59510ad1b460e9819d06361b720a7c385029d1b164f08ae917291b0e07e82ce8d3f06743b18ae917c519e61d1877b13710fde41e845e80e301c42b1425b87ee0fec22e422384461e22002c25b000906c60d887888ce323843c445418a821e2232dcc210f11194e32987888ca3231c3c4406d80da1e22326c7fd0f110b1616287888c8b25d43c4463d84b62062304c8b10f11000e001878884e709cc3c441a983521e222f5c87f0f1117a63b587888bcf1e1c3c445e58d8a1e222f0c6450f11086e10d878885770aec3c442a385461e22129c2530f11177e4bf878887330e643c4407180e21e222edca490f11051e12d81468b77096c58045b1927a1e222d2c7e10f11142628487888b3324dc3c44581948a1e22218c4310f11023604687888117022c3c4427984f21e2213ac2750f1109be137878884e309c43c442bf857e1e2215ec2bd0f11093e12787888aff17843c4457d8bbe1e22047c08f0f110936126878886630cc43c442c385861e220f9c25b03e5095e12d82568af723f43c4428385061e22140c2810f11024e04987888abf179c3c4455b8bd21e2213fc27f0f110a1614287888a6b17943c44327864e1e220f5c1eb0f1107960f2878883e307c43c442c7858e1e22195c32b0f110c961928788873f19b418440c3866a1dfc496409181da024406142998fb22e7a125c24b0f110946191866d059609443c5429789ae14041cf417b852e0a64131417982f605e222ac5ad08a909f613e878880d3191c2ba83ad00d2169c3fc8535125d152632f8ac888f318c414d87b6875711e4202414b82960eaa299c8f91262209c34981fd12c514c615a8b2e8a37175c448425f90421e220d1c41904be01e41f7871b16ae1ac40d1446595461e221a4c2e910b50cb631186290c4a17f443488c0851b1854146860c840b16442f98419083a105c0fd88fb126203dc11584430c2e1a44102861b0c3a197c340856f061a0cb4583422b8b2217cc20c841d082e140428285490a6201e454d822a828b0d240a2422383e2159c01988e082b7088c299815b0d4e166c45642238a66056c353822308ca237a111c20702b614cc2ad83ad07461aac353851b118603f424582770f5e1b34111455b82b614cc35382070bfa11942c382190af6165c46845338a36044400b451b82b614cc45b85330a3614fe2cb88868a3714cc0ad851b08ca1b0c28845338a66056a28dc15b0a3614ce17586a71089146e0ad8001111913e621380fd13f6121c44c415b82b6087e2cb88ce837f1aa4445415b840e11940ad81fd0a8a166c42f81bf11b6222c10f86a9117612d446e889d1882109c31f82d50e821d240fd85bb0f420fcc5538828837f119c2cd88ab11b600541ef88dd111618fc2208353086a24241c88821100e1e2400280b7908602dc287884e82b7081c27c88db172e161c10388d706e600542a2850308ca087c10181fd0b36217c62088bb084e2374280888b0c7e22740ad83230d0e133c5a884450c06105c18f879882b722ec62088dd0a02119c445887302b62ec4197880f102a1a1c47887970f82133c0df4503911613f635488da89f3166c45584b78ece11ce5cb88da83d307a43c4446594aa1192111c223023111c6009800900220db2235c31b15f511964db888a819f03f424380ce88b314fc1b84403893a0eb42d1864d0ce216021fcc64911050f5e6008be28177230c35586d506820d0c43282b50916140407e88ad0d12307408888a11066194432b83d711a2165c05d85d7153e0a7c474847087af14043a1839107460ecc48584710a6e17343d787ab12321d5c3ca88110f1e07f42be85ed0c2203dc32d8690876f1b541a0834301fa14042f984850f8e0b3c48c86f30f72204455488890d022b9a1cfc79b0ae10e5e28084270c7a124436a80fd0f8e0e941c0834316461eac48c82d508922a9c2a68a890342) (ReplayFast.packedGroup 6 0x13ca23fc14d09ed0a260a684dc812b053404a416182c20a220b2c1650511059e0b3828882c7058c144433186620a220d3c1a7051102360468288811f023c14440e781ce0a22076c0ed051106b60d68288835706ac144447589da0a22194c32905110c861908288865f0cbc14440e181c20a22072c0e50511024e049828888e713ac144443d89de0a220a0c141051105660ac828882bf057c144413b82760a220abc157051104f609e8288881f1a2428544038d1214421ecc6890ced0e96344840e86f71a242d943758d1217ea1a9c6a10f0d0d4635187868633125c4914033863200ca056c1db01590cfe30f852c82570c6409542058c760812115c63b04550b76324840285b70b7416d41bb962206ea192c34118b1003e24e800e850717f414142238a6a088a109c49104250c7e32184f8819f01fc06743118596194217bc487074905ae31f816a85e71e245f042f183d21de216fc31b0c1d0b162cb851a8577165c29842018c760802038c1e900e102d621480b48557190448a429d8c7611fa143c97917c1098e24886a484bf0d0c2c942518cea10f2034c67300d101b6165806c8203190c08042478a722632118c49306f5068e33481a2813f027c1284225802a097a10fc5fd0f2106a632385748347177461c40e388f2038a0b8c1ed13ed05a6274854082b728444888a12816f1a845d48786807f135c24784a506360ad40e9807f06a21d043a487470eb224c433287c10e721e5419f817509721c2c30785d10345001600282470b220e4429b864b0c9e00fc21a866f0c6e02dc3d288da816f06f422086ff016d00fe1238591096d00f601e803f0f1d040e1928288819b1c8410640a782e20332034c24f119901162558068804f15c44ea8896802f05a41444005800a087c0028597002e1a9c46840178a7e001600280170b36247200bc247000b00143c385870b22005c45d863f004e210c1128537076a1514460885f11de0a9c1184027802e056c00288bb1116164429b878704320114143828911b6262c354832f0c7e20bc44e84850a02029c439802703520cd449682630dbe02943aa87510206319a0d4c015160a2e4c1cf807d172e095412781a90f650a1e21383b50f0e236c143874f0f4e1eec131834109fa121428084d70e160a4a143c8f10ae21aa2139c8271012226a12ec211061108c62fd85bf04322d9c2b640459062230200bc18b002e164410c86ab106208c4002818b107e22e4245878704320974022815b07461e3c57182768463062c002823100030004422423180fe16440028219044a20c400088c2844b056c07e8487062208943a6413982721002002c591000907165bd8288800b09cc00288da816f06f45ed81c4800b02dc13982310882161c2cb88cf072214dc3278767002a263429a8b971212001421a87a5100e18dc0e2c0d5038902de13982310b0e164410f8767016e0d4c23940b78ece0e4419686470c72189c31284410f0e236c4c685351212001440380b684e708c410c818b04e601242fe874310c109ce118818b076a1e1c10c85910b2e09cc35586a7050e234414180bb10890a1e0c584a90866141a141c3910e8614dc327876703d207c42af857d10d60db42388bff12560354260891684e712a4443825382262232123c59b115508c62cd8215923a22aa097c34106860a7a094c4e305110496270828881b3189c31886630a65031619d83d881570e541794091917a2194461884503a61f1c59482d481130bdc17c8247025e1eda022c0fd117100ce17b8b91047604a2015c3750d31009e16682cb004e15ac3d94027858a062c44586a901ce1f8c16280c5065230ac004818b11161a843c38091105e227401580050c5e009c53e86870112058c46785cd0b7e170c3fd8127050e0b9c43182b5006607f41ae82aa8067165c03f8b610e4a1ca447c8aa10fde0b7c1a184b8804f062c44582e7006601840c582c506521f8c06280e71856002444586a10f0e01fc01580050882009c31786290c66218c0e98683056a02ac09280f3042a011406c88c1047205842808c4100e606a434b88cf0f5e175c39d826a842b01fc5e783a3075a11fc57987d48157218c03f889d128a14040d488cf02a602ac2f685cb046223fa0d4c3950ac2161c2cf820708861c942ac40ab82a60c7a019c18b11160b9c01582c5000a062c455848f01ce1f8c06283291856002444586a10f0e0534088886300660c0c10a87530f7e074c267882f03521fac3fb8419056a166c2f787ab0e5e148c055822c8067039c3f182c5018a0ca461580090316222c048802b000a18cc0b08307006200cc2e1856717ee233a10ac79510c622ac18181a98c5e18cc34185cb08320ad42cd8a3e80bf017c0d440ab815619fa0d4c35d0191009e0c587e1004e13f2048c321012224b20d2cb3510c9009e0c588db0316039c3f187e105ce0c8401582cb0c5218cc0628c2b00121a843a2840f09ea05840508991031a009c0188033042a171c09283c308ea161443189dd119d024617e8bbc805700ac1398619064a023c015827304a615fc0d4888a80570c94073808f034a0a740518283005607c43f1816902c20c0c15d863509ce0a6c0488bbb021e12b41788645019109ce192808f01ce06943f18161053a028c1418169031600ac04782731116191429280c884e7130c27882731115))) (q (ReplayFast.packedGroup 6 0x191c40084590989063634386690af5011624b80450319096e3b681ae8257116c5e04033867604ac1c1803280270024238801300220dc42c24257862a21ca0fbc4970319070e53f83cc828b0f7c0508257028906be39f82ed0e31061e1ef8141028e232418781ad04ae2a440b1402d8d4e00b2097c08d02c9046627d80f30e1d044e0b28271060d041e04b888a817303a43864097805a2232040c1db13362df2033c3cf0792019c205405d820609340368141061d00b626e888114ba0174481802d095212644bd402d94ba240c02e84dd1102044c443808103c2025c08c8107110604bc219802d01720c9c437412f8c5a19b405c886e8233025c02e84dd1102044c52e8903110e07dc429894d182a16bc43d8aff112500b604b805d09ba22040898a5d110e07dc429894d020e220c21980b910de00b41d88afe817317cc33d881710261d5c3c981af132d00b604b81071106017426e888102262974481888703ee214c4a685f3017200b4319854306120c3c0c38929063213241d240b989ba220421980970226221c02e89030102078423a85e1163224cc05c80e5100205043d8891703860c3a083c05d09ba22040898a5d1206221c0fb8853129a20e404081e10b1217cc40f8adb0a021b5424580fd018221bc1a18341059e11d43f585e10b9a03ea04bc05d09ba22040898a5d1206221c0fb8853129a20e404081e10be61894314862307f20bcc14386d50b5e21bc19a802d064e041c1cf81690282169202ec9030bfa1b2c4438a5d09ba22041778853129a20e402e886f15b6025c441877b0f7212640c6887b15fe165420c849507460eec1b982db101901761778853129a20e452e86cb110e04bc37987410f72261c12d888301fa140436a848b11120d0c1a0805d020a046202ec66d09ba220402e812f0de60bbc429894d1072096c4418be308ea1a1c2e68a5d0daa0d041a187b90a02122c07e88890fd61d043658887103e165420c86150cfa1c6c482425b825e1d04336805d05de214c26e8881129a1b2c52e8499031a21ec13b825b0d0d04be32b82ef10a61374440894d1072297447c812f0466220c219825305ba14f45814233926207ec03f80fd0a02122c119412f825e24c40fd866d00ba195c177885309ba22044a6883914ba1b2c03f887b092a09dc343865904b6220c07e8501046708cc23685ed165909de20c86cb110e165433682ef10a61374440894d1072133c23a84e909be2c0c0ce89810a7a0b544f085a50172071c3df85cb05461e542f68b3a825f137444082ef10a6253441c87490f8204bc43d827705b7133c4f9847484ef137444082ef10a6253441c8749025e21ec24a84190d96221c2ca87470f2a19b402e865714ba1a1c2e686590c1a17b4119888304b710cc12d8300846707ec47c80fd0a021b5416d878e825f1f0437d81fb11f20bbc42984dd1102253441c8a5d076a08cc129888301fa140436a848b111204bc13b425389520e2a119c2ef10a61374440894d107211d45818be30a7a220c21982dc80bb0bbc429894d10721b2c4438a5d04a61d0404b886f00ba21ec3428232812f24c452e84dd1102025c5d884991105017624a84190b2a094c3a387cf0e921f0437d881f064e0ca40f085d700ba1ac458f855106ee0df4216423385de214c26e8881129a094c3a486fb0e822974254809710de0ca41198883071710cc4b48b1885df086430c82ee8627125402c81db0b2e06744f789df0d8a1bd437e84d90f961ef45458bfd16ad0af62678475054b0674362426188c22eec1308430831b10cc39f871912d206341c383a484a70c4c169408189ba020438d88be810307dc429894d107214ac2c4808114ba137444081f710a6253441c82531106122c28080fd15b60b3c43786f30f9219b41198ba308ea283a129c2d50a5616243a0874711f61f3c4f4855307460a92040c4dd11020c4c1988685170a0f5c04041f783b631740fb85f314b907de3eb8404805b2eb40168253110e07dc41c82bd08060e2c06088828717137444084a908662034505893307162adc31b80d501dd0eae3798be2857b2f841fc80c18916140407e8be3059e1bca016c253110e07dc26e8881095200b412988870a56162403f856f074620e40ce888d099e0af426e888109be2974060888308662c2419ec47d05db06341d242bd97c20fe4060c50109161d8c36187b8805b00b412980c1110d07de4a683ab10a503063eb87cb179a1f7c3a584dd110222342748b03156e297434182d505a6076c18b885310de0a8c12782bd06f6172a016c253110e14ac2c484dd110212a40e3802d01820dcc0fb83a300fe15bc19e87d683ef137444084a9005a03041fa845104a611fc1e88373038e221c2958589111a2adc2a987c90fa623ec36681f7110608cc202885284670bb45f1883883ef192431b823303ed11fe26e8881095200b406083f506e6071c12988870a56162443b881f0826102c052809d09c217542a987c90fa21f3447d89310f821fbc309888d00fe2e0426f847f11062c241d28a5c88ff0fd426784e508fe16dc590851f032e1acc52e44e18fe6155a060c46108660ecc1e783c9145e0302129c4dd110212a412944dd8de2223225cc0f315e9124e249805915a2272225bc13d0bc905ce2138172895b175c0f088cb05a9121e0498284866f125419b414d829a) (q (ReplayFast.packedGroup 6 0x175c00088ab08320a1403282b50c2a1fbc0eb803311b6110403dc71b0d8d019646d81070d520004455803311b61104142882f113a041c38d802307c5016e41689410ab9008e1778419034a10ac0f0863f0bae125416886c711ea1d043a487470f7a1fbc40888f90df61f3c011828d0f56155c2a885c906fa14bc08d86b4806722ec00088ab05de078453c86ae8003019402d8001076a041c3538833114200ca03bc085020d0196083808500b70004032882f113a0ed4019c2ef0bae075c18d82b50d8e1cdc136807b04d201dc16f875d0b2e06944838a3911ea02043a08747040607fc47c86c90f9e28542e9803304921ccc39a87310da61ae404d83d50802016c07f8131032a05e4372406580ca236c08386a900020c6c17781e1034a04841fc811107ae07dc4604121917e0bba08fc3ad0c7e0364085c491033a135c37987990f7204742268bb504c5019646d810707c61aa445d8065013d0086354810511b500060008021020b1aac0834021820e000427e401991de0bb445a82a706e9000600081a5076a041c177802105d6041410c81530d4e0d6c422801901760fec4394105820e0084042c2e900f31a9c432402185de078403f8001088206942eb889d105e236c42e871b020a0ad42cb88f50d8e1fbc39b8811058a0aec4338a8704da105c2fb80790d2a0bbc0d283430102008404241058882069408382ef10c60f8c08888bf120a169c3a08233017b23041c48a0a80c302642e440018002018405e8bab00c2000404fc49105de07840d285d705aa12b43a087490e8e0d8c47c89310df61e843e78795007a027a03ac49114f60e1403f89db14721d043a48747040607fc47c86fb0f421f3c03a8199039102f645d8491105e22740d282ef03c2175c16a87410e921d1c47c89310df61e843e78795013f2a242a884cb02f60fb430d85c880c3000408382ef0b2e019403082e910b1018600081a505de1624032809f0b2e161c0f081070bae0b543a087490e8e0e0447c89310df61e843e08795007a181c1b3806109f60d242fe83ad093a1dca04fc4911755019617785890b2e161c0d281e1076a175c44e882f11760b54431839709221d043a4874711d6230447c89310df61e843e087cf0f2a0eb430385470aaa0dcc1c2806100ca027c30884130a32070a030c49100fe018405e8603083a1a4430b865f06820d0c00f40bd89222a2430885210bee17c40d0872a813f17b434784af0b0501962828491055e0adc3028079020a1a0411f85bc80c30adc30586050a420664359400180c200044214061820e255c1da82ef080610144a982eb11b622ec03088c11882109c0d28501056a0bbc0f089db14721d043a48747040607ec3e086c905660a4a030c2ef034a0eb424f810705d606ac0c182570352191c197809f017a3044085849f02420184032847d06de24b406b410b893e0bbc2eb810b181e2652085c3730796276c20983830e8d02f6336849f075a06940b18017027605041d083a50dc6048434383cb07fe02f4205409f8cda127c32383ad020e0cbc17580e10216047c165809f0dc610e414a809d0749060e15a81e10bae241c04086c70e8e0dcc3f786c9058a060c50a4405834a041c177815307c5100e2cb895282330eb406cc93111f20cec356899701b20462106c8bb0906122c5d3845e8067069401982ee82370d3407a820d02361c821fdc4330c8e0eb424b81af028e1a6a186c30d08010e2645d88c1174e125c4b4415782ae0c1a15fc0ed0f65050e19582c70b320afc09d8143071205821fcc10707c707044aa8836879b0f3446d407580ea181c54483e3026a2dcc54540eb822e03d409a86b90996107407586be87e321144568059092a0bbc4ed840d0e9203f43c188c312d60e8c36043dd840e14ac2cb81db13b628e43a0874711f61f3c202860110f10f461748864864f109408c431589ae16344ed84530ae61d043a48747008223e43d086c90f9e07340564259864e219210ec4910b1214ac16a87490e8e0e043d087cf0c0e2a24545852704b107d6421818111550696083835116e100662cb82b50bae0c5410c81e100fe21140fa86c70e821d1c39b88f90d921f3c1368269043a069411d833900310f3e26b8a6112cd0f361a9810683830b9c4a84105820a07021e4c3dd01cf0b3425b40e181ce03843d9439f89622bc21c5c379091e1e8c05a86bf036e0b5a1c4c08f0f650e0e3ca82c486ef053c2264371905e230416d88ba86c3218c25288aa864f0ba446d431f81260592184c2ef11521b72081c10302c20c2c1fe808f100213c2177c2ef11a1022e046801702c2050409e84f10b02022c1844319833214145b642f389220bca184c24d06c10bce02c849307d6256421741138276044a177c8870d4e233a176c5c10b7e23ba053c4a1014d0176165805c84f3156c243412f828204bc0b2892d046309e4183402b892201fc3f587ed126223c462e80f714c2113411881cf00550b8e028822c85bb02a40bc86ce85b70bdc56f42cf8bca057c218429b88e6024c00b4295919204ec0514285919e1654455408b81160fec1f88709050904b617588da819f10ec3da836e803b109c07e831f1456033c3d7801d0e961d5c1c482d505c61dc414a871d02590a1e166813d061509de195808d011e24b42ed87c3059a04f4464427188660a6c0d787190352) (ReplayFast.packedGroup 6 0x205c3a589db07c501d600f8061975622ea02bc08d1259009e177859701fe0ae443380570fee1cbc50a4025825a211200fc02700c200b417780ff09221104012859714f60e141bf836303b601fc419807513b60ac415c801e80c3009c08386a716be009e07f8441004a0bbc2cb8027034a18fc248882f113a076c03a8a7b13b60ac415c837f070a007e3a087490e8e23e437d87cf08de2a2c11e801e804f000403c80ff09ae11040128999105e22740d282ef13b61d043a487470bde0d3c3d087c10f9e1e542cb81cd1516063c0138661078e1b5c0308099032e097c0414061834a1984177859701fe1a041998977033e184c345851e804f236c00080ff0882009403c889d05de276c3a087590e921e840d28107062a165c26b87470f9e063c4cc8a8b011221cc336882f015a22ac2b888c1075a191c42180270f2a1f042f7893100fe055405883ed00c20bbc2cb821901fe0694525833312ee02940cf8613125a147c2f684fb12b902c649880ff034a12d427f84290976128403d8127130901e60008843034a110408381ab01fe009446d8155105e227417780ad00f2133c058887315b22f9c0d2874f101e046c35640b18cda0174070810a80f303fc2208025113a20bc05682ef11b6041c03c8c4111822f9c4558843035600040aa81a505de1d3c3eb880f071e06a408d86ad10e619b402e80e10f66042c0a1808f182215fc37b40ad81fe0694177826704421f5c1c7407985de037c07f8441004a165c4cc882f11b60694083807905a21d043a4874711f217bc3e086c9015a046c28e816b0d1901e607f8441004a266462e82ef01be03fc22080250b2e01fc417889d11b60694083874f0e4e1eec40780ad10da046c554851d016201e40b584690cfd046e4558001108603fc0d284fb0a02230444b81a90c8e0eb43718477179e03cc3168439132e0a442f48873066a17840c2824f1821044e19581130b31042e00b81630126023c09e814100fa03ac3d940e781ce1eca044c317034a198c000833b04e60bfc1478088820b04ec0b240cd81260332059c2ef03a206940db86b50d321afc2f88549150e1834059840081f700040d282ef0a5617cc47280fa81ff00840834089836a0222036c62d086a01b2075c67300d9036600b829b019b0e7413b40b581ca03b43e1409f81ca0afa043ca3100f70cf423b40798002069432f866305f5019624a80550342295c0bb4025820e009403c8862804b041c1748024808301540d080b4804b069408380010586253c177889d105e22ec46d88430922010401283790b2a021c03284d109aa027c066887300f6071c16b80eb063a17c406c40eb85de165400082d706960c742e780d98ed21952066c4190c7e2a1433d86ad0812145402a80b5823a271c1e0409f902e203c3a588f10f9615345c74065834a0bbc1cb84190b2a0de4248863f0002274420a87990f461e7c3ce805511f224c40be87810f2a1ef43bf83bb0bfe052a012c8ab0b4e069445d894f10861244417889d05de0e5c46083ad004a135c08f810b01be01940e880b50c0e027c2f883ce816b06743d1879d0d9a1ef458f811d0e1603d428b409f834a18fc49880f705de074424884d701be0004532860714c22804289861f079e06dc34987150e660d04122406589ae067424882d518ba1d2437a87bb0f422c7c28e832714c900964a7884311760694083882f05de22741cb88c10b4e01940128872813705043754065929e210c45d882f034a0bbc44e839711820eb432384910c7e198c19d80d911ee1bcc3a087990fd614a416a8607151215340e88065130e026c35685490a2a25f434c409b8cc618fc40b880f0eae1d8456983390e3e1adc34c82431595019617781d10922181c0d2866301be0c64530844d036e152c34c84cb0be215243338bca804b1fe4000815505860694336807b03d608bc3d98025050d010645d894f10861244417889d034a000417785890be601941bc8419010e13342e7809b0caa1da4020831d05a610443a5838a8083069419d804081370bbc0d285f3083213342e785d506f2162429584910c7e113420a87990f46015447d893102fa239407b83ee80cb236c083894f108622ec0d285f305de1624248882f113a0004161821d038e078c0e8806510e601ec0ce84d7013629942268a890a26053c3ef88fb0d9a1d5c3f5819a8137162429587990f461e7c3ce88fb0d9a1e543de88e501d501960d285f305de1624295863f0cc619ec032880f1026135438b8793067d01ee0aa82790546304403e85e106be04ba032c1a50be60bbc2c4852b0c7e198c33d880f102623c438b879306ed0106177852b06f201fc2c581a50be610645a68365008213342e785d50cc60a6433d8209101e23c43e58ad3016a0b92019c065115500962d388b50b0614f415483748047209c54e80cc800303fc17780230b2e0ad40eb8033020e175c012844105d6000420c8181058a01ec42240018066000448e402580460bbc0eb802508322fdc16288bd00f701ec3f7402580460bbc2cb80330002041c452809f004902061748106804703fc019810707a200cc083809b05d6110400080650e3602041748855103a008c41b409b813603fe08280328137041c000803300ca041c01982e910b20bac04f8836810300cc0008901020d019617483088067041c46d86a905de)))) (q (q (ReplayFast.packedGroup 6 0x2091c1230001053e29b80008297235c000400380060002098c8d3000104b62cf8000824f193c0004121906a000208fc913000104762ce800082370a840004119860a000208bc8d50001042e20f800081ff0b8400040fb8e260002079c743000103be1e1800081d7269c00040e98bbe000206fc43f000103661cc8000819b26a400040bd972e000205aca7d000102ce00984208163293400040af935a0002056c57d000102662ee8000811b1594000408983ce0002042c1ef000101e61ca800080ef157c00040758bc60002036c39b000101862b08000809f158c00040458ace0002020c569000100f629d8000807714e40004035871a0002016c3910001009e2d68000803f16a400040138a8a00060838027003e018401d800100ee0f74177400185de00ec1ee810707c60bbc01d81a500f216242f980ff105e01fc0098111033a00f4460804110e600044558035005a1bcc3a087b90fd62c7c02782d51716238c5ad80f503a2173c34c40418026069418b80bf0cf500f60d280ff0182004a000c3b501fe004c0ce82ef0002069408385890be6218c161882f08ce00f43a0874711f624c43ca89e901ee0e9c3b786bf01f614141a180f904be1b8201ec497086619b4009811105de000408381550b1214ac4c382d5038e0a8c48485e11416117449985cd01de0dcc069854f14de030a01dc107007600f435381a5020e0bac07f82ef108a0fc44ed84a90b461d0411988c304b6094a01ec03b034a01fc009801f01fe0bbc01e884300820a2c43987410cc60cec47c8931052220b434a80f3174e230427d873f1009010601e884300760bbc0d2807f11b6165c07f882f03b6004c02088c1008a22ac24480891262276c3a487470f821e5420d4045803e252c000810702aa19b40b4835d06aa176c35e83f7070e24243418509049e0a8c5028280808300040d2810702aa19b40b480ff0866126c323827107ca0c0435e8261121100f60d288db105e00ec00980ff05de044418989db11561d240fb86fb17c6230201dc107007621cc01e83e3034a03fc19d8013062e198c0838adb05a60ba43a0885b0932128a01ec10707c6069407f810700fe236c00f8013007621cc19d83170cc604440ce8adb05a62e9c460832d0e821d240fb815d11f21d6449886fb0162120c413817505fe013c0da815a807701dc08383e3034a041c000821100fe236c336816901fe218c0098111033a00ec460848b0a022f8c07e869f0de62c8c2678233084a169c1cf403b802603fc0ce8111034a041c03f88db105e0bbc23381f701620a1424a8419005a1bcc3a087b90fd6045c08e86db009e0b544718b8b01ea01540e884090d32173c306402d81fe069408380010832004c0ce8863058620bc47c802d13c21bb43e287bf00aa1d2c0be879505aa1dfc0e385cd054624242f0402d926223e407f8419092a004c0ce81a505de000426784d909a617842e6802d0dea1be437e88e70f2a1ef44c382d50c1a2d5c059868f01ea0a42016c8f901fe106424a8013033a0694177801f0002045c08e86db009e03d402a83690efe1fdc3a5808d05a9004e0838013004f227435388a0804b2e743fb4013834a03fc0368013000201d4016866308ea009419582ef0c7e0cec2348ad915b600ec2e6891b11f21d644988045007a0ce441389970942152401381ff01ea05b201dc1a501fe2b6c56c832d0676086433186a70d0e2304315866b035e16d4455803391ee25c424a80590cf1004e012806d00ea00040168033015a173401d8013103a0ba4417403b834a0cec07f82ef13b21ddc40b841d0e961d5c4c3820a802700040368075005a069419d802501fe2b6c01980ad0afe156c2e682ef00fe11d4088801f065a0214058841900261d043bd87b90f921fac4c3828d0076205c3ab80988077069407f84190c1a17c430a828d092a007c0008a85094200ec33e84db015e0f9c5e2401381fe106424a81a50676198c17788f90eb224c419c8827132e1ab433d84a10a9207f407a84fb0bda004c34e8127159606d4011865d008102c642b82e91155021604280bc808b1a9c10a8119118100ce0d280ff05de16242ca8033010a218c56d8045118102b60d280ff00da00940008075005a198c17a847502220cac00f86a70d0e218c31686230cd622cc56d82c3012609e4460818d050207944e080a10472027c10a8285074a0834231816708320dcc0938929159612043ae83a3156100b623a832b10e619b401685e100ba17a404f812f02820d6411881668133209c0d9871e807703fc0008523051a18540d0867d00762092046c1d1036e1aec211406d80da096203cc0ff081e0692036c02500f20bbc1ee82ef11b6076c0d280ff00da198c19d8adb1186126425180898e820b52036c00111b603fc419832b003e0bbc43980cd00da02240c981a7035a020c2cc892d01461734125827d060e056442381bb068a12a4456406d8002086408880ff034a0bbc07680e5016a276c1f8845900da1d042d1800f0466230a044c001019a0cac07f81a501b20a6c0b0812502fe0e7409d813d0a7a093c075859904fa1884044833505fa1b5443488c281131eb412e40838656069c0d68599125a028c1258157050101e600f88bc804b009403c8a09108501e603a847500020cac07f81a505de06ac07482eb021602e443988c11762) (q (ReplayFast.packedGroup 6 0xeb447b401d8cc60cec31f84271762205c40788150ec21c5c3cb82ff041e0fcc12083a90eea02ca009c8db02b204b41da805b0036222c45d889d105e007443181d3056a00644608013084e1214280846b108606ac01784cf182216dc04c814b06e605cc5a88799082e10740fd85ef126900be1918015016a1a1c03e85cd0282060c0b18073005e200416a830f0e8e08e439c826a803b222c46d8219003a0f8c009c8c10a02006c45d8485084e04b41da863f105e0dc417b82330fce03f426a84490de61ee41a0834311120a7c009401d829e05a432387f9003a00cc3d9405b8036236c44588bb113a06940cf818f10c6133c06788ab091e166c20c807b00d221cc19d866300b62304323808301b6071c0ca81b301ba1ecc27d8505019610ec0848481074602941398c5d00a21df41df40a5832a06cc3d98647087605ec06a8155031e30440d580a481bb2e244a086ac81070cec331805b08d222ec247889d105e210c02c83eb0d8a227c0ec81cb124d01a600d88db019e22ac445818f099e22ec03480831182229c2ae4083834a191c06d8195036603743d9407b8036053c0a583f501fd01a600d88db033e218c067888b02aa063c0d28015029e304421e805d010601a407f85770af201ec070814303320f2203dc88b031e04a460888ab099e055445d882f108612cc16d837107d601ec0e38635059d033e44588db031e133c0cf8863034a006c45d83b5025a033c0a588c106e6109c242850102e62d443cc841d03f617bc1494057865619d40a0810300ae0582080c15b09e103ae03b811681c700d402040dd887600ce166817a8033006401940a58c8e069c21d81090149028e00a8687099e2b1c21e812b014502960bd848101ba15e40b082750345028e2db80150d0e133c00d814f06e604dc2228161084a187409d817b0606172c2f685f90d261a440518341080e029441d40db8036053c022813706ba05f2067c19b006500660a7812d003102e619080ad830e05041a340a188fa036c34d40338c8e053c09683ad0b7204c200dc01b0316236c0df8033079900e61a9888a8067028445588db015a110438d8015111602e405e809b0066218c01c88c101c621cc1918687099e157413d87c4807302b446d80a108821c6c00d849b086600e443980c50e82241a05cc8db0142222c4558419113a02b400a84df017223040198863000a0ad406786150b9a026c343832310e6038e5d88393102d033e15a81d3091214043f587f70fea23e40fd872f0f8204043d582e30ab100ce019888a8173236c44580ad0036126c01c80b9006621cc43186630676143c25187408143006c07180a0817311d405c40a1815a236c00d802d095604b4093815902d623b431e40398036053c24d8647086600e407580a0817711d4198818c815b222c46d81a502f2006c2208353031e1aa404d84cf115602b443986630676016c4608ba7093603143a0889a815b236c0c784e909be06940aa814f032e06dc3d983550a11028600d814f0936191c374807a80db01dc0568aba807310d412880cf01d60f6a019c2e70037006c04b80330d4e006a019c8450036025c1a8801b006600e404b82e90b9a0474355814f10ca074c15a806d115a006405d406d8b36060201cc033003617f408e814f02f204840c98039010207cc2dc81b9037a0ebc0ba8659086621a408585c507b20dd426084c712b602845a9847a80872b6c4614033803604742fe8097029e010c03b80ad05d206ec019806d021619d408c84710b7100ce4398663012e0ba408e85fd0d56053c4568865067600ca036c06d05d217f408e814f04220c44382836d04a211c2036c06d03660462021c11d0bfa025c355814f02f204840cb819b032606542dc862110d60e8c1d78659024621a4085804282470b34021c873115a21940628042815f06940c784fd0136133c152409b802a11d41978686800f01b40768006803722741e688db11161aa446d888b1086070c00a8441029e1c6c0e488ab0046054c00d81c7030a0b643a0823311820cb44348971059a21ca011c843002a11044318361000a074c15a885d065e283c0fa401b892a1064220871b105e00540a7821902a6046c09180af06e602f426f801b118208cc07e86d515b61bcc58f833510e60ca404d401b886a053c3238869100221cc19d866312e223dc3a0877b07460b641de801b039e015401182ff128e08ec40b87570e3d008e31f875d0eb61d444078339004507260e184410e36210c096812703ee071c46082330e820b620e1c1a502f2067c445884309fa218c45582bd031d060e190814102c9051e1908146819f19d40c1400192be000200ec0cf0001004e009801c815702ac00041a3834600020b8c17100010016002800083770a0c00041b785e20002071c0e3000106d63ec8000836707c400041b18bce00020d7c1ed000106b64a48000835311e400041a78b6200020d2c5350001067e10d8000833718240004199844600020cbc65b000101c60388000832b07a40004193921600020c7c225000106362328000830b306c0004183921a00020bfc1b10001002e005800082fb19c4000417b903600020bcc7670001005600a800082ef113c0004175843e00020b6c653000105ae123800082d31ed4000415d88aa00020adc98f000105664c5800082af20ac00041538b42) (ReplayFast.packedGroup 6 0x1143c681b3032a0072005c00b0d520002005c00106a6003c005882f113a210c45d84910022135c00b801310c62b6400c86f30e0e1d043cc87b90db6111c5008469015100660078591033a23ec10285ef0402148c574804c802f003c26b819d092217cc18d86e715fa1c0450c8a110e921eec407861d085203e41a7870b0cf6005c0ea4013801e009c00081a502aa004c16181af004a00640be4011801e0044431859115b2081c439802903a60fa2014c001065e00540d2818f00ba304401d80ab01cd00460078001065e004401480bd006e095c43982d3101602da014c0271176005434384cf182200ec0668031009d007e061830a8023009c00080e9031e004c31281290021002e007800b0882000400f88c11086218c10385910f1a21f41d580ba803f003c005802d0882000406f81b5003e161c484886301de2b643c6887302aa17ac0d3401f81be13a426f849702d611c407d400b800206b400f800f1182210c060800a803f06b4013802d01be125c26f84e908e2019a000c0010d56236a00cc27f0032025200ec6bd0ed5006e00782070b2223ec40184430dde0a72000c8db05d6003c0008845003622f426b84910512067446d88a11066007c174886505b6081c2c888c30c9212741a8835506b62a54004817f15ee1d543ee872d0e921f544da820100a607741a081348037003c0008845033a236c4508833005a12a400d83a307660124219880d05d20d44267864110ca17cc103829d0b221f6c3ef87dd06820d0c3ab872f15ee1f541a68053022a08d45b4822880370ba4079401782720542000c8db05d6236c35588db06a2236c0008009801e17cc450883305d22194001c20703a60ad42c882270e4a1c9c39488fb0886239c3f7822b04ca241a000c35f001e236c422803d117a228441983b711861274174835500021c8c4324001801e236c01e832b003e000c1d9801d000228bc2788a3d0c6600bc400400191b600f4195801f000205b400b800901e2142409e831e802f006c33a80d28003022c0b18017027a0504047800100e201ac497400391b600f4195801f0c9205fc0238003008600a423d84bd09e20e9442080d9013a01aa014c01f0051000e1958307049a05fc01f847b000611f2023c929027605041d2847a80070cac023816d000611c41d280930209000e195812f0992131c001830a808f058c00b813d011e0db200ec32b0b32007409d8043060e04341378191097a0402014c0d116a603c404e80790052036420583d280870cac0b08057012613c201fc16502c6023c487403d803e00b4254803d01e6004c033403d801e00b400f83b3009220340da8473024a03b4072801100e20db201ccba9001d00de0a38037011202141ed4037801e05040a383df004e0c8401b814507b60b040318237042e16ec5fd4037828219d41ef8027064200f40a482cb052a0b243af85bb061d006e0a08321030604fc0b14019808e1d7a009c1af004e01dc07140118c5618cc01d83e08017002c04f81c5005a05dc23184370309003e009809700261a9c0098097001e006400d801300220ba40ab83a30d5600e442288ad10ca25ac4e389a0801f004c0088019029e1aac01b831b0072135c01f88451666124450c88c3084a003a01bc0130d56004400c814f007e00e426b8833108a124416d8037118601b421c800e8023004c04b801900221aaa00cc2eb00250046009809706a2004401c88450026006c04b82e9023e119c0ab83a31066228443288ad0b3625ac032877b0f0a17bc36682f28023006c008804300322d3c04840438102004a008c013012e04740a780eb005e0cac008848d007e00640218844807f0ba40094011802604740a78011059a0b2c1b5836d0095004600985fd029e00fc25b8251002100fe009811d029e00fc339867500e211c41b5804b82e21c1201fc0130bfa017449c4039803622f201bc14f025a04c40308031838e0dcc06382d4805f01e40d9808c80130364004402580f206cc02040138026140a00ec2c7125a044a009c8db007218fc00d88bb113a20bc02d80131156007443982570676198c0128111005e218c4de859b0e8200fc47c87591262265c17c8bb1014d00be44582e7004b016c00e825710e6004c455863f029e210c56d82d311821d043a4864711f21bec3c18971066e054c431401d803622ec00988ab091e016c46d888b0c7e227400e82e710c6074c15a859b004a135c18d8a3918ba1c0450c87270f76203c30e822d02de0142012c8ab11160b9c431859b056a074c1918419003622ec247863f002a20bc0d5802f0d0e133c608843d021e009407080370062230421385010aba1ea45a887c507722e72018c323002a1a1c21e810f0356166c20c804b01de00c40b0805f0606068c2f6861312da1fda025c3230356166c02582d480bf06ac191801517de017c14a404b8c8e119c247863f0e821d2447c89310f061e843e087ab014500de03781f301dd0096191801504aa0b2c06b8bf503461e2c1ab815f0bda0324309804b004900be03a80bd025200ba00ec0131156016c00d88db111622ec41788430066007443181d30e7a0faa019c31b055900760a9801d1822026403d401d8646005400d8687017a051c0568141030a200408d8037026e059a009c05b003622ec0a783b5025a004c43982570676198c00e88c10c8e))) (q (q (ReplayFast.packedGroup 4 0x3c0c781a50002304421e803b01fe003416181af036204dc0be4007864a19f2001c8bb001e103c00182e700020ec436c88ab10c625cc56c878d11822e9c4398155031e126c04389090c52093c5f7837b03450016007863b0be603dc20c8b5b0c2617d42ec85d1056e0c342d54003881e00040018843115622ec43180050da202ba002c8bb0002008c05d4003801e103c0008003105e227442188ab117606744b98ba7000a1c6c007858f083217cc0ce84950c761b9c5088a130e821d243a380f900aa24c43e0879501ee238c4c985f5114500160078001115625cc460818f058606bc267890913c20a8c0d887b910e6115c0624003801e103c00a8001065e227442188ab117621742c784190176026c003871b0b9a02f44c987eb0fee23e4498874b00720b6443981df1002050400f400180061a9c000400380021aa40008353001e227441785f3000a002c001886280170b9c0054005801e001445d889d105e002c0008015034a0b9c0aa818f10c62b644398029052e23044a2801b0e821e6416a81c70026053401a83fd008a05f43188633058e166400881891191004e00784cf097e130c25e801106e601e422588010c3a0c2c19a850c8023003c02080b1008a0f1429484b8800b003c0058001088200b40ae84ab0352218c4768005017a) (ReplayFast.packedGroup 3 0x103c002800f000222ac00384190b1e17cc0e0800f056a081c309884b0ab1001e00784410016063c0d28001115610642c785f3091e227441781c104320034003852905561f7c3eb87dd11f61d2c3ab871111e21f043f58a8915ae2b6416e400781fe0fd40304005801e000445580031086103c00380330b1e17cc44e882f0022133c60885b7005600140fc80be8023003c20780011156000c4218441000e00cc19784b312e6230400a83b10d0e173405e8b5b08721fac0628873017218a40504007801e000445584190b1e17cc4178441031e133c005819d112a084c13188af0dda1ee402a88f9001e18ec07c80068017)) (q (ReplayFast.packedGroup 2 0x400280030d4e22f4003889507a1001e00780030d4e2284419849512e601fc174886500b22b6410383eb0e9a07640e580f901ea1ad435d87030eca04cc18e82d3142e1d0447581a10bde129a000c001123a000a002c00f0002000c1d880050d4e1e6a002c649086612640438b5508bd000e27e8b710006) (ReplayFast.packedGroup 0 0x83800306a2000c17580210002000c00486a70005000600186a7108a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h26 h27 h32 h56 h58 h60 h62 h92 h122 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,Z1957,(R u56 Z2863 56)⟩,⟨⟨Z267,(R Z4070 u32 32),Z267,Z267⟩,Z1126,Z2222,Z3193⟩,⟨(R u27 Z509 27),Z1489,Z2388,Z3445⟩,⟨(R u71 Z739 71),Z1730,Z2644,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3910 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,Z976,(R Z2058 u120 120),(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨⟨(R u71 Z330 71),(R Z4099 u62 62),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),Z2259,(R u128 Z3294 128)⟩,⟨(R u92 Z580 92),Z1529,(R Z2460 u64 64),Z3501⟩,⟨Z776,Z1763,Z2677,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3952,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,Z2117,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u71 Z367 71),(R Z4144 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1213,(R u101 Z2310 101),Z3327⟩,⟨Z635,(R u27 Z1571 27),(R u121 Z2532 121),Z3563⟩,⟨(R u65 Z849 65),Z1844,(R u101 Z2732 101),Z3762⟩⟩,⟨⟨⟨Z182,Z3994,Z182,Z182⟩,Z1081,(R Z2167 u122 122),(R u57 Z3117 57)⟩,⟨Z467,(R (R u27 (R Z1364 u25 25) 27) u28 28),Z2362,Z3385⟩,⟨Z699,(R u128 Z1652 128),(R Z2588 u122 122),Z3596⟩,⟨(R u26 Z882 26),(R u101 (R Z1904 u69 69) 101),Z2788,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z932 27),(R u37 (R u7 Z1974 7) 37),(R u56 Z2875 56)⟩,⟨⟨Z284,(R Z4074 u32 32),Z284,Z284⟩,(R u7 Z1135 7),Z2228,Z3211⟩,⟨Z523,Z1495,Z2401,Z3452⟩,⟨(R u71 Z746 71),Z1735,(R u56 Z2648 56),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3920,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z994 u28 28),(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z338 7),Z4108,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1175 71),Z2263,(R u128 Z3306 128)⟩,⟨Z602,Z1536,Z2488,Z3510⟩,⟨Z795,Z1788,Z2687,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3965 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1049 u5 5),(R (R Z2141 u10 10) u58 58),(R u121 Z3028 121)⟩,⟨⟨Z386,(R Z4151 u62 62),Z386,Z386⟩,Z1225,(R u101 Z2317 101),Z3335⟩,⟨(R Z647 u69 69),Z1582,Z2551,Z3569⟩,⟨Z865,Z1865,(R u101 Z2745 101),Z3775⟩⟩,⟨⟨⟨Z187,(R Z4002 u32 32),Z187,Z187⟩,Z1098,Z2185,(R u121 Z3136 121)⟩,⟨Z479,(R u92 Z1438 92),Z2372,Z3395⟩,⟨Z704,(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z3604⟩,⟨Z897,(R u37 Z1912 37),Z2799,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,(R u101 (R u71 Z2000 71) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z291,Z4080,Z291,Z291⟩,(R u7 Z1143 7),Z2236,(R Z3232 u64 64)⟩,⟨Z546,Z1499,Z2435,Z3458⟩,⟨Z754,Z1752,(R u56 Z2654 56),Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3934 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1001 92),Z2086,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z343 7),(R Z4126 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1189 56),Z2274,Z3317⟩,⟨Z612,Z1546,(R u57 Z2499 57),Z3519⟩,⟨Z811,Z1814,(R Z2696 u120 120),Z3733⟩⟩,⟨⟨⟨Z157,(R Z3978 u62 62),Z157,Z157⟩,Z1060,Z2148,(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨(R u65 Z415 65),(R Z4156 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z2330,Z3352⟩,⟨(R Z675 u10 10),(R Z1604 u91 91),(R Z2563 u58 58),Z3575⟩,⟨(R u26 Z873 26),Z1869,(R u56 Z2757 56),Z3782⟩⟩,⟨⟨⟨Z191,Z4059,Z191,Z191⟩,Z1105,Z2195,(R u121 Z3144 121)⟩,⟨(R Z490 u90 90),(R u92 (R (R Z1442 u90 90) u91 91) 92),Z2376,Z3430⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1704 65) 101),Z2616,Z3632⟩,⟨Z909,(R u101 Z1933 101),(R u56 Z2808 56),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3896,(R u1 Z36 1),(R u1 Z36 1)⟩,Z970,(R u56 Z2028 56),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z304 7),Z4090,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1149 7),Z2252,(R Z3236 u64 64)⟩,⟨(R (R Z570 u10 10) u28 28),Z1508,Z2444,Z3469⟩,⟨Z765,Z1757,Z2663,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3945 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u121 Z2102 121),Z2999⟩,⟨⟨(R u71 Z362 71),Z4132,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1201 56),(R u37 Z2291 37),Z3322⟩,⟨(R Z625 u5 5),(R u27 Z1565 27),(R u121 Z2519 121),Z3531⟩,⟨(R u65 Z840 65),Z1822,(R u37 Z2710 37),Z3758⟩⟩,⟨⟨⟨Z161,Z3990,Z161,Z161⟩,(R Z1075 u69 69),Z2156,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R u65 Z424 65),Z4161,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58),Z2344,Z3376⟩,⟨Z682,(R u128 Z1642 128),Z2574,Z3589⟩,⟨(R u26 Z878 26),(R u101 Z1891 101),(R u56 Z2769 56),Z3787⟩⟩,⟨⟨⟨Z263,(R Z4066 u32 32),Z263,Z263⟩,Z1112,Z2218,(R u128 Z3186 128)⟩,⟨(R u27 Z499 27),(R Z1470 u25 25),Z2381,Z3436⟩,⟨(R u7 Z723 7),Z1726,Z2626,Z3651⟩,⟨(R Z915 u90 90),(R u101 Z1938 101),Z2845,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z922 27),(R u37 (R u7 Z1962 7) 37),(R u56 Z2865 56)⟩,⟨⟨(R Z268 u5 5),(R Z4071 u32 32),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1127,Z2223,(R u128 Z3198 128)⟩,⟨(R u27 Z512 27),Z1490,Z2389,Z3446⟩,⟨(R u71 Z740 71),Z1731,Z2645,Z3658⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3914,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R Z2061 u120 120),(R u121 Z2935 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4100 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),Z2260,(R u128 Z3297 128)⟩,⟨(R u92 Z588 92),Z1530,(R Z2461 u64 64),Z3505⟩,⟨(R Z779 u32 32),Z1765,Z2681,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3957 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1038,Z2122,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u71 Z368 71),(R Z4145 u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1219,(R u101 Z2311 101),Z3328⟩,⟨Z637,(R u27 Z1572 27),Z2537,Z3564⟩,⟨(R u65 Z856 65),Z1850,(R u101 Z2736 101),Z3763⟩⟩,⟨⟨⟨Z183,(R Z3996 u60 60),Z183,Z183⟩,Z1087,(R Z2168 u122 122),(R u57 Z3118 57)⟩,⟨Z470,(R (R u27 (R Z1365 u25 25) 27) u28 28),Z2365,Z3386⟩,⟨Z701,(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3601⟩,⟨(R u26 Z884 26),Z1905,Z2796,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z935 27),(R u101 (R u71 Z1988 71) 101),(R u56 Z2878 56)⟩,⟨⟨Z285,(R (R Z4076 u32 32) u60 60),Z285,Z285⟩,(R u7 Z1137 7),Z2230,Z3225⟩,⟨(R Z540 u91 91),Z1496,Z2429,Z3454⟩,⟨(R u71 Z748 71),Z1749,Z2650,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3924,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z995 u28 28),(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z339 7),(R Z4111 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,Z2264,(R u128 Z3309 128)⟩,⟨Z605,Z1540,(R u57 Z2490 57),Z3512⟩,⟨Z796,Z1791,Z2688,Z3721⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,Z1051,(R (R Z2142 u10 10) u58 58),(R u121 Z3036 121)⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,(R u121 Z1279 121),(R u101 Z2320 101),Z3337⟩,⟨(R Z651 u69 69),Z1583,Z2557,Z3570⟩,⟨(R u26 Z866 26),Z1866,Z2748,Z3776⟩⟩,⟨⟨⟨Z188,(R Z4014 u60 60),Z188,Z188⟩,Z1099,Z2191,(R u121 Z3137 121)⟩,⟨Z481,(R u92 Z1439 92),Z2373,Z3403⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1692 65) 101),Z2594,Z3610⟩,⟨Z902,(R u37 Z1915 37),(R Z2802 u120 120),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,Z950,Z2011,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z293,Z4085,Z293,Z293⟩,(R u7 Z1145 7),Z2238,(R Z3233 u64 64)⟩,⟨Z551,Z1500,Z2437,Z3460⟩,⟨Z758,Z1753,Z2657,Z3674⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3935 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1010 92),(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z344 7),(R Z4127 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1194,Z2275,Z3318⟩,⟨(R Z620 u5 5),(R Z1552 u90 90),(R u57 Z2503 57),Z3521⟩,⟨(R u1 Z814 1),Z1817,(R Z2698 u120 120),Z3741⟩⟩,⟨⟨⟨Z158,(R Z3984 u32 32),Z158,Z158⟩,Z1064,Z2150,(R u92 Z3088 92)⟩,⟨⟨(R u65 Z418 65),Z4157,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u58 58),Z2333,Z3353⟩,⟨(R Z678 u10 10),(R u92 Z1638 92),(R Z2565 u58 58),Z3577⟩,⟨(R u26 Z875 26),Z1870,Z2760,Z3783⟩⟩,⟨⟨⟨Z247,(R Z4062 u60 60),Z247,Z247⟩,Z1107,Z2198,(R u121 Z3149 121)⟩,⟨Z493,(R u92 (R (R Z1444 u90 90) u91 91) 92),Z2377,Z3432⟩,⟨(R u7 Z719 7),Z1712,Z2618,Z3644⟩,⟨(R Z911 u90 90),(R u101 Z1934 101),(R u56 Z2811 56),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3898,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,Z2029,(R u57 Z2923 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4091,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1163 71),Z2253,(R u128 Z3239 128)⟩,⟨(R Z571 u28 28),(R u26 Z1517 26),(R Z2456 u64 64),Z3472⟩,⟨Z769,Z1758,(R u56 Z2666 56),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3947,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1025,(R u121 Z2106 121),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z363 71),(R Z4137 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1203 u32 32),Z2299,Z3323⟩,⟨Z628,(R u27 Z1566 27),(R u121 Z2523 121),Z3534⟩,⟨(R u65 Z843 65),Z1839,(R u37 Z2712 37),Z3759⟩⟩,⟨⟨⟨Z163,Z3991,Z163,Z163⟩,Z1076,Z2161,(R u92 Z3098 92)⟩,⟨⟨(R u65 Z427 65),(R (R Z4165 u60 60) u62 62),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u27 Z1358 27),(R Z2354 u62 62),Z3380⟩,⟨Z683,(R u128 (R u92 Z1645 92) 128),Z2579,Z3591⟩,⟨(R u26 Z879 26),(R u101 Z1898 101),Z2772,Z3789⟩⟩,⟨⟨⟨Z264,(R Z4067 u32 32),Z264,Z264⟩,Z1121,Z2219,(R u128 Z3187 128)⟩,⟨Z500,(R Z1473 u25 25),Z2382,Z3437⟩,⟨(R u7 Z725 7),Z1727,Z2641,Z3652⟩,⟨(R Z916 u90 90),(R u101 Z1939 101),(R Z2856 u120 120),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u37 (R u7 Z1971 7) 37),(R u56 Z2866 56)⟩,⟨⟨(R Z269 u5 5),(R Z4072 u32 32),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1128,Z2224,(R u128 Z3200 128)⟩,⟨Z515,Z1493,Z2392,Z3449⟩,⟨(R u71 Z742 71),Z1732,Z2646,Z3660⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3915,(R Z61 u10 10),(R Z61 u10 10)⟩,Z986,Z2064,(R u121 Z2936 121)⟩,⟨⟨Z334,Z4105,Z334,Z334⟩,(R u71 Z1172 71),Z2261,(R u128 Z3302 128)⟩,⟨Z594,Z1534,(R u128 Z2475 128),Z3508⟩,⟨Z785,Z1773,Z2682,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3958 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1044 u5 5),(R Z2138 u58 58),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z369 71),Z4146,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1220,(R u101 Z2313 101),Z3332⟩,⟨Z641,(R Z1577 u32 32),Z2541,Z3566⟩,⟨Z859,Z1852,(R u101 Z2740 101),Z3764⟩⟩,⟨⟨⟨Z185,(R Z3997 u62 62),Z185,Z185⟩,Z1091,(R Z2169 u122 122),(R u57 Z3124 57)⟩,⟨Z473,(R u27 (R Z1367 u25 25) 27),Z2367,Z3388⟩,⟨Z702,(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),Z3602⟩,⟨Z891,(R u37 Z1907 37),Z2797,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u101 (R u71 Z1997 71) 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z287,(R (R Z4077 u32 32) u62 62),Z287,Z287⟩,(R u7 Z1139 7),Z2232,Z3226⟩,⟨(R Z543 u91 91),Z1497,Z2432,Z3455⟩,⟨(R u71 Z749 71),Z1750,Z2651,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z996 u28 28),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z340 7),(R Z4112 u62 62),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,Z2265,(R u128 (R Z3311 u120 120) 128)⟩,⟨Z606,Z1541,(R u57 Z2493 57),Z3514⟩,⟨Z798,Z1799,Z2689,Z3722⟩⟩,⟨⟨⟨Z155,Z3970,Z155,Z155⟩,Z1054,(R (R Z2143 u10 10) u58 58),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z398 1),Z4153,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1280 121),Z2325,Z3339⟩,⟨Z652,Z1594,Z2560,Z3572⟩,⟨Z868,Z1867,Z2753,Z3778⟩⟩,⟨⟨⟨Z189,(R Z4015 u62 62),Z189,Z189⟩,Z1102,Z2193,(R u121 Z3138 121)⟩,⟨Z484,(R u92 Z1440 92),Z2374,Z3408⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),Z2606,Z3613⟩,⟨Z903,Z1931,Z2806,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z964 u91 91),Z2022,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z295 u69 69),Z4088,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1146 7),Z2241,(R Z3234 u64 64)⟩,⟨Z555,(R u26 Z1505 26),Z2439,Z3463⟩,⟨Z759,Z1754,(R u56 Z2659 56),Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3936 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1011 92),(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z360,(R Z4128 u62 62),Z360,Z360⟩,(R u56 Z1195 56),Z2276,Z3319⟩,⟨(R Z621 u5 5),Z1553,Z2511,Z3524⟩,⟨(R u1 Z823 1),Z1818,(R Z2699 u120 120),Z3742⟩⟩,⟨⟨⟨Z159,Z3985,Z159,Z159⟩,Z1067,Z2152,(R u128 Z3095 128)⟩,⟨⟨(R u65 Z421 65),(R Z4159 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R u26 (R (R Z1312 u10 10) u25 25) 26) u28 28) u58 58),Z2340,Z3359⟩,⟨Z679,(R u128 (R u92 Z1639 92) 128),(R Z2566 u58 58),Z3578⟩,⟨Z876,(R u37 (R Z1888 u5 5) 37),(R u56 Z2765 56),Z3784⟩⟩,⟨⟨⟨Z259,(R Z4063 u62 62),Z259,Z259⟩,Z1108,Z2201,(R u121 Z3150 121)⟩,⟨(R u27 Z496 27),Z1447,Z2378,Z3433⟩,⟨(R u7 Z720 7),Z1723,Z2619,Z3645⟩,⟨(R Z912 u90 90),(R u101 Z1936 101),(R u56 Z2813 56),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3899,(R u1 Z39 1),(R u1 Z39 1)⟩,Z973,(R u56 Z2031 56),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z320 71),(R Z4097 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),Z2257,(R u128 Z3246 128)⟩,⟨(R (R Z572 u10 10) u28 28),(R (R Z1524 u32 32) u62 62),(R Z2458 u64 64),Z3498⟩,⟨Z771,Z1760,Z2675,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3948,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1028,(R u121 Z2109 121),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z364 71),(R Z4138 u62 62),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1209,(R u101 Z2304 101),Z3324⟩,⟨Z631,Z1568,(R u121 Z2525 121),Z3545⟩,⟨(R u65 Z845 65),Z1840,Z2722,Z3760⟩⟩,⟨⟨⟨Z164,Z3992,Z164,Z164⟩,Z1078,(R Z2164 u122 122),Z3105⟩,⟨⟨(R u65 Z430 65),(R Z4166 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u27 Z1359 27),Z2356,Z3382⟩,⟨Z685,(R u128 (R u92 Z1650 92) 128),Z2580,Z3593⟩,⟨Z880,(R u101 Z1899 101),Z2784,Z3791⟩⟩,⟨⟨⟨Z265,(R Z4068 u32 32),Z265,Z265⟩,Z1123,Z2220,(R u128 Z3188 128)⟩,⟨(R u27 Z503 27),Z1485,Z2383,Z3439⟩,⟨Z728,Z1728,Z2642,Z3653⟩,⟨Z917,(R u101 Z1940 101),(R Z2857 u120 120),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z926 27),(R u37 (R u7 Z1973 7) 37),(R u56 Z2869 56)⟩,⟨⟨(R Z270 u5 5),(R Z4073 u32 32),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,Z2227,(R Z3209 u122 122)⟩,⟨Z520,Z1494,Z2394,Z3451⟩,⟨(R u71 Z745 71),Z1734,Z2647,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3916,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z992 u28 28),(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z335 7),Z4106,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1174 71),Z2262,(R u128 Z3303 128)⟩,⟨Z599,Z1535,Z2483,Z3509⟩,⟨Z787,Z1787,Z2683,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3959,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1046 u5 5),(R (R Z2140 u10 10) u58 58),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z370 71),(R Z4150 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1222,(R u101 Z2316 101),Z3333⟩,⟨Z644,Z1581,Z2544,Z3568⟩,⟨Z864,Z1861,(R u101 Z2742 101),Z3773⟩⟩,⟨⟨⟨Z186,Z3998,Z186,Z186⟩,Z1095,Z2170,(R u121 Z3132 121)⟩,⟨Z477,(R u92 Z1437 92),Z2368,Z3390⟩,⟨Z703,(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3603⟩,⟨Z894,(R u37 Z1910 37),Z2798,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,Z944,(R u101 (R u71 Z1999 71) 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z290,(R Z4078 u32 32),Z290,Z290⟩,(R u7 Z1141 7),Z2234,Z3231⟩,⟨(R Z545 u91 91),Z1498,Z2434,Z3456⟩,⟨(R u71 Z751 71),Z1751,(R u56 Z2653 56),Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3933 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z998 92),(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z341 7),Z4118,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1186 56),Z2269,(R u128 (R Z3314 u120 120) 128)⟩,⟨Z609,Z1542,(R u57 Z2497 57),Z3515⟩,⟨Z809,Z1813,Z2693,Z3724⟩⟩,⟨⟨⟨Z156,(R Z3977 u60 60),Z156,Z156⟩,Z1058,Z2145,(R Z3050 u91 91)⟩,⟨⟨(R (R Z410 u10 10) u25 25),(R Z4155 u60 60),(R (R Z410 u10 10) u25 25),(R (R Z410 u10 10) u25 25)⟩,(R (R Z1282 u90 90) u91 91),Z2329,Z3351⟩,⟨(R Z674 u10 10),Z1595,(R Z2562 u58 58),Z3574⟩,⟨(R u26 Z869 26),Z1868,(R u56 Z2754 56),Z3780⟩⟩,⟨⟨⟨Z190,(R Z4050 u32 32),Z190,Z190⟩,Z1103,Z2194,(R u121 Z3143 121)⟩,⟨(R Z487 u90 90),(R u92 (R (R Z1441 u90 90) u91 91) 92),Z2375,Z3424⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1703 65) 101),Z2615,Z3620⟩,⟨Z906,(R u101 Z1932 101),(R u56 Z2807 56),Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3886,Z35,Z35⟩,(R Z969 u91 91),(R u56 Z2025 56),(R u57 Z2919 57)⟩,⟨⟨(R Z296 u69 69),Z4089,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1148 7),Z2251,(R Z3235 u64 64)⟩,⟨(R (R Z569 u10 10) u28 28),(R u26 Z1506 26),Z2440,Z3467⟩,⟨Z762,Z1755,(R u56 Z2660 56),Z3703⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3940,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1019,(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z361 71),(R Z4129 u62 62),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 Z1198 56),(R u37 Z2278 37),Z3321⟩,⟨(R Z623 u5 5),(R u27 Z1564 27),(R u121 Z2516 121),Z3530⟩,⟨(R u1 Z827 1),Z1819,Z2700,Z3756⟩⟩,⟨⟨⟨Z160,Z3987,Z160,Z160⟩,(R Z1072 u69 69),Z2154,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R u65 Z422 65),(R Z4160 u62 62),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R u26 (R (R Z1313 u10 10) u25 25) 26) u58 58),Z2342,Z3372⟩,⟨Z680,(R u128 Z1641 128),(R Z2567 u58 58),Z3579⟩,⟨Z877,(R u101 Z1890 101),(R u56 Z2766 56),Z3786⟩⟩,⟨⟨⟨Z261,(R Z4065 u32 32),Z261,Z261⟩,Z1109,Z2217,Z3155⟩,⟨Z497,(R Z1469 u25 25),Z2379,Z3434⟩,⟨(R u7 Z722 7),Z1724,Z2625,Z3649⟩,⟨(R Z914 u90 90),(R u101 Z1937 101),(R u56 Z2815 56),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3909 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,Z974,Z2055,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z321 71),(R Z4098 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),Z2258,(R u128 Z3291 128)⟩,⟨(R u92 Z575 92),Z1528,(R Z2459 u64 64),Z3500⟩,⟨Z773,Z1761,Z2676,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3951,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1030,Z2112,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u71 Z366 71),Z4142,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1210,(R u101 Z2307 101),Z3325⟩,⟨Z632,Z1569,(R u121 Z2529 121),Z3547⟩,⟨(R u65 Z847 65),Z1843,(R u101 Z2729 101),Z3761⟩⟩,⟨⟨⟨Z178,Z3993,Z178,Z178⟩,Z1080,(R Z2166 u122 122),(R u57 Z3116 57)⟩,⟨⟨Z436,(R Z4167 u62 62),Z436,Z436⟩,(R (R u27 (R Z1363 u25 25) 27) u28 28),Z2361,Z3384⟩,⟨Z687,(R u128 (R u92 Z1651 92) 128),Z2586,Z3594⟩,⟨(R u26 Z881 26),(R u101 Z1901 101),Z2786,Z3792⟩⟩,⟨⟨⟨Z266,(R Z4069 u32 32),Z266,Z266⟩,Z1124,Z2221,Z3192⟩,⟨(R u27 Z505 27),Z1487,Z2385,Z3443⟩,⟨(R u71 Z736 71),Z1729,Z2643,Z3654⟩,⟨(R u27 Z919 27),(R u101 Z1941 101),(R u56 Z2862 56),Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
