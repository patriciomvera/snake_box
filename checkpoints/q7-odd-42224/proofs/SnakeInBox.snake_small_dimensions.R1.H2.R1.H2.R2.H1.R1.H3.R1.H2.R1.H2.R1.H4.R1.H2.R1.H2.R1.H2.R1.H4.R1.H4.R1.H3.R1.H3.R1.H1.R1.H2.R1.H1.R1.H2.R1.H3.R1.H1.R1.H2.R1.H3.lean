import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 155653) (lf 92919941079177) (lf 9445746397715736690848) (lf 11543969816)) (node (lf 112710479093893) (lf 8855301943827363070096) (lf 62129856897071) (lf 12080242740)) (node (lf 84023517438318590189256710) (lf 141300197695665) (lf 572024230804963390) (lf 16107823216)) (node (lf 106113677893777) (lf 15906480269) (lf 3342661) (lf 106113677893777))) (node (node (lf 4630585349) (lf 15906250925) (lf 131407143297191) (lf 1409180)) (node (lf 1187857) (lf 1499191) (lf 62129856946281) (lf 15302311990)) (node (lf 13745371906056) (lf 125907840344261) (lf 3195139) (lf 139654083887216)) (node (lf 1368227) (lf 132506252353741) (lf 3277151) (lf 1368227))) (node (node (lf 1237127) (lf 16040452263) (lf 7047028777) (lf 98967321215016)) (node (lf 5570207763) (lf 106115288719529) (lf 974947) (lf 13423370312)) (node (lf 14698127507) (lf 40136939708425) (lf 3293455) (lf 14698127507)) (node (lf 125905424130181) (lf 531472590289027094) (lf 11274616839) (lf 125905424130181))) (node (node (lf 110510650499205) (lf 132503030849705) (lf 7449960547) (lf 1409091)) (node (lf 99516339626131) (lf 69823350956087) (lf 8523800631) (lf 17047249022)) (node (lf 1302679) (lf 8560262138234951729288) (lf 3227943) (lf 1302679)) (node (lf 127005875314855) (lf 1576329145188204574) (lf 1695751) (lf 127005875314855)))) (node (node (node (lf 1106053) (lf 8560118009301034123428) (lf 7181459491) (lf 10201096216)) (node (lf 385041) (lf 3691405347) (lf 110620845065368920025317422) (lf 15302295604)) (node (lf 100615985504407) (lf 140750441808032) (lf 17181958382) (lf 15302574166)) (node (lf 123705863905425) (lf 647239) (lf 3162443) (lf 123705863905425))) (node (node (lf 13221568645) (lf 1062946280693858444) (lf 127558852591782) (lf 1278019)) (node (lf 3288604689) (lf 531458844581576742) (lf 508967238281003088) (lf 12885450816)) (node (lf 88520954929289) (lf 918844288368394372) (lf 3285391) (lf 88520954929289)) (node (lf 1315073083908046852) (lf 132506252353681) (lf 3309923) (lf 1315073083908046852))) (node (node (lf 22541666164741) (lf 62126769446959) (lf 132506789404873) (lf 13087604776)) (node (lf 1220755) (lf 106115288703129) (lf 811091) (lf 1695939)) (node (lf 119857371906194) (lf 3837283095438648967176) (lf 3277079) (lf 119857371906194)) (node (lf 1368103) (lf 118761685827734) (lf 12080021511) (lf 1368103))) (node (node (lf 92919001391241) (lf 132503030833321) (lf 7584194667) (lf 1695916)) (node (lf 99516339626117) (lf 69823216672799) (lf 1040507) (lf 15034024008)) (node (lf 35736342700049) (lf 181426532761666) (lf 3309875) (lf 35736342700049)) (node (lf 8486285992611741450374) (lf 123710025162911) (lf 14362402902) (lf 8486285992611741450374)))) (node (node (node (lf 1335431) (lf 1433773) (lf 1062977070777794724) (lf 13892780056)) (node (lf 9961593105864873607174) (lf 33538661834789) (lf 140203907735783) (lf 105565330604086)) (node (lf 118209782210711) (lf 581699) (lf 141304358904033) (lf 1868000)) (node (lf 1335331) (lf 1695943) (lf 3293515) (lf 1335331))) (node (node (lf 13221798021) (lf 7449485359) (lf 7584161895) (lf 1695900)) (node (lf 11879456909) (lf 101167352037526) (lf 508966138500743216) (lf 13893107776)) (node (lf 119309428072601) (lf 98530627489893313900199942) (lf 3178761) (lf 119309428072601)) (node (lf 99517145063587) (lf 679957) (lf 3309935) (lf 99517145063587))) (node (node (lf 40133852274697) (lf 62126769446929) (lf 132506789388457) (lf 117659019165736)) (node (lf 1677893651) (lf 864792845495992472) (lf 1876149) (lf 1835203)) (node (lf 1302559) (lf 114912455614661) (lf 3244321) (lf 1302559)) (node (lf 56628540153895) (lf 123709622509721) (lf 12885426183) (lf 56628540153895))) (node (node (lf 6198790635083801870468) (lf 106114751733905) (lf 132507057823917) (lf 15436447846)) (node (lf 30238247673875) (lf 1581121) (lf 1007677) (lf 14362001487)) (node (lf 106113677910173) (lf 1925327) (lf 3277117) (lf 106113677910173)) (node (lf 22542605918217) (lf 140202699579551) (lf 1867911) (lf 22542605918217)))) (node (node (node (lf 873787397950718084) (lf 1925295) (lf 4353927054535982596134) (lf 126454038577176)) (node (lf 1433735) (lf 29140413874196) (lf 140203773452463) (lf 12214460470)) (node (lf 18143619768341) (lf 1630403) (lf 141304291786944) (lf 15436906598)) (node (lf 3422871587) (lf 62127843385361) (lf 3342673) (lf 3422871587))) (node (node (lf 188423) (lf 1450159) (lf 57731273269289) (lf 15436316774)) (node (lf 11879587985) (lf 12282282134) (lf 9445818464107209818288) (lf 126456722931776)) (node (lf 7969822190145161576584) (lf 7896134315035445444742) (lf 3162383) (lf 7969822190145161576584)) (node (lf 99517413531813) (lf 47834326425623) (lf 10200743943) (lf 99517413531813))) (node (node (lf 79791760533807327459983364) (lf 97318524526761) (lf 1080992018976014504) (lf 139649252048936)) (node (lf 3556974613) (lf 4362575925) (lf 974935) (lf 15436636262)) (node (lf 4228112407) (lf 128107668971721) (lf 3227941) (lf 4228112407)) (node (lf 88859811120685952352403462) (lf 1827035) (lf 1105987) (lf 88859811120685952352403462))) (node (node (lf 95117487743109) (lf 7084346957107568115856) (lf 1957999) (lf 105565196386356)) (node (lf 30238650327059) (lf 35738289143856) (lf 69827243663423) (lf 1867855)) (node (lf 123708011454623) (lf 15906513101) (lf 3277119) (lf 123708011454623)) (node (lf 468396903785332744) (lf 1153045214564909264) (lf 17046683655) (lf 468396903785332744))))) (node (node (node (node (lf 286725) (lf 97318121824393) (lf 1153045214162190496) (lf 98966247473176)) (node (lf 112711552966797) (lf 3691421747) (lf 69826572574767) (lf 13893009460)) (node (lf 84023517546408279781031942) (lf 106115221553312) (lf 572024230268092478) (lf 17046683727)) (node (lf 123705863938193) (lf 1062963875027648652) (lf 3211591) (lf 123705863938193))) (node (node (lf 2483200005) (lf 11611185293) (lf 130857454854342) (lf 12080873524)) (node (lf 2214731785) (lf 34638307680279) (lf 62129856946257) (lf 126456051843126)) (node (lf 17593863946248) (lf 112713432342661) (lf 3227907) (lf 17593863946248)) (node (lf 1351717) (lf 123709085556881) (lf 3318163) (lf 1351717))) (node (node (lf 1368199) (lf 1450033) (lf 132506789404901) (lf 100066832859176)) (node (lf 3422740499) (lf 106115288719513) (lf 974899) (lf 647235)) (node (lf 1794205) (lf 44535120453641) (lf 3326223) (lf 1794205)) (node (lf 99517413499013) (lf 122060287959238) (lf 11275395112) (lf 99517413499013))) (node (node (lf 92919001325701) (lf 132504104607919) (lf 1941739) (lf 1597612)) (node (lf 86321931657349) (lf 69823350956079) (lf 7986798679) (lf 13422420040)) (node (lf 1826975) (lf 8560262142083443769480) (lf 3178801) (lf 1826975)) (node (lf 127005875298467) (lf 123710025195735) (lf 1105999) (lf 127005875298467)))) (node (node (node (lf 1335429) (lf 8560081976655523119240) (lf 13060772241828601151522) (lf 13087473688)) (node (lf 647185) (lf 3691405331) (lf 110621361574202983892762670) (lf 126455917625396)) (node (lf 118208171548823) (lf 1153027619828400288) (lf 17181958366) (lf 126458199326806)) (node (lf 123708011454617) (lf 778319) (lf 3195211) (lf 123708011454617))) (node (node (lf 13221601413) (lf 1433647) (lf 1071984270166769830) (lf 1597596)) (node (lf 5436088337) (lf 531458844581576726) (lf 508967238281003056) (lf 13087801408)) (node (lf 119307817394327) (lf 1026930679425286276) (lf 3293443) (lf 119307817394327)) (node (lf 1315079680977813508) (lf 712787) (lf 3309933) (lf 1315079680977813508))) (node (node (lf 40133852209157) (lf 35737416572945) (lf 132506789404841) (lf 109962437656616)) (node (lf 1237139) (lf 101716973658265) (lf 811059) (lf 14362001475)) (node (lf 10805813397) (lf 468414498119122952) (lf 3326231) (lf 10805813397)) (node (lf 30239321546787) (lf 999917878962077846) (lf 12080701492) (lf 30239321546787))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 200118633341034) (lf 14362706006)) (node (lf 810731505810817156) (lf 11732417495893667069982) (lf 1007723) (lf 15302459464)) (node (lf 1297054836638023696) (lf 1695949) (lf 3178813) (lf 1297054836638023696)) (node (lf 8486322024707295297670) (lf 140202833862815) (lf 1835015) (lf 8486322024707295297670)))) (node (node (node (lf 1335443) (lf 1417379) (lf 1892455) (lf 117657945423896)) (node (lf 1302673) (lf 33538661720085) (lf 132507192058031) (lf 12214362166)) (node (lf 6715326495144419672198) (lf 680003) (lf 141304358904001) (lf 15436873830)) (node (lf 2617548835) (lf 1827023) (lf 3342667) (lf 2617548835))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 62129454243881) (lf 14362574934)) (node (lf 14026940557) (lf 12349530278) (lf 9445818464107210014928) (lf 117660629778496)) (node (lf 6789122479188201341064) (lf 98531217785703672605851654) (lf 3211529) (lf 6789122479188201341064)) (node (lf 99517413499043) (lf 565269) (lf 3252619) (lf 99517413499043))) (node (node (lf 40134926016521) (lf 11215908654132681310224) (lf 128108474212521) (lf 15033761832)) (node (lf 3556941843) (lf 833265998702641304) (lf 1867956) (lf 1867843)) (node (lf 2214846487) (lf 110514274869385) (lf 3277089) (lf 2214846487)) (node (lf 56628540203047) (lf 119311441666201) (lf 12886007872) (lf 56628540203047))) (node (node (lf 7379454313395251101828) (lf 132504104607913) (lf 132507057627309) (lf 16107536496)) (node (lf 47830433718291) (lf 35738356260913) (lf 892989) (lf 14362992726)) (node (lf 123705863954589) (lf 1794243) (lf 3326269) (lf 123705863954589)) (node (lf 26940786663433) (lf 9371950412022486253726) (lf 15436144742) (lf 26940786663433)))) (node (node (node (lf 1089541) (lf 1925283) (lf 4353900032388126785574) (lf 131951596797976)) (node (lf 1695903) (lf 32988905898004) (lf 8855513644349823500462) (lf 13893025846)) (node (lf 13745439023113) (lf 1613893) (lf 141304291655872) (lf 16107995248)) (node (lf 6644097059) (lf 1513254010252492816) (lf 3162463) (lf 6644097059))) (node (node (lf 319495) (lf 11879702695) (lf 7584161865) (lf 16107405424)) (node (lf 14027202705) (lf 106115288719541) (lf 9445818464106941382832) (lf 131954281152576)) (node (lf 7969822190145161560200) (lf 8486430125394151096454) (lf 3211535) (lf 7969822190145161560200)) (node (lf 95119098552453) (lf 52232641372183) (lf 10201653272) (lf 95119098552453))) (node (node (lf 79791760605864921497911300) (lf 106114751783085) (lf 1925227) (lf 12081004596)) (node (lf 3556941829) (lf 173727132655668) (lf 974903) (lf 16107044931)) (node (lf 6375596055) (lf 8560262142083443769540) (lf 3309861) (lf 6375596055)) (node (lf 100616656707747) (lf 1826911) (lf 1597575) (lf 100616656707747))) (node (node (lf 95118293082253) (lf 8855301943827497320616) (lf 69826572574827) (lf 12080144436)) (node (lf 47832446984211) (lf 35738289143840) (lf 69826438225983) (lf 1867983)) (node (lf 88521223381137) (lf 14027432077) (lf 3350935) (lf 88521223381137)) (node (lf 468400752277372936) (lf 1013431976446263456) (lf 17046757502) (lf 468400752277372936))))) (node (node (node (node (lf 286739) (lf 97318121808009) (lf 7181492323) (lf 100065759117336)) (node (lf 918820095555379332) (lf 3557187619) (lf 69826438324327) (lf 117659824472116)) (node (lf 100615582834835) (lf 140750441873584) (lf 572022031244836926) (lf 17047347326)) (node (lf 123708011454621) (lf 1695823) (lf 3227975) (lf 123708011454621))) (node (node (lf 4630814725) (lf 15906218149) (lf 130857454854310) (lf 12215091254)) (node (lf 3288473609) (lf 34638307581975) (lf 62129856946225) (lf 131953610063926)) (node (lf 17593863929864) (lf 125907571875973) (lf 3252619) (lf 17593863929864)) (node (lf 29139809902627) (lf 132506252353737) (lf 3342687) (lf 29139809902627))) (node (node (lf 1630343) (lf 35737416622121) (lf 128108608659657) (lf 105564391079976)) (node (lf 369322658711633939) (lf 101717107875993) (lf 1007715) (lf 1695811)) (node (lf 1302675) (lf 57729796874309) (lf 3211543) (lf 1302675)) (node (lf 125905692565637) (lf 999917878962077846) (lf 1409031) (lf 125905692565637))) (node (node (lf 110511187370117) (lf 106114751766697) (lf 1958123) (lf 13423181896)) (node (lf 99516339658901) (lf 69823350956063) (lf 7986798647) (lf 13893173320)) (node (lf 1318945) (lf 8560262142083443753096) (lf 3260721) (lf 1318945)) (node (lf 127005875364007) (lf 140202833862875) (lf 1695879) (lf 127005875364007)))) (node (node (node (lf 1597573) (lf 8560118005452542083208) (lf 15906709733) (lf 109961363914776)) (node (lf 647199) (lf 11289650596080848748562) (lf 132507192090855) (lf 131953475846196)) (node (lf 118209782161559) (lf 1597507) (lf 140754603065566) (lf 131955757547606)) (node (lf 123708011454609) (lf 909391) (lf 3244363) (lf 123708011454609))) (node (node (lf 11074183301) (lf 3288719399) (lf 130857387475110) (lf 13423050824)) (node (lf 5436219409) (lf 531454995955236886) (lf 508967238280806448) (lf 109964048269376)) (node (lf 101715094446217) (lf 1630279) (lf 3326211) (lf 101715094446217)) (node (lf 1315079681179164676) (lf 679955) (lf 3211631) (lf 1315079681179164676))) (node (node (lf 40134925950981) (lf 62126769446953) (lf 128108608430249) (lf 11274936360)) (node (lf 1220629) (lf 106115288604825) (lf 679987) (lf 14362894422)) (node (lf 10805813389) (lf 468418346611163144) (lf 3178785) (lf 10805813389)) (node (lf 30239724216359) (lf 122060220711062) (lf 12214255623) (lf 30239724216359))) (node (node (lf 110512261177481) (lf 132504104607917) (lf 132507057873069) (lf 1835180)) (node (lf 810733704834072708) (lf 11732696719620923834398) (lf 8523833451) (lf 131954818023496)) (node (lf 1297071879269629968) (lf 1679555) (lf 3195197) (lf 1297071879269629968)) (node (lf 1384489) (lf 140202699612375) (lf 1835143) (lf 1384489)))) (node (node (node (lf 1597587) (lf 1925293) (lf 61029808365639) (lf 15033630744)) (node (lf 1433745) (lf 32988906012708) (lf 140203907735727) (lf 13087719478)) (node (lf 7895918115861830975622) (lf 811075) (lf 141304358772929) (lf 16107962480)) (node (lf 3422855203) (lf 1958095) (lf 3178833) (lf 3422855203))) (node (node (lf 1105927) (lf 7449468967) (lf 7047274569) (lf 1835164)) (node (lf 10805715081) (lf 12349530262) (lf 9445818464107210014896) (lf 15033958464)) (node (lf 7969714099905612644488) (lf 98531217821735768159698950) (lf 3227913) (lf 7969714099905612644488)) (node (lf 125905692565667) (lf 5503483924) (lf 3187075) (lf 125905692565667))) (node (node (lf 40134926082057) (lf 11216124826914795094032) (lf 132506789159081) (lf 15302197288)) (node (lf 29138736029701) (lf 864792845495894168) (lf 1040503) (lf 1867971)) (node (lf 4228128799) (lf 128107132035271) (lf 3178789) (lf 4228128799)) (node (lf 88858040197222780681601030) (lf 123709622395033) (lf 548871) (lf 88858040197222780681601030))) (node (node (lf 7379454317793297612932) (lf 132503030800529) (lf 130307497500845) (lf 17047060606)) (node (lf 30238650343447) (lf 35738356260897) (lf 8188166204) (lf 1835087)) (node (lf 106113677910169) (lf 1053962173398220994) (lf 3211583) (lf 106113677910169)) (node (lf 26940786647049) (lf 141302345490641) (lf 16107044871) (lf 26940786647049)))) (node (node (node (lf 1409359877) (lf 128654538801314) (lf 4353927054535982366758) (lf 139648178307096)) (node (lf 1695919) (lf 12416622741) (lf 9372026984762365821102) (lf 117659958689846)) (node (lf 18143619768329) (lf 4899512325) (lf 3162371) (lf 17047519358)) (node (lf 441380253823434787) (lf 1513271052884099088) (lf 3211615) (lf 441380253823434787))) (node (node (lf 581639) (lf 1433767) (lf 7584161833) (lf 17046929534)) (node (lf 7674638256168252833928) (lf 101717107974313) (lf 9445818463007429755056) (lf 139650862661696)) (node (lf 1302685) (lf 8486466157489704943750) (lf 3244303) (lf 1302685)) (node (lf 125905692598437) (lf 531476438915366982) (lf 1277959) (lf 125905692598437))) (node (node (lf 84122371432581) (lf 132503030849709) (lf 7449976939) (lf 12215222326)) (node (lf 86321931657363) (lf 35738356211759) (lf 8523800679) (lf 16107724912)) (node (lf 6375858207) (lf 7969930299079227113608) (lf 3326245) (lf 6375858207)) (node (lf 100617059377319) (lf 69825364418591) (lf 13422878792) (lf 100617059377319))) (node (node (lf 112710479126669) (lf 8855234388183685070992) (lf 62129856929839) (lf 13087703092)) (node (lf 47832447049751) (lf 35738289045536) (lf 572024230805094494) (lf 15436734566)) (node (lf 106113677893785) (lf 15906480325) (lf 3178821) (lf 106113677893785)) (node (lf 468400752277356552) (lf 1153045214564909216) (lf 10470227992) (lf 468400752277356552))))) (node (node (node (node (lf 9518817198302440767492) (lf 6789194545579406164104) (lf 6913024035) (lf 105563317338136)) (node (lf 139271) (lf 3557187603) (lf 69826438291503) (lf 15033860148)) (node (lf 118207768879251) (lf 140750441873568) (lf 140754603065566) (lf 15034138710)) (node (lf 106113677861009) (lf 663631) (lf 3342663) (lf 106113677861009))) (node (node (lf 10000343173) (lf 15906218125) (lf 1071984270166769830) (lf 12886179904)) (node (lf 5435957257) (lf 279253416822489110) (lf 62129722499121) (lf 139650191573046)) (node (lf 101715094462613) (lf 125907840311429) (lf 3260675) (lf 101715094462613)) (node (lf 29139809902597) (lf 123709085524113) (lf 3228003) (lf 29139809902597))) (node (node (lf 1122313) (lf 62125695688745) (lf 128108608659625) (lf 11274838056)) (node (lf 10134659219) (lf 106115288703145) (lf 1007667) (lf 1597519)) (node (lf 1794195) (lf 468418346611163204) (lf 3227927) (lf 1794195)) (node (lf 125906229436549) (lf 122060287959190) (lf 1409159) (lf 125906229436549))) (node (node (lf 110512261111941) (lf 97318390276241) (lf 1941613) (lf 1409103)) (node (lf 99516071190661) (lf 69823216672815) (lf 7986667575) (lf 117661166649416)) (node (lf 35736342749209) (lf 876623) (lf 3195187) (lf 35736342749209)) (node (lf 6715398561535624495238) (lf 140202833862871) (lf 14362001415) (lf 6715398561535624495238)))) (node (node (node (lf 1204359) (lf 8560118009301034107016) (lf 15638241477) (lf 10201194520)) (node (lf 647215) (lf 1482805) (lf 140203907735787) (lf 139650057355316)) (node (lf 118209782145171) (lf 565315) (lf 17114710238) (lf 139652339056726)) (node (lf 8265006124671624741008) (lf 1712335) (lf 3260747) (lf 8265006124671624741008))) (node (node (lf 13221666949) (lf 4228259887) (lf 1908841) (lf 1278031)) (node (lf 9731940489) (lf 531458844581478422) (lf 508967238012370992) (lf 12885549120)) (node (lf 119309428007061) (lf 56630687899719) (lf 3350935) (lf 119309428007061)) (node (lf 95119098552483) (lf 5839151123) (lf 3285391) (lf 95119098552483))) (node (node (lf 22541666230281) (lf 62125695639569) (lf 132506789388489) (lf 13892911144)) (node (lf 29138736029715) (lf 864792845495992488) (lf 549504032302579762) (lf 1835075)) (node (lf 87971467526284) (lf 468418346611146760) (lf 3211553) (lf 87971467526284)) (node (lf 56628003282983) (lf 123709622509769) (lf 12214919222) (lf 56628003282983))) (node (node (lf 110512261243017) (lf 132503030833297) (lf 130307900350637) (lf 1867948)) (node (lf 1237015) (lf 11732696719070564040734) (lf 1007725) (lf 139651399532616)) (node (lf 88521357631641) (lf 1794255) (lf 3244349) (lf 88521357631641)) (node (lf 26940786663461) (lf 140202699612319) (lf 1867783) (lf 26940786663461)))) (node (node (node (lf 1597603) (lf 1433763) (lf 4353927054535982596166) (lf 15302066200)) (node (lf 1695889) (lf 32988906012692) (lf 140203773485287) (lf 109963377180726)) (node (lf 1253401) (lf 1614019) (lf 141303419248833) (lf 17047486590)) (node (lf 6644080675) (lf 1712209) (lf 3211601) (lf 6644080675))) (node (node (lf 73735) (lf 7449600047) (lf 7047274537) (lf 1867932)) (node (lf 11879456905) (lf 101167352037526) (lf 8892402629997261095088) (lf 15302393920)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 3326217) (lf 7969822190145161576596)) (node (lf 125906229436579) (lf 1761367) (lf 3219847) (lf 125906229436579))) (node (node (lf 79790579942186610048679940) (lf 11216124835161333678096) (lf 1080992019110232232) (lf 131952670539816)) (node (lf 1677893637) (lf 864792845361676440) (lf 974951) (lf 15435874371)) (node (lf 6375612447) (lf 128107668906183) (lf 3195173) (lf 6375612447)) (node (lf 88859811084653856798556166) (lf 119311374549144) (lf 1597447) (lf 88859811084653856798556166))) (node (node (lf 86321394720901) (lf 132504104607889) (lf 1080994218402152652) (lf 100067638165556)) (node (lf 47832447000599) (lf 35738356162593) (lf 2089087) (lf 1835215)) (node (lf 123705863954585) (lf 14027432133) (lf 3244351) (lf 123705863954585)) (node (lf 468400752277372964) (lf 141302345441441) (lf 16107233392) (lf 468400752277372964)))) (node (node (node (lf 2483101701) (lf 11879686285) (lf 4353927053985891008550) (lf 11275567144)) (node (lf 927837191354318982) (lf 101167217803412) (lf 1974385) (lf 15033876534)) (node (lf 17593863946260) (lf 1459205866317692932) (lf 3187075) (lf 139653412798566)) (node (lf 1351843) (lf 132505178579145) (lf 3244383) (lf 1351843))) (node (node (lf 1122439) (lf 1958063) (lf 62129453998121) (lf 11544100904)) (node (lf 1543675923) (lf 101717107974297) (lf 1007735) (lf 13422362691)) (node (lf 1286291) (lf 1646665) (lf 3260687) (lf 1286291)) (node (lf 99517145063557) (lf 531476438915366934) (lf 1278087) (lf 99517145063557))) (node (node (lf 92918464454789) (lf 106114751783081) (lf 7315742819) (lf 12886310976)) (node (lf 99516071190675) (lf 35738356211743) (lf 8523800663) (lf 17046683715)) (node (lf 1319071) (lf 8560226109437932765320) (lf 3211559) (lf 1319071)) (node (lf 127005338443943) (lf 1576312102153994270) (lf 647175) (lf 127005338443943))) (node (node (lf 95118293049477) (lf 8855301943827497287824) (lf 69826572574823) (lf 109963242962996)) (node (lf 84022336846697872777953286) (lf 35738154827808) (lf 572024230805094462) (lf 16107044943)) (node (lf 123705863938201) (lf 13758931085) (lf 3227973) (lf 123705863938201)) (node (lf 97318121824421) (lf 1153045214564843680) (lf 92369177608216) (lf 97318121824421))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbae3ca82ea88ef03643f34223824e0a3c3c08222844f049c05c828f101e089c34d84db0506049c30880b901b21b141c287330dee0e4c1c783ff0a2a1c142b2851703461b24147848505ce1f7c0f687010bc20e441c2837106d60e540a78229027e119c23b80eb004e00bc424884108fe1bf4223842290930e441c7842f08760d7c372484788760e6402884b101521f1a242c4e905061e6c15482ab09fe1f743de80f1090921162908006844f049c05c828f06060b4c1478127044e1e0600a800d01d61e040a74841895612a405682528fc3017c1034227851e1f8411341278172049c364838f07261bdc1fd8303025e1f7c0a7483b88a21bea093c0b9105e049a419c47f09fd049e05c830906060b3441985150a2e049a41ac1d103f1159617482ab02b61f72093c127106a1a542b2877c8a8713a427983b1025a150c267456580f61f642b28228906310f438d4127824e1df22a1c5430122093c05381fc8a87150c29e857b0b66164c29183690812001a096c4a9096211ec1278756824f119c35387d9025a03340978127072e0fd44208695050620c43998297061a0c6436386dd0dc219240d284f1078a10f436684a9075611fc23d84cf06d2102c2c685b30b4d04b603d87d9025a02f2419c6d1106920661ed850e8173189c41988190172174c358877c9033189c35582150d62174c419821f02860dd409f814f051e2064075802f0efa02ec11083829033174c41986ab043e2062419c6271066174c35886b503061df2419c8330ba61ac4355828f0446189a231c10f0569088e11382231089089e41d822708c521160a7802d027e03aa421c0250a3b001c0d4851d0b6a1552419c8330c4d21061138818907f0f9c1d283cf07f1118e3be814f028604fc23180eb06ea009c41ec379017920ee11487df842601fc3ef4485846a064c1ef859f0b3a16cc2db85230ac2162c0038369034e12140eb48199032053a41cc26f04ba027a41bc0ef03920ab241ac8310ef920ce2e986b10efa174c35588318fb2206606e80e3103112261b484890b1616dc2d6480d87aa0e941fd4565819a20322a9c5650b5e154a417c2c3060520b608683c49057010402182b09053123c28448278086010415c482581b20a5a411c4710821202e40583089043036439b430b85a60c2a40fc3dd0ead2076136881b8a2e0c222a6c54d0121206610980188a9b14e42da854c8aaf157c2db855687970cdc1e5481781de04da40ac247049e204e17687958f2a024229fc5af0a7d20461dd841a901f0b4c181480d83461cca353c4d50d4d202e09e827690130a0c3a0480789b2136c34e4805859a0c0a401c28305512006247846d09711ffe24a850c8ffb028c02d47fb866e0f0a083c107078d1fe60de84108fef04341e34773856a0acc08487728feb077415940ed805a03b238fc4d50e3d1fce19b8423079611e43a847f18a2a1de2215c043008a10aa3f7c395072614323b4c2710ed11fb603480bc8fd70eac1e047e983be126421247e789860a5a3f2c3db078d1f8e232821c8fc306bc0dd87df827e00623eec4e90a011f6603d87d88fb71df43c087d982f6053a3ebc5b50a3a001a2bfc5b30afd1f5607b81208fa703c409045358b6614d23e8c49108451dae160876a8f9f0b6435e47cd8b260da23e5c0070a4216dc2ba82ee8f930a0c15647c781b204921b0c06f06c11f1620284070e611f0e19b84228f8303d407887388f7f07240fd47bd81ee139c155472b84d6096c04f425384a61cac04847bb8a7602423dcc0910b2a16d429c47b783c20aca3dac10f056d1a9e26d86a68f6716341b443c9821a0f223d8c10d05691ebe02a81248e3f135c38f47ad821a1eae16282b48f53020c0a747a781b20ed23d2c0d905311e8e09482068b1f076c159452986d214a42c747a1810608a23cfc05502411d2e0bb874a8f3b0cdc22284288e8313943a0479b807200ec156479981b20a6a3cbc09105de1e5629f85af0af11e4e05c809e87c70f8c1e147918212027a2c4c2e105f10986130809e84ef09dc131809e8a3f147c2c483688edb04343b6478f87b2143a3c6c4e909e91c9627082e108fe10cc392478b814a028c17e478987560efa3c3c34b014e0d1a3c2c2970a0b13341da45038a0a12fc28147838986131c280478180f61df23bfc17d02fe1ad23bac3d50ee91df610887768ef7162c1b4477987ce142a3bbc13d013d1dd60bf81348ee7077404f477184d206f4107476f892214223b6c33707911dae0ee82b08ed3097c04f476787560ed23b2c47104da0e9428b84bc8ec70cdc21447618ec2099413486ba8ec3197c13986728ebf06f4229820a8ebb0b3413282068eb70e941b147598c961bac22886ec82c7058c0a4475781220da429d85b70b151d5622384248ea7058406581128ea30f6c27e474f83a210623a6c47104de08a405984bc8e97062404f405b8122016c29c85b50a611d26272841909960ab23a3c5870a5f0244297854283d706840f5474584da0c223a1c2690cc91d060e882a88e7f0c6c1da473d89ca1c9239dc07b04511ce600380910a4216dc29d4525800e1494291473785060a5a39ac3cd01de0aaa399c28305311cc600383690a4616cc2c6472f859a0c2a396c09104aa1cae29c85b50ac51ca60c18173013d1c9e0c283088e4b074420c84cb05511c8e0e984810831) (ReplayFast.packedGroup 6 0x19843ab473f819a1cfa446c6f90da617bc3ab456385760c1a12bc56304ad222e1548773055522263eb81fd0aaa06aa443c1690a55221603f8032910707f40c981fa910307640fd487f81060e0a23ec47d09551ee63dc839a90fb13643c4487b874a0ffa43cc0ef056921de26d867690eb093432f487385d20b9c3dd48718d9a1eca437c159023d21b61428287034e14944204865809e2192435c1f7003e07ea434c0e101d2182a433c039006e048a432c1690249218e024812490c315b42af485f86260c3c1da485d82ce056c08f485b8a721eec2be856d075a0c7c1da485982aa055c280416d8a9a05b242bc38d071613f2429c64f10a521560e1829e90a7003400b80150b5d214623f84dd09f9213e06480ea909b0724425c0ef05711fce35887f28f8b00343e24847807200dc0904845865a11e4211484185c60b9429547f98d061fe2419c69b002e003400a8648905f108c214824107e5206e1cb83fe902b1374419480f8a561614199480b824a047c027858a900b01240fc47fd875a03c406247e3801a1f8a3fcc017002a00342ed47f3802e0054006862a8fcf03a40a747e3802a005c2d447df849a0bf23e2c017002a16da3b9c1cd0ee51f062d083de8ef70f6c28547738396162a3a3c3890e8e0cd23b8c49708451d961d4851108051d4e12484690ead1b861d4851109791b7629785a48db30b0c181872b0dab042415a46d184ca2012366c285050e1492364c05f01791b1e14182aa8d83051c1b946ab8422084c2d1809e810b00ac04246958d62085400686b10426085400a862a8cfb144c405454389ce150a00cc5f70031198e2f686948c1716ec30546498b9e19f2315c5d30cc5176e2e586488baf17a431545bf8be6175a2dbc5bf0b6d16d62f885b48b6717ec2d945af8b8616ba2d4c5c70b51169e2ee85a686eb17941ba459b8bc6166a2bdc0350af50c660228318861b176418641eb808607aa19dc39106750ce61c88338844f0e4411345a38bca168a19ac38906690cce1c4833286630e24198433586220cd2199c31106650cc6188833086eb176c1ba4017802e0dd2006c00d06e9005600a837480331b7400c46958da20062305c60b003119f634a80188cc71aac00c46498cfa0062315c6cd0031175e36c80188b6f18ac00c45b58daa00622d9c6e1003116be32480188b53198c00c45a78d8200622d1c6c90031166e36380188af7175c00c437386e6006218cc31900310c36186801886db0db400c4317862e0062296c57b0a5915ce2bd85728abb15ec2ae454b8af6152a29bc57b0a6d0da62d183688123168c04840078b46001a293c5af0a4d15062d985408ac316cc2b045598b6615622a3c5b30a8d16162d985848a7b16dc29e45918b6e1dea2b6c5b7108915a62db856c8a7316d429c45678b6a166a205c5a9081515062d3840a86d316441b4428d8ad20a3229ec567051902462a080908a7314e4048452b8a7a0242003c52b000d149e29380068a5b14b40034723888a1fca2c9c24d1029163616287728b1700e43e04489871a12222b2c3150f89016e01b805a8a7713943914523888e1fe224ec4510ee1126e227876483b300ec0ec41d58076075207fc03901fd075e01d81d688170c54205431f861e0c7a245c38d09150f7e1c583de87c30e2c1f04059806e016202bc03700ad0cd601e8334866700f41994331807a0cc21cdc38707350e761c3839c820700e4081410180720402194c317065101ce01f807280e300fc038411580820452089c041022507ae11e81ea83d3010c0f44485872a126a0f3c04303cd0cae18b832a87e70e5424e433d87260fca19dc31906790ce618c8338844f0c6419d4075807e01d2111c23f0fc504b60208752824f14541f383fc8173089c05c830305820c2409681270c3e088c31e84d509d217f406c862f0c5216f4150884f0a4618ea113c127109604b405c828f0c4a089c40781270c7a02e409685fd103618ec0f682830aca13a406c8733052e18bc31485bd09e618d424282e70a7610bc218843b0c7218b431b858b0c660f3c426458b81ee1d9c08f8121004a1ff229dc2e703da18bc31485bd108218dc23c847b08fe13ec1b486390b16111c2db853b0122211c31685430f8618ca2a1c3ab0a4303dc1df412d817220bc09380b9025a16321b0c33706c104b642586250506159440d863b100a187c09680d301b610f4141862f0c5216f429082950f1a069423487308a43034c06d82830526150c12381cd03ed04b621e82830aca0a5c3998635034a069c141862f0c5216f427484f30fce0b9c09683970a42001c2c9847b08fe1f7a2c9c4fd09560f6c0f783fb055a0f4407d86328a4314b4290857b0b6e164c29d8369012211ec12784aa8fcf0a0c27484ff0e8211ec3efc7e70fbd213e28b8634909b1e7441b87f28a7f14fc048481b903618d2425c4db0c49163609380b90c7a089e18482238a2a18d2093c1270446184406c86c50bc20e141c98395044e0a8405c830906060b04327850f0e0a13a426a86f70a2e1c04291c43d0a461e0423484f306d20a5c14d858d10930a1c14281a70a491e0627f84ab048e1e02291c4e908f6120c23f85230fcf16cc3d9452381b2148c2b087df099a0a1c14287a7000e0764024802503f11f7e2d385230532069c0d2800708161e561d684ce8f0313f4255815d049e)) (q (ReplayFast.packedGroup 6 0xbfc12282f90f1a22a442c88410a5e1eec2d2859108be117427e86fb07be0eac26784d10d061aae424879884f310bc1ca838f12ba1c04259851712e21ac210fc395071e2574380842f096612dc121836f013a025c1b8836b0d56145c28886b10e0a20ec1fb83d107aa1bcc372893f04f225b434d858905b21f1434180e5043e053a4b6c395071e257438084b30a2e1ac43278097096e027413c84410a221c143f78243072225b44b984230df925ce1d5832f12e60ef24b6c36f06e20dac16c86830f8a0afc4b6497389d21b141c284f505f213ec20b845f08d524fe1ca838f12ba1c0449f84b690771ac4121883b12e30b644b2483b871e0e4c17f816507f51aae3348701085e25741c78395096e12cc28dc26d0a36167e1c983950a1d141e0e281b50b4512e6114807f0d5510be25c89630d060b6438086f70fde10bc28380db0535141e0d3883a885f0b642838705129e1c0436285e112e20a5c366859f09d21b141c2842e92e3141c382894f0e021b141c2836f06e20e3c1c9836b01b21f14308817f07f60f444b8442f8f66117421784ff09fa0b941ef49718de610bc235496f8d9a0a524b6c96d053e070c0d9813f0b4525b62f2809b012e038407486aa8fdf13543f785110e0910be217845f08ba1bec22784430dca233c37e45078e020e4c1ca850692d70744153493f84d219a241dc83b0c9d06ee0dd893e89731ac44ae8701071e0e5425c86f692d30e441c983cc87730ee420d473587220e4c39a49678bc20e1417549658d06258e26886fa8973145c25c496185861ec225cc96109711fbe26a87ee92c309b4334495f817e0ab24aec6690e0211c437d495b851603c415647ef8fde1c123bbc0110eed256606d86cc855f039414f42a7855e130c153495781721a1a4aac4cb09820aa24a9c56d0b2e0e6a4a8c2d90d21253e16c878c86ab0d54212833a929b1a34126864092971a3440a868a9293195438c84330e35251e25f84f4928b157c0ec494392861a6c2e78171042219724a1c65d103a1a7a10dc14f010601fc0a1821b1065250626886a0927f01fc114421b827e086c3244181830224f603b814e92771c7417086a09273069c0d285248a9b15340b547838f061d0249bc28309ca07441564903892a12d23fec2691205109e06887fc85030e441ca842684f709ec04a82808f03215c3c048e184a2238242dc85f10b523be01b88ee91bb0e3446e48f3807623ca40fc38b103d137e26f84fc875f0c4c1d748b78c5e22da3b6c3d30ed91e8623987a08ffb0a2c3fe47e184ce1f8248dc4531235245e2298916926b144c0b04747807a1d1a434c0e510d11f8e33487e2810b0dfc042433b808a0cea113c045044d24ce0a7807f027e16ca00ac705001a00521b2c3d506c924c60d081e891df013c02488ee925f14bc2d283e0802b1c1400b80150b65089603c8031044a0e0a496c0ab015212b2495c1e112511f860dd87e08ec711343b14929888e10a219cc0450671249e08a82b484bf0c14183825f02e12496301892385b2181a490c63701d2244248fc26700be083e0dd820e818f031c15a48bb91760f0248ec2670e75246e033832506bd24660f082b6822b032c08a491780ce0704107491589d22052489c2230a1d24462da80e10c6d058624a8508822b058408a490f87ca142a039c0730271243609b8027027102de10480b704191f1631887c492170b643c9c24d05f1057e0af87928227005400b83190bae0f9c1e683c307a2044a478c8f10559242624c8508908b0cdc422490783c2241616282b282e306040b847a184d21e820b8c171013d240e23881bd0a4608a4015c02b06fe0ca2480c0a5014e12c247fc4430fa123f61f385078a22141a47dc32f077923e6141829491ef0a0c3de475384a21d4a47ac59d07c123ce0e681cb0e7123c60f8812091df230c3dd48ed899a0f02475c12111d3034406b856c916722cc09148e78f7614ac2b686cd019e0a5a20fc1c9083d23960fd88a905fe0be411981670f2d238e17182e50ead237e23488de91c309243a9875711bf13ac27a48dd890611ec3ab48db8536212414b48d9817e03fa46bc32f08392356276875691a70eac1de48d181de0f12467c32f082d233618f852d0b01232e15682a90a4e05642a48100919315b42c18330873f0e7c1c1421d847a0872463c0250f4d09d627088c6843b068410e426184ea0982463c28305c20aaa1b2c3a506c9231626384fe8f230b0c15982b503ca1e421d7c3af0e61230e144828b0ad921161f383c2891b0b84270850087c7137c1de884509f9071e0e385a886b71894074864886b30ffc1ac83fc8053135426c871f0d4e17ec38286ef0e1e0e941e7879d066e078c211836307c60d6c2468029062e0c8400a48ab8dea22aa460c26b0e7522fe1d683b4891308c424448bd8f3e054c3d748bb8992106a23ec24708f922e60fb81c90565166e07080e90b3522de2de86290ead22d613680b891670a940fd4245848a0b8c17c48b180fe053a457c1e3084916ae0d2856c88d711ac1b485aa915b02a409248ab8bd61b3c3ab48a98496229e0b482fe914b1c6c38885110e39228e02a834a9143065c267489f88f613fa44ec63501c203a4331489b80aa0d3244cc0ab0961225e08d81f88f371e6c2e64895870e0e342544893875a0312448c84710be1d5a447c6670b8a) (ReplayFast.packedGroup 6 0x104419283530632041406e877487e310ac1f8865909b61a8431b810d0cde084c413813f0eee16d2215c72907e31ad426d869f0e1e196401484bf0986043416c876d0dd21b3c2f587db08821c5414b8491088623fc215832d09ea0f1c33683b308ce0fc42d186fa927f1cec25c47db89b6135c261824d087a19f414b8165019a04d402387930b56220c0fd823312891dde25c805d81c601740bd81348e1f136438346fb896e1a9e1cb83468cb3087c30b821f09b2184c0f6828f05ae181c01483c912461964395861a8cb30f2410f84db0c0a136430985b90c12135c21e86590d4e18342a7c67d0f2616ac0aa85830a9e0cd40b580ab00a60d32353c111021e010419b84450f3a1f6c0f281e306c6027c030860a8cb3087c26d82b50c090f2610f86148053135410f861d00521bec0bf863c805300a426a821f0c3a136438789610d4d00a626a84d90e1e087c30e894700510dbe086869a80531ddc26a893f0e42087c30e84d90e1e1a9c08684430d36196438b802908821f3c26a821f0c3a136438786a7021a130c14b80cd026a0f2402383b306dd24fe26a821f0c3a136438786a7021a1a6c49f8658928f0f4438b493f89aa1af438186df0bf2130c3e78739052e034c48ec9390fdd05d60c38175013d2216071888492331034305487985ba092417c4849801a103400b85b48227003408941c1858a070241dc10d07a20f9c1e34839896602ec25a47ef91be1eca39cc2d90dfb130c14a41c19056163203bc1c100ee00ca2d5c4c3052e0a5401180d30b551b66035809e8d370b1448c43f5896a0fd425b448988ba12221c9c0dd0c55087e37e83930fde0e4c36c86a7043e1c7a23bc91d09710e4e23b869b09ae0e4a34dc69b09b6254234dc6fd0db2135408b87cf0e72209c1c2839107ce143c24c839505b21a6c05c46fd89ae1c4c37e84db0db2087c34f482f827a027a3fdc4d709b21c2a10fc1e1043d1ce626c84d7100e1c2c0f0811505711b6626a86d90e72196426c86510fe21ce432947c386320f0a39cc6d90e721f0c3f7c4d90a2a1de428588070c660fac0c28309104e184433547c38e721f0c36c47db8f3a0e9c0f2809e8f8713542fd82f10c7a19d40c28791817209ac25c477d879e10023bbc4d50e391da6006840d002e175a39cc7390c691d2e206800d002e198a39cc7110db21d2c06c84db05e20a3c34f86e90cda1ebc0b288270e711d2e36c86fb05e2136426b828f0e261c1c22287c30f3a126402181710cda1ce609e861112ad1bee26a87168dcb110437546d989861b6437d86448db31bf43728117051e0b5c36c80d90e721ab426d86910e8f21e43cf473989b21acc1e783e709ae1fec35c472b892223f2394c4d90e111c1619c870b11fe1c3237ec4c30d6a1bee06c86c48def11243e846f3888210f437646e589aa1af436cc0d909861b1616c8296892b125404f46b188ce1cea34dc26709711a0e24884248cfb093417f425f88ce251a04bc09704bd19a604b87768c9f025c3b4415f812e057a089c097022505c604b81708c63025c3c84261812e0982006c0970019184604b872a802f025c00b45e5812e1b622f0c0970cf9163604b858c8b47025c41c459f812e1f6a13bc09704ed141e04b874a8973025c3be409f812e027a1cac0970e510e4e16c86b887230b6432f438f88ea07141938410870b0b643134371816a01c21b7c32d06950dae12882fc8503029c257427984a20bfa10fc2c10565026e13280b8812f259404d86b1012e1794318866904ca02e40c286f681371bec10f82d90135087e268821e812f025c327421f8d06167c382828105ca1c144a78279043e1b142f083850ea60bfa13cc2f102ca09e437b42818d06167c38284e9043e025c32788150dfa0dac34d84e11006072414086fa86d7025c327839103c224a437d4281888e0a0213cc21f093e0e3c1c9851907fd02760c987388137134434140978c62258c341813f0136025c308409b8cd204fc13c809b0426168a04dc17d085d025e10f81ed093e179404e809b012e1ac413f894f08ce1bec3348507097109e61b7837106d60e5413c86690f8a04fc28386fa872b0e54308c59f0e09103609f87c4872b13dc3348963072a084c0f68683043e103404e81e909d21bf440a885102ba11fc26a83af0d06184410f843d03da132c14184190d3608cc15982b905ae03bc1788121009e259a206c0d90c210ebe2798296872b184410f86fb082611a421e870509d2135424f86c50bc20e441b88395085a20bc0e484450dca01540fd824f048e129425384ff09fa0d340ae881f0e8d09e6308821f087a258c341859f0e0a13a426a849f0bc20e441b7837106d619a44a787c5027e09e41508781042611fc2d186fd00fe20bc1c88395085a072410f843d0df611143728055081a07ec121822884f30dac1b7837112c61a0c10f843d0c22167c38287c5027e253c358866909aa07b42f083850d3604b4169828304f2084c2d1801b12d21bcc07b82ad03961fbc255847b09f60ebc1df47ef848607cc181816502451cd60c583068e030b0c0be83028a37034c14b442f80fe038c0a741e78342079a13cc7350f7a1bca10fc395071e2574380842f096612dc10f851b0cd1087e334895d0e020e3c1ca842f096e09a432784b30a221c1427485170d621fbc10f861104861b142f0838504f2))) (q (q (ReplayFast.packedGroup 6 0x1d5a392c1e909ee0bc428c872511cf134434647258e4a1dc626886408e4b11fc27487050866093442884af07b60e5c26886030c4605fc1ff41e98ee207a438d86550e4a1a820f4c71b09d2104c4a4847f11ce19542f786f9049a205417182e505ea07a425780ef0f72048a473c4e90caa13d43c9867d08d20b8c172816911191dc647386550bde1b4c37c87710d41239e30b8689057e130e20984c28d5711d423787f883af11ec46e859101ea157c0eb82aa8a7b059c4b042798d9a239c4438278848b0bec12286ab110d137e378838d0716137a0ebc2a70512075a0ccc8a9048a1eec29e8195033207e21b7c623042605fc1b7897882af055c2a6488782ce221a440c883110125fe0a7813f00fe00624bec4a505f125ee108839492f3084c0a7807f11a125de02a81fa8d571aac4124975804a1b32436c8a9104a21b43cc47b9809e01543dc4973806e00ec0fd497182a60272215c24505f6055c215496d91be21c23c1c7830c6520b619d875a86df03741b747f789d213fa3adc4550eb50df61e8882c855f18dc157866e86e70c4418a8416837f0eac47d41a1834206e40d881bf0b5106863fb863e81cf167c415829f01ca039c15a82b3021206841b9814880670df4019496182d21eea382c2f112c21c124b5c2bd0ca925a61ad82130cb9244633782131221218e06b886292cf07142d5496589a21c6a4b1c4d10c2d038607080e9003125864b086b48b3308cc20c45378a6e1662137c4b904de1cea438c871052d05060a1814092c305ec16c86150dea1b3c2f580d9052e13a42668285050e0a6c3d3894f004a1b343eb87b30aaa11740d484ff1152210200fc01f01b2013c02a81a510b525760f087548a370a1c28d495786260c3c3d3860891730bcc45c409d80461b1c05f809c928f117c27a4945928a1faa04ec2f905f6200c054822d013925162c183329263033414f492985960abe0dc82ae9233039440748d98426234609f85da917f034c45f47838426011a3b8c2e1086e1e0c3b8473988fe1ce2466c1c50c5523161d583ad020121560738854915f074421b841d0e920cb44684885918a0aa2422c4d10ca9071e4358058836f06dc0e3483b8a8a04023b1c0650ec50dde1bb86789023188c407c4d10c6d1fee01c803b054d1fde10981c30b5d1f8607180dd0b5d0e4e07183928eef19bc072829f038613443bb47db815615323c1c1d1086e1e0c4b5895510211dc617081d10e821e0c4b5873d05120a2c0ad8487020215142a487710ad91dde109813f0b6913e626784f908311dd626887188ee314fc125886a8ed3134438e4763864a0714442473988321314428473581ba16d22cfc105056905ee31a866d042605ec2cf47298b6a084c337471f89a21c22387c13f0bad1c1634d86868b3f17b42cf46fd821a07a237dc24b05fd1ba62ed82130cb51b6620981e88d4f064c20d469b89a21c4232cc025119905ee07180dd0cc505be03180e302f604cc0b7809e82f701a40bd81328ca720ac072859e8b5711c42a7c5a30451130e15984bf847a24c224bc0a1097110ae17c82fb049615321f8c5910a8a030a1f6c0a30a9907a61e481e887a70cbc31643cd807e1b621e4c1a1057107a615c823d03d10dde26886b686df038c2ed436181b6149207fc8b10cc5030e46c80ff01860a5a1a8c389101d0c6601c803d0fd6179a12fc3190799087e16c865a824f0b64320404781ba038c2eb40298052135c389871f043e18643fd84db10761a8a014c4db043e00a41b0825f100e18141e8872b0d4a049c12f84db0d42136c12f8029100e087c30280470c860d4434b843b06c20f441f385cf0986111c4a887e90a0e0a5c1e183b3065a1a9c1fd425f86de078412f8377021a0b1415b437780520d8412f83e707921cac10f83770c350f2628a850a86ef087c30b821f06de078412f87630c1a10ec304860f008e130c4918929065a0a5c06d83b306961e1c3f7853500ad0dbe1b080470052136410f85ff107619421b0c4db0d3e0d8412f836f07910d86023865286a70d2c3c3805684bf087c26c825f0c250d461e9833700de11341b0877106c60ddc41983ed0785097e26c80470ca20784162869b0b1e04142eb81c10fc219aa023c351008e00a412f84db043e201c30283d1024f062c0934351808e00a410f84d904be14541a882c30e690d4628a87790c25097e26d869f0792011c4b0870e8283003400b8918808f136426b821f0986011c0a0825f07a20f3c30786090b721834220892306a1097e0a0804709b6087c1a986070d220434313865f04be0ad21a9c2d90282011c26c84d709860f241e986f50d9e17ac374844106a30a5c06982950b5624e42c1859707661fbc19a83470f0e0e7212fc827025e167a0a0c0470052136426b821f0d66184c2f386cb0e1e0f54373844105b21c242a78704808f00a426d84d90cb20fc402386b304be1a42023c4db005219641f8814105b207b426c84d7051e130c1a885cd0d260b3c37e81a7034a211434b84410c4a0a5c0bf80cd01a604ec29680470b0e0ecc19a834a86a300a40a0825f87ce1fda0a0c4d90e121364261863305b21b2c37885e70052135c39c81a3034e069433581410e0a0a5c06985250fdd05064038353088a05fc26c825f08220c84192876907ca0fec1a8842903c605042eb4353888a125c3b8846f115e) (ReplayFast.packedGroup 6 0x215a12ac6510eda1bf2034c06909d207b4363825480d30cac0a084d501860b84274832308a21b1c26f80690cba11c40de8269104609e431287a1045201fc194427984d211c422883d5074a01bc25b875b0ebe10840f5406986ca0b143db84d50f1a01a420f827880d30b14415849d00d2163220fc6610cca19c4235845f083d137e34c87ad09bd0db617884d1124905062fe86c70c360c8c19586010b76084c0a0878b064e04fc1b6425589aa095239ac2130e69154e34583370d09095627f82f905f608c4054885904aa154c0b547df801e0024305473586ae038c00c432386460cae26a8704864713541958617018618dc0bf866f042608540a1884901061e2c0a783230e691dc615f877084370b8410d432b89aa185c06186370cde05fc10a81431092020c3c5814f01c60caa10dc65d0c4a05fc072821a8fb7117423547c9842604fc32447b9819a236a244c4890f190e7629c859507391ed607b88ed0f791e2e1d0847310fd1d4e17182e50ea60bfa1b2c3d5058a01bc3d687b7105901962278065064a0d9220fc32f0fd606fc07784fb083e0ac23c4c32f037e13ec20b4141842a05023bbc93905291dc626887710eee18da3b8c5fd0c02084c434829f038604fc305475385fa07f239cc1e105711c9615e87b68d8f127c2fac4d50185153624181cd1109055e17d82f90152055a04ec293013900de27288ae803f00dc00f44a1870e1f6a24bc4dd0e711166109893282df00244b34077801205ba02fc05f00ed10be01487c888570afc2cf41bf89c606fa1a8c03d06a10fc601486c687db00a440141e7847a079a1b7c42f0c910dae1438296859700dc01d85c1049a09d621e81fa83430e6c25740e781b20a5c3cc84cd034200941da40cb84ea0bec39b897111f1030e07381ed018617d436d80cb0d1a0b6416580d9052e133414282870536210c3d342cb818610aa122c4fb08ba0fc43c440cb92ca030e06582d9018615320ebc259013d030e06582d909d2030c08b80d9052e133442b8799108e255c1da88df004a21c2061c2e101960b6407380c30d321a4c2e685cf11be189432e849711c5030e16c82e305ca075c4a788df09d20b8442b82cb0f9a1644122854b0b06167421d84a101860ccc27e87eb07bd0b2e30489070dad091627482d905c60b940eb885706de237c17087cd11c2238c2a582ff0156030c257847909f61e24122861912ba185a13cc6010f5a19aa0ebc8df09d211fc218837310ae21442c8859d07be0edc18c88e107d906861428278819713a407382cb0196215c3ee84ff08f211ec241836b08b2035c0d0867b1296075c0e481e10cee0a9c15482890b15075e3aa86888343039c06582cb09d220543ee84ff08f6120c1b5885708b203340d081ed09a213a442b84ff09060dac40a86a10ff61b4c0eb470b89a219ba0d0c1ed057a0a7c0dc81a10ce2171433081e1103e1ed4335445990ba22421b5c16906d5032e07382e1019610c421d84590cee1a2c344867f03c224ac3ce82b9065a1a142afc0ef0fd511664a082bd0aae1edc33840cb81ce0b2c17084e909ee0bc428c8705019619ec2e486230cb619dc22c82f305ea172c2af868b03c20ae4077811f019a194e4bd89788abf11fc42884af07b60e5c4bd83fe88b313a442b82e511be116417f816911c5032e17087050abe0bd4065865d0c4a173c109813f042216264b48649072a22c2065c1ed057a0ad407780cb023e0684498455f89d2215c17282e309ee14042ab84d11275155e0dc82bd053e13442c789208a03237c2e28661111e238445342cb81ce0b2c280454d89d2153427f42cb8e0a0d54157c2cb09a20aba2a6c97d09e914064b1860286df16e43d68318848b0b143d682b303c21c2a073c0e705b20dbc32b85f50dfe1b6c2a682450a011536073836f0db61bfc2fa865705b221b4280c0e706de10ae31d87050c3605fc30d863b0ce6084c1ab80e301ba00621b7c36f12161704323864d05b213a417c82fb10b223821b7c2d906de1704323864d0856036414b84cd12da231c3cc442b86de193432385c105ca0b64215845989d21d4c27a442b86de17fc16c863f05fe059430f8213042a050c42980830fc2053a1f6c47f08620bfc3ed84ae86df0b9417182d909d20dbc06c878d10ae11a4454889086df093417282e305c20b64274843d0f1a215c23482ff05fa07ec01d87db0a9a12bc050847f1102157c2c885d90c5212e433040e781ce25943464357842625fa0f4c42b0a01039e1ab80e709d207a427b82f10a321c14126836f087a215c1f687df0a020be40b283db09e616221f6c43d049a0b8417182e507da0bd4433886308b207ec0fe88830356155c0ec4459849a1ee4219c4f309610fb617282e30cfa237c4548165112222dc44780cd09a225e21b7c7050d1218dc3378213042a24840a18849010604fc108814f0b6a00241ca40e781ce0d5e422864081cf1c1407384d10c060d561b7865a85fb00dc1f640e7849a07a4219868909d20934418885709ee0bc428c870501ce13fc28082fd08f2120c1ed816510b217bc38c854d0f1607ec0e4842d084a11641ab833706aa10022c4c81b0961039e27b861712760afc07381a3117110ce2c486a10d12185c31b866f057e194a0f4c1e90e4a239c3b8847f09d210cc126897310ae205417182e506e612ac23484f31152)) (q (ReplayFast.packedGroup 6 0x47c06b89130322085c3348525014214aa025c13d027e050c08b82a1025a109c0258213042a030c44e80fe8187044c04180c3029e0f9c074825e8097219c33686610cd60f9c287823f08ca088c3f180110322027c05083a30a561eec1fd852511d20f3c092804b0cc901a6001806902ca0664001806902ca0bdc0b48167022e03840798797045608dc0d683b7022a06ec40741f38a1e1e3c0b141bb827e067410981bb104e12e415a807b03d30a740a741bb86b622c4324419d827a04fc32e88270792027c0ce85a8835b059400180f302d20bc408b80750c6a18a431086250c6608541f387790a1e144431d848511be1c942c8861f0b2e05be21e88e500aa068203ac1430016050c09f813d0426085403a8827097201ec08e814e81871f9c2eb40758d3e044c1ad87a8801704f433680c30cd6197424f83e7104e143c04f816f08ca088c15987e300160af41d1807d04f60fec05e83cf00e903ce01a85c50b7a084c25c813f0af601ec3f340e180d205a40b3800305420b7426d80e1076e150c18c892e81c3000c0b2816902ce06b4407813d027e050c10a821301c222ac46f80f281c3044c041814f019a03a444885d711be1de428880e0835b000c28080c2833f11044bb419d81d224f20cdc6cb0bce1d5a0ccc6750c7a084c10a8143027e00542d980830fcd05be232821c821b022411b84ad09560d141cd40a58982066c156406980d208bc17f408787b6150a034c06910de01a4001808710ca02943cb80870cfa01a4001811f01ee03ca043c069010d029601c811e810f0bfc433812510be0294470872c80d301a416f815902ba000c17f887d010e03cc126884481e71344384871d114a1de43884087810e1c2a061c6750cda19cc33580918a221de2043c4d10aae1a82034c087019a000c178811705fe219c3cb82a1012207b433e82d5053e067c0d1853f0b420f842a180690386030c314813f0619030e3dd80d701a21d5c47488c311e610240ce40918e5a238426886d2810f028404386fb03e5021e05080cd010e135c26d80f30cba1c94338408780060bfc12880a502460284048828f010e176436786db0c521b7c288813d0a1208fc04f4091819a13ac27a845f0762133c15180f30e15021e04380d701a216443e685750a5a0bbc1528289010e1f34296855d03da11ac27a84c5035a0672034c6750cda19cc335822311f9000e048806909aa000c17d816702ca0be4054802109d21e3427f823108ba06ec448409180d2135400182fb02ce0be405484e90f1a13fc118845d00631344446400383d200c40618165037605a417282e300d213543c684e90042217c4238891110e14fc048845f08ba168427e83df07561d9c267821b00061902061c1e909aa0084382816f019a0364311810d0cb500c603484d50f1a13a40f482e305ca00840618705033205940b481bb10be211c44888870a7e117c22e85a109fa0f7c1d58767099e086c32d80310c45086e4ba87988377033406c81b98c4625e432d419980d213543c6846703d2008417f816f04860364311865b042606ec468411d89a22482079c1b9053e0af410886250b9e20ba010c4e910ad000e1718847110e15fc001879f0242008418f400385c6221c2bf82e505c204740798199051a1104001831e83e7170c30f84b90c7d07a603484d50e0a030c3c684670e16084c26882150c6e17c40a1813f109216d425c826f074208920b7c0690f1a0bfc09280a510ce0b8c17286c70e5a210443187af03ea07cc2bf889108be216c18f8505033901b603680bc80d305bc034866e82df05bc034863682df1354061816f08e611b40348143109105be26a80c300d204fc109816f027a16d4004807f0386153a018c213042a050c3fc878b0f4200c4468416f80d2134a086c5cb0ca501a626a80c309a2087c16c8623042604fc2ed807f027a05ba032c25503d20504195806506aa1dc410d406585c2095403284e900d21354061814106460cac3c6824b021a1974312821302fe04fc1b7410d89aa13a43638279021a0ae418b8443097d0c5e08682b900860f441e3846710ae0f6c1f484fd08f211741fa846b0b46198213cc66b0c660ca43c1817f1161092e26a824b076e0c6413c424b89aa0edc18c885705c60b94363844104960c4418783470f0e0e72125c44109aa0edc18c83ab0a36215c363846b08be133c3c48285062e092c420836111b50c5e28d82e305ca0b8417f875305fa069c430888084f3135442b81410cca1afc2ee862d097202843ec87b91081095603484d501860504191832b0b86187c31f817f042608540a188530f160dfc193831701ba053a032c32b09aa0504061806504a907a6274827909d2135436381e90baa13fc3ed878c84ab13543ee82fb07b60594406406580ca0504191832b09a20d52122c2130b7d0196170814106560c8c26a80c300ca13a4034878d048a095417083d509d21b1c19483650cba1f24312436589aa215c0868723057207241b2846b06220c5436b843708350d9622e87e509f90ca6335863304261c3a12ac2550c85091626a82e505c201a4061814106560edc18c8365048a0c4431488d302fe0ca2122c3ab09aa215c17282e102821b1c195846b048a117c27e84cf07b620340b282ff049621044ac88da86cb135442b86470c3e09140bf84fd06530f6c406427989aa) (q (ReplayFast.packedGroup 6 0x19cc0d184670bee24fc31d407581ce01841478091022e02d40b784d3025a14441eb833902ca0ff447f876507b601d402585f3065e1772073c0610122002c2f386f10d96040c073870c82070184048818f0e0d018603081ad02990186030869b01690186048819b025a059408b85110206012c1968061022623fc37b85f107ae1d9403a41138e321344345410387b6058a030c511033613640488089025a059424f83ab0226045c413850b00ea0f6c1d4887d009603bc18882b502be100c08183d7086e0184268896a833702440b4c71f0d09044e04888070016000c096811302ce05a426882f90336024438441038a1614241ed8479077e213420c4091833e0edc08b8113054202440a680d9104a04b4142828702ce1e64423878512ae00942968527000e16042a4855b02060c7a048c19f012202d20cfc19f035b134400582fb05f2059c0b4871b11be0924446419f89a2024438840e785f2092417d816701cd06761f7850a816b02d434341998a2220fa0b7c0d900160bec0b2816f03320c3c3b386ca8333002c17d816502de0364014833f031e01f44128285050e1e6432c8784831f002c17c82430c6617a441284c70cd61e6427a807503461ac2030c00b05f60be40b282430cb6172c3118213097204fc2ed807b00c202f20b7c511074a0f9c3be410382061e7c0d4414d80161a042e4867b029a1a320afc4c5080a11ac27a41138226063c0af816e831f002c17d8167031d057e0cc800b074a144417d82f902ca090c0af867701b21e1418d865d10f61e2c40083e51065057e00582fb02d2059c17c800309b620840af80910d09063e00582f9031e19dc34985cd0d321a9412480e6831f002c3fd88210d0219ec470868c82df002c001851101220ce40b7818f11fe201c17d82f902ce05a40cdc15f0d41066631188210c49063e005811707ae05bc0968165031e066433f88f70d2d0666197804b07b60ff20c7c68b11ee1a8a0b7c68510421a720b1c87b07ae0ff20afc3b7063203dc3da8543054e0e241f0822d0db9053617d82f902ce2382096c00b05f503fe33587790cd903ce1c4838b0095006e232823f0909002e001801b0016014634780030e2e036417887cf0dbe1c0c2fc8825050a0a1c31e87990f0a009418d896d0e621c8433a845b0f1600560a180148037006c02880b58bd61b3c2f686f505b2036414b84c70c6a1e643c284f503460094233896d0cda09bc38a405180161a1c00dc05105b2036400d82a10006045c14b8285050e1e64036884712ae1e14012856d000e1f5c2ba855b0afa0bbc18f8233045e067c0d44089871602d203ec3b7063101b60aa886e80a3002c02880698b96087c311821109720854109807b027e050c1ca87f90bb60e8c4bc802f004e0e0c11080bc80a3002c33d85c90d02006c00182f1022e0144346806911be16442cb859d00fa01b447083e105fe21f431180ef02320ad43b382d7021a13bc079407d82b2057443e406980160144346867b0b921a0400d868507ce143c23c806905fe237c2c8853d00161a0433d88df0b22165c31185c90542000c044807d02de190203ec0f301fe10c421d807d0d1503fe27784aa81e7172c27a868908ce196c0de847680fb1a2433f8553125501a600585cb0486253432d8623097208541098143027e060c03d87f90bb60e8c36440518016172c00d82f1022e144403a890f0ef2142c284809307521a141ed8491091e012c43e868b0ff203bc197867f00a20bfc0b2862300fa01a4052c2d70569014612186890cb611c422786e08037002c07f82d90d0e03fc16c800b0cee0b7c16e82f505e613c416c8623043e084c09f85db01e61a3426d801b0cf617243408003025a1a141d580f710fa1fac08f812307b60294287892f0b0611e40538051095e10c4199412d85b2188c10f8213027e176c079868d07ce143c23c84f3095612b4218843d08760e5c34581270d1219fc19b891a81ff002c07f81138d3e208434340ff801603fc33b86990d26173406c8297050a0a1c31287990f0a009418d896d0e621a9432e845b0a221e2c487883281ff002c16e82df10421a042e4867b00da1a34079c5110ef21a1407b877b10f9029647488c3014a133a070c6f1033502d61c488d30de101d6288850b0a120fac24a406d91be2384453875680d30984036400b80161bd4001870307120e2c02586f106ce023c046808b07ce143c447862f0bc604f411f809f072a084c03d859b029d012e26c88d280670f640b1400b80061da4019880f0d3604fc00182f1022e002c10982110096209c25c839500f601a41db811503d20ad2034c827072a01d2025c5cf0b11002e32e882700160edc08a82b9047a0e540ce400b82860bc4034866b00160f9c11f850e8067203c08b82a1025a0bc40a1813f027a012c0a5814d016a03dc0708213042a0844019804b022e0a8409680b501ee038426882110be20e52070c12d016a04f4336818310fa0f6c4898011042e027a05ac14d029604f409f814305e201a410982150422030c019c5ed0cc61d2c0c7815f038602d4019873a81870e5400480450bae0f9c3bc83f7078901a6336866b07ce143c11f822300220e52025c06905ea0b7416f804b0186084410a84e701ee0edc09e8143000621f418c811f019a24bc050809f0f520dd2061c0f70b8a198443e83db084e) (ReplayFast.packedGroup 6 0x10c41ad419980520d6c21a86e3004200a4381817b03320222118c2d900c900d621b802906b600d4001860e806b0d9437f8667086e0e24014838d083a074434c84c5071613f438184c902f608b401a86e311f608c4378422d8a2211c41d283d5089e12f411682f305de0fac2004365886e0d861c68387049a12ba1adc389071a105a1acc4ff09fa0b9c40f435585b2146c48e88f88443236c49c80db12dd05ee11086b5000605ec30a426785922152110c6350cda0d54108822111820c62110c66d042604fc3318211042a06b4110826686ab19b4109813f0cc6071438842678cda01fc0a78027027a050c04f883d0e9509661338259013d0d460ba81dd0f461daa137c2c50b3d0276141802911f20a5c04e82aa8027144c49a83510025061e0c3826e86a305c417a42e380220b8a1a2c13d061906760ce809e867705d409c41a18b2e068219bc2cd062e0cae08482b086530c0c193c13d062d054e16282bc813b054c04e4009801222d2095c0090255063e004818e8633002441741ad801206b204dc0090135002e004800a82eb00240ba40978012025a18bc0090c9d05c6004817084df0024137431380121b02186c0090c210be600485e48173002405c42f580121782179c0090b4509de004827685df002428342eb801212e204fc009013d0b96001860a8037104c00d41e98ede07a20cdc19b03d10b8e34181e885ab1ce40f442bd8f6e07a215cc92b03d10a8e3aa81e8853b1cac0f4428d879607a2143c90903d109ee3fe81e884f30f8c0f4426f8c6207a212ec7e903d1095629181e884a31c8c0f4424b8fa207a211fc79d03d107960f281e883bf077c0f44227884207a20f1c1e303d1089619b81e88447124c0f44207893207a20f0c1e103d107ae22581e88267111c0f4412d888a07a2075c44903d1030e20981ea8183104c24240b5885a07a204cc42503d1011621481e88087108c0f44041892207a201fc413067500d620982268023110c0f4400f8826115a004c225047e172c141804501d604cc0968297019a09440088009001e089411f85cb09b6178c01a85d9008a092c075812d016a16cc141829503460bc41508099008600fc020816502fe0bfc3ef82d10486030c10380f70182170a099c2150b8d03ae0088009001e16da022c0110012003c2db823f04960974022800f001203ac2e98185026600441848307048604bc16684030b860e5c2d487450bee10f42194045844a136c11f85cb04ba033439981a3001e002407585d30506092c00885150a2e17ec2fb84e90b5209542e1843d034a069c13783ad117e133c02282250bb2178c01a87b306d21644205857f1012074418f811d10e5011604c80450086116c20283f3044509be0d381a509d208942ec85e3006a24e42b687b308f611a427f84a9095602b4439425d8496174c0c280110012003c0a7825d0b51098e1cc84ae8267174c112823f0b960a0c125803f0bb200d400880090082003c14b8295019a16dc0c288210a3616ec09982cd0b8624e42d4881d0bb2178c3f785f682a7054c17d4261873212a212fc4d1064509760a18083042a0dd212ac043007e1d72128c14f02860dd404185c684970044004800f0cc5092602a8834848b144c285423f89a217c2118c3e706f9089641385ce80cb000c0324223885a17ca0a6c14d05fd07a63388713044a18e40bf81e9042604fc45885be802714242858223002600ca116c25d120508ae1398308844b186400186b90eea1a2c38985f30c7206143c886708437028c1a6412b82ea04ac3b5421781b61e14012829a80fb237403e84aa83d303740718244831f0c1c0c78170835b08440b8419f85ce15320c7c263060905be2658296829b0be40fb81fd02aa08cc17e414786ee1ad435b81ed035a03640a386ad0f5e059432f85d30426053409f862b00fe07140a1813d020616ac34a8229070608441d1827e829b067c109802f02dd051e35b865f0426051c192816e828f06b435b865f067e07b4147811705ae07a42228147029a063a0a3c6b7088a1ae40a3849f035a03642e885d30d5e1af428c84e9102a21440ae83db06b205941ca87c70456013c00f873305d507a61098143020604fc4668410831f045c01485d10d521acc49386910506039a0a3c1ad0d6e1aec227818f06360c8419287a7099a20941c882130c56051c34a418f831e208c32f40cf819e0daa0d6c1ad0c0d075e28d873083770ec426741ad8efe06b432f41b5872206b61098393033f084c0a7807f02dd066e037844d0419063e313865f036a07140b7c13f0c55059e02a87c682c7091c127853e80e724340394101855a0aa40ac8100829b0f9c285850f0a22006a096c2d90b9504760298113849e07ea081c47508de1fca073c0f707560f042a182ad0f7a072c0e881cd02ba0d44199804f11d6160a065c43912ed03060f782ac816f13a426a84ff05f21e342528488816b0b84065409182aa0bf203ec4fd0a0608bc46a407589b20cbc21a841a80d30304267406186220c4c1e0400b816e075c10440038016000c028c2f1070a2042005c00305b2002c343800b00d2000a005c69b0e16002c268813d042217c404f839500f6053a005c2130239000e005800300a2002c001876880170244030802901ce01f403a80290016045c41282f9025a131c121816701121e644ab84f511c2))))) (q (q (q (ReplayFast.packedGroup 6 0x241431f412b8e16196a094c1f103d1041622a8104811f027c1e68189011e04e4196855e81db011c09880ec82130efc47a410580de0d841f940478f5a1c24023863280bf245c05d891a808f09bc162858f0bae011c0e0805f081e247c33540ed84de041407686ef0f561eb407786e710fa0f6c00d850e81db03b435681050d8e1bb2082c49f03da1d6416287430cca04142d381db035e0822082c063041d03b608480ed040a0b141008129060503b609581dd025e0b1419583170212062c09d8203020a06c438080ec83bb042409582c5031604ec0168203020a16d4084802d020a09c2097c10903ba05d40ff812e84070b141014271837a16a2101c76b0675080608482c504020ac20bbc06f06c204e2098c32f086a135c45d4109825604c40ee8175058a042409c82030605042609881dd02ea0b140848317060504c61628337026104ae0958271038104ae095812e82630d44181412f858a0c0a02ec18902ee027a00cc3550d4a19cc001861b00ba0ad400c812f02620d5c31d405d86aa1a9433980030c36041431d817f0e69006633980030c3618ec09f821305d6017400c43558c76000c30d867305b21cdc066817f06ad0116022828d039203bc217427986fe0df417a83d684570b24183415183d6100c1f7412183d608aa05ac0b50bfa03dc407862307e20ba4173805b850603dc26d83ab0f4e03643f587330242047c01288f10682028c02d40b782da048a05ac8110b7a18a405a861f016e189c1c28354816f062c3688620816b0eac05a82830b7a18a426d84e909fe133c27e82e10c420f6c313818b001202e431d8243087a12bc255839708be05ec1ac8361073218b205ac28309b602d421b81d10e8213ec1dc84c9082a0ef205ac6370c5202d4313838505c202da05ac4790506188420984e90756136c178818b03d602e431d8243061a067c21e8151016a04b404c8279039213ec15444138c4213a41d583b7082618ec2fa843d0c4e062c05c8243061a05440cf80b506c204b41be83db04f102d62de8629076e0ce431680b5039210bc08e81f701f624e41ca4413802211c425982f507f1102617a84b2880b18ec1a28672880704f413b4147828e189a12bc3a304ad0ee615683b909f10ca6166817d06510de6268821e86ab0b8404e42bd823e0d54090414b89d21f7427f82ab08f6056c0a2c3c10f81035616082bc802b19d400a863c8167069c06a8732815f02cc057835e80f3051404f402784d601e41144015842a0d14201814b002a084c041813f027a16cc0168027045208441bc80bd013d100e0d684588227013c089440185ea05fc1b0836e844f089c25b43ff8006187431e817f0006187433a821308b2038c06e85b287fb10d446743fb8306027a1fcc33900850fde0e8843701ee1d221fac179031a027a1f9c2f506c50fbe0c2830887d7092c285406986d20f9c2058068879311741e443e9830a158a111c2f501d60d941b781eb031a05e41114355814605b2010c02106a90276010809c829b00840a641d78042075a0b1c02102c50246010809082bf00840af43e780421cc20abc02102ad0bf601082fc803f008400f43e5804223521f1c02111dd094e010825287c3008447043d9804223ca1eac021102505b6010816c87a3008444543cf804221ca1e5c0210ead0f26010846a86d300841b443c58042147a1e0c0210a510efe0108590875300843e643a7804214ba1d2c0210f750e8e0108538874300843b9439d80421eca1cac0210a550e36010880a871700842c94367804215921aec0210b150ade010879680b7008402d40f3845a0dba070c43b0c95023e1a3835c811b013c090812501de02a4045c7bf056d00d630080318006197a010c021006a1a041b3808f011a022c01840218df2038401086e281c30e2c1b3808b011e023407980e1044a0d9412583c280430084268868087171c0c1c5838d09d2135427e4223813e09dc11184ba87270d840c5836e80fb225403e435989c20d62086c22f02190026178800881370bc404d4249887209220cfc4e1033d0d4616683508713138c47d411d887e04721c3c5130ffd05ee1fd817a86ff0ffc0bd437d87fa05ea1bac3f902f50dbe201817a831306240bd418d831a05ea0b9c17302f505de0bb817a82f305e40bd418b831605ea1b5c3d102f50d961e7817a86c30f540bd4347874e05ea17ac3a502f50bbe1f4817a853b0fac0bd425587ca05ea125c3e702f508b61d0817a83e314440bd417f82fe05ea0c1c18302f507ae28b817a833314540bd4185830a05ea044c2f5126a05c2022c22500890086010843b0112193401a889508ce199c1c48387068e0c6c12a86f8804305ec044864d067e00d437f81eb00421c0c14e8198804300a401041998672092a044c029088202240bd80350052008438187f10d5e0a741b086fe80af110444d403582f61be41778703006a1bfc02b8667045a126c30780030d5d015e0cc82ef0e0600d437f8365080e132c361808b0bbe0e341c4838700521b8c21a8295083a0a5c412851b069a008c2b681f10a66015a1b2c62f05b21abc0c282f4806b066437c840709960d94357803505b21b0c2ef8295052e008c0d4855501a61f5a1b2c43105de1c0c1c683870a2a12bc12187270c5d0d6e39b8295004606a2177c199098a0e2c1c6802909f9066601481990dfe) (ReplayFast.packedGroup 6 0x171403a863f000e0a4c0d288df03ad001e2e2870b0cb601d431f84f70062197403b81d100261c2c32d80d301b61714018865d00ea18fc27b80770396073406c86610b8a14942bb80310cba008432f84f70506001c1f882ed02ba21f404340078cc21714292805b0ada1514003843d0062197426d807d01fa021e067866a80fb0e54462824f099e07f4205845f120101de21e83ed085e07dc0ac838a80eb00c432e870b0cb6004c31080d90c020a0c03e807700ea0a5203bc62101b2180406980db0062197433085c50526237c1f38191032619bc1f6842f02660564077825d027e16a403b82cd0cbe21e41e580a1063101f6385865b00c6004a03ac3290721018e31080d90c02034c06d80310cba0a0c06684db0cc217141d8817f06ce133c27584f100b60f9c14a8547027e06440c981010b5210bc03a806301de19941b0813480d31c2c32d80310cba004c06980db050619842e280690eee016a034c0310cba0a0c26d86610b8a133c1b38295034a251c034405b89d60e7200ec01d004607e201ac28b12bd004e385803500fa18840c280130cea06641938308802702543008087025e004c33980310cba196c278803505e201f40f686610b8a025c03682e7057a016c077866b018a02b446e890101f21f1a056c4ab015a12a2062c0310cba136c21d84310cca19bc1b28250812f0a0c26d88f70295025632d80310cba004c3398733025e00d4310818500fa0b3404b81990cea00c432e828303460b3404a81ed09b619842e2866f018a1994090812b07e20ba4086412b832600c432e84db0cc21714152814b0ece03ec421412185520ab40ac810d8606090c25884ab07322372062c45300de05dc41b820c812b00c432e84db087610c4332819b106e05da043c0310cba1cdc0954013802619d4043865f000601941bc8322810f01f409081850c41004e018865d09b6004c33583ab006a021c1fa818b070e18041ed8520810f004c33581f10062197404a8601010e09e204ac07d006a09cc0f8872e806b00c432e865f0cde0de439b8094802707c41258013006a0dac1be817f0c4101f6062867300621974310807d0cea19bc04a8737011302241c8407d8c42043408b80c50ce601f432d816b04be197a03ec12f0062197431f878d09d2198403e839d0afe0efc31080c50ce6171414187330722028c0d3893903d6074421b8809117e0f3c18f83ef00a6090c0fd407d825e1884062867309d613d403e865b02a305441c8407d88b61884086817f022e031433980e5029e05ac32f813d02861f8c1c0807d03e2097c33a407d8fc608b40bf840106de0dfc332836b07b619ac19e866f07560e2403e416b82fe05560f5822a821b00c431080c50ce600d40f5818f0e160b4a07cc0a911310316337812f0062197431f86610b8a134432d8737004213c41c880c50062197439981a5034e0a0c26d86610b8a0e741e280a307ce15fc2ca81d1101222fc156810d02b20c7c08e888e818b00c432e843d0e66136c33085c5018a12ac23c847b0cea066428440c588fa0a0c12781ef05520ab40ac8395127211f41d68139018a118407d80f9095607bc0b189550b4215e406382ec80fb07c402082e3002212d441c84b3047601f209dc4db086e1d3a09cc28b0f2904c614483cf07a104be018865d0cde134432d8283075d031e27e84ff05d20f7a04ac4d10cb501f6116819d0fc500c633085c50062025416082bb058618fc32d860100fa031c07f839d08d207ac33940ff81b213cc46d40c78062025415d865b0586180406c8029058218fc03e82f1054219842e281eb033219cc33a843d01aa1e3427480ff08f6120c1ce8561014602ee14282910d9a076440240a380520a640d289390a821e5203ec07d012a00c415d865b0586180406c8621027a19842e284f307de0a5c28d821704ee0a141f384690ce501f604a80310576196c01482c30c020364310813d058218fc33085c5030a0fbc1218277047219cc04f843d0956028405d847906fe14241ed86750fba01b403e4095825e180405180c708560252097c2b5022e045423180c7014602560db866e811f07ac1838131060901ae1d58361012a01ac047873f0275031e09780a3018e0a7a097c12f0147028c310413182f209da051c0310cb619842e2813d02620c0c1218327047218fc13b827d0ce602c4051814f019a0acc0e4821d03ee21ac22d81a5073a0ad41f386cd01de224a098c171047a0aca097c29f0566188407485a90b1e130c0f140ff89d200c417882a10b8a245423f885102ba1e0425584a9045e02b6056825281ab13a40148780819f06641f540a3806210f421880d50c7d017e13b8308806304ac02f86730062197c1c8806503e219d2018c0310c02017c339865f025600a4330839100ca188433a84010cca14240f4847902be0ff407f405f82560e44095805f0cbe21d421e80a303fa069c3c981fb0466220c15087930cfa055433085c500ca146c3e540a38cbe1b1c02f812b0cbe19f4051879302aa21d421e82a10cc2171415b8233046e07dc43581a5025e033c02a856d034104be095805f0cbe21d421e87930cfa028c0aa82a10b8a0adc11981f7025e15440b5412f8cc2171428d893881db105c20d823503a9017e01a863f025e076c0e48047076e19bc0a9803f058a167c0e082b50b5203bc02f80ec825f)) (q (ReplayFast.packedGroup 6 0x57e133800682bb096400340098012001a0abc27b000d040e08180068017002c0034151871e001a0a5c30d000d02e605c80068277096c003407f80fe001a041c083000d04de23a8006824b08a400341198366001a072c1c5000d033e1348006819709ac00340bf831602a617c8006814f03443e9404981ee039c3f5828905160ccc0a885830faa01242b6406380c618ea044c213000d018e044861b00061aec053806280f701ec00340a7814e0b1c34682f102d5029e044861b00061aea00cc68d00321aea044c08906521aea04dc15702ba042204ac09b000d022600c868d1252001a031c2f1000e1d840d6830280bf08440034059846a08dc1f6403d88fe000201bc4ed113d00d605481fa80631d14003401d800e0664286824b053a0c341f785fd01ee18ca009c8c50a960ea2000c00107b600c400984db0276131427e87688003018c00e80008063018c000836b006100761b580368027007401a867900260074000803d07d61a3a01ec06300020dac26d813b006e13143a84013803a018c000836b03d6066434680130d1d00d600e806300020dac06582e10d1e00c61258036804b0a0c01a81a50529007600e828300c600041b583b7022e074421b84db05421e6c1b9813b006e131420383db04960bbc01a84fd0e42009435e818b03d6017a012c2f10f9d0076031811703a210dc26d801d01960b7c044841c803b018c000836b002600dc1258015802a1af2000c09500c6045c0e8843709b6032c09d841d0e92132c264803d02b2029c000803102c6152400e832f020202fc012401d8196074421b84db0e920564067841d007a018c08b8031048e0e8c29883a70b0e07d4121818b00b20cc400e83bb0e66125c184830303320b243474031819e12bc1a1839b0a6e00c2067c24f050100961a083b48003018c053818b086e074408b80950196136c20e874902b2022401e813b080e132c0fc81fb0486093c0b18247000e0e542a48559004a040400080b90355009626d843703a2025420e803d03f6091c065874902b2093c1ca81f90276101c1b980fb0a4a00740128766814f10dc0e88063022e025406584db083a1d240ac8089007a04ec20384c506e61acc46b80fb077613f4053838b03f5029e1c584af10d6029c4a94089807a0b7412684af03f6029c1a180890061025603181d1086e136c150816911ae039404a871b01961bac35b836105ea24ec0f88007042201741b7409589a20394092806303a210dc26d86790cf6033c09d809502bd03960b4812500c6074421b84db01ca07ac08c814b019d0466092816902320396031818b09b610dc0e888d70dda1a341b082c90276132c15680ef026e039431d41198232018a0b4c12502d106161798006824b04942f380070e1a1b2c031811703a2136c09d8407006a0b64359818b03d61d1201ac283052a1cdc0d3803482ab0bd422784bc824b049403180190d76062c00384050171049609281d1086e136c0f581f1126e04ec20e84c5077613f40aa86bc824b001c26d84370276074446b806302aa04940c5874482ab0c5416c815e824b189c20086ac8233062c0aa40cf8d0a235c33f40cb886e1cf2044c5350729018e0c283f7030a018c0e8843709b6256c3a483730276107439e8407086e074401c819b045e03d404483310b06161c2b683a7009200744564089845e03d401c81d1086e0924044811904ae0bdc3d7408981521ebc00e87d70aaa03640d5406383a210dc26d80630e920dcc09d873d0226022401c80f5080e01540658119024a091c0b64089886e074408984db12b60dcc09d841d0e92101c01e819b066203d4123808880c709340e8806306e6044c43580ce82930c4c0a4419b819621ac46441198236046400e88b3045e0d720c7c243019506164b181850c0616e4304818f02be04ea0c7c28303a210dc14b813b003a237c20381d6830b180c15081ed05a6248c00385fd030a0d14181416b82d6001a01ac035119506060a0860682fb0db430b41798386001a0bbc74d000d05c6238800682c3058402e416b868a06b405c415181ee23a44a2414b85ea0e4a09ac0030c2d04be0018612825706f400340ab8156086a090c3610189043617a81f106e903e610a800681a7208c00340cf83a213943a78749080e0d72062c0030c0502b61368006812b087c311876311b102262c28394810f09940034081846e166203ec17307f501de1cc84b080d30f641564013887a11fc0e8801280c714ec0e982dd12a900c60e382748027125c1ed8036800f004c385865b0c42001c33980310cea0ec40f8807700d218fc03181e880ef022432d403180ee0644018865d0e16196c26d80130c4203643008283019a02041c8817d00f902062748075052901f60a78143027e04f403e40778cc2004c385865b01a6036c2e28525000e19cc018865d0c42016c14184db0762133c1ce845f02a213d2003c0310cba1c2c32d84db0026188406c860101a6036c14180cd0cc2171400386750d8e13a432f817d029e01dc14a8143010214942b683b109e6133c1ce846108b613f427f87e307b60f3c1bd817b06c2199421d82608103004c385865b0c42033406c8601000e19d4363865f02fa04f409f8143029e064403ec5a90302020404f82190fc501de27480d301b60a4c46f83e700eb0ec445040078e16196c00980db0cc2) (ReplayFast.packedGroup 6 0x57c164829f023216d4164805f02ea004c03c404f81be1ca2024c1350d6e03a4163804f00e60aec350865508821b9441884db0da617bc05280490e11013e09a86b7009e02b40f581ad0611013e09a86b7009e04f40a58309031a061a027c1350d6e044409a86b701d20b1c32a82bb0d421c6c14786d30bde13a402780f700e9013e0cf84db01e2034406b80f5009e05fc05b404f809e0f8c03440f585d20a9c01b81cb07cd03c60858859023d01d626d819f01ea01d40788113054a1f7401b810c81e313a41d388dd0b4a031a03ac0f501e2136c0cf84e901ae046c0bf83a506ba0e84461807503f105fe089824f039622220bcc07f0b6903a6074829f023205e406a85b481d303a44884177827a027a097c0bf025d04d6178813500be05dc09e809f031201ec05a4177923204d20b9c07b013d030608a80c082d7119c092413780061aca094c04302520ce2013c0e5026e009a0b4c07f01c602d20b0c003028104a605d8128802f005c3f9414f86ca089405d83c2829b12f41bf8009030903ae0758408829304f40c2412f808204ba0a3c0d50c55051614d829501b60a141f340bd86ba0fc4036810a80cf04f406a815d011218ac033807f00be027c09f83470179050e07180dd0c5500260b98008827f060c004407b80f6002203fc07f0011038e071800881d303a400440dd81ba002209ec13d001100562878014825f142400a41298a1a005208ac29d002904460cc8014821f081c00a404180820052086c85f0289042e42382bc82130a0c1ad40e789ce039a063c4e1018d03fe0da838481fb0b6447c407d80fa0022079c819002900ee08882ef078d00e601c803b085e173206ac13f001103062858014817f07c400a40bb84960052051c2f1014502d60a78008814b07ac11140838d7603e40b880090106024c3f940a382d60022041c321010501260f5800907d201244a1408381060e7a04bc083001102564b280188127050c004408f83ca0262042c4070d4d020616a80a480e710dc32a406b80061912032c1a70d59017609786b280b70c4402586ca80b300a443b4051828e191200ec1a503961ccc44b842e803705fc004401587fe0052009c0cb06050026408801b0012004c31e849f0bea0074313401b8012004c31e84e9093e17d400d86290b7a187c21e804700a217f406c805900ba0e742b080ff01aa016c24180ba80bb11a423d80d480b7028c1ce4059887a00a4141819f012e02cc39981a511e20d74152811280a3002424f80130c7a17d4313801b017e062c31280b9016a052c065863305de042c1b5837d051a0c040394013802617f40018627003606642858287053a0fd40a580b8802713dc00986270316066405c850b053a052a023c51b11be08841ce4013822e002431485bd05b2146c46f839d002610f4028401380120b64314851b0b7a237c1ce83690b62156408b80290036187c0a9862505061cdc47c887906b6036c0cb848b03260fb421782df00260f841e584cf05fe13bc4964009902218ec00d8637002200240d180d302e2011c2fe80030c4e02b40f58177010a0492023c63b0036011c0d58058801300243d28295008e17f2004c05b0bfa000c31381ad0011016e00d82830c4a011c05f80598c4e0194094863c808f06ac1c24025834a0a1414a401b8036189c00185fd09ae18a42de802510220b6428d84f5098e016c14a89390c3e020431282c50fea011c0e0805d00b2024c03540819022006c31382d9004a13d426382950b7a18a428d805b0ab224e414b80db0352064c30f86370a8e135c00185fd085e040407e83b700b200fc1b0806f08a604141b1863b072e10c41f084b080b3006c3138065004a135c314862d07a606fc3f584f502b613ac0844051849a24e40a640258036189c028801b0c4e000c2fe80590c4a023c00d862700ca18f427780030bfa18a42de82170a360d9c04a82c50c3e020431d81f11052058428580f30049020621b84d70a36085c1b380030f2611a433e824d0102075c0488882812b006c31384d7042e019431e80030bfa18a42de82b3056a1ec4077863310fa1fac1d583d307b6133c1b0850f050a043412081d708b60302047c623057e10ac04481690daa052202cc4ef0036189c00185fd0c5216f402c861f011e0abc311408f89ae085c141851b0e6e0d9c0dd4059800610dc00081d107921e4c43c867d049a0b7c17e81fa8037006c408402584aa1f1200dc01b003b06b404a401b803a006c05f85fc80370074150801b0c3e10dc17886290b7a009431d847f01aa00ce23480ff0739009606c801d0012059408f80ef0db1007600d861f051e189401e863b03560b4c047401b8c3e10dc17885bd0c7a009400d86250002074449b880908f201640ac83d5003a06ac31d838b03f613cc480401b835e1b6408a810f03e600cc122801a804b18f428d8025022e2084312819907d60452012c61f05e218a42de85fd035e18941418025052a24e42bb41af8586130a012c4d70002074449b880900b2009407e82ec832f065c28e41ad80be0fd20d5c18b0011061e02f809e8153061c05440f3845a03cc1bf836106d60f6c316863300ca06fc0f4863c834f000c3064115822a1b620cdc0630cad005e00b819a83431a440cec0030c09066e206800d05c904d609a86b6800f1aac0034027804e001a0b4c855000d))) (q (q (ReplayFast.packedGroup 6 0x54c16588df05b2006c014804700d2217c03d80c880530b64323839d042e1b3407486c4804300140038153001a031401b400d800e02a400240078026002c0038005001a0194097809512ae008416b802b0052248c2dc80468053002c06c87468043002c032812f012a255c21d81ed028e052c196807d0042248c2dc88df0a36085c0a2839d07ce065429a829707660d4a010c00301a50036009800b000e00140968021025e01f404a80290056003400182d905961824023400d8016008405c827f016203e40658093026a0032015c06b0bfd00a601481e1028e053c196805d10961faa010c10f011d004e051809301f201a43fc80130149001e0b08005000e19e40c080d900421ab4013864505ae110402a80310f3e02e407782430115009e069802380be01f2010c00502c219e40c080d909aa174435482a10042191416b8083087a0234011806d0066039a011c4d50fee1f7424188dd02b603c2010c005030213540f0814702860cb409b80810fd5001e00381ad02c201ca003c093035a001c07c87f9012e013c05a8125005a213a008c11b01ca0462002c10d00090026089802a800b0024002804100860b3c0118011012a009c01c80450092014400182d91216008433e887905be0c4418786bf012212841a440458c8a191c321864b024e0272011c023012a01640258039008a01263498951008d011609680450092006c1b0805105060b6401082970d96033440b80608093255c023802112460124359404b8046025419f805900d6191432385c10c86049c0254043800a0302020c0050182002c01bc01b011206e40b480dd0bb5004600880fc8047010405f811301d500160048067000a0314011403182ca006c0b381808047016433c86770cfe190400185f505c213a42208011091a13fc23c802300620edc1fc40318b9219ec04c81c905520a9c14588c302b620ea011c01101420cb402140058146019c00480590cee19fc3208057022e172433d81ad05e200c4346844109d200141d5805305b615bc2b88569009a008c0538527099e03ec2a082ab08d201dc1e740238882008c03b80370781014e27484f511be0efc1b483a900460134296840b0271013614481cb023a0f3c154402388820c740268767069e008c25381fc800b1104274805305b615bc2b585850ace0cd405080ff000a04e4037854080a71104274819f09ea237c1ce83bf075216142ce8335018e0284251834d00a60f3c06883a702b60aac14580f4814f0a24145852681430c7408540578012019c33f86770c8211043018055014e172433d81ad05e20164050868d033e015c07b85430faa048c1ee80d702fe05b202bc055014e02b416d856f0ad2161419a811100ae0c741cc81310a4902b627484f511be0e741e085850b420cd406384a300ad02860f580ac80cf002403380a1018b08c402840a18cf219dc090800b0bea13a400d82f5091a0f6c0bd40678012028c32085c90cf619dc0d682f1067e01640aa868500621a3421e819f00ce0b6c2b785710ae6161419988d307ba0ea40b1846908f612aa033c5c90cf60cfc46f839d0b0a0ccc46980a1103d00c60f5803080130024062806681fb010405f8128818b03140a5807d01a6021e16c8087052e03a60668078813b21e446f843b013a0efc16f85ad07c20f2c245826280970a0c43c80fd0a361cdc46f809b00460e740eb85850a8e064c199804b02010316095813d00d2057403d81250126001a043c12b098e04f403484f502ba01ec0b54067810e00240d0800b029601f4044806705b2034a033c283104a0a5c07486068017031433c400980ce021c004801b027617d406986788013021c099816105a219e409580d3001201f40ef800a81a702e404fc13d02b901be23d80c680cf01bc043809f0112034c0d08283029601f403386070d8a03a6066807e80cf000c03340d38cf2000c04f860280df021c037823101a6006c04480e881a70584033406f826619e400181410bea04ac089806f05ea041406782270415021e0d682f101a6021c04980b9000d00de1e780368297043c0a540d38256021c03a402b81a600ac092415583ce050a0a5c1df0295044622088a281c3044403140278de6066c37980e08027009c00940838106004a072c0e5002504ae095801282a305540094007800e004a099c1330025052e1518012828f0ae4009412d825a004a0a1c23f0025004600880128277055c00941038206004a09ac1510025034e0698012823f113c009411b864a004a08cc4110025044e0b8801282231144009410d89a2004a085c04d069503fe2a3852503960a2408040f189aa13a407840e98286038a073c5d10d5223743c084ab048e0f9203bc24f00ed01fe05a80d500fe0b92071c0b500fe051a06fc01b01fd034627083cf0fb90206077808080f3006c03c40cb909e02d2060c1ad0181032606680b4815b02b418540c182220c24060814a816f11e400a409d85b20272050c0a100d1027e00d813d00be057404f807b068e1fb203ac0750249029604480d50bb501e605a807580be04f40b94069827a061a009c0690d6e06b4009868900e7013c05c40698006185c00d808900d2032407185b480d302d406a8178809f032c09d8176808b0d9405d80448093036414180e700aa1f52009c1350d6e012430b815f009e04d435b80490c2e) (ReplayFast.packedGroup 4 0x334240809b10fa01fc0b282ff05f605641f04001802600140078003001605f42dc86090032004410b80090bfe0b5c01281d709d613d41e48001000d002606780088023003400b4007800e0672007c10d000a004c00f8011093e0224034813f00f6008407180cb0126003c072802f02060462010c013027e01ec1a380cb0126046c081838301f21fca00fc10d003b004c01386788023004c0088050802f02fc089811f05ea05440a681150309004600986bb021a007c33c400d802605841bb8013000a003404a818109d210c423f81610ba21aa426e8011005600f401987808023004c095816101f2024c0818017012e027c092400d821a004c002818102c2002c06c801f005610dc006805d007e1d9c18d801100ca1ebc19780ab0041004608982f5023e00441af807106e202bc065400d800a004c0b0800b0302036400f802b086e0b5c006808d004201941b2803b030a0072010c013000a174406c87af117a00c40b680b9039e063a00fc0cf003b008c05c400d802600140c0800b01b2068414181610d520b4414c800d005600040e88437101202cc00e848705d202f41c6801f0069003624f80e1019e0032009c10d00250026095806301c20022006c0050256030c1044007898600160868021000a001c0a9800d006e04bc04a805105b2)) (q (ReplayFast.packedGroup 3 0x360048001010e001a005c0bb0002041c04481690f85002601b8000800f004c00e86450cf217443548003001a011a001c0d50016001c066800300260b64004400380061ba2005c013000e19e4005800d8026037c000400b80260334004c0950536068c089814900e9001e03c80008007000400d8168800304340098005001e000c005817d0b72182426b800d000210c4023851b11be05140048007065e085c02e836703ae02ec0c980b708310026002839d0ac2156428d8145010a075c08480db02de03b2003c005001e182446f839d0b0a146c2dc81450862135c006821706ce075c3668191010a064c36283310832) (q (ReplayFast.packedGroup 2 0xb643638047000a016c23c80f28003001c00482d90006085c011800d0596191c46f81d70322000406a85ae8017001c001800f00220034165800905b21b1c0058047000a1b2c23c80bb0029002e00380230006003436386510026002a000c1690001004e1b58000800b0dcc002401189ae0012007c4310009) (ReplayFast.packedGroup 0 0x86800d0016000400480070006003c00883b70596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h28 h42 h44 h46 h50 h58 h60 h62 h64 h93 h94 h95 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z999,Z2486,(R Z3941 u22 22)⟩,⟨Z291,Z1234,Z2813,Z4023⟩,⟨Z515,Z1650,(R (R Z3234 u64 64) u191 191),Z4125⟩,⟨Z798,(R u101 Z1941 101),Z3641,Z798⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1106 85),Z2639,(R (R Z3961 u14 14) u22 22)⟩,⟨Z334,Z1341,Z2860,(R Z4044 u50 50)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1750,Z3319,Z4164⟩,⟨(R u85 (R u65 Z849 65) 85),Z2051,Z3754,(R u85 (R u65 Z849 65) 85)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1174 71),(R u60 Z2667 60),Z3981⟩,⟨(R u1 Z396 1),Z1425,(R u57 Z2920 57),Z4080⟩,⟨(R u77 Z632 77),Z1822,Z3388,(R u77 Z632 77)⟩,⟨Z906,(R (R Z2194 u44 44) u171 171),Z3899,Z906⟩⟩,⟨⟨Z180,Z1215,(R u37 Z2712 37),(R Z4003 u22 22)⟩,⟨Z472,Z1560,(R u57 Z3012 57),Z4102⟩,⟨(R u77 (R u71 Z742 71) 77),Z1868,Z3501,(R u77 (R u71 Z742 71) 77)⟩,⟨Z952,(R (R Z2406 u45 45) u48 48),Z3918,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1018,(R u57 Z2506 57),Z3946⟩,⟨(R u7 Z305 7),(R u57 Z1250 57),Z2829,(R Z4028 u50 50)⟩,⟨Z525,(R (R Z1656 u94 94) u95 95),(R (R (R Z3259 u95 95) u123 123) u125 125),(R Z4141 u50 50)⟩,⟨Z802,(R u37 (R u7 Z1971 7) 37),Z3661,Z802⟩⟩,⟨⟨(R u65 Z65 65),(R Z1128 u94 94),(R (R Z2644 u113 113) u123 123),(R Z3966 u14 14)⟩,⟨(R u7 Z342 7),(R (R Z1363 u28 28) u155 155),(R (R Z2880 u64 64) u184 184),Z4065⟩,⟨Z577,(R Z1760 u106 106),Z3324,Z577⟩,⟨(R (R Z887 u22 22) u50 50),Z2057,Z3773,(R (R Z887 u22 22) u50 50)⟩⟩,⟨⟨Z155,Z1191,Z2679,Z3986⟩,⟨(R u77 (R u65 Z418 65) 77),Z1432,(R u57 Z2926 57),Z4084⟩,⟨(R u77 (R Z647 u69 69) 77),(R Z1841 u164 164),Z3427,(R u77 (R Z647 u69 69) 77)⟩,⟨Z917,(R (R Z2220 u105 105) u123 123),Z3903,Z917⟩⟩,⟨⟨Z184,Z1221,(R u62 Z2755 62),(R Z4007 u22 22)⟩,⟨Z483,Z1572,(R u62 (R u57 Z3106 57) 62),(R Z4107 u48 48)⟩,⟨Z775,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3560,Z775⟩,⟨Z966,Z2415,Z3924,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u93 (R u85 Z1051 85) 93),(R Z2590 u113 113),Z3950⟩,⟨(R u7 (R Z317 u5 5) 7),Z1293,Z2837,Z4035⟩,⟨Z538,(R u37 (R u1 Z1672 1) 37),Z3298,(R (R Z4147 u48 48) u50 50)⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),Z3668,Z811⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1139 7),(R u60 Z2652 60),(R Z3970 u14 14)⟩,⟨(R u71 Z363 71),(R (R Z1388 u89 89) u95 95),(R (R Z2885 u64 64) u184 184),Z4069⟩,⟨Z591,Z1787,Z3351,Z591⟩,⟨Z892,(R u46 (R u42 Z2124 42) 46),Z3824,Z892⟩⟩,⟨⟨Z159,Z1202,Z2686,Z3991⟩,⟨(R u42 Z444 42),(R Z1443 u124 124),(R u122 (R u121 Z2981 121) 122),(R Z4090 u48 48)⟩,⟨Z705,Z1845,Z3471,Z705⟩,⟨Z926,Z2256,Z3909,Z926⟩⟩,⟨⟨Z188,Z1225,Z2792,(R Z4012 u22 22)⟩,⟨Z496,Z1606,(R u62 (R u46 Z3168 46) 62),Z4116⟩,⟨Z787,(R u101 Z1896 101),Z3602,Z787⟩,⟨Z973,Z2427,(R Z3928 u50 50),Z973⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u93 (R u85 Z1064 85) 93),(R Z2616 u179 179),Z3955⟩,⟨(R u71 Z328 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2850,Z4039⟩,⟨Z547,(R u101 (R u65 Z1698 65) 101),(R (R Z3312 u124 124) u126 126),(R Z4153 u50 50)⟩,⟨(R u1 Z825 1),Z2030,Z3696,(R u1 Z825 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u85 (R u71 Z1158 71) 85),Z2657,(R Z3975 u14 14)⟩,⟨(R u71 Z368 71),(R (R (R Z1393 u89 89) u95 95) u123 123),Z2909,Z4074⟩,⟨Z597,Z1813,Z3382,Z597⟩,⟨Z901,Z2185,Z3895,Z901⟩⟩,⟨⟨Z163,Z1209,(R Z2699 u124 124),Z3998⟩,⟨(R u42 Z456 42),(R u62 Z1513 62),(R u60 (R u57 Z3002 57) 60),Z4094⟩,⟨(R u7 Z722 7),Z1861,Z3491,(R u7 Z722 7)⟩,⟨Z943,(R u101 (R u77 Z2317 77) 101),Z3913,Z943⟩⟩,⟨⟨Z285,Z1229,Z2806,Z4019⟩,⟨Z505,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3226,(R Z4120 u50 50)⟩,⟨Z794,(R u101 Z1934 101),Z3610,Z794⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2482 u110 110),Z3937,(R (R Z994 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1002,(R Z2487 u110 110),Z3942⟩,⟨Z293,(R u57 Z1239 57),Z2815,Z4024⟩,⟨Z519,(R (R Z1653 u94 94) u95 95),(R (R Z3235 u64 64) u191 191),Z4130⟩,⟨Z799,(R Z1957 u110 110),Z3644,Z799⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1108 85),(R (R Z2641 u113 113) u123 123),(R Z3962 u14 14)⟩,⟨(R u7 Z339 7),Z1353,Z2862,Z4045⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1751,Z3321,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z864,Z2052,Z3756,Z864⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1182,Z2674,Z3982⟩,⟨(R u1 Z401 1),Z1426,(R u57 Z2922 57),Z4081⟩,⟨(R u93 (R u77 Z635 77) 93),Z1825,Z3390,(R u93 (R u77 Z635 77) 93)⟩,⟨Z907,(R (R Z2217 u105 105) u123 123),Z3900,Z907⟩⟩,⟨⟨Z181,Z1217,(R u101 (R u85 Z2736 85) 101),(R Z4004 u22 22)⟩,⟨Z477,Z1562,(R u57 Z3013 57),Z4103⟩,⟨(R u77 (R u71 Z746 71) 77),Z1869,Z3545,(R u77 (R u71 Z746 71) 77)⟩,⟨Z958,Z2409,Z3919,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1019,(R Z2511 u50 50),Z3947⟩,⟨(R u7 Z306 7),(R u57 Z1251 57),Z2832,Z4029⟩,⟨Z526,(R Z1658 u94 94),(R (R (R Z3260 u95 95) u123 123) u125 125),Z4142⟩,⟨Z803,(R u37 (R u7 Z1973 7) 37),Z3663,Z803⟩⟩,⟨⟨(R u65 Z68 65),Z1129,(R Z2645 u123 123),(R Z3967 u14 14)⟩,⟨(R u7 Z343 7),(R (R Z1364 u28 28) u155 155),(R (R Z2881 u64 64) u184 184),Z4066⟩,⟨Z579,(R Z1762 u106 106),Z3325,Z579⟩,⟨(R (R Z889 u22 22) u50 50),(R u57 (R u42 Z2067 42) 57),Z3816,(R (R Z889 u22 22) u50 50)⟩⟩,⟨⟨Z156,Z1199,Z2680,Z3987⟩,⟨(R u77 (R u65 Z424 65) 77),Z1434,(R u57 Z2927 57),Z4087⟩,⟨(R u77 Z679 77),(R (R Z1842 u44 44) u164 164),Z3430,(R u77 Z679 77)⟩,⟨Z919,(R Z2221 u123 123),Z3904,Z919⟩⟩,⟨⟨Z185,Z1222,(R (R (R Z2776 u22 22) u38 38) u50 50),(R Z4009 u22 22)⟩,⟨(R Z490 u106 106),(R Z1574 u29 29),(R u62 (R u57 Z3110 57) 62),(R Z4108 u50 50)⟩,⟨(R (R Z780 u14 14) u48 48),(R u101 Z1889 101),Z3598,(R (R Z780 u14 14) u48 48)⟩,⟨Z969,Z2418,(R Z3925 u48 48),Z969⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 (R u85 Z1054 85) 93),Z2594,Z3952⟩,⟨(R u71 Z320 71),Z1305,Z2839,Z4036⟩,⟨Z540,(R u37 (R u1 Z1677 1) 37),Z3299,(R Z4148 u48 48)⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),Z3670,(R u1 Z814 1)⟩⟩,⟨⟨Z87,(R u7 Z1146 7),Z2654,(R Z3972 u14 14)⟩,⟨(R u71 Z364 71),(R (R (R Z1389 u89 89) u95 95) u123 123),Z2906,Z4071⟩,⟨Z593,Z1788,Z3352,Z593⟩,⟨Z895,(R u46 (R u42 Z2135 42) 46),Z3854,Z895⟩⟩,⟨⟨Z160,(R Z1203 u22 22),Z2689,(R Z3992 u48 48)⟩,⟨(R u42 Z450 42),(R Z1444 u124 124),(R (R (R u122 (R Z2998 u106 106) 122) u124 124) u126 126),(R Z4091 u50 50)⟩,⟨(R u7 Z710 7),Z1848,Z3472,(R u7 Z710 7)⟩,⟨Z935,Z2258,Z3910,Z935⟩⟩,⟨⟨Z190,Z1226,Z2795,(R Z4013 u22 22)⟩,⟨Z497,Z1608,(R u62 (R u46 Z3178 46) 62),Z4117⟩,⟨Z788,(R u101 Z1898 101),Z3604,Z788⟩,⟨Z976,Z2434,Z3930,Z976⟩⟩⟩,⟨⟨⟨Z35,(R u93 (R u85 Z1067 85) 93),(R Z2618 u179 179),Z3956⟩,⟨(R u71 Z331 71),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2855,Z4040⟩,⟨Z548,Z1712,(R (R Z3313 u124 124) u126 126),(R Z4154 u50 50)⟩,⟨(R u1 Z827 1),(R (R Z2033 u38 38) u48 48),Z3750,(R u1 Z827 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1161 71),(R u60 Z2664 60),(R Z3976 u14 14)⟩,⟨(R u71 Z370 71),Z1421,Z2910,Z4075⟩,⟨Z598,Z1814,Z3384,Z598⟩,⟨Z902,Z2188,Z3896,Z902⟩⟩,⟨⟨Z164,Z1210,Z2700,(R Z3999 u22 22)⟩,⟨(R u42 Z460 42),(R (R (R Z1521 u14 14) u22 22) u29 29),(R u60 (R u57 Z3003 57) 60),Z4095⟩,⟨(R u7 Z723 7),Z1865,Z3495,(R u7 Z723 7)⟩,⟨Z945,Z2382,Z3914,Z945⟩⟩,⟨⟨Z287,Z1230,Z2808,Z4020⟩,⟨Z509,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3231,(R Z4121 u50 50)⟩,⟨Z795,(R u101 Z1935 101),Z3613,Z795⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2483 u110 110),Z3938,(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1008,(R u57 Z2499 57),Z3943⟩,⟨(R Z295 u69 69),(R u57 Z1244 57),Z2817,Z4026⟩,⟨Z522,(R (R Z1654 u94 94) u95 95),(R (R Z3236 u64 64) u191 191),Z4131⟩,⟨Z800,Z1958,Z3645,Z800⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1109 85),(R (R Z2642 u113 113) u123 123),(R Z3963 u14 14)⟩,⟨(R u7 Z340 7),Z1358,Z2863,Z4046⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1754,Z3322,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z866,Z2054,Z3757,Z866⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1187,Z2676,Z3984⟩,⟨(R (R Z410 u13 13) u137 137),Z1428,(R u57 Z2923 57),Z4082⟩,⟨(R u93 (R u77 Z637 77) 93),Z1830,Z3424,(R u93 (R u77 Z637 77) 93)⟩,⟨Z909,(R Z2218 u105 105),(R Z3901 u22 22),Z909⟩⟩,⟨⟨Z182,Z1219,(R u101 (R u85 Z2742 85) 101),(R Z4005 u22 22)⟩,⟨Z478,Z1563,(R u57 Z3014 57),Z4104⟩,⟨Z758,Z1870,Z3548,Z758⟩,⟨Z961,Z2411,Z3920,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1020,(R u122 Z2578 122),Z3948⟩,⟨(R u7 Z315 7),(R Z1256 u29 29),Z2833,Z4030⟩,⟨Z529,Z1659,(R (R Z3262 u95 95) u123 123),Z4143⟩,⟨Z804,(R u37 (R u7 Z1974 7) 37),Z3665,Z804⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1135 7),(R (R Z2646 u113 113) u123 123),(R Z3968 u14 14)⟩,⟨(R u7 Z344 7),(R (R Z1365 u28 28) u155 155),(R (R Z2883 u64 64) u184 184),Z4067⟩,⟨Z586,Z1765,Z3327,Z586⟩,⟨(R (R Z890 u22 22) u50 50),(R u57 (R u42 Z2074 42) 57),Z3820,(R (R Z890 u22 22) u50 50)⟩⟩,⟨⟨Z157,Z1200,Z2683,Z3988⟩,⟨Z440,Z1437,(R u57 Z2928 57),Z4088⟩,⟨(R u77 Z680 77),(R (R Z1843 u44 44) u164 164),Z3469,(R u77 Z680 77)⟩,⟨Z922,(R (R Z2222 u105 105) u123 123),Z3905,Z922⟩⟩,⟨⟨Z186,Z1223,Z2783,(R (R Z4010 u22 22) u48 48)⟩,⟨(R Z491 u106 106),(R Z1577 u29 29),(R u57 Z3116 57),Z4110⟩,⟨(R (R Z782 u14 14) u48 48),(R u101 Z1890 101),Z3599,(R (R Z782 u14 14) u48 48)⟩,⟨Z970,Z2420,(R Z3926 u48 48),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 (R u85 Z1058 85) 93),Z2606,(R Z3953 u48 48)⟩,⟨(R u71 Z321 71),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2841,Z4037⟩,⟨Z541,(R u37 (R u1 Z1678 1) 37),Z3300,(R Z4149 u48 48)⟩,⟨(R u1 Z819 1),(R u101 (R u71 Z2000 71) 101),Z3689,(R u1 Z819 1)⟩⟩,⟨⟨Z88,(R u7 Z1148 7),(R u60 Z2655 60),(R (R Z3973 u14 14) u48 48)⟩,⟨(R u71 Z365 71),(R (R (R Z1390 u89 89) u95 95) u123 123),Z2907,(R Z4072 u48 48)⟩,⟨Z594,Z1791,Z3353,Z594⟩,⟨Z897,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3866,Z897⟩⟩,⟨⟨Z161,(R Z1205 u22 22),Z2692,(R Z3993 u50 50)⟩,⟨Z454,(R Z1445 u124 124),(R u60 (R u57 Z3000 57) 60),(R Z4092 u50 50)⟩,⟨(R u7 Z713 7),Z1850,Z3488,(R u7 Z713 7)⟩,⟨Z938,Z2267,Z3911,Z938⟩⟩,⟨⟨Z191,Z1227,Z2798,(R Z4016 u22 22)⟩,⟨Z499,Z1609,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z4118 u48 48)⟩,⟨Z790,(R u101 (R Z1904 u69 69) 101),Z3608,Z790⟩,⟨Z982,Z2469,Z3931,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 (R Z1072 u69 69) 85),(R Z2619 u179 179),Z3959⟩,⟨(R u71 Z332 71),(R u122 Z1330 122),Z2856,Z4042⟩,⟨Z551,(R u42 Z1727 42),Z3317,(R Z4157 u50 50)⟩,⟨(R (R Z833 u21 21) u145 145),(R (R Z2035 u38 38) u48 48),Z3752,(R (R Z833 u21 21) u145 145)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u85 (R u71 Z1167 71) 85),(R u60 Z2665 60),(R Z3979 u14 14)⟩,⟨Z386,Z1422,Z2911,Z4078⟩,⟨(R u93 (R u77 Z628 77) 93),Z1817,Z3385,(R u93 (R u77 Z628 77) 93)⟩,⟨Z903,(R (R Z2191 u44 44) u171 171),(R Z3897 u14 14),Z903⟩⟩,⟨⟨Z178,Z1212,(R u37 Z2703 37),(R Z4000 u22 22)⟩,⟨Z467,Z1558,(R u57 Z3010 57),Z4096⟩,⟨(R u7 Z725 7),Z1866,Z3496,(R u7 Z725 7)⟩,⟨Z948,Z2401,Z3916,Z948⟩⟩,⟨⟨Z288,Z1231,Z2810,Z4021⟩,⟨Z512,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z3232 u64 64) u191 191),Z4123⟩,⟨Z796,(R u101 Z1937 101),Z3632,Z796⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2484 u110 110),(R Z3939 u14 14),(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1017,(R u57 Z2503 57),Z3945⟩,⟨(R u7 Z303 7),(R u57 Z1245 57),Z2824,(R Z4027 u48 48)⟩,⟨Z523,(R (R Z1655 u94 94) u95 95),(R (R Z3258 u123 123) u125 125),(R Z4140 u48 48)⟩,⟨Z801,(R u37 (R u7 Z1962 7) 37),Z3651,Z801⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1112 85),(R Z2643 u113 113),(R Z3965 u14 14)⟩,⟨(R u7 Z341 7),(R (R Z1362 u28 28) u155 155),Z2875,Z4049⟩,⟨Z575,Z1757,Z3323,Z575⟩,⟨Z878,Z2055,Z3769,Z878⟩⟩,⟨⟨Z141,Z1189,Z2677,Z3985⟩,⟨(R u65 Z415 65),Z1431,(R u57 Z2925 57),Z4083⟩,⟨(R u93 (R u77 Z644 77) 93),(R (R Z1839 u44 44) u164 164),Z3425,(R u93 (R u77 Z644 77) 93)⟩,⟨Z910,(R (R Z2219 u105 105) u123 123),(R Z3902 u22 22),Z910⟩⟩,⟨⟨Z183,Z1220,Z2753,(R Z4006 u22 22)⟩,⟨Z480,Z1571,(R u57 Z3015 57),Z4106⟩,⟨Z764,(R u37 Z1880 37),Z3555,Z764⟩,⟨Z964,Z2414,Z3923,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1022,(R u122 Z2581 122),Z3949⟩,⟨(R u7 Z316 7),Z1288,Z2834,Z4033⟩,⟨Z535,(R u37 (R u1 Z1666 1) 37),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4146⟩,⟨Z809,(R u101 (R u71 Z1988 71) 101),Z3666,Z809⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1137 7),Z2647,(R Z3969 u14 14)⟩,⟨(R u71 Z361 71),(R (R Z1366 u28 28) u155 155),(R (R Z2884 u64 64) u184 184),Z4068⟩,⟨Z588,Z1773,Z3328,Z588⟩,⟨Z891,(R u57 Z2080 57),Z3823,Z891⟩⟩,⟨⟨Z158,Z1201,Z2685,Z3989⟩,⟨Z443,(R Z1442 u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4089 u48 48)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z1844 u44 44) u164 164),Z3470,(R (R Z704 u94 94) u110 110)⟩,⟨Z924,Z2254,Z3906,Z924⟩⟩,⟨⟨Z187,Z1224,Z2786,(R (R Z4011 u22 22) u50 50)⟩,⟨Z493,(R Z1579 u29 29),(R u62 (R u46 Z3166 46) 62),Z4113⟩,⟨Z785,(R u101 Z1895 101),Z3601,Z785⟩,⟨Z971,Z2424,(R Z3927 u50 50),Z971⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u93 (R u85 Z1060 85) 93),(R Z2615 u179 179),(R Z3954 u50 50)⟩,⟨(R u71 Z322 71),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2843,Z4038⟩,⟨Z546,(R u101 (R u65 Z1692 65) 101),Z3310,(R Z4152 u48 48)⟩,⟨(R u1 Z821 1),Z2011,Z3690,(R u1 Z821 1)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1149 7),(R u60 Z2656 60),(R (R Z3974 u14 14) u50 50)⟩,⟨(R u71 Z366 71),(R (R Z1391 u89 89) u123 123),Z2908,(R Z4073 u50 50)⟩,⟨Z595,Z1799,Z3359,Z595⟩,⟨Z899,Z2170,Z3868,Z899⟩⟩,⟨⟨Z162,(R Z1206 u22 22),(R Z2698 u124 124),Z3995⟩,⟨(R u42 Z455 42),(R Z1446 u124 124),(R u60 (R u57 Z3001 57) 60),Z4093⟩,⟨(R u7 Z714 7),Z1852,Z3489,(R u7 Z714 7)⟩,⟨Z940,(R (R Z2273 u106 106) u124 124),Z3912,Z940⟩⟩,⟨⟨Z284,Z1228,(R Z2800 u126 126),Z4017⟩,⟨Z503,Z1614,Z3211,(R Z4119 u48 48)⟩,⟨Z791,(R u101 Z1932 101),Z3609,Z791⟩,⟨(R (R Z992 u28 28) u148 148),Z2480,Z3932,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1105 85),(R Z2620 u179 179),(R Z3960 u14 14)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1335 u89 89) u94 94),Z2859,(R Z4043 u48 48)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1735 u38 38) u50 50),Z3318,Z4161⟩,⟨(R u85 (R u65 Z843 65) 85),Z2049,Z3753,(R u85 (R u65 Z843 65) 85)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u85 (R u71 Z1171 71) 85),Z2666,(R Z3980 u22 22)⟩,⟨(R u1 Z389 1),Z1423,(R u57 Z2919 57),Z4079⟩,⟨(R u93 (R u77 Z631 77) 93),Z1818,Z3386,(R u93 (R u77 Z631 77) 93)⟩,⟨Z904,(R (R Z2193 u44 44) u171 171),(R Z3898 u14 14),Z904⟩⟩,⟨⟨Z179,Z1213,(R u37 Z2706 37),(R Z4002 u22 22)⟩,⟨Z469,Z1559,(R u57 Z3011 57),Z4101⟩,⟨(R u77 (R u71 Z733 71) 77),Z1867,Z3500,(R u77 (R u71 Z733 71) 77)⟩,⟨Z950,(R (R Z2404 u45 45) u48 48),Z3917,Z950⟩⟩,⟨⟨Z290,Z1233,Z2811,Z4022⟩,⟨Z514,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z3233 u64 64) u191 191),Z4124⟩,⟨Z797,(R u101 Z1938 101),Z3635,Z797⟩,⟨Z997,(R Z2485 u110 110),Z3940,Z997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
