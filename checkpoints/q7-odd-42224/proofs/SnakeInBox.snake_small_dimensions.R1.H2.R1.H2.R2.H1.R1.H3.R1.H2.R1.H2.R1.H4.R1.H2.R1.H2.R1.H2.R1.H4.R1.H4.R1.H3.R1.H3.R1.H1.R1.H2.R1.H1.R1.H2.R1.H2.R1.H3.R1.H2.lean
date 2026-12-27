import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2313593 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422420040) (lf 286739) (lf 286739)) (lf 7449468971) (lf 52232641372183) (lf 16980599019)) (node (lf 14027071633) (lf 135802505322647) (lf 53332690001951) (lf 3227927)) (node (lf 10537361557) (lf 1581121) (lf 62129454243941) (lf 3252619)) (node (lf 12148121765) (lf 745549) (lf 69826572574767) (lf 126455112319016))) (node (node (node (lf 581639) (lf 15436734566) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 6510288983) (lf 69827243663455)) (node (lf 12147957909) (lf 106115288604825) (lf 53332622901280) (lf 3309873)) (node (lf 14966595743) (lf 1153027620231119024) (lf 7584161865) (lf 15435874311)) (node (lf 100617059377319) (lf 7315529805) (lf 508967238012370992) (lf 16912842876))) (node (node (node (lf 110511187435657) (lf 138553498501216) (lf 110511187435657) (lf 110511187435657)) (lf 864788446912512144) (lf 14564270233) (lf 141304359002305)) (node (lf 118208171548823) (lf 1126004372394033306) (lf 15772459235) (lf 3342661)) (node (lf 10625756950164884619280) (lf 15369576645) (lf 16040960235) (lf 125354526933016)) (node (lf 468400752277356552) (lf 53331750395977) (lf 2056419) (lf 12214362166))) (node (node (lf 1433745) (lf 101167217918116) (lf 1794205) (lf 3350935)) (node (lf 119307817394327) (lf 12953575599) (lf 1892455) (lf 3211615)) (node (lf 2617548835) (lf 40136939708425) (lf 139104127639781) (lf 15302099044)) (node (lf 15772016811) (lf 6107586579) (lf 7986798647) (lf 123158187999296)))) (node (node (node (node (lf 1220745) (lf 125357748158536) (lf 1220745) (lf 1220745)) (lf 11879702695) (lf 4353854988144777674774) (lf 2089211)) (node (lf 5570207763) (lf 9076626847213796245654) (lf 105784551419033653416149022) (lf 3178785)) (node (lf 2214846487) (lf 35738221944865) (lf 7584161895) (lf 1277959)) (node (lf 1368103) (lf 745539) (lf 110621361578709332567638062) (lf 12081004596))) (node (node (node (lf 40134926016521) (lf 16913129596) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446929) (lf 5973401625) (lf 572024230805094462)) (node (lf 1482901) (lf 864792845495894168) (lf 17248821471) (lf 3277117)) (node (lf 12819095703) (lf 1153027619828400288) (lf 128108608659657) (lf 10470227992)) (node (lf 100067236446375) (lf 1941709) (lf 974899) (lf 12080144436))) (node (node (node (lf 10537279629) (lf 138553766936676) (lf 10537279629) (lf 10537279629)) (lf 3557187603) (lf 8255168603) (lf 141304291885248)) (node (lf 117658348617879) (lf 1564735) (lf 59930162520133) (lf 3162443)) (node (lf 106113677910169) (lf 15369609413) (lf 9224444023324234498218) (lf 139648178307096)) (node (lf 97318121808009) (lf 62128917192777) (lf 1859763) (lf 117659958689846))) (node (node (lf 1695919) (lf 101167217803412) (lf 1843357) (lf 3326217)) (node (lf 7969714099905612644488) (lf 106115691372703) (lf 61029808136231) (lf 3309923)) (node (lf 29139809902627) (lf 3837319124235667931144) (lf 139104127590573) (lf 17046929534)) (node (lf 130303739125925) (lf 14698602707) (lf 17114783927) (lf 138551351017536)))) (node (node (node (node (lf 1351821) (lf 139651399532616) (lf 1351821) (lf 1351821)) (lf 12819226795) (lf 9076798002144061571270) (lf 68727732019261)) (node (lf 29138736029715) (lf 101717107974313) (lf 140202833862815) (lf 3309861)) (node (lf 6375596059) (lf 35738154827808) (lf 7047274537) (lf 12214255623)) (node (lf 56628003282983) (lf 1794253) (lf 1076488969238724782) (lf 13423181896))) (node (node (node (lf 9740205152083120300038) (lf 125358687682646) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 97318524526761) (lf 5973286937) (lf 141304358887647)) (node (lf 47830836387863) (lf 16845889691) (lf 1859683) (lf 3277119)) (node (lf 35736342749209) (lf 811075) (lf 128108541542600) (lf 100065759117336)) (node (lf 26940786663461) (lf 663631) (lf 811091) (lf 117659824472116))) (node (node (node (lf 112711552966797) (lf 139653412798566) (lf 112711552966797) (lf 112711552966797)) (lf 1482931) (lf 2056411) (lf 3187075)) (node (lf 13745439023113) (lf 69823350956079) (lf 486445941139456036) (lf 3293515)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 68726792478821) (lf 12215091254)) (node (lf 8560081976655523119240) (lf 101553310987325458780586000) (lf 1040503) (lf 12214730806))) (node (node (lf 3288473609) (lf 279253416822489110) (lf 2072733) (lf 3260687)) (node (lf 7969822190145161560200) (lf 12819292335) (lf 4353927054535982366758) (lf 3244397)) (node (lf 1315106069458231330) (lf 128107132035269) (lf 1135037413930598572) (lf 105564391079976)) (node (lf 1062946280693907620) (lf 1777861) (lf 1144050110474928310) (lf 1695811)))) (node (node (node (node (lf 882795696851353736) (lf 15034081376) (lf 882795696851353736) (lf 882795696851353736)) (lf 16040583343) (lf 9076798002144061472918) (lf 68727664902204)) (node (lf 99516339658901) (lf 101717107875993) (lf 9371954918371161129118) (lf 3260715)) (node (lf 3468267126628559306774) (lf 141300197744801) (lf 62129454227497) (lf 1695751)) (node (lf 56628540203047) (lf 1925339) (lf 62129856946225) (lf 15033794656))) (node (node (node (lf 11342651529) (lf 139652339056726) (lf 11342651529) (lf 11342651529)) (lf 97318390276241) (lf 123709622509721) (lf 9445881521099197104318)) (node (lf 84022336846697872777953286) (lf 137451705614506) (lf 7181492323) (lf 3178821)) (node (lf 53328528744465) (lf 1459221259681833026) (lf 7449976939) (lf 10201194520)) (node (lf 26940786647049) (lf 1712335) (lf 2056439) (lf 12080513076))) (node (node (lf 647199) (lf 32988906012708) (lf 14698569883) (lf 3260675)) (node (lf 396330512580509704) (lf 11732417495893667069982) (lf 1062977070778040484) (lf 3342673)) (node (lf 106113677861009) (lf 117661570236615) (lf 68726792429645) (lf 1278031)) (node (lf 163830319898658) (lf 1008921229322190992) (lf 8523800679) (lf 109964048269376))) (node (node (lf 5436219409) (lf 531458844581478422) (lf 53332690034775) (lf 3195157)) (node (lf 14698143899) (lf 17114325151) (lf 9076843046387410583718) (lf 3244399)) (node (lf 125905692598437) (lf 8560262138234951729288) (lf 62129856929895) (lf 13892911144)) (node (lf 1433647) (lf 52232775720983) (lf 8389615707) (lf 15435874371))))) (node (node (node (node (node (lf 548883) (lf 13893173320) (lf 548883) (lf 548883)) (lf 4228243495) (lf 4353854988144777773126) (lf 2072827)) (node (lf 14027202705) (lf 7010591510958326464662) (lf 69825498701855) (lf 3277079)) (node (lf 10537361549) (lf 35738356260913) (lf 7047274597) (lf 3187075)) (node (lf 125906229502117) (lf 876621) (lf 69826438324327) (lf 11275206696))) (node (node (node (lf 1122313) (lf 917583) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 53332287348761) (lf 69827243663423)) (node (lf 12147990677) (lf 864792845495992488) (lf 53332622835744) (lf 3326257)) (node (lf 10671579287) (lf 1153027620231119008) (lf 7584161833) (lf 917511)) (node (lf 127005338443943) (lf 7315497029) (lf 508966138500743216) (lf 17047060606))) (node (node (node (lf 110512261177481) (lf 139653010145376) (lf 110512261177481) (lf 110512261177481)) (lf 1466419) (lf 123709622395033) (lf 141304358772929)) (node (lf 118209782161559) (lf 68723839311925) (lf 15772475619) (lf 3211591)) (node (lf 10625756967207516225552) (lf 1646789) (lf 15906726059) (lf 126454038577176)) (node (lf 92919941079177) (lf 62128917192781) (lf 2056403) (lf 109963377180726))) (node (node (lf 1695889) (lf 101167217918100) (lf 16980336797) (lf 3178761)) (node (lf 101715094462601) (lf 12953575583) (lf 61029942616135) (lf 3277151)) (node (lf 6644097059) (lf 44535120453641) (lf 130307900350637) (lf 15436316774)) (node (lf 128654538801323) (lf 12470404365078690807826) (lf 7986667575) (lf 125357211287616)))) (node (node (node (node (lf 1351817) (lf 126457259802696) (lf 1351817) (lf 1351817)) (lf 12819243183) (lf 122610110881991) (lf 2056427)) (node (lf 3422740499) (lf 9076653869361651826838) (lf 105785658223678075989245982) (lf 3178789)) (node (lf 4228128799) (lf 35738289143856) (lf 62129454243913) (lf 11274616839)) (node (lf 30239321546787) (lf 876635) (lf 140203773485287) (lf 12215222326))) (node (node (node (lf 40134926082057) (lf 17046683727) (lf 40134926082057) (lf 40134926082057)) (lf 11215908654132681310224) (lf 6510288969) (lf 572024230804963390)) (node (lf 1237015) (lf 864792845361676440) (lf 15101321377) (lf 3309885)) (node (lf 14966579351) (lf 565315) (lf 128108608659625) (lf 92369177608216)) (node (lf 126455515512999) (lf 1679501) (lf 1007715) (lf 109963242962996))) (node (node (node (lf 11611021453) (lf 139653278580836) (lf 11611021453) (lf 11611021453)) (lf 3691405347) (lf 549490837693284378) (lf 141304291655872)) (node (lf 117659959279767) (lf 35738356211759) (lf 55531981545509) (lf 3195211)) (node (lf 123705863954585) (lf 1876165) (lf 1941613) (lf 11275567144)) (node (lf 128104984289417) (lf 53331750363153) (lf 1728691) (lf 123157516910646))) (node (node (lf 113261375897744) (lf 1499191) (lf 16980385949) (lf 3162383)) (node (lf 7969822190145161576596) (lf 140200686117047) (lf 4353927054535982596166) (lf 3342691)) (node (lf 55528088969251) (lf 3837319128084159971336) (lf 130307497500845) (lf 11544100904)) (node (lf 130303739125901) (lf 1777875) (lf 16577781975) (lf 139650862661696)))) (node (node (node (node (lf 1613965) (lf 14362001487) (lf 1613965) (lf 1613965)) (lf 16040452267) (lf 8191327264458147414166) (lf 8389607532)) (node (lf 151734215417874) (lf 101717107974297) (lf 140202699612375) (lf 3211559)) (node (lf 4228112407) (lf 106115691389105) (lf 57731273269289) (lf 12885426183)) (node (lf 56628540153895) (lf 1925325) (lf 1144045712696787118) (lf 1409103))) (node (node (node (lf 10268844169) (lf 126458199326806) (lf 10268844169) (lf 10268844169)) (lf 106114751783085) (lf 15101272279) (lf 9445881521099734106334)) (node (lf 47832447000599) (lf 12013887643) (lf 6913040483) (lf 3309887)) (node (lf 53328528793625) (lf 1613893) (lf 128108541313192) (lf 105563317338136)) (node (lf 22542605918217) (lf 647239) (lf 811059) (lf 123157382692916))) (node (node (node (lf 253969) (lf 16912449648) (lf 253969) (lf 253969)) (lf 1499315) (lf 1794203) (lf 3195139)) (node (lf 18143619768329) (lf 69823350956063) (lf 468429893160960036) (lf 3342667)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 68727060930661) (lf 12886179904)) (node (lf 8560118005452542083208) (lf 101553901283135817486237712) (lf 974951) (lf 138550679928886))) (node (node (lf 5435957257) (lf 531458844581576742) (lf 16980222109) (lf 3293455)) (node (lf 155033153003538) (lf 12819292319) (lf 9076870068535266394310) (lf 3309933)) (node (lf 1315106070263537698) (lf 128107668906121) (lf 1135037413930401964) (lf 11274838056)) (node (lf 1062946280693907596) (lf 1777813) (lf 2056315) (lf 14362001475)))) (node (node (node (node (lf 73735) (lf 15301640271) (lf 73735) (lf 73735)) (lf 1450033) (lf 9076798001593970114710) (lf 8389492796)) (node (lf 10537345173) (lf 106115288703145) (lf 1843297) (lf 3178801)) (node (lf 10805829787) (lf 141300197695665) (lf 7047258185) (lf 14362001415)) (node (lf 88858040197222780681601030) (lf 128657491869900) (lf 62129722499121) (lf 15302230116))) (node (node (node (lf 13490135177) (lf 125359358771296) (lf 13490135177) (lf 13490135177)) (lf 106114751766673) (lf 119311441666201) (lf 9445881518900173848766)) (node (lf 84023517438318590189256710) (lf 137451705614490) (lf 6913024035) (lf 3195205)) (node (lf 53330676293657) (lf 1459221259950268482) (lf 8255283307) (lf 13892780056)) (node (lf 468400752277372964) (lf 1695943) (lf 2023651) (lf 138550545711156))) (node (node (lf 647215) (lf 32988906012692) (lf 16846119067) (lf 3285391)) (node (lf 396334361072549896) (lf 11732696719620923834398) (lf 1044961022799544484) (lf 3227987)) (node (lf 123705863905425) (lf 126457663258823) (lf 13429734148749317144652) (lf 1695900)) (node (lf 163834346455083) (lf 1728595) (lf 8523800663) (lf 12885549120))) (node (node (lf 10805715081) (lf 105015777091735) (lf 69825498701915) (lf 3227925)) (node (lf 119857371906203) (lf 140200551833775) (lf 9076870068535266164902) (lf 3285391)) (node (lf 12148088997) (lf 8560262142083443753096) (lf 69826572574827) (lf 117659019165736)) (node (lf 3288719399) (lf 52232641470535) (lf 8523833451) (lf 917571))))) (node (node (node (node (node (lf 1161964990027153414) (lf 117661166649416) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 7449468967) (lf 4353854988144777773078) (lf 17114816747)) (node (lf 7674638256168252833928) (lf 9076653869361651925158) (lf 69825364451415) (lf 3326231)) (node (lf 720662262378037388) (lf 35738356260897) (lf 57731273498697) (lf 3219847)) (node (lf 15369347237) (lf 745551) (lf 69826438291503) (lf 138549740404776))) (node (node (node (lf 22541666230281) (lf 1695856) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 5973401673) (lf 69826438225983)) (node (lf 1286293) (lf 864792845495992472) (lf 436900846807679008) (lf 3178813)) (node (lf 12819095707) (lf 1153027620231053472) (lf 62129453998121) (lf 16912449543)) (node (lf 127005875314855) (lf 1712333) (lf 1007735) (lf 100067638165556))) (node (node (node (lf 110512261243017) (lf 126459138850916) (lf 110512261243017) (lf 110512261243017)) (lf 3691421747) (lf 1008925627905540248) (lf 141304224555201)) (node (lf 118209782210711) (lf 173727132655668) (lf 128658297356515) (lf 3227975)) (node (lf 88521357631641) (lf 15369576645) (lf 16040943787) (lf 10201464856)) (node (lf 97318121824393) (lf 53331750395921) (lf 2056371) (lf 12214460470))) (node (node (lf 1433759) (lf 828761849185206420) (lf 1843405) (lf 3211529)) (node (lf 119307280507017) (lf 17114341567) (lf 61029808365639) (lf 3318163)) (node (lf 3615787041520735256611) (lf 3837319128084159971396) (lf 139104127639725) (lf 1278064)) (node (lf 97318390292645) (lf 1761491) (lf 17114783975) (lf 126456722931776)))) (node (node (node (node (lf 1613961) (lf 13422690376) (lf 1613961) (lf 1613961)) (lf 16040468655) (lf 122610110881943) (lf 2056411)) (node (lf 5570224147) (lf 9076653868811560468630) (lf 140202833862875) (lf 3195173)) (node (lf 6375612447) (lf 35738289143840) (lf 62129454243881) (lf 1409031)) (node (lf 56627600613411) (lf 12175328519692063703106) (lf 140203773485231) (lf 12886310976))) (node (node (node (lf 9740061028098951421958) (lf 17047347326) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 11216124826914795094032) (lf 53332287234073) (lf 572024230268092478)) (node (lf 30238247673875) (lf 12819259547) (lf 17248821465) (lf 3326269)) (node (lf 14966841503) (lf 581699) (lf 128108608430249) (lf 11543969816)) (node (lf 126456052433063) (lf 15906480269) (lf 1007699) (lf 12080242740))) (node (node (node (lf 95118293082253) (lf 15435956326) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 1827035) (lf 141304157438144)) (node (lf 1253401) (lf 35738356211743) (lf 59930162274341) (lf 3244363)) (node (lf 123708011454623) (lf 1630279) (lf 62129722712165) (lf 1409180)) (node (lf 6789194545579406164104) (lf 62127843385361) (lf 1126035161941164210) (lf 125356540198966))) (node (node (lf 1187857) (lf 34638307680279) (lf 2072781) (lf 3211535)) (node (lf 7969822186296669536392) (lf 140200686117039) (lf 4353927054535982596134) (lf 3178861)) (node (lf 55528894275619) (lf 3837319128084159954952) (lf 139104127393965) (lf 98967321215016)) (node (lf 130304007577765) (lf 1728709) (lf 16577781943) (lf 13422362691)))) (node (node (node (node (lf 1351829) (lf 14362992726) (lf 1351829) (lf 1351829)) (lf 12819226791) (lf 9076798002144061571222) (lf 68727664902204)) (node (lf 151736094466066) (lf 106115288719529) (lf 140202699579551) (lf 3227943)) (node (lf 6375596055) (lf 141300197744825) (lf 7584161893) (lf 548871)) (node (lf 30239724199971) (lf 1794255) (lf 1144045712428351662) (lf 1695916))) (node (node (node (lf 11342585993) (lf 14362214486) (lf 11342585993) (lf 11342585993)) (lf 106114751783081) (lf 14564384969) (lf 9445881521099734106302)) (node (lf 47832446984211) (lf 16845725851) (lf 7181475939) (lf 3326271)) (node (lf 53330676293663) (lf 55530505183301) (lf 128108407095464) (lf 10201096216)) (node (lf 57727112241189) (lf 778319) (lf 679987) (lf 125356405981236))) (node (node (node (lf 385041) (lf 17046683760) (lf 385041) (lf 385041)) (lf 1482805) (lf 14967070931) (lf 3227907)) (node (lf 18143619751945) (lf 69823216672815) (lf 486445941139210276) (lf 3178833)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 62129722662989) (lf 1278019)) (node (lf 8560118009301034123400) (lf 114912724066449) (lf 974935) (lf 139650191573046))) (node (node (lf 3288604689) (lf 531458844581576726) (lf 1135030266031079580) (lf 3326223)) (node (lf 10671595675) (lf 17114325175) (lf 9076870068535266394278) (lf 3342701)) (node (lf 99517413531813) (lf 7969930299079227113608) (lf 1135037413527748780) (lf 109962437656616)) (node (lf 1062944631225090188) (lf 118761350267028) (lf 8523849851) (lf 15033172035)))) (node (node (node (node (lf 188423) (lf 15302516836) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 1777753) (lf 140754468946156)) (node (lf 12147957909) (lf 106115288703129) (lf 53332689952801) (lf 3211569)) (node (lf 10805829783) (lf 141300197630113) (lf 7047258153) (lf 15033171975)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 508967238281003088) (lf 15436447846))) (node (node (node (lf 13490266249) (lf 126458870415456) (lf 13490266249) (lf 13490266249)) (lf 106114751733905) (lf 15101272265) (lf 9408965512754617893054)) (node (lf 84023517546408279781031942) (lf 137451705548954) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 53330676293649) (lf 13758963909) (lf 7449960547) (lf 117657945423896)) (node (lf 468396903785332744) (lf 1827023) (lf 2023635) (lf 139650057355316))) (node (node (lf 9961593105864873607174) (lf 29140413874196) (lf 1843419) (lf 3293443)) (node (lf 396334361072533512) (lf 11732696719070564040734) (lf 1062975421309026468) (lf 3277139)) (node (lf 123708011454617) (lf 126458200178887) (lf 13429788193594314408012) (lf 14362574934)) (node (lf 11745468587) (lf 6107619411) (lf 8523800631) (lf 13893107776))) (node (node (lf 11879456905) (lf 100617327796375) (lf 53332690034719) (lf 3277077)) (node (lf 88521223397517) (lf 140200551833759) (lf 9076870067985174806694) (lf 3309935)) (node (lf 125906229469349) (lf 647245) (lf 69826572574823) (lf 123156577386536)) (node (lf 4228259887) (lf 52232641470487) (lf 8523833435) (lf 16912449603))))) (node (node (node (node (node (lf 1155209) (lf 123158724870216) (lf 1155209) (lf 1155209)) (lf 7449600047) (lf 4353827965996922093590) (lf 17114816731)) (node (lf 1543675923) (lf 9076653869361651925142) (lf 69825364418591) (lf 3244315)) (node (lf 1302559) (lf 35738356162593) (lf 57731273498665) (lf 10200743943)) (node (lf 15369412773) (lf 876623) (lf 110620845065368920025317422) (lf 139649252048936))) (node (node (node (lf 40133852274697) (lf 16912449615) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 48934106505241) (lf 572024230805094494)) (node (lf 12147990677) (lf 833265998702641304) (lf 53332220182560) (lf 3195197)) (node (lf 14966579355) (lf 9445602264933327044768) (lf 7047028777) (lf 17046683655)) (node (lf 127005875364007) (lf 1679557) (lf 974947) (lf 105565196386356))) (node (node (node (lf 900812294652559497) (lf 15301738596) (lf 900812294652559497) (lf 900812294652559497)) (lf 3557187619) (lf 6376087635) (lf 141304291885280)) (node (lf 100066162573463) (lf 173731159212093) (lf 1876069) (lf 3342663)) (node (lf 106113677910173) (lf 1679557) (lf 15772442795) (lf 138548666662936)) (node (lf 128105521160359) (lf 62127843418129) (lf 1859795) (lf 13893025846))) (node (node (lf 1695903) (lf 99517749035156) (lf 2072801) (lf 3227913)) (node (lf 6789122479188201341064) (lf 106115691372719) (lf 61029808365607) (lf 3195235)) (node (lf 1351717) (lf 3246987285079943315464) (lf 139104127590605) (lf 16912711804)) (node (lf 130304007577771) (lf 1794259) (lf 17114783959) (lf 12885819456)))) (node (node (node (node (lf 1220749) (lf 138551887888456) (lf 1220749) (lf 1220749)) (lf 11745452199) (lf 122609976533143) (lf 2072701)) (node (lf 1220629) (lf 106115288719541) (lf 140202833862871) (lf 3227941)) (node (lf 2080595991) (lf 35738289045536) (lf 7047274569) (lf 12080021511)) (node (lf 30239724216359) (lf 1695949) (lf 140203773452463) (lf 1409091))) (node (node (node (lf 9740205143287027277830) (lf 123159664394326) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 11216124835161333678096) (lf 6510288921) (lf 572022031244836926)) (node (lf 30238650343447) (lf 12819194011) (lf 9445746397715736690848) (lf 3244351)) (node (lf 1318945) (lf 680003) (lf 128108474212521) (lf 98966247473176)) (node (lf 1384489) (lf 1695823) (lf 1007667) (lf 13893009460))) (node (node (node (lf 11611119757) (lf 138553901154406) (lf 11611119757) (lf 11611119757)) (lf 12282405043) (lf 1794259) (lf 3162371)) (node (lf 18143619768341) (lf 69823350956087) (lf 486445941139456068) (lf 3260747)) (node (lf 88521223381137) (lf 56630687899719) (lf 68727060930667) (lf 12080873524)) (node (lf 8560118009301034123428) (lf 62128917192721) (lf 2023543) (lf 126456051843126))) (node (node (lf 2214731785) (lf 34638307581975) (lf 1679517) (lf 3244303)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 4353900032388126785574) (lf 3195245)) (node (lf 55528894308389) (lf 110514274869385) (lf 1135037413930598604) (lf 100066832859176)) (node (lf 792728653582860428) (lf 1728661) (lf 16577650871) (lf 647235)))) (node (node (node (node (lf 1613989) (lf 15033172047) (lf 1613989) (lf 1613989)) (lf 16040452263) (lf 9076770979996205891734) (lf 8389607484)) (node (lf 10537345173) (lf 106115288719513) (lf 8265145767599913156766) (lf 3195179)) (node (lf 6375858207) (lf 141300197744817) (lf 62129454227529) (lf 647175)) (node (lf 56628540137507) (lf 1925327) (lf 62129856946257) (lf 14362706006))) (node (node (node (lf 13490069641) (lf 138552827412566) (lf 13490069641) (lf 13490069641)) (lf 106114751766697) (lf 14564384921) (lf 9445881521099733975230)) (node (lf 47832447049751) (lf 104465551409306) (lf 6778806307) (lf 3350935)) (node (lf 35736342700049) (lf 1459208065542299714) (lf 1925227) (lf 109961363914776)) (node (lf 26940786663433) (lf 909391) (lf 549504032302579762) (lf 126455917625396))) (node (node (node (lf 647185) (lf 139654889193596) (lf 647185) (lf 647185)) (lf 33538661720085) (lf 14967070875) (lf 3252619)) (node (lf 396334361072549908) (lf 69823216672799) (lf 1062977070778040516) (lf 3211601)) (node (lf 123708011454621) (lf 127008023060679) (lf 68727060930637) (lf 13423050824)) (node (lf 8560118009301034107016) (lf 1008921229322191048) (lf 974903) (lf 12885450816))) (node (node (lf 5436088337) (lf 531454995955236886) (lf 1826911) (lf 3178773)) (node (lf 14698127515) (lf 17114325167) (lf 8781695141208057757862) (lf 3211631)) (node (lf 11611218085) (lf 8560226109437932765320) (lf 1957999) (lf 11274936360)) (node (lf 1062946280693858444) (lf 1761367) (lf 8389615723) (lf 15301640259)))) (node (node (node (node (lf 319495) (lf 15435874383) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 53332287348809) (lf 2089087)) (node (lf 1253525) (lf 101716973658265) (lf 53332622901328) (lf 3244337)) (node (lf 12819112095) (lf 869299194036617376) (lf 57731139051561) (lf 15301640199)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 508967238281003056) (lf 1409136))) (node (node (node (lf 92919001391241) (lf 15033303136) (lf 92919001391241) (lf 92919001391241)) (lf 797232803100295312) (lf 15101272217) (lf 141304359002337)) (node (lf 100615985504407) (lf 137450900242586) (lf 15504023779) (lf 3293509)) (node (lf 10625612834976808763408) (lf 13758963909) (lf 4501501009324950700074) (lf 123155503644696)) (node (lf 468400752277372936) (lf 1958095) (lf 2023603) (lf 105565330604086))) (node (node (lf 1302673) (lf 32988905898004) (lf 2072795) (lf 3326211)) (node (lf 88520954929289) (lf 12953575607) (lf 1062977070777794724) (lf 3342675)) (node (lf 123708011454609) (lf 1646665) (lf 13429788191944845590604) (lf 15033663584)) (node (lf 15772000427) (lf 5839151123) (lf 7986798679) (lf 117660629778496))) (node (node (lf 11879587985) (lf 105015642742935) (lf 69825498701911) (lf 3211543)) (node (lf 10805813403) (lf 9371810785588483047582) (lf 1908841) (lf 3342703)) (node (lf 15369314469) (lf 630851) (lf 62129856897071) (lf 125355600674856)) (node (lf 7449485359) (lf 47834326425623) (lf 17114833147) (lf 17046683715))))))
set_option maxRecDepth 524288 in
private def p2313593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12241c688a90dc1194e3298004943701e44354a19806a073250bc57d0c5128560c981bc94270cc42db4a118a3a148c4234a0f8b3a168c2bd822711552836086849e918311dc31e407f80fe2302505c5b309a1193e00281710c9e1c0c3454a0989a216cc12e46f78c160ae2365c38d0b0e1b2c38286f693ab023c4ea4a07855e07ba474c2530f1a0a5c13585ef018623a2502c5ef018a0a1a501c5c50c6d2806228844d0c6d27fe1d483ab03e527f62e2828493f7094c4fcc60b03be0ae24fbc5f50c2527d60b7884693e7182c2a085430c6a16fc15c49f185ca18e24efc9df04e927be2438485115527b623b849e93cf279c02e49eb831605924f4c5f50b6d04fe02e813f13cf19ac381868893cb190c4e444af877a0ee42574419832615f42784413882616f420c49e383ee150c0f7468d8e0a1a324f0c5eb06ae10624efc0ab01d5277632886b893b702ac01180e893b3087c11389d785b624a6494805c8ce31bec33842bd880213ba15bc2bd0b8a0ada4eac16710e925562e8895493a705bc3cd49d1848a22024e7c451139b114c15d47c98baa175c3e449cb848a09ca4e4c2e50649271e0b78910938b091443f49c3897e13624e0c16f04b926fe2a584de937b030c20a48dd850e0a1405f88dc937704a4035444f889e1134208494d8ba225324dcc0ab080926de2e5841485cf0ba4173806a917708f445d49b585f60bf403549b3818603ba31dc03f010918e631d85b90c7126c601d8532935f0f242d149ad91fe09624d5c4bf09e526a62fa8616934f02ac23b8414934b15140f149a391fe096a4d0c3dd08f2100a4cfc5f50c552676381864f00091af638086bc933707ec2cf46678e02199a461c2951185266620b841907d212624cbc2370641265614d826893270b0c3f546d38da60e324c8c16f0a3207024c7c18905192636122827693170b0c12c498987960daa45fc289050e085445f498784a2099a4c2c60b125d260e1fa85cb04cd26062e384fc84cb09942e583f492ff16e4142497d808a0de24bdc4b9097621ca4b7c02312dd25e605780ad0cad25de0b7887492eb0f241b649738a9613724b8c477083525be0c481be92db02cc2f1827492d70d3c2774969847608cc035486b845621ac02e4967885a255a336c66d00b925961a78963896613aa4b0c0a104c5257e053826280a315b4028495d834a0a124adc17d053609824acc18304cd255e1e484a692ab175c3ea46cd8d9a0e324a9c0c3082d25461648284929f00ac06e494d8ba62142367c0df0399196e1c6865b0d9d014602881f69297064c2774949805610c406c49478b5613424a2c1df03e9250e29283c906d5250625f85eb06ae14a427c48818bc2220249fc01d003e09da49ec5db127717d4475493989a216ac30a49378a0e064c0dd493585720adc3068933824603ea498c1930a2606f2497c25305be0aea496c45301f524ae02e82dd125319c437d86b0924f154c30a492580fe01aa33bc0050126193c3818676924712fc1a0852909b524863ab85210ec9247e0bf834b09b52476172863492370b3c1854919813e0fd248bc03b06860de2364c07f041a01aa328c6510d920e3248ac0c306ae105a489c57d08fe18b2488c4b309a1243e1ae852d06b1243615d84570c79242e2fa8768921317d430a49078a82164c10c821305712416038806f061d240e29c853d099d18be1b4807306c918b631785a50c5924062d485af0c5523fe2d7861691fb23cc03588fb81ea0bcc15d48f383ba23ca47cc34109ad23de2be859c9147190445148f58d960e32479c2f1057123c60ba889090df0bdc43748ef891e179c31b48ed8c06182442b48cd84a603d417988cc85c70b8417148eb88fe18aa474c78b11be1e32473c2f5050d23960d082f10505238e220809b01d122963af87670ed21d3431f88a491c30bb4177806a91bf0b7c14348dd834201aa46dc2c30e8d236616187a091af0f942f3841691ab174c2ea878106ae1dea469c1a503a5234630482c0919f0d5c2f58416914b17fc45248cd850e232e2dc82ba91930d0426d48c785d617a431a48c58966140c26942e385c601aa461c1a1117b22f4173828b8b7e0a2a460c20b117f047c03548bd85ce0a0a45dc23500d522e617282ba916f057407448b58f3e08dc3f348b38ad2187234bc7050d2d1a6637d869891630a7414f8770915f049c07d48ad8afe15e4455c05d071a19b4454c7050d95229e1f2833307e9229630e856510ed228e2ff861c91430f9420b489f8c06173244ec123018d226e23f84a09133064c27648978852201244ac3e50821224e0be889184a20982447c16703ad223602e80310cd61c0c331488b814e099a444c5e109da16cc13b48878a96186a442c54b0c2519d6363866180ba198433a48838586185a30cc54b0c3122060c9827290cf1784433487f82de096243ec13b061921ee04c82628ddb1bb42ae4657800a017432987050cd9195600286570ca921e6122825a90ef117c236839a90eb091412e4873800a0e3432a87010d9921c6150832890df0be4035486d80ba08b4435c66b0e061a6a434c1570649219e0c984ed0b6609ca432c5e30166108c2034863833215fc2764861816e1204166885f880a16d413a485d90ba1084215880490bb20bc212880690b71084217873c90b321644228509108d216628a85031099) (q (ReplayFast.packedGroup 6 0xc3a599c5ad16012cc60aa823d0651001600282c69153064c4544b0f869e2c3a597c22514cd2cb61a58264965712fc27c4b29815611dc51d4b2788820fd2592c2cd026a0c32591c65316431b0c1a84b1f841e078a58ec5dd048a0b3c13a48df84a6237a58dc18912a12c661a886c50d9919d627684eb032219d41a84b178b5e18a258ac3dd07be21ca589c5ef01862282588c24b049a194a587c513161e16cc4404b0f8bc2252a586c0a1130d136e1a084db1617171c1fa4b098b1a18d2583c193037d2c162fa8b03859e17743154b018bb611fc3134aff842e06a257ec0a30ea12bee29e85b6915b168c2cf83cf078622b257cc109022a128257bc20503fe06ea57ac17303792bce2d884ee95a726745694af18d9a12dc32a4a918e121d54455453f84de06fa0ecc4b5152215ec10f81d90a7d1bce10e82d106151a86336805d0ca61a841178acc8ab7156c1c686f295df1c9c3ff88aa95db088c575c13706212ba609980af01b52b9e2bd862895cb0c7c502896895c700ac1b54ae18aae184a56fc3b1076a127a56ec0d103792b6e49f871095b30ec41db859c956b12dc55a4ad78d3608ba56ac27314b209d2569c68b02e52b4609b865c959f013c00c4acd838205840df4acb840a06fa564c16703812b1e414839a958b0ccc26e4ac38ada2b06412839a954b2a943cf4abf844a2af609d83109577175c3d24ab9844a1e3255bc2d705aa19b255ac16b09a12ace099811301ad2aa60128aa894e3168c53883cf0cd92ac601581bc955f007400d80da955b093c147826288fb11f42504aab84ce09a412782a8955304dc06e4aa787620edc2d04aa58ad2211a002c0050d552a8e1d883b509492a86085810d0c55050e4f38142953f0edc1da862694270cbc5094a718b46167c1e18a70953b1de41cd4a9b8aaa1b3254cc6c706a92a5e2be85d90c4d2a562a684b509a12a4e2d0849d0c592a462bd854d0b3d2a3e4ee8336951b0ca419182e912d12a2e055828c95131f741cd4a8789fa2082062c0c5082d2a1616882d30cb92a0e259850709a12a063d7839a94ff15042c84a7d8f8e0e6a062c0c50932104253dc18304c129e627984f9042e164a53bc33309a529d6106859094e70f2c1e08a6a94e315ec36f48eb8bb623aa50bc5d9142d29be32e86c506a529b62f081930a0e12cc2774a6b88f6120c4554a69804a04e406e4a67805614940e049819302106a532c05d0dfa161a531c3c3115529862e3841094bf00ac4a14a5d805610b44a14a59831e296252dc4770c6d29660c5897894af0ecc33a835494ab017c11f4a538bca162c2794a51907614743be4a4f8246032a526c04d03dd292e110854f115529262c584c30a9108ce16f8297148e0c7c1198969017e290a523c23705420c7a522c34b002e15bc0fb4a4384a60a0c14385ed035528f651e881894831d24217884290b7216c41784290e7d28fe4218421107128f62108814912f28f444b8736947b1094218873c9477104c20a85eb06b528e626085cc91a3094c17a88d083d707ac0f48018946f03dc306892e946b183407c892e946716ec14640478696137c26e80190b8e011c1b983f49277094c17a890f8c120ae247ac035010922e630488b8919708cc11d8702914b16fc465466f88f611fc369865b0cde197c25b85b68e0b1dfc2a987828e070b8c03580f5056d1c0607880e7086e032a37dc74b02de1d8227dc24504e913de27b85bb09f51bbe16482e5127620b2375c99d0caa1a2c366855902e11ba63ee81df07351b9e3ad88a48dcb10ac4ab46b78776243a1aec3bb06b90d661dd835886b70eec1ad435587660d521a9c3b306a50d461d9835086ab0cb41aa4353865a0d4a1a8c32d06a1197e35b865e8d6b1adc35a46ad8d6e1ab2351c6b70d451a1635b86848cd31adc334438d8dca0e3202ec6e500b9001637280048d7f1b9435f46598df619621f1c70107c51a5638086948d1f1c0434746818e021a0233dc7010cf51b1638086c48da31c1436846df8e0a23d2329c7050ca51b7638286ee8d771c1435d46a78e0a1a9a33cc7050cf119ae381866a897b1ba425e46db8dd612f2368c6e709790f8e36d83e28ce71b7c1f1466f8dba0f8a1c6c6d107190176339805c8cd719ac02e465d8cde0172002c65d0009196632c80048cbf197c00249d9844a276246ec29911b925e600e897891fb094c47e48618bc62182365c3b70d9525ee198897a920f0efc483490d8c1a2432446c01b1119218e2f08862922f110448b49458aca2512488c503122123ce12988f291cb094c472419f803e067a0cdc01f033502e600e80b8833b007c0ce43e3865e0f8a25ec331097916261db858887a70ec41e94587876e161a245c3b509150cee195833a866f0cac19b433986560ce2018c01b006100be00d802e805b006c016435580420d521a9c02106a50d46010835087a30ec41e840bd803a02f205dc01d0175288e17a8a228d930efc36443d987720f621ebc3b907ad28c610781ac8b230efc2c84499877a12622c9c3bf0b2516561df8594892f0ef424b49a584262692517c101125928b62be8a2b896613b2514c41b1029289e2d28616944b17ac1ab84f292fb0d5c4be46718ce20172511c5e91443182431e4a1f8492091c32a4a1d8c52167c10f86270b3e045c113892992520b62454c0b304ed1b862dd84dc8913) (ReplayFast.packedGroup 6 0x31ae508878298d31ed428e876c98cf0b0c4d14279908a05bc3db427184f216a41384c6584360c2a631c5b30b4e09ca4d3c9a70c552a4e549830e98c3192c30e4c5f8ca61b5c1e84c5d85861efa62dc2c9061531660f981ef0a96059c26849f58f0627d43dc4c578c2616ac2fa84d110953156161890898a70b0c30d4c518f7208943b64c4f8efa089441f45018a02313c422850d108d313e2838519109914063bf87830a021e02080c10107e9147e28f85190a4a202228fc8470a3e2032626c55309a9312e1a180a507e931261d4861c931300a44c44c4784a2098a53ec45f08da29f2622c227043e29aa2cbc5fd08f6189c2cb849e98871aa4162490f85ca243a170c2e1056d2bf661d8afd04d131060c1888a987f013c0fb4c3d8c56081c3134c3b83021e2a61cc5c10c6d30de237846114f930d60ee81ee9867183407b82ba8def150c37b4c31801609a24ddc3290646082c03e89ba985f05bc3754c2d8276128205ec087017930ae42582cf0f992e061618b80985316bc12c4c2782d219524f3c9e7028130964808880984709142f0819304ed135e2e384d6984314542d04c1f854200fc073466f942619ba522c02517390d1e1a38a449633009c60f4915865a2c622bac5ef122915c61dd83bf09ed0e4e2b883930ae919be1da866e96af11fc5ab4a1d953e28725b7c22916dd283e56c8a0e8d370c0c34d48ad954e22b2522c0131489307e216898897fb0cac5fe4a73876a29ca5fdc5db17f52dae1db8b6a94c70ec4531485f8bc6217a5cdc01f173527be1da89ee956710bc5594a6b876a29aa5a4c5df16912c661da8b1882470a540914b31852a2cc24e3c50d138d1ae619586b8962b0cbc58a4aef90562bba548c759152103162f780c4922b10ec48a49658a02259250cc23914310dde297837697df14bc5f74af38bd22bca4a9c5ef12a5295e0108a56958715945614a498c0a2922529c4c314a530763ca839a9797182c5e54c1b8b76004c00884dc983320b41cd4c17825e03aa60ac1df057d142e1a083f488ab0f242858364881b103c2068374825b04b422a849898270b840f182be9823142c1a78b499692101a607c5bb09b130360d285ed1655302e16f8253050928660bb8a18981317bc5eb4b1988fe11ec58c4c018a5e135a598cc0116620b9a43bc34b09ba130443b4b2b8a562caa603c25303420bc41424c0597ae0a1a601c5cb082130061908323046a2eba5e7c50b0afa2f3a4b5c3cb027a129a282c505096625aa5ffc3cb06d92ff619a887297f711fc47585ad080504a6144812905092fe62fa862697ef182417a863497eb00340e64bf3923e13042378461073523465eb88d095e7068417d828483af08e401a817703ad2616579840686ef00f41a283768247094c16f8287050a06845f38237047a01ac3818123130a078a5f8c5d905a216143144bef807a05fc0eb4bed8bea285a5f5c55312112fa64d2863c97cf2ebc18f4be586ae0de25f1c2df06412f862a984b30a0213425efc55313ed2f762ec8a2c97b712cc28084ec97b304ec5e64bd782460322246c48d0c0e18da004c0eb001203ba5eac1cf00fa074a5e9c75b07352f46161828b844a0c2a141c28b05052f3e1a785db08fe13ac2d58626924b046c4924bcd805610b406e4bcb8c0618345634bc982de0924048825c978f17dc2a8861495e30f2424f44b5896a2bc25e2c0c30bde10dc4504bc38aa6186a5dec5e517792f0623d849e977f10dc1fa46b9933a1ae419b4bbd8b1e0bb431a48d38532234a08ec0f1023a03b25ddc4d309a20e8c19b4bb98d2a19725dbc1ff03f613b25dac5b310fd2ece12c85b309a52ec60b68654845b05bc1164baf82aa051c0354a0380e201cc2d1487182a221c2364c2eb0bd20c8c1908a030d912eb625884dc97072e0c30a4b1386ae2c4a5d5c07300de12925d4caf308052e9e1a784029497091412c469b85960b34335869b0c2e186c2fc8a4b04592e96122896c974708a4525c55714952e8609980da973f0d3c2044b9d8272036a5cdc18f0316195a5cbc5e10166109c1a78b969733123c20884130b86031c0948636972f09dc5cac5b5080d14fe29f80da97270b3c2ee89ca971309145c4830a9723155c4554b8f82a2026c0754b8d8b7a0fd25c5c5f90c2d2e2613981b104b12e1e1858311164a0b2c09e88aa970b088c09e8310970716ac2674b81943e09625bfc66d0cba194c5beca1f0122096a5bdca0b04b1271e2a989c6940704740908a0296f32d7c267408181020dd25bbc16f09a92dd61128b738a3205bc0dd4b7185a20b4c4554b6d8a9e2db25b7c221149622ac5b6c5f70c292dae2c0857b11552da650f825a96cf0f2428588f696cb021c05c4b638a160d3c1b546818d0202e25b0c5010bb215f44b14a2d8a0228b2596c0a103062cb24b2c5db0afa25925afc5ab0c252d762d586169407280c1434b5b879212925acca170b5613aa5abc30f0c5a23ac09a85810af617f4531849e96ab104c20b89990b9604b45024b53869e13c25a7c5fb169d2a6e2a68a9a96a315f450b862d0bf629aa5a7c5fd11552d3619a8364969702ac2094b498b6213aa5a3c4c30b992d1604f83f5001a03b25a1c5fd0c4d2d061a1891894c70f3c5314a8382de2a0a59fc4050b5a23aa59ec34d08112cee1a784ea9673197c3604b37879214942d04b358276))) (q (ReplayFast.packedGroup 6 0xf1e0598814855f1acc3e38245105220942eb85c1055e0b24172888104e6260427d882d102a02dc2fa862b0c5202d424283fd0af616dc35987c7031620a441285230fe21c641d786550cbe2e6c36682270db615641e385a2855f20a441286b30f8e175c1578523035e0eec1de82bb114a172c66682b1104220b40c9857d0bea09dc31384f10156100451445c18d661f1c12288250bae148c0d783bb00d20ef41df85c10b8616e42f98a870c1209dc41680ab083620540d484fd104215f454b840109e11ace1ca8397071e2f4c1df83bd144620a441285230f2a1acc0b3818518ae154c40e46b38d661f743ca8063055e013c1df83bd144620b44148825035e0294082815113ee152c2a9804710391ace3598cb510511ace03181af00d20c0412088290c1e0e541cb838f05862f4c3ca87af0302334a1c6c2eb0c790ad62ab861a855f0abc65e42b1877a0efc30482e50c790abe158882510520abc3d7838d0f8e091415a82c917a226043ee88150dde11a440c4571895a193215ac2af0f5e1e541c687c7048a0ac44148825056a148c38c83af077a0efc2b8861f0c1218f42f28821009e025c4e389d10326207413b818502260d2c4ec80190cb3008c0df4571905a20a42fa86131052209415a854b0aa620740c281af009e025c1a584df09ba006425f89b0871b0abc3d783bd077e288c416857105be0e322b8c829104a06bc03480630fba090462a854b0aa620743ca8185187d0e361df83bd144620b41298829191609ac1588825056a183c29181af0fe21c641d780690602054414b8323063e191c10d849b1486030c40a8571104215f450b8a97143a168408b84850aae153c1c686510d661b5416c805504062d4c1e84571904a148c2f68285031206fc0118097095a03c2158c3bd077e17442eb8c7d10590abe15a8099035e01a403182af0562054414e831f04d2060411f42b1904a1f741128570855f20a415a8099072e0e3c128860f05620abc133887b030215cc0d7806900c609046094571856a026412888250a46099c655816719aa1f1c0dd8a870571122632c867d01290ad6414873b19861ebc15a8c75088f182445442b599861ebc414873b09120ad422388a91059122641287950aa6061440e44478c3e330c3d784890ae2111a244c73b07760ef420e8c850852227463d4447835e1ebc2a58829104a154c40e8795091229e403481ab0bea208450b8a97022e15f42e88bad088e14cc64dc34b09bd2eb616487af0e76209429181af048616cc12284ed0f8e080c604828d055602ac18080d9004a326a244c39500c60e5c1c7808f17a6013c023444786be209441485f5142e2a5c08b8553103a153c2ab854b04ba05a41a28bad104a15f441485f50ba2148c3f88719075e13ac2db8915088e2c542444a79905220942a9881d0a9606bc3708c0f068214ca2b8c829104a154c40e854b0e76148c41685d1035e1fc41d78a790bda1b842f585710f8e0ccc40a8897100602cc01580d901b60db40488077048a332c16b8b9b04ed29e641488250aa6207425f84e10a9e155c291882d0bea17443f8871907760e5c1df84fd14f206242948803086200ac0df8227043e16642cd86290c4e0dac08b89ef14ad22a61de83bf14461f1c2eb824519960b2431e85e70bca20544548820856b1e5439d838f056a0e541cb8ca119b2335a650c609056a328466d81f499bb004c26e4cdb871e0e541cb8cd9809e2f4a650c829104a148c41685b90b82183c1dd8397071e152c2b7859f0afa20846518a79031214a465081be9987094465e8cc31115335e10d81ef0f29335603483970302078a669c397071e013c05181f7197215ba609c795030207c243dc251072a019c1cb829d10f6224407d818118260aea668c251053a25822b8c0690a5206a42b84a2d832628b265ec397072a0e3c5e94c09850a30241414bb9852e054418f419f9772067a414c829072a0e5c1c78cbc998b0f9405083f4947b28f42f38cc4999f16b454b44b784a2257a0b2c4b702c933361dd8069077e17240d484fc999726044b68814999302ac2044cc788d22f4a662c3bb077a107444a8a3c94430ef41df8a20998706043ca4cc1849e32c265fc6030c3932f62388bd29967093c6594cbb805e199c32e4c8387760ef42198c829973060c4c34a6194c213f265bc9a9105932d6645861698b7086c62d4cb3814232c61498262995f04f43304cad832609c2655c251052621ea654c177187d329e0bb800f03ed3296054899582f62652543c5b90b820eec1df818903262a1a651c3bb077e17042dc84fc994300ac4014c9f80f2129a1ffc3ff09dd327621b889493030eec1de83bf110209cc13a8821031202ac4c04c9b8e320ebc4944c99814e2ab2642c3bb077a10742148c84992f0a5c2f78c958186237a649cb5f09a12e6640a85e7173132462a589f6990f0ef41df8c86991f10742148a3d0e7612be0ae84ae991b05bc0de4c8b877a0efc2fa8a231059322616187dd052a2f8a643c2eb0c71321640a8c838bde225263fc5d30bae31fa478c29111e13206043827698ff20840d287c694430b245104c7d94461f1a63dc413102931e612880a904cd27c61de83bf13e131de12680ad04ed31d64fb882c98e70e541cb838f05861ebc4458bd298e3094444549818bd62602637c2190b2931b60948c0700d5) (q (ReplayFast.packedGroup 6 0x17fc2e787bf08da2a242c584c309fa09f42e64a77885e04ec51ec3e50b4e035c047847107ea1d8437d8a7694530d5c294846d14a60e6a510c5d5143711c43ae4395819a095415585d10f0e17441ca846710ae1cec51343958ba21fac41587ff0e4e03342d48843148204ec1ca8a1b102200ac06d876908e21cec188825915da0c3410e816902262dfa50dc5d10baa10d441c43958ba21fac421813b019a29042ea883912aa173c1ca88110056036c05588cb069a297442a43958ba2175441c894d06ae25542e783e507291b2636488c693e3094c17a871893a711ac3b449c78226036a4e0c18913770b2414149b588da2a224d8c16f0df611c442449ab93a61daa4ccca5b16b5264e2e383ed09b926062a584d892d3214c492c2250621018e0318c6c9237018c4dd48bb80c622ea47ec06317cd23c6031892490ef018c43b412380c6048a470c06317e523760318b309197018c5aa48bf80c62eba43dc06315c921c60318a8c8737018c1cd486f80c625a2416c06311951c0e03187028467018c11942e780c60b9a03fc06300fd20a603189b4904b018c437482180c6238240ec06311b9206603188be902b018c4cc480380c623f2171c06305c501ae031806a867f213c16187e4807b00f419f8be48fe331743e947dd82de154c26847c787ca04023d7c8d90f191e562b5879486f700dc19f83d506f51e560c2834909bd1d6e3b382c30ea51cee4c988568e33018c4e7839a8dab018c4fd839a8d5b11c41dc81df0e991a8652280db02661a8232cc5a91381146628c84d08ae70e6422f83bc895f2a9442944478fa611162388750878f16941618926877f20c42b48796877b1d9c1ddc46f08c22b1a1dcc47108be11b45e943af8b4e2eea1cbc25305110e5644a844d01890e3e1a78454845308a4575438d80e61682158c13d039708a4188417d94c6127a063c6ad058d018e031882880d305445234067852a302a031c063018e20b403487dd0daa0ef41df85cf18fe174c2eb88210f8e328c1c64063872a031c41680690fba183c36a8067072e0ef41c783bf0562288c17283c700c60a8404d81510e020eec18f8a47039615cc6074063878e031c41683bf077a288c3e3839500d21f740be87af048a0ac403184af1032111c38c83af0e7613ec13b820307760ee404780d901ae2acc03789d6877701a43ee860f0daa0e5c1c7856f0f2a08dc61f43b9818e20b42f385bd095e1b541dd83b906ee0d2c22283f4878f031c41680690fba0ac42f28821104a059c32c8be1103905f603487dd02fa1b52031c0630e76031c41680690fba0ef41df82b11446179c1e387c68d67024432f417d814e2652031c0ab095e206422380c7105a209403487dd0daa018c38c83af05420e5404d8b8f02a210dc22080e7102a200c011852107922d8c1b58821080217940be84a5103a04242a9859d0b4607fc03a886a872b12bc3078395071e11d2257c0c7105a01a43ee8643018e20b403489f10fb9111e063882d00d21f741dd841d147a190c2578c87088e2e620bec6d507760efc25f852b09e5031e30f860f018e05f4323424184a229ea063c5f5104a01a43ee86d500c61fc438c83af048220543ad881d11e21ebc06382a1052a1cec3e386b3083a10cc21a881910060f24290887b104215f447b8a97142e16842ab854f090611ec16a886b0d9a009c35e833b06d91ace3e3824507ca17441dd83bd08261044055889d04ea0b2445240c7848220542fa882500d21f7436a86b3018e17ac4108a17059221c419040c787ca0eec03383bd112a106c21b80c68d67090440a875b103a17d441280690fba0eec1de85ef19061acc44a8819086a200c1e4887b104215f450b85a10592086c19048f180d21f7436a88938536224a3adc0690fba1b543ad8ca50f5d1d6e41285f500d21f7436a875b0f8e249c6448871846e1e523adc8250a2a154c120881507ca17d403487dd0daa018c38c83af0f2a1d6c11b887111e220842be84b3142e16742cf886305ae286a478c26b0776019c1de85eb1153031c20d42418ba217d441280690fba1b542238241104221ec40e8ca5124e1ebc3ca875b046e21c4644873b0f8e02cc27d82c9064a21a4097889b103121ee36a8779897e1bbe295891e8cb31b540bc8794888f0fdc0348c8f0fb90906412857d0bea2c0440c817d88d21d6a034c17d00d219620bec2c319861eba034c6d5048216fc03482c30f5e05f463940698daa01a40be8c7884831b5422387c704820b0c3d788f10f29111e22382c30f5e1e543ad82511881111e223877904361e5444386ee8ef3246c1858a2110591bbe65386d580c61de2359c82507760efc27f850913562082223c4470cb320745e18824888f01a465c8794848301a4120881d049e018c3bc829102fa0982120cc8b124e2092034c7af196e20941df83bd14461f1c03482210452018c3f88719075e090452588790d361fc438c83af061a13ec4e5808702120abe0b0865684830efc1de8a230bae1f1a034c3010c1e0e541cb83bd071e0efc18582c90c72331c3264063904a019c0d7852310521acc3e382af0fba089403187af05460b0c5e8831110f2246c097808f105a111c510873b0bca179c41080cb0326196407340638f2a018c0d78069055e0904414860f072a0e5c1c7818119a62f4a157c795055e1ebc2e0c18118f1) (ReplayFast.packedGroup 6 0x11dc31c4a5f806603c24fec04113f928f6020806a93fb053c07849d3844a2cda46dc039001203b403f8015039911ae46d873284fb1e8c0a7880280cf124c31b403d8b9e09f401e846b0ba6175c033864313a620cc3e7848f05d60a5431b86390b8a181451e49d38bae173c13e846b00ce00f432180cd13fa123c4e9878b0ea20b9411b886893fb190c2e789fd0f91019e235827d0b9e2554033894c947b2bcc2c849fd834a0bac14a89d30506124406449d3834a0bac14a89fd0c6d1ade51387d28d4313f435b84f488d71a842358a27166200f2477c58b098613f2350c467007911ae350846b0bae1fc2235c6a1007a175c23587508d4300f435084690eb51a8601e827d0ba2033430789d30c1218fc5c786a08c3319042ff86c880a3200c07b8177047201441cd403d8c32174c13e803d0bae1f3c2e781230ec520ce2e985d5106518662eb803d04fa1864373c7510f1608dc0bb804f03de077c61b461984fa173c03340c58c3a1e2c2b28a7c80cf0694033403d818a09f42e785d30baa175c37388ef0fca1f7c3df83e5007a1f6430c87e30fc2146c2eb87bf0c1e173c3f3864d0aa60f242ce857717ed26c63028a3891df2dd4373403d87ca10d41ab852d0822294c249803d07351b9e3738a8d0fd11a862ea85d30d4123b653c88408dcf174447686e7108123b606288ef136204ec21785d7088e1744476899994f6214a476c5cf147a193440788ed05ea2662528c2f504a60a324d8c27d13620d5c2968a5314830ee41de49b18ba6255e53b884e91df17542e980c504fa0334350c5cf0f9220cc41b81a50bfe0bd412986a105751aee0d0806a8d432f5c14640c584fa173c4aa894d034a019c06285d116ea1faa062c5d110ae174442180cd14821fac09d85d5107225344aa80c51022255c42a43af88be306213ec5d1075e09f43a587870bae1dbc175876b13f628dc2378a9c8b4f173c533448d8c0a2fca1d7c6a10c1209f41d786a10b4e119424645a78c86169a350c3af0ba211a43b445a785ca23ba246c6430baa174c2e787c910660bac463848d0b160e6a28fc60311661e8a1d7cbe50c12174c2d387631362297c2d386a117ca20fc55285d7075e147c3a846a18a461f743b045a794be26c42d3883b14a21f7441f45a794be26c42e985a7108a14743ee884c8b4f26c452f8be50bae2a1c55283af0fa2147e217827d060209542e782eb0a3e211c4fa872310461fec4068659005602440e081bd031207ec54586a0875f0f9421782550b4e173c1af843506ae233c44a8a11108e27d40558477148a0ebc26886bb0ab21b5c1e9c3d3093d2a962ea8834950f26c42178a5f0a461f745438bad10112a1e29187dd0baa23544184a5f97ca297c2eb85d50ba6173c3ae8763150e1d4252fcbe50bae17542e985cf154a174c52f884d0bae17542e784bf106a0f942e682530fa1297e4d8842f098e175c2ea85d304fa297c3e7883307ca2eb44058341086a04044974a5f936210bc2638be50bae12fc5aa8a5f175a1f0a52fc42f0a46131c2ea85d30b9e299c2d288050056297a5aac4bf0baa235449185290f9223e45aa879693632f945f389b104fa175c3e982eb15672acc3d049b188e21d94291827d0b4e26c43b084d10a96228a5f3cbe50bae17542e9827d0b9e2f9c60787d3109e2a1c41b4c0f84fa19042eb85d308da117c3b18bd30ea22fce2c588c697cf175c2ea85d30b9e11c442087d3109e20dc17588d5101e214c1e483bd0b1618f421789ec97cb09f42e889550ed21e8c16f8bbb946e27ec5d7c46f07352eb601585270baa174c2d28a5f8792297c1b683550d861aec19d83a30c252a2e1298a8a8fbb169c3ee4b9988e21da2062c3e5086a0d5c22f80c496ab07a449d427d96aa09f43b8846716ea1e125aac27d16aa2e62473c25311cd2e662348752971f0bd44774b5596aa2dd61618a2696ab2d5413e846710a52d562eb85d30b5208942918aa716aa0b0c5e8831104b62bb412c810b01aa05a40df801f0406067a5aac27d0936174459886e788e21b9a598c4690ecd0e560c48b7484fb169413e83950ee2220c3c24619897e27c21cac27d0b4e18641ca87e90fc605bc28e84d115d7154c3f343958c3209f42d48395108220ec161887e92d316a443f8848872b0e5457585a5110604ec4b44aeb8bae2b9616188d90fe20bd4559c9fb077918662eb85d50ba609f41ca85cf0c322a9641e87cb150e20ba30cc5d70baa174c1ca85cf0c321f943ef87bf150f12fc533c3e513e3182454348d587ca10d462546198ba61864427833f144d18662e8813b0c32175c2ea85cf097e23541f289f1144e131c18882250f420d2c0c284af09b927c616187f111da2a1a30cc5d70baa174c1a08619109e0cfc41983e5086a0fd404789a28c33131c29484bf11f227c430c8311044a12ba4f8c4bf0a5223e446c87f10ad6158c4f846198b4a14a425f861911f109f653c827d14ce2a362388752950f094c2e64a6794ce29ee238876494cf04ec51ec4710dca1d5a514c5270a46203246ac13b100a20d41128a670622095c5ec427d872a173c13e87710efa174c2ea88d5085e04ec3c0877b07ca10d420b84110156124c514877f147a14543c1427d8ba609f453bc4710ec509f62eb8395144210d41f285cf06ae233c44a80ab092628a4508827d14ee29e6238875e84fb)))) (q (q (ReplayFast.packedGroup 6 0x1d341298a1900c50a2631f82890f7a0a640d285ed083a23643d8847f0b4f1a842d689b9072d0a2631f85a705120a640d285ed04a6018c50c87a285130a2446f48e9810e19da350c47f034a17b44758627059215dc14285c90d41237e2f681a5053210740668253072e0a1407282c906161f2410d81cd02ce096412f85af048e0924475871b0ced234e14c81a50bda011429688d303aa059c10d82590616090c4a84289853206942f680c3181e0a241648243061a096c097808f0072039a2d3c63f053206942d3873b0f46180c50c88028b4f110423885a691b30a640d285ed01860e5a377c5b507be096c12c81690ced18fe31f84410fb210dc20e87e10fd61f7c23f8af10fcd18fe20e863f0f661104377875f0efa033446c8c4f0621236642186f3100e149c38e881708e221042fa8c551542152c4f38223005201dc0e0836d02ce05bc199883b097e1372377c5ed05861bbc420463f888218fa05ccb650172022c12d4833876629ba3e4c32d17f61fca31fc63f0f921d3c3ad87dd0ed120a64d487848fbb26a43b347c98bda1bbe12986e788be11b41f5803d07351b5620e87570e961d543848759086e149c3ae847f12d6127c25083c1061204d418288eb17f618b45a78363159518fe238841d0c7e1ef43dd84370f6211fc364c93d0d6f26a4324c305094118fe23882530bda18fc42b873b08de11841f58617183217cc5a3463f84a617b42d3846f08c20fac4d48bcb168e2b1a2d3c41d058610dc407883708fe2bc4429448d91b21e221f4c76d05861e1213ec64b1165069e2b08c6080ff04d4250406785922cfa028c5ed034e0bc4146404988c211bc540403d8c022d1a004c0091066174c2eb87cf007a1d0c061894d0b9e012414c88e6809300242e988330bae1f3c01e8743018625342e787630c1229443ce880300c206aa004c5d7001201243b786e70bae002402887f10d6d00260338009007a12340d2827d05d60a5414180c300fd09f6246806704fa030c1f48c0e84fb014401e846b00a200f413e448d80ce0144024803d0b9e1cac3c28b750ee20a5c64a406780120bd401e85d500ce1cf2028c0510bae11121f4c2f500110e560618437168903162e486ee80a3002417a8051018a030c0248009181e17fc3a5876b04a627ec15d80f708e62a721bdc43b06f50316028800905ea019e2ea80490ef6069414c80090b9e303c05f882914321e5a028c00905ea00f400480490e5617fc394872d04a627ec02882ba8093019c2eb80c500921f4c3e485d70fa2148c21b83e512321f743e64049818a17540248297072a173c64a43958eba1e5c0a88232818b00f400480490bae1cc403fc2eb0e522eec39640678012012432085ff0bae019c06282970c31019e03f8009009219042ff85d7007a173c39882eb091a019c624839a80ff002402486410bfe175401e87c90e7a0a5c364404987d201241ca83e90092175c01e807f0b4d16a64e98207125501fe25f807f07d10e5621b803d0729169e21b873087d317542d387de8093012400485d70baa16a431f83e90fbe1efc3f180c302de192412c87bf0c121d6c46f87ae8c930fa402480090baa1f7c2eb87bf0186173c1f28415092611b417a86d511d1111e04b865887d318fc00485d707d22b942d2861712d10fa630783e90c7e175c2238a7b0b9e002402480c3044a11c43b0864916e515d61ab8bc487d318fc2ea883102de17542d48a21131620da1bdc0c306ae15d4294894113c2294c1f481a7092a01ac1bd839a833f007c0cf48df900622f604b80330cb3053c07446498312294231fc0490baa18fc5f387de8c7f18fc5f380488c7f17542d3c5a71442289c41b45a78586286c41b4049807a01241cac741007a175c39881af04aa0aac39980090b9e0bd41298285072a1d1228fc63f1165012601e8733035e0954155804884fb289c3a34049807a1d1401e85d70e62175439e80090b9e089429187290c120bd41298285140a06240d381bb037e01ac0b3802300921cb44fd82bb01ee0e6c1a48a2f003101fe2d380098baa174401e89550e9220e4061800904fa1e1c14c81a5181e01fc01c84ab839a0f1e0bb87a284fb17444aa803d0e92175441c80c300120f1c21b827c878f0a5c5aa81a7117909f62e8803d0e92002413e85d10baa20e44aa80c30b9e0f94255841484fb17443f58009007a1d244aa851f109621541e388570ed2180c13e451f8ba2002409788550c9617443f589250a3e1cea004c0090ba200f43a485d51072255406185cf052e237a004c5d110aa17442ea8839007a1d2421b85d10fd600f43a485d51072255406186490012174442582250cb119265f982c90ba200f43a485d510722554061864900131e1c14c80088c9317443f586490a3e1cec1454bf38ba200f43a485d5107225540618c0f0f0e10dc5f94c0f853206941414bf38ba21fac1128bf3109619662e8803d0e92175441c89550186196404780e9004626425f9c5d1007a1d242ea883917cf0f9448cc34b1231147e2e8851e8c93192c233864880cf181c0334be5881e18f25d6c607092618f25c7c34b030a13725aac159029201aa598c04101e12b3e04b8ace95e703ac07880c1007e01aa552c2cb04420c2a545c14f00d52a1e0ef8a489053069440e806b0b92163c350481d9052207253ec17f00920062533c2c90aee) (q (ReplayFast.packedGroup 6 0x30c23887bb0d9226a21b7c47118ba0394061836f088f1b244d4844690332ed4269444784a6014422387a08d93094c028848d088f013c45e806b051303d4513406781ca019c3f08c5704a60a2465887b285131d7c3cc8acb1082180c0d5880304f7053c52f41ab8c06200c2318473073600cc223827b13f5019e03381ab01361d4a13ec75b1345098e2f780c3119603b401d835a83570a24129826300ce254c13e8067813e0a2412980670356098c41441ab84a6098c0d588ad0e9d06ae072825300f606ac2108c1283570394129807b182611fc0d586c90f7506ae072825300f6304c23f896914a203340d583c7815610142d686ef0c9223aa1ddc4710e95019e144825301ca01ec03384211435019e14480e508e2094c03d875d08fe180c3a688f3078e02ac03383ba878f0f1c521407b8bde030c07680eb00f62062144c09f051126d63ad89a8852711fc202428985120a4c4a9c7e90bea1c4c3ed84e101ca03343a9836f12a31f7c35bc47f08421a021b7c0c302590a4e144829304fb1e9c3b880e509c20dbc3ef842108fe180c129878d04fa23ac16482bb13f6114c4da427d8fae1f6c2d685fb0bfa100c1a7827d0fc605bc54188c507462a3a1b7c0c306dd19661d186b886df17bc45083e506b610541fa844d06de126409080e885130a4c144865901361d3a32cc2930512196405580c30f6211fc21084050b5a23ac4a886b70f75254614984710e9d196614982890eda144412980e50cb21eec4a887b108fe10845b289a892a313842f788a107ca0d341ad841508ee267c164828d031213bc259850b0f691966149828909c203944a887b1084211c432c878892a317bc45083e506b618fe1a183f485130a2431f874a926b11fc21084a08c7f0a24149847110510b4e03c84a48513027c06682890156030c13d82d30c7e1d6c3aa87090eba11fc21086ef080918fe12983bb8d5a24d2169c29308e20b4c1dd43f3884226a441b43bb877618fa169c48d13f60b4a144c3f3051222b63ad87dc85130fcc072851105121d3432c881588421d7232cc60311e603943ae83c7082727ec1dc43c788fe138416482f3143228f4250812f01d10a2627085ef078e0bcc40a834d05121d921f9c0e5052611c40d5842118ba138409641ab89c203941f9812d03560eee4fd82d313520eea169c2c3077906ae56580cd0e4a0b4c537412d84a617bc09682d3051a06ac17843f3891a18fa1e3c60305e3094c4a841ab8356170c306806509321052169c2f305e201ac51e8658851315f42f784eb09e216ac0c48a170c4e0b2423b89b7051904b606185ef06b6254c40a84130b96019409681ab051903961f9884305120b4c21b883918ea1074428844110220d3c4d0850f053202ac0728409080e2d2424085b109de06241e3885110220d3c287882b0ffe1c9c0e681d30436215429888ad08aa15e426383a313ba0cea63ac8cd0ed131ce1ef8087080d30fe4bd882f8cee05842774807834207321f9c3f3051220f41698c3f0156030c220882f083a201c287834f169215f441f4c5781361d7a61fc8cd0ebd2e7e329869303350fce1f982d316eb0a645ba43f387e62e7c23f84370fbd2e7e1f982890fca107461f80ab01861f7c2208b9f0fb130fe1f982890fca0b4c14c841d086e1f7c22087d90a1e0d3c4e0c4030b5a16c431589c109dd0fce144841d07e6110462b80ab018630fc636cc6d0f6e1eac5cf87b098db2cfc62e8405081216b41a78883101d3176565883698af0fcc1698289083a10dc4728c3f88fe304e41b8acb0f61239646688e50f6e2b2c42748e58e9e1d6c3ae8c3f011e096c2d785b508060d3c30b880e919b0a6404d8c1311ca2334179806a919b0a6460988cd0d750fce14483f30156030c220841d08e2315423f875c98ab1d744dc840887e70fcc238847f188310dc3ae43f385a610741f98c3f853200e40738c37825e1282609c03f029e039a545c14515152fce603806a8d771aec1414bbb8b5618842764b75849e2582169ccb305a51b5612982b9129a0a12169c6d505a61fac3f08ae58fd217d438987db083a033421b87df08fe1a0661e84a1093e2a8403b813e85a71b5416987b310820b0c4d4884285a71b54144841d04d60334572870f0f5a1ef43db876d0f76144421b87b108fe24f416984410f560d3c201898908120f7c3408a8496cb19244cf4ae58daa2b943c3882987d220a2572c6d5083a0a2413580cd086e2b9439387ff10561cec42888390a221bbc2208811069e100c2038989090202e43418671043a0644185820709e12b9621b841d15ca1c6c23f896895cb1b5421b841d051211045728b3f909e0cfc4d44ae5819a29bc565c2c313512a365d581c094df294441b880f08fe0d3c5fd84030c921bba528c32d065e1fcc23f8402945f25ac250849f0c5618b409a83c10b0a2d3a36ac6d51519289e0a281048dab1b5453c4a2180de279a36acb9908e21d2c2388437051211043ae874f083a11fc4b480cd0ec61d543ab834f0daa1bbc2014a1997f626e63b1898b869e1d5a4b4c01d004210224aac22516ad254614682b9129b083c0d5428999660a224a0c1810f31237e0c087968c7f26a43d04289883a18fc14c82890fd61f8421b88d98fbe11fc0d285ed0b4d0a26144863f053206942f6825300c628643cc42898c7e0a2414c81a50bda) (ReplayFast.packedGroup 6 0x1c94424816f10ea2c742398b9285ff0b3c06680e505fe026c3ad8b8885ff0b3c1fa83330682217416787fd0e4a209c407842b0a4e2c745c9818f05fd286601e868108e21d441f2825505462c740558b44878f15f41e34a1780760062092c12501f5282e167885c88e7062c474446388c611cc0278185128a0e6a4fec1930a2213c4444834d169527860c98a2a93bb2c5c13949c189a2134c57b83a30d9525064a0812c937316bc2d9824b049a282c31484d30a722ff24dbc2510259268e1ab89e10156268a4dac20504e5268e2f5827104ea06242d789010c5211dc2bb8a60868b00ec1a249418b7e300a340c68112821d7a300c6010aca31824a0c68112821d4a4a9c1930a09250622084370d0200f420e87510e961c243ac87550eba1d5c167847f161e232e4aa88611202232c1394913826a32ba472c01d003e09c2340c03d0d021f2c3be87e1059e11c4420885d0f321ecc456c18116191a0621b841d019a22b43ed87130fbe11fc23887e90bea1a02456c437007a11c4456877b8ede1dec3c288d388fe2c12456c437115a22f4472847f059e10743e482bd12d2218449e8901104e234c13948e5813610dc3cb8181130d22f61288c3b111522b645688bd08fe239458287ba91cb22f421b841d059e091449f847f160617d43e482bd104e236e5c988d990c2234e4aa88cb831e0dbc09e84a0917b0b3c21b883710ba1ec2456c7a5113f1f4c3f889a890bb0b0c5c4449d928209a217fc96b15f2295c1b48365036e0f041878b4f093a18aa08fc11f05fd20be03b89e6857b064c2888c25195a318c15e481584a21bbc13384b102ce134a377c251113d12ae2b48cbe85a701d4169436f9606240431685fb15b60edc532427b8b6e188c27640e58a220b3c072412d830e099a072c193110232b463184ef049a240400e832d090602ec588867e8173005c1fa403d807a1da401e87eb01ca02e45ba87bd013604b41b785ed034a09ec46983591656212c23888570f4600e414c80f1029e215440185f3124d0dbe04d8b750f7a0a64428836f107228fc3778811008a27f4078811d00d604bc0d08311043612aa377c7ff0e4e0334287834f18ea02ac20385b50b620f7c12d882f04b10fb60b08676817332cc01e87bd007a1e1c05c83ed0ed11a8612382490cb10fb601e812d0ffe1c9c06686a10bda12fc096847110ae23fc30d861704b2152c2f9816704a613741f685cc825b2e6439d40b9807a1e1c0728851025a28fc41c80b900461bbc01d88108ddf00f44218511069e0dac1e08769007a210c4d08727105614443ff80cd08e2215c39d86ef134623fc2038087187e096205cc03d0ed202e401e87270f461ffc06684710e760d14350c84b0b4f05bc2b6c25904be091c1248676825b1da4061809b025902e601e884310a21444408835b08562f1441c834f13121da401e826b10861c9c41587ff01ca033404d84710e761bbc2018407090202ac05c80e90d0605140a7867103f201aa1a2c34500cf0614567403d807a2dd403343c789da16ac54b406780ce1ecc1e3844790822b2c3f043c780ce192c3cc8281997e15b4131c56508be0e6a0d5cccf0809019e01e829901ca019c0d586a10fd21e9c4da87e50bea00f4072836f0fbe11fc22341ab80ce00f407281ab04f60f1c2f68299013622b405580bf04c621744fe8bf284c7169c60941ab80ce00f40728263050220543ae847f0356011447280ab18d906ae3ae847f0e9e1d6c14c81ab015610142da825b011e30dc0784281807a039445e803901360a6407680f1050203fc45248bd807a0a6407288ad017e22f401f8bf2917b22b405f809b053203c40a78bf2915b026c14c803901d9098e01e829901ca027c13146a184f61f7c21088d8888f2a5c3f3406788e2111c03345a788fe10142d686a0888f039401e827b078f1d74210847f01ca00f414c85ed04f606942d3427b834a0a6406188db181d019e1e38471007a0394033876308fe108414c850304f60d3c3ab8447015610142d68a970ec9111e02281ab853230dc077406788e206ac03343c788e2019c2f7835d007a039445685ef10ba1d8c14c81ab08fe1d5c4dc850f04f506ae2f7875c80cf00f42238067078e1d8c14c875d04a606ac3b243c7872a00f2033c03d00ce011414c80e5013627f408e8bf280cf00f414c80e506b6019c23883c6888f00f40728471088e0e541ae88ad8ec20de6022852f068a0de21cac29907ca0e52223c03d053203941ad8067078f1d7414c825308fe217462a80ab050e0b2450c436f8532025c13142f38a1e0d3c13dccc9138106ae2be8bdb1636244a033c0c3119501263cb8791179e1e7a01eccb3007a1f843d9804915962102024c03d01ca1d7c30187991006025c0d5827a807b00f4033877100921d4a028c113080901263f287130fb6039406684710fd217d44a882530bda1c4c3ed826b018622841f28b1300a20d3420a87d908ee10ac293862b187a26244948107117a01aa01ec09f198200f41dd8828807b330403380490e9e22b43b1874d0bda094c01e83e706de03ec179841286df180c35682be80930dbc03380e508e20f1c3dd893d05921e244fd8048878f03344a983f70842294423f8969078e111a4a9cb3f0f6d0dbe033836f0ec61d3c3ae88ad0bda094c364c3e5007b00f41dc436f80ce03941b787b70f62))) (q (q (ReplayFast.packedGroup 6 0x29f63058c1494f3013c0fa434986922f4a537c001033920660b7881894cb09cc13a8199032e25e2530c423113505d60ba82a8940f281c0824a4382620b0c5214a5f897213aa517c0b3145d290e5c08b7d184d28fe0c087a0945f2e544b64a2d87ba1012515c09f14bd289e010801f09dd13162a384c4944305d44c349dd82122a842d78274822316040c789dc821f0444087890104e9286e0078944855f095c15749fd8bc227f250cc4231431018e129806293c317844f0481d8bd220724bec52d12f90f4e56f83d28e4f175439342ff80120bfa1e2c3b707890af62ed82bc883f177c20f4a1981622e82417c3b1105d0f1e2ec83c687db17641f644b5866212d2509c5df182116962d28bba93c3141c4f049538bc6254a505c03514f925f621d897c93e31764516498d80122632419c021106523ee12988fa939711045a045058bbe14124e1c5e913e127060ac8c1e89f7002427d49b98012272a4d3c5e71759239e2f488e691df179447744af898e12ba4d1c20f0351260e2d7825a92c700fc0e649618492096a4aec523037d25562cf85a107420f424a8cb1104e9250605580e8920714ac4e148db80362882465c56b0ac62a0245ec695033504c60988ad08c0318044c348ad86560cc4267489f805606fa430c1810f3d217601f80f08fff17d4314472789fa0d3420346ff865a0cc427546eb8bda257236cc17b03021daa148c7d305221e1235bc02b0a4e0702340c5510c251806051874a8ae70a4462343d38cc229ac36c83d2893b080c27644478cd21b62222cbab01b50afe0c4802303a103962b281df03e1019e2fe847b0c5500f6072803d0f7a22b43d1403d81ca1fac01e87d5057e215c39d80671096210c41587ff0e4e111420e8a3f085620441f28b40888b091412d8b251496185c30d8bc7055e17e42ac844480cf111c3c387a30ed200e41a58066855f13ec04382ae888f210c41587ff0e4e2e1442e8b250596185c30d866d0bee17e436f855710a9111636f8b8705960c1c64f866c87e70d040c3898286df00a45cd42af86160c344e5807503f60aba15fcb9901cb039415f83f3057e0dbc22343f38f660a7c050849c87db15f45ac436f94f20afe07288d906de1e9c1f687e90bea1c4c3ed80cd0d6e2b943ef87e90bea0afc3a943ed8d020dbe07288d90c0200f41f686ff113e03341b783f308890dbe161836f084220da1f6c03d0c0222f407283ed0f761e944d487bb059e1d3c04d85f50f5a1ea438783e5035e123401c8177009e246400c87b506660d0c3d5851b160611ec46d86290b66092c12688cb12061bac26743ed807a180445e80e5113e15cc066824504b626a4138872507d915ce1f282c30eb61ebc04d803902ee013c00c8343163a02ac0748a3b0ae6218245ec437117a1bfe37f87a4917b10dc20e80cd113e11141b7c2c306de20da430c12109311f2612889608c0311c43a68601077111161678245127e096c3e483ed97262c74525808707d90dbe23f82cf048a24fc3e48b93117a11144308bfb0c5a04f418484e9040a2d5c1b74215842a0ae2482c50312c5237e0b0819c91b30a7c0bd889080ff120c03f48d3827a327c18748cb8f561ed428d89b8917b0edc1da862c908308c461a40e5807a03943e587e111961ecc45e88410efa20fc2fa82cf0e3a205c06682250a46267c314830f021a16044f3890515922c32465c0e50fc21df401e87cb117a282c42048bd81ca29e23bdc0b904d1107e20f8513069e2ea2364c47f083e2bc217fc9a709f5039607282ff0ea51a0622f846d151218043c642ff81ca1c4c3ed8681019a11c43f485f512a2026c1f282ff0f4e0fd4128801704cd0bfe3f485f5057f0f943f4809b07ea185c23784610f5e184c374854b009e005c0fa42718ffa17d450941a78c06172c1f386ad024b0ae409282be81cb00f417f8271034e1dec36486ff019a039445e82cf08fe108458185af0bea1f24139893f104e236245ec8df16191bfe3dd88d30f611b263d280a104a230ec13341a7834e0eea222c42108fe0b3c58185af0b5a17ec2fe827310c2100c31684a5040a13a41e2ca630b0e1b2c37f83c50cc1069e01e8445059e09c417f80cd01ca1b2447281a701420944133816708e21d743b087590eaa11fc21088eb0a3a18b44aa85ab0bf617f44e041a78c06069c1dc46c9859e1c3c3d487ad0f6211fc21088ca84e30bfc34083e504e21db405088bd0e9509c636482ff0d0200f413848db84ea2ca44cf427190520f9413880a101722c3245ec2510172222a138c0cd01ca0b3c1f287a90f5a1eec3db85eb17ce31a44cf84770906268c20884150f560d34055842b131209c413a824d173520a63d288bd0ea12056128818111151b2617f8681007a1b243b7876d059e0f9422f846d153a20543c085eb09861bba40ac3e501420fd419988150efe23140b38b0c902b13841f280a107ea1c2c3b9877706821dd41ad842b145e11dc4a046c9807a0bfc34080cd102a0394238874f0ec617ac12886c8902b0f943d280a107ea0ccc48c87cd0a3a2c3440a81670bd623143e742ff807a0bfc414877b019a227c16780e514161ff43928827106e11fc21088da90530eec17f8445059e11c438487590eaa1d7421089550ec9111601e844481cb0b3c15e80e485ff00f412a8681143220a41f283f7113e0bfc50580cd0ffa) (ReplayFast.packedGroup 6 0xa2c085879d05021d0c24d803d0c3e0ac419f8845103e1c842318345109e202c3fc85a88b2b09e4601833f108a09e45f387b70b2a1f3c122879d0ad209640b388768b2b0a043a183710f390a4e21082928a030a5c18f821b10de02fc073896f05050dc6301823311e62d5219fc1eb04f226cc4ab41eb92ae1e74140874309362f9c3db8009067e00f428085950ec60ea424d8097183e2a244208289035a2a2c0358239007e18ec52681d107ae0dc40f547f99016213413c881f0ff21c843728617027a04d42fc85f7154a2e4430d4595867e14043f2884d04f2207c3fc87210b2a326c27f852f10160f2421586e50c2e25ac09a861b16da17e42ab8ba311561684103830a8b2b213413c8bc3108914064268be70f6e09e42ca433f909a2f9c3db860f04f20a043a18501067e16560b3817910ca211219fc2370542126c0fb833f03e20eac23a81dd15d6114c5aa892f148e28c44b182e28a0309e4443433f846e05440348097009e281a13cc2810e862f9c3db8a77067e30dc3b1879d02a2013c082828908a621bc61a83a90736077c0f7817705021d0c5f387b714ee0cfc4278c370ec605443ce804f020a114c61a83a90736158c422854b0f02140413c8c92824b0e6409285c90a9231bc2ca82b700ca24b25f9c2e513e50a065f98281093629dc3264c03987e213a5f9cbf3187e255a5f9ca771806213c3b1879d009e30542a583a908c20e6c2a18563105a21140f7816702ee1404649428185022fcc60acc0318761d8a601cbe718521eda5f9c3a917e60e6c230876297e70a046018bf31829300e5f387b718060cfa428c2df04a60ae2140c28114ee213c5f380cd187e26a43b182a510a211bc544879c8503311c42782810f39098e30e8c4904c5311e5f387b70c1e311c19f87630f3a30e4170c0ff05c1311e4268c3f0fca04ec43e8229062226a41108b8b012930fe3b1861b0a9630ee61a879c936721342a984c717ce1edc3c082790a8d03865aa80e111850de62208378887710ec4d94c3986520c8c11d82e2986f025c3b14c3588de11841cd804f16c930ce1508b08985329dc19f4c1f809e1e7260acc03109d304e04e8266982317e4309411185aa0442607c251121d2fce2a5861313ee2fcc4f98850980715943ce4bfb8b7630e25f9c5f505ca2142174c32906460ba445d4be78ec631c40c0879c95d71834305839a95130bd412989fb18660e6a533c5d30a1e0d3c53346e98272009425380790381195e37487a7102a1e3220fc5270baa064c1a7841f163e13c424085b30976318c13b8207016a195a374c78d15d61f8c0c2846f08c22a24374496181222582575c16f0a3a1fa45758c9294f303fc15b46e98dd229e2076c045086e0a64061809f01d92f6e10f82270ce1195e4c4865696130ca4190815905c502ee13b8273022602ea46fc605161106ce0d988de8357176c0d5457f8afe06442784bbb80522ed611381be951315ac2b18a88973b009c5ce4659816610a42eb851d02de25dc04882770316064c32986c306a6101c2d884d10cb2134a460c8c10811227e289889e94cf02cc5178b4914ce10225d6c8b519512ea635382c49743089c10f88aa8d0317dc3404b998c120ae41098634972b182c2e64b9388fe1022377c3e50ddd2df65be8b898e5e1cb440a872896fb1ca45be847113521d1a5bec30116f92e0660488a496fb11c42354b138bd22c4a5bac59f0b4615fc4174a5f8af2297a5b2c1df105a07ca170c8bf03ba0b82432c5530a8d1b8e2cc89368a8f30a430a448b880a100c05b8832865b189c31681fd169d025609d842f0942045c5518aaf0ce21ac4371865d0cf6199c362866d094e122c2ea854705860b7405980d701b60cb4588809504ee0f7c432836306a6064c01845478ce21ac430d8617074217dc45582dd01660cb217ec5e50a6a13e2090c79b118a1e72008c24f0bd211bc00883e508c218242a3839a8023093c44580a70bd232643048b7505fa2d940908127002204125bacc990bd21184234849705ea2d962348b648a8f151c2e64b658c6e11c432645478a8e24ea5a3c605168d1f1e21b87c696b30c1409f4b57822a13ea0adc15b16aa00f258fc5d5069e143c2774ac382de070242dc10b138d1a6e34d83011586193234dc7a10f162b0c34d885b16b2123242dc85b0e1a1e3c3c98799163e21f242dc0cd10b61c343c987970f3202cc09d8b568d372b0c2f38b59091a2d9434d879896cb10bc3cc4b598e9a296e0bd8c708d371e4c3c7870d10fa2af4164869b05a6182452d432d865a0cbc2034b5781b60c44186807105960b344364ac388d21d324f1ccbf08be2b0a1a3c04f0032278c1a34b4b869613725a2c0ab168311dc204497192e22d6a3f6c46115811156196832b0fda11543fc4b3f88de11841cd4b2997161b32327c1610c9d2c7e55e82b10d350bee2f481a105f60a3258dcac30f3d2c5e24a863c8a3316ac28c4035806a05dc00c4a2f8bc628ba589c2f50509098636c8260961f0ae437b8b1e960b0f3c2534b038aee2302578c63514022b96624861d0a820e6a109c54504261642568ca3f04d12b3e0938457092d1fce40987f2915f115c4574175988e05d41334ac98bf216da051c0a302591fce3f9871b1155076e2a9893882cb076c0b246018db2180254fca9f0bea209a547c4b509a513262db84c90c25)) (q (ReplayFast.packedGroup 6 0x1fbc1be8717076a0ecc409882b15be0d1c21f868f08ce100c20488270b6a0f7c055825d02de05a40b8425d84b20974161808f116e1f6a409c3b50762002454f8467093e0d1a378c00907620ecc2cd87390a4e0d7c20e842b084a0d1c347882b08ce2a7a347c81307ca123c51d80ab01861f1427d82c910462a9c10d82250fb6057432183248b37149c421417196720cea0abc157068e05c4400851f88562b7a0b8c59b0966206c25883b707620d0441185090b3a152c26e81850f25055e41188cf1056166c259881b097616ac2d983b7076214240ab87db107616743c981710586209c304851e82e30e1c1be825902e21a3c37886170abd055e28488cf10560edc1d8864302ae1f1417585a1043621a43ac41578a120ecc00483b709e2233c41581930f261ddc11b81570eb1233e2cd85ab076a0edc00486268b37002441185090b3520ee41d8822908710c4571483f884a2e9a41dc511076e0ec411285a08b370ecc1db84ea8ab710bc09d8aa3155e0b0c188861b0c2e129c4b185f90742166c2ad482d8622185c0fe85f90129205e2b288ce902b0f0425343af989215941d747f590ae1cec3be47e188de2f2a3e5c46f18311ece4d487688f33209431e422f80ea1a7c098822e86c30d844624347868e20fa1b0c93106c229b23afc16f0e3b0b0c4d6450782de141c3ce4347868e1ecc2e087988a33154c28c8612868f1e643af82550e3a1f841a38b3f08c2077c3058851105a013c0f981ef0a82005c3e5884305ca243c15b85bf01ea03fc31e831f054e1f1c24b47cb91da1d7c38e87e10f962f7c41d47cb8f322cfc0ef8563030a20b40f8477d8aa605bc2a343cd844e0f3238ec71d11da1e64421875f13520b0c40a87b28e3b1c743e5875f05ea1e644fd8b3e8e3b1e6438e87b3102a1d7a38ec8170fea1c741a3877d11da1d7c1618c4f0f320a2c1888aa5059a013c59f8a4311b6264441d818514ed2b3e41681ee950f079441641e783ce20b211cc239046201aa367cb5503421b3c46143478ebe0d1c3cc87e1046e1cfe0bb804f03de077c59f43478f3223b43078a870e7e1d7c04d81770072013c1a38289108208e40354a8984a60bd42f489569307260c30a42af848a0024525825b055e09d2543c79902ee2a1c41d875f11da205c3fa871d15122a861618962950f1d7c3cc8179150d2a2663887b2950f1e6453fc04f167e29de0ef856303e929d630780110d35257e14d895e90bb056442e482182b22082529c253162516261038588949b0604609407b886e01ea110c22105960c3a524c4350ff123c614a860317c60b7c4978323046a23c2518c03f01dd266e16a8581133626e2076c0ed06b62f12512c5e917ed285649d84c51385284e17182ba940f1b5c4aa4a0187561c624f9c0ab09f50c5e1508317117602fc14149e5863e0aec07a88ba937717b460549b385321baa3dbc1dd00d50abe3db82ae8f3b064c122800904ee27440898937191a07f40388cba8c7730e4584814910dd102e11e863a820304043ce840a91fb0ea42b7479d82021e740e341cf839e073402185308fdb0f942f585cc8f3b0e6458d840b8a96214c4fb8854838f11b422f8ac082031f9c17289bb0f3a04043b2854307521fb2080c6410c860b94304890f056e16fc080863d0a821d9407b89b28203243c60785cb05ca0adc429854b08ae049c56788af07522b042058101020610d40e3880d0a1e2d7c3cf886f0ac63164423440b814a0d2c00b800d072621bc1a341c7915e049c17284370816219440f89e513e6071c0d188fc93e70a9c07f831e93cb22ec10481a88f3b1f9c172860913e61e7448782b70b7e280431b479d8fce0b94304879d0fce0b944f289f31403115c4d949e585ca27cc45283a914022b020abc15713c926ee3f382530dee1d9451b89b387522b024bec483154212824b7c4350821258e5e3896111fe185c30d82590bf205b461743ed869e143c2be8a13015626ec1f644e184260ae2092c4e10249240e2708a74898b1384262421389c2084a01ec9030079255e2708b9885fb0bf401e494d968e00f2090c4e10241248e2708a7e88ab138422a47278e4e00f2375c6eb007923be606803c8dab138436a46e78dce00f2178c4e105e115d62ba803c86f70dec01e40c5818a00f2467ca8700792196477803c8ef31de401e485992fa00f2427c4e112992136595803c908b2ef401e483d944a00f2417ca490079207e529803c9017248c01e47f9919e00f20d1c1a300790d5e1ab803c8b1f163c01e458b8b1600f20d2c1a5007917962f2803c8bd717ac01e452b8a5600f2296c52d007917b62f6803c8a5314a401e459189c216420d6c4e1035913f627e803c89ef13dc01e44f589ea00f227cc4f9007913ce279803c8fcb138442c44c3898600f225fc4bf00790d76270835c8a631384298435b89c20d6a299c4e10a6517c627085f08f9f0c941918237054d0f361e685a08f6f0424186479d8c6e18e42f282128f0306ec03881bc8ec70b0c520474380562852390c16718e116a605985d712da09dc10181931065165603984a6888b04e4222443b89d209da1a2c139094d0cfe057813301ad0a061508b09064608f417142798b3e168c0858207105d00f63b1803d08d220f20f5c045018610ec4618b54807b2f9c3db884d001207ac3c085950fca1d8c13c82250622) (ReplayFast.packedGroup 6 0x1eac2fa8b0107830f1416a82d7059e11fc21085d713ee1284272849f0a7204fc1e080b3145a19aa11ac23516a90fae3d4870f00921eec1af83eb0f6a0f1416a82d708fe108421dc68113ee13942a9855907a50fae263835f00921eec1f584bf0a52324447c43eb80921eec2fa83c508fe10841fb85d706ba0fac53880b304da102421d8b0087d70f1423f84210bae0faa024c421078a01242eb89a105aa0b5c23f896907ee294424f84e500ba1bf40e385370b0e2c042d688270782122a4d0c3c5084211fc2eb82d705aa01244d04a8d91621ccc14d872a950b06241378b3d09ed29d623f8421093d26864d083cf093d268623f896907ee2944364883309162684599817d8af605f24f1c42108fe0f1416a85ad0d92122a2f8c5390b0d139624f807709410ffe23f842105a62a321f7c45915ad01261e2847f0842175c02480b304da101420482770b5a13a45804049878a11fc21085d700920fae0c98511024a09ec136c5b504da101213dc27b04ed049623f85b1024a100a13dc3ff04f504962d584e51601012613583c5059e0b2423f8421009206ac284826f078d01263c183f708fe1084024810102fe21da024c61f0be20fbc1f587450b96180c30f810108e2272c0e3812503be01221f5c3eb0e890fbe32289e30f190fae30182a105720aec2628a4f0b9a0fbc1f58c17094129c6397876d0f560de43da4901808a110407843c588fe10841fb85d711ca294442f88eb0c5a240405b85ad0bfa17ec1398403040a13a41e24a678aee13da1e2c3c5093d299609f84a085a711fc1694a59859e0aba52ac96b04b9057e1118b06829b0a542cd82e902be053445d832090d7035c43580d89487152c2a984dd0ec122460c0889093d72bf43d249bb852a06944dd49e780de1b7a4eac9dd0f45092e588895104e602b40c5865282d7195425a816b049627aa4e0c2a1007e13ec4dc80ab031227044ea81cc93bb1f2c3b449db8476012c0fb49d78ac6130466e8a768f971f2c0ef804f16ca2b3c2b1856502ce05dc425885713ae21521d7c603075e18724ecc02517691bb61228c8d13b609da328c6510dd9275e28c87868f9711843e549ad85be24bc5dc8c08919314bc46444ab895625ee322825c847b22ec11e80f5142525e65928b8507660874165830a8da7155436941cb976204c40e583b292df143c59d474380da1d0a0afc2e702be0ba24b1c48f08210e461c883990add24c62f58357089d24ae0c9851101662222494c5d1133d244e0a6815f00d523b62f3848f0c6d074602181d091b7304453148cf88ae125a3c9c5eb07ca1e4a45bc33711571af41da488d918a1792439c34f080e10241ef848110db19541d9486b80de050a02bc057165108be02b822e8a0f015c28342af80ae0aba434c05715411e7602b879c883f015c20f419f80ae067a42ec05717b5216602b8a9a9087015c5d0471780ae1c5a196c057065920fe02b8872907b015c547474380ae1d0a41dc05716e10dbe02b836e8263015c098482b80ae21b2413c057169d12d602b84b49047015c489481b80ae24a209fc057027d204e02b89e69003015c43547f380ae2ff23f7c05716dd1f1602b8b508f5b015c5cd477780ae2dfa3acc057170d1ce602b8b148dbf015c4eb467580ae19d2369c05714e1050e02b81428d9b015c56a467180ae2a12336c057156d19ae02b88aa8ca3015c328465b80ae196a330c0570dbd197602b86d289f3015c330446780ae19c222dc0570cd9017602b805c88b3015c33543b780ae29621dac0570d990ece02b865c8763015c5d1438780ae27621c2c05712f50df602b897886f7015c495417180ae22320abc06514a9016e22c845b0b9901664b3880e80af0e1c1c2837d00b6016402b8157001217442eb87ad10561f140088a9082af055c40d84f91045055e3bb8827076a0edc0ab8bf91055055e1d887ad02e220041a081570a5212fc3ac8387070a0df402d805900ae0ecc210842f0fe61ce4233883d10b20dec57f43b187620ecc3ac8387070a0df402d805900ae1074210842f0fe6331439c43b395be1d621d8c75907660ec41998341100210ac1b283411002148441144f98eee209c1db83b109f11f6e29484bf11f113e62a984f88f270d5c4b7475988d21d623bbc387070a0df402d805900ae11c454847438bc22992179c5d905e5178e0d78a748917178c2454427884e299a38bc10b16b11a6e0d7869a8e07042c4ee46f18bbe20fa289c5130e8504462ee81108d9f007c5cf410f8bba043a347c2a10d9d19362ef8ba68aff14342bf464b8a4a2eea2edc5db1725191e2168b9c88170a8442e415982b2102a0f5c29703d50ba614a82e882b701840ad449b8936191a23ac49b08e9191624d864a8933126c32643d989360f621ebc49b07ad125e24d8498868f126c24b415f82be0d1a0a5c14b068d05360a6834688bb11741a3415d82ba0d1a219c433068d10e621c83468887110c1a3449189220d1a247c48f068d12a6254834688cb11941a3446988d20d1a0a9c153068d12b62568346887f10fc1a346438c860d1a2cdc645068d10f621e83468a3f019402f870289f314542ce44678bd60d5c27c41719046148428f834702e21ddc0ab8ad90a961e4c01e881b0aa6119c413403d82f200f212ec467068d05c61af83b30762149c2cd87390de20dac1b280230012))))) (q (q (q (ReplayFast.packedGroup 6 0x6840f2814a81df039c07880ab083a06ac21f40e18a12143c40640df81c207140e482990386037c07741c583d603844dd829901da0c5c00a8177038a02ac05f88bb03aa06243cb81b50f210c5e4dd80ed06ba245a0f5c9bb01c20a6418b81eb06ba005c00a844105d2102c1ba83a507b10c5e4dd80e102fe14c2174c15d087e03c213fc1770f21071614c88c316aa039a0e1c0e10532070c01f82e70505038607081c505d1079623f83c6838b08d434741b5884a0d3c28785d3130903be01f827e81c303840da81a116aa0a640f280ef007e071413fc2e7063d07960da81a116aa0a6405f827f11760c7a0dac299062e073401f82e7036906ae23f81aa81c310fc0708299078222ec18b80bf038a07921e0c44101c20a6418f82e7007e073413f80e7001e23d41d283d685a720d441c8bdd106109ce226834683cb027c07341b58d1e0c7a02bc9990586015c3c188830b5e17d43cf81e504b221543e8816705ea06d202bc1af00ae1e7c38e816704e5015e16182550ff61c8c42389f505a6151c1d1855104b2287c02b436f88660f942f3896286d3117446484c108ca0e6a1b3c3a307420d920a5c14b00d50b4e423878318d620620f2c1e5048a0964161899883cb059c0f2879f04e729fc3b241e58f3e091412a87fb0e4629ec42982c304b20abc0b389f5059206d63b2804f08de118456081df03de0adc07a82388077027c01d80e88287079439480b30852050c06d80a304e61d3c58e84fb05ae1c2416a886b012206d4169874b048a09644c6818905921d541fb861f0bae1d941b3836f02e20ecc1b4835f0caa1d841ac81970a56213427b85bf0b72241c15c803d13490dbe0388073004e16843ab85770c4a15f42968a8486d30ecc22c86550d4a058c2688553058d050e05181e50e5202cc21482730e9e2c7427d82d70e120b544358091036a0b4c3a5824504b226343aa85d701aa050c03a80770eca0d9c2d185a10aee18942be8539080a2a141ee852d0a561d5c3b0836d066a154c063c0c70cb90d9e28a85090a421d843ab835382fe202a169c74f0e5226343aa87ad004a036c03a81c10a461d920dac2730e9e079439480a30e1202cc2148b1d09f60b5c16a886b131a1d540b381610d66095c360877705a627140128193036a1d8406d880b04ba01dc3ab876706da17d419cc61507460cea169c1e50e5202cc139874f131a058438484fb05ae1d5416a80a308522c7443582570eee059c047874b05a6036c01383530ead0b4e2eb80a303ca1ca4059842904e61d3c27d898d05ae0b543848b1d10d6023c12b875502c21acc36080910ca61a4c0ce82d30e961ddc0b380d500ee0ce44c58353887a0d4c3b0825d0ece2fac3b243538a5e136a19cc40906ce18943ab8b49087a13fc28184db0ec10b4e1698409080e18942d88b4912de140c19c42d3869e0cdc1d18909057b09743b342738b821d320f2c2730ece17d40f2874f0eaa175c1698753059e267c31482510e9a12143e4829f0e960af40508b0d12b2059c3b0851d15ee1a0430985190ab21b2a169c1e519a21d3a0f2c7090eaa028c0f2874b04e60b4c3a9875b14b10b4e0ae874d046e291c16489c105c509ce051825c83cb0b4c12287550146175c0f283c106a612fc3ab84250a4e09743b385f50c5209cc31382d70b6e0f7c1fd83fd131a0dbc3a68369066627dc3b28185148509ce139818b0b56028c0f282d307820d4c3ab84c70e12175c31487650a4e0f141e6866c878b1b442a789f684e7028c0f282d307820d4c3ab8245019a1c243aa85d704e6263416b82d5016a1d94325866d076619e4613809310e90f062eb8511032613c427688890b56100431342d385a615f43b242d381460b4c0f243498bf62bea0f2c761138a25dc04781e502ba14740d786fb048a033438487550bae10fc376818b04ba1d9c2fa83490cee02242644349989a1d920f2c25d0eb503e643785bf0b72229415c80f903ca077c1a486e085a7028c12e80a306a61d5c3b2876701461d34169816708ca11744eb8bd285a704442938425019a175c43a89f70af61c243aa85570b3206ec0e0818b005227bc169867686a712fc29488f90a9609744fb876685a70f7c05a8404814709b4210847f078a0b3c16b82d50bae028c135824515b60334138c4e514c90496092835316021b0c2fd8660824b188c2db812509c509b6051842104da0f142eb847f04d6091456d84e505aa0b5c167847f14c909b62eb8421014611fc1368bf904d6091456d804904e20f141e0848a84f70294394426d814609ac12285d708422b6c02483c505aa0b5c23f8747016611144c68405081201742d686fd1602122c27483bd0d9214dc2c340a387d60b4c02483c505ae0b3c23f842104da028c3e4843b016609ec2ed443b896e1ca2051c47f078a0b3c16b804907d60b4c13682d508420fdc2eb8a5112d22fe42458a8d0a7a0a743948251014610ec3a0453d8cae1d4a13dc5d708fe10845fc83c505a6139413d44e38a7a0d4c36283b4891711fc059844504f61022136c4210bae1fa43b38251096e257c14e87850e8e02cc222840904da16a213dc47f04da0b5416b8833024a138c274827a84c3094413042d3809211fc210848b13422f3c29083c91602168416989e29343175c5fc88528917012436487fb0e460f0442943eb80921eec3d4870f07d6) (q (ReplayFast.packedGroup 6 0x116402e86670cf62da434480d50282287c049802f000202244e989af0a7215f431184bd0b6d075604180110f1a2494037828b02162ae4291826b0f1e1c341bd8203040e06ec0b481d512c22afc0158653140d0756008878d01062ae4291828b124a01bc085826b0e1a0dec103859f0a96080c0dd816902ce074c3cd878f0e5a07543c8802f0cca194c124825b011e11041a08b0b09b90756041878d05162494037810b04d61c341bd820713a6052a0e9c1d30022020c0b7878f0e1a0c5c2b641d38022020c3c6851d02de1e3c38681d3062e2bb41ca8259086200ac35b8247143e08741178777138e0c320e9c78d0106004412a829f03a5020e04180e1853e1e82041c0e10f36020c396878d00221e3c3868868829711a43a640e181c2004414f87a10f5e26a2070c76b02fe03843b587a30c12020c3bc85e904a626c417a834b09c2288c512814b03c60b0409388af00d60294505414b80ca0bec06489a7091e0e6c236849881c31dac04187a304a6004400485c707b60f9446487970f22225c1ac834b11de13741a786f108ee101c51180ab05f6248a041c1d503121dac05f83f702961e6c1a2835d002200243cf850901061e8c2be83c709e210041bc80e081071dac0ea8189017e0fdc0a5879b068a0d7414c8253103a239c055808301c107563b5814b0f360d1405f829904a62c4c3d181d50a5e1e443cf842507d907560a5879b0ed607542dd891e83ab0a640ea4345853217b429581a503ab018c0bf8bd482971dac14c82530f1a052c3c88045068a0dd40d2852d1366316c0ea4375868a1dac0a58791008a0a643c6801104d61c3428183750f460ddc3cf8bdd0afa0e540b3816d039a086c188830b184201dc16888bd0ce10e5612c8bb30d422dea1bbc18917ba1e7a1bac76b017e0fdc1ae814b0f22011414c8253010220721a2c3170021052e008814b062f1ebc14fc4710e99052e00880090ed602fc212851b0532094c135878f0e1a0c5c2d985b5048e092432a814b0bda069414f83971626059c05587a316f610143cf848510b1052e282814b12dd0c5e00880090ed602fc212826b0f1e096c12c816702da0a7c2598505069e25bc639814a853f1dac14c82530f1a17b40d289b300c60b2401f8c650399093e3c482158e9a061c6384121808231c2008c0110f221e24127878d03521dac659872d053e059c597879e80231e2410a812103521dac396824f002209743cf860315721e343228b350c3a3124164845f0dee3072008c0110e990bc617a82f0853f222c3a6428f8b0a06441688bf10b4a18b20d4c0a90ae504863a6878d0f4208543968789049e004444587a302ce01044d4830508d2048453087968243029c1f2843503520fd41f98333024108c63cd8bc30f3d08566598788835317ac21a846101170d5c3fc8231112901060c38215083a01043c8846104a2059c3cd808b07ca10dc219872d051e1e8c14f85eb0352130c5ca429f8ba21e3c38688c512220cd423887a10bea267c314855112fa11ec2c2866b14e60d12147c3e504a212dc00886090bce0bf42e684c5181e0c5a045c0410f221e6c10a841d096e09443cb808b051e1e8c008878b05fa254c1a7876b145e0a7c39642fd88c217941ba41a988de3072045c04106b21e5c3cd82150f22059c2e383db0b7a1b640bd87a3072a146c20e85d50e1a24f42fa899f087e18a4242872d0aee00ac0de818909fa12cc462834f0b0606342db840701161fca0bdc6d902f6170c2e383590f2e1e6c3c8825100221e2c4a981a8842b061c020879104a2029c0b3879b0172171c2e183e502f61b641ac828f0f4600443c5836103530bf44d1821503510106053816700820ddc1f98b8d0f360ccc090888d0bd60a3c3d14377886a1e5c220872d00820ddc3d185e90f1602cc2f28cad0db10dde21a828f86ee1e5a020c4b70082107421e8441086a1cb43cb83a504da11fc14743a5886a1e8c1e0839588e21e82020c3a5014e1184128816707e60f143d1847108d21e84090833307ea0f940208394878b0ddc3cb88a702410e9623083150f460ddc3cb843507ca0d5c3fc88950256125c234428f8f160a3c616878c86ef11c4234893d0f410c5623082510c120ddc18a84710f42010431a89a50571010600884b705f20b94412878d00820e9439643c1802212dc2308251087a11041ca872d05ca1e341d2c5e305510e5630482bb057203d41a38be8862b0944230831506ef0f941bac46f129a307218ac60904a20c5415d82b901ea269431e827308d10c5600884b7062a0be44128041062f0aa4065c1af0db10106020814f0196238a13fc50d083108c6095849683d7154c2928bc9156a2ddc54a8c110fe5074e0e987a083af2c0c24f41d38f1212343be408d811a02cc1f141c991a2239a0e2c31f0642126c48941c3802e2fd20dac4c30a9102062208343010228aa070c0bf036a03820d5c5cb1395056e1a5817f003102fe1ca80be81db182417a825305720aec45780ec81072fbc0418376817f1d743cb815b017e08e439f415b919a1d720a5c2050d9d03be118880681db084c51140e1807209fc0708811053203b4129881c81db027c076834b0032012c3c840ed8a62075c3c840e1901a03842e982990c3e15f407688050072027c077815b0296018c2dd827f039a074c10d85310b3e0d2c4b9414b8312) (ReplayFast.packedGroup 6 0xa7405084370ef501f63cf807d0f22148413b87890e9a093c638879b02ce076a045c45f011501f603e8277018a1d3203ec1210f1a09dc03e874c862b0d0c05483f485fb115c093c127068d09de070827700221e2c122825b011e09640b3879f0c36152c2a9879b0682202c26e84df161614bc21a84410f2e1dac39680b3184509de3cf8277053e1e84008878b048a09640b3861b0a96154c3cd84bf169509de090878d04ee001c3a642778f3e0a7c3d080110f161e44117861b0aa6155c3c78b6d0c2e17e41da86bd06761c34396814b0bae143c43c8091048a09640bd897501a200ac3278276846310d4498808b8bd6022a10ac57d03c5075632981d483d70f942f582fe82f7154c28a8b8282431d3410a879b053e00443c5830102420b2416787a30c1208c4246830304a231c425b82bb02ce1b640f58937002e179417e87c7062a05ea118c29f0f420854118412180221e2c14f874d0f1e1c340908789091a0aba10ac14b00221e2c14f87a10f1e1c3410a8b250c36185c29d85f90f3e0ec42ab8758842b0a7c10a848c86ef0b2c4da437590c606641658c6286cf2be41a2c2cd04e90596122898d1372044c22d83b30d2e194c5d8816484e300bc4ae423f815e043c241811883d700443c6872d0d360aa201dc007007603ae03e80c4807700ec46a879681c70f94625403b80221e2c39687a101661e7c230846908de307401d876b02ce038c0bf879b0aa6324a071c51502fe1e6a062c789014e31c40b383f30f3611c43d086d90a321e7a03ec0110f16001c3c4843d086a1e5c13687a308e21e8463883c1049e059c2f280c50f3d00360d7800703d61cb2003c007053a1e24150876b068a026c0a880cd060200443c5847108d2118423787a1183a003407480ab00761e5c060807d045e1e4461183570f221dac00880e310ca207c4d18529072620ba071c79100221e2c3868497112a2e342f583410a0e1e6a03ec0ab00761e5c008878b09f626340c4818f032617ac305807d112a219424b407d8bd60b24008878b0a6e1e3c386834d06ae103c3c88527131201f43d189f705ae0d9c535827080fb162c31e403b80221e2c2eb842101461e8c30284fb131a0b240c4819310ca162c2f2834d118100362378461183a11a400380e3001a1e5c210803b0f220d641ba400d87ca0d1404d800d07e9001e003847102a2026c1a280eb018202ac07880110f1611a4230846f183a0ddc27d898d1236182c1648189063e22ec03e876b093608fc0c985e70b1e2f94432400782a2026c1a280eb01e20044527800686ef30c43c44007800e04121a2c151083a110421f84370f220d64230846f183a0dd411ec0110f161e5c05187a30c0a0d14172831f0f3e086c11e83c90a4216842df81d686eb0a841a2c7970c161dac008878b0f1e1c34051841f0f460b942f288650b16268c31e851f068d00ee0a884410075039e4f980e6862f0f1c23b89fc85f7049c4674041827604cc09c851b098e183c386804103d606bc3cf8553079226bc174c59d03fe2002020c13b0f1a1d34099813900221e2c386878904a231c44af816700821dac0e9818f08b61b7c35382c513510b66099847c85831a0430985590cb907ae3cd87a10e1a1dac4d581eb0f3d06ce0d9828d8d2a0eca123c5e509e508be215814a841f093464040c98b3e03242ce41b18cfe089c0d8845b017602dc13b41e38bae144444c41d58cda1b320e9c527156107064288253063a22fc10789ac818b2f843cd408381522ab2008c01101061e24556808301521e22041c08305be0042041c0830f3d022e1f28435011502261d183a106d9020e04487a3053e1e840418bdf0f35020e04487a30012004414f87a10bea0c04135878f0e1a031412980830bda17bc5f6857d152e1e5c08b8b01090a048c2ab854f0cba198435a86d705b2015410181fd09e20d3c4aa4123943a167c2ce81fd019301e44004083818a00243d18083019215f40918189161e13c427684b10b9a0f943cb834f0f220d04600884f0571048e0088083050a0a3414b874d02460f9451c819f88de1c62091c01117ae24ba064c7a3002212fc2e687ed07b61e5c0918295052e1dac3968429033e0a340558bd701921c9c03285930a8a0b020cfc4bf03122c3c1a584dd09ae059c29481bd00561e42091c4bf0fda1e5c2e683db0022002414282870dd60624055876b06960a4c58784dd09ae059c00a800b0a5206f4174879100561cb2062c0110a4614243b585ed034a0a5406282848107183430580831839022609185e901120042091c0830bd20044175860902821e840918c1d146e1d320a0c64115e1048e30482530bd200440918a3913561e6c3cf85190ed5048e1cc82530bd20bac1f281230a8a231c31e8643068e017c0938a128247094c487408982461d32041c46f0e9900463cf8011062e00443c680831572148c3c7870d124a0a2c0858089037e2b34101814115da1dda0a0c01101061e3455c8523011207040b3828b037e080c492810b03a61e6c3c7870d0e5a05043c8819f07662da43a6808f068211c422083f50f42221c4c9419f924a04f40a541418f1a020c1458ab90a4602240df8203159a2494085826b0e1a1d340a0819f102610ac4a184e913a5050609e846881131e34008800901060a2c492810b1572148c0e9878f0e1a01bc0ea86f30ce2))) (q (ReplayFast.packedGroup 6 0x9ac0d782a70e0e1cd40c985d713a20b240f184b10976001c394824110f211ac170831f03ce2e3a120c20f0ced08ae4f08741000e118c3944027835e09ac01382a913c21d041208006804f009c3a381e313c212c43a08b5f0a9608565c78006805b27843a040278c06009c016874903bf19040bec263000d00b62be8744804f064c01385cf0a22219c27889e10e82078c2d584b9005a0b242df8603114a049e15c8453073604460ef8006805b009c2e783c50e0e1cd41ce856711461d24313874505aa24543258a6a804f0f74398845f005a009c2b383a711461d243a283cd0962172425f895b0221009e22f839b08be00b426083c507ba1cc42b088a30dde009a088c2150e5500b63a083dd02221904016411187ba180c5728237005b1d243a281110059046615d82b904262434093863c82230d7c5be873302320f74088411987ba187c1e287310116009a088c73113e214541e2873100920c0439a805b896615f42ee8b6110c604841a886c70d8a1a8c42c859d0b3e0f3c115402d8a2a0f1439885dd06021cd439b83c9085600b44f8857d09662d9c09085a110c615342aa86610d3a08ac03a84a6805b0f1439885dd0e6e10ac1e485150092131c3838735005a06bc088853500b6120c38184a480b70f2402d811907061534507411987920fac1e48989044e04642d1405b87020e2c09083ed0aee2624325834d031213da016c3c50e6210ac1e4851500921c1c39a805b05ae0b545e083c9005a18940be405b878a1cc42ee842b07921454024873500ce016c0168621093d00b62ce85a110b21b14333835506d601c4016405b8e6217741e2806708560f2428a80490e6a18ac31484830af616041fd836506da0d5452b805b14050fee1e287310bba18ac033872b0e0e1cd419a86610d2632943978245137229bc33743e396fa1cca1eec3e30e660b7c1ee43ed87922f0433543eb94ae13e45a6865c83a3059c0e843e396fa1d2417a83dd8826001a173c2e706410f6e2b2800687b3164448643cd830613720c0c181000d0f2e3228cbe878b11a439443c18956001a1ddc00704f628820ffc5a303fe16721d8c5d312090146286857d07920f3c1e1812107620f1c3168627032216ac2d685fb104e13ac330805116410ec6286857d07920f3c1e1847f090619d425c8a6b122a15fa1d2c4690ec10e661618a5882330d5452b86c300520224330410f89060b5c57c810f0e0604620c1c183000d0e4e1d4839a82f305e400343798a4226ba193c15d0c860c9a028c48100a10436086810910bd0d4e4fc800686930fd41998b78865b07f406e859f0a5226fa092c47f1602048431685af0b5a049420143298aaa153429185d1079200ac1b684cd0d6e1664622822716b618b4085832c8647165c60843178bea17442c0862903fa1682169c3c90cc219ac36183550c5e0dac03881c702ad0a7e304879884ef27ec003426d885e11a43a7424f987a139422d423d90e2001a11bc609123908be0c985e11132222425d837c83cb0d3c58c85df172e02cc0cb819910e5071e2a989ae838302943a741a385ee18d42bb89e10b1d066e2728c3d07a505fe36283b282c719041508007046e265c4108328829b08dc003405b8d8a2162008c6030022058c0034011800e037c14a82df04a6180c4978c09031218644dd87e5029a2144262801105a627ec4ee81e5038d004614a82df04a6180c49788f1002217bc502805b01f5058e11b88b3052a094c16f892f0022273c18f811b01f5055e19588ab0675052e1ee85b70892193209ec4331129048623d8b4281d704d409e845a81c70eec3c240dd840e127203ec203033501060c28006807715a400340278e9209b439e4011852a070416f825313c900360d181cc800f0a7c3a681210f1a00443c585d70e1a1e84003872d01c609140a5800d098e009c16482e505c625b44dc82750f4601b405680af0bea267c314847b040a13e433985b70692139c0b186da804f00ec3c887a1001a00443c585d702961d34090878d000e1cb4386846f08c23074260834b0f3e14844b381330272009c3b5817f11c21374295854b135e2d7c5db8800804f00ec3c8822f029600443cf83c9093e11dc3a681210f1a001c3968967025e11bc2308c1d01c609540d78a5d054e0d34191831f047a126c0ab83e50bce22a2006c79f00761e440a583c90a421e8411780110f1601f4071874d02421e34003872d0e1a1e6c0068553008226bc2ce827f03fe0cfc06e80271001038e3a6846900761e4411780110f1604843c687890e9a029c4ca876b000e1cb40158ae901c604e41e584a681c71e24071812100fa1c345d4845a81c704843c6874d014e26543b580070e5a00ec3c880110f16063c39081d2807700ec12a81210f1a03ac3a6403b849e1e840a580e30f2e1084008878b014601f4090878d0e1a1e243a6879f000e1cb45d280b3131a080c13b803b0f36154c140c27f067e035c4f380d884ff095c649403b80221e2c071879702421e3412787890e9a001c39680b304fe1dac611803b101509fe3a6852f11c109de3cf85230a1214543b583530f35093e071879702421e34008878b04ba028c3d186410bfe228c624845f17e63072071c43501c508d661982350501038e071874c847f148c2be8193062d076e2eb827e81c304cc16b823e80fb01f407040c587ca) (q (ReplayFast.packedGroup 6 0x2b9a05ac60f13aa1cea050c26d0e5d02761d7800680931ca4059875c804f001c4378324804301cc0138049004210e42eb81e313fa16ac23b848f0c4e2152039c027019a064c28885d700e603ac16680e909e101ce0138049004210e411f89fd091e00be4ea87ea8043012401789e101e614440c980d1037e08940508073043e089c0de80eb004e175c37f84f11112008408980b50766309c05d87a70fb21f8c04e843f07e503460798049004e03340c985110bae0344278817f0b420d8c138844712a9034601780f30092089405d825d0fd102ee013804902ba00bc4f080f3044a028410d80eb0592064c2888325063e166c321829d10ae1eec0ed8c2308020f1a050c8370fbe0efc301859b0c3901ce0c985110bae2d4a017c0f30092009c06681930a22175c07589e103c613c444485b30042044c03980a1030a2174341802f069e20c405d808701a100be07581930a22175c444811302fe13c40108027019a01240c2821f08b2198c017418582fe167c2d0855706c60f44223827082ff089c1c640d186c616840dc800710ea10fc3d8829d1659028602480a108d21d72050c5d70a22064c07984f1004206fc10f80eb1112044c11383b3000e086c0de816700e6078c2d584b10dfe0b244f08049004e2d4c05a8401184e189c0c280a101a205fc40841858f6a212c0bfc29d064d0286221834108ba137405088ca80e714440c98027019a03cc07585d709e2222408980e90042078c25d85ab0dfe01243ef8b53016a10043138073070e06fa039c3870b3e16842ab807318bd03a601082cb044a16840df807306c603a413840f3906a144401385d703262d4c4f088470092203422e8173000e03cc5c741738b8e272a079c5630ad62b02068c7b116a61eaa044c16f0f390126024841d0112175c288819309e20d3444480ab01a2078c2d589fd08ee189c07988d70fd503ce0f185ab0bae012420e80d113fa11dc31381930a22222427880ab069a22842f389d481a3064c2888889009210840f185b30bae009c066842b09e20d4436386850176021c0758113004212c44f08089083a20c43ef8805068202843d8887502ce034441a40a1853a02840c3826481d7144443340898a22219c0c985110bae022427840e98cce0eca044c049085610841a886c7059a008416584f90a22057c03982231046012421081930a22107401380cd01e6128c23b89fd106901260c985110bae222437f81e309e2219c00e8113097601241658089016a10040748307094103a60df865517560eca044c51110ce01240f184bb0b66064c4448113003a175c27889e10dfe009c06680e90596044c00e81930a22175c075808908ce13e434186c7094e02ec1a8808706c621e418181be81d7175c182897904b6083c32a40e98596064c074830701d606ec346817281d3064c044805d09f21a4436384a706a20d8c57a40898b2a057a024c049000e061402481e3097612c4288886703262224089801d0bae13c44f086ff004e033407480d1014602d41c381bb01122b4a068c511035e03cc0fe822709f21b1c1a8835f079214cc4c0859c8113078c25c85ab0a22219c0c98889022600742eb84f113c21bfc01380cd01a202d407981fd044e06e427c817f0d8e1bd41a883c90b3a02242af417f95c20e1c090884281e72cdc2d08351079e1b1c334827081a3078c25c84bb0b6216ac2d9851110ce064c4448113003a175c27889e10dfe009c0668c270ca61a1c33f80d101762b84200838501e6112a074c00702022e3a068c5d701a207f40d8404993c201243f1851110ce064c44480ab004e06bc074817f00da1e040b38cd10f6a26ac3b0809b009e0a243db8ace81d31f8c0fc81fd16aa06fc0118761013603a44238441166e20220bfc04903c612e4288886703262224089801d0bae13c437f8027019a13e423386c70d620b6c09f80a302420d4440a866a8093278402488490a22219c16481e3097616ac0c988890226007413582cb185618240bf87b504a2185c18182bb05721d8400381bb03ba03d40b9806b0d1601b422c417f83c616ac44140498092187c4f0860f0a22219c0c981e309722224089801d004e0334423838701a32cdc0df859f0b4201cc1d082710abe1b74332404993c2078c2d585d7004e212c0248627106211dc21b89fc805b142c1ad4027804e24ac0bf842f005a064c28885d718ee222437f81e309e2219c00e84b10976079c13183510056144c0b3822f045612bc06882a9958a2ffa068c1fd015e00740688bd907dd08be0c985111112009c2eb86ff125605fc21784f118ee00740f184bb10ce079c0fe826306a2144c2d5802d098e01e4117417f804e0aa40bf802d098e064c28885d718ee222437f81e309e2219c00e85ab09760b842188b2285c3064c00e81e7164607f4057801d0a22144c03c80d107de0c1c4a74079805601d403c894f06da197c4ce86c10d1605cc12b833882ff064c28885d70dfe05fa154c2a904ba1ff4115c511004e064c0bfc9d902fe08ac44f417f8a22064c4ec85d718ee1bfc0f184f1111212ec01081e706a202bc10f817e8553097442942638ca61b0a115c21f045d00b601381930a22175c0168c770dfe078c4f0888909e2276425d871f0166079c10f837c83cf227c59140d181a2033c29f81fd06f900b64f08846804f00b411580270e5e) (ReplayFast.packedGroup 6 0x1d2c5f680d10afa29a4196881a802b00b430482e5001e005410a83c503ee1b842e4827112062c5c08c40b7805a152c117823317a611342298451025901f62e383e7042a08bc1198bd280e7183c1a08073086a01dc016807d08ea11342298451016e152c096c9f70ed20b9445282b70c7a07a4109880a816f02dc096874e816f1f6c3ae8341005a24bc3a88143016e1da43a588b90b92300203ec60f068201cc1d5807c816f0124611407d808200641b9832680e70fd4585807280ef0d043078173013e2c9c039c3e708ea08bc10a406f82ce31e202ac28f14d500b61ce802c807702a40ba402d8ea61d3c01d82c30c3600ec01683ed0ec100ee3b3825d0e9e00ec3a88767005a04c40d3820b142a191201dc7650ece00ec0d3820b12f6097403b8729085e1ca43b3805506be04c401687610a061d4c1ba806f00e604dc5824077834e082c4bd825d13960152039c7530262174c122875d016e00b43b087550e121ca40248659027605c406d406f8ece015421a863e80ab04c43a982450eae0d6c21583c900aa1d742f3806f0e5227b464e406f879204ec25340558eae10ac098802d0ec2140c3a983750966174c05b898b02960e3c52f833514aa2a4201dc02d0262023c01d8767034e082c4bd8a150ea221d40b38339077100ee098802d0ec21d4c16188790eaa097c12d8bc70b5e249c4d4807c805b00b404780550a9600ec3b3806f0e9e1d6c4c1406f815200b202ac215005a023c3a984c101521d3c6338a40805b00b44db874e805b056c3a58131005a1d6c301803b07821ab41dc8765127613043a885490aee01ca016c7090eaa1d4c098815b0e9609043a885110ba6058412c8765124a0e64085861f00aa0f944e184b101ba0dec1588433005a0dba02ac61f0e121d543a981310e9609043a882550eba015406682ab14a6213c0e44055924a042c28885d300aa0dec5ae80dc80ab042c5b6822500aa0ac403b806f05ba2dd42d08acd037e1abc35a855709ce287c39c8ac90cb909663a9815b0e962f443b2423f84ee094c30485e9047e0aec17883d9126509062e988791496064c1578c23059605a41208aed06f905863b3803b1482130410a415b8ea626dc3a7815b058609f20adc765072e1d444db874f02f21d4c0988755073209f45b6815b0e52156c1b4896116da1d54384875706b60dbc3ae861711fe186c2d585f904b2155c58f8161107d056e129881d007e012c0ad43b7879210ac1b643998ed20f043ee43978e121d4c4db874f0eaa09f41618399055e1da4164888704fa183c0bc8131042a0d2c4c985bb0b920fd42b8895684fb05e43b3803b10ed04c6202839d0e9e1d4c38e8167026209f43b0880b124109f609885150ec904c6098874b073a1d3c1e587670eb61de43b08bc30ec9082e1058cbe84f317b420541318ea6059c1ce874f035e1bec3b2822510161d5c3aa870904f2033401582ab12ba09f412b8091051624946138203026109f60c484310eaa252455480ab076e1d442f6839684f31d4c0b3839d0e9e06bc37d880b0eae12fc13c827d07820efc1dc427d873a1d3c13e876684f306bc37d870904ae08542a58765044a0a2c49289af04f1102e16b8750881302a40f344058ece0f2e12e83b907b60efc1e5440387ca2922200c2e50c12190c48986371392124413842d78bca17ac3b481430eb906de16b80c882430084371891080a3140c2e9857d17ba01440908191184223dc11381b70a9a15543e2885b0cd50ff65e4818b0cbe1b1c216802b1322250c113835514321eb21fdc49b06490fbe2fa80a308fe0fbc49e4165801210bc4be83fb00ce11ec0908207049e139402e865310361bf40b281970b0d0fee1da8a1f001210bc4be86610cde093a1f9c06708f60fbe61e881a87db154c3b2412d815208542e4812c87d70fac3f5434580221f52124c18703e102de05b8344845b07bc3c1407d82de05b425985030012289c1248a1f0ca61a7c37c869300fa0c2c1868bb700ea08b203ec58900fa13b21d3c251074d099e09c866c8423154c5bc41818302099a105c3db077103be108820b01e5001e077800687d71f2c00343dd9122001a1e8c9d7000d03e607c8006879b276c00343c794fe001a1e2ca77000d0efe40b8006875f18ec00343a7949a001a1cec5c1000d0e365678006847308e40034385950e001a01ec03d000d0dc61b8800687071f3c00343819872001a1b2c501000d05d60ba8006806b00d400343639082001a1a8ca7d000d0ce650d800681cb039400343278f2a001a183cc59000d0c0e43d800685c3291c003427190de001a132c9ff000d098e4a28006847f23cc003423b9006001a025c04b000d07b60f680068467158c00341e983d2001a027c04f000d07d60fa800683e707cc003422f8ad6001a0f8c1f1000d07de0fb8006845708ec003422382ba087e1198006840b10a406b41f985921d0c17141ef83de1d92026c04d000d07be0f78007060204045d641ef8fce015c52d87b883cf288400341e38f72077602b87e680d301a400341db80ae1ee20d8c47108be11b421b809f0816052417181b082930a84032814915e506c60358065125a0adc0f0839a830f07740034185840a081c4dc417f822e2d5a044c245001224fc044417782de2312079c1ef000d03ae0bb800681d31efc05f877081a315f401040bb8bf6)))) (q (q (ReplayFast.packedGroup 6 0x50c3ae83e5086e02e400a87610eca016c3b48bdf0ece2904105802d00260c6c072405b801e1d2c00a87610eca1bec008802d007b17fc0ef4013801e1d2c00a876112ee023c01683af007a183c0d386410ed229040a182630eba004c5df403d801e1d2c00a87610eca1bec008c5190ecd003e016800f0e52037c1508751002205341d7803d05c205745aa849b030e182448782b70b7e22bc31e803901d6085c0e6403d85920b94171831909f6126c055803c802300b4007872901be1d440b18769028606c43ae400f805a1d5400782c905ca0b7c02d87690ea2050c12281f90eba09e41f2843305fe17d415e400f801e004202dc765005a00540d780090ec2145418087550e120b2417282df05c61da43a8806d0286038405d8067048a07e44dc84fb0eba02ac05683e514921d5c1e480470aaa19ac0ca883e80231d9401680150ec20adc452818700220974200876717be1da2008c765005a005415b805b0b8a00443a88111114a06bc3b0851506021d54384842f14821a042a98c1100f227dc649861b0ed2095c19f80c914c6075a02dc02d0eca00543b088b905761da43018bdf0ecd01262bd82d280230adc0c3814d04a60a5400888b90389003e066802d001e26ec1298295002230240a681a101da0712007c02d002a01242e582b300b609740a680eb03e203cc1c8800f002603ec1fa811b095a0c9202dc02d0566053407581f101e60eb42298bd301ca11d2024c75100e216e416b82b9030e04440398a41085e1d9400a87610a2a0b5c2598863048a033401681af06021c242a9805b0ed2179c3ae804912da0a045e1405b8eca00543b08515005a0c043aa814316ce016a039c765005a00540a687610a2a12cc43181af06021c2412e89130ece02dc2a9876917da15f40db4071819a22743a8807300e21da40a1875d07ca10cc457841480e300b4321895700e101ce3a88765005a00543b08515085e01cc3b4860902821d9c2a9807900fa0cfc13f861a80fb1d9401680150ec218240a087670aa606bc28a83010e1203242bb88af0c7901e60c2859f03f607f44dc4073819a22743a88765005a00540d787610a2a0c04384861f0286038417d875d07ca106c20a834d086a2d843ab83c91632011c2a986e70ecd011e4cd88010b4500f621f82a1146100560b0876500e600b401e801505be011c11f890a807b01e400ac02d029a05e403e803d002a02a42a581f1030e244c3d980b78c86272203cc75100e600f400a802d0e9603443b4864300f202a203ec073007a005401680a90a96184405b804700f205e40a68893186607c40c3891313920e0c3b482c917d901e63a8854b0a1200b43a58193004203442bb85990ed208dc0dd860905ca23b42dd816700fa14cc26c4047816e02a42a58073007a0054307802d15120b7c08682770082011c0fb8271146a01e205bc0a90a9601cc01e80150c1e00b4321876917da2a5c1648477016e1d440868041005a190c3b48477016e1d441298277008e07dc0fa8271063603e44278128808f00b41118047005904360bc814d052a07c40c381c4816f00b413580d102861d2c3ae8179029a0f9421981f1030e244c170836906b628ec09e889d114902a60398509007a005401683010e1202a432187690bea2fb42be8a970b3e045c0fe812301a20322054c0a913ee1da2054c0730a1200f400a802d0c120b944768a890eba1d4403e87571316109c394815d05c22d7c4a5874a80fb1d443ae802d068210f403e83f5011e02a404f83830e520124097820480e701cc3b485f5097e221410a407988ca2f4a039c279007a005401680718c8618244228400807b00b400485d70e9e020c3a84015898e00543ab80730e9600f40388778807b00543ab803d0eca14842a583c90b3a15dc1bc8041005a0f441178bd3182201cc3a5842b098e0c0438482e5134e1d741ac80790a5612fc1234079879216740ff8579071e2d8c50181571002283440a403d805a01cc3a5814d008200543ab860f098e00f40fb81f1042601c430482e5075611d42268c1b0c7901c63b283c90a1e10ac3aa87090ed217d447b8323152e15f418b8ae10a9e168453583b500e21af419d83b680e7010403c807318f21d3a03cc0150eae149c0d78041005a0f4421587550e12152c117876517a60f242ce857700f22d9c3b482e5047e269c3a8841f0eb901e63b2854b002a1d5c1bc82270a4e0f240ff8041005a0f441178bd30c1a0f9c21583010eaa1c2413c84bf0c36173412182530ea201e4394802b14ba1b345748a5707de0e1a03cc42b005a0c0438480cd123210dc3ae86e50e2e043409f4073808200543ab802d00e601e43a88297043e0ebc5aa831d049101e621587550e1208541a5809f097e2c2c20f8c4080e7010400a87570e5201e43a88073012202b44a440798e5200ac01683d10a4e06bc03c8189037e086c0fb8047801e011a03cc253005a0b7c1e881af00f2011e12982df079a280402340798e52023c4a48215015628ca03bc11501b501ce01585270856131c01683010eaa1c245748073184e05a43578077037e26e44c681fd05b60df42fa807880ef064c3d684bf055101ce3aa86b703a61eb41138764802b01cc04780b70fb60d0403b8729085e00543b485f512fa010405b87db00ee1ca42178341005a0c0438484dd09be12c427f852f0eca) (q (ReplayFast.packedGroup 6 0x4de30380128263181400941238bce004a08fc5e90025046e2ff8012823325f4127410f8bba043a08ac8e50495043621282f281df23944a840b18bbe02c206ec5df12dd0326217833e816f14841db4097865622da04ac517038d020601b80808117002c145406d8c16046201ac04b0069019626080dc80c307bc635405f8016292a014c02902bd016608882b68083010410a405780ae01cc00580b710fa0b2409d8abf00be0164180800f00c211c424c878502f212843728477101e2fec464405f816e002c08a8073027621f45c58abd155e07f402b822916da0ad441d809480b3003c2348059001e002c09d83110436118402f80eb0efe2afc423405f809e03cc0fb85430725016602c80730276002c188830d03fa0b2401e810d0ffa1c9430f805f059a046c02b4059801e0164086846900c3004c005813b061a0b24167803d00bf2acc3e94059807a21245658012808308bc119839a801700f43b1800f00b2018416187250ffa002412a811106a20d4c07a82c9009e03e41f48853044a002c036805f0fa6048c00980c9008211a418788491526019c09a85810da62daa02fc00f0586013c088805900c20d4407a80f90016053c04b803306a60b2413587d304aa0c0415180e68017095400783010586044402c806106a203d402780f907d2214c11283530592182c04b806b047603bc00582a3061e04bc3804059801e0c0416180a5009e1f841de811100b2019402f80f511f60adc0828825023d016618082c3077a044429b846b00b220dc0078469084604ec02787250ffa095407c83e910a6010442484a714c2128400984790902048c531808b0fa504b608880f280b30c04161846b001e11a409d83e510a604b46258058825b10d4372880e82530184007401d803a007c4c68710824b1824009412385ea09da08dc22912c20dec0e58a4a823304440da4117873e0e8426a411580e604343fb82c3027610bc0078057124a1dcc470852f08aa14aa086c30104aa314c2a981e281f700244f440f78036007c0de40e58b8a25fa06ec2330429032651484ff0a22148c50880c9097e040447c40c98a3a148c42385110a4628a4180880b0306078a04dc461001d01a63d580b70e6e03243e180dd0eea0a84007815100d20b24171809b005d037606487c3048a02dc39b85f50012107406e82c9110213ec4cf81eb07f2201206ec00f00c20d4c0cf40c9816e1cdc64b88050842088a05bc42f00e502d607b800e80c3025c027828900c201ac064800b016e0414159825101f2094c2e58469139611bc38083d705460e140424061809e025c05b810508a62ebc05b8097009e041415980b507b6018205ac5c50b9203942a4406184a6094404b804f051202dc08280c9002e018400582b301f20ab40f680b508d1034600485dd0f4902d61fd80fa80c301842df80b5022a1f1c13940c9809e025c05b810508a60acc128828901f2094c2e585bf0b9207d4079838d0a960ea41cd82630466150408680610412034423480c909320372064c9cb002603b4064853518a60b3c27a89d10f09045603080b509520372068c06104a216fc3dd89f7002602d406e80d1095104360278097016e0414159838d051203e4128825300d600cc07dc2a30e0103e611c80eb01e5039610681f281a3094412985c50b7e1db43d287b50932068a05bc0b7167d03060048aba816f2a2c05b804f017502de0a880c1151607842e285c9016e15240a9812f0466034206ec82511bd03462a5804f04a60944064849901da034462887b501ca0c42068c0ed01a2039406e40ed8a7a1dc2072c2510b8a16fc0ed83e9044a068c18782cf002503763f182c31091034606887e3108e24943bf40d1938a08b43c287710a2a05ec49c83110996086c18340c98f4a1f443e987f10f9a1df43b740c1951607842e285c9016e0f6c2a440bb81d60d8a05bca8b03c2086453c40b58b1a0a7a058c34f130902a6004817f0e062d6a053c0dd022e032204ec09b001d022e112818f16e5004e009807280fb05c406c401390aa003c01e885700260faa026c169031621d456e898c804f0b240608026805f00fc0734013873a1ef405a801317160ac45528b2516da0ad45774013801e01f43a4809b073a1ef400988570faa00bc3c38299016a185c2f9823b029e013451583f1006901f61ce87bd00fa1fac009885700e602d4017813b10fa08b4114882c80fb004c039802f0faa1e1c24d88dd001d004e009802f068a1e1a039c469001d00be017884b001e010602083c6805f00bc42a839d0f7a0c0400784710fe9016e1818c04807b11c4007402d814e003a00ac00f18e2059c28c401392f60272008c301054222c43b6400f801e0e743a7400f805a004c3b3825d007a1da430f805b0e52005400786fb0e961d843b285150eaa1c24217805100221d7411887570a6a074c52e83c9065206241a68a670b3900463848755001e1d2c3b280150ec2016c394842f00a21bec004851507fe00442d685fd128e0a4c2aa832901622dac0924011802600443a888eb059201c613b8a4080b700b4009876700220dc43a84013802a003c37d874b0ec214643b24011802a1d843b2800f0df61d2c0088013005a00f4394800f0e9600543b087650df604843aa87090ed2050c3ae825d01161d5c1fe81d28027003c3a580150ec225dc047805b0ed2) (ReplayFast.packedGroup 6 0x1c3c60880950dca04d418482b50fdd01d6019807503dd04fe04d839a82172dec13f8a088213013c0fb407580e6005c3f4803300ea1c4c0d78109012f154c6088515085e2de4340809702d20f0c09c813305d2168a084c073002e154c28a87d70e26039e1e481ff0792154c6088515085e129c5bc8681027204cc0de4075835e1ccc03a80cb013101d60f787e909321e9c2a981af0e66039c28a8713006a1f641bc83c90dca167403a85770212022c3df4109848a01e409f810b021209d201ac09d08820d242e580bb068600d2075c04f01d6070c00c40b5809e285a058c143139900ce01e803301621dc402b86010ed902c605880330fd2015c1ce87ba816300cc07680730082005c058842f027603341558163023e010402b80cd024a02ec0d8815b028606dc05582bb01b602d45eb802300560e6c3d583d5067a10343c9416380ae1e940b1855303b5058e21780570f52147409d8ab502c605a660884a70d0207245bc4163885e04ec557805700562f3406d80ad091100ce019860101da01cc0198785002e1cac1f48163029f04940a18253139a053a0b1c76d0ede0a8c3b9870b028a1dd430b842b01d2186c2fc85f705960b342ac896b0cd5051604e84410356051459880ba829f050c13b81a3153900ce0768033073a1ff43928017039a1eea058c02d030100ce1ce80ed002e00cc00b875f04a6050c09281b70576068c05a8a8080670a8c01980b10e5d00ce0948145013a04b405d80330e0105160a780ba80c3005c28a8060826f04f4098817302f1040e0ab819a81ff0a5c0cb40fd835200ea07cc00b178503a600582ae817704b405d40e78baa175c0744099813222c413440bb813e01aa058c00b02de015c39a87070ad9022e09281b480b305bc28c403f823e094c0a1815b050a02ac0c480b0805f094c0d34021859200bc0e24017873a1ed400b800b007a21244d48017073a1ed402b87410042053c0a2806b02d203fa010c84700b2005c1ce83a501361ed402b8741013a068c1cd81b70f9a0444180803d093200fc15b80bb02ea1dfc2bb802102e500fe1ce87b500ae1d04164816302d2022c073806b007e1dfa02cc09b03460e6c0db8017073a026c0d183010546016405dc39b02220adc07a810301f101663e6839d0f6a002c3fb871f05920aba00bc059002e0e9401e819480b31f8c02c8155028e01ac1388151007a0e74171818706420adc07e81f301760a9c13b82650add016600b87e3007a21241c0805905c60c4c04d81a30736012c0888c9103e5005e3f181d3002e0c640e54017814a1f8c0d18137074a0e740ab809b0736044413b804f056e0ae407a85bf0b9609c407c831f03e603cc1538541002e004c1fa8437068d074e3f1815700b2072e0aa814700d603fe0c380ff056d01663f183250136068c138839b01ea01620e3c14d052a0c7a0cfc5f508f604320cdc251013e04b4138806b02aa0c920bac12502ea05e409182fc832f08f40a3815504e20b9a0c9c15500d5056e08f8143050d04b609281630259027e0928169013d01b60b9806c825b03d415d410d92fa066a02ec97d07ca228420a84770c4e30f4272805d07a61bf41af835b0be103962ea85d7017e1f4a06ec78501ca1d1c02b80dc81cb174c1af835b0856131c031878505921ff439280cd025a14141a78189076215dc07287d304de065c0868409080e1eec1ef867710f1039608f829901ca0a0c5a28012825b018c41b81230f0a02fc3e984090f76327402f815b02ce08e408ac04f025a2902086c00b01bb10243dd40b7816602ac3fe826f03260454361883708060d544c4880e8083094401e805704da1c3c3d48301048617243dd82530f4a03040f1809b034601cc1b38041073604ec3da85370442129c2a988da810b00ac05b407182a601c201bc03707aa021204fc1870571020612981a11702301a031c1c7033e1c943fe88490f76002c02b8747039629643e981d70f0a02fc14c83f700c6074c259835d0102043431280dc81030a64392880f072a11040228167000e027c08e808100d5018e3dd80570e8e002c39287fd039629643e981d70f0a0a6405f85d1061a0c2c097807500c612cc5db81df101e078604f890083bf259408684871055075e02b81cd8016169a031c5ed00160c2c10d805705320694031803f039a059c2b641d385920b3c3e982531365072e180851503c507261cf8096838f071c0cfc3010416067c12e41c7838e28fc58641c7838e1d1c039842f0276226c4078837086a0f9418a41c7805a10243c283a70e8e0c045558167165e214a0dac11f036907160b0815f00d504de09b8131073506fe0ab81788257100c0958792837b0cd433541b7828609da0dac14302f105ee2bb847702f5060e20b812b8256060a0d8c1430da9069e0a189b2820b053c035400f820a003a0a2c145001d051e0a3800e809f013c00740a5814a003a0aac155001d053e0a7800e82a3054400740998132003a0d1c46f001d03fe07f800e8207040c00740f581ea003a07ec0fd001d067e30f8644832b187c24d41838c3e125a009c63d002505ee319801282f318d400941758c72004a0b9c58b002505a617b801282c70be4009416185de004a0afc2ed00250576249801282b71254009415785ca004a0a9c2eb0025052e318801282870bd400941418c82004a09ec5e50025))) (q (q (ReplayFast.packedGroup 6 0x154c2fa84b30afa2fb40538a968067005c2a9803193ee0012017c9a90009009612280050bea005c2e884b30b6e27dc3408559033e04341da8915011a0ec431282748047113c0c18410803300142fd80c6802b020401a401398ee02b40ce86470519003e2e88245009a0752004c09b0255001e16a8170800b001c00b800500120054004802d10c2261a003c0070012098414d86008017002c652872a80171b6400c400980e60014004800b019a02843d4870f002e001c3dc8553001e30440098085012a0cd401186811085008e1e485150aa6008c649401380261eac0928253016206dc05d8a810456012c0aa8036804704cc2d184a5037201da009c7b90a2a154c55a81af019a0a9c3d280c10a2a1ea438783010046086c11582710b3e168c05d8107079e090c3668207005d003e00b8073000e001400580090f7214542a987a90e1e0c0407380968013002c00b8005000e01cc0078061001205bc5e4851902de1fec011821b04e200c40dd8ac3020e1f4401287ac80130334004811f02a60494129892f0176055402d4009885e08b42a988ad008605b4011801d00120c0410d814d04e2167c3b78107030a00fa007c0050016005c0198059000e004c003800f052a053a007c017000a002c00380330086059c066860f054e0534007804b03ee03cc08888fc8087154c28a810a801f005c00285530a2a042c0b3800f00d6013c1b1400f81ea013c007403f805e04e4582402f86fa00ba019c0cd045a06bc153812504a602c40db81a3158100c611582530175003e052800e801700140038017001600c439787b90a3a0c04019403182de00c428c8744806305bc28c81510602087c01840338a32059c2a98c110f521a045e1821106660b1404e86a90cb60cd405a87aa80631f4401081a3020201b404d8ac0804305bc28e805e801700140038073002e002c010872b029a008e0ab8013063d0086116855302a208b40108157028a0c7c3ba821b06f100860a882e103c207140d183d700960562005c005000e005c030800b0e56053413d812502ae08b42a98013034600846498167009e003c15980f28043049c15d401382ae072a005c005000e005c1508151034608b4382800b0636026c5af8a9d0222013c183400b82ae0c9410d822b0b3e02ec2bb85bf0065001600380050016004c0168ad08027040c18d8a3f0229002e00381410205001600b8045000e0084005800500e21f4a002c7bb0e8e2f2428e87fd0e4a0c044e2804d0009002e02280210e8e01cc21780070f0a053400587d302a60a540e3812f028e055403586bb034202ac06b80db011e008c075400b802e01143dd807300421d1c0308853001600c439287fd079200fc21780090086263427d86470312080c16486e50e4a04cc06a8a4109f20dac0098a9880870f2421780cf094d00fe2178875019200fc06c898d09f6191c10181b2807f05b405980ad0ca61b0c253835501a60daa018c785101e14b401f8088801701143dd801700421d1c039842f0012001c03088530f0a05343fe8725060212cc431800b06be0794298883707ca00c40b3816d0086095c043864701161ddc0bf8b5a8087010c09c837d01b20afc4c6403182460d7c1ad83c9096610bc004886310ea00c404584a6806302ac0678970801712cc217800910c601f40b6800b0122194c3328087011601d406d80530061022e09c8133005d021e05780cf00e9002e217804302720df4005407d949624444628555058e0cdc35f86aa80eb10bc0b6804304ae2c143bb404381ae2c141be4021800e01143dd801702a2027401087850a3a010c3e9815306c9010e02280070f7602740108785002e010c429816f0a3a03343fe872500e621d409080750a6a01f40438089931a0624520813d098605cc27a408784de021c08981bb0126217433e407d937211cc27d4075813a00843c2800902de214c090851d10ea05440d187fd0e4a1104376807d0312062c03a8837084202245208013827a04c4261817309fa004c1a68b40811303344744075827a1e4c1ab814b02ba13f42618ac68087005c02287bb000e0274010878500ea010c09b8a4080fb0b240b0815f09f628f44a0407581fe1f4c0b7851d019a017e1b080888043054406f82a105c200843e94045800e050408d817c8087055c003403f815602cc2018836801b10dc05c8039029203c445d800d16a900d60a38192806704940df402f8dbe03bc22d401986020262005c42f019201f2003c03d000e002c03a80570f7600cc0d7801905220f7200cc007019a01d400580570f760104135803a801700cc0f7807500e6005c003813b0082015c06680330aa610bc28a849901fa049409680bb013e08e400c811f011606dc00585910f56324c0d2852d03a10066066803300e6005c152801917c206b40b381ce803314542178553027a002c3d58c930a5a010c447400b87922d6c0bd859c800f01d40198073002e00d40f7874700321f4c05f84210532145439288d9013a1eec005802f007e203c1ca8441008a24040b3811d000e041201fc03f0fa500663a380e50ffa1c940d788d9013a1eec005805f10f203a45528b250562059c0b683b30cee1a54107819d009e00e406e80190686203a01ac03303de01d40398033002e00d407c83bb0e5d00d607c85150aa604d446c80350f5504d62a988d90f52) (ReplayFast.packedGroup 6 0xc3eb80630bea330446c800b0ee5001e002800100061f5c198832b002e2df402b80410f5200b401d81a915561dcc0b3851d09a5000e01e8009002e001c00080030aa60772003c0010006003c1358073000a174400b8011002a12cc2818007001a0f8c04e8cc10252006421087b10bde030c5e28013069a0b244c784ee803301cc00285d1002e140c2598a27005e0a3c2ac85510aa617d400c896b00aa1924494401980e6001403f80170a0617442598a2707a6043448a88d30c4a0ec200ac0110002000c00b85590aa2154c00285f5001e09ac03985d10bda001c00683e319661c3c0178013060a00543d884370aea030c3d5842b00b9005603989350009004e00285f500e623ac49487b108ee0f9421b89bc801b0014039842f02762abc53084a108f60034168821d1669003e01e8009002e003c28184b30002000c00285d10aa21564003853d144e075c4148005051e01cc00b82cf14da30945358029122900460008003002e154c2a580ed0f4e22d40658108801f0014000800313ee0004007853d0006005c3af8829002e15642a88553000a174403982cf11ca1ffc03386cb076a0ddc100824d02d5003e0038009800200c400140078002000c00b85530459000e00280630fd1000601e80010656005c3fe800901061ea4001800702ee1dca003c00901be001a001c0010ffa002404187a9002e0e241bf832b00061c544dd87730a3a05bc41e4009800a17d4000800b00121dca005c7c1000a174400b838906fe0cc419580030e2a0cbc28e85b7048a20f403787a880131f0400285d106620cbc2db82450f52079c01681c0800300f4000800b060201cc00280170ba210bc004872501061eec007851d02de1ba40088051150623141d18013071617f423d855d0dba0462009c017150612cc5e48073000a004c4be86510b0613b40c8818d10d900460398017001e147400580090002020c3dd842f000a05bc37487250ba209ac1808015002217f416c83f2802b005c28e8073085e001408b849f14ea11dc41b8793101e00ac19a836c8023005c007800b0012000404187bb02de0c0400980110a6e0ef2009c0170b5e006443f40118cc201cc00b851d085e001437487250ba225f408c866b08ee11fc57b88370c521e4c0fe86b7101d003e0058009000203340038784801b005c00285d100e617d43098559085e25f434082c10cd61a1452280bd14d10026005801700020c0401b851d001205bc5e480f70086004a004c083001601cc21783010e1e0112003c29505be00540e34001801601cc00280170ba210bc00087250fa60e743dd80070a3a05bc5e4800f148a02dc3c04007802e00043c2814d000e12cc281804f060e04445204007801600043e98785029a0e743dd800500e6005c07080a3106e1c94180804f148200244298111101e14541e486e503e604e42a580468003003400080070e16329438740078602002c006800100e610bc022400180160c0400e800100661f42000c001006a091400285f5002e174403984b30b6e10bc01280e113ee1a040098559015a31dc1f08647033219aa000c007000a01cc07085d100220004009c017000a01cc2fa89f70d0215640b2400180e6001400080ad00260b5427d4011802e001403985f5085e17444fb86810ab205940cf8091015a198406b826709f5001e00b800500e6038405185f5085e174428a8553124e0c8c57080270086095c0b68006801b0c04005800d007e01cc217872300890036002800b002e01cc28e842f02de2f2400e80430fa21ba4007400780e610bc002800d015a035c27d80d90272001a006c017096a1ae4267400b803600f4006830100161c1c3a38011006a1d12008c00b001a1d1c0248b888017003400285d900e6054404e80210016007c0518011004609143c2883705420b8421b82c913bd004604e81510eda00443d88437007203c200fc073003e0012011c301003a00d41164021801a005c01187d319a200843dd4023801a005c2818073000a176425980490096028c5138a6d069a0e9c04e8073000a1ec421b83e500b2008c2158b8d06861eaa024c01702de244401085530fa10036006801b85be09dc026400d807a006c005800d003a1c3a006c0050036002c068800d0e8e1cc4397800500e6028c39e801700121cdc28d842b0e8a009e00285f500e6005c2a983c9064601e457080a900921672004c07300120012006c005003601cc006801f803e1dba006c09d00e60014051803701c620dc15083e50019007e0ca8234803701cc00280170a3a009c00d801f0e221c1c64680a30e1e031438d4027804e1d1c0198744809b068c09f402780a6005c28e8073000a17441808151004e1f4c41b8cd1013a10dc1f285eb00121eec40782450856008c43f86ed021e0d34163818f1312119c354402780a6005c002804d00e600140138059085633443d580090f6101661808045800a17d403985d1002e185c4fb8681058a156435486a7008a196a01fc017000a17d428e8553124e2b8455a8c11007d009e039800504aa00cc013842b00d2002441a40278066054400285f5002e27dc340855900e600142e88835032a10dc2f581eb004e0172029c01700e6001405187d3009b2f7c3e8404b8f4a0a744f5404588f6046201fcc43000a005c34c81d90cb500de019822c806b005c00285d10a2a)) (q (ReplayFast.packedGroup 1 0xe6c0328073000a005c00085d100060cbc19887d700c6001c04e80090f521d7c07d8773048609143e08299017e01ec2108a5080130004003809d000a) (ReplayFast.packedGroup 0 0x1a30136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313593 : (runProg 6 (evenMask 217) (s2313593,get4 s2313593 0) p2313593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h28 h58 h60 h64 h66 h93 h94 h106 h110 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313593 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4103,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1145 7),Z2188,(R u121 Z3136 121)⟩,⟨(R u71 Z369 71),Z1386,Z2389,Z3425⟩,⟨(R u110 Z685 110),Z1606,Z2648,Z3854⟩,⟨(R u66 Z907 66),(R u37 Z1875 37),Z2815,Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4123,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,(R u60 Z2229 60),Z3225⟩,⟨(R u106 Z482 106),Z1437,(R (R (R Z2458 u46 46) u64 64) u176 176),Z3550⟩,⟨(R u71 Z740 71),(R Z1654 u94 94),(R u60 Z2664 60),Z3929⟩,⟨Z948,(R u37 Z1908 37),(R (R Z2884 u64 64) u184 184),(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z185,Z4151,Z185,Z185⟩,(R Z1233 u120 120),(R u106 Z2264 106),Z3294⟩,⟨Z526,(R u93 Z1499 93),(R u121 Z2519 121),Z3641⟩,⟨(R Z780 u14 14),(R u106 Z1752 106),(R u101 Z2729 101),Z3954⟩,⟨(R (R Z996 u28 28) u148 148),Z2022,(R u121 Z2939 121),Z4036⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1336 u94 94) u122 122),(R u110 (R u106 Z2362 106) 110),Z3328⟩,⟨Z579,(R u93 Z1581 93),Z2594,Z3752⟩,⟨(R u1 Z814 1),Z1822,Z2784,(R Z3974 u14 14)⟩,⟨(R u93 Z1064 93),(R u57 Z2083 57),(R u57 Z3014 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4108,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u71 Z1161 71),(R Z2195 u171 171),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u1 Z396 1),Z1391,Z2404,Z3469⟩,⟨(R u7 Z710 7),Z1620,(R u60 Z2652 60),(R Z3897 u14 14)⟩,⟨Z917,(R u37 Z1882 37),Z2830,(R Z3999 u22 22)⟩⟩,⟨⟨⟨Z160,Z4129,Z160,Z160⟩,Z1202,(R u60 Z2233 60),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u106 (R u66 Z486 66) 106),(R Z1445 u124 124),(R u110 Z2464 110),Z3602⟩,⟨(R u71 Z748 71),(R Z1658 u94 94),Z2676,(R Z3939 u14 14)⟩,⟨(R (R Z964 u67 67) u81 81),(R u110 (R u101 Z1939 101) 110),(R u57 Z2922 57),Z4020⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4156,(R u66 Z284 66),(R u66 Z284 66)⟩,(R u57 Z1245 57),(R u37 Z2290 37),(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R Z541 u67 67) u73 73),Z1553,Z2547,Z3661⟩,⟨Z790,(R u66 Z1757 66),Z2748,Z3959⟩,⟨Z1008,Z2028,(R u121 Z2943 121),Z4042⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1340 u94 94) u122 122),(R u110 (R u106 Z2368 106) 110),Z3359⟩,⟨Z594,Z1585,Z2613,Z3773⟩,⟨Z866,(R Z1842 u164 164),Z2797,(R Z3979 u14 14)⟩,⟨Z1109,(R u121 Z2102 121),(R u121 Z3038 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4113,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u71 Z1169 71),Z2217,Z3167⟩,⟨Z443,Z1422,Z2418,Z3495⟩,⟨(R u7 Z720 7),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2656 60),Z3905⟩,⟨Z924,(R u101 Z1891 101),(R Z2855 u120 120),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4141,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1209,(R u60 Z2243 60),Z3245⟩,⟨Z500,(R u93 Z1489 93),Z2488,Z3610⟩,⟨Z764,(R u37 (R u1 Z1678 1) 37),(R (R Z2694 u120 120) u124 124),Z3943⟩,⟨Z971,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57),Z4026⟩⟩,⟨⟨⟨Z293,Z4161,Z293,Z293⟩,(R u121 (R u93 Z1268 93) 121),(R u110 (R u101 Z2310 101) 110),Z3318⟩,⟨Z548,Z1562,(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨Z796,Z1787,Z2758,(R Z3963 u14 14)⟩,⟨Z1019,Z2033,(R u60 (R u57 Z3000 57) 60),(R Z4046 u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1362 u28 28) u155 155),(R u110 (R u106 Z2374 106) 110),Z3386⟩,⟨Z598,(R u93 Z1590 93),(R Z2619 u179 179),Z3813⟩,⟨(R (R Z887 u2 2) u22 22),Z1856,(R Z2801 u120 120),Z3984⟩,⟨(R Z1124 u94 94),(R u110 (R u106 Z2154 106) 110),(R Z3050 u124 124),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4119,(R u66 Z87 66),(R u66 Z87 66)⟩,(R u71 Z1175 71),Z2221,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z478,Z1428,Z2432,Z3522⟩,⟨(R Z728 u143 143),Z1642,Z2660,Z3918⟩,⟨Z935,(R u101 Z1901 101),Z2863,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4146,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1220,Z2256,Z3261⟩,⟨Z514,(R (R u93 Z1495 93) u94 94),(R u57 Z2499 57),Z3632⟩,⟨Z776,(R (R Z1736 u2 2) u42 42),(R u37 Z2703 37),Z3949⟩,⟨Z982,(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121),(R Z4030 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3323⟩,⟨(R (R Z570 u28 28) u140 140),(R Z1574 u29 29),(R Z2589 u122 122),Z3696⟩,⟨Z801,(R (R Z1813 u67 67) u97 97),Z2770,(R Z3969 u14 14)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R Z2061 u120 120),(R u57 Z3010 57),Z4067⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1366 u28 28) u155 155),Z2383,Z3413⟩,⟨(R u93 Z641 93),(R u93 Z1595 93),Z2644,Z3821⟩,⟨Z903,Z1868,Z2807,Z3989⟩,⟨Z1129,Z2177,(R u57 Z3111 57),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4104,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1146 7),(R Z2191 u171 171),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u71 Z370 71),Z1388,Z2392,Z3427⟩,⟨(R u110 Z687 110),Z1608,(R u60 Z2649 60),Z3866⟩,⟨Z908,(R u37 Z1876 37),Z2817,(R Z3995 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4124 u120 120),Z141,Z141⟩,Z1199,Z2230,Z3226⟩,⟨(R u66 Z483 66),(R Z1442 u124 124),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3551⟩,⟨(R u71 Z742 71),(R Z1655 u94 94),(R u60 Z2665 60),(R Z3931 u120 120)⟩,⟨Z950,(R u37 Z1911 37),(R (R Z2885 u64 64) u184 184),(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,Z1235,Z2267,Z3300⟩,⟨Z529,Z1513,(R u121 Z2525 121),Z3644⟩,⟨(R Z782 u14 14),(R u106 (R u66 Z1753 66) 106),(R u101 Z2736 101),Z3955⟩,⟨Z999,Z2025,(R u121 Z2940 121),Z4038⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1337 u94 94) u122 122),(R u110 Z2365 110),Z3351⟩,⟨Z580,(R u93 Z1582 93),Z2600,Z3754⟩,⟨(R u1 Z827 1),Z1825,Z2786,(R Z3975 u14 14)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2086 u42 42),(R u57 Z3015 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4109,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u71 Z1163 71),Z2201,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u1 Z401 1),Z1392,Z2408,Z3488⟩,⟨(R u7 Z713 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2653,Z3899⟩,⟨Z919,(R u37 Z1885 37),Z2843,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z161,Z4130,Z161,Z161⟩,(R Z1203 u22 22),(R u60 Z2240 60),(R (R Z3234 u64 64) u191 191)⟩,⟨Z493,(R Z1446 u124 124),(R u110 Z2465 110),Z3603⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1666 1) 37),Z2677,Z3940⟩,⟨(R (R Z966 u67 67) u81 81),(R u110 (R u101 Z1940 101) 110),(R u57 Z2923 57),Z4022⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4157,(R u66 Z285 66),(R u66 Z285 66)⟩,(R u57 Z1250 57),(R (R Z2299 u46 46) u173 173),(R (R Z3315 u120 120) u124 124)⟩,⟨(R (R Z545 u67 67) u73 73),Z1558,Z2551,Z3663⟩,⟨Z791,(R u106 (R u66 Z1758 66) 106),Z2753,(R Z3960 u14 14)⟩,⟨Z1015,Z2029,(R u121 Z2944 121),Z4043⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1341,(R u110 Z2371 110),Z3382⟩,⟨Z595,Z1586,(R Z2615 u179 179),Z3774⟩,⟨Z868,(R Z1843 u164 164),Z2798,(R Z3980 u22 22)⟩,⟨Z1112,(R u110 (R u106 Z2144 106) 110),(R u121 Z3039 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4116,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u71 Z1171 71),Z2218,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z1423,Z2420,Z3500⟩,⟨(R u7 Z722 7),Z1637,Z2657,Z3909⟩,⟨Z926,(R u101 Z1892 101),(R Z2856 u120 120),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4142,(R u66 Z178 66),(R u66 Z178 66)⟩,Z1210,(R u106 Z2250 106),Z3258⟩,⟨Z503,(R u93 Z1490 93),(R u57 Z2490 57),Z3611⟩,⟨Z765,Z1712,(R (R Z2698 u120 120) u124 124),Z3945⟩,⟨Z973,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57),Z4027⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4163 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 (R u93 Z1274 93) 121),(R u110 (R u101 Z2311 101) 110),Z3319⟩,⟨Z551,Z1563,(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨Z797,Z1788,Z2764,(R Z3965 u14 14)⟩,⟨Z1020,Z2034,(R u60 (R u57 Z3001 57) 60),Z4048⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1363 u28 28) u155 155),(R u110 Z2375 110),Z3388⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R u93 Z1591 93),Z2641,Z3816⟩,⟨(R (R Z889 u2 2) u22 22),Z1864,(R Z2803 u120 120),Z3985⟩,⟨(R Z1126 u94 94),(R u110 (R u106 Z2156 106) 110),Z3105,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4120,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,Z2222,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u106 Z479 106),Z1431,Z2435,Z3545⟩,⟨(R u71 Z733 71),Z1650,(R u60 Z2661 60),Z3923⟩,⟨Z938,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2875,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4147,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1222,Z2258,Z3262⟩,⟨Z515,(R (R u93 Z1496 93) u94 94),(R u57 Z2503 57),Z3633⟩,⟨Z777,(R (R Z1737 u2 2) u42 42),(R u37 Z2708 37),Z3950⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121),Z4032⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3324⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1577 u29 29),(R Z2591 u122 122),Z3701⟩,⟨Z802,(R (R Z1814 u67 67) u97 97),(R Z2776 u22 22),(R Z3970 u14 14)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),Z2064,(R u57 Z3011 57),Z4068⟩⟩,⟨⟨(R u71 Z365 71),Z1373,Z2385,Z3415⟩,⟨(R (R Z647 u69 69) u73 73),Z1597,Z2645,Z3823⟩,⟨(R u66 Z904 66),Z1870,Z2808,Z3991⟩,⟨(R u7 Z1135 7),Z2181,(R u57 Z3116 57),(R Z4095 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4106,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u7 Z1148 7),(R Z2193 u171 171),(R u121 Z3142 121)⟩,⟨Z386,Z1389,Z2394,Z3430⟩,⟨(R Z699 u94 94),Z1609,Z2650,Z3868⟩,⟨(R u66 Z909 66),(R u37 Z1879 37),Z2824,Z3997⟩⟩,⟨⟨⟨Z158,(R Z4125 u120 120),Z158,Z158⟩,Z1200,(R u60 Z2231 60),Z3231⟩,⟨(R u106 (R u66 Z484 66) 106),(R Z1443 u124 124),(R (R Z2460 u64 64) u176 176),Z3598⟩,⟨(R u71 Z745 71),(R Z1656 u94 94),Z2666,Z3935⟩,⟨Z952,(R u110 (R u101 Z1933 101) 110),(R u57 Z2919 57),Z4017⟩⟩,⟨⟨⟨Z187,Z4153,Z187,Z187⟩,(R u57 Z1239 57),(R Z2274 u124 124),Z3306⟩,⟨Z538,(R (R (R Z1521 u14 14) u22 22) u29 29),(R (R Z2537 u81 81) u97 97),Z3645⟩,⟨Z785,(R u66 Z1754 66),(R u101 Z2742 101),(R Z3956 u120 120)⟩,⟨Z1002,Z2026,(R u121 Z2941 121),Z4039⟩⟩,⟨⟨(R u71 Z330 71),(R Z1338 u122 122),(R u110 (R u106 Z2366 106) 110),Z3352⟩,⟨Z581,(R u93 Z1583 93),Z2606,Z3756⟩,⟨(R Z833 u145 145),(R Z1839 u164 164),Z2788,(R (R Z3976 u14 14) u120 120)⟩,⟨Z1103,(R u121 (R u106 Z2093 106) 121),(R u121 Z3036 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z4110 u120 120),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u71 Z1165 71),Z2203,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u1 Z402 1),Z1393,Z2411,Z3489⟩,⟨(R u7 Z714 7),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2654,(R Z3901 u22 22)⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),Z2847,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4131,(R Z162 u2 2),(R Z162 u2 2)⟩,(R Z1205 u22 22),Z2241,(R (R Z3235 u64 64) u191 191)⟩,⟨Z496,(R u93 Z1485 93),(R u110 Z2473 110),Z3604⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1672 1) 37),Z2683,(R Z3941 u22 22)⟩,⟨(R (R Z969 u67 67) u81 81),(R u101 Z1941 101),(R u57 Z2924 57),Z4023⟩⟩,⟨⟨⟨Z287,(R Z4158 u120 120),Z287,Z287⟩,(R u57 Z1251 57),(R u110 (R u101 Z2304 101) 110),(R (R Z3316 u120 120) u124 124)⟩,⟨Z546,Z1559,Z2560,Z3665⟩,⟨Z794,Z1765,Z2754,(R (R Z3961 u14 14) u22 22)⟩,⟨Z1017,Z2030,(R (R u121 Z2945 121) u122 122),Z4044⟩⟩,⟨⟨Z334,Z1353,(R u110 (R u106 Z2372 106) 110),Z3384⟩,⟨Z596,Z1588,(R Z2616 u179 179),Z3810⟩,⟨Z873,(R Z1844 u164 164),Z2799,Z3981⟩,⟨Z1115,(R u110 (R u106 Z2148 106) 110),(R u121 Z3040 121),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4117,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u71 Z1172 71),Z2219,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z465 u2 2) u14 14) u42 42),Z1425,Z2427,Z3501⟩,⟨(R u7 Z723 7),Z1639,(R u60 Z2658 60),Z3911⟩,⟨Z928,(R u101 Z1895 101),(R Z2857 u120 120),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z4143 u120 120),(R u66 Z179 66),(R u66 Z179 66)⟩,Z1213,(R u106 Z2251 106),Z3259⟩,⟨Z509,(R u93 Z1493 93),(R u57 Z2493 57),Z3612⟩,⟨Z768,Z1724,(R (R Z2699 u120 120) u124 124),Z3946⟩,⟨Z974,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57),Z4028⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4164 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1288,(R u101 Z2313 101),Z3321⟩,⟨Z557,Z1571,(R (R Z2567 u58 58) u178 178),Z3689⟩,⟨Z798,Z1791,Z2765,(R Z3966 u14 14)⟩,⟨Z1021,Z2050,(R u60 (R u57 Z3002 57) 60),Z4049⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1364 u28 28) u155 155),(R u110 Z2379 110),Z3390⟩,⟨(R u93 Z628 93),(R u93 Z1592 93),Z2642,Z3817⟩,⟨Z901,Z1866,(R Z2805 u120 120),Z3987⟩,⟨(R Z1127 u94 94),(R (R u106 Z2167 106) u122 122),(R u57 Z3106 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4121,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1187,Z2223,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u66 Z480 66),Z1432,Z2444,Z3546⟩,⟨(R u71 Z736 71),Z1652,(R u60 Z2662 60),Z3925⟩,⟨Z940,Z1905,(R (R Z2880 u64 64) u184 184),(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4148,(R u66 Z183 66),(R u66 Z183 66)⟩,Z1225,(R u106 Z2260 106),Z3263⟩,⟨Z519,(R (R u93 Z1497 93) u94 94),Z2511,Z3635⟩,⟨Z778,(R u106 Z1749 106),(R u37 Z2712 37),Z3952⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121),Z4033⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 (R u106 Z2356 106) 110),Z3325⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1579 u29 29),(R Z2592 u122 122),Z3703⟩,⟨Z803,(R (R Z1817 u67 67) u97 97),(R Z2777 u22 22),(R Z3972 u14 14)⟩,⟨(R u93 Z1051 93),(R u57 Z2076 57),(R u57 Z3012 57),Z4069⟩⟩,⟨⟨(R u71 Z366 71),Z1381,Z2386,Z3417⟩,⟨Z680,Z1598,Z2646,Z3824⟩,⟨Z905,(R u37 Z1873 37),Z2811,Z3992⟩,⟨(R u7 Z1137 7),Z2183,(R u57 Z3117 57),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4107,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,(R u7 Z1149 7),(R Z2194 u171 171),(R u121 Z3143 121)⟩,⟨(R u1 Z389 1),Z1390,Z2401,Z3445⟩,⟨Z705,Z1614,Z2651,Z3895⟩,⟨(R u66 Z910 66),(R u37 Z1880 37),Z2829,Z3998⟩⟩,⟨⟨⟨Z159,Z4128,Z159,Z159⟩,Z1201,Z2232,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u106 Z485 106),(R Z1444 u124 124),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3599⟩,⟨(R u71 Z746 71),Z1657,(R u60 Z2667 60),Z3937⟩,⟨Z961,(R u110 (R u101 Z1936 101) 110),(R u57 Z2920 57),Z4019⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z4154 u120 120),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u57 Z1244 57),(R u37 Z2287 37),(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z540 u67 67) u73 73),(R (R (R Z1524 u14 14) u22 22) u29 29),Z2541,Z3651⟩,⟨Z787,(R u106 (R u66 Z1756 66) 106),(R u101 Z2745 101),Z3958⟩,⟨Z1005,Z2027,(R u121 Z2942 121),Z4040⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1339 u94 94) u122 122),(R u110 (R u106 Z2367 106) 110),Z3353⟩,⟨Z593,Z1584,Z2607,Z3767⟩,⟨Z864,(R Z1840 u164 164),Z2796,(R Z3978 u14 14)⟩,⟨Z1106,(R u121 (R u106 Z2096 106) 121),(R u121 Z3037 121),(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4112,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u71 Z1167 71),Z2214,Z3158⟩,⟨Z440,Z1421,Z2414,Z3491⟩,⟨(R u7 Z716 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2655 60),Z3903⟩,⟨Z922,(R u101 Z1889 101),Z2850,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4140,(R Z163 u2 2),(R Z163 u2 2)⟩,(R Z1206 u22 22),(R u60 Z2242 60),(R (R Z3236 u64 64) u191 191)⟩,⟨Z499,(R u93 Z1487 93),Z2486,Z3609⟩,⟨Z758,(R u37 (R u1 Z1677 1) 37),Z2689,Z3942⟩,⟨Z970,Z1958,(R u57 Z2925 57),Z4024⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4160,(R u66 Z290 66),(R u66 Z290 66)⟩,(R u121 Z1265 121),(R u110 (R u101 Z2307 101) 110),Z3317⟩,⟨Z547,Z1560,(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨Z795,Z1773,Z2755,(R Z3962 u14 14)⟩,⟨Z1018,Z2031,Z2999,Z4045⟩⟩,⟨⟨(R u7 Z339 7),Z1358,(R u110 (R u106 Z2373 106) 110),Z3385⟩,⟨Z597,Z1589,(R Z2618 u179 179),Z3811⟩,⟨Z879,Z1848,(R Z2800 u120 120),Z3982⟩,⟨(R Z1123 u94 94),(R u110 (R u106 Z2150 106) 110),(R u121 Z3041 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4118,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u71 Z1174 71),Z2220,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u66 Z477 66),Z1426,Z2430,Z3519⟩,⟨(R u7 Z725 7),Z1641,Z2659,Z3917⟩,⟨Z932,(R u101 Z1896 101),Z2862,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4145,(R u66 Z180 66),(R u66 Z180 66)⟩,Z1219,(R u106 Z2253 106),Z3260⟩,⟨Z512,(R (R u93 Z1494 93) u94 94),(R u57 Z2497 57),Z3613⟩,⟨Z775,(R (R Z1734 u2 2) u42 42),Z2700,Z3948⟩,⟨Z976,(R u37 (R u7 Z1974 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4029⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4167,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1305,(R u101 Z2317 101),Z3322⟩,⟨(R (R Z569 u28 28) u140 140),Z1572,(R Z2588 u122 122),Z3690⟩,⟨Z800,Z1799,Z2767,(R Z3968 u14 14)⟩,⟨Z1022,(R Z2058 u120 120),(R u60 (R u57 Z3003 57) 60),Z4065⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1365 u28 28) u155 155),Z2382,Z3412⟩,⟨(R u93 Z635 93),(R u93 Z1594 93),Z2643,Z3820⟩,⟨(R u66 Z902 66),Z1867,Z2806,Z3988⟩,⟨(R Z1128 u94 94),Z2170,(R u57 Z3110 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4122,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1189,Z2228,Z3211⟩,⟨(R u106 (R u66 Z481 66) 106),Z1434,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3547⟩,⟨(R u71 Z739 71),(R Z1653 u94 94),Z2663,Z3927⟩,⟨Z943,(R u37 Z1906 37),(R (R Z2881 u64 64) u184 184),(R (R Z4013 u22 22) u120 120)⟩⟩,⟨⟨⟨Z184,(R Z4149 u120 120),Z184,Z184⟩,(R Z1231 u120 120),(R u106 Z2262 106),Z3293⟩,⟨Z525,(R (R u93 Z1498 93) u94 94),(R u121 Z2516 121),Z3639⟩,⟨(R Z779 u14 14),(R u66 Z1751 66),(R Z2722 u181 181),Z3953⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121),Z4035⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u110 (R u106 Z2361 106) 110),Z3327⟩,⟨Z577,(R u93 Z1580 93),(R Z2593 u122 122),Z3706⟩,⟨Z804,Z1818,(R Z2778 u22 22),(R Z3973 u14 14)⟩,⟨(R u93 Z1058 93),(R u57 Z2080 57),(R u57 Z3013 57),Z4071⟩⟩,⟨⟨(R u71 Z368 71),Z1384,Z2388,Z3424⟩,⟨(R u110 Z682 110),Z1604,Z2647,Z3825⟩,⟨(R u66 Z906 66),(R u37 Z1874 37),Z2813,Z3993⟩,⟨(R u7 Z1139 7),Z2185,(R u121 Z3132 121),Z4101⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313593 ok2313593)
