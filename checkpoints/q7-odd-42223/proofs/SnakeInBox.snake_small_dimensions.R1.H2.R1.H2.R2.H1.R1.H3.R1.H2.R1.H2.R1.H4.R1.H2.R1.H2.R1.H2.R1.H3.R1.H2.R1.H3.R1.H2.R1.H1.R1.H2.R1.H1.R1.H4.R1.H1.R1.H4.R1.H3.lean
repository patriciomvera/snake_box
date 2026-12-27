import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2475261 : Store4 := (node (node (node (node (node (lf 155653) (lf 22542605918217) (lf 123709622509781) (lf 3195211)) (node (lf 1433745) (lf 7084346957107568115856) (lf 123710025179345) (lf 14362574934)) (node (lf 118207768879251) (lf 11953940561512800755716) (lf 7449960547) (lf 15436636262)) (node (lf 1297089471455674384) (lf 1712335) (lf 1040507) (lf 1297089471455674384))) (node (node (lf 4630585349) (lf 102815948431523) (lf 14832853147) (lf 3211631)) (node (lf 14026940557) (lf 12282290327) (lf 59930430971973) (lf 12215222326)) (node (lf 396334361072533512) (lf 7896134315035445444742) (lf 1067481769849749676) (lf 17047347326)) (node (lf 123708011454609) (lf 6107603027) (lf 17249067233) (lf 123708011454609))) (node (node (lf 1630343) (lf 1062944631225090188) (lf 123709890928797) (lf 1105999)) (node (lf 10403111059) (lf 12953510063) (lf 131407277777095) (lf 13893025846)) (node (lf 120409073885339) (lf 8560262142083443769480) (lf 17248919785) (lf 120409073885339)) (node (lf 55528088969221) (lf 14564368533) (lf 3211535) (lf 55528088969221))) (node (node (lf 110512261177481) (lf 97318524526761) (lf 140202833862875) (lf 13892780056)) (node (lf 117108257235077) (lf 12953526433) (lf 57731139051561) (lf 1597632)) (node (lf 2214846487) (lf 6241755205) (lf 811091) (lf 2214846487)) (node (lf 56628540137507) (lf 48934106603593) (lf 3309863) (lf 56628540137507)))) (node (node (node (lf 1106053) (lf 468400752277372936) (lf 123709622509721) (lf 3244369)) (node (lf 1433759) (lf 3691405347) (lf 9445746397716005191888) (lf 17046929534)) (node (lf 118208171532435) (lf 117111478853765) (lf 130857723322538) (lf 117661166649416)) (node (lf 106113677910169) (lf 1712209) (lf 1007725) (lf 106113677910169))) (node (node (lf 10000343173) (lf 1053937981860438178) (lf 53332555817045) (lf 3252619)) (node (lf 11879587985) (lf 101717107875993) (lf 486445941139456068) (lf 13423181896)) (node (lf 101715094446217) (lf 40136939708425) (lf 69826438291503) (lf 126458065109076)) (node (lf 3422904355) (lf 12470404365078758055954) (lf 141304291655872) (lf 3422904355))) (node (node (lf 40134925950981) (lf 7449468967) (lf 1008927827197329564) (lf 15033491552)) (node (lf 46730922074131) (lf 17114341535) (lf 127558852591782) (lf 139650191573046)) (node (lf 981886983952621714) (lf 1695949) (lf 1153052362330144944) (lf 981886983952621714)) (node (lf 125905692565667) (lf 52232641372183) (lf 3326223) (lf 125905692565667))) (node (node (lf 86321394720901) (lf 11879702697) (lf 140202833862815) (lf 126454038577176)) (node (lf 954848893111279748) (lf 1153027619828400288) (lf 128108608659625) (lf 14228652116)) (node (lf 10805829783) (lf 14832771277) (lf 1876181) (lf 10805829783)) (node (lf 10847144912193109418018) (lf 5973401673) (lf 3350935) (lf 10847144912193109418018)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 119311307448473) (lf 3342675)) (node (lf 1187857) (lf 303125) (lf 9445746397715736690848) (lf 12886278184)) (node (lf 7895918115861830975622) (lf 8412634141899923931268) (lf 1639370194860933196) (lf 139651399532616)) (node (lf 106113677893785) (lf 15101206733) (lf 2089087) (lf 106113677893785))) (node (node (lf 11074117765) (lf 130303739125925) (lf 6510321749) (lf 1278087)) (node (lf 1204243) (lf 101717040758936) (lf 486445941139210276) (lf 14362706006)) (node (lf 7969714099905612644488) (lf 3837319124235667931144) (lf 17114718439) (lf 126458199326806)) (node (lf 11476983971) (lf 51132995624981) (lf 3227907) (lf 11476983971))) (node (node (lf 40134926082057) (lf 11745452199) (lf 69825498701915) (lf 10470227992)) (node (lf 5704458261) (lf 17114292399) (lf 7047274597) (lf 1523791)) (node (lf 121506840682637) (lf 1794255) (lf 1153051262549885104) (lf 121506840682637)) (node (lf 125905692565637) (lf 4353854988144777674774) (lf 3277079) (lf 125905692565637))) (node (node (lf 112711552966797) (lf 11879686313) (lf 9371950412022486253726) (lf 12215091254)) (node (lf 30238650343447) (lf 46734412161093) (lf 15638241481) (lf 15436611686)) (node (lf 14966579355) (lf 15906611405) (lf 974935) (lf 14966579355)) (node (lf 127005338443943) (lf 6510288981) (lf 3260741) (lf 127005338443943)))) (node (node (node (lf 1597603) (lf 8560118009301034123400) (lf 1008925627771322520) (lf 3277151)) (node (lf 5436088337) (lf 64874877435942) (lf 6778806307) (lf 116559507521576)) (node (lf 18143619768329) (lf 1468220762757857351) (lf 15906676941) (lf 15302516836)) (node (lf 123708011454621) (lf 14027399313) (lf 69827176546398) (lf 123708011454621))) (node (node (lf 7231862348606289805445) (lf 130303739076749) (lf 123709890978005) (lf 1523847)) (node (lf 5570224147) (lf 12953542839) (lf 61029808365607) (lf 17047060606)) (node (lf 7969822190145161560200) (lf 114912455598217) (lf 131407411994799) (lf 126459138850916)) (node (lf 55528088969251) (lf 414379549934633028) (lf 3326211) (lf 55528088969251))) (node (node (lf 110511187370117) (lf 16040452263) (lf 69825364418591) (lf 12483493912)) (node (lf 117108257235091) (lf 1144019870952112286) (lf 7047274537) (lf 15033909344)) (node (lf 990879889489084564) (lf 1053962173398220994) (lf 974899) (lf 990879889489084564)) (node (lf 56627600613411) (lf 118761685827734) (lf 3277089) (lf 56627600613411))) (node (node (lf 385041) (lf 106114751733905) (lf 436900847076180000) (lf 13423050824)) (node (lf 10256632915856673923090) (lf 55530236715013) (lf 1049465172316979368) (lf 14228676692)) (node (lf 1318945) (lf 663631) (lf 8523800631) (lf 1318945)) (node (lf 127005875364007) (lf 5973385241) (lf 3260743) (lf 127005875364007))))) (node (node (node (node (lf 286725) (lf 26940786663433) (lf 119311441764553) (lf 3244363)) (node (lf 1695889) (lf 450611) (lf 123709890961617) (lf 15033663584)) (node (lf 100615985504407) (lf 117111747322053) (lf 16040960235) (lf 17047249022)) (node (lf 88521357631641) (lf 1695943) (lf 1007723) (lf 88521357631641))) (node (node (lf 4630683653) (lf 129204227498147) (lf 14967070875) (lf 3244399)) (node (lf 10805715081) (lf 101167352037526) (lf 59930430971941) (lf 1523884)) (node (lf 101715094462613) (lf 8486430125394151096454) (lf 1957999) (lf 117661971955796)) (node (lf 8265006124671624741008) (lf 5704933395) (lf 17249067201) (lf 8265006124671624741008))) (node (node (lf 1122313) (lf 1062946280693858444) (lf 123709890863261) (lf 1695879)) (node (lf 84672462880915) (lf 12953510047) (lf 130857454854342) (lf 116560447045686)) (node (lf 120407194820755) (lf 8560262142083443753096) (lf 17248919761) (lf 120407194820755)) (node (lf 6778298373) (lf 990910679573102740) (lf 3244303) (lf 6778298373))) (node (node (lf 110512261243017) (lf 106114751783085) (lf 123710025195679) (lf 116558433779736)) (node (lf 117108525670533) (lf 17248559289) (lf 7047028777) (lf 13423345736)) (node (lf 6375612447) (lf 7315497029) (lf 811059) (lf 6375612447)) (node (lf 56628540203047) (lf 5973401685) (lf 3326247) (lf 56628540203047)))) (node (node (node (lf 1204357) (lf 468400752277356552) (lf 119311441666201) (lf 3342673)) (node (lf 1695903) (lf 3691405331) (lf 8302034753247350751392) (lf 11544100904)) (node (lf 118209782145171) (lf 125907571875973) (lf 1941613) (lf 123158724870216)) (node (lf 123705863954585) (lf 53331750395977) (lf 1007709) (lf 123705863954585))) (node (node (lf 11074084997) (lf 1053944579064422562) (lf 6510321755) (lf 3187075)) (node (lf 14027071633) (lf 106115288604825) (lf 486445941139456036) (lf 1409103)) (node (lf 119307280490633) (lf 44535120437257) (lf 13503516619794991923246) (lf 139652204838996)) (node (lf 3615787041520735256611) (lf 1744981) (lf 3162371) (lf 3615787041520735256611))) (node (node (lf 22541666230281) (lf 11879702695) (lf 995415378645057692) (lf 15301927012)) (node (lf 5704425491) (lf 12550856879) (lf 1071984270166769830) (lf 1573050)) (node (lf 88521223397517) (lf 1679555) (lf 1071986469257216176) (lf 88521223397517)) (node (lf 95119098552453) (lf 4353854988144777773126) (lf 3178773) (lf 95119098552453))) (node (node (lf 95117487743109) (lf 12953460911) (lf 140202699612375) (lf 139648178307096)) (node (lf 1237015) (lf 1614019) (lf 15638257865) (lf 14362869846)) (node (lf 1319071) (lf 14832738501) (lf 1867988) (lf 1319071)) (node (lf 100616656707747) (lf 48934106505241) (lf 3178821) (lf 100616656707747)))) (node (node (node (lf 1335431) (lf 8560118009301034123428) (lf 123709622395033) (lf 3277149)) (node (lf 2214731785) (lf 3355738132) (lf 9445746396616225063072) (lf 13087604776)) (node (lf 7896026205551422750854) (lf 8412670172895966150788) (lf 15906726117) (lf 14228774996)) (node (lf 123705863938201) (lf 123709085556881) (lf 572024230805094494) (lf 123705863938201))) (node (node (lf 13221601413) (lf 130303739125901) (lf 6510321741) (lf 11275395112)) (node (lf 1543675923) (lf 105565532782744) (lf 15638241445) (lf 15033794656)) (node (lf 7969822190145161576596) (lf 3837319128084159971336) (lf 16040911023) (lf 139652339056726)) (node (lf 93469629776035) (lf 46734814781461) (lf 3252619) (lf 93469629776035))) (node (node (lf 9740205152083120300036) (lf 1433771) (lf 69825498701911) (lf 92369177608216)) (node (lf 5704425477) (lf 17114292383) (lf 57731273498697) (lf 1695930)) (node (lf 121506572181645) (lf 1925327) (lf 1007735) (lf 121506572181645)) (node (lf 1026913085091496068) (lf 122060287959238) (lf 3326231) (lf 1026913085091496068))) (node (node (lf 918820095555379332) (lf 106114751766673) (lf 1843297) (lf 1523868)) (node (lf 47832447000599) (lf 55530505183301) (lf 15638241449) (lf 17047224446)) (node (lf 1302679) (lf 14832738445) (lf 974903) (lf 1302679)) (node (lf 127005875314855) (lf 53332287332377) (lf 3342661) (lf 127005875314855)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034107016) (lf 6376104027) (lf 3318163)) (node (lf 5436219409) (lf 64874877435926) (lf 1876069) (lf 117659019165736)) (node (lf 396334361072549908) (lf 1468229558850879559) (lf 15906676909) (lf 15435874383)) (node (lf 106113677861009) (lf 15101206673) (lf 69826908110942) (lf 106113677861009))) (node (node (lf 1122439) (lf 792728653582860428) (lf 123709890977949) (lf 1572999)) (node (lf 3025491222364862709779) (lf 12953542831) (lf 4353927054535982596166) (lf 12483739702)) (node (lf 1269787) (lf 8560262142083443769540) (lf 9372022478413690945710) (lf 139653278580836)) (node (lf 6778298403) (lf 414379549934632980) (lf 3350935) (lf 6778298403))) (node (node (lf 110512261111941) (lf 1958063) (lf 105784551419033653416149022) (lf 12886147096)) (node (lf 117108525670547) (lf 1144019870683611294) (lf 57731273269289) (lf 15302344804)) (node (lf 990879889489084556) (lf 1679437) (lf 1007715) (lf 990879889489084556)) (node (lf 30239724216359) (lf 999917878962077846) (lf 3326241) (lf 30239724216359))) (node (node (lf 1216014783430770704) (lf 12953460905) (lf 436900846807679008) (lf 1278031)) (node (lf 10256777031044749778962) (lf 55531042086981) (lf 1925227) (lf 14362894422)) (node (lf 53328528793625) (lf 647239) (lf 7986798679) (lf 53328528793625)) (node (lf 6715398561535624495238) (lf 6510288969) (lf 3293511) (lf 6715398561535624495238))))) (node (node (node (node (lf 286739) (lf 468400752277372964) (lf 119311441764505) (lf 3260747)) (node (lf 1302663) (lf 417827) (lf 141302345474265) (lf 15302099044)) (node (lf 118208171548823) (lf 125907840344261) (lf 15906726059) (lf 13893173320)) (node (lf 106113677910173) (lf 1827023) (lf 1007707) (lf 106113677910173))) (node (node (lf 4630814725) (lf 129205167038635) (lf 122060556427418) (lf 3260783)) (node (lf 11879456905) (lf 106115288719529) (lf 57731139018789) (lf 1573036)) (node (lf 101715094462601) (lf 8486466157489704943750) (lf 69826438324327) (lf 123159530176596)) (node (lf 1335331) (lf 6107619411) (lf 141304358772929) (lf 1335331))) (node (node (lf 22541666164741) (lf 3288719399) (lf 121510330736797) (lf 14228185172)) (node (lf 1220629) (lf 17114341559) (lf 130857454854310) (lf 123157516910646)) (node (lf 120409073868947) (lf 745549) (lf 17248886993) (lf 120409073868947)) (node (lf 95119098552483) (lf 1761367) (lf 3260687) (lf 95119098552483))) (node (node (lf 6198790635083801870468) (lf 11879702701) (lf 140202833862871) (lf 117657945423896)) (node (lf 954848893111279762) (lf 17248559265) (lf 15638257893) (lf 1572943)) (node (lf 6375596055) (lf 7315628109) (lf 679987) (lf 6375596055)) (node (lf 10846928735012546469922) (lf 48934106603545) (lf 3244337) (lf 10846928735012546469922)))) (node (node (node (lf 1335429) (lf 128104447402149) (lf 123709622493385) (lf 3227987)) (node (lf 1695919) (lf 417829) (lf 9445746397716005191840) (lf 100066832859176)) (node (lf 118209782210711) (lf 125907840311429) (lf 7315742821) (lf 125357748158536)) (node (lf 123708011454623) (lf 53331750363153) (lf 893021) (lf 123708011454623))) (node (node (lf 13221568645) (lf 97318390292621) (lf 6241869909) (lf 3219847)) (node (lf 14027202705) (lf 105565532897448) (lf 468429893160960036) (lf 1695916)) (node (lf 119309428007061) (lf 3837319128084159971396) (lf 16040943847) (lf 123159664394326)) (node (lf 11208532131) (lf 48933972369429) (lf 3195139) (lf 11208532131))) (node (node (lf 40133852274697) (lf 1450159) (lf 1008927826794610844) (lf 15436144742)) (node (lf 1677893637) (lf 12550856863) (lf 130857387475110) (lf 1597626)) (node (lf 86322065875085) (lf 1794253) (lf 1153052362329948336) (lf 86322065875085)) (node (lf 125905692598437) (lf 4353854988144777773078) (lf 3211543) (lf 125905692598437))) (node (node (lf 95118293082253) (lf 106114751766697) (lf 9371954918371161129118) (lf 11275567144)) (node (lf 30238247673875) (lf 1630403) (lf 15638257833) (lf 15033958496)) (node (lf 10671579287) (lf 15906480325) (lf 1040503) (lf 10671579287)) (node (lf 127004935774371) (lf 5973401625) (lf 3195205) (lf 127004935774371)))) (node (node (node (lf 1335443) (lf 8560081976655523119240) (lf 1008925627905638600) (lf 3211615)) (node (lf 5435957257) (lf 1499191) (lf 6913040483) (lf 109962437656616)) (node (lf 1253401) (lf 1630279) (lf 15906726061) (lf 14362992726)) (node (lf 106113677893777) (lf 15101206729) (lf 69827176611950) (lf 106113677893777))) (node (node (lf 11074183301) (lf 97318390243469) (lf 6241820749) (lf 1409159)) (node (lf 5570207763) (lf 12550758555) (lf 1062977070777794724) (lf 15302230116)) (node (lf 7969822186296669536392) (lf 3837319128084159954952) (lf 17114718383) (lf 125359358771296)) (node (lf 1351717) (lf 51133264076869) (lf 3260675) (lf 1351717))) (node (node (lf 84122371432581) (lf 16040452267) (lf 69825498701855) (lf 11543969816)) (node (lf 10182981044251920580612) (lf 17114259631) (lf 57731273498665) (lf 14228602964)) (node (lf 720662262378037388) (lf 1794243) (lf 974947) (lf 720662262378037388)) (node (lf 1368103) (lf 999917878962077846) (lf 3178785) (lf 1368103))) (node (node (lf 918828891648401540) (lf 12953460909) (lf 53332690051105) (lf 1573020)) (node (lf 47832446984211) (lf 55531042054213) (lf 128108474212521) (lf 13423370312)) (node (lf 14966579351) (lf 8707854109071898083468) (lf 8523800679) (lf 14966579351)) (node (lf 127005338427555) (lf 5973385289) (lf 3211591) (lf 127005338427555)))) (node (node (node (lf 1089541) (lf 102816082665643) (lf 6241869907) (lf 3178861)) (node (lf 9731940489) (lf 531454995955236886) (lf 57731139264549) (lf 123156577386536)) (node (lf 396330512580509704) (lf 1468229559387799623) (lf 15906480301) (lf 15436734566)) (node (lf 123705863905425) (lf 8265082710607389065360) (lf 17114718431) (lf 123705863905425))) (node (node (lf 1237127) (lf 1062946280693907620) (lf 121510733455517) (lf 1597575)) (node (lf 10134659219) (lf 12953542815) (lf 4353927054535982596134) (lf 12886392886)) (node (lf 102815008792731) (lf 8560226109437932765320) (lf 16040960233) (lf 139653412798566)) (node (lf 2751766533) (lf 396363501956268052) (lf 3326217) (lf 2751766533))) (node (node (lf 92919001391241) (lf 1450033) (lf 105785658223678075989245982) (lf 13087473688)) (node (lf 86321931657349) (lf 1144016572148727966) (lf 7047258185) (lf 15436562534)) (node (lf 990878240020267148) (lf 5436448837) (lf 1007699) (lf 990878240020267148)) (node (lf 56628003282983) (lf 122060220711062) (lf 3211559) (lf 56628003282983))) (node (node (lf 1187975) (lf 11879653521) (lf 436899747296051232) (lf 1695900)) (node (lf 87421443301523) (lf 55531042021381) (lf 7449976939) (lf 15033983072)) (node (lf 53328528744465) (lf 778319) (lf 7986798647) (lf 53328528744465)) (node (lf 8486322024707295297670) (lf 6510288921) (lf 3342663) (lf 8486322024707295297670))))) (node (node (node (node (lf 141839281831940) (lf 468396903785332744) (lf 123709622509769) (lf 3342667)) (node (lf 1433735) (lf 417811) (lf 141302345474257) (lf 15436316774)) (node (lf 118209782161559) (lf 125908377215173) (lf 16040943787) (lf 116561655005256)) (node (lf 123705863954589) (lf 1958095) (lf 8523833451) (lf 123705863954589))) (node (node (lf 9463472261) (lf 129205167022243) (lf 1810525) (lf 3285391)) (node (lf 14026940553) (lf 106115288719513) (lf 59930162274341) (lf 1597612)) (node (lf 119307280507017) (lf 1646665) (lf 69826438324271) (lf 125358553464916)) (node (lf 2617548835) (lf 5839151123) (lf 17248821441) (lf 2617548835))) (node (node (lf 40133852209157) (lf 7449485359) (lf 1008927827197329612) (lf 14362402902)) (node (lf 1677893651) (lf 17114341551) (lf 1071984270166769830) (lf 126456051843126)) (node (lf 981871590655615122) (lf 1486246157188972620) (lf 1153052362330144976) (lf 981871590655615122)) (node (lf 125905424130211) (lf 52232641470487) (lf 3293455) (lf 125905424130211))) (node (node (lf 7379382255801213173892) (lf 106114751783081) (lf 123710025162911) (lf 123155503644696)) (node (lf 954846693886673028) (lf 141300197695649) (lf 128108608659657) (lf 1695936)) (node (lf 10805829787) (lf 14027432133) (lf 549504032302579762) (lf 10805829787)) (node (lf 10847144907794660253730) (lf 6510288983) (lf 3309873) (lf 10847144907794660253730)))) (node (node (node (lf 1597573) (lf 128104984289445) (lf 123709622493337) (lf 3277139)) (node (lf 927837191354318982) (lf 417813) (lf 9445746397716005126304) (lf 12483625000)) (node (lf 6715326495144419672198) (lf 7822338331541218279556) (lf 7315693645) (lf 126457259802696)) (node (lf 88521223381137) (lf 12396576851988690042896) (lf 8188166236) (lf 88521223381137))) (node (node (lf 10000375941) (lf 130304007577771) (lf 53332555767885) (lf 10201653272)) (node (lf 7674638256168252833928) (lf 105565532897432) (lf 486444291670442020) (lf 14228488276)) (node (lf 6789122479188201341064) (lf 3246987285079943315464) (lf 17114718443) (lf 125358687682646)) (node (lf 11476967587) (lf 51132995625029) (lf 3219847) (lf 11476967587))) (node (node (lf 40134926016521) (lf 16040468655) (lf 1826911) (lf 17046757502)) (node (lf 46730922074117) (lf 17114292407) (lf 1908841) (lf 13423296584)) (node (lf 121506572230797) (lf 1925325) (lf 1153052362061512880) (lf 121506572230797)) (node (lf 125905424130181) (lf 4353827965996922093590) (lf 3227927) (lf 125905424130181))) (node (node (lf 95118293049477) (lf 97318390276241) (lf 9371954918370892693662) (lf 1409180)) (node (lf 47830433718291) (lf 1613893) (lf 128108608430249) (lf 15302393956)) (node (lf 1302683) (lf 13758931085) (lf 974951) (lf 1302683)) (node (lf 100617059377319) (lf 53332287332425) (lf 3227973) (lf 100617059377319)))) (node (node (node (lf 1597587) (lf 8560118005452542083208) (lf 977398781112287384) (lf 3244383)) (node (lf 3288604689) (lf 30239925518358) (lf 7181475939) (lf 13892911144)) (node (lf 18143619768341) (lf 56630687899719) (lf 130307900350637) (lf 15034081376)) (node (lf 123705863938193) (lf 123709085524113) (lf 69827176611934) (lf 123705863938193))) (node (node (lf 13221798021) (lf 130304007577741) (lf 12839366271999406669900) (lf 12214919222)) (node (lf 3422740499) (lf 12550750362) (lf 1892455) (lf 15436447846)) (node (lf 7969822190145161576584) (lf 110514274869385) (lf 140203773485287) (lf 126458870415456)) (node (lf 2751766563) (lf 51132995510293) (lf 3285391) (lf 2751766563))) (node (node (lf 92918464454789) (lf 1433767) (lf 69825364451415) (lf 100065759117336)) (node (lf 86321931657363) (lf 1144019870952112302) (lf 7047274569) (lf 14362820694)) (node (lf 8117288054694580748428) (lf 1925339) (lf 974931) (lf 8117288054694580748428)) (node (lf 30239321546787) (lf 122060287959190) (lf 3244321) (lf 30239321546787))) (node (node (lf 918828892453707908) (lf 11879686289) (lf 53332689952801) (lf 1597596)) (node (lf 47832447049751) (lf 46734143692805) (lf 15638012073) (lf 1695939)) (node (lf 1826975) (lf 1695823) (lf 8523800663) (lf 1826975)) (node (lf 127005875298467) (lf 48933972287513) (lf 3227975) (lf 127005875298467)))) (node (node (node (lf 2483101701) (lf 129204361732267) (lf 14967087323) (lf 3244397)) (node (lf 10805715085) (lf 64874877337622) (lf 59930162520133) (lf 126455112319016)) (node (lf 396334361072549896) (lf 127008023060679) (lf 130307497500845) (lf 17046683727)) (node (lf 123708011454617) (lf 5839167571) (lf 140754603065566) (lf 123708011454617))) (node (node (lf 1368199) (lf 1062946280693907596) (lf 123709890928845) (lf 13422878792)) (node (lf 10403094675) (lf 17114341563) (lf 4353900032388126785574) (lf 13087719478)) (node (lf 102814874558611) (lf 8560262138234951729288) (lf 16040960177) (lf 102814874558611)) (node (lf 6778331173) (lf 414379549934518292) (lf 3162383) (lf 6778331173))) (node (node (lf 110511187435657) (lf 167129056133136) (lf 123710025195735) (lf 109961363914776)) (node (lf 117108525703317) (lf 12953526449) (lf 7047258153) (lf 17047175294)) (node (lf 990879889489035404) (lf 6241787981) (lf 1007667) (lf 990879889489035404)) (node (lf 56628540153895) (lf 1777753) (lf 3227943) (lf 56628540153895))) (node (node (lf 1302673) (lf 12953460881) (lf 123710025212113) (lf 14228357204)) (node (lf 100615582834835) (lf 11953868503918762827780) (lf 7315742819) (lf 15302418532)) (node (lf 1297054836638023696) (lf 909391) (lf 7986667575) (lf 1297054836638023696)) (node (lf 1384489) (lf 5973286937) (lf 3162443) (lf 1384489))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c25e85630531 0x1c0eb80f88e7f 0x16bc2d985ad0b9e 0xee22d7c5c10b86) (w 0x1b3c36d86d505ea 0x13b40f982188e83 0x65c0c3808e8e87 0x1d1e15a823e8e8b)) (q (w 0x16e23a4c2ab05d1 0x7f23a5c0070b76 0x1d3610c821b035a 0x180a3a7c3570895) (w 0x1c1a385b10c52 0x1d4e075829a8ea3 0x16ce00385b30b61 0x1ec2d6862d0b81))) (q (q (w 0x1b41214755800e 0x1d661cd848e8eaf 0x90c11f81af0455 0x1cfe2be873e835f) (w 0x9ec047805d0e99 0xa623a6c2ab0592 0x684047475b83be 0x6c40fe475d831a)) (q (w 0x3f607e80c28ebf 0x17223b0c06d015d 0x1d322ddc07b0b76 0x10ec1ac45c9858a) (w 0x15423b1c4430e9b 0x146c13b82430142 0x1d9e0ef84bc8ecb 0x13123b4c16f0849)))) (q (q (q (w 0x5cc088476b89d2 0x18b430041118546 0x1db603d83470b82 0x1dbe36686390035) (w 0x1dc63228713011d 0x4d237cc6f90035 0x8523b9c41101b2 0x1a923bac1cd09ea)) (q (w 0x15423bbc27104f6 0x146c13a83950b4e 0x1dee1cf83bc8ef3 0x67c098477d87c6) (w 0x1e06133808e8eff 0x1e0e13381ef0431 0x9343c2c16b011d 0x1e2615e808e8f0f))) (q (q (w 0xe041c183130679 0xa4a3c5c3490dee 0xbb419f478d8506 0x12b23c7c01b05d6) (w 0xa8a3c8c49509a2 0x14cc2a5479383d6 0x1e5e18f83d88f2b 0xd622fcc6270bf1)) (q (w 0x94c0474799884a 0x9c40e6821a8f37 0x8640d6821a8f3b 0xb1c164808e8f3f) (w 0xe5420984928f43 0xadc0b5879a8f47 0x165a3d2c1670f37 0xaec3c447a788a6))))) (q (q (q (q (w 0x1ea60a083588f13 0xada3d5c1930261 0x10c41df47ad8442 0x1ec61ca848a8f5f) (w 0x1ece16882d3011d 0x30a3dac601068d 0x87404747b7827e 0x99c12b82188f73)) (q (w 0x1eee166808e84cf 0x119c04747bd8596 0x1f06285823e8f7f 0x1bb23e1c4130f55) (w 0x1ef23e2c1910326 0x157c2cb47c780da 0x154c2cc47c98ab2 0x27403345538b36))) (q (q (w 0x84c10a82a9004e 0xf361cf83cc8b33 0x166e1c083870a95 0x12a23e5c4950955) (w 0x17aa1d7c567075e 0x34c18085ff0c56 0x160c1dd83b9068e 0x1f362c7855d0b0a)) (q (w 0x93e054824f011d 0x9ae13f826b011d 0xcfe02c8309067d 0xf4a134c269011d) (w 0xb2413547cf88be 0x1f4e298854f0fa3 0x6a3eac4650641 0x172a3ebc1d10392)))) (q (q (q (w 0x1c06a85ab0c56 0x172e2be875a81ab 0x1d6e18f84e70991 0x12aa3ecc1070545) (w 0x1f5c25a47db8ab6 0xffc08e47dd8a36 0x5b40a447df80a2 0x9440d8822a8fc3)) (q (w 0x1f9603882428fc7 0x18123f3c1d5097d 0x184c2dbc3470b6e 0x184e27b85508c0b) (w 0xef23f4c0d10525 0x6d414947eb81a2 0x1fbe2b7873c8fdb 0x4823f8c19102bd))) (q (q (w 0xfde1fb87f380a2 0x1dea3fac2f5077d 0xfbc3fa47f785ea 0x12b42b083bc8feb) (w 0x1f8606087e08ff3 0x12a23fdc10707b1 0x180c1a347fd892a 0x20062b986c88fff)) (q (w 0xeea401c10b0545 0x5c40a44805873e 0x202605f8148900f 0x1ea405c4950975) (w 0x148c2a645c18b82 0x203e1e48332901b 0x98e1398263011d 0xa6a408c317097d)))))) (q (q (q (q (q (w 0x822409c0f30afe 0x113c1ee481583aa 0xa4c2b283ba902f 0x1ff617a87fc9033) (w 0x1d5240dc1bf0f19 0xeea40ec0f101da 0xc7c261481f8aba 0x208e21883ba9043)) (q (w 0xa4c02181b50421 0x34409048258242 0xa8c12b8784904f 0x20a61c683328f0b) (w 0x130a415c607068d 0xa443ed482d8a62 0x1f6e21888230b1e 0x862417c0ed0239))) (q (q (w 0x18a42f7483180c6 0x18ac2d580069067 0x16142c183468b57 0x20de0c7815e906b) (w 0x20da3e3c7bd0f8e 0x16042cb483780da 0xa642af858e9073 0x9f403082189077)) (q (w 0x7c429984c4907b 0x31409f8158907f 0x7140e5878d0036 0x8840d94841836a) (w 0x714110823a9087 0xe4c1128358908b 0x15c0e580af0476 0xe4e03688450036)))) (q (q (q (w 0x211e075844f07ad 0x8f410e82250a75 0x1b9c35286cb0a36 0x212e31c808e9093) (w 0x1126226834d0891 0x1312226c27905d1 0xd54223484d89ca 0xe7c1e7484f8696)) (q (w 0x214e2ae83b890a3 0x21561c383810a9d 0x1a3a42bc03b025d 0xd3c3a74859857e) (w 0x216e02e80ae8e9f 0x4da42ec105011d 0x41c1eb485f820e 0x1e0613c878090c3))) (q (q (w 0x218e31984e30c7d 0x219617582ed0675 0x16943e9839b0f41 0xfc02084ca8fa7) (w 0x1f4c1c1882c90cf 0x1f4e29884eb10ce 0x1a3a416c5cb0e39 0xb0404748698572)) (q (w 0xda419d486b8586 0x21741ed486d86d6 0xd6423f83970a72 0x1f3c43683411042) (w 0x1fba29cc413063e 0x107c1e947cf8ada 0xc7c43684470fdf 0x67c224485d8816))))) (q (q (q (q (w 0x140c1ac486f8322 0x21c62a7855106e2 0xf6c02f81f90f7d 0x41c29c82a70fb2) (w 0x13ac205885d063e 0x193c33587330d92 0x15cc3e787210e06 0x4ca1edc56d0ae2)) (q (w 0x13cc25a466b8ea6 0x1cce15c86de8d93 0x1efe1b583710969 0x15442a585a11091) (w 0x1bbc1ca81cd0a36 0x14e437884d10eee 0x1bb4375865b00c6 0x1b841f883e307f2))) (q (q (w 0x133c352863b0dce 0x8f410e875e8f9f 0x1ddc37781cd0eea 0x1a9431d86f109a2) (w 0x14e629c885c9093 0x1bbc439c1cd0969 0xe7c1dc82ef0942 0x142c42485390dd6)) (q (w 0x109c1d585810b1e 0x1a9431d86e70dc2 0x1eca250c063099e 0x1ddc298854b0732) (w 0x14e6267863b0dce 0x23c0c7806d10b5 0x167c16882d30a86 0x14c428a8359083e)))) (q (q (q (w 0x18ec37386e10eee 0x19d429c83710d4a 0x1bbc28d88488a73 0x1bcc29c86f109a2) (w 0x1b2c35280630942 0x142c25a44a18f9e 0xbbc377858f0a73 0xefc0da84a50aba)) (q (w 0x196c068878d0776 0x1f3c26784270942 0x121c2cf44a18d7a 0x18c1ac83430a06) (w 0x1bac32d843b08ca 0xfc41f183f90dda 0xa4417783bb07be 0x19d425584a90de6))) (q (q (w 0x163c2ad855d0b02 0x142c37386e1084e 0x1bba252c4f706e2 0x129635284a50a36) (w 0x102c00d810107ad 0xe7c15b86eb0442 0x12d4177830b0772 0x1f3e31d86e1039a)) (q (w 0x21262b083b30959 0x162443ac49f0acd 0xa4442487db0772 0x108420f87ce8fb7) (w 0x73425a836b088e 0x163a1b5c3ab084e 0xeec25387cf8aba 0xa0c3ed878d077e))))))) (q (q (q (q (q (q (w 0xefa3edc3f10ae6 0xdac177865b01a2 0x1f6c37781cd096a 0x129435286ed07e2) (w 0x1f0a1b5c4270d96 0xa0c06286750ea6 0x21e60a782b690ef 0x10ec1ac82250482)) (q (w 0x1e340da86750886 0x21ee36586e70dc2 0x34432d806310ed 0x1294352836b10f6) (w 0xdae35e84a10ae6 0xdaa250c2ef0969 0x6fc149436b89ee 0x21de43d86a4894b))) (q (q (w 0xdc433a85150e99 0x1a9437386e110ee 0xc042f485f28e9b 0x163c00383630b72) (w 0xefc1dd855d0746 0x1f6c3c681b7037a 0x109c3a686ed07e2 0x187c288474d864e)) (q (w 0xc0427f85ef0c52 0xece1d983630ace 0x81c07580430269 0x1d6c37845ef853a) (w 0x102c2f781d503be 0xecc1dc839f0dd6 0xc9c21382910b12 0x34c06282830ae6)))) (q (q (q (w 0x1bbc3a680d10cb6 0x1b43d943b387e2 0xd7423e817902aa 0x111c1dc86f30842) (w 0x163c1ad855d0b02 0xfc436583b30f9a 0xc9c21383ab0dda 0x1a9431d86e70dca)) (q (w 0xece3a68675018a 0xa0c2c4c5730535 0x4cc3e6c0eb0bdf 0xecc209819310ef) (w 0x34432d8675018a 0x104c43b43b38e9a 0xecc3ed86ed0f8a 0x31406886750cb6))) (q (q (w 0x14221d9c4270e9a 0x1f74185801b0446 0x7ec262474d8a36 0x152c132874d002a) (w 0x111c1ac83950a5a 0x9940fd474d8a36 0x1bb23eec54b098a 0x19d422183cb08a6)) (q (w 0x1bac18a839f07c6 0x1bcc0fd875b0992 0x7243ee85310a66 0x15cc31d83690f7e) (w 0x1bc4352851b099e 0xecc26f86ef09b2 0xdac34886bd055a 0xe7c1f183b88f7f))))) (q (q (q (q (w 0xf74075829c8fbb 0x1bac3ad831f03aa 0x15cc25a82ef0fba 0x3143a980c290ef) (w 0x1f5c14185730f1a 0x108420f8877036a 0x109c1d587bf0e9a 0xa0c31d86e70dc2)) (q (w 0x146c26c86f1099e 0xab41d984df0dde 0x1a941b586910d7a 0xece021834086d7) (w 0x1d3629785150a99 0xba424884130561 0x215433e84f70332 0x1d4e1ca8275070a))) (q (q (w 0x1a2c35a81bf0f95 0x133c27b84f10a16 0x1ab435388710a9a 0x10ec3b1852f0fa2) (w 0xe5435686350d4e 0x1efe3e986b70cde 0xec31887c30c5d 0x1d8c33947c3807a)) (q (w 0x1d3415f87d38d9a 0x1d4c2d3839504ea 0x1d362d387bf0b4e 0x144418088330c3d) (w 0xeec1b1849f01a6 0x1efe1cf87dd0ace 0x124443bc44f0b2d 0x13ec3df86b1080e)))) (q (q (q (w 0x19bc0cc87630b1e 0xe542d38327084e 0x15b42c086ad0d4e 0x1e341d6856690f7) (w 0x1adc35a81bf092a 0x13dc27584f10d16 0x107c233826b10e2 0x1ac432a886f0922)) (q (w 0x21ec1ef83e307f2 0x1a842c0856d0506 0x1ae435386350d5a 0x1d341ca85a70756) (w 0xc4e1758312875b 0xeac27b87790ad5 0xdcc036844a90f7 0x2194438487d815e))) (q (q (w 0x193c3c486de90cb 0x107c43e88719072 0x104c1ed8491089e 0xe542d3811510de) (w 0x684174487d84ea 0x22062d382e890ff 0x1e24339488384ea 0x21fc44181990c62)) (q (w 0x21fe13a85a70562 0x124402f844f10e1 0x21bc209887d07b6 0x1d4c43d887f022a) (w 0x169c1ca874d075a 0x1b40aa43ad8756 0x5cc060808f0e9b 0x1e2c00d80d7025e)))))) (q (q (q (q (q (w 0x1d4e27b879d0396 0x1a843c5c2830531 0x99c2d183db0ea6 0x1e7c0ea803f05d2) (w 0x13dc15582190436 0x454427844904f6 0xe643b0426790de 0x1b7c22986d68ea7)) (q (w 0x114c32347618db2 0x1d843c4864f0c92 0x1e821edc3db10e2 0xf6e1ed82bf0c72) (w 0x21ee1a48351088d 0x45443d840b07b5 0x112443782750ea6 0xf6a43ec3ab075a))) (q (q (w 0xf8c39643db90f6 0xeac1ed472d87e2 0x21fe14185ca87b7 0x220e35d868f0dba) (w 0x220c42ec4eb10b9 0xeac43d878907b6 0xdc422343db822a 0x9d43a983da910b)) (q (w 0x221e1d5844910de 0x6fc121851b0c95 0x3140a9878d036a 0xf431b86330262) (w 0x112413a887d110e 0xeac1d6826710de 0x221e229883890fb 0x1ada444c2bf0d72)))) (q (q (q (w 0xa0c1d5885d0b96 0x217444486b090bb 0x1acc34585730d46 0xeb4133887d0d42) (w 0x14043df42678756 0x164c1cf858f0ace 0x1d8436b82830b02 0x1efe39686bb0dbe)) (q (w 0x1ad242ec4a1077d 0x18c1ed487d837e 0xeb4133803b00be 0x7540da821484cf) (w 0x34414182990f1a 0x199a1edc6590d76 0x2002333c3f107f2 0x1e841ed88018ada))) (q (q (w 0x6543a943db8f12 0x6d43c6488984ea 0x18bc10a80d11117 0x13dc1ed803f0c6e) (w 0x75429184ca87b7 0xa642c085950997 0xc7c35d86df0506 0xc9c3df888309d6)) (q (w 0x1e243d087bf9002 0x146c27884a0911b 0x6d40df864b077e 0x18bc31980d10f1a) (w 0x199c1ed888d0c6e 0x142c2c743db84ea 0x6d42ae82430943 0x3140a988190776))))) (q (q (q (q (w 0x6d440c4153884e 0x6d42858242911b 0x22241ed488f8b1e 0xeac43d8449084e) (w 0x12d21edc3ad04ce 0x142c25386b509e2 0xefc2ae82ef0b1e 0x3443c681b50776)) (q (w 0x224633386a10caa 0x55421088850e8d 0xba42d187bf02a6 0x654030806d0562) (w 0xeac22482750cce 0xeb4133889107b6 0x9440e4885884e 0xefc0be8249034e))) (q (q (w 0x209c2c085950f1a 0xa0c14c829b01a2 0x196436c86d10dbe 0x1e243d088010d76) (w 0x199c1d5887b110a 0x22441ed803b0086 0x99e21383ad04ce 0x4c21d6c6270b89)) (q (w 0x6ba1edc0eb0086 0x111c1a783710e8e 0x1b40a981550842 0x1124040819504e6) (w 0xd4422544218756 0x1e243e9444b8692 0x17161d5844b0e9e 0x6d411e855d0941)))) (q (q (q (w 0x221640c82250776 0x1942448c2730f11 0x99c1b5489387f2 0xdae3ed86ee84cf) (w 0x152244ac4cf09e6 0x16a444bc5950a46 0x1d1c0aa48998de6 0xb44047806d1137)) (q (w 0x227631d889905a6 0x8fa44fc44910f6 0x5440c781830f72 0x163c285889f0f73) (w 0x112431d887b084e 0x1bbc28d8872913f 0x15741dc82ef05ea 0x1b2c0a98895113e))) (q (q (w 0x112421383f50ae6 0x1bc244fc6ed0756 0x146c44e85cb09ca 0x20ea44ec44910f6) (w 0x1874003851103ae 0x17fc314862b0b62 0x32c17888350c06 0x160c41183b901a6)) (q (w 0x146c3dc889d0aba 0x1a4427187db0dde 0x1b9443d8153113e 0x15cc36582830c76) (w 0x1124376842707ea 0x148c26246038756 0x16042ca87b989ca 0x1bcc378883583aa)))))))) (q (q (q (q (q (q (q (w 0xb4c37785cb0532 0x1a4404784e30fb6 0x180c3bb827704ca 0x1b2c141863b10f6) (w 0xeac37684270ae6 0x16fc31585d48c07 0x175603d817f0b7f 0x6c04781090185)) (q (w 0x1bc10e82210213 0x90c11e806d029e 0x112443d884f02a6 0x76c40e483b8756) (w 0x6dc413820902fa 0x1ddc34880510fbe 0x12d4267883b04ba 0xbdc2c786eb0a16))) (q (q (w 0x6d42ae839f05de 0x1e3441183bf0dde 0x180c32d80d10fea 0x1b8c37683f50d96) (w 0x109c372863b0d7a 0x3ac42b460384ce 0xaec210829b011e 0xa0c437887b057a)) (q (w 0x20ee1d5844902a6 0x1f6c26f84dd0d29 0x21ec2108788909f 0x148c43348578756) (w 0x1934433c59509ca 0xa0c15f85cb0c9e 0x1924427864b0c66 0x215c213883b0556)))) (q (q (q (w 0x6ae0eb81aa9077 0x20ec2c082bf0c9d 0xfc4385483b90ae 0x20ec31b470b87ea) (w 0x180c133870b10ae 0x22761ec86469077 0x18bc0688823073e 0x215c01e80410c92)) (q (w 0x180c1d5883b0832 0x180c13a82670e16 0x215e26e87da9077 0xa640ea84f30425) (w 0x227e14182ab039a 0x220c14c88350dbd 0xeac43d84210f42 0x1b6c14186390c06))) (q (q (w 0x1b3c36c86bb10ae 0x109c133870b1076 0x1b6442b86db113e 0x180c41d86cf0d76) (w 0x1ea41ac42704ce 0x142c36445bf8b7e 0x6d41dd855d0b1e 0x3441df82ef1032)) (q (w 0x1394441489f8cb2 0x163c28584b5113e 0xefc0da855d05de 0x196406888190776) (w 0x1aec42b86db106a 0x99c38586cf0db2 0x180c13a883b084e 0x20ee28d84b4906b))))) (q (q (q (q (w 0x200430182bf0d75 0x862301c8350ae6 0x13cc14c805d03aa 0x1ada41ac2ab0f12) (w 0x172c2ca81d50f72 0xd1a3dcc5810532 0x181c0ef84bd09fa 0x16e427285e90d6e)) (q (w 0xbbc1788007096a 0x6dc2b083a30742 0x208c1df81b5037a 0x1ad42b986ab0f1a) (w 0x16e6271850b10ae 0x215c35a82830f71 0x1aa421386b30ae6 0x18d443d88350d16))) (q (q (w 0x215c35a82830ae6 0xeac35286a30d52 0x181e35984270d72 0x21ec355c2bd04d5) (w 0x181c1d586a30c6a 0xafc35246078d4a 0x181e30387b98d46 0x12d427985b90d15)) (q (w 0x208c2ae858f0a16 0x6d435488570d6a 0x3441df82ef0f1a 0x1c2c35986a10caa) (w 0x109c30186a10c0e 0x21241dc45b984ce 0x1bbc26e82f50c07 0x3140aa813f0fae)))) (q (q (q (w 0x18ec37081b51032 0x1454120460787ea 0x1b2c11288790c0e 0x1b8c33a87630326) (w 0x99c21386e10dce 0x643b146078b72 0x1d1c11d851503a6 0x2bc0aa8055056a)) (q (w 0xaac3c4839b00da 0x15613a85a705d2 0x1e241c383810a99 0x1f5e13a889b00da) (w 0x163c02a85810e41 0x54c3eb850b0a36 0x9d42d382bf084e 0x153202ac3ab10de))) (q (q (w 0x163c29188498a16 0x1a241cd85810b2a 0x15cc21380550b8a 0x171613a85a7057e) (w 0x4c429184830a99 0x54c2c085950a2a 0xec318864f0ec6 0x3ac2e2863d0c86)) (q (w 0x9d42d382bf0536 0x15cc14183ab10de 0x1d8c28b873a8907 0x16041dc870305ea) (w 0x109c285858f0aba 0x89443c823e8b8b 0x16bc03d489f8ec6 0x76c1e780f70b5f)))))) (q (q (q (q (q (w 0x82c102804f0652 0x201417b80cb0522 0xca62b9839f0fba 0x1f7622c84570ed9) (w 0x6dc1d183a10ea1 0x228640c83bb037a 0x173c1cf83a301f5 0x188c27286290e82)) (q (w 0x76c291852b0a92 0x1a3c441816503be 0xa6c14c88390b2a 0xeac2d382e90556) (w 0x16043688283022a 0xba4242866a8e83 0x1b7c2e28740890b 0x19cc36987d309f6))) (q (q (w 0x15cc24183ab10de 0x1f54266466b884e 0x220c0ea85370b3e 0xaac33585a50532) (w 0xeac4378153090a 0x1b4c3e986390506 0x15cc24186730d9a 0x181c2dc826704ea)) (q (w 0x1b3c02a86788907 0x16e413384830c7e 0x145444f40558c0e 0x1c1437a84838ec6) (w 0x18fc382889107ea 0x1b3c1fa867907ea 0x16e4133805507ea 0x1afc24140558c0e)))) (q (q (q (w 0x1b0431b88910d82 0x181c02a86bb0ce2 0x128412040558b72 0xeec0da88790aba) (w 0x1d8c3658819044a 0x196c1fa80d10cea 0x109c37086e70dc6 0x120e02a85b904ce)) (q (w 0x169c3eb82bf0b89 0x12161fa81530332 0x18bc3b180d11109 0xfd421384850c7a) (w 0xefc17888a0890b 0x18bc3b180d109f6 0x2244319863d0c82 0xfd4213848504da))) (q (q (w 0x1f7c2798696890b 0xf72250c2f50e32 0x142c25a84a101d6 0xbd42c787150e32) (w 0x6d42ae839f05de 0x34440c83bb077e 0x12141c283830cc2 0x8ea242c42707ea)) (q (w 0x1d8c1128879111a 0x1bd41fc80d11122 0x1214382865f0c7e 0x1bc0844485884e) (w 0x87c111806d029e 0x9b40a9823d0486 0x1b5c450850b0d1e 0x15741cf82f10b1e))))) (q (q (q (q (w 0x20641dd83bf036a 0x19643e980d109f6 0x1b4c31c86cd0da2 0x1214367842707ea) (w 0x53e15882e88213 0x1d7210fc5a709e6 0x9d410f823d043a 0x163c342850b096a)) (q (w 0x6d42ae82ef05ea 0x34440c83bb077e 0x224c32886790c62 0x120c08483ab0896) (w 0x109c02a82670b72 0x16e413381090ce6 0x203202ac48300aa 0x169c3c485950736))) (q (q (w 0x163c28586ab0213 0x109c15f86b90b02 0x1ab435085730c6a 0x1a8c02a86a50b72) (w 0xb3c365405580aa 0x226a133c0550447 0x148c036854d0156 0xb2c1668595011e)) (q (w 0x18ec1d5887b02a6 0x163c28580550b52 0x1bcc2c083f10ada 0x54e376842704ce) (w 0x99e13b82650f75 0x18ec1d5887b02a6 0x6a0a9c6cb00aa 0x34440c44838442)))) (q (q (q (w 0x21ec210886a890b 0x17c43544218756 0x41c3e282a7026e 0xfc439686670e16) (w 0xeac43d842107be 0xae431c805502a6 0x1b2a0a9c15300aa 0x145437386e1113e)) (q (w 0x54c37386e10ec6 0x23c16686ca8843 0x9dc31d86e700aa 0x8fa210c421049a) (w 0x1b41cd854d0a0e 0x1f4c43585a70a2a 0x128615c86d30c72 0x12822dcc6d31095))) (q (q (w 0x1540a9842104ea 0x19ca210c67502a7 0xae43e944a18572 0xeac225874f0892) (w 0x112e1fc84848893 0x12161b88373047d 0x1540a984490841 0x108615c86a282a7)) (q (w 0x1da224c44f07a5 0x216c09c8373005e 0x108435245c580ba 0x15602a81530843) (w 0x10241c4880f0dd5 0x54e227848d091e 0x54c41c87b30de5 0x17403184cf0dc6))))))) (q (q (q (q (q (q (w 0x75410882130086 0x1b8414c829b1082 0xa0c2b9863b0dce 0x6a303c7c50dda) (w 0x40406e8211038a 0x23c09b813904ae 0x1bac0bb839700c6 0xf8c24684930dc6)) (q (w 0x15430383df07ea 0x1bb431d86e70dc2 0x14541ac46078f8a 0x50415a8071047a) (w 0x1234096815902be 0xe4c06b88368cd7 0x1bcc1688461011e 0x19ac22781771072))) (q (q (w 0x18ec37386e11082 0xe4e3e286ed0ae6 0xfd424983950dc5 0xe4c303466b87be) (w 0x1aae02a84310d96 0x1b360ea88950425 0x1e3400d80c50f6d 0x1b340da81c50396)) (q (w 0x1b2c14c829b01d6 0xa0c2b9863b0dc2 0x1b3430386ca8d9b 0xad411d46078d56) (w 0x23a385c15b0d9b 0xe7409e854f04b6 0x854094806302b2 0x18ec3738055112a)))) (q (q (q (w 0xa0c376829903aa 0x1c2c038806d0ae6 0x18ec37080551082 0x4a635586cb0c0e) (w 0x96c2c088490b1d 0x1ecc04783890de6 0x5e40c7816b08fa 0x1bb41f886cb0252)) (q (w 0x4a6355863b0dce 0x4a423983930d95 0x222a094c0550c0e 0x20dc3858393818a) (w 0xedc3c6460780da 0xf240a9832d0402 0xe2437186eb09c6 0x123424784130812))) (q (q (w 0x1ecc3798839089e 0x15414c829b0c0e 0xa0c2b9863b0dce 0x1f1437681290d22) (w 0x1f1433586cb0862 0x1aae02a84310dda 0x226426784e506d5 0x16042c7850b0ae6)) (q (w 0x1ecc1b5c6ed0de6 0x1542e586070de2 0x1a44141863b0dce 0xca2396c6ab0252) (w 0x1bac27181530406 0x123420984090dc6 0x1ecc3798839089e 0x19ac14c829b0c0e))))) (q (q (q (q (w 0x1b9c37280550e5a 0x45414185730c76 0x54e35581290d22 0x1ecc2e5836b0de1) (w 0x1b9c0a98193031e 0x4a434882830c76 0x131a094c6cb0d56 0x159c25c86f109da)) (q (w 0x1b843758321073e 0x148c0ea863b0dce 0x54c20483d682a7 0x80e20987b082a7) (w 0x14ac300862d0c41 0x21343774329868e 0xca427e8501075e 0x1a442e584e30de2))) (q (q (w 0x92410186e302a6 0x20e42ca844f0a46 0x3ac3d986f30b02 0xa6414d860703aa) (w 0x18ec37386e500aa 0x10d421682830ae6 0x1af421887c50dda 0xb6404482d686d7)) (q (w 0x10c4376836b0b42 0x1eca044c6bd0252 0x1b9c02a85a90c0e 0x34c00342d78c76) (w 0x228216cc80501ea 0x116c07d83450196 0x16c42e7861905b2 0x188c31286290c4e)))) (q (q (q (w 0x1a442e581d70a56 0x92427e820302a6 0x163c075844f02ca 0xa6414d88390b2a) (w 0xa0c2b986e500aa 0x1bcc2c08473022a 0x1b8c43b820282a7 0x1bcc2c0815307ea)) (q (w 0x168435e857300aa 0x22435e812905ae 0x63c3d985a88113 0x18ec37380890326) (w 0x22636586bd0252 0xe6c249812b015d 0xada094c06d106e 0x5ac0b7815b045a))) (q (q (w 0x4ac13b808e8257 0x1b2c126863b0dce 0x1d4a044c08900aa 0x374241415380be) (w 0x1b441b823f01ae 0x9dc132808e8407 0x6f429281e6845b 0x177c3008007068e)) (q (w 0x1854314862d0b62 0x10b421a845b0c2e 0x1e620f3c249034e 0x142c11e82b5044a) (w 0x10c40f3424d8b1e 0x165441c844f049a 0x1b43d986f30b02 0x3b40da870b00e2)))))) (q (q (q (q (q (w 0xa6414d878d01e2 0x1b9437080551026 0xa0c2b9863b0dce 0x1a42126c65b01a2) (w 0x1e340ea8201104a 0xa0c2b98299104e 0x9340bc80d107f2 0x4ac116424d8cb6)) (q (w 0x18ec3738055049a 0x10c43e788228257 0xabc09586ca849b 0x22633a86bd0112) (w 0x56c28e85150f51 0xb34047806d0406 0x1b8402a86750596 0x4ae044863b0dce))) (q (q (w 0x80e25585630525 0x18ec373818f0f79 0x4ae09580890cea 0x17fc315861d0a21) (w 0x4ac36542d7868e 0xd409f80e68257 0x1b4385815f02b6 0xb2c166808f05b3)) (q (w 0x1b9c02a83ab0d96 0x19d409580890c76 0x10c4447844a868b 0x1d142c0809f0dda) (w 0xb3c16586f3011e 0x19d4044863b0dce 0xd140b5812b0cb6 0x16042c7412b8d96)))) (q (q (q (w 0x18ec3738266868b 0x226365812b0112 0xba2054c0a90f0d 0x4ae155885b0a86) (w 0x99e21883f11031 0xd1e0da878d0d89 0x99c1a385a70251 0x20dc38580c5036a)) (q (w 0x1b6a094c78900da 0x99c42c81bf0a36 0xba4096848c868f 0x4ac1a386d90b4a) (w 0x5241ab8423035e 0xb740ad80c501ae 0x20403f806d106e 0x94c16e412b8252))) (q (q (w 0xb760ad823f02de 0x84c1a3c4f30db5 0x99c1df81b5094e 0x152a1b5c3f10862) (w 0x1b3c1ce8857068e 0xdac06281330816 0x1d8429182dd00e2 0x21c42ca81d501d6)) (q (w 0xd1428582990536 0x1aec36f82830b02 0xaac40084730862 0xebc2d386d8875f) (w 0x1e8409482ab05d2 0x13942a543af8256 0x1efc427839d0db6 0xd1428586bb1106))))) (q (q (q (q (w 0x1b7c2c085950a46 0xb7403888010862 0x10c436f83450a16 0x4a41cec6d900aa) (w 0x2241d7812b0f42 0xbd4258448380aa 0x1b3c0df84df0973 0x1e8c2d8c68f0db6)) (q (w 0x4a428585a70a36 0xbd419645cf875e 0x139436b86db0792 0x123c2a484090712) (w 0x1b742278523091a 0xa6c2e588710b2a 0xa0c2c083f509c6 0x1aec36f868f0d9e))) (q (q (w 0x173c2d387a31002 0x4ac3d083af0906 0x4a604480550252 0x1b7a095c4310b1d) (w 0xebe36c8431068a 0xf2621884df0fb5 0x120e14d81651071 0x146c0a9885b0b61)) (q (w 0x6bc28582e90a86 0x20dc06b814906ae 0xae402a815b0586 0xa9c435806d0582) (w 0x1c62094c0890252 0x84c26784f30fb6 0xaac420829903aa 0x15cc21882830dee)))) (q (q (q (w 0x166c272882c8a87 0x1a5c1e487190a36 0xf2638b82830a86 0xf242a1c5a7091d) (w 0xf263698381070a 0xf2436082b90da5 0x4a604480550252 0xb661d582d90f11)) (q (w 0x196436c80d106d5 0xa0c14c81d5075e 0x15c108436b8ae6 0x1b6413380e7036a) (w 0x56c0af80c5017e 0xeac1b587a100da 0x15cc141829903aa 0x129c1a3854886d7))) (q (q (w 0x3442188267077e 0x142c33386590db2 0xebc2c085950a46 0x8ea1a3c5730dbe) (w 0xd5c00683c98456 0x99c0a480e7036a 0x57c06280bf0db2 0xb24163806d02b6)) (q (w 0xd1a2cdc3ab0f42 0xb642cd836b05c6 0x142c16e806d073a 0x4a416c859b075e) (w 0xb6435d80550112 0xb76094808900aa 0x4a4044805505b1 0x1b6c10f854885b3))))))))) (q (q (q (q (q (q (q (q (w 0xefc1a282f50a16 0x344076878d03ce 0x120c23986590d9e 0xdfc29185730506) (w 0x123c1ca8417078a 0x165441c844f091a 0xa6414d86df0b02 0x87e14185730756)) (q (w 0xfe424983950cbd 0xb8c10f83df07ea 0x72c1e4421f9102 0x5240738357001a) (w 0x1b40ad815f017e 0x87c3d082c9058e 0x16b4003400d8756 0x22402a800c843f))) (q (q (w 0x3616c82dd0252 0x22400682b11101 0xb6435d82dd0252 0x56405e83dc801b) (w 0x884037801b027e 0x1c54285823d0486 0x208c2ae839f0256 0x6d41c186f7070a)) (q (w 0xb76079829c85b3 0x20e42ca80ed03cd 0x79e40982990536 0x1e3416c85430e2d) (w 0x19841fc80d10da6 0x341c283810d82 0x36094808900aa 0x3416cc2b90111)))) (q (q (q (w 0x2fc01a80e6868f 0x142c0ad815f0486 0xb1443583af00da 0x4a404480550756) (w 0x2022094c347001a 0x1d640ad815f0846 0x169c161886b00da 0x22402a83470252)) (q (w 0xd1c369400d801a 0x169c3d1400d801a 0x3415f86888253 0x15cc33843478112) (w 0x1f6c267821886d7 0x174218868503aa 0x1e2434188350532 0xa0c15582e90b4e))) (q (q (w 0x13f43b38686873b 0x12d445084cf09ca 0xefc2b082ef06c6 0x1a0c218812b1046) (w 0x6fc342851b0212 0x19ec2c0878d036a 0x2440ed85ae8213 0xebe3c482990536)) (q (w 0xeba1d6c3ad00f5 0x19b408480d30196 0x120c33d8115073a 0xe761b586710506) (w 0xfd433c81290d05 0x1541a3839d07e2 0x22415c800d0112 0x19ec21881e68253))))) (q (q (q (q (w 0x1a120f3c5810506 0x142c17784a70d92 0x19b40f38345077e 0xafc34484830212) (w 0x3443c681b50506 0x3404481290ca2 0x224c006836b0ce2 0x19f416c8129001a)) (q (w 0x11942464089801a 0x135c36741098b4a 0x22433941298dba 0xbb4191400d801a) (w 0x79e1c3853a8113 0xc9216cc2ed0641 0xe14237432185da 0xc961c284708647))) (q (q (w 0x11b2188c2eb0621 0xfc0fe4347870a 0x7ee01f81fa83fb 0x43a1b5c2510ebd) (w 0xf4089410f807a 0x19e01d80668227 0xc3a032c03b00c9 0xe1c127430f85d6)) (q (w 0xe76276883e849f 0x11721d7c37d08b5 0xdfc29543c986fa 0xde61bc838e88b7) (w 0x1e0a1c7c4f10ef1 0x13cc3ce445d854a 0x11be26887ca88db 0x21ca19fc411067d)))) (q (q (q (w 0x13dc41e447189d2 0x14ae1fc88268907 0x201229dc08b0f49 0xdfc194454387c6) (w 0x166e42a88648653 0x1ea003c5b5000d 0x171c03d45ad8b86 0x16be30783a880f7)) (q (w 0xea22d8c6110751 0x18b42f643a98c1a 0x87e316821e8b6b 0x17da2e1c62d0f69) (w 0x18a41d445c78c52 0x173e31385f08753 0x17ea003c627000d 0x186c03d45df8c36))) (q (q (w 0x16f62f485bc80f7 0x176a2e9c5e90ba5 0x17a42f145db8bd2 0xbae175801a8bc7) (w 0x6a1a5c34b0035 0xd5400d42ed85da 0x17a637b801a86ab 0x6a2f6c6f50035)) (q (w 0x1a4c00d45f18d4e 0x17ee381801a8bef 0x6a2ffc6ff0035 0x1c0400d46018cee) (w 0x183637d801a8c0f 0x6a307c6e10035 0x197400d46118d7e 0x6e37e801a8c2b)))))) (q (q (q (q (q (w 0xd6200bc01706b1 0x641ac400f801e 0xd6631e83588033 0xc6a18cc37b0631) (w 0xdec18e431b86f6 0xdee32185e8863b 0xb62044c3830111 0xe0c19042d98706)) (q (w 0xdae01f836a8643 0xd62176c04105d9 0x18fc2f643598c86 0x17b631a85f08bd3) (w 0x17ea2f8c6330bed 0x192c2ff45f78c9e 0x17fe31886008bf7 0x1832300c64d0c0d))) (q (q (w 0x191437c46078c8e 0x183e31d860e8c1b 0x1852308c6370c21 0x192400d46158c5e) (w 0x14ee042853a8037 0x183a2e4c2c70b91 0x1b9c1108225002e 0x18663738225001e)) (q (w 0x146c00c800f03a5 0x186e11f823b0a2a 0x23a039c03300e5 0x187610e822106f6) (w 0xa6a310c0170c19 0x6fc34246258506 0x101408946278cda 0x159a314c139025e)))) (q (q (q (w 0x16dc2d7874b0932 0x16de22884531056 0xa1614282870b65 0x18ae02f8399015d) (w 0x5160a2845f0849 0x18b630a83ed0c0d 0xfee38283fb0e2d 0x18c638b83fd0cc1)) (q (w 0x44a31ac06d0475 0x2072060c16d0182 0x3cc375411383ae 0x44e0ed811282db) (w 0x17fa310c0190c41 0x1dba31ec019002e 0x17b2322c019002e 0x183a32ec0170032))) (q (q (w 0x197e00c8017001e 0x1972335c3a30775 0x3b405d465d801e 0x11410340bb8746) (w 0x46c025881c8cef 0x5f409046938242 0x11543b646a78096 0x3c32246ab88a2)) (q (w 0x1afe17a87f88c8b 0x15dc3d344e189c2 0xe341c586aa8aef 0x1aae17a84ac871b) (w 0x1b1606580d30ea1 0x6400780170c21 0x3ac08e46118d82 0x125426a84aa8d93))))) (q (q (q (q (w 0x18f6007863c89ab 0x188232fc6e70cbd 0x10a41dd4621801e 0x2fc07346e18742) (w 0x6400b85f08deb 0x164a37bc697001e 0x6021bfc37f06fa 0x58c2cb41818b7e)) (q (w 0xe8420d83ba82c7 0x165c1d7c3af0b7f 0xeec1b083bc8df3 0x1bf61b183be8df7) (w 0xd761af835d077d 0x81a37fc37908f9 0x6e4255470180a2 0x1c2e0df82028e07))) (q (q (w 0x18821e6c5710799 0x69c10446218e26 0x1bc01c472d8416 0x1140e0820a8e83) (w 0x1d4e18c84be8e9f 0x1d6614c81130535 0x1c0a3aec6fb0ea1 0x14419947038932)) (q (w 0x10de30284368ebf 0x1652302c3ff0e0d 0xe841dc45278a4e 0x1d8622888388e0f) (w 0x1cb23b1c4fd0b29 0x1ec10f85e704be 0x7043fc407b8b82 0x9d400645c185fa)))) (q (q (q (w 0x16ca3bcc6a30bcf 0x12fa3c1c7ff0932 0x5841fb47878ac2 0x91c10247998fbe) (w 0x59423c42058492 0x113c41c424782c2 0x1e9613987568f3b 0x1b2c3bcc6390ef1)) (q (w 0x1d40af47a98daa 0x1ec6280856680eb 0xee23bdc3e50ef5 0x7ea3dac4a90ac2) (w 0x15e42cb47bb84b2 0xe9c3a847bf8b02 0x157c2ca43a7874a 0xc642e387fe8abf))) (q (q (w 0x9a613e82688f97 0xa4a114c1b10451 0x944114427d8386 0x11360ca844c8453) (w 0x396072800b01d1 0x12ea074c74b0be5 0x10bc36247cf862e 0x6fc26a46c58852)) (q (w 0x1f4e1cf83ca89ab 0x163a05ec0bd021d 0x2cc07c410f8ab6 0x8ec282822a8fab) (w 0x34441145058486 0x6fc25847d7873e 0x201608784a88fb7 0x87a194c41b0651))))))) (q (q (q (q (q (q (w 0x1d42404c0c9019e 0xf3a406c50d0372 0x80408e480f8aca 0x76c0eb87548403) (w 0xf4618b83d08eab 0xf2a412c2710a91 0xdbc1874827862e 0x11c412180330ad2)) (q (w 0x1a8c416c51b039a 0x1b6c34786cb04f6 0x1b3c09484dd09c6 0x1d6c3dd88208253) (w 0x169c1ca854e906b 0x23c1c48794907b 0x5e40c2819508fa 0x1b54339800d0862))) (q (q (w 0xe3c28d86d90ad2 0x1b4c31c86a304ea 0x11b4152836a871f 0x20ec11e8339042a) (w 0x9ec28d81cd0a96 0x154419c877488db 0x79c11585a30362 0x20ec11e850704aa)) (q (w 0x1a8c28d81cd08da 0x1b7426c868f04f6 0xe3e09484cf071e 0x1652236c40307a5) (w 0x14c436f87958b02 0x15dc36b483f8a46 0x210636f85811042 0x20f436c854f0b46)))) (q (q (q (w 0x16042bb484984f6 0xe643d088409097 0x20fc41e86d91092 0x1a3c13d86d30c72) (w 0x1b6c26884df0dba 0x4a609484cf071e 0x1b2a1c7c5230f29 0x61404741298252)) (q (w 0x7cc271868e8c73 0x133c41084c50d9e 0x1b5c35d86df0a62 0x15c42b9856d0dba) (w 0x1312094c1290ade 0x14b4410483d8a5a 0x18e60ca8638907f 0x4da420c1bb0b65))) (q (q (w 0xbfa424c2a90206 0xf622d5c5ab0bd6 0x21aa2f5c107080a 0x125c3c1484d84f2) (w 0x16bc2c385668f07 0x158425445af8ffe 0x31c149484f877a 0x163a42bc1bf050e)) (q (w 0x80414e4859903e 0x219605f84248403 0x21ce1c1838507b9 0x95e12982570365) (w 0x74a31ec67d0c79 0xc4a33ec00b002a 0x7dc1514313805a 0x334023812090f3))))) (q (q (q (q (w 0x21ee030821a808f 0x79a440c0630435 0xe142cf41e78a06 0x10c10d4883870e) (w 0x222e0f982a2910b 0xa8a3c3c787079d 0x164a446c03d007e 0x5cc151488f8b02)) (q (w 0xbcc17c875082e7 0x134c24a88109127 0x42e08583dc9023 0x44216cc04105b1) (w 0x13a42644111911a 0x1136226886a912b 0x1f2e22984510f95 0x21ea44cc2f50779))) (q (q (w 0x7cc44a487b84f2 0x125426984aa912b 0x6400b85f69137 0x70c256489f8e42) (w 0xc5c38848a185f2 0x228e11282b68e23 0x1aae24a84d30d55 0x227e390800f113d)) (q (w 0xc82044c0410111 0xdbc03943218082 0x1916369864480e7 0x20fa32ec6ad0cb9) (w 0x1fc29d483f89d6 0xf361f183cc8a77 0x2ea269c4d30ff9 0xfcc3eb40bb8516)))) (q (q (q (w 0x139e27388348faf 0x1db23c2c88d0f09 0xa94226467b8cf6 0x1f2e1be87ca889b) (w 0xe323eec37d0fb9 0xdf42db438d86fa 0xe0c1c384c686fb 0x2ee06480ba8b6f)) (q (w 0x4ba3fec2711059 0x1092416c2ab00ba 0x14b428448358282 0x572296c2250a2a) (w 0x71442148a58282 0x6f40db85b29087 0x22a6028811e914f 0x1a60ca806902bd))) (q (q (w 0x1842455c21d0475 0x1e22456c445087a 0x1454112823f00da 0x22b435d86a104ea) (w 0x18dc36080550d86 0x1f463e882e8915b 0x47a457c03102a9 0x90a458c17d0096)) (q (w 0xfd442748b380de 0x89c15b48b585ea 0x147428a8610844f 0x1b40ad87470282) (w 0x22b431b86c10f12 0x184635d86a104ea 0x18440ca87890d75 0x19aa308c6370d82)))))) (q (q (q (q (q (w 0x33c2e048ad8192 0x22de06883ba819f 0x20a23d6c1410f59 0x147430d4829809e) (w 0x5bc047461b847e 0x71431a82b704ae 0x142231ac2210026 0xb6c12b825b0472)) (q (w 0x1ecc15b816f0f7a 0x1c403680190f12 0x8e611080130f5a 0x204a12bc0f31151) (w 0x18d430d48a98506 0x8e400987ad045a 0x8e611082b702de 0x165a31ac1ed1085))) (q (q (w 0x155414c47ad908e 0x15437445558ac6 0xa7c2ac82969087 0xd240c8863c852f) (w 0x18f214fc35106a6 0xd4c1a482b502b6 0x1c522acc42706a2 0x47c07580f307ba)) (q (w 0xa7c330805107fe 0xe0c1c2855902f2 0x1c142c0858f0dce 0x22e638e85b709d6) (w 0x22e4441c8830e41 0x7fc0fd85b70a82 0x1b0438e850b011a 0x148411986d30442)))) (q (q (q (w 0x2361a983490936 0xdea45cc5730f15 0x56c0af813f01c6 0x22f60ea88b89177) (w 0x23434b84ed0b6e 0x16da046c6c10e3a 0xd4c28d84e50452 0xe1c1c184c28453)) (q (w 0x230615c86e6917f 0x8a43698719011a 0xedc349408d8e3a 0xa72114c377076a) (w 0x8a42d5828b01da 0x15640bc829f0cc2 0x1604294858f06c2 0x1c0c0e081df0afa))) (q (q (w 0xc9c25e846f0952 0x1c6424a84b709f2 0xafc390857d099e 0x16ba114c69703be) (w 0x3b407983a9000e 0x66433083fb0236 0x107431e8179053e 0x6ec14882f30ab2)) (q (w 0x134c25488a10b1e 0x1c14141856708de 0x1c842c0822909ee 0xd441a98349057e) (w 0x1c6424a823306ee 0x2304360857d099e 0x234373850b0a36 0x221434b42298da6))))) (q (q (q (q (w 0x11bc14884d50242 0xb9c14f86610c62 0x109c31e88bb02f2 0x160409587130b1e) (w 0x168c2d387210e2e 0x1c6411488550dce 0x8c411782330a36 0xd441a983490442)) (q (w 0x23604686d30a16 0x8a631e8199091d 0xe141a4858f084e 0x8be1a883530702) (w 0x16da046c08d0d59 0xe1c266423189da 0x164416d42338706 0x1c740f986c085cf))) (q (q (w 0xae43c586c0876b 0xd4c1a486450dce 0xed220ec1d506a2 0x1a5c20e856f0ae6) (w 0x10761e98714876b 0x160432282cf0e41 0x12f61a883530692 0xadc09f81b306f5)) (q (w 0x8ec322863d00de 0xd4c1a4846f036a 0x8c438e82710a16 0xd441da851b0e32) (w 0x23604686970d5a 0x1ab20d9c1bf040d 0x22fc38e42318a36 0x134e13a86ac876b)))) (q (q (q (w 0x1c640df846f0e31 0x2342858231076a 0xa7c42b8660876b 0xdec03780e302be) (w 0x10ac449863d0162 0x12c42c78497084e 0x1c4c0df87030956 0xd4c1a487170256)) (q (w 0xa7e382837706a2 0x12f414f84bd045d 0xe1c27584cd03ee 0x1c72117c4cf0706) (w 0x8be117829f89aa 0x1c5a14fc29f0e31 0xe141a4812b0452 0x109c1a883530702))) (q (q (w 0x1c5412b86608453 0x100420783df02f2 0xe041c28489091e 0x1e34059862484af) (w 0x125c17c82f30ea2 0xddc0df84ab0962 0x150411786c10ae6 0x142c04684cf0e06)) (q (w 0x10ac1da84eb0e0a 0x8a438982570e2e 0x1b042c0858f084e 0x142c0468541045e) (w 0x220c1da84eb0e0a 0xd4c1a48521053e 0x2341da85410e32 0x3ac14b408d8a16)))))))) (q (q (q (q (q (q (q (w 0x8c404686e68453 0xe1408383dc811b 0x212c38b422f8706 0x1c52118c2c50e42) (w 0x1532117c231045e 0x8bc118c5a709a6 0x8be0468381070e 0xe0404683870461)) (q (w 0xf7c1f6841c84af 0x81a14fc383070a 0x1ec148820b048a 0x47c0bd80c7019a) (w 0x1c1402887df1162 0xf4c1ee840301d6 0xa7c1c18377070a 0x1534172800c80f7))) (q (q (w 0x190c1c0838704ea 0x1c4c35686e7011a 0x198412b871700f6 0x1ee26786e7045e) (w 0xb14117c84b0e41 0x95c38b807b0e2a 0x8cc38e407b8dce 0x1ec36081d503be)) (q (w 0x1b9c15f822e8467 0x1c541148872845f 0xd441a48645045e 0x8cc03d86c106a6) (w 0x1ec118871680f7 0x1b9c0468381070e 0x1fd4148879080f7 0x20e2114c43105ea)))) (q (q (q (w 0x159c05a822f86fa 0x143c28688a1051e 0x160424a856f068a 0x1634148889a8463) (w 0x71411e42318462 0x22c041837b0c3a 0xbc12140838c86 0x36c31e408b8396)) (q (w 0xd4c1a4808b0106 0x15dc38a408b86a2 0xe1414186c10216 0x8ba085c5810706) (w 0x8be1a2850f0a1a 0x114c1e842338b02 0x8cc21584330b5e 0xa4c0dd85b3000e))) (q (q (w 0x4fc06180eb0216 0x12542b783770162 0xd441a9863d0c8a 0x72c459410b8692) (w 0x18f408580830467 0x228435686450116 0xd2411487130462 0x125434b835106a6)) (q (w 0x169c390871707f6 0x1c74382854d0b46 0x13b427b827b0e32 0x1b9c03d869709e6) (w 0x133c0468381070e 0x20e0ef829680f7 0x1b9a045c0ff0545 0xe041c3854b04ea))))) (q (q (q (q (w 0x1ee356807b011a 0x1ffa046c1b103f5 0x19c108410b914e 0x6c6136800c80cf) (w 0x11ea0fdc74b0bf9 0x192114c47906be 0x10ec41a42318146 0x1114296865e84af)) (q (w 0xa3e33a86a5087a 0x29e05380ad0431 0x85401680290785 0xd40af40298396) (w 0xa7e038823b090a 0x1d1216dc21d05b5 0x1ec047434980f6 0xd4603d85c8811f))) (q (q (w 0x1ef21a9c07b0f11 0x1ec3cd437780f6 0x9ae03d826a86f7 0x1e121c0c07b0f8d) (w 0x1ec116438380f6 0xe1603d8870845b 0x1eca1c3c07b0f41 0x1ec05443b580f6)) (q (w 0xfb603d886a8153 0x224200cc07b0031 0x1ec13143fb80f6 0x5e03d801684c7) (w 0x9a2007c07b001d 0x1ec31c426980f6 0x113603d844c883b 0x8e225ec07b1099)))) (q (q (q (w 0x1ec3e8423980f6 0x148603d861a89a7 0xf2203dc07b0f01 0x13121e4c47d0836) (w 0x1041ec45418a62 0x15b43794559807a 0x172600c85e88b6f 0x16dc2b982230d79)) (q (w 0x4460fb81108447 0x15b440087330445 0x64007860083ef 0xb1411145b7802e) (w 0x15cc11186110c37 0x186c338422383ee 0x7de11181f70ae6 0x88e27184df0e19))) (q (q (w 0x5c00780190035 0x5c00c86068c37 0x27c0d1461d801e 0x5a60ac815d02d2) (w 0x186a0d1c3610659 0x184433846318282 0x14de29b84cc8c23 0x181231cc1bb0e95)) (q (w 0x1104084460587f2 0x183a084c4010332 0xaa4445463d81ae 0x198602f808e8c87) (w 0x2b62a380ad0a91 0x54e13b818f02a5 0x17ea349c2690e85 0x1a5e00780170032)))))) (q (q (q (q (q (w 0x23a356c18f011d 0x4cc09c810500ba 0x1b4e00b86148d83 0x2092373c0dd0e81) (w 0x624047470589da 0x1c5616087138336 0x1b4a38bc5690dd1 0x442369c00f0032)) (q (w 0x97411d4111802a 0x1c6607f87b68477 0x1c7606b80dd0c19 0x49e0b981270d25) (w 0x5ce0f984ed0991 0x180e17a86030fe9 0x138424b84990d89 0x6fc17a84ad0c06))) (q (q (w 0x13861a383dc8933 0x181a362c0df0e39 0x8e41c080091096 0x15da1c0c0df0e32) (w 0x8a421485c30b0e 0x114c3e9471988f2 0xc742ef85e08e3b 0x149c41545df83d2)) (q (w 0x114423b832d05e2 0xeb418e85810b2e 0x175c2ec85db0b8e 0x1b941e284b702fe) (w 0x20e20bfc3df09c6 0xeac20a817f08aa 0x5fe37686e30de6 0x20a439685df0411)))) (q (q (q (w 0x5fc03c8097009e 0x105437183c509c6 0x1bb41ef84b7052a 0x129418040798756) (w 0x1bec3be8001016e 0x16d42e987d501f2 0xc6c0b085f50bfa 0x114c1cf871d079a)) (q (w 0x1e4193840b0dd6 0xf7c25b8295022a 0xb5a000c6ed0de6 0x11f4228838b0a4e) (w 0x1604218812b0b2e 0x1bcc37284990002 0xf7c37686e309c6 0x11f427e838c80f3))) (q (q (w 0x10c409588390b2a 0x1bcc00080790b02 0xf7c37686910dc6 0xc6c38c85f480f3) (w 0x102c37584530e3a 0x12dc0008079064e 0x1bcc34883df0dca 0xa3c1c040018dda)) (q (w 0x101437686f30d4a 0x19d400086e90d96 0x1e62b486ee8003 0x7cc151888d024d) (w 0x2cc06a40b78552 0x605b80008167 0x90a05bc4530799 0x1d3404740f9845a))))) (q (q (q (q (w 0x1982093c011027e 0x205c41c41618076 0x5fe083840b0112 0x1baa196c8170b2d) (w 0x1bb40bf83819096 0x3e2000c0010de6 0x1e9c37540f98a36 0xe2e40b847882ff)) (q (w 0x1ab2196c55d0659 0x15742cb44778306 0xa8410c44998796 0x984137808e894b) (w 0x1baa293c1c50422 0x165c227845310c2 0x1baa000c0010b02 0xe641a0455d910e))) (q (q (w 0x126618b84988b6b 0x3863b980e105d9 0x1b9a000c0010dd9 0x1bca2e9c30b03a2) (w 0x1aac39d40018002 0x1ad417a86a88baf 0x176e17e84ac8bb3 0x161c14c81db08b5)) (q (w 0x114c2bb87c90aa6 0x1c7418d85c70c46 0x130c0d687ba8aa7 0xd9425841ad8992) (w 0x7ee0fd831a8bbf 0x11f418a88290ba9 0x13f4291838d099a 0x4ac41c8595048e)))) (q (q (q (w 0x1b8c27185810862 0x1bc431286e90dca 0x1e2c0ed81d510fe 0x154c37545d587be) (w 0x21fc2ea83270816 0x408a86bd0dd2 0x114c3df455387be 0x178636187230bab)) (q (w 0x18f2080c1010f6d 0x154c34845fd81ba 0xcc18845538dda 0x1a342ea869a8c7b) (w 0x154c202855c8cc3 0x35c08045538dda 0x16602c85d28203 0x12b22aec1c10bb5))) (q (q (w 0x5a2e9c3b70f06 0x2ca2edc13f1146 0x5bc0a340b383ae 0x5be065866a828f) (w 0x20e2335c30b0969 0xada346c29b108e 0xa0c3464147828e 0x16040bf86bd0d1b)) (q (w 0x18920bfc0010aa6 0x5fc37645538f5a 0x98613088aa82ff 0x9f2312c7770485) (w 0x137430146ab81a6 0x134440546ad87e2 0x1bc0e586248dcf 0x1bac080860f0c4b))))))) (q (q (q (q (q (w 0x142c11c859708a6 0x19d4365812b0d4a 0x5fe374817f0b02 0xe0237dc74b0b61) (w 0x1a343754381880a 0x1af40bf884b0702 0x7b410a40018002 0x4376417f838a)) (q (w 0x7b62fa831a8003 0x2142027c04f0ea9 0x437941ed83da 0xff433386628003) (w 0x177e1b085de8703 0x199e45688a70895 0x1a361bb82770ead 0x1c6614283a90acd))) (q (q (w 0xde402985bd0c15 0x48404a835d0656 0x14e1f983bf08fa 0x1bb432d80d104cd) (w 0x22b408540958002 0x42e1f980d10dc2 0x223c20c80890891 0x12d427e84e509e2)) (q (w 0x129c1b186ef05ae 0x1b841df86eb05de 0x1b94095850b0fae 0xfcc218858101a2) (w 0x6d4376865b0dd2 0x25600086e9012a 0xc72195c4f10a95 0xcbe197833509ae)))) (q (q (q (w 0x163a12ac255035d 0x14342c7435d8a1e 0x144271820a86f3 0x112628d855087e7) (w 0x30a019c033061d 0x209a061c13f02d2 0xee20b4c39f07c2 0x110c2ed430f85f6)) (q (w 0x14410443b98876 0x4fc1dc81588413 0x16f61a4815a8773 0x1722305c13d0459) (w 0x1fda2e4c017001e 0x10d41ae43e187c2 0x236128808c86bb 0xe02128c36f0c79))) (q (q (w 0x66c416438188e6 0x1b862bd88108c7b 0x134a0b4c57b02d1 0x4c29344d38b46) (w 0xcb62ab832c8a4f 0x12e22a9c1f70aa5 0xfbc30144b989ba 0x15e42af88128aaf)) (q (w 0x15e609f86008abf 0x1c32301c50f0951 0x176a38ec4d709a2 0x1cb62228721887a) (w 0x38c30a40c38186 0x124027473381b6 0xde01b82ea8093 0x3cc2af84cb052d))))) (q (q (w 0x106c1d283ca809f 0x106e4078812874b 0x6a265c2510785 0x57a2afc0db01c6) (w 0x7dc04a473b81c6 0x106e079841a812b 0xa6c0f181e11039 0x2430a41e38532)) (q (w 0xa4442746158022 0xbd41fa84dd0972 0x1c1e21687068e83 0xca3a2c2390c01) (w 0x9942de403386de 0x235846a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144037463540572278),(3,220454363217924),(6,792728652911525973),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(20,4706063786954326470570747131904133),(25,116561655931021),(27,887299847174111366),(35,396356901530705925),(36,193140711054053807001964789769),(39,70126220825193096992448537),(41,240188176051341563911030865924),(42,1810517),(44,8449514104402369257605),(50,756688309946753156),(51,4056937535863762914958918949142660),(52,8117436673481881297029),(57,108312365498509),(58,544755278848768290661585780868),(60,14295760996),(61,869292046204256390),(65,56628540153878),(68,15436677319),(69,828762947891437715),(70,100067035119783),(71,95668115996806),(74,1144037464883069055),(83,8560230603689764896913),(84,11879587974),(86,1153052362330144913),(89,207990550842772254959538970628),(91,572010484829167638),(93,382836206641291283),(94,819742003801809045),(96,117659959255191),(97,4543787171710048949956116472823955),(103,31435797948646747076239365),(106,3099206139966084235268),(112,4320650957624447180485462869581960),(114,116558702772373),(116,178672921362436),(124,8449387998665067561094),(126,716157013416116371),(128,968376734759198867),(132,9408852905719825440925),(133,2150175606163128577663295836954649),(135,7248568412),(136,8523359633541422145688),(137,193135270371347692210505252868),(147,463042169349179571497212215443),(148,12483108952),(149,67077457846357),(162,8302025745498272915603),(163,981887534513750162),(167,77378373718300619548393624),(169,905318643394617489),(176,905319193217540233),(177,572024230804463647),(180,463922444504834121),(182,963875877064744983),(183,50583441154067),(185,127006882062505),(191,70126220726139199461548168),(192,3542126168214151086096),(209,31435502800738821360656454),(213,29620711947609596695445539),(214,8560329690579020873893),(215,71335257271255916770336908),(216,7121222428106893082709),(217,468429889335509000),(241,292184981989144622545105977348),(243,1144045712898310318),(246,970580657874948922719985008662),(251,119),(253,3763460089244863840260),(254,1035927981531652258),(256,2393542227302386215730607370190868),(257,486445941138948116),(258,499956736397221924),(260,3837251556495415623705),(271,216056316706820),(273,125357748199465),(275,129205166956698),(276,436900846807654432),(278,97318390186118),(279,21103969179241563213517400557677068292),(280,756693258285949060),(281,8707655931444424056965),(282,557139515129426543858177753222),(284,102815948365981),(285,779216205030457393),(291,436899747295649815),(294,486442091976237076),(295,1076457628526428294),(296,125357748953229),(298,591806674035683027318484590732),(299,1013431976647418013),(304,6899870508621260685452),(305,869292046472691846),(307,53332018495508),(308,97318121750662),(309,106114751643782),(318,55528692809733),(322,26642636804),(327,1040453024253214907),(331,3691298838),(335,61963942288379895728021637),(363,4021867644610805350476),(364,14362935495),(365,76773873937526454549307550),(366,4353823444802960932889),(371,864791195691499647),(373,887298196832829572),(374,109412279795844),(391,3726656682439264059469),(392,1026932878649892996),(393,1026937276964839561),(396,179226167279687),(397,179227241021511),(398,179227241136199),(400,15436792007),(401,1144037465621446814),(402,1144036915530088606),(404,33551602663468981058895918),(405,8781713154505847677104),(406,968382781603176531),(407,98530701312902803938115592),(415,8560248627436069265541),(418,8523710556),(419,1144037465621479582),(420,1013405584475791494),(421,923326993851793540),(424,77077581325616839629414534),(425,106115422617734),(426,986377388634980484),(428,128657491853447),(430,67076987985997),(437,126456052408487),(443,102816619298950),(444,67077390770268),(445,842261651340263558),(446,1416263397510015110796392331549878651709440004),(447,69827176611919),(448,116558433886297),(449,828762947555868816),(450,1144020417888829534),(451,140200685731974),(453,64987068390532783717154848),(454,38387305919409498815537198),(455,16040058998),(457,11074183223),(462,15503581353),(466,4353850486194484994118),(467,32039744327098153717481476),(468,14647120165776485146642),(470,1805986334616305680),(471,866587045224714681586307809300),(473,8560262142083443769353),(474,140200283078790),(476,68008977214817165452148883),(484,7099155351487940967603626408411166),(486,51682885672982),(488,35667112131297494144983062),(493,7969714099905477402633),(496,454911396825079828),(502,106115154182278),(505,328789163828871193),(507,3136275277845557878804),(509,869297544299389062),(525,4353827965996116664345),(526,869290396399935622),(528,1499308),(539,32040076413534074370113612),(548,9445777926760881848493),(549,50583239426073),(550,9445602261084029558918),(557,1648378493627318318),(558,8560158545546373832840),(566,999917329072070854),(567,59380540940324),(568,8707903660212067082409),(571,783714856385847430),(577,905324691513983121),(578,995408229403304106),(588,38387748668288316323061833),(592,12953510044),(594,70124486763723117422633096),(604,486444290798067748),(606,869295345276100742),(613,68916889258320926084333709),(617,1148524020200898694),(618,59380540940329),(624,76775054668776904028569750),(627,69823915659915026832359586),(642,56221544649715656311455884),(656,8043573144790947397772),(659,55616971036922052972101768),(661,46731391868936),(662,129208119943341),(667,1148547113099509926),(668,1044961020786016365),(669,12550676639),(672,140203303690406),(673,50583374045204),(681,972895725535838263),(682,6644228134),(683,31435797989182994966454308),(684,14497276039),(686,3837377684775725506565),(687,8265100700813488201824),(699,69827176439895),(700,69520134439794206617665638),(708,3691397142),(716,4706014259377751952948559950749830),(717,633895425966095133300089233584),(725,25390246441303525124358148),(726,1783468336479453200),(727,4460688068079215394915491723459996049100652562),(728,15052948535398095282194),(729,218255339962372),(730,8560262138234951311496),(731,1053968771273293926),(732,102266259619984),(733,1842015131635269648),(735,427891998285537300),(736,31435797948646747076198405),(737,1769972933713313868),(738,300845505733192607123278528083850012336273),(739,3252551),(740,1053962173263970376),(741,56628540227625),(743,3285317),(745,141574248029044133402887666312060778725380),(746,69825498636343),(747,76775201828336747751743524),(748,1026930677746671685),(749,8043699253277296402579),(751,468429892825489444),(752,7896161326732772384852),(753,3350823),(755,869289846576824405),(756,900808995714924616),(757,968391031162069145),(758,94568872820868),(759,450582),(760,756693807639068712),(763,1144003375592931454),(764,3285319),(765,1026909785281298532),(766,864780199434330261),(767,89070912028804),(768,1035916984536039526),(769,468429893161033796),(770,116561655046169),(771,963859390498111574),(773,6899879515819710046342),(774,954852191243370580),(775,105563989098628),(776,12953501750),(777,9445795929614049476777),(778,89070643503128),(780,8043699256027015127211),(781,1053965472738410592),(782,1053962173935091798),(784,1053962173800874068),(786,1062944631157923973),(787,125355601133605),(788,4320608862524291282464005604655240),(789,7416383839136856023180),(790,7895936130260004798553),(792,70730425507637967457575008),(794,1040434329870999715),(796,1842027775414910980),(798,7121204404911619604625),(801,1040432130579177622),(802,128657491853498),(814,128657491853484),(815,128657491853504),(816,7896026211047369875496),(819,14647129174075318280217),(821,8707908163812029923461),(827,3837107435809445978117),(829,47152018080079915230937104),(830,125355601207443),(838,71333523263800539251712134),(841,69822255308815611099938950),(843,1053967671761666148),(851,3579064689608527872017),(853,55531041865733),(854,3726679202636424093732),(863,31435797948646749223813140),(864,4381532844222661455497714086346886),(866,729669461565677652),(868,680091923922452488),(870,6899875012220552437900),(873,1053962173263577112),(880,463926292795432998),(883,531485236082286662),(890,954848343355465860),(891,1053962173263708200),(892,58156300983702769641168045028365549588),(893,27204004159657835187290116),(894,4021804587618616844308),(895,831925026245498467605738160144),(896,3837251552646923583513),(897,486445941138989091),(898,9445804952208480247977),(899,50033685340228),(901,486445941138989076),(904,9371846778646071795783),(905,869290396399902854),(906,869295344202227846),(907,15369502804),(908,8052418705686226436935392973438980),(910,125357748199527),(912,66801010765520802103402643),(918,8154420250116200046739),(921,7859042644861767557144),(925,8117526747124300087429),(927,495453140528062505),(928,59380406591561),(929,8523224525002375504008),(930,69520134489333801914761318),(931,8707705472689860993164),(932,9445602257235738886297),(933,224852409729028),(935,3837377657284981891077),(936,32039854985043495507607556),(937,807172572763133262769930436646),(938,193135270371347694958948777988),(940,292177425354199280776185511940),(941,1040457422434017446),(942,17614096578917603579824665605880037380),(943,31435318297265438485454873),(944,69826908004443),(945,572024230805086315),(946,9445777926758532939921),(947,35667370430758769427669033),(948,122060556427423),(949,1071983720276500646),(950,32039854985043496313012240),(951,102265454215300),(952,954858789118541908),(954,69218419556783805007446152),(955,1450153),(956,106115355639893),(957,391859901389021204),(958,47834460618772),(959,68010047216041584393093256),(961,30529029805962833669799940),(963,292185285143085369019565654038),(966,3691282452),(967,574469467638996418572978274436),(968,56631627382820),(969,828762948092846230),(970,8523792494),(971,1040450275608436886),(972,3136275277845490769940),(974,14966317174),(975,8560118009301034098824),(977,9445746396615218036889),(978,8707732492637753811089),(980,14228603040),(981,68010047053911997807755400),(983,436897548071370772),(984,4501537039771236974642),(986,32644834507276465109377092),(988,2089132),(991,8523595831),(992,792728653582663789),(993,1013420427010170904),(994,88521223381088),(997,38387305919409498479984711),(998,1237047),(999,35667370430758769427931209),(1004,968375087236694169),(1005,486445941139210281),(1006,38387305910397901178519568),(1007,328785314464317460),(1008,119859250946199),(1009,128655344099495),(1010,8707786537483153735837),(1011,6161744002556537618502),(1012,46732599918617),(1013,396363501956268057),(1014,11073372180),(1015,995415928669397190),(1016,8117436673482216865932),(1017,3246955742287815188500),(1018,3726679202636424093716),(1020,31435797948646748888268820),(1021,972895730301067417),(1022,1040457421427155113),(1023,1783483732595425356),(1025,968375087236694163),(1026,486445941139406916),(1027,1004422576154566802),(1028,1769961385082691605),(1030,2211032737889676698726549285912580),(1033,47832447205401),(1034,752158315597078536),(1036,414379549934256148),(1037,55529028526100),(1039,553993337607725076),(1040,1071984270166909129),(1041,436897548071485460),(1043,35667112131297494145056841),(1044,31435650374687562276347921),(1045,1837526928123871308),(1047,3246874668697624141832),(1048,70125113957525223174881433),(1049,3252549),(1050,999920078253678749),(1051,8117346601489669456017),(1052,8523792478),(1053,1044961020786090148),(1054,129208187412646),(1055,129208120172745),(1056,1787984579886465028),(1057,14832795840),(1058,6899875012220888047756),(1060,65288746528717261757423752),(1061,8523620439),(1063,32644834507274265884655636),(1064,4353827965997123420182),(1065,553993337607725124),(1067,55528088870931),(1068,486439343197167636),(1069,62870636635070971071570060),(1070,584377824689584564925824147476),(1071,65289927187904618030112904),(1073,109962438172777),(1074,999920078253367443),(1075,8523427160594039390326),(1076,106115154378792),(1078,8560284664479895593158),(1079,995412078834753689),(1082,36876591420795475506798642),(1083,122604070322294),(1084,1040432681274597526),(1085,70125113998062017867710609),(1086,125355868626981),(1087,6912663593),(1088,70125113957525223174865049),(1092,7416460407477615337608),(1095,69826908110942),(1097,262473817026211141840735059986),(1098,1040457421293019305),(1099,77379960363470937186582646),(1100,3726638666391285735444),(1102,972886381230612566),(1103,1144042962843959422),(1104,468429893161000965),(1106,8117553783565471350924),(1107,218255809880082),(1108,5838921753),(1110,414379549934166035),(1111,6088146206586530070661),(1114,3984965149813551734804),(1115,414379549934632985),(1116,450598),(1118,1368119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475261,get4 s2475261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefa195c3950655 0x137417a88b50b1a 0x906037824086df 0x1e0c256880d0951) (w 0x127c2c744ad8e0e 0x184057449f8ace 0xdfe2c0837e8b7b 0xeea2dec2690b79)) (q (w 0x182c11f474d8742 0x1d5e030833c8c17 0x1aea20dc57f0835 0xe64309457f8506) (w 0x1e0618d88508ee7 0xe602b81cb0071 0x56202bc10f0955 0xd62087c15d013e))) (q (q (w 0x191a3c2c4430876 0x95a3c4c04107ba 0x10a42e9425788c2 0x14bc2844429885e) (w 0x1b5c2bf8812885f 0x70c42045d38d76 0x111421e861a8f17 0x1e8621e88a48f37)) (q (w 0xdea3d3c14102b1 0xd8425447ad821e 0x1ece0df820a86c3 0x12fa3dbc035115d) (w 0x15c62b8831709ae 0x1eee0ce87130001 0x17ba2dac4f10b69 0x10a42ab416582ca)))) (q (q (q (w 0x13743fc80cb01a6 0x11221f7c2f507de 0x7ac293442989e6 0x38c06d860e8893) (w 0xf2c07a81fa8a4f 0x7ee1f1839f079a 0x171c07a831b079d 0x7ec22b87ff0ea2)) (q (w 0x10720fdc3e3073e 0xfec11f43cb8576 0x8e432a43cd844a 0xde62c18378879f) (w 0x82204ac0950de5 0x1ddc10d420989b6 0x145c32f44db836a 0x66c1a9451f8a3e))) (q (q (w 0x108c403455785d2 0x19ae27a866a8f7b 0x48e096812307b1 0x34195825b0691) (w 0x146c02a813f046a 0x196c028852a84b7 0x340bc81930657 0x4fc12d82350dc6)) (q (w 0x18ec0e481d10c1e 0x1b2c33a86a500aa 0x1e4c07081348393 0x101415481070bd6) (w 0x90430740e180c6 0x4d611c85db0c32 0x85e03184ef042d 0x8d602a84410dd1))))) (q (q (q (q (w 0x564037813f0c1d 0x1eca120c23902be 0x18a4021802b0476 0x1bc1568155027a) (w 0x1c8430c860f059e 0x1ba40008445087a 0x7fc1208055046a 0x8e42fe84df03ee)) (q (w 0x11dc16880008477 0x1a9431d823b0326 0x80a000c1f70d96 0x64e068844b0b1a) (w 0x1bb4200816d03d1 0xf0c103811f048a 0x177402883f30856 0x87c2d5878305de))) (q (q (w 0x1c0c255846f0962 0x215c37285df0b1a 0x137c00e81930dd2 0x8b43a3401d837e) (w 0x5b6037863b0a16 0x163c1e183df0039 0x12ac258855b05de 0x1bc0ae816702da)) (q (w 0x6fc0c986e90d4a 0x1eb200ec17909be 0x743078167827e 0x7635282390c76) (w 0x186402b80a90f81 0x109c0a88445087a 0x1ba4293863b003a 0x1a9411c81bf0326)))) (q (q (q (w 0x182c0aa401d89be 0x183c02b806f0a16 0x111421e80c30c32 0x741208427046a) (w 0x196c0c986e90a4e 0x1b2c35282390002 0x60df84df0c76 0x1a9411c85fd0481)) (q (w 0x196c3e2801d8d96 0x1e2061c23508e6 0x1a920a8c6e90002 0x4d20b6c1c91076) (w 0x8e428d860f028a 0x159414986a5036a 0xc2c3bd87eb0dd6 0x34436582ef060a))) (q (q (w 0xfe411a84f102da 0x30c0a880010dde 0xddc23182da828b 0x176c12b8865056e) (w 0x4fc0ad807100da 0x56c09e80f882db 0x5b4307806f03a2 0x1a9431d82390482)) (q (w 0x51437183f702f2 0x30c0a880d10d96 0x30e00086ef046a 0x31432d88370769) (w 0x18ec0da88190896 0x4d4186837481f3 0x1bc0ae81410a3e 0x11f41c481670c1e)))))) (q (q (q (q (q (w 0x8e431d824102f2 0x3ac04483d8826b 0xc9c3ef84e50832 0x1d2c25a85f30602) (w 0x142c17783630dd6 0x150c32d81bd036e 0x17f41338859077e 0x5bc07c8135018a)) (q (w 0x1b2c02a84310472 0x1bbc03c86e9012a 0x1a9406186ed0002 0x1e41f8871680f3) (w 0x437780c30dda 0x77c2aa85708003 0x11f404d820a80f3 0x106a04ac17d0096))) (q (q (w 0x146400740c3862e 0x36c30040f98a26 0x5161e5815a826b 0xee20a8c06f0e75) (w 0x8e40a8860101b6 0x1a1c36e81990882 0xba20b3c6f10d6e 0xbf42d9416d897a)) (q (w 0x77e28583448393 0xac05741e9884e 0x1614215858e840f 0x8d60fb87188417) (w 0x55406d800d0e51 0x90c0e88601027e 0x146c13a83cb0472 0xd4a11dc64d0de2)))) (q (q (q (w 0x1b7411d824180da 0x1bc432686870d6e 0x79c3b9423b8e72 0xe6404084f70a9e) (w 0x49c06d872883cf 0xf2c15d82bd0362 0x1a1c36e86f10c9a 0x10f40a841278d6e)) (q (w 0x4ac2db841d0e52 0x142c28e851504c2 0x180431281cb00de 0x1a1c35b8239024e) (w 0x1cf42c0864d0dba 0x16da093c6f10b46 0x54428e8515087a 0x1cb40ac42578c4a))) (q (q (w 0x180409f80db04b7 0x19341e5823904ae 0xaac2ab42578de2 0x95e12b86b6855b) (w 0x1ca406884310fe9 0xab4334868704ae 0x1bc4093823b04f6 0xd4a12bc6dd0c9a)) (q (w 0x95c38782bf03ce 0x1bc4093827b0dba 0x54c1a941278c9a 0x79e13f835282a7) (w 0x1a1c32681530d6d 0xae415841538de2 0xd4c13f819505d2 0x1934093868702a6))))) (q (q (q (q (w 0x79c17441538de2 0xac212bc3cb03cf 0x19343438257024e 0xf5a12bc6f10572) (w 0x3ac398844f080a 0x1ca42f7884b1072 0xae4363825707de 0x8ec0df81f70e36)) (q (w 0x49c34f81530e1e 0x1b7437882bf0e7a 0x74c015888882a7 0x142c34683770057) (w 0x158c14184ab0d8e 0x1a7c0df849b0c9a 0xac3d242578472 0x8e424d864d06a6))) (q (q (w 0x1bc434386b70dba 0x562015c23b024e 0x16dc21381410796 0x142c28a851d0b1e) (w 0x95c14980c50056 0x168c39e85810c9a 0x137c36e86870d6e 0x1a7c0df86f102a6)) (q (w 0x1cc2015c23b024e 0xf0c2298669080a 0x109c062859710ae 0x80c17784971126) (w 0x1c0c255820b0b1e 0x168c39e85810fb6 0xfbc39484df03ee 0x6fc38d802b0e1e)))) (q (q (q (w 0x54c11d81270d3e 0x5442bc41538de2 0xf3212bc23902b2 0x10f430085b700de) (w 0x8e4326872d088a 0x54409a8256855b 0x54c28583cb055a 0xac38783ef0e52)) (q (w 0x1adc34386dd0472 0x8ec093869f037e 0xae38d864d0de2 0x37606b80dd0e89) (w 0x1b32093c3fb05d1 0x5340738263006a 0x39607280bf027a 0x1ffa09ac40b10bd))) (q (q (w 0xaac10d414d8f16 0x1934120415380c6 0x90604983328477 0x3960af80e50289) (w 0x95e1fc80d106dd 0xeac326823b01c9 0x1a1c0cc86dd00aa 0x1adc378802b0e6e)) (q (w 0x3940b3872881cb 0x57a072c02b0e6e 0x1bc40cf80dd0476 0x1b74015873701ca) (w 0x1ca402a86b70d0e 0xae015873702ce 0x196205fc0bf0f79 0x6411540dd8ba6))))))) (q (q (q (q (q (q (w 0xf543ce864e81cb 0x204c32384010212 0x4262b98041007a 0x4400482b90c1d) (w 0x21403e85b90026 0x17fa0b3c637010e 0x20e4327422b8d8a 0x19241ea844f08ca)) (q (w 0x18341f183f10c8e 0x4c004803d0022 0xf7c0b385730082 0x67c11581308477) (w 0x4c004803d0022 0x8ec1d583df0076 0xf64316422b8c76 0x2401e80110456))) (q (q (w 0x8ae1ef80410026 0x8ac00d83e71139 0x2401e801107be 0x18ea115c0410026) (w 0xf406f81310322 0x2400885ff0076 0x644307423b8026 0x4c00880090bfe)) (q (w 0x150c0918646855b 0x4dc009860d0082 0xf41568131018a 0x2411d80110076) (w 0x6c11d860d0862 0x48e00980090022 0x5ee078817b0235 0x59a11dc0cd04f9)))) (q (q (q (w 0x48c156c6151152 0x156432341238026 0x9425441238246 0x4c156402588de) (w 0xb6e2c48166855b 0x59c32081bd0225 0x78c276864c8227 0x1904279864b04fa)) (q (w 0x9ec10a427d82ce 0x22e4089863304fa 0x18ec0be803f0076 0x6d400480110036) (w 0x185416d81170f1a 0x44e0b385730026 0x10ac2c687830955 0x192c23c822909ba))) (q (q (w 0xf43c48569089e 0x1e34063822b0c82 0x24008801b036a 0x18fc0b3822b008e) (w 0xab432381230806 0x11e08980130c2a 0x145411282750479 0x5f621e844506b2)) (q (w 0x1f9411e822506b1 0x11ac1c2422984ea 0x21c2dc8835089e 0x8a413ec08500fa) (w 0x1f404385b902fa 0x15cc1568647010a 0x9f41ac422982ce 0x5f411485150a3a))))) (q (q (q (q (w 0x1f431d85b90bda 0x59c2b98087010a 0x4c2ff82ad0c8e 0xe2a0bec0090022) (w 0x8a61158041007a 0x8a2023c04702f9 0x44c15686470862 0x4400d80470c1a)) (q (w 0x59c14180130012 0x10f42228358808f 0x20d403883588227 0x17dc29b811302be) (w 0x24008844f08a6 0x5f6020803f0026 0x564038814106b1 0xe12089c11302be))) (q (q (w 0x19340be81130a6e 0x18a4155863300f2 0x16e42f680df0322 0x10401f803b0bfe) (w 0xa54043808500fa 0x4c00480110036 0x101432384110c7e 0x59c2b98123008e)) (q (w 0x4430740798c76 0xcba089c0130012 0xe34178847d0126 0x18fc2e185f9075a) (w 0x17342e8824909fa 0x191c07d85950816 0x212c2c0834508a2 0x22e43278385048e)))) (q (q (q (w 0x5bc2dc82bf0bde 0x1f432084310226 0x59c2b98087010a 0x454091801b0456) (w 0x2403c860d008e 0x1dfa023c0130022 0x1e601d803d0812 0x24e01d803d0f55)) (q (w 0x4c00480110edd 0x44e2c0886681f7 0x1ecc3aa809b0669 0x44c32586ab05ea) (w 0x3d407b80490c9a 0x17bc45c887f0c9e 0x8ac1418641057e 0x18fc07d81670ae6))) (q (q (w 0x218c31980790c8e 0xf4317812f0556 0x1f0c31d81990076 0x10b40a6403b808e) (w 0x145c42c864b086a 0xf627d86410a16 0x185c15f83af0709 0x80445380f301e2)) (q (w 0xf411e826d0c66 0x1c405d8359044a 0x57c2f6813b0282 0x24008805502b2) (w 0xa0c239807d0026 0x11c31d819901f6 0xec068878d036a 0xee0b385730456)))))) (q (q (q (q (q (w 0x11a01ec42d0e99 0x192a024c63b0b4e 0x1e8c272863f0e82 0x149427e864d098e) (w 0xfc2c085950a46 0x6640b385730082 0x2401d80e70c76 0x1e1402483ab0022)) (q (w 0x17da01fc04709f6 0x3ec009803f057e 0xfe00880090c76 0x10631d82bf01f5) (w 0x1df407a82f70eb9 0x104c323863f073e 0x113c2df848d0812 0x17bc45c8597034e))) (q (q (w 0x24073863b0332 0x1243c683ab0022 0x1043278581007e 0x11c01d80c50c82) (w 0x1540b385730456 0x103c06f80928077 0xfc0848614807f 0x1f4009803b0ee2)) (q (w 0xa0c0238087010a 0x442ff863b02ce 0xaa004c0130012 0x1d0c015401189ca) (w 0xee25b80888027 0xaa01fc4b70641 0x130c01540418a62 0x126264802a808f)))) (q (q (q (w 0xaa03cc4c50055 0x1334015407d898e 0x21e25b81fc810b 0xaa044c4b706d5) (w 0x12dc27c409389d6 0x2ee274802a8137 0xd42073c4ed0055 0x130401540f1896e)) (q (w 0x3de0f9802a81eb 0xaa07dc5330055 0x7c40154109863e 0x48e0fc802a8227) (w 0xaa09dc1f50055 0x1d6c01541678f2e 0x69e238802a82fb 0xaa0f8c39d0055))) (q (q (w 0x20fc01541f3907a 0x7e6273802a83eb 0xaa0fec8210055 0x18d401542018ffa) (w 0x8ae296802a8453 0xaa123c28f0055 0x1a4c015427d8c86 0xab6382802a851f)) (q (w 0xaa16dc76b0055 0x21e401541118222 0x6b60d6802a85e3 0xaa0b9c1730055) (w 0x2254015417f82fe 0x13e027802a85ef 0xaa17ec5410055 0xe643ab402b842e))))) (q (q (q (q (w 0x1024270421789ee 0x11e2186c7fb020e 0x1af20b1c45502c6 0x98c3a3431f8c22) (w 0x241b8806f027a 0xf445687508643 0x24047432f819e 0x3c600480f0811f)) (q (w 0xdda19ac00906a5 0x241bd43498012 0xd4e004859886a3 0x93a135c00904d5) (w 0x24116424f8012 0xd660048386845b 0xfb2054c0090151 0x2400643638012))) (q (q (w 0xd2e004834a801b 0xd521b5c0090f1d 0x2417543558012 0x98e004826285d7) (w 0x1072134c00904d1 0x24226436f8012 0xdde00484d286eb 0x1c5203dc00900f5)) (q (w 0x24147437b8012 0xe1600486c0851f 0x12f21c3c0090e25 0x242de438b8012) (w 0x6c600481b0871b 0xf2a01bc009006d 0x241e6439d8012 0xebe00487ba875b)))) (q (q (q (w 0x79a0a2c0090289 0x2409341e78012 0x5b6004816c824f 0x51a004c0090bcd) (w 0x51e00a82210472 0xaa13cc27910b5 0xd8a015c2a901ee 0xa9c1dac2e904fe)) (q (w 0xf2e02e83628773 0x1b221dcc37b0771 0x3dc00982a30086 0xf9e11c855e879b) (w 0x386070803b0bd5 0x59a1f6c387026d 0x39c03e43ef8806 0xfee020859e80fb))) (q (q (w 0x20c217ec01105f9 0x120c1b1441d8556 0xd62226c0f7054a 0x86a1bbc3770336) (w 0x13dc4404451855e 0x43c1a8815888ab 0x6c09f872d021f 0x1e9a238c6b30472)) (q (w 0x147428a861b0f36 0x11de35982390abe 0x8cc00d813f04b5 0x34392855f08ee) (w 0x8e4376826d073a 0x6e34186d90d66 0x1d4a009c3cb0025 0xcbc2e181d90bea)))))))) (q (q (q (q (q (q (q (w 0xf41df837905ea 0x18c2119c3bb0ac2 0x96e3598155075a 0x1acc1ddc06d0669) (w 0x11e61ce800888ef 0x1acc37686830e4a 0x11dc12144838db2 0xc8412d44778d66)) (q (w 0x1bc1ce815f0f6e 0x120a12dc6b3006a 0xf9c36c43218ad2 0xf9e24186b30d06) (w 0x97e04b85e504bd 0x8e423b825b03a5 0x1cd426a86830a16 0x6c34e86d90642))) (q (q (w 0x6e37686b304ea 0x1acc28a851d0c35 0x96c116874684b7 0x5443d0815d0a76) (w 0x8ac238879b00de 0x6c1f386830db2 0xb5a00dc6b30906 0xf1c2b3414d829a)) (q (w 0x96e1f4882682bb 0x1072190c3ff0ebd 0x7dc2c943c784f6 0x1b9415f86d087cf) (w 0x138c190441d8e3e 0x7dc1bf841c8643 0x1076084804886ff 0x6a206c40d0035)))) (q (q (q (w 0x169400d41998332 0x103e207801a88e3 0x6a23bc5a70035 0x110400d4197832e) (w 0x120e2d0801a8883 0x6a221c4430035 0xe4400d443f887e 0x1196232801a8723)) (q (w 0x6a230c4610035 0x11a400d446388c6 0x119e233801a88d3 0x6a23fc47f0035) (w 0xe5c00d4395872a 0xe6e1cd801a872f 0x6a240c4810035 0x104c00d4487890e))) (q (q (w 0x101e203801a8827 0x6a204c4090035 0x67c00d44018802 0x10e621c801a833f) (w 0x6a21dc43b0035 0x63400d445f88be 0x62e0c5801a831b 0x6a0c3c1870035)) (q (w 0x67400d41a18342 0x124e249801a833b 0x6a244c4890035 0x123c00d448d891a) (w 0x122e245801a891f 0xc8a00dc4910035 0x11cc1a3432388e6 0x111e2398446868f))))) (q (q (q (q (w 0x105220cc4730831 0x11cc2d4441588e6 0x20604083ae88e7 0x9e20b6c2a502d9) (w 0x13dc1e3419b8336 0x1fe03f838c84f3 0x96a009c2ab0025 0x15d424c425b8af6)) (q (w 0x78e2be81e2871b 0xebe209819f0925 0x23c13580fb0a9d 0xf1e1ca855081f7) (w 0x2ae24680ab0911 0xd62236c10908d9 0x10fc24444918736 0x8b435244998722))) (q (q (w 0xe5c1a044b784d6 0x102c233808f02c2 0x424203833a897b 0x130640a82a28677) (w 0x47409080eb012e 0xd74197404b8096 0xfe4218881f06f2 0x20a197c37f09be)) (q (w 0xd94256408381e6 0x137c1de884f0746 0x118c245436586fe 0xb6e07b82da8987) (w 0xc32262c3910925 0xdfc2d6430d8586 0x13261bf87fe898f 0x20aa266c37f0b75)))) (q (q (q (w 0xdfc3b644d386fe 0x10de1bf843689c3 0x1d6216bc37f05ad 0xdfc0c044e586fe) (w 0xe9e1bf83a68303 0x16ba273c37f1125 0xdfc3c144e986fe 0x42e1bf810a89d7)) (q (w 0x1d420f1c37f03c5 0xdfc25644ed86fe 0x7ee1bf81fa895b 0x532119c37f0465) (w 0x20cc264414d86fe 0x6840c680fa86ff 0x21b418940fb88ee 0x3ec19d84930682))) (q (q (w 0xe5404984070212 0x13be21183468627 0x5843f7818b0985 0xd04182813b0032) (w 0x42419d817d03f2 0x24c209839503ea 0xf5409184bc8277 0x104c083817d0212)) (q (w 0x50408741238276 0x4ee0d08334821f 0x9a42a74127824e 0x7d6030821482fb) (w 0x23a1e3c4f7078d 0x145431043d584a6 0xe6c1b144bd8a3a 0x13e61cd801a8987)))))) (q (q (q (q (q (w 0x23a28bc3950681 0x15320c6c18d0342 0x15b441c4519845a 0xe6c29185188a3f) (w 0x149e15e83350b2a 0xf5212ac255047d 0x90c11e809f02d6 0xf561388612813f)) (q (w 0x5b2296c2d9008d 0xe32298c3630342 0x78a1c6c3e908a6 0x76c19445338122) (w 0x15b414c85951072 0x11841fd41db8b02 0xfee0cb808e8653 0x7ca29bc4d70f9d))) (q (q (w 0xe0a2a0c0e701ee 0x4d609a81070102 0xd0e27b83950685 0x10f41c1c0550e55) (w 0x227c22283828a87 0x51637981450a86 0x5042fb829f113d 0x98c0a282b5027e)) (q (w 0x1b415d836f057a 0x51611c86f3066a 0xa72131c5150759 0x6ce14181b307b6) (w 0x98a0e0c1c10ced 0xd5c2ed85f700de 0x51611c8145069e 0x75431e83930421)))) (q (q (q (w 0x1742f788b901d6 0xbec27642638556 0x163c2ad84a90aba 0x6aa14ec3790e06) (w 0x16cc27581b90512 0x6e60eb82988357 0x132427681ab0352 0x6a61bc829d0a1e)) (q (w 0x276050809d0679 0x2860de80cd0f19 0x1ae436f81450d11 0x6ae23b8530828b) (w 0xa7603184110271 0x19d214fc4fd08b5 0xf3c39940018002 0x19d21a7c6590ca2))) (q (q (w 0xe542a3401d803a 0x151c1ca852c86df 0x19bc1e280110a36 0x175429184770baa) (w 0x11dc29343838cea 0xe4e2c087db0a16 0x35421380b5093d 0xe4c17780230786)) (q (w 0x75c2c086730cde 0x15cc1d5840f0366 0x67c26f8283022a 0x1a1440d80c50cea) (w 0x3562c387b0816b 0x16cc25c8623053d 0xc3a0d9c57303f6 0x3540dc81b30bbe))))) (q (q (q (q (w 0xf8c1cf86ab0196 0x206c10280b50cfe 0xe0c342862709be 0x7fc14185d50ae6) (w 0x1e5205ac2830b96 0x19fa05ac0b50ae6 0x98c19a41b38ad2 0x19d4339866f04da)) (q (w 0x194205ac0b50cda 0x43a05ac0b51152 0x123c24983250782 0x66415e83350736) (w 0x372087c44108ee 0xc4206ec3c5052a 0x124c1e183950722 0x54406e840f01be))) (q (q (w 0x11040cc85690d46 0xf142ea810f08ee 0x5dc19240dd8b22 0x6e61a68391091e) (w 0x75e20683950925 0xcd20fdc7790da9 0x5ac04742058736 0x6740c5808e82d7)) (q (w 0x4e1c580128317 0x181c2f4838d0bed 0x9ec22a419d81b2 0x17ac0ce42638552) (w 0xbc2b5819d8076 0x13cc2a2812f10b6 0x84410d81eb0542 0x9ec1bb836300ba)))) (q (q (q (w 0x98c009837b0552 0x15bc3c3402f88ee 0x8461f4831709ae 0xbe017837b02d9) (w 0x6e20b6c6c50cfd 0x4ba03bc07706e6 0x6e615482c1070e 0x1aa210dc2c107d9)) (q (w 0x1aa2131c02f0396 0x22c13185e9038a 0x98e017820d0552 0xa7e07f80d90371) (w 0xc3e0cf840f0271 0xec2f5838d0d61 0x1ae4009802f0396 0xc3c01782c50396))) (q (q (w 0x98c01782a9006a 0xdde1c6801286e7 0xd8c1cd85c50925 0x83c15481c508ee) (w 0xd8a1bdc19f005e 0xe0e0cf847709f2 0x37c1bd8355064a 0x67c207830f1092)) (q (w 0xec2f582a906ee 0xc3e2c8829f0026 0xc3c30381c50d61 0xec2f58263005e) (w 0xc3e1b9829f0026 0xbc0e282c50d71 0xdee16285f686ef 0xa7c1b9830f06ee))))))) (q (q (q (q (q (q (w 0x1cac1c681aa861f 0xaa440182c50e46 0x1dc0cd43738026 0x11dc1b183750736) (w 0xb14395838d033e 0x18340e287d90e46 0xbc10680130552 0xd8c261885a80ef)) (q (w 0x1cac391838d033e 0xc40dc82c5020e 0xc3c1b98077006a 0x834107801304c6) (w 0xaa410d4031805e 0xc627b803080ef 0x21241b5807b0f3d 0xe1c1548411067e))) (q (q (w 0x38401f829f08ba 0x754108419b8026 0x1e7c10c85e90c0e 0x1dc42480eb00f6) (w 0x38422e83870552 0x8360cd829f0026 0x3ac0dc82c50339 0x38430385e90422)) (q (w 0x8640ea829f0026 0x66c106840f0552 0xe2c3cf419b84f6 0x1ec252419d8552) (w 0x83601a81b90206 0x67401782a90336 0x83e10b84148337 0xc401782a90419)))) (q (q (q (w 0x6e406b867e841b 0x66c106860d01fe 0x6aa018c031033a 0xbb41aa830d041e) (w 0xb1425080d7006e 0x6e409b803506c6 0xc41d5802f0552 0xa840f7838703d6)) (q (w 0x9e420a81aa806f 0x66e01b80310756 0x107c1b1839b0925 0xb141c18477064a) (w 0x6760cd82c3033e 0x1a0433c838d0bad 0x1cbc35f87088373 0x214405b871083d7))) (q (q (w 0xb9409c80c503d6 0x15bc0da82c50772 0x1ec10c84cf0026 0x3ac01b82a90586) (w 0x6741f8819b00ee 0x13dc01781c70062 0xaa4161807b0432 0xb140dc41c7806e)) (q (w 0x4c01781b504f2 0x644018819d006e 0x4e0cd82a90272 0x64400981cf0bfd) (w 0x3fc154802f0272 0x4e0e3819b00ee 0xd430380b706f5 0x3fc0ce81c70026))))) (q (q (q (q (w 0xbc0cd807701d6 0xaa401b87d90062 0xbe37580138796 0xf7c204832d1045) (w 0x4bc09b803b018a 0x17404086e9026a 0x1bcc07b808f01c2 0xb3c16582a3059a)) (q (w 0x4c15481f70d96 0x145a017c02f020e 0x1152018c0630826 0x13dc018403584e2) (w 0xde1cc807e8063 0x17605c80f30751 0x107203bc2ef0a71 0x15a4357407f8126))) (q (q (w 0x12fc12481e48103 0x38618c80b78976 0x168c163818d091d 0x66422081d681ff) (w 0x11dc1e3410788ee 0x4d60bc852a825f 0xba209bc4e30e01 0x1634333413988ee)) (q (w 0x6762ca86b88337 0x1a2a0dcc4350df9 0x133c27980110ece 0x15cc3c681b5096a) (w 0x13fc28584210d42 0x71e28686b509fa 0x3fe232849101fd 0x21720f2c2570d51)))) (q (q (q (w 0x2ec3c6858d036a 0x108435086b50a16 0x7ae3dc86b88177 0xefc11983130bb1) (w 0x108435083ab0ae6 0x11dc35884df0936 0x101c24941ef8d4a 0x6641b285d9072a)) (q (w 0x11dc0f784270cde 0x137c2e0849b0d4a 0xa2427241ef8d62 0x17042b9832f0d4e) (w 0x20c3c0420d89be 0x8340f783e101e6 0x13242e3857305ae 0x20e21086a10372))) (q (q (w 0x1a843d784a70f19 0x7be0dc82d70842 0x1ddc0f7812f03c9 0x142c041868b05ae) (w 0x1972041c1b90d4a 0x66441a848f0722 0x113c21384770cde 0x164c1df87af0d46)) (q (w 0x1a9421086a10ae6 0x1ac421380fe825f 0x1ebc352877b077e 0x71c177812f0d72) (w 0x3fe27d858309fa 0x20e07f803d0105 0xa2414581c90779 0x67c17440ff8aca)))))) (q (q (q (q (q (w 0x1ddc2ec87af08ee 0x126c35286550556 0x20c01e81b905ae 0x9e40ea8298825f) (w 0x132407f8655025e 0xf40dc82d70d4a 0x20c21086a10ae6 0x208c1d181a881ff)) (q (w 0x137c2e0803d0862 0x4be21086a10ae6 0xe5420988770035 0xe8c25641a98ae6) (w 0x6a435485d91132 0x17040978477033e 0x1a9407f868b09be 0xf40dc82d70936))) (q (q (w 0x108435081eb0b02 0x165201ec0830caa 0x160c21086a10ae6 0x1d9a07fc03d09fa) (w 0xa02097c57309b2 0x1524056824b06b2 0x120c02082fd0022 0x2b407f86b8815b)) (q (w 0x4bc28686b50a16 0xf427f84fd0d16 0x71a056c4210d42 0xf405687af05de) (w 0xf428680bb015b 0x1a94078819c8177 0x15cc05684f30176 0x20c32a84210d42)))) (q (q (q (w 0x143435a84fd0b06 0x1f14337403d807a 0x2b60cc866e8107 0x113c3518205091d) (w 0x15cc1a284271072 0x2b423b84210d42 0x1a943dc86b9007a 0x12b201ec03d049a)) (q (w 0x161426440ad8c06 0x14042ca40bb8b06 0xec421685670992 0x3c605d82830ae6) (w 0x108435085730ec5 0xe8443a870681ff 0x163c07f84ed0a22 0x1a842b9828301e2))) (q (q (w 0x16cc05d861f0842 0x7ac01e80cb01a6 0x148c15a85088177 0x142c0a0865d0b2a) (w 0x1542c0834502b2 0x1a9435186b90322 0x2ec1ad84350f72 0x19bc0688655018a)) (q (w 0x10843508573007a 0x17b403483348177 0x64402a8159027e 0x195406286a30d4a) (w 0x69401e866f01a2 0x1a61fa803d8176 0x154a05dc0df0cdd 0x1efc35c40cb8b02))))) (q (q (q (q (w 0x1084350844f08ca 0x34c041848a81a7 0x11cc3f8866e8107 0x19ba069c0bb0f72) (w 0xd1c0c4817102ae 0x1542078c6a50f72 0xec135854d01ea 0x3c41eb83d3020a)) (q (w 0x2ec04180d30d4a 0x1014128836d06ce 0xf0a041c34d064e 0x20e20280830176) (w 0x108435087cd0261 0x34c0c8866e81a7 0xf0c188802d0d4a 0x101419380830176))) (q (q (w 0x37435c40838ad2 0x1a843dc86a50cde 0x20c35880bb8842 0x37607983d08107) (w 0x159c25586390b61 0x16041a2843309d6 0x163c28784d281e3 0x3b42f740f586f2)) (q (w 0x10ac2c680f081ff 0x13742ea8581045e 0x3fc14185730476 0x3c621086a100d2) (w 0x1ae2097c17109dd 0x108435085d5057e 0x10140b8c6a30d62 0x17bc3504189881e)))) (q (q (q (w 0x62409980eb0842 0x4ba099c19101be 0x62435183d7057e 0x49609981250882) (w 0x17b2080c1010d45 0x1a8c1138155004e 0x37c0c88101024a 0x5c4222843d0cba)) (q (w 0x37c0c880d30882 0x1fc06040278312 0x1a8414b81d502b2 0x34e07586a90842) (w 0x34c098805f00e9 0xc2435a887d0f22 0x1aa41778303060e 0x64401380830786))) (q (q (w 0xaac345818901be 0x24427240278266 0x48202fc0a1066a 0x8617f80230042) (w 0x152203ac3e30079 0x1a82041c77709ee 0xafc35c84210196 0x1aba065c6a50d46)) (q (w 0x32c1ef8403007a 0xf403a86b0807b 0x12ac21984ea80eb 0x32e14880c700ae) (w 0x1ac403a80bb0d5d 0x113c055403d807a 0x43c19a88390802 0x15cc23b87b90d72))))))))) (q (q (q (q (q (q (q (q (w 0x1a9435184210d42 0x1aa403486af0882 0x20203ac66f007a 0x20601e86a900d2) (w 0x195435a80f103d5 0x1aa403486af004e 0x1d433786a5007a 0x175433240278102)) (q (w 0x1a60c383fa807b 0x6d442c80770f5d 0x1d61f8843104ce 0x1341998099023d) (w 0xe54049833a809b 0x206116852080ef 0x47a05dc275004d 0x20ec0134097812e))) (q (q (w 0x26604c824081a7 0x3c61a58355088d 0xbb2080c1cd004d 0x3e00c800f002e) (w 0x10ec0a083bb02b5 0xe541d7410f8332 0x3cc1f2811c824b 0x3cc40481ec825f)) (q (w 0x13d40e681528267 0x5c62b786e682a7 0x9a0c4c765004d 0x10f4328419d8a36) (w 0x214c1ae41a58da6 0xc5c0b841a985f6 0xe5404980fa838f 0x72612e820881f7)))) (q (q (q (w 0x11ea0e6c4d90e7d 0x10cc33d41e58792 0x51437941eb8416 0x1af40178690828b) (w 0x7be12488b883db 0x9a104c21d004d 0x7c02941b18362 0x34413384310a56)) (q (w 0x14e0ea80a6803f 0x13e20d8315009d 0x17d40978045043d 0xa24145831b0266) (w 0x116079881310a2 0x9a053c0c9105d 0x9bc013412f84e6 0x7460e880268267))) (q (q (w 0x9a0e2c1c5004d 0x147401341cb8396 0x83e28a8026841b 0x9a108c243004d) (w 0x1c40134217847a 0x86e11f802680e3 0x9a0d7c1af004d 0x884013421d84da)) (q (w 0x1be03780268443 0x9a112c225004d 0x9dc013422784ca 0x8be11b8026845b) (w 0x9a035c06b004d 0x1dd4013406d80da 0x8de42280268467 0x9a006c00d004d))))) (q (q (q (q (w 0x1864013423d890a 0x9062828026847f 0x9a014c029004d 0x176c01342398472) (w 0x16602c80268487 0x9a124c261004d 0x10a401340398072 0x93622480268497)) (q (w 0x9a100c201004d 0xab4013415182a2 0x26004802684c3 0x9a115c22b004d) (w 0x5fc01342298452 0x69e0d3802682ff 0x9a0a3c147004d 0x954013409f813e))) (q (q (w 0x98e1ea802684ab 0x9a093c127004d 0x14640134265897a 0xd601a802684db) (w 0x9a040c081004d 0x11e4013410f821e 0x9e0a9802684df 0xc7a0a9c3a90991)) (q (w 0x82410b42718506 0x9ec15283cc84e7 0x9de15f867284eb 0x240c8839d0cb1) (w 0x19cc15d838684f3 0xa2620285528503 0x2d400486810cfe 0xc7c15f81450b02)))) (q (q (q (w 0xa0633982810572 0x165c0a6844b06f9 0x1d84264828503ee 0x21fc338414d83ee) (w 0x344353428b8572 0x19cc145866c852f 0xa7e15d86728517 0x194414f801f0319)) (q (w 0x7fc0d881790502 0x11dc092418d8516 0x6360c68674824b 0x20620d8c777078d) (w 0xfe4068870b0b1a 0xa7e14086748517 0x189c14582a18ca2 0x22151c1ff0d0a))) (q (q (w 0x34433a82670276 0x4ee339829f0ca2 0x11dc0c480730421 0x34433a80750176) (w 0x34c0ce829f0ca2 0xa8c008813b036a 0xae43384073831a 0x124c2038681008a)) (q (w 0x19cc23b80fb072a 0x34433a805500ea 0x19e40fb818d07f2 0x137c27186850542) (w 0x153a022c073099e 0xe3a039c477040a 0x1cc33940758ada 0x9ec0c680e700ea)))))) (q (q (q (q (q (w 0x32039c0450cda 0x1cc00fc01f02f2 0x116022866d04f6 0x11602282810ca1) (w 0x19d402282770d11 0x9e10e8026808b 0x68a039c0450365 0x1d61d2843706be)) (q (w 0x19d415f88390d11 0x4ee13b867481f7 0x19440f5805d01a9 0x1d8407a829f0b1a) (w 0x9c40398685008a 0x7bc26384cd0bde 0x3ec0b285810b2a 0x19c409d86890ada))) (q (q (w 0x19d419a80910572 0x68427c405d8ce6 0x1a0402e84770802 0x3ec338844f016a) (w 0x11433f82b9066a 0x1a24339856d0cea 0x1760cc80458276 0x112039c7c50089)) (q (w 0x37c02240b58882 0xbbc21383c301ab 0x10ec221823e81bf 0x35c09f8159056e) (w 0x1643e282390c1e 0x3ee194814480b3 0x1a4209dc1cb0491 0x1a402241658002)))) (q (q (q (w 0x68e0cf8748831b 0x1120c3c1870089 0x118c3b44197832e 0xe6c13f854c8367) (w 0x41e083804483d7 0xe4423b805d0925 0x18141ef83fd087e 0x38c02241ef8dc6)) (q (w 0x54412185e881c7 0x1b3c0cc810f0472 0x18141fe86e3008a 0xff430280b503de) (w 0x5460c88044821f 0x1120c8c43d0089 0x7be24781998876 0x1b2a102c2b90da9))) (q (q (w 0x12dc00642398456 0x1af416582cd00d2 0xd2435e40698506 0x14042a581db045a) (w 0x16042b685950a46 0x10d436580690ace 0x6742c083950ada 0x16432d4069808a)) (q (w 0x11403488b70d96 0x1ba437583e3073e 0x197c22f848a80b3 0xd04182830b0462) (w 0x424203812300ee 0xe54421823900b2 0x9e414f405983fe 0x57c0224069822a))))) (q (q (q (q (w 0x48e0e9824080ef 0x7aa0afc26f0089 0x109c29183450a16 0x68443b848f0b2a) (w 0x16042b684770736 0x76e232814483a7 0x11ec08f83890765 0x4240b3844f01d6)) (q (w 0x47e201809308da 0x11f20f5c4830289 0x1040a2422d884e 0x90e16781448083) (w 0xf5a133c42f0289 0x512137c10d08ce 0x36c022427788c2 0xbdc1e282d881b7))) (q (q (w 0xffc087402f805e 0x73e0e7866a821f 0x92a01cc06b0071 0x2a404f424b8eee) (w 0x9e61ff87f2813f 0x14da0bdc3fd02f5 0x10d40d4427b8af6 0x9624a80248353)) (q (w 0x51213fc5a30289 0x14bc0a242818b3a 0xa8629a8144853f 0x512151c2c50289) (w 0x11ac0a242ad857e 0xafe16a8144856b 0x512162c2c70289 0xb4c0a242c78592)))) (q (q (q (w 0xb3616881448593 0x512167c4710289 0x167c0a242d188d2 0xb4e2c88324828b) (w 0xd1a16ac5910645 0x164423942d78b22 0x4fe09f804485db 0x1120a5c14b0089)) (q (w 0x504022413d827a 0xbde22280448283 0x112038c0710089 0x63c02240d781ae) (w 0x6560ca8044831f 0x112037c06f0089 0x614022406d80da 0x60e0c18044830b))) (q (q (w 0x11217dc4430089 0x55c022415982b2 0x56e0ad804482af 0xd42022c1550089) (w 0x9ec3754155832e 0xc1e04d804085fb 0x2ac24682a102d5 0xc1c2a8416b828a)) (q (w 0xc1e20684810a9a 0x10437181c70dd5 0x51420684010a46 0x1bbc21c827702d6) (w 0xbf4371416b8ad2 0x125424c840d0802 0x148c14f80410cbe 0x5ac2b486ef028a))))))) (q (q (q (q (q (q (w 0x71e107826c82d7 0x23a0f7c19703dd 0x123405582fd830e 0x65c1cb80ae8157) (w 0x4ee037813b011e 0x7160e281cb0c1d 0x51c307805b0275 0x4f409f814104d2)) (q (w 0x6cc173827680b7 0x56a09dc199084a 0x8fc03882fb02aa 0x16c15b82530276) (w 0x2be03680ae80b7 0x183a09dc14102b1 0x42c40c41558442 0x4fc307410b81a2))) (q (q (w 0x5d60ba82d68367 0x50415b41cb87b2 0xf0a129c221028e 0x183a15bc0d5016a) (w 0xcc216bc0db01c6 0x1da173c31707d6 0x24c1b7430d84a2 0xc4e0368076861f)) (q (w 0x52218cc06d02b5 0xc6e02282110cfa 0xc8e155815105d1 0x5d61f7817508d9) (w 0x3f2192c195011d 0x9aa07ec0170286 0x2d420b4143858e 0xcb60f581448653)))) (q (q (q (w 0x51423f817702f9 0xb14047417781ce 0x3c042417d858e 0xcbe0ed8144810b) (w 0x1ed4132c19904c9 0x992198c50b084e 0x5f2132c33105ea 0x67c0ed801b0736)) (q (w 0xfd433187230dd2 0x9941ef810f07d2 0x17220cfc0b503d6 0x83c0cf83710332) (w 0x1040bb8694833f 0x67c38e84dd0446 0x83c34b417783d6 0x3ee0f5837101f6))) (q (q (w 0x3ec0b4844f0659 0x1c340f5832f0e5e 0x3ee0bb80b50e4e 0x3ec28181990d2d) (w 0x3ee0ce837102ee 0xcf4052817d0cbd 0x6400b854f05d6 0x144c27880f9001e)) (q (w 0x3ec1ca81eb06e2 0x153c05d865e8033 0x135437b40a5872a 0x1a5c052809309ee) (w 0x3ec0f583710a16 0x660cc820f0032 0x166c20680550c41 0x3ec1ca81eb06e2))))) (q (q (q (q (w 0x6429f85030a7a 0x7ca00cc1e90332 0x121c2a540a581ce 0xa0207cc0190a92) (w 0x6c2a6841f05a6 0x4fc0ac401b8032 0x1aec2ea86d681f7 0x5de18682b682d3)) (q (w 0x1da0cfc5631141 0x81c10841e98996 0x1ae035837106d2 0x11e023832f05b1) (w 0x3d20a2c0410289 0x1f74266850f06c2 0x1e520f9c45908ae 0x1b404742078ada))) (q (q (w 0xaec29d83248447 0xed40ca836284cb 0x4bc0ca82e88503 0x15cc16e412f82fa) (w 0xb4e0368362832b 0x1c617b807100ed 0xb7629181cd0081 0xcd200dc01b0925)) (q (w 0xbd613281410632 0x4fc07181470bf5 0x1b418c80770282 0x3540bb430d866a) (w 0x26a0bbc0b5081e 0x884078409b8c56 0x4fc223823d00d6 0x1b403b80450282)))) (q (q (q (w 0x1c9c0af86da80d7 0xb3404740f18dde 0x1b6c15686ee847b 0x8940ef821a864b) (w 0x64417b869700da 0xc3419a82df084e 0xc9407886ef03ce 0x1b6c37782650db6)) (q (w 0xc36036833483cf 0xc96112820f0436 0x4ea196c0bb0d2e 0x1bbc038832d0322) (w 0x94c2fd413b81e2 0x3c409d80db01c6 0x1b6c0f386ef05ca 0x63c0c1823c81e3))) (q (q (w 0x79e164808e8277 0x72196c0550039 0x1cc19686e9016a 0xe8c2ae80ac8663) (w 0x76c06040ad8ac2 0xafc060c48d0262 0xb441cd802d011e 0x131424684930622)) (q (w 0x1cc128815703d6 0x103c15b80d5016a 0xb40f581d6805b 0xb341118076805b) (w 0xb340f341318592 0x584057808e82af 0x2d4039802c815f 0x1af445486ea805b)))))) (q (q (q (q (q (w 0x1b2c0208243065e 0x88e0f5865b08de 0x71c136820d0cbd 0x122404782770542) (w 0xe542068187032e 0x75e05a81eb03ae 0x12341cd82d10479 0x512128c1eb0926)) (q (w 0x123c1c48321062e 0x94420083070dd6 0x65c11e414583d6 0x1b2c12e8145030e) (w 0x1b8c111850b07e6 0x64c37480b503ae 0x196c07884df037e 0xcba0a2c6910662))) (q (q (w 0x162c2b34193853e 0x720ebc1f7051a 0xbf4247422380e6 0xa8432f827703de) (w 0x6c42a7820f041a 0x95c37184f7072a 0x1ba442182230cb6 0x3241de41b18eee)) (q (w 0x5140d880f08193 0xb6016814583d6 0x1bc01c824903cd 0x13b4058860f01c6) (w 0x70c17782f30b0a 0x163c1bc81b50376 0x1b2c1298057100a 0x7ac0ed816a8073)))) (q (q (q (w 0x1af412186ca81c7 0x196c07186eb1152 0x5da016c145005a 0x39c2a740e380e6) (w 0x3dc03c41458082 0xce4060416b8082 0x5dc15b849302b2 0x174167840f01aa)) (q (w 0xba2060c0b5005a 0xb3c06082b10286 0x2aa060c02d00ba 0xc6406b812d0f7a) (w 0x212055c06d00ee 0xb741cd808d038e 0x2ac0cc82fb0102 0x9ac03682e90562))) (q (q (w 0xab4163817d058a 0x20602e8295059e 0xb1413580ab05d1 0xb3c15682c702fa) (w 0x194c02a808580ba 0x20604080ab8d32 0xac4042809b01f1 0x5f4135806d05d2)) (q (w 0xb402e82cf058e 0x2ac14a81cd0a46 0xb414a80c10102 0xb4151831e8103) (w 0xb3c0a740818102 0x684163826b022a 0xb4151802d02fa 0xab434740818102))))) (q (q (q (q (w 0xc6405f8076810b 0x2d42b5409b80da 0x5f40d082ad0136 0xca4247409b805a) (w 0x6841cd80370036 0x6e03d81a300da 0x64c2478019035d 0xb3c036801b0736)) (q (w 0xb1c03d82c5055a 0xb40be81a10102 0x1bd403b40198136 0xdfc010401b8632) (w 0x12c42558433092e 0x861fe820b00ae 0x1b2a016c13b0261 0x1ee3bb800d0276))) (q (q (w 0x99a016c0d50059 0x64432f823f041e 0x1ba4365802d05ee 0x7a016c65b00f6) (w 0x7fc374807b8eee 0x23a040c01902ca 0xb24166829900a6 0x14e07380410a96)) (q (w 0x1b4037808900cd 0x55a033c211042e 0xa0c11d80530a66 0x4540fb86bd055e) (w 0xe601c850b0486 0x26e07388bd0425 0x1baa055c0cb0405 0x109422782b501ba)))) (q (q (q (w 0x834107865f0282 0x2ac0da809b00ce 0x1af4141823b064e 0xabc08a83fd03ee) (w 0xe42c6842b084e 0x55a01cc243022a 0x90c157406180c2 0x18427b805709b6)) (q (w 0xb3404340678dc6 0xabc141821900a6 0x142c12181f70d7a 0x13dc129877700ce) (w 0x2aa029c6e300c2 0xabc14184db0476 0x90c2c681150d7a 0x13dc03080530856))) (q (q (w 0x4543bb80390dc6 0xabc45e82188073 0x1b8c03082430d7a 0x1b2c01c84cf09ba) (w 0x2043bb802d022a 0x59400c80f1005a 0xe6073816a805b 0x3dc04581c50055)) (q (w 0x60c047402b8552 0x35414e4053831e 0x19e156865880c3 0x5f4135806d0635) (w 0x20601682ad058e 0x17ba045c21d0645 0x1da04dc8b90166 0xff40628117045a)))))))) (q (q (q (q (q (q (q (w 0xc7408c83328167 0x87c30b85f503ca 0x6ec07980ed0f16 0x8ec3c6817b0bde) (w 0x4ba05fc3fd0506 0xaac04240c184fe 0x3040168067005a 0xd5c0d74067805a)) (q (w 0xb1416f808100da 0x142c01682ad02fa 0x6fc14980c503fe 0x26a040c0f100ce) (w 0x12c402b80230862 0x9c414981510102 0xb4153831f037e 0x3c4033801909be))) (q (q (w 0x15e15182b08047 0x19c0ff802d0046 0x2fa011c02d0182 0x51426e83890166) (w 0x8ec01b81e30d9e 0x15fc048806d0bde 0xa8c0be868f0d76 0xb8405d827f055a)) (q (w 0xdc0ff8056806f 0x3340554037822a 0x3c401b802c80af 0xb406080190046) (w 0x64421181588033 0xa3c081827c8047 0xc7a016c2a900c6 0x8c23640378356)))) (q (q (q (w 0x284272402382ea 0xcd2033c56d0506 0x2e408d408183a6 0x1860a88060810b) (w 0x182027c3f9009d 0x8dc0b640618556 0x24619a806d00d6 0x26e3f781cb07a5)) (q (w 0x11f4285838904c5 0x10c41f88019068a 0x2860bc801905da 0x142c059c27300a5) (w 0x1ab409586cb036a 0x3c400680a10dc6 0x28621880190b02 0x1ddc050801f0cb5))) (q (q (w 0x2fe03480a18d22 0x7c060c15f0cb1 0x28605080bf0176 0x2ec36a81510121) (w 0x24605086990dd2 0xe6c05fc3350dad 0x113c246848f0802 0x2d402e88391152)) (q (w 0xdc00c856d08ee 0x3361898334806f 0x2d402e8659069e 0x11dc0454037806e) (w 0xb2c0c64037806e 0x5ca06bc6cb0117 0x1e741e940dd85b2 0x642b6803b0802))))) (q (q (q (q (w 0x134142815c8077 0x147c22b81f30992 0x149403a83450a1e 0x9ec45083170a52) (w 0x134401d86eb0dc6 0x160407883ab092a 0x6432d810f0ada 0x183c06d80fa8077)) (q (w 0x1b2c11480b50052 0x39c3bb840101ae 0xdc01d80dd01ee 0x1bac06186bc8053) (w 0x12201dc10f0dc6 0x1af4141819503aa 0xb64375865b01ce 0x16042a986bc809b))) (q (q (w 0x196a03ac4010032 0xa403a804d0076 0x22c2454029806e 0x15b42c08597089e) (w 0xe5405a86cb0032 0xee01b8029081a 0xec026c05b0d95 0x38c014c0370052)) (q (w 0x6d43f382148077 0x16e24a84d10f22 0x7c407e818b015d 0x5fc17580d90472) (w 0xbbc181830900b6 0x18c0188343062a 0x103c01d839509ee 0x1ddc01b856d0052)))) (q (q (q (w 0x21a4014c01901e2 0xac4093868e8063 0x1a4401484770062 0x1a4408380e30052) (w 0x1bc0d940298052 0xbaa018c07702b2 0xf0c0ac806f027e 0x97a01bc25300ee)) (q (w 0x9e44508245050a 0x6fc2b183f3026e 0x6fc14980f109be 0xac409c403b81e2) (w 0xa40ff80bb00ba 0x314169807680b7 0xa415c86cf0076 0x1962031c0b500ba))) (q (q (w 0x16c03180758572 0x494071405b820e 0x96a02dc05b016a 0x139c17983a708ae) (w 0xb9c29281d905f2 0x6424a827b0dc2 0x18e02880f109be 0xd44285814b0435)) (q (w 0x65c3ed82270412 0xf0c01882ef031a 0x2d426f825305ae 0x16c07880290d96) (w 0x44406b80308117 0x18c36582b3016a 0x31420086eb10ae 0x22c20686e30076)))))) (q (q (q (q (q (w 0xa402d81ff0cb6 0x25c033403b81e2 0xfcc01d831f01e6 0x103437586e300a2) (w 0x6fc04583df0802 0x6401480f10cb6 0x2d402d822300b6 0xee02e80088053)) (q (w 0x1af415784db0f19 0x13dc29580430596 0x34412b86e30d96 0x5e4039818d0cb6) (w 0x1a440788777001a 0xedc385405b8076 0x62031c4df0fb6 0x32425640818102))) (q (q (w 0x137c1fc80cf015a 0x22c253828a8117 0x196c26f83f90352 0x22e078805b0076) (w 0x16c04580630689 0xcb202dc01901e2 0xee02d80730076 0x1ba404080290daa)) (q (w 0x284014c0290076 0x7fc03481648077 0x1434085405b8076 0xfc400c83450a1e) (w 0xec014843101e2 0x7fc0b2805b0182 0xc34108403b8076 0x642ea831e80b7)))) (q (q (q (w 0x1ac19a40638052 0x1b5406280290176 0x3c401d81bf0f1a 0x101404d408182a2) (w 0x644115800f0c3a 0x35403880190052 0x8ac30e408b82a2 0xdc0ac84050282)) (q (w 0x54406a80710116 0x22c14486d68117 0xc7c00c80810b02 0xbdc0d2406380c6) (w 0x20413280cc8103 0x25e32c822b0103 0x18c01d8663069e 0x246048802880c7))) (q (q (w 0x29415581130709 0x26c007822b0d1e 0x101401181e90322 0x35403880290032) (w 0x22c36b400f82a2 0xa42ea8091001e 0x3e031831f0032 0xd3c01d80970cc5)) (q (w 0x3e01d800f0cc6 0x3c011c03b0409 0xbc433e824080c7 0x1140c887e10292) (w 0xd8c161806d00ee 0x35415c80bb0582 0x1d40a882a70026 0x242007c00f00c6))))) (q (q (q (q (w 0xec33186c310fe 0x3c43f831e80c7 0x1d8405c815280e3 0xd141bc850f0536) (w 0x642ea803b084e 0x1a3a045c0f10052 0x5440308411006e 0x101405f406181aa)) (q (w 0x1dc036806103d2 0x175414185670116 0x54406a8575092a 0x642c080f10052) (w 0x3c03180710c22 0x20410e832480c3 0x1c43298659069e 0x3e007806300c2))) (q (q (w 0x5409140238046 0x1140c881490016 0xd8c161806d00ee 0x8c06a80bb0582) (w 0x3c0a880130572 0x12a2005c00f00ea 0xec07884eb0b56 0x1e00384e8801f)) (q (w 0xd141bc850f0299 0x3c400c80290b02 0x6ec3c580068027 0x10cc2c680ab09d6) (w 0xec07f80130856 0xa0c11d85d50ada 0x1e07880190052 0x4c25180c70f19)))) (q (q (q (w 0x64141823b068a 0x173c17f401581e2 0x13ac11a84af09d2 0x15b401d878d018e) (w 0xa4141823b0baa 0x1bea011c0f10032 0x6ec24e856701fe 0x16042b6803b0046)) (q (w 0xa4141823b0baa 0x163407884dd0032 0x1c00a842b0866 0x5618f80078052) (w 0x1d8400c40238016 0x31418940458052 0xa0413a836305ca 0x18601483fd054a))) (q (q (w 0x113c229846d0d35 0x18e34a80290032 0x114c23a80850df5 0xa41fe80190076) (w 0x21a2036c1d71072 0x2c011842700c2 0xbdc0c8864480e3 0x18615c80610a82)) (q (w 0x18e00c80630b2d 0x17c203ac19f0475 0x84410b806f0442 0x1dc14387ec80ef) (w 0x1d400980b1018e 0x184347806309ba 0x1c42c7850b0176 0x16042b680f10046))))))) (q (q (q (q (w 0x1b2030c0190016 0x11bc01280cb0376 0x15b4268842b0b1a 0x3c400c8029092a) (w 0xc45080e0804b 0x9343b74003892a 0xf74021806f021a 0x6d418a811d0422)) (q (w 0x159c14980b70172 0xa140588005018e 0x165c22780030026 0x132436b85e30b8e) (w 0xae4022857701ea 0x134405d83fd054a 0x142c1bc84950ada 0xa54012858f0a1e))) (q (q (w 0x64014800b0b02 0x6d403b400581e2 0xa1405880c70526 0x165c22980030026) (w 0x3d426485e30b8e 0x143c28583790176 0x1a3c2c080250b1e 0xa4005856d09a2)) (q (w 0x143b080f10032 0x15b4011829500c2 0x1c2a001c0190052 0x6fc215858d00ae) (w 0x1607884df0052 0x13843a782450381 0x254009850f0ec2 0x142c7837902c6)))) (q (q (q (w 0xc26f81bf10ae 0xa41fe856d01e2 0xe00c85810016 0xec00182050045) (w 0x1600386bc8007 0x101401b81f100a5 0x1b2c2ea86eb048e 0x1ba406a80290d7a)) (q (w 0xc00a865b0076 0x400186910032 0x1f2c44740078006 0x1b8c041852302e2) (w 0x142c00c856d0052 0x2e078850f0a1a 0x1d840f080b90df5 0x15b401d88b90bde))) (q (q (w 0x228400c80290baa 0x59414185670016 0xa4176856d0d7a 0x134424a80190b02) (w 0x4e00180f1000e 0x1bac254840501bd 0xd1432d86bd0baa 0x6401d86e9000a)) (w 0x134424a80030052 0x1600980f1000e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1572905),(1,1867969),(2,1867958),(4,12953321557),(5,77379665035417923240124488),(6,11812470869),(7,4624656816116458565026134146301956),(8,15638241382),(11,128657491853459),(12,1867902),(13,66498742218951370453647492),(14,120959165268121),(15,792686866435735577),(16,2190757759251507756845122004975641),(18,125351238541337),(19,1031434828539830425),(20,1867872),(21,7416455909376351477862),(22,905324141758062694),(23,8449509606301105332326),(24,8117432186375867990164),(25,116561655931021),(26,905324691513966745),(28,100616656371814),(29,1867861),(30,7895891080516546781208),(31,14362927207),(32,16040050790),(35,77380034150460426097049696),(36,127556637737062),(37,455617246650586417088082116625),(38,905329090432933984),(39,70122383470058210811371545),(42,1810517),(44,4706086068665665137975597885816873),(45,1062955627482316964),(46,12953329760),(47,58337570410144421007138841),(50,756688309946753156),(51,571987391997485072),(52,12953264213),(53,64079968314580418912460897),(55,1155205),(57,10805780576),(58,468429891482886149),(60,130857454321766),(61,761161669044142105),(62,1071965574308085862),(63,118210990227558),(67,819750800901554279),(68,100067035111527),(70,100067035119783),(71,11678236816),(73,15638012006),(76,3837319124235667644433),(78,8560194582591139094669),(79,15839035553),(83,3247009793179455217672),(84,1450145),(85,267426484283631321270376931332),(89,8707705472689257062553),(93,1581233),(94,819742003801809045),(101,267426484283631321269638701060),(105,127558718357668),(114,8634058123377506631851),(115,15637749862),(116,178672921362436),(120,1867876),(123,100616656707686),(128,15369314469),(132,118210990497894),(135,13422501913),(143,532378599608658535335627849753),(148,12483108952),(149,67077457846357),(153,11879653521),(154,88516390494216),(158,12550660251),(163,14631264419),(165,10805797005),(166,172883715333817580021772688454171683340292),(168,12953329817),(170,864793944269144196),(171,12550537342),(173,120957017735308),(175,12953542741),(176,905319193217540233),(178,1573032),(179,972895730502123622),(180,963872587053523041),(183,50583441154067),(192,432370855209844752),(194,12953329823),(195,10805829728),(196,1153049063324942481),(198,11678261344),(199,10805780625),(205,14647205735268983578649),(206,1941733),(211,1062975419295539302),(214,8560181062994285076582),(220,490940743599890452),(228,6530611312989726621721),(231,1062975419631083653),(232,15369281669),(239,15905841244),(245,17248010336),(246,864775246866464808),(250,70125113921492577663877265),(251,119),(252,69218936178212807294337126),(253,116561186078880),(254,1071984269093052518),(256,125907504537702),(258,116561186054228),(259,1040494),(260,12550791339),(262,1941709),(263,1941739),(264,129754184581260),(267,129754184630436),(269,129754184630412),(270,12953460905),(273,120959165210720),(274,15772115115),(276,102815679930470),(279,15906250893),(280,756693258285949060),(281,8449514106052442112136),(292,842269348928454796),(293,140752857989289),(295,131403519107230),(297,1532067),(298,8818606645400569249932),(304,1153052362329628774),(306,12953542817),(308,11879653534),(309,12953460894),(311,972895729294237792),(312,1490995),(319,17248559230),(331,3579064713798857465873),(337,12953510014),(362,1004420375252033633),(363,117110874587285),(364,14362935495),(365,1071982617677865062),(373,108312768168068),(374,141300130111585),(378,120960977477819),(391,9445804952206466400352),(399,1490998),(405,7084234318181971599392),(410,12953542800),(418,8523710556),(425,574464631271698236443916009613),(433,12953510032),(448,116558433886297),(454,572013784035156041),(455,16040058998),(458,14027399264),(499,69827176546398),(503,968391031363125350),(507,3136275277845557878804),(515,119311441666144),(524,977397680794959969),(549,50583239426073),(550,905329640255856742),(552,574462213383165519038013177992),(567,59380540940324),(571,17248559200),(603,1450142),(608,55617339886201041664155656),(699,69827176439895),(730,8449581673792694001800),(752,7896161326732772384852),(784,1053962173800874068),(816,7896026211047369875496),(851,3579064689608527872017),(892,58156300983702769641168045028365549588),(895,831925026245498467605738160144),(955,1450153),(958,47834460618772),(972,3136275277845490769940),(980,14228603040),(983,436897548071370772),(1007,328785314464317460),(1009,128655344099495),(1012,46732599918617),(1044,31435650374687562276347921),(1057,14832795840),(1068,486439343197167636),(1079,995412078834753689),(1085,70125113998062017867710609),(1087,6912663593),(1099,77379960363470937186582646),(1104,468429893161000965),(1107,218255809880082),(1108,5838921753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x98429182070031 0xa40b2801905da 0x1bc0aa40078006 0xa4c0da8211042e) (w 0x5340588287018e 0x142c014801901e2 0xe340f640138006 0x163445080130cb6)) (q (w 0xbb414a86cb0016 0x143c28680190b02 0xa40b287770002 0xc00384d1092a) (w 0x1e07880050a16 0x1b8c08f85770dd5 0x160401d86e909ba 0xc00c865b07fa))) (q (q (w 0x1baa005c0f10052 0x46c07580ef07de 0x6ec0e18291001e 0xec37480210dc6) (w 0xff41a284330856 0x3e07880190052 0x10c05480e70429 0x2ac06581b50242)) (q (w 0x5e4005800f00ea 0x10ac11482d70062 0xff41a286cb084e 0x3c401d86e90cb6) (w 0x59407b80070032 0x2e00280030052 0xb641f3852300f9 0x7b401583c508a6)))) (q (q (q (w 0x1414a80f70016 0x59400080190b02 0xd12005c0030052 0x3e00c865b004a) (w 0xaa41c680350dc5 0x11bc0da800f03da 0x3c400081650016 0xc00282950052)) (q (w 0x126c001c0070032 0x1e2b48002800b 0xa005c4f50005 0x624001400f860a) (w 0x5627980028027 0xa00cc19d0005 0x141804021896a 0x8e1858002800b))) (q (q (w 0xa012c4f10005 0x8cc00140298966 0xd606980028057 0xa01bc24b0005) (w 0x16d4001403b839e 0x11610080028087 0xa008c0110005 0xb6c001405383f2)) (q (w 0x1860d3800280af 0xa013c0270005 0x74400140638202 0xbe017800280db) (w 0x19a001c0590005 0x4a434786cf1052 0x16618f8659021e 0x21ea01ec03d0cad))))) (q (q (q (q (w 0x18c19a801305c6 0x85c019807f0fc6 0x18c10e80610422 0x4e1ab800701ce) (w 0x6b404680bb042d 0x1be049810900fe 0xd4038c0330421 0x6b418a8058806b)) (q (w 0x1c00880bb006a 0x16600982f500de 0x1f8c02483370055 0x84410b803305ea) (w 0x39c031821d00c2 0x1e2015c357000e 0x95410d808d0052 0xb54212814b0422))) (q (q (w 0xbd43d4818504d6 0x1c1ab80590056 0x2f403540298032 0xf5c05d8335057a) (w 0x1c009806f0832 0x87402d401384ca 0x9c402f402b80c6 0xf40158661063e)) (q (w 0xa420f856d0026 0x4c02a86d48027 0x109c0ef8029000e 0x10c04740138052) (w 0x59c12c810502c2 0x24c0fe810900fe 0x5440fd40298816 0x314035402b800e)))) (q (q (q (w 0xd40da83350526 0xa0c00380110176 0x1c02a86c3007b 0xa401582f510de) (w 0x5a2009c013000e 0x4c014c5e102be 0x5a009c019000e 0x85c00782eb044a)) (q (w 0x18c10e80610076 0x18200bc14700a6 0x1c031821d00e2 0x1a64141805e8077) (w 0x1c0af86c30cc6 0x4c00b803b0ada 0x3c28380e48087 0x18c10e8061042e))) (q (q (w 0x7f403f825900de 0x3e02180130126 0x1aec347829700cd 0xec1c086d50cb2) (w 0x3e0038043001e 0x83c1a284310c41 0x3c021c50b041a 0xf2007c013000e)) (q (w 0x1c0af86c302a2 0xac0078013002e 0x1c0218029001e 0x27c018400f8026) (w 0x18417787af018a 0x4ac36582290a16 0x210c0b2858100c6 0x4e00386e907e2)))))) (q (q (q (q (q (w 0x2ec2a4400f801e 0x104008827f0032 0x28c2284017801e 0x55c099800d031e) (w 0x59407380630d96 0x5c00386e9001e 0x5e1298052801f 0x3c23b8395006d)) (q (w 0xa6022800f009a 0x56c019822f00c1 0x1c0068269027a 0x1040f580468057) (w 0x2ec00c85508063 0x3c019c477072a 0x88c32d40378126 0x1b2c00b86eb009e))) (q (q (w 0xdc37486bd1086 0xa4003800f0126 0x2ec00c8896802f 0x7dc2c0801108ee) (w 0x1cc1954037801e 0x185c37c403d82f2 0x1fa43cc80a7114e 0x196c06880511152)) (q (w 0x16041fa803d003a 0x210c37186910506 0x5c01b86e90d7a 0xa400381f7001e) (w 0x7ac00c830e802f 0x4401840298082 0x3e00780170052 0x461a2850b0075)))) (q (q (q (w 0x4a00bc0190069 0x1b401040298572 0x6e437f40218046 0x34430481790d4e) (w 0x1a3c32c819b0f52 0x1b5421885810256 0x4c22683270052 0x8e0038381001e)) (q (w 0x1ea2014c0070da9 0x1a3c32c8051026a 0x1c00886cf0063 0xae400740118862) (w 0x4401480358026 0x460098023006a 0x4e15c80070f51 0x8e008800f00ba))) (q (q (w 0x3c2b6838f00ad 0xa400186908053 0x922001c0070126 0x61c0c6824f06a6) (w 0x15c073802b00c6 0x974260402981ee 0xf43ef800d01d6 0x1a4415984e300a2)) (q (w 0x1b2c00186e30052 0x1ba4421865b01a2 0x44003800f0046 0x4600782a30007) (w 0xc007803902c9 0x4c00740038022 0xba008c00302a2 0x440b24013805a))))) (q (q (q (q (w 0xe00780030026 0xcd4129808703e9 0x2c10e80630576 0x21fc001400f8006) (w 0x4400786988023 0x1c15c86d50d86 0x57c007c0070daa 0x7fc00f86588027)) (q (w 0x44347401f843a 0x4c007801f0d76 0xa9443d8362803f 0x12005c00b00c6) (w 0x6e40de81b701d2 0x34422588590f5e 0x10c40b786590d1e 0x3c1f8800b064e))) (q (q (w 0x1a62002c01f0026 0x9c18f800710fe 0x2400382050006 0xca002c00502a2) (w 0x84a002c005004a 0x6403182170112 0x5400b40098006 0x2e002821d00c6)) (q (w 0x4434c400f800e 0x81400780070d86 0x57c367400f800e 0x57c0184005800a) (w 0xeac00580050756 0x160078069001e 0x2600a87770011 0xabc004887f0d21)))) (q (q (q (w 0x2600280030d7a 0x1ea005c00502c9 0x6002800b0002 0x3410b82090319) (w 0x3e00c80630eee 0x60400681dd0391 0x3441fb8799007a 0x32008c0050006)) (q (w 0x9bc25b82cb031a 0x12c00886e3080e 0x1a4426c82b30012 0x3441fc86cb001e) (w 0x1c374865b0002 0x6a004c003000a 0xcf40328231013a 0x641ca80250042))) (q (q (w 0xc5c04c8010801b 0xbbc00686e307ee 0x24375803f0efa 0x1b2c007869109b2) (w 0xfe406880011086 0xc32d80070dd2 0x1ddc0594001800a 0x1b2c00e801900c6)) (q (w 0x1c00280011086 0x16 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h26 h28 h30 h33 h56 h58 h60 h62 h64 h94 h95 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475261 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z973,Z2250,Z3663⟩,⟨(R u71 Z321 71),Z1229,Z2466,(R Z3972 u14 14)⟩,⟨Z523,(R Z1735 u33 33),(R u37 Z2712 37),Z4094⟩,⟨(R (R Z782 u14 14) u32 32),(R u101 (R u71 Z1988 71) 101),(R u62 (R u57 Z3106 57) 62),(R (R Z782 u14 14) u32 32)⟩⟩,⟨⟨(R u1 Z39 1),Z1054,(R u101 Z2311 101),Z3820⟩,⟨(R u71 Z364 71),(R u95 Z1384 95),Z2553,(R Z4000 u22 22)⟩,⟨(R (R Z572 u28 28) u140 140),Z1813,(R Z2804 u126 126),Z4131⟩,⟨Z804,(R u57 Z2070 57),(R u120 Z3298 120),Z804⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1127 u94 94),Z2368,Z3919⟩,⟨(R u65 Z424 65),(R u95 Z1584 95),Z2626,Z4040⟩,⟨Z635,Z1869,(R u120 Z2896 120),Z635⟩,⟨Z880,(R u122 Z2159 122),Z3384,Z880⟩⟩,⟨⟨Z186,Z1209,Z2411,Z3950⟩,⟨Z481,(R u95 Z1638 95),Z2663,(R Z4066 u32 32)⟩,⟨(R u7 Z710 7),(R u37 Z1910 37),(R u57 Z2926 57),(R u7 Z710 7)⟩,⟨Z932,Z2225,Z3505,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z995 u28 28) u148 148),Z2256,Z3691⟩,⟨(R u71 Z330 71),(R u57 Z1250 57),Z2482,(R Z3979 u14 14)⟩,⟨Z532,Z1753,(R (R Z2748 u113 113) u125 125),Z4106⟩,⟨Z790,Z2011,(R u62 (R u30 Z3167 30) 62),Z790⟩⟩,⟨⟨(R u65 Z63 65),(R Z1072 u69 69),Z2330,Z3854⟩,⟨(R u71 Z368 71),Z1428,(R (R Z2562 u58 58) u178 178),(R Z4005 u22 22)⟩,⟨Z586,Z1822,Z2824,Z4135⟩,⟨(R u1 Z828 1),(R Z2086 u33 33),(R (R Z3313 u124 124) u126 126),(R u1 Z828 1)⟩⟩,⟨⟨Z157,(R u7 Z1148 7),(R Z2378 u126 126),Z3926⟩,⟨Z444,(R u95 Z1589 95),(R (R Z2644 u113 113) u123 123),Z4049⟩,⟨(R Z651 u69 69),(R u101 Z1889 101),(R u120 Z2907 120),(R Z651 u69 69)⟩,⟨Z897,Z2188,Z3390,Z897⟩⟩,⟨⟨Z284,(R u120 Z1215 120),Z2418,Z3955⟩,⟨(R Z492 u90 90),(R Z1658 u94 94),Z2677,(R Z4070 u32 32)⟩,⟨(R u71 Z736 71),(R u101 Z1933 101),(R u122 (R u121 Z2980 121) 122),(R u71 Z736 71)⟩,⟨(R Z943 u3 3),(R u60 Z2231 60),Z3613,(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1017,Z2264,Z3706⟩,⟨Z334,(R u30 (R u26 Z1305 26) 30),Z2486,(R Z3984 u32 32)⟩,⟨Z541,Z1761,(R (R Z2776 u22 22) u56 56),Z4113⟩,⟨Z796,(R u120 Z2051 120),Z3211,Z796⟩⟩,⟨⟨(R u65 Z67 65),Z1109,(R u62 Z2341 62),(R Z3898 u14 14)⟩,⟨Z387,(R (R Z1444 u90 90) u124 124),(R (R Z2567 u58 58) u178 178),(R Z4009 u22 22)⟩,⟨Z594,(R Z1842 u164 164),(R u120 Z2837 120),Z4142⟩,⟨(R u65 Z849 65),Z2124,Z3321,(R u65 Z849 65)⟩⟩,⟨⟨Z161,(R u71 Z1167 71),Z2385,(R Z3939 u14 14)⟩,⟨(R u26 Z456 26),(R u95 Z1594 95),(R u60 Z2649 60),(R Z4054 u29 29)⟩,⟨Z693,(R u101 Z1895 101),(R u120 Z2911 120),Z693⟩,⟨Z909,(R Z2195 u171 171),Z3427,Z909⟩⟩,⟨⟨Z293,(R u120 Z1221 120),Z2434,(R Z3963 u14 14)⟩,⟨Z499,Z1723,(R u120 Z2685 120),(R Z4074 u32 32)⟩,⟨(R u71 Z746 71),(R u101 Z1939 101),(R u60 (R u57 Z3002 57) 60),(R u71 Z746 71)⟩,⟨Z950,(R u60 Z2235 60),Z3637,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1021,(R Z2275 u124 124),Z3754⟩,⟨(R u7 Z343 7),(R (R (R Z1363 u28 28) u31 31) u155 155),(R u57 Z2497 57),Z3990⟩,⟨Z551,(R (R Z1787 u3 3) u33 33),(R u120 Z2791 120),Z4121⟩,⟨Z800,(R u120 Z2056 120),(R (R (R Z3235 u31 31) u64 64) u191 191),Z800⟩⟩,⟨⟨Z87,Z1121,Z2356,(R Z3908 u29 29)⟩,⟨(R u1 Z402 1),(R u95 Z1580 95),Z2607,(R Z4016 u22 22)⟩,⟨Z598,Z1857,Z2845,Z4153⟩,⟨Z868,(R (R Z2138 u58 58) u170 170),Z3327,Z868⟩⟩,⟨⟨Z182,(R u71 Z1174 71),Z2401,(R Z3944 u29 29)⟩,⟨Z470,(R u95 Z1602 95),(R u60 Z2656 60),(R Z4058 u29 29)⟩,⟨(R Z701 u94 94),(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57),(R Z701 u94 94)⟩,⟨Z921,(R (R Z2220 u105 105) u123 123),Z3472,Z921⟩⟩,⟨⟨(R u7 Z305 7),Z1225,(R (R Z2458 u64 64) u176 176),(R Z3968 u14 14)⟩,⟨(R Z514 u3 3),Z1728,(R Z2697 u124 124),Z4086⟩,⟨Z758,(R u37 (R u7 Z1962 7) 37),(R u57 Z3012 57),Z758⟩,⟨Z961,(R u60 Z2239 60),Z3647,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z976,Z2251,Z3665⟩,⟨(R u71 Z322 71),(R u57 (R u26 Z1239 26) 57),Z2472,(R Z3973 u14 14)⟩,⟨Z525,Z1749,(R u101 Z2729 101),Z4102⟩,⟨Z785,(R u101 (R u71 Z1997 71) 101),(R u62 (R u57 Z3110 57) 62),Z785⟩⟩,⟨⟨(R u1 Z44 1),Z1056,(R u101 Z2317 101),Z3821⟩,⟨(R u71 Z365 71),(R (R Z1391 u89 89) u123 123),Z2554,(R (R Z4001 u22 22) u29 29)⟩,⟨Z575,Z1814,Z2806,Z4132⟩,⟨Z809,(R u57 Z2074 57),(R u120 Z3299 120),Z809⟩⟩,⟨⟨Z141,(R Z1128 u94 94),Z2370,Z3920⟩,⟨(R (R Z436 u89 89) u105 105),(R u95 Z1585 95),(R (R Z2641 u113 113) u123 123),Z4041⟩,⟨Z638,Z1870,(R u120 Z2899 120),Z638⟩,⟨(R u26 Z884 26),(R Z2165 u105 105),Z3385,(R u26 Z884 26)⟩⟩,⟨⟨Z187,Z1210,Z2412,Z3951⟩,⟨Z484,(R u95 Z1639 95),(R u60 Z2667 60),(R Z4067 u32 32)⟩,⟨(R u7 Z714 7),(R u37 Z1911 37),(R u57 Z2927 57),(R u7 Z714 7)⟩,⟨Z935,(R u60 Z2226 60),Z3506,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z996 u28 28) u148 148),Z2258,Z3696⟩,⟨(R u71 Z331 71),(R u57 Z1251 57),Z2483,(R Z3980 u22 22)⟩,⟨Z535,Z1754,Z2753,Z4107⟩,⟨Z791,Z2022,(R u62 (R u30 Z3168 30) 62),Z791⟩⟩,⟨⟨(R u65 Z64 65),(R Z1075 u69 69),(R u62 Z2332 62),Z3866⟩,⟨(R u71 Z369 71),Z1437,(R (R Z2563 u58 58) u178 178),(R Z4006 u22 22)⟩,⟨Z587,Z1831,(R Z2829 u56 56),Z4139⟩,⟨(R Z833 u145 145),Z2117,Z3317,(R Z833 u145 145)⟩⟩,⟨⟨Z158,(R u71 Z1161 71),(R Z2380 u126 126),Z3928⟩,⟨(R u26 Z450 26),(R u95 Z1590 95),(R Z2645 u123 123),(R (R Z4050 u29 29) u32 32)⟩,⟨Z680,(R u101 Z1890 101),(R u120 Z2908 120),Z680⟩,⟨Z902,(R Z2191 u171 171),Z3412,Z902⟩⟩,⟨⟨Z285,(R u120 Z1217 120),Z2420,Z3959⟩,⟨Z493,(R u101 (R u65 Z1692 65) 101),(R u120 Z2679 120),(R Z4071 u32 32)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u101 Z1936 101),(R (R (R u122 (R Z2998 u90 90) 122) u124 124) u126 126),(R u95 (R u71 Z739 71) 95)⟩,⟨Z945,Z2232,Z3632,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1018,Z2267,Z3746⟩,⟨(R u7 Z339 7),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2487,Z3986⟩,⟨Z545,Z1763,(R u120 Z2780 120),Z4115⟩,⟨Z797,Z2052,(R (R Z3232 u64 64) u191 191),Z797⟩⟩,⟨⟨(R u65 Z68 65),Z1112,(R u62 Z2343 62),Z3900⟩,⟨(R u1 Z389 1),(R (R Z1446 u90 90) u124 124),(R u122 Z2582 122),(R Z4010 u22 22)⟩,⟨Z595,(R Z1843 u164 164),(R u120 Z2839 120),Z4146⟩,⟨(R (R Z859 u89 89) u113 113),Z2126,Z3322,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R Z164 u3 3),(R u95 (R u71 Z1169 71) 95),Z2388,Z3940⟩,⟨(R u26 Z460 26),(R u95 Z1595 95),Z2650,(R Z4055 u29 29)⟩,⟨Z696,(R u101 Z1896 101),(R u57 Z2919 57),Z696⟩,⟨(R Z914 u90 90),(R (R Z2217 u105 105) u123 123),Z3430,(R Z914 u90 90)⟩⟩,⟨⟨(R Z295 u69 69),Z1222,Z2435,(R (R Z3964 u14 14) u29 29)⟩,⟨Z503,Z1724,(R u120 Z2686 120),(R Z4078 u32 32)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u101 Z1940 101),(R u60 (R u57 Z3003 57) 60),(R u95 (R u71 Z748 71) 95)⟩,⟨Z952,Z2236,Z3641,Z952⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1022,(R u37 Z2278 37),Z3756⟩,⟨(R u7 Z344 7),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2541,Z3991⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1788 u3 3) u33 33),(R u120 Z2792 120),Z4122⟩,⟨Z801,(R u120 Z2057 120),(R (R (R Z3236 u31 31) u64 64) u191 191),Z801⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1123 u94 94),Z2359,(R Z3910 u32 32)⟩,⟨(R Z410 u137 137),(R u95 Z1581 95),(R Z2615 u179 179),(R Z4034 u29 29)⟩,⟨Z599,Z1865,Z2858,Z4157⟩,⟨(R u26 Z873 26),(R (R Z2140 u58 58) u170 170),Z3328,(R u26 Z873 26)⟩⟩,⟨⟨Z183,(R u95 (R u71 Z1175 71) 95),Z2404,(R Z3945 u32 32)⟩,⟨Z473,(R u95 Z1604 95),Z2657,(R Z4059 u29 29)⟩,⟨(R Z702 u94 94),Z1905,(R u57 Z2923 57),(R Z702 u94 94)⟩,⟨Z922,(R Z2221 u123 123),Z3475,Z922⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u120 Z1226 120),(R (R Z2460 u64 64) u176 176),(R Z3969 u14 14)⟩,⟨(R Z515 u3 3),Z1729,Z2700,Z4088⟩,⟨Z765,(R u37 (R u7 Z1971 7) 37),(R u57 Z3013 57),Z765⟩,⟨Z964,(R u60 Z2240 60),Z3649,Z964⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z992 u28 28) u148 148),Z2253,Z3666⟩,⟨(R u71 Z327 71),(R u57 (R u26 Z1244 26) 57),Z2473,(R Z3974 u14 14)⟩,⟨Z526,Z1750,(R u101 Z2736 101),Z4104⟩,⟨Z787,(R u101 (R u71 Z1999 71) 101),(R u62 (R u57 Z3111 57) 62),Z787⟩⟩,⟨⟨(R u1 Z45 1),Z1058,(R (R Z2325 u105 105) u125 125),Z3822⟩,⟨(R u71 Z366 71),Z1425,Z2557,(R (R Z4002 u22 22) u32 32)⟩,⟨Z580,Z1817,Z2817,Z4133⟩,⟨Z811,(R u57 Z2076 57),Z3300,Z811⟩⟩,⟨⟨Z155,(R u7 Z1135 7),Z2373,Z3922⟩,⟨Z440,(R u95 Z1586 95),(R (R Z2642 u113 113) u123 123),Z4043⟩,⟨Z644,(R u37 Z1875 37),(R u120 Z2902 120),Z644⟩,⟨Z891,Z2170,Z3386,Z891⟩⟩,⟨⟨Z188,(R u120 Z1212 120),Z2414,Z3952⟩,⟨(R Z489 u90 90),(R u95 Z1642 95),(R u120 Z2674 120),(R Z4068 u32 32)⟩,⟨(R u7 Z723 7),(R u37 Z1913 37),(R u57 Z2928 57),(R u7 Z723 7)⟩,⟨(R Z938 u3 3),Z2227,Z3547,(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1000,Z2260,Z3701⟩,⟨(R u71 Z332 71),(R u30 (R u26 Z1293 26) 30),Z2484,Z3982⟩,⟨Z538,Z1757,(R u62 Z2758 62),Z4108⟩,⟨Z794,Z2029,(R u62 (R u30 Z3178 30) 62),Z794⟩⟩,⟨⟨(R u65 Z65 65),Z1105,(R u62 Z2335 62),Z3868⟩,⟨(R u71 Z370 71),(R (R Z1442 u90 90) u124 124),(R (R Z2565 u58 58) u178 178),(R Z4007 u22 22)⟩,⟨Z588,(R Z1839 u164 164),(R u120 Z2833 120),Z4140⟩,⟨(R u65 Z840 65),Z2121,Z3319,(R u65 Z840 65)⟩⟩,⟨⟨Z159,(R u95 (R u71 Z1163 71) 95),(R Z2381 u126 126),Z3930⟩,⟨(R u26 Z454 26),(R u95 Z1591 95),(R (R Z2646 u113 113) u123 123),(R Z4052 u29 29)⟩,⟨Z683,(R u101 Z1891 101),(R u120 Z2909 120),Z683⟩,⟨Z903,(R Z2193 u171 171),Z3424,Z903⟩⟩,⟨⟨Z287,Z1219,Z2432,(R Z3960 u14 14)⟩,⟨Z496,(R u101 (R u65 Z1698 65) 101),(R u120 Z2680 120),(R Z4072 u32 32)⟩,⟨(R u71 Z742 71),(R u101 Z1937 101),(R u60 (R u57 Z3000 57) 60),(R u71 Z742 71)⟩,⟨Z947,(R u60 Z2233 60),Z3633,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1019,(R Z2270 u124 124),Z3752⟩,⟨(R u7 Z341 7),Z1341,(R u57 Z2490 57),Z3987⟩,⟨Z546,Z1765,(R u120 Z2783 120),Z4117⟩,⟨Z798,(R u120 Z2054 120),(R (R (R Z3233 u31 31) u64 64) u191 191),Z798⟩⟩,⟨⟨(R u65 Z69 65),Z1114,(R u62 Z2346 62),(R Z3902 u22 22)⟩,⟨(R u1 Z396 1),(R u95 Z1487 95),(R Z2590 u113 113),(R Z4011 u22 22)⟩,⟨Z596,(R Z1844 u164 164),(R u120 Z2841 120),Z4147⟩,⟨Z864,Z2128,Z3323,Z864⟩⟩,⟨⟨Z178,(R u71 Z1171 71),Z2392,(R Z3941 u22 22)⟩,⟨(R Z462 u14 14),(R u95 Z1597 95),Z2651,(R Z4056 u29 29)⟩,⟨(R Z699 u94 94),(R u101 Z1898 101),(R u57 Z2920 57),(R Z699 u94 94)⟩,⟨Z917,(R Z2218 u105 105),Z3469,Z917⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1223 120),Z2439,(R (R Z3965 u14 14) u32 32)⟩,⟨Z509,Z1726,Z2689,Z4080⟩,⟨(R u71 Z749 71),Z1957,(R u57 Z3010 57),(R u71 Z749 71)⟩,⟨Z956,(R u60 Z2237 60),Z3644,Z956⟩⟩⟩,⟨⟨⟨Z35,Z1051,(R u37 Z2281 37),Z3810⟩,⟨(R u71 Z361 71),(R (R Z1365 u28 28) u155 155),Z2545,Z3992⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1791 u3 3) u33 33),(R u120 Z2795 120),Z4123⟩,⟨Z802,Z2059,(R u95 Z3257 95),Z802⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1124 u94 94),Z2362,Z3914⟩,⟨(R u65 Z415 65),(R u95 Z1582 95),(R Z2616 u179 179),(R Z4035 u32 32)⟩,⟨Z628,Z1867,(R u120 Z2886 120),Z4161⟩,⟨(R u26 Z878 26),(R (R Z2141 u58 58) u170 170),Z3359,(R u26 Z878 26)⟩⟩,⟨⟨Z184,Z1182,Z2408,Z3947⟩,⟨Z477,(R u95 Z1605 95),(R u60 Z2661 60),(R Z4060 u29 29)⟩,⟨(R Z703 u94 94),(R u37 Z1906 37),(R u57 Z2924 57),(R Z703 u94 94)⟩,⟨Z924,(R (R Z2222 u105 105) u123 123),Z3500,Z924⟩⟩,⟨⟨(R u71 Z319 71),(R u120 Z1227 120),(R (R Z2461 u64 64) u176 176),(R Z3970 u14 14)⟩,⟨Z520,Z1732,(R u37 Z2703 37),Z4090⟩,⟨Z776,(R u37 (R u7 Z1973 7) 37),(R u57 Z3014 57),Z776⟩,⟨Z969,(R u60 Z2242 60),Z3651,Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z994 u28 28) u148 148),Z2254,Z3670⟩,⟨(R u71 Z328 71),(R u57 (R u26 Z1245 26) 57),Z2475,(R Z3975 u14 14)⟩,⟨Z529,Z1752,(R u101 Z2742 101),Z4105⟩,⟨Z788,(R u101 (R u71 Z2000 71) 101),(R u57 Z3116 57),Z788⟩⟩,⟨⟨(R u65 Z62 65),Z1067,Z2329,Z3823⟩,⟨(R u71 Z367 71),Z1426,Z2560,(R Z4004 u22 22)⟩,⟨Z581,Z1818,Z2821,Z4134⟩,⟨(R u1 Z814 1),(R u57 Z2080 57),(R u120 Z3310 120),(R u1 Z814 1)⟩⟩,⟨⟨Z156,(R u7 Z1139 7),(R Z2376 u126 126),Z3924⟩,⟨(R u26 Z443 26),(R u95 Z1588 95),(R Z2643 u113 113),Z4045⟩,⟨(R Z647 u69 69),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2906 120),(R Z647 u69 69)⟩,⟨Z894,Z2183,Z3388,Z894⟩⟩,⟨⟨Z189,Z1213,Z2415,Z3953⟩,⟨(R Z490 u90 90),Z1651,Z2676,(R Z4069 u32 32)⟩,⟨(R u71 Z733 71),(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u71 Z733 71)⟩,⟨(R Z940 u3 3),(R u60 Z2229 60),Z3550,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1009,Z2262,Z3703⟩,⟨(R u71 (R Z333 u69 69) 71),(R u30 (R u26 Z1294 26) 30),Z2485,(R Z3983 u29 29)⟩,⟨Z540,Z1760,(R u62 Z2770 62),Z4109⟩,⟨Z795,(R Z2034 u56 56),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z795⟩⟩,⟨⟨(R u65 Z66 65),Z1106,Z2340,Z3896⟩,⟨Z386,(R (R Z1443 u90 90) u124 124),(R (R Z2566 u58 58) u178 178),(R Z4008 u22 22)⟩,⟨Z593,(R Z1840 u164 164),(R u120 Z2834 120),Z4141⟩,⟨(R u65 Z843 65),Z2122,Z3320,(R u65 Z843 65)⟩⟩,⟨⟨Z160,(R u71 Z1165 71),Z2382,Z3938⟩,⟨Z455,(R u95 Z1592 95),Z2647,(R Z4053 u29 29)⟩,⟨Z687,(R u101 Z1892 101),(R u120 Z2910 120),Z687⟩,⟨Z906,(R Z2194 u171 171),Z3425,Z906⟩⟩,⟨⟨Z290,Z1220,Z2433,(R (R Z3961 u14 14) u22 22)⟩,⟨Z497,Z1712,Z2683,(R Z4073 u32 32)⟩,⟨(R u95 (R u71 Z745 71) 95),(R u101 Z1938 101),(R u60 (R u57 Z3001 57) 60),(R u95 (R u71 Z745 71) 95)⟩,⟨Z948,Z2234,Z3635,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1020,(R Z2273 u124 124),Z3753⟩,⟨(R u7 Z342 7),(R (R (R Z1362 u28 28) u31 31) u155 155),(R u57 Z2493 57),Z3989⟩,⟨Z547,Z1773,Z2786,Z4119⟩,⟨Z799,Z2055,(R (R (R Z3234 u31 31) u64 64) u191 191),Z799⟩⟩,⟨⟨(R u65 Z71 65),Z1118,(R Z2351 u14 14),Z3906⟩,⟨(R u1 Z401 1),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2594,(R Z4012 u22 22)⟩,⟨Z597,Z1848,Z2843,Z4148⟩,⟨(R u26 Z866 26),Z2135,Z3324,(R u26 Z866 26)⟩⟩,⟨⟨Z179,(R u95 (R u71 Z1172 71) 95),Z2394,Z3943⟩,⟨Z467,(R u95 Z1601 95),(R u60 Z2655 60),(R Z4057 u29 29)⟩,⟨Z700,(R u101 Z1901 101),(R u57 Z2921 57),Z700⟩,⟨Z919,(R (R Z2219 u105 105) u123 123),Z3471,Z919⟩⟩,⟨⟨(R Z298 u69 69),(R u120 Z1224 120),Z2444,(R Z3967 u14 14)⟩,⟨Z512,Z1727,(R u120 Z2692 120),Z4084⟩,⟨(R u95 (R u71 Z751 71) 95),Z1958,(R u57 Z3011 57),(R u95 (R u71 Z751 71) 95)⟩,⟨Z958,Z2238,Z3645,Z958⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1053,(R u101 Z2304 101),Z3813⟩,⟨(R u71 Z362 71),(R (R (R Z1366 u28 28) u31 31) u155 155),Z2547,Z3994⟩,⟨(R (R Z571 u28 28) u140 140),Z1799,Z2798,Z4130⟩,⟨Z803,(R u57 Z2067 57),(R (R Z3258 u123 123) u125 125),Z803⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1126 u94 94),Z2366,Z3916⟩,⟨(R u65 Z418 65),(R u95 Z1583 95),(R Z2618 u179 179),Z4037⟩,⟨Z631,Z1868,(R u120 Z2889 120),Z631⟩,⟨(R u26 Z879 26),(R (R Z2143 u58 58) u170 170),Z3382,(R u26 Z879 26)⟩⟩,⟨⟨Z185,(R (R (R Z1206 u22 22) u32 32) u56 56),Z2409,Z3948⟩,⟨Z479,(R u95 Z1637 95),(R u60 Z2662 60),(R Z4064 u29 29)⟩,⟨(R Z704 u94 94),(R u37 Z1907 37),(R u57 Z2925 57),(R Z704 u94 94)⟩,⟨Z926,Z2223,Z3501,Z926⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z1228 120),Z2463,(R Z3971 u14 14)⟩,⟨Z522,(R Z1734 u33 33),(R u37 Z2706 37),Z4092⟩,⟨(R (R Z779 u14 14) u32 32),(R u37 (R u7 Z1974 7) 37),(R u57 Z3015 57),(R (R Z779 u14 14) u32 32)⟩,⟨Z970,(R u60 Z2243 60),Z3661,Z970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
