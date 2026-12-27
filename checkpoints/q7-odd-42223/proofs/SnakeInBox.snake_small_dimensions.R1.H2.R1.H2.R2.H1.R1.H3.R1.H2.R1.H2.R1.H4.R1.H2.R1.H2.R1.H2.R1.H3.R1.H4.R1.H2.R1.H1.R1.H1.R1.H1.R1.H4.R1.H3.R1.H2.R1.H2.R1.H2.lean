import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2440622 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362402902) (lf 155653) (lf 155653)) (lf 125905692565637) (lf 14832771277) (lf 8255299691)) (node (node (lf 139271) (lf 15302230116) (lf 139271) (lf 139271)) (lf 7449468967) (lf 1098999269653364932) (lf 2007251)) (node (node (lf 1677910035) (lf 125358553464916) (lf 1677910035) (lf 1677910035)) (lf 4228341811) (lf 1008927827197329564) (lf 3285391)) (node (lf 12819095707) (lf 8412670172895966150788) (lf 57731139264549) (lf 3227975))) (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (lf 783718705347707014) (lf 1695943) (lf 130307900350637)) (node (node (lf 1695919) (lf 1597498) (lf 1695919) (lf 1695919)) (lf 11879702697) (lf 9076798001593970114710) (lf 134705476960436)) (node (lf 13745439023113) (lf 11732696719070832476190) (lf 140202833862871) (lf 3195157)) (node (lf 10805829785) (lf 468418346611163144) (lf 8707908163813707907236) (lf 3277139))) (node (node (node (lf 581639) (lf 10469629980) (lf 581639) (lf 581639)) (lf 8560118009301034123428) (lf 14027399313) (lf 16040911023)) (node (node (lf 14027071633) (lf 14362001475) (lf 14027071633) (lf 14027071633)) (lf 417827) (lf 6376104027) (lf 1007709)) (node (lf 10404369013426501148690) (lf 140749837828256) (lf 53332622934096) (lf 3326241)) (node (lf 6644080675) (lf 8560262142083443769540) (lf 9076870068535266394278) (lf 3309933))) (node (node (node (lf 92919001325701) (lf 116559507521576) (lf 92919001325701) (lf 92919001325701)) (lf 130303739125925) (lf 1744981) (lf 1153052362330144976)) (node (node (lf 46730922074131) (lf 126457259802696) (lf 46730922074131) (lf 46730922074131)) (lf 134152566751396) (lf 6241869909) (lf 9445881521099734106334)) (node (lf 990879889489084556) (lf 55531042086981) (lf 9445746397715736690848) (lf 3309873)) (node (lf 55528894275589) (lf 1794253) (lf 15638257893) (lf 1409031)))) (node (node (node (node (lf 1204357) (lf 15301927012) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 15906480325) (lf 16040960235)) (node (node (lf 385031) (lf 12080144436) (lf 385031) (lf 385031)) (lf 16040468655) (lf 47834326425623) (lf 2023635)) (node (node (lf 5838659603) (lf 125358687682646) (lf 5838659603) (lf 5838659603)) (lf 483381) (lf 53332690034775) (lf 3178761)) (node (lf 14966841503) (lf 98531217785703672605851654) (lf 59930430971941) (lf 3162443))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 57727112241189) (lf 53331750395977) (lf 130307497500845)) (node (node (lf 3288473609) (lf 14227767354) (lf 3288473609) (lf 3288473609)) (lf 11879686289) (lf 123709622509769) (lf 2056315)) (node (lf 13745371906056) (lf 12819308721) (lf 122610245099679) (lf 3227927)) (node (lf 10805813401) (lf 110514274869385) (lf 1892455) (lf 3162463))) (node (node (node (lf 1630343) (lf 123155772080156) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 5839167571) (lf 140203773452463)) (node (node (lf 1543675923) (lf 15301640259) (lf 1543675923) (lf 1543675923)) (lf 12148170915) (lf 4501428942933745877018) (lf 69827243663423)) (node (lf 119857371898002) (lf 680003) (lf 123710025212121) (lf 3309861)) (node (lf 3615787041520735256611) (lf 8560262142083443769480) (lf 9076870067985174806694) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 126455112319016) (lf 110511187435657) (lf 110511187435657)) (lf 8707655931444491223180) (lf 51132995510293) (lf 1153052362061512880)) (node (node (lf 29139004497941) (lf 14362001487) (lf 29139004497941) (lf 29139004497941)) (lf 3422871575) (lf 6510321693) (lf 9445881518900173848766)) (node (lf 4228128799) (lf 117111747322053) (lf 7181475939) (lf 3277117)) (node (lf 99517145063587) (lf 1794243) (lf 15638257833) (lf 475143)))) (node (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (lf 3154452519) (lf 15906480269) (lf 16846250155)) (node (node (lf 9961593105864873607174) (lf 13893009460) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 47834259308566) (lf 2056371)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 1564735) (lf 53332690001951) (lf 3195149)) (node (lf 18143888220177) (lf 8486430125394151096454) (lf 468429893160960036) (lf 3293515))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (lf 468400752277372964) (lf 12396576851988690042896) (lf 69826438324271)) (node (node (lf 5436219409) (lf 15435874362) (lf 5436219409) (lf 5436219409)) (lf 1450153) (lf 123709622493337) (lf 1007675)) (node (lf 828750302635278472) (lf 12416589985) (lf 9371954918371161129118) (lf 3195163)) (node (lf 15100813469) (lf 128107668906183) (lf 56631493189671) (lf 3293535))) (node (node (node (lf 40134925950981) (lf 11544100904) (lf 40134925950981) (lf 40134925950981)) (lf 1342130966965370923) (lf 5839151123) (lf 16040960177)) (node (node (lf 5570224147) (lf 17046683715) (lf 5570224147) (lf 5570224147)) (lf 3557072917) (lf 14832853147) (lf 69827176415294)) (node (lf 6241361941) (lf 1728707) (lf 123710025113761) (lf 3309863)) (node (lf 15235113123) (lf 876621) (lf 57731273498665) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 1409091) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 414377900465750036) (lf 1007667)) (node (node (lf 46732801155093) (lf 15301640271) (lf 46732801155093) (lf 46732801155093)) (lf 3355754518) (lf 123709890978005) (lf 17249067233)) (node (lf 4228112407) (lf 117111478853765) (lf 7181459491) (lf 3244351)) (node (lf 99517413531813) (lf 1679437) (lf 128108474212521) (lf 1597575)))) (node (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912598055) (lf 647239) (lf 7315693645)) (node (node (lf 1302663) (lf 125356405981236) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 8191327264458147414166) (lf 9224480056518695862450)) (node (node (lf 963857191877664902) (lf 139653412798566) (lf 963857191877664902) (lf 963857191877664902)) (lf 69823216705583) (lf 105785658223678075989245982) (lf 3260687)) (node (lf 10625473221738958618640) (lf 40136939708425) (lf 128108474179749) (lf 3244369))) (node (node (node (lf 1105927) (lf 10469457948) (lf 1105927) (lf 1105927)) (lf 97318121824393) (lf 15101206733) (lf 13503584176538181550126)) (node (node (lf 10805715081) (lf 1597519) (lf 10805715081) (lf 10805715081)) (lf 434227) (lf 977398781112287384) (lf 17114816747)) (node (lf 7969822190145161576584) (lf 140750240546992) (lf 53332690051153) (lf 3178785)) (node (lf 15100813457) (lf 119310502109321) (lf 468430992672604198) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 13087604776) (lf 40134926082057) (lf 40134926082057)) (lf 95669055742114) (lf 14698586323) (lf 17248919785)) (node (node (lf 14161240211) (lf 116561655005256) (lf 14161240211) (lf 14161240211)) (lf 101167217918116) (lf 1810525) (lf 140204578824415)) (node (lf 121506840682637) (lf 55530505183301) (lf 123709890896033) (lf 3326251)) (node (lf 55528894275619) (lf 876635) (lf 7047258185) (lf 10469212167))) (node (node (node (lf 95118293049477) (lf 1695916) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 9003002018649834406084) (lf 67076786634802)) (node (node (lf 83417800140907063963435012) (lf 17046683727) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12416622745) (lf 123709890928797) (lf 3195139)) (node (lf 10805829783) (lf 125908377182341) (lf 15369789603) (lf 3227973)) (node (lf 125906229469349) (lf 6241755205) (lf 7449976939) (lf 1695879))))) (node (node (node (node (node (lf 286739) (lf 15033171975) (lf 286739) (lf 286739)) (lf 125906229436549) (lf 15906513101) (lf 7449960491)) (node (node (lf 253969) (lf 15436447846) (lf 253969) (lf 253969)) (lf 7449600047) (lf 1098999269854716100) (lf 2007219)) (node (node (lf 47830433718291) (lf 126458065109076) (lf 47830433718291) (lf 47830433718291)) (lf 4228341803) (lf 995415378645057692) (lf 3293443)) (node (lf 14966579355) (lf 1630279) (lf 59930162520133) (lf 3260743))) (node (node (node (lf 4630618117) (lf 10201194520) (lf 4630618117) (lf 4630618117)) (lf 1035923583015338118) (lf 1827023) (lf 15906676941)) (node (node (lf 927837191354318982) (lf 13422362682) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450159) (lf 123709622509781) (lf 17114783975)) (node (lf 18143619768329) (lf 17114325167) (lf 123710025162911) (lf 3227925)) (node (lf 123705863954585) (lf 468418346611146760) (lf 9003056068993060733092) (lf 3342675))) (node (node (node (lf 1122439) (lf 13892812828) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 15101206673) (lf 17114718383)) (node (node (lf 14027202705) (lf 14362894422) (lf 14027202705) (lf 14027202705)) (lf 417811) (lf 6241869907) (lf 893021)) (node (lf 87421711769747) (lf 1597507) (lf 53332622934048) (lf 3178789)) (node (lf 2886000675) (lf 7969930299079227113608) (lf 8781695141208057757862) (lf 3211631))) (node (node (node (lf 110511187370117) (lf 117659019165736) (lf 110511187370117) (lf 110511187370117)) (lf 130303739076749) (lf 51132995625029) (lf 1153052362330144944)) (node (node (lf 46731190509587) (lf 139651399532616) (lf 46731190509587) (lf 46731190509587)) (lf 134152768102564) (lf 6510321749) (lf 9445881521099734106302)) (node (lf 120956816408716) (lf 55531042021381) (lf 9445746396616225063072) (lf 3326257)) (node (lf 10773132748219717271556) (lf 1925325) (lf 128108608659657) (lf 1409159)))) (node (node (node (node (lf 1335429) (lf 15435874311) (lf 1335429) (lf 1335429)) (lf 25841275035683) (lf 13758931085) (lf 16846266603)) (node (node (lf 385055) (lf 13087703092) (lf 385055) (lf 385055)) (lf 11745452199) (lf 52232641372183) (lf 2023603)) (node (node (lf 5838725143) (lf 126458199326806) (lf 5838725143) (lf 5838725143)) (lf 483357) (lf 69825498701915) (lf 3211529)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 57727112241161) (lf 44535388905489) (lf 1067481769849749676)) (node (node (lf 5435957257) (lf 14362001466) (lf 5435957257) (lf 5435957257)) (lf 1450157) (lf 123709622509721) (lf 1040507)) (node (lf 17593863946248) (lf 12819308705) (lf 140202699612319) (lf 3277079)) (node (lf 123705863938201) (lf 119311039013063) (lf 61029942616135) (lf 3211615))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 32438747488291) (lf 6107603027) (lf 9372022478413690945710)) (node (node (lf 3422724115) (lf 15302418532) (lf 3422724115) (lf 3422724115)) (lf 12148170899) (lf 14967087323) (lf 69826438225983)) (node (lf 1286173) (lf 811075) (lf 123710025212113) (lf 3326245)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 1908841) (lf 3309935))) (node (node (node (lf 110512261177481) (lf 139649252048936) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693907596) (lf 50583239802948) (lf 1153051262549885104)) (node (node (lf 46731190542357) (lf 14362992726) (lf 46731190542357) (lf 46731190542357)) (lf 4228177943) (lf 6241820749) (lf 9408965512754617893054)) (node (lf 6375612447) (lf 125907840344261) (lf 6778806307) (lf 3309885)) (node (lf 99517413499043) (lf 1925315) (lf 128108608430249) (lf 1105978)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 6912548903) (lf 8707854109071898083468) (lf 9224444023324234498218)) (node (node (lf 1187975) (lf 116560312827956) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 51682885550102) (lf 1859795)) (node (node (lf 118208171548823) (lf 139653010145376) (lf 118208171548823) (lf 118208171548823)) (lf 4228341807) (lf 69825498701855) (lf 3162383)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 486444291670442020) (lf 3342667))) (node (node (node (lf 13221601413) (lf 92369446043676) (lf 13221601413) (lf 13221601413)) (lf 468396903785332744) (lf 12396644407632502292496) (lf 69826438291503)) (node (node (lf 10805715085) (lf 17046683706) (lf 10805715085) (lf 10805715085)) (lf 11879653521) (lf 119311307448473) (lf 8523833451)) (node (lf 972865490711134344) (lf 17248493745) (lf 9371954918370892693662) (lf 3244315)) (node (lf 10805780625) (lf 119310502125705) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 96218878664867) (lf 6107586579) (lf 17248936169)) (node (node (lf 3025491222364862709779) (lf 17047249022) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 29140413874196) (lf 14967070931) (lf 69826371108926)) (node (lf 3394345040695296950284) (lf 1859779) (lf 123709890961617) (lf 3195179)) (node (lf 1351717) (lf 745551) (lf 7047274569) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 1597612) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 50583239688212) (lf 811091)) (node (node (lf 46731190509573) (lf 15302516836) (lf 46731190509573) (lf 46731190509573)) (lf 4161060886) (lf 123709890977949) (lf 2105569)) (node (lf 6375596055) (lf 125907571875973) (lf 106993846205060452603936802) (lf 3277119)) (node (lf 95119098552453) (lf 5436448837) (lf 15638012073) (lf 13422362631)))) (node (node (node (node (lf 1089541) (lf 10201022488) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 778319) (lf 1639370194860933196)) (node (node (lf 1433735) (lf 126455917625396) (lf 1433735) (lf 1433735)) (lf 167129056133136) (lf 9076798002144061571222) (lf 16443547861)) (node (lf 963857191810515078) (lf 69823216705567) (lf 123710025195735) (lf 3293455)) (node (lf 10625756950164884652048) (lf 44535120437257) (lf 130307497435301) (lf 3293521))) (node (node (node (lf 73735) (lf 10469531676) (lf 73735) (lf 73735)) (lf 101716168319113) (lf 14027432081) (lf 16040943847)) (node (node (lf 11879456905) (lf 1695939) (lf 11879456905) (lf 11879456905)) (lf 3557187619) (lf 1008925627905540248) (lf 17114816731)) (node (lf 972878685320454280) (lf 140750240546976) (lf 53332690051105) (lf 3244321)) (node (lf 8264866511433774596240) (lf 128107668971721) (lf 495453140528185382) (lf 3195245))) (node (node (node (lf 79790579942186610048679940) (lf 109962437656616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128654538801323) (lf 14295916691) (lf 15906709681)) (node (node (lf 945853788618670227) (lf 117661166649416) (lf 945853788618670227) (lf 945853788618670227)) (lf 1098979476296319140) (lf 53332555817045) (lf 140204578693311)) (node (lf 87971467575436) (lf 55531042054213) (lf 9445746397716005191888) (lf 3178801)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 7047258153) (lf 10470088732))) (node (node (node (lf 112711552966797) (lf 14228488276) (lf 112711552966797) (lf 112711552966797)) (lf 4228243499) (lf 990910679573217476) (lf 2023669)) (node (node (lf 83418980732527781374738436) (lf 17047347326) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101716973658265) (lf 123709890863261) (lf 3227907)) (node (lf 12819112095) (lf 8412670172896167502018) (lf 15772475619) (lf 3260741)) (node (lf 125905424130181) (lf 7315497029) (lf 7315742819) (lf 14227767303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033491552) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412490009117514285188) (lf 14027432077) (lf 7181459499)) (node (node (lf 385041) (lf 17047060606) (lf 385041) (lf 385041)) (lf 11879702695) (lf 1761367) (lf 2056439)) (node (node (lf 2080579607) (lf 139652204838996) (lf 2080579607) (lf 2080579607)) (lf 4228341787) (lf 1008927826794610844) (lf 3326211)) (node (lf 12819095703) (lf 56630687899719) (lf 59930162520101) (lf 3293511))) (node (node (node (lf 2483200005) (lf 13892780056) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 1958095) (lf 15906676909)) (node (node (lf 1187857) (lf 647226) (lf 1187857) (lf 1187857)) (lf 11879686313) (lf 119311441764553) (lf 17114783959)) (node (lf 18143619751945) (lf 17114325151) (lf 140202833862815) (lf 3277077)) (node (lf 15100813471) (lf 114912455614661) (lf 9003074083391570215076) (lf 3178845))) (node (node (node (lf 1237127) (lf 116558702215196) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 8265082710607389065360) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 6376087635) (lf 8188166236)) (node (lf 120407194837147) (lf 565315) (lf 53332622835744) (lf 3227941)) (node (lf 6644097059) (lf 8560226109437932765320) (lf 9076843046387410583718) (lf 3244399))) (node (node (node (lf 110512261111941) (lf 123156577386536) (lf 110512261111941) (lf 110512261111941)) (lf 792728653582860428) (lf 51132995624981) (lf 1071986469257216176)) (node (node (lf 46732801122323) (lf 14227767375) (lf 46732801122323) (lf 46732801122323)) (lf 4228276263) (lf 53332555767837) (lf 9445881521099733975230)) (node (lf 120957017759884) (lf 97926090784102505085681668) (lf 1859683) (lf 3195197)) (node (lf 10773348921001831055364) (lf 1794255) (lf 128108608659625) (lf 12080021511)))) (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (lf 2751782947) (lf 15906611405) (lf 15906726059)) (node (node (lf 647199) (lf 109963242962996) (lf 647199) (lf 647199)) (lf 12819226795) (lf 51682885648454) (lf 2056419)) (node (node (lf 84023517438318590189256710) (lf 139652339056726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 434205) (lf 53332690034719) (lf 3227913)) (node (lf 18144022470681) (lf 127008023060679) (lf 486445941139456068) (lf 3244363))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 53331750395921) (lf 1957999)) (node (node (lf 3288604689) (lf 15033172026) (lf 3288604689) (lf 3288604689)) (lf 11879686289) (lf 119311441666201) (lf 1007723)) (node (lf 17593863929864) (lf 17248542905) (lf 140202699579551) (lf 3326231)) (node (lf 10805813393) (lf 128107132035271) (lf 57731273252903) (lf 3244383))) (node (node (node (lf 22541666164741) (lf 126454307012636) (lf 22541666164741) (lf 22541666164741)) (lf 58827831861283) (lf 5704933395) (lf 16040960233)) (node (node (lf 5570207763) (lf 15435874371) (lf 5570207763) (lf 5570207763)) (lf 98968060313746) (lf 14832853203) (lf 69827176546398)) (node (lf 2214830107) (lf 1614019) (lf 123710025212065) (lf 3211559)) (node (lf 11476967587) (lf 647245) (lf 7047274597) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 12081004596) (lf 110512261243017) (lf 110512261243017)) (lf 1062944631225090188) (lf 50583239802900) (lf 1007715)) (node (node (lf 29138736029701) (lf 15033172047) (lf 29138736029701) (lf 29138736029701)) (lf 4161159206) (lf 6241820701) (lf 17249067233)) (node (lf 2080595991) (lf 112713432342661) (lf 7181492323) (lf 3326269)) (node (lf 125905692565667) (lf 1925339) (lf 15638241481) (lf 1597447)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 3154436131) (lf 1695823) (lf 1941613)) (node (node (lf 1302673) (lf 117659824472116) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 122610110881991) (lf 1859763)) (node (node (lf 118208171532435) (lf 126459138850916) (lf 118208171532435) (lf 118208171532435)) (lf 4228341791) (lf 105784551419033653416149022) (lf 3211535)) (node (lf 53328528777233) (lf 1646665) (lf 486445941139210276) (lf 3178833))) (node (node (node (lf 13221798021) (lf 11544002588) (lf 13221798021) (lf 13221798021)) (lf 468400752277372936) (lf 123709085556937) (lf 13503516619794991923246)) (node (node (lf 11879456909) (lf 13422362691) (lf 11879456909) (lf 11879456909)) (lf 1450129) (lf 123709622395033) (lf 8523833435)) (node (lf 972878685320454294) (lf 17248493729) (lf 9371950412022486253726) (lf 3277083)) (node (lf 123705863905425) (lf 114912455598217) (lf 495453140528414790) (lf 3342687))) (node (node (node (lf 40133852274697) (lf 11274764328) (lf 40133852274697) (lf 40133852274697)) (lf 129204361732267) (lf 102157552558725185994768402) (lf 17248936145)) (node (node (lf 10403111059) (lf 13422420040) (lf 10403111059) (lf 10403111059)) (lf 101716973740197) (lf 14967070875) (lf 572024230268092478)) (node (lf 88521223397517) (lf 1613893) (lf 141302345474265) (lf 3244331)) (node (lf 29139809902627) (lf 876623) (lf 7047274537) (lf 10200743943))) (node (node (node (lf 1207006482650996740) (lf 13423181896) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3288719399) (lf 119311307530437) (lf 811059)) (node (node (lf 46732801187861) (lf 15435874383) (lf 46732801187861) (lf 46732801187861)) (lf 34088216215574) (lf 121510733455517) (lf 3162371)) (node (lf 6375858207) (lf 125908377247941) (lf 15504023779) (lf 3350935)) (node (lf 125905692598437) (lf 6241787981) (lf 1049465172316979368) (lf 13422878792)))) (node (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (lf 127004935774371) (lf 909391) (lf 15906726117)) (node (node (lf 1433759) (lf 139650057355316) (lf 1433759) (lf 1433759)) (lf 11879702701) (lf 9076770979996205891734) (lf 16443547829)) (node (lf 1253401) (lf 8523341871) (lf 140202833862875) (lf 3326223)) (node (lf 10805829789) (lf 468418346611163204) (lf 9003074085041039229124) (lf 3342673))) (node (node (node (lf 188423) (lf 13087506460) (lf 188423) (lf 188423)) (lf 128105521160357) (lf 15101206729) (lf 17114718443)) (node (node (lf 14026940553) (lf 14227767363) (lf 14026940553) (lf 14026940553)) (lf 3557187603) (lf 1008925627771322520) (lf 8255283293)) (node (lf 1269787) (lf 140750240481440) (lf 53332689952801) (lf 3277089)) (node (lf 1335331) (lf 119311039013001) (lf 131407277777095) (lf 3244397))) (node (node (node (lf 79791760533807327459983364) (lf 11274936360) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128654538793122) (lf 14698602707) (lf 17248919729)) (node (node (lf 15944596496403) (lf 123158724870216) (lf 15944596496403) (lf 15944596496403)) (lf 134152768102578) (lf 6510321755) (lf 140204310257855)) (node (lf 990879889489084556) (lf 46734143692805) (lf 9445746397716005191840) (lf 3211569)) (node (lf 55528894308389) (lf 1695949) (lf 57731139051561) (lf 11274616839))) (node (node (node (lf 918820095555379332) (lf 14362706006) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468971) (lf 1098999269854716114) (lf 2056437)) (node (node (lf 83418980840616371454885892) (lf 117661971955796) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416524441) (lf 121510330736797) (lf 3252619)) (node (lf 14966595743) (lf 7822338331541218279556) (lf 15504007331) (lf 3342661)) (node (lf 99517413499013) (lf 7315628109) (lf 7315742763) (lf 14228185172))))) (node (node (node (node (node (lf 1106053) (lf 15301640199) (lf 1106053) (lf 1106053)) (lf 8412526037914533249156) (lf 14832738501) (lf 4501501009324950700074)) (node (node (lf 647185) (lf 12080070708) (lf 647185) (lf 647185)) (lf 12819243183) (lf 52232641470535) (lf 2023651)) (node (node (lf 5838675991) (lf 123159664394326) (lf 5838675991) (lf 5838675991)) (lf 4501284809600976371738) (lf 1826911) (lf 3350935)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 55531981545509) (lf 3342663))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 1712209) (lf 15906480301)) (node (node (lf 2214731785) (lf 1695802) (lf 2214731785) (lf 2214731785)) (lf 11879686313) (lf 119311441764505) (lf 16577781975)) (node (lf 17593863946260) (lf 139650795946142) (lf 140202699612375) (lf 3211543)) (node (lf 88521223381137) (lf 119310502125765) (lf 9003074085041038983332) (lf 3244381))) (node (node (node (lf 1368199) (lf 117658213859356) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 1728595) (lf 140203773485231)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 6376087579) (lf 2089087)) (node (lf 120407060603027) (lf 581699) (lf 53332488618016) (lf 3260709)) (node (lf 3422904355) (lf 8560262138234951729288) (lf 9076870068535266164902) (lf 3260783))) (node (node (node (lf 92919001391241) (lf 125355600674856) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907620) (lf 46734814781461) (lf 1153052362329948336)) (node (node (lf 15944596496389) (lf 14228774996) (lf 15944596496389) (lf 15944596496389)) (lf 4228276247) (lf 6510321741) (lf 9445881521099197104318)) (node (lf 2214846487) (lf 97926681079912863791333380) (lf 6913040483) (lf 3244349)) (node (lf 10773348927598900822020) (lf 1925327) (lf 15638257865) (lf 12080701492)))) (node (node (node (node (lf 1204359) (lf 17046683655) (lf 1204359) (lf 1204359)) (lf 56627600613411) (lf 14832738445) (lf 16040943787)) (node (node (lf 647215) (lf 12080242740) (lf 647215) (lf 647215)) (lf 16040452267) (lf 51682885648406) (lf 2056403)) (node (node (lf 87421443301523) (lf 125359358771296) (lf 87421443301523) (lf 87421443301523)) (lf 173726729928732) (lf 69825498701911) (lf 3326217)) (node (lf 53328528793625) (lf 7896134315035445444742) (lf 486445941139456036) (lf 3260747))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 216195324652584968) (lf 53331750363153) (lf 69826438324327)) (node (node (lf 5436088337) (lf 15301640250) (lf 5436088337) (lf 5436088337)) (lf 11879653521) (lf 123709622493385) (lf 1007707)) (node (lf 119309428072601) (lf 17248542881) (lf 8265145767599913156766) (lf 3162395)) (node (lf 123705863938193) (lf 114912455614601) (lf 61029808365639) (lf 3277151))) (node (node (node (lf 40133852209157) (lf 139648446742556) (lf 40133852209157) (lf 40133852209157)) (lf 1342130966160039970) (lf 6107619411) (lf 17248936173)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 16846135515) (lf 69827176546366)) (node (lf 2214830101) (lf 1630403) (lf 123710025179297) (lf 3227943)) (node (lf 11476983971) (lf 745549) (lf 57731273498697) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 1409082) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1062946280693858444) (lf 46734747664404) (lf 1007699)) (node (node (lf 46730922074117) (lf 15034081376) (lf 46730922074117) (lf 46730922074117)) (lf 4161159190) (lf 105180088500219139439820828) (lf 2105599)) (node (lf 6375596059) (lf 125908377215173) (lf 6913024035) (lf 3211583)) (node (lf 125906229436579) (lf 1053962173398220994) (lf 15638241449) (lf 1105987)))) (node (node (node (node (lf 1597603) (lf 11543969816) (lf 1597603) (lf 1597603)) (lf 6912532515) (lf 663631) (lf 7315742821)) (node (node (lf 1433745) (lf 123157382692916) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 9076798002144061571270) (lf 1728691)) (node (node (lf 711652314142883974) (lf 139653278580836) (lf 711652314142883974) (lf 711652314142883974)) (lf 8523341883) (lf 105785658228184424664121374) (lf 3244303)) (node (lf 53328528744465) (lf 44535120453701) (lf 134705812644005) (lf 3211601))) (node (node (node (lf 882795696314450053) (lf 98966515908636) (lf 882795696314450053) (lf 882795696314450053)) (lf 468400752277356552) (lf 14027432137) (lf 13503584176538449985582)) (node (node (lf 14026940557) (lf 13423370312) (lf 14026940557) (lf 14026940557)) (lf 1466419) (lf 1008925627905638552) (lf 8523833403)) (node (lf 972878684850667656) (lf 104465954111648) (lf 1843297) (lf 3326235)) (node (lf 15100813465) (lf 128107668906181) (lf 495453140528414758) (lf 3342691))) (node (node (node (lf 40134926016521) (lf 11274838056) (lf 40134926016521) (lf 40134926016521)) (lf 129204227498147) (lf 14430150867) (lf 16040730801)) (node (node (lf 12013756563) (lf 13893173320) (lf 12013756563) (lf 12013756563)) (lf 134702591025317) (lf 9224371956933029675162) (lf 141304358756543)) (node (lf 121506572230797) (lf 46734412161093) (lf 141302345474257) (lf 3309867)) (node (lf 55528088969251) (lf 876611) (lf 57731273269289) (lf 10201653272))) (node (node (node (lf 95118293082253) (lf 1409103) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 121510599237829) (lf 679987)) (node (node (lf 46732801122309) (lf 15436734566) (lf 46732801122309) (lf 46732801122309)) (lf 12416622761) (lf 123709890928845) (lf 3187075)) (node (lf 3468267126628559306774) (lf 117111747289221) (lf 15772459235) (lf 3178821)) (node (lf 99517145063557) (lf 7315529805) (lf 1925227) (lf 1105999)))) (node (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 1712335) (lf 15906726061)) (node (node (lf 1695903) (lf 548922) (lf 1695903) (lf 1695903)) (lf 11879702697) (lf 9076798002144061472918) (lf 16443416757)) (node (lf 18143619768341) (lf 8523341855) (lf 123710025195679) (lf 3178773)) (node (lf 123705863954589) (lf 468414498119122952) (lf 9003074085041039229092) (lf 3227987))) (node (node (node (lf 319495) (lf 109961632350236) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 123709085524113) (lf 17114718439)) (node (node (lf 11879587985) (lf 14228676692) (lf 11879587985) (lf 11879587985)) (lf 483379) (lf 1794139) (lf 1007725)) (node (lf 10404368998033204142098) (lf 1153025970560958624) (lf 53332555735073) (lf 3293473)) (node (lf 2617548835) (lf 128107668906121) (lf 9076870068535266394310) (lf 3260781))) (node (node (node (lf 79791760605864921497911300) (lf 13892911144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130304007577771) (lf 14430134419) (lf 15638077617)) (node (node (lf 29138736029715) (lf 125357748158536) (lf 29138736029715) (lf 29138736029715)) (lf 1098979476296319140) (lf 53332555816989) (lf 140203773386943)) (node (lf 120957017759898) (lf 55530236715013) (lf 9445746397716005126304) (lf 3260721)) (node (lf 55528088969221) (lf 1679555) (lf 7047028777) (lf 11275395112))) (node (node (node (lf 918828891648401540) (lf 15033794656) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 1098997070630109380) (lf 2007267)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 101716906541208) (lf 1008927827197329612) (lf 3260675)) (node (lf 10671579287) (lf 8412634141899923931268) (lf 1876069) (lf 3211591)) (node (lf 125906229502117) (lf 14027432133) (lf 7449960547) (lf 14362001415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba48dc36f08f1 0x124248ec48f0cee 0x19d4176491f820e 0x248e10985b71243) (w 0x11aa1f5c3eb0031 0x228c45788a906b6 0x249e0d8833c924b 0x67e0d7819f0145)) (q (w 0x6be35c86bb07dd 0x1c12494c1f105b5 0x1e32495c0050e0e 0x141ed86fb0f9e) (w 0x24be22e84a0925b 0x1437ec6fd0df5 0x1be43e987149263 0x812499c0050122))) (q (q (w 0xce249ac0090026 0x110c2af493785ee 0x9ac0e6825c9273 0x18942cf493b84de) (w 0x18940ff859e927b 0x25061aa846e927f 0xbb24a1c4570941 0x6e405149458426)) (q (w 0xaac19e4947834a 0x252e0d680a29293 0x3124a6c1cf0445 0x13a42a1494f80ee) (w 0x254e18488a292a3 0x1c1e04887070e39 0x1dc137471d8f0e 0x255e26c86c492ab)))) (q (q (q (w 0x25662db867505e1 0x17c38987d10e11 0x13b423647098122 0x1754470495b8892) (w 0x257e22d847c92bb 0xfba4b0c457092d 0x19aa4b1c4fb09e6 0x1894156826f016e)) (q (w 0x259e10985b692cb 0x17024b4c18109ad 0x141c366496b8aea 0x25be287854292db) (w 0x12724b8c2cb05b9 0x13e423e497388ae 0x1a4c23a85a292eb 0x25de1aa847e88eb))) (q (q (w 0xf6c38a87d30f15 0xc5c36849798122 0x25f6158866892f7 0x237a4bfc4b3026d) (w 0x22624c0c85b0bde 0x1fac00c49838bda 0x116c06d49859142 0x1ff447380a2930f)) (q (w 0x262e34984789313 0x26362b385cd0b21 0x220245fc8bf0031 0x1f4c3a9498f83e2) (w 0x264627284728ea7 0x264e0fa85f10485 0xa940f882f7047d 0x1cc63e98730932b))))) (q (q (q (q (w 0x1bcc33549978e4e 0x266631282ab087a 0x11fa4cdc44908dd 0xffc1c0499d8d26) (w 0x11f24cfc3c9078e 0xb2416d49a188b2 0x26960f482da9347 0x28a14fc29f0145)) (q (w 0xbb24d3c28702f6 0xd3c1e349a98572 0x26b600c89ab869a 0x168a4d7c2b905a5) (w 0x91a4d8c69b06de 0x19924d9c2a503e2 0x1a9c24e49b58c82 0x1f243c149b7871a))) (q (q (w 0x26e60f582e08f07 0x91a4ddc5750b39 0x91a4dec2a703ea 0x28a4dfc2450396) (w 0x158a4e0c323064a 0x11f24e1c43d096a 0x12cc09949c58d26 0x27262b28590938f)) (q (w 0x126a4e5c50f0da1 0x1a9437249cd8d1e 0x181418349cf8a42 0x27463c583da8c0b) (w 0x12824e9c5790b3d 0xdbc2ce49d5871a 0x276617b89b293af 0x19a24edc31705dd)))) (q (q (q (w 0x1b424eec6430542 0x2ac1ce49df8ce2 0x112424749e1873e 0x60c26a853093c7) (w 0x17e42ff858c93cb 0x26dc34985c493cf 0x1f4c37c49e9871a 0x27b62b3858e93d7)) (q (w 0x1bde37b878907b5 0x28a4f7c4410145 0x1b8a4f8c2b50546 0x15dc2ce49f38d1a) (w 0x149437449f58c3a 0x1a8c33489f1064a 0x14841c749f78c7e 0x6bc2df86e113f3))) (q (q (w 0x168a4fdc63f0d46 0x7ee34d81fb06f2 0x624fec37508f1 0x1c7a4ffc20103da) (w 0x1407d86f50fa2 0x1c643e487729403 0x84c2eb82329407 0x17441098230940b)) (q (w 0xf401f82f0940f 0xb6434182e29413 0xb8e2f2824085b3 0xce41a083251295) (w 0xe342f185c49297 0x163a505c5750d4e 0x27fc2d04a0d8cda 0x1640944a0f8c4a)))))) (q (q (q (q (q (w 0x284e0bf81489423 0x285614581cf04b9 0x285e108831305d9 0x1e3a50cc07b04dd) (w 0x1692380c3db0e02 0x17cc335478f86ea 0x287614c83369437 0x57a50fc5e50b3d)) (q (w 0x1640964a218292 0x28961aa84729447 0x11ca513c1931445 0x19cc2374a2986b6) (w 0x13945144a2b8b22 0x284e06a8a12945b 0x11aa517c53b024d 0x1e341ed4a318892))) (q (q (w 0x28ce0758a268f1b 0xb8251ac5e10b3d 0x11242364a3783fe 0x60e0c181489473) (w 0x24251dc5670b69 0x18b433347158e2a 0x28fe0c98546947b 0x2906154829d0145)) (q (w 0xbba521c3850b71 0x141c2504a45820e 0xb4c33b846c948f 0xd5430a85a49493) (w 0x26ba525c4730d8a 0x4044994a4d83ba 0x19bc2364a4f820a 0x11b2525ca4b14a3)))) (q (q (q (w 0x15bc4964a5389c6 0x1b41e34a558ada 0x29661ad846e94af 0x1a042414a5b8892) (w 0x3c4096447b88f6 0xb7c34b847e8907 0x1a4c2e44a5d8d3e 0x11fc34b82e094bf)) (q (w 0xc244594a618d3e 0x1282532c89d14c7 0xe821d9c49b0766 0x129423e4a67885e) (w 0x1a2423c4a6988ae 0x29b615c82f094d7 0xb623c9c79307b5 0x115c25d4a6f85ee))) (q (q (w 0x13fa538c48108f6 0x57c0ad84cd081e 0x1a8c31f85be94e7 0x1b141688a0c94eb) (w 0x1c32506c4e314a6 0x404094470d8f9e 0x29e6036824494ef 0x66253dc18b0a8d)) (q (w 0x1de207ac0f101ea 0x1bd400247798f9e 0x69c0b246f58fa2 0x1aac3684a7d80ee) (w 0x2a0633886c494ff 0x2a0e22785090919 0x19fc10f86410b81 0x141c24d4a858cf6))))) (q (q (q (q (w 0x22840d74a8781fe 0x2a2e3f580a29513 0x1402546c57514e9 0x25aa280c50507c2) (w 0x2444351863f0bc2 0x141617689450412 0x13fa4b5c5ed0b39 0x1242547c3df07d2)) (q (w 0x19fc2d04a918892 0x19bc23545a78b4e 0x109420f86689527 0x2a5e1848854952b) (w 0x1b9e37486850dcd 0x1ba622483850921 0x1fd214fc2af053d 0x1b9a54cc7df0bbe))) (q (q (w 0x2a6e4f889c10a4a 0x216a54ec9c10dcd 0xd3c1e0495d92ba 0x174c4344a9f869a) (w 0x1b824aec95d0bbe 0x152c54e4aa18d1e 0x10e44fd4a9d8886 0x11c1a7842113ee)) (q (w 0x17842ba85c114ea 0x27ee31f86a30de2 0x18fc3788a9d13ed 0x11c02485c6953b) (w 0xf9c31586609547 0x2a8c54e83dd083e 0x2a9631f86a30de2 0x2a742ba842114e9)))) (q (q (q (w 0x18fc2f38aa3154a 0xc444a24a9d8d46 0x217c47b86e71547 0x25b2552c4250846) (w 0x16fc24f8aa78c5a 0x2aa6353838d0aea 0x2aae20384010781 0x133626684cb092d)) (q (w 0x1a9c1c68aab09fe 0x18b43674aad895a 0x6dc2804aaf8622 0x18241f74ab18352) (w 0x2ace334866b081a 0x168255ac5ef0b4d 0x126a2d0c1f50aea 0x119c2c84ab78222))) (q (q (w 0x160c33c4ab98ce6 0x283423586bf1577 0x1b12506c2d11572 0x11b42c58abd8cde) (w 0x28344d78473157f 0xd542d34a0d8572 0x2b0e12b86129583 0x148425489cd0dc9)) (q (w 0x12c1e449cd8d4a 0x28c14e833c958b 0xbf41a0429d9382 0x270432186e6958f) (w 0x2b262a681b9128e 0x18f4565c61f0ccd 0x158425a82fe959b 0x210c2f981b10682))))))) (q (q (q (q (q (q (w 0x10f41558423152a 0x2b461868846959f 0x2b3c281c14b0a05 0xcf2567c3dd07ca) (w 0x7744f64ad38316 0x17b430a88511102 0x2acc33385cb0be6 0x2a6a56ac87910e6)) (q (w 0x258c31e8ad5056a 0x21e43f1887309e6 0x18fc3344a9b887a 0x258c41c4ad58bce) (w 0xc241868ad79142 0x10f41558acd15b3 0x11841678acf0de6 0xc3441a4adb8de6))) (q (q (w 0x2b6c54e88831536 0x1de43de4a9b8de6 0x160c07b861b06ce 0x28c433c846d07f6) (w 0xc4419e40f78892 0x148c36889f1153b 0x21f425485610a0e 0x258c36285f701ee)) (q (w 0x136418688350362 0x21c421e86f3072a 0x1aac43c87e310e6 0x2b6e54d88850572) (w 0x2b621c0c34d0701 0x2b3c2f9866b0c3e 0x1bcc21e82ab059e 0x2a7c5594acf88c2)))) (q (q (q (w 0xc4453f88b2953f 0x141c184833d1567 0x1bcc55884b50ac2 0x199a56cc2ab087a) (w 0x1bcc1a04add8c4e 0x20e2570c2ab15bf 0x2b961868ae38612 0xb3c17f8ae10362)) (q (w 0x2a6c56d8acf15b2 0xc444d44a9b88c2 0xbf41228209066e 0x2b3e55882b10be6) (w 0x22aa4a7c441129d 0x2b6645688b30a1e 0x1fac4e04adb9566 0xf9427f4adb95b6))) (q (q (w 0xe0c1e24ae787ba 0x15042468355084e 0x22ac56c84491462 0x22ba574c4d9115a) (w 0x172c2f688ad141a 0x2ba626c830915d2 0xc2456d833d0dde 0xaac4a78ae7095a)) (q (w 0x118454d85011562 0x2b9c1848ada95d7 0xae44a24adb88c2 0xc2442a88b115db) (w 0x2ab62f38aac95df 0x11841888adb15de 0x2bc60e9826e95b7 0x84c17880ff0265))))) (q (q (q (q (w 0xc2442a88b10572 0x2ba455684611562 0x253c56d833d0dde 0x11842808ab10556) (w 0x118454d8acf15d6 0x2ba6184886e959f 0x17fc07b4acf959e 0x1b3422486c50cf2)) (q (w 0x2b6445582b90d56 0x3de184889f1166 0xb442f68ac108e5 0x8cc30a88af03a6) (w 0x175410986c5141a 0x215445988b10d56 0x2ab4575c309115a 0xaac19e86ef01ee))) (q (q (w 0x1184558839509b2 0x1a40368adb0096 0x2ab65748a9b159e 0x26bc10481d30485) (w 0x206c07882b905da 0x253a567c3110612 0x2b3a4a7c2ab035a 0x18b42e34acf8be6)) (q (w 0xbb435586cf0412 0x1a9c18488b30572 0x3dc57785e7071a 0xc444e08adb872a) (w 0x18942f68ac095e7 0x74c0ee880908e6 0x1f5c3ef80f1135e 0x2b061558acf15e6)))) (q (q (q (w 0x22ba567c6150d89 0x1b1430a858b0b4e 0x11cc0e9866f06aa 0x206c07889af08da) (w 0x29d2579c4d90612 0x2bca4f9c63f13e6 0x3c440d4af58be6 0x9bc0e983091492)) (q (w 0xaac26c8af30cb2 0xbfc19c833702b2 0xaac4a78ac115ea 0x2b9c28084d9059e) (w 0x253e54d8aad08c2 0x162c44085ed0b4d 0x19bc1aa86c50c2a 0x26bc0e9846d08e6))) (q (q (w 0x2b6a560c81701e2 0x1ac17f83410dde 0x140415582cf035a 0x2ab4560894f08c2) (w 0x2bd618884d91536 0xa040df8029149d 0x1b3c4d78473032e 0xbbc07884830d56)) (q (w 0x229445982b905da 0x206c456889f0fd2 0xc4457a89c10612 0x10c025846115ce) (w 0x2a6c5568ac1129e 0x1bbc19c4af589b2 0x17cc2f382ff15d6 0xaac26c82cf15e6)))))) (q (q (q (q (q (w 0x2b044a7804b15ea 0x253e26c8a9b155a 0x24ec145828f0b81 0x13fc1f1840d04d6) (w 0x2a6e280815b09a2 0x24238cc7c90e31 0x220a501c3211406 0x2ab610482131416)) (q (w 0x13fc1f1840d1275 0xaa403b815b09a2 0x11842808097035a 0x2bce07f81349583) (w 0x126624c8689093d 0xc9a24fc6450dc5 0x1faa57ac097012a 0x7d42d34af78612))) (q (q (w 0x1f4439c4af98c4a 0x2440cc87398e26 0x28c08a80da95f7 0x176442d4afd8032) (w 0x1d7a57fca0d0bb6 0x43414d872b0f92 0xbc4502823100ae 0x12823afca090426)) (q (w 0x8340e44b018d16 0x2c162ec8a0c9607 0xbb410485ef0481 0xbf40fa83370622) (w 0x2c1e2308ab10572 0x18b435385e10b81 0x82435586cf15b2 0xbb44598ab30aea)))) (q (q (q (w 0xc4456089c115de 0xae43f5846115ce 0x228c4568b05115e 0x2b0626c894f0612) (w 0x2b9e2a083970919 0x28c457386ef15b1 0xc2445688ab0892 0x1c9c08682f09613)) (q (w 0x2bbc3e98213063e 0x142f086f91162 0x75422683550b4e 0x11b423981d303b6) (w 0xae43f4889f1492 0x1d7a585c30910aa 0x22c4577831f063a 0x1d7e18488550572))) (q (q (w 0x1674088868301b5 0x1e41be8a73141e 0x1a9c54d840f02ae 0xb443af85750bc2) (w 0x18944598b0b01ca 0x12142ef8a8f0dde 0x474560833d1612 0x21542308ab10a02)) (q (w 0x22b458288af160e 0x253c18488a30fd6 0x1ce40484a0f89b2 0x1b1430a8ab48e73) (w 0x29240e9846d0cde 0x206c078847306aa 0x17845774a738612 0x29cc17f83370622))))) (q (q (q (q (w 0x185413785a702b2 0x74c33783550d8a 0x3c4524846d08e6 0x14041678a0f1036) (w 0x22b458288af08c2 0x13644a783091146 0x18fc33141598556 0x143c5734a0f8dde)) (q (w 0x2ba2539c4491462 0x2ae4235415982b2 0x258c3108916951f 0x1aac23588d306b6) (w 0x136430a86c50cde 0x1134225892c92c7 0x292423681db03aa 0x1124226810c9537))) (q (q (w 0x17843e789250e52 0x18b431a86630f8a 0x2bbc0b982130422 0xbb453f86cf10aa) (w 0xd0418882fd05de 0x47423086f3124e 0xc2445282b91412 0x2bcc1774ac18d56)) (q (w 0xcdc1a083110aaa 0x22cc4b18ac08aab 0xc344538ad70bee 0xc242308ab115ca) (w 0x27e42e4496389b2 0x1a8c2bd86450dc2 0xc441768aef0412 0x258c37881af124e)))) (q (q (q (w 0x1184558855505fa 0x229c56b87eb0572 0x13ec18488a1061a 0x5644a782ab15ca) (w 0x6be4a783091146 0x1dc0ab807915f9 0x9bc341825504ae 0x15dc1528a4b04ce)) (q (w 0x2a6c457861510aa 0xd5c1ad86c51156 0x74c223866f0892 0x17dc524846d08e6) (w 0x229440d8ad701e2 0x229c3f588a1113e 0xae426c8a090612 0xd022aac9530296))) (q (q (w 0x1bcc2f7895385fe 0x253c2aa8ae492c7 0x56657481af02b2 0x29220d7c6250b4d) (w 0x1034333455581e2 0x18f4371494f8802 0x292e4538a8a93f3 0x1f4c3e14a8b8612)) (q (w 0x2a6e1ed86350f16 0x4fc00286fd0e65 0x1c143ba87b68dfb 0x1b9a2b9c0050ae6) (w 0x1c16292855f0cae 0xf6c0ed862f0435 0x1bec3a7878b000a 0x1eb43d587cf0fa6)))))))) (q (q (q (q (q (q (q (w 0x6fc27084eb0a2a 0x2af452946fb8502 0x12a42ad478b89c6 0x186a3dbc521087a) (w 0xf6c3c487d10f72 0x1ee603b81648f13 0x1aac3624ab18146 0x2b0633a858e957b)) (q (w 0x292205fc0bf134d 0xc2445649a789c6 0x604146832695af 0x22ba0b0c16104d6) (w 0x111458286650bde 0x1ec09a84ad1146 0x3fc56c862d02c2 0x18541778ab30d9e))) (q (q (w 0x22cc15c86ab157a 0xc4429b84e30612 0x1bcc56b4af385fa 0x270417e834115e6) (w 0x17843324af394fa 0x2bfc22288af15fb 0x2af430a8aef15b6 0x22cc35586cf0c5a)) (q (w 0x58403d84e30612 0xc244598abd0c2a 0x2b5c188815909c6 0x5645798a7d1382) (w 0x176c1ad859482c3 0x215445788a303ba 0x185437986251386 0xe7256dcaf30612)))) (q (q (q (w 0x22bc2458aef86b6 0x12ac21385e11156 0x18b42ae855f0cc6 0x2acc36788b10a0e) (w 0x1aac2ef82ef128a 0x22cc42a88a30572 0xc2437989c30622 0x29f44e08af315b6)) (q (w 0x1b120b0c15902c2 0x2af445949c389c6 0x185456b84e30612 0x2c2c4574ab38dde) (w 0x269c52981dd0892 0x2b6e271830910aa 0x283627185db1419 0x29cc3af864115f9))) (q (q (w 0xb4407284451146 0x215450688af15b6 0x623afc4e30612 0x95412983ef028e) (w 0x2aa40258aea94e7 0x99c4ff80d50266 0x17b407b84ad14e6 0x228453e875f072a)) (q (w 0x1e403d815f0d56 0xcf455988b302ca 0x28344578159023a 0x58419b82fd10aa) (w 0x99a3afc4e30612 0xfbc00c89ff04ae 0x26da12bc1450286 0x22c406a80d9095a))))) (q (q (q (q (w 0x17544ff88a301ee 0x29cc3af82670bbe 0x283445782570146 0x5940af807b00f2) (w 0x29f418488a110aa 0xcdc17e8ab309c6 0x2b5c0b0833d02b2 0x3de0b0833d0dde)) (q (w 0x29fa3afc0ab046d 0x27fe18f82ef02e6 0x95e12b8a730145 0x3da506c2130465) (w 0x3de0b0833d0de6 0x229a0b0c35b073d 0x3de07b8a738612 0x270a53ec6ab1385))) (q (q (w 0x1ee44e04aa98c2a 0x1e412b815e8f73 0x9bc13388af00ee 0x270c30a858b1432) (w 0x294c23981d30cde 0x22b407884e3134e 0x56418488a11036 0x258c331425781ee)) (q (w 0x2af41ad8615115e 0x4044d786fb08e6 0x227c40d88a301e2 0x27fc5048537059e) (w 0xc2420e862d0572 0x157c21e84b9090a 0x1b3c53f85070aba 0xbb41778a630d56)))) (q (q (q (w 0x29fa37dc2b908c2 0xcb437d48a18a0e 0x1bee3dc831115be 0xa5a37cc6f90009) (w 0x1bcc19e4297843e 0x3dc0ac86fb12c7 0x19ec2d240f784ae 0x41c17842578d0e)) (q (w 0x3de53980f68df7 0x18d439687750f99 0x143c2fc8211021a 0x1b3c17682ef128a) (w 0x1c9a4ffc6ab14fe 0x27ae086800513d6 0x295a38cc7190121 0x41c2474a19871a))) (q (q (w 0x16fa559c44914af 0x228a56dc6a7071a 0x16da56fc8b10ba6 0x3dc5724aeb8ace) (w 0x8442ff8a9a81ef 0xc444a282ed0d9e 0x2792493c6f3124e 0xd3c1c849e58846)) (q (w 0x192e212864a8723 0xe4a1c7c34f071d 0x108c2994393869e 0x14be211852e8a67) (w 0xdfa29ac4230a69 0xd341bd437f869a 0x14c6211853086f7 0x882111c0470445)))))) (q (q (q (q (q (w 0xa2c4a64221808e 0x4660228118929b 0x46a08bc045022d 0x107c222411b808a) (w 0x1c60218070888b 0x1ca037c04300dd 0xd341be40738086 0x2bce34f897086fb)) (q (w 0x24fa542c5e91509 0xf4086493f8d3a 0x10ce20b8432821b 0xe221c3c041070d) (w 0x1041c543898082 0x16e01d805a8717 0x17a02ec03b00b9 0xd141b2405f8076))) (q (q (w 0x145e20d851686cb 0x146228ac41b0a29 0x107431a45198836 0xd9e1a283668c6b) (w 0x18da218c4170861 0xd2422a4637883a 0x86e01f821a88ab 0x266231cc41d0c71)) (q (w 0x17bc4de49998bda 0x276e15f89da937b 0x16824f6c5cd13d9 0x1a9c4f445a18bca) (w 0x1c2601d870893d3 0x29524cfc9ab133d 0x107454d49ab8696 0x2a6e3798ac894ab)))) (q (q (q (w 0x293a4fbc6f113ed 0x2a5454f4a4f807a 0x1bfe37f8004953f 0x242002c7030009) (w 0x1c4c04847038e2e 0x24638d80908e27 0x11521edc79107b5 0x1e8c22a47178f42)) (q (w 0x11563cf84548e37 0x1cba3c8c7d10f51 0x1f44389472f8fa2 0x1c463e987108e27) (w 0x1d92390c7d30e41 0x1f4c3dd47658fa6 0x1be63e986f88f3f 0x1e023d0c7d313a1))) (q (q (w 0x1f3c39147818f9e 0x1ca63e787288e47 0x1d3a3a2c7cf0e89 0x1f3c22a474f8f9e) (w 0x1d1e3e4874688ab 0x1efa3bdc7c90ef5 0x1f243e347a38f92 0x1bfe3e486fe8f53)) (q (w 0x1ec23c2c7b30f09 0x1ecc3cd47b18f66 0x1cfe3d9873e8f37 0x242002c7b30009) (w 0x1ecc1ed40918f66 0x1c3e3ba870e87b7 0x1cda396c7750e59 0x1dd43a047378eea))))) (q (q (q (q (w 0x1d2e3ba874a8e83 0x1d8a3acc7750eb1 0x1dd43b647638eea 0xd4e1a980188edb) (w 0x621a6c34d0031 0xd4400c43df87be 0xd0e1a1801886a3 0x621a7c34f0031)) (q (w 0x1fb400c43e987d2 0x1ece45c80188eeb 0x623ddc8bb0031 0x21cc00c47bf916e) (w 0x1f2642c80188f8f 0x623e7c8d30031 0x20f400c47d19196 0x1fb646780188fa7))) (q (q (w 0x6241ec8c30031 0x207c00c48599116 0x664638018903f 0xfba00ac01507dd) (w 0x5c1f7400d801a 0xfbe3f883ee802f 0xe221c3c347070d 0xd1c1c54389868e)) (q (w 0xe1e20c83868717 0xe2a1c4c4190711 0x1fe43dd438b8832 0xe4621083908f77) (w 0xe4a1c7c421071d 0x11c4a643938842 0xd0e3f783428fe3 0x1dd21a7c049069d)))) (q (q (q (w 0x1fdc3d947758072 0xfbe3fc83ee8f67 0x1f1a3dfc7f50f7d 0x1f7c3e447c78fc6) (w 0x1f3e40887ce8f93 0x1f4a3e8c8090fa1 0x20343f647d38fb6 0x1fb6400883c8fb7)) (q (w 0x21623fcc7fd117d 0x1f5c40f483d8fce 0x664028018903f 0x189400b800d040d) (w 0x201613582650c3e 0x1fe242cc34d0901 0x1a1c2e34873802a 0xae417745c38b86))) (q (q (w 0x1a0c34b84809117 0x19f4347847e916f 0x22ee34d85a49173 0x24ac45fc56b0cf1) (w 0x143c3c987010e2e 0x102424048c38a16 0xaf449848c7881a 0x1a6c48d42bb8576)) (q (w 0x1a422080c49197 0x126c3538390919f 0xaac4b148d38932 0xa9417e83369237) (w 0x258e33f89c4929b 0xd0e1a187b31265 0x2716322857b0c25 0x274633e868f08f9))))))) (q (q (q (q (q (q (w 0x3560bf80d50235 0x5fe48785db10c9 0x2b2635186450b7d 0x168c2cf840906f9) (w 0x106438e838a95fb 0x2bfe1ae84728e3b 0x4fa582c20d149d 0x141c3724b078e66)) (q (w 0x2c265228ab30622 0x21ca582c2111609 0x543e94873802e 0x544c24b0b802e) (w 0x2c141764b0d802e 0x2c3e18b82bf13b6 0x432588c693092d 0x265e067813f132e))) (q (q (w 0x2c4e00a80170f8d 0x58258ac3830931 0x7ac16d41618bba 0x1f2c31a4b178592) (w 0xc1c13e86030122 0x57a13ec6b70d9e 0x3441e4b19827a 0x11b258dc017002a)) (q (w 0x345894b1d889a 0x2c7e02682329627 0x4b40938053149d 0x297e52f84a09643) (w 0x2c8e02981970259 0x2c96285851312f1 0x93c593c13f060d 0x2c360068b0c9653)))) (q (q (q (w 0x1744595c5670b71 0x1e041c44b2d8426 0x10a45924b2f8e06 0xd6c2c84b31885e) (w 0x2cd635b89ca9667 0x2cde07584e508d9 0x2c6a59cc35b0745 0x1bdc3ca4b1b9122)) (q (w 0xec0944b3b8862 0x345854b3d807a 0x2cfe2248b369617 0x1672439c00d10e5) (w 0x25aa5a0c36b0bc6 0xc6c368496b86d6 0x112c26d846c8637 0x5c00a87c89687))) (q (q (w 0x7f416c4b45801a 0x2d2631685c0968f 0x11ba5a2c85f1689 0x19e25a5c6790b0e) (w 0x2d360eb856b1572 0x2d3e35b85130635 0x19e25a6c2c51699 0x1b325a8c3490696)) (q (w 0x1bf25a9c41d0836 0x1ce40cd4b55819e 0x5a40b586d08e73 0x11bc1fc836696af) (w 0x1ddc37c844d08da 0xc6a5acc7130e2a 0x2d5218dc6b702e6 0x142c2644b55898e))))) (q (q (q (q (w 0x11b25adc44b09b6 0x49a5aec44b0982 0xc6c0934b5f82e6 0x14525b0c6b716ae) (w 0xa641184b638f56 0xd241a2846e96cb 0x2da65ae851496cf 0x1adc18b8a450da2)) (q (w 0xc5c4a2827c96d7 0x2daa5b6c6b716a6 0x1be43a64b6f8f56 0x11b41fc846e8e9b) (w 0xa411b4b718f42 0xfec2394b73809a 0x105c20d854496eb 0xb1445f836696ef))) (q (q (w 0x1e4c37b892b0eee 0x1816302867896f3 0x2dee1a883530d31 0x2df61fa83f308e5) (w 0x150a5bfc4310a8d 0xec0954b818a1a 0x15bc2dc4b83807a 0x2d4c162827d170b)) (q (w 0x136c2a14b878d6e 0x2e2e15f8b509713 0xc1a5c6c0590465 0x7fc4874b8f8c06) (w 0x7c11a4b9190fe 0x6542a34b938462 0x2e5e0b88126972b 0x8d25ccc1d70b1d)))) (q (q (q (w 0x83416082f10242 0xc7c18e87149737 0x2e7e18886e2973b 0x4b25d0c43d0abd) (w 0x157a5d1c0530322 0x239c4394ba58872 0x2e9e18a82ee90e7 0x49a209c07b0825)) (q (w 0x119c2c64ba98326 0x93c2fe85690c0a 0x6fc11a4bab860e 0x77c11b4bad846e) (w 0x14945584baf809a 0x2ec602c8b389563 0x16e25d9c5790b49 0x1d0c0f34bb5870e))) (q (q (w 0xbb458282ee976f 0xcf438289f09773 0xa645cd89308e0b 0xc44189833d0e06) (w 0x2daa5cdc2bf1772 0x1ebc096813f0326 0x1c5438c804d0e62 0x276c0808b6d149e)) (q (w 0x83435b86d116ba 0xafc18b82ed0422 0x275635389d496bb 0x25e25ddc45d0d31) (w 0x2ef647888c9100e 0x21dc3f0887112f1 0x2cf45b38978977f 0x15d42f1859e9783)))))) (q (q (q (q (q (w 0x1b0c51285a49787 0x15ac5cc4a258c2a 0x11cc02683669733 0x2daa5e2ca23025a) (w 0xd142354bc7857e 0x4841194bc98692 0x15025e6c2f11797 0xe825e7c4170836)) (q (w 0xc4c4bc4bd180b2 0x14c0268bb9062a 0x2f5602c839e97a7 0x2f5e0c781050255) (w 0x2f6640788d112f1 0x2d72318c6310d9d 0xafc33c4b5d96c2 0x15a42c6846317b7))) (q (q (w 0x266c0818b7888c7 0x1b4402685150892 0xc645118127025a 0x1d045b08bc10336) (w 0x66e3d087ab0f26 0x151c2a0818f0a31 0x1e843cb87ab0862 0x2d0c51c8b231452)) (q (w 0x2de6225846a8e83 0x4fa5eec0ad0259 0x4041838b6f0e62 0x99c12482bf062e) (w 0x118c0e9890f0c4a 0x4b409480ad046e 0x244c5b08b5d00a6 0xf5443f86ef0556)))) (q (q (q (w 0x2c9a5b7cb3d07ae 0x2dba593c6030e62 0xc5c3024b6f8de6 0x1bbc09e8913057e) (w 0x1194379884902be 0x2d845e34b6f96de 0x1e8437787ab1226 0x2d863798b6711da)) (q (w 0x2e44165869d05c1 0x2e6403c8019121e 0x1e344988165037a 0x23b4462884910fe) (w 0x3bc3798bc79006 0x13ac5b78b6101c2 0x1b1418584e309c2 0xb243e74b6f8d62))) (q (q (w 0x7fc03c82e10596 0x245c44281650d3a 0xc5c3674bdf909e 0x2f8e3778bdf17c3) (w 0xc2c35885f90c2e 0x92c1834be596de 0x24ac4bc813f0632 0x186c3a08363169e)) (q (w 0x1e4c1ed87370f82 0xfec5b08bcf1646 0x11cc33b844b089a 0x1d065e48b3d08da) (w 0x112c23582bf1575 0x203c498878d0f83 0xc1453f4b619792 0x2f9e358850b16b6))))) (q (q (q (q (w 0x2245f4c29b0469 0x24ac01d803f0102 0x2f9c3b1c7930ec6 0x18643778b4d16c2) (w 0x2d863618bc90d62 0x2445f5c7610535 0x2fbe0cb8b0e97db 0x2f9c3c483f70a8e)) (q (w 0x2f3c5b086ef17be 0x1d0407780e11792 0x2dbc18586c317ca 0x2145d54b618d62) (w 0x1d5c15f8b0f062e 0x57c5a6813d000a 0x200c47688491226 0x2f2435886f30dde))) (q (q (w 0xc1a5d5c0ef01c2 0x4f41248bdf862e 0x57c15582bf04ce 0x212443f8b911226) (w 0x2d845d586f30dde 0xc2c3618be50e82 0x1d065b786150d62 0x1b3a5b0cb4d1255)) (q (w 0x4f415f8317171e 0x93a5b7c84502be 0xbb41838085041a 0x4f415f831716da) (w 0x2dbc3c9875902be 0xc2c27384dd108a 0x22f43fd86b10d8a 0x2c3a5b6cb4f11ca)))) (q (q (q (w 0x22f414082791726 0xafc4a24b6f91ca 0x2443e58635171f 0x17e447287fb16de) (w 0x84c11a4b6f862e 0x151c21680b114aa 0x2dbc0428053032e 0x17e418b86d10a16)) (q (w 0x22f435886c317c2 0x23fc4828b6d169e 0x1d063a086f30dde 0x28c0f6825304cd) (w 0x2c6c0a38145107a 0x57c03b807900f6 0x17dc30b889902ca 0x20dc44887e710da))) (q (q (w 0x94e30a83090616 0x24ac18c820b170d 0xd8c5e08387027e 0x28e45918a29089a) (w 0x1cdc5a7846d08e6 0x2dbe3d0877f0f26 0x2dbc07080ef16c1 0x2eb25b0c7890f26)) (q (w 0x24437c87610536 0x18cc13e4b6f8e2a 0x4f45b783190d9e 0x19dc0cb812502be) (w 0x11ac2a380e101de 0x2d841fd83f708e6 0x2d3c3628be704a6 0xaac44b889d09c6))))))))) (q (q (q (q (q (q (q (q (w 0x223c41b86f30dde 0xc2c43687e51112 0x224a13ec6b10612 0x1d0413e8b618612) (w 0x1d0615f8bde84fb 0x2e1e35885f917c1 0x1e4c396810d13b5 0x28e423683fb089a)) (q (w 0x2eae411881d08e6 0xc5c4ffc0c913fd 0x2e1c5d582bf13b6 0x138c5a786c517ce) (w 0x1bcc377882b1062 0x2f9641187d50d62 0x2fc61b181df1455 0xb6e34e81ff05b5))) (q (q (w 0x209a5f9c3091031 0x59213ec27d17ca 0x2fd64c28be580f2 0x1bbc4568a7d1165) (w 0xb245fa4a7d8de6 0x3ac17088390596 0x1c0458c8b5a97ef 0x227c41c830f0ed2)) (q (w 0x2cec2a34b19914a 0x28cc0c98ba31686 0x185c30c8b1901d6 0x1b0c35f88a5113e) (w 0x22c42fc896696b7 0x2d0c2b285750f12 0x21bc0ff8bf7144a 0x22bc34e88a5113e)))) (q (q (q (w 0x2fde0ff8bf6944b 0x28941fd886f08e6 0x22cc5ad88af0d3a 0x1b0c37986ef115a) (w 0x8d25adca7d059e 0x2d6c4544bf985d6 0x3da5adc27d1036 0x2ff64378bfb8556)) (q (w 0x1fac4548b5b110e 0x15ac498427d84fa 0xe7446a4b5b8f1a 0x16942cf83550bda) (w 0x15d42da88f497ff 0x300620e84190aca 0x2ffe20c841717fd 0x92e105824b0391))) (q (q (w 0x19cc226858b1262 0x11b42398bf10cee 0x15ac1254c039792 0x24c4125c2c503ae) (w 0x2f2460180e101de 0x162c05682369807 0x30160298473025a 0x301e31e86b90dc1)) (q (w 0x1be416285710cf1 0x2ee2604c3d70e2a 0x303615f8c0b862a 0x2eda604c3d71812) (w 0x2eb411b8bb78dea 0x304633985b8981f 0xd2c3c98a091255 0x304e5cc858d0cea))))) (q (q (q (q (w 0xe1c2dc86390c0d 0x266c1068571049a 0x1f34026836716b2 0x4b451187870efa) (w 0xf5c1ea87390e0e 0xf54606424d967a 0x4145d3463987ae 0xc4c5dc4c0d857e)) (q (w 0xf5c1ea82bf182b 0x306615f8a16982f 0xf545ae8c0d049a 0x1bd2126cb3d07ae) (w 0xf5c0f387430202 0x24244e089cc96bb 0x243c479880911be 0x26644fd88e09837))) (q (q (w 0x238a282cc1b0a0a 0x141448b89131332 0x22144e087048a0b 0x14143f1887910fe) (w 0xe8c33b82eb0426 0x2d745b9846f1336 0x8dc5d680ff059e 0x2c9c3674505846a)) (q (w 0x2dac17581010f56 0x2b411a8505057e 0x14c094812d015e 0x118c1268083014a) (w 0x15a42c6424d967a 0xe7c4cc87f288c7 0xec40187e1100e 0x305c60447f38082)))) (q (q (q (w 0xa6454e49fb87aa 0x79c09f82370c0a 0x1bd449887430e66 0xafc1eb86790ae2) (w 0x1fcc4fd808300a6 0x3bc234846508c6 0x936167824d01c2 0x23d4155843d15a9)) (q (w 0x23b41ebc8f911aa 0x30522b8cbc1177e 0x24e24fdc2bf011e 0x246c19189c11562) (w 0x210449cc8f91237 0x2efc20a87f711da 0x2d9c60689fb1782 0x27ec5a9819a93f7))) (q (q (w 0x66e5f88b67167a 0xb1c2268b4b046d 0x1e340968931015a 0x2fc40cd808700a6) (w 0x66e5b38b3d1732 0x1a740ff862517fd 0x2f045de8bbf1802 0x27ee60682bf142e)) (q (w 0x11bc33b82eb060d 0x79c0008b73027e 0x2eb411b8235049e 0x1d5c3a48735015a) (w 0xf6c3808129025a 0x21c042808300a6 0xb3c5b3819b13f6 0xe7436683d68337)))))) (q (q (q (q (q (w 0x107420d88770ace 0x304c2c684170832 0xe744cc88d487af 0x105c20c887711e2) (w 0x7045e982328e6b 0x24c41628679038a 0xf5c3f987350f1a 0x11a42328bc71716)) (q (w 0x9340cd80e101de 0xc2c27184e109d6 0x16920cdc6b10d8a 0x23c4600869d03fe) (w 0x1b0c0cd424d90ee 0x300c6068bc087af 0x30145b38b3d0f1a 0x15c239ac46d0896))) (q (q (w 0x23c5e78b530b6a 0x1cd420c841d011a 0x3014339844b06b6 0x1ac41eb846d08e6) (w 0x15c60cd86190c2e 0x1cd614082790461 0x2d345c587c10ec5 0x3bc30c80e10c2e)) (q (w 0x15c4358819b0d86 0x21dc49c88ec8ae3 0x10543fb8841179e 0x1ac4361857116a6) (w 0x19e220ac30b0336 0xb1e1638571889a 0x1c1c02c877d06cd 0x1d8e31c8c1716de)))) (q (q (q (w 0x8cc082827517d9 0x1345b980290252 0x1b3a3b1cb3d0ec6 0x2b411a850505d6) (w 0x2c8c094812d015e 0x17e43b180a500a6 0xd541fd824d0f12 0x11b4239844b089a)) (q (w 0x1ac459e8b6707ae 0x93620a819b0c2a 0x2e6a1ebc5fb17b5 0x83437e45058c72) (w 0xcf418882ed060e 0x20c0298c0f0532 0xf5c33b8a090a0a 0xf5e16783d90bfa))) (q (q (w 0x63c0cb8a091735 0xfdc23585470cee 0x2f2407780e107f6 0x7140e082328a0b) (w 0x282433c81c19262 0x11ac1b38059057e 0x1e243de844b0ef2 0x2f241eb85050c36)) (q (w 0x1ac418580e101de 0x14166058b9a838b 0x24c439987551651 0xcf418882ed041a) (w 0x20c0298c0f0532 0x1fcc33b8505010a 0x3843c483fb08d6 0x1ef231ccbc901de))))) (q (q (q (q (w 0x141430d80530382 0x28241e7844b0cf2 0xf5c0e28639057e 0x2f2407780e1059e) (w 0x2ffa0e0c30b0d62 0x23c4600869d03fe 0x93436181c110ee 0x9f40cd8615082a)) (q (w 0x70616288be8337 0x4a20e2c13f0c09 0x1cbc0e2424d809a 0x13bc3d387a508aa) (w 0x1eba0e2c3d907a2 0x130428a86350f52 0x2db436886cf038a 0x59403b89c1120a))) (q (q (w 0xbb44a281010422 0xcf41888a4505de 0x211415582bf181a 0x1ac4362830b10f6) (w 0x18d20e2c7fd11ce 0x1b3c1ebc7530f86 0x241410685fd049e 0x27041768945060e)) (q (w 0xcf403b813d0622 0x2114155816502be 0xafc60c830b10f6 0x7143fe88e70d62) (w 0x1ed20cdc27d0336 0x112408685150e5a 0x249c18d8679058e 0x20ac48d88310da2)))) (q (q (q (w 0x1b144e184e109d6 0xbbc411881d0d62 0xafc155833d0622 0x27020e2c8250fae) (w 0x20c40ff85e112ca 0x1f5c30b8b87105a 0x20b21ecc817104a 0x2942f089790c32)) (q (w 0x1f5c31f89c10cc6 0x209441187d5103a 0x27fc5d544158c2a 0x208c3ea84151062) (w 0x251441782ef1832 0xafc155833d0622 0x5cc2a14415902e 0x160c2b944ef82ce))) (q (q (w 0x11ac33c80c9004e 0x13bc20a844b1686 0xbbc3ea881d0d62 0xc44176820d128a) (w 0x205c15f82ab067a 0xe2c1ad89e0882b 0x1e043838485105a 0x1f3441084b90bc2)) (q (w 0x2e842ae86630f8a 0xc6c283862d0c6a 0x246c41886d10d9e 0x1b0c1ec84151056) (w 0x251441781c50c2a 0xaac19e831105de 0x205c40982bf1832 0x209c3eb86b10616))))))) (q (q (q (q (q (q (w 0x66c41288230faa 0xaac4a9419b84fa 0x9f40cd830910da 0x71634e8bf68337) (w 0x164242838b0741 0x157445184270972 0x141c3178ba10abe 0x246c4598a7f0d9e)) (q (w 0x138427588ad0e02 0x229444f86c51386 0x229c3f5881b1152 0xf66155833d0622) (w 0x2894459891b1159 0xf442fc86170d9e 0xcf418888a70fd6 0x1ee445944158556))) (q (q (w 0x52c45387eb1632 0x22bc0e284728a0b 0x22ca0e2c61907f6 0x249448d8ba11142) (w 0x14142bf844b115a 0x10540e2861b0e02 0x1e043d183d90d86 0x52c18787670ed2)) (q (w 0xc4416788a5113e 0x229c3f582ab067a 0x228a0e2c8a91036 0x82445888af1416) (w 0xbb44a28bf106ba 0x28e433b88ab1772 0x13b45d1846d08e6 0xc440e2883901d6)))) (q (q (q (w 0x229444f82ab067a 0xe820e2c81b1152 0x21ba1aec0590706 0x6f45fa41c5838a) (w 0xa743b381431262 0x229c3f58077061e 0x20e4167889f0fd2 0x20e40b2815f10de)) (q (w 0x22cc07580e101de 0x19bc36086ab08da 0x206c454827d038a 0xaa44aa41438336) (w 0x7162138bb0837b 0x50c44387eb17f9 0x24fa0a1c19b1152 0x12a42b1419b8aea))) (q (q (w 0x244c471890d087a 0xa7631686cc84fb 0xf6618586b117c5 0x151c239811f13b5) (w 0x19943c4842707f6 0x2f9c1ec862d0bf2 0x232448b8abd0c2a 0x138c15586ef11e2)) (q (w 0x24fc34a82e087b3 0xf6420ac69d03fe 0x1a743128bc287b3 0x5fc46e89111722) (w 0xf6637985cb07b2 0x29141768aad10f9 0x21d444282bf062e 0xf642b9c8810a0b))))) (q (q (q (q (w 0x176c2ef85d50dde 0x18fc367891687b3 0x270c30a86630c5a 0xa3412e45fd922a) (w 0x189413385790aee 0x245a302c1ff127e 0x27dc3348507053a 0x17f40bf843d1742)) (q (w 0x181440488df122a 0xaac19e8a950622 0xe94330429d8b96 0x15d431f859d14ea) (w 0x270c30a88751106 0x1ac42b988810d3a 0x12a455989088ae7 0x10f45d085630a0e))) (q (q (w 0x27da2fec8df02fe 0x21d4441887f087a 0x14142e587e310f2 0xf6414e85730bfa) (w 0x17542ef85db0b96 0x24fc40b429d8d62 0xa74416882f0aea 0x50c2ea85db0b96)) (q (w 0x15d449f887a853b 0x172c14e89011206 0xa760a185d50bb6 0x2fba1ecc6810b39) (w 0xfdc239854701de 0x94c5f3878907f6 0xaac3128a0f113a 0x223c44484e310da)))) (q (q (q (w 0xc2444c86b11386 0x2262129c3091136 0x266444b45058612 0x1414184886d111a) (w 0x177c2ed85cb04a6 0xa745b08bf30baa 0x24fc43742538286 0x6bc437429d8aea)) (q (w 0x269c23981d306aa 0x2664437457389c6 0x221c0788573115a 0x22bc45188b1053a) (w 0x175412988a91036 0x50c2e585db0bbe 0xc5418987028287 0xa7618b8b3484a7))) (q (q (w 0x1f1a2b9c5ff0cf1 0xb240ff85fd8406 0x181616e82d90596 0x18e62c6867308d5) (w 0x882360c1ff035d 0xaac1a0472f8526 0x1d5628786cc8e67 0x16dc3168b9f05d9)) (q (w 0x191c37147638426 0x1e8e33f899c8c8f 0x1e9634d836f0b46 0xab6156843b15b9) (w 0x1be221dc10705e5 0x24b23d3c2c10586 0x1b3a3dac44f08a2 0x39c09647b98ce2)))))) (q (q (q (q (q (w 0x101c4e847bd809a 0x1e043c647c19172 0x78416947e3870e 0x1be43bf83868fe7) (w 0xa4414986e28ffb 0x5c4395810c9083 0x228617882ed0dfe 0x29ba45fc3790699)) (q (w 0x1a5c23e491b83f2 0x3fc28388d2924f 0xb2c16488be9273 0xfaa45fc2df14ba) (w 0x24924aac1ed0402 0x1bea492c44908c2 0xabc1a049658426 0xdf24fbc1ad133b))) (q (q (w 0x19dc5dc49fb806a 0x285e1c1849293ff 0x19ac33082890c95 0x291433b848e944b) (w 0xdc423f4a5d820e 0x2ac635a86cc952b 0x16d256ec57b0d31 0x3fc24c4b198ce6)) (q (w 0x2ca622b8478964f 0x22ba5a5c4490919 0xdfa5aec88703ba 0x27ec2ce4b6b87c2) (w 0x2db60e982e093f7 0x294a5b7c66d0d89 0x8242dd4b87888e 0x2e7e0c989509737)))) (q (q (q (w 0x2eae132860d04b9 0x11f41b8845b1309 0x16525d8c4d908f6 0x2dbc2c64bbf83ba) (w 0x2f1e39a86369783 0x2f4e288850912f1 0x2f6e188818b066d 0x11fa5f1c4dd0f19)) (q (w 0x1e9c1784be78d12 0x2fbe5fc812a97db 0x2fd607080ef0df1 0x41c3744bf78252) (w 0x185c0eb892c8dd3 0x2ff633b849097f3 0x171c2be82910441 0x18fc148c9f314ea))) (q (q (w 0x30063d3871497ff 0x2612601c4e30a85 0x1b92602c2c90596 0x1a3c22f8117030a) (w 0x302629084970932 0xe14248867705e1 0xe0c24e4c0b820e 0x303e17885b901fe)) (q (w 0x24ca609c187022d 0x2912499c211041a 0x3056083812b02d2 0x22c260bc3850925) (w 0xbc410485b30b86 0x1d5433b83830c5a 0x146260dc48f0926 0x198a60ec7010f5e))))) (q (q (q (q (w 0x41c60d4c1f854e 0x30860758a389837 0x12320a2c14509ad 0x29c2a24c239822) (w 0x6243714c258156 0x309e31f86a30dc2 0x2a324ebc69b13ad 0x309c4f74a8d8bc2)) (q (w 0x102c1be49ef95aa 0x167c13780330d36 0x15d431281f50b42 0x22bc42a82b110de) (w 0x228c56f85d90bbe 0x1cbc56d4adf8b96 0x19a2614c5751416 0x1fa615c6f3087a))) (q (q (w 0x103e0af815b081e 0x151c05184271369 0x138c0c5819d035a 0x221c4548ae501ee) (w 0x189449f88ad13ae 0x15d443782ab1332 0x90a4ccc8a70fd6 0x6bc13383b50fe2)) (q (w 0xac431281f50cca 0x19ac1da8992936b 0x192c12e86ef039e 0x6bc133860f051e) (w 0x21bc31281f5136a 0x22c42ea88550562 0x266656f85cb1332 0x5e4353838d125d)))) (q (q (q (w 0xcf45868ad90146 0x195421b843d0882 0x190431d88a70fd6 0x22a24dac5070c7e) (w 0xe3422e8497094a 0x22b456c84e30d4e 0x189c4a38abd161a 0x1fac335833d0c2a)) (q (w 0x30b628388b3114e 0x221c34b86811251 0x6740bc8ae50942 0x1fac19a80b30146) (w 0x12944b04929914e 0xbdc44380f71152 0x1a9c1c68929066e 0x1bcc3278ad91276))) (q (q (w 0x141c18889b5185a 0x22cc35586cd0d9e 0x18b431d86410c7e 0x2ec2327c2b10fd6) (w 0x2b6c252867f0afa 0x253460d881a9253 0x9024a6c9cb0622 0x28c14b821f04c2)) (q (w 0x253419a819d035a 0x22ac56c89cb0622 0x22a427488391252 0x22cc53e8abd0d56) (w 0x19a433286ef0c2a 0x30ac45688a70fd6 0x62c2a242618562 0xa5e355850f129a)))))))) (q (q (q (q (q (q (q (w 0x1bbc54489c10dc5 0x3dc44349298d46 0xef40bc88a913b2 0x14a424b84a1094a) (w 0x15ec10f8b0d0146 0xe3456d85c30d26 0x22cc14b88ab0d4e 0x109c21b84411252)) (q (w 0x193c61588ad04c2 0x21bc15888a70fd6 0x17342ed88b110aa 0x2b7c2e58999115e) (w 0xa5e0f882d884c3 0x22aa1dec19d0145 0x15ec2e045299416 0xbdc120464f8c76))) (q (q (w 0x15ec56d47eb8562 0x6b41de494d8c76 0x66e2f0819a877b 0x1c0a4ccc1d91261) (w 0x151c2a180b102ea 0x5e409b49b584ee 0xc8c37141798276 0x1ddc1b246498c92)) (q (w 0x5442a349d98dea 0x1a8c3244a7d829e 0x100c22089288c93 0x1bbc5078ad50c7e) (w 0x2a262b48b5a9253 0x1e3438b86b30cf1 0x137c28585428d67 0x11bc339858c89bf)))) (q (q (q (w 0xaf406f82d295b3 0xb8256fc1dd057b 0x29443624b5b8d3e 0x306e1b88a609763) (w 0x341f782cd16f5 0x24ba166c017002a 0x1fb41a780450d4a 0xbe416e492f87d2)) (q (w 0x268a616c2cb1857 0x12824d1c69d03de 0x108c21286a51542 0x1a945dd4aa18842) (w 0x2841934bbb8d76 0xc2c4274c2f813e 0xe342e34c319166 0x2c2a2e3c6a70bd6))) (q (q (w 0x4c10348439086 0xbc1c042078012 0x15ec31d85c88703 0x147435d86e49617) (w 0x17041d885c89867 0x30de0368246986b 0x30e621284230dc1 0x2e7438a85130da1)) (q (w 0xc8c32186e29877 0x30fe2638140987b 0x2692620c38d078d 0xc2443649a58592) (w 0x304660884909887 0x151a0f9c1f3048d 0xdfa622c19309d2 0x101e23f847d080e))))) (q (q (q (q (w 0x311e0f481f706a1 0x116c623869705bd 0x1b840c4852e9893 0xc8c1de4c4b8dc6) (w 0x1112626c3410672 0x198c33484030182 0x314635586cc989f 0xd661ac835f1259)) (q (w 0x290a629c42f0745 0x1512521c5cf0ace 0x173c5954c55885e 0x28b60758a2c9657) (w 0x168a1c7c049071d 0x25062b286731282 0x1f8e287850b0fc5 0xec625083b10935))) (q (q (w 0x315e343867b0b3d 0x1f3a58ccb190921 0x316647d8017002a 0x2ea2605c2131815) (w 0xdbc23f4ba9820e 0x46e0bc811a98b7 0x2cca0bcc1f705bd 0x3002599c5670b9e)) (q (w 0x3162600c053009a 0x9aa62cc8fb001a 0x4f40ab83070492 0xe46024839082af) (w 0x2c321c9c0490725 0x21e45894b0d914e 0x2b262bd8ac89627 0x25324e2c6b91389)))) (q (q (q (w 0x10438e494d8bce 0x25ae311896a8e3b 0xb825a0c5751681 0x1a743024c5d8596) (w 0x28d62ba8a348c0b 0x30a261ec6ef1879 0x1a8c4f94c298bc6 0x2f6647c8bd893e7)) (q (w 0x1ed245fc69b117d 0x1a8c5ff47b58692 0x27661a289d897ff 0x1f8a62fc69f08f9) (w 0x106c59247e38836 0xd0e3ba8342964b 0x24ca3bac34913fd 0x106c5e94933807e))) (q (q (w 0x24a62f3892893ff 0xd62598c41b1661 0xec6004359868a 0x1c16379870497a7) (w 0x2d624dacb771369 0x106c4614b5996ce 0x108421285c29187 0x11c02485c296cf)) (q (w 0x1ae435d8b0c9803 0x1f8e1a387e298c3 0x230a631c05514cd 0x1a2c61548c396a2) (w 0x12cc3d14c2b8cf6 0x1e8c2ce4c6586de 0x1a4c1ec4c678d36 0x2d261048b4887b3)))))) (q (q (q (q (q (w 0x31a615c821305e1 0x24c2148c6a30521 0x4aa635c1db03aa 0x117c55b4c6d80b2) (w 0xfac16482dc956f 0xb64579869f005a 0x18544ab4c6f8086 0x31ce30e859e98e3)) (q (w 0x27024fcc6b913f1 0x31d61a0833b056a 0x4aa63bc0910f95 0x31ee0cb8c7980a6) (w 0x31f636882830d99 0x31fe377863d0dcd 0xb82640c8b705c1 0x138c2394c8383de))) (q (q (w 0x321e1ad8ad8990b 0x120453885ed07b1 0xe4425043d98d36 0x19a420186629913) (w 0x1d7e058875e8807 0x30f2645c379116d 0x74c16c4c8d8d76 0x32460708b1c991f)) (q (w 0x11b2649c0ef17e1 0x2b041694c9581e2 0x326618b82ec992f 0x11e2533c05714cd) (w 0x2d6a64dc36909fa 0x189c4024c9d83d6 0x41c636480584d6 0x327e15c8a4498db)))) (q (q (q (w 0x1e3a650c6ab1395 0x1b423c7c1ed0c52 0x176c4804a87950e 0x6b40b24ca390c2) (w 0x2404078882c994b 0x326615f8c98994f 0x2a84188843b11d5 0x84c21184250dce)) (q (w 0x326447d86ef10be 0xbe441281170426 0x29bc42f809f05b2 0x23ba04fc3091122) (w 0x291459a8825036e 0x30bc15f8317067a 0x1a9c35188eb11f6 0x23dc5b385c90cb2))) (q (q (w 0x73c0e8825f013e 0x97412d8013039a 0x2841f38425114e 0x1a9c52f40138842) (w 0x23ac3538942813f 0xb0c08082f08143 0x210c0d8855e839b 0x17bc0fc87ea83a3)) (q (w 0x97e06482f084b7 0x29ba3f5c3091619 0x29cc448894383e2 0x224252fc85f10f2) (w 0x77411947eb8fd6 0x2a8664c8b0c94e7 0x21e2617c07f02c9 0xaac3154ca98c4a))))) (q (q (q (q (w 0x27b44794cab8cd2 0xf742128caa995b 0x3262655c3e7083e 0x32c66028caf8426) (w 0x994421807916b6 0x77444886c509d2 0xf9c1ee8cad03a6 0x1aac4e188e707ca)) (q (w 0x3272656c8f311de 0xf745504c9d8592 0x2d9c10483e507ce 0x23ec3158cad11ee) (w 0x32ac32e86ef0de6 0x18541f383dd1952 0x229a009ca5f0026 0x23ea32ecaa5057e))) (q (q (w 0x23dc109865d1542 0x8941f283e707ba 0x13b40e888ee9543 0x107c21183dd1386) (w 0x74626c83e507ce 0x62c4758c6d1049 0x156c2af84a30962 0x282412c41f0846)) (q (w 0xc5c4ed8ca101fe 0x239c41288ef114e 0x1aac36284d903a2 0x297c32c84210846) (w 0x4c2f388d70c2a 0x1a3410485c88143 0x30e415f81d185da 0x1b9c35188a70622)))) (q (q (q (w 0x109455080a111f6 0x4c32c84210846 0x1a94604401394be 0x272c5ed85428143) (w 0x27c47b48258a1e 0x251410480ff11d6 0xc5c64c89db166a 0xafc2108423084a)) (q (w 0x30e418881d0914f 0x1bbc373865d0d46 0x109415f88a711f6 0x74611284210846) (w 0x2c32210c4890b71 0xf941f383dd03a2 0x199c155887883a3 0x10940e888ef0de6))) (q (q (w 0x22420e8c013083e 0x263416881d314de 0x108e271835b1452 0x29bc4d281f70f75) (w 0x1fac34f82f715e6 0xf9c1ee842311ce 0x29ba1eec85f07ca 0xf7447743e583a6)) (q (w 0x23dc46b86670de6 0x17a42f982b111e6 0x10940e8885f0bde 0xbca0e8c013083e) (w 0xedc1bf43dd8426 0x120423e8599006a 0x108e58885c887cf 0x197602e870d0e05))))))) (q (q (q (q (q (q (w 0x107c21282ab0cc9 0xb72009c1d10026 0x4c43c41d18d3e 0x107e34784a08027) (w 0x7220e7c1cf0441 0x116c1a844258ad6 0x1eee0f782030e1b 0xcda3f5cc6b0f19)) (q (w 0x53c2a1485f8352 0x24cc178487982a2 0x229e34e8a369123 0x123246bc07902c5) (w 0x1d240f148e7870a 0x24ac3c34749800a 0x150c1fa854491d7 0x23be1b7847a87eb))) (q (q (w 0xb4a479c0b900dd 0x129446548f781e2 0x272e1b883c091f7 0x30e05e80c30489) (w 0x56c0b284d10291 0x1941b68c40946f 0xdb6475838a80cb 0x297e2ba862513ad)) (q (w 0x28a0cfc013033d 0x4c4a540a38026 0x251e00989469297 0x29024f8c01313e1) (w 0x4c54d4a418026 0x270600989c09537 0x5a05fc013017d 0x4c00a40178026)))) (q (q (q (w 0x36009800c802b 0xa7a382c0130e09 0x4c1de429f8026 0x27be00989ee877b) (w 0xb32494c0131251 0x4c63a42cd8026 0x2a960098c4c9543 0x23ea009c0131009)) (q (w 0x15d449e480588ae 0x130428c48fb83ea 0x304c24b493d8a8e 0x2d9e26c847a9623) (w 0x8825edc63f0b81 0x7d42d14c098396 0xd545b34c138aea 0x30e60b8812a96cf))) (q (q (w 0x310602280490939 0x29d2626c0170f7d 0x179c3304c6d8bce 0x110454f4c758c7e) (w 0x179c1484ca9856a 0x32ae377838d0c7e 0x32b61ba86290b4d 0x5400b800d0fb5)) (q (w 0x32d618488aa9967 0x32de00a80170699 0x32e61bc837507de 0x22c265dc4310a81) (w 0x176c46f4cbd8612 0x109c3334cbf8bbe 0x330e18488ae9983 0x62662c3091151))))) (q (q (q (q (w 0x331e00a800d002e 0x3400a80170fd9 0x332e25485609993 0x326e22b84a51935) (w 0x1722666ccb90b45 0x170a667c6450af6 0x69c09d4cd18c7e 0x141c373406980d2)) (q (w 0x1f420d3c3110c5a 0x334e0068015002e 0x4ec08980670145 0x5440f4cd5826a) (w 0x1aec29386e099af 0x307e2f48c1e99b3 0x28a66dc4270745 0x22ea66ec1b30342))) (q (q (w 0x1baa66fc3790402 0x127a670c6bb0a4e 0xde423f449f8d72 0x339631088ba99c7) (w 0xe72671c69b19c5 0x13642a14ce7884e 0x1ae435d801699d3 0x33b61c5839e99d7)) (q (w 0x335e006801719ad 0x16a677c3091035 0x101a02dc39f13c2 0x33c634f82df03ee) (w 0x33ce63e8a550d99 0x5ec098802d00e5 0x1bd438f4cf5812a 0xd6c5478a288e3f)))) (q (q (q (w 0x2cbe20c8b2e99ef 0x1d4267cc50f1695 0x65462a47858f0a 0x28060648a00832b) (w 0x56a67dc6ab0d9d 0x124a67eca370302 0x20fa67fc03d0082 0x1cec0cc4d01870a)) (q (w 0x1d542d786788e77 0x2304287848c9a07 0x8da682c3470692 0xd4442c4d07984a) (w 0x1144064849090b3 0x2e262858b889a13 0x151262dc69b18b5 0xfec4ec4d0b8162))) (q (q (w 0xdbc2f683c09a1b 0x344602b83a29a1f 0x17cc689c4410791 0x345e02181369a2b) (w 0x7a4623834d08fd 0x4dc16f8179008a 0x1c342034c478d3e 0x1a7c16f81e903f2)) (q (w 0x1c3603680610086 0x11fa68cc30b1165 0x1f2268dc407006a 0x1b4a68ec20303de) (w 0x1b242db4d1f8b66 0xd6c43a4d218cf2 0xd8c2c84d239102 0x342e0568d0a9a4b)))))) (q (q (q (q (q (w 0x17142df81cb0e5d 0x349e1fe85948e5f 0xdfa694cc991159 0xfc1794d2b8066) (w 0x84c5214d2d807a 0x141c31684229a5f 0x82433889df0d9e 0x108e35382f305de)) (q (w 0x34c60f782030fb5 0x108a699c1fd05c1 0x77c692442381fe 0x267c01a83c69a4b) (w 0x34d61c185b8933f 0xbb269bc09500fd 0x34e613a82790f72 0x2c9a575c21315d5))) (q (q (w 0x17542dd89590706 0x8345004b278426 0x2c760728b1c9403 0x34ee224844d0219) (w 0x108e4db838d0845 0x29543e6842d0e0d 0x102c03f442d8c6a 0x2d463558b509a7b)) (q (w 0x132249cc9390da1 0x2a1c44544c9889e 0x175c1c28c22950f 0x34fe68d82d89847) (w 0x33da6a0c1bf0435 0x173451d4cf78bb2 0x350e17d82969477 0x116c16f81f919e1)))) (q (q (q (w 0x3122386c70d188e 0x24ac38d4c478d3e 0x33c62ec89e69893 0xe226a2c2cb05bd) (w 0x15c4994d478efe 0x351e6a38a9080af 0xdbc53087bb08fd 0x29861b887ce8f77)) (q (w 0x1b421fcc3f91a4d 0x17a693c6b50a16 0x2d626a4c6f90e16 0x774029805903aa) (w 0x4b25acc01f01e2 0x115433c4d4b809a 0x30940954d4d8576 0x17c387879c9a9f))) (q (q (w 0x2ac5be839b0862 0x2df62398547025a 0x32ea6a8c27f0b6d 0x1e763838b250f3a) (w 0x3c45a18c910fd5 0x32ee147864a8fd7 0x354e096802116f9 0x1f1a011c02316f9)) (q (w 0x9241834d558596 0x35661088bd29aaf 0x1b126adc28f1275 0x185c3624d5d8c32) (w 0x1642ef82369abf 0x358e312866a9ac3 0xdf26a5c0ef1a95 0x17fc52a437d8066))))) (q (q (q (q (w 0x274e0f789d29acb 0x2d2664c8b490d9d 0x21440fe81eb0f91 0x7a40fb87c69acf) (w 0x34720f4cd6703e2 0x15b44bc41f783f2 0x359e22488e69a3b 0x35a61a3834b0b69)) (q (w 0x8d214bc2971101 0xd2c2c64d6b80b2 0xa0452a4d6d868a 0x540068c4c9adf) (w 0x18a43108b1a989b 0x35762758d5c8c53 0xbba6b8c1e905b1 0x19cc2384d738f4e))) (q (q (w 0x73e14581ce88e3 0xb62145c40b1a55 0x1a8c6674d2b85f2 0x127e351849e999f) (w 0x338266cc6a519b1 0x1a744e94ce18d4a 0x1e3e2bc878e93a7 0x304a52fc5e114bd)) (q (w 0x178447d4c138bca 0x11d634d847491f7 0x34520bcc2fb02f1 0x1045974d1580d6) (w 0x2a863778aa0965f 0x2862032c5eb00c9 0x17445754a19895a 0xa5e17d829695d7)))) (q (q (q (w 0x33d20a1c2250285 0xd2c5444185830a 0x1c3617d870c9513 0x2d62216c41d0859) (w 0x2f3c3ce4b598076 0x1e3e34d878e8f3b 0x1c3250cc5eb1431 0x277c177470d8d3e)) (q (w 0xbba0b7c16f02da 0x59e0b38b570ce2 0x228a4d2c9a50fa5 0x14a645888af0a52) (w 0x277e006801716f5 0x355a3dcc7b91489 0x1adc5c54b7b827a 0x18642c64cf5913e))) (w 0x10401f85b89aaf 0x174c2e688de9aeb 0x1aef 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,128657491853445),(9,65893098789592479042961548),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(17,1967621538213660038748085652979725),(43,1582208708279354790900325788229636),(45,653663775507530689626870317060),(46,9740205143287027277828),(47,9740205152083120300036),(50,69823436044571310682349701),(52,7969898764533234868369),(55,756688309946753156),(56,900803498022609028),(57,900812294115631236),(72,14942214005766452543494),(79,71939609662749817773015190),(80,77380661308242536896708760),(81,95668115996806),(95,105015240040582),(97,8560230603689764896913),(106,14362566807),(122,87045795197454755408551952),(123,6494033124651220770869),(134,10256777031044749778962),(139,86871620378770),(140,117658348617879),(141,65289890294399977332555912),(161,990908476992716841),(162,75566055071195379098968221),(171,39216708723984610932953954258514305074),(172,14831755317),(176,3726625148994528288776),(179,69823149383711),(183,69823149367323),(188,9002826357370692771973),(191,1026943871617933408),(193,122610177499282),(194,60453338465722317271195801),(202,436900845800628241),(205,127008962420909),(207,1013405584475791494),(211,1153061699789250623),(215,1044961020786090148),(222,1062944630822379665),(224,549494685379813411),(226,63170211452542002473017369),(230,2550341651),(231,11476992167),(232,117110337872050),(244,99516876472360),(249,70124486732196270763475077),(251,1031423831544315944),(253,8560320698775009304709),(259,1026919682362613907),(269,10847144907794660253730),(272,95668787273890),(273,126455515504802),(293,454896001111892003),(294,184661330094096389),(297,14610172621787475607558),(299,1112518865702125732),(301,125906229469350),(303,27490341003283),(304,860218),(318,633902075020948267349203140680),(325,125357748953229),(328,77380661366798129219289256),(331,1026920232185438308),(334,69825498636347),(335,97318121750662),(342,1153052360249286801),(349,14647012061241271173124),(350,29139474259987),(355,549493036313698323),(358,75566940623005555088785588),(364,12349513892),(365,1031425481885761709),(369,69823915520289693616095396),(397,69822948040727),(417,3286111874179291240596150509764612),(422,887298196832829572),(423,109412279795844),(424,950348591616016516),(425,1022406185653944452),(428,2150185509078721673959301611405318),(430,7342272559683012468761),(434,11953868503918762827780),(435,11953940561512800755716),(438,252565762539074205341745987588),(445,1026937276964864197),(446,954875284611965069),(447,1026932878649892996),(448,1026937276964839561),(451,179226167279687),(452,179227241021511),(453,179227241136199),(455,14362935495),(456,15436677319),(457,15436792007),(472,74357535088955371766227094),(473,74357129229057803381031049),(478,95668317429894),(491,1346637318593495086),(492,71335072974976157388144792),(493,14942340130748496445506),(494,56629009915926),(495,923326993851793540),(498,12148088869),(499,73753072170139758412529829),(500,986377388634980484),(501,1058434982672908420),(503,128657491853447),(506,53332622811168),(508,468429892825489444),(513,1153052362061488304),(515,73752887684684622807498884),(519,6346400623618463760516),(521,71334740861516989100040349),(522,127558718234797),(527,9261373532570748764310),(528,31435871780660140518457367),(529,69823436044574059461075006),(530,3726467505962992566307),(534,18445188629502782599727253331441336326),(536,1513254010118275088),(537,1513262256791060496),(541,47832916869145),(546,1008921229187940496),(554,14647120165776485146642),(561,486447590608248900),(568,445906946349367316),(570,8560320693827207323812),(573,120960776315076),(577,382835107532316680),(588,999917878962077846),(591,1153061708111863998),(612,4501428942933745917978),(614,9076793500193768792262),(623,572010485097168925),(631,53332488216599),(640,123160135106716),(641,995415378645057565),(642,125356405981243),(650,12913153249393756520478),(651,12913288357932669026334),(652,12913288357382577635358),(660,6124778454614916268090),(663,1008928926708973726),(664,1144037465621479582),(665,1144037465621446814),(666,1144036915530088606),(682,414377898519330841),(696,549493036313624595),(697,549500184615862322),(720,8707903660212067082409),(723,1062977070777794724),(737,1071984270166769830),(739,8781690628810659405990),(766,8449424031860602978450),(770,15369437365),(788,8744788135111843749940),(792,572024230066503727),(794,1648378493627318318),(795,1648386740300103726),(796,3984965149814021595204),(803,77380661420849021597499567),(804,1153061709118496943),(805,1144045712696983726),(807,1108014716520554662),(814,1582206226354241226135316910358532),(857,4460688068078809726915169061851819083729092626),(864,1044961020786155693),(883,1153061708313116862),(884,463918596079820825),(890,14351864145614343290884),(891,14352044320389790793794),(892,14499438098204019703812),(893,47832111562777),(894,1825580282690812405835944039596036),(895,14794586003383372529668),(896,14794766178158820032578),(897,14610172612439680614406),(898,9408852908467060736134),(899,15089787958356128956422),(900,193140408490553001469529890820),(902,65289853472984818926297241),(903,3350793),(904,3219725),(905,14351918195407746891782),(906,14462598659850004201478),(907,14757800630218742456338),(908,14794640053176776130566),(909,15052948535398095282194),(910,3763523139640452431888),(911,10219793473103403728900),(912,3219733),(913,3252501),(916,3252503),(918,3350807),(919,74357498236005667501834405),(920,3219739),(921,140749837803680),(922,499956736397221924),(923,3350811),(924,237708063293524588113074192390),(925,14609969941660221767696),(927,3318049),(928,572024226845114394),(930,3252517),(931,3285285),(932,163423802697231364241838096388),(933,3350821),(934,10883876259756947587076),(935,3252519),(937,3219755),(938,572024230268117079),(940,3350827),(943,468418894219214865),(945,5192928283521803164900276073545769),(946,3219773),(950,3350845),(954,25088088728324772628398084),(956,3252549),(957,3285317),(960,3252551),(961,3285319),(962,2679079),(964,32947139744651717431099458),(965,59380138156052),(966,14610298737421724516418),(967,1031441426414936227),(968,3187039),(969,15053020595190753755202),(973,3318097),(974,172881056634402425068398018199786461724678),(975,3219821),(976,14499618272979467206722),(977,124809067012292),(978,8560320693277451428004),(979,1769950940862922756),(980,3285359),(984,3318111),(985,89070240825423),(986,262469585527588075253608267780),(987,9445881507354093740233),(988,572017631654559769),(989,73752924578172769622466694),(990,184665178854596613),(991,900808995714924616),(992,138003206545613),(995,94568872820868),(996,756693807639068712),(999,1144003375592931454),(1000,1026909785281298532),(1001,729668911339962396),(1005,1035916984536039526),(1009,38387305919409498479984711),(1013,1182071540368334500109677942478795286432129030),(1014,963859390498111574),(1016,15436439719),(1017,454892702778163205),(1020,954852191243370580),(1022,212947450041573385342862540804),(1026,1031445275377049801),(1039,729666712316706840),(1042,55617081528211117194313815),(1054,810737003167514676),(1056,9445881521099733590183),(1057,1053962173263609884),(1068,73752592523240602730545284),(1071,855785096082595993),(1081,1053962173800874068),(1084,53332622417941),(1093,4161183766),(1096,1582191372283101476581165808877572),(1104,1744450649112204177523799582883844),(1107,125906229543085),(1115,120960574849203),(1116,138003206545604),(1117,8707894651364685938852),(1119,69218973125745250625945734),(1121,1416263395516071695166875080784786096824303620),(1123,1099008615502201037),(1125,8449599696438547857609),(1127,7416383839136856023180),(1129,67103352950441143751065734),(1131,990887036314665093),(1139,463922444504809545),(1141,12064467880474358890500),(1143,1031445275444158665),(1145,756693258285949060),(1147,382835108740366361),(1149,1099005318040756393),(1165,15369412777),(1166,51682885484566),(1167,47834259308569),(1168,6644285478),(1169,495453140528119849),(1170,8412616068120403681338),(1171,1098999269854716083),(1172,9408879919618524758074),(1173,15089733908562725355524),(1174,2150158270771006118228631549427716),(1175,77077212341178725563400278),(1176,14647012050793696116740),(1177,193138594917351635189179219972),(1178,1026915284316102803),(1179,1153025970359632041),(1180,4381532852081638356040505637715991),(1181,8707917141872414662796),(1182,866596112242180292797012377630),(1183,1044961022799421613),(1184,73753035317157062154821652),(1185,12148121769),(1186,56629009989673),(1187,123706736386182),(1188,140750240456864),(1189,77380661123572959190163590),(1190,129208120172745),(1191,1153052361323290800),(1192,53332622442525),(1193,9445543710440515960984),(1194,8671001134076987064454),(1195,14832058476),(1196,495453140527923222),(1197,47834460299284),(1198,126457260343401),(1199,1098999269854716051),(1200,9076798002144061595846),(1201,124809335472341),(1202,463918593730748441),(1203,495453140528414761),(1204,75566055071195379099230367),(1205,1099004218328064201),(1206,122604070322286),(1207,572010485164728352),(1208,134152768102547),(1209,9076770979996407218326),(1210,9003024536647971258525),(1211,1098997070630109253),(1212,2150158270771006118235229424582662),(1213,69827176415291),(1214,1153052362061512873),(1215,7859218300090709098632),(1216,1049448671051579432),(1217,1049449226176331828),(1218,89070240825402),(1219,959364587500781715),(1220,954858789118541908),(1221,9003033546046450606276),(1222,56631627382820),(1223,1026920232185536612),(1224,436895897662758932),(1225,69218419556783805007446152),(1226,815246651652620424),(1227,27204003916433218269806615),(1228,982954919004746136508650536964),(1229,47834460618772),(1230,1153022671019311249),(1231,574473094970082794893888233608),(1232,1098999270056067285),(1233,125906430894243),(1234,604170356437450395884398346268),(1235,436895896656183316),(1236,4161183782),(1237,255045572327589054522597621764),(1238,574469467638996418572978274436),(1239,3557064724),(1240,8560320698775009566884),(1241,8560118012050081652872),(1242,119687235224564391571881990),(1243,8523368657784919367830),(1244,1098977826827509923),(1245,9003074085041173471428),(1246,1031425481348817032),(1247,8560118009301034098824),(1248,140200551514246),(1249,67077457846357),(1250,1148547663124029610),(1251,7859218286896569565320),(1252,1022374296796299300),(1253,70125667490469417988964485),(1254,77380661308241986201305238),(1255,9445881521098324631742),(1256,138003475005653),(1257,1062977070777671843),(1258,8523395679382683590806),(1259,8707908163813708046537),(1260,207996898847158477818741964804),(1261,8523309078),(1262,9445881511201578803369),(1263,5071211541165355067697819817230470),(1264,468414498119122961),(1265,51682885672982),(1266,139653010940059),(1267,499958389490360388),(1268,70126220906306276448059542),(1269,1744450644276205706123557501714436),(1270,59380540940324),(1271,633902378359527612239668691078),(1272,11879563398),(1273,9445881511203122495678),(1274,1099007517265797316),(1275,1153022671019286673),(1276,1153061708850094270),(1277,4949492321115697447297210518143141),(1278,73752924596188818204934349),(1279,2150175607069896720337866078683142),(1280,13958232696298328957006146992294903812),(1281,311984466277949301900057903110),(1282,463910896545333256),(1283,463926290177925156),(1284,409607),(1285,1040457422434017446),(1286,468430988847120392),(1287,1148547662922703024),(1288,328785314464317460),(1289,14631002263),(1290,15704875175),(1291,109407715909654),(1292,8523364146487770816665),(1293,9445795929614049476777),(1294,104465953980465),(1295,73753182900152593737392292),(1296,8117549265122504188050),(1297,328785314934104084),(1298,77380624464303882124443856),(1299,3578997135614385790996),(1300,454914145604149268),(1301,3837377677627759034388),(1302,3726679198787327729689),(1303,3579096243393221804052),(1304,50583374045252),(1305,3579051196402905620505),(1306,1099008066954502308),(1307,720662812335161484),(1308,50583374045204),(1309,60480052568134),(1310,1153051260939010159),(1311,436899746758762521),(1312,97318390186118),(1313,463926292795432998),(1314,47832916967449),(1315,9076766473646993752159),(1316,414377898519330836),(1317,95668115996730),(1318,55528894308372),(1319,193138595101796555179694358532),(1320,67626139820052),(1321,53332018872340),(1322,33551602663466231138893870),(1323,51682885648409),(1324,454910297112125460),(1325,454911396825079828),(1326,51682885484569),(1327,1040457422299799725),(1328,76774648763836190732468350),(1329,17046683701),(1330,17047126142),(1331,3837359656632314044433),(1332,1098999269787607241),(1333,9113790571682373214404),(1334,3557081110),(1335,12148088996),(1336,73752740128746430969446552),(1337,3837377660033761067016),(1338,1148545463832297670),(1339,13745237680136),(1340,70125113957525223174881433),(1341,88517196349520),(1342,53331682893845),(1343,8523595838),(1344,7248511027),(1345,53332421566534),(1346,134705677983913),(1347,609131789255712062669834403893),(1348,250093812170447533423001124868),(1349,95668115996725),(1350,140203236565190),(1351,31435797966661147397750805),(1352,47834460635158),(1353,67626139820100),(1354,9002984002601856082053),(1355,11274723368),(1356,109962438172777),(1357,1148541614869979270),(1358,140749300826175),(1359,633895425966095133300089233584),(1360,140200081883270),(1361,105010273075241),(1362,9445881484811152105606),(1363,131406605836410),(1364,130300315967573),(1365,8560284664479895593158),(1366,8449577170191320948775),(1367,131404458352762),(1368,69826371108955),(1369,51682885672985),(1370,1062975419295539364),(1371,9076798002144061104275),(1372,3837377677628765667349),(1373,4501496501875354673202),(1374,8523710556),(1375,3726656680788922507284),(1376,486445941139071012),(1377,75566645439072129009426595),(1378,8560262142083443769353),(1379,1153018272972800153),(1380,1148547113166889158),(1381,9445804951657180954797),(1382,9445881512850846253229),(1383,15905800284),(1384,117658213859381),(1385,140750240481313),(1386,9445881510651823202480),(1387,15033172021),(1388,3984965149813551693844),(1389,8781695141208057897161),(1390,75566940623006105717063858),(1391,454892702174224403),(1392,123707407573152),(1393,10469416988),(1394,1278005),(1395,29319919527919614859747397),(1396,1409077),(1397,60480052568105),(1398,56629010014249),(1399,3837377677628564643910),(1400,1062946280693661733),(1401,117110337872019),(1402,17047216273),(1403,1105973),(1404,1044961020786090153),(1405,193132549993065123368197554182),(1406,604184865318429938479321612420),(1407,414377899861377029),(1408,8191322758108935512214),(1409,3615787041520936583203),(1410,193138594917351632440735694852),(1411,14610226646838981910546),(1412,633902378359595103555808542745),(1413,1108014716453175462),(1414,128657491853370),(1415,314460346467205027742626217988),(1416,609131789255712101704511185042),(1417,128657491853484),(1418,999917878961684551),(1419,1098979476296278179),(1420,4058752127208035762198),(1421,1053962173263806516),(1422,50583239565331),(1423,3837107435809445978117),(1424,1582191371074175674986433171587076),(1425,436871705521192977),(1426,2576128492272046993798200480104454),(1427,8191327264451435749417),(1428,9003002018649968648388),(1429,463926291855884326),(1430,56631627399209),(1431,3763460089245669244944),(1432,2576128492272047016320048250077190),(1433,463926292661215268),(1434,572010484828979259),(1435,436895898602283033),(1436,3837377677628564643848),(1437,262470492148165809933201719312),(1438,1677885447),(1439,436896998315237401),(1440,9003074084491283243209),(1441,53332421550100),(1442,1053962173263708200),(1443,101167217877125),(1444,609136625549358389139276808251),(1445,51682885673030),(1446,302088805383567908729929359381),(1447,69825498406943),(1448,8523374642),(1449,8523825231),(1450,1926992330709070757955680631570436),(1451,69827175915551),(1452,1724197950976484900374946167070729),(1453,117110136520868),(1454,1026919674979622949),(1455,427859558866821140),(1456,116560312827963),(1457,14462679751585358856222),(1458,797194311400996900),(1459,118761550749765),(1460,105784551419031454325391380),(1461,1026941124987101316),(1462,134152566751269),(1463,7248568412),(1464,973052910733325468065098907668),(1465,3837233542096906035205),(1466,490942942623146004),(1467,6510207008),(1468,50583642480708),(1469,6309484598225279606834),(1470,240188176051341563911030865924),(1471,101553347930352102320373776),(1472,436899747496984607),(1473,2147688455),(1474,468430990793293859),(1475,116004986986516),(1476,572010485097603104),(1477,8187830331),(1478,3837251552646923583513),(1479,56629010063401),(1480,1008905833407086688),(1481,468400752277372933),(1482,436899746758762513),(1483,283744370790965268),(1484,486445941138989091),(1485,752161617890566214),(1486,14462819353826145992710),(1487,53332622417945),(1488,9445746397716005068960),(1489,184663529318678545),(1490,9445746397716005101728),(1491,32438948716566),(1492,436896994557108244),(1493,71635348849802178288959628),(1494,468400752277348360),(1495,3837377657284981891077),(1496,59379802611732),(1497,9003074083389556687011),(1498,98531291685284252786163750),(1499,247607957051727731906119254020),(1500,193138595692164431928665178116),(1501,9408938480160462266546),(1502,564532698138107373520033136656),(1503,3984965149812410720297),(1504,486445941139406916),(1505,9003074084491283210404),(1506,6571748327399428433339004699746324),(1507,110621361574202984026677284),(1508,6174711875),(1509,31433584114150981452881941),(1510,31433916169056207356764181),(1511,6510313551),(1512,3837283095438648746009),(1513,193138595286318047908881178633),(1514,3837251568591855493145),(1515,53328394526728),(1516,628911625031406149845175746576),(1517,9408947490659057287334),(1518,220690126978818056),(1519,4686022466315714117658),(1520,69827176546363),(1521,119687567288492211101597762),(1522,990887036516016261),(1523,1112523262876360900),(1524,91882199420667274262085640),(1525,222104637521936),(1526,14499438100403311394820),(1527,31434395815928970195705864),(1528,3837377677625946963973),(1529,98966247530520),(1530,118780098020886115820675078),(1531,973046562987099060803037364230),(1532,148379895306585960579731324446134734209028),(1533,779210705458602037),(1534,47833453846550),(1535,9445881511203122495656),(1536,130857454854279),(1537,53332622876704),(1538,99517815881786),(1539,1153061708850094302),(1540,95668787273893),(1541,463918595274252313),(1542,3959676953),(1543,4990007617582793113798049062600742),(1544,3837386685926659637270),(1545,9003051565391419908265),(1546,391840657452507144),(1547,463922444504735766),(1548,3959808041),(1549,7969952817076222853253),(1550,2555846082063747991168796903096350),(1551,9445804952208480247977),(1552,414379000178384921),(1553,3800452665382795550758),(1554,53332622319625),(1555,1153061709118496927),(1556,8523427204579470934178),(1557,16577372313),(1558,134152566546579),(1559,66498447125093785481117828),(1560,17046929534),(1561,9445881518899301408958),(1562,74357719596934553291792550),(1563,70125113957525223174865049),(1564,283744370790965256),(1565,970583378695953346030236467206),(1566,140204511772847),(1567,10404391531424638001170),(1568,1108004270019068039),(1569,12081004603),(1570,53331682893849),(1571,7859263336088862007430),(1572,1825629815405912092242252031639556),(1573,633902378359595186578265948374),(1574,1053962173263970376),(1575,77380034150473625203245217),(1576,8523726942),(1577,3837359656632179630088),(1578,436900845800652817),(1579,1112518865903722660),(1580,1144042962843959422),(1581,1031443076219551945),(1582,134152566636691),(1583,990910679573217461),(1584,140204578537530),(1585,3837359656632313913361),(1586,1031449123533430937),(1587,8707908163813036957892),(1588,56628405936150),(1589,119988322805682997972582406),(1590,1148544913740734662),(1591,1058463022769938569),(1592,15906611322),(1593,9003069581441411858596),(1594,9445881513402145833161),(1595,13540261456164526620678),(1596,184665178586136593),(1597,436871705521209361),(1598,69827176415279),(1599,140203504943294),(1600,9003002016999425876132),(1601,1099004215307944099),(1602,53332018757652),(1603,3984965149813551734804),(1604,74357424408490929508909206),(1605,1031445275242553477),(1606,140204243116207),(1607,12349513765),(1608,50583239335955),(1609,3837377677625947004933),(1610,414377900465627161),(1611,3984965149811403948052),(1612,8523309094),(1613,9002979499001893167261),(1614,117110136479907),(1615,47832916992025),(1616,69825498636350),(1617,1026937274548166740),(1618,120956816334988),(1619,8412670144302153113621),(1620,77379812740001847326613649),(1621,1148544913002537128),(1622,8560320691627646886052),(1623,69825901060137),(1624,6678527571592448106537),(1625,1053968771273293926),(1626,14362001461),(1627,8634058123378244501636),(1628,1053968221517553861),(1629,1144045712696983723),(1630,15435874357),(1631,125357748199465),(1632,1153052362329686097),(1633,15301640245),(1634,14227767349),(1635,1053965472738410592),(1636,1053962173935091798),(1637,77379554490086765215948960),(1638,604185469892033728732838142116),(1639,1148547113099509926),(1640,1148545463832068262),(1641,1053967671761666148),(1642,534855083523274103454310801542),(1643,1053962173263577112),(1644,1153061708313092311),(1645,941309501624582152),(1646,95668317397126),(1647,8707894651364685750405),(1648,1148548761561784510),(1649,1031443076219551877),(1650,71032841529075849917472932),(1651,941309501624598596),(1652,121502545199136),(1653,140204578537635),(1654,98531291680774055216578568),(1655,10200981528),(1656,499958389288804420),(1657,314473646127153998485709750338),(1658,1040451),(1659,454914145604149284),(1660,572010484829167686),(1661,8523726910),(1662,860275500295274636),(1663,6308945927),(1664,7379400247656378327068),(1665,314473646016451012196487979058),(1666,117656267792451),(1667,31435650401695414199025681),(1668,47833453600787),(1669,53332622581777),(1670,269896318663066720822047588356),(1671,8449581680390435315910),(1672,3837283095438514528273),(1673,8560262138234951311496),(1674,972888033719558289),(1675,972878684850667655),(1676,17046683677),(1677,73752887684684622807498917),(1678,17115818627134337308061783499775016966),(1679,4685936917165657014311),(1680,314468205850267247214774861862),(1681,1026930677746671685),(1682,3837377684775725506565),(1683,69825498669118),(1684,123153825923110),(1685,12148048025),(1686,507911),(1687,463926292795433001),(1688,8486533697737938059366),(1689,1098977826827509893),(1690,896273507364388902),(1691,918828892655034500),(1692,69823149514799),(1693,10256772556582583205911),(1694,887303694256808068),(1695,604183655912936430039031283893),(1696,10847144907794660253733),(1697,99517413531801),(1698,1098979476296204435),(1699,14462706768784740909078),(1700,1460496911638618596537382763282436),(1701,382828510462550021),(1702,540388671385284996306840201641253796888580),(1703,3579091706258489786385),(1704,4058752127208773902383),(1705,240188176051472172698740924436),(1706,815249950388797572),(1707,468429893161033796),(1708,193138595286295528811232698377),(1709,72242025639115965536231564),(1710,67076987985997),(1711,67077390770268),(1712,328789163828871193),(1713,9445777926760881848493),(1714,33551455076002842580369454),(1715,463922444504834121),(1716,60480119693379),(1717,3837251556495415623705),(1718,59380608049219),(1719,33551602663466231138893863),(1720,101167217655848),(1721,14499438113597450928132),(1722,57181517660167),(1723,125357748199527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440622,get4 s2440622 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440622 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101e0368061080d 0xd3202bc05100ad 0x15dc6394d79806a 0x35ee145816498e7) (w 0x16da6bec44f091d 0x2ff45224d7f8d96 0x3606145847a97fb 0x24e635b893913b5)) (q (w 0x1c6a5fec10717f9 0x16726c1c13f0e6e 0x1e542194d858c46 0x13f424044338e26) (w 0x362615f8a449b0f 0x1e926c5c69318bd 0xf0405e806f005a 0x2972016c36f078e))) (q (q (w 0x85c52743c78a1e 0x363617682ef0432 0x2d4c3d08b6319e5 0x26ce03689b296c7) (w 0x363e0078007103d 0x2de26c8c5f30cd1 0xe3444a4b7989c2 0x17cc4d94d939136)) (q (w 0x27ec2cf49b385f6 0xdf6205837c93f7 0x11ca6cac1d31319 0x17641ad8c870d86) (w 0x365e33e82e0990f 0x2a242c88bf90b19 0x160c3624bf996f2 0x3126ccc4690cf2)))) (q (q (q (w 0x1aac5a94d9b80d6 0x3676544859096a7 0x2aca212c2510849 0x1ffc4bc4d9f8a0e) (w 0x1abc33c4da19182 0x366e14f8d9a9b47 0x10646d2cb4b11d1 0x1a3c4e68c889b4f)) (q (w 0x67a4e6c5210d0a 0x13ec373855f0c86 0x1144e6419f8872 0x1484373819f0c7e) (w 0x23a46d0419f8dda 0x2e5e0b48b969913 0x277a6d0c41b1b4d 0x112c23649df802a))) (q (q (w 0x277e1f789de9b53 0x51e131814702c5 0x18f44ef84fb1749 0x12e42ae4ba58dc2) (w 0x14846654ba19742 0x1eda665c6ed087a 0xd5c21946ed8dda 0x1b923dbc39f0742)) (q (w 0xec41c84dab8a56 0x110450d43b18942 0x36be075895a9b5b 0x226a6d8c3891521) (w 0x163a6d9c9150d3a 0x354c2394db596de 0x13cc1f74d5389c6 0x12844004db789f6))))) (q (q (q (q (w 0x36e6340867b0092 0x28a0a2c52b0289 0x2662295c93b00ee 0x131428b41e183c2) (w 0x32e228bc4910926 0x13d466349998a4e 0x1a242404dbb89fa 0x361665c8d849b7b)) (q (w 0x19aa6dfcaf303d1 0x364c4464dc18c46 0x107463b86369b87 0x25d634f897498ef) (w 0x108a6e2c4570946 0x30e2211c457094a 0x174c2dc4c3982d2 0x12c409d4dc7870a))) (q (q (w 0x116c22c81489b93 0x2b7635c8adc9b97 0x1f426e6c4cb0901 0xd426e7c7db0b9a) (w 0xc469b4dd183de 0x34de0af81651b96 0x37426e9c4af08f9 0x26344414dd18406)) (q (w 0x18fc2e44dd59102 0x345e0228d169baf 0x375a08dc11b026d 0x17a453a4dd98d46) (w 0x334065867894eb 0x49c095801d01fa 0x358e2f78d628197 0x123c246810b165d)))) (q (q (q (w 0xf841f6862a8217 0x2f6e3518bda8c57 0x124a6edc52518fd 0x11043344ddd8a1e) (w 0x357e3568d5e9bbf 0x124a4dcc2c91371 0x41c5fe8b19034e 0xbc41418bd2834f)) (q (w 0x2ff610983dd15d6 0x2bfa6b5c5d71ad5 0x30344484aff81de 0x2fdc3bf4891857e) (w 0x5d4597838900a6 0x291410682130422 0x11242488ab305e2 0x34342c84bf7820e))) (q (q (w 0xe2424886730b1e 0x83410986f90efe 0x293406f80ed05e2 0x343608385db03ba) (w 0x4aa24ac495071d 0x305a02ac055032e 0x1ac433c4c178a0e 0x2f8635b8be09bc3)) (q (w 0x350249cc3171271 0xc2c41b4227844e 0x191a6f1cae51a83 0xda465b46478d72) (w 0x1a5c4ef4cb786e2 0x29ae33d8a6a9bcb 0xbc417681710219 0x1ed41ac8d56821b)))))) (q (q (q (q (q (w 0x1112227c451089e 0x1441d04de78802 0x25e438a84290df2 0x44424e4de994ce) (w 0x13540c14deb88be 0x287e2ba8a1e8307 0x37a256ec6a315b9 0x248417882830212)) (q (w 0x144433a856f0ada 0x308c6e38a830b76 0x308e2ef8213070a 0x198a6f4c2130e39) (w 0x2fe26f6c5e70c76 0x8da6f7cd5d06b6 0x65c02985470162 0x1e640928b7e9be3))) (q (q (w 0x82c49689311686 0x37c46488231046e 0x2d0c51c8c1c8417 0x30762a08547024a) (w 0x1d940e482c5061d 0x10c43cc87971262 0x9cc13a8233183a 0x37c4648808b0416)) (q (w 0x63c5bf408b89c6 0x1d6c3b087130f36 0x151c0c78c1c8393 0x1c4c0928b808417) (w 0x10c459d87951686 0x72414d82370416 0x160c2c58df10116 0x138c2ed8c9117f2)))) (q (q (q (w 0x82e2f684148117 0x16142c582c717f1 0xe140d342738d62 0x188c00641a78ba6) (w 0x1ae465942c58c3a 0xf5c12742c78d76 0xf5a20ac20d07af 0x83418386cf0c06)) (q (w 0xc5c15f86ab1932 0x7f40f587da87af 0x1dc5d581bc8f33 0xb823cdca410146) (w 0xc2c4584b7f8f32 0x307639a8a549757 0x24b26f9c1f11105 0x1e644414df59abe))) (q (q (w 0x37e60f588829bef 0x24426fdc3631261 0x139451f4dfd8de6 0x37fe69882d8947f) (w 0x22c2700c2ab1105 0x380419b4e038d62 0xb644b88d309c0b 0x34c61678db3122a)) (q (w 0x37de5798df705b1 0x2642703c6a50dc5 0x251c48884e5157e 0x20340eb8b2104e2) (w 0x324c0c588f5119a 0xa6a4a3c0eb0bb6 0x2cdc3ba82770392 0xa6419c8dfd09ca))))) (q (q (q (q (w 0x251c515823106c2 0x2e8c0938a23160a 0x23d4466880b01d6 0x176c6498e050316) (w 0x7266fb890310d2 0x9cc0458df1161d 0x1ac46f789c31aba 0x138c6af88b11922)) (q (w 0x72442681b11222 0x233440585db1926 0x240c70282cf11ea 0xb62045c8691bee) (w 0x21320e4cc2d0f32 0x20bc0d482739756 0xb646f98e050116 0x146418e86308117))) (q (q (w 0x1ddc3c887130dee 0x41401083f306ce 0x150c51f839b0156 0x49c4c88b4314a2) (w 0xd9e27280eb025a 0x37fa045c08b1a61 0xb3c48a8db3185a 0x139621785468737)) (q (w 0x72641781c91105 0x29fc367850b1839 0x176c4e186190c2e 0x350c44146318d56) (w 0x34ac0e9863110d2 0x20bc1cd8311119a 0x72434f89030116 0xe6e4a188828393)))) (q (q (q (w 0x20340e48aa11231 0x7266fe808b065e 0x20bc0d48e010681 0x37d20e4c2730392) (w 0x23d4466880b041a 0xcbe188867705da 0x18c63678d5f1add 0x1ac36b83b10489)) (q (w 0x1a944e0829f13ee 0x21a43188919064a 0x238407f8209065e 0xd6c1b182ef05da) (w 0x111c33b844b06c2 0x28e423684731216 0x380c18888cd101a 0xef4550432f9922))) (q (q (w 0x1f0a36bc80d0646 0xa0431a86790f4e 0x2af43678d5f0b06 0x233440586d71232) (w 0xcbc0778e030622 0xafc45846d788d6 0x2ae436b82ed0eeb 0xc4419782d903a6)) (q (w 0x7245d5884d0116 0x6c457088828117 0x213404584e31222 0xe6c434408b9756) (w 0x240a045c08b0bb6 0x1c72045c08b1bee 0x22c69841c984ea 0x332c54d86ec8117))))))) (q (q (q (q (q (q (w 0x28625180a0865f 0xe6e082818d024d 0x24720c8c19118f1 0x4140938b9702d6) (w 0x14844e686e482d7 0x22c236bc6a50de2 0x1ec45b446ed862e 0x18d43e187cb17ea)) (q (w 0x50c26c8abd0bf2 0x21340d88dc51206 0x29fc367820d0616 0x202c6068c191932) (w 0x21a417c882f119a 0x1214045853705ee 0x1eda3bbc8b11c06 0x1b5c4e080a51bd2))) (q (q (w 0x306417782ed01fe 0x28402c8903181a 0xcbc1c888e112ba 0x203440587771232) (w 0x21a417c882f11ea 0x1bcc045853705ee 0x1dde45882bf090a 0x240c42680eb0251)) (q (w 0xb1c0508059033e 0x273c1c888e101fe 0xc5c48c832f0dae 0x203445887770622) (w 0xbdc43482f9105e 0x2af2050c6f30116 0xcbe26c819f8c2a 0x1b5e18887751489)))) (q (q (q (w 0x13cc27d8ddb1965 0x6c419e870513e2 0x242c36b86f3101a 0x22c17c882f0142) (w 0x2cbc3d785168daf 0x1b5c42645178e32 0x242c08388690322 0xbdc17c882f0142)) (q (w 0x39c44846d78116 0x4ac094873901ba 0xc5436b851700b2 0x23344058d890626) (w 0x14dc17b886911ea 0x20bc050890b020e 0x22c448c808b05f2 0x145c4ed88b08a2f))) (q (q (w 0x20bc050890b020e 0x1b12050c08b05f2 0x185426c85179c06 0x1c1630a85168daf) (w 0x1a7c5ad814716fd 0xb5461e879a828f 0x220c64e81470d16 0x116440682c7028a)) (q (w 0xe8a0a2c08b1966 0x14c53f84631662 0xc5c48a88e112ba 0xde41b88c19161e) (w 0xb243ed88b10036 0x23d4466880b0596 0x28448882f710d2 0xd5404582f9105e))))) (q (q (q (q (w 0x51c2cd862a8eeb 0x51448c877516b6 0x213434f84590902 0x1c1427184e91206) (w 0x1b5c30a80a11222 0x381c48541459966 0x29463d89c1020e 0x22c46068c1912f2)) (q (w 0x23d4466880d1016 0x28448882f710d2 0x51e04582f9105e 0x306418b86350d9d) (w 0x51c48c88b10d56 0x139c26e83db0f96 0x17dc30586090e0a 0x21a447a88cd028a))) (q (q (w 0x22c050891105ee 0x58c0ce8dca828b 0x213434f8165118e 0x244427184e91206) (w 0x145c208840d0142 0x199a0a2c615028a 0x1ec155826b1976 0x51e1f184271106)) (q (w 0x2524135828d1275 0xf8c0a2807b0556 0x62c441841184e6 0x145e05089110a8e) (w 0x326c24083750be9 0x138c481869f08ae 0x22c17b851709b2 0x166e13980a11222)))) (q (q (q (w 0x138c481869f14e1 0x100421b83ff0a2e 0x242c0a3859b144a 0xbe405089110a1e) (w 0x9cc1f181450116 0x2b4c2a241479232 0x29fa200c4270cbe 0x51e48c81470dda)) (q (w 0x199c200c5070801 0xcac14786e70806 0xaac208893b04d6 0x9cc0a3888300f6) (w 0x22c050891107c6 0x37e412c4147828a 0x674481894916b6 0x14bc5598613013a))) (q (q (w 0x141c343868b1216 0x28463f86e31c0e 0x51404582f9105e 0x51c659863d058e) (w 0x238402683a084b3 0x109c220871d149e 0x199c052820d0b96 0x291417782ed0cc6)) (q (w 0x96418883291382 0x23344068cb30c7a 0xafc0a3814511ea 0x20bc4588c19181a) (w 0x22c17b886905f2 0xc8c295888284b3 0xb1e4068329064a 0x198c33384010dcd)))))) (q (q (q (q (q (w 0xcf41de86430803 0xfb41638e010823 0x24440a2880d04b2 0x126212cc08b0142) (w 0xb1e22283ad0776 0xcf43318667035a 0xb1c33343ad9c02 0xeb41948af50cc6)) (q (w 0x3fc48585070c5a 0x276c59a8a7f0d9e 0x244412c8919062e 0x51c0a2808b0142) (w 0x51613988b10d62 0x139c2a381970e0d 0x142c289842d14aa 0x25ea0a3c6350f9a))) (q (q (w 0x137436242598d6e 0x360c18342738d5e 0x17fc30189c30cf2 0x40428581470bf2) (w 0x276c59a82590d9e 0x303460c830b062e 0x246435588b1057e 0x28448881450dde)) (q (w 0xbe417b882f10d2 0x23d4466880b0116 0x28616589868117 0x10420a2c5ed13ad) (w 0x11f2163c6ef0556 0x226a1d6c457094e 0x1e32045c08b197a 0xbf4123441183c2)))) (q (q (q (w 0x12b409d442d80da 0x145e0d482fd00da 0x972295c0f1190d 0x26c525459b802e) (w 0x1f4a315c0990126 0xc243f3465f861a 0x1bb622c83ee8daf 0x1f4a382c1e11011)) (q (w 0x44003800f0616 0x96452547758c56 0x1a9428387779022 0x6a409947918932) (w 0x3c32f8043008a 0x197e3f38011000e 0x20244c68dd71019 0x11c5ad81d3114e))) (q (q (w 0xbe468b47998092 0x138c00c465f8cbe 0x4140c781268f63 0x2acc0838a2e8f6f) (w 0x20240f089ae8f9b 0xe434f869b0fce 0x9fc381847d0fde 0x111c33b845105e2)) (q (w 0x29c29d848f123a 0x1f3409481271312 0x1fdc01c810702d6 0x136404d80990126) (w 0x25cc35287768fb7 0x141c04d80990126 0x202e02480450932 0x202c417c4e30ff1))))) (q (q (q (q (w 0x44003800f0032 0x213637786e49017 0x262434f8a8b0fcd 0x26c04c809309c6) (w 0x143c42687ce90d3 0x262423e8447091e 0x44003800f09c6 0x136404d80990126)) (q (w 0x44003800f0032 0x26429783111002 0x644008869020e 0x363c4058007001e) (w 0x20ba441c0110cbe 0x21a426c88831342 0x44003800f0032 0x3c4e8882e9107))) (q (q (w 0x226e26c8011000e 0x44003800f0f61 0x1ec427480fc8f63 0x4ac00e86ff0e4a) (w 0x327c16082c30a76 0x1fbc01c8a4514ba 0x3c00c8801020e 0x20ba3d8c011000e)) (q (w 0x1ec4441868908fa 0x20043ed88691136 0x3c00c84d91016 0x4432f8d8f000e) (w 0x143c37787ce8f63 0x44003800f1566 0x24c43b3830e8fb7 0xe43b3c2c1057e)))) (q (q (q (w 0x84c3ef480b8fde 0x1a8c16e808b05ee 0x2c24417c68b0cf6 0x41c3ed880b05e2) (w 0x3c43f380e101de 0x143c3e78b3f1472 0x44003800f1566 0x202e417884c8fb7)) (q (w 0x1c00787db0031 0x4432f8d8f0f62 0x21361858a4a8fb7 0x21a604d80990126) (w 0x1fd42e283850115 0xbdc10288ef0b32 0xb74170891f0f32 0xd5434b84470d12))) (q (q (w 0x1c4b1847b08fa 0x1a7c02480470022 0xf741888c7e840b 0x22c16e82f70fbe) (w 0x16660248047199e 0x84c3ef89430f8d 0x22c2cc82b705e2 0x13d41f7852f199e)) (q (w 0x21a43e9820509fa 0x1c0078049008e 0x197c6c78107090a 0x1f6c4c4869f0022) (w 0x816049809b0132 0x20442ccc29d1495 0x1c0078019040a 0x24c04d80990022)))))))) (q (q (q (q (q (q (q (w 0x1e662f08808840b 0x24c23edc0ed0fe5 0x1dc4093812b003a 0xe45018321032e) (w 0x1f9a441c7ef0fee 0x816102889b95ee 0x279429884cb02bd 0x24cc54c82329163)) (q (w 0x9c09287df0786 0x11b417b81d306aa 0x324416e82e108d6 0x1fe434b8681088e) (w 0x22c43528973093a 0x26402187ef0fee 0x109c0c781970316 0x150c0c987d30a82))) (q (q (w 0x12402284990a0e 0x6432f8d8f0f62 0x231e003800f0022 0x12743fc84471929) (w 0x1c022800f12e6 0x22c2466c0490022 0x231c3f388cd0d4a 0x150c0c581930fa6)) (q (w 0x81440084990a0e 0x6404c8049008a 0x197c6c78007001e 0x2612102c7b10022) (w 0x3c35c8811053a 0x166232fc011000e 0x200404d80990126 0x1a3c0228685093a)))) (q (q (q (w 0x2aec40445998092 0x1fe445384491462 0xc243e087e70f8e 0x26141f786c5057e) (w 0x197c2cc87cf0d76 0x1a14354849d1002 0x1ec410286910d1e 0x3c00c8049008a)) (q (w 0x1f4a102c011000e 0xfbc18583691b0e 0x1c00786bb130a 0x1666347867d0022) (w 0x19dc04585b305e1 0x3774316848f186a 0x166440887550a1e 0x1a3434286a90cbe))) (q (q (w 0x1f7a2ccc107008e 0x2cbc6008c7b0bd6 0x1d542d9862d101a 0xc7c33b866f05e2) (w 0xf1c6ee848f063a 0xf1e1ca81070a1e 0x14bc1db867f1b99 0x11c3758c01186a)) (q (w 0x197e31f86a30132 0x1aa61888205101a 0x1ec64f680290b19 0x35223e0c1971a9d) (w 0xe45cb8c39003a 0x246c40448c78fde 0x26bc466c5910fce 0x238600e801f0042))))) (q (q (q (q (w 0x3b401280271199 0x231c1a188e10252 0x84c10b87df0f82 0x121424986a90b5a) (w 0x16641e387cf072a 0x1c0078019040a 0x114433984470022 0x291408382f104fe)) (q (w 0x202c3f346a98cee 0x3c3e783210612 0x141c1888011000e 0x9fc01c87190ee6) (w 0x197c102480b8fee 0x16341fe87b48cbf 0xd541b7880913ce 0x18b4375867b0902))) (q (q (w 0x111c3fb80391632 0x12023dac4d90ce6 0x1ed46e7869b06de 0x136432f808b042e) (w 0x4ac00e80ab0a8e 0x121c4058197024e 0xc4435485070a22 0x111c33b8a4505e2)) (q (w 0xf1c3e78107090a 0x3c00c82050b32 0x1f9a243c011000e 0x1f7c17882b904b6) (w 0x3c2ea8dcf0b5a 0x16a40238011000e 0x95c32c89b08b5b 0x1b9c5e981f70d0e)))) (q (q (q (w 0x18b414187e70dd6 0x1fdc17889590572 0x1c00787cf0fde 0x95e1b783110022) (w 0x120430e84370dd9 0x2ac2a384d907b2 0x17c438483c5032e 0x16c410987df11c2)) (q (w 0x1a6c1b7825704fe 0xe5402480430fee 0x123c28885070b32 0xf1c243891f0b5a) (w 0x12dc003800f0032 0x41c10284850976 0x1baa12bc0111b1e 0x36f21ecc6e50caa))) (q (q (w 0x10c1e283d90cf6 0x1af42c643d98092 0x13642f983d906aa 0x19e40cb80ab0a8e) (w 0x1fdc13f82e50e12 0x1f7c2b38311072a 0x151c0a880ca87b3 0x5460558725024e)) (q (w 0xb0c15f82831105 0xf6417889590582 0x2ff42b387df11c2 0x1fdc2d682571012) (w 0x16641e387cf0fde 0x123c2888507123e 0x121425d84b7090e 0x646c78107040a)))))) (q (q (q (q (q (w 0x95e0088007001e 0x2034351863f0dd5 0xf1c3e7831104ae 0x121c24785070b32) (w 0x81424284bb096e 0x3c00c8d8f020e 0x356212bc011000e 0x33421ecc7ef0fee)) (q (w 0x11c10c880d0bd6 0x1e1410d45b18092 0x65c0a846558712 0x16b447083430dfe) (w 0xf643ef85b10caa 0x19c433a82c10586 0x95c5228c9f05e6 0x11841ca87ef0072))) (q (q (w 0x144448f83c70f9e 0x12ec25b8487091e 0x363c0838205090a 0x44003800f0032) (w 0x95e15f8a4a82a3 0x26c04c8093148a 0x26404982568687 0x202c17843d98136)) (q (w 0x1444083834307b2 0x84c5974343832e 0x41c52282f104fe 0x5441a1812a87b3) (w 0x41c2cc8487091e 0x121425d83c7096e 0x3c00c8d8f040a 0x7920a8c011000e)))) (q (q (q (w 0x2d6400f81bf03c2 0xc3c07a85550252 0x1cf438181930fde 0x1c4c3a187190ed2) (w 0x1fdc0cb803904fe 0x3d62718c91031e 0x8344998bf50499 0x1f9c3e389950fbe)) (q (w 0x138c64880f50612 0x1fbc0088007001e 0x9fc38a80470086 0x65c3fb818f0072) (w 0x200410284a50ff2 0x3c00c8d8f02a2 0x2c0207ac011000e 0xbdc20782dd0306))) (q (q (w 0x1c022800f132a 0x24c02480470086 0x381a0f2c69f08ae 0x18fc3778dd90d1a) (w 0x203435384a11162 0x1140f287df0426 0x62c04c8049008e 0x4400c81930fa6)) (q (w 0x200422b8007001e 0x1b1c1848a02849b 0x292a1a1c7f70072 0x1f9c1a1881113b6) (w 0x9fc07a84bd049a 0x24c17782f10622 0x544102809b0132 0x646c7818f032e))))) (q (q (q (q (w 0x3d6003800f0022 0x93604c83431161 0xa941a1c6ef0679 0x1f7c54c8234878f) (w 0xc743e787c7078e 0xc44175824d04ee 0x12940088007001e 0x93610281511002)) (q (w 0x1fbc3fb81db1609 0x36342f4880c878f 0x1fdc2f788090fe6 0xac4121440f8fde) (w 0xf1c3ef840f090f 0x11c021824d1352 0x1f4c0c781970316 0x1c00780190326))) (q (q (w 0x47c4d781d30246 0x9360088d8f01ea 0xe8c1cf853d1a3d 0x1fdc4d48d8d0052) (w 0x292a207c1970fde 0x20442e9840f062e 0x128435386a50116 0x115c25287f5049a)) (q (w 0x2640498049008a 0x54440082050136 0x48c003800f0032 0x363c07a811f135e) (w 0x17c44a0424d8022 0xe1c3ef88090b72 0x1c0c3c38c6b03c2 0x22c418e8db90e0e)))) (q (q (q (w 0x1fdc01c80451022 0xe540e980990fde 0x1bbc158833c881f 0xbfc50e8234896f) (w 0x282c382453d8fbe 0x103c18e880d0e06 0xe429e84b71022 0x200402387ef0fee)) (q (w 0xc444d782cf02a2 0x31ac24387de881f 0x11c02187ef0072 0x203225bc5cb03a6) (w 0xbfa29ec8091416 0x166619e833b0562 0x1c0c18e87cf0dde 0xc44175840f096e))) (q (q (w 0x1fdc01c8007001e 0x363c4d782cf0202 0x17cc243440f8022 0xf1c3ef80470086) (w 0x1fe425e840f1352 0x8144d781d3049a 0x1f4c0c781970316 0x1c00780190326)) (q (w 0x363c07a8123023e 0x17cc122424d8022 0x11c02182f70562 0x324c5058808878f) (w 0x8cc1098b05101a 0x103e02387ef0fee 0x11c2ed85d50a79 0x19cc2b68b70890f))))))) (q (q (q (q (q (q (w 0x1c543c383870b72 0x84c11a82770e0e 0x1fbc3fb8039128a 0x293c13b8234896f) (w 0x324c0eb89331772 0x12dc4068a0b1012 0xf1c3ef8487081e 0xe5425287f91686)) (q (w 0x81402387ef0fee 0x63c0cb81511002 0x404003800f0032 0x363c07a8123023e) (w 0xf1e12687e70022 0x13f40b2840b14e1 0x3c510440b8d3e 0x15dc672440f8132))) (q (q (w 0x2bac045448783fe 0x96466787cb0c6e 0x306428388b10122 0x1143458c050942) (w 0x11c3fb8039000e 0x12de2fb80990092 0x281440686a71615 0x202425b8b5b03a6)) (q (w 0x124023807f090e 0x200422b80070126 0xfbc2078477146e 0x1fd40c781970132) (w 0x54440081e50fbe 0x1f4c10284bd0816 0x1c00780190326 0x7960c580111b1e)))) (q (q (q (w 0xa2c26a8b01114d 0x594538815f00fe 0x102c0f284f507df 0xf1c25e84570d3e) (w 0x3d4091824d0fce 0x1140c581930fa6 0x3c00c80930092 0x446c78205000e)) (q (w 0xfba07ac1511002 0x24c0248007008a 0x7961f0869f08ae 0x1f1c31282ab15e1) (w 0xe8c21789330466 0x1643de80dd17ae 0x246c3ef8a99144e 0x1fdc538835506fe))) (q (q (w 0x1fd46c780190fde 0x3c00887d30d3e 0x794049800700fa 0x200410284a501ea) (w 0x8ca0f2c3e102a2 0x1646b08a050392 0x301439182528393 0x945ad80fd1772)) (q (w 0x40421781c903a6 0x4ac5eb83a3073e 0x1f7c54c80591446 0x29c41aa837f1236) (w 0xe40f281bb0296 0x26404987ef0fee 0x363c003800f0032 0x1fd423080f50022))))) (q (q (q (q (w 0x5444008205094a 0x6ee1f0869f059e 0x17640f2c1f71011 0x1f4a0fbc00f0bbe) (w 0x24c0dd84f5109a 0x1c007809b0132 0x16450641bb8022 0x7dc17b87df049b)) (q (w 0xb8416e808b03a6 0x141c250868b0d4e 0x12402284d90a86 0x81425287f508ae) (w 0x363c34f81511002 0x44003800f0032 0x22c12681e8878f 0x7dc0e9800f0d4e))) (q (q (w 0x9344c681e487df 0x7960fb81d3001e 0x2a342e489c91011 0xd540f2880d0c7e) (w 0xfbc250853114e2 0x11c02281d303ee 0x1fd422b80990092 0x5444008205094a)) (q (w 0xf1c0088d8f0d3e 0x172434a8b5a83cb 0x1a9c25085310c7e 0x2640248047008a) (w 0x34743b141f788ae 0x30143ef8c0d1832 0x13745ad8a6f0d22 0x15141fa842f0dde)))) (q (q (q (w 0x128428385310a86 0x1fbc3fb8039008a 0x3c00c80990092 0x22c22b8011000e) (w 0x1a2c17043c783ee 0x22c2e983c707df 0x446c781e503ee 0x81425287f501ea)) (q (w 0x6ec34f81511002 0x24cc5e641bb9136 0xf142f6880883cb 0x19e407783551512) (w 0x1fdc01c846d08d6 0x7de64880490086 0x20244a286cb15d5 0xf1e2f985ed0fbe))) (q (q (w 0x2634404820b0f8d 0xf141aa82e103a6 0x1284045868b078e 0xfdc0fb844713aa) (w 0x3c3558abd0a16 0x10c0088007008a 0x109c28384e30092 0x2ee40ba81e483ef)) (q (w 0xbdc2e587df1be2 0xb8416e83c503a6 0x11b423580ef06aa 0x1a942508697088e) (w 0x109c6dc81f70f9e 0x300c2a38c910a0e 0x1fbc3fb804509c6 0x54440080490086)))))) (q (q (q (q (q (w 0x1fe410284bd01ea 0x3c00c8d8f0376 0x12820f2c011000e 0x1a940248045170e) (w 0x44003800f0f9e 0x141c60141f79002 0x16da0fbc0f103ee 0x172c6c686cb05d6)) (q (w 0xd544ea83c50116 0x109c05584470ce6 0x1142a38c9508e6 0x12402187ef0fee) (w 0x300c271850701e2 0x49c4d7801f03ee 0x7943f380f10906 0x3d40dd87f9097a))) (q (q (w 0x814003800f0032 0x54440080111b1e 0x26c04c809304ae 0x8c4054823281eb) (w 0x6ee17c813082a3 0x6a402180450fce 0x24c3e98a8b03cb 0x1c07a809b0132)) (q (w 0x26c4268011001e 0x6ea07ac0990126 0x3d40db8043008a 0x170a0ddcdaf0fae) (w 0xf120fbc80d0c76 0x8160248043087a 0x8143fa86e903ed 0x20320fbc049008e)))) (q (q (q (w 0x816374835b0f32 0x1fbc01c876717ed 0xe42f987de8073 0xd540fb82050fea) (w 0x32445188a3901de 0x7946c784d91b6e 0x44003800f0fa6 0xe607a82cf0376)) (q (w 0x12142308ba101e9 0x446c78ab30a0e 0x79401c81b10de6 0x440dd87d3059e) (w 0xe607a8007001e 0x12ac0db82f90271 0x35aa0ddc043008a 0xa6415887df0426))) (q (q (w 0x2e920f2c6f3067a 0x24bc25086970d1e 0x148435286f11b72 0x1c022800f0f9e) (w 0x6c440080490022 0x11c022809e83ef 0x794045409f8092 0x126425487f5013e)) (q (w 0x9645f085070c5a 0x1140078985064e 0x2640248011000e 0x6c40fb86c70136) (w 0x6ec6c788690fa6 0x3d40088007001e 0x310201cc0391002 0x11422b84a30f22))))) (q (q (q (q (w 0xe44c480f50092 0x116049809b0132 0x24c04d80990eed 0x69c6e987f4813f) (w 0x1a7c00881b71b1e 0x26c04c80391312 0x1bc402288010126 0x25943ef41a781ea)) (q (w 0x4417c82f71b1e 0x363c1888a448377 0x69c0dd8dc90676 0xe44c480430022) (w 0x2004049809b0132 0x69e07a86f1008a 0x6ee0db82f91b91 0xa2c6198ccf1971))) (q (q (w 0x69c240882f101a 0x13e40d88165095e 0x124023877512ea 0x111c04f86f10d3e) (w 0x19dc178891d0622 0x6ec6c78107091e 0x26c04c80391312 0x4402180f50126)) (q (w 0x1b92023c0451002 0x1aec188882f0de2 0x52452282f10f9e 0x57c31582bf13b6) (w 0x141c3ba84f90362 0x41c003800f008e 0xe44c481bb1b1e 0x3d4049809b0132)))) (q (q (q (w 0x11440080110086 0x1c00789850dae 0x13846d440078022 0xac42f7866a801f) (w 0xe61888b8e8023 0xe42021c5e10115 0x16a432540458b52 0x1262d48392808f)) (q (w 0x22a049c5750115 0x18fc04540998af6 0x27e2df808a8137 0x22a07ac5c50115) (w 0x170c04541a78b82 0x7962e4808a8377 0x1fc20fbc5a90445 0x179c04542058b52))) (q (q (w 0x95e2f1808a8447 0x22a1c8c5a90be9 0x179404543938bd6 0x102e2f4808a878f) (w 0x22a207c6a70115 0x16f404544778d46 0x12662be808a890f 0x22a25bc63b0115)) (q (w 0x1904045453d8c8a 0xe361c6808a8aeb 0x22a10ec21d0115 0x26dc045421f843e) (w 0x15f6505808a8af7 0x22a2d6c9e90115 0x2b5404542e385c6 0x16862d0808a8b63))))))))) (q (q (q (q (q (q (q (q (w 0x22a2dec5a912b9 0x2b2404545bf950a 0x170e4e2808a8b83 0x22a2e2ca0f0115) (w 0x2d0404545c99786 0x178e546808a8bc3 0x22a2f2cc270115 0x193c04545e7946a)) (q (w 0x17ae4a6808a8bd3 0x22a2facc290115 0x2ffc045462b93e6 0x18fe56d808a8c77) (w 0x22a320c9ef0115 0x24a4045419b8336 0x1926324808a8c8b 0x22a325cb0b0115))) (q (q (w 0x275404545c78b8e 0xa46148808a8c9f 0x22a32aca5f0115 0x2864045406580ca) (w 0x197e609808a8cb3 0x22a338ccab0115 0x31d404546a398da 0x1aa64dd808a8d4f)) (q (w 0x22a24fc49f0115 0x307c04546d791f6 0x1bb6397808a8dd3 0xec2382cb490115) (w 0x2f6c04543b18b52 0x16a62d48dd48e5f 0x22a39ecdd90115 0x287c045476395ba)))) (q (q (q (w 0x108e211808a8eeb 0x22a3bbca750115 0xc8c373408b9bda 0x141c36a47858c86) (w 0x7943f684a10c5a 0x2514522820901fe 0xd4c1a78c9913b6 0x1adc18b82bf06a2)) (q (w 0x2c4424e46d5800e 0x1e6625284968f23 0x1ed62898b570a85 0x324c0078c911259) (w 0x1f7e1c38b848faf 0x28a142c2850441 0x1c4a540a3800e 0x1fb600389f08fcf))) (q (q (w 0x27023f7c0071481 0x1c05f47f1800e 0x3de00380f6817f 0xf7a3f9c00711a5) (w 0x1c1a843df800e 0xfae00383ea86a3 0xfa23fac0071359 0x1c1a943e9800e)) (q (w 0xd36003834c86a7 0xa7a3fbc007117d 0x1c4aa429f800e 0xef600383bc8ff3) (w 0x1912320c0070c81 0x1c5504645800e 0x20260038aa49003 0x3372405c00719a9))))) (q (q (q (q (w 0x1c42c480d800e 0x20be0038c469023 0x366a3ddc0070f75 0x1c6bc484d800e) (w 0x21a6003893890b3 0x3742441c007196d 0x1c3cd489b800e 0xb1e00382c68f37)) (q (w 0x1a62003c00717f5 0x197234cc457081e 0x281c53982770152 0xae41788aed02e2) (w 0x41c4ed465d8426 0x172c2e685c49163 0x86c080874c917f 0x4e23a6cc9913b6))) (q (q (w 0x36ac05148c780ce 0x12942bd48cd8fe2 0x238620581ba91a7 0x37aa477c09b0dc1) (w 0x6843f648f5871a 0xb24165801891f7 0x242e03b8ca49207 0x244623b809b0dc5)) (q (w 0xdbc3d284750901 0x24c39744758d36 0xbf453c47a58086 0x190c2018cc6922b) (w 0x2eec65c49198c8e 0x24a60d48130923b 0x30f42f287ed0c81 0x24be66c838e8c83)))) (q (q (q (w 0xc444a282bf1159 0xce40d987f09273 0xafc6f049419002 0x252e31681e4928f) (w 0x312a4a6c2f703a1 0x2556347845708b2 0x225a4aec5f3186d 0x22b443f83091286)) (q (w 0x25d618588ac92cb 0x1112466c6bb1199 0xa9449b497b880a 0x24de05b897a854b) (w 0xbe44a0c6ef1281 0x1dfc5da497b8556 0x1f5c3d0820f841e 0x3c2398d5f06b6))) (q (q (w 0x16924c4c46d0ce6 0xd5434e81ff0c4a 0x3254235890f112e 0x21fc2b286730ace) (w 0x189c4a784129323 0x331c25e83bb076e 0x338424e86471232 0x241c22380ff0d4a)) (q (w 0xafc559867905e2 0x1e1445685070d62 0x16dc1de83830c5a 0x24e410989490b72) (w 0x21fc15589751092 0x1bbc4b288650baa 0x225a1dbc8ff1056 0x4044d5441395ae)))))) (q (q (q (q (q (w 0xbc427584e11a96 0x252433a89910316 0x1bbc49c8213076e 0x219443f88ed1006) (w 0xede47f882b12ca 0x26464898caf1159 0xede4b28865076e 0x186431884c707ad)) (q (w 0x29fc64c8c19121e 0x136418b819b157a 0x23140038143112e 0xedc4b2886510fe) (w 0x18c647f88ad0d62 0x243c0bf8c931771 0xbfc05282bf0336 0x202419e83110fe2))) (q (q (w 0x231431889130dde 0x21244b2886511da 0x21fc4ba882b0556 0x5fe47f88ad076e) (w 0x199c46e81c5121d 0x189c2e582230086 0x191c35d8cc71232 0x1bbc23b83230c92)) (q (w 0x21fc155896510ca 0x3846f741c58aea 0x1b3a318cd4b1446 0x160c31a86790602) (w 0x11a42338abd1abe 0x2d345fa8bf90f86 0x1ac46ae85db01c2 0x4b40298b0e8603)))) (q (q (q (w 0x259443288ed118a 0x225c0cd890e8c8f 0x352c32380f10602 0xef413881c51226) (w 0x2314401817f0316 0x21244b2886511da 0x21fc4ba88ff1056 0x1a0bfc8ad076e)) (q (w 0x212447f887f0352 0xcf20e2c17f12ea 0x25ec4c843019272 0x21fc56b8897076f) (w 0x191e0bf896510ca 0x88c07f80731251 0xafc33f870505de 0x2bd435588ad05ba))) (q (q (w 0xcdc48989030622 0xbe44bd8c2b168e 0x6a443f82ab12ca 0x71444b48ff9092) (w 0x191c0bf897511fe 0x71617c8b4682ff 0xde445b8c711175 0x20244c846478d2a)) (q (w 0xaac4b288651092 0xb3c17f830d10fe 0x7f448148ff92ca 0x1a7c43f82d905ba) (w 0x1b9c489491982fe 0x18b424785070d96 0xbc44ac83110cee 0x1744483810707ba))))) (q (q (q (q (w 0x20ac4b288650426 0x24e66ca82e09253 0x11fc1aa83711206 0x24a425284570d3e) (w 0x225a494c17f121e 0x197247fc92911fe 0x17444c689af004e 0x19ec5f345d183ba)) (q (w 0x23b440185d09253 0x4744b28865072a 0x23b617c89188ba3 0x243c47f85d1112e) (w 0xa6462783008ba3 0x84c5758d6b0c5a 0x23744b28865121e 0x25941c8882b0ba2))) (q (q (w 0x219443f83b70ba2 0xe64596430192ca 0xc0420943b7940a 0xdbc36084128603) (w 0x17460bf887f0bda 0xe7421382ab0ccd 0x159431688bb06aa 0x18940bf8dc70b76)) (q (w 0x174446e838510fe 0xc044b288650baa 0x199c49b826e8ba3 0x84c2e848ff8c5a) (w 0x104a2e8c96510ca 0xc042bf85d11722 0x261c4f287f28ba3 0x37ac088868b0d4a)))) (q (q (q (w 0x244a487c4a708ae 0x2b0c65c49379a52 0x1a6c5d98cd919d6 0x26623c7c78f03da) (w 0x1a943c789610c7a 0x7b4312869b1766 0x243c00c89370af2 0xc0443f84a719c6)) (q (w 0x5fc2e8890708ae 0xa646604019808a 0x16ec6b583a10c5a 0x16443f83010c4a) (w 0x21941ca80191056 0x15942dc478f92ca 0x5fc3c788dd028a 0x1e3e180887f0c4a))) (q (q (w 0x243e2f6836f18cd 0x24de22b869b08fd 0x141c35286cd1225 0x5fc22b87f312e6) (w 0x261c07f82f0930f 0x18b42db86750cda 0xd541d184270cce 0x1646b58299126e)) (q (w 0x243c46e80191056 0x5fc483887f0c4a 0x17442ea878f0706 0x664b288650602) (w 0x79a3c7c8ff0b6d 0x23fe37a874305a2 0xde4209890305c1 0x21fc31285651176))))))) (q (q (q (q (q (q (w 0x175411981d30d36 0x129c41580590602 0x5fc00c84a511ba 0x259443285d1120e) (w 0xa6443f86250f1e 0x175411981d31ad6 0x129c41580590602 0x5fc00c84a511ba)) (q (w 0x259443285d1120e 0x664b288650426 0x244a180c3b71319 0x219445686ef195e) (w 0x1c1200cc01912ca 0x66c20943b7862e 0x331a2e8c01910fe 0x1c1643f861f0c4e))) (q (q (w 0x21fc6dd8de71595 0xffc1f3478f82fe 0x244a46ec26f0cce 0x23743828cd907ae) (w 0x4f46e5847d0976 0x1e3c538828b02c6 0x9c42ba88ad189e 0x6a41de81ad033a)) (q (w 0x174400c817f10ca 0x1c1643f82ab12ca 0x346c30886990975 0x6f41358dcb01ae) (w 0x60430f80990292 0x56c6dd84f50f1e 0x174400c817f02ca 0x21fc38289490556)))) (q (q (q (w 0xa2c3c78a7081af 0x17440bf80d700ee 0x29c206bc87f0556 0x35c25b8dbb1af6) (w 0x1c142e8801902fe 0x35c17c841281af 0x21fc15587050682 0x35c4ba884881af)) (q (w 0xe961d2847e81af 0xc5c2118a45120d 0x6448988ad057e 0xbe4415817f01ae) (w 0x108e56b88971232 0x18ec2d883ab0749 0x108c04d847712aa 0x21fc06b82230556))) (q (q (w 0x1bbc00c817f12ca 0xe96476841281af 0xe0c0f2865301e9 0x108e2c8839f0aca) (w 0x28400d840f0da9 0x4f426386fd120e 0xc2c52280ff0202 0x276c12c83d7041a)) (q (w 0x303460c8c99062e 0x21944628803057e 0x20ac4b289130032 0x2b5c44b89b9074a) (w 0x22b443f817f01ae 0x6434f84128033 0x10443c4401982fe 0x10a4273854681af))))) (q (q (q (q (w 0x26d42738be282ff 0x10742da43a596ee 0x138c5e744118832 0x2452263c8e50827) (w 0xc2445245d18562 0x106c20c848c8c23 0x1a6622b84808ca7 0x1c1624686730821)) (q (w 0x106420b85cf15dd 0x200e2ef8bd08f1f 0x1dd2415cb5311f1 0x3d2424c69b03ea) (w 0x1eca432c40f071a 0x21fe00b8015001a 0x62257c4af0031 0x1bc400c41b18362))) (q (q (w 0x12c625880188de3 0x62379c6f30031 0x6ac00c45498a92 0x13e627c80188357) (w 0x6221ac4350031 0x13dc00c44fb89f6 0x10e621c801889ef 0x62290c5210031)) (q (w 0x147c00c451d8a3a 0x149629280188a3f 0x62291c5230031 0x153400c454b8a96) (w 0x10f621e80188a9b 0x6221fc43f0031 0x110c00c45518aa2 0x154e2a980188887)))) (q (q (q (w 0x622acc5590031 0x12d400c45578aae 0x12a62548018896b 0x62255c4ab0031) (w 0x153c00c44a38946 0x6de0db80188a9f 0x62278c4f10031 0x146c00c44f389e6)) (q (w 0x6960d280188a37 0x620d1c1a30031 0x6d400c41b98372 0x158e2b18018836b) (w 0x622adc55b0031 0x157c00c455d8aba 0x662b080188abf 0x14ca280c5370a01))) (q (q (w 0x14dc29745338a6e 0x14c629b85308a5f 0x12ea222c5370889 0x14dc27f44bb8a6e) (w 0x12f629b84bc89ff 0x1e1229bc5ef15f1 0x12b447a45618dde 0x17462f985d08f0b)) (q (w 0x3612426c0951099 0x175c126489787c2 0x59e0b48166849b 0x158a0b4c19306cd) (w 0x19a21b3c4b5036e 0x175e05187ed0aea 0x115c2e0888308fd 0x10645a548a5871a)))))) (q (q (q (q (q (w 0x73c0dd48ad8836 0x23762ec8aee918b 0x19aa476c419082e 0x106438248f5887a) (w 0xe343cc47058836 0x241e2f1882a9207 0x241e48385d30e09 0x208c487c1070925)) (q (w 0x128c25888e91227 0x25da48ac41b0832 0x105c246839d088e 0x223c34f841b0832) (w 0x110c3f849198c22 0x24542ec8918926f 0x10e427b855a92ab 0x25d622b847c92cb))) (q (q (w 0x13c443f8c071055 0x2554644840f12ea 0xf34047808d010e 0x1a7c4b283d507a6) (w 0x23c448a8611111e 0x1b9c415495591aa 0x21fc54f84b7017e 0x10f42ad801909e2)) (q (w 0x24544b289550446 0x10462b3841092ab 0x23c44aa89758b9a 0x27d4278887e92ab) (w 0x10f41b785ed0ab6 0x255434d891512ca 0x11642788c5e92ab 0x174c38288e8930f)))) (q (q (q (w 0x21fc60384770d4a 0x25945a988f9130e 0x24564aa88d5122a 0x223a4aac1ef0f65) (w 0x1fda48ac611122a 0x1fde308888f03f2 0x259630882f7111d 0x128c24a890711d1)) (q (w 0x25943fb4495872a 0x200a24ac915092a 0x178a3fbc419082e 0x1484474838f0e0a) (w 0x177c1ca8b5311f2 0x125648a849510ba 0x134e26584d308f1 0x21fc27b898b12d5))) (q (q (w 0xdbc2f689f509a6 0x2352382c69b095e 0x125648a8705092a 0x61c27887ed153d) (w 0xbe40db81350ac6 0x10644874705887a 0x1fbc43b49078836 0x23e429284110b62)) (q (w 0x1254478843d16a6 0x246446a4411922a 0x244a208c8e90822 0x106447484110962) (w 0x148441544118836 0x104648a841110ef 0xe342f588830781 0x244e21e84af0a36))))) (q (q (q (q (w 0x8e633482390375 0x12dc051851f10fd 0xf241b482390aea 0x12bc48a8d150782) (w 0x13dc2b14239887a 0x28c269817d10fe 0x12bc48a806b0752 0x220c26589a080d7)) (q (w 0x24542ba806b0796 0x8e421e84af0d3e 0x1ac44183ca82fb 0x19a414f82a10a3e) (w 0x12bc34f891502fa 0x20aa035c239087a 0x12dc334829f0a4a 0x217446a843d00d6))) (q (q (w 0x172c2ed85d90b9a 0x245424a88f10822 0x5f6308888e80d7 0x24c48e406b80d6) (w 0x23e211cc4570ec6 0x1ac150cb530de2 0xb2c16487b280d7 0x8e41c785e28823)) (q (w 0xdbc46a869b0ba6 0x2d4c47c8411073a 0xd541b7837911aa 0x23a211cc419082e) (w 0x12042238457091a 0x106420b854109b2 0x8e424ac06b0836 0x125211cc17d0d36)))) (q (q (q (w 0x134e308888f0d3e 0x23a423e84470ca5 0x88c351863f074e 0x23e446a84d90136) (w 0x25d4628839d0a82 0x106c20e8419082e 0xd5411c88f100d6 0x2532329c69f09a6)) (q (w 0x217446a83710822 0x23c432985db0bb2 0x10460be84d30472 0xe342f584cd1105) (w 0x12946c58653881e 0x104411c88f112ea 0x104433f849502fa 0x257c26c8bce82fb))) (q (q (w 0x208a035c06b0966 0x12643d9806b120e 0x23a4269837112ea 0x19fc11c88f102fa) (w 0xd541ce406b8822 0x1ac46a85d9092a 0x8e447884110cfe 0x131c035c419082e)) (q (w 0x239211cc2a102fb 0x19c2150c06b115a 0xf4c1508c89044a 0x21c047808d079a) (w 0x21fa208c82b07aa 0x117422f835100ca 0x23e42e08521092e 0x8740be84a916a6)))))))) (q (q (q (q (q (q (w 0x3224207838d0afa 0x23c04680870542 0x95c1ea83d3079a 0xb12032c41110ba) (w 0x23e404d85e3125e 0x7e457e859f16a6 0x1ac0498239078e 0x194308888f0d3a)) (q (w 0x80e10189548543 0x80c208c0430b45 0x12ac2908355156e 0x208c23b8da1073a) (w 0x2d4c3fb817d11f2 0x23940498419082e 0x1844447869d00d6 0x2354150885d0bbe))) (q (q (w 0x23b4472406580ca 0x12a41e0420380d6 0x106c6d382a1871a 0x10f4111806b11ca) (w 0x26c415445d82fa 0x125611c84090cc2 0x10641e4838d1b49 0x131e03588e50836)) (q (w 0xe0426384a91b49 0x106c20c849506f6 0xdee032806b11ca 0xdec111820311a9) (w 0xdee03288f102fa 0x80e032820311e1 0xdec101845d11a9 0x2394209843c8407)))) (q (q (q (w 0x2352101c20300d6 0x106420b820311ba 0x194478806b11ca 0x10fc0dc801880cb) (w 0x10d40d280188407 0x1aec24d887f022e 0x23e4372868f0d72 0x45e254823916a6)) (q (w 0x4e419f8113053d 0x4e6254806d036e 0x126c08a86430145 0x1b9437381170d1e) (w 0x4e45a988f90d4a 0x80c308888f05ee 0x16ea08ac2390952 0x107420c85d50426))) (q (q (w 0x1fc4415411780ca 0x80c08b885d022a 0x96a08ac4a90472 0x223c20e84191736) (w 0x1e3c5de85d30c22 0x23403588e500ca 0x21c04783cd07a6 0x45c42e406587aa)) (q (w 0x21dc08a88d500ca 0x106c03588e51b4a 0x69405140658832 0x1960be806480d7) (w 0x3782043c1f9131d 0xafc224846f0b06 0x357c6ae87d6811b 0x1942ed84e314a2))))) (q (q (q (q (w 0x5ac5fe8128811f 0x2fe208ac065020e 0x11bc56c844d07fa 0x1942ed88710fc2) (w 0x2ab41cf8874822f 0x8d45b982111bd2 0x41c43e8105009a 0x19d41748dc68273)) (q (w 0x19d417485b882d7 0x7e621c856282fb 0x276c14e820d13d5 0x19438442399932) (w 0xdee0328a4e853b 0x2c3a1e6c0651355 0x19459043d380ca 0xff6032870287ab))) (q (q (w 0x1c4a209c0650f19 0x194048441780ca 0x106603287148123 0x1c1a20dc0650e31) (w 0x1943c9441d80ca 0x117603287a0886b 0x1bda24ac0650e01 0x1941ed44c780ca)) (q (w 0x134e032878887b7 0x2e722e0c06512f1 0x1945dc461180ca 0x1bde03287388d47) (w 0x280a129c06504a5 0x194499470180ca 0x1c1e0328c3a8e07 0x1aca1acc06506b1)))) (q (q (q (w 0x19457d46b380ca 0x1c4e0328a888e13 0x15a38ac0650fd5 0x1946c6405780ca) (w 0x1ce60328d9c8e33 0x24b2219c0650865 0x1945fc478980ca 0x1e3e0328b3a8f1b)) (q (w 0x2ff23c9c0651121 0x19422747a180ca 0x1ece0328c22889f 0x51a0b4c06502d1) (w 0x19432e414780ca 0x1f5e03289888cbb 0x35a318c0650c61 0x257c08d406580ca))) (q (q (w 0x1de420940d7875a 0x115c481411b86ca 0x11dc47747eb881e 0x6e415a833c8fef) (w 0x1e6411189129047 0x1e6622b840f071a 0x3162415c9771319 0x27d442ec4f709e2)) (q (w 0x232a402c36f100a 0x333243bc45909e2 0x175a43fc69b18e6 0x175e37981b9034a) (w 0x158c1e48aab0701 0x12a41c685d70542 0x4d21c0c43d0446 0x9c4051488f85f2)))))) (q (q (q (q (q (w 0x22b614f86689123 0x232e35285210dc9 0x28a46ac5f311e9 0x189c43948dd851a) (w 0x14742a88acd0cce 0x69405186430ac2 0x21ca472c2ab0de6 0xcf2474c6270c3e)) (q (w 0xc2c42248ed8362 0xc2c163884491df 0x23d6662889291e3 0x28a477c8ef1151) (w 0x256247cc1a50372 0x240e10985d5020e 0x1a9410986fb11f9 0x50c1de8c3d0c92))) (q (q (w 0xc2c42286c509b2 0x1ac435d897b104e 0x192645482bf11d2 0x2f7c01480d10df9) (w 0x180c4f386790b1e 0x50a014c2bf0ad2 0xfe40d881d31a56 0x13640148a5509ce)) (q (w 0x276c5f086c50636 0xc2c108820d108a 0x19244828caf1932 0x22f44a188610bb6) (w 0x240445486b10ff6 0xfe631288e9097e 0x2372324cd5b04d5 0xbe40a1417b82f6)))) (q (q (q (w 0x5ea483c34111bb 0x5ee13782670166 0x8344808ca30051 0x2f8464c819b14aa) (w 0x1fec45e8caf13b6 0xc8c163402990c2 0x9cc2738029120a 0x9c44138c0d0d8a)) (q (w 0x52c1de81b10352 0x250c45486b111de 0x255c483402987f2 0xaac45486b10052) (w 0x199a014c94310c2 0x1fc44a284430136 0x208c47243f98622 0x125a472c2ab067a))) (q (q (w 0x250c65148ef8a42 0x1b3c48249078336 0x244e33185c50c5a 0xd7c11b80b10745) (w 0x16048800503be 0xe8c1c5835f11d5 0x209c2138a451006 0x241404d897b0cce)) (q (w 0x143e586350d9e 0xbbc0b680cf00ae 0x23640cd89010c2e 0x21841068c190446) (w 0x1ac415589130816 0xa448382ed0c2a 0x22a415f88bd0ff6 0x1b3c2e18904800b))))) (q (q (q (w 0x1f0c25f863510e6 0x1d5c3a9807b07b6 0xc1c124824f04d6 0x218460c820d000a) (w 0x244c30c86170816 0x18540cd82ab1202 0x22f401482ed0d62 0x22a41858845057e)) (q (w 0x26c20088e4800b 0xc4418b89050556 0xa430a88a9000a 0x15e47888e4800b) (w 0x218465789051546 0xafc014861503e2 0x2182200c0051152 0x5ec39982f7128a))) (w 0x22a415f80290c2a 0x10061558401000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9445687828377705955412),(3,95118493917237),(6,128657491853445),(7,6107602964),(8,1153051262348558505),(9,65893098789592479042961548),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(17,1967621538213660038748085652979725),(20,9445687828377706004564),(22,574473397201542202150809305240),(28,105010273148969),(33,15638241382),(34,13423403111),(35,1144045712696524903),(36,14362927207),(42,436889297707253777),(43,633902377842933203735365189691),(45,653663775507530689626870317060),(46,9740205143287027277828),(47,9740205152083120300036),(50,2211045117289995720523604235010054),(52,7969898764533234868369),(53,95668317323360),(55,756688309946753156),(56,900803498022609028),(57,900812294115631236),(67,99517145063524),(69,9445795944457456451686),(70,4021845119465507217428),(71,2048763556028548898286880531054598),(72,1823983139865886726),(73,15369789542),(76,15772442726),(77,17114718310),(79,9076870068534930620518),(80,959366236768223379),(81,11678236816),(95,12819243169),(97,8560230603689764896913),(101,5598247137599228537564089414787094),(106,14362566807),(107,73752592536779441709457544),(122,9076843043636752203878),(123,792728652911124533),(133,30831076779917153740898320),(134,10256777042040805589010),(138,31133566489229044794728468),(139,425881902322593325016410128388),(140,117658348617879),(141,262470492258837264976979705860),(156,4645097682043589079971250663718917),(161,990908476992716841),(162,1062975421309165769),(163,21103746043025664333762015100636700678),(168,468396903785332753),(171,39216708723984610932953954258514305074),(172,14831755317),(176,3726625148994528288776),(179,8523096095),(180,247617327481424532669510918150),(181,463918595274334231),(183,69823149367323),(188,9002826357370692771973),(189,8707723487088370548897),(190,468430990793400343),(191,53331481927712),(193,14966546578),(194,60453338465722317271195801),(200,184663529318694929),(202,436900845800628241),(205,125906229502054),(207,15905841244),(209,88521357598816),(210,10805829728),(211,9076870068534930358374),(213,88521223381088),(215,1044961020786090148),(216,10805813344),(218,88520954880096),(219,10805780576),(220,10805715040),(221,1071984267951915110),(222,1062944630822379665),(224,549494685379813411),(226,99517413400709),(228,2109583546532046639790623922790416),(230,2550341651),(231,11476992167),(232,117110337872050),(240,119989614136321549866778630),(242,9076870065234516426854),(244,99516876472360),(249,70124486732196270763475077),(251,95668720124007),(252,9445723876418326364256),(253,8560320698775009304709),(257,9445732883617312546912),(258,11476983911),(259,1026919682362613907),(261,125907571744941),(263,970576426671518795110937862179),(269,10847144907794660253730),(270,92919941062758),(271,96218610196582),(272,95668787273890),(273,15638012006),(275,10847144907794593128457),(284,21103461990243012048656707260688416772),(293,454896001111892003),(294,463910896545333273),(297,1783460091014545414),(299,128108474212454),(300,8523595835),(301,125906229469350),(303,27490341003283),(304,860218),(313,7248552027),(318,633902075020948267349203140680),(322,97318054715554),(325,125357748953229),(328,77380661366798127004450918),(331,1026920232185438308),(334,21762362033678585266511876),(335,11879653534),(336,70125630574459423805980768),(338,1153025970359607465),(342,1153052360249286801),(349,14647012061241271173124),(350,29139474259987),(354,130307497607301),(355,9408902431569146519649),(358,75566940623005555088785588),(364,12349513892),(365,1031425481885761709),(369,69217792367483099658092646),(384,463926291855646756),(397,69822948040727),(407,15906611327),(417,140200484667552),(422,108312768168068),(423,109412279795844),(424,116009349562500),(425,124805442584708),(428,262473817026188621641226010630),(430,7342272559683012468761),(434,11953868503918762827780),(435,9445723872020011360352),(438,252565762539074205341745987588),(445,19948973277232295430979588),(446,116561655931021),(447,1026932878649892996),(448,77379665139024360343650400),(451,179226167279687),(452,179227241021511),(453,179227241136199),(454,118210990497894),(455,14362935495),(456,1049464070926041191),(457,128106594902118),(461,17044376592404),(466,980480551227206587906200436742),(470,1098999269787607193),(472,74357535088955371765809255),(473,74357129229057803381031049),(475,74357498213433238438592571),(478,11678261405),(483,128108473950310),(486,31133492715769044853112836),(489,38385830008717125638815748),(490,163421989345381918547571277828),(491,4685932394322898264090),(492,215423330120072092147719020560),(493,1824016129241743426),(494,56629009915926),(495,112710814679172),(498,12148088869),(499,73753072170139758412529829),(500,120407396073604),(501,129203489095812),(503,135806062076068),(506,53332622811168),(508,633902377842838620441441353769),(510,1783450743219552262),(512,77379074735110566271680574),(513,1153052362061488304),(515,604183655912936430036950655113),(517,15637749862),(519,16577650790),(520,9003042556542897651814),(521,1783483732595408962),(522,33551602663442039668285479),(523,1751925545827958790),(524,1765436344710070278),(525,1805968741356404742),(526,1841997538375368710),(527,9261373532570748764310),(528,31435871780660140518457367),(529,42706439248380449605606019196225093640),(530,6044420535704043279741769153282083),(534,8560194570494699405465),(536,1513254010118275088),(537,29017208385589903601303558),(538,1837526928123854914),(540,14027432032),(541,47832916869145),(542,14027399264),(543,114912455172192),(545,14026940512),(546,941364485729419361),(551,17614380564842424918034215736241602564),(554,14647120165776485146642),(558,1769972933713297474),(561,486447590608248900),(568,445906946349367316),(570,8560320695476474683556),(571,17114783846),(573,120960776315076),(577,382835107532316680),(579,131407277514854),(586,1806001730732261442),(588,15235047526),(591,1153061708111528038),(593,119311441764448),(596,119311441666144),(597,119311441272928),(599,119311307448416),(600,119311307055200),(602,119310501748832),(603,16040943718),(605,977398780306587745),(606,977397680794959969),(611,1751958535203815490),(612,4501428942933745917978),(614,9076793500193768792262),(617,4021867644610805334082),(623,572010485097168925),(626,436899746289025041),(631,53332488216599),(632,121510733455456),(633,121510732996704),(635,121510330736736),(636,121510330343520),(637,121509793472608),(639,995415378645057633),(640,121510263226465),(641,995415378645057565),(642,125356405981243),(650,12913153249393756520478),(651,968384432145932441),(652,12913288357382577635358),(653,122610245099616),(654,140202699612256),(655,122610244640864),(656,140202699579488),(657,122609976205408),(658,140202699120736),(660,6124778454614916268090),(661,454910296507981849),(663,1004422578033639521),(664,1144036915529629793),(665,1144036915261194337),(666,1144036915530088606),(667,125907236135081),(670,140203773485158),(676,122610379333728),(677,122610379268192),(678,122610378874976),(679,122610110439520),(680,122609573568608),(681,121510599204960),(682,414377898519330841),(683,141302076940384),(684,121510061940832),(685,9445732885817342951520),(686,9445732885817342558304),(687,9445732885816805687392),(688,17114579119),(689,9445723876418527690848),(696,549493036313624595),(697,549500184615862322),(698,16040452198),(701,7969961829224621981798),(702,1031442525658071142),(716,1153025970292392088),(717,1053962173263757483),(720,8707894634869326946406),(723,1062977070777794724),(724,1026915279953231908),(726,70125667499472766603804774),(728,9445881498006969516134),(734,109962437927015),(735,134701919838310),(736,262470491963644309505084358662),(738,1148547662922252390),(739,8781618563517892575334),(740,9003074083389892231270),(744,110512261349529),(747,1044949473564606560),(752,9003074083390160969830),(753,140203102093414),(754,1153061709117907046),(755,1099008066819752038),(756,1108014716520022118),(757,129207046316134),(762,8449577170191053504614),(766,8449424031860602978450),(770,15369437365),(776,1765480877145587718),(788,8744788135111843749940),(789,9445881511200907837542),(792,20272836556408327138342669462131646470),(794,1648378493627318318),(795,1648386740300103726),(796,3984965149814021595204),(797,9445881511200907657318),(799,8781695138458540515430),(800,9445881521099733803110),(802,1148528417710063674),(803,8449568150896902185082),(804,8818606645399898136716),(805,1108014714238320742),(807,8191322758109136601190),(809,66801121495539135792324710),(810,1031441426146500710),(812,7933005282983690838118),(814,17282053283478733025742576396049367044),(815,9003042540048679772262),(824,1148536115969720422),(844,1098999269787607236),(849,19949563645109044401799172),(851,9445881513400602271846),(852,9003074085041038983270),(857,544517586435401577992574348369483201396754),(864,1044961020786155693),(874,609115466211145302228894818329),(875,1099004214770999398),(883,1153061708313116862),(884,9445804952204587901030),(886,74357498213472274188902502),(888,17249067104),(889,2105440),(890,14351864145614343290884),(891,29015916919841163728519174),(892,14499438098204019703812),(893,47832111562777),(894,1825580282690812405835944039596036),(895,14794586003383372529668),(896,38083487868848175575072774),(897,19948788832312304915841028),(898,5192871330118640441310702235492448),(899,118479416344720865287602182),(900,13903864545800483934175238),(902,65289853472984818926297241),(903,3350793),(904,3219725),(905,30529029805961730265759748),(906,144295842330118956928087767470562292736006),(907,14757800630218742456338),(908,31132275104545097275015172),(909,15052948535398095282194),(910,3763523139640452431888),(911,10219793473103403728900),(912,3219733),(913,3252501),(916,3252503),(918,3350807),(919,1148545463496261734),(920,3219739),(921,140749837803680),(922,499956736397221924),(923,3350811),(924,2109620689871344523598971118075908),(925,14609969941660221767696),(926,1148542163082330214),(927,3318049),(928,572024226845114394),(930,3252517),(931,3285285),(932,163423802697231364241838096388),(933,3350821),(934,21103563402291030491521309228341968900),(935,3252519),(937,3219755),(938,572024230268117079),(940,3350827),(943,468418894219214865),(945,9408938485107660308582),(946,3219773),(947,19949194714724022542712836),(950,3350845),(954,9003074083387744747622),(955,1148542163082354790),(956,3252549),(957,3285317),(960,3252551),(961,3285319),(962,9076766468696171503718),(964,262470491963644302907209203716),(965,59380138156052),(966,17282012679046653944604089284296753156),(967,32039854998554296940249104),(968,74356907868128918665101458),(969,163425918354255128197714804740),(972,968391031362732128),(973,6420246150557285466269),(974,172881056634402425068398018199786461724678),(975,3219821),(976,255046175904888487824616243209),(977,124809067012292),(978,140203101831270),(979,1769950940862922756),(980,3285359),(984,3984965150914137309189),(985,31133418915280305086865414),(986,572024229395660831),(987,53328394526740),(988,572017631654559769),(989,9003042551046480666805),(990,184665178854596613),(991,900808995714924616),(992,436900842579345425),(995,94568872820868),(996,756693807639068712),(998,3579087232899458736148),(999,1144003375592931454),(1000,1026909785281298532),(1001,729668911339962396),(1003,1159778963442133471426282344560121443508191238),(1005,454892702778204165),(1007,98531291685277654776594467),(1009,38387305919409498479984711),(1011,9445881484811152244893),(1013,999917329072070758),(1014,1450142),(1015,11879686302),(1016,17114325136),(1017,8191327264458147430550),(1018,70125667436400930001584260),(1019,1153061709118423142),(1020,1058471818124632210),(1022,212947450041573385342862540804),(1024,17114267808),(1025,360328107062009881),(1026,5152336224192842668082035069796448),(1028,1153061704688861341),(1029,65289927187899670831825049),(1030,11678261401),(1032,9003002016997143888004),(1039,729666712316706840),(1041,140750240227424),(1042,55617081528211117194313815),(1045,73752444949314398447247396),(1047,959382731456159913),(1054,810737003167514676),(1056,9445881521099733590183),(1057,1053962173263609884),(1060,8707894644215175782502),(1062,7674750851107746095244),(1068,108312969625746),(1070,9371999953267587006560),(1071,855785096082595993),(1074,8560307181928007909478),(1076,7969961829224554684475),(1081,1053962173800874068),(1083,8449595192838920413280),(1084,53332622417941),(1087,8560320698775345209508),(1089,1053962173867958469),(1093,4161183766),(1095,972877036053012630),(1096,10604380207),(1099,73753109117679898526916813),(1101,1031440325292630162),(1104,1744450649112204177523799582883844),(1106,5172618633796088514641060655865958),(1107,125906229543085),(1110,9445804950007913455774),(1112,69824827318297),(1115,120960574849203),(1116,138003206545604),(1117,8707894651364685938852),(1119,1148547659163574373),(1121,1416263395516071695166875080784786096824303620),(1122,8781695123062424666214),(1123,65288783422205408773849233),(1125,9445881521097653338208),(1126,9445881518898898387088),(1127,7416383839136856023180),(1129,7933059333877948137574),(1130,9445795925764081000544),(1131,990887036314665093),(1134,8117522257270178840617),(1136,1071965574308085862),(1139,463922444504809545),(1140,1067472972682731604),(1142,1153025970023932000),(1143,77078097771412606093410400),(1145,756693258285949060),(1146,14228553812),(1147,382835108740366361),(1148,11678261344),(1149,11879587993),(1151,247607956498311891749125013508),(1153,495452589698392089),(1157,120957890175121),(1159,51682885550105),(1160,1153061709118160998),(1165,15369412777),(1167,47834259308569),(1168,6644285478),(1169,495453140528119849),(1170,8412616068120403681338),(1171,1098999269854716083),(1172,135804183290052),(1173,15089733908562725355524),(1176,14647012050793696116740),(1178,1026915284316102803),(1179,140201759858784),(1180,9002826357366263160900),(1181,8707917141872414662796),(1182,866596112242180292797012377630),(1183,1044961022799421613),(1184,140200082014361),(1185,12148121769),(1186,56629009989673),(1187,6577340475),(1188,140750240456864),(1189,9076816006643677257830),(1190,117110136520873),(1191,1153052361323290800),(1192,53332622442525),(1193,9445543710440515960984),(1196,495453140527923222),(1197,47834460299284),(1198,7416419876731041906841),(1199,1098999269854716051),(1200,9076798002144061595846),(1201,124809335472341),(1203,495453140528414761),(1204,75566055071195379099230367),(1206,122604070322286),(1207,572010485164728352),(1208,134152768102547),(1209,9076770979996407218326),(1213,140199880663193),(1214,1153052362061512873),(1215,7859218300090709098632),(1216,1049448671051579432),(1217,1049449226176331828),(1218,89070240825402),(1222,56631627382820),(1225,69218419556783805007446152),(1226,815246651652620424),(1227,27204003916433218269806615),(1229,47834460618772),(1230,1153022671019311249),(1231,574473094970082794893888233608),(1232,1098999270056067285),(1233,125906430894243),(1234,604170356437450395884398346268),(1235,436895896656183316),(1236,4161183782),(1239,3557064724),(1240,8560320698775009566884),(1241,905323042515001497),(1244,134152566710435),(1246,1031425481348817032),(1247,8560118009301034098824),(1249,67077457846357),(1251,7859218286896569565320),(1253,70125667490469417988964485),(1256,138003475005653),(1257,1062977070777671843),(1260,207996898847158477818741964804),(1261,8523309078),(1262,9445881511201578803369),(1263,75566940623005555088785586),(1264,468414498119122961),(1265,51682885672982),(1267,499958389490360388),(1270,59380540940324),(1274,1099007517265797316),(1276,1153061708850094270),(1277,604186074354943536047022768328),(1278,73752924596188818204934349),(1279,2150175607069896720337866078683142),(1280,13958232696298328957006146992294903812),(1282,463910896545333256),(1283,463926290177925156),(1284,409607),(1288,328785314464317460),(1289,14631002263),(1290,15704875175),(1291,109407715909654),(1293,9445795929614049476777),(1297,328785314934104084),(1299,3578997135614385790996),(1300,454914145604149268),(1301,3837377677627759034388),(1302,3726679198787327729689),(1303,3579096243393221804052),(1304,50583374045252),(1305,3579051196402905620505),(1308,50583374045204),(1309,60480052568134),(1310,1153051260939010159),(1313,463926292795432998),(1314,47832916967449),(1315,9076766473646993752159),(1316,414377898519330836),(1318,55528894308372),(1320,67626139820052),(1321,53332018872340),(1322,33551602663466231138893870),(1323,51682885648409),(1324,454910297112125460),(1325,454911396825079828),(1326,51682885484569),(1328,76774648763836190732468350),(1329,17046683701),(1330,17047126142),(1331,3837359656632314044433),(1332,1098999269787607241),(1333,1112510068736827588),(1334,3557081110),(1335,12148088996),(1337,3837377660033761067016),(1339,13745237680136),(1341,88517196349520),(1342,53331682893845),(1343,8523595838),(1344,7248511027),(1345,53332421566534),(1347,609131789255712062669834403893),(1351,31435797966661147397750805),(1352,47834460635158),(1353,67626139820100),(1354,9002984002601856082053),(1355,11274723368),(1358,140749300826175),(1359,633895425966095133300089233584),(1363,131406605836410),(1364,130300315967573),(1367,131404458352762),(1368,69826371108955),(1370,1062975419295539364),(1371,9076798002144061104275),(1372,3837377677628765667349),(1374,8523710556),(1376,486445941139071012),(1378,8560262142083443769353),(1379,1153018272972800153),(1383,15905800284),(1384,117658213859381),(1391,454892702174224403),(1393,10469416988),(1394,1278005),(1395,29319919527919614859747397),(1396,1409077),(1397,60480052568105),(1398,56629010014249),(1401,117110337872019),(1402,17047216273),(1407,414377899861417989),(1409,3615787041520936583203),(1411,14610226646838981910546),(1414,128657491853370),(1417,128657491853484),(1418,999917878961684551),(1419,1098979476296278179),(1420,4058752127208035762198),(1421,1053962173263806516),(1422,50583239565331),(1423,3837107435809445978117),(1425,436871705521192977),(1426,2576128492272046993798200480104454),(1427,8191327264451435749417),(1428,9003002018649968648388),(1429,463926291855884326),(1430,56631627399209),(1431,3763460089245669244944),(1432,2576128492272047016320048250077190),(1433,463926292661215268),(1435,436895898602283033),(1436,3837377677628564643848),(1438,1677885447),(1439,436896998315237401),(1441,53332421550100),(1442,1053962173263708200),(1443,101167217877125),(1445,51682885673030),(1446,302088805383567908729929359381),(1447,69825498406943),(1448,8523374642),(1450,1926992330709070757955680631570436),(1453,117110136520868),(1454,1026919674979622949),(1455,427859558866821140),(1456,116560312827963),(1457,21103969149531304465220683371974770718),(1458,797194311400996900),(1459,118761550749765),(1461,1026941124987101316),(1462,134152566751269),(1463,7248568412),(1465,3837233542096906035205),(1466,490942942623146004),(1468,6107603012),(1469,6309484598225279606834),(1470,240188176051341563911030865924),(1472,436899747496984607),(1473,2147688455),(1476,572010485097603104),(1477,8187830331),(1478,3837251552646923583513),(1479,56629010063401),(1481,468400752277372933),(1482,436899746758762513),(1484,486445941138989091),(1487,53332622417945),(1489,184663529318678545),(1491,32438948716566),(1492,436896994557108244),(1494,468400752277348360),(1495,3837377657284981891077),(1496,59379802611732),(1497,9003074083389556687011),(1499,247607957051727731906119254020),(1503,3984965149812410720297),(1504,486445941139406916),(1506,6571748327399428433339004699746324),(1507,110621361574202984026677284),(1508,6174711875),(1509,31433584114150981452881941),(1514,3837251568591855493145),(1515,53328394526728),(1516,628911625031406149845175746576),(1518,220690126978818056),(1519,4686022466315714117658),(1520,8523726907),(1522,990887036516016261),(1524,91882199420667274262085640),(1525,222104637521936),(1526,14499438100403311394820),(1527,31434395815928970195705864),(1528,3837377677625946963973),(1529,98966247530520),(1530,118780098020886115820675078),(1531,215427259165951390382534369286),(1537,53332622876704),(1538,99517815881786),(1539,1153061708850094302),(1540,95668787273893),(1541,463918595274252313),(1542,3959676953),(1543,4990007617582793113798049062600742),(1544,3837386685926659637270),(1546,391840657452507144),(1547,1004359347591520278),(1548,3959808041),(1549,7969952817076222853253),(1550,2251609940729498768813571132694564),(1552,414379000178384921),(1554,53332622319625),(1557,16577372313),(1558,134152566546579),(1559,66498447125093785481117828),(1560,17046929534),(1567,10404391531424638001170),(1569,12081004603),(1570,53331682893849),(1572,1825629815405912092242252031639556),(1574,1053962173263970376),(1576,8523726942),(1577,3837359656632179630088),(1578,436900845800652817),(1579,1112518865903722660),(1580,1144042962843959422),(1581,1031443076219551945),(1582,134152566636691),(1583,990910679573217461),(1584,140204578537530),(1585,3837359656632313913361),(1586,1031449123533430937),(1588,56628405936150),(1591,1058463022769938569),(1593,1099007517265797284),(1595,38085258972452033805811718),(1597,436871705521209361),(1598,69827176415279),(1600,9003002016999425876132),(1601,1099004215307944099),(1602,53332018757652),(1605,1031445275242553477),(1606,140204243116207),(1607,12349513765),(1608,50583239335955),(1609,3837377677625947004933),(1611,3984965149811403948052),(1612,8523309094),(1614,117110136479907),(1615,47832916992025),(1616,69825498636350),(1617,1026937274548166740),(1619,8412670144302153113621),(1620,77379812740001847326613649),(1622,8560320691627646886052),(1623,69825901060137),(1624,6678527571592448106537),(1626,14362001461),(1628,1053968221517553861),(1631,125357748199465),(1633,15301640245),(1634,14227767349),(1636,1053962173935091798),(1641,1053967671761666148),(1643,1053962173263577112),(1644,1153061708313092311),(1645,941309501624582152),(1647,8707894651364685750405),(1651,941309501624598596),(1652,121502545199136),(1653,140204578537635),(1654,98531291680774055216578568),(1655,10200981528),(1656,499958389288804420),(1657,314473646127153998485709750338),(1658,1040451),(1659,454914145604149284),(1660,572010484829167686),(1661,8523726910),(1662,860275500295274636),(1663,6308945927),(1664,7379400247656378327068),(1665,314473646016451012196487979058),(1666,117656267792451),(1667,31435650401695414199025681),(1668,47833453600787),(1669,53332622581777),(1670,16783268224415770290643333055552626694),(1671,8449581680390435315910),(1672,3837283095438514528273),(1673,8560262138234951311496),(1676,17046683677),(1677,73752887684684622807498917),(1680,314468205850267247214774861862),(1681,1026930677746671685),(1682,3837377684775725506565),(1683,69825498669118),(1685,12148048025),(1686,507911),(1687,463926292795433001),(1689,1098977826827509893),(1690,896273507364388902),(1691,544758000370906627957656387741),(1692,69823149514799),(1693,10256772556582583205911),(1694,887303694256808068),(1695,604183655912936430039031283893),(1696,98966515966004),(1697,99517413531801),(1698,1098979476296204435),(1699,14462706768784740909078),(1701,382828510462550021),(1702,540388671385284996306840201641253796888580),(1704,4058752127208773902383),(1705,3579051178260359749652),(1706,815249950388797572),(1707,468429893161033796),(1710,67076987985997),(1711,7181475932),(1712,328789163828871193),(1713,9445764404414980137129),(1714,33551455076002842580369454),(1715,463922444504834121),(1716,60480119693379),(1717,3800358068347996520473),(1718,59380608049219),(1720,101167217655848),(1721,14499438113597450928132),(1722,57181517660167),(1723,125357748199527),(1726,51683154124822),(1727,38387232159456451948437542),(1728,8412706208291128672397),(1732,47832917041177),(1736,9445804936813304217769),(1737,7416487432919978786868),(1739,138000857448612),(1740,36875964123400132092117013),(1743,122601385664537),(1745,53882177339442),(1748,50583642480660),(1750,9445795925764081000593),(1751,47834460299289),(1752,12027736551055080095766),(1754,486445941139406884),(1759,959367887847727144),(1760,9445777926760882086064),(1761,7342614845350193201204),(1763,463924643527991334),(1765,117112149622939),(1774,572010484829044758),(1775,9445804950007443751057),(1777,12080873531),(1778,75566940623005555088842956),(1781,9076770979995400216723),(1784,31435650392684366317953041),(1789,982954919705794484847643869190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440622 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218402b8caf1209 0xa430a88a9054a 0xc442004005800a 0xa9c50d4005800a) (w 0x15e0dc83408053 0x159c22789ff11cd 0x113e05287188803 0x170e2f982b1153d)) (q (w 0x21ea472c5f313b9 0x1ac00c4005800a 0x10f429082030ac2 0x694291801880d7) (w 0x1fdc2f2852e8407 0x23c628e87f691d7 0x1982035c4a900d5 0x1b9a483c59d07fe))) (q (q (w 0x250c44249138fe2 0x24663798732922b 0x317c24084af06fd 0x1e42004c69f0012) (w 0x1f3a3c8c6970596 0x24764b88b47162e 0x1e22496c1df163d 0x19b42c68d2506c2)) (q (w 0x24be6af8b990d8a 0x1c4c0eb82c11605 0x11c469249339262 0xbb2079c0f306c6) (w 0x71c106825104f6 0x104c3c487571266 0x357c497861907b6 0x40410686f8838f)))) (q (q (q (w 0x9463d38d7305da 0xff41bd87810fbd 0x26ba13dc107020a 0x1f4a0edc1db01da) (w 0x1a7c58b8af3168e 0x1f7e2878d0a88e3 0x4ea057c0af0a81 0x1d52497c06d0966)) (q (w 0x34822d7c66d0b5e 0x16bc24644218842 0xbc2246c50f0ce6 0xb9c24744218842) (w 0x102c43342e78cee 0x18d42fc858f0086 0x1f7c68347558b96 0x17e431a49558a1e))) (q (q (w 0x167e049859e92af 0x8241758a170375 0x2be057854292cb 0x25ae17c82f71029) (w 0x11242358ae70215 0xb9c210410b815e 0x143c10985d5091a 0x2bc59749759942)) (q (w 0xb9c67c8d031696 0xc7c287844909c6 0x25de3558ca1063a 0x2af405786190f39) (w 0x41c38449799abe 0x10c41c485451bba 0x17043ca87870c5e 0x261e2878417083a))))) (q (q (q (q (w 0x26266508317110d 0x17e421484c90b81 0x65455e8541029a 0x1aac28784e912a2) (w 0x41c6be85c0829b 0x15042fc87090852 0x143c55e8543015e 0x656650831d063e)) (q (w 0x3142264c2f910bd 0xac419b485f8a1e 0x239c6b286789317 0x1374273847d088e) (w 0x1b2418e819509b2 0xb9c67f84851a0a 0x217c34f850f1942 0xe5424282f90976))) (q (q (w 0xe8c01387028d93 0x123c178853f08a2 0x41c094812b0f82 0x209c0ca85df00b2) (w 0x1214682831f10c2 0x143c65082e719fe 0x359c271810a8a7f 0xbe417b86c90a7e)) (q (w 0x217c650831d0a1e 0x65427188a88217 0x217c364cca1062e 0x143c67f84851a0a) (w 0x30140fe886e90bf 0xc5c42f81d105b2 0x3142085c10b1942 0x33fc2428d05029a)))) (q (q (q (w 0xe5c2a0414d8a1e 0x42a42fcb4b1462 0x328418e831f029a 0x16ac2d984208217) (w 0xc7418f8b2f091a 0x2af20a6c50f05ce 0x1504085843107ee 0xc7405784170f2a)) (q (w 0xc7c287898919fe 0x124a210c4e91942 0x143c08387c1029a 0x1dfc3b2830e891b) (w 0x16ae17885b30712 0xe244c7c7810825 0x122433c85af0bfe 0x2bc27384dd0b56))) (q (q (w 0x26240858317029a 0x121468286ab0842 0x143c6288ca105ce 0x123417c881a8843) (w 0xc5c4c4810b18a2 0x3012244c50f1942 0x7442598697152a 0x16ae45488a30d3e)) (q (w 0x206c08384211bb9 0x328418b84890b56 0x2d2a085c9890216 0x42e287810b0842) (w 0x11f44b1867b03c9 0x111c1c184bb09b2 0xe540ca83850412 0x1234536848f0926)))))) (q (q (q (q (q (w 0x2d446508485020e 0x18b418682b91412 0x656085850f18a2 0x1c2454183f5130d) (w 0xc7418f850f029a 0xc5c0ca881a829b 0x217c4bb41959942 0x1d52210c50f09c6)) (q (w 0x8940dd821b037e 0xe0c2d987510f96 0x24429f82090ce6 0x1234536848f0926) (w 0x108441381070f82 0x3144186862d032a 0x328418e831f0a1e 0x65608582b91412))) (q (q (w 0xae45048b510d91 0x42c186850f18a2 0x10844bb88a88843 0x262a210cca1062e) (w 0x1c242a1448985fa 0x424247448d815e 0x18942f3453f88a2 0x25d40ee88af0d36)) (q (w 0x328418b886f10aa 0x12240e9810b0842 0x16ae6508311032a 0x255411785cb12c9) (w 0x18b46508c250fbe 0x8be4ba850f18a2 0x3ec14d801d046d 0x534390875b0bbe)))) (q (q (q (w 0x28241178611082e 0xc34650831f063a 0x474210846118a2 0x14fc15c8b51032a) (w 0x215408589af0a1e 0xc5c18884890b56 0x20e207dcca1032a 0xc5c0ca80fb0352)) (q (w 0x3ee085830d1942 0x1aac6ae8d990f19 0x1ccc41a414d8bb6 0x3ec17c81b70de6) (w 0x1ee2117cae5106e 0x20e229fc31d0e6a 0x8bc409810713b6 0xc40198c80845f))) (q (q (w 0x34dc21c855e8063 0x22dc22d8b5b0306 0x6c40af86f30902 0x5940188d3d09f2) (w 0x222d5c4f90362 0x20446e582cb114e 0x252464e807b0302 0x5940af80310b56)) (q (w 0x2627c86f30362 0x16ae257843d0ac5 0xd040af81810fd9 0x12e20c0c2f90676) (w 0x16be2af855d087a 0x17fe24c821d10c9 0x1b260da843f0031 0xd4221fc43f0145))))) (q (q (q (q (w 0x68c051435188b6 0x17c423a41a3836a 0x115c35288ee88eb 0x17bc44c47218946) (w 0x1d566f188868ea3 0x7ca3e0c4430ac5 0xd54673406180c2 0x88c1c781e483e7)) (q (w 0x25723efc72f0136 0x141c00c485f854e 0x1106220884c91df 0x213637988f9067d) (w 0x2556068810708a9 0x1c0a4aec1870a61 0x25744b0496581be 0x13d44aec38d0af6))) (q (q (w 0x25d620784a508fa 0x31f405787b50e11 0x1ad628586b51712 0x17fa4bbc6f11221) (w 0x7bc2fe45ff8726 0x115c251847c8bfb 0x26262518b28930f 0x199a4c5cc4310dd)) (q (w 0x1b6429289918fda 0x23e42af46d98dde 0xe8a4ccc6ef0ac2 0x16aa4d5c3fb07ee) (w 0x26b637981b109f2 0x257622b84a512b9 0x21ba4dac6f311a9 0x6943f649b78616)))) (q (q (q (w 0x696379833b0672 0xd024ddc5df1719 0x1fb419e49c18de6 0x27262758b74938b) (w 0x17bc021896710a1 0x26bc0e985a70b96 0x22042fc85fb0c2a 0x233458949cd8c2e)) (q (w 0x26642b084430872 0x2142466c6a50a42 0x169c35480870baa 0x273e440869d0b96) (w 0x1aa2043c0871569 0x21444b389d58086 0x21b434e89cf010e 0x17e42fd8615139a))) (q (q (w 0x28e2043c6171102 0x21d41c3843d0f9a 0xe8c00f81e28bf7 0x17ec1ad852b1666) (w 0x109c2db85b5042e 0x1e04331866b0c5a 0x159c42882b10e8a 0x2ccc1f2886c8bf7)) (q (w 0x17ec2f988750a56 0x214415888bf0dde 0xf9420585c487cb 0x104c30a82b109a6) (w 0x221442889c910e2 0x148404d891287cb 0x21f457580a51646 0x306404686370b82))))))) (q (q (q (q (q (q (w 0x1f2c3f0886f181a 0x134c44286ef07b6 0x2361f289c910e2 0x11cc3eb83811a45) (w 0x15fc23088710fc2 0xf96379887d0bb6 0x348c21e84a90ac5 0x13b441a81b1022e)) (q (w 0x15fc37983e509b2 0x45e43e85db17e2 0xb041f2c6110d45 0x176c5f8808f1646) (w 0x41c08a8db0811f 0x134c047811714b6 0x2724209878108ba 0x23e3f08871011a))) (q (q (w 0xc3c38382151931 0x26bc3c48193032e 0xd8c2c5844d16fa 0x1f846428a5309c6) (w 0x1aac1ed876b08ba 0x21c4269808f011a 0x6c41a0408d9392 0x21b427682f7106a)) (q (w 0x21d4691852b08e6 0x15fc04686f3136a 0x23c42884d30562 0x2364e4861510e2) (w 0x2332047cbe110dd 0x266c239887d09b2 0x23c4428c850dde 0x17dc2fc808706aa)))) (q (q (q (w 0x21c007808c810f 0x28ac0e98d2a811b 0x15fc43a8d230bb2 0x19e4224887c811f) (w 0x10f4353856700d6 0x78208ac2bf0de2 0x1764515886d089a 0x21d4691808f14b2)) (q (w 0x185443887e1022a 0x23e2bf808d102e 0xb041618dfb08dd 0x23c43741158cee) (w 0x3c4e4841309a6 0x2942047c871110a 0x171a047c08f0d7a 0x83410b88510136))) (q (q (w 0x21d4498810d0412 0x19dc226887d0e52 0x104c269835b06c6 0x27246428a531472) (w 0x23443887e1001e 0x23e04784e3110a 0x321437981b70681 0x205c17e82b11a46)) (q (w 0x21c44e484d30afe 0x43208bc08d001e 0x10845298209089a 0xac408b89b50ba2) (w 0x45439488170c2a 0x272426987e10826 0x1184046800f10e2 0x8e40e34115811e))))) (q (q (q (q (w 0x138c52987b5089a 0x3c35588710fc2 0x2cb208bc5db17e2 0x13646798a39070e) (w 0x12d400c85630a0e 0x104c3c08395087a 0x2964226878c838f 0x6dc0e388751a46)) (q (w 0x176c5f881170de6 0x134c2bf811510a2 0x23c355800f1392 0x23440b88710fc2) (w 0x23e1618570811b 0x23208ac5d512cd 0x6c40a14087810e 0x20d427184d908c2))) (q (q (w 0x21445d884ed011b 0x1bcc0c04117810e 0x45c26c81818356 0x2ec427184ed106a) (w 0x310a08bc98b010e 0x20040e3c86f05ee 0x148408b856111f2 0xac43788ac6842b)) (q (w 0x367c2d74239822e 0x8e440b8a3909b2 0x85443e86f108c2 0x205c2838a568473) (w 0x8e447c81b70ac2 0x85610a887d0892 0x6c441a84ed1579 0xac40e383408473)))) (q (q (q (w 0x45c04382390de6 0x21c3c58215110a 0x21c43f08766810f 0x85c2858788822f) (w 0x21bc64c83b704b2 0x3bc55e86190c2e 0x21d42f98517102e 0x1aac210887d19ee)) (q (w 0x1bcc37784e3110a 0x21c23088710fc2 0x19e20e3c0c7106a 0x16fc2b385a908ce) (w 0x21bc1de82bf0d62 0x19fc33d81c70682 0xb640e981e912e2 0x21c15889b7106a))) (q (q (w 0x246c44082f7044a 0x3e4160871e838f 0x160c35f808f0cf2 0x1e3207cc467004e) (w 0x349435e8215811e 0x8e627585670b1a 0x3bc07083cd0cf1 0x21bc40b82bf0d62)) (q (w 0x8e4440860505f2 0x11a423284eb09c2 0x175404388710fc2 0x148211cc1c710a2) (w 0x141c65788851806 0xb8434584a110de 0x47c090823303a6 0x119607f85d50426)))))) (q (q (q (q (q (w 0x119440b82f90c09 0x16e4178887d0706 0xf3422386770892 0x21c3f08b7908d6) (w 0x71c42885d50426 0x22121e6c69d0472 0x1ac465789c30a42 0x168c43786150762)) (q (w 0x1a5434586970b4a 0x21f411981d305c2 0x84c07f81070242 0xbc21d8c69d0baa) (w 0x205c07583b1022e 0xf341aa860505f2 0x214410982cf010e 0x2f1a1e6c881038e))) (q (q (w 0xfec3a18abd03ce 0x45423586f50f86 0x19d433b82c10f4e 0x175416788710fc2) (w 0xf4411c81c710a2 0xbe440b43d1879a 0xec61aa86050762 0x106c1c3842b1a21)) (q (w 0x1194086872b0f06 0x16e443e82830706 0x111c3398449022a 0xbc40b883b108d6) (w 0x1f841e683d1128a 0x21442ea8213010e 0x220434e8239038e 0x97e161825e8763)))) (q (q (q (w 0x7600e80250465 0x5c414186b10641 0x2a044a282f10cf2 0x8e4233858b157a) (w 0x24c43b88aeb0ace 0x743f083b103ae 0x84c2ea825f10e2 0x8e604381c710a2)) (q (w 0x368a1e6cd570f19 0xa6c3ae845d0f4e 0x27b40a887350c2e 0x119c1b08239140e) (w 0xec42b38aeb079a 0x84c2ea825f003a 0x214404388710fc2 0x3ac02e4239838e))) (q (q (w 0x5343d381170e16 0x54414c85c5110a 0x1f8412f82310466 0x176c55c82cf10e2) (w 0x21c01381c710a2 0x348c111861506b6 0x21f202ec2390afe 0x1b3c54888850ce2)) (q (w 0xe2433c82e505d2 0x1f143c386af12ae 0x1f84498892b0f12 0x844106823910e2) (w 0x22120a6c1c710a2 0xbe4108c1a91002 0x23c40b88350d56 0x1740a680e101c6))))) (q (q (q (q (w 0x176c55c86170b06 0x21c01381c710a2 0x15fc691835b06c2 0x176c04384691b6a) (w 0x1ce202ec1c710a2 0x60440b80ef01c2 0x13ac27184ed106a 0x1745bc846b09b2)) (q (w 0x176c04387e11572 0xf3202ec1c710a2 0x205a0a6c673089a 0x1e340c0c0e11a56) (w 0x1f840a6846b09d6 0x71c42885db10e2 0x21c02e802503a6 0x1ab4357841285d3))) (q (q (w 0xec408b86788763 0xb6417c881701d6 0xd842c381811262 0x940eb82e908ce) (w 0x21c43f0805d03a6 0x71c42882cf010e 0x45e049841080bb 0x2b3c440869d13a9)) (q (w 0x11a41aa805d0472 0x1ac443742e9810e 0x8341b6839e879b 0x21d42ef89bb00b2) (w 0x234518887d0bea 0x30b440b80ef01d6 0x74c0f785fd018e 0x71c42888710fc2)))) (q (q (q (w 0x22041e682e90d3a 0x7be043823900ba 0x21d44d585f90f11 0x95c090820d157a) (w 0x2f8464c808d0b96 0x3bc07583b713b6 0x1a2c5bc881710de 0x1f8430282e105f2)) (q (w 0x1a740e3885110e2 0x22041e682e90126 0x7bc0c0823900ba 0xe0c2f14087810e) (w 0x21d42ef8059073e 0x71c428811706e6 0x221411c83cd05d2 0x181417c8817010e))) (q (q (w 0xb8416482cb0f8e 0x7bc02e88810d3a 0x21e420822080bb 0xe3a02ec05d1315) (w 0x102c373862b0a42 0x262a046c6f10136 0x115c253847d0d3e 0x2144657886e822f)) (q (w 0x1a5c43f870d0086 0x11f44b189a10bfa 0x1a6c07d84b112be 0xbec3d988508243) (w 0x18140c0c8710fc2 0x7be28388e6838f 0x1a241ba8b13180e 0x11f423d89a1088e)))))))) (q (q (q (q (q (q (q (w 0x178c0e384b10de2 0x2ba44368121110a 0x45c1c7887d0d36 0x1f040514121872a) (w 0x17943ef88410346 0x1a2438688511a5e 0x274423e89630d2e 0x21f41ca84b10de2)) (q (w 0x21b20e3c69f022e 0x11641f3423985c2 0x72c42c425787c2 0x1a3434787df0902) (w 0x11dc49a825711d6 0xb2404387de84af 0x95c11c86950d22 0x11dc436869f0c76))) (q (q (w 0x12040bc8b6a810f 0x1a34349869511d6 0xe3c37780870eee 0x1002043c86d0d3e) (w 0x27846788619003e 0xd542c8858d073e 0x16d4428882f0902 0x34bc0c08219042e)) (q (w 0x21c2b38a43070a 0xe5443887e1038e 0x22042ec811710fa 0x21e436869f0242) (w 0x109c0da84230ac5 0x21641d180730396 0xb7c025802f03a6 0xd54344895f01ae)))) (q (q (q (w 0x11f434b870d08f6 0xbe425883950d3e 0x1a5c38688511a5e 0x221407d84b108fa) (w 0xe54436869f010e 0x22042ec811710fa 0x14ba043cae90242 0x249a06bc6e30312)) (q (w 0x226c17041178d06 0x5e61648d548243 0xff20c0c69910f9 0x71e11381b58e9e) (w 0x357c36286190869 0x8e60c78b80844f 0x24c41ac804f073d 0x734176838b0582))) (q (q (w 0x104c14086330f02 0x2c9418e850b0d9e 0x21ba12bc5d901f6 0xac03f42e9857e) (w 0x1fe17c898a8057 0x1fc43e80fb0421 0xaa108c4b1094e 0x56c19b84fd016a)) (q (w 0xae445831102be 0xaa05acc6f10d9 0x13f458980b51426 0x4d407f813b09ea) (w 0x30ba015c1a90422 0x21d41b8836900d2 0x6a4108808708f6 0x21ea015c07f0056))))) (q (q (q (q (w 0x1fe4d6806980ba 0x89c339853b0195 0x2a0c48f84930e4a 0x22041ec841b083a) (w 0x1f840f485fd18f6 0x3034358886d10e2 0x41c15f82ef0626 0x24d410987a4816b)) (q (w 0x2d4165894d10a2 0x82443683950296 0x221408382bf05e2 0x205c252887d032a) (w 0x32e43d84af0056 0xf643818451123d 0x21443e38c7b0036 0x2d6c53782c90596))) (q (q (w 0xafc60682f10196 0x41c436839510e2 0xac40b84a510fa 0x32e437887b095e) (w 0xac03f80b5102d 0x21ec43783950296 0x253449a40b590fa 0x1a7c3dd80b50596)) (q (w 0x11f205ac87b10da 0x103c4ba88a5099a 0x2d422b8799071a 0x21b443d869f0446) (w 0x84422b882a8423 0x1eec44081d3016a 0x2d643d886d0d3e 0x14fc18f80b10865)))) (q (q (q (w 0xe8c11b81950f72 0x1cf43168059110a 0x34bc1f881e5102e 0x21d41bf838f010e) (w 0x22042ed81cb016a 0x226c0f4885910fa 0x11f4344845b08ae 0x74c3f0886d0d3e)) (q (w 0x11ec01a835512c6 0x10f400c408790f6 0x9c010812c8397 0x144c0bb402186ca) (w 0x1092108c10502de 0xff43a986f903c2 0x29b44d481710832 0x18042b943138572))) (q (q (w 0xdb6257887686d3 0xdc622b840f150d 0x25721bac6f907c9 0x149421f43cd881e) (w 0xf4647c855d0ac6 0x1a5c0bc869f1529 0x118405a8b5a87b3 0xf5205ac86d07b2)) (q (w 0x54413d43d98f7a 0x1e9c14181d705e2 0xe1c3bf82510df2 0x84c5758b2d039a) (w 0x133453443e58bb6 0x19c41c683cd081e 0xb9e17382f087e3 0xac1fdc9b71069)))))) (q (q (q (q (q (w 0x129c3028d3e8803 0x104622b869f05f2 0x8460c7831f0421 0x1a41fd8ae90169) (w 0xc2c03f88348847 0x108c252806880ff 0x1fe03f886e80d3 0x36d42c784e70e25)) (q (w 0x2d2211c2d101be 0x2ea441a80b58196 0x17443d8401102e 0xb3c034887d00fe) (w 0x36fc53740cb9316 0x2d2212c22505ee 0x262c02e887b059e 0x1dfc08a8388816b))) (q (q (w 0x19dc3d382830922 0xbcc17887010cea 0x37407385110e06 0x2d441a830b173e) (w 0x41c212885118f6 0x262c0658401102e 0x17443d807f01f6 0x1f841ca806910fa)) (q (w 0x4e4381406990e2 0x105c3ad829b17d2 0x1642ef88710fc2 0x205c080806910ea) (w 0x21ba03fc3fb0056 0x2d621288511832 0xa6c5f48baf0e05 0x177c438807f1102)))) (q (q (q (w 0x404034887500b2 0x1d6c1fd802b102e 0x2d6a03fc7e1082e 0x74c37789110d22) (w 0xc5c1098d61110a 0xbc4187829b0622 0x1fc3b2875b05de 0xba43f08419082e)) (q (w 0x1a443a842510a2 0xfec01588170296 0x60203fc86d016a 0x151c083835509b2) (w 0x65c63d842f18a6 0x177c34f8bd700fe 0x2144015881700b2 0x21ec43683fb084a))) (q (q (w 0x1fe034887500ba 0x305409580ad0ded 0x3584251887d020e 0x5e45ad81d3010e) (w 0x6c427c81650062 0x16417480b500fe 0x21b434f842510a2 0xac40b814b0fc2)) (q (w 0x1a443a805d10f6 0xeda015cae907f6 0x87c11f40318d6e 0x1a6085889480bb) (w 0x21a203fc1951051 0x35c60340878946 0x143422e40b58c7a 0x2c9431b8c770f86))))) (q (q (q (q (w 0x35d459585b50502 0xa0c6a840cb8ace 0x4e626d846a81af 0x2ac20bcc4c10a89) (w 0x130c2a041818a16 0x5e42a34195898a 0x8fe1b4845c82f3 0xba641384a31051)) (q (w 0x21a1fdc4a312c1 0x88c150408788ae 0x37c43c742a1887a 0x2bc63e879c8803) (w 0x4e3f78012884b 0x11aa215c2ab0055 0x177459c4433829a 0x324c219443f80b2))) (q (q (w 0xaa219c5dd06b6 0x31f44bc41af835e 0x114627182270a16 0x119663e80af0831) (w 0x11f41aa84d91781 0x1764446446788fe 0x68c00c44699132 0x6dc378833e8347)) (q (w 0x7da261c2fd0983 0x25c05e84db937e 0x19a420184450186 0x14360fa802a8187) (w 0x238a288c49906a5 0x145e48689170afa 0x24241c6809b0375 0x177c2e587a511be)))) (q (q (q (w 0x14be49f802a8a57 0x5c0068015069d 0x31ec07689648a7f 0xaa076c22b0252) (w 0x147c3f641ed83da 0x1bcc2eb866b0abe 0xd9e21e83668457 0x14a22b8c1070251)) (q (w 0x145c2e586ab076e 0x82404985db0a56 0x14ba2b9c2130bbe 0x161e2e582130126) (w 0x14ac28b8be10a51 0xe340dd862d0bbe 0x161c65f85db1212 0x14a610485cb0426))) (q (q (w 0x176c65f838d1211 0x212c4ba87988b0f 0x3a4653867f0d26 0x226448489af10ca) (w 0x47411485cb197e 0x82410985db0a56 0x2d440768dc28b47 0xc7c17582e5034a)) (q (w 0x69c31686cf0622 0x1aac2d1809301ea 0x176c29585170b96 0xbfc10482130bbe) (w 0x3b6112811d0a52 0xac078865511f9 0x236c4848895135e 0x8a429480ed081e))))))) (q (q (q (q (q (q (w 0x3b610985db0bbe 0x8a6109840f0ae5 0xb9632a800711f9 0xac17281a915a1) (w 0x2252172c5df11b6 0x8a441482e50a5e 0x84c04980ed0b96 0x18c68980a28453)) (q (w 0x12642ba87d10226 0x21940dd8deb0b5a 0x24242c384ad081e 0x176c2e58cbf105a) (w 0x84c10480ed0452 0x18b45f088a281db 0x177c1c781bb11c6 0x172c39780ed090a))) (q (q (w 0x44e10980930412 0x19ac21e842114c9 0x66c15586550c4a 0x41c5fa8d468377) (w 0x3b40dd802a8453 0x24c10485cb0e5e 0x2992089c1130426 0x1bcc07d802b0336)) (q (w 0x172c39780ed0226 0x44e10980930412 0x6ee23b86ef0c81 0x84c104872f0d1a) (w 0xb960898cbf0b96 0x157c4168d9f1945 0x1bcc21e83670b56 0x10ac33542eb81f6)))) (q (q (q (w 0x3ec3798abd0c2a 0xaae15588808843 0x175c17584d90841 0xb9448b80fb087a) (w 0x176c0768113197e 0x3b610982250b96 0x13bc0b7816702ed 0x10b2089c513063e)) (q (w 0x68a0b3c5f103ea 0x13c458d416f887a 0x68e312802a82ef 0x7d61b08a931ab9) (w 0x206a0ffc1ff0055 0xab401542e58616 0xbae3118906855b 0x108621e82230bad))) (q (q (w 0x326436782091295 0x127422f81208a27 0x314441886a50f22 0x20b434e8b270a0e) (w 0x19d417880ff15d6 0x84c2dd8383022a 0x97c3fe45178baa 0x138c2368395003a)) (q (w 0x1f5440e8827097a 0x1444d5861a8a53 0x434393879f0df2 0x337c4dc881e80a3) (w 0x144063802b0d3a 0x1f5440e8b6f0c2a 0x14633a8565105a 0x207c295c2c91905))))) (q (q (q (q (w 0x12040868379018e 0x1374273845d0e4e 0x1294410805109b2 0x121428b852908ae) (w 0x2bac416869d103a 0x16ec2b6856f0ce6 0x175408a86750426 0x120445b812080a3)) (q (w 0x512090c69d09b2 0x15940908b6f0c2a 0x229c015412186de 0x484242c2cb028b) (w 0x21e4498873a8243 0x11b42a180af003a 0x2084090882709c6 0x20a43d981090916))) (q (q (w 0x20b43ea881d00a2 0x16ec2b7867315d6 0x251410982f102e2 0x1462ea81150cea) (w 0x426416820b0055 0x11bc1cc81e71409 0x1d0c08680010192 0x13ac22e84c70e4e)) (q (w 0xe1410982f109c2 0x7412f88a08003 0x84c1c2800108da 0x42441040018baa) (w 0xb3c3ea881d0002 0x19d42b6856f0ce6 0x12bc2f6802c8003 0x2c9c4b68830805b)))) (q (q (q (w 0xe1441482e90e42 0x4413802d1042 0x19b42dd838300a2 0x894575882d022a) (w 0x206a000c2130baa 0x6000802d97e6 0x1ff2028caeb1985 0x107a084cd6b1726)) (q (w 0x242446586a50a42 0xc4407f81070706 0x245c49082f10b76 0x84c2ea86750ace) (w 0x1407583d48243 0x141c59384a30f7a 0x62c0d886cd1096 0x19b4379833d0242))) (q (q (w 0x9dc14c89090622 0x256408385bb0212 0x232408a856f100e 0x17544918213039a) (w 0xe1c00e8a228243 0x79e1d287811262 0x48c048876117d1 0x4840f3820b832e)) (q (w 0x41c082810904ee 0x25642dd856f0ada 0x201c0e681151246 0x175457588991192) (w 0x14600080510426 0x1be420e801d1645 0x2faa090c77f0f0e 0x7447f41e78122)))))) (q (q (q (q (q (w 0x9340f380ad1446 0x41401e82130baa 0x745ee425f84ee 0x1e1c37c841d009a) (w 0x41412f83870efe 0x84c01e810904ee 0x16ec491856f0baa 0x7344ac8d69022a)) (q (w 0x1442bf82130baa 0x600089030002 0x1a944b98c5b0089 0x2d92028c4a708ae) (w 0x41669584c903a6 0x212c12fc30b115d 0x84c2ea8899020a 0x5fc2e042e98622))) (q (q (w 0x1c2407d8181070e 0xba4184830d0642 0x107420d87870ee6 0x16ec6b48001023a) (w 0x84c4ac8171007a 0x4542b685d51246 0x306445742e995d6 0xf5666188988733)) (q (w 0xba40a881d31a56 0x175410980010732 0xd342d242e995d6 0x22ac2538b268733) (w 0x3ec6288507198a 0x6a4163800714c6 0x175449183110002 0x2b9417486250612)))) (q (q (q (w 0x71458b83988837 0xe6634e82f9185a 0xba401586250eaa 0x107e00081150aca) (w 0xb1c44e8caf110d 0x15940008399083e 0x17544918311022a 0x106c174802b0c4a)) (q (w 0x9dc0f341158056 0x452174c23102a2 0x5c401e82e903a6 0x1754491821312b2) (w 0xba649e8544822b 0x19721ccc5d51245 0x224a00ec1dd003a 0xe142dd441b800a))) (q (q (w 0x11be44a888d083f 0x45400081b71291 0x122e0158aed0622 0x122e24581150de5) (w 0x1cc01787a319bd 0x13863798948898f 0x248c18882f90349 0x145e2ea8001022a)) (q (w 0xbe4294c9190055 0x22522b6c1b70a5f 0x6922b7c48b0a2e 0x6440085350312) (w 0x6426586f3087a 0x237c25a843d06ce 0x15bc20f82f915d6 0x40db85d50426))))) (q (q (q (q (w 0x226220fc1150de6 0x107e245841f15d6 0x13641aa8a311125 0x10f41b383c11a1e) (w 0x145c2378983096a 0x175420f857f0de6 0x12408a80010426 0x271220fc56f0916)) (q (w 0x2c9c29181b70de6 0x107c25583990622 0x22721ccc001022a 0x11be42781050612) (w 0xc441098c990baa 0x122e18582bf128a 0x149462187ef0679 0x12ae0db86f10dce))) (q (q (w 0x112c69d872d0869 0x130429287ec8a2f 0x12ac37882f90dce 0xc441cc862d0916) (w 0x211a245c2bf128a 0x23b4255c813020e 0x1b9c29085250fde 0x148e31684c18de2)) (q (w 0x148c42781b109c1 0x122c18583110056 0x84c1788c990732 0x126a245c2bf128a) (w 0x115c25186a50a42 0x1306260802a89c3 0x11ba291c9490055 0x11be1888c990616)))) (q (q (q (w 0xed405e802f00e5 0x13e42b1847b0266 0x223c41b40bd8962 0x106c0db84b1017a) (w 0x3fc11283090de2 0x204205ec2bf05e2 0x1a7c5f28c9d18ba 0x14c6858bee876b)) (q (w 0xd1c1a585b88adf 0x10c402c8be88ae7 0x24420b87610f2a 0xc542a283f50ade) (w 0x141c10583f58426 0xe6431686ef0dce 0xc4450482f11832 0x122c15f8945062a))) (q (q (w 0x8d22c3c5d50426 0x29e38480a7015a 0x1bbc37385071a15 0x1a4437786e2815b) (w 0xc2440c8b5b0d16 0xe64316831103a6 0x84c11982bf128a 0x31da2d1c5870baa)) (q (w 0x168c4138d3b06d2 0x8d405682530e52 0xbc464c83990c5a 0xc542c3848b0622) (w 0x306415f8a09128a 0x79a056c5d50426 0x28244a283150152 0x2a60568c19057e))))))))) (q (q (q (q (q (q (q (q (w 0xcd42838ce902bd 0xb2c37186eb0306 0x2d6c16c868b0d22 0x60e40983091032) (w 0x151c2fc80ab18ed 0x60c41384e31386 0x326460c862d0d62 0x8c40e982bf1412)) (q (w 0x161c05380ad0152 0xc445048c190732 0x122c15f8945062a 0x2a618585d50426) (w 0x2b610985d50415 0x139c2718955047d 0x151c0bc87ad0f56 0x2fba0c1c10705d2))) (q (q (w 0x17e463b80530162 0xfd40c185390d8a 0x2a441886b1015a 0xbc464c8c190732) (w 0xafc4a283151412 0x175410985730916 0x1754109846e8153 0x2b615f89450152)) (q (w 0x1412105c3091129 0x115c0288c0f0ace 0x84c15f82f101fe 0x4141058b610d4a) (w 0x84c15f89450622 0x11fc1d4804480a3 0x129c22b8973026e 0xb243e941378d4a)))) (q (q (q (w 0x8cc0e98d4505be 0x20fc4bf804b00c6 0x1a7c09b88470f66 0x2114184883705f2) (w 0xafc17880ff1412 0x18e2ea82130ae6 0x8d414c81a90685 0x6a407f89c70096)) (q (w 0xafc17889450622 0xc2444641378426 0x144253820a847f 0x2d8409b823f0f66) (w 0xc445048063020a 0x84c2b982bf128a 0x2a4056830b0baa 0x25ec01540518916))) (q (q (w 0x4de5728d4100c7 0x270c6218615058d 0x14409b81050d62 0xc4424580a9015a) (w 0xafc10985d5128a 0x2a6132802a80a3 0x2824109801d1499 0x18dc51d401d8572)) (q (w 0x1ebc3c087a9070e 0x21404185190f5a 0xa0414189a88107 0x2740d0880a810b) (w 0x1fc419e409d85fa 0x120c00f8b7c815b 0x41607889a709c6 0xaa09bc9430055))))) (q (q (q (q (w 0x13437c41a19a86 0xe24114877f0ae2 0x2fdc54882c10586 0x38453b420b820e) (w 0x8a6316839881c3 0x8fe2718a8f1909 0x2c540be4265991e 0xa664a283dd01fe)) (q (w 0xaa154c2a90055 0xa9c01541f183e2 0x806100802a854f 0xaa0fec1fd0055) (w 0x189c01541eb83d6 0xc5630f802a85bf 0xaa137c26f0055 0x1ec015426784ce))) (q (q (w 0x9ae135802a80f7 0xaa134c2690055 0x24ec015426d84da 0x1e603c802a8687) (w 0xaa1c4c6210055 0x954015426384c6 0x1de03b802a84ab 0xaa1fac9950055)) (q (w 0x26f4015446f9326 0x3de07b802a8907 0xaa0dec1bd0055 0x1b0401542db85b6) (w 0x14e6399802a8a0b 0xaa2b8c7f90055 0x3274015415782ae 0x168e46b802a8b0f)))) (q (q (q (w 0xaa2d4c6d70055 0x26cc01545ad995a 0x16d6699802a8b5f 0xaa29bc5370055) (w 0x358c01545bb9372 0xb1e163802a8b8f 0xaa2ebc79b0055 0x195401545dd8dd2)) (q (w 0x66e0cd802a8bc7 0xaa003c0070055 0x197c01545a18b42 0x17d6424802a8bcb) (w 0xaa152c2a50055 0x2d1c01541c5838a 0x5ee0bd802a8bf7 0xaa2fec90b0055))) (q (q (w 0x1924015460199be 0x187e48e802a8c37 0xaa014c0290055 0x23a4015447188e2) (w 0x189642f802a8c43 0xaa313c6290055 0x4c015406180c2 0x59e0b3802a8027)) (q (w 0xaa263c4c70055 0x103423c402b876a 0x7ac42c43b58812 0xa3414380a88813) (w 0xa2414780a8850f 0xd42143c2870dc6 0xd4468d428983fa 0x2312146c1fd03d6)))))) (q (q (q (q (q (w 0x204223cc26b0c36 0xb82314c2cb03fa 0xd42144c5bb0512 0x306a315c1fd03d6) (w 0x10ac19c463783fa 0x22dc14484808c77 0x19260cb86108c83 0x19560ff81f110cd)) (q (w 0x169232ec6151731 0x30ac376465f9552 0xd3c1a980510446 0x7a40f88b0d069f) (w 0x34ac1f583e907be 0x28e407c8a3087bf 0x1ac4271830b1386 0x71460282dc81f3))) (q (q (w 0xf7c3df43e985f2 0x1134071846c87bf 0xafc2778ba681c7 0x176c1ad878c87d7) (w 0x1a662f78c72889b 0x21ac353c91514c9 0x1afe06687168d7b 0x2d61f686b90169)) (q (w 0x2b61de80770159 0x912360c1d304dd 0x24c4129424589b6 0x115622a841284a7) (w 0xcf226dc2df1689 0x1b5e15a81ad15ea 0x1782374c69b1009 0x27d462c80490c46)))) (q (q (q (w 0xdbc687836d0dd2 0x12bc21e869b0bda 0x188e21c8dc08bc3 0x17b448b83610fad) (w 0x10f415083cb0baa 0x238c02583550952 0x288c0968473121a 0x203c07584ed12b6)) (q (w 0x227448a886b11a2 0xe445942a194c6 0x58447140398a46 0x24341c580530702) (w 0x94452286a30efe 0x66c29189170622 0xe4468880f057e 0x21ac48286f30362))) (q (q (w 0x17ac62c4161922a 0x9f448684fb09e6 0x234440788e30416 0xd8637981b10072) (w 0x213c6a581611165 0x245443589050542 0x161c0b0ca63113a 0x88a150ca63113a)) (q (w 0x2a7c0e98355131a 0xb2c27882e108fe 0x18dc1a887cf18be 0xf2e34f843d095e) (w 0xa2c374c31504dd 0x261c146847f10ba 0x41c48684a308ae 0xf2c47180590256))))) (q (q (q (q (w 0x10ac379869f122e 0x245443581610542 0x1fca150ca63113a 0x128c22b89870a96) (w 0xbc4486866701fe 0x41098c0b0c5a 0x17840d1819b11c6 0x47445982bf0542)) (q (w 0x245443581610d3e 0x10ac3798a63113a 0x40c06e81268003 0x66c02888b28207) (w 0x22740b0c91510d6 0x84c49642a194c6 0x11e21e5c5db07ca 0x2cdc427842b00f6))) (q (q (w 0xe342f5890518b2 0x238c1e58223079a 0x245443588d1101e 0x24340008a63113a) (w 0x9c38189ba879b 0x74c1f743e58b16 0xe7c1c181c90942 0x3fc34f845707ca)) (q (w 0x10bc09580c9120a 0xf3402c8a230c62 0x243415089170bb6 0x18542838509098a) (w 0x9cc0bc82390a86 0x234440786af09ba 0x298c44e891510d6 0x15120bcc4bf0002)))) (q (q (q (w 0x49c3c782e902e6 0x12543d78b231446 0x150c041878e8473 0x11fc26c86530a8e) (w 0x234447184a514d2 0x1462041c90d08ae 0x2634676417382e6 0x254407e802506be)) (q (w 0x16409580c902e6 0x1c8c3c082390106 0x5e424a87af0826 0x241434f88d10002) (w 0x227448a886b0bb6 0x2984320408394c6 0x3f426c8587018e 0x238c3c78c450a8e))) (q (q (w 0x31ec0958059009a 0x1c8c48a886b024e 0x241434f88d10826 0x41c04140c9913a) (w 0x298c00081790192 0x180434a81448107 0x3242dd87ce8193 0x298c44e869f090a)) (q (w 0x20c48b80c98346 0x75c2004083920a 0x3f627185db0866 0x1b1407586b1061d) (w 0x1e2407e84d3178a 0x352c27185471922 0x10d43bc876d0106 0x234440781790826))))))) (q (q (q (q (q (q (w 0x2274000891510d6 0x4540cd408394c6 0x357c36289170bf2 0x245443584e30d5a) (w 0x5ce531889d0002 0x357c1aa84d90c81 0x245c2ed861708c6 0x1a7c48a886b0192)) (q (w 0x298c44e8173120a 0x245c2ed8bc082e7 0x19bc23589050192 0x151c1fb83f30d8a) (w 0x448a886b09ce 0x5cc0418a63113a 0x24541b0886a8003 0x21ac01c819a8107))) (q (q (w 0x1bcc000818b122a 0xd5466d403994ca 0x32625189890ac6 0x1bcc34f86d70011) (w 0x324c070878c8013 0xd6c219805909d6 0x203c004890506c2 0x21ac48b85db11a2)) (q (w 0x9f2004c0390d4e 0x203c2768daf0866 0x1bcc48b818b11a2 0x401c86a710d6) (w 0x41c0a7812882e7 0x238c02c80c9121a 0x5cc48285ab0d3e 0x176c0c58009109e)))) (q (q (q (w 0x1a9c43586f3122e 0x30c2004c0010072 0x30c2064c00909f2 0x32448284330106) (w 0x2344407800909b2 0xe4353886b122e 0x31c204400994ca 0x139c499802b0c82)) (q (w 0x944113830309b2 0xff420c841d175e 0x203c34f8c1903ce 0xae45986b111a2) (w 0x89c495824b17b1 0x324c6488d5d1abe 0x1ac4015890509c6 0x176c468880f1166))) (q (q (w 0x34a015ca63113a 0x48c0928703032a 0x358411b82310862 0xe61e78197031e) (w 0x317413780790f9d 0x1e54182803903a6 0x106420b8baf04a2 0x161c60c82bf03ce)) (q (w 0x63c468880f0d3e 0x213c45985db032e 0x9d420c40398326 0x162c1198bf5046e) (w 0x3c5bc8125169a 0x10ac4598039120a 0xac35782730c2a 0x176c0c588d1101e))))) (q (q (q (q (w 0x64c4278a63113a 0x24000818f032e 0xa8448b40018d7a 0x17b422240018002) (w 0x198c1378405016e 0x68c377842b0cce 0x66c08a862d03fe 0xae02185c48013)) (q (w 0x31ec0c182b9110d 0x9e402081e7032e 0x1646b5880317ae 0x198c21385ed1146) (w 0x1442b9862d0cce 0xac08a85d50426 0x68c00486ef0856 0x34341e540098002))) (q (q (w 0x22bc15c8b5d11ee 0x84c2b988870fd2 0x2fb43ae402b8baa 0xec026829b04f6) (w 0x1cd411981510462 0xe62ea82130ae6 0x123c1ee81750f41 0x8b45db8109020e)) (q (w 0x19dc0e68573009a 0x84c33a85b90582 0xe1c0838c7a8107 0x8d413c812103ce) (w 0xb042dc808317ae 0x84c0e685730cea 0x62c283856e8107 0xa0c19e86e70e02)))) (q (q (q (w 0x2514178831102e2 0x20e31682130106 0x1060208b2d100d 0x1bbc01582cf0105) (w 0x175408a842b0002 0x1112015c04100a2 0x79c3348403014a 0x35ac1c88bd704f2)) (q (w 0x84c112839500b2 0xac01c40838c5a 0x1bbc08a80410106 0x1fd2015c42b0002) (w 0xeac1d7800d002a 0x100c05a86bb19d6 0x19c40dd85b10522 0x11dc04d86ef0446))) (q (q (w 0x2fbc0c585228073 0xb7c62640838622 0x336424f82c7016b 0x291405288db0fe2) (w 0x228c15f88b50d46 0x1bbc112842b0072 0x1aec05a40b78136 0xc44488849f058e)) (q (w 0x77c185883f016e 0xe437788df1146 0x79a05ac2250856 0x342c13b818b1706) (w 0xc445eb80830a46 0x1bbc18886e70a0e 0xb8417f40838136 0x2444348867d0672)))))) (q (q (q (q (q (w 0x10ac0e986ef023a 0x132c3fb40b7844a 0x161c67580170286 0x1f9c2eb831505fe) (w 0x10ac11281ad037a 0x32604d86ef055a 0x20e441d82bf0d45 0x141c63087f681a7)) (q (w 0x34a084cb9f0616 0x324084884b03be 0x1fc419180a5055a 0x16404180b7064a) (w 0x1bbc08e81d3016a 0x10ac01c8cbf0136 0x30640f34083844a 0x20e43ec8d61181a))) (q (q (w 0x2941568109107e 0x342c0f340b58136 0x1f646b08c0d1832 0x141c5cf883f1072) (w 0x1bbc05a87f10dce 0x89421580390136 0x13643208004816b 0x16d42a18c0306fe)) (q (w 0x19f4283818b05be 0x1b9c29182c70d22 0x2de04d86ef1222 0x134406c87630029) (w 0xb5c0b2815b19fa 0xab403b80c905aa 0xc943f883230656 0x2d440482ff016e)))) (q (q (q (w 0xac04d80390106 0x408e86ef0856 0x11fa004c009044a 0x6a440d402b8c56) (w 0x230a041c309000e 0x117423280650aaa 0x19620982bb0f6a 0x1f2c18982170c69)) (q (w 0x119405780910df2 0x349c28581810506 0x79a032c7b500ca 0x10bc4dd8d6104ea) (w 0x2efc5b386c48123 0x2de0788b22816b 0x20ca064c51d1085 0xafc294894505ee))) (q (q (w 0xc443f888390372 0x13044f1884681a7 0x158432185070a42 0x10ac069833d11f2) (w 0x1bc4571883700c6 0x20cc004881281a7 0x2b8c41b82f705f2 0x34a06cc84f01a6)) (q (w 0x20da069c84f0012 0x4264198ae3026e 0x23ec4a040d381a6 0x204c06c884f1002) (w 0x32bc41c40d381a6 0x20dc06981371066 0x1bcc1b340d395c6 0x35142fd89a481b3))))) (q (q (q (q (w 0x211a090c1f105f6 0x11dc207884f045e 0xb7c21c8990824b 0x1b9c35d88430a4a) (w 0x1bc404d8911093e 0x204c219883e82a3 0x1f64031803902e7 0x138c11280d31076)) (q (w 0xbe440940398856 0x1f641ad843304ca 0x5d627185db1076 0x1e142ba8511013d) (w 0x211c406840f071a 0xbe40e28825066e 0x10ac069822309c6 0x2e2407e41798d56))) (q (q (w 0x32440c5892b0a8e 0x1f6440981431926 0x118428085db1076 0x3f62718d5f03ea) (w 0xc442c58c1d0d9d 0xbe40bc86b504ca 0x1ed422880fd023a 0xe442786ab157a)) (q (w 0x176c069883b0fb2 0x20fc2718d5f03ea 0xe6572883702ea 0xd6c4278645107d) (w 0x1b145e086ab0d62 0x1ac441c40fd81a6 0x54449b866682eb 0x54621586f30136)))) (q (q (q (w 0x20e45bc8c1914a9 0x198c111883f06b6 0x20ec18886cf0c5a 0x5d430c8d5f0de6) (w 0x3f430a8151109e 0x34c01c85db0856 0xbe4210817281fb 0x10ac07e81a5067a)) (q (w 0x20dc069883b0fb2 0x3f601c86f315ca 0xbe40c586311025 0x1f640ba81a5067a) (w 0x54637985db1076 0x54441f84210679 0x54621586f301a6 0x5ce23088dd0a51))) (q (q (w 0x20fc42786ab0c61 0x6e421088130fe2 0x5440b9818b036e 0x1f6401c80fd09b2) (w 0x2b9441b80d31076 0x1aec42140398bb6 0x66a07ec911093e 0x20dc01c884b01a6)) (q (w 0x33c45b1403995ca 0x212c225835b1aba 0x30342b280930cf2 0x20ec1db82bf17c2) (w 0x1aac01c88330816 0x54611780d3024a 0x15d436783111099 0x20fa0b9c6ab0c5a)))))))) (q (q (q (q (q (w 0x19a421e883902a2 0xac4069840b02e6 0x54637980391066 0x54417b8ae5106d) (w 0x3da0a8c0391066 0x51a07bc1050316 0x2f8412c82810bf2 0x5444e188391932)) (q (w 0x1aac069883b0fb2 0xedc33f8120820b 0x102c57288371072 0x49435580391066) (w 0x416082881301a6 0x1ac43f889c30885 0x19a430a883901fa 0x26c37785c50806))) (q (q (w 0x102c1588105109e 0xe606980391066 0x1b42ff87850fe9 0xa9c0b340d38726) (w 0x41622b88d281fb 0x179a064c0c90fed 0x1440cd41218346 0x20e40848ae5106e)) (q (w 0x1c8403580448213 0x49647c833c80d7 0x251416f83150191 0x326377831107f2) (w 0x18b405e84c105e1 0x232c4bb841f0426 0x1bbc01c82bf0192 0xed42a7833c817b)))) (q (q (q (w 0x266436c86db0193 0x1ae4421843909ee 0x2f433e868f0d76 0x1bbc01c88451072) (w 0x12bc0e540bd8856 0x28ec03588471a02 0x1b9c47c862d0136 0x212c01c88450ac2)) (q (w 0xf42035c6ef0212 0x12bc21e88e50b86 0x340404641518dde 0x211c255849302a2) (w 0x1ac283851d0a42 0xac401c88450986 0x231a035c0bd1066 0x12aa046c4b105fa))) (q (q (w 0xbbc07f808d09c2 0x1fc441c88f9057e 0x20cc03583110646 0x1ae01c8845017a) (w 0x204c17b80091065 0x211441b806308e2 0xc2403586c70072 0xd7c4f340639072)) (q (w 0x1fac0a386fd107e 0x40442385070a16 0x176c60c820d07ae 0x2f844ed8c99195e) (w 0x20cc409822f04b2 0x211423882f705f2 0x212c18488370072 0x2d3c3ec883b0212))))) (q (q (q (q (w 0x21a035c063109e 0x8bc24588470f32 0x1ac23882f71066 0xe44228309106e) (w 0xe641c8063109e 0x18e17e82f910a5 0xc3442a82f7110d 0x1e1407c890c80d7)) (q (w 0xc4434f8945120a 0x187c29481eb069e 0x30ac0d48d2b0992 0x10ac41882f9038a) (w 0x203c45982bf0002 0x245443582cf11a2 0x2f60d88038811b 0x23668c808d0071))) (q (q (w 0x245a07cc2f90c3d 0x3e4418408d811a 0x15b207cc69f0002 0x441882f904ca) (w 0x176c07c890506b6 0x21ac04688e3122e 0x77c0a64001922a 0x236271823f08d6)) (q (w 0x207cc69d0a55 0xe2000ca6502c2 0x103c069410989f2 0x2f2c53640d3895a) (w 0x5360ea820d135e 0xe20a8c35108f9 0x3ec43141618356 0x5ce478800082cf)))) (q (q (q (w 0x5d622b84a518b5 0x11ca0bcc30b10a9 0x138c07581530046 0x55c2fe40238326) (w 0xb1c21583110fe2 0xef20abc6b10c2a 0xb7c2918b45191a 0x1fc416386ef13f2)) (q (w 0x55c36284d90bfa 0xc2c01c82bf0d62 0x2b40ad415790aa 0x1bbc215832b0646) (w 0x462056c615058e 0x54414580a1094a 0x168c0b1819d0f92 0x1a7c2c3864102be))) (q (w 0x270c362886109b2 0xe4358857f015a 0xa1c1de40a18616 0x1f2403c815b066a) (w 0x31740a280f90d22 0x28443386550d3a 0x2154185803902ae 0x143)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2080894),(2,140751716917332),(3,10738114613),(4,69275742445593),(6,128657491853445),(7,6107602964),(8,1153051262348558505),(9,8043591157540055138444),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(14,31435871794162691050119192),(16,97926090784102505085403161),(17,3579051178260158431257),(20,1153051260939215017),(21,9002984002600916394149),(22,12080840728),(24,9076843043631986950203),(28,1277980),(32,125351238115335),(33,15638241382),(34,13423403111),(35,1144045712696524903),(36,14362927207),(40,6912696361),(42,436889297707253777),(43,1153022671488950368),(45,653663775507530689626870317060),(46,55617081744409742328004710),(47,9740205152083120300036),(48,8560118009301034016901),(49,101715093651496),(50,778599035955807758868416209728753886632429223234578202628),(52,963869284827406388),(53,101708718211101),(55,756688309946753156),(56,900803498022609028),(57,900812294115631236),(59,10537279629),(60,10537246853),(61,13758603405),(63,963853891664617496),(65,86317367468056),(66,7449518127),(67,7933059328375423500347),(69,9445795944457456451686),(70,257522057127355560221483540486),(71,67076786659347),(72,240184851062620271710757396486),(73,15369789542),(76,15772442726),(77,17114718310),(78,972895728354713753),(79,9076870068534930620518),(80,631423775799560791067064016936),(81,11678236816),(83,2109484501656279731310638076723206),(84,96768433094796),(87,53332622934033),(90,534854476772670757686244450345),(91,3579051185407789309969),(94,10805313564),(95,12819243169),(97,5192886188118604533578424067612769),(100,42540245359911583035477878971670331488),(101,144297005627761394798832632867420725854224),(105,7933005268139209949286),(106,14362566807),(107,468430992672546863),(108,120959769190496),(112,46730922057736),(113,50583239368723),(118,7046766631),(121,31435797966661145585754117),(122,9076843043636752203878),(123,6493690809842418384921),(124,15369412771),(125,8523620439),(126,125907571646617),(129,391830761713639443),(130,968391031363125350),(132,121510329843740),(133,69825498636340),(134,10256777042040805589010),(137,69825498677279),(138,60480052535337),(139,120960776315059),(141,262470492258837264976979705860),(144,134155787862118),(146,1153025970024071264),(155,1482921),(156,436899197338927172),(161,990908476992716841),(162,15369412786),(163,21103746043025664333762015100636700678),(166,468403501056417817),(172,14831755317),(176,88520954478620),(179,963862687757639720),(180,247617327481424532669510918150),(181,463918595274334231),(183,77379443782593026330927200),(185,9445858986051112845408),(186,125908511531209),(187,70730314867715269238456372),(188,11274616861),(189,1062954527232393377),(190,468430990793400343),(191,53331481927712),(194,60453338465722317271195801),(200,184663529318694929),(205,15369412710),(207,15905841244),(208,12148088985),(209,1941733),(210,12752191584),(211,9076870068534930358374),(215,127558718357668),(218,1328587180855132166),(219,10805780576),(220,10805715040),(224,549494685379813411),(226,12147957893),(227,252553672100155831744236429318),(228,2109583546532046639790623922790416),(230,2550341651),(231,11476992167),(232,117110337872050),(237,29139809804293),(240,119989614136321549866778630),(242,9076870065234516426854),(243,220701672521990150),(244,99516876472360),(245,12148056227),(246,15369281699),(247,1004359347591594057),(248,12148088997),(249,941360630995689542),(250,55531511914573),(251,95668720124007),(252,9445723876418326364256),(253,8560320698775009304709),(254,12148056197),(255,15369412773),(256,15369281669),(257,9445705861470262386784),(258,11476983911),(259,1026919682362613907),(261,252566065287064982254401036294),(263,970576426671518795110937862179),(264,69825498177561),(266,166075077070129205985471083462174250680324),(269,10847144907794660253730),(270,92919941062758),(271,96218610196582),(272,95668787273890),(273,15638012006),(275,15053092658833045274690),(276,16039862313),(277,71335183637425651043844192),(290,70124486732196820519288935),(294,463910896545333273),(297,163427127944198059677922148356),(298,15772016811),(299,1416263395516071695166874785623378915152232454),(300,8523595835),(301,125906229469350),(303,15301640221),(304,860218),(305,15906152589),(306,55617265892057517988159556),(307,129754184630436),(308,1062946280492531852),(309,129754184630412),(310,129753781928076),(311,129754184581260),(313,7248552027),(322,97318054715554),(324,1098995421228212402),(325,125357748953229),(326,73752887684684622136254629),(331,1026920232185438308),(332,67103352950382863124512809),(334,21762362033678585266511876),(335,11879653534),(338,140750240522409),(339,1450153),(340,1450129),(341,15302271076),(342,140753461944465),(350,29139474259987),(354,130307497607301),(355,1148547660103524449),(358,75566940623005555088785588),(364,12349513892),(365,125906430894258),(367,1941709),(369,69217792367483099658092646),(370,10200784920),(371,423386197956804630),(372,105785658232683075817701406),(373,77380255538428507475165389),(384,463926291855646756),(394,1941739),(397,69822948040727),(407,15906611327),(417,1062978166732472460),(422,108312768168068),(425,124805442584708),(428,262473817026188621641226010630),(430,7342272559683012468761),(434,11953868503918762827780),(436,61030076661810),(438,1031444725486919776),(440,534855084592973564704562069557),(442,21102833195925777165276191939100721156),(445,19948973277232295430979588),(446,116561655931021),(447,1026932878649892996),(448,77379665139024360343650400),(451,179226167279687),(452,15906726117),(453,179227241136199),(454,118210990497894),(455,14362935495),(456,1049464070926041191),(457,128106594902118),(460,7382818857),(461,17044376592404),(466,980480551227206587906200436742),(470,1098999269787607193),(472,217711557312578),(473,74357129229057803381031049),(483,128108473950310),(485,255046176642897882153729859590),(489,38385830008717125638815748),(490,15302295652),(491,4685932394322898264090),(492,163421989345381918547839754260),(493,1824016129241743426),(495,6678451021944930205768),(499,73753072170139758412529829),(500,134152566546490),(501,53332488445983),(504,604180029098584093054137581665),(506,99517145071752),(509,9076798001594171441248),(510,1783450743219552262),(513,1153052362061488304),(515,604183655912936430036950655113),(516,108314043392146),(517,15637749862),(519,16577650790),(520,968391031296270489),(521,1783483732595408962),(522,33551602663442039668285479),(525,140751716122676),(526,1841997538375368710),(528,110511723954272),(529,17946687563788351765350593908302725124),(530,172883715272948066174305816511253284372486),(533,177),(534,8560194570494699405465),(536,1513254010118275088),(540,14027432032),(541,47832916869145),(542,14027399264),(543,3726625152843020312601),(544,905316444572622988),(545,14026940512),(546,941364485729419361),(550,2048733842747781322038237747789828),(551,43827361287581155373293572),(554,262470492332660276116620591122),(558,1769972933713297474),(562,970583378695953354829416611846),(563,73752444949314398782816357),(564,1026930678283706420),(567,8449514106052442112136),(570,8449599694788474773668),(571,17114783846),(573,120960776315076),(577,125906430795912),(578,15369412755),(579,131407277514854),(580,104464947347609),(582,240188780772532808756005896198),(586,1806001730732261442),(588,15235047526),(593,119311441764448),(596,119311441666144),(599,119311307448416),(600,119311307055200),(602,119310501748832),(603,16040943718),(605,977398780306587745),(606,977397680794959969),(611,584376917515825243798233022601),(614,9076793500193768792262),(617,4021867644610805334082),(621,1067481769178365992),(623,572010485097168925),(626,436899746289025041),(631,53332488216599),(632,121510733455456),(633,121510732996704),(635,121510330736736),(637,121509793472608),(639,995415378645057633),(641,995415378645057565),(642,127558718357685),(646,15369314469),(649,609134810942697999217453416507),(650,12913153249393756520478),(651,262468981064669255241939746839),(653,122610245099616),(654,140202699612256),(655,122610244640864),(656,140202699579488),(657,17181425824),(658,140202699120736),(660,12349341792),(663,99516540985440),(664,1144036915529629793),(665,1144036915261194337),(666,1144036915530088606),(667,15369535657),(668,17181376672),(670,140203773485158),(671,128657491853511),(676,122610379333728),(677,122610379268192),(678,122610378874976),(679,122610110439520),(680,122609573568608),(681,121510599204960),(683,141302076940384),(684,121510061940832),(685,9445732885817342951520),(686,9445732885817342558304),(687,9445732885816805687392),(689,9445723876418527690848),(694,12147957856),(696,129207985545362),(697,57181517406246),(698,16040452198),(701,7969961829224621981798),(702,1031442525658071142),(707,14295670947),(716,1153025970292392088),(717,1053962173263757483),(719,9003074085041038721126),(720,1062975419295539302),(723,1062977070777794724),(724,134155787903078),(725,9445723874768790487136),(726,1044961021927202980),(727,110513066680473),(730,134152566751365),(733,16376045731),(734,109962437927015),(735,134701919838310),(736,262470491963644309505084358662),(739,1153047412648313001),(740,9003074083389892231270),(744,110512261349529),(750,1153052362329628774),(753,125908377215078),(754,1099004216314503270),(756,1108014716520022118),(762,1062975420436389990),(768,1062975421309165701),(770,15369437365),(776,1765480877145587718),(781,1076490069018542220),(784,130306759360596),(785,9445777926760680521824),(786,905324691513966745),(787,1067479020399394868),(788,73752592523251050305855650),(795,972894630990749829),(796,3984965149814021595204),(797,17181425848),(799,8781695138458540515430),(800,1098999269653250229),(803,8449568150896902185082),(804,118479416232112182033326086),(805,1108014714238320742),(807,8191322758109136601190),(810,99516876095528),(812,7933005282983690838118),(814,1067410293069783075),(815,604183958513249628682848051285),(844,1099007517063979172),(849,19949563645109044401799172),(852,9003074085041038983270),(857,544517586435401577992574348369483201396754),(858,314466089824223028441635815430),(863,14757800630218742456341),(864,129754184384549),(868,77379443782593024921575520),(874,609115466211145302228894818329),(883,1153061708313116862),(884,129204428767372),(886,74357498213472274188902502),(888,17249067104),(889,2105440),(892,14499438098204019703812),(893,47832111562777),(894,1825580282690812405835944039596036),(895,14794586003383372529668),(897,19948788832312304915841028),(898,5192871330118640441310702235492448),(900,13903864545800483934175238),(903,3350793),(904,3219725),(905,30529029805961730265759748),(906,144295842330118956928087767470562292736006),(907,14757800630218742456338),(908,31132275104545097275015172),(909,15052948535398095282194),(910,3763523139640452431888),(916,3252503),(920,3219739),(922,499956736397221924),(923,3350811),(927,3318049),(928,572024226845114394),(931,3285285),(932,163423802697231364241838096388),(933,3350821),(934,21103563402291030491521309228341968900),(936,1049437680566042676),(940,3350827),(943,468418894219214865),(946,3219773),(950,3350845),(954,9003074083387744747622),(956,3252549),(957,3285317),(960,3252551),(962,9076766468696171503718),(964,262470491963644302907209203716),(967,32039854998554296940249104),(969,163425918354255128197714804740),(972,968391031362732128),(984,3984965150914137309189),(986,572024229395660831),(987,53328394526740),(990,184665178854596613),(996,756693807639068712),(1000,1026909785281298532),(1005,454892702778204165),(1009,38387305919409498479984711),(1013,999917329072070758),(1014,1450142),(1017,8191327264458147430550),(1025,360328107062009881),(1029,65289927187899670831825049),(1030,11678261401),(1041,140750240227424),(1054,810737003167514676),(1062,855785096082735200),(1068,108312969625746),(1076,7969961829224554684475),(1081,1053962173800874068),(1084,53332622417941),(1087,8560320698775345209508),(1089,1053962173867958469),(1093,4161183766),(1096,10604380207),(1099,73753109117679898526916813),(1110,9445804950007913455774),(1112,69824827318297),(1116,138003206545604),(1117,8707894651364685938852),(1127,7416383839136856023180),(1130,9445795925764081000544),(1136,1071965574308085862),(1143,9445705857618749947999),(1145,756693258285949060),(1146,14228553812),(1148,11678261344),(1159,51682885550105),(1170,8412616068120403681338),(1172,135804183290052),(1174,3837377653436489867269),(1175,7859218300091782922393),(1176,14647012050793696116740),(1180,9002826357366263160900),(1186,56629009989673),(1187,6577340475),(1191,1153052361323290800),(1192,53332622442525),(1193,9445543710440515960984),(1194,14647120164676905934871),(1204,75566055071195379099230367),(1205,101716972601368),(1207,572010485164728352),(1208,134152768102547),(1214,1153052362061512873),(1216,1049448671051579432),(1218,89070240825402),(1222,56631627382820),(1223,1472735358306844738),(1224,1153052362329948318),(1227,27204003916433218269806615),(1230,1153022671019311249),(1231,574473094970082794893888233608),(1232,1098999270056067285),(1233,125906430894243),(1236,4161183782),(1237,490949539156008968),(1239,3557064724),(1240,8560320698775009566884),(1242,1062960024790573152),(1245,328785315336847385),(1247,8560118009301034098824),(1248,101166882226272),(1249,67077457846357),(1253,70125667490469417988964485),(1257,1062977070777671843),(1260,207996898847158477818741964804),(1261,8523309078),(1263,75566940623005555088785586),(1267,499958389490360388),(1270,59380540940324),(1274,1099007517265797316),(1277,604186074354943536047022768328),(1278,73752924596188818204934349),(1280,13958232696298328957006146992294903812),(1284,409607),(1288,328785314464317460),(1290,15704875175),(1297,328785314934104084),(1299,3578997135614385790996),(1300,454914145604149268),(1302,3726679198787327729689),(1303,3579096243393221804052),(1304,50583374045252),(1305,3579051196402905620505),(1308,50583374045204),(1309,60480052568134),(1310,1153051260939010159),(1314,47832916967449),(1315,9076766473646993752159),(1316,414377898519330836),(1322,33551602663466231138893870),(1326,51682885484569),(1331,3837359656632314044433),(1332,1098999269787607241),(1333,1112510068736827588),(1334,3557081110),(1337,3837377660033761067016),(1341,88517196349520),(1342,53331682893845),(1343,8523595838),(1355,11274723368),(1358,140749300826175),(1359,633895425966095133300089233584),(1363,131406605836410),(1367,131404458352762),(1371,9076798002144061104275),(1374,8523710556),(1376,486445941139071012),(1378,8560262142083443769353),(1379,1153018272972800153),(1391,454892702174224403),(1394,1278005),(1397,60480052568105),(1398,56629010014249),(1401,117110337872019),(1407,414377899861417989),(1411,14610226646838981910546),(1414,128657491853370),(1420,4058752127208035762198),(1421,1053962173263806516),(1422,50583239565331),(1425,436871705521192977),(1426,2576128492272046993798200480104454),(1432,2576128492272047016320048250077190),(1438,1677885447),(1439,436896998315237401),(1441,53332421550100),(1442,1053962173263708200),(1448,8523374642),(1450,1926992330709070757955680631570436),(1453,117110136520868),(1455,427859558866821140),(1457,21103969149531304465220683371974770718),(1462,134152566751269),(1465,3837233542096906035205),(1468,6107603012),(1469,6309484598225279606834),(1473,2147688455),(1476,572010485097603104),(1477,8187830331),(1479,56629010063401),(1481,468400752277372933),(1482,436899746758762513),(1487,53332622417945),(1489,184663529318678545),(1494,468400752277348360),(1495,3837377657284981891077),(1497,9003074083389556687011),(1499,247607957051727731906119254020),(1504,486445941139406916),(1508,6174711875),(1514,3837251568591855493145),(1519,4686022466315714117658),(1520,8523726907),(1524,91882199420667274262085640),(1538,99517815881786),(1540,95668787273893),(1542,3959676953),(1544,3837386685926659637270),(1547,1004359347591520278),(1548,3959808041),(1552,414379000178384921),(1558,134152566546579),(1567,10404391531424638001170),(1570,53331682893849),(1572,1825629815405912092242252031639556),(1574,1053962173263970376),(1576,8523726942),(1577,3837359656632179630088),(1578,436900845800652817),(1579,1112518865903722660),(1581,1031443076219551945),(1585,3837359656632313913361),(1586,1031449123533430937),(1588,56628405936150),(1593,1099007517265797284),(1597,436871705521209361),(1598,69827176415279),(1602,53332018757652),(1605,1031445275242553477),(1608,50583239335955),(1611,3984965149811403948052),(1612,8523309094),(1615,47832916992025),(1620,77379812740001847326613649),(1623,69825901060137),(1624,6678527571592448106537),(1626,14362001461),(1628,1053968221517553861),(1631,125357748199465),(1634,14227767349),(1636,1053962173935091798),(1641,1053967671761666148),(1643,1053962173263577112),(1655,10200981528),(1657,314473646127153998485709750338),(1658,1040451),(1659,454914145604149284),(1661,8523726910),(1668,47833453600787),(1669,53332622581777),(1671,8449581680390435315910),(1677,73752887684684622807498917),(1683,69825498669118),(1685,12148048025),(1686,507911),(1690,896273507364388902),(1692,69823149514799),(1702,540388671385284996306840201641253796888580),(1705,3579051178260359749652),(1710,67076987985997),(1711,7181475932),(1712,328789163828871193),(1715,463922444504834121),(1717,3800358068347996520473),(1718,59380608049219),(1720,101167217655848),(1722,57181517660167),(1723,125357748199527),(1727,38387232159456451948437542),(1728,8412706208291128672397),(1732,47832917041177),(1736,9445804936813304217769),(1737,7416487432919978786868),(1739,138000857448612),(1748,50583642480660),(1750,9445795925764081000593),(1751,47834460299289),(1754,486445941139406884),(1759,959367887847727144),(1763,463924643527991334),(1775,9445804950007443751057),(1778,75566940623005555088842956),(1784,31435650392684366317953041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2440622 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc44056cd8910a9 0x2db44f68615058e 0x218c40a814510ce 0x4640bc80388233) (w 0x1a2c33d86a508ee 0x7fc17040a18142 0x12f208cc69d0d16 0x141c24d84a1074e)) (q (w 0x218c4ed825901fe 0x197c0a8c2cf0216 0x21543e4864710c2 0x3e434a86970596) (w 0x46434e86ab05c2 0x95c02f411983fe 0x49c09580e70156 0x17e0c987dd10ae))) (q (q (w 0x89a0abc42f04ad 0x1d5c3ac83db09ce 0x2f7c0e18603049e 0xa0422f80db027a) (w 0x326443180ff1a4e 0xafc4ed831717c2 0x1aac16788570216 0x416a81e910aa)) (q (w 0x58e5ad886081b7 0x349c09f8737044d 0x1aac15f831717be 0x10ac133824910aa) (w 0x138c4e18c910c2a 0x1aac42b8b5b10c2 0x58a0c0c21110ce 0x17c08081410046)))) (q (q (q (w 0x89c30c870f0e6e 0x13a426f8abd1abe 0x64c5cf8c450616 0x219c35588570302) (w 0x1c6c0e040238422 0x1764631874d083a 0x2184252885b008a 0x40443187dd10ae)) (q (w 0xda02fc38313b6 0x11840a884bd0766 0x1e424d84a100be 0x3fc69385070502) (w 0x2f8412c8c990072 0x6c18589db062e 0xb2c16487c910aa 0x218c011868b0d2e))) (q (q (w 0x219c06d810b0422 0x28400086ab0232 0x2f7a011c815059e 0x1cc422e813f0c06) (w 0xde15f85150f56 0x18cc33680d70da5 0x17e504848d18fa 0x45402f86cb15d9)) (q (w 0x6dc563405f8226 0x17342ea88668143 0x36e207838e81af 0x42e45788b11211) (w 0x15d2089c51f12d1 0x45633586670722 0x27f208cc2550c25 0x144a0a0c69b09ee))))) (q (q (q (q (w 0x54634486930d6e 0xfd41538a150151 0x60627a803882c7 0xfc2015c4090055) (w 0x60e07d8909094a 0x21320c7c0fb1b25 0x1bb417f86850226 0x157425884a3071e)) (q (w 0x110c32b80a30a3e 0x32e422c84f10456 0x24c2ba84b711f2 0x1bcc34d86a90b3e) (w 0x6561c486008227 0x20e08e808315c9 0x6ae254851b0031 0xe20d8c6f30701))) (q (q (w 0x1a446cb416582ca 0x12c4278847c8377 0x45c14441bd88b2 0xa2208bc69f08fa) (w 0x72e34f81c18d2e 0x2820eac2a70151 0x208a0f4c2b10de6 0x1484000422b8de6)) (q (w 0x4ac2138ac4845b 0x15ec28380ff0a8a 0x115c11187eb071a 0x1a4c0a0422f894a) (w 0x343c4fa853f112e 0x12bc1b7843d0bda 0x20a0c69b06da 0x5b44cb42318de2)))) (q (q (q (w 0x8e6186889282db 0xf601e803f14d9 0x8fe34d83e3112d 0x1adc39a83190d9d) (w 0x94628e80008497 0x65212ac40f0f09 0xacc6d641958aee 0x9d615385c684af)) (q (w 0x1b2205fc0bf02f5 0xac44da417b896a 0x7560f881d484ef 0x145a09cc44b0271) (w 0x12d40b742798692 0x9ee34f864082df 0x6c208dc3450235 0x13ac0fa427d8f32))) (q (q (w 0xa0e18e8d3883eb 0x1c12143c5670f61 0x177c0e442898966 0xa463da84648393) (w 0x2065c5cf0195 0x1ae4000429b8d4a 0xace35d80008543 0x215dc4770001)) (q (w 0x1b7c00042c78dde 0x26e04d800085ab 0x216bc63d0001 0x1b6c00042fb8c86) (w 0xc1636e80008607 0x2189c52d0001 0xc8c00043198a4e 0xc9619280008647)))))) (q (q (q (q (q (w 0x21a7c53d0001 0x1b9c00043518a4a 0xd9e371800086c3 0x21b6c6e50001) (w 0x1b1c29a40018dc2 0x11e36380468703 0x14c21c4c6c70a65 0x1b1c19343a78d8e)) (q (w 0x5560aa8038864f 0xe21d5c4fd0071 0x6a401c407b80f6 0x6b60d680388353) (w 0xe203cc0790071 0x67401c407780ee 0xebe2798038833b 0xe21d9c4fb0071))) (q (q (w 0x57401c415f82be 0xe60ad803882bb 0x264203ec14b00f9 0xa7c6c8414b862a) (w 0xed603d826e82b7 0xe3a1dbc2090399 0xd3c00081e5045a 0x18b41b040998132)) (q (w 0x3c438a8a48869f 0x61e0c383a6877b 0x42423d43cd893a 0xf460c089a0879f) (w 0x5921edc4f11341 0x3fc32743dd80ee 0x1dc0ae43e38a0e 0xc1c5aa86d087cb)))) (q (q (q (w 0x88c6ef43078d6e 0xa044f38a5487df 0x9bc103814887e3 0x6a41a042078072) (w 0x61c3f543f585fa 0x19ec07a4105820a 0xb245ad40f58cfe 0xafc49288aa830f)) (q (w 0x1427f822d05da 0x132c6048221030e 0xd9c00083110646 0xb1c15d84d90412) (w 0xfe611180430136 0xbe405e800919ad 0xb1c1858339067a 0x2d1411082850646))) (q (q (w 0xacc1508b0d002e 0x10ac4a743f987f2 0xfe604d82c707f2 0xe3c21b840d0cc1) (w 0xacc15083130a7e 0x12641b38361013e 0xaec3f68285064a 0x27a142c09b058e)) (q (w 0x1a3415982a10a7e 0x61c27f43138576 0x132c2a58c090442 0xc4c1b380010646) (w 0xfe4142894f0cd2 0x61e15d82c70136 0x25c04a83270455 0x5bc0c282d88443))))) (q (q (q (q (w 0xd0415187ed0312 0x334a115c1b7034a 0xd82142c2b30542 0x62445643f985f6) (w 0xaec00083670a96 0x1bcc4be41898816 0x28a200c5f3087a 0xd02202c3250646)) (q (w 0x19c2024409817a 0x91614a8047048a 0x26a20bc8f90a51 0x2af417d4419957a) (w 0x107630a84d9082e 0x106630a84d90831 0x18b420c839902f1 0x107e1d7841d05ee))) (q (q (w 0x107c5a283990831 0xbdc304862d081a 0xa240374419883a 0x12bc65480190792) (w 0x1be27886f3087a 0x110c19e832f0809 0x106421586690ab2 0x10ac33442898de6)) (q (w 0x107621e82230793 0x26220fc6f30832 0x102c379860b030e 0x26615d841f0512) (w 0x5c00a835303c9 0x5ca0f2c00d0a7e 0x2640c381e5099e 0x1bcc20c840d0576)))) (q (q (q (w 0x26619782890816 0x3429f88f30785 0x10340db83151106 0x13c420c8401087a) (w 0x10ec4554187895e 0xa261098b8f1036 0x1bcc32d81870681 0x1244e5806e830f)) (q (w 0xa8c3f688f90406 0x100421e86f30cd2 0x2b4431406f895e 0xcf41888289102a) (w 0xbe432d84010de6 0x106404c806f030e 0xa2655e8360815b 0x1364056854d0656))) (q (q (w 0x1bc0c386f30c2a 0xa22056c4190132 0x1bcc00c832b0c2a 0x8b2144c4af087a) (w 0x61c0568289157a 0x26430a84d900de 0x52401c406f8832 0x266281801500ee)) (q (w 0x19ec062826305c1 0x6400083bf0d16 0xc5404c84cb099e 0x10f4334806f081a) (w 0x101419784190de6 0xca4195832f064a 0x10143f6805680df 0x1bc3798abd064a))))))) (q (q (q (q (q (q (w 0x23e202bc4d90c2a 0x1be379854d07f2 0x266116829b07f5 0x103418a830b1619) (w 0x2056c10909e2 0xeba0a4c22d0536 0x106c3108187861a 0x185426c863904c7)) (q (w 0xa241ad82628513 0x3132131c0ad0462 0x2232144c2b30542 0x182420c8c4d030e) (w 0x228a151c263081a 0x31340b98567128e 0x52446d88d90892 0x8c420682890546))) (q (q (w 0x98e18a80ad04c6 0x26c189818910b5 0x172c6bb85d9197e 0x626118840d04c6) (w 0x10340b9831519a5 0xec436241738462 0x5ac17682171262 0x124468483610622)) (q (w 0x5cc6b383850a0e 0x1124518802706ae 0x13640a489091472 0x232440382310c2a) (w 0xa14056890111be 0x2262056c40d0312 0x182420c8cd3030e 0x2b62068189015a)))) (q (q (q (w 0x2b20b5c1770835 0x10141b040ad8346 0xf041e285490176 0x5c00a8669069a) (w 0x18742f682c50a7e 0x2b421e8231081a 0x5e21e83c8802b 0x2c6c02b806f0679)) (q (w 0x17cc5a289ed03ba 0x334c00b865b0446 0x2b4118840d0c2a 0xc8c0374015802a) (w 0xc5400a401791f2 0x1fb40bd8952802b 0x5c02b8325080a 0x8c426583610802))) (q (q (w 0x21ca00ac0ad002a 0x2a7c58d84af02b2 0x2b421e8231081a 0x106432886090c9a) (w 0x308440c4057802a 0x1be26c8159112a 0x6ac037830d0835 0x13c420c843d002e)) (q (w 0x15c265816f075e 0x8c400a82fb015a 0x36c2f44015865e 0x199200bc40b11c2) (w 0x15e00a86630aae 0xb52037c14f0255 0x6433384cb0702 0xa2c0b240ad802a))))) (q (q (q (q (w 0x36e08481168177 0xf3a0a7c3f30235 0x36040b2416f8176 0x26c163836682e7) (w 0x27c0a4838e82ef 0x61e04d836682f7 0x12ea0c4c3871475 0x8b41b641ab8632)) (q (w 0x1f2436a800884c7 0x30141858109026e 0xa1616482cb0d16 0x183c23f85530ccd) (w 0x2c3413782670066 0x13dc00a86f30616 0x1a5c341810909e2 0x1aac0ab42a38856))) (q (q (w 0x11fc45584a51146 0xcc1858c45173e 0x185430c826f00f2 0x2af407d8a091abe) (w 0xa8c011800916a2 0x1a0c15b811d0856 0x7f416c869709b2 0x1d02151c285026e)) (q (w 0x183c01c8367027a 0xca419983310492 0x1b1430a826f04da 0x1e40c083ab001a) (w 0xa8c45786b10616 0xb6426c86910d16 0x1412006c28503fa 0x5da01cc5ed06de)))) (q (q (q (w 0xaec04d84050626 0xe2c285898e80f3 0x10920bbc8030a82 0x22c4443426d8f6a) (w 0x12c444a8819050b 0x29fc283855d0946 0x2f429142a38622 0x2062159c0bd0546)) (q (w 0x7cc53542b7921e 0xadc0db84b10ac6 0x141c1b382bb070a 0x7ce1b0822d112a) (w 0x2c6c21c80c90ccd 0x7cc33e868f0542 0xd841a887ed04a2 0xc5416f8b1a8193))) (q (q (w 0x324446843d0cce 0xd841a887ed04a2 0x7ce0dc899c8193 0x14e4457830b0179) (w 0x193c25e849a856f 0x1f442078af308be 0x19540fe81eb00a2 0x96407f850705b2)) (q (w 0x3ec484811d13b6 0xade15b88af058b 0xcec3f6825f0339 0x6b41a042c98672) (w 0x101445782a90616 0xd3a154c2b70592 0xc442498b190a0e 0xb26043810a856f)))))) (q (q (q (q (q (w 0x80c1cc87ed1479 0x80e21e84a904fa 0xb1a197c6f30551 0xaa6154832f058a) (w 0x22ba0b4cb3f02d1 0x8343c442a98552 0xeac03d8164858b 0x9ec25780ba80f7)) (q (w 0x26a06dc0db0212 0x199a197c62d0732 0x9b2198c33d0aa2 0xcce35584dd0a16) (w 0x334a1a7c22d06c1 0xc5416f855b0a36 0x10f42548203002a 0x80e37982f710ce))) (q (q (w 0x115c08b854d0fe5 0x3ac07f89010946 0x237c02c8a230256 0xaa417b88670406) (w 0x22ba1abc0bd0316 0x41c08181910f26 0x2f43de83571212 0x2324379833d0316)) (q (w 0x10ac15482f710ce 0x8bc65788ae8207 0x88a0c8c0fb1212 0x109c33586670452) (w 0x138c4e185470c2a 0x2435581911202 0xaa417b88670206 0x8a6215833d0316)))) (q (q (q (w 0x185421381150145 0x270c2a381ad033a 0x232440384e302d2 0x219c08180090d56) (w 0xcf40c582a905ee 0x291a08ac2290856 0xe44628840f090e 0x8be333866b0c5a)) (q (w 0x31141d583ff04f5 0x30621380c1088a 0x6c1abc3d3115d 0x9ec1aa837f18a6) (w 0x185416f8abd09b2 0x240422b80c1045e 0x16409580ff022a 0xcf40c5822911be))) (q (q (w 0x3ec484842b1192 0x40c17b88670012 0x2ec13d401b8552 0x2ee55e84d909d2) (w 0xe7c13781d30391 0x1641aa828b18a6 0x45614181e68183 0xb840e98df11ac2)) (q (w 0x84413d84d9001a 0x2ec30a80c10d3e 0x8d205dc21101f6 0x1392060c703022a) (w 0x38406081c9832e 0x2ec48084e315fe 0x232440388df00b2 0x219c00482110856))))) (q (q (q (q (w 0x6c19a810305ee 0x2c45d6401b8552 0x3bc6f88547176e 0x644080890109c6) (w 0x2c8c0cb8c7b00a6 0x2416788c9100e 0xaa408182f710ce 0x60c48040b18036)) (q (w 0x88c1c68c8501ea 0x8dc1048213004a 0x24240268b9316e6 0x2c408a801b01f6) (w 0xbdc43380090422 0xd5c40382a90206 0x40c00488c90162 0x6e15482f710ce))) (q (q (w 0x13625282990fd5 0x201c02680bb11bd 0xcac19482f710ce 0x1b4428380fb1212) (w 0xaa4355801b0622 0x1644d58176809b 0x219c46488df0722 0xeec14c82228163)) (q (w 0x199c33184270162 0x138c4e186150bf2 0xbdc433804d1202 0x3ec4848329065a) (w 0x1b442838cfb0c5a 0xaa4355801b0622 0xaa417b88670012 0x157c00a8666809b)))) (q (q (q (w 0x38619784430163 0xafc5228909045a 0xbdc4338405115e 0xcac194832d0622) (w 0x40e02682a90036 0x237c213835d0c95 0x103c104866719a6 0x541d783b30406)) (q (w 0x50c6578c990616 0xbdc433811d115e 0x1341958329065a 0x6c1888cfb0c5a) (w 0x40c08581030552 0x10f416488ae8217 0xca4196810b0162 0x33ec316804d0656))) (q (q (w 0x6c18886d10a0e 0x6e15481030d56 0xbcc25788ef05cd 0x2424083820b1202) (w 0x1bcc21e827d0842 0x177c65f88c9100e 0x6c06b886701da 0x22ba026c2a905ee)) (q (w 0x6c43380ed1932 0x219c00482a905ee 0x6e154804d05ee 0xbe40d982b50681) (w 0x134202863a809b 0x20b4026c2c705f2 0xc943f640d78036 0xcec081c34101db)))))))) (q (q (q (q (q (q (q (w 0xbe40bbc1a90217 0x97c0d44183858e 0x20b415582f9066e 0xa5c41641918036) (w 0x25c03941b38036 0x4440c28131064e 0x3ec657890904aa 0x7ac3e888af10ce)) (q (w 0xbe40d482d9038a 0x64406b801b105a 0x1ce457830b0366 0x8aa056c0ad0ac5) (w 0x1bcc12f84090562 0x6c41682f900e6 0x1ce1a887ec8037 0x35e08484b102dd))) (q (q (w 0xcea098c8cf0721 0x6c1ea40ed81da 0x5be00a855a8037 0xfbc0c2c40300f1) (w 0x3520c8c2c70446 0xbc2ae8133045a 0x57411881f906fe 0xf3c08481610516)) (q (w 0x8c42d5402f8962 0xbe0848161005e 0xb5c1a8854b0295 0xa8416b814881ab) (w 0xae34f802a8293 0x23820aec09b0bb9 0xc441048361182e 0xae452286fb020e)))) (q (q (q (w 0x35e0b080d68367 0x58621e816f11a9 0x5be04d840b0cd1 0xbc17f81030b31) (w 0xbe05e80db0462 0x110c0e7814b03c9 0xebc1d98013065e 0xc94202807707ba)) (q (w 0x148c15d80bd0462 0x1012009c0bd0462 0x148c081c0bd07ba 0x796430885302b2) (w 0x4e05e82310026 0xbfc081813100ad 0x10143f680770682 0x40e05e8231064a))) (q (q (w 0x40c19e807306c1 0x2f411883990c5a 0x2f4118801303ca 0x94466b4013805e) (w 0x110c156814b0162 0x102417c832f005f 0x2f419284050fda 0x8c405e85230462)) (q (w 0x25ac076840880e7 0x8c405e801300e6 0x2c41288b1a8027 0xcbc22182ad0296) (w 0x10143f681b9061a 0xcf2039c231064a 0xc3440c40ed8462 0x10ac0764103836e))))) (q (q (q (q (w 0x1ce00980730206 0x4c039830d10a5 0x1ce18688868027 0xd8427b80d502d5) (w 0x1184118832f0192 0x6dc17c810a8193 0xbc20240d58462 0x10ac118833d064a)) (q (w 0xc5416f8cd6805f 0xc8c1b0833104a2 0xcbc215802f11f2 0x4c06a88150462) (w 0xbe05e833c8027 0x297445540d5861a 0x1a8a076c507045a 0x30640f38baf1716))) (q (q (w 0x3b415f86b1181a 0x38418885db1a5a 0x29419287ed0462 0x38600d84050372) (w 0xbc0ee80e9135d 0x3246d7841a81d3 0x1fb4017822d112a 0xf62064c23106a2)) (q (w 0xcbc1988bc90cba 0x8c420d84ed01d6 0x3a406481170bb6 0x15340c5802f0bb6) (w 0xcf447c82710a9e 0x32611883510fda 0xd8417d88f90a45 0x6c11880e10192)))) (q (q (q (w 0x38618588868193 0x2d12064c0c90025 0xb5422182ad0296 0x9441a88231080a) (w 0x26440a584da81d3 0x8c447c855105f6 0x3a419e825106a2 0x218a074c42b0462)) (q (w 0x19ac1c88a450952 0x6405880150136 0x6e422182bf0abe 0x8c4188840510aa) (w 0xd8417d81248033 0x32421580e90032 0xb32009c0130462 0x314350823b0dd2))) (q (q (w 0xf742a583b30212 0x6e4192829f00ee 0xc0c1828251080a 0x1aa00cc01305ee) (w 0x89400c806b8616 0x4c11881f30026 0x42425c4019880a 0x110c22080ad0abe)) (q (w 0xa7c05080770372 0x157c00a83428143 0x1dc05084430292 0xc9414f83230462) (w 0x6420281b90026 0x1ae112806a8033 0x1014009823103e6 0x1ac01740198032)))))) (q (q (q (q (q (w 0x4c00c82310562 0xba009c019034a 0xa6c1314019854e 0x4bc03d837e80d7) (w 0x70424081d10b6a 0x28608b84b30d3e 0x594314812f05b1 0x1204259828b0142)) (q (w 0x161c34f81c1022e 0x3c5d1878e8143 0x357c0758a3303ea 0x2b627481930a8e) (w 0x151c6af814f1781 0xaec0c340c584e6 0x64c0758d528193 0x3b62118c9681d3))) (q (q (w 0x1012081c4d90a8d 0x42e19c8341035a 0xa7c202819d0675 0x49617b810b055e) (w 0x6740d687ed0309 0x2032097c09b058e 0x27409d829f00ba 0x1762538d1b080e)) (q (w 0x10143f68077040d 0xa9c1fa409d864a 0x26c21581908263 0x5ae0ce80a2829f) (w 0x616188844f0809 0x61e4d48a011115 0x40e08f810302c9 0xba41c581230741)))) (q (q (q (w 0x78437c87ad0efe 0x47e0ec81070202 0x222c02a827f038d 0x1edc08f812914da) (w 0x47e15c87db135e 0x1c4a091c3930859 0x646560858f1412 0x2e40ea860d02c5)) (q (w 0xd0420280bf0166 0x7c415382f7054a 0x42c15388148167 0x18a05cc2c702ee) (w 0x2e401682fd152e 0x1ce18580728173 0xc0400e40b98172 0xd0a00ec1dd0bb6))) (q (q (w 0xca404e807707da 0x148c04ec4050646 0x58e05c82250c2a 0x138c0c3842b1539) (w 0x35b42ca8db5004e 0xb4c01e81a902c6 0x4c2ed81dd0572 0x9e163801b0172)) (q (w 0x8946da86150139 0xcf400d80b90bb6 0x2760d4842b058e 0x1b0205cc4d902c9) (w 0x2e4362809d0c2a 0x101444380770d62 0x6a4163842b067a 0x9e0168073004e))))) (q (q (q (q (w 0x276163842b0215 0x4ba013c02700e6 0x8f41da40b98816 0x42e3338663088a) (w 0x17642138103023d 0x110438c88a302de 0x29403b888b0fb6 0x101442a889f0572)) (q (w 0x10ac163833d0622 0x228c0d988aa8207 0x2e40ad83190092 0xd8408e82ff161a) (w 0x199c16f814b0656 0x28c17d842b058e 0x151421381ad033a 0x28c17d83610a0e))) (q (q (w 0x62c0ce81ad0656 0xb1c01e83090206 0x12411282fe8093 0x4c013801b023a) (w 0x1c5a024c30d013a 0x78c00182170df6 0xd943be877b0e96 0x27b4143858d0cf2)) (q (w 0x22340a785670b9a 0xd641db81a68207 0x26c2b285690ad6 0x163c2ca82bb0816) (w 0x2a208fc5d913da 0x101403b83e516f6 0x10ac16385990622 0x2c6c0d5847a8153)))) (q (q (q (w 0xd841aa82df062a 0x159c17d858d0216 0x6b419580b90146 0x47c0e980a9033a) (w 0x139c08183950bb2 0x9cc362889309b2 0x1ac416387e51386 0x2744298887057e)) (q (w 0xcf2054c11d0856 0xa4202842714f6 0xa621582c704ae 0x150c21783970195) (w 0x61419e818b0a8e 0xbec0b540b986be 0x1dc202810b067a 0x2e44c681d304de))) (q (q (w 0x18640ae8029111a 0x2a430a86c30c2e 0x22244298887057e 0x2404e842b058e) (w 0x4c02480270036 0x9c02480e0804f 0x34ac6df8860804f 0x4dc40a40298342)) (q (w 0x272014c96b0052 0x232024c02712d6 0x6ec064408d86b6 0x16540b281d30656) (w 0x136413d83550516 0x274163801b0d8a 0x1012054c027029e 0x62c384833d014a))))))) (q (q (q (q (q (q (w 0x9ba052c54707d6 0x9ec14583ff07ce 0x199c21380a509b2 0x72c05486150cc6) (w 0x306404680050d3e 0x144358814f1042 0x20743ea881b065e 0x4c163842b0306)) (q (w 0x9c00d80490bb6 0x12402682e48093 0x4940114049804e 0x8a026c2c7013a) (w 0x474026402385ee 0x13600980270092 0x13416380b302f1 0x13540af4027804e))) (q (q (w 0xddc13d404d8302 0x2401340a58756 0x30fa009c0490026 0x1cc403a8153019e) (w 0x186421887970e22 0x2c8c09384ef018a 0x13a418587bd144e 0x176c622819312a2)) (q (w 0x12618e829c804f 0x1faa03ac9550825 0xdd2026c105009a 0x2a615c814d03b6) (w 0x34c09180350cb1 0xd600d85cd08d2 0x6d2059c62f0c0d 0x734080821b00aa)))) (q (q (q (w 0x2f846938a548173 0xf8a062c3171832 0xc5c12c89db02a2 0xf2a065c38d0193) (w 0x159c6ba82130ae6 0xac420440cf8b9a 0x16aa069c6f305ee 0x40e37980bd0212)) (q (w 0x29fa082c1a9125d 0xbf4082410b8c22 0x11e1478046820b 0x47e26683cd092d) (w 0x267a091c76d061d 0x12b401a85671a6a 0x3ec41e889504aa 0x189403089bf0412))) (q (q (w 0x16bc2f9806d0ba2 0xbf421580130036 0x20c0d0888c806b 0xbd46bf838a80db) (w 0x1dfc14881bf00b6 0x89c22e87490e1e 0x23c012867704f2 0x28c4514846b0272)) (q (w 0x18643f288890f6a 0x270c13285850c2e 0x1b42ec835b19ee 0x47417e8083006a) (w 0x138c00986ab0036 0x16e07b8cee806b 0x4dc40c406d8856 0x85c1278740824b))))) (q (q (q (q (w 0x16e409f830f0c66 0x1cdc3ac876d1476 0xccc13682270fc6 0x1aac2b385cd1aea) (w 0x138c5e4801303ea 0x48c113412f8036 0x22540c783330192 0x7d407d86ab0fca)) (q (w 0x2f240098abd0c2e 0x4bc09b801b09c6 0x3a410886171922 0x4c00d8125157a) (w 0x2232074c06d09c6 0xd403680e9026e 0x4fc3a0830e81d3 0x1cdc3b68819145a))) (q (q (w 0x9240668227026e 0x2f24514846b0272 0x74c30a82670f6a 0x3a41ad8cf71386) (w 0x1aac00d803500da 0xd621584e30026 0x23c2dc82170f11 0x9b41b187e30666)) (q (w 0x270c13286170c32 0x1aac00d85670b9a 0x35c2036c4e30026 0x215c1ca806d04aa) (w 0x20c42980630fba 0xd400980fb10c6 0x17641ad8264811f 0x334047885a819b)))) (q (q (q (w 0x6c041885300c6 0x32442a408f806a 0x3ec0368863071a 0x33442d87dd10ae) (w 0x214c011801b0026 0xd4047881501ee 0xa444940358856 0x1b601a811d198a)) (q (w 0x255451d86cb05dd 0xccc13684130fc6 0x19e455e8d5f0c32 0x4c355801b0ace) (w 0x28bc628408f8572 0x46c4ec862f0202 0x27b4211858d03b2 0x23c26e84e70d86))) (q (q (w 0xae43ed85670b9a 0x22aa047c0130036 0x327c283855d0946 0x2f4184831114fe) (w 0x1bcc18681090032 0x221a00cccef0026 0x2252064c013010e 0x4dc00980c9050a)) (q (w 0x6600c81371032 0x12bc2008aa702c1 0xa9c00986ab0032 0x62200cc1e90de6) (w 0xc3406b40c98c5a 0x4c043885481d3 0x22c442a40f78032 0x205400980f710c6)))))) (q (q (q (q (q (w 0x3a442940f78032 0x3a607b80190ada 0x3a400c81790205 0xb3c17f89c08033) (w 0x894186842b017a 0x2f406d40e98032 0x284408080c081b7 0x4c08a8baf00b2)) (q (w 0xb82060c01b0bb6 0x1a7c08b800d051a 0x2304060400d80e6 0x284445140c191b6) (w 0xe6c06088b1020e 0x640098ba3167a 0x1ba060c00d0946 0x228c4558059020e))) (q (q (w 0x128c00c80c10616 0xcf2006c2e5001a 0x36c21586f30546 0x1be0098109017a) (w 0x22a060c0e900e6 0x24e2045c42b0de6 0xd541a6808b0596 0x119c23f88830c2a)) (q (w 0x18dc0e585bb07b6 0x3425780c10d3e 0x6c2ed80e900de 0xac16c400d8032) (w 0x1cc34f82f9185a 0x35a00cc00d0962 0x64006810901b2 0x1e2422e820e801b)))) (q (q (q (w 0x1ca00cca39001e 0x2fc1a0402b8ada 0x7c415382f7054a 0x105c14a840080df) (w 0x3ac514408b834a 0x1bcc037881510b6 0x4c00d8abd0c2a 0x1be01584ed00e6)) (q (w 0x199c0d8877f0191 0x10f413b886308ba 0x36bc007842b0de6 0x185430b86191792) (w 0x6c00680eb157a 0x1bc1ca84ed0026 0x20544b5808a801f 0x1bc039802b001e))) (q (q (w 0x33cc0c68b5e801f 0x28a4389801916c6 0x36bc6488bc91b52 0x185c35580eb167a) (w 0x4c0798abd0c32 0x13b400d800f0bb6 0x18b457582228033 0x1be21e86670cd6)) (q (w 0x1bc41080e30899 0x3cc00c881d0faa 0x1bcc55e86150c32 0x3c2ed84ed0856) (w 0x3e00d80130056 0x3c00686f30009 0x16007800d0472 0x9645f08101006d))))) (q (q (q (q (w 0x3e4588c0d13b6 0xe7464c85b307e1 0x17641ad885516f2 0x2c4213843d10b6) (w 0x33ec53f862d0a0e 0xcf442b831103ea 0x2f421586f301a6 0x6600280130036)) (q (w 0xd6c5bc800f110d 0x33ec3168401111a 0x18c188881903ea 0xd0419e888910a6) (w 0x6c21586f3000e 0x1aac00280bd0032 0xc6c183400f8026 0x228a00cc9db062e))) (q (q (w 0x251a015c81b087e 0x29542258b790b06 0xe445e4802b1832 0x15c3338427087a) (w 0xbc1888cfb0c5a 0x1b146af842b0de6 0x340a184d9002a 0x357400280bd044a)) (q (w 0x4c355801b001e 0xae2978886802b 0x22341ad8b7907e1 0x18b428380b1087a) (w 0x32646578be104b2 0xac444842b0de6 0x6c00785db1aba 0x5429780130d56)))) (q (q (q (w 0x2f40038005017a 0x10543a04005800a 0x3e0098c9917c2 0x77c2c2858b0429) (w 0x1bcc20d40158bb6 0x3400288a90612 0x2e240578198800b 0x1dac24a873f0a16)) (q (w 0x1427180130ed2 0xc3c65780c4801b 0x2af430c8617001a 0x1aac27187b51792) (w 0x3600280130036 0x29f4285875f0f1d 0xae002801310f2 0x9e450482c505e1))) (q (q (w 0x2f245a1846d0cee 0x6a4003800c805f 0xac0174037823a 0x1f940468015005f) (w 0x2f2455e86190c2e 0x3cc18686ab0f6a 0x4c00d80e30bb6 0xba02bc00509c6)) (q (w 0xbe406682650b16 0xdc07980e300ae 0x185c30c8bc90f6a 0x1aac00d85db157a) (w 0x47400284e30026 0x118401a8004805f 0xa42017c02f006b 0x33bc00640378a16))))))))) (q (q (q (q (q (q (q (q (w 0x92c187400d806a 0x37c41138b250eda 0x23400a833304da 0x186430b86ab077a) (w 0x4c5e485db157a 0xd400284e30036 0x1d7409c845c802b 0x2241198be90b16)) (q (w 0x5401d803f0102 0x2af430c8617001a 0x4c01a8bc90bb6 0x3600284e30036) (w 0x2f2400680ad05ca 0xd400284e30036 0xb04086400d805e 0x563948931041a))) (q (q (w 0x5b400786030e81 0x3ec009400f9a4e 0x34662402f800a 0x2f8400789da806b) (w 0xcdc45483110496 0xbe416c842b03a6 0x176c00680351126 0x1400986ab0352)) (q (w 0x129c46d400f8036 0x1fac45540578966 0x1b0c13685071146 0x15c05a86170c32) (w 0x142ed83090d56 0x2c9202bc01b0026 0x1b0c1c1848d14ce 0xc7c18e86170c32)))) (q (q (q (w 0xdc405a8173023e 0x22ac2538457081e 0x1aac0d48057072a 0x142ed800f0612) (w 0x125202bc01b0026 0x18643b48765006e 0x6c55e8d5f061e 0xde00986ab000a)) (q (w 0x357c01b86190189 0x6c0028013157a 0x2f8430180c480df 0x28409e88870e82) (w 0x1bc26c84e702be 0x1400986ab0352 0x3e017800f00ae 0x2f82017c4d900dd))) (q (q (w 0x139c40d8c9907e2 0x9ec1aa806f09ba 0x209c6778819005e 0x14009800d001e) (w 0x1042007c01b0bb6 0x6a43f287ff009a 0x1fec3ea8a7301f6 0x176c007803b007e)) (q (w 0x3400280130036 0xbe0368004801f 0x5c17e821f1015 0xc2429f84b710aa) (w 0x1340b98181023e 0x4c2538457081e 0x32d40d4807b000a 0x4c00280fb005e))))) (q (q (q (q (w 0x202c2df805c802f 0x225408284a708ae 0xbc0d4885300c6 0x1400980fb002e) (w 0xb4007800d0052 0x3e006800f0052 0x209c01780511151 0x7400d4017801a)) (q (w 0xbe34f83e8803b 0x3c00e8051110e 0x115200ec00f002e 0xc441778d2701a2) (w 0x357c30c88550912 0x6a400684d9157a 0x6c002801301f6 0xfe08288548077))) (q (q (w 0xfc0b984a71969 0xae433c83090076 0x140d4856701f6 0xee00986ab0036) (w 0x101c0b9867b023d 0x129c22b80450276 0x214c0318895020a 0xec0d480050026)) (q (w 0x1400e802901f6 0x3c00b8013001a 0x3c028881a802f 0xa4016400f802e) (w 0x3e0068017001e 0x834301835f0031 0x326406283f111b2 0x22a415f8be10196)))) (q (q (q (w 0xd403784dd09ce 0x176c00980fb11fa 0x1400687fb0036 0x141c3658298802f) (w 0x18cc0f38d0b097a 0xf2c5758d6b072a 0x6c2ed80170426 0x84407d88fd0ff6)) (q (w 0x3c08e80050026 0x27642c64017801a 0x66006801b0e26 0x222c09481970091) (w 0x6400ec101024e 0x1aca00cc0050026 0x4dc44940298dfe 0x3400b8861006a))) (q (q (w 0x139c3618190802f 0x76c0548df109ba 0x176c0ee8adf007a 0x4c007801b000a) (w 0x6b4448871c805b 0x2ec1cf8c53033a 0x29a41aa88a300b2 0x1a7c03784d904f6)) (q (w 0x221c3f488ab0856 0x1410880fb0bb6 0x3c01680130036 0x1bf40ef858e806b) (w 0x51c1eb86170ad2 0x349c696820d0202 0x32644ed82591832 0x8442ed831717c2)))))) (q (q (q (q (q (w 0xd4009801b000a 0x139c3c44035801e 0x18bc01b81d709ba 0x10449681cd1376) (w 0x32bc1098aeb019e 0x142ed80fb006a 0xb4009800f0036 0x660ec8018805b)) (q (w 0x117409386491115 0x19419980df0202 0x1aac55e8d5f0c32 0x1415c87db0612) (w 0x3b201ac01b0026 0x139c36184230032 0x1f6c108803509ba 0xae4009801b000a))) (q (q (w 0x2e418e888a8033 0x1400980030202 0x357c30c80648007 0x1418486ab157a) (w 0xa201ac01b0026 0x3b438981d903c2 0xd426e84e70d86 0x3ec00680190006)) (q (w 0x1415c87db0422 0xaf2001c01b0026 0x1f6c55e80350b12 0x6600d80130572) (w 0x164c359877b06c9 0x26bc06f87131a9a 0xae43ed80fb001a 0xa600d8013000a)))) (q (q (q (w 0x160433c801d1891 0x3401481d905a2 0x1f6c10880fb0d56 0x176400980050572) (w 0x137427386c30036 0xe00280030032 0x114c02a82190b81 0xd430c8101039a)) (q (w 0x1f6c1088abd1abe 0x159c33c800d011e 0x4c355801b000a 0x18bc36640198572) (w 0x15410c853b0b82 0x312408081cd024e 0x1b0c4f6842303b2 0x19e400c84dd09ce))) (q (q (w 0xc2b385cd011e 0x3ec10882b90fb6 0x14355801b001a 0xe007803d0026) (w 0x326412c8281028d 0x66009800517c2 0x7600d8d5f006e 0x4043a08955160d)) (q (w 0x276c00c860306d2 0x1aac00682bf17c2 0x6600980050422 0x42a012c0250259) (w 0x1400981970a76 0x255435f81268053 0x221c09b8854806b 0x1400e84dd0032))))) (q (q (q (q (w 0x66007802d0006 0x5f44c6801f0255 0x3ec00683870042 0x6c2e68013000a) (w 0x13c012898c803b 0xb0c498801d06be 0xa401a86790582 0x104c22e87790f02)) (q (w 0x3ec355800d092a 0x137400d85670026 0x1da200ec00509ce 0x70c0f1830f0e8e) (w 0x27b414385b717c2 0x1aac30b862f0166 0x6c2e685670026 0x251c6938074803f))) (q (q (w 0xdc30c831713b6 0x159c00f801d157a 0xb4001800d0032 0x4c002801b001e) (w 0x1f7409b87e4801f 0x5c0168003001e 0x143c3f588628007 0x216c00280130a0e)) (q (w 0x5e0c08b0c801f 0x14009800f04d9 0x22543f5888c801f 0x7667a80128033) (w 0x4dc00c40038006 0x2e7c4b7800f0a0e 0x2af41fb86171706 0x1aac00d81930a8e)))) (q (q (q (w 0xc00284e90026 0x660928814801f 0x185c5c18157173d 0x3c2a38abd0852) (w 0x1aac00d80190326 0xc00284e90026 0x75c048802a801f 0x137c3da80dd0f12)) (q (w 0x9c3de85471706 0x13a4355800d0326 0x1400980030bb6 0x9640d801f8036) (w 0xc2c55e86170c32 0x13a4009801b001e 0x78a007c003000a 0x16440df812d01ce))) (q (q (w 0x1e3c01085b90156 0x159c00680130fc6 0x1400181930036 0x89c3a584130ef2) (w 0x151c4a884df02ae 0xc27486ab0326 0x4c2b380051aea 0x9400c801b0b9a)) (q (w 0xc2c55e86170c32 0x13a4009801b001e 0x2182007c003000a 0x186400f8019826e) (w 0x209c4498abd0c2e 0x4c00d800d001e 0x16001800509d2 0x16002830d0005))))))) (q (q (q (q (q (q (w 0xc2c01780730005 0x22a2002c0050006 0x1400680030616 0x162bf8003803a) (w 0x68c2fa819b10a5 0x424159400d8006 0xc4443400f8de6 0x10c07d8895081e)) (q (w 0x21fa009c0030126 0xfbc604838f0632 0x27c0008097056a 0xb1c03c8313034e) (w 0x10c11f82bb0136 0x3a000c0030126 0x3e11280010026 0x68c21581130cc5))) (q (q (w 0xc0a086f30086 0x3e070800e8027 0x261200dc19b0005 0x514323868b0daa) (w 0x1aac07c81ff090a 0x29400b401d8006 0x3e44c281951916 0x5e0018145090a)) (q (w 0x3c112801d0001 0x129c034400d801a 0xd340878135037a 0x874033880d0146) (w 0x189c1718247043e 0x17d415385e505fa 0x1a6c1e381fb0a1a 0xa007c0030126)))) (q (q (q (w 0x21a4443401d8bc6 0x115c253801d003f 0x3c00980fb112a 0xc34d85a8801f) (w 0x206400780018002 0xa006c01b001a 0x1a6c001400f8c0a 0x962f880028043)) (q (w 0xa013c36f0005 0x1a74001402986d6 0xb62f780028057 0xa017c1a30005) (w 0x15e400140358aee 0xee2d38002806f 0xa01fc5a50005 0xde400140418b3a))) (q (q (w 0x1361b980028093 0xa027c5ed0005 0x144c040558b2e 0x166237800280af) (w 0xa02ec4830005 0x6bc00140639176 0x1b600284d280cb 0xa037c9a30005)) (q (w 0x315c00140759362 0x20612d800280f3 0xa044c9d30005 0x14dc001408b93f6) (w 0x23e6398002811b 0xa048cbb30005 0x10c001409784ea 0x27e2be80028087))))) (q (q (q (q (w 0xa050c5c90005 0x1dd400140938126 0x2ae0028750814b 0xa056c4750005) (w 0x16a400140b185d6 0x2d662d80028167 0xa05cc2db0005 0x16b400140bb83da)) (q (w 0x3063008002817f 0xa062c5a10005 0x15c400140c983fe 0x33663280028197) (w 0xa067c0fd0005 0x80400140d18a1a 0x366263800281af 0xa06dc1750005))) (q (q (w 0x121400140dd8c46 0x39e090800281bf 0xa074c6990005 0x140b440118022) (w 0xe01c8002800b 0x228c3f48a670151 0x33bc184826110aa 0x7437683830073)) (q (w 0x31c16780b30026 0x24c017804110b2 0x8407380bb0086 0x3ae07d8cb4818f) (w 0x2cc00980c7081e 0x31e00682cf0042 0x4cc1d3809501b1 0x103c0888ab707a2)))) (q (q (q (w 0xc244558021094e 0xd3418680fb0352 0x30402080bb0026 0x7401780e70166) (w 0x10c16780930042 0xeb2006c0c7001a 0xc546f2401389b2 0x84031847f1172)) (q (w 0x60068000803b 0xd2c1a48947113d 0x177c5ea40018002 0x361a28347116a) (w 0x282020c0d10149 0x24c111838d0dda 0x10c0454063881e 0x18c045c0930002))) (q (q (w 0x3312020c04107c2 0x74c15c82d301e2 0x1a404580010142 0xf84020c04100fe) (w 0xdf450a809e80c7 0xa9c062826f04ce 0x1fe1f6800101a2 0x1bb40e7842b04cd)) (q (w 0x24c111838d013e 0x2561be826e8117 0x39401c406580ca 0x1bb41698383198a) (w 0x10c215806503a6 0x467a867b0126 0x22c25e801f0572 0x18c340867b00fe)))))) (q (q (q (q (q (w 0xea402c401f8002 0x99c1be8a1501ea 0x34415380c504de 0xe61f680010816) (w 0x9ac0e78055034d 0x135c0aa826f0c36 0x50c0ce87ed0712 0x1a401c8167061a)) (q (w 0x18c33d8681003e 0xe600083ed0126 0xf8401c867d0081 0x5646624039805e) (w 0xe4000801f00d2 0x7e01c84d9033e 0x103c04980430061 0x1c6624031910e))) (q (q (w 0xc4000830d0352 0x1a200fc01f0073 0x7e00f804181d6 0x34415380950189) (w 0x183c2cd40558002 0xa9c06282670052 0x27c149808b01a2 0x7c04982230c7e)) (q (w 0x2dc0544029881e 0x2c74130881b10aa 0x33d466284e30612 0xa402a8031007a) (w 0x138c43940298002 0x185416f8315157a 0xe400f80010052 0x35c2000c01b0082)))) (q (q (q (w 0x198a00fc02b185a 0x10c163802f0856 0x5ea000c0010136 0xaec049809b0462) (w 0x8c405883128053 0xa433e80930136 0x10ac017866a8053 0x198a018c6f3087a)) (q (w 0x10ac017833d155e 0x1aac05e80430de6 0x8c420e40398002 0x10c01440418136) (w 0x600080390082 0xc34000402981c2 0xbc03240018052 0x600d80008053))) (q (q (w 0x6e02680d70075 0x1a544ef81810159 0x2fc04786870d1a 0x9401080d100ea) (w 0x214c02888868073 0x36c07540418002 0xe417f8041013a 0x18bc19040398006)) (q (w 0x65c3b78235074a 0xdec37c893100a6 0x31a40e6808502e2 0x534109839915da) (w 0x10e00085d503b6 0x62026c03911e9 0x13400088a900a2 0x85c12940198072))))) (q (q (q (q (w 0x141c17882ef015e 0x111c24e849701fe 0xee41d4889501de 0x1645188c8508d6) (w 0xec03c820506aa 0x1ac44e1861504ce 0x206444382bf1922 0x2f2406880250fca)) (q (w 0x89402d800109c6 0x10c42a4025854e 0x2f2401cc3091036 0x138c02082b91412) (w 0xd3200cc019004a 0x13c044803b0036 0xd4a00dc0c9005e 0xac34a80370b6a))) (q (q (w 0x37c00d402581be 0x32c00e40198032 0xf4434b845b13be 0x2d445c892900f6) (w 0x8401384b3019a 0x10200dc1a911ea 0x6c06781a9000e 0x14460240078032)) (q (w 0xb6416e801f03fa 0x64003802b05f2 0x13c01840078002 0x1cc003c0070033) (w 0x227c3f480048037 0x6a002c30b1152 0x1400340038006 0xe001800705ca)))) (q (q (q (w 0xf7a002c30d0081 0xac616806f038a 0x301405c400785f2 0x6a00ec2f9038a) (w 0x640018395000e 0x81403882428007 0x9bc024826700ee 0xc017808d01a2)) (q (w 0x2ac003c0010562 0x99c07480468033 0x109c01780d10cca 0x8440c8019188a) (w 0x6600082b10156 0x17dc1d18b310919 0xd5402582710f6a 0x202c26c83ab1636))) (q (q (w 0xeb41e8847f0276 0x1f9444480210352 0x115c001888d0ba6 0x425382fd023a) (w 0x174033807c8037 0x185406880bf04de 0x18400d84e9157a 0x2ac158801905fa)) (q (w 0x1a00cc6ab00d2 0x6e00c830d005a 0x26a410480d10481 0x6a417e84890622) (w 0x6c00c82b1005a 0x6c18680188037 0x34401680288033 0x6400dc003054e)))))))) (q (q (q (q (q (q (w 0x2d4401e80388033 0x9e00c80410572 0x2154455801300bd 0x8408e80fb0612) (w 0x415c80030b7a 0x29c62a85c08027 0xc7431784dd09ce 0xe6402f86cb063e)) (q (w 0x218415c8aed0426 0xf400988d9117a 0x6400185bd0082 0x140008027023a) (w 0xc45140058032 0x29c0bf806c8027 0x1aac27187b50d6a 0xff45c980148033))) (q (q (w 0xe643198213022a 0x10bc5ca40158002 0x18bc00c80e3002a 0x3ec1cc82130c66) (w 0x1ed455e87e51112 0x214c35584e30ba6 0x118408e801b0002 0x9c0418003111a)) (q (w 0x444294005800a 0x1c00d4011884e 0x27417f802d000f 0xbc0084015800a) (w 0x206462282c70012 0x460028015061a 0xcfc06182d70489 0xc17e802d0562)))) (q (q (q (w 0x10400ac001058e 0x251454b40198352 0x54215833d0622 0x415c81a9058e) (w 0x6607080158032 0x4400c830d0029 0x4c40034005800a 0x2a5c003c6f3005a)) (q (w 0x2c03e4011800a 0x81414981f704d2 0x110c1d1804b0486 0x198c06e8355084e) (w 0xb4046809701a2 0x4215802f0de6 0x4618680108017 0x214c2e9800b000d))) (q (q (w 0x440008003111a 0x8940204007800a 0xc4406a400b800e 0x4457680008023) (w 0x1c00286f30856 0x3440e40058016 0x19cc0f78360800f 0x5f41768dc70622)) (q (w 0x42e983851822 0x313401a81188017 0xa8408c400d8512 0x340058cc9006a) (w 0x264422184390146 0x9441168351005e 0x84c1cc862d06c2 0x25401f400d8002))))) (q (q (q (q (w 0x5609b80048023 0x5442d80510025 0x35c200cc0010006 0x6e002802b12e2) (w 0x6a007c00f0009 0x7a00dc0050046 0x86002801f85f2 0x10ac00840238036)) (q (w 0xc0288017005e 0x1401280c90056 0x5e01180118002 0x7240bf84df0b81) (w 0x18cc27481931706 0xe6440d80010c5e 0x1ed41858003000e 0x8c00086ab09d2))) (q (q (w 0x32c2003c019002e 0xac16e82d903fa 0x1400382f90046 0x21c43140078002) (w 0x9bc01f88b106fa 0x94017842b10aa 0x34c001802b0192 0x140698815000a)) (q (w 0x5e002801f000e 0x1400782f702f1 0x46008800f802e 0x1f40198025007d) (w 0x10ac333826f0872 0x3243798221005e 0x18b400380050056 0x44000800f0732)))) (q (q (q (w 0x41c03588da800f 0xa2417682f10622 0xac406e82bf0412 0x208402b80130102) (w 0xc163800510b6 0x1a34191806a801f 0xdf4048803f04ba 0xc02280990292)) (q (w 0x416380050056 0x362408382b68023 0x4e00085d3070a 0x10ac133801104dd) (w 0x218c0648011805e 0x5440a88550026 0x14163801b001e 0x2440d400f800e))) (q (q (w 0x4007800700a2 0xc441a788da8013 0x228c15f89450df6 0xe6431682131042) (w 0x4e00080030462 0x9340e980111155 0x46003881b0002 0xafc4a283110019)) (q (w 0x8c4009800b0022 0xe64109862d0012 0x40038003001e 0x72003c0210007) (w 0x1c001800500a2 0x2 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h22 h27 h28 h30 h44 h56 h58 h60 h62 h64 h74 h93 h96 h120 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440622 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3924,(R u1 Z5 1),(R u1 Z5 1)⟩,Z909,(R u101 Z1933 101),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z303 7),(R Z4011 u22 22),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1148 7),(R Z2168 u74 74),(R u121 Z2933 121)⟩,⟨⟨(R u27 Z496 27),Z4134,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u30 Z1448 30),(R Z2378 u126 126),Z3324⟩,⟨(R u71 Z745 71),Z1763,Z2545,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z964 u91 91),(R u101 (R u71 Z1997 71) 101),Z2786⟩,⟨⟨(R u71 Z332 71),(R Z4052 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1215 120),Z2222,(R (R Z2998 u124 124) u126 126)⟩,⟨Z548,(R Z1577 u32 32),Z2414,Z3413⟩,⟨(R u96 Z790 96),(R (R Z1843 u44 44) u164 164),Z2590,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3969,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1018,(R u120 Z2056 120),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z369 71),Z4087,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u27 Z1250 27) 57),(R u37 Z2278 37),(R u62 (R u30 Z3168 30) 62)⟩,⟨(R Z625 u5 5),(R u96 (R Z1658 u94 94) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3475⟩,⟨(R u1 Z821 1),Z1865,Z2642,Z3816⟩⟩,⟨⟨⟨Z181,Z3990,Z181,Z181⟩,Z1109,Z2117,(R u120 Z2906 120)⟩,⟨⟨Z444,Z4109,Z444,Z444⟩,(R (R Z1339 u74 74) u94 94),(R u62 Z2335 62),Z3258⟩,⟨(R Z702 u94 94),Z1729,Z2486,Z3550⟩,⟨Z884,(R u101 Z1891 101),(R u120 Z2674 120),(R Z3901 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R u101 Z1937 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z312 7),Z4020,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1165 71),Z2185,(R u121 Z2937 121)⟩,⟨⟨(R u27 Z509 27),Z4141,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u62 (R u30 Z1507 30) 62),Z2383,Z3351⟩,⟨(R u71 Z751 71),Z1788,Z2554,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3952,(R u1 Z45 1),(R u1 Z45 1)⟩,Z974,Z2022,Z2798⟩,⟨⟨(R u7 Z340 7),(R Z4056 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 Z1222 96),Z2254,Z3105⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u96 Z1637 96),Z2421,Z3425⟩,⟨(R u96 Z796 96),Z1848,Z2594,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3973,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u57 Z2067 57),Z2850⟩,⟨⟨(R u1 Z389 1),Z4091,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1270 121),(R Z2299 u173 173),Z3226⟩,⟨(R (R Z651 u69 69) u93 93),(R u37 (R u1 Z1677 1) 37),Z2462,Z3495⟩,⟨(R Z833 u145 145),Z1869,Z2646,Z3823⟩⟩,⟨⟨⟨Z185,Z3994,Z185,Z185⟩,Z1125,Z2135,(R u120 Z2910 120)⟩,⟨⟨Z452,Z4116,Z452,Z452⟩,(R u27 Z1355 27),(R u62 Z2345 62),Z3262⟩,⟨(R u7 Z713 7),Z1749,(R u57 Z2493 57),Z3602⟩,⟨Z892,(R u101 Z1898 101),(R u120 Z2680 120),(R Z3907 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z922 27),(R u101 Z1941 101),(R u101 Z2746 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4024,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨Z523,Z4148,Z523,Z523⟩,Z1553,Z2389,Z3373⟩,⟨Z769,Z1814,(R (R Z2565 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z992 u28 28) u148 148),(R Z2034 u56 56),Z2821⟩,⟨⟨(R u7 Z344 7),(R Z4060 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u120 (R u96 Z1226 96) 120),Z2262,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z593 u74 74),(R u96 Z1649 96),Z2432,Z3443⟩,⟨(R u96 Z800 96),Z1852,Z2610,Z3755⟩⟩,⟨⟨⟨Z157,(R Z3980 u22 22),Z157,Z157⟩,(R (R Z1047 u5 5) u22 22),(R u57 Z2080 57),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z402 1),Z4101,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u30 Z1305 30),(R u101 Z2311 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u30 Z671 30),(R u101 (R u65 Z1703 65) 101),Z2470,Z3505⟩,⟨(R u65 Z856 65),(R u37 Z1876 37),Z2651,Z3866⟩⟩,⟨⟨⟨Z189,(R Z4003 u22 22),Z189,Z189⟩,Z1129,(R (R Z2142 u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨Z456,Z4120,Z456,Z456⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2356,(R u96 Z3300 96)⟩,⟨(R u7 Z722 7),Z1753,(R u57 Z2506 57),Z3609⟩,⟨Z901,Z1905,Z2689,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z935 27),(R u37 (R u7 Z1971 7) 37),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z327 71),Z4028,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,Z2218,(R u121 Z2945 121)⟩,⟨⟨(R Z544 u91 91),Z4161,(R Z544 u91 91),(R Z544 u91 91)⟩,Z1568,Z2408,Z3386⟩,⟨(R Z779 u32 32),Z1822,Z2583,Z3691⟩⟩,⟨⟨⟨Z88,(R Z3964 u93 93),Z88,Z88⟩,Z1002,(R u120 Z2051 120),(R Z2831 u56 56)⟩,⟨⟨(R u71 Z365 71),Z4083,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2273 u124 124),(R u121 Z3142 121)⟩,⟨Z597,(R u96 (R Z1654 u94 94) 96),Z2437,Z3469⟩,⟨(R u96 Z804 96),Z1859,(R (R Z2618 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨Z161,Z3986,Z161,Z161⟩,(R (R Z1070 u69 69) u93 93),(R u121 Z2096 121),(R u120 Z2896 120)⟩,⟨⟨(R u65 Z431 65),Z4105,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1335 u74 74) u94 94),Z2329,Z3251⟩,⟨Z693,Z1724,Z2476,Z3525⟩,⟨Z873,(R u37 Z1885 37),(R u60 Z2661 60),Z3897⟩⟩,⟨⟨⟨Z290,(R Z4007 u22 22),Z290,Z290⟩,(R u7 Z1139 7),Z2164,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z461,Z4130,Z461,Z461⟩,(R u96 Z1432 96),Z2368,Z3319⟩,⟨(R u71 Z736 71),Z1758,(R u121 Z2523 121),Z3635⟩,⟨Z905,(R u37 Z1910 37),(R u37 Z2703 37),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3925,(R u1 Z15 1),(R u1 Z15 1)⟩,Z910,(R u101 Z1934 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z304 7),(R Z4012 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1149 7),(R Z2169 u74 74),(R u121 Z2934 121)⟩,⟨⟨Z497,Z4135,Z497,Z497⟩,(R u30 Z1449 30),(R Z2380 u126 126),Z3325⟩,⟨(R u71 Z746 71),Z1765,Z2547,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3949,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z969 u91 91),(R u101 (R u71 Z1999 71) 101),(R u120 Z2791 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4053 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u120 (R u96 Z1217 96) 120),Z2250,(R u121 Z3036 121)⟩,⟨Z551,(R u96 Z1588 96),Z2415,Z3415⟩,⟨Z791,(R (R Z1844 u44 44) u164 164),Z2591,Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3970,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,(R u120 Z2057 120),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z370 71),Z4088,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2281 37),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z626,Z1659,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u1 Z823 1),Z1866,Z2643,Z3820⟩⟩,⟨⟨⟨Z182,Z3991,Z182,Z182⟩,Z1121,Z2122,(R u120 Z2907 120)⟩,⟨⟨Z447,Z4113,Z447,Z447⟩,(R (R Z1340 u74 74) u94 94),(R u62 Z2341 62),Z3259⟩,⟨(R (R Z703 u74 74) u94 94),Z1732,Z2487,Z3551⟩,⟨(R Z885 u22 22),(R u101 Z1892 101),Z2676,(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,Z918,(R u101 Z1938 101),(R u101 Z2734 101)⟩,⟨⟨(R u7 Z314 7),Z4021,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),Z2188,(R u121 Z2938 121)⟩,⟨⟨(R u27 Z512 27),Z4142,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u62 (R u30 Z1510 30) 62),Z2385,Z3352⟩,⟨Z758,Z1791,Z2560,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,Z980,Z2024,(R Z2804 u126 126)⟩,⟨⟨(R u7 Z341 7),(R Z4057 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u120 (R u96 Z1223 96) 120),Z2256,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u96 Z1638 96),Z2424,Z3427⟩,⟨Z797,Z1849,Z2600,Z3752⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,Z1034,(R u57 Z2070 57),Z2858⟩,⟨⟨(R u1 Z395 1),Z4092,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 Z1271 121),(R u101 Z2304 101),Z3231⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),Z2463,Z3496⟩,⟨(R u65 Z840 65),Z1870,Z2647,Z3824⟩⟩,⟨⟨⟨Z186,Z3998,Z186,Z186⟩,(R Z1126 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2911 120)⟩,⟨⟨Z453,Z4117,Z453,Z453⟩,(R u27 Z1358 27),(R u62 Z2346 62),Z3263⟩,⟨(R u7 Z714 7),Z1750,(R u57 Z2497 57),Z3603⟩,⟨Z895,(R u101 Z1899 101),Z2683,(R Z3908 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3939,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z926 27),Z1957,Z2748⟩,⟨⟨(R u71 Z319 71),Z4025,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨Z526,Z4152,Z526,Z526⟩,(R u27 Z1564 27),Z2392,Z3382⟩,⟨Z771,Z1817,(R (R Z2566 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3960,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z994 u28 28) u148 148),(R Z2035 u56 56),Z2824⟩,⟨⟨(R u71 Z362 71),(R Z4064 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 Z1227 120),Z2264,(R u57 Z3116 57)⟩,⟨(R Z594 u74 74),(R u96 Z1650 96),Z2433,Z3445⟩,⟨(R u96 Z801 96),Z1853,Z2613,Z3756⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,Z1050,(R u57 Z2083 57),(R u120 Z2890 120)⟩,⟨⟨(R Z410 u137 137),Z4102,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2313 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z674 u142 142),(R u101 (R u65 Z1704 65) 101),Z2472,Z3519⟩,⟨Z864,(R u37 Z1879 37),(R u60 Z2655 60),Z3868⟩⟩,⟨⟨⟨Z190,(R Z4004 u22 22),Z190,Z190⟩,(R u7 Z1132 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z458,Z4121,Z458,Z458⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2359,(R u120 (R u96 Z3310 96) 120)⟩,⟨(R u7 Z723 7),Z1754,Z2511,Z3610⟩,⟨Z902,(R u37 Z1906 37),(R u120 Z2692 120),Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3944 u93 93),Z35,Z35⟩,Z940,(R u37 (R u7 Z1973 7) 37),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u71 Z328 71),Z4029,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1206 u22 22) u32 32) u56 56),Z2219,(R u121 Z2980 121)⟩,⟨(R Z545 u91 91),Z1569,Z2409,Z3388⟩,⟨(R Z782 u32 32),Z1831,Z2586,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3966,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1010,(R u120 Z2053 120),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z366 71),Z4084,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1244 57),(R Z2274 u124 124),(R u121 Z3143 121)⟩,⟨(R Z598 u74 74),(R u96 (R Z1655 u94 94) 96),Z2439,Z3471⟩,⟨Z806,Z1861,(R (R Z2619 u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨Z162,Z3987,Z162,Z162⟩,(R (R Z1073 u69 69) u93 93),(R u121 Z2100 121),(R u120 Z2898 120)⟩,⟨⟨(R Z436 u74 74),Z4106,(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1336 u94 94),Z2330,Z3253⟩,⟨(R (R Z699 u74 74) u94 94),Z1726,Z2482,Z3545⟩,⟨Z878,(R u37 (R Z1888 u5 5) 37),(R u60 Z2662 60),Z3898⟩⟩,⟨⟨⟨Z293,(R Z4008 u22 22),Z293,Z293⟩,(R u7 Z1143 7),(R Z2165 u74 74),(R u121 Z2930 121)⟩,⟨⟨Z462,Z4131,Z462,Z462⟩,Z1434,Z2370,Z3321⟩,⟨(R u71 Z739 71),Z1759,(R u121 Z2525 121),Z3637⟩,⟨Z906,(R u37 Z1911 37),(R u37 Z2706 37),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z913,(R u101 Z1935 101),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z305 7),(R Z4016 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1161 71),Z2170,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z499 27),Z4139,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u30 Z1450 30),(R Z2381 u126 126),Z3327⟩,⟨(R u71 Z748 71),Z1773,Z2548,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3950,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,(R u101 (R u71 Z2000 71) 101),(R u120 Z2792 120)⟩,⟨⟨Z334,(R Z4054 u93 93),Z334,Z334⟩,(R u96 Z1219 96),Z2251,(R u121 Z3037 121)⟩,⟨Z557,(R u96 Z1589 96),Z2418,Z3417⟩,⟨(R u96 Z794 96),Z1845,Z2592,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3971,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1021,Z2059,Z2843⟩,⟨⟨Z386,Z4089,Z386,Z386⟩,(R u57 Z1253 57),(R u37 Z2287 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z629,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u1 Z827 1),Z1867,Z2644,Z3821⟩⟩,⟨⟨⟨Z183,Z3992,Z183,Z183⟩,(R Z1123 u94 94),Z2124,(R u120 Z2908 120)⟩,⟨⟨Z450,Z4114,Z450,Z450⟩,(R u27 Z1352 27),Z2342,Z3260⟩,⟨(R (R Z704 u74 74) u94 94),Z1734,Z2488,Z3599⟩,⟨(R Z887 u22 22),(R u101 Z1895 101),Z2677,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z919 27),(R u101 Z1939 101),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z315 7),Z4022,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1169 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,(R u62 (R u30 Z1519 30) 62),Z2386,Z3353⟩,⟨Z759,Z1799,(R (R Z2562 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,Z982,Z2026,Z2806⟩,⟨⟨(R u7 Z342 7),(R Z4058 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u120 Z1224 120),Z2258,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u96 Z1639 96),Z2427,Z3430⟩,⟨(R u96 Z798 96),Z1850,Z2604,Z3753⟩⟩,⟨⟨⟨Z155,Z3975,Z155,Z155⟩,Z1041,(R u57 Z2074 57),(R u120 Z2886 120)⟩,⟨⟨(R u1 Z396 1),Z4093,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1282 u91 91) u93 93),(R u101 Z2307 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u30 Z655 30),(R u101 (R u65 Z1692 65) 101),Z2465,Z3500⟩,⟨(R u65 Z843 65),(R u37 Z1873 37),(R u60 Z2649 60),Z3825⟩⟩,⟨⟨⟨Z187,(R Z3999 u22 22),Z187,Z187⟩,(R Z1127 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨⟨Z454,Z4118,Z454,Z454⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u62 Z2348 62),(R u120 Z3298 120)⟩,⟨(R u7 Z716 7),Z1751,(R u57 Z2499 57),Z3604⟩,⟨Z897,(R u101 Z1901 101),(R u120 Z2685 120),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3940,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z928 27),Z1958,Z2753⟩,⟨⟨(R u71 Z320 71),Z4026,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),Z2201,(R u121 Z2943 121)⟩,⟨⟨Z532,Z4153,Z532,Z532⟩,(R u27 Z1565 27),Z2404,Z3384⟩,⟨Z773,Z1818,(R (R Z2567 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3961 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z995 u28 28) u148 148),Z2048,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z363 71),Z4079,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u120 (R u96 Z1228 96) 120),Z2267,(R u57 Z3117 57)⟩,⟨(R Z595 u74 74),(R u96 Z1651 96),Z2434,Z3446⟩,⟨Z802,Z1857,(R (R Z2615 u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨Z159,(R Z3983 u93 93),Z159,Z159⟩,Z1053,Z2086,(R u120 Z2893 120)⟩,⟨⟨(R u65 Z424 65),Z4103,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1316,(R u101 Z2317 101),(R (R Z3237 u59 59) u191 191)⟩,⟨Z680,Z1712,Z2473,Z3521⟩,⟨Z866,(R u37 Z1880 37),(R u60 Z2656 60),Z3895⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z4005 u22 22),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u7 Z1135 7),Z2145,(R u57 Z2927 57)⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2362,Z3317⟩,⟨(R u7 Z725 7),Z1755,(R u121 Z2516 121),Z3613⟩,⟨Z903,(R u37 Z1907 37),(R Z2697 u124 124),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3946,(R u1 Z37 1),(R u1 Z37 1)⟩,Z947,(R u37 (R u7 Z1974 7) 37),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z330 71),Z4033,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1210 96),Z2220,(R u121 Z2981 121)⟩,⟨Z546,(R u27 Z1571 27),Z2411,Z3390⟩,⟨(R u96 Z787 96),(R (R Z1839 u44 44) u164 164),Z2588,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3967,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1011,(R u120 Z2054 120),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z367 71),Z4085,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1245 57),(R Z2275 u124 124),(R u62 Z3166 62)⟩,⟨Z599,(R u96 (R Z1656 u94 94) 96),Z2444,Z3472⟩,⟨Z811,Z1862,Z2626,Z3813⟩⟩,⟨⟨⟨Z163,Z3988,Z163,Z163⟩,(R (R Z1075 u69 69) u93 93),(R u121 Z2102 121),(R u120 Z2900 120)⟩,⟨⟨Z441,Z4107,Z441,Z441⟩,(R (R Z1337 u74 74) u94 94),(R u62 Z2332 62),Z3256⟩,⟨(R Z700 u74 74),Z1727,Z2484,Z3546⟩,⟨Z879,(R u101 Z1889 101),Z2663,Z3899⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4009 u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1145 7),(R Z2166 u74 74),(R u121 Z2931 121)⟩,⟨⟨Z465,Z4132,Z465,Z465⟩,(R u96 Z1437 96),Z2373,Z3322⟩,⟨(R u71 Z740 71),Z1760,(R u121 Z2529 121),Z3641⟩,⟨Z907,(R u37 Z1913 37),(R u37 Z2710 37),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R u65 Z19 65),(R u65 Z19 65)⟩,Z914,(R u101 Z1936 101),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z306 7),(R Z4018 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),Z2181,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z503 27),Z4140,(R u27 Z503 27),(R u27 Z503 27)⟩,(R Z1473 u157 157),Z2382,Z3328⟩,⟨(R u71 Z749 71),Z1787,Z2551,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3951,(R u1 Z44 1),(R u1 Z44 1)⟩,Z973,Z2011,(R u120 Z2795 120)⟩,⟨⟨(R u7 Z339 7),(R Z4055 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u120 Z1221 120),Z2253,(R u121 Z3039 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1605 u91 91) u93 93),Z2420,Z3424⟩,⟨Z795,Z1846,Z2593,Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3972,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,Z2064,Z2847⟩,⟨⟨Z387,Z4090,Z387,Z387⟩,(R u57 Z1254 57),(R u37 Z2291 37),Z3211⟩,⟨Z632,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3493⟩,⟨(R u1 Z828 1),Z1868,Z2645,Z3822⟩⟩,⟨⟨⟨Z184,Z3993,Z184,Z184⟩,(R Z1124 u94 94),Z2126,(R u120 Z2909 120)⟩,⟨⟨Z451,Z4115,Z451,Z451⟩,(R u27 Z1353 27),(R u62 Z2343 62),Z3261⟩,⟨(R u7 Z710 7),Z1735,(R u57 Z2490 57),Z3601⟩,⟨(R Z889 u22 22),(R u101 Z1896 101),(R u120 Z2679 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,(R u101 Z1940 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z316 7),Z4023,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1171 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨Z520,Z4147,Z520,Z520⟩,(R (R u30 (R Z1521 u22 22) 30) u32 32),Z2388,Z3359⟩,⟨Z765,Z1813,(R (R Z2563 u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z991 u28 28) u148 148),Z2029,Z2817⟩,⟨⟨(R u7 Z343 7),(R Z4059 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 Z1225 96),Z2260,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z591,(R u96 Z1642 96),Z2430,Z3441⟩,⟨Z799,Z1851,Z2606,Z3754⟩⟩,⟨⟨⟨Z156,Z3979,Z156,Z156⟩,(R (R Z1046 u5 5) u22 22),(R u57 Z2076 57),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z398 1),Z4094,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1288,(R u101 Z2310 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u30 Z664 30),(R u101 (R u65 Z1698 65) 101),Z2468,Z3501⟩,⟨(R u65 Z849 65),(R u37 Z1875 37),Z2650,Z3854⟩⟩,⟨⟨⟨Z188,(R (R Z4001 u22 22) u93 93),Z188,Z188⟩,(R Z1128 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2351,(R u120 (R u96 Z3299 96) 120)⟩,⟨(R u7 Z720 7),Z1752,(R u57 Z2503 57),Z3608⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),(R u120 Z2686 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3941 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z932 27),(R u37 (R u7 Z1962 7) 37),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z321 71),Z4027,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,Z2217,(R u121 Z2944 121)⟩,⟨⟨(R Z540 u91 91),Z4157,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u27 Z1566 27),Z2406,Z3385⟩,⟨Z776,Z1819,Z2582,Z3690⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3962,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z996 u28 28) u148 148),(R u120 Z2049 120),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z364 71),Z4080,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1235,(R Z2272 u124 124),(R u57 Z3118 57)⟩,⟨(R Z596 u74 74),(R u96 (R Z1653 u94 94) 96),Z2435,Z3449⟩,⟨(R u96 Z803 96),Z1858,(R (R Z2616 u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨Z160,Z3985,Z160,Z160⟩,Z1056,(R u121 Z2093 121),(R u120 Z2895 120)⟩,⟨⟨(R u65 Z430 65),Z4104,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1329,Z2325,Z3247⟩,⟨Z687,Z1723,Z2475,Z3524⟩,⟨Z868,(R u37 Z1883 37),Z2657,Z3896⟩⟩,⟨⟨⟨Z287,(R Z4006 u22 22),Z287,Z287⟩,(R u7 Z1137 7),Z2154,(R u57 Z2928 57)⟩,⟨⟨Z460,Z4123,Z460,Z460⟩,(R u96 Z1431 96),Z2366,Z3318⟩,⟨(R Z728 u143 143),Z1756,(R u121 Z2519 121),Z3632⟩,⟨Z904,(R u37 Z1908 37),Z2700,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,Z950,(R u101 (R u71 Z1988 71) 101),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z331 71),(R Z4051 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 Z1213 96),Z2221,(R u121 Z2982 121)⟩,⟨Z547,(R u27 Z1572 27),Z2412,Z3412⟩,⟨Z788,(R (R Z1842 u44 44) u164 164),Z2589,Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3968,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1017,Z2055,(R u120 Z2837 120)⟩,⟨⟨(R u71 Z368 71),Z4086,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 (R u27 Z1248 27) 57),Z2276,(R u62 (R u30 Z3167 30) 62)⟩,⟨(R Z621 u5 5),(R u96 Z1657 96),Z2450,Z3473⟩,⟨(R u1 Z814 1),Z1864,Z2641,Z3814⟩⟩,⟨⟨⟨Z164,Z3989,Z164,Z164⟩,Z1106,(R u121 Z2106 121),(R u120 Z2904 120)⟩,⟨⟨Z443,Z4108,Z443,Z443⟩,(R Z1338 u74 74),Z2333,Z3257⟩,⟨(R (R Z701 u74 74) u94 94),Z1728,Z2485,Z3548⟩,⟨Z880,(R u101 Z1890 101),(R u60 Z2667 60),Z3900⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4010 u22 22),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1146 7),(R Z2167 u74 74),(R u121 Z2932 121)⟩,⟨⟨Z493,Z4133,Z493,Z493⟩,(R (R Z1444 u91 91) u124 124),(R Z2376 u126 126),Z3323⟩,⟨(R u71 Z742 71),Z1761,Z2541,Z3644⟩,⟨Z908,(R u101 Z1932 101),(R u37 Z2712 37),Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
