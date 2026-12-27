import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2447921 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 69827243663423) (lf 286725) (lf 286725)) (lf 123708011454609) (lf 140750441808032) (lf 486445941139456036)) (node (node (lf 112710479093893) (lf 3227943) (lf 112710479093893) (lf 112710479093893)) (lf 819750800968704162) (lf 7315628109) (lf 1080992019110461640)) (node (node (lf 47830836387863) (lf 123155503644696) (lf 47830836387863) (lf 47830836387863)) (lf 1062946280693858444) (lf 53332287348761) (lf 69826572574767)) (node (node (lf 414348759850500108) (lf 1966192) (lf 414348759850500108) (lf 414348759850500108)) (lf 12282388643) (lf 12913288357382577635358) (lf 2007219))) (node (node (node (lf 4630814725) (lf 141304359002337) (lf 4630814725) (lf 4630814725)) (lf 8338730055520019054755) (lf 56630687899719) (lf 61029808365639)) (node (node (lf 3288473609) (lf 3342661) (lf 3288473609) (lf 3288473609)) (lf 101716705222823) (lf 62127843418185) (lf 15772442795)) (node (node (lf 819742003801809042) (lf 105564391079976) (lf 819742003801809042) (lf 819742003801809042)) (lf 1450033) (lf 1794139) (lf 1144046262788374758)) (node (node (lf 2080595991) (lf 139653278580836) (lf 2080595991) (lf 2080595991)) (lf 100617327796375) (lf 53332690051105) (lf 974951))) (node (node (node (lf 40134925950981) (lf 3260675) (lf 40134925950981) (lf 40134925950981)) (lf 55528357404677) (lf 3837319124235667931144) (lf 9076870067985174806694)) (node (node (lf 1543675923) (lf 3195229) (lf 1543675923) (lf 1543675923)) (lf 1342130966160048171) (lf 132506252353681) (lf 68726792429613)) (node (node (lf 396334361072533512) (lf 131952938975276) (lf 396334361072533512) (lf 396334361072533512)) (lf 62126769446929) (lf 1810525) (lf 508966138500743216)) (node (lf 53328528793629) (lf 12013887643) (lf 141302345474265) (lf 8523849851))) (node (node (node (lf 110512261177481) (lf 3326223) (lf 110512261177481) (lf 110512261177481)) (lf 56628540153895) (lf 8560262142083443753096) (lf 7047258153)) (node (node (lf 1677893651) (lf 3211631) (lf 1677893651) (lf 1677893651)) (lf 486415151055323172) (lf 4353827965996922093590) (lf 139104396091565)) (node (node (lf 7969822190145161576584) (lf 126456722931776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106114751733905) (lf 139103053652125) (lf 9445818464106941382832)) (node (lf 87046201075363972919820304) (lf 11732696719620923834398) (lf 7181492323) (lf 68727664902236)))) (node (node (node (node (lf 1335429) (lf 572024230804963390) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 55530505183301) (lf 134706081112293)) (node (node (lf 918828891648401540) (lf 3244337) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786663461) (lf 14027432133) (lf 1925227)) (node (node (lf 10256632915856673923090) (lf 92369446043676) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 7449485359) (lf 6510288969) (lf 13503584177088541573166)) (node (node (lf 121506572230805) (lf 125358687682646) (lf 121506572230805) (lf 121506572230805)) (lf 3422855189) (lf 140202833862871) (lf 2023603))) (node (node (node (lf 13221568645) (lf 141304358772929) (lf 13221568645) (lf 13221568645)) (lf 55528088969251) (lf 127008023060679) (lf 4353900032388126785574)) (node (node (lf 5436219409) (lf 3342663) (lf 5436219409) (lf 5436219409)) (lf 97318121808009) (lf 53331750363153) (lf 68727060930667)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 35737416622121) (lf 6376087635) (lf 1144045712696983726)) (node (node (lf 6375596055) (lf 138554572243056) (lf 6375596055) (lf 6375596055)) (lf 1107986675685277846) (lf 436900847076180000) (lf 8523800663))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130211) (lf 119310502125765) (lf 57731273498697)) (node (node (lf 5570224147) (lf 3211615) (lf 5570224147) (lf 5570224147)) (lf 129204361732267) (lf 5839151123) (lf 110016824881924623630434348)) (node (node (lf 88520954929289) (lf 109963377180726) (lf 88520954929289) (lf 88520954929289)) (lf 97318524526761) (lf 68725987057741) (lf 132507192107185)) (node (lf 35736342732825) (lf 16778674330) (lf 141302345441489) (lf 8523833435))) (node (node (node (lf 900812294115631236) (lf 3227927) (lf 900812294115631236) (lf 900812294115631236)) (lf 10847144907794660253730) (lf 181426532859980) (lf 62129453998121)) (node (node (lf 1946329093) (lf 3342703) (lf 1946329093) (lf 1946329093)) (lf 97318390292645) (lf 119311441649815) (lf 130307497500845)) (node (node (lf 10671595675) (lf 1638472) (lf 10671595675) (lf 10671595675)) (lf 7084346957107568115856) (lf 1135028616763637916) (lf 974899)) (node (lf 106113677910169) (lf 4362584112) (lf 15772459235) (lf 8389492828)))) (node (node (node (node (lf 872488965) (lf 140204310388959) (lf 872488965) (lf 872488965)) (lf 3422904355) (lf 125907840344261) (lf 9003074085041039229124)) (node (node (lf 1302673) (lf 3211583) (lf 1302673) (lf 1302673)) (lf 468400752277372964) (lf 15906480325) (lf 7449960547)) (node (node (lf 118207768879251) (lf 1277980) (lf 118207768879251) (lf 118207768879251)) (lf 7449600047) (lf 123709622509769) (lf 132507192090799)) (node (node (lf 990879889489084564) (lf 125359358771296) (lf 990879889489084564) (lf 990879889489084564)) (lf 294932) (lf 122610245099679) (lf 1859795))) (node (node (node (lf 11074183301) (lf 141303419248833) (lf 11074183301) (lf 11074183301)) (lf 3020234789) (lf 1646665) (lf 131407277777063)) (node (node (lf 10805715081) (lf 3293515) (lf 10805715081) (lf 10805715081)) (lf 128105521160329) (lf 12396716465226405969936) (lf 68726792478765)) (node (node (lf 48930482233367) (lf 138549740404776) (lf 48930482233367) (lf 48930482233367)) (lf 26941055115281) (lf 16846135515) (lf 62129856716849)) (node (lf 10805829783) (lf 106115288719529) (lf 123710025212121) (lf 7986667575))) (node (node (node (lf 84122371432581) (lf 3178765) (lf 84122371432581) (lf 84122371432581)) (lf 125905424130181) (lf 119310502125705) (lf 62129454243881)) (node (node (lf 12013707411) (lf 3342687) (lf 12013707411) (lf 12013707411)) (lf 11745452195) (lf 14430134419) (lf 132507057873069)) (node (node (lf 119309428007063) (lf 126456051843126) (lf 119309428007063) (lf 119309428007063)) (lf 132503030849705) (lf 12839366271999406604316) (lf 132507057856721)) (node (lf 53330676293661) (lf 35738356211759) (lf 9445746397716005191840) (lf 2072827))) (node (node (node (lf 9887797112474236461060) (lf 3178785) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127004935774371) (lf 15705260236) (lf 128108608659625)) (node (node (lf 85772108734610) (lf 85772107743256) (lf 85772108734610) (lf 85772108734610)) (lf 130303739125901) (lf 8191327264458147414166) (lf 8855504637150434525356)) (node (node (lf 10671579283) (lf 126457259802696) (lf 10671579283) (lf 10671579283)) (lf 8855301943827363070096) (lf 69825498701915) (lf 811091)) (node (lf 106113677893785) (lf 4362469408) (lf 15772442787) (lf 9445872513900345131228)))) (node (node (node (node (lf 1409392645) (lf 1153061709118554334) (lf 1409392645) (lf 1409392645)) (lf 12013838499) (lf 125358017413317) (lf 9003074083391570215076)) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (lf 97318121824421) (lf 15906480269) (lf 15906726115)) (node (node (lf 100615985488019) (lf 126454307012636) (lf 100615985488019) (lf 100615985488019)) (lf 11745452199) (lf 123159866687688) (lf 140203773485287)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (lf 531458844581576742) (lf 1008928926708973726) (lf 16980549861))) (node (node (node (lf 1122313) (lf 3162371) (lf 1122313) (lf 1122313)) (lf 6778331173) (lf 57729259986953) (lf 9076870068535266394278)) (node (node (lf 14027071633) (lf 3342673) (lf 14027071633) (lf 14027071633)) (lf 8560118005452542083208) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 144128933447761928) (lf 117659287601196) (lf 144128933447761928) (lf 144128933447761928)) (lf 62125695672337) (lf 14967070875) (lf 508967238281003056)) (node (lf 14966579351) (lf 105565532897448) (lf 141302345490641) (lf 16577781975))) (node (node (node (lf 110511187370117) (lf 3211535) (lf 110511187370117) (lf 110511187370117)) (lf 30239321546787) (lf 7969930299079227113608) (lf 7584161893)) (node (node (lf 14161207443) (lf 3195245) (lf 14161207443) (lf 14161207443)) (lf 1417261) (lf 47834326425623) (lf 139104396091621)) (node (node (lf 6789122479188201341064) (lf 1572928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030833321) (lf 139103053766813) (lf 9445818464107210014928)) (node (lf 53330676293649) (lf 69823350956063) (lf 1859683) (lf 2056427))) (node (node (node (lf 95117487743109) (lf 3326241) (lf 95117487743109) (lf 95117487743109)) (lf 100617059360931) (lf 7315529805) (lf 132506789388489)) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (lf 1062946280693907620) (lf 9076798001593970114710) (lf 62129856929895)) (node (node (lf 1286173) (lf 1753174) (lf 1286173) (lf 1286173)) (lf 417811) (lf 69825498701855) (lf 2023669)) (node (lf 123708011454621) (lf 141300197630113) (lf 55531981545509) (lf 1139548161054703836))))) (node (node (node (node (node (lf 286739) (lf 69826438225983) (lf 286739) (lf 286739)) (lf 7084274890716363292816) (lf 1153027619828400288) (lf 468429893160960036)) (node (node (lf 112711552835717) (lf 3309863) (lf 112711552835717) (lf 112711552835717)) (lf 1035923583082487970) (lf 6241755149) (lf 1080992019110461608)) (node (node (lf 47832447000599) (lf 125354526933016) (lf 47832447000599) (lf 47832447000599)) (lf 1433647) (lf 5973401673) (lf 69826438324327)) (node (node (lf 88521223397517) (lf 2064508) (lf 88521223397517) (lf 88521223397517)) (lf 12282388627) (lf 123710025195735) (lf 2056439))) (node (node (node (lf 9463472261) (lf 141304359002305) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 179226167279687) (lf 61029808136231)) (node (node (lf 5435957257) (lf 3211591) (lf 5435957257) (lf 5435957257)) (lf 97318121824393) (lf 62128917192781) (lf 9224444023324234498218)) (node (node (lf 963857191877664914) (lf 109962437656616) (lf 963857191877664914) (lf 963857191877664914)) (lf 26941189365801) (lf 6376104027) (lf 1080995317913796782)) (node (node (lf 4228112411) (lf 131956831289446) (lf 4228112411) (lf 4228112411)) (lf 135801968320663) (lf 53332689952801) (lf 974935))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (lf 6778298373) (lf 3837319128084159971336) (lf 1908841)) (node (node (lf 3422724115) (lf 3244381) (lf 3422724115) (lf 3422724115)) (lf 1342130966160039970) (lf 1008921229187940496) (lf 59930162339885)) (node (node (lf 84122774184073) (lf 138550008840236) (lf 84122774184073) (lf 84122774184073)) (lf 91880723694654925561987088) (lf 68725987057755) (lf 132507192107241)) (node (lf 35736342749209) (lf 16845725851) (lf 123709890961569) (lf 8389615723))) (node (node (node (lf 110512261243017) (lf 3178773) (lf 110512261243017) (lf 110512261243017)) (lf 56628540137507) (lf 745549) (lf 57731139051561)) (node (node (lf 1946329107) (lf 3244399) (lf 1946329107) (lf 1946329107)) (lf 486415151055323148) (lf 4353854988144777674774) (lf 132507057627309)) (node (node (lf 7969822190145161560200) (lf 131954281152576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607913) (lf 1135030266232520908) (lf 9445818463007429755056)) (node (lf 88521357631641) (lf 11732696719070564040734) (lf 6913024035) (lf 8389607532)))) (node (node (node (node (lf 1335443) (lf 572024230268092478) (lf 1335443) (lf 1335443)) (lf 6644080675) (lf 55530236715013) (lf 130307766132933)) (node (node (lf 253969) (lf 3260721) (lf 253969) (lf 253969)) (lf 26940786663433) (lf 14832771277) (lf 7449976939)) (node (node (lf 10256777031044749778962) (lf 94568469331996) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 4228243499) (lf 53332287234073) (lf 13503584176538450182190)) (node (node (lf 121506572230797) (lf 126458199326806) (lf 121506572230797) (lf 121506572230797)) (lf 409636) (lf 123710025162911) (lf 2056419))) (node (node (node (lf 10000375941) (lf 141304224686305) (lf 10000375941) (lf 10000375941)) (lf 3020202019) (lf 14362935495) (lf 4353927054535982366758)) (node (node (lf 2951695242168969035784) (lf 3195211) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 128104984289445) (lf 62127843385361) (lf 62129722712109)) (node (node (lf 18143619768341) (lf 125355600674856) (lf 18143619768341) (lf 18143619768341)) (lf 62125695688745) (lf 8255168603) (lf 1974385)) (node (node (lf 6375858207) (lf 139654083887216) (lf 6375858207) (lf 6375858207)) (lf 9076626847213796245654) (lf 436900847076114464) (lf 8523800631))) (node (node (node (lf 9740061028098951421956) (lf 3211529) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905692565667) (lf 128106595147973) (lf 57731273498665)) (node (node (lf 5570256915) (lf 3244383) (lf 5570256915) (lf 5570256915)) (lf 11611234467) (lf 6107586579) (lf 110016824868412175078228012)) (node (node (lf 101715631349911) (lf 1490998) (lf 101715631349911) (lf 101715631349911)) (lf 106114751783085) (lf 53332555702301) (lf 141303419363561)) (node (lf 53328528777241) (lf 16778608794) (lf 123709622460577) (lf 17114833147))) (node (node (node (lf 1155085) (lf 3277079) (lf 1155085) (lf 1155085)) (lf 10847144912193109418018) (lf 1794253) (lf 7047028777)) (node (node (lf 10182728842672787832836) (lf 3252619) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 97318390292621) (lf 118211661586583) (lf 139104127393965)) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (lf 8855301943827497320616) (lf 1135030266232406172) (lf 1007715)) (node (lf 123705863954585) (lf 4362584096) (lf 15369789603) (lf 141304224719085)))) (node (node (node (node (lf 1409359877) (lf 9445881521099734106334) (lf 1409359877) (lf 1409359877)) (lf 3615787041520735256611) (lf 112713432342661) (lf 9003074085041039229092)) (node (node (lf 1433745) (lf 3277119) (lf 1433745) (lf 1433745)) (lf 468396903785332744) (lf 13758931085) (lf 8255299691)) (node (node (lf 100615985504407) (lf 117658213859356) (lf 100615985504407) (lf 100615985504407)) (lf 11879702699) (lf 123709622509721) (lf 140203907735783)) (node (node (lf 990879889489084556) (lf 126458870415456) (lf 990879889489084556) (lf 990879889489084556)) (lf 1499191) (lf 140202699612319) (lf 1859763))) (node (node (node (lf 13221666949) (lf 1157564759124345056) (lf 13221666949) (lf 13221666949)) (lf 24741763391493) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 11879456905) (lf 3342667) (lf 11879456905) (lf 11879456905)) (lf 6789194545579406164104) (lf 123709085556937) (lf 68727060930661)) (node (node (lf 18143619751945) (lf 139649252048936) (lf 18143619751945) (lf 18143619751945)) (lf 62125695672361) (lf 14832853147) (lf 62129722695729)) (node (lf 14966595743) (lf 106115288719513) (lf 123710025212113) (lf 17114783975))) (node (node (node (lf 92918464454789) (lf 3195149) (lf 92918464454789) (lf 92918464454789)) (lf 125905692565637) (lf 128106595147913) (lf 7047274569)) (node (node (lf 14161191059) (lf 3195235) (lf 14161191059) (lf 14161191059)) (lf 15772016811) (lf 14698569875) (lf 139104127639781)) (node (node (lf 101715094446217) (lf 131953610063926) (lf 101715094446217) (lf 101715094446217)) (lf 132504104607919) (lf 12839492372788972978204) (lf 132507057856689)) (node (lf 35736342700049) (lf 35738356211743) (lf 9445746397716005126304) (lf 17114816747))) (node (node (node (lf 9887797121270329483268) (lf 3211553) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100617059377319) (lf 1679437) (lf 132506789404873)) (node (node (lf 83572884127876) (lf 92369177608216) (lf 83572884127876) (lf 83572884127876)) (lf 130304007577765) (lf 9076798002144061571222) (lf 9298240007368015970476)) (node (node (lf 14698143899) (lf 131954818023496) (lf 14698143899) (lf 14698143899)) (lf 1466419) (lf 53332690034719) (lf 811059)) (node (lf 123705863938201) (lf 106115288670369) (lf 1053968771944571042) (lf 1153060609606975724)))) (node (node (node (node (lf 2483134469) (lf 1153061708850118878) (lf 2483134469) (lf 2483134469)) (lf 11476983971) (lf 112163609419908) (lf 9003074085041038983332)) (node (node (lf 2214731789) (lf 3195205) (lf 2214731789) (lf 2214731789)) (lf 101716168335525) (lf 8707854109071898083468) (lf 15906726059)) (node (node (lf 118208171532435) (lf 139648446742556) (lf 118208171532435) (lf 118208171532435)) (lf 16040452267) (lf 123159866687640) (lf 131407411994799)) (node (node (lf 2214846487) (lf 126459138850916) (lf 2214846487) (lf 2214846487)) (lf 531458844581576726) (lf 1144037465621479582) (lf 16913440996))) (node (node (node (lf 22541129293829) (lf 3195139) (lf 22541129293829) (lf 22541129293829)) (lf 55528088969221) (lf 44535120437257) (lf 8781695141208057757862)) (node (node (lf 14027202705) (lf 3227987) (lf 14027202705) (lf 14027202705)) (lf 8560118009301034123400) (lf 132506252353737) (lf 68727060930605)) (node (node (lf 396334361072549908) (lf 123156845821996) (lf 396334361072549908) (lf 396334361072549908)) (lf 35737416572945) (lf 14698569883) (lf 4169459615997977296944)) (node (lf 999887088878043286) (lf 105565532897432) (lf 123710025113761) (lf 16577781943))) (node (node (node (lf 110512261111941) (lf 3244303) (lf 110512261111941) (lf 110512261111941)) (lf 56627600613411) (lf 8560226109437932765320) (lf 62129454227529)) (node (node (lf 14161240211) (lf 3244397) (lf 14161240211) (lf 14161240211)) (lf 26941055082509) (lf 52232641372183) (lf 132507057823949)) (node (node (lf 7969714099905612644488) (lf 117660629778496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751766673) (lf 139103322218701) (lf 9445818464107210014896)) (node (lf 87045020344130017658339344) (lf 69823216672815) (lf 6913040483) (lf 2056411))) (node (node (node (lf 95118293082253) (lf 3178789) (lf 95118293082253) (lf 95118293082253)) (lf 127005338427555) (lf 5436448781) (lf 132506789388457)) (node (node (lf 30238247673875) (lf 109961363914776) (lf 30238247673875) (lf 30238247673875)) (lf 8707655931444491223180) (lf 1777753) (lf 69826572574827)) (node (node (lf 51129505521685) (lf 1835104) (lf 51129505521685) (lf 51129505521685)) (lf 3691405347) (lf 69825364451415) (lf 2056437)) (node (lf 106113677861009) (lf 106115221553312) (lf 59930430971941) (lf 1153060609204256988))))) (node (node (node (node (node (lf 141839281831940) (lf 572024230805094494) (lf 141839281831940) (lf 141839281831940)) (lf 8264866511433774596240) (lf 1153027619828400288) (lf 486445941139210276)) (node (node (lf 112711552966797) (lf 3195179) (lf 112711552966797) (lf 112711552966797)) (lf 1035927981531652258) (lf 7315496973) (lf 1080992019110232232)) (node (node (lf 47832446984211) (lf 131951596797976) (lf 47832446984211) (lf 47832446984211)) (lf 3288719399) (lf 48934106505241) (lf 69826438291503)) (node (node (lf 121506840682651) (lf 2080894) (lf 121506840682651) (lf 121506840682651)) (lf 1466531) (lf 140202833862875) (lf 2023651))) (node (node (node (lf 10000343173) (lf 141304358904033) (lf 10000343173) (lf 10000343173)) (lf 24741763391523) (lf 179227241021511) (lf 4353927054535982596166)) (node (node (lf 3288604689) (lf 3227975) (lf 3288604689) (lf 3288604689)) (lf 101716168335497) (lf 53331750395921) (lf 1941613)) (node (node (lf 963870386419859607) (lf 1376296) (lf 963870386419859607) (lf 963870386419859607)) (lf 35737416622125) (lf 6241869907) (lf 1144046262788374702)) (node (node (lf 6375596059) (lf 138553901154406) (lf 6375596059) (lf 6375596059)) (lf 828762948696850582) (lf 53332555735073) (lf 974903))) (node (node (node (lf 40133852274697) (lf 3326211) (lf 40133852274697) (lf 40133852274697)) (lf 88255274378863047984037892) (lf 3837319128084159954952) (lf 62129454243941)) (node (node (lf 5570207763) (lf 3277149) (lf 5570207763) (lf 5570207763)) (lf 96218878664867) (lf 1080987069898653840) (lf 68726792233005)) (node (node (lf 101715094462613) (lf 139649520484396) (lf 101715094462613) (lf 101715094462613)) (lf 91882494582086001678942224) (lf 53332555816989) (lf 141303419363565)) (node (lf 53328528793625) (lf 11946770586) (lf 141302345474257) (lf 8389615707))) (node (node (node (lf 756688309946753156) (lf 3227925) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628540203047) (lf 876621) (lf 7584161865)) (node (node (lf 1946361877) (lf 3285391) (lf 1946361877) (lf 1946361877)) (lf 486413501586505740) (lf 122610110881991) (lf 139104127590605)) (node (node (lf 1270064574955216914) (lf 138551351017536) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 132503030800529) (lf 1008927827197264028) (lf 1007735)) (node (lf 106113677910173) (lf 1581121) (lf 13060772241828668530722) (lf 8389607516)))) (node (node (node (node (lf 10872832132) (lf 572022031244836926) (lf 10872832132) (lf 10872832132)) (lf 2886000675) (lf 1459208065542299652) (lf 134706081079493)) (node (node (lf 385041) (lf 3309873) (lf 385041) (lf 385041)) (lf 26940786647049) (lf 15906513101) (lf 7315742819)) (node (node (lf 10256777044239291965458) (lf 100066027552796) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 4228243495) (lf 6510288921) (lf 132507192090855)) (node (node (lf 121506840682637) (lf 131955757547606) (lf 121506840682637) (lf 121506840682637)) (lf 409620) (lf 140202833862815) (lf 2056403))) (node (node (node (lf 11074117765) (lf 141304224686273) (lf 11074117765) (lf 11074117765)) (lf 55528357404707) (lf 15436677319) (lf 4353927053985891008550)) (node (node (lf 10805715085) (lf 3244363) (lf 10805715085) (lf 10805715085)) (lf 128105521160357) (lf 62128917192721) (lf 68726792478821)) (node (node (lf 13745439023113) (lf 126455112319016) (lf 13745439023113) (lf 13745439023113)) (lf 62126769446959) (lf 14967087323) (lf 62129856946257)) (node (node (lf 3468267126628559306774) (lf 139654889193596) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1107986675685179542) (lf 436900846807679008) (lf 7986798679))) (node (node (node (lf 9740205143287027277828) (lf 3227913) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 95119098552453) (lf 110514274869385) (lf 7584161895)) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (lf 129204227498147) (lf 1522266157846519826) (lf 132507057873125)) (node (node (lf 119307817394327) (lf 117659958689846) (lf 119307817394327) (lf 119307817394327)) (lf 132503030849709) (lf 68725987057693) (lf 132507192074417)) (node (lf 35736342732817) (lf 137450900242586) (lf 9445746397716005191888) (lf 16980599019))) (node (node (node (lf 24740957888517) (lf 3326231) (lf 24740957888517) (lf 24740957888517)) (lf 96218610196643) (lf 1925325) (lf 132506789404901)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 95119232770189) (lf 122609976533143) (lf 9298240007368016167116)) (node (node (lf 10537361555) (lf 123158724870216) (lf 10537361555) (lf 10537361555)) (lf 8855234388183685070992) (lf 1826911) (lf 1007699)) (node (lf 123708011454623) (lf 35738289045536) (lf 15772475619) (lf 141304224653533)))) (node (node (node (node (lf 2483101701) (lf 1153061709118619886) (lf 2483101701) (lf 2483101701)) (lf 11208532131) (lf 125907571875973) (lf 8707908163813707907236)) (node (node (lf 1433759) (lf 3326271) (lf 1433759) (lf 1433759)) (lf 468400752277372936) (lf 15906611405) (lf 7449960491)) (node (node (lf 118208171548823) (lf 123155772080156) (lf 118208171548823) (lf 118208171548823)) (lf 11879702695) (lf 119311441666201) (lf 132507192058031)) (node (node (lf 990878240020267148) (lf 131956428636256) (lf 990878240020267148) (lf 990878240020267148)) (lf 34638307680279) (lf 140202699579551) (lf 1728691))) (node (node (node (lf 13221798021) (lf 1157564758318907584) (lf 13221798021) (lf 13221798021)) (lf 55528357437477) (lf 40136939708425) (lf 131407143297191)) (node (node (lf 14026940553) (lf 3178833) (lf 14026940553) (lf 14026940553)) (lf 8560118009301034123428) (lf 132505178579145) (lf 62129722662989)) (node (node (lf 48930482233365) (lf 105564659515436) (lf 48930482233365) (lf 48930482233365)) (lf 35737416605713) (lf 14967070931) (lf 62129722499121)) (node (lf 10671579287) (lf 101717107875993) (lf 141302345490653) (lf 17114783959))) (node (node (node (lf 110510650499205) (lf 3244301) (lf 110510650499205) (lf 110510650499205)) (lf 774711505958748292) (lf 128107132035269) (lf 7047274537)) (node (node (lf 10403111059) (lf 3228003) (lf 10403111059) (lf 10403111059)) (lf 15771984035) (lf 119861130453138) (lf 130307900350637)) (node (node (lf 119309428007061) (lf 138550679928886) (lf 119309428007061) (lf 119309428007061)) (lf 106114751766697) (lf 139103322218715) (lf 132507057660081)) (node (lf 53328528744465) (lf 69823350956087) (lf 9445746397715736690848) (lf 17114816731))) (node (node (node (lf 9887797121271134789636) (lf 3244321) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127005338443943) (lf 5436448837) (lf 132506789404841)) (node (node (lf 85771907383428) (lf 94568200896536) (lf 85771907383428) (lf 85771907383428)) (lf 130304007577741) (lf 9076770979996205891734) (lf 9298240007367613317292)) (node (node (lf 14698111123) (lf 138551887888456) (lf 14698111123) (lf 14698111123)) (lf 450611) (lf 69825498701911) (lf 679987)) (node (lf 106113677893777) (lf 141300197695665) (lf 1876069) (lf 1153060609606975708)))) (node (node (node (node (lf 2483200005) (lf 1148555360443678942) (lf 2483200005) (lf 2483200005)) (lf 12013854883) (lf 125358017388676) (lf 1892455)) (node (node (lf 5435957261) (lf 3227973) (lf 5435957261) (lf 5435957261)) (lf 92919941079177) (lf 1712209) (lf 16040943843)) (node (node (lf 118209782145171) (lf 94569274638376) (lf 118209782145171) (lf 118209782145171)) (lf 16040452263) (lf 119311374549144) (lf 140203773485231)) (node (node (lf 4228128799) (lf 131956697071716) (lf 4228128799) (lf 4228128799)) (lf 531454995955236886) (lf 1144036915530088606) (lf 2023543))) (node (node (node (lf 22541666164741) (lf 3227907) (lf 22541666164741) (lf 22541666164741)) (lf 3020201989) (lf 3837319128084159971396) (lf 9076843046387410583718)) (node (node (lf 7674638256168252833928) (lf 3277139) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034107016) (lf 123709085524113) (lf 62129722466349)) (node (node (lf 396330512580509704) (lf 125355869110316) (lf 396330512580509704) (lf 396330512580509704)) (lf 62126769446953) (lf 16846119067) (lf 508967238280806448)) (node (lf 1318945) (lf 101717040758936) (lf 141302345490593) (lf 16577650871))) (node (node (node (lf 92919001391241) (lf 3260687) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 8560262138234951729288) (lf 62129454227497)) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59926672416805) (lf 4353854988144777773126) (lf 132507057823917)) (node (node (lf 7969822190145161576596) (lf 123158187999296) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607917) (lf 123709890863261) (lf 8892402629997261095088)) (node (lf 87046200935750735069642768) (lf 69823216672799) (lf 7181475939) (lf 2072701))) (node (node (node (lf 112711552868493) (lf 3227941) (lf 112711552868493) (lf 112711552868493)) (lf 127005875298467) (lf 6241755205) (lf 128108474212521)) (node (node (lf 47830433718291) (lf 1245208) (lf 47830433718291) (lf 47830433718291)) (lf 1062946280693907596) (lf 53332287348809) (lf 69826572574823)) (node (node (lf 144131132739452940) (lf 1867876) (lf 144131132739452940) (lf 144131132739452940)) (lf 3691405331) (lf 69825364418591) (lf 2007267)) (node (lf 123705863905425) (lf 140750441873584) (lf 59930162274341) (lf 2089087))))) (node (node (node (node (node (lf 1204357) (lf 572024230805094462) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 1613893) (lf 130307497681093)) (node (node (lf 918820095555379332) (lf 3178801) (lf 918820095555379332) (lf 918820095555379332)) (lf 1384489) (lf 3984911095072614285324) (lf 1080992018976014504)) (node (node (lf 47832447049751) (lf 138548666662936) (lf 47832447049751) (lf 47832447049751)) (lf 4228259887) (lf 5973401625) (lf 13503521126143666995246)) (node (node (lf 86322065875085) (lf 123159664394326) (lf 86322065875085) (lf 86322065875085)) (lf 1466515) (lf 123710025195679) (lf 2023635))) (node (node (node (lf 11074084997) (lf 141304358904001) (lf 11074084997) (lf 11074084997)) (lf 2751766563) (lf 179227241136199) (lf 4353927054535982596134)) (node (node (lf 5436088337) (lf 3260743) (lf 5436088337) (lf 5436088337)) (lf 101716705222821) (lf 62128917192777) (lf 62129722712165)) (node (node (lf 963870386419851410) (lf 117659019165736) (lf 963870386419851410) (lf 963870386419851410)) (lf 62125695688749) (lf 8255152219) (lf 1144046262788341934)) (node (node (lf 4228112407) (lf 139653412798566) (lf 4228112407) (lf 4228112407)) (lf 1107986675685277862) (lf 436900847076180048) (lf 8523800679))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552483) (lf 114912455614661) (lf 7047274597)) (node (node (lf 3422740499) (lf 3342685) (lf 3422740499) (lf 3422740499)) (lf 11745468587) (lf 6107619411) (lf 110016382146554406048989228)) (node (node (lf 119307280507029) (lf 105565330604086) (lf 119307280507029) (lf 119307280507029)) (lf 91882494649641645491191824) (lf 68725718605853) (lf 132507192107217)) (node (lf 53330676293663) (lf 16778674346) (lf 123709890896033) (lf 8523833451))) (node (node (node (lf 900803498022609028) (lf 3211543) (lf 900803498022609028) (lf 900803498022609028)) (lf 10846928735012546469922) (lf 876635) (lf 7584161833)) (node (node (lf 1677893637) (lf 3309935) (lf 1677893637) (lf 1677893637)) (lf 486415151055273996) (lf 122610110881943) (lf 139104127590573)) (node (node (lf 87421711769747) (lf 139650862661696) (lf 87421711769747) (lf 87421711769747)) (lf 132504104607889) (lf 1135030266232520860) (lf 974947)) (node (lf 123705863954589) (lf 35738356162593) (lf 15504023779) (lf 68727664902236)))) (node (node (node (node (lf 1089541) (lf 141304358887647) (lf 1089541) (lf 1089541)) (lf 3422871587) (lf 1459221259950268420) (lf 134706081079461)) (node (node (lf 148437157003280) (lf 3326257) (lf 148437157003280) (lf 148437157003280)) (lf 216195324652584968) (lf 14832738501) (lf 7315742763)) (node (node (lf 100615582834835) (lf 109961632350236) (lf 100615582834835) (lf 100615582834835)) (lf 7449468967) (lf 5973286937) (lf 140203907735787)) (node (node (lf 720662262378037388) (lf 138552827412566) (lf 720662262378037388) (lf 720662262378037388)) (lf 3355738132) (lf 140202699612375) (lf 2056371))) (node (node (node (lf 13221601413) (lf 141304224555201) (lf 13221601413) (lf 13221601413)) (lf 6778298403) (lf 15436792007) (lf 131407277777095)) (node (node (lf 11879456909) (lf 3260747) (lf 11879456909) (lf 11879456909)) (lf 128105521225897) (lf 12396644407632368042000) (lf 59930565189677)) (node (node (lf 48929945346069) (lf 131952670539816) (lf 48929945346069) (lf 48929945346069)) (lf 35737416605737) (lf 14832853203) (lf 62129856946225)) (node (lf 10805829787) (lf 1107986125593821334) (lf 436899747296051232) (lf 7986798647))) (node (node (node (lf 9740205152083120300036) (lf 3326217) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125905692598437) (lf 128107132035271) (lf 62129454243913)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (lf 15772000427) (lf 14698602707) (lf 139104396091627)) (node (node (lf 119307280507017) (lf 125356540198966) (lf 119307280507017) (lf 119307280507017)) (lf 106114751783081) (lf 68725718491165) (lf 132507191877809)) (node (lf 53328528777233) (lf 137450900242586) (lf 8302034753247350751392) (lf 16980599003))) (node (node (node (lf 42334217805837) (lf 3277083) (lf 42334217805837) (lf 42334217805837)) (lf 100616656707747) (lf 1925339) (lf 128108608659657)) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (lf 130303739125925) (lf 9076798002144061571270) (lf 9298240007368016167084)) (node (node (lf 14698127515) (lf 125357748158536) (lf 14698127515) (lf 14698127515)) (lf 8855301943827497320592) (lf 53332690034775) (lf 1007667)) (node (lf 88521223381137) (lf 35738289045536) (lf 15504007331) (lf 139104664527069)))) (node (node (node (node (lf 4630585349) (lf 1153061709118619870) (lf 4630585349) (lf 4630585349)) (lf 11476967587) (lf 125907840311429) (lf 9003056068993060733092)) (node (node (lf 11678236816) (lf 3350935) (lf 11678236816) (lf 11678236816)) (lf 468400752277356552) (lf 14832738445) (lf 16040960235)) (node (node (lf 118209782161559) (lf 125354795368476) (lf 118209782161559) (lf 118209782161559)) (lf 16040468655) (lf 123709622395033) (lf 140203907735727)) (node (node (lf 990879889489035404) (lf 138553498501216) (lf 990879889489035404) (lf 990879889489035404)) (lf 34638307581975) (lf 1144037465621479638) (lf 9224480056518695862450))) (node (node (node (lf 7231862348606289805445) (lf 1157563658807279808) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2751766533) (lf 44535120453641) (lf 9076870068535266394310)) (node (node (lf 11879587985) (lf 3244369) (lf 11879587985) (lf 11879587985)) (lf 8560081976655523119240) (lf 114912724066449) (lf 62129722662957)) (node (node (lf 48930482233353) (lf 1409068) (lf 48930482233353) (lf 48930482233353)) (lf 62126769446957) (lf 16846151899) (lf 508967238281003088)) (node (lf 14966579355) (lf 106115288604825) (lf 123710025212065) (lf 17114783927))) (node (node (node (lf 92919001325701) (lf 3162383) (lf 92919001325701) (lf 92919001325701)) (lf 1368103) (lf 8560262142083443769540) (lf 57731273269289)) (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (lf 1053937981860438178) (lf 1761367) (lf 139104127639725)) (node (node (lf 119309428072601) (lf 109964048269376) (lf 119309428072601) (lf 119309428072601)) (lf 97318390276241) (lf 123709890977949) (lf 132506789224625)) (node (lf 53330676293657) (lf 69823350956079) (lf 9445746396616225063072) (lf 2089211))) (node (node (node (lf 86321394720901) (lf 3277089) (lf 86321394720901) (lf 86321394720901)) (lf 127005875314855) (lf 6241787981) (lf 128108608430249)) (node (node (lf 85772108734596) (lf 100065759117336) (lf 85772108734596) (lf 85772108734596)) (lf 792728653582860428) (lf 9076798002144061472918) (lf 1957999)) (node (node (lf 981871590655615122) (lf 139651399532616) (lf 981871590655615122) (lf 981871590655615122)) (lf 417827) (lf 53332690001951) (lf 549504032302579762)) (node (lf 123705863938193) (lf 141300197695649) (lf 59930162520101) (lf 1153060609606910172)))) (node (node (node (node (lf 4630683653) (lf 141304359002353) (lf 4630683653) (lf 4630683653)) (lf 15235113123) (lf 1630279) (lf 61029942616135)) (node (node (lf 2214731785) (lf 3293509) (lf 2214731785) (lf 2214731785)) (lf 128104447402149) (lf 53331750395977) (lf 16040943787)) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (lf 1071953480082866342) (lf 123159866572952) (lf 140203773452463)) (node (node (lf 6375612447) (lf 138553766936676) (lf 6375612447) (lf 6375612447)) (lf 101717107859607) (lf 1843297) (lf 1040503))) (node (node (node (lf 40133852209157) (lf 3252619) (lf 40133852209157) (lf 40133852209157)) (lf 6778363941) (lf 3837283095438648967176) (lf 9076870068535266164902)) (node (node (lf 1204243) (lf 3293523) (lf 1204243) (lf 1204243)) (lf 1400875) (lf 132505178546321) (lf 68726792429645)) (node (node (lf 396334361072549896) (lf 126455380754476) (lf 396334361072549896) (lf 396334361072549896)) (lf 62125695639569) (lf 9224371956933029675162) (lf 508967238012370992)) (node (lf 35736342749213) (lf 105565532782744) (lf 123709890961617) (lf 2056315))) (node (node (node (lf 110511187435657) (lf 3293455) (lf 110511187435657) (lf 110511187435657)) (lf 56628003282983) (lf 8560262142083443769480) (lf 7047258185)) (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (lf 216197523944275980) (lf 4353854988144777773078) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 125357211287616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132503030833297) (lf 139103322218653) (lf 9445818464107209818288)) (node (lf 87046201075363972919820312) (lf 11732417495893667069982) (lf 6778806307) (lf 68727732019293))) (node (node (node (lf 95118293049477) (lf 3211559) (lf 95118293049477) (lf 95118293049477)) (lf 127005875364007) (lf 7315497029) (lf 132506789159081)) (node (node (lf 30238650343447) (lf 117657945423896) (lf 30238650343447) (lf 30238650343447)) (lf 1062944631225090188) (lf 6510288983) (lf 62129856897071)) (node (node (lf 414348759850500116) (lf 1884262) (lf 414348759850500116) (lf 414348759850500116)) (lf 1499315) (lf 12913153249393756520478) (lf 2007251)) (node (lf 123708011454617) (lf 140750441873568) (lf 486445941139456068) (lf 69827243663455))))))
set_option maxRecDepth 524288 in
private def p2447921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115a5c9c23f046224aa500ca010cd6194c4964a019402248a5c8c231166d28b61b08a2c971f045c0b0481b80ba02f240cc81b0f0620625c6c7791025186e30d877d0c292e2e1908b89894e1d025c3c2750e3e18e25c2ca8b07152e0e54589f08ad719e430845678ad611ac2b34ad180b62b425c0c6bb0fd12dfe245876296fb1da41c64b7b8f821f925bcc5e716b12dde1b1840296eb2a2c1c64b7381f215b42794b718d3e0b5a5b7c79904a2184a5b6c24705960bda5b5c2cb04412da63bc877d04ea1c5431c4ab38ef21df45594b67898e15bc26e4b658f8220225b1c07b16c52a4e3bd878115122a4c5b1c1ef032d2d86476883900092276475889c96bf0c1439c4b5d820604f25adc06305752136475884c96b31ecc389863696af06440c7852f092e158a5aac7830ef21b7c3f84b53876228ca5a8c4f509ee133c2cd4b4f86aa0ff25a6c54d0fc922ce4598468969708e432e82969693095c1d74b478d4a1fe25a2c37507392d0e2548442968303940a04b3f81f204ea59ec783074d2cee031845c967317842f189ce966f0dd41c54b3581fe03ec41f4b338472274a598c1030f620e6a597c16907892cb6210862896570d6c1a5809693930d0c4e4808e9653142c5894b098a162c22593c33707e1216642c808e964b0cdc58b4b238bb61892590c32f07e12c7e11f8a1c963b12c404788b511da215a58dc6eb15e92c6613b83a6962f07441f84b158cda184a589c4a70b5d22b64568468962307241f54b0f822e13d2586c25705212c2e08b83a89613072c583c04902812c1608b83b507512c0e338861296030c841fd4aff83e21fdc24c819695fb0d8c3b14afb82920aca57cc67f0ec52bde13783a6915f2314421c469108622ba57ac08506012bce024850f02792bc620a861695df1dac3004aed859e0bfa560c5e70ce22b02575c2510572184c30b84910052106a574c669094e110a573c11707552b962f387b9085219bc31e49e78f5e279a571c67105692b86300876b0fc52b7e325826105212b760da817694d7098432b829294d329a43f9848f14d52b6e1bf83c895b3033c299817695af07ec1b08ad5876e100a1f1c08f07c6224e42e88e511252b4e35987e295a3094415c4acf816e025a431c00501d620e44768862959b1b3c3ac4acb8e1a17b431b4ac98b06133c2774ac78226025a562c37507352b0e1ba89ec958309243094abf87aa202255ec5410fc92aee1a8809695731f043f04ab781be275255ac6cd0bd21842559c2770c792ac638982770c712abe3c58814949b1f2c5264aad86ce0d4c04b4aab816e0c5c04b4aa9822e10a427a4aa78dfa15d44054aa58bb61802551c8ef10752a862568740953f10bc33b842a953b0f2429c881c95371f043f14a998d2e1c9418d83c694d31fdc3fa86cf0dbe29a254bc1b70a72166a406c441014610f2405c80d0eca202a54ac7690ede2022549c7810ef601ec5444a9193022a3e415897a8ff70c7418b82ba8fef1fdc3bd87fa951b1c0c4024a8b8ede1f92544ca85150f27ec04b4a85858e0f1a541c6fd0e6d284e4118a12950310a427c4a7f915611a253ec7b7075129ee2c487b5102d29e605083f094ef0b2c1e64a758fa21f5c4d64a4186fe05a45204a738dfa1cfa538c575101129be0d783c894db0d2404b468f8ef21fd2161c2df05ce1a3c1614a6b8f9a29a63e7847094cf0aec10a82bc94cb09cc04b4a638f021fca530c359049e0af252fc387070a003252ec2490571296e2f3861094b31b9c3094a578db2184a52ac3590dc21d8a529c491091e1fc2528c2770571293e3e587f0949b1c4c40a4a4b8a2e25ea453c8e5114d29263eb83ce948f10a43dc84f4948b1f0436087e2948718d440e4a41875228fe3c183c8947b09bc1c083aa94771edc40a4a3993a6252a51bc7a5146b0dd41cc4a3384e60eb61d28789075928c61378381074928be1a78273057528b61a7809694571b843f94a2988be1174244841c944f1ed42794a25944a0d541ac8962944b24d41b1894094471e6437387f29443093c33e82b6910b23bc4424a1f8976117a50ec5db0c8e180a50dc3630ec128660db8176942f1bfc37c8a15811e11a442c88ef1155284e3e587f294230f541f44a0f83a216a2506c5e70ce218e2505c1b501aa0482504c5750b51281e0e483f0940b09843134a038a0e25aa500c65512e127fe190874d0e920a44111861293fb023c027885711da21224fdc169079127e63d786270ee60e724fbc07b060121864548847811e211c43049f58a9a16a24f9c223071527c6118838a93df01ec05e49ed847e0e2a4f5c21b050927a60f68201012d1f9e35287e693cf09841cc49c58f5e27124f2c6dd0c25278e11c838a93c3075c1f549df83a20faa4eec4d30f2d276e2ed89d9846a180241fc005011e20ec4778858907b001441f883c93af0c8415b49d586ea0e324e9c375071d274611f8600939f0014234883d11d622b24e6c32107d1211600288471089272e04783451393215c4768886938f19d413b82ba938b098431387730731270e3d881030a0213824e0c5590ac211c24dfc2650dfe189a4dec1070aee0f4c4ddc4df0eea0e6a4dcc4a30a9616ba4dbc5450ade16a24b6c96d130f13fc284896a92db261c281896c936b25ec4d9c4ff12f126c64d8899b0c9a26724d8c6590c8e268a4d7c33707d1) (ReplayFast.packedGroup 6 0x179c337861299eb133c3cb4a818f722a0262ec39918ba0e6a679c1d3108133c601e823b052d33be03f803699db070c1f54ceb839604ea674c6f70d45339e072838c99cb278c4be4ce38f321b643f84ce186620a5a66fc6e508e1330e3708cc299bb095c313494192821b6449e4cdb8642100266cc0f90751335e0eb83f099ab0f741ed8858845308a43004cd3834e04ea668c2390721333e0eb8ccd867a0fc2665c1cf0b5d332619e83e8998f0a4400a8294998b01241494cc38dce2672660c32b0092129c14a830f0e7d32fe01e8021052d323e3dc866f191d32f6190829099771b9c3cc87f8997323242bf4cb78aea0432551caa3021932d60ce819f1011078643881e099671ad44564cb18dfa1e9c4024caf819e03ca656c6a70bba18022b5c4110ad532ae208866f0c2132a630082910bb2095c31c4ca78f9a1b4c3fc4ca5857e0b8a651c1c50275328612b80f9075d2ede1188bb6993f101c24e845a993b107c37b8636993708c41c84c9987ae0f644204c978bb6192c3004c958d2e1c8a649c0d90f2d324631b863d063a1c92647c4290bce2b9431b831d0e4a0a0434b82150c25323619986b71711322e18b872299131bdc39c4c878bce1d0439f86a50dee184431b8407190b107c21e4a718f5229c2604c7a71811320e42088a5084932063d782610c9631fe2ed862898fb1b843fb4c7b8ae215e450a4c79808607540a04c77809219a414b4c75807a0a4a639c6df08e131c604788e70e0d31be2518a1498db15b420f84f098d71e442774c69865e0fa2633c04915d13196024850b15d1318e3fa87f70f9a1f3c630c6eb08e1317612e8c5c98bf23342bf4c5d84b22cd2112c259044a0a4a62dc861084d316619b874098af185c309849108350db6048836c98ab08d414b4c538f661c6431b4c51836a03540934c4f80f60bda626c32d0d522852625c4c1104a1d8a624c257073a03e40ad82a502b9311e42388d0988b1c642f686a2874b0ecc62183fb06962cac08983a498870d541db83fa874b0dfc1d283a90f061eec1e382cb050531061658beb08e130fe1c38bd708e130f625e80bc98771dec1e44c398fb614fa501cc39140623ea61cc5030a1e23fa61bc50d0a1223ea61ac4f109e61ee42164a4986fe2922619c05f097e02f2618c16f0fb62b6a617c37706f220f2616c7db02e62b6a615c7db11be0f22614c37f184f1f5c1e34c2580a602f2611c34b06b623b251fc789147d29fe2b885751166210c42d88450bbe1dda477c92b0d6624ba476c09711d705a41e248e58fd21f8c2a3854f0f8622b231dc63b0f0a18fa46fc17500192366167847091af0b1c04b48d5805e021a43dcb61107a21ec45686bf0489233e3688470912f14245894895912e2252447c897111d21e644b887890db225c436484f912e213a266c8cf099911a64678468811f233c047489f919e227a002c8e5000922ee47588ba90bf23ac42f488191d6220243ec8eb10f921a6475886890cb23ac43248a591d62292458c8ef1161234e4778a7e907723bc41d48c191de236245fc8ef1181226e477889a90a723bc429485791da215a45ec8ed11bd179646b85e4917723542f248b191a61792266c8bf0999217e45d84cc90b722f42664469916211a2047c85f011d215e42b808e9083216c0474005908200125e1c4fd17852ef619e8bbc94cb0ed45324a8986fe2a224dec7b113792a763ed8a9c93b7192c4ed4aff8ac22bfa4dfc7af137d2e1e3d98b868c2b19c430a4aed8dae2bb2552c64715492dc61bf8a8494c319ec5304a2f876228ba5b4c67516d127ae18c89ea95b30c6c5b8418983122b62610c8270805307e37e8c1d8bb6189a60dc7b9085218da59dc42916753066435885d90ba023a551c0051546219a60bc7b7182b1f5c40e4c1386f20ddc11b883c9127224c1ef4c1182060e72607c7850ef21862606c275063d20ee41d80049817014c1594c098dfa201a603c2610525301633086671339300e2b6881c98030e9c0a583ae97ff0efc1d34bfd8bd608825fdc78b0c712fe63b9860097ef04741d44839800a091441c88ed10f5290e52183ae97eb18043b9838e97e71a9417f4bf186be0d3404b4bef81f2095c1ce4bed85960f1a5f5c7d9078d27be02f89ee91570b34110488b88d21c1c45588ef11c121de44588e510ed2fa63de811f07512f9e3c788168a6314c4296881697cb125424b82fc97c71e3c1d34be18e2e1d7a5efc00f10792f7608b84f097b7018c0b14bd986fe2f5e3ec82cf078d2f56387881497a706142004bd18dba186a5e7c7d90d2e1a6c5e58814979b08743cb4bcb8f120f1a5e4c17707912f1e1de8404978b15f42bd8a1490e321c40474bc38b4e10cc26e4bc1811e076c438c85711da21c23f3c6dd049e186a22cc7e705f90ac6158845889ef098437e862a89e313c43c384f6977f00e40ad4bbd86560cfc5ddc3e11127224c047485d91ca21725dcc39709c10f2e256833f0e7d0f161e5878f07892ede11c893c976b0dd44f34bb380fe297a5d8c531175f14cc1e44bad8f461e944a649ef897e27ba5d5c07b031d2ea633987130ec12e9e11c8aa4974b06f4200456982f215a25d1c37513c52e8601c845e973f088c59b4b9d8d661fa25cdc6a50a821fa230ac24f0bce1852532c3a9074e044c5324b9984e60e9a5cbc52f0a5a13ba5cac48f0916)) (q (ReplayFast.packedGroup 6 0x3ab61ab80531d57093415e4af787022bda690cd2109c13aa602d841508b53a9e115883c9d4b1aec54d4e8181aa3a02751c7a707ae1c144034ea180b63a7e12882bc9d3b12342624e9b8f82302274cc8b509613a5e248841c9d2b256419b89369d270fec18f8e1c9d2312742d34e8f8e2e2052746c6b30c893a2e3d58cd510b23a262bc88088c8b176c3228600983f1e9c60f4e8780c60af2742c061057929a63cc86d914d21fcc3c586189d07075c7364e81836a048a73fc0e7007e050273ec5850faa205a73dc38104fa0eaa034c06902c100960ae802502c139e6014841c9cef0ad405982b89ceb039447e4e738f822d32738c25104920032228c451085539be21087a90aea18943b58804957f1e7c55f4acf835e2b3a31fc7b90cee10a431f4e6d8092142c0a04e6b8fb611c2509c6e7142533d63ea87b519e939a611c837901c20e3a733c7c30d5a1f8a732c6c11cc708fc6e84e61847e19646e84e5f8a8a15c42d4485b915a216c3e387769cbb15042d74e5b894e169a68fc5dd1a3d396637e86269caf15340728b749c971ecc7254def8a8e37ba6e7c3910716038c074876f06ee2a2c41e87e30a8e153c6e74e55847e1b04729c38b1ca31dbc3f14bc38a8a15c42d3456f8ade2f0a6a5c7bb1a95393e5b0889908192e162a68b849c9b1acc54d4e4b8e3e2052528c3b514a1392601c81389c8f058c0d8815e9c8b0c1c2d785a9015206ac4204e4391022102720c309060a189a71fc2770f760ed41d34e3d888a10fc2818426949b207c3d98a4c9c771dcc4f14e3990562952717c22f048630bc7174e3781c60e3271ac38b0ee6180a718c2391c6138ce117883c9c6308fc1a24e2f871a038c41d4e2d8cda38ae2f38e298f321842713c5610dbe1fe270ec1f51c39389638685ed1835388e38685ed0c7138861ac8af49c3f0a7422d4e1d83ca025a70dc5e715ca34bc60d4e198dba093c30a83011c2f00bc249841a9ae71e646b94e158142028c3a04e1383e22b525f3c7b707fe0ff45f38aaa9c23005c2074b798cda2de26edcddb0fc5383e2c4882510253836051809f0b59382e69084dc9c130dd46734e078456374a702c209071531361e883d3108e215c4438c4d0a8615246df88b3068a380e3e186b10fc5313642b88870fca1fa43e187c5189a285436283449c0306f42014dff86ea2cc2626c6b9189937f6081813f033a2cc26fdc1d5027d37e612e8259107d37de3d781030a0a10841ce877509c1347668e813e9beb09846f9c3d50f5628d26f4c3751bd20fa26f8c5431bdf1f143f24ded8fca1f8c2408deb8a8622b26f4c39905120e2a6f3c3e907e235a41e88de583b228526f1c33b1bc307641f84ddf8372049a6eec5770ade28526edc76b0bfd376607283909baf0e441c58dd581ce30ba6e9c859108220ec61780e1071937465fc838a974f1acc5d34be7836206cc5f34dcf8d5a22b266ec6f719b9373611c86049b970cf46e4c65d04720a426e3c3791075371606f83909b8715ec3d486fd100937061eb83d9142936b63288dac9b7b1aa46de4dbf865a313450a8dbd8f861f8a6ddc7010df62852609c39118260e326dcc02500620ae26dbc4a70c9e2a0a6dac1cb13e936ce12b862a9b63011c2558da89b5f193c6d6c6ff0e7d36ae06081089b53193c21084429b4f19143d386fd1645307e3228c1e9b4b007c4314da3880e17fa5f3cbe7075136861c087bb04fa0eba557c7b30e26209455786409b3f129c2d64d9d98121dac3124d9b84620a5a6ccc56d0b592d4627a8b510f2a2fa26cbc4210c55360e6c186109b2b215c42880709b1f1f1c6c74cb38d4e32ca6c9c40b185d364637e8c0910161f1c63d4d8f8f9228526c6c0390885362e3b886249b131f244024c6f895a31ba6c3c1030a022cc43ba84de961303945844c978472325a6c2c41f09c5360e01a841a9b0307442d54d7f884218926bec4a70cd21cfa6bdc6b70e7135e60eb83ee9aef1db469940f78f1a1fca078c0f1000e03da6bac33318ed35ce36c87f314d21e2c3084d71891e186a6b7c33d18ed35b62f3863c9ad71f446714a578cf6295a6b4c3d31acf071c1f54d65873a0e6400281a710d6042a6b1c83b1ac3228c2114d5f896a126a6acc3191ab13576121838e97db0e145f64d5b870e05b41e44d578f56355a6acc21b05ad2aee1b28aba9aaf0dd41ea839a9aab0dfc1d44d538846354645288ac9a9f189c312825f10c2108a06bc0d7024d35363b788069a970ecc1d383a904fe2b1a695c6af1a55352626384c9139d351e24e875c9a8b0b541104d4387020e0c0064d41820203f441f4d3f846a0ccc56f4d3d86f60df441d4d3b881a226c4254d398e3a205269bc261052934d61ae84009a671ea42ba8804993b1ea426e8c9d100934c636089d89a5f0c741404d2d8d221dda50bc7410e7212b42518a1686170c2c1714d2b8bba2762694c42708851c46388875e9a4f066c0d485a89a4b0c3c18482909a470c244454d218ee218a268fc8ad0bbe20f268ec3970529346e19483d707d134663dd85ef04fa18e268bc31114293456113883a9a2722341a34d118d8e343e23488dc9a1b02940a04d0b867634260e983f09a0f0c8439c4d05838a03fc09f4d0384161dda680c50f12d133fe37d880699fb0fec5f48b2a915f22bc2a84cfb8d721f8267cc12d052508a62ef822899ef) (ReplayFast.packedGroup 6 0x254c4a786b315de1f8a227cf550596002453b8f63119d112e1038b6b028a002453b82cb1eaa3d3c7ae8921123e112c5f688cf0fae0c84508893288972dac165838511dd0bce4e682f6828b2dac7ae800914ee0b2c7aa8f4f070a23ac0a28f530596002453b8f551e9e25f416588eb028a2fc44c08f5d0fba002453b82cb1eaa3d3c1c285ef04fa08843dd814505e61e6c22988eb17e20c84614800b1ed21acc2388f651a3219042258429089e126c26a85410f2e1efc3f04453859623ac0a28bf1001229dc7aa8f4f18522dac3438d1917b23d920a2c38504fa1eec1038b6b028a114c2158da1074e045c1df4453828a0b2c7aa800914ee17bc13e8b6b119e3d3c3dd86870c7905160048a7705960e142f7827d16d63d5446782fd0f7630a410381450852190454c878d0dea2ffa0a2c145070a0b2c47587bb04fa002c6d083a70296048a0a2c2cb1eaa0bf43dd827d0bde3d743ee800914ee05145f28b2f08e21f6434b8a891a32190422c8453187911660048a7705963d547a78b6b119e05145f2847105fa1a5c3438d18828b00241c28f550016065c07987bb04fa36840a283a6840f3d54165800914ee002c611820708b20e9457580f317ca065a22cc45905963d5461182f7044628e222cc38505963d540048a771e9e3d745b58c23119e32b410380df032e150422c4cad984e1dac3e089ab134224cc32e8ba6989f249459fc66112f92cbe5f28562840f002453b82cb18462dac7aa88cf1e9e313c1c28b2f184e3d7410381bd03f207c470e859b063e2fb457586f70f1a1e0c3df847313023db44bd892505ee088c17e86a511fa26144be865d1572150c59f80e701c2211465688b2967f39b44b48429167e13ec2774b3f967e2a027b6c97b130a34cc4bc4f6b97da1efc3f14f698cba1acc3ec8c890d452bbe32e86b315dd3d9e3b9876707312dce5b988089ecb0c5c3924f6391d62fc27b0c3850596309a7afc0f91589237623488dd0d953d76165838513063d6e3e883c69eb3109c5a14f578f4a37a26e2cdc5032d3d560048a77010a2baa5b5c27116d53d4e5f888ef91de2a6c61389329beb088c4964b6d96da29b61ab8a6c97e72fcc3f14ba785fa0bdc35282230c0125864b08962925b24ac498892f1d1a24b24b0cba712c1268e4d589a312c52e9e5d3895e9347268c6fa89529ea324bc4998e9b12593d3e1258f4705fd3d365f888ce9e9724a419e89949e931f045384f478daa1ba42384f45929e266c6fa895e989f085410d827b189e23b27a1c7f3092a1fd27a0c7650fc52d0e0238b429e7f0fc41f5839107160cec64c8f3d81d230ba79dc6e70f9e1fe253bc16f0fb6297c53b4f39867e0cac63d472d8f9215c4402872d0b4d3cde43f826a9e6b1f443fa4f338f1e3be2798c761091a1d6a467c8cf05f93cbe3528a9a9e5b05bc0c94f2b847e0e42794c6cf0fed3c9e03f83009e4b202418888049e47023c4734f218fb23c7e16983c69e3b01244a44f1b8f16205a5eac7d317a93c6636686129e2f0b1c17b4f158fb63c4e0b783c897d71a6c5f54f1183ea01dc0cb4f0f8d9e11c2786c23910f5043642e886b02193c2e4d083d5129d34c63258d309e1308e46ea8f0784721dbc1c54f058d7e3c0e2a487e89bab0e441c58dd51d853c0611b822710793bfe36d86cd08e131561d983a890e321c40ee4b6b870a17bc1238b6a8cc7198c62a4efd86ea1ebc130839c9df71c5c3ad48cf8dc6233a70cc2cf0da21c343514c3982de30e26fdc6590e7d35160218dfa8a1701142854aa986b2386237ac7bd15511bbe2f88d4486e31bbc23686f486d70dac04983709b7f0d046df456f898e15ba285c50b16853af63d48ebc93771ec44dd4d878f62361a660c6691981362e3d68d8a9d3b094474e4dc387623b2a5d3c651174d31063e48dc295d70e146204ad195a22baa554c515155136b61958dac9c431b8c7104e1b8cde386a605c35718150e863c483a09d5319f47544ea18cfa3a8277cc8271d1d38b63db8b989c1f1ed47074b0f8f7a2c3a58ac5e71629295e3cc8a569a8b0e146a24cab8bce32aa2b5c6db0ad538963398e2499bf1b647164ca78f32329a630c6d718c1330e3698cde9283330c4a04c458fa6311277bc82d18f9314e2f68c529cd71f6473548d58926235277ac197032201fc0b6800c987b01ec61e4ef384360a0a778c52d0b393bbe16783cc9ddb004c4314eeb8dae1fca774c1030a0233aa68ac38d071603a468a4ee78816090c30146498bb619243004ee58dae1fda177c079000e00d401382e905de0f2405e849b030a05da615c3870016001c6154ee38c9e10846c5cd8b09c13b863c287790c253a7633e84151d523a7430d4edf84ee1eec6b64edd8dce0c0276dc37f074d3b662a085a6981709346054da38d4a368a76bc7bd1d01354e2ba85711aa52b4633e8ad09adb19c46b64ed58da61fca769c6bb133d0e863ca83a109f139de5f4809680cf39dc03382b89da30dfc5cc4ecf9d020ea2766c5610fed3b2e1fe83ff069e3872737c64f0dfa39ba764c5ef04e218e263fc64918fd3b1e25481d90b5d3b1625485ac965b19242ed8b2c9d87399c6f64ec18952111275fc4090816273a75ec57514e21db426e4ebb8f82201275cc7d710293ade26a87969d6b047400646458d6e08fc3224eb38706048a758ce8114913abe15a80270575))) (q (q (ReplayFast.packedGroup 6 0x25fa31fc8230f962f9a033c7a512962acc7dd8abd02521e7413b83b1074e1e043c783831b962df43d18765130625e44c0863f15a6019c4be4b7d8f3a2af413b8fbb15660ec41d3878f075a1da44118e4b102e06e45168097080602c44f982b2956725ec3d0897f1faa14343d18fbb157a1d943ce8277156625640eb898312f218fc4b48b7d01ce03846ea897d0ce2179c6b68639083e1c4c4c08fd31f8e129c49b83f1049e0c846c682b68c7f2b9431f8ce712f90bce37b866505e52ace5598fd58f4a252a559cab312b13f1e4c087a312f219647e34fd383ae3f4659389809f8f19944be8ae512d12ace0eb8fbb149a260455e87cb0a1a1e943d1879f0f3a0dfc5be80e512220f24614816f156625a41f88341065a0fac6cf81ab07c52ace4bc82770f9619dc55984290c7e3f1c31e8c530e3e1fe42f784710dd60b5a636c0f918d93f3636986189f7b1e843d1898a9f3f1d943b4838b1f3e1f8a757c2771d5e350a7d4c37f075d3c2626887969aeb109c21e4abd957a2492673c713176f2b4c4c04abd9f761f5c55e8bb71f7620a453d8fce998308c46ba4bb79f761f5c5db4c678cd619844b74bb79f761da44bd8bb719ce24425dbc76919ca2af43d0897f0f4a252c6e589810a1a199c3d189790eca1e742fa8cc113063c244b48049094e2edc633844501ce109c451889b081e11fc2a487e09e13179c3378ae50852306c13e8c531ab630c4614800d08e23e5456c4e6d885219bc2f384cf09a2003423884151956123430b802708b5330641187991476205c7a187190b1e11c25dbccc1176e319a6e5c8270e2628ea5dbcc791cda071462d4abd924a25645db8fbb1b963c2455e89811f52162441287a112fe1c4c40c4fa98f461e843b48fa91f792af63b28981104a12ec7e785890a222af42e64f099b962edc7dd8f0913061e843ce87cb1f9e16247e64fcf8f4625e27e6c8131f9325fc38989809f5310ac4c58b7913193e867e4897e9e13208441289a89b971e943d08769067a199c66483f1071a342c1c5819d0266089c14a830d1c85351e38986730eb12ede4bd8959124a2edc6a38f091305351e0eb850d0f461e847dd8fa11f5225fc5bc87130cda3f2420f89690cd6012459083f1126e0c8436e8d4708852ede3d28fbb02520efc3ce8bb71b963f2e3d0897e9b9725f44a5837f149a0e9c4c082571b952ede3ee81d7199a260440f8b21176d3f264bc898108522de27e3c979122210a42b0855918a611c26eacdd51c663b0a5acc67316b13f163eb837f0f2d3f0e335866712e53f0640f8ce29f7f1b7c25a87589f7b278c4c44fbb8f3e26127dcc817102a165438b809697cf2f9c51d4fb792f6157c4884fb58fea1b5c2294f09924a3c244be4fb3834e04fa7d8c5e7049e185a7d7c3071ba53e7e1118f9e9f5b095c1d64fab8e2618e27d4c72b1f412ede4c189370f96288a48ecb93176e24727d3c68918dd3e9646885809f4716bc29185809f43249466789809f3f1a943094f9d847a381a7cdce4507d5279612785e713c93e663b28b4c952f2a5c2794f97810a0bdc5f28031032d3e563748253082e186a559c67708522aca033c6710bce39c456880669923179c6538c909f2702d405d82ba8a6f14dc3cb4f918bda1f6470c43f787ee0ea27c7c4cf18713e3607c8d549f1702c40324f89882a00327c3c94112861b744d44f85906a1fda7c1c937197625f27c0c9890dce24e27bfc5a908ee16b27bec37f07553dee0eb8b269a130d046844b058f7a0dfc5824f7981461cfa7bbc1d91eeb0d041f84ccb895a332a7b9c2571ee303e41d64f6f81c2039c4224f6d87620eb27b5c42109b93da6104883e9ec71ae47814f6180fe06527aac6b91ea7153c3f44ed7874e3b5c1d64f51876607c41fd4f4f839616a279ecf3d0721390e721826a9e8b1db46584f278bbe084a785c21b05012d060e58b409d2703e42714df58642335a6f0c10f075537163b5862696171ef45854cad8abe1fda61ec3d513bd309e0548a1498030134426884097ff0cd46f04bf383b2211a5b6c24d1e4d2cbe26c862895df08c41484aeb8ef21fca53bc3b30f7a045c6aa4a3984722b824d1c23905252686060839c92c30cd450a492d91a60c94477c33510b1233e11f8aa48e430cbc11882e088b30df407d839c88a71564238444b84ae3b6a179c4a70e6d081e10381539eba0b2c2258c291eaa0bcc475844f08da1c840a9845317da1efc0048a771e9e2db44678abd08b1233e1658f551eba2fb43df822317e5116619087dd08b224b23cdcacf062a300222cc96107e206f46e244539eaa3d7416582fd0d4a3daa227cbf10dc60bf2225c2f308da0b2c7aa83850896308c61382fd0dc61c840a9c2cb1eaa308c17b821505e60bf42468be50012002c749831f11da387405e819702a603ca225c44b05e63d743ee800914ee0b2c7aa8f4f17da0f143eb816916da248448f893307aa113c17e82f70dc637d2227cbf11ea1112e165844b089e2fb41e287d702d22fc44d1444f85e63d740048a7705963d547a782fd05ee1b8c11184528897002453b82cb1eaa3d3c1c2844b04723d1461389a088973d747aa800914ee0b2c7a7872b08a50bce0048a7715d5081e0a28207001229dc1658f551e9e112c22782230472257c1798f611e15113e165800914ee3d547a78f5d028a112c2278453966e) (ReplayFast.packedGroup 6 0x231c474855308ce1c1a0a8c15112f53cf671b83f107d639ee19d8c989c6f06fc0e68840963b3c046ea49e986f238da0a8c1510a2a10c427d89e9130a25dc4928d1b12f224442ba81d107e233347bf85ad06762c724f4c1510a2a18744f489851acf25dc4bc8925130615d468d8b7b15363aec2a185490d162c3c44549e982a2261427d8515086218744bb8979124a15d468d837f0fa227ec00c8937040e2dc454b809716c602641af85410ab2158464189810b4e11c45b38fa692ef0f646b341099b560424063838c92030dfc3e883c902de2f6448084710e5627a2480cfd9131905461c98151120213ec70c893312ee246c4d681d113ea153458b83eb03563b1c19483e29c332444707ce731305375679e838a9b9724446728936920305441bf890099cb0cbc58b4a93891e2d62480c9850fa2249448881d11e7e2c8411c89371f0625f45d8890082ab05543fa490199ca32ec247856482a3054449289850f7618741bf851912d2260c08b87c116f61e742a085430a92240439089371c062c842d08b008e43081c54b8a93032e01fc0064151930a0dfc492815100331f440bc8d1b065e08c41f88391038e07641e382bf0e420b7c24280191b2905460a8892482ab1fe4370883482a305440aa81170a3105566c68a9706fe271c3e889fb1b9505461bf87d113f605540a889c71b971f444b48097126e2d8c2ac856108e223642f68e190dae1a8c70789809b1b1eec73d4cbd84ae32f268bc5610102065a672ccdf106a288a635c1c70b512d6666f86d9083600d458a4b578fa21fca580cf2511162012568c1690f760dfc04b827f074d2a5e0768ce695270dfc087816d01ba1e745ab4a43882e00da513c197006e158420c49c78f7609fc1d7479d82ae0ea23b4c38309a2047454b80dc8ecf17bc635406780ce3f2a0c4c16d01b9019e3d2894b0ed2019c0c48077822e2d22033c0670f4623fc03b8927076a3eec3ce8767169226340898dd500ba271a4e8c7810f2609dc5688d428ed301dc49247678f4601dc4938277076a3eec3b3879d16920e9c57b810f02261e4c3c0800d1baa2b4460589891272196435b89d080ef1e944a5818900ee3eec3ce83b31f9e045c62a83ad1fb61e3c3ca82571b961bd47e18769071a037c0ac803916020a5203bc067144e3f3c03b851311f901de4ac8ce514863f3c51380770a2a1d943b4897b130625a41c680df071627c47cc87e30fca088c49b89110d4a15042a18549120226045498b14920333346648f7716fa36f40e38d1680ef179c7e78a27050e3eec03383bf1202147c03b842916b22412587cf771429290e67287990bce17d47dd87dd1f9e289c27d87690f3a290c28a8d8d071627c41118b0f1f0e2c544c04b0f8ed20e2c11189f10f461e846668cc9033a1e644bd893712d23ddc37384a716fa1864188840718b610f2521c799144e019c3b4838b13e2088c47a86e719ee147a513c7a503122c3c4a5879d1f763f3c2c48117144e13c43ca878d14852c3e5878ce58ed233926c6cfc3103e36327cfc0ef00a207bc0ad4d23903e348a587c95903123eec3d287a30f421d943b4879d1f9e252c4bd81171f8e260c7cf877f0dea2c3c2798969083e165433585091fbe2604389866d071627c43f18223126e1a945e88bf1080e1d7424e843c9f3f1e944a581170bce3eec3d187a10ed23f744b48fdf1f3e19b44c04fc7822e25ec3e587991fba25a47ef8fc713013f7e284833d071a0fc406f81bd038e07646648d7d02b60c4401c8c5b15d13f7621486f50cde2b94629827d1cd93f1e389881f0db23f1a0c4c06711f901de03387a511ee1e8c47f8fbb0f3a0cf43338b1711e21f5c1bf8d55074e2fa408e825704fe09f41488295012e00341118231007201dc47a8bd9079205bc23886e9082e2bd401b80bb0312126a7edc3b31fa609fc1d64f0987063c227ecc35f151125463ea895085cf1af403782e69faf0d9c3b14fd58fae356a7e9c1fb03d2025a7e3c5e70cda337c60d87590eb6294c05d84c299df03bc6774fb98b1e3e3a52cc799049e29627c2c15d02c6045402e80969e830f4419683e89d6707bc04b4c45859e3112707c6f716f9271e55d89c69bab09dc53280970f2627be38f8a9e86bf0d7c0f789ee9b1b1f2c389866d0db23ee43ac8d4781761d6a691cb790db2337c21584471a8d339e077800c98d709f431e4a5d84de29725fdc25100ee00da5f3c6f70ada20625d6c0ef00a2058a02fc05f17592f8e02f8096975b07bc0b14b7d867a35f25a4c3b504ee0eb2568c67115a12af65a4828e95671a2c69149e98dd615847c249518b1e205a033c79d157a019c55987a10f4a3eec4148b7d1f7a25442c483b1102e20643c787d313d12df655980671f7620a43d28abd02521e745d6858916fa252a5d6c8290f3a2f8c5d649e99c5a39dc39189e906c230825f1c27707622df41d683a70b1a3aca5bec27707622f8c40b4ab39f963f545598fbb12b22af413b80670f3a3f3c2c48b7d17ce1c4c4c18bfb157a09dc3ce8d6d083e260455e86711a021da44b48665071a0e2c7a082230d4a186c2038441087a04cc39a83f097cf1e7455e80671f9e28345f3898317f725f43b28bb697cf19d45f34a9f8c822a7c31c4be797f6383a559cab31f752df62888677085231ac31e4ab38f46019c41087cb14f625e2033c7a100ce)) (q (ReplayFast.packedGroup 6 0x4240a3815312f20dfc0a387bd022e1da43cd89c7157a24a45bd8541028924ee71d8602828b24dc0a28b63001a025c03f81e3032d24a61bf89c712860514006807f1f3e025c48ac16913211e6e08b89a51fea2a6c5bd89771a3624fc2a184811325054e4bc837f0fa227ec3de81170ed23f1c4e3809703de056c0288da100190426084895d0f3624a432a861d0252265448a8fe7152e054c49d479b925219540948995122a3f9c49d879b193e265a3cdc37f15362dec352854116c62a243c187d90fb611c40428195032e0f0c3cd82fc963b27a458e4bab8f7a045c5a88b0b02be2eac2164bbf8bb634c25d5c0591a8504260848958948315d426f4a0f88fe393a084c109124926de0e8857509fe0fc44bb83eb0b5a3dfc4db8a40934f1f042ba84ff16f615242a18ea31d7625dc3818a1503b20fc44ccc0a90b590426084861d0caa266406f891103a20fac1c8838d06f22c5c19d8f01193126660948179152e054c4cc8936821304a40848117134e26d407c8fe90aea137c3b684c7099234cc3818f99163a07447bf88ac934f05544da81790c3a269a4ccc32f046227c414b839106ee0de4776415586fe3cf2084c1091c3204240a38655177e0e4c0948999175626d430e8fe90aea3fdc0aa8a0f12212eae672890b1f4e15d427f81d107b2345419d83f0933318743de8ff68213051c32a8bbf0c3a2eac08489b50c3a3fd449b410982f20dfc30e8147072604a44cc81091feb054c1bf87bd075e3fd47e549998caa2efc7fd8998977f0cbc1188b21177e0a5a4ccc9771a3619544a189390f822dec3f185750902150c4cc4ffb8f7a24dc55ec32f04622c8455e8bbf837a2efa5d5c37f0fa227ec0a3801902a62dc404b81ef02b62eac028800c9ff30cec4204ff78fa23f2e1bf8fca9feb0a0c3c687db012a166c2794ff38bb6191c3144ff19cd60f227f7c8e10e11051e0a389849fdb132406084e09fd7091c53682b29fbb2f146584fad84e60aca0a3c14712f53a761f583e9014a0c944384bfb882a2fec74e8abb1d41053e7cd814e986720ec43f8266946313743b88fad0c51051e0a3895882a3015c0778f9b02b2053e0f18096828f051c1da815109f628c407c8117021e044c0a6814f0a3225e44bf857509be1db4658837f130219fc55d82bd0576299c1d1800d14ca00b46194bdf9baa088c159825704de189c00685e317bd24667ee8971131624640e889e907e2137c4bb83eb1b56367c3ba83d71932023c1c6838b111a03a475383449fbb2a3426f84e30eda131c7f58809100a3a8c0e883d90e060fc42d68f7f184d2a364b5891303a236ac4bb83eb07ae3f72518c14702a213ec7f6851512f225fc2ba8a311222074472f83f107d616b47bf897714830f5c0548d8f151a2852518c3b51466290404b8f9b14622a5a7f6c147160a14627eecf7f1226363c4238e5f100a1c0c4594a0f8a82283a7cdc05d03de05627a5c1e31d653bce1e483c702de0b4416984711a2e00323ffc76b0ffe189a6f2c5a107d5372e36e8bf10601318624f85a694470dfc1e383a712670c64779491b859e1a8a0a3c959028e25ea390c3e907d60cec4384147828e1c8427d8e19126626b448d81d10a9a2c5c4f48b1d1f351c86492898502a2051c390817909f6269e1c98129021126663e08ebb19621c0c6888a1504720cec3cece0d052d04264bf898312f21f045bd85751f3225dc69985490a86137c38188d310ce0422390c1470f7a045c4c2898316f6346c4bb85410a92150c1bf879d13261c8449b49939c0637945904147828e25624c8c1e3031d25163cc87f90fea1b6441a414782a226440a38945133224a451189291326195409481791fce327c49d4945930a24941c98991022e25146e5811309f604a43e88b71012e02644bc8575122225dc68a4945932205340a3815107263d2c49989a71fba25140a98c611de93d2e492837f1322051c79ec019193f1f445448b6318c315642b08bd908e126460a88c61133224a44c88a23922a26564f48b1d1a363cf24c8c9991252264c32a812902f20dfc3e889fb1f8e10bc7f3893b16e22a2428c8be306be20d44ca8f4b14461bf44c886830e7e08e464f8a1c9fcf0cbc63482311642346c1ec82971fcb027c4384fc786fe1ef43e88fe51f8d3f7632a832f18d208c45908291038e076412f83e298c331844c24fcb9fba3f1a630c37f124a31847e581291fcd3fae48c8421121d3fa64898e7b83a227a458b83eb163a39ea672c91319ca24e27f3c4fb072625e42ba891103a20fc44bb833b1a2905563bc878302a931860a88c6102a600644924fe58fa20f247ee83c702de1de416a89c108e21fd4713883498c331844924fe3866a0fc27f0c3ad06320f1a630c1510fa23f2c28c801918c21de47e34c618fa227ec5b883c902de31843f9883506be025a5d5c16d1756025a00cc019126d3f7e36c86790c253f2e1bf8fcb0f7a1f447eec3af1fb7086c1e34fcb82a23f2a7e7c55903213f2e3de87d11f8f0ebc1e3831905053e9e1f483eb065e0744485415182a23e9c03b85189f8703044314fbb8aea09dc3dd88050dee0e9c3c98a9e9f4f0ed413b87bb00c619dc528822307160dcc1d34d1593d22c7468a8f25108136ae0e78ec49a2b27a43b7876d071a345426f88671b5505460a889589f331dd4264838d071608dc11388629e7f) (q (ReplayFast.packedGroup 6 0x20224c9c47d1325275e28688fc925b35a44968de6936b35a470189611bcd21be00e8ac5018221ba4d2c0471bf1006600c89849333018c2098036923308ac5ff486f87d20fac51a80a5060a3da2428c3f1163a3fe232dc1bf02c911ee37e8d9c803300644bd41818bd23f320bfc5e90da62dba0b2c859108238bc6ea40738b5e39140548dd510ba215c437885102ca05fc0c080e908f60b6c039414f8cbe398a00cc019029e252c4ac8c8f1305062632d86b7094e31620a7c959134a30f448889190a1225a44da8959134a0f540a789991ebe062249cc16f0ab229420c4c18900c625641ea8939126e0f544eb867f157f26bc4c049398fba31aa48cc999134a053c4ac89390aea0f543ee8ac5157e03e408381d903a224446f98ebd1016188c1878919135e24dc5f98c6a927325e41ea87dd02520dd46ab89df01f224440c48c6b126e24e4060838c98d73d740068a9700ae093403f8f9f02b606f40f183ef012e0c8478b4b238c8e2c8a60cc57918d524e61f48d69066a0c9460c810a829f26943ee89991a5e25641ea8d5713be03e44888f5d17e62a5c0068057049a01fc5d5803715da053c28a897908262afc23881bd1321053e126805700fe00dc49c8157029e10641a48b1a9a5f26941ba812912b224dc1ea838d1aae277c59b80c1045608f443149d787aa2cdc1118df307d2095c4eb4d15849e3b82677c3491e2d2ffe41d8bff10b1339e617822b0715339627e86570842382a64fc57509fa396a5b9cb7315892afe27f857507aa2afc3b7876d0f8e1f241cc89bd09ba202c2d6830f0c46222e6378707111623a42528846991f1f041ea8b7b1bca2afa638c4150c3501de37e807693bb0e1c4ee4c1d8fea3d0c3f985591e1d2fee12c8fc297e71f446ad4bdf870e05b4777847097571f4465d85590ac201fc1298aed08e12d461308c1c963f0c141848abd9a9a0e62514ca29006a1172546c29514bb331c0264a3d8f3228f2528c0ef1ec1050e02c8142947b10a43dc866f0bce323c4c58fde831303b40c44a2784462b7a4d3c1c717e5269600c894a93370e3400f840e933324944cc895883130e1c0c44999933200641ea894a831304440c4499992b200646f4894a93271204302499182de3f3a4c5c63d0c6e08546974987814e21c24b6c6e716ad25760528998927301fc5134919957e202c3e38c7092031ddc4008626831313440c4479b8f7e2b4a3b4ce3b07160e4477383ab86ee0de4431414787160e441bb83791b49006600c8984828710541298cee80ef189c3b58cb080bf3d1426f401992f6256400c805f00ee0ed44da8979169203e41d5405f80be050c4bc897f134e260a0a1c019028e1ef40a18e1880bf017c4ac43ab8aea137c3b68fba874719c47388a5080bf006402f82770f760ed476d405f80be1e643bc878100320ed40a383a312fa257408b879b0756107c12b87688747017c3bc8019028e050c4da89790aea10bc3bc83b50746018c48080f90226137c3b68ed1012e25fc6588929130124063bc878107510e8e2ba897f0ef20ed43c08cd91461050e1da8bab01da264a02fc14300be1ef44ae414380be24644bf8143120215d43de89b50032018c3c18789076a26944fd80f90746137c3b68cb1130219fc55d82ba92031ef400c814300c610bc0a38901131624e4203864508ba19fc4c6414392fe1ef44c3801912da15d451880f9028626924b6c7bd12f1246602f896d028e00641da806313221e1451f897d02de19f4661891892db017c4bf801912da050e02e87830f120ed44fd80971466043c0a181491de525b63de896d0f061e1400c83b5028e26444cd8575146203e44d2c019076a051c4d24a3189c626de2108968934b1e0c3c489fb02c23f84759499b931225142ac856108e21b4c3f988350cf624665b78a5d0019017e02f891912b924a633f892892bb25e44bf89b71221246600c83b5022e051c7be825712ba1e6c20f87699fe625fa02fc0191232018c4ae83b5028e26444c9842f076a018c4c885f506fe3b443e889fb012e017c0778a290ed219fc4c0897f12df191449b491980320ed40a3842d0f36246400c814712dd262e4c58b1f127125be1da837f1da21f444fd809700ba07bc4c8816301de2bdc006495d8032051c4ae896f160a10bc4cb899b122e26dc4c4499780c60ed433e8a5d08ba10540068d43021e0ea24b7c019076a051c216879b123325bc1da828706fe15d44b6891892df0ed44b5898b122625b43298b1703a227a419083eb151a0dfc4018a650752026402e810f17be326248cccd91231257600c814712ba25bc4be4993876a045c5d58a3d19cd25be1da8063132219f452e800d12de03bc2178e4717f5264608780ed02bd25be54b8baa92bb00641da8147085a1e6c4ae8989133625bc2ba84ff127f194c210893e92bb051c00c895d106a1f444a287f30ab2330a4aec67b076a0dfc76887d113f6025c55d805d03de299c15e816104a2043c00649438bd21a8a49fce93146124a625f845e8f37045c5a84769840e003200cc01912f505560d384de803300644ac41459c1a0a52084c53b09a900664928109003239ec4888983152e2a6c5bd82071a3625dc24085430289054e4ca891080330dfc3ee8109132a244454b8f5d003104260848924828b264c49b4109932a24440a2810902aa135c6b341459222) (ReplayFast.packedGroup 6 0x32646798fe284db018405e422184da088234dc7d90d3536763ec8eee9b0706540428ff096c7360c3094ad18cf235ca3b2c2d5078d1c8611e83908a2f339c41e41dd88223ffa0a3c765122236740ee855f0b3e145c49b814713022a4463e41478a2e24dc47e876512221c8449281dd1b3a157c0f981470b3e1e7c68d894b07d20ed41968e47152a202c1c686fd01be2b444bf45178eca25f40a38d9d0b3e1e7c28b41dd93061f043908765028e36742cf8b63195a1e7c0ee47218e421d9448881471b3a167c1f4833d065e26045488fb1126d1c863cf8d9d0eca051c2cf89830f821c823b2c8fd028e36744ca8de9124a25f43cf8e3b126e196c4c08e390eca346c4a54e398c86197c71c84bb12d11d9649283b50cb61e7c1f483eb039a06fc4e583050612201c40587651c7f3e9c4bf4e3b92fa08fc1f483eb1baa0c9471b4de992fa260c1f58dcf16f605ec7f34cad8f3e38ea5b1c98310ef29144be4517847e3a741f5838b0ede32d20eec80707d20fac18480a5196a0d1443b81dc828f36742cf83e507aa051c47e897d12961f441bf85171f6e24441e38f15057e25c449b823f16c626045488f2918e632b25b1c9371d2a3e724b8c9fb16e22fb404b8a9716c5145e1ea894b11fa0dfc4be83d707b23674802898112e2145c4ca892492e30dfc47e897112d238fc49283b5160a059458c8979039a25fc28183f1084237a2802ceb302c9051e0a38d9c9f7715045bd89829b3b1e7c6ce414792fa3eec47e83d51296260c1bf87c1200a1f8c35989810a2e249411c8995028e24ea802c37f0cb2313c28b89809f7725f41ea894b0f3e23f44b4897106fe38fc49283b5160a2c644bc897f0a06176c2108fbb127d38fe11c89950ed132e64698cb9160124ee11c893a92e30dfc32386610cbe25c471f8922a0070e641cd826504c62cd2504c5011411361e2ba8d869d333dfc74c85aca0030cdc497469b8d360f322cec0910b393ffe36d861a95672a6c5bd84810a462aca7fec5431ff13fee54d8b7b1c0612044574ff98d8a1ac44594ff78d163fd62f0862480e7019c0394ff39bae3c040708c129fd3095c60f4fe7845e090c11f838d1536399c6f7837910f53f8626384de9fbf148c26384dc9f9f0cb46794f198bd23c627e6c7d10ff13f1e3e88cba8c9f1bf432786249f8b179c3368b150c221d9c50fc0350019145e28b83b500c62c1458c8a1e9f8708ac4e74fbb900618927d8c6e11959269602089a49e1f1b7c7874fa78f7609dc76d4f9f8d7e17fa350c7bb04ee0eba2f9c1690325087e350821f0be5042606d81089f3b1adc1704abd833632d43b7839a834b1c0412e8abc834306940d08a9507353d163388f449f33261c39f4e4787d60fa40528e46923308f448c4961864a2582177c46b05dd192e3d7864a9e771edc5324b3b8cee2cea77ac7991e75284e3cc8a129dc7122c24687f696e7019c5b942ef81220bba672c7ad19c939b63bf8e6c80ef1e9c03b447b8f4e11ea518c7ad14612d463d68ee28fff081c77a47658eca1ffa325c64b16a12d663cc8b589677145459d4b4580ce2d1208cc383023127ee1bf89fa925301844944f8f8f323f7a596c7ad16593e1e3e883c893cb19b44f24f7d8f6e3f127b4c6711f613cee2ac8f3a958b019c562496d8f3225b20c0c7990301271e1bf89c69ec31edc7d44f5f8f6e35523b3c7bb0ecd3d762fa8f869e170c647854f458bce296279ec05d056522e63cc88b89e5b0de41c64f178cce0a52779c7390e7e11e42574eed823e025a759c3411d2707341f84d579a7a0e6a68dcd5707d6275468d8b369c771f044038e3b0fc51c8639088089943328409f491b8fb2246a573c7bd15cd3a167a386129cf71b845ab4da58386369232dc3e907d60d04196865a9cbf014405e4e47833e21c2679c1c319e538ee39783e89c5f012414a4bdf97be1f642384d1b833621ba390cd1b07d6067c390416794a6107208cc11902ce037270cc67f15763a1404b4a1f885e287a705c05d02c535ee19b8d7a95a32d8c56881909be71a945524de9815202842214a1f8cfe287a6f2c8031b15372e49f86530842200c3154bc99ab211bc3ec8bc896331eec58c4da583a621626cec7fd07ca01ca6b3c2531b95353636e87629a63012433582969a5f11e42d748b98ac222e2394c31b0e51337e2ac8f8e80e701cc4ac4cb7861a189a45cc6e50ff1213e42788b8991f3c5423849619c062582635ce0d027d30763e88c1c9527338c5498cde98b31b5c16782f8987b15647964bf38bd2184a4a2c5610dd61fe2039c01900e623f44bd898303ae143464783f11c32252c190837f12ee278454d8bf30d4a0b74111893705f22bd44fb82c711b2025c3ed89fa80e725ec00c89d712ee01cc2a088fd03ae27841f883d507ae0c844a5837f17e6251448880e5071a05041bb8bff814200546e949458fa225144be8239047e24945ff893697e70f540eb838b0722375c1bb837901ce326441d80a112ba219c65b813e80e700644eb897717e623f448881d713c227a41f88e5f07ae01ca5f9c01913ae25dc47e81d713c21f441f885af07aa0f5c1908e45015212744a5837f079205bc5f989371f3a375a5ffc7dd1eba1f441e48d5b078e05bc00688d9049a2c6a5f9c37f0fa227ec5b880970fba3d745ec8d5b078e11c400686eb05de27da51ac7c90ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x301e0248c06942f41b450b4c6b83aa31aa6aec0e71ab9425e4138816994703fc6514a2b8f061de44168a2aa12b0edc1ff505d87660ffa3b2c3850ec93bee6f78dbd20b90d361a68efaa12708c46ec505d9eaa4172848c063022e2e3c5a98fd2948313fc520508f8fa20e945b88fd297f327b411f86b717f1423604f8442a117094c30c5089877a421e1bf83c6a10b12b419f8740a107129c5e18c9f0aea152c2d68dab038236ec807873ea10315343f44b13865a0f9c5898d9f0a8606ac50a414d9fa605345a9507f83220fec0da8a2ca0fb018c1db82bca0f738cc456507984d228da83bc7991e692e3e28a8b8ea0eb39441c65063870a418c56d4a878f022a14543507387fe419470e4f87812e05a47c34f33876e0ff2610c3b106c6209c61087b715ae3f4c7998f3a9d3f015c74f501784de405a810ce1d20420b1c0c182fca00323a4800472181ce1c82838c79916ad3ebe1c683770722075c09d814107d60fc40d380a1002a3eba68dc0671a3541be40f8a4ea0db1f142a187e0834b0f6c0d2506b804e02f2834c33305213c6e3c28f1aa0cf1ed440a506586a60ff2613cc2713bd417e330905e9e7b0ed41c0826f1e7a3cea831c3b104de3b5a830d021032511de35d8dbd0fc61fa43a087c50b4a11da27ec4fd0952169a7fec7e51ffa1f8a7f2c3e905220a5c0ce830d1fc9417e360823515c1417658e88ac97ff07240728b11071a0fc41ec83d706ee0e445ff8140a0b729e40a050599c66375a7e7cc9907d63f3c1f4505783aa010c2d780a9052d4156339870d0eb5411e62d82610219339633587a304c210846728e7d16ce18ac2bb87730bc617847b3839d062204148235053844e0ddc1c54e538462394a828c0e11e59394e35d8e52a09f081c826ca970ffd0ae6031867705712c0e29287769593179c581401980ce133c2778ac90b1e0062638c67d18e1124e017849308393abe33a8eaf1631412e195833f10b90446268811109e941262a68b80a08f2d0c50a8859093e20ec020844280d3009403450458eee3b9c7cfc4c9098e352475f8f9e9b071a945b14bb382de06545d98d8282170e741cc81a702150ac61588456a0873d047aa8e9307a64092749cdbd1bde3d5450a8dbf1d2534e63e98d38a0831dcc1c6426b84d6103444f888280bf1ea402f503f8dfe097c315503d808e40ee19f8294a0731c4c75c444f810a06541e18169089d3ba60728ee899d3088c11f8a25057924ce3bd877d04ae24cc6748626a06f195c7175035836e0f22067c0cf079140ce3e186ad0fc140c644e88b6a05f12fc3b0502d8fb21e5a559c7c10f3e2d9440383e915361cbc559502b8aea138a814c65f1ba1346e1ea8d1a9fef1f8c3f284811fee3442542c77b0f022a12534c82d14d1409e7018ff58fd2152445646f98df23fd2812cdef07d20fac0df8dbea0470b3c61182fca043387416383c4a03f1edc1d34eb7801617bc2148eb6a0271acc80950158cea3eae3d98faa9bcb379427150138cb22b82808c4df09ba041c6414f9d86663e72807c80510160c1c6c750019c0637b27f5c26f1fd5353633d8d4c95631edc33a8ab09b6b075c28685a9035616bc3f487e508f21f0c50a4c2783ae14342a68cd7060e37bc3f487e51b6a16bc23c87c30356309a7e1c95f126a08d449049ef84ea27ba7d9c32f20013c8e7338e0312793b4e0d48ac49cfb1e8c21086530c51362e0ce8fb299db3c8c3844c4b87a633b2557c1d31fc504c61f58131158929ee062877691d3403c11e8dd689070f4419283e886171ff449b898311d229ec185897b0a1a075c1f88335064a278470183e303ae06ac6698f7f0b52405407380e10a863f0a185ca7b126e1ff41f2859f104a260474a86bb140e2c9c68489af0386380c3f187e90f8a22bc1f18483061529ee49b83e5203e25ec41289811d2a3d044d783f107a6074c76948e9930624dc4748a7b202225ea53dc9371caa25f470187b707ca167c3eb8a7b102a260437b8e950d761cf450387e320261fa253dc67b0f6e1f5c40b88151cfa163462549fd8db61d8a474c983126e252c80f897b06ea29ec4bc838d01ce403c6ff8e0307a233cc59387a512f2141c08189810ffa0fc41f5813b027e0cd419283d30026216442389fd1a7a23a4218839d0e1210ac12b8aaf12fe10843298d8aa03f075c1f88335189a278253dc7d714f53ed64a28fb50fe52fce36a8bf297ef0e0c5fb501d8d6625f280dc24f0301405e12482b4a023404480b8cd6a03322b43e28deca01f30bc80750178d8a1ac416e90158716375c3b788ad0a861f92808ce51071a039c80887e2a0271f1423bc477115d3f063e58fc0a0231f1470187e30fd21dbc2a488ad201f0e340708516a01b08fc3244ed3966e08ac7694c4b8e2e1c3c04b847106ca1b6c6254ed3966e08f46e94d7b866e35ec76987389c67090c719500b8e1e1a8a029c053049a00da804c539031d401e7478096a00b25543cc894e95f312fc57c4fff93aa254a7f8c06108b53f9e4208ff313953ec636d86790eb127f6050832f13f9294e52986e51c553e9e32686268d3f1a7c18d87229f3b197411a82909efb1a7c34e8a4902123df2669c19d19a510e631686270872108a136cabb04d9286629c8a189ddf1bdc60b401b85c60b8400d80709c8f1a7c6ac4e3b8d8a1fa271cc6bf0fd10b061608f269bd3) (ReplayFast.packedGroup 6 0x25ea2e3c5c712f516fe2df897a8b97172c4bd44c1898225ea2ddc5bb12f517262e4897a897b12f44bd44bb897625ea2dbc5b712f516ce2d9897a8b17162c4bd45bd8b7a25ea2dcc5b912f516362c6897a8b0f161c4bd45858b0a25ea2c4c58912f516d62da897a897312e44bd455d8aba25ea2adc55b12f512ce259897a904b20944bd41f383e625ea0fbc1f712f5157e2af897a8b6316c44bd4831906225ea2e0c5c112f52086410897a905320a44bd41f983f225ea417c82f12f52b3624a8d7090571c345664073903e20ac03950ed8f321b946554f33905a0d8c79950eb86c61002852c7b9085218f2280c5010206138a0bdc17b071937ae4ea838b003a09125adc36316b536fe2818f6a911b39142a48dea8c5b14340eb83f113c218b43f487e50b5e391485287c508f21cd44748d108c5b075c28680671f5e039c82883f113c20c1c2a48543162640644218469139e2ce44748dd7119a22344738209068a1c2404580a112ba18b409f84db0b012c4e2868f770a8615240eb83f113c23ebc80c8b131b7e039c426804f1b153a5674a8980a1d31b5c6224ff59cce3fd26f4d0510a1a019c67580e503960e340a0839113aa1dbc1bb80151bd22a8c2ba8a711c1a3a2679288929bd3334c7444ce783ae0fc44f0830712ee339c6f450e7900616a2673c1d70a1a0fc419a8faf01ce339c6e950e596f6150c2a4897712c101ce0398984a0f741ec6884c81943a29ae53584351901438e11c8dce94731acc32e8a389847308c17b42e985d2308a57dcfd304e62bec5a950e1876a4382437c37500ce2cdc1c6886f073543860878f5e9d0f19fc7434de18706378286fc6590d66404c3f18243045e1dac2ff9051214a11f47275031859e1b5417f50158bde09c480a4e0b88ea103481884ae95e319f457841fb83f6382a86ec54f1c752f265e49086a1b707ec6a550d98d8208fc3238ae0a1af1e3c62a50d586fe407a728ce5113e141d606f907485ab0b540064eaf87620d8c75750d386221c2277ccef9012d2d6e1db8b5a9f5719b42f38faaa1a3179c3cb506198462cac175816920c101a60898068a19f0ff40f48aac822310a408850cd8db22c52865c7131025432619683d107dd431e1d887d107fa2b6c1ff834f159d431612b8aeea1871f342f6870d0d45430633a882d06c61b3c386875a96bf0f6c3808b5f146d42fe3db8eb8a17b1ecc85e4e618d6e398285ec713102942ee09090b98362100285bcf33145a07a484a50b58a823bda859c7991da901c6026807110a6212a577c33315dd32463cc8cf70fda3242858c3b7215f28b47b8c113075936ce37e864d084236cc7b8509d87f63f961e4816914593b6e3dd8eda98030fc41188fe495bf2b1c0a8486fa13a21ba4d1c26106ea019c1ce8bb5034e2b7c4d1830701423002110c38505a208821b8c2d906e142b63dd83aea157025c53783faa1530c5414050a7966e2754472823d01c6145a012cd43022e0ecc012501da03a26020c2c48b092a01fc0b4818516563e5c18082c707860f041778096996b15e465a85a899d7039467550a59cce414472a8a8b0fca1fa41c58d5d0f8a3c361178f0ca0ab0ccc39c4ff18cfe12fc7f84f718dfa3dc45a850018f824002645c7171031187630e8c8a8e531874394421f8c3a087a34fc61d0d3d25fe82a897ea07340e44bf49ef93de25fa564cac912fd24ce30e893285730ae44bf4eaf9d5e25fa75bceb712fd2ac6558897ea02b40544bf4fab9f5625fa64ac61d1929294e529897e95972b2c4bf46a18d4225fa7e2cfc512fd3b26764897e96332c644bf4edf9dbe25fa7a2cf4512fd2a4e549897e9447187451143a3874625fa7e5c61d1f95262e4c5897e947b28f44bf4b5996b225fa4e3c9c712fd36366c6897e9f7b18747de4a0d941a25fa4e8c9d112fd3116622897e93cb27944bf4e6d9cda25fa52dca5b12fd348e691897e9ed33da44bf47678ece25fa59dcb3b12fd2d265a4897e953f2a7c4bf4c91992225fa7c8cf9112fd2a06540897e96d72dac4bf46f58dea25fa6b6cd6d12fd392e725897e95532aa44bf4c1b983625fa715ce2b12fd36866d0897e9c37386c4bf4e259c4a25fa711ce2312fd2c5658a897e949b29344bf4b7996f225fa64ecc9d12fd352e6a5897e995732ac4bf4cf799ee25fa68ccd1912fd32a6654897e98a7314c4bf4c87990e25fa5b4cb6912fd3036606897e940318745004b87970e25fa30ac61512fd2ea65d4897e95832b044bf4ae395c625fa572cae512fd291e523897e84f709ec4bf427f84fe25fa13ac27512fd18d631a897e8c6718cc4bf427184e225fa13ec27d12fd10a6214897e8e2b1c544bf46318c6225fa38fc71f12fd1c6638c897e8e1b1c344bf471b8e3625fa2f7c5ef12fd09de13b897e8c5f18bc4bf47b38f6625fa3dcc7b912fd19d633a897e8ce319c44bf46778cee25fa3ddc7bb12fd19be337897e8ce719cc4bf49eb8c3a27aa141c61d05051c8e30e8722850b187414246418c8225fa31dc63b12fd18e631c897e8c7b18f44bf46378c6e25fa4d8c61d13611c4e389897e8e4f187439345ed8bda25fa2f3c5e712fd10be30e842e8d07187434146818c3a1a02216c61d085919b6336897e8d0b187434250a38d9a1d62850c3630cf61d8a84fc40107fe0d541de509d83360faa84dc1850789426614880a10525)) (q (ReplayFast.packedGroup 6 0x3afc727507b8d7e1ab43598def13d241ea892cadb1ea23b5a346c68d0d1635fa889c7f908da444a5ccc7bd173239da2e5c8310b953fbe18a82849f37234c7f74119821e03b47cd8119012d448e010801f07210ca66b48de310820ca41e883e8a2432e8c4a54e0b8c0a382c3a04f758bce31dc4b4866f0522095c31c403b867e00ec14b4b499c6633cc7ba884087472d2408783a29aff194c6bf447788ee0fa288fc1f7012d3b563e88ed4a23b0a4439c82230d4a33da88dc55d08e1446630884890eb13c0e7fc8f02a22f1614865430b850e0c2a833c1e50801162e0f6858b0ba93a2e2e8848b0ba934fe2ad87f093b3140c2ba893e848309042058602913f419c2cc440d9a7e0ccc11a86590d6e44543a08739052e34946958605094e128c00b870b081a227c473489b866608d432c86b7222a06943a0829713b2181425384a3095a005c3b5840d11363a2a88ac6590d6e08d419982970c0a1d0470a80170876382a889c46f0ac944462c6881696cb1e7c5b2510f97e21d7a100c1ed0402025a886c147221708fc6ec50f787aa04c287ac81f183943c6410859ca0c31b3c79487f30aca1e0478f8f86a09b12ec22f50358d4a1b844ed8936866309840248657206e0894119832306622cd216acf151ab60f1c16a8470a03b07e420045cb8b96100a79ec58508e13b8633f90f098271ed42c4881695131edc79e83b5057a015c02e800d07062992543c7d7151129ee03082b6923729b481a881c8787019c71985f706f21ddc062838c86d3019c11187c10df61bf437b872b16f62a6c56986a50d721aec397901d126e179c1b489250ce22b2430a85e51dc218e43bd894b04ae0dd41cc83dd142225641e183551b760c0404c8a8711a90da6033854104461f0411b82270d36151c291891110120f0c4ac836907e223f410381bd20990f0e48d83c28d37019c4568c13185e11a22f2c7bb0d3511a623489cf0bca29ea1e1c5410a42151c238891120c22bd2177c3c3058e236404b80b901620bbc01b849106013f9e240868b1a213f661378bfc9603141c4bc49cd8d7a234a2cecfb70fe90da61b489588a6f15541afc55b08e109ee3e88799151e2a4a0a9c959050e190c32a86670cd6313c4c089690bce09ec2b58b0109763f644c1815311fa0da455941538caa0a1c62785e70cd625a4333898104f615ac7f3847112b2190c58084bb1fb2260c54d86a50c2618440a983d512961eec1bf87db0a761e5c1e784d30b39054e3218655050e313c33389810bce19ac4b4827b0ad62c0425d8fd9130625645bd854115361a945258fe708e227343ae871507d631a40de89370a6e025c1af81529fcf199c4c08655050e313c321827b15693f663e88a8f19c620ac2aa84709603199c4c0827b12b22c044c18073183a054a580c9590e562c0432a8287189e179c335896904f615ac4ac8e6b1fb109ee3358969050e313c32a89590e561dec3cc898304f62c047ecc7c1156626541ea83d707b2378c488894b108e3f647fe8936960323f467389e103ae0fc46f183d707b23f9a13dc287189e1e644c1866b12d2195432189590f3e2acc4ca891115362dec240854104f623f41b4cd0b1fe6326213dc4bb0f32260c3e085e70ffa1cac525827b03e60da42e74ab58bce1c3478c8ab50d9a1f643518f9104aa167610b8a1e86d31a942b6877b0ef22564404880507aa1bdc345894b0c721d745808fd904fe14842ce836884f709ec525811715ca10a4278827f21e901a6048806884f719cc52584bb1c4a1ee421490f715ca386c22f841104f611c45f18b9703d614da884c5390b3540fe418820103da40fa453c8a71199428e38690a2a1971ecc8655107913a22b269dcd3b009d2e365c687f2a20b20945f891038b1a206223bc3f1033a1aec39c847706223a4a41fc6bb157100fe21084a71b521384271803f099215dc41f51018dee18da87fcb37129543f610a8282a05712e42eb4255800e002c12a469b84ee283229ece7512210db604a836c893340ac82e4187830e00ac24c80f301a230ac34d84708a6f161c2e745358a6a14da29dc53b0a7a1e5a87dc5910a7d0c9e37f83270e7d43e646588c9114a234c21186f8a1ef10a42888456a1eb14542c5809717c612f422f50f38ba202e42e650f189761d8a5eec58917b943be22f845d091211c2848c589102540fe04b8aad207b1c543b05011949607fc2eb4dcb8f4e372a801c7af200524fe3d3893e9b671e9c6d947b18f62404255ec19d1579301e3d68dbe8caf195c60341a58f5606920d0c7ab03412bee1db8afaa0570ecc8674f6b8f5a3daa7d8c651207d19a6334903c8f531ea4815426d812209b2327c7a70c9d2d6e33f8b5a83f70edc0fd41118a2a04426b8c3b32121322e1d883fe92f712d47d84833904e322a3f3c67b0fcd01ce41680728b3f167c41945198b3e146228fc59f0a3d146e2cf851a840b167c10245658b3e15922b1c59f0ac520d62cf8834906f167c41b44c38b3e130a262c59f0989166e2cf859a8b33167c2cc45978b3e165a2b3c59f0acd17562ea897a8b9f173c4bd45d38ba625ea2e8c5d112f517362e6897a8baf175c4bd41fd83fa25ea100c20112f5079e0f3897a83d707ac4bd41ed83da25ea2c1c58312f5155e2ab897a8aab15544bd45c38b8625ea0ffc1ff12f5144e289897a8a2314444bd45c58b8a) (ReplayFast.packedGroup 6 0x40c09e813f18d6137c1ce85a50992111400f8df889630d8c1fd44a5813a0f6c1ee83d50aea13fc3d28ab90b520b942d3868b1782127c0818fe1142908961a78fd2842715d442b88471b76285445a88a90e0612c421285ad0f52040c5e0406d9ae602741ea857509fe1e9489e806d072a084c11284a5124224bc348838a894b13fc2ba809d07aa35cc3d2839504261ff425289630cea44ac89f838b12c6088c11f8a25126a44dc3708c5914aa1e043fb8ee3176227042b244a589fe15d404e83d51ae644f403687a5072a084c6c38224857306440158192844b23e447989050cea12941c5421389fe1e94112913d1ae602741ed83dd07aa15d426b87fd0e56084c04c913905ca12b42a0873f0b5a1d0437b81bd039e1a9426c879d057223c43e887f90efa1e043bc83c71f0e0c6454f479d80da249226cc8350fed0ae635283b70fa21fe41fd8c430f021e647f2890b0d6e245a112c09d07aa256489e806d11fa249479989810cb225f43cc8665013a0f546b9806d044a44f411188fd124a136432181450dca1b4c2f3896908e20ae41a38c2b04e20032348c223105a29a448e835d226e2a1427ecfd3080113661db8958894b20b44818363080208fc0de88f5216a16a2067c0d1019d0d1e1288af085cb45042d44225813a1e9427f8575072a0e2a036d13d1ae61f7404e83db07ba0f542ba84ff0f4a0e5403686670cd6089466a8857011e320c3d888bf116a239c5b3876d1a661c1c23291450962169c0bd85ac844b01b433587a509fe35cc04e83d50aea44e470682251a661db43e487c709be13741cb8425051e228c17288d2844b1e9427f85751c1a44e4036866b0cc2190c04e83951ae61bdc4008347051e12942638224894b13743bb842504161a4445888a2844b15d427f8e0d22721e9404e8d730c861bdc1a3828f07aa0894172c4a505ca169a112c57509fe383489c87a5013a35cc32186f7068e0a3c1ea8225014e16a4172c54105c90d1e12b83971b0a18ea172c2230462199c330864312820b942f387990c250b963308c0512be3bdc49e4225899215d427f8e0d227219ac6b987dd013a089446188a5084a1ea41cb8f01051d05162f3861280db1e9427f913d1ae61f7404e83db07ba0f542ba806d0426051419f84ad072e1cfc2d3874109be1a2c24084c71086231411242138aea084c64187b116ce35dc37d8dbb18de3dfc2d3854b1781084e2ba90831782367a036c4ff0aea35cc04e83db07ba084c3ce806d011e239c1198d330eda363c3d8848118c108ce3458706842713fc2ba87a5227a35cc3ee809d07b6084c0a28e0d072e096426f84e30eda132469982331146238421287071b5613f476084651e7e00844224233846e20ea112c5a70b5a073c2a942138aea0e541ed83dd07aa335442b8887044a08cc26f84dd020a0e5c1098cc7052a20ec21b820b0b4e16b43bb8bc10a96363a119c84109923c02112c3dd07b6215c443884919aa0f542ba8c830f621ea42648397151a084e14683470466089441d406d8f4a13fc2ba809d072a44f46b983db07ba0f543ce8cd510ae023c424888711ce01b41ce8293052204141a382130f6201343b680111a661c1c34a82e4842715d404788e7008220ec26c84dd0eda1dc469982130d2a1c1a26cc57509b210dc2d385ad17822f0c2a58d8f11a634b4807406d813a0f6c1ee84ff0aea1e943ce808f11ce44f46b987dd072e137c271876d0992131c6998c830e0e119434a806c8f3b15d427f91390f3901b604e83db07ba0f542ba84ff134a0a5c89c8cd510ae37e445f8887068e451403682e4a28b2f048a1c5530b5144f604e83dd0aea13fc3d28103072a137c635839d099244f48978df8a27b15d408187a509fe138c20f809d072a0e7412b8d7309be1db469986f70c76190c1ed83dd18d6023c47388831906131c3b8826904123d246cf913d0266274a7a4c6430e0e1a2c3008f49125619d44ce4f498ce219b44974d73813a15d427f87a51ae6040c1ca84df09c60e743b686231a6535ce04e857509fe1e947a482610caa18841ca8900965f20b46b943958eea0e5426f490192020e72310c5750ee2188426e4901965e2402481c82d1e6635cc481513fa256258c6b9895e8c431dac3108d329e9302741ea857509fe3d2402f864d072e01da7a4c92512b223f46c3cf33130129c64168d6a91171b643fc415182a2003204ecd870aea13fc3d289bb14e2202c54a8107020a1db43e487c70dee0e6426e8257061e107c311863b1116190c2d3809d10ae023c3d88d8f1092220c23e8445134a012c0008268813b15d43d284ff14e21f2440587c71376041c54a8399061e1db426e86231116169c2d682570dee107c31d86431e9244fc70681cf088a11f442188c50aa5026e04d809d0b59450605385a6a27f022c2ba84ff14e2202c89c876d0f921f1c26e888b084a169c45188a511a6238c24087410e0d44f62538e5b1b7611f422241458aea44e40a2513b906207fc20151398aea257289bc0731cf534de19d8d36a26b0ec44178c8b03da28b41fe513387620d8c41883fc98bf210c62f4d9395c21ab41c58e351b264062898c3b11c7d44be11b80e713a544b61c383c902e2025a63ac35b00f20c0211dc23b18e940ee021903aa25701cc41a51299c660e42893c7e30ede1dac3e187c5071a17fc3f480e308fa))) (q (q (ReplayFast.packedGroup 6 0x1b0c302456f847e0e3c32f87cd0a1e019c85887810fe630743528981215e192444b84a70ade04cc69450b58fee41dc352814f829e25f2857c23f0c0926e625587408ecb1f643b2485b9196072c1ba87a5137242bc6cf854510b616027f2cfe521633c7c70e840098db193437e87a518121dbc23d839b18da202a27bc7a509ed41360e283dd209942be0e58896a12b0c3463741b78a7206dc2cc41cf839e07044e44c5d907631726edc7c115361ab435f838b16f60f0c2fb8b03115934b635986591bb51a4e3498d2ca11f1bdc6834f67937e09941e88f66a1070f4c1cd42c186ea2d1451b81a710b22104442883b1c660b0252eca5d1e2d41ee1f3886ea09b03fc0d085790359059632d8eb31e820f4c0b24adf8abe2b7a816c99101de297a7f4c82f0fed3f8638c881c9a3f06dc88443098e6e0c244e4485b9a3e216a7eec5eb070a1e5a305c5e70c2e186433686f28c0f1a94305860722021cda7d6c56d180d3d260398d6a9e7f1f0c3e288ac9343004c00e829286fb0df44d04e198e72386439b4eb1a1f215fa755c10316893aa619082948513219c19f828910b2042c083839c9d431e9432a8a0498bb335462e4e8d900a201c1ee857e9c8b2ab42004cc58cd633125c7c7d118410fe67e98be3171d0c66843837f07f2387418c91249c7f20c47704e3588fe11e42224e2d8e721cdc1838e1981522722702cb191fd20e9a419c827106608042e94dcb9a16374a60ec073183936ee2ed86271c820c341f44dab9b0e1c226c9c7d718c12ea64128ba89b0f0c4418483e89b0b1894314830f04cd35de2868bfe9ae7414461983771c0935c61da8e3e941f0e2c71a8dd106ee0de48918a0e853f2cb414f8d7e9a9309f42f78673214923c633b88f09a431eec2f64c6b904a304a630c825217930863cc90d08bdb17b481644f78ca213da602c0e11bf1217e064810310bd2f767588f5e97b73b5c51f4afb836a14fa578c5ed0d4528be33f8a2e95bf20843fa4ad786b23a1a563c5850aaa174a4f7c2770f7624d426b83b51e761e4c1d689ef158d2a3654b891094fb1e543c38a64945f018c525904c806b3fc401a8e18934b051c4c24935960a25e2112c7d706fe0f1c1e48a1904490eae1d5838a8b930ed456f43499d4202ec75442ab8a262f7214fc30f18650a76870898484df0d247d642258d3e305a10cc6fd135e0cdc1eb83d90e7e0fc439c8479014e1aac6c78fdc842b015c75541fb8ca625a20a6c3b504de405c7b88aba82930ed489881fb00c62bc407c8117029a0aa40a4805d0806085410c824704920a747b880971c5a25e44be8985126a24da10ac14d03f62bc40878027001907ee1da829f145e3f4c10a81fb001a0e0c0878afb02c203b448883ad029a0a6412b83b514fa44c4585840312f20aac11289a4855726145468981105a383a0fdc29f145e3f4c0a6913104a200d4018802d15f607ec0898117145a025c2178c2515ae172428c8ff1055524d65228934842b05341da8215215e299a14fc29f0cfe19f44c0897d029a088c8988aa51d1a1adc573c98312df423c49b42ab849a26044b7897c853f053414f82ab22620ed44b48bdb15ce0944018868115f6308408b8985180a25e2573c14d053e0aac89883b5001a08641248ae70d0225e46108985180b276489d4bdb876a043c1d64afb876a2d4c7e9815895e305341da829d075908960318a4b02c105360a6822519152a363268985127b15d403b4225844a2bea151c5030842194c3d08d20829b24f41398a8d127a09cc7e983b5029a058415183fa951b3f4c1da8113144b28b41fd41fb9fa60ed40fd8ac702b924f61da90b115f60fea49ac93512ea20b4417897309fe15d402f49358a0624f44ec8831126924f64ec882e829b05341da83fb144a20bc525883106fe44c41da8a2d022624f2512c37f076a2894546836117321462512c3b5144a0d8c7434a259ae20dfc546836121623cec12b8979226228943268980944b28944c24a8d829a0ed41fd4a55944a263460f8988944b15d403b8980934b44ec417893c928314b42cc493d961613ec53e83ad04ae26144c18969130225e43e08dcb181124d64d489ad12ea36cc4c7492f8fca197c2a487e30d5a364c1e18dec83fb0e44701823d139d07ae0fe81eb012d247621783a291f3373c121822f11f1245e2a08e4492171de440b4903866a0c9442049019c6e214247cd07b224d23d612b8b4491e317bc13890a4918720f471b48b5906243aa3d8c7e308fe103a3ceca4b17b518860ff882f2129187e0b983c489b33c0442044a5876e084c2cf83fe88d30b945e085a8813b01b404e898284270edc258409d872a04a43d284ff013a0f542ba8ebb1ce611a4109895912220b940f88541209e24dc59b8231124a0da41db84b1130111a673987a50aea3aec3e0839506ea02741ea84a50a8215242a18959122207c4827893715862cdc11e822b071a380c2348d49180d0e563d284ff013a0f6c1ee85750c423aec73986f711fa040c635861f168a137c271808f09b2129412b8771098e107c311888311ce0a1c2a4863b04d236ec1048f4884270f6c1ee83d50aea0e545e08b671efe084a310c06d1305187e2ba810318d6138c1cac575072a0f6c1ee8c830c42187c31189008d2310cc2d344d98f4a13fc2ba809d072a01b41ee8983124a23f4252866b0092) (ReplayFast.packedGroup 6 0xc3c0638bbf0d8226d45528ff5045a22046c240c78f42197c2848b2d0bb61084312830f16ce177c204818909c234ac06344e191a6210c45988e1118a269c384855321ce3af2063c7a10cbe142459685db084218941878b670bbe102c20480c7066a0b8c1048aa50d5e210c4598ddd118a269c8a142e38f4214242108625061e2d9c0d489bd125a216441d8d3d09921a4a0d4c7a1084218941878d851866220c264808f09c206a46df40c78f42197c2848b2d0bb61084312830f16ce177c205840903120fb43578695154a0b8c11686051866132434980c709c118164de83f103b236521f6c8d3108622cc47088c5134e1c242a983ed1d8e37022efc5db0cbe08fc3014493862232da23ac30d04cd10362ed8c7f0c4a0c3c63d870919da23842b988d2872b1edc3da894c8633227c40c42dd8fa2157c65d42d5a04e1f8c28b876f047a0e2a0f3c1e7223d0a6e6a384c285330ce4550406d872a23fa015c959022a24dc0368981005626044b4882d15a225f4323826d847e283a015c969105a2b444be8937047e19cc01586a51d9a1fdc2ac84710f9a43044bf87f3124a313c1908779161a388a015c969105a2b444be8937047e00ac4a58dc304d7313c6e8402b92d229344c2882d15a224dc1358c4f06c6384c47e802b227a25e42148c1d20ce2da404b8e1d097e09b42498ff0805720b41b18e130abe07e425d8e3f0ba63c3c29c8191032630ac01580f284d70e4c4b4882d15a225f411f89d30c0a180406f801f0bbe1f448398c1d0f021a1c09480e1077a393c8608b6908e611c470e899080db256408a893700da114c4be823f0d6e0a6413582871b86252c32c829b13a62d7c3028601003e177c76583b711fa038441d8e4f10fe11d41348741146e0ce466a429b88a625f432c89370d6e26143e887b31c96387440a908f080109ae49b845312fa249413587d1130a197419986b7081a252c39c86f7147509ae4be89370cba0ccc35b889b222a3e745a582291b9a1ce413587408533114c322897c80db256414c897d0c8a208c4c2882f0cb21adc4b4806d124a0ccc11a889b1f3a08a439c8741052e1814135c7010946005c135406d8cee208c4c2882f0cb21adc11f90af0c02101c2ec87730bbe1f440a8838f1296007c0368b5f12f2306c8528b3b0dee095c47e87370e722d140548b34853325644118985105e1cac4b487d105ba19f416a8299063225e43dc842915ca0a6c64842998bce19f43e88823130a20bc18c897918361ee42148ae5063a324414c8e1d07f50b5641189850dfa19343e888b90f321e7c4178969063205444a586ef04ca1cec31285d91ab60d1c006838505a91cee37e84231152229439d8a830e7202a4251884707ba364239dc6ab0d7a354c6c488ac8ddf1bf403b8a370c4e18ac2b8857907b617846378d530d7a1cda18cc09d02a2252a16ec7d112b2208c4c2879f105e2494199866705ba0c643778aef0e721cfc12b826104be1aac35e84ad129631ec6c88adb06fe20144498ed716161db40d38a4112f11bbe3338aef04ae2b9476d856f92f202744a543198cce1bdc37e866f0bce306c4bc809d12961eec862863885bb249433383331046261441782dd0dee1bf433785e7183625e404e894b07661eec47e82311ee90b76492866706661ce439f87d10f321a943fc8541124a199c4118985105e0b744bc8319129628f41308aee863312b435e86ab0cce0ccc3cf83b311fa275c118829104ae2b94396825b04be22cc6c88c6f1ede334a16ec6ab0cce1e7c04e84ff0aea252c1d988fd15de2824396880b038a425208ac93712b2045449283190cd60b743e8879908a6208c416882f130a260428484a70f3e0ccc6be87410df61c0437e86a50d7a1fe42a0872d193e396c4568c7b114a3d6216ec9250cd625f416e882d105e32344c042dd924a25f416e877b0ef208d4335856f13021bbc50e903514d61fdc4a589fb15b62ab45e946ef924a0b743bd87810dde1a9476687f70abe15642388f1f20c238741b384008ddf249416e877b0f0208d43358bf5215e08a42058687025234c47348cc5077a0c8c41d83931e6d1a1e06f88fd03e22bfc4c884711e3e10041b38f868adf08d4218872b06661adc3228687169642bc2b78ca8863324dc08a831912b1114e3e89077117219242294319924a08c4218866b05ba1df43bc879912fa0c644c0868706661adc4ed829104ae18e45a590af0adf1bdc21d873a863320b483942dd85ba30744c042dd86660b743358f3516ae157c3528b8885bb19ac1188823105a20bc4c289810a120ccc25382971afa1d040238d250df61a9435e87d118f63b643fc411592b204544a58dc30fa205461d8831906fe427208ac3750ade208c416882f130a260433284a71cc225f43cc8115209a0e2c111822b047a054435282dd14e62b220a8cb5f0e820ce46e94115905e208c4c2882d130239844be806d12f20dd459b8223045608f41c688fd076e07c43e888b900ce05e406f8863017e0df412b899107f611c4516834f0dde04540a8456fa16a15642b084710c9215bc4be46498f9a42ca2b7d0b50ab21584238855f0a823b2c1db88fd06ea08fc32f8a630c9243044c08b8b0add298e3e686a50fe61e047f2456f847e197c3e6856f0bbe18043528a63216115be11f838f01c2357432f86891ede22a42b789cf1d7e)) (q (ReplayFast.packedGroup 6 0x195c75082230bb227e430983311eb91a7644782610caa260454786d90cf212ec3cc8d6b0ec61d6429b869d13fd226e45188a91076211c4d08c78911f192c4be46c7867a09847b3903b198e083a25ed037198e358a096c12d0256268468e8307166904be47e82610caa0dd45d18bb51dfa0e3407f80fb025a04ac0978d1d05263a8425e8b910fca0c1c78085e10fc6120442088db20761b1a442c9a106fa218a441c37d1ac91cee19989368687176c37e87ab1b4e26fc10684230e7622a4452888f19661cdc39c84ad0685214e86a8eb917ba0c7410d828290870cfc5e0480d8d7a131a404c5830ba1200673a83908fd712ec339903e8f5f19ec5b142a18fae0f2454e817311be1c8c04b80791acd006e323801b04d906d61bf87d7054229b41e481b51ec11cb636d91188e0320942c490ca8ddf19cc60d41d98a921e7c1f483f103b216846e0868b1d751ade34a87c121ca3ff44d383f08d2b1f0475183d715651a4e1b284c10eb91a467e389368d0f44dc49b466395363a6c35c86a907ae0f647498cb116f6197629188ae8ca332ec49b463f8dba24da311ca5f0f2d18163d08b228af319ec68a424f8cfa093c83e44a38ca21bf425384ad094608342bc80771016201412f876b0eda1f1c6c7862511a605546b045798ca21bf425384ad094615d42bc8d4f0bc231ec6a98fb08bbf094c30c802f1db906b62218e11087906862bc83dd1a4e068455e81ac8aef1e6410f457386ce1d72242c4bb20210b863f987791c450b7e77a89368497092c49b40719c063ff43e28f031bcd004616f82e100221214038452b849e24da293c7611e6202d62618f93012602d4271ca670509138678e891e899b1aec39c44c798de1cda25ec7a11b8912a64e88b18887719945c441558aee0552219c19f033626ea206c3e9066a380c74e88471bde3fe47a988b2814f029c846440b8842140c3d2876b0eda2ee473e435d9be2120c4da85491c750c9608b87790f023152171c6b50d4e199c3cf84a7009211142fe8d310e5e3ce419f8d9f1016067480742db8a861cb483642c38a9233ea0e3c4a711a628544518427101a110c0508017038e032a0fbc1f7097a173a132cf2505ca2162120c5e304b63962116cbd1126d087e3e88a928423422c49b420f84c21ebc50289f90bc62cd201fc4210a161eb46fb810304c6099401f41c78d662e220d1c35d126d06262a68d8082fb263444b896a82a344d41d8814906fe431c3e8908715b6054476b818902fa3564236846f0aca329a0c4d0c7105a05241d8837f0fa22b6c76b82570c7e44c44d89135210e087c0c48a55130906260a483b106fe1f4456d8ed704e6431c0a890631cee1ef45f4836117ee0fec0bb8bc9015a237c29d824d0fd60c020beccbb06aa093c76e849706fe31645d884708197441c2074045808a110c053813e818f10847b584e3098e040450a40c58d5e1b0c469409b8cbe090200dc01b13be031c192801b03a21e8432f85091642177c20584090312176c04d80cb12ee35a40d581a30b5a10cc63f8625018a2a9435788d311c2434a062c22d05b6099c619817d10fe030c06280c98d26234a04dc7a10cbe14242ed83ed0192026a065c5db0cbe1e8428485df0816031c19283351082220442c801b03a22c840e382c3108e23442048a150d5e2a9411682db04ce20f417183d50b0216b421986250d260314065817c838f176c32f87a10a12031c19a8325108e234400d81d11642177c63f8b2d0c4e10cc25485ad10061602063cb170035026e219862480371e8432f801b064a176c24983e88037177c20485db0cbe1e84284801b0c4a189c21984350876031c43f809b0b5e0fb40e38553118a210c3578aa5045a099c04d83f11ad223ba0e3c6c115c226d41168266818f1e8432f85090bbe176c00d86250866189c063840b0812071c1088883081a1ddc1078dc687db0fb42d7440d881a13340628f2a842314243d0865f0bb6177c20480c70036189421981c7086a10ec313840b05861ddc20688d30d5e40320e3c8bf0422234c3e187c70aa616bc2d381c7134e3e9221dc32f0cc5103629485250b4d0b0e1078d3d04cd084629585270b4d08362b88d888037177c20584090cbe1e842848189003608d4695832f0522198c311825b008e10ec20685ad038e026c6ca88850585006e0c487a10a12177c204840b0036119c25481c703b2026c6768d95110a15c43e4880907ce08fc2ed82c305be0844106877718fe149434844a98bbe06241f580c98a121e8432f84a908ce176c2708881019233b4401880107aa16a42d6852508661ddc63f820f1b0903263d0865f0a12176c2b980c90b5216b4293852508661ddc1078c7e89c3238c64c870889533b1c25483ed8a4616b2064c1ab07a616b42198d848137071c0ec88588037062428485df081213841f686af031214243d0865f0bb6177c20484e107da1a5438180c708162a94116809b10a622fc2a98ec7003603240e386050b510326763883b0e06211c42088d1110216042d485a707ce10cc6c28d3d1aae0324349409b8a1221fc464865d0b02216404d833503b212a470680aa8cbb1e8428481c71ad2361421985ad0c0b06ac1f543ed91a6210c1f688e1118a0cd4384855318322852270c2d90bea1b04522906d1e463e6a063c5df0812176c32f87a10a121084596862516ce) (q (ReplayFast.packedGroup 6 0x28ac49b4a59a13e24da52acb1b126d29465548936830b061449b444f889e24da520d023126d28f6542893694772ecc49b4a219fd624da509cf47126d17662ec8936940b353449b49ff85b23f0a029c053126d27e6677893693ef406c49b49e597e624da3f3c7e7126d27467da8936938b367449b49bd98fa24da4b8c971126d26ee5b68936936b0b6472349ad9d0a24da4d5cf45126d25164a289369347316449b4939927224da4d0cd67126d050e0a189369323294449b4989975624da4bfcbdf126d25b652c893692cf279449b49579f2e24da103c207126d24b67ca893691ff3b9449b48ef974e24da470cbed126d236e605893686d70b641b548d99d5a24da46bcb4f126d23267108936918b0b646ac48b39a6a24da455ccfd126d229e46c8936914730fc49b48a1988624da44fcb2b126d226e77b8936911f318c49b488391ae24da436cbe5126d21ae4fb8936874b0e9449b486785b22b62430cbf1126d217e5ec893690af2bd449b484f95da24da3d8cb71126d1cee53089368de7288449b407b80f624da03cc079126d0b26164893685e30bc449b42ed85da24da162c2c5126d0bd617a893685d70bac49b434b869624da167c2cf126d0b3616689368de30b6437946d78dae24da36ac6d5126d1bae16c86f080ff01fc49b42cb859624da1aac355126d022616c808886df0b641b742d785b20b5a17fc2ff126d0bee17d893685fb0bf449b4085810a24da041c083126d01f603e89368dd31ba449b46e78dd624da17cc2f9126d0c0618089368da31b4449b46e38dc624da370c6e1126d1b763738936849b093449b4247848e24da129c253126d0d5e1ab893686b30d6449b435b86b624da365c7b521211b1e0218ce08bc31784482469d90f6449a325c6c50a2e3cfa0fec37703f917860728ffe8bb317c445544898912296a27bc375071637c41c6822b01c23dbc7fc82d489b325b449b44bd876e02540f48f84858f0b1c49b44af85660ad4031868086630c3c1888a36865306ac76942f78c8e283a149c26106622cca146c2f7126d059e37e803c82c31f1c67f40c982060a242d783ed119623242a4885f019104165e0809f014a0a52066cb2b080101361ba84bd044e0e2a01ec03d009a135c26c407782c203340b1404d825a013432581670caa098403b829506660cf4082828c80ef059c096803d0252098432a87a500ee18ac2ec873f086e29744278ef280ef059c19e8959007a04b40ff804d0c96059c19e8333051a0c841308655080220bc41489ad09ee3bf426d8076851b263c4c4895b1f021e64107c7d1105e1fca026c167025a00f409482610caa1e941948ea10c5627e43b981a7041e12bc825886b009a108408580c10525013619482610caa1e944fc81a70bb218ac01e8129025a12bc195885710920a3402689a113a512be2ec87390e7e1ae421b84af109e29722ecc33f1ef10a4e21b873f051a274a107c03d0caa0984094816706521e944fc81a71d421dcc14a904b10d6083c32a826102ce0a54082c32b065227e40d3833f10820a4c0828f0082cf10bc0b3803d09b304a413087a51d42178c25ec3750716275411b888288f312ec33c876282cf260475085db08f2059c4be4479825a098432a87a5104a3bf4750862b0ed6136c402898482cf1e9432a82611b2e04b401e8b91126e1b744b48a4b097619e422f81670ec50f9e83b86490a6d0cee1e4878116ad0cc611c89a1134504b6130865513f204b427f8ea10ee61e9401e81290a1218ac21188a910da083a194c655138904b613086550f4a27e4750862b138a069c2f1812d07a20ca4672810509b60cc419e833b07ce215c74c4331998e0a5441e8e0d10810ca632a89c5025a3a842f1877304c227e43d2862b007a04a41e883d5034e098432a87a506520cc442e886b041d0ca63d2907b198e0ca41c6837d10790cc669b80a3008e0a24453842285133e8c2d6420f821603044ea416780723aa2096c88f1d4217842f1876b0ee617641308655138a192c3d2803d025227541c5837d13423c0441d8867021633946f687a513aa0df4433810b013a0e2c11189f1126e04b40b3820f1352284c4b1420f930629a47c7895682cf26b44b38a69135504b63d2812d060e0a22097c6a50dce1cec39c412d9afa0a5439c873f014611e452e86cb1182212a07fc41302cd00f647e820f007a143444782610caa1e9422c89f91d4218ac4e280f901fe17642f1841f097a0c1c44d84230862012432b8331044604bc26c8f5d025a3b042038c0f0c32147c3bf879909ea263a096c30701fe04b474186c6841f098432a810313f100f647e869d041e223c2fa82610caa1e9422c89f91d4218ac4e2876b0bc600f42878423114644bc41d403d8caa098425e830701fe1ec421188a3115220ec423803d134234323d8c30701fe098432a83310f6204b436383e7160d1ec602480a501522c1c22289a1108a22843d846c7811e344a107c2610caa1b1c4fc8ea1138a40ec43080ff0ed6178c2f0850f009240dc32b812d02820cac0f0820f004211142508735142a151c3f0469d8d3a136632a88fd04c240ec3d2886108b227e481b865701fe0cac26c48618caa098481d87a508b23a8431589f90bc612f421180ff0656218234ec98311fa223c3cc869d113e2a3c6b58e091f6d227e44788fd04c2195414389730d0a) (ReplayFast.packedGroup 6 0x1e4c62186a303e206f43c48c45130a34e44cf881f0da61b5c4c08b270c8a257a4cfcf4b05a631144c281f30f12310c69c878f0f261a8c0f8899e98c709344fc499f8d4a11bc41b86d11dfe318c467899e98c743644be4c459e960b4c3c7879318861a8c23781f10252311477f8c59828e2562622cc4512b2051c4c1898117721b52622c6d30dae1b3c0a3895f0c8a258a621cf4b03e21c744c2837f1296346c4ac4c3f8e3a30524b0c91f158624aa206c40d07a60fc46f790dd12c130ee0e68a1488a337043628a9a81ff115c22f80ff1cf105760ae845102b12ea6556913a873712ec5d4419b83360e6a206c48307d62c440df840c9847445c4c24c19813a249a607c6df1e79006628a80630cfe38943dc8429003243ba605cff1012d2af60338329157a367a5fecc5107892fde1aa840490b7175c77885d4800b0dd41c7850d0396050400a8ceb01f63ba4651822f1c6620ec00288cb10b6212c14484ad009d2fd60ea8e1502812d16113825913a633e45a243cb91c6210438583ca901315544044bf3882a2cea5b8c7b916e12fc61ba838b1ad23d0448c4bed81ca2c445038cd3060e0f8a4cbc2231bb1247649a84d71496018c48e899697d3039448842c589b244ac16e427984f20b145fe48ab91563b3a173c33304620b9a5f3c1f912212f9632386591f912f7e32186470cb2260426087130ec12f761988739060a0c1c51b4b5f96be27243a04bd99062080445949518f6a25425ebc67f205d2f4e2038c850c0d1c86828872105a90f0e1e18a0e97a333cc82d4add95361f044038b650a463f9a150c85f06fe1f5c3db87b111c20f247e582a101aa2b72442c6550f42275459b826110de3bf41e88227046e22146858b34979308244e74175894e14242224171870e0f1c1e482c702ea05c404b88a314da01f41804bb98c9a2ece19b847680270cbc009487190e223a44204013a0a6004a5d5c6a51f99004e1188c9b13e22c8414b801306f204cc4314ba78c7e2c525c5c66508ed093e1aa824e96e323c4088800c96db07fc1d2444b92de0ecc2258aee96d7316c6328bc0969f207440b8c950e46444c4104b2b86b23b82591c7b722212c6e4188484959b19f45668c710aca297c5d84a838cf62cba53fcd0f0d91239e1d983ff1fa60d2c1fe428b8c8e1e8437e8c1f0946083412f8dfb15060cfc14586a70d6a36446c58a14858340ec59a408f80ce143465a8a7f146a15c4106831104ca0b94047883b1126239c16082630e0d29fe4568c2f00ce143465a88d314fe0992586c78118752be623784d51a41298e1d2837f21b5192e51a85711d1114761248271056d145e2eb85d30b06147216ac2d51c06145c3258dec93fb12e44fe49a7955a407249dc07f05f9244e16382f892134144484490f90be323a484d05911052226118863f0462068c5318400910f0dd44a548839d863c1479f486b820e420a038c9a700e1204686783fe8e1305bc7ea820713220032302c253001917c62388b630b1e3c6a271cbd5102a205c23887170b26025a21ac4e3057500d60488af91fe200d474b440b8c8e176c2ff87e90fc611f479f40a5847208bc12185db0c8e019c1bc8c2f10762224471887f08160fa41f58e41014a38c2205d0d3072b11d431340c380ce191c73385db21b22cdc50e83910716448c1bb80c3185e23e441d88e310c6283c6d5850f1afe36ec30286271b4a10d46b983eb027e362c6859046868b20940338e67068a2cdc5528a1d07220e2c1ca86bf22460ddc061886b1c9d0d1686c86470bb620942f887890f061edc890870906b20d143da842f07ca088c1178883102212e42058f3d1031102e32390d90bb620942f88e67068a1e243c187b722421c241ac822f07ca1ed42178223110620443a388f90f0a102a408c7b50f6e20947338647110e2424408871703d623e42e9840b121b155c88d4909904a2422443c825110e242640c875f0b0a1b8e3718470910f1ed43db88251cce191c408871711f2102c0f3851d0ba9220e03384bb145e19fc1dd876119ba0ad2435c5db0c8e140c2108d7f1f3e2f9c26e440b921e244c48685db0c8e019c1ba840b20891e161e4886b078e05a44414709923e23e459b890904463c4c1e4847102d21b8c4308856868b436403386471cce1ed421787b70f061e242ed88250be20fa41f58e41068a1c247ab8c97047224ec3528dcf0716101c4868f13151611c42a084b9010a126a384c86f123d0d1605287b700ce1ff43958287068a272c44381c3033622f4562870911ee0e546bf8a2f129117c63e9870f0da22acc3af84c117aa1e1435182c92206025a166c5f1059a1a8a585c67b1e31299e3cc86e50ab6293a49bc7cd14cd0336066893685430a8449b41b5836a24da2bcc579126d093e12789368bbf177c49b42d99e9a24da10ac215126d00ae16c802a822b0b6408a460b85b2182a137c26f126d2b5e56b893685bb0b7449b491b923624da57fd04f126d2bd6887893685df0bbc49b47ff8ffe24da576cc75126d2b6673d89369567441449b4a87950e24da185c2d906150db616c836c955340c449b4aa1a1d224da54ecc23126d2a4e16c8e9494db29b449b42e985d224da12ac2d904a92a167b489368c2b185449b4a7397ae24da534cb6b126d299e7758936869b0d3449b4a63a04224da530cc45126d29767c889369457)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c18b8619007a0fec1db892a85b30e14013886706fe01ac0c2895911d61bdc4a582130e1a11a4096892483e70e143c78789102e2074433871d12b211bc236882911da158c78841858046009c3c78789025206140f982ff0aae1574238836b028e26147f08817103a209437b82d886d7061417f85570aba11c41bf802703e61e04011878f0f1205e4094836b130a3f8440b881d104a1bdc4c083370c9a0fc44d784cd0e7e06744aa8f41130d0dae3f685f904a22c2a17fc37f004e07cc3c08795004601ac07787890f2604a461c8197010200b4017847105fe18643668697182a1fb44c242ff8f2a30e40cb808108e21e3c3c48147130a3f8460a86f70e1e0b664d88d7b130107ce3c0818500d603bc3c78129205a345c2af8adf08e2329c4d2418580d6061481680ef1a2e11c41f2812903e626140a3912b0c9107ce0358185205a03bc68b847107ca008c01383850f1e1e243c0837303e63f8440e881f0dee219c34b871d078a1fe40b4818b012e01444c083370c9a1cfc24e80bd06d6129c1c5822309ca31c44b4418587ca008c013878f0f1206144c28817103a20dc3a587450f020dcc3c989ed0716088c309897c830b1adc4c14023804e008c1b984e48047009c17f82d90f021e4c0118981066e260c7298477124a19941a3896880470dfc16c83e509ce252c03580ef070e1e043c980230f1e1e4c0cb818f0a5a0f0477f8185082e402c23841858f021e4c5cf86188047008c016802f030a185c33d83b889cf0bfc1bf82d9004e01ac3c0879309cd1fb64c083370dd728444a544e7930a139c2e2c9830b6b3a944c044e781de04a40a385f904a219ec02b81ef1616185c238802f20110bfe16c83e500d603bc1c3837f0f1e1e043c98129205a345c23882ff030a0ee427386cf0fe6207c4c281470cf62dba273c2d901de01ac8168d1708e204a427389850b6a329c0a345b5930a0f942af883508a6051a273c0ef00d640b468b84710f1e1e4c0f9880f09ce065c0c787ed07821a8a273c0ef00d6009c8168d1708e20dcc016802f030213964f6897c85ff01ac81680ef1a2e11c40288023032e063c48a855f1a3e0bfc04b44699062269a1b8cd9b12610d762348f250e0a1dac249880a85b3009c1bf838701de01ac4ac82d9063f252c174cb9112490b661db8057030907ce3c78781179e1fca0c2c16302b2139c6ef402780fe03bc48a806b031e0f040c6837f004e24e436b8a410f022d5c3c787930d461bdc0cb855f0a660b6441a8a61124a00f44a5402780fe03bc48a806b031e0f041bf831f012e07cc0138253032e0d74013807f030a256417480cd0b8a02f20c2c5330ac606144ac435d812e01fc0778197031e14cc0c682d90f1e1e2409483e5028e26141dc8bad02b231442738513106e205a18fc1f304a601fc077806b032e063c29983c1122a0b643c78789063e24e4238855d12ae061418b84e5025231644c2431f80d603bc03f818f07820d7436b831e86bb1e3c3c983710d450c7e077807f00d6065c0c782ff130a150418cc6a51572260a17fc46d078214cc3c787890f261c7469c83190d461fb42b141f380fe03bc0358197031e14cc1e0878905fe2a74352849508e2213c36a81f30ac615040948319130a051c55c8964863330fc2da8d3883e701fc077806b032e063c29983c105fe1254238884f153a24540c6837f012e01441dc815902c631442b18512831b29b4126828c80d73d2c0c688ef03e601ac1bf81f112b20b4e4a5835d130507be0408a4280d70b4c49c802b0f020b4c3c78939037a01ac7138fd080d71e043c782d313821fe43528939031a03bc3c9847102de0654035802d03de295c4c08337194a0f120f7c7810f1e0b4c4e087f9127207bc0f1831f12be1baa0c6c2d3031a24e418c81ef03c606f4445831f12be27fa49cc78f0f0224e44a2847092bf1e3c3c4881f200d222e18c818d05a606f43c78781117226242388559111627fa18cc1f112b106360f8895903c60dcc0c683190e12253e03f89a08e1327c449245f9929624941ea8c68863306341698f4b037a26042fc89ff00fe0b1c129899105fe05bc18c45f98a82260c5c082c72135139641b881486331ba4238418d9e9606f418f818d13fe0b1c84d870903e207cc7a581e3063e06340de89ff05a611c404082c70f1e20dc272831906e30c5c17e418d863e078c0f98f4b037a0dfc3c48717182a17e40c6852d06e117e618f837f03e606f44a785f90e11253e7a581e303e60b4c0de837f08e202041b8c5f9058e0b6218fc12913490b4e7a581f303e206f4621899f063e0b4c1b8895906fe29742fcc3f107d60cbc19a891f189a24c21b8c7890f2609d433a863885a70c7c4cf8f4b05a61e3c3c98c430d461e242fc8275141a0dc4477c07f18c517e60f8831f1e960b4c3c7879318861a8c0de84e50daa27fc4ac44e58d4a0dc403f837f09ca17e44af899d199a24aa2fccba3130224c449086591a5a2b841f885f9064223ba272c95312aa253c51c891e863f3d2c169878f0f26310c35181f1037a1b4c36b86cf09ca0dac18f825712c527fe7d983f092c73f444b1895f124227fc32c906889cb3d2c169878f0f26310c35186cf0dae1b4c4cf81f101de1e240948057130209d454f86410c7213944c281471cc2257a272cc15181a139427682af02bd267e7a582d30f1e) (ReplayFast.packedGroup 6 0xd4625f85728593156448842b9810a357a154c7c11a650a9e0178974853f1eec21481110dea1dfc2678eff1f89054e4c283e502a509fe0b7891084d70ec45cc42118fa61c643654203858e080452c41f78efe1de4283850f0a1a13ec1018985160207dc2c4842d09dd080e32687a10f82302454d8cb116f61ae429181ab1d6107de3bf87790c9a1e8428684fb0b1213bc20f81f70d761f8c3b586250dee30520fbc4fb0efe1de4286858909de107c279864d0f42080c2a081f7071a27543b9894b1dde18920fbc77b0f0213ec09480e5122207dc5438a0b0791080e6de90510fca2dd43f48a8b0ed61f1407386b907162f2431441398a1a22bc45681c901ca375c1c68139002a30ba0c3c415042105fe00581231b41022616486a280a3039464d8924805f014454785550fee061c0449133005d02260bf88fd011224440fcc0e5035327544a5418b92f2040c4a541878d4a01445478555005e226c6b5818b12f902260bf8051151e155401781f90fee022425d85d30a7206440c3819281132a3c0288555005e07e40bf889b08d6145c260816f011105fe54780510aaa00bc44d8d6b02fe08fc85b87f70d4a09aa0bfc0510aaa00bc44d87cf151e35ac3ee90b70fea12644958b91200902260c982b9011101162108b2d0cbe0a7c0d480fd008900be0bf8a8f00a215546b5802f130a25640c2c14712960f545888dff122225e42c18cde82ff2a3c02885551ad600bc4c2817f09f625640a3837f17fe3c54488417f82fe1b8413f417f830a080c0178985151e01442aa8d6b04fe1a9415384bb0b9a05fc488895912f2141c5ff417f80a2161c0178a8f0aaa35ac4be820302fe0a9c25d885b03ce398c3218647207909fe54780510aaa1fda101c0510b06133c3de820311fa045c28984f2840701442aa802f151e35ac10189bd055201442aa85830f9e133c3de8a8f0ba2173427781e7097610b438a827f0fee1fd43a883158efa18e2101c12900a215542c187cf099e14fc54783150ba206bc1014315805e261454780510aaa35ac28882a90dc20d72154c511130a0a9c352835c840717448798202854f25f411f902912d105fe54780510aaa26f454780510aaa35ac4be817f0fee1a943aa85d30b0e2aec0c5cc4f1cc506160178985151e01442aa8d6b18b105fe0178985151e01442aa8d6b18b22a3c02885550f9e1fd43bf87790efa35ac4be87f70ea61d2437086a5037a0c840bf85830a7e2b3c1a88315124a276c31c417f92fa0fc44ad8e630c8e198431c892104ae09dc755894a80a300bc4c2818b151e01446b587990db2157c29b891112b22654492867b030a2c2c0bf847904460a9c12482a9001a0d446ec88fd149607ac03b4051805e26140c58a8f00a21b3c4be87f70abe24441af80510d9e2a3c3e687f30f0229ca1afd10d12b10d764ac81471a022ffc18bcfb70fed0bfe25c84708317062c02842d997260e2a0c5ca8f0d9e1fdc16c8a8f0316244432482ff062e23f424c834fa24225f218bd09303450bfe4928a8f0d9e1fdc1b182d9880208042e3871083e707fc56a418b951e157c79441858d9e11b42f487990f5d02c62ee86af0c0102061908e0080a33c3c5478080805f01440588c0f031600bc54781851065062e028853681632a3c3fb818b151e00bc0588201158e01441af418b80a214dc01784c10f962a3c83781850ef2163477c40b186a62f82017c7cb151e02c40c5855b14ce2d5481581f3005e3a3c0d985890dee1c4c0f58097085e25f416c8929077e2494429912085b325f44b485db1f7a35fc4bc41f383e61f2c547890b20dd07ce36f818b8162014454784710b0a15540c285cc81630144058858518e62a3c05885b10fed02c654780b10b7e06163e5881710321de43a38a4e816301443e58a8f102e20643c387170162025c0c285c3035e2d5429f8470830b2a3c028818481632a3c02880b1030b174c563835e81631f2c547881710321c5c3db87792196170c0f381eb016e02c46718a4f122223f43708743077610d48498960825b39d44ea40818a6e1fda035cac312f901463e58a8f00d61c3c028406b951e1b3c3e587f30f322a3c38786cf00d61d7c2c68abb217e25f4890892480d71b3c3e58a8f0b6641bc3bc881480a31b3c5c6402f951e156c5aa881480570c4c16b4027870a0e1c0068023804e06140158022805b0edc1a783fa80470e14013878f0f12008c017881d10ce1bdc077806b005a02042a082ff030a0dfc4ac9097105223ac1e2898102de062c238848b00a20fd41db8e5f012e1c7c5c08955025a24c2028c18501de01ac011802d0f1200bc3c78959212e26041c28027103a219c47582ff10520dfc37b879307f60c8451690a9062e18744768051175a05645fe84e90a2a18f432181638e7e13341b5402f80d60bfc0c2895903e600bc0b141a1834204b41ae8803176902063ca8c39032e020423841f3876e058e01383730e1100be0778057094a05640b185c120fd00b601686a501de009c011818503e6261454d8982805b0b64077806b004e1e3c3c083730f261a8c1e0818f005a00bc30c84e486d7129c4ba42ff86fe009c0c2806b12b20ffc1db831e85b30dfc4a5898305b20dcc0138023030a03bc0f98959130a27b417f8541107e260217fc697070a009c43386f700d603bc3c087931e22065c476802d005e)) (q (ReplayFast.packedGroup 6 0x15d447f87f712f21b9c66f8470828300bc37081d70a1a39743fb413d80e6051c4c183e51526339c01740738642043449289830fa21ff41f2879902662a4c01786d90cf601cc60e8f490ec61d6c245856508de14cc09e824904a2219c52f83ce827b1e643e88a57219a1e4c39483ce82671ff426c86910a56268c8958536823b260c08e813312fa051c32c898119ae00ba099c7fd13061f4408689250f3204cc36c86d30dca11c408e89810c9a19944b485e7068e297c37581358bce17943dd87250a760c6c1e7413393061e6408e8643021a24943e88133005e26043268665159226ac5608e2b12d2088c50f8387166e252c20b85e50f76135c4338c2102120f32099c9830fa21ff41f2912b0fe504764c187fd07ca0474099897d026a44ac8388982826b1a9436c8741130104ce08e85f519ae051a08ec10d124a260c3e8802f13021d0439f86a50dee1bf4099897d17f229a409885370ff21df43c087791eb60b1c1f483d51296381413b86a1153e18e4776811d001a0ab41578079060104ce086892513061e6456485e5044643fa098c2cf15e104363fe810d028e04a44be828713060f941df8239132a244409887810ef204cc89581d71642081c09a8321067a26044de86e10ab215844bf88a71276003209ac7fd02a60a446bc8257026904ce3fe81531cd208e40178981067a35bc5a58dc919e2010c12b8e0b0d6a04d41f78133071e1dcc1bb8e4f0c0504d61ea83a7129504c608687fd02a62654488897d0472051c4c187d107ca30744c0833d17f235bc5a58cf113a2010c8958fb71756382a086c7fd02a6260c1f289951222004c16240c3904a1f5c23c8b2310c102964128984814312745d0404580ce2424022850f1a020294359898101421ab435f905120b20e441c58a0f1516238c79f88ad026a191c061852307e22014190839b1309029648480450a1e029486f8980814b02943f187bf0f8231844c240c39b0e1c1a052c7e30ede0e3407090590815028611c892500ce17ec82885f70d5a1afc35280451a0212ec395822f048608e411f850706b219fc595875d104a1bdc4c287c10d2a43dc4038b7b100a0f6461985230c4e32e2022c045071a04345f440459cce39543b7877306ee0dd45458ad30fc6260435286bf014a0e4407288af0a42148c022898501862094098404580ce0e4407387e315a61a545b2880507b2372c03386950722039c82890591ba6238c679823307e2191c0508a0f027e011455140a58ede1f8c54583771cce3954828823904860e2482c887b0a42148c05289850d2a2d945e88c98814b1dbc3f186a515a626041ba8e671caa1ff441280a502631ecc3898bd515660bfc3af410d80ce399c72a905102f20e2c6ae81310f7e1dac3e087c5130a3c343f488af08fa17fc696865f0c8e2f944c08ab30e0220941cd8bdf021a2a1c4a441319cce1f943f186bf0bee2c0c457410d86ea2e8c1c680e118960e2c111810d020604ac49383f107d64164183884116921f5c04c898111923184412834509c5043656283d106ea0e2c1178c4b071a038407390591ba633cc53c813e809f1f146f88def12221f942a087e30d76043406f8131009e0c0c0f387fe82631f1403387e5021a039c2928d0907d20fac19681c319e6374c6eb8c2f1a0504366f887c500ce2b4c4be8131026e1f8c35d90510fca148c2928d09071a0e444ea877306ee20e400a8021028204f40e1836907d20cb4399872f0e6a33cc086844511021374133862719050da603387c515a625f409883910fc61aec8288df1026e0e341bb8839002a04f407c877306e6275423b804f1b0e0c347d386a11295013e6f887c500ce2b4c4be8131026e1f8c35d87e50a4614946848463009e0e444ea8cd307c60da4402404fa0a2019c68480e7090a1dcc1bb83751ae62d844248899081e374c42281c3034e362c45483f109be013c399872f0e6a10e46ba448580ce1ddc1c5820b107111de6f88925026f342419e8667199233347f988b719e6361c1868e2f1de504c6098833d0cce0fc40e981c3026e0a5c14a8cc920a23c040fbc30d108104c668085070f8a14843f186a50d7624944bc867d0a56186c208847113ca07dc20b842902620f54629898488d316244c24417924a25e44a584291dbd0fd653689ba87cf0d8c41881f287831e3c59e411581ca0454488429b85361d621ddd0d5118a29221dccfd51221065e0cb891086d71f4441681a30dc21a1c15c8781147a025c5378400857312fc7eb41dd84a6185a0a9c15312b2190c4c2866b0caa199c59f81dd05710d7641783e6857325a44c084bb1062428c15c8911121a0ae4488802f13061f0441884bb0fd6179c14385d7090a174c27d85110ada25e48398889077a1eec1c5877519390ae601789830f8220c425d87eb0bce0ae42eb84850ba613ec2888e750ada25e44ea838d12961dd43dd8c9c857300bc7dd41dd967e199c32181dd13062cbc4c0421d931e02744aa41dd967e199c33086550cd6190c4c285e7050e25a44c082b906ba252c04e89790f7210a4572898b1e1608740ee8e6b078d0d7668c8d490dee0aa44bc42b993022614143835d129639cc488836b05720dfc7a883671a950ae6739891111fa40044c0863f1be22dec54d85410a923444344847108220ae21b5c9851ce60d7e618891086bb0e4c04e8e1b12f1) (ReplayFast.packedGroup 6 0x2bda0a0c3b5001a2a5c02b824d00fe09bc01b85c91e960d5c46c8c2508aa1a0208ec1190bb6191c0b28911040e003454b8057049a01fc48a80371b460fd208cc11d1302050408c894a828301cc14e411d8c8e01cc4c2811d21c2252a08ecb9f00e626143eb8fd5122223e44c186e102e1006602288fd12fa01cc4c2810d1296006405f8119023a260200cc04511fa25f40398985021a252c00c898106b219d480a811d001a015c12689d5056e030447a4019808a23f44be8073130a04344a5801902ca29a4488800d152e01fc02b824d122a00dc1fa8491083104760398985149a260c59b8e331106364a08cc073130a05941dc410d8f660ed413b89ef1bc2024402e88db1442003200cc073130a018c33b801912960ed413b89ef06ae0aea00cc019130201cc4c28165122229a454b8fd5001a01fc1268c63122a26647a5818d031e05bc45340198f4a10c4039898507ca0d641cd8375149a00644c1897909fe0e346f88b371cce220c7828243045e273c45284251fd901164be8073130a01144c187cb021a00bc40f86e103ae143456c87790fee15042d4856d102d04364c18981021a01cc4c288210f96304c5808119122238247598bec823320843e5855f15be050447f8781191d04364c1898103ae0fac03989850cb214340eb87cb11c20464086832d21920c341888b171296372439c891113f624943528fd507ea003208cc073130a1f2c47081d703320f4c0d58cd3129616a406f80e506fe30a43d8854112220f244878f15012e1ffc7ea8085001a02dc177410d80e6342482883e316922cda039c073021a051c022c04512f90436039811d02323a940864119823a32b4039410d80e6043408c89250a561ff408e872b0f820f544a581850cc617940a9891117fe141c20b8d0082a70dfc42f890f1eca054a0c2c37f169a075c48883f1121e0c840a9c6e910ad04760a98073021a046449287c1130204744f08b4d19ce0f54488863f0a560d6409e894a82a71a54039411d80e617d468d8153023a06143e0879f15ba1f920c2c98100e6043408c89251a36252c0a9811d06b214ac31f83d9027a272c5038910823b043408e88e919310476086811d07d5054e4c0894b00e6043408c892502a624440c2863f0a560d6409e4185955e04320a9c073021a074c04c8119124a1ff40bc8bff0a0e340420b84bb1fc619ec31f852b06b21f9c3ae88d505f60b3c394413d86fe215c487411d9622070c43841198d2a342c7f98cf319320faa086c8fd023204344c087fd02a624940398d1b129624d41da84d7095207ec2178063145e1adc39d41198232346c4a5411991fa04344c085f500e61f043cf87e30d2a1a943f28541023a046456e837f07b204cc4888995124a272c2bc809914c904ce1bf820710be2a5c78a8971089e11c208cc3210f3e01cc3e087e30fca12043528695021a260419786b1066a249449a83b50cf62f1480b8e9f16ca201400684510dee043c6f78df10d2628cc4888a7d0231047603983e907b20fc43e087e30fca120434a88fd023a1ac40998def187504ce03987c10fc623f408e86b107e21f94240810d130204cc09e8df10a4a300449289351ae22c14603842f02f728bc4b4413d8f821f940ec8ffa8267168432e411d80e60fc40de87c10fca150408e80730f3e0fa41f887c10fca1a543f18393021a17d44ca8def02f638dc4928fe70ee60ddc44083951ae1043603987c10fc6346c34a86bb12961f942a0810d07d20fc41ec81bd1d26047657f8910821b01cc35c86a90f821e7c19e83410e5e24944028bc5126901ce1f28983021a2494039802f13020474549813311fa1bac49a8d710c9a0862099c11d130601cc0178981026604d6730897c826704cc1ea894b023a260c039802f07ca2a4c4c0810d124a1f443fe8799026a193437e83f103923edc5a38738826b1e641bf87d10f761a8476f8c2109d6036457c813509a904ce08e898300e600bc55f411d827a24444c18073021a24943e883e5023a25f47c1852b026614dc1ab89f711aa2aa208ec98300e600bc4c0811d0bea051c0e480e507e202a4124413d930601cc08689250abe0b74123813d010a29544fc8a6d03ce17ca09ec983027a3c544538f5a827b01cc4c1802f13021f442af8185040e1e041bf8387128a1fe44a5800d0dae0f5403f847107de06f461e407393061f443fe83e500e644ac229814719ce27443c0898300e60f943fe912b08a6051c4be811d021a1f4409e41418dce3b3209ecce70a1a075c1f583f112ee41447d783d707aa02a407383c7139632646b98dd3185e0afc5a48f2680e7244409e814700e62c5a09ecd771221047608e813d02820474039814712fa260c3fe83e522562a441a08185122203941244185930604344928073028e25f40c28247064208cc1a08a5508e228ec06f82499f9e41448944247828e1f441118247049a00341c38dd9122205b41e682c705da079c0c942338fa21b5c16787f90f023d6a0c2c073028e0c840c289828283047403981470642260c09e82330282061629b8fb7132e268a0a0c233023a01cc0a3897d130604f40a089810cb2043449287d10ffa3cd43fb877d0f021de435286d715321b9c39b84710dfa061413b8639153e19dc2c18cdf1a022ffc4884233823a01cc0a38983027a075c2868bff0b5e16b448885410ada))) (q (q (ReplayFast.packedGroup 6 0xdfc169411d8e261ecc60a40af80e6261400c8071013e260469180230cde047455a409f804600640398985015e249419e86670286051411889f115de26bc5908b91052e0ddc0ce830d013e390a0a2ca13195629842384143815e249400c80230cde179c0a1837314be27c420a81dc828701cc4c287b30032179c08c89dd015e2494333833d004619bc29a853b016e1bdc39c86a519ee296c50f8217079d02de3d9881c815f0064011866f0232179c03989850f660d1c05b814308e202bc764800d09a6188a0a1c019004619bc0a1852b13c9050e01180190bce0d1c3378073130a1ecc38c8ec9001a02fc2f2894b023a3b545f88820823b008c00c85e7068e19bc03989850f661c64764800d0bca2e1c18582d311fa07ac5258063070e17b406c80d302b502de00c80230cde01cc4c290ed19561044374848d061623f4031846107460b4c52540af80e626143d98019023a35b438c80230bce0d1c3378b870e5604641f2846b14be1e5c29a84d30a5e39c40068ac90c2e29a4224844d088e1bc428e836f015e02dc61e85cf164a244208ec073130a1c6401180190bce0d1c08c87b30c6a09c4006811d13ba11c208ec66f0bce32ac208848d1c3e185a038c019004619bc08c85e700e626143d984d715ca10a460d8fa104ae314c37b8071124a0d1c478800d1cda0e1c3cb4071867a199c88e40379b1a0032011c96900e201cc4c280190232054c4c08023124a00dc4b4807100e6261400c811902a6260401189250286260c08e842b0b120cf433287b31df62444103881d1faa1bdc317800d0e72094c3528144828700640398985104200dc26c411d804624940398985003204640388153130225a401b811d1306208436e8b56823b01c40398985003204640a989810046249409b807100e6261400c811902a62604011892511fa3bec4888027004624944b48073130a006408c807102a62604332833d199a33240ce811d0bce1ecc084c79702120f2208ec8fd023201cc4c287b3055616244a5881d1e82410c37b8f98806f0cf4332823107e235bc6008c6905223acc0df8b1d03ed008e4b483e500e6261400c811900e2054c4c086650bce1ecc3388023085618dc37b811d152600dc39c882114ce360a08ec96900e6261400c811900e2054c4c08665004610ac08e894b0ce2179c3d9852b13562a1456489ad13061a943038521208636f43f484a1115d008e0398985003219c42f38b8700e2050c47e81eb023a252c4b4811902a62604332851302ca260c01b852b208626b462b8911004633d20b2c82114ce2024108847082a72de4380842a828701c400c8073130a050c4c0827b0616259a0a1c9690a1e00643388073130a1ecc332814312d204744a580190ce201c42f384a10956054c29589ab159226b44c186a50a4236f482188af0fd1054e4a5837503520e2c7a08c4b01ce381a08ec0190ce201c44b485e700e626141f28ab10bca09dc76f89810dee1c642158665023a2a4c01b87391042299c35285f0823b19c42f3852b150a2b2462b80290d4a341c15b407192d2142403989850f66006408e89250ce201c44c084a70cca050e64383370a562a145e98ac880e3006408e89250bce01cc4c28fab12ce2ac412b894b00e20cd40a18983189a28da0a1c81f043d01c60398985162e244487a8983090601c41f8411d92d200642f38073130a050c08e815316f219b45ac842b16c6260c352863f0d9a1fa41978b1708e215047dc891082a725a43358981067a054c009cb170025054e1f289690a12050c4c08153106e0cf4253811d023201cc4c287b300322c5c48882df0ca211c42a085a70ada3f820a9c11900e6051e4c287b31029050e03989850dee1c4c5be8980823b11cc335811900e626143d98143028e047440a41478cd6142400c85e700e626143d985f504ae3eac3208981083e129c5be8b89035a0c3c3458899117a1c2a0a1c01906420cf419789810c7e19b4244875c823b046400c85e707ca0a44111811d106e1b9430c848f0462194208ec6db1629046603980458fae261200dc1431faa081c0064019803225f402289810232313c00d811d1cca260a08ec073149a261208cc119129601ac00c4119803201144c0897d00e6261400d8ab104ee1df43c9901f076a23f411f830b1bb23074488401b92fa006400d8045130200644be802f21b2260a02bc4d70a0e13fc281842f02f623f2022c135003100de5d98982803325f40228019124a00dc4c081191222015c492833d11fa01cc4c287cb1faa081c013800d152e3c5403f81411e96345c08e4141858e0f1a08ec8a708e230a4550884f144e252a08cc019124a00dc4c0897d067a01cc11c8b3707e207340df865b07c60c346e440579472260a01bc019124a313c4be8037122201cc4c282391b9e260c58e8a0f005e207c3708509162e07444ef89170fed00de00c892512fa0114039898502f23f54103800d0472003c1d58390803325f402288fd00e6261400c86470bb6046408e898106b205044a58147040e003454b8057049a01fc4dd8da3006d051e0398985122223e44c18b37005e207c370868704461fdc3bc83010a62125c2b2414186b2176c1da8935028e003402b824d05662b5c12b8e7d12d104764be804511fa006408c8073130a1cac08e894b028e05043958073044a26120a3c7b7076a) (ReplayFast.packedGroup 6 0x19540098014803701cc4c287b7002200641bf801b11fa43845328b05076a24d421790d51ebe2bdc12b80f9001a0a8c1a489688037004400d8981050e005400c8073130a013c030807d130636f4316407d8a560dfc3eb87b70f321b740b8878507921ec450c8b4e80c3006c4c08f7b0029013e6fa801480370dfc00a8073130a006c19083651e76335c47e401b809e006433d8073130a0dfc3eb801500361b6c03088fd0106260c03e8c270a561e1448840838db6207c5bf8fc080c319ec87083b5029a3a7c006404f80e626141bf87d70f6e005400c846f0bd21b3438786a317aa305c167881f00fa23f45328b050122166200dc0190cf601cc4c2801508e2006c40f898300c2013c03e88fd076a053474f88de80fb01cc185898480c30dfc3eb852b1e262a2448880579cae23f2027c073130a0eec1da830b11f9006e00c867b00e626141bf87d70f6e005485f881712a214c438b856d036e3f04524898300360c2c16b814d11f9006e5028f13093a06244884015803201cc4c287d7002a015c4a587b7003619ec4128bd51646205c55d858513fa11c200dc073130a015c4a5837f0f6e006c4c180150fae004400c8981177214ac04f808308da1ba402782730e463ae460b891b0b1216f42c685b90f0a025c488809900fa02f440d806111fa280c5f6404f8036260c0088bb90032005402b894b013e020c37484731b7a14ac039898521aa3d841da81b501f223f409e804f122239d40e48b75027204ea04fc52b06fe0b2c7ec40838036260c0088dbd17721934039898500ae252c3db8015050e1e8400c808312223d546f79025115a234c4408dd5013e003c00080e9001a11d41c690e10ede1dcc47e87e30c4e124c6d2872f07e1027e43e82870f4217d46178245071a0824105853d0c5224d448e89b68107015c4a5837f121d015e00d8983002a004400c8073130a0e4c02b852b0106260482189d51222037c1038fd5001a01fc4fc8aa903ce24343ff40838a5619ec412863f06b21f9c595834d13fa106c0048029050a0ada02bc01b1306275459b886f00ae103400e822b07a2020a02bc073130a006c4c18011177226044128015061623f43eb87a113aa2cdc00e822b10c6304c4bc842f00ae3fb451789b6803701cc4c287d700320f943cc8821005e006c26c898112962a4c7a089d507e22cdc00e822b21e2020e07188c2802b249400a894b00e300445da8b371dfa27541e983d101823c044808884802b00444928073130a1f5c00c83e50f6e006c4c1801500470efc511401b8f6e1f5c3cc882114ce42fc60988171efa3cf200ac073130a1edc00887d70f42006400a898118d620944bc8bd5102e161423884730db6006c4888def163a239445686b10d1a030c4b4401b80e6261400a89810f6e20945ea87d7102e161423880110caa04a40bc855d02660cbc600401580220dfc03989850fae00645dc8efb1222081c54b80208023027c01180190f32260c0418dbd00e2244400a80110f02046403989850036050447e81e7009e04dc49280af0a8222bc3ff86b920e902be29582070fd21a947ea8c710019027e01180190f32260c0418dbd00e2244400a801100e626147bb8df1003623f466789e119ae2c4c1968db48107006401180150f0204642f38073130a260438986ef217a209405b81b7079101c60388981002a004400c80230f32260c039898520863bec4a584171d66249408688fd0a0e2fb2038c019002a004401180670f32260c08c85f500e626143958b791f42107c85e88250a9a074427f8b6721021f943e18d2f1a21005600c80230f32260c08c8073130a25a400a89810e26054c284807103a227d42b680b680e300644b48073130a046400a898100222de42158713122202dc10385951faa253c006401580e2252c00c80230f32260c0088781023201cc4c280150722037c04f8021840e020c7ea8604802b01cc4c2866500e2252c01180190f32260c6de80110f0204642fa80af071a2dd43b7837706f215043f186b9002a3bec11b869b1222013c4b888fc802b17d44928839021a3b7c00a802111fa107c2878440815f088c06f8083013f244429e8efb021a2492041c2071e2629cc5438fd508e2003437481ef0166215a038c01900461e644c180110f0204640398985166e2754821822301be24441038f13079229cc0a08fd508e205a400680830dd2025c0f780b30601004600c80230f32260c08c8073130a0f94008896900e2249418588fd1ae2252c04f898115262e2a04fc37500ce3eac0a98257071a0df42418d6912322cda038c01112d2006401187991306046403989850cd6394c19789810026054a008c01900461e6403989850f660044492830b11fa01c459d811111e23e22038c01900460044492879900e6261418588fd1ae2252c1ba866f0bce2e1c033898302321ecc1f2897905a607ac5258c6113022a4c0388a0d0dee21ac35d904307e2120c4c3873c80e30dd40338ab718910046218801900461e644c181190bce01cc4c28e53046226047d587130dde095c00882d318c10046389832f0f6640e460b8825036e29241f88de3057e07440eb8011051d008e04f89810032008c33781190bce01cc4c287b300e218fc5d3814514b6092c4ee8a1e80e301cc4c2801900e2027c4c08d230046179c2b587b3015e11c408e85850a6a)) (q (ReplayFast.packedGroup 6 0x24427c811b012e00d449483b70a35046e41687cf0fe61b8423788c50c3d03fe07f849d13ae16ba048c3630236024485c80968123024401a83b70249046e1b1846b172e145485d800702361074605418580561f3c05c882d0ce61fcc31d87f50a6618f43c986e108de17bc38a82d7079901ce1fe84011fa60ef2015c0b90ce620b4039802b000e061410d8471096a1b7c7df82b90fee0c0c38a848f08b6019424c828105361fcc3c587830c790a6e3be87790c79086e3e686cf15d62b2a0c2c0b90ce620b410d86351f7e11c43e686cf0572061210dc073005602e4339882d05c211c43e8882d017212d433986df0ec60d4c15c912c80e702e44168ad10ce600bc3e8829b085201cc1708471096a1b7c1718f430fee0c0c3b187590f02123c0d186f7060e0b643b783751a662532039c673043618d40398fbf08e10a6e3e885ef017219cc416829b0c7618dc10d877900e63d0c238429b817219cc3e885ef105a1c342388f430f021de47ed863c805702e44168673001a0a6c17782e108e212d436f8763034600ac3e8882d1e861e041e3430b9cea0e32183c0b9105a19cc017849911fa42b428d81cb01ca03e4724846085c31f3436782e085df20b417784bf096a11c43e6818485df19cc017882d105611c436f841306061d8c3ac90a90c6a126428d8456853702e44168673005e38942148471096a1b7c171841308b6115c01c805909f6053e5a088fc80df1b0c2a5806f0812121a08cc363053502e6416857712d202e4352814f0dc1030613f83c8817325a4060811908d620b42bb830f01720bbc4be40b9913615040d1802f0a1220b44928303093a130c2d780b9039610141db88fc823325a4060882d0aee319c416830b023225f4599894b06fe2ec43fb4119861620b44be8307113614cc08c430f85921fda185c6e106160c1c4be430b99361b8217fc27f15b50a6e1db81f1080903064b4882d05fe1b3c017846d0e1a0a6c32190c10aee25f4492823907220304183c23907ca04541778768860719d457e42ff92d220b42bb802f08e225f478782e305de226c0d1886d1dc61d8c1638675124a2c2427e88fc85df00bc4168ac3028a252c24c88fc85c709943fb42df8a2a10ba10bc9b505ae085c53d42dd80f6064a169c19305d60f1215fc2bf0d3e0f1a162c50516b90afe0228224848f13d40dc82468577099415042b38dee082a157c16d00190ab60b689c48557021418042a3808a0f22150c2c908e10a76076800c851f399c7328dcf21c627a4117869c837705a40dd427b8da22bd2102c1e1042105e60bc820484f305e42b240f582f203d213bc1790acd021e0bc808682ef05e40bb40f182f203c20c7c18f1221064e0c98910832b0654488419183222442138c55d122109be2ab891083c7078c48841e583ca244203dc07b122101fe03f891081df03bc48841f583ea24420f8c1f1122103b60768910810b021448842658ac224420b5c16b122105a60b489108307060c488416d82da2442124c7fd0b3d091e3fe859a848b1ff42cb42418ffa1c9a119c7fd0e49089640e8984843f204c4c24219902e2612108c8151309082e40c8984841316344c24207905226120fdc719130907de2c9898483df163c4c241eb8b2a26120f3c71f1309078638b898483bb1c4c4c241d9904e26120ebc8231309074e3d9898483a31f544c241cd8fa626120e4c7b51309070e3db8984837f1f2c4c241b596d607820d6ccb504c9063628782e283131e7c6ed4185a0c200ba0bdc3751bd500d61b2803482eb1e9c251416f8f563a320b2c503127d054e3cf8804829b0f6c58f4145802237a20a1c19d086504f636e85de8273199c82a41378f461a32099c7ad1afd04c63d08fa6824f19940ba411d8f4e090208cc7d1067504461d983f8802f005c69d410d8f82201a071c50f160d035e3cc8a5281871f6c4ee40c18fb204c205bc36517ad02ce1258278815f0d8c71f40a98cda428a04fc3591409014e03c805280c31f34030408387663dc203ec7b9022101ce36790c280e300444ac40618da6250a027c12701ae324a026c7f50fe61b5c29b402780ce0132011c585130900864108984803703a407189ce803320bc1ff40158bc63e9a009c09114da01e41268300802301cc4c287d70026252c00a80110032006c01089810c9a3d9c0118799009e22e45c88f7b166e35a47bb892511fa088c11e8841004e3c544268471009617a436981810c26101c33e817512d1013e103898905be22e44bf800c8047004c4a58015002219347b389831ec636f46f88d69161d008600d801312960064039898500e22494010863f06b2081c7ea89bb0019008600c801b0042004c169801480431e6460e401b80220054009894b1222074400d892500322c5c4ef8d6913aa2cdc19083d10a7a038c07482230046008432686531302272c4b4863f0fce026403188d50de627ac17d40239d4e240a010c013129600544888b370446275407480e313be2c5c00881d10036249403989850fae1e8400c85f51072178c13186270dee00844c187990d0e1b7434889810a822b3444b89688043249400a81d10026252c00c8073130a15348218c4d0fd2260405486a50b5615e4601401b976a0f4c1e888508027004400c8073130a0f9400d801305420dfc3eb87b7040e008454b80228027006c492832f0022) (q (ReplayFast.packedGroup 6 0x102c13d433b8cb2081c212832106aa0cde516820904161bdc26642e1919e0f5a159cac312950a3e1ff83fd03da2aaa141c207008a0f5410c878906dd02e60f080b884f7081c0228203078e0f141c38176821f260c038820712fa043c360823f2026260413d820b154a077213dc209155a374432186470689043e0878071040e0a0c4c0827b041607845ec427b80e20a0c4c082071166008c1048207040216ec13d428380e2081c4be828f05061e6c05042838d661964094828305650a3e32c872b040e082444f8425176e1dbc3e28d5d051d09ee0f08af504f61b8a159c207008a0ff410190888507081c159410f93060a0c4be810f20be23ca087c283066e01c4170891f0766043c1e942e188320a0e19b8071040e0e5419d88fd12aa07fc0e183b308060d6c44f834b05c2044e089808305060e0462a4395840e247c47981c3076607fc20b433b866e01c419d839512fa01c4103841d084a10144598904884b2f9c200441d8cc2081c190889f03460824482820b0d66322219dc071040e0cec1d9894a8833417c4be43eb83a607340fd8210872b07fc47e433792fa2e8c49242b38642227c39c82090565043e10381ff0766100c0e183eb06da01141bf8d55066e0e540878176882f0b5c44f82090226435c0504413808a0862207c1cd0e45103637b8224866b0cd40a080968817008c10c44058d661964809822f0486449a1fac3f51b9e08bc1218def1cce273c00d8f2c87f337bc00d43f58a9e38e219bc1c3008a0fbc19b83ce87e31e3408f4135826a26020abc15713010fbe022811a878301144704205808a08121a0c1d90ce60d021d3c3b102920efc10f82008247081c1d88149038607b4100827316a60e9c1e08383014211a409143eb87662ea40898d5487d30ecc89d43e38386081c5f383b108060d8c51682090432082c1ecc78f039a187458c43d786c619d41a243d597ce22d21a2c20706890f4e5f3820707fd0bae0c783c900fe297a03cc07b032e063c13f816d0ac621b403c83d2859707c41fd889f02d20f1416582eb151a063a1e9c2cb00190f4606f8190877f0d541d883fa85a705a416943bb84321004104889e8097012c09343b98fa22b6c1bf90870f620bfc0b4816d11c20b3c1a6889f001a11c403d81f504ca0aac0188196876b1a6434b8c1a87570edc0f8819102d22892155c6e705550bc613f819305e20f121d1c78101810e7e13f8b0c873707dc0664395804602821c4c6f7007a07721bcc16917ce39121b7c04504160f1c10c869f03a50da6022820b042207240db43658c9a1bf4266435983ea0fea1abc16d031d0d361e48169012d0d263d28c10868b07741a0cf3106350cf60fa809686770ff41ff834b04010cde4da83a6866b01141974141808a0502197c169079106ee08981ba865b07fc41885d48637074c04a82d880df127c0374315841228b2183c46904310c0e024812685ef18dc08f842a80f301e424a848b20d60c0205ec2530dd22bb202ac055096e02f2177c36703b2100a170c37f1a950b660ee81d904210b5e1038402857301fc0778196854b2c74420429b82920ec44838f8d19d50a060048db91fde3a7a135cbf316e1087e1bf827317b63b4210dc7731dcd085e11a82f6830b2e444aa41738766020c5d44157805e260a0a7c37304d5052e096894a824b00bc5cd8982823f11a40e4821e8237070c10840ff926200f44aa40b98cfe12ec4188a1a816f029404a8c2308e102860e18218812b07440e68470812320b400581dd03a606fc108403583722bea015c14511f9002e04886e1017200ac3e7846f105a19cc01a800b01421e4c3c083850fea025429983c481430d8c3e7846f105a19cc1e4853302e61fd45b48097016e085c7ad40358f9e20b401a400b81221b8405c882d15a2002c1b982d8812b23144338638812711bc04a82d70c3d002e01587cf001605cc1e4400b81221b8401587cf08de002c46283c6801702e4556800b005619cc3e7882d176201cc3fa87150629002e04886e10172002c214802b0f9e11bc41687bb0932421c6168c2b118a048c7d4409180561f3c41687f70fe614cc3c083c880cb1e4c1e4400b805620b43e7800b006b1de43fa87891761002e01587cf017219cc01a8781053602440058065076e3c2c1e34065801620b4408400b812202e433980350efa18dc14d877f005620b4005836300ca0a941fe4065805e02e4339882d15a200ac23580350efa18dc03287470126146c14d846f0dc223143bf809100160d8c3c087cf08b63a5c00390bb09f214e41e64065806a00ac3c087cf105a2ebc3fb400b8e2a11ac4168ad10ce600bc14083bd0016002420e80a105721fdc032852d08ba116c28d874f21762a02050c7490e8e10147c5845a812302e43398035053600ac3e7846f0122226c46290868127115c73c845e812300d43be882d093223f405c86730c6e1c543bf802b005e150416487ef0a5a072c15c80910a36275c0a780a10b5d02467768a80806b00ac3e780b90ce620b43fa8541059214bc2968185006a024404980ff1502047c1cf8aad07f903fe017882d093223f40e587f50a822b4428d80fe812702e44168673005e0a048548093012a419438a84010ec206f40bc849d02ae052c52389b30b5d02462f78bcc806b0614015882d0f9e1fd4296852f01722b440178eaf04ea) (ReplayFast.packedGroup 6 0x44c038804d02320e7c10180170472404c1cf8980802f04a400b81c3008a0dfc56d833503ea22aa00bc0670a1a0e7c4c086b307ca404c121822f05960fec4a581bd06ea2f74064808b0652005a165c06707ca0c841aa889f0e72247c0cc833106ea032208cc005042225f40898071023228e4002897d00e2044c1088119059607940fa8097059e404c1118129077a27e4163833783060f12165c07105960b3e1d88924859725f4002821100e2044c08c901304461cac09487dd077a0d541e082cb00f60c0414682cf0dda12542468193184a0aba165c11312fa013403883e5000a0f043598659066a0dcc1c38d5d1ba2088c11782cb012e27e417ac07f00190b2e0cc894b00ce14345ee80c8802f34147bf8d9f002e34b2064ce19059607542568e15019204fa165cb35066d04664c081d905ea07940fa809703c20fbc0d181290231085e1fe8217113d0846002811300e201344be836f042208e45c282cb11f90e7e0ec838983460ff2108c39f11f90506022828703b2068c1c4807304221e240a0439f92fa0dbc03883b32241043e11c8661021d0dbe002836f07370fd44be436f822601c447e81f106832284492411983b2046452c878903ea0cd219ec78906dd0c3e0f882f583b222ca171c67720f90ac6042849a85270ca46cf40fb827603ec59a883d17ea12b41f68cb2837f28dc5fd8ac4821f320414940059306043c158897d000a39d46684005809a044c03881bf03ae25f449288fd1cea0d540a8894b000a2604370889b0fe61e044e98223078e0c045d88497114d0ac64be82b100e2044c0eb82b391ce4482158c071022624941db81d711ad043e087898283ef07740d18340821f044c03881d7037e0ac414382f5061e0acc1de80a107d6043c0fb84710dce0b8a0fbc1d703ed0ace0eb83fd0566227a187c04d05ea275c4be82b10cc20a1c0df807103ae044c2ed87a1082e08e43c08779154a1a94171830f0fee11c42a08933067a252c05083af0ada06e42d4889f17490bd6158807103ae044c4be81f111ce0e7c4a58b3301be0e6c0eb87f7032e0bd4200439f80e2075c08988e7056206fc4a5833d809a00f437b821106d228fa158c07102260ac40eb833d07370b2413283eb08e10cf60eb81bf082e1fdc18bc6e70dae0e7c23842b1809a0c5c038811312fa249432389d7037e075c0a8833d0e56105c3bc84050ada0ac42a085a9037a2962158c35503ae06fc20b8779080a15b447e83fd02a2176c3fb86a50dce1b5c2ff8471080e0e6c0f781f5085e146c0c58979098a0ac45184417926e102e7a182a185421fd2202c1bf03ae086219ec355130228ac08c431780e20c5c49241f7873607dc19e43d983ca0cf21cac1d303b207741b7c04504210d663c78d4a822725f4730804500e226040ec897d0226077411f811b21fd0c56492814912950ace0f28314842f07941ff4113822601c4026897d042e0aca1a2c04503860ec47688adb06fe05a41a68a2d06b10cde5dd8d5710b10b461b182348567191486c8907008a442c4d48235155a0acc0b48ada846b0764022811908021e2451f81f5078e0da41a682d110cd045611a86470229085e038897d0226085a184d10b11f9085e32383e5047e23f408ac391022a283a0d9c045042208641ff83fd03662aaa08cc1d9008a0814200821903660cf2089c21700e201344be81130c8a046411a8287177e25d450e8a6b12aa0cec4d441198c8e260408c8e65126104660a481d902322b0c1848954822725f43228337050e01c41a78981037e075c089433792fa01c44c081bf03ae2b0c19b8113123d0cde4c08f3300e1044e089811a842f25f43228217066d0cee0e181d90675044e0f08112842f10c410b897c866f01c419b898103b225840e1833b840a044e1d981c31fa60bbc0898096866f25f419b897d00e2018c1db814906c6076433f8e87086a088c0f08df30eb50c5e0f883b7062b075c1ff43098d82420216fc46105be116a126c24d001a0e1c156424d80fe093442741e383a6133c0f7842909f105ae0f1816b03210016072800485bb0dd4674838a85af1f7c497419d86121d020cdc37517ba2f040ce819a851f01246508cc4828f09fc0ca4135840e028418a82d6821f079c0a3404d809a043c03881bf040e0ffc147820b042216dc347404d809a043c01781348507081c1418315084905fe4df8a14809b01c40bf804c83db0b74657819682ff081c1db83b103da0b82026c07106760ecc0878071040e23f40df811b060e0284104804d02fe0144026417f805e3edc5f383170fea100434b87810c3a05fc43383c6809b01c408781bf009a1ec4100433b86760ef2066c207041216dc066433b929625f403881ff1586013608781bf00e2081c200889f041208643bc804c866f19144c0420392fa19644c0410f80e2081c08782030762048c16b8363145a082410583d90141080e4be820312aa2b0c19b8071021e081c46b4337840625544be8071021e0edc4838e09066d0c1e0e48306866f081c56182e186aa1092101c10f00e225f410183b102460b5c1aa8363066e2602101c10f00e225f4101898107ae081c17090d911ad0b861038363084a0edc0f686c105c1080e087807112fa196410382031cca235a19bc2070cb209ee190833684070cec32c83b71cca07b60228207040629641e381ed0f12))))) (q (q (q (ReplayFast.packedGroup 6 0x80e306800483db184400241b18c2600120d6c6190009063630d8004831317ac00241858bd200120abc63f0009049e33d8004821f1b6400240fb8c12001207bc7990009033e2088004816319f4002406b8df61aa439b405586aa2b52009c42718b622940ea88cb0511004612e832b1e2d002e2fa8005802201ac0588071000a252c0678ae6800b01c40588129031200143cf897d002601ac04e80cf00aa191c087800b124a307c39586fd06860d541db825704c608346db84af0d4e1ad4111801b13a501561ba897d13c600140c4809d12f202c449280f712d214240c480710162033c4c180911302001404e8979124a03dc4b484a712fa080c0098abd1786015465988a5084e10f42fe8b3681ef01c4035851500c60a9c21486771451033e0588013031225f42a690e3173a03da058c013031200ac002408f9ce602c202ac189094e001404e806b0e6e2d7c37d80fa802701c404787dd06260624035800512fa1e7c28681270cc2004c14589811136150415d8239192e415c3448a1d08fe06b40c24013802625f40938661019d004e04780911302004c4be8127062604a40358189000a1a940c6896906fe1f4416582ff210e217c0f2834d114e0aec159807b00aa07b2093c0130362023a07dce15024d004e04787dd06260624002897d0f3e14340098661129639a411c8b33168a0afc7b78d4520ae42644638993072e28d42a940cf847208ea009c0050f3e25f41898189011e086c32c894b124a004c5ee83e5209a0a3c1ba8d5d047603ec11781d502ad004e352808f00d61f444708013049a0aea009c06b03ca023c3e8831302520c241918013019e03ca07dc00512fa0c4c0c4808f043619641f2806b0476088c121904d051e03ea121c91f06aa0aaa07dc97d048608bc002879f0312143432c806b209a2f7407d81571c320384256883b0b5a21fc4019078847737444be421b8fba002c0c441ad8f9215c436488c1035906164be8c970bb639a40c4806b000a061465a8a7f0e06189c699825f04b6353c420821b10790616783897c811f260c18981890a1a00143cf897d030a0e4c1f287c104762494627808e84770bf40c2408f847239a480982d70fc240cc65a9057011e1afc3258a1519e20c1411d42d792fa198411c82d71ba10bf617e831285af06242a48543000a1f044be86ad05ae0f0c456421b8436357217ec12900d6026e1d8809b077d023e4be800503121f040358ab920661afc0474185930606144a541e583ca07d444f8097058e0cdc17e432380d601fc0cb831711c10c4e47e832300d60c4a191c06b11fa07c41a78340824f0624253850912fa110c09384270812354218bc0851cd5042e434810b10790aae15587d1134611c4164827f07463f34178c2f102ef07940bb431383e20e92085c25906f6042a184c7d103e61fe2171c1f111410b765f382b3084907ce3c0877b147a0d320c4c2dd00d601c44c181f305be06244c042df97ce0b4a16ec1f300e201ac4178fb71fd20c5c44742d3906222ca167c1a310622f1a165c7d10f610ace169889e83e725f4035807103e6438c4c1882f05960acc73a42cb92fa07cc871898300d601c411c866113a60e3c4a587730c02217c35285371fd107ce0f9839b130507ce038806b124a0d54417913503e6052a153c35505c50a3e035800512fa176c37e89bf1c3109b62558e3c84d31f644704247867e26e211fc2a712e506264be8e4d000901fe0cb819100fe0aba0c2c00512fa0dd40c440f7930201c4492800b062a00143e0897d01ee24bc4b440f780e20edc008897d0cfe018c16e400b93020014035898300e22494370889b145620b400585411e6623f40c2842d0a3e03dc1148979013a28244a581bd191508a65cb819c81ef1dfc07b419d848e13ba0c2c07100d619fc1b5417783ea025c16383c482af2164420883b110209a422c411586da100a035c97d1cc201aa062cc1b076a429418e823280d725f40028a4500d6055a037c185126101ae035806f1ce60012037c06b12fa01bc18440b1828a241a037c98100d602c4002897d047e1e7c037800512fa191c0ce40b1800a01ac4be823f0f3e0314037ca0f0a1201bc4f4838b07223754058876f06ee03a4456883b0ae215140d640c592fa191c33081768137087c1ec406b800a21dc035815713020454038809b000a1e7c4be8661002208fc00589070a1a39a436382bf12961eec1bf826d1a6233141478323038a390c4498859045228d4062426d84da25f215fc79f06ea2d148978c5c822b026c4be8661047e01c40f88b9112960ecc76d8cbd07f502ee44389f0813702ec4be823f000a325c36186610bb634ac0088115120e1434363826d1a623314024809b0646096c4f88c7b1ba6362c54a426d8cc209b208ac11511f902ee4be823f000a28742038661050e04a4087807103e2252c1d982bf13521a0c3e88a77210e2b6c4c683fb02d22764189809712e62f8c05d82de857f0ecc0f883fb06422ab4148825701050846416849880d701c4035894b130606c60a88924833b002c4c14177802224840358d71128d04664698cd482270c8421240d588020f240b48aac819307240e881ef0431022e0ec8810809b070c1aa80451aaa0dfc8988adb07f606c415f853901aa05da00bc1c503aa16940ce40058422005c0028e570099005e108897d000a) (ReplayFast.packedGroup 6 0x462538509009231946828011002501ee00e892500ce002c03689811ca601ec27f808f12f101ee1f7892500da260477d8e5303a6023c05688fd03e201ec02283c101e22a3417540f18a6605b42b18313001901ee0f882b900f603b41e0800c80f707c40c88197036e021403d80f103f6079c238816b012d03c60e98095044902b64bc8375082a44bc0c583491a8a095c31e841f0a02270c19484c91bf1023e1e083ea80db2e44036408d811e109c45488a510f20f2c04681da811f2ba45a18041036a076c12e832b10e635f469e8311073101b60ee83b503b2055c0d1875a803b00744a5403383a6079c20c401d93060dd4033800b03a600cc4bc84ff00da2cdc6f8838d003a0b541be8fed04ae107c1fa406d883a074c20a806d12d210ac07d837b0c6e1a94179898080db0d544bc828707ca074c20a824f03ee23f44c08b3103160e7412b830d054e0fd454f8039083e113437b8dfd027e140422f81d50b461a944e4873c80670dd41ca8981006613dc35d88fd071a429c035c06d0fd100ce1ca898106ea074c01986a5045e0a2c23881d103de01ac4b48665094e103439b406b87922fbc0f1403388c6105c22f80fb0ef623c411d81710019002e038800b0065018617680608017024407b894b0ade26041ba87b90016118401a896913e2142433284a708ee2492005c94b06ea027404889810ade0f943e880f7015a01ac4b485090cca129c55e808f124a06943fc8541112e169c2b880f113e2002a078cccb0549002e3ee82bb036a1a2402390851c6a002a056c94b06ea027404889810ade0f943e880f711fa41343fc8541011e249421481a512d22c2444b81d50369023e07b8120806700cc038406b84d610a2019c06b0066260c4a583750e12252c1ba8e7316f60e34036c54101be0eaa035c08f006700cc22d856f00da135c01980f1130603ec3cf87c11ce6252c4b4892503e2120c33580ad13020b6c1618abd094e069403581c6815b0dd41da81a3015a0c4c11680850446092c4e9800d01be0d5a036c03308b600cc078898301f60ef473981e500da11fa07dc46306aa126c22f40f181e21dec47083eb08c60d5422f82f9019e229a078c4a3085103767978982806700cc4c187c11ce607c413f894b06ea1f941c6854107a102b620a83b5034608b41a1822303e60e3c06f8078806700cc2a08319011e00cc13b81e5015a031623183550946030e180807b03e502b61de83ff00db09240d183fa8067023c03680ad0fb600ca056c6a515360872029c27f05e100d620a83ef018900ce26787b900da055c124846f082a00cc3c080fb0406093451e83a3018a08cc078851f0c6e18e401a889f012e014c1de8f0b07fe02b41464053899e29a4029800d11be14fc27680dc8067133c3dc806d02ae092420a879708a2297c01983bd07d6147c01a889f07f900ce20a8453068e385c0198e0f028d023e0ca898280db05e403680c30ef61e040474195890a23f2047c08f018101b603684850439030e3ed80c2824327cc20b40c3899e1ee40bc84150f2e06bc214851f006a0dcc26787b9082a030c52f812109e614e4237846b032a27cc22741959c2e00cc7078194835f1ee420a84cf0f2e105c1288a5e82f31f6c0d78178806b164401a84f2845b08b424dce17060106be70783a282f311ac20a84a302f201b424d84a5030e10240d7824b11be28fa252c4a3077a10541a183b5049211fc7398b0912e906be20a83ef081207b412580c3143d05e625183bd08d610543dc84cf0f2e10a41a183b50492133c1ff847f14be094c5768179035e43ea214c7b9082a0fbc214898b0811128e2318416893f075c85b449b9832247a20cc2750831125e25384768777081c02283ba892b33044ba427d84fa092c2ec84708923075c22b447793e6107420a847680db01b447b44418cd601242204127824e2602246c207042d12265c888f2890f1aec85344859be21c82241c50912d111de20b847704b511fe0f283fe850309241fe40058502001205ec0bd000909ae135800488fb29c4002435d86ba00120c3c187000901860308004853f0a7c0024479a142001223bcbd3000911d6541800488db27f400240b381660012129c2530009118e2958004849f093c002412f825e0012230c6dd0009117e30a8004827b04f4002445d88f2001222dca130009115e26c80048017002c46e424b8496001222ac6910009114e542800488a33f74002444f8c160012224cb8f0009032e00580ca888f192400244438e5a001221cc00b1fcd02a60548004868f0d1c002417b801605ea219d0ed0009107633880048833283400244179592001220ac5e700091046715800481af035c002440999ee0012202c00b13350fd66b6800487df19bc00243eb9c3600121e4cae500090f0e5718004876b19b4002439f9c5200121cdd07700090dee528800486df002c7fb409f813e00121b6c97b00090dae4f28004869f1f9c002434396c6001219bcc57000906060c08004864725b40024313925a0012184ce7100090c16653800485ff15ac00242fd8016344216bccc300090b2e00588b0857f002c45d422d845a0012155c73b00090a9e3798004851f1b34002428b8daa0012144c6d30009096e30b800484a30944002424d8c1e0012121c679000908ee20a800484731b6c002422f8dd2001210dc6e50009)) (q (ReplayFast.packedGroup 6 0x101c0c040138002000c07b91310f76004c01a83ef0fa200a41c0876706be3ada01ac0f70f760e0c12a84490812134c16b40298002000c1f78415001a08ec1cf835f05ad004e21983ef01ee10542308455082210240c382c90496287c6a182ad08e1000e0388013000600040148983029200d401d402994c6260c00081490a9a00da009c00100060ecc01483d3000600040a4801303e200a402380690082260a034c00103e20ecc0a487bb07f60d6c44f8d4b010601a43c7851903d6089431a83a0808f0ecc3dd82d905de0d62014c003000200a44c1814914c6010401ac831093100a64c180030002052401a8029076a0102014c00114ee00a201aca630001004e0018001006a260c00981490082298a01ac983000201d401a8002806f2e0c492403587de00041d98149082a00a414f8325022e01f401a8041030e00da014c1f100020ecc3dd841512f213fc15486f70c6e107c3d480f918aa05740778d428007000c0384011862611c2001c9830002004401480572262000a014c001002244c40528047008200a2052c195010b0dfc022835f10be0cd456d847103ea0d6c05e816d01e601e2008c071010a004400080a5130644c44b488fd0076249473a8af301f2271c8498bd8814b02140088001130644c473a83ef0076249464d80f0810b01c40088001014a44c400fcbe7130625a447e8925003e0104118883119b634c200fc35f17ce023c42f8471003e0214159819703260c04018816d01e50296008800100eb0dfc8988be7082a260c019804110620de406a8b0d05fe39aa019c35f011e217c238801f019e12cc15840119c1e01c4000913100661e7c4eb8075130625a447e8925032a19ac42f847108e608bc0f28011076a09244c08cdb05b60c0c21d8cbf0d52032a008c085045e10541898011001a05b45868193091e07b203ac057000201d405240a98476094c0c640a587de10544c1819510be11c4067822f062606340f6824b055e2c3203ac03300af015c4c1403386be0002010c7d101ee086c69f400b80420292000c071001600040198075063d029607b8f35088e14da03ac00b000220bc85b807480ef01dc07a407580160004033c14b00ab20bc3e880f70b3900ce038800f905e115a000c00b0002003c01980031305011e0ee83b5014a035c25d836d015202da001c071000600ea019c00f0002260c005894b00e20f5c4c0848700e200cc100820700aa04b2007c0010016003c023898280bb055c116404780e200ec418894b063e04b40ff88b28077249477d8980801f260c03880010016003c4a5803b025a0f9c2da403b86aa118c20e8415129604b41db821507860af419b827500ba1e043bd90aa801f000400789811d4a093c0a5400f801620c41b18f2f08b900060388001015a002c01d8047001e010403740479306004c020c9251ca6260201dc00b00532f9c0e983ba803f09bc1388470801f0ed406b4003876a004c06b400180e202b418f800b17ce0f9406180ad00ce252c4c1892512d219ac1698981011e0374000800308ce119435481611572091c2a888bf19a9000e00781290cd606941ba801f07ba00a443280470006089c07589d2803f003c094866b034a0dd451b8ac504b2041c0238028801f140c33587c1008208dc14b89d30076007c22284a10e621cd40868805157233542bd88bf0aa10006094866b034a1f041ba841512f2144c3dc81210002003c1ee8029008e000c0854047914a19ac3e082bf107a1ddc05f84cb01f6032c50a804704d900a642a88751082077c02384ab067e091c05586b900e9003e09481bf16e62b144e9877f027e03e411180ef02b600a40d640018f7206943358375001e00040208237052e274c01d801f027e2dcc1ee8cd518b6211c165843f11a21ddc39888050a5215fa09fc78d09a2238400641218f82119c35486fb02c2091c0b783dd188d03ee23986b91cd62ae4470854105720032008c4150021030e03880ad063e002c20a894b011e030c137827108e2229c735826911460f1c0068781030d030e0478be70566030c111824b13a6037c03f40c381861022078c8310976068c0ab876281bb0ef45f383fb113e0acc0b4826f04e2229c1e240ad815a01c206bc0d70ef610540ee80a50886025206bc1d3082a077405282f6815b002c1418071001602b406b898317ce3a9445a898081af023c07d40ad80e2002c056828281a3081c17040ad80e2037400580ad015e1712062cea5130502b6062808f845e0a2c238826f00a502362978278809f1f4407b87f901ee1054208848f0685004612588e10ef60cda005c0711296002c008849106ea013c174407b83ae01b63e880f7088e102a027c09101ee074c4c0804f12d214243328496809f01b4185806d076e013a036c1d70fa2107406b80f7088e0a82027c0331fa603dc0e98415068e09ac031804f02b203d406880d30891013e0eb87d101ee013c0dc82188023252c0088982803b033c0c6401383ba07641b6831a8023002c00e806707ca074c492806d13023bec03d89690a12129c008808d11fa07c400988970b4e050c2b68045044a1bdc6be832b1085023626b850906ea44bc024818b069237f41628d45180900460368981094e142477d866707ca004447e81f10026225c2d3819f011a1f0c35487e080273bec729854105720f0414e83c100fd) (ReplayFast.packedGroup 6 0x2494049c17506661cfa048c00501ee118422a82c904ca001c0c38091001b000423087d1057600341c080b304820b32048c7bd0fa203dc784408d88ae20b44c0407788ea260200ec06900560074029c001124a059c4a5401d800a03dc058801d00ee23dc029808d04ca11c40c28289173e06c2046c7d101ee1fe4182821b08e101de00e8431000219343d386fd041a252c0d4904d01ce038459b822b1ede22a4211847b0c4a1be41ed880d1671007605880050646115400e82c9000d01a64c08065800a03dc031c82d00c3043c5ab403182460ec409a4005800a260a016cbdd1c310016030806300ca1cac0168005029200ea002c0650e5600b401d8001006207fc525802d01620edc002406580020194046406380c200b40488068800b018c3ce800500ed0246752824f0e5600ea034c00100d2023621789810062292c0168b1b0976090c5ca832d0a5a15a2034c0311496260458d84bb106201a203cc20107e6244a034c58b024a01a2030c061005a01e4042c72b11fa03944ea803b071a252c3b783b10fc61aec026407980c200c401688fd1302021402880b9040201e2045c9e903fa0e32032c031040e032418381cd08e201944c0406196f600c401685470a9e23f40728061130200ec54d89d50d7601fe1d3894a80c300c40168061010901a6556845c80c32a6c1c689e90d620ddc4e788ad047a3752018c031130500ce03f8000806300cc0168031000205242a68b7b067600ea018c02d006210c4030894b00023ef41f2856f0002098401e86550a9a2a2c3f2808b13ce0e743b5876d09fe0c440aa86291776136c1724061924a00040168033049e018c1db80b10a9a00c42b78b8113022d6c1b181d900c227ac21a87890f061fec1b483ce80b303a416a4031930600cc28a802d00d202341d987bd022e0c941d487931a8608ec02c815f0062096c121803a811b135c21883e5124a39cc045c0010f4219542a687e515161dac4a5800104c2279c1ce86290926069c21183e1112a22a2034c02d0a9a02c4031824f1ce607240308b811301018600083b702920d8c0ec8205086900ce02b802d930600b4019806100d1020e199836480c30184143804100c20a1c5f3883120ba0c7a034c02d00662f9c1d2894b005a00cc0308001010a01a4103803d0dee0b74066820a80d300040b3898080c3020c1278924806700cc4c14035840e10941a5889f04120284207820a806700b401a82870066010441880bb17ce090c1af837f00c203540328470806702144c0803300020a1c1de894b02ce123201ac02d010600d40348924810b090c0784035806a020e4928be700f2260435d8a9b050501e605784bb10621a94092828f0472174c2388a9b004500d6492800117ce01e44c0864d0f420f9406887c10dfa3a6c40281ab006a1a947164035803a118c1aa82f9114e09bc01a4079859e055c0574037808e08d4022807903c21d241b3912d0f261e041c281b1143e07b2016c02d006d01fe0e1807d808a288a012c7bd022e14540128c54808f022c0ec833d00f100b64c1807d008e00b414380410766022c0f88a7706be09141fd81bb1559011e05d802d805a0e4c18a402d83e201fc4c080010c9a1aec49280b1076e018c0168435064228b40cc804680ff07c4109892480fb07c41d28001049e249432a83e500fa252c4c08bb51dfa00f40b38311034e0f045dd8099210a07cc19a86a50f260e1c0c3800c80fb000412781f102520f940ab81a30486252c05489250caa2ed477e8261007a0c440d386f70eba050424e84b5020a200c73585ab11c2150400680ed00fd01e611a81d9008a01d61f980d480d302c41aa846307620ad413983d9077d01963c5877b05fd01861bf87650fb23c845f59087069a219c1a8405b868a0ec410f83d9191612c4124405398560c2413f8c2b08de02c40298093001a28b402d82b7118a0f12029c27f0fb611bc058818904420e141a6836114f623141e6404f834e2eea023ca17000100de000803713ae260c47e8485013602141af885f124a11c432a822f03ca000c3c5877b05fe260412486fd02ea336c39f40379296260c4eb88fd090a0f940218925003a39ac47080350a82158c299803700ca011a01bc00108c60d540588a3d006e07ca023c46301620d1c0d88a5f0d4a2ae41514035803a39ac01a87930182001a00ec463016208bc00e404380021e8432a912f168a098401e8bb51dfa116419881a7166a20ec41e804303aa224414a888d0e060f8201ac00101620d5423180350ef628f40f988e1006f0a1453d403588c602c41b5825b0362033c029847080530114009c00115b63a047e54007830a11c2001c37f0f622b6c197834d02da227c03c80bd01e500060388001000e000c3e880f70f7610541bf8a770211001e038800111fa44c400380e500260144001800101221eec47e8d0108c212440078455009e072c28f8541027603e42d48a090ada05f461a84f10f2a18cc1d740138002000c003801311fa44c40284013886603dc3dd841508c2003c22a8187011a350c22440078006000400980072262024447e8969124a33044c0400780aa024489888fd08aa0b24132800700520e0413e400788aa09941648461009e115c3dd8007070611c420d84490302036406d80d3075e0fdc0c7863100c100a64b4892513020034238830304a6))) (q (q (ReplayFast.packedGroup 6 0xc1d8801d13064124026401d8056005e001801709220c7c0018017093e000c00b814b00f5005e00080370e56000c0028017003a1a1401f89250002129c6d683e51296013c000403f8002193400283e512ea25244918e531df600f41308efd176a1bfc0d38bbb177a02648428291066a07cc35282230f2606c200ec01d007e0b8c00e82870252260c000864d0d763d8c6de8df105321f8c46990190ede212c44e838b080a08f4025403f800214243d084a70c9a260c2a68f631b7a37c45a68ccb0b5e1dac0e08a151c8236ba00ec00512ea252400e90490d7601ac4ea401d88c60d54171854d0fd21a9400e88a0802f000401b872b000600141f28c37002e0ef43428047094e015c02c803f00850166584805080af000447b88f31b5a013e1308efd176a19a402740438002193400b80470086255407f89310dfe098477e912f168a0b02021c001094e0014021891f09c20c0c6d48407129a00040e4864d008a0164352822f05161cdc02b847080b306340f2822307f60c8463b404387ca010c4924047800a0f944ba88fb1292010c49140178002001432687a107ca011c00b8027094e0c9c01f890711ee1aec7b18dbd1be20a640cd8293142900fe2428955000200143268485007e263c0e484a7064e0f9402280591b3e0fb42b683290b02089446686f710ba0ce40b1405980020dd40e281d517762b14801812b047a274a023c0010c9a260c2a6805b1cae3d8c5a68dbd1be2332c44b88f70ed607040bf4017808e005c47e405783de103200bc94b0002129c143864d07ca011402986a508762f7439b86f7002e15b4194822513921e2404c8334802f0004253864d1b3e005c2d3405391c20d54231830102e20bd2023c00512d100de01b800303ae03dc0308980806f000c02980370002070c1d9814900f900de0298003006e2604023805700b201ba02bc00300a600dc0ec804702ae068c02b8955028224c202bc54d15160e2c111891300e5011e00081d9000a0edc093836300ae149c0f08fd2806f260402e81d9008e08d4408874d006d0176187898080af07641db8b7680a7000c0028c3700a6015c0e1805d1302017c48390930536014202fc1d90a9a2d345c187e90f7e014435280a108f215b4748405d8006015c029805f00ba26a202fc05f090a241202fc00300bb07640e18045046a0dfc03a81b280af014c02b8059120e38244aa40598a9a37c44f4805916e9015e4c08001000a014c013800300ae241c4aa82d1126208c432b405785a201744a5405380ae014a02dc9751cae23ea029c003000a30dc4c081d902ae068c20081bd07b207843af820b093a3662028c9311cae23ca012c0f70686123c1cf401d85f20b1c7e9400d800a26041b1805080070004002802512d20074000800512d2194c284800301ee0094216851f11fa014c39586fd1cde129c04d89790e7e11543de83210a8208a4594879109a2072c09e800c80a72604416814500d9000e0008025000a25a4001801d8766276453b89788007000400e8983000a25a47398509140200943d3842d0a3e23f40ca835f10be11c4239822f03ca000c3c68783033a25e421082a90aea142c3828703018d00ae0a4805a804f25d424288fa804b009407b80270056014c0318980805700041db805f0dfa0a1c3d3800507ca25a44a58653094e00ac39f8455029a150417181cf112d017e00080051302049c416810f08fa0d8c3b1848b016900ae00087a70dfa08342538db70e7e0c9c35e86ab067204646c8402780020094013800512d2252c49288fd00a6195c118808c804f00ac143802500ee000437e80250fa203dc00283e5186e19344b4894b0a3e23f42b784a71b6e2af4636873f0d4a0f6c3fc854105762ca472d868903aa31ec35e89c8804b0074012805f000204a4739895512620274130802680bf00040128129003a1e9c00283e51402260c4b4894b124a14245da8261007a068440183dd07b61c0c2a18549020a3b1450a4025803a383c0008005140230dc012897512aa241c07f8931168a44bc3828bb51dfa098459a880312ba40da012c3bd12960174012834b03460f6412483fe804b0094140405d890a1222012c15703ca0fea00ec9831ce600740ca8ea5004900764c180051ce60d5400e80510e560924200405188c62604093805c804b26040f88212803b118c1ec8177030627e2002c00506ba007400287d100ca05241d980690e5600940eb849102360284028805f12820e6a02fc3b3022e044418e83ac80a307a408a402580d200740328149004a02440498924804b000432683b3029200140f88025136625bc02889270aea24f47b9805e8127000437e864d0f42083408e8c9b05ce04e4355801a812325bc0024069803a019400282111301019600e800500ca124418f800500ca127a033c31f0921019603480530162252c2b781a906ea145406f838b097a088c516907c80a3000437e8092803b007447e8065000a003c02a815100a101960028067003b23f4002801d00f6075c3e881cb00ca02842b689d703ae16a42a0839a80cb001400e81f900f50076015801d012200041c980650f4e0f944eb89810dfa193410680a512f215d449e8aa71a66017c18681a707be1f1c26389cd112102961dc8004812315bc00ec4d7003a23f44eb8069028a1cac00280910137000437e864d02a2) (ReplayFast.packedGroup 6 0x243958019001a002c24a8930801b070c0028491002e25d40068930803329d401840118006003c47e8007002203944ea801580162552007c009000e021400a800700060f8c0074017806a000200ac009000e0214008c00700060a0c1de83d2801b039407181bd07750026003800d00060024143800e801b000c0038009050e0ef405d8207042e0e242f040098006001c004800d001f070c00781c30051003e10384690825003600488f30006001c48f83bd1c120f4a004c981000644cc001814b07aa2602003c00100060f940048655000e003400886fd02ce003c199823115de0a5c39f873904be028c3528015086e11ec32788930ed606ac6584015800a25d407b820e801f000400886fd050e003c5b680fe8023004400a835d13510056000802f046219545c8895507d232f40b94011801e00444d4400d8002001c0048003001a020c000800d02ce004e5b6894a801b0034118838b130220c424c8886801b00043e086550f4200140068a9b1bde2dec0088973163a10e41b788cb021a201421081ab0afd00460ff82d2801b0b7c4c040078002002432a82870006001400688fd00221cac37e868500260ccc39c86a5092a03dc3e8882f0fe200940108555000d004e00789828023000c47e801121260004001801111fa001411f8049050e195402a89a91062044c1b84011800a08fc00789a91062068c21288fd1062039407181bd11650036004800d1df6000400486550026003437e811d02ce000c5f380110002001426b8a03050e19543d083bd129223dc1fd84211b622d4419084411f6232fc6a0401380020024001800d02ce252c0098010801b0024001800d046239441c583910d621b141bb888707f200463ee8287000a007a006c0031302068c0ab883107fa22cc212807904462002004c0010f42000c00280090022005437e864d001a0064491850308422d4400b847a8033005400280190a0625a200cc001029219343d080050c42000437e897512aa10845a8847b072e18aa006c0030012004400a8ea5001900564c0802f002a0f9c498401580022604418800d03fe1e8400283e71402248c281842116f615047ef8a9b0d4a005448f83b302ca15b42e885d3093a172c21e83530eae101c0b990fd031900360ff800f001a00cc000864d0dfa1e8400287c11142248c281842118122d4400bc62b072e247c1d98db2801b003449240118012000c00b801100320d7449840198002001426b8a030dfa23f400c835d000200144ba8955076236ca00cc001000a275408180e516a201544ba4011802e3a94008401780020044002800909ae280c3d08003130200bc00b8931124623cc3e08a9b08421f9435886c51fbe22bc072808a802f0004001802f000a135c50187a1024e0d8c899801711fa08fc4aa81030ca610841ba8de51661005e0008831000a1e843e08a9b16f6380c35286c50eb61bdc402857b002a0064457401595361b147018b7b166e2754115801b115d004600080050012135c50187a100060f9400780110dfa193400a8931124623cc086842118822d4409986f90c56040c08085e3061a099c70c887f0d72234a00ac001000a002426b8a0300221e84001800f0c9a1bf400a88fd12ea10845a8862b01f2040c12b8f6d12a9005600080090022001400186fd0f8232c42bd80171b7a3d54456887d002a0e9c00cc00111ee252407290410265005600087a102f6098c00a40178002001426b8a030f8232c42be857b0dfa1e84326810d07ca2f9c1df801711ee25242108b51026618ac07e85e3061a30cc44980a71cfd005e00086fd0c9a0f9401686a90d7222bc5bd40118002000c002800909ae280c4c08011002e00744918b7b153604dc2a3854f05f900260018009004e00ac49283b71d4a07fc00c8982802700043e086fd0f4204346588def1b7a3d540094033914224c2015c1ff0681009e00080090c9a1bf43d08003004e00ac47e80e5071a27543b78773181204c42498391047a35ca015c0550189009e004872b0006003c013802b007624c2015c027000639d44ea807e804f000c492835508c6023c0298317060100760019133029500260048003130224941b18127106200bc4c180010f421f043f28a9b1c061204352875b0dee054c4038523002706ac62f4009800600240ff82d31301002600280091a0223f2004c001002226040018005002625ac0048926802f00044c0802f000a25d449880098ca60022009c0010022000c4c080130ca62494004c0010346055c4188127069e027c231875b08da101c24e84c1088a00e415582b7076227ac18e828505f6002404340139062001447d892301ca027c4ea838d0982053c4a440119302068c00188310849000e00080370006193400b81c300221f440eb8219023615b437b80130766007428484a71b3e020439f401d8002052432680050896248a009c001002e000c00887d103ae046c37b81c3043215b407b80370c9a001461b807b11fa072c0098f4f0a821fc46cf812f1245004e47e81cb03860ec4072838d02760dcc66c4011802e000c00e8011076600ca008c01d006e0014008805100b6016477d8906802300040028037003a1cac34280170006004c0088027120e394c4794027998212144984013800a009c008c001038601141af8fcb10be238400980111d69007600b80370e56)) (q (ReplayFast.packedGroup 3 0x2f2c10c400f8002081c002842d047e003c008801312aa00bc4a940138002098401e86f70016004c23481c90a260fc42774013931e00bc4c64011930200bc498400d8006002400380110e560034020800d00261cac01d8001040e109444f820904161bdc01e8924801b005c00083b70c9a003200bc3b703fe081c5fb4011801e004400b80bb123d005e00782e900230014103801112960004130803d0dee082c01184690412116c00b89730016263200bcaf5098212e404b809508e206140444011924a003e0ff8207076e2ddc4c0400d83fe081c13d84028017000473e87711f5a082a004c0070006001400788fd0022) (q (ReplayFast.packedGroup 2 0x60008003001207fc0038207000a10b4006800f0e5600443428013001611a40e4851309de3a2c3c8877f0f1a133c23883430d2e047a009c003000e003400a400b840e0014033800112ea03fc498898f0dee098400540118006001c004800d00020edc007872b03fe081c2018a2d0412082c34f861d039a) (ReplayFast.packedGroup 0 0xe2000c00380090002081c1d981c30365)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447921 : (runProg 6 (evenMask 217) (s2447921,get4 s2447921 0) p2447921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h3 h26 h28 h30 h42 h58 h60 h64 h90 h93 h94 h95 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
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
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2447921 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3226,(R u1 Z6 1),(R u1 Z6 1)⟩,Z804,(R (R Z1656 u94 94) u95 95),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z291,Z3501,Z291,Z291⟩,(R Z964 u67 67),(R u37 Z1913 37),(R Z2694 u124 124)⟩,⟨⟨Z500,Z3953,Z500,Z500⟩,(R Z1128 u94 94),Z2230,Z2815⟩,⟨⟨(R (R Z676 u30 30) u142 142),(R (R Z4136 u42 42) u106 106),(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R u121 Z1276 121),(R Z2408 u39 39),(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3293,(R u1 Z45 1),(R u1 Z45 1)⟩,Z859,Z1773,Z2606⟩,⟨⟨(R u7 Z340 7),Z3641,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1001,Z2023,(R u101 Z2745 101)⟩,⟨⟨(R Z540 u67 67),Z3984,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1182,Z2276,(R Z2853 u103 103)⟩,⟨⟨(R u7 Z716 7),Z4157,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1381,Z2439,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z157,Z3323,Z157,Z157⟩,Z883,(R Z1842 u164 164),Z2646⟩,⟨⟨(R u1 Z389 1),Z3743,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1047 u5 5) u29 29),Z2057,Z2771⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4013,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1202,Z2329,(R (R Z2885 u64 64) u184 184)⟩,⟨Z762,(R u93 Z1490 93),Z2473,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z186,Z3390,Z186,Z186⟩,Z926,Z1870,(R u60 Z2662 60)⟩,⟨⟨(R u26 Z443 26),Z3820,(R u26 Z443 26),(R u26 Z443 26)⟩,(R (R Z1098 u30 30) u150 150),(R Z2194 u171 171),Z2794⟩,⟨⟨Z597,Z4074,Z597,Z597⟩,Z1225,Z2375,Z2910⟩,⟨Z782,(R Z1577 u29 29),(R u57 Z2499 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3234 u64 64) u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),Z1724,Z2578⟩,⟨⟨(R Z296 u69 69),Z3547,(R Z296 u69 69),(R Z296 u69 69)⟩,Z971,(R u101 Z1932 101),Z2700⟩,⟨⟨(R Z514 u3 3),Z3960,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u7 Z1139 7),(R u60 Z2240 60),(R Z2830 u39 39)⟩,⟨⟨Z685,Z4141,Z685,Z685⟩,(R u26 Z1296 26),Z2414,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3300,(R u65 Z65 65),(R u65 Z65 65)⟩,Z868,Z1799,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z344 7),Z3651,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1008,Z2029,Z2755⟩,⟨⟨Z546,Z3992,Z546,Z546⟩,Z1187,(R u37 Z2287 37),(R Z2858 u103 103)⟩,⟨⟨(R u7 Z723 7),Z4163,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1390 u95 95),(R (R Z2458 u64 64) u176 176),(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z161,Z3351,Z161,Z161⟩,Z894,Z1846,Z2650⟩,⟨⟨(R u1 Z402 1),Z3752,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1053,(R u57 Z2080 57),Z2777⟩,⟨⟨Z577,Z4038,Z577,Z577⟩,Z1209,Z2343,Z2889⟩,⟨Z770,(R (R (R u93 Z1496 93) u94 94) u95 95),Z2478,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3425,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z940 u3 3),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2666⟩,⟨⟨(R u26 Z457 26),Z3825,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1103,Z2205,Z2798⟩,⟨⟨(R u93 Z628 93),(R (R Z4105 u42 42) u106 106),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1229,(R Z2380 u106 106),(R u57 Z2922 57)⟩,⟨Z790,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2519 121),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3254,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z828 1),Z1750,Z2588⟩,⟨⟨(R u71 Z320 71),Z3608,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1937 101),(R u37 Z2712 37)⟩,⟨⟨Z523,(R (R Z3971 u42 42) u106 106),Z523,Z523⟩,(R u7 Z1149 7),Z2254,Z2836⟩,⟨⟨(R Z701 u94 94),Z4147,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2421,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3310,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z875 26),Z1818,Z2627⟩,⟨⟨(R u71 Z365 71),Z3668,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1016,(R Z2034 u39 39),Z2762⟩,⟨⟨Z553,Z3997,Z553,Z553⟩,Z1194,(R u101 Z2310 101),Z2869⟩,⟨(R u71 Z736 71),Z1425,Z2462,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z178,Z3372,Z178,Z178⟩,Z906,Z1853,Z2654⟩,⟨⟨(R u65 Z421 65),Z3757,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u93 Z1060 93),(R u121 Z2106 121),Z2783⟩,⟨⟨Z582,Z4045,Z582,Z582⟩,Z1215,(R Z2351 u42 42),Z2897⟩,⟨Z774,Z1558,Z2484,(R u121 (R u93 Z3138 93) 121)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3469,(R Z269 u5 5),(R Z269 u5 5)⟩,Z947,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2677⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z3939,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1112,Z2218,Z2802⟩,⟨⟨(R u93 Z637 93),Z4109,(R u93 Z637 93),(R u93 Z637 93)⟩,Z1234,Z2385,(R u57 Z2926 57)⟩,⟨Z796,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2532 121),Z3205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3261 u95 95),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z845 65),(R (R Z1759 u97 97) u106 106),Z2592⟩,⟨⟨Z334,Z3632,Z334,Z334⟩,Z997,(R u101 Z1941 101),(R u101 Z2732 101)⟩,⟨⟨Z531,Z3975,Z531,Z531⟩,(R u71 Z1167 71),(R (R Z2270 u106 106) u124 124),Z2843⟩,⟨⟨Z705,Z4152,Z705,Z705⟩,(R (R Z1363 u28 28) u155 155),(R Z2430 u103 103),(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z141,Z3317,Z141,Z141⟩,(R u26 Z879 26),Z1828,Z2642⟩,⟨⟨(R u71 Z369 71),Z3696,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1020,Z2051,Z2767⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4009,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1198,(R u101 Z2317 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z749 71),(R (R Z1442 u90 90) u124 124),Z2469,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z182,Z3384,Z182,Z182⟩,Z919,Z1866,(R u60 Z2658 60)⟩,⟨⟨(R u65 Z428 65),Z3811,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1076,Z2185,Z2790⟩,⟨⟨Z593,(R (R Z4070 u42 42) u106 106),Z593,Z593⟩,Z1221,Z2365,Z2906⟩,⟨Z778,Z1563,Z2488,(R u121 (R u93 Z3149 93) 121)⟩⟩,⟨⟨⟨Z285,Z3475,Z285,Z285⟩,Z954,(R u37 Z1908 37),Z2685⟩,⟨⟨Z493,Z3945,Z493,Z493⟩,(R Z1124 u94 94),Z2222,Z2807⟩,⟨⟨Z652,(R (R Z4132 u42 42) u106 106),Z652,Z652⟩,(R u57 (R u26 Z1245 26) 57),Z2392,(R u121 Z2930 121)⟩,⟨Z800,Z1652,Z2551,(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3231,(R u1 Z15 1),(R u1 Z15 1)⟩,Z805,(R Z1657 u95 95),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z292,Z3505,Z292,Z292⟩,(R Z966 u67 67),(R u37 Z1914 37),(R Z2695 u124 124)⟩,⟨⟨Z503,Z3954,Z503,Z503⟩,Z1129,(R u60 Z2231 60),Z2817⟩,⟨⟨Z680,(R (R Z4138 u42 42) u106 106),Z680,Z680⟩,(R u121 Z1277 121),Z2409,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3294,(R u65 Z62 65),(R u65 Z62 65)⟩,Z864,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2613⟩,⟨⟨(R u7 Z341 7),Z3644,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1002,Z2025,Z2748⟩,⟨⟨(R Z541 u67 67),Z3987,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1183,(R u37 Z2278 37),(R Z2855 u103 103)⟩,⟨⟨(R u7 Z719 7),Z4158,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1387,Z2444,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z158,Z3324,Z158,Z158⟩,(R u26 Z884 26),(R Z1843 u164 164),Z2647⟩,⟨⟨(R u1 Z395 1),Z3745,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1049 u5 5) u29 29),(R Z2059 u103 103),Z2772⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,Z1203,Z2332,Z2886⟩,⟨Z764,(R u93 Z1493 93),Z2474,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z187,Z3412,Z187,Z187⟩,Z932,(R u37 Z1875 37),Z2663⟩,⟨⟨(R u26 Z446 26),Z3821,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R Z1100 u30 30) u150 150),(R Z2195 u171 171),Z2795⟩,⟨⟨Z598,Z4075,Z598,Z598⟩,Z1226,(R Z2376 u106 106),Z2911⟩,⟨Z785,(R Z1579 u29 29),(R u57 Z2503 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3235 u64 64) u191 191),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z821 1),Z1728,Z2579⟩,⟨⟨(R u7 Z304 7),Z3548,(R u7 Z304 7),(R u7 Z304 7)⟩,Z976,(R u101 Z1933 101),(R u37 Z2703 37)⟩,⟨⟨(R Z515 u3 3),Z3961,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u7 Z1143 7),Z2241,(R Z2832 u39 39)⟩,⟨⟨Z687,Z4142,Z687,Z687⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2415,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3304,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z869 26),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2619 u179 179)⟩,⟨⟨(R Z360 u136 136),Z3663,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1009,Z2030,Z2757⟩,⟨⟨Z547,Z3993,Z547,Z547⟩,Z1189,(R u37 Z2290 37),Z2859⟩,⟨⟨(R u7 Z725 7),Z4164,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1391,(R (R Z2459 u64 64) u176 176),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3352,(R Z162 u3 3),(R Z162 u3 3)⟩,Z897,Z1847,Z2651⟩,⟨⟨(R u1 Z405 1),Z3753,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u93 Z1054 93),(R u57 Z2083 57),Z2778⟩,⟨⟨Z578,(R (R Z4041 u42 42) u106 106),Z578,Z578⟩,Z1210,Z2344,Z2890⟩,⟨Z771,(R (R (R u93 Z1497 93) u94 94) u95 95),Z2479,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z247,Z3427,Z247,Z247⟩,(R Z943 u3 3),(R u101 Z1891 101),(R u60 Z2667 60)⟩,⟨⟨(R Z462 u42 42),Z3854,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1105,Z2211,Z2799⟩,⟨⟨Z629,Z4106,Z629,Z629⟩,Z1230,(R Z2381 u106 106),(R u57 Z2923 57)⟩,⟨Z791,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2523 121),Z3195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3258,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z833 u145 145),Z1751,Z2589⟩,⟨⟨(R u71 Z321 71),Z3610,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1938 101),(R u37 Z2714 37)⟩,⟨⟨Z525,Z3972,Z525,Z525⟩,(R u71 Z1158 71),Z2256,Z2837⟩,⟨⟨(R Z702 u94 94),Z4148,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1341,Z2424,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3311 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,Z876,Z1819,Z2630⟩,⟨⟨(R u71 Z366 71),Z3670,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1017,Z2048,Z2764⟩,⟨⟨Z557,Z3998,Z557,Z557⟩,Z1195,(R u101 Z2311 101),Z2872⟩,⟨(R u71 Z740 71),Z1426,Z2463,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z179,Z3373,Z179,Z179⟩,Z909,Z1854,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z422 65),Z3767,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u93 Z1064 93),(R u121 Z2109 121),Z2784⟩,⟨⟨Z586,Z4046,Z586,Z586⟩,Z1217,(R Z2354 u42 42),Z2898⟩,⟨Z775,Z1559,Z2485,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3470,(R Z270 u5 5),(R Z270 u5 5)⟩,Z948,Z1905,Z2679⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3940,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1115,Z2219,Z2803⟩,⟨⟨(R u93 Z641 93),Z4110,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1235,Z2386,(R u57 Z2927 57)⟩,⟨Z797,Z1649,(R Z2537 u97 97),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3262 u95 95),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z849 65),(R (R Z1760 u97 97) u106 106),Z2593⟩,⟨⟨(R u7 Z336 7),Z3633,(R u7 Z336 7),(R u7 Z336 7)⟩,Z998,Z1957,(R u101 Z2736 101)⟩,⟨⟨Z532,Z3979,Z532,Z532⟩,(R u71 Z1171 71),(R (R Z2272 u106 106) u124 124),Z2845⟩,⟨⟨(R u7 Z710 7),Z4153,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1364 u28 28) u155 155),(R Z2432 u103 103),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨⟨Z153,Z3319,Z153,Z153⟩,Z880,Z1831,Z2643⟩,⟨⟨(R u71 Z370 71),Z3701,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1021,Z2054,Z2768⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4010,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1199,(R u101 Z2320 101),(R Z2882 u184 184)⟩,⟨(R Z754 u95 95),(R (R Z1443 u90 90) u124 124),Z2470,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z183,Z3385,Z183,Z183⟩,Z921,Z1867,Z2659⟩,⟨⟨(R u65 Z431 65),Z3813,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1088,Z2188,Z2791⟩,⟨⟨Z594,Z4071,Z594,Z594⟩,Z1222,Z2369,Z2907⟩,⟨Z779,Z1571,(R u57 Z2490 57),(R u121 (R u93 Z3150 93) 121)⟩⟩,⟨⟨⟨Z287,Z3488,Z287,Z287⟩,Z956,(R u37 Z1909 37),Z2686⟩,⟨⟨Z496,Z3948,Z496,Z496⟩,Z1125,Z2223,Z2808⟩,⟨⟨Z665,(R (R Z4133 u42 42) u106 106),Z665,Z665⟩,(R u57 Z1250 57),Z2394,(R u121 Z2931 121)⟩,⟨Z801,(R (R Z1653 u94 94) u95 95),Z2554,(R Z3210 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z3232 u64 64) u191 191),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z806,(R Z1658 u94 94),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z293,Z3519,Z293,Z293⟩,(R Z969 u67 67),(R u37 Z1915 37),(R Z2698 u124 124)⟩,⟨⟨Z509,Z3956,Z509,Z509⟩,(R u7 Z1135 7),Z2232,Z2824⟩,⟨⟨Z682,(R (R Z4139 u42 42) u106 106),Z682,Z682⟩,(R u121 (R u93 Z1279 93) 121),Z2411,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3298,(R u65 Z63 65),(R u65 Z63 65)⟩,Z865,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2615 u179 179)⟩,⟨⟨(R u7 Z342 7),Z3645,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1004,Z2026,Z2753⟩,⟨⟨(R Z544 u67 67),(R (R Z3990 u42 42) u106 106),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1184,(R u37 Z2281 37),(R Z2856 u103 103)⟩,⟨⟨(R u7 Z720 7),Z4160,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1388 u95 95),Z2450,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z159,Z3327,Z159,Z159⟩,Z887,(R Z1844 u164 164),Z2648⟩,⟨⟨(R u1 Z396 1),Z3746,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1050,(R Z2061 u103 103),Z2773⟩,⟨⟨Z575,Z4016,Z575,Z575⟩,Z1205,Z2333,Z2887⟩,⟨Z765,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2475,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3415,(R Z188 u67 67),(R Z188 u67 67)⟩,Z935,(R u37 Z1876 37),(R u60 Z2664 60)⟩,⟨⟨(R u26 Z452 26),Z3823,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R Z1101 u30 30) u150 150),Z2201,Z2796⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4077,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1227,(R Z2377 u106 106),(R u57 Z2919 57)⟩,⟨Z787,Z1606,(R Z2511 u33 33),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z3236 u64 64) u191 191),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u1 Z823 1),(R (R Z1734 u33 33) u42 42),Z2584⟩,⟨⟨(R u7 Z305 7),Z3550,(R u7 Z305 7),(R u7 Z305 7)⟩,Z982,(R u101 Z1934 101),(R u37 Z2706 37)⟩,⟨⟨(R Z519 u3 3),Z3963,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u7 Z1146 7),(R u60 Z2242 60),Z2833⟩,⟨⟨Z693,Z4143,Z693,Z693⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2418,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3305,(R u65 Z67 65),(R u65 Z67 65)⟩,Z871,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2620 u179 179)⟩,⟨⟨(R u71 Z362 71),Z3665,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1011,Z2031,Z2758⟩,⟨⟨Z548,Z3994,Z548,Z548⟩,Z1191,(R u101 Z2304 101),Z2862⟩,⟨⟨(R Z728 u143 143),Z4167,(R Z728 u143 143),(R Z728 u143 143)⟩,(R Z1392 u95 95),(R (R Z2460 u64 64) u176 176),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3353,(R Z163 u3 3),(R Z163 u3 3)⟩,Z902,Z1848,(R u60 Z2652 60)⟩,⟨⟨(R u65 Z415 65),Z3754,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1056,(R (R Z2086 u33 33) u42 42),Z2780⟩,⟨⟨Z579,Z4042,Z579,Z579⟩,Z1212,Z2345,Z2892⟩,⟨Z772,(R (R u93 Z1498 93) u94 94),Z2482,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z264,Z3430,Z264,Z264⟩,Z944,(R u101 Z1892 101),Z2674⟩,⟨⟨Z467,Z3866,Z467,Z467⟩,Z1108,Z2214,Z2800⟩,⟨⟨(R u93 Z631 93),Z4107,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1231,Z2382,(R u57 Z2924 57)⟩,⟨Z794,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 Z2525 121),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3259 u95 95),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z840 65),Z1754,Z2590⟩,⟨⟨(R u71 Z330 71),Z3612,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1939 101),(R u37 Z2716 37)⟩,⟨⟨Z526,Z3973,Z526,Z526⟩,(R u71 Z1161 71),Z2258,Z2839⟩,⟨⟨(R Z703 u94 94),Z4149,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1353,Z2427,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3315 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,Z877,Z1822,Z2639⟩,⟨⟨(R u71 Z367 71),Z3689,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1018,Z2049,Z2765⟩,⟨⟨Z559,Z4002,Z559,Z559⟩,Z1196,(R u101 Z2313 101),Z2875⟩,⟨(R u71 Z742 71),Z1428,Z2464,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z180,Z3375,Z180,Z180⟩,(R Z911 u90 90),Z1856,(R u60 Z2656 60)⟩,⟨⟨(R u65 Z424 65),Z3769,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u93 Z1067 93),(R (R Z2112 u97 97) u106 106),Z2786⟩,⟨⟨Z588,Z4048,Z588,Z588⟩,Z1219,Z2358,Z2901⟩,⟨Z776,Z1560,Z2486,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3471,(R Z272 u5 5),(R Z272 u5 5)⟩,Z950,(R u37 Z1906 37),Z2680⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3941,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1118,Z2220,Z2805⟩,⟨⟨(R u93 Z644 93),Z4112,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u57 (R u26 Z1239 26) 57),Z2388,(R u57 Z2928 57)⟩,⟨Z798,Z1650,Z2541,(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3263 u95 95),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z851 65),(R (R Z1763 u97 97) u106 106),Z2594⟩,⟨⟨(R u7 Z338 7),Z3635,(R u7 Z338 7),(R u7 Z338 7)⟩,Z999,Z2011,(R u101 Z2738 101)⟩,⟨⟨Z535,Z3980,Z535,Z535⟩,(R u71 Z1174 71),(R (R Z2273 u106 106) u124 124),Z2847⟩,⟨⟨(R u7 Z713 7),Z4154,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1365 u28 28) u155 155),(R Z2434 u103 103),Z2999⟩⟩,⟨⟨⟨Z155,Z3321,Z155,Z155⟩,(R u26 Z881 26),(R Z1839 u164 164),Z2644⟩,⟨⟨Z386,Z3703,Z386,Z386⟩,Z1022,Z2055,Z2769⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4011,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1200,(R u101 Z2322 101),(R (R Z2883 u64 64) u184 184)⟩,⟨Z758,(R (R Z1444 u90 90) u124 124),Z2471,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z184,Z3386,Z184,Z184⟩,Z922,Z1868,Z2660⟩,⟨⟨Z436,Z3816,Z436,Z436⟩,Z1089,(R Z2191 u171 171),Z2792⟩,⟨⟨Z595,Z4072,Z595,Z595⟩,Z1223,Z2370,Z2908⟩,⟨Z780,Z1572,(R u57 Z2493 57),Z3158⟩⟩,⟨⟨⟨Z289,Z3491,Z289,Z289⟩,Z958,(R u37 Z1910 37),Z2689⟩,⟨⟨Z497,(R (R Z3951 u42 42) u106 106),Z497,Z497⟩,(R Z1126 u94 94),Z2228,Z2811⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R (R Z4134 u42 42) u106 106),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R u57 Z1251 57),Z2401,(R u121 Z2932 121)⟩,⟨Z802,(R (R Z1654 u94 94) u95 95),Z2560,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3233 u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1712,Z2573⟩,⟨⟨(R Z295 u69 69),Z3545,(R Z295 u69 69),(R Z295 u69 69)⟩,Z970,(R Z1931 u166 166),(R Z2699 u124 124)⟩,⟨⟨Z512,Z3958,Z512,Z512⟩,(R u7 Z1137 7),(R u60 Z2233 60),(R Z2829 u39 39)⟩,⟨⟨Z683,Z4140,Z683,Z683⟩,(R u121 (R u93 Z1280 93) 121),Z2412,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3299,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z866 26),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2616 u179 179)⟩,⟨⟨(R u7 Z343 7),Z3647,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1007,Z2028,Z2754⟩,⟨⟨(R Z545 u67 67),Z3991,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1186,(R u37 Z2284 37),(R Z2857 u103 103)⟩,⟨⟨(R u7 Z722 7),Z4161,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1389 u95 95),(R (R Z2456 u64 64) u176 176),(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z160,Z3328,Z160,Z160⟩,Z891,Z1845,(R u60 Z2649 60)⟩,⟨⟨(R u1 Z401 1),Z3749,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u93 Z1051 93),(R u57 Z2076 57),Z2776⟩,⟨⟨Z576,Z4035,Z576,Z576⟩,Z1206,Z2339,Z2888⟩,⟨Z768,(R (R (R u93 Z1495 93) u94 94) u95 95),Z2476,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3424,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z938 u3 3),(R u37 Z1885 37),(R u60 Z2665 60)⟩,⟨⟨(R u26 Z454 26),Z3824,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R Z1102 u30 30) u150 150),Z2203,Z2797⟩,⟨⟨Z626,Z4078,Z626,Z626⟩,Z1228,(R Z2378 u106 106),(R u57 Z2920 57)⟩,⟨Z788,Z1614,(R u121 Z2516 121),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3245,Z35,Z35⟩,(R u1 Z825 1),(R (R Z1737 u33 33) u42 42),Z2585⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3551,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1936 101),(R u37 Z2710 37)⟩,⟨⟨Z522,Z3968,Z522,Z522⟩,(R u7 Z1148 7),(R u60 Z2243 60),Z2834⟩,⟨⟨(R Z699 u94 94),Z4145,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2420,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3306,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z873 26),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2626⟩,⟨⟨(R u71 Z363 71),Z3666,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1014,(R Z2033 u39 39),Z2760⟩,⟨⟨Z550,Z3995,Z550,Z550⟩,Z1193,(R u101 Z2307 101),Z2863⟩,⟨(R u71 Z733 71),(R Z1393 u95 95),(R (R Z2461 u64 64) u176 176),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3359,(R Z164 u3 3),(R Z164 u3 3)⟩,Z903,Z1850,Z2653⟩,⟨⟨(R u65 Z418 65),Z3756,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u93 Z1058 93),(R u121 Z2102 121),Z2781⟩,⟨⟨Z581,Z4044,Z581,Z581⟩,Z1213,Z2349,Z2895⟩,⟨Z773,(R (R u93 Z1499 93) u95 95),Z2483,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z267,Z3446,Z267,Z267⟩,Z945,(R u101 Z1901 101),Z2676⟩,⟨⟨Z477,Z3868,Z477,Z477⟩,Z1109,Z2217,Z2801⟩,⟨⟨(R u93 Z635 93),Z4108,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1232,Z2383,(R u57 Z2925 57)⟩,⟨Z795,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2529 121),Z3201⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3260 u95 95),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z843 65),Z1757,Z2591⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3613,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1940 101),(R u101 Z2729 101)⟩,⟨⟨Z529,Z3974,Z529,Z529⟩,(R u71 Z1165 71),Z2267,Z2841⟩,⟨⟨(R Z704 u94 94),Z4151,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1358,(R Z2429 u103 103),(R u121 Z2945 121)⟩⟩,⟨⟨⟨Z87,(R Z3316 u124 124),Z87,Z87⟩,(R u26 Z878 26),Z1825,Z2641⟩,⟨⟨(R u71 Z368 71),Z3691,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1019,Z2050,Z2766⟩,⟨⟨Z564,(R (R Z4008 u42 42) u106 106),Z564,Z564⟩,Z1197,(R u101 Z2316 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z746 71),Z1437,Z2465,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z181,Z3382,Z181,Z181⟩,Z917,Z1865,Z2657⟩,⟨⟨(R u65 Z427 65),Z3773,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1072 u69 69),Z2170,Z2788⟩,⟨⟨Z591,Z4067,Z591,Z591⟩,Z1220,Z2359,Z2904⟩,⟨Z777,Z1562,Z2487,(R u121 (R u93 Z3144 93) 121)⟩⟩,⟨⟨⟨Z284,Z3472,Z284,Z284⟩,Z952,(R u37 Z1907 37),Z2683⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z3943,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R Z1123 u94 94),Z2221,Z2806⟩,⟨⟨(R Z647 u69 69),Z4113,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u57 (R u26 Z1244 26) 57),Z2389,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z799,Z1651,Z2548,(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3292,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z856 65),Z1765,Z2600⟩,⟨⟨(R u7 Z339 7),Z3639,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1000,Z2022,(R u101 Z2742 101)⟩,⟨⟨Z538,Z3982,Z538,Z538⟩,(R Z1177 u95 95),(R (R Z2275 u106 106) u124 124),Z2850⟩,⟨⟨(R u7 Z714 7),Z4156,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1375,Z2435,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z156,Z3322,Z156,Z156⟩,(R u26 Z882 26),(R Z1841 u164 164),Z2645⟩,⟨⟨Z387,Z3704,Z387,Z387⟩,Z1023,Z2056,Z2770⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4012,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1201,Z2325,(R (R Z2884 u64 64) u184 184)⟩,⟨Z761,(R (R Z1446 u90 90) u124 124),Z2472,Z3105⟩⟩,⟨⟨⟨Z185,Z3388,Z185,Z185⟩,Z924,Z1869,(R u60 Z2661 60)⟩,⟨⟨Z440,Z3818,Z440,Z440⟩,(R (R Z1097 u30 30) u150 150),(R Z2193 u171 171),Z2793⟩,⟨⟨Z596,Z4073,Z596,Z596⟩,Z1224,Z2371,Z2909⟩,⟨Z781,(R Z1574 u29 29),(R u57 Z2497 57),Z3166⟩⟩,⟨⟨⟨Z290,Z3500,Z290,Z290⟩,Z961,(R u37 Z1911 37),Z2692⟩,⟨⟨Z499,Z3952,Z499,Z499⟩,(R Z1127 u94 94),(R u60 Z2229 60),Z2813⟩,⟨⟨(R (R Z675 u30 30) u142 142),(R (R Z4135 u42 42) u106 106),(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R u121 (R u93 Z1274 93) 121),(R Z2404 u39 39),(R u121 Z2933 121)⟩,⟨Z803,(R (R Z1655 u94 94) u95 95),(R (R Z2562 u58 58) u178 178),Z3225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447921 ok2447921)
