import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117658213859356) (lf 155653) (lf 155653)) (lf 123708011454621) (lf 12175328519692063703106) (lf 69826438324327)) (node (node (lf 7379454313395251101828) (lf 1695811) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716168335497) (lf 6241689621) (lf 8523833435)) (node (lf 86321931657349) (lf 132503030833297) (lf 1135028616763637916) (lf 3162395)) (node (lf 33537319477269) (lf 35738154827808) (lf 1071984270166769830) (lf 3219847))) (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 2751766533) (lf 7315497029) (lf 1974385)) (node (node (lf 1433745) (lf 13422420040) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 999917878962077846) (lf 572024230805094494)) (node (lf 100615582834835) (lf 4026941460) (lf 140202833862871) (lf 3260721)) (node (lf 1302559) (lf 4899512325) (lf 128108608659625) (lf 1105987))) (node (node (node (lf 7231862348606289805445) (lf 15436447846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613411) (lf 909391) (lf 9445818464107210014896)) (node (node (lf 14026940557) (lf 16107044943) (lf 14026940557) (lf 14026940557)) (lf 7449468967) (lf 14967087323) (lf 141303419248833)) (node (lf 17593863946248) (lf 105565532897432) (lf 123710025212121) (lf 3342663)) (node (lf 1826975) (lf 7896134315035445444742) (lf 7449960547) (lf 16107044871))) (node (node (node (lf 40134926016521) (lf 139650191573046) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360931) (lf 123709085556881) (lf 2072805)) (node (node (lf 84672462880915) (lf 139653010145376) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446953) (lf 68725987057693) (lf 3350935)) (node (lf 7969822186296669536392) (lf 17114341559) (lf 15906676933) (lf 3318163)) (node (lf 53330676293657) (lf 128106595147913) (lf 139104396091621) (lf 117657945423896)))) (node (node (node (node (lf 548899) (lf 131951865233436) (lf 548899) (lf 548899)) (lf 123708011454609) (lf 1925325) (lf 132507192090855)) (node (node (lf 95118293049477) (lf 15033172035) (lf 95118293049477) (lf 95118293049477)) (lf 8560081976655523119240) (lf 50583038361620) (lf 68727732019261)) (node (lf 85772108734596) (lf 132504104607889) (lf 69825498701915) (lf 3211553)) (node (lf 2213753419977885646860) (lf 17248559265) (lf 7584161895) (lf 10469212167))) (node (node (node (lf 4630683653) (lf 138549740404776) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 15906513101) (lf 62129722499121)) (node (node (lf 3288473613) (lf 126457259802696) (lf 3288473613) (lf 3288473613)) (lf 130304007577765) (lf 122060220711062) (lf 69826908110942)) (node (lf 118209782161559) (lf 30239925518358) (lf 122610245099679) (lf 3195197)) (node (lf 2080595991) (lf 125907571875973) (lf 132506789388489) (lf 647175))) (node (node (node (lf 319495) (lf 105565330604086) (lf 319495) (lf 319495)) (lf 30239724199971) (lf 1958095) (lf 9445818463007429755056)) (node (node (lf 14027071633) (lf 17046683727) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 1810525) (lf 1157564758318907584)) (node (lf 119307817394327) (lf 1392794) (lf 123709890896033) (lf 3260747)) (node (lf 53328528793629) (lf 44535120453701) (lf 16040943787) (lf 17046683655))) (node (node (node (lf 79791760605864921497911300) (lf 12885549120) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6715398561535624495238) (lf 132505178546321) (lf 974935)) (node (node (lf 1946329107) (lf 17047519358) (lf 1946329107) (lf 1946329107)) (lf 11216124826914795094032) (lf 68725718491165) (lf 3293449)) (node (lf 1270064574955225115) (lf 1499295) (lf 1062977070777794724) (lf 3342691)) (node (lf 87046201075363972919820304) (lf 8560262142083443769540) (lf 139104396091565) (lf 131951596797976)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 6644080675) (lf 1925315) (lf 132507192058031)) (node (node (lf 385041) (lf 15435874371) (lf 385041) (lf 385041)) (lf 1400875) (lf 531476438915366982) (lf 68727664902204)) (node (lf 47832447000599) (lf 417827) (lf 69825364451415) (lf 3178789)) (node (lf 121506572230797) (lf 565315) (lf 7047274537) (lf 1409031))) (node (node (node (lf 11074084997) (lf 1409091) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 13758931085) (lf 508966138500743216)) (node (node (lf 5435957257) (lf 14362001487) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907620) (lf 123709622395033) (lf 141304359002337)) (node (lf 118209782210711) (lf 64874877337622) (lf 53332690051153) (lf 3178821)) (node (lf 10805829787) (lf 1026930679425286276) (lf 1080992019110461608) (lf 14362001415))) (node (node (node (lf 1368199) (lf 12214460470) (lf 1368199) (lf 1368199)) (lf 88859811084653856798556166) (lf 53331750395921) (lf 974899)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 1433767) (lf 8389369947) (lf 3195139)) (node (lf 101715094446217) (lf 8389107741) (lf 9445746397716005126304) (lf 3211601)) (node (lf 18143888220177) (lf 360328107062231048) (lf 68727060930637) (lf 11543969816))) (node (node (node (lf 110511187370117) (lf 15302393920) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663461) (lf 8855378520966094717072) (lf 8523800631)) (node (node (lf 1946361877) (lf 138554572243056) (lf 1946361877) (lf 1946361877)) (lf 106114751783081) (lf 139103053766813) (lf 3244303)) (node (lf 10537361555) (lf 17114259631) (lf 61029808136231) (lf 3211631)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 130307497500845) (lf 11544002588)))) (node (node (node (node (lf 1335443) (lf 109962437656616) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 5436448837) (lf 140203773452463)) (node (node (lf 647215) (lf 16912449603) (lf 647215) (lf 647215)) (lf 11611234467) (lf 122610110881991) (lf 16980484317)) (node (lf 84022336846697872777953286) (lf 4094058533) (lf 105785658223678075989245982) (lf 3227943)) (node (lf 990879889489084564) (lf 1614019) (lf 62129453998121) (lf 12885426183))) (node (node (node (lf 13221601413) (lf 1695916) (lf 13221601413) (lf 13221601413)) (lf 1026915284316102788) (lf 1695823) (lf 141303419347153)) (node (node (lf 2951695242168969035784) (lf 1867855) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1062946280693858444) (lf 123159866572952) (lf 141304358772929)) (node (lf 18143619768341) (lf 106115288719513) (lf 53332622934096) (lf 3211591)) (node (lf 1302683) (lf 98530627489893313900199942) (lf 1925227) (lf 1867783))) (node (node (node (lf 40133852209157) (lf 15302311990) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 62128917192721) (lf 811091)) (node (node (lf 3025491222364862709779) (lf 15302656096) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416622121) (lf 8389402717) (lf 3260675)) (node (lf 119309428007049) (lf 1581215) (lf 6913024035) (lf 3162463)) (node (lf 53328528777233) (lf 114912455614661) (lf 132507057873069) (lf 13087473688))) (node (node (node (lf 110512261177481) (lf 139650862661696) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277372964) (lf 679955) (lf 8523849851)) (node (lf 1946329093) (lf 97318390276241) (lf 139103053652125) (lf 3211543)) (node (lf 120407194820755) (lf 35738221944865) (lf 4353927054535982366758) (lf 3309935)) (node (lf 106113677893785) (lf 876621) (lf 69826572574827) (lf 13087506460))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (lf 106113677861009) (lf 1695949) (lf 69826438324271)) (node (node (lf 86321394720901) (lf 1695939) (lf 86321394720901) (lf 86321394720901)) (lf 128105521160357) (lf 6174687300) (lf 13946306041455445885018)) (node (lf 85772108734610) (lf 106114751733905) (lf 1135030266232406172) (lf 3244315)) (node (lf 51129505521685) (lf 12953526449) (lf 127558852591782) (lf 3277179))) (node (node (node (lf 2483101701) (lf 15302197288) (lf 2483101701) (lf 2483101701)) (lf 1315073083908046852) (lf 7315628109) (lf 62129856946257)) (node (node (lf 1433735) (lf 13893173320) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 122060287959190) (lf 69827176611950)) (node (lf 118207768879251) (lf 3355738132) (lf 123710025162911) (lf 3309873)) (node (lf 2214846491) (lf 11953832472922519257092) (lf 132506789404873) (lf 1597575))) (node (node (node (lf 1105927) (lf 16107536496) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 1712335) (lf 8892402629997261095088)) (node (node (lf 10805715081) (lf 16107823216) (lf 10805715081) (lf 10805715081)) (lf 495422350444281894) (lf 14832853147) (lf 1157564759124345056)) (node (lf 17593863929864) (lf 101717040758936) (lf 123710025212113) (lf 3162443)) (node (lf 1318945) (lf 8486430125394151096454) (lf 8255299691) (lf 16107233392))) (node (node (node (lf 40134926082057) (lf 12885450816) (lf 40134926082057) (lf 40134926082057)) (lf 127005338427555) (lf 132505178579089) (lf 2064612)) (node (node (lf 1220629) (lf 15436906598) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 8389369933) (lf 3178761)) (node (lf 7969822190145161576584) (lf 17114341551) (lf 15906676901) (lf 3342687)) (node (lf 53330676293649) (lf 128107132035269) (lf 132507057823949) (lf 123155503644696)))) (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624773776) (lf 1794255) (lf 140203907735787)) (node (node (lf 112711552966797) (lf 15033983072) (lf 112711552966797) (lf 112711552966797)) (lf 8560118005452542083208) (lf 6174572564) (lf 68727731888189)) (node (lf 1237015) (lf 7084346957107568115856) (lf 69825498701911) (lf 3244321)) (node (lf 3394345040695296950284) (lf 141300197695665) (lf 62129454243913) (lf 10470088732))) (node (node (node (lf 4630814725) (lf 139649252048936) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 14027432077) (lf 508967238281003088)) (node (node (lf 5435957261) (lf 131954818023496) (lf 5435957261) (lf 5435957261)) (lf 130304007577741) (lf 123709622509769) (lf 17114718431)) (node (lf 100615985488019) (lf 64874877435942) (lf 9371954918371161129118) (lf 3244349)) (node (lf 6375596059) (lf 125907840311429) (lf 132506789388457) (lf 1695751))) (node (node (node (lf 581639) (lf 12214362166) (lf 581639) (lf 581639)) (lf 56628540137507) (lf 1712209) (lf 1007735)) (node (node (lf 14027202705) (lf 17047347326) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 6510321755) (lf 1157563658807279808)) (node (lf 101715094462601) (lf 4362575901) (lf 9445746397716005191888) (lf 3293515)) (node (lf 35736342749209) (lf 40136939708425) (lf 130857723322538) (lf 17046757502))) (node (node (node (lf 84122371432581) (lf 13893107776) (lf 84122371432581) (lf 84122371432581)) (lf 8486285992611741450374) (lf 132506252353681) (lf 974903)) (node (node (lf 1946329107) (lf 131956831289446) (lf 1946329107) (lf 1946329107)) (lf 97318524526761) (lf 105181121531399715726917660) (lf 3326217)) (node (lf 1270064574955216914) (lf 2089143) (lf 1892455) (lf 3178861)) (node (lf 88521357631641) (lf 7969930299079227113608) (lf 132507057627309) (lf 138548666662936)))) (node (node (node (node (lf 1597573) (lf 105564391079976) (lf 1597573) (lf 1597573)) (lf 6644097059) (lf 1925339) (lf 140203907735727)) (node (node (lf 647185) (lf 15436636262) (lf 647185) (lf 647185)) (lf 96218878664867) (lf 531476438915366934) (lf 68727664771132)) (node (lf 30238650327059) (lf 417811) (lf 69825364418591) (lf 3227941)) (node (lf 121506840682637) (lf 581699) (lf 57731273269289) (lf 1409159))) (node (node (node (lf 13221568645) (lf 1597612) (lf 13221568645) (lf 13221568645)) (lf 1026915284316102818) (lf 15906611405) (lf 132507192107241)) (node (node (lf 3288604689) (lf 14362992726) (lf 3288604689) (lf 3288604689)) (lf 8707655931444491223180) (lf 123159866687688) (lf 141304359002305)) (node (lf 6715326495144419672198) (lf 12416639127) (lf 53332690051105) (lf 3195205)) (node (lf 10805829783) (lf 1026932878448541828) (lf 1049465172316979368) (lf 14362402902))) (node (node (node (lf 1630343) (lf 13893025846) (lf 1630343) (lf 1630343)) (lf 88859811120685952352403462) (lf 62128917192777) (lf 1007715)) (node (node (lf 5570207763) (lf 131955757547606) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 6241869853) (lf 3219847)) (node (lf 119309428007061) (lf 1423205656265465884) (lf 9445746397715736690848) (lf 3342673)) (node (lf 35736342732825) (lf 468414498119122952) (lf 1639371844329750604) (lf 100065759117336))) (node (node (node (lf 110512261111941) (lf 126456722931776) (lf 110512261111941) (lf 110512261111941)) (lf 22542605918217) (lf 8855446076609906966672) (lf 7986798679)) (node (node (lf 1946361877) (lf 139654083887216) (lf 1946361877) (lf 1946361877)) (lf 132503030849705) (lf 139103322218701) (lf 3260687)) (node (lf 120407060603027) (lf 17114259615) (lf 4353927054535982596166) (lf 3244399)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 139104127393965) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 11274936360) (lf 1597587) (lf 1597587)) (lf 93469629776035) (lf 6241787981) (lf 9372026984762365821102)) (node (node (lf 9961593105864873607174) (lf 16913031292) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 119311441649815) (lf 140754468831452)) (node (lf 84023517438318590189256710) (lf 4094058517) (lf 123710025195735) (lf 3309863)) (node (lf 990879889489084556) (lf 1630403) (lf 7047028777) (lf 12886007872))) (node (node (node (lf 11074183301) (lf 14362706006) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 663631) (lf 141303419314385)) (node (node (lf 9731940489) (lf 1867983) (lf 9731940489) (lf 9731940489)) (lf 1433647) (lf 1794139) (lf 141304224686305)) (node (lf 13745439023113) (lf 101717107875993) (lf 53332622934048) (lf 3227975)) (node (lf 14966579355) (lf 98531217785703672605851654) (lf 7449976939) (lf 1867911))) (node (node (node (lf 40134925950981) (lf 126456051843126) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 101553901283135817486237712) (lf 811059)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 6510321693) (lf 3285391)) (node (lf 6789122479188201341064) (lf 2089153) (lf 7181459491) (lf 3211615)) (node (lf 53330676293661) (lf 110514274869385) (lf 139104127639781) (lf 109961363914776))) (node (node (node (lf 110512261243017) (lf 13422362691) (lf 110512261243017) (lf 110512261243017)) (lf 468396903785332744) (lf 6107619411) (lf 8389615723)) (node (lf 237589) (lf 132503030833321) (lf 1135030266232520908) (lf 3227927)) (node (lf 14698111123) (lf 4362567728) (lf 4353927053985891008550) (lf 3342703)) (node (lf 123705863938201) (lf 745551) (lf 69826572574823) (lf 109961632350236))))) (node (node (node (node (node (lf 286727) (lf 15302098972) (lf 286727) (lf 286727)) (lf 123705863905425) (lf 1679555) (lf 69826438291503)) (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (lf 6789194545579406164104) (lf 6174687252) (lf 2072701)) (node (lf 83572884127876) (lf 132504104607913) (lf 1826911) (lf 3326235)) (node (lf 51131384602653) (lf 17248559289) (lf 130857387475110) (lf 10200743943))) (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 14027432133) (lf 62129856946225)) (node (node (lf 927837191354318982) (lf 123158724870216) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125901) (lf 118761685827734) (lf 69827176611934)) (node (lf 100615985504407) (lf 4026826772) (lf 140202833862815) (lf 3326257)) (node (lf 2214846487) (lf 125907840344261) (lf 132506789404841) (lf 13422362631))) (node (node (node (lf 73735) (lf 16912842876) (lf 73735) (lf 73735)) (lf 56628003282983) (lf 1695943) (lf 9445818464107209818288)) (node (node (lf 11879456905) (lf 16912449615) (lf 11879456905) (lf 11879456905)) (lf 11879702695) (lf 14967070875) (lf 1157564759124345024)) (node (lf 101715094462613) (lf 105565532782744) (lf 123709890961617) (lf 3195211)) (node (lf 18144022470681) (lf 8486466157489704943750) (lf 16040960235) (lf 16912449543))) (node (node (node (lf 79790579942186610048679940) (lf 13087801408) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875298467) (lf 132506252353737) (lf 1040503)) (node (node (lf 1677893651) (lf 16107995248) (lf 1677893651) (lf 1677893651)) (lf 62126769446929) (lf 6241755165) (lf 3211529)) (node (lf 7969822190145161560200) (lf 17114341535) (lf 130307497435301) (lf 3228003)) (node (lf 87045020344130017658339344) (lf 128107668906181) (lf 132507057823917) (lf 15302066200)))) (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 1925327) (lf 132507192090799)) (node (node (lf 918820095555379332) (lf 1867843) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123400) (lf 1761367) (lf 68726792364093)) (node (lf 30238247673875) (lf 8855301943827497287824) (lf 53332690001951) (lf 3277089)) (node (lf 86322065875085) (lf 1153027619828400288) (lf 62129454243881) (lf 11274616839))) (node (node (node (lf 9463472261) (lf 12215222326) (lf 9463472261) (lf 9463472261)) (lf 125905692598437) (lf 14832738501) (lf 508967238281003056)) (node (node (lf 2214731785) (lf 138551887888456) (lf 2214731785) (lf 2214731785)) (lf 130303739076749) (lf 123709622509721) (lf 140754603065566)) (node (lf 118208171532435) (lf 64874877435926) (lf 9371950412022486253726) (lf 3309885)) (node (lf 6375596055) (lf 1026932878649893058) (lf 128108474212521) (lf 1105999))) (node (node (node (lf 1122439) (lf 13087719478) (lf 1122439) (lf 1122439)) (lf 56628540203047) (lf 53331750395977) (lf 974947)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433771) (lf 68725987057755) (lf 3162371)) (node (lf 119307280507017) (lf 8389140541) (lf 8302034753247350751392) (lf 3342667)) (node (lf 53328528793625) (lf 44535120437257) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707295297670) (lf 8855446076609906966728) (lf 8523800679)) (node (node (lf 172051) (lf 138553901154406) (lf 172051) (lf 172051)) (lf 106114751783085) (lf 139103322218715) (lf 3162383)) (node (lf 87421711769747) (lf 2089135) (lf 61029808365607) (lf 3244397)) (node (lf 106113677910173) (lf 8560226109437932765320) (lf 139104127590605) (lf 139648178307096)))) (node (node (node (node (lf 1204359) (lf 11274838056) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 1053962173398220994) (lf 140203773485287)) (node (node (lf 385055) (lf 16107044931) (lf 385055) (lf 385055)) (lf 11745468587) (lf 531472590289027094) (lf 68726725247036)) (node (lf 47832446984211) (lf 3691405347) (lf 105784551419033653416149022) (lf 3309861)) (node (lf 121506572181645) (lf 680003) (lf 7584161865) (lf 12214255623))) (node (node (node (lf 10000375941) (lf 13423181896) (lf 10000375941) (lf 10000375941)) (lf 1026913085091496068) (lf 14832738445) (lf 141303419363561)) (node (node (lf 5436088337) (lf 15033172047) (lf 5436088337) (lf 5436088337)) (lf 1062946280693907596) (lf 123159866687640) (lf 141304358904033)) (node (lf 7896026205551422750854) (lf 101167352037526) (lf 53332689952801) (lf 3227973)) (node (lf 1319071) (lf 1630279) (lf 1080992019110232232) (lf 15033171975))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 53331750363153) (lf 1007699)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 1958063) (lf 68725718605853) (lf 3227907)) (node (lf 101715631349897) (lf 1581239) (lf 9445746396616225063072) (lf 3178845)) (node (lf 53328528777241) (lf 468418346611163144) (lf 1639378441399517260) (lf 105563317338136))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663433) (lf 712787) (lf 7986798647)) (node (node (lf 1677893637) (lf 139654889193596) (lf 1677893637) (lf 1677893637)) (lf 132504104607919) (lf 123709890863261) (lf 3293455)) (node (lf 14698127515) (lf 1144019870683611294) (lf 4353927054535982596134) (lf 3260783)) (node (lf 123708011454623) (lf 647245) (lf 1957999) (lf 105563585773596)))) (node (node (node (node (lf 1597603) (lf 13892911144) (lf 1597603) (lf 1597603)) (lf 1351717) (lf 7315529805) (lf 9372026984762097385646)) (node (node (lf 1187975) (lf 17046683715) (lf 1187975) (lf 1187975)) (lf 15772000427) (lf 122609976533143) (lf 2089087)) (node (lf 84023517546408279781031942) (lf 4093943829) (lf 140202833862875) (lf 3326247)) (node (lf 990878240020267148) (lf 1613893) (lf 132506789404901) (lf 548871))) (node (node (node (lf 13221666949) (lf 15033794656) (lf 13221666949) (lf 13221666949)) (lf 25841275035683) (lf 647239) (lf 141303419314353)) (node (node (lf 10805715085) (lf 15435874383) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 6376104027) (lf 141304224686273)) (node (lf 17593863946260) (lf 106115288604825) (lf 53332622835744) (lf 3260743)) (node (lf 1302679) (lf 98531217821735768159698950) (lf 7315742819) (lf 15435874311))) (node (node (node (lf 22541666230281) (lf 131953610063926) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 123709085556937) (lf 679987)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 68725987057741) (lf 3293443)) (node (lf 7969714099905612644488) (lf 12953510063) (lf 13060772241828601151522) (lf 3244383)) (node (lf 35736342700049) (lf 128107132035271) (lf 130307900350637) (lf 10201194520))) (node (node (node (lf 6198790635083801870468) (lf 13423370312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 468400752277372936) (lf 6241804309) (lf 8389615707)) (node (lf 172037) (lf 106114751766673) (lf 1008927827197264028) (lf 3277079)) (node (lf 981871590655615122) (lf 4362567712) (lf 130857454854342) (lf 3252619)) (node (lf 106113677893777) (lf 876623) (lf 62129856897071) (lf 10469629980))))) (node (node (node (node (node (lf 286739) (lf 126454307012636) (lf 286739) (lf 286739)) (lf 123708011454617) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123428) (lf 5503483924) (lf 68727732019293)) (node (lf 85771907383428) (lf 132503030800529) (lf 53332690034775) (lf 3178785)) (node (lf 51131384569869) (lf 17248559281) (lf 1908841) (lf 10201653272))) (node (node (node (lf 2483200005) (lf 131952670539816) (lf 2483200005) (lf 2483200005)) (lf 125905424130211) (lf 14832771277) (lf 62129856716849)) (node (node (lf 1187857) (lf 15302459464) (lf 1187857) (lf 1187857)) (lf 97318390243469) (lf 999917878962077846) (lf 69827176546398)) (node (lf 118208171548823) (lf 1499191) (lf 140202699612375) (lf 3178813)) (node (lf 6375612447) (lf 112713432342661) (lf 128108608430249) (lf 13422878792))) (node (node (node (lf 188423) (lf 17047060606) (lf 188423) (lf 188423)) (lf 56628540153895) (lf 1827023) (lf 9445818464106941382832)) (node (node (lf 11879587985) (lf 16913129596) (lf 11879587985) (lf 11879587985)) (lf 1450159) (lf 122060556427418) (lf 1157564759124213952)) (node (lf 119307280507029) (lf 1400987) (lf 141302345474265) (lf 3244363)) (node (lf 35736342749213) (lf 1646665) (lf 15906726059) (lf 16912539772))) (node (node (node (lf 79791760533807327459983364) (lf 109964048269376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875364007) (lf 123709085524113) (lf 974951)) (node (node (lf 1677893651) (lf 16913301628) (lf 1677893651) (lf 1677893651)) (lf 11215908654132681310224) (lf 8389369885) (lf 3227913)) (node (lf 1269787) (lf 1499311) (lf 15369543845) (lf 3309923)) (node (lf 87046200935750735069642768) (lf 128107668971721) (lf 139104396091597) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 11544100904) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 1794243) (lf 140203907735783)) (node (node (lf 253969) (lf 1867971) (lf 253969) (lf 253969)) (lf 8560118009301034107016) (lf 52232641372183) (lf 68727664902236)) (node (lf 30238650343447) (lf 450611) (lf 69825498701855) (lf 3326241)) (node (lf 121506572230805) (lf 1597507) (lf 7047274569) (lf 11275395112))) (node (node (node (lf 10000343173) (lf 12886310976) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 15906480325) (lf 508967238012370992)) (node (node (lf 3288473609) (lf 139651399532616) (lf 3288473609) (lf 3288473609)) (lf 792728653582860428) (lf 119311441666201) (lf 141304359002353)) (node (lf 118209782145171) (lf 531454995955236886) (lf 1843297) (lf 3350935)) (node (lf 423355959239458838) (lf 918844288368394372) (lf 132506789159081) (lf 1695879))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (lf 88858040197222780681601030) (lf 62128917192781) (lf 974931)) (node (node (lf 1204243) (lf 15302574166) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 53332555816989) (lf 3187075)) (node (lf 119307817394325) (lf 68723839311901) (lf 9445746397716005191840) (lf 3178833)) (node (lf 53330676293663) (lf 468418346611163204) (lf 68727060930667) (lf 92369177608216))) (node (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 8265082710607389065360) (lf 8523800663)) (node (node (lf 15944596496389) (lf 139653412798566) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849709) (lf 123709890977949) (lf 3211535)) (node (lf 10671595675) (lf 2089119) (lf 56631493189671) (lf 3309933)) (node (lf 123705863954589) (lf 8560262138234951729288) (lf 139104127590573) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 1679437) (lf 131407411994799)) (node (node (lf 647199) (lf 16107724912) (lf 647199) (lf 647199)) (lf 129204361732267) (lf 531476438915268630) (lf 141304224653533)) (node (lf 47832447049751) (lf 3691405331) (lf 105785658228184424664121374) (lf 3211559)) (node (lf 720662262378037388) (lf 811075) (lf 7584161833) (lf 12214919222))) (node (node (node (lf 11074117765) (lf 1409103) (lf 11074117765) (lf 11074117765)) (lf 1026915284114751620) (lf 8707854109071898083468) (lf 132507192074417)) (node (node (lf 5436219409) (lf 15034081376) (lf 5436219409) (lf 5436219409)) (lf 1062944631225090188) (lf 119311374549144) (lf 141304358904001)) (node (lf 1253401) (lf 106115288719529) (lf 53332555735073) (lf 3342661)) (node (lf 10671579287) (lf 56630687899719) (lf 1080992018976014504) (lf 15033491552))) (node (node (node (lf 22541666164741) (lf 123157516910646) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 62127843385361) (lf 1007667)) (node (node (lf 3422740499) (lf 139652339056726) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 6510321741) (lf 3252619)) (node (lf 119309428072601) (lf 1581231) (lf 7181492323) (lf 3277149)) (node (lf 35736342732817) (lf 468418346611146760) (lf 139104396091627) (lf 10201096216))) (node (node (node (lf 110511187435657) (lf 138551351017536) (lf 110511187435657) (lf 110511187435657)) (lf 26940786647049) (lf 745555) (lf 7986667575)) (node (lf 204821) (lf 106114751766697) (lf 139103322218653) (lf 3326223)) (node (lf 10671579283) (lf 1581121) (lf 4353900032388126785574) (lf 3285391)) (node (lf 88521223381137) (lf 745549) (lf 62129856929895) (lf 10469531676)))) (node (node (node (node (lf 873787397950718084) (lf 117659019165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766563) (lf 6241755205) (lf 9372022478413690945710)) (node (node (lf 1302673) (lf 17047249022) (lf 1302673) (lf 1302673)) (lf 15771984035) (lf 122060287959238) (lf 69827243663455)) (node (lf 87421443301523) (lf 4026941476) (lf 123710025195679) (lf 3178801)) (node (lf 990879889489035404) (lf 5167980613) (lf 128108608659657) (lf 1597447))) (node (node (node (lf 13221798021) (lf 1867948) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 778319) (lf 9445818464107210014928)) (node (node (lf 11879456909) (lf 15436734566) (lf 11879456909) (lf 11879456909)) (lf 7449485359) (lf 8255168603) (lf 141304224555201)) (node (lf 13745371906056) (lf 105565532897448) (lf 53332488618016) (lf 3293511)) (node (lf 14966579351) (lf 127008023060679) (lf 8255283307) (lf 15436144742))) (node (node (node (lf 40133852274697) (lf 138550679928886) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 132506252353741) (lf 549504032302579762)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 53332555702301) (lf 3326211)) (node (lf 7969822190145161576596) (lf 12953510047) (lf 15906709733) (lf 3277151)) (node (lf 53328528744465) (lf 128107668906183) (lf 139104127639725) (lf 13892780056))) (node (node (node (lf 7379382255801213173892) (lf 647235) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468400752277356552) (lf 5570600981) (lf 8523833451)) (node (lf 86321931657363) (lf 132504104607917) (lf 1135030266232520860) (lf 3326231)) (node (lf 1286173) (lf 4362469408) (lf 130857454854310) (lf 3187075)) (node (lf 123705863938193) (lf 876635) (lf 69826572574767) (lf 13892812828))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102448a4a9f809a056a54ec4490886191a54dc6930caa120a54cc47509292a5e202840f09f52a5612e86190afd2a4e4dd831e8a0716742bf44ff8a06101c27f4a918ca20c82547c6790d252a360858a8b8a0a128a544c087150e007c036822b019a0abc230829d08292a1e1128299055d2a1614c821a95070874112822b123a007c071817103312a061838a7f80f20a3253ec9bb0641141e23d8507092129ee19586570d1d29e633c86a494eb021c53a4a77936e270c53ac1f7033d29ce33e867b080129c63bf86cd001529be3be873494d30af431646cb81ee03ec0f2462990de21d434286cb0c5229a2536c25f14d701ec1464a6989b211d4334879b10d621a443187990a7214fc523850b0a1a03dc07680fd01f621e41b6836f06d6029442480a7061e0cac0f2870b0e1a1df43bb86d50de6002c124809a8c531364434886308a6113c4ef862914d2204c43888670b5a136423a886910c6113c4ef85cd105e08b42b4839d090529a626c84750cd221a44318597144a03dc07e80fb0906299c21085cf14d6141c53484010bea1d1c317877d08a61cd41d14a6b939614e429d81a508a611641d181e50e661e043844a698a0a142c356887894cf136431884530832277a532c10d027d1b9e3be86e694c7183c2be495992b2026a530c0fb147b28f41904a5f8bd20ae252ec4e10d25296e406834b10f129661a6887894af1d342004a5581e20c82529c45507a925de19a82d112ed29463e588cb136d293e07b8142949b050c1918055043a0a12525c07b07dd162e2c583a1149215dc2b9824b0bee246a524c5570ab2246a523c4d9090929161df857c948719542424a41821e04344914a3f864628f632e8484947714142544a39847609f251bc1110cee0cb251ac2fd05da0292519c48f07a91c7e173871f013528c60ea853e945f17d43224a2d8dde026a515c08b056d28a62f98a08944f136c2424a2588ea1212509c0f31425288e229853e944304bc19a4a1f8cd6218250ec7470801286e23a8482943304a42524a178a6604f250ac1e10279284e0ea8a1180c6050a507c66711dd283607b8486941703dc1914749860a192236dc4010db61d22504c08b0571281e031813e940b17944f7856894070a7415b494983e62522500c59908a60f524ffc129066927f61df859f0b0524d633a893493f7168414349f9808e012419749f78cde27d633c89a2847303dc19242338466004411c49f381ba130c0be49f1818e02924f7c2310452007a4f6c127094527ae30585d70c7d27a628d849e93cf070c1be49e58bea15fa179c2f30149278e1ce897293c30c2417a80a48593031c16480a493bf1a3c32a867d0cf61214241840101fa27761d187430efe1cc2367c6cf0e8610024edc5fb0a161a9a4ecc32d06560454126824b1245275e3c086d093ab0b9422c863093a70f142d383c093a319e434849038b8a0b5430d458d8ce217ec2c68902939f110c2248642939b02bc056837e837706ec262852a939711d424949c987a602c41e749c786421aa632e848680ff0a1c144833b005a02ec03f46a78d52192c35349c58ca2195c35249c3810e26da4e0c61305e6191a4dfc1f903f621ba4dec2eb0509269e25889a69377195c34949b98a4602924dbc367136b0da405242f185e20b4414649b3877e12a24d8c295014926be0b880e0935b1d14200490f86da243a4d5c4d9091526a614c8348934f07ec0ae49a588021b86370874c92f70d5c4bd49a38a161a924c8c349036a26424d0c2eb0149267e27b81fb08ca12c42aa499d86c60d94052499b851a0854147499989b214fa4cbc34d0fd526561a6884493270bec116828e93230b34052498f844e0a2a4c6c34b0649262e12f828a9313131c20a497d896212bc4be49878dfa1cf63bb873c930b0efc25249838caa1a4a12ac2550511260612b833492ff007c1cc839b07dd25f64b988cc8767100c4418443088a0ecc1f6497b86b202924bcc2c712ef06d4052497585e2029211bc28f051a085411b497388ea121a4b8c5e505fe25be23286c10c9125b64b682f705f621d24b6c82f060a210a4b5c22d0b5a0a224b4c22d0509259e26d848a92cb0cf417b828492c711941f8496190e2081c46c495f8962081c0b1495d8bfa17dc4adc09b0802256637787810e89255e26d81db0a7525562d0857e92a706e42634951848e15d24a7c5e506020ae40608648929b13d427784149297139c3494949840a02924a3c5911151244e1b08912928b026c03486ed0efe1b8a4a1c5cd09921a524a0c741127f026c37086f6927b021c066493b823e038249cc21904d924de0fa8209014924d6123832a9267087418f4913867a0d9418280a500ea244a498c39d090d24be33a8902925b07841be492b88d61542494c0870571249e33088a6924b076c1be49238016026c36887810ddd1b5e00586d70da924861878320923f042c196491d861e0c8a48dc00b0802246636a89178efa1d1a48ac4130a01244e146828f042a09b2488c33d0719243e1b780a4921b03ec190490b81360ba438fc6ed0efe1c7a484c3470569241e0ff81ef014924162d2825f05191046208801e8da71bbc37886d30dae1b4437d800b047e0462481c2470aea196c19549018222125247fc24d0bfa15d247ec1170a1a23ee249865d065923e622784df0a7d23de471858911c9) (q (ReplayFast.packedGroup 6 0x13fc55b82fd00ee021c066842709f6130c0cb868515ee13fa178c4c912e20bc45588a67009a1a145728aff12f52c06107802b14812bfe264897105e22ac434284ff05fe07f4578c08715ee065c2618af112112ac641687d101ee247410e8485091619541ce868f0b9a20fc2d4856894cf25c4178868515ca13fc2648ab114cd2bf6347821d0b9a0ae257dc0f715f3087451f4af78992038c0ca8a3f090a087432a82b915eb17343474a6792f61e5c3c380f7123a08743dd848b0bca16a45334af3843a2472558c2ff03fa0eca50fc665143d0bc64b882f1009a01dc576493d94ce122a178c97105e224f4416883d101e19ac55889f510752ac61878685156224d442049f586b627d4423493d92e21a1455b84ff05fe24f4579804f0f2e05740718195123a087415c85e50f752bce3428ab705fe13fc1d98aec95e310cc27d4aef843a0ae2576c68515ca25ea558c5a315612bae1878934927b1a144b884ff156e0bfc1d9813715ca12bc49e4ae58806102c27d49b98cd219ac42a493d86b61a144dc8ae912f61f2c3db850b0f650ece234893c85e31a1455b8137152e13fc18285af067a0a34147899b047601441c682f10d6e26e41d9882d15bf0c3c19543b38b5e264c11583b3003e03fc0ad81bd01be029454ec087032d25c634286c108ca0d6c56f8a9d12e22b9409b8ab709622bac4dc855300ee14145744ae585fe1b04264834315da2bbc1008af115ca29f2578c3510f1625ea577c2ff0d820e32576c20907192bae17f84650d821a1409b8ab7096226e42a9850509822b9c574ca790f9625ea573c0cd086a021c28049718d0a16bc4b8866295cb03ec571c0f70f992b7e1ad88470cca19e441c8833106211943608621078e132454783510fe208044a6868f0b722b7c41d84ab0aa62b8628286a495bf11d450d8485084203f42e983a314de1db256ec04f009a1e2c4d3878695b71fcc56cc35114c12b5e07d848495ab18e43f84a9d8806102c54e8ad382fe140254ec46505fe111c54e87ff0b5e08041c6855309620d0a568c60b0bb21912567c351157703ec4904aad89562ab2502c2091339185e07b84848c2303dc512447f905e185c4098849067e11fc438859710ea17942c888730b0e0c3c3cd886b10ca13243428611140a130c2608abb043a27bc565c30f0cd62474071891f01c12aee3358569073a286c43689fd077e08ec254810b065d184630b881310920cfc23f88710b2221cc417859710ea17942c3866b0f3613242138abb04522b2c307861110f209a44fe858310da0ed423a8a8f06a21fd427a84910a1621ba565c6430afe0bbc1344a058bca13ec20a84650c12190c1778a05003209a42bf4a058bca28141d4801f0536172a23fcacf01ee1f5407d87f501c611fc25881fb02be2a4e08589df861e1cd6335832c88ff2b3c07d87f501c620bc3cd886b10d2218c1e384c90d0a21bc23f89df0d1e105c32a867909f6120c43c84c3083214fc0e186e5832e021c487447f90e22b3c07b87d501da03f4071830f0cd6218c3cc83c709922b2c549868900ce120c23a886d095e11fc11d824713fa21ca23fc32f04f6042c02a816080cf11fc210865f074616f439987310e6a1e043bf877d0dca1b343b6800b0ba608fc13c827b05c6019a565c0ed01fa0c7410f8acb15352b3e4318799078e132448e821f0442122c242865508f21a3c565c00b08421b7c1d1872f0e6d185e30b85ad10e1299e1ce85688c2f212430b8a66958f06f40704a678cd6299c4178ac7159e03dc3ea807b15952b3e187886b10ca0c8448e8351043a1fd427a84ef082a0a7415b8acd83220d22565c30f01c603ec3fa891f134d2b1e2648a67105e1a14438822d0ad22b1c1ce87d501ee122a564c6550d1d2b1e264822d0ad210b427d84c309821e6c432822d0ad20e741d4848308ea0d244368299095e007c562c1230945299e187866b105e21ac434886310ca13242e6843310e216b411685e50bba21d420a86950d1e0d4432a87f509de21bc242848301ee299c3ea82d700f60a24561c23b06552afe3fa863986a2243230bc8490b0e132430b87d501ee2474242848b043a19541ce88710d1e18a62e685688c2f20bc03d8ac510f2185c439858910ea21c42f28abe8c2f01ec2c3882f0f3621ac43284c90d0a185c4368475090a120c07d839d0fea2b0c21986390c4221c42ee841509de18a231cc433105e1e6c435886510ea25b430785d9082a1304356836d06de18e405281f7010e2a82561c587158620ba562c07b0b0e20bc3cd886b10ca132434286790d1e173455f861710da11d4241839d158721c4560c22d0ad1185e30b8ab0957f20bc3cd88730b1225b4438822d12d60ac414a8938957b04a42514abb885a10cc2b44ab98b5615a24dcc6650cd219ac50788cb113e1f2c3f688d710c2168c2578ab1077e04a430b833913fe129c03b826713712ade0fc820709fd22a62c4859511512ad62fa86a2956312bc1df8ab109f62ace260849e941f19945074aa38216124a30bc4b1077e27a455883f1148a10542a184670c2e2a8c2534ab1885a109c1f44aaf86be0d740524aad8d7214842a9846713392aae40b894d0fdd251e4a3859b0b1e20924a3c94710312aa63c7859b0f4d2a9e07d8a2492eb0c0c4ba437386e20dcc0524aa58252058a551c12701492a8603a80cc922b) (ReplayFast.packedGroup 6 0x20fc187866b0f2620dc418817f15ca064c407861d1086114c51185d10b9e25ec29c81a7014e14240f284010dc21c3a30ec66b107e0c3c30e4a738b36173441f866b106e20c43c8891d148e122c10e8221043e196423c8477073a0e7c00585690dbe167439788410e9a091c2ba85bb0801187633c832b126a1a8c11d861d1081064e19e838d0d8625ec2d5832b00ea08ec146412d8326287c1ad812c94cf1adc30786408e0f1c1c04d46cb81da1a3c34985cf063a10043a387450efa1e0436a870900161b2c11f806104f51b9629c83c90921064e033812d0dca064a4fac7b30a0a1282372c2f705fe0b5c372805100a61edc3d387970f862aa43c7830f08a618bc2fa8585126a1efa4f2c0e302b9064e033812d032612e4372804f00a61edc3c380f7148e11d425287b2832704b437287970dca064c33c89dd86b61f2a0c9c6e503260cf43c7830f00a601441ad89350f961efc4d8c6a3134b17d42c2495994120ebc2b446e58d0a2b944fa897a83271a1427f8af7061e2adc572835906ae27d419680a502162a7a096c06709921e6443188690f362124433886f03261f5407b891d148e122c438821d0caa196423a8477073a0e7c1d0868f10da17342b48587025a0b5c372881300c6281c10f8a4f04fa077c3a1c24314811b962c3866b10d2218c3cc896d0b42288c2e78873039a077c20088ff12b104b634284ff15ca2a5c57b82b90562021c0c88089052a0a6400f80a5025a03820c9c86f099219ac187868509fe05fc5728137032621d42ca8453144614e40e181a710e21b9416b862f0e86204c4348799058e0cac1868243014e257e04d81e50e0f1bb43bf87068e8717d43cd82eb05f202941b78879065617ec11d895510e51b9634284ff0f362a5c57b86e50e8608744f7817115951b9634284ff0f362b9426485cd08661a3c27d867909861b9443c474389fe2b9454b82b90562021c0c88089052a0a6400f893b0149064e342866b061e1e6c5728621032625b418082ef102602941b78871126a0cac43c8873047619e4351861d8b3a27920c9c6210d0a13fc43784c90cd60c3c3cd886910c61e645728af712be204c43885e50326187432a867b148e120c07e80ed073e29cc3a387430efa1dfc36a876b0016174c11f8a7a8c3b13fc57285e50c3a24d42ce887292bf1a1427f84c90cd62bdc176895f0caa120c1ce887112e31794560495f8d0a13fc3cd8ae509921a3c2e6895f0327064c0fb81eb13620ad24afc4ff15ca18763cd82f106de0db405285c7810e11fe484819685e321e436386a30bea1902176c5ab10e1019e26483c708fe0bc44b880670c3a0bb44188837106620e442187d101ee171c4a685b9147e1214245865508ee00ac4ee868e8c3b19443358aad0c7208043f942ed89920bb42e3cad90b8e1f3440487890fee1ff43f780f7147e1214110821f0caa11e423b800b0d1e1b7c2e785d11349171e56c87cd01ee28fc242848b043a19541ce868f0b9a299c40242ed89920bb4426879710a61f4c4a680f7147e2c0c4af42ed8992171c17b82ed15ce2c1402787a300a2014c3c3894d01ee28943d984ab0f760a7425085dd13fa172c290861c960b132417b8b0315cf1f7c57380f7095628944594b0385fa25ea2e3c4c90b8e1e8c3d78aff8f0e253407b8a3f12bf0a74242821d0562195457a45c7840213242e38343071a1ae42a3895f15cf0c3c3ef881d0c2222cc57f88ba92bf08044bd808709922bdc0cb834712120abc2e6821d0d1e28fc33c80f70fd9171e264868512be171a533c5ad0ad1257e22184450fbe03dc242848b08ea0e7445984ab117616b41f445c789de08044bd846700f22b9a033c2f10d0a2adc55685c7105a210c0338679123f0d6c423406789920c3c48f880f0b2e20c43c88137078e1a3c349883f12be019c41d495f94ce0caa48fc33d00f6247c4af45c78d0a2adc2e38aad8cd626e450f879710a62ab257fc445088e1284085832f0476091c4fe88be8b8f171c17e84b10d0a2adc1c3838315fe25ec22384430aa52bfe027804d12bd019e18780669563196424240679436289407e80ed063a019a2e3c4b10d0a2adc55885c715de0054027800d009a041c0ae4aef8d0a14044bd45c7826e05fc27a84ef15de1e8c3d7879715ba10540718195123a087415c85c7055d129e1df84a695df1a1455884b1156e13241ad897b1196214c33c830f15e21a3c07181950b9a2bbc19145018806102c2804af1888e110c4298553061e0cb41c28aed8216057a558c4b1156e119c03b80cd15ce021c04284c10aa60e144af816501b6041a4b8c47f05e20f1c2648971156220c441b882d10861f4407b891d090a122c32a847700561a3c2e789dd8ba227742004ab189922ac4327866b0c2e1f4a558c68515ca13244fa897b06b6010c3d687a10f6e1f0c3cb87870f960c3c195832d01ee28fc24586790d4600ac107868f0c4617fc4cc81df148127d634284ff03fa0bf4578497188fe0bc44b8882d107a210c335830f13e9299e11d824713fa21024fac9f506b60cac41d8847047619e435185fb108227f441f497192e211fa379c7770de525c63428ab7099225c4533838315da013c026816302b612bc0718a250f65299e4b88aed009a25c434284ff156e2b94576804f0f6e1e5c3358af702ba12bc3d9835b0f96142c57449718d0a))) (q (q (ReplayFast.packedGroup 6 0x10542ec84709467019c4df886f061e19ac3cd886b10ca0cac1968a8304760a14143805500ea01ec2c3886708fe29e4487887888ff14142a78551095a112c519886c80cf019c23f8355105d11fe033835508fd2b56219843505692b361a8869295570054027800d009a041c0ad4a2f8c26191223fc47f09922b643fa447f80ce0d5423f49b5825212824a6c4390f56220446188cb0fbe207407b8937926e29ea23fc86b08fe28bc1638865129a019c26489b5010e2aaa556c12902b92aae3cd8865053a0dac1a4887902e229ec2e6861d056d26d63cd886b136a019a54bc07b02c928be23f8067099228bc2e68a7b06d621e253dc6790d1d28be4358865152d11fe23f835500cd280607b832093bb291c32a868f126f17442e78ae68ddf03dc53e458b81ee28fa23fc68500ce1e6c1b588790cca19e423f886f10d2218c3cc8ae509921a3c2e885cf0cf20d9c1b48a790d46029428785090bfe029c4ad447f80ce21d43cd868515ca11fc18082ef136911fe264858b10f219e4332868f0b9a019c34286c710ea1e6c5728af706ce0da435180a50bea021c32280c908fd162e1b58066825b17942b4406780ce20b41878ad500ce20b441c8833105e04b4264894d0dde162a48ac00b0dbe1cbc3a687690802157423b865e8ddf19ac2dc88390f2620dc418879106b6211c33c868f0ba21b8633c830f12f62ab4196832b0d46029c07b82c1147e2c04245458b80ce20bc0968843107220b4335879309920d6c42386790d1e173437085478d8225ec351846b145d140607b892080cf04b426485470dde019c3cb88530fa603dc53e835113ba1fca033c4c90a8e019c09686ef0b161a142808ad90f9a1fec3c580f7147e1214245821d0caa0e7434788050b9a15a448a880905fe28041588295126d245626480f7147e0874245839d100a17342b4839f090a11dc23c802b0ffa1fdc3c486850a022454187866b0b9e2b9c2008aab0e8e16843be88070daa002c125832a94031b042d585c786860e322c5c4c90b16228c3ed87a710fa03dc581894d053a2b3457c82ae8b170c3c33584c913f2171c22384450fbe03dc51f84850916087432a847508f211dc1ce868f116622ec2e685690b16042c254458b91760e7c44084390cd6281c09f881d079616ac2d088c30b1622fa2e3c66b061e27e426485c705ee2c0c3c787a30f5a1e843c3894d01ee16e4245839f15cd171e26485c70f462bfa2e3caf70402132450087d901ee121432a868f0b9a171a500ca9706b629ea377c547025a1324432886b0faa03dc56c87f5129a28fc14e8485043a2b3432a8af5056d151e09686ef0a8e13245008ada959703ec53e4a0190a61e5c4eecb0310a621344a68a970bba21622a3c6ef025a019c2648ad90a8e228c3d387fb1606228c43e894d152e177445345478dde04b42648ad90d0a2adc50085470f461ebc3c587c3129a16e456582d705ee1e3c4ee8595009a1e843d6804f0cd60c3c4fc81370cf22a3c3478a9f0ba21ecc57384ad13c92b2e3d784c915b21e2c3d1894d0b7201343d087ad009e1a1455b813715ee056c0ae833d095a1e3c3d9835b14361f2c1cf8679151e2b2c34745479402132456c854710122bbc578c35b10192bbe26481370cd61a142808ad90fee1ff433c868f0b9e17445564ae7947e1214110821f08f211dc48d4acb8b2a19ac18789f9153e0b6c17186250d42144c288895a955b19e418789f912f60cb43518a79014e17fc0d6809b0dee1bc4397877d0e9a1bec20084770a221214076811a8a8f0d6c2a382f705ae2804335830f026e13245818449088e10e422288811186232c40e8595151e2a7c45984ad0942042c197823b048e2aa62c288be953f19ac18789f908ea286c51283a101da0c7413f827900c20f2c1218495022e1b4e369809a8a8f0d6c3358af714021a1455b84c9153e230c4658547067a207433586790d1e16544408439061e27e409b8af1065a0cac3518a79095a090c31181ad1166286c08a848f07420f5436980610135151e1c6854715e12a7e57b8685156e29ec2e34a97929a0a7456682b48b8f171c4bd4a7b899217343478679113e2534539c5dd11d1280633584c915b20c3c3428ab705fe1b041ad832d021628043d187af009a1e2c3e5894d15ee19e435185d902ba17d42a2864494030bfc360835b0cd6132456c8a0115de203423586790d461a3c2fa85cd0c8928063428ab705fe1b041ad84c915ee29cc2e685e50d1e280433c88ca94e70bfc23f808712f61124221864494030bfc360838d067a25ec2358087019a065c035834712120abc2ec8235003a2532377c12d099221944358ad90fea25340fd829d159a1bbc15b85dd10e11bbe3cd8865043a28fc071819702e218764f78870825b019c2648685152e2b94096882d107a20d441f861d09721f4407b891d148e122c10e865508ea0e74347883b0b9a15a437788350f2616ac2d088430786114c24f85050a711bbe4078063140e29cc085884314020ed4252461d905e0d6c41e84c9106a20fc187866b106e20c43c8882f108e19e4347861d05ae29ec421859508a6288c2e885cf0a7218bc0d385090bea17ec2ff840110820cac3a2823b0f0216142bf86ef076a168404d83d500c2203a53dc6850f262b94370c35913c1187641e84c9108e19e43478685105e2adc09b84ff106a) (ReplayFast.packedGroup 6 0x19ac18780f7123a1da445b85510d721b0446586790e9a220c4a683f7946e0cac1968a790d4604341fb48838d96214c335830f0c3a1f7c05f806701ee220421c891d0ed222dc22384430aa21ae4465874d0d82230c13787168ed308742228883088e291c32a84750c8e22cc2e682b105720a64044801f02e2066406d84a88e2f03dc33c830f13f20cac19686a314f228dc107810d058217ec12883f70e2e122c3c0802b0da31b4400546cb8c3a02fc03386ca8e8f01b414247458cf2191a365c74512f5187605f80670c3a1b2c1aa88528d97110c22389cf0aa2153435c86c1095a232c45989ef103a11d4187866b0cf2197c46188810f5610e4195832d126a29e4351823f0a2217e42ae87690eca1cbc3be86df0e8e1b2c519c4e3080127be33584470886273c2a886c111861ae44658679061e220c19e8a8306561a8c11d85fb050e22fc2d088ba939f0c3c3358685139e27bc19e881d13f71114224832b126a08ec55449ef871a0d6c36149cf861e27bc40e88bb0bca273c2ce8935117d27be335830f11060cf4541832b04760a1c4c4c5ab1175187605f83550c3925e62fd86a28e9b0cb40d68a788ab719e426884e30d1a11f44bc855b0cbd1bde2cb88e48ab7156c04d82e3016209fa2adc6f70de21cbc3be874d0daa10042ad800a92f318ac31885f905c6256a3b8c29b0561191e26c868e8c3b019c05f897b14ea03fc04389fb0c8e21344f788588adb136451f4275818e25e205fc61d017e031c13a879b10d626da247c4d90d2502fe2b6861d058e09d43cd886b00ce1a141b5836910f20ecc05286650d8a02fc065819f01c629e4282855110de136457c848e8c3b1dc40da861d0faa25643fa82750f3621ac1b5836710f202944838679017a21bc26c8afd0b151dc630e87d512b21dc43fa495981ee1dd61a884e714f91dc630e82750f3621ac033836706d202943a2c08713f6067c0cd803b02e20412366c02b0d8f002c11186cd0efe1c4230ec61d04ea15b43cd886b03ee26da30ec56d04ea1e6c435886500ce0d9c1b480a5010e29d44fd80ff0c3915b63fa850386a20a862738aca84eb21241878abf109209d41a082a0891f21ac3cd83b310ea21a4431879909b2291c32a868f0b9a173c2e882b715ce0a5440982f901490b9e26c8ac9148d0a863cd886b10ca019c24782c70542029404380c7033e066c0ba834702e2041401d82e6891f1f5424781c301ee0c3c335832b149e247411d8273149a204a247c7d501ee0c3c335879b10d621a443188650f32019c51b832b065a2474087810d043a27ec0458087121e21e433c86a314f2141424784d907ed123e34785cd05620d1c14e898887ef0b0410784d109c614543ae875b0efa1e0436a87190e8a002c20082210c0209421d9c30105de0292178c077076509d613a884900ce0b1c3cd886b10ca0a840528087018e29d40cd80e302ea0d1c48e821d05cf0adc43885f10bba1052150c1b50372066c150834884eb212413a879b10d61a1417381fb03ee243c36342e7891e212413a879b10d6019c2b6850310921a14362862110f219e42978137061e19ac43488630f32019c195832d14f21a8c347810b0a0a06b416085bb05e20b9c4098935047e181c3b987750efa1ddc36a86fb0ebe1b2c28a811b07ee03b457346cb944a045407e800a8adb1e6c43580670d0a1b1c281c647121d123e42484d9137e21bc13a830f0cd61e6c43580670d0a0cac19686470476042c48788790d8a19e453c86a30a0a17d417882e7102624d4439850310e111fe20086070e8a1e043b842f1896211942a642e785ce12b425142e78bea08ec3cd886b10ca21b41e084750cbe15b443985a50b0109d624782e710260c3c335879b10d609d40e189bf03f607dc48788790cf21a3c49a86a30a7e21cc31182f110e909d624782e7102604dc187866b0f3621ac434886300ce1b2c195832d0c8e243c43c8a8f14f214142a784b1095a219c436859b08fe09d454f46cb891e0b9c409830f0cd61e6c435886910c61e64033886f126a0cac32388730476243c43c867914f21a8c284850b0a1e1a3c43685bb05e221d42e885970c462b9c29f887101fa1b2c4fe886685e321e433c868f0b9a19ac34282f10b3a21c2247c4d9137e21bc1738813061e19ac3cd886b00ce0cac1968647121e21e453c85050a9e154425884ad0896219c436859b091e11fc1e7827309022472323c08714ea27ec176c0e315e50b9e03382e705da14bc54442ed95b219ac3cd886b10de0bb40e181f7036a14fc48780a5089621e416a86790d461a3c2e686230c8a21d2176c66b061e21bc195823b15b20b9c3cd886b10ca019c54189fb0116021c04482ed10ea243c43c867914f21a8c285868f0bf621b42e6887310e216844fe895885db19ac187832b04761e6c435806705da0a240a8807b033211bc0b7864705aa02924fdc19b0adf0d1c15742e795b228cc0bf830f0cd61e6c432832b065a042c173821d044a08ac48e801f01c626ba173c23b04de04dc3358285050e015403d858705da219c43a887108a6288c4fd853907aa069c439856f11fe15c431780b305ce0794390c7210eee1c3256cc06709b228cc544c9bf10de19ac3cd886b10ca2a0c56c8505038229e443c836d0a3a029454480ff14e92b662a785510962054c53a8199033e05d41a3808b0562)) (q (ReplayFast.packedGroup 6 0x142c08e49d793ae0472583c6ed145a1cc43688479090a121c20f83a2960b069c35241e98e0e07a2580c441087e1a8255fc6310c5a113c55f4aff8bfe1a8a57ec5fb0cda1a8257cc0dd02092bde29e86270d4d2bd623b84cb09092bce31785350d4d2bbe1c6835f146928ce4358a32944f11d451349d980262762573c047008a04fa572c3b50bea15f256dc50f02391d3e22d86cf0e9d2b66429801d0026006c3c54a2781e6289a565c2d104d52b2626584d714ad2b0622a844d15112afe2fc874a957319bc4d149798cda25e2554c6dd0e760eea54fc1b90382131a548c5e90d352a26284850f12b52a0e02e81df02852a060a1813d00ba24e2525c05704f5036623c810d01b1292641c88430bce27be00989ee948311e42424a33803a006c00987828ef3026c3bc86069407113c4ad49f38a0a0ed425049ef803600743b049eb85c20dfa4ecc01d00361df24d6c2431359274e3af8514935b08fc49c4941887a25041de49938c2a15f24a6c087055d244e44488b50f6a248a44fc2dd0b9e256a140c23b065e042c0ae828102bd226e33c8a7906fa0dec34981a7097a14540598897927e1d8a449c6150b95223e14c822504ae086a0bdc17b0a36131a445c07708d20332151c2a505460102443c31106261b5a43ec30f065921960bd840e909b00e40464833856a0abc2ec85e5003a004c11a481790d60a74009886b05320a7400d87828ff30d8c48945478cee151a00fc7c3003d1f663db88168f471f1c3fc479f8f0e1f623c5c7970f3d1e0e3cd87828f031ecc3c0477f8f7e1dfa3bec78b0ef91dde3dd87768ecf1f2c3b347658f1e1d923b0c7930ec11d663d387588e2f111438b44158f5e1052397c0430e5d0e6e029839a871f1e841c746d580a21b521e2c44507890f0622283c0878711141e143bd887a0ef21ddc43d07750ee621e83b8877b0e4c1de43bb87260eea1dcc393077110563d18414803b007420a40138026105200dc01b0829007e44b801e902f222c00f47f99136007a3ecc7d9003d1e7e426801e8f07219400f4781910e007a3bfc893003d1df63fc801e8eef223c00f4767913e007a3b2c817003d1d86419801e8eb321f400f472f8f3e007a207c40f003d0e6e1cd801e871f0e3c00f4405880a007a1ccc399003d1b7e39786de8e4b1cbc392471d8e5e1c72387c72f0e1d1c1639787048dff1cbc37f46eb8e5e1baa200c7610801026e3b0809a80171d8400546e98ec21ba239fc7610e7d1b663bb86d88de31df437847198efa1c62389c77d0e251bee3be86fa8e771df439d474b8f0226b2368c7810da11cce3c087328e531e0439446ed8efe1bb2380c77f0e011bd63bf87588d071e0c341455d8ece1572378c7650ab910063a5840081371bd404d46ed8dda026a36ec6f10135002e36e800a8db31b6400546df8dbe002a4a2c67313b124e60238a4091fb19dc47e447f888211fa49bc3971491240e2248902923301144a248ff8cea23fa48bc5af150124562d08ac08e9b177c50147438d5e27aa38bc39b13a51b862d5899284a70124129424f8092093a08cc0470231094602482508abb0e5c2ae445b8876116a1d1c3910745181e22086068a3310fc28c4515887e145228bc43f0a2d01a6022806880cb011403243bd80960ef21ddc04b07750ee602583b8823b011c08e411b808e046a164c44905910ebe1cc83ae81030134040407d809a01f2238c44308e111be221846e88e7110c239446d888611b209ac04f026904ce02781328dab0b2c49c426b80a209aa134c05104d109b6028826c8a57111c29543ad87320eb21d8c3990761186e224861a8a5b111c29643c587360f121e0c39b0781187e224861e87870e6c1e146d3831e27ca0ddc44703751b2e32586928c3b1ae4290854e87ef0d440c9c4e7151d02fe30e80bf0a061ffa05fc6cb0c3a28cc0c980bf0a061fcc3c487f70ffa1f3418780f7123a0d6c1fb87ef0442087c4bd832b065a029c3a143f78a06187440680bf03261f341fb88090ffa1fdc3c486d314f617442e786e08da709bc187874d01ee247428187fd0fee136438b454788ea044424943f781ee247410e830f0a060d6c406874d0a8e1fbc1fb8a7b091617341ce8ab910090fde33c830f0ffa1fdc3c484d907ed064e05f83550c3a02fc0c989ee8ab70efc52541938cf228cc28187f30f121fdc3fe830f0e9a064c40486d30fde1b5407e80ed0ab629ec2e885cf1229156e07680fd0b2e0c3c3fe87f70f12156c18f89d1043e173c00589191299156e07680fd061e0c742ad82db048609e236ac5030ffa1fdc3c489370ffa1fdc3c4830f0cf21a8c49a85f90daa245c4a646d3861e0cf44bd832b065a01d411d810b050a0bb40ad4193861e1d3428187fd0fee1e2434e813703261fbc2a380fd01da1b4a526c6fd0de71bcc04d49d78016275c37c46d392f60cac19680a704861b4a2a3c5030ffa1fdc3c48679123a087440285e50a8e200c26c8647148e122c32c839d084215a457385870b3a16ec4a8880683270c3c342833d071a1b040c988049467194433586390fe527be30e80bf0a062bc248ac32b126a08fc48a49dd89b227724e7c3130622088436b494d89a228ca36ac7650daa0c8c110821f00161574441c4790cbd1da607b8a908c3b1874365c355017d187630e80bf00ce1b2c223844308721eac44088530fbe) (ReplayFast.packedGroup 6 0x2dda28ac43f0a292576590895c965710fc5954b8d8cb22e3261cc30f14152b0621f8ac08cdf19bc6264bc388822f0a501c43b140523ee33b88fa97b301245ec4a89887e2a22618c22f18712e1e21f8b8696b723245ad4977988225da4ecc5a113b12fd62f58bf497e3167c5f849e98cfa27a206cc31701b11dc62ee87708e8f0be43a34bf78b5a30c24a0c04b12812cce2d18bf68bdb177c59945db8bb617b2637c6bd152127be41c89ee909b10c4426471780a61c5a1e2c05307890f0e02983c28ee308a43b84c6d833e066404481710ecd316e465801318b531ae1a68c69962223d2633c4b1170509ae10c826a98cb0b341ba4c63898214b252dc20703f6296a630c10b0386057a62fc29d069131760888b3e98b7232c00e801b0ecd316626c834d0ddd315e2ef869a987316b41d48c39085215a262ac25f18a5308e1818c228e8f08ac3a34b878a1614245c34c538b42160a1e0c0530781314609784a8989f11540f1853e989b142c55c86550921312e0de8334989307042544c478fd60d343ea4c45837612a2621c6790d4131060278051066930fe17c806d187b08ac1474c3b88d20fb261cc07307520fb261bc25f066930d6043819a986719b430286a2986301cc239c22f051d10a62148472985f136c29d4c2d8cf225e2615c72514ad30a63388a2d0a1e1a92613c449088e1ab2612c07b051d12261ca83910911308e03c828e984307845084c1f8afe0f7c2c2405981ea01640a14acd8c121612270c67909c22b3260ec2650669306e0408162805f057c01781629833139c5124c17801e006411a40c5850e031414540df882617241a480df02f930561a8834b10ed297633c8a5c93b308bc113839b0b051ffe3ff89d898270d344f8c2e106f506c60d889f098230b34168821a8267006c00e839b0f021484254849f095a04ca607c0dd098d30362ec877084e709cc1974c0b94861a3a604c23b05092f3e270835101e229f226ac4d5179d301e264869a980b133c2848538980703ec1924c0186962ffe26d8a6093170cec4c54b7d877e2df25fec33b024a058a0d9c165036605825fdc2bf057a15d25fcc34b121903a6074832097e707f45f94bf78c1229125fac2fb1411047e08f815a97e707b40524bf193fa2dd45224bef8bca08b448a82b917db00e421883ae97d702bc058863097d316745314be78a421ad43564be5816202b429e4a55861e29525f1c3b709212f860798a2497bf0c3c18f498389b2260c5234bdd861e28da44fc2e50ba2227a5edc75b0a2d2f66121823f124509ce139813e97af10941d74bd589b214ea5e9c67115bd2f361878bcd06f52f462668bcf8cfa1a4a5e6c32b04e20c7a5e5c4bd08fd2f2651686dd0da2221c0728320978b173c5e24bc785ba227c4ad8bc58cf61a425e1c5ff0bf2256a5e0c325139e0c825dfc02f00760a2a5dec0d102312eee229853c9773036c0994bb786960df25dac5350c5d2ece4bc86530ae52ec63138a030cfe1a8a55fc37f0d4e2ae40e781e30bfe17e4340895b157e280c2118538974f19fc5d34baf88ea12425d6c9c506552eae16e837e975317ec4bc86a70cfe2a225d3c68112b52e9602a82d70509280e22c8a0297470b5c3174ba1876e15ca5cfc3a30dbe1cda5cec4530b3218ba084c1e106fd040e081800f02112e6e0fe8b9986060e32396c72d06a52e5e47f8938972b08a411884109727073c1be4b9182c605840fb8106971f038c0e18164971b193c23a84790aee1b4439c83b8971719c443e42f3860e0bca5c4c39d07d52e1e1dc8b858e7628725c1c46507e503be02b80ef02852e0632b86a2853f0a7c10d4b7f862a0c5c3684b7d8a42127a5bdc67916f319c43524ae58cde124457286a096ef122c57a839f12b52dd6169826893d31344349495d8c6218b422c844f12b900ce3328669141e287c3e588cb115e235c23284ab13fa0efc132857d07e227a41f4860900660e641d2801a8c1b18343224b73834a06b429d4b71857e11fa5b7ca07034a28425b6c60b0d592dae17f80be96d313645474aff95fe256a5b3c42116bd2d9616c837a96c709942bf4b618a0a15325afc5d308021dba3a8c75108b52d7630186a296b71f2444e895a8423084432f4b598bf21a8a5abc4e30ba21a3a5aac0b50c6109ee21d843f0a7104ee09d827a96a70e541c8848296a327e43ca4b4f887611043154b4d95ce2c4c4ad493181c624c25a5c75512352d2619589ad06592d1e0ee86dc968b0ee42bb4b43811201025a0c27f041e09f259fc1d502792cf6160827c9677022c21b4b39918e0074009801b0f452cde22f8550966b01740e8814294932924599c5e90be62cca2f6c5e10bda2cce461801d0026006c00f4b2d965a17be2f485ee966319a44e54b2f88ca1542596c8430bc220fa591c05d16452afe3188abf08b228b2595cb0b090a13ae3aa84ea965309e4011827c964f0afc3514b25899614ea0a0c047008a0502591c1dd02852c8621d84410c5d2c7e20d8419091517be2f788e4963b078458d472d80161cb258dc43b087e14f23afc42109151d5e22784d70a711d56242841f090d13ae36d875709d5145658586ed0de61d543af851508ea25cc242841f09d52c660c28484962f1a9458acb0b0a292c4e1ca8391090d2c4633088e8961f0b7c0ee837e961b072c0d6813c961711dc25e84849613)))) (q (q (ReplayFast.packedGroup 6 0xe244bd47f987121fe2052c3890149241e1c4890698fb23b41a68872984f32cc42f4b9b852a0dd25bbc1bb09452c6604582af15aa00ec0cf4a59932a20ba4fdcc1510160d343fa49cf94b223d2465c0f71429231e2778c70917f030c03e48bb876a0f4a440cb2d108a179447846c98d921a6a435c05312fd106e29d841b0a79214e037804090730b941bf481d83c610e6172838088071b7c3a0438988060e24465843906b621aa3d5c2f7017d11162e78afe88730d3421c88cb071319e41c48839103a25e445f844510a619c456f823b0f5622ea222c839103a111412f8c5311751eae2d08b7688730e241b5885306f60b7417288c717be248401388810f5610e41be887d15be03440d28989841e248a463c36b0cd6214a461c5d118f922de2e88694914702240ce48399072214c187866b13f520e61aa84030712304c43544e98ba213a434a408189ce29ea016c197005a02023efc50b13951b2e0ea853a81f303e4192418183022c62224c0ed0641111e0448101033d110e63d8a1c84d3142c4ab4219843209a21ffc9cf04710e2641c88c30712309c22184490c860ffc46382d705fe3284435440d82420cd2205c4f70d350e261c48403918e0ffe33088ba87130e241a688c30d9622dc5cd83ff080603f41924403844226221ffc34d195e232c653842311021eac2018321110e1db420583ff0ba5102e33c8881087232aa201c34d195e232c65384230992230c4408439081610342218447080603ec07b84d10ffe1f7c0fd854d095a228a655ca1d116716ec35148a39166228c5af48b7871222dc26c86ca9917221c18f46cb869a1b2c1a688c314fa1a4c54789bb1956232c18f8853004e22043d58adf10fa322c10780d10d8d32de0b8833301c12e6e3328b9b0d6a232a451c5870b7a16ec45d85a90b3a228c5d088be995f309c461844308921ad464f8644995b078c49f4c8b888a24d445f8be9117526264c4881c8f5f08ac6454389907221ac61388c30f5e110c22482ff0c8a1af44638389017d2e6e3328b9a995719e41b588ca99531a741ba4c279072230c2f288ba9737309c46549a989f213c400e49a18cfe2a222eccb9b12f50cc6625836701490ab600b8299055a17641988369135226825b0c0f70fc926a61d985eb05692686156829906620dac15489a9193626844724a8d83860dfa4d0c8e90cf225e447143318bb2005c4d48299055a326c1988b03055e2b5410e897b03fa32b2198c5d9002e26a414c82ad19360cc45b08275195208944d082b702de2a32654c2ad13520a6464d833110452d86543882286632d8419885d9055226a414c82ad19360ad415785eb043a32dc43a4b6185ae0aa44d48299055a326c65088708bb30aa400b89a905320ab464d834902de176415a8b0307662d8465488e496c30a644d4834902de0ab44d08cae8bb32d8414c82ad135200742ec8c9b11ca26a41568299069205bc4d08c9b10460ddc198c9a9055a0a641548685193632aa194c3310ca20ca265bc34d17be21625b0cb611979327e16b837a993b0d345b44c9193520a6415682a90d0a326c3314b61802e0aa45818b6106ee005c05f4b61802e3242579c0f70ad92a36219819a920311d4480464d8cb61934195476f951a1a9220ecb5301da1b421d8caf306fd0aa615489a905320ab464d8c9f11c90aa600b89a905320ab464d82a906b60dac1b7890f1342029c4738823117222344388859193a0b8433582b7043a21f456f837f19822472154c9a905320ab464d8cb91976188400b801113520a641568c9b00320b5c65b821d044a0aa465f859711ce22e444688e90cca09d4163830d0196107400e84f9033e1a6c21b80e3020a1b241ce83b1064614bc4be8b61138910762dc85cb0bea1a8c316862f0d021074200876f0ba9330607e80ed034a2f6265fc9a905320ab464d8cb7044a208a65bc9a905320ab464d8cb7056d32f64d48299055a326c4384cbb802e26a414c82ad19362c0c65cc2b5196f32744734cb58cd62f32659c34d109132c612c8a84995f326c41149a1802e2a1c17c89a0995b067c071891d10b132ae4738ca9982621c2653c34d13a132964f588f0993708a464d82b6993f0a641a481b9055a005c4d483b3193e20ca651c82105c22372608cc1106fd326e2ee8c9a99430d341bd4c1183c2265c1bd42ad8532005c4d4808b010e00744bd890f069206e44db837518220b5415685ca993f0a6400b8225129a0d2460881b9014932762f985df003920ce15a85eb1065326e2f8801c9933192c3484c9780c2294a64ac00d002e1d6207cc0f9110d26a60ba89a89927039c52046238d02142435086230a7132263cb8853191232460fe897a991320b417f8c890f2e214c4bd8087033624240ba85eb0bb22b62647c175033532362eb869a9917022415c4c89990e0ddc0334c8790be3216330885899070c141c64c81852a0aba63fc1fd0106067a63ec4dd0d2931ee110821f0dad31e629084ad0a9d31de0d282430e0f1c1c0f34a85844a2a1233ac30f0cea091c1974c65869207046324c758c261902639c29d0bb218242e54c7182ea131a5f7c33d00ea056a5d8c43b17612bfe3388afe96572c4c5954b8d872a2e325c3c393170d2f1e17d8bee81b3039c06c4b77888a11242c04abf8a162afa590c2e5178d2c1e5898b0695ff2c0457f44898912) (q (ReplayFast.packedGroup 6 0x26dc0418651033e08cc27884f90d32004c639829d19d20ad42e582d70bea0ec44724c79993a2432216c42d19222e664ca8b69108910b61c4842d16d21f1c3d189b70106067c0cb84c309f6109c64f80cc885b0e242164b7d869a20a2216ca59069a1f1c3d189b7011229d40cb84c309f610b4020823111cd2a562f482b4941f073c29d402d896604a46208481066a056c1338265005a02941c48a0f00d60d343d14a0f86d20e24052806b16d21e8a016c09f037200b2134c8cf04d220124e4c81f04d21fba4c9cc41136d12060a48480921b03fc08087a28ed303fc0808780871304844d7429f84ca086c14f8347071119460fb806b0106192e0cf804109f20eb21c4c389033118760ab848183ee25da097c12f01c206ec6284425825e2ddc0704173806200fc1f640338066199c0b988db141e1da43f38ceb0cd6345442d41738066199c335885b06aa199c01988e30066199c325866111da31f424740338cd61da40198173132624344dc87d310221484256842519922174240833d0d72081c30e8553084e2e642384481921a19ac42c866b121a00cc4dc87690fa605cc4088425109e16544c984ad0a421e5c32586510b4234dc54a89490cc2217c1908693093e132424083b51a6215324c9c03306b6345a24dc3b509360f5402a815a8a4f0f4c4e48064884b12bc1df807b0b4e156c4c983f1084a2b64293849e96c719844114a1f82021d820b9c17306b600ca4d4c6610fc90f66009801d1a3d05ce019866b0ed205cc1ec8d17095a338a1edc31d09090f66669803282e700cc3358669143e345c0b9886d07b221220b9c66b0066287c63c8d1702e6330413786690cce192c32883db0f2a212c19f885f1a12088410f8b7d109e166c31c87f3064207ec07180ed02ca1b7c34980550e8212041de83d287b700cc0b983d98a422af20b9c66911aa233c334864b0ca218e4400834d110a22c43d880330cce342c10e8221043e20ec0b98cc7064203b436b8d0c82e726e433483db02e613bc27a8ce082e726e41ed859f03f619a44d48569074a0ea4670851d0a9a0f642c18265098e05cc3c043db8b3e18544c985dd16c615a41d483db0736048407f89a698f3345c50f80330cd61ac469f85210d5a185430c8d13009e04a44a48c7909da13cc56c4d3f8cd234f633088ce9a2f345c335890d10b134ee0808d329a73132429d4d178cd6243442b8d370cc2345c42f4d378cc2309a69ac10100d634ce0fb815c9a5f34bc4364d3188960f3a697c34d0cc22352671c36b0fa5287e3b4866b0fa624361b58033943e19943b487ed0f9600cc4868a5b86ba3492486c6650ed21fb40198ce303f6203452d86511219338e67186651a5e238267bc661139d00ce67b86650cd2235c3b487ed1a6200ca45dc129186d00ce67186651a6623cc3b487ed0cd2235c50f81290b3a30dc4158d2f11c200cc2cd8661139e23d433287690fda19a446b8a1f0252192c328832101c605743498a1900aa120445d4d2f8cc234ba699cce30cca1da43f6866911ae287c0948d33186e20aa699c66510f219844e789f09a6312b44708b111a5f19944e78d1711e934b663d839f143934ae18486489a530ebc045842d033d349e21684fa9a4b080c0f880a49a4701bc690c1011685343634984d11a19347e00d879e9a3b0b741bd4d1b83ee029268cc013003600743bb4893853a224a099c0130265345e325848e920b0bcc4824d058676341268ac129095a344e29084a29a230c04178c1f705e1343e31f80cb0c8134363258bc516ae2872685c34d1a13194418f4d0784ca160a682cc4106e5263e12b898e9a0708bc04180409a0301dc0524cff83ee05925cec2e1173930de19d8c3699fb01bc017816104ea00ec1424cfb8b762dc267cc0ff0f0533de1aa8a1e99eb04dc5b083208e2f161438b857e99e70054006877e99e30dac42b4cef86d6216a676c4f109f22b624f9c10b13e533ae333866911a133a64728ce78b2a229a669c36b1371291e1cd849e8ed31da41ad8a4719a61da43328a1f0f960ddc3288639101a211c10080bf05fa26da672c4ab0aa5338e33288e899c3004c00d801d0f01337e33088f499bb006c009801d0fb1336e50988ac99af132430b4a478ed219ac523835510ad291e66980f70c9e291a669ccd719a61da4335836110b1336633088ec99af19ac3b4866119ab0d5442f4cd38cca31a2668c59b114d3226644885c999f18542c24ccd80360074009877e99970dac42e4cc98c1e2f9a663c3c111a22fa44694cc5869a0c82661c66111b132fe65c8a4710ed32e633088708ed332fc3b4866b197233061b58c26997f198465c866b06d6216265ec34d11cd32ee2cd8597115532e633288790cca03dc3288c6b064132ce0278053094932be33088ac9933183c2bf49a98b9a32621c4c389135117661c485d886630e2419842ad87120ab2648c389192125d61c4897490670e244194c9b8712326a154c389055106c61c481b082670e240994bf387122fca179c38905e52bbe1c48aee80270e24009401b8712006a51ac38914692c0e1c48b02803b0e2400e4aaf87122aba13ac38904e90dce1c48372921f0e24487499d87122672502c38914092ba61c48ae887670e241d94977871225da53bc38914ed27861c489e093870e244e14949871225224c8c389132126de1c489b692f7) (ReplayFast.packedGroup 6 0xf1441e89b7055a021c53a87d9032e13c427c80130966177c3a68d11046224242d880cb02e50f6e1ed8cd3010604a41ed810b117632da1edcb11010604a408583db1176207a1edc0830252042c685802d096622ec1ed4d0b917620ea041c083198534064018533869603a468b8b651a6d09ae056870681072c4413580831392020c13581370a65338e1db87fa930f011c02584968a6712cc1e38327196e33ac6268ce30a66261a671c50b16620c9c515c43d072611d428589db15721a9c33f86810c0a28ac3a74cb7980220023a7c43d06fe106c3a782d9076e11fa515c1cf03c6287a041c26b09660f1c0168327026e020c156880f19d6342441d8ab90cde142c23a867f0d0210f43538b31157e1d3c0e781e3143e18146714a1f974e1bcc3aa86fd1779020e13584b3005a020c412881f101e276c4138d11136e0054006876481070da413584b3078e00b404183670bda342450f83db0a162ae433786a70caa19fc340804b087a2afc3a781c3039e078c0ad80e301fe04043aa877f0c0a256a50fc83b143e142c55c866f02b619fc340804b087a070c55f874e943f03fc50f474f86fe106c29e82df0e9d17b60268d00810700b41b4826b0966054c0ab808306ce2a7468483db0cde142c025843d0d4e17d455f85ed068e0a740cc819709e213e420a89c28bdb0da41a481750cc20d9c2f685cb1456029453b8d1109f2004c00f4a2b801a105411a8a2a953b00540b88a9d01490f6e468859111a2342c17085fb0761020e0ab8153005a0da413584b3196e0d9c41d88410ec2142c33784750b22276c00686a70ae2210c05280831116067c16b84c906f60f6c13c4c45855a203a135cd43066a00b4168826b095e0f0c62283489a8700b425783c31a86198425488050a0a255a6a3cc010ef935161a587f09a87054c01684af0786055c1b484a9037614ac6a0c4f1033134fe16a871692970d3c4a54d158fbe2352663c34f0325327e0858b309177142c59840918d461a9c33c850b11a900b6016833b012221e443788bb15092d0626d8aa6950b21b4285873f84be1cfa048c091005a1edc19d825f117620f42598335150a26dc2d38121187e1f623a0c33b04be0d2c3f88335150a310419881210e8e1df239fcab90caa2a8c19a47298676097c03d85a7193e0a32048c02d0676097c04887cb108e0cd454289b702421d1c3b34091805a22ec19d825f0ad60c9c09b84b3078e01ec2d38ce3051a0bac17c858300a6312c052402d805a21bc048887916d21c2665c8876812300b40488cb913f502460bf802d10de21e4409886310d215ac0488709078e12bc436850b189a0eec66387388e1300b4437881310ce21e4431879910e205fc04887090cc221dc33c84d90c8e29e4351853f0b762b02384c86f10ce21e4431886902fe024465c88770cf2136432386a50a7e288c284844d16ba2d7a048c86f10f215ac193813701220f1c257886d0a1611d46268b310776069439c87410e661bfc5de81190eaa25cc00083a2812321bc2b583270966219c246859b0e1202440598061192e2d0439f827c8e1321bc433887910e212cc384850f0e1f29e433088768e13166c431879910d212342b581e50e161c24386870f0e761ca437983bd1a2a21dc33c86a50a1214d41e7839f16ba295a68ac68506a500b60168d149a73200c0748d171a6f0df468fc1c703ae1b7268bcc7b01f103a618980e89a2b238468a8d17100629842738d129a2f20841be817f16ca1edc3da8889116a15ac09b8d170e0e029c4db473f84a60ef439f871a9a2f2d940d38b0513e21a9c4e2867f06420c7c30380ed18f61dca68ac34d1a27330c46f442d8a76106c265874a805b00b425783c70ad60c9c09b842d0a66261c669cc011019261e5c98c01130e2002299c9fb06962034134c66104d110b601684af078e15ac19381370a6610b466987c9113a232441588f509b2123c53e8a9b13761a5433d867d1a1b03b42108443063d334e5c98b69130e2352216c56b064e04dc4e78995069a324444c88c511aa24342858c4d07122cc41dd87a302161d0439d80890c3a1bfc0cf842d1a71261e2858c4d16620eec4c380d7977a046406b8320955310f45544533805a2c4425783c70ad60c9c09b853310362054669881e957f0b842cb8abe8a6704dc193856b078e12bc67185331a1227ac1bf8d0b0a162ae4353841b0cfe1a045b84d0b9922234c68889b7002a00343c045339a1214cc21e866f116134261c9866f110933ae023804b15321ec2299c3c70ad633ac26b84cb0a66198435286550cfe1d2c39c83bb0922233a675c3c70ad634f45c2c50b157219bc50d85390cfe1a041dd84191709338e41d8831106e334e2858475166212441dd87390e821cec37f842d198f14ec20d84cb0e9619fc55c442d88ea073c5de8ab915ea1d5433f8a1c805b00b4216892593f63304492880c998330045b4880a81f303e418f442d805a0a7e60082338cc22012016c02d113a232441588af11d219844e788f5091e136454d86950cf619f41cf89f116bd00b62598129046600b40a98c1d18f100b611984b3025218740168159085908ce25981290c3a0da4119815301fe040460e8c410736103c29584a8846719846608c9104660a7a660c1290ca231040ad89b700d602ec0cb81bb02e20e6c25446518cc232dc3bb8661001a))) (q (q (ReplayFast.packedGroup 6 0x20ea4abc90d055a2112489c56b094a0e6c15688bb8cc220fa447c0c7111e042c09488bb10d9223e063802d111e1fd407d84db16821214436865515c2128a447c79b0ad600b4216808310ce342c436442d86d20d9c05285ed1a65031e063850b08ea2a8c0638c4d076e10f42858b31130e12342d88475005a0c9c09b888f10320da41b385ed1572276c353815d0c0a070c21689570a79223e09b8327042f31342858b31130e28aa105c6f904821b42063c0c7028f34f4669412f8a122c92063c12f06d2085c094802d094a0ed464e8c01111e202c0548809028e057410580c7017a297c3f841478ad604a401684a5028e0f0a10bc56b025200b425283c3084a051c0ae81c30416031c05e8217111f30042c887ee842f0ed4447839b042e3274600880b01521fc454a8808911f30041be8d4504622012097c02d0ad6020c0978369028f0d9c2f6412f825205740f581f7094a014c61540a98bf62eca041c3c3143100de1078576805b00dc43c88e1005a020c054833b180212cc406812f028e040407f89810ecd0bc6112828505d6053617c80a4825f01ec0978121029a06263b3888f108d0536092807b0f960cec0a68847187e08ac052825b051505361f2884704562d0a097c7cb067628ea054c4af07862384094833b1802203468b8129015103a61d1848281530cec0488992806f00dc43787b5111222d401688db010604bc0858129024205240a688cd09662cc4288851305e2200c1a580fb01d20c84192897d0cae0c440158c330dae244c3818d1f02d60e04054818887cf0ea46818c3105e62fda178c7b7067620f444789b7010e0be43ec80cd07ce30fa097c7b5111204bc46682f101c612cc1e3897d08ea1d543a885e110060d2c0748321064a0c440158b9e8bc304042f04751911e20f2178c7b7067612cc03d815b03860d9c178869f81223302097c7b70f6a22d446d833b095e26041e188a50b1e04bc071836706d202940538925090a121c3aa83a10d3e200c1a580e909a60df41bd8321126e071c5fd831112251a7e34f85e181fe1f62097c33b130204bc3ec806f02b6070c62482f1976e200a01bc02d006e0bc4282850b10da04a425783c309510bc601b82f1021604a4598886c85e300dc17887f515ae1782391c723092117865a0886c85e300dc016887301062b5c43684b3046f01ec3cd833b0d4e276c53c85f510ea21dc1b385af1a1a0da417980a505e208dc23485e10c8510b633f8a1f16e6069426b842d0ea214f2686c06f020202440ad8cc183d6029256bc02d095e0f0c041892519821fd426d8ad699830cec620836706d202944c080910d3e33e2391c6550d49187639182e887a70edc1e9409180ea07dc0ad4037806e00b40488c9d11d9024601b861d095e3304669850b193e0242669cc9d11a933066008c3b993a202a51dc15b133707ac469c1f71855024604184af11a601ec19d8367012231e40ad891783d6346a048c36704ae0da40528917012229e42fd88f091a732743e3461d805a0f0c25981291476187234fc1011891187604184b3006e04a434f81c30c3a29e4669853a8d3f04a419d8367066a0da462080a504ae01d453c815b121a12064fd8cc0806f020c6868481009e0484092802d095e042c1d88149006d0ec645d88d0806f266c285807b06760d9c052803711a616242fd850b067625e41d8869f05ae20ec11d8285111e08ac3c0499b8676266c615c3670149266e598803711a617ec353403780f616bc179888b13360a3c01b878092af02dc1bf44819a1a020c01684af078a01ec19d826f18820cd412b82d1090232dc69c850b1856056c071895706d202944ed897310120e742d78c3a9857142c0e189770a76029c26d850b0fee1ff44ed86a50d4e0dfc20d867f0d02181461582e889030cd41688c41095e12040ad80ff02021e043bf8369014a276c00f8d110ec1343601680831a1a34b407184b302520f0c4928d370909249632a89248d3f194c34f85749a5b020c19d84b302520cd412b802d078604bc6868d4700de056c0e18d2c9a7330044034d2d9a5a34de26d82329a5b28ec29d4d0d896604a41e1833b1a1a345e07f810118820cd412b840f09520da42954d0d89660f0c624c1290676310419a848105a2056c03a8c490149342e1db8c4c99a7136c4054acb8bca0ecc15c49a395960cd21edc8ed18fa2da2041c02d01060f6c43c886f10ee19e466989a310d9249651d86a487b7020c01683db11c2236c45a88890f6a208446f834d0cf230cc69c834d11c2208446d8137124a233445a87b502fe19e4619834d14f2144c680c37b06fa0b7c383492591b6238433c8c330f6a22d4246889a87b7020c1ed892499a704a425783c3147629e21edc08307b620ac226cb7d16d220a21edc083005a0f6c22645b187260e54442850b09211136675844d113a23244e788f511ae123c26c8a7d0cae19ec33e8a1b1a1a1a52226cceb064e04dc64e88ed11aa34545158c4c87b712bc04183db0f92227446489cf11ea22bc24784d914fa195c33d867d153603b4696831e87b7020c64e87c5010632740168b99118a12bc45688ed078604a4156861d121a04bc3d18089033e13245a98a3b189e14ec29c86a50d4e073c2268605174d020e0418cb8819707ac0cb4083805a020c02781290242051c0a483db116a22243da88211a02) (ReplayFast.packedGroup 6 0xfcc1da844b153214fc0858a9481af235c600880d115e0f0447487cb108e08dc5128a1b01c60e7406b818f0ece04840ae81c303d607dc51180a511e6099c2ce8582831f09941148d07043616142ce82930536186a0a8c8e10366211c0a8818f0f9601ac4db41518252211c11b8151031f32443b34151820205740e187de8107031c19388791056238447788471802203401681370106054446b818f041622bc038884711c208dc51280e304c20ab4090876682a32b5c0d98101055a1d9a041c327018e21e441588e111de3004406802d026e020c46b820b115e063c0a8814b04c31f2c216418f826e0c9c41588ef11ae082c4578475078a21e44238c01101a063c474884702c21d9c09080ff02ba070c11b853f0906112c5c4423789b231a2105c4750f9223242c8889d076e141c2488a990a1a08dc1cf83a104160c4c07683211622273a105c9370232082c2bb4237943614c41e7408391c2300440681b311c2300440688470252063c3b38101010506ce07f8424831f3004156880c82c30ea406bc2311a41031e063802d031e035c3db89570366097c43781610e821ca41e08c5311b1058612f87b7067608dc0b0812504d217820d9c25f0f6e0cec03a8335024a34fc05241618f6e0cec0d984dc81af063c13088df0cf2236c4378c33069a2a3c3db87b5116a031c19d802d09ce200c32888cd02c2035c45283e711b1035e2898327026e163c1db82f11532015406b83d50dfa0df405a86f285e30edc178810b092a19741908b8f06f90bc64f3816284d30bc441e4261831e330a11bc7b70676266c0b14161867609a44e588a5021601ec0b087510bc1063e063833b005a063c130879b083621dc11b8a5d0fe91f7e545853a846f21cc063802d0ca221b43ef823684c3063c063833b005a0984620895719a630dc3efc10b0fbd125e64e87a284c3063c240818f04c2031c016849689bb234c0b2449799a6142c1ed85b104d2261c4be807b120a042c68a8497069a10f426e490586762604482497d993a22b2482cc7902c10986063802d0ca212020c7c0c7067600b40c7879b04c2106e4ab8a8484c3031c0168873083621b4130850b04d2241443342378a1609a411b8866920b01ec64f833b0e4626040b0871782021e0a20dc33b005a04a450c865107861fd403d81630386128c2828c2e831f063c38b841a8e7f097c2d089d913151c5e01680c7067631044ab8cb70a16031c19d873e831f00b4063841b067631044ab825f0e2e312c16a80a500ea07dc48281651206186c36485c9031e0d224abc25f067604a450c8a21130233f41cd441b8cc2106c489cc011009106e063802d0ca2244c285833b188219844e5836702160da44c08d0d083603fc3bb4913867631041b38369014a20ec03a81f7055a1da40b2465186762b5c07f8650911f01340b0486b80f60cec2d6898f07e20fbc1d4897f0242058c06489768ca30cec0948ad714322604080839a87cf0cec03d87230b5a263c4bf865102020f140d983e68e47048407f81608ca32b5c50c810101fe21aa134c3b70e45085e11685ab0dc22fd4096806f075d031e063802d10de20843db87b5111222d4299880306d220f41b38c91136e178410b888e818f031c016826910ee19e435285050a162af443642699972031e06382690667300461d8c9d18f20aa442242698666031c134866101fe04043bb8c91107d0cce14f81290d0a031c016810101fe12941cd82a91175031e0638333103e142c3288a79105119460638b62876311d43728a1a8667031c0168913025f30043f740c79802255c199802d018e142c64f8c9d135e25f2063c8bb018e12341d885b10a1600b464f8369025e106e6208b42825f142c328804d02ba070c20d812f06fe27ac55c86a70cfe2dc2328cc91136e07dc0ae80770ca10ec61b4802d0762042c42082ad06ce33cc4db81f71a6a2a743bf433392ae00b44ed868506660da456b8c411686048441d8ad7136e2c9467f49db99a600b40948425193a25f24e4c1eb033d25f61b387c7108a32443d180891a6a0294065c16f01950cce489883b0d0a0ccc1b38c9106d225f43c0801513362a724bec00f001a26dc5928d3a92270da409484a506ce014c05281f702ba02ec5bb8196818f00b4063886f122620843da8889116a15ac29988030bc20ab441e491390421edc3da8889116a15ac2998803107a0ab410b89b706ce0da4447c1f7153a059403587d8842f1edc4db836706d207dc54e87d900d60ccc69d40c7818e223c10b886d143e09865a087f4842f223c06389130ad600b409484a5076a0f0c09480e3102616443cd856b066a268c11d826106d202942f6816303ee1fd426d8ab10aed031e016856b12262e4406383270ad6085c4ed89c8842f15ac09b821712fa32da5c8c129094a31044d1833507860064008826106d202942f68b90968705840af836701860292592c9b7055201ac3c04ad7825205840af80c312ed29764fd8a5c89bb19e42858a8f09ba13346198c43172618044ad81e307022a8e05b853c952b070c0ae408381061294029842c9227223c4898a1f14bf1fd451dc4e10e11287e2b5810101fe1e0c156882e9227223c2b5891318021fbc4edc10101fe31143b24913922630044abc2331875244e09b8327042e327444781450ad600b408080ff12ae244c4bec769055a)) (q (ReplayFast.packedGroup 6 0x181425983c70a1a0c3c4fc88bb005a34245e986350476198401083e50d0a32dc18b82a90ed10f9624d826511fa078c4a2431780f61a1465b82a903121e04115808900821d341f283a7051633840ab83168c0b143445d8685000200b43308605004208745e9826f111a187406780ed08f2121c1ce89130552348c3bb40218d0a008448982a903121dda30ec20f08361b1a302c63517a608ec5c5810b180212bc246830f0646038c07e80ed0c0a187231ac441087e1a9a30ec6850ff60aa40c48c950eb201bc115826102ae26f434f460584761a1413781370c0a161c674891305f60aa40c4877700de08ac1444605911a106c3028095011e143c0e78b7316f22eec1bf867f05d21c94564460582361be437e86fb0da21cf4124824b077a1b744e68a528a1b00b442487970d0a000460087f3105a0aa40c4878b04560404044874d19da067c53a81eb0a0f0dd405241498292055c34f837585d63202000c00110de00b442b850706ea2082283c001198513763b7887c836706cc1a4449b8a162de432b86550cfe1a0419588fd09221a9c29e82c10ae21146501860708fe1dec228893e89330ea42b4444d84621e0a1f7cbc3174e1a8a1f3c6a70d4a17fc3ab8ba687632bdc1bf433388ea11e408d42f181da29020d9c1b902f9062e09384a0831303fc0b88349053a0a540c481970332022c278801a82d705c462f801a8003000451d81b28157136c07d829b090a1c0c36e847903b205ac29f80ab031506ce00088710fea1c3c285886d010632e406bc8770cf2191c2e68b6900ce296406b8c910e2d054615e82bf025f2e04195403f816e026c5d8861c800330040008c3b07ce00041f787ee80030f9c0168001007e206c40a878d103e142c0d9826516f219fc3408adf07621a9c16084d7159211fc2128bba807f00041f3802d067e00fc0a88cd30666142c5988c61025d05461f38001005a198420d8d0915d62b7c12188cf1172142c47e8abf05e204ba000c001089a00041f3802d007e054464e88e682a30cfc64e8b8b0f8e21140858c9101060ccc3d1815f011208c40e181eb15963292000cb6307ce1984246803f026e054400088e3077e1264085898489330ca4196823b0cae26c2000c3e70cc200fc45380830836123409b8b8b15be20fc45c810b048608fc64884a300021ddc0dd84c908ab0404451416180e20582216cc9d10bd0f9e01683e6810703fc041412f8a1627ac5bc86550cfe1a0468484910e9e1a9a01fc12f10de208401f88030f6a222445a8532825f00fc0978a5e853703ec51f848508f231ea097c03f053604ba212c1cf19590a6e01f829b0901031e42f834f018d0a6e01f829a8837011c024832885370a6c1f7cbcd07b70d2c119429b805a30043f9403f807e21bc016885710420a6c1bac8df069a2f3214dccc3007f00fc409844d007e2d8a0d8c10119f1035e648879b01061e0c1188089056e0ae40cf819d052a06c2041c123135d00fe0168137007e21a4431884915d6020c1e384af10da31341dd87390e761dcc14d408395be090c11d8aeb10e621f43cc886310d205fc433859b197221dc33c84d90c8e29e43518b730b7617d456085850a7e0ed464b895e807f020c06b803e85e3078c11b40d7895e035a0a3c4030775035e1e3856b04ca051a01fc03f19a2166c330897c807f00b404183e709660bc409b803f0cc6123409b830f193a25f45e6887d15be2d4446287c7132a042c11d8243047e0ccc6488001135e035c26487a311e208c404489c9159500fe330830f16a220fc4538adf047e090c11d887d0cc2123444688b90002135c01f857f0b0617d41da86a70d46325c4d0403f8cc216dc63985e91922198424688b90002132434d863d0c7618d42c2849918e234640458a09086e00fc11a420b8cf22d5c5e14189836a0dd206bc9eb08a62e740e1849b1349020e016813701060f1c25780d70312099206bc0d711a1020e4a3802d07ce12cc24681370416198404183da8417020c4714001989e2dcc51686dd04161bec000811a87cf3274643431782ea350210ac5830afa08545ba42f1805a0cfa16fc0b315450a6e2858ab9138a1a9c33f868106561d2c12187570c0d0a4e56083ce84d317d411d858084cb12346848c4d157210f41dd867f0d022e1439c84d70e950986044864a846f2de44e286a70cfe2d442208778843702240cf81970082130c693420b96a61b445bf8479065a034424241b38a1620440c7cb790cae0cac62685710d4d06262858987157219bc4e28655126a28ac24940d7826e035c2578855103e05462c8808281af213c40c89470105031e5b4885e8107091c49a8675125e19342bb8317138a011c22086050726143c08d86f90dfa2dfc37982df165100b604180c70f9600b40a8825f12ae035c03d83c118a623a20a8c0c710f22384600880d01060cec3e588c90f9200b4193813711de194446b847501ae015403d88af0b1e0edc2488a9907aa1434085853108aa12140718bbd02be1bf434f82bb0de5035e063802d010621e44708c01101a0cec39180d70202062206bc33b02ca07dc5284083818e21e4470802d18022034041815101ae063c03b80c714a1063e46b83c110f223a423a8c01101a211c11b818f090a038c52880a1013e07dc0358a9d0ecd035e46b80d708ea23a411b859f143612141ce80e307de) (ReplayFast.packedGroup 6 0x226429987c70a5e1a8c3528b050bf217fc135870704fe029c18e8b2b08ea26dc46a885f095a0f9200fc34d0dd6209c3e088c1112a0ffc37588c1112a209c3e0853310120f2c3f481fb0fd220241a68a8f1086132464885ef020203fc00f46eb98261e3440a881b069a19e45478b5709a20dec1be8b0516411b662648a1a8bdf32442f746c982da1a92135c04504d517563b585d48d3f04043bb4439910e2f2431d8438855b0ab448681fb02ca01bc28687a28cdf13cc2f9869a87ff0df45b283ff0c75194603580cc8c9705c40cd463d868e065a31dc1cb168d187656f8c7710f917be0cc819f02e2022400f45e78c4a0dea29ec907033514360b8849b033113ae031827c87ff0ffc50044dd8056221a24dc4ef09ea05aa24bc1a5004105b65b2837d034e3402095c12b02da0382244c16304b62522240ca751325116e33c86a2889f16bc4b14449895a26d21cbc393072e15ca217c47517c510b605983e7857e242a1e8c02b09150f2e34e8377000d0eb61188aca874f1794324431789d6290a14fc2bd121509961e883d70b1e0ef211bcb27121506ee2d4864281af179c34d4007800e00043ea886f037608dc43b80f701ae136433c886310d2191c3518af5091616ec5b340d789b2035a11bc00110de1f5457988768377001c65c4069891614fc0a180b1163e0f3422d80690dd61d4a06bc0f715ea1e644318869090a289432a886d0d4a1a8c4bc85050a1e17fc2fc887308a214fc0ef848901ae219c09f810b136505ce4db8301125104262ef829d0561035e01180f7090a122c32a84770d4617fc5e18109073e246201fc4f1191d00b626b844f0a7d001e0038001005a00fc3f188b511121ed446f80f7064219e4377865d09a2138c1928a0d194e00ac4438caa807f24b464e87ea805b001c0008c47069a27ec52c80f711be22643e288c503c228540a180d70632008c01f832b18222734016403f869a22643e2803f01ad042601180f700ba018c10f8b06807f0d3442f821d01ee07840a188c50f8a226460889cd05ae09dc5be803f09ae239c3e388c50f8a22641b489b7010e24a4565888112062eac5d488ed04be255201fc0f715ea078430b83170caa00fa06bc0f703c2050c50a891d0b160c8c26b81ba812b0c4c224403f807e1a8a003c0071985015e0a18ba506fd001e003829e805b083c15e8938800f015c000821b01ae00b40038bd3171618d408481e1149e03dc1bf89cd123a0af4011820f1271001e33084d70d0a04240f08a4f119603dc41f82a903760c8c0118b1b139a001c28781730129001e1bf82d7043a20fc11b80cf000e1ddc11180890e220ae43768bab0bdd08de11b8ab90d46047415f8a4c846f135c33f8ba715920afc37f8b090d4d06ee32e83110626283401286d114e21be439883a3079a0f2c29e8c4d15b500b602b80010436035c016823717a606ec0f089a883770c5c13d81ba846f0c5c178810903c2293c46580f70b1614fc0118a2509162c7c08e83cd0df21ccc1d14109800226a202bc29f000204246428bd30c6a08fc121866104361f945b081e1149e015c5404235992631ec2c54109800209bc1a286611176310408489b684370e541c88a0d0fad05ce33f86a482131a14154826f0fca2d840f088cb1842042c45389a30ad627ac132810911ca2cb446782d708d2168c1df892902e608d206bc04711961e12016c6810a121a92010c02710fa034406b4001800200b443088e1004221e447a84d9119222743e489cf061e112451e8bdf172603f406b418f80c22f620a4c07b074e010206bc37b06fa2b7c05982bd13110086588800180420004437802d10ae237c3da88b5026e0c3c1a6887d01ae2f4a000c021029200b442b830f10de00045fc8802800300840168001107a01ec0c48c910bc21f6411580890e9a01041d38cdd02ea13c40ce4149805a008442b830f10de1ed445a8001026e21f45e980d70696200c41e8189192217843ec806f045619840448041075a10bc27c8bf50d91035e1bd837d06420af405981a5018f03ec383402180420004016842d018e21dc56780d6818f031c21681491a1208dc6694149885a2e642408c9d17161f1c24b810b00de0404044822b1a6a0f9c10d40c78292031c6008acf10ed031e06388488293052406bc8770cf21fd4352850b10da020c06b8870829310b461d8b99031e125c006806f0202022411581490935063e25983c7031e334a24dcc3b1732126c24bc0831922125a24dc22b043510b62168848884b05d4278845487cf070c0f5837f014a0b5c6404021804232e21d8c17509e2131a04ac4cb012a143c1d841bb86fe06ec29f42378a1608dc5d643e58caa137218bc50f141d00fe1bf853f057e00fa0ddc2bd007d008628683170d0a0004016813717162f4c08581bb1a1208dc41d8cb70552062433080210ed21e041f2806f04560224264815d0e9a06740e1817506fe004c16b8a28846f18d420d850b0936063c47e8c4d0d4e078c1db82c107ce08da0ddc50d1716042c18b802d094606ec63243b18d4e18d456483b10e4a10942fd837f05be0ba21d8c4d70d4e18d4564847f084a0ec21f2c63517a62e2c20d8b5305e22dcc08d83e50dfa0924379860583c60dfc05b853e831f142c0c78264862f0c5c65c43e58dbe1b6436886fd023602540478b73185219fc56443178002))))) (q (q (q (ReplayFast.packedGroup 6 0xa9e0e9837c847b199435186a5161a0f9a10bc089056d079e1a581e70cca0f2c1308217165a08f435d88e4847b102c40242178cc6079e33283cb06ee198411e89950696079c0b68b7d045a03dc1a6821713f5079e1a681e6837711940dd4237854e0bbc29e41e78cc22654332823d079614bc1bb88c511321f1440580f7164609fc0f38217115a166c0318a1103960de435186a5167a145210bcc910b5204b41ce83a9074a25cc24587a302d62354264817a83cf03dc64887c7043a08c451f891d0f4613246138171136e07fc61a41738d461a94160851482db2df44ca85ab0bca08b417d82b917da04b200fc1d70cc2085c0f388c511321f14414853303ce211413081d711021f1c10b88290f8a2314332801f0e5214bc405823702da217c4e2893302e5079e663844f0e5214bc0f3444f8cf20a342278a8e89133244416444f89c6134433c866504c21ca429786c90f3a1a8c39189d087ff32443bf428d8cca2c0210bc665003e09ac0eb872907fe211414686650b5608b4096839d0f8a22644628497138e217c07d833b042e202a146c2fb00f60a344b5885f04762f4a0f3c67904c2331c0f343ff8cf2331c13782610e5214bc0f3428d867616ac25883ff00f6113c354898f00a60bcc4bf828d02421222135c1d704d619844cb426b84d610b633081d684d71f743c287290a5e1fac392842c83cf19940f3418f8d76063a11bc41b0c6a19945b2837d0dfe34020ebc2610e5209ac47286bb0e9e1994394826b04c21c8445c87b901f60d2c190837b06fa195c0eb81c7046d1c8613088e50d761c843a7c80509ee2a4441f4721917222343dc853285d303ec4c6426b8e5214bc13587b911721d3c47341e78d460dec1be82bf01662c14174872103cd1d3e1a6842d8cf2199413086c908591d0600a800d0f3d1cce35d899e8e5319941e54725998e1faa391c5bb16bd1c5e28585468e1f2104648816b0efd035607280d502791c2e4e88a8f084612f467d4707811614f231ec0870c7a2532381c5bb0dd7155c2b9469f8066001a23dc4bd08f612422f5c45f0bd62cea134c1110d3e09a419446a983e62ff21ffc5a900e20ea4633418f8bd2102a02dc05b031d09ae135867911cd09ae4a588e684c309ac07c80f704c109ae1ff80f884c303e45738b1301f219941f28635079614bc130868504d51a7e3388b81146d111e25583c284c318840c4c665047903e63328621047a1aa41e584f70d3e07ec375869d01f21c0c1bb89df0216111c45d8189192219841308776888f203c0c48c91088e1d92130c1fb00de040411589a704c11aa6310823d0d5208ca381c2e10d5203e41e58621047a1a741bb837f038626a445d823309ee06246488661088e1dda37fc1a5160a195c19646eb8c4208f407c8c848db303ec1a58920835717fc121812e835306ac0d489c506591aa61a580fb01f2188411e8921190903e631080f88d3f18844d4823c80430c74010441d81fa1072289c5a70a250fbe31a83ee85372d4c14d427f8cf209fa228c44108a1193e3278924815319b40544627801a33f2198cc41066118766488c6c875b00341d645e7801a34322adc06d1a05144e257855a885f19cc217448180962aa2165c20317dd0aa60198ade84330b2c10c40f981f208f41e589a909021a1411984f70552198428989b714ea03fc34f4513802a179a240c8bb047903e61a580f9047a144c4d4837b05ae198419d858711ee29b467440f9869608f4240861d067605fc31a837b06fa0b5c0e180fb15560c94190821d0cae25e4351862706ce03e43de836904be0294172c075050903e607d832106220c941be81c706f60b74172826f0136347c38a82230046198444688e301f21ca41eb88a68c3b0d2c11e837b05c22d8a240c34b0fba1e141bd837d05ca0b740e384810db9179e00687768a27165c5b1431386260c82022c04500921e34170859704f912063c287d701f60c8435480f981f21374190423d879614bc11e87c511322314478801f01ee0f941ff826b84fe1a94586826a87ff074c5db42ad81ee0c8411c865d07fe00ac24340c783a603cc09e401f847a23c400f83cb06ee1fac063899513f607ec154890d055a217c24088d50a1a1e8c037822b011201040cf839d0db1120648681fb095a020c3d1806f1716042c0ae42ad855224343e3833b055a23b412f84810662126c3a387a2855b15ac2c482ad095a12c446a88ad076e02a2063c8c511321f14063885f092f2e2c1be8921092e2f7a063c7c5118a031c47687eb07960cec12f837d0e52070c28983c118aa239a289c4ad0252288460e802f0f45031e1e5852f0bf61a8c353837b06fa195c0d382e505ba031c190423d847a0d3446087c1003e09bc216c6790d460f2c297842d06f60afc44d442d8cf229e4351837b06fa144c216423d869a08f221cc2eb01490ffe188843887cb077441c431782162a6211ec6790d46179c348401f879614bc00f88290f8a226446288f105c214cc1bf823d01ee072c0ee826b04ff19fc340831684d71a8c35285ff0a2908f641487c5118a22642cb853310160f2c4f8899505521fac48682e106fe070c29783e50cfe1a0418b80fd01da0c7413c827f00aa273430e885f047a069c0d289cb11aa12b4556423d84d6079c11e86d70e150c5e32a831687cb1fac2cb83cb13e20b841bf87c5118a) (q (ReplayFast.packedGroup 6 0x12920cecc910f3608dc0e1853f08960a2c3c18089033a05d43758217075610da0ddc79b043a28fc2c580e30faa29d4487417b8b7a197a036c87110ee09bc03382d501ee01b44338a11038620bc3cd8c91046e05ec0dd8783011208c40cd817502de1bac5658217056e0ae421b829508c20c320ddc1710336022c043816b0936303c1a489b70a3e2e6a0bdc237192200f41d787830862192a036c2d501ee21dc4388067105e3244036839d074a0ea44b9878310da05ec0b5406d85aa21dc438882f00da167c439849510e2167c4398877037630b443c406d80663244033806d10f20c4c375856904621e0c0b5845d16750c4e53c850518e101b6648879b0626148446386eb00da11342b4431390da0dac5ee884883770b5443b887100ce21d42d481bb01ee0e741d283a912e62834436865d14020c8c52c821d192217943c1817b042d06ee0dd812d105d0396072831285ab0b543ea453d812a14f2385c47d0cbd0b5629789bf10ee019c16a882e86f3296416acc91036208da145c17106f108de648819f033202240b88782845301ec2d3828a842f32440b58817042e1e0a0ddc685043a0b5441780670f3608a4118878302e206ec11b8867017e070c0fd87d50e0f018c52742d58fea27ec60141bb8bca019c0b88237017e06ec16a8906828b054c0a284a4893316b424c412382461292381c38d040625ea017c02f1835071e27481c68ddf1e6c1a687c684fb08ec154406180c20b8c13e46eb8be217745194593859a172a275c59309d51a7e34f887885b70b8c16d895a8c4b19e43328a790d460dec4e886250e1518f6348869308461c0c5af44d58bee1baa0e3c4d506f60df40e38b208bc70a7458182b489bb0d5c5f9449586d6124e5758848890303cc62e414788ea2cc42488115028d10e62498491022e12021d3c5ab074d0f96027888e87b706b44ef4395840a3494000437f8cd20edc2c7857681a7034c32f4379854e2642156c393072a125214fc5e30c9109de08888d483a708ac156418f818a10e414340c7844e0a1a02bc05703a631ac063405786d6015c26e83db018d015e26e805703c2330c26e86b109ee198424d883f0cde315c68c4141853a182c2e5405786ee04dc1a084dd0d0a0dfc0c789eb07ca0b7402b8c8709ba050435884f70cc219bc62b849b1a3105060a0813706f203dc4ef8a4f0552247410d810f021a083c011892280af20b440780f700ad063e0a0837f031e217444a88c1053d063e26e86ef0cc232441bf86af031e17a454884c909f213c40b580f7149e122c31e858b004a215c13b80688c7b2d4c16b83790e0e18f441147078f5e1dda14fc9df149e0aa431e810f139a0a7a377c8bb09bb1374063837713f513761b580c709ba2df41a68899118a0ddc613863d861e03dc019863d0cc7088448e463d961e2d2226ec0c7069a137446f81e106d603dc0638377026e309c1a080578552247411d821d00ad13761b580c7069a0ddc52c80f7026e309c1a087c7121e0dbc1b6813717ba0aa448e88d50476087429088c70e8e0ab4036810489371474463444780a612a43d942f389ea13bc20a42ad814a241c17c863c854f067405e819883970bcc17d8015001a005c3b0406d82e2126c0b5836d0e0d0106036822b0081031e0e980c71622074c063889d11921f2447a81cb0e9e23ca0e5c0c703a623d4153880d0f96198c3778a0106f60df4264830f05ae211c0e188610bca270c484819a826734f446a40c786d604cc0638bdd190d031e0638750837b0af41bd4133854e04ca063c0c70ea606f433087b9111a22e40e588e4837b1f1446288990559031e49680c70ea6237c35780f7147a1324548883c818f12342908cc917ce111c0de810b009e0dac30980a50d6a137406387688ea70a9c1b58132888f12a422384a28bb7176c52485d711c917ae33b8900855b23c40e5c37b05ba0df40e582ac8a2b1ad4232852119c90776282842e826714540ee85eb026507761be81cb03b917ae3b484650d6a0df41bd81c305ae140407b86ef138e13241ce882d165e17ac568851d15b11456280851483bb0dec280884b0f2a214442e82dd055904ce29781d30d6a04cc1e087510eca2fa44dc837d06f627a40e581dd0ea62162099c1330ed314043f94765826e12dc3a8837d03861d943b48bdd109d1da623a83b705b2141466b854e8ecb2f7442d47518a022152099c6b50a420df40e187510a4212344638be706de04ca3acc1ad0a2d1d4e2468ceb022224042a38329087a145c15e88968e9f0df41bd81cb0e9d1d4627a8b3689bb241c49584ef09ba04ce30581328e9f079c4f48b208aeb16242ba47258d5e2a42391c43d087e0b62390c4590a7d1aa623b84848c77202c27a88de889f10fc227453d93d2246a28acc5910ad0afe45882be89bb241c27a892a889f10f45d788b086f32c7445a42d98cd22eba15fc8850f62256a11ec5050a8d079e27188b683a719941bc840b03ce0f2c297826106f60df405981d303960afc3e28899089e03dc16c827f04790afe0f3866506fa072c1bd80b306f2102c33c8a8f13a21a8c26884e3057e16ec07b8b4c889f19941bc840b03ce1f1444c80f7047228044e383110056113c5e4863b070202bc527444f89ba08e2205cb010cf223121f3c66111c90de645d8665079609841bc86610466063c472437983ce) (ReplayFast.packedGroup 6 0x4e400680150fb207843cd81df03620514028804d123a087425c82a907561e3c1ea85ad0f750f5614482f70f250eae0d887a10f5a08844d643818e6a06c2197c145091a12d20a2c14519661eca16ac59d0f75051600b81450e82184400b81450e82003400a87d919661ecc07b81b10a8e044450b42a3821e073409e4145802e003400a87d9065e013402782a302ba038c0b18053144a05143d942a38362005c00a800d0fb20c9c029804d009e070c16a83e507020a8c29d853f01f61414225877d094207e43d9833f14360e741f587a714461eec3e185ab12e21e4a1c0c017002a00343ec832f89b20b9615087c685ab06c400a800d01c6041c49081f905421bba151c053009e28944fa853a854319843dd421780a601442c241d98a4211220d8c1b10f2d007e02b801e836306c43e3836b0f96005c00a800d06aa05343c141b1809e01441b587cb002e005400683550f06199419a87a10f5a010c3428679036204dc000833b0a5e1bbc3c785330d9106c600b81b10e81074e2c287be8363005c00a800d06aa015c3c1414d80ae10b201dc0fb1831001e1d588ed029a21cc033884106aa001c42d8acf100d00c619e8703060625ea003c00711b600c40a68873040e0ffc01d819e829b21040a6800711b600c40fd83ff192214343bf808906ee0eac63e8137003e23bc1b5885b01961efc1b68cb503a620920a6c807075623b41bb8c7d054105061778c748063238c3f3805710e603dc00388db0f7e19844768775100e08044208b03017d001e0a088eb029a20940038873006227c2003c1b1000d05364718cd910821a140ec87e7000e14bc019821700020cbc0a684ff000e10cc0a0852f0f7e32441ff844d06d60dd4065826d122e02940cb82f900ea2a844a682d5051211b41f182a2829b085c197803303b21f9c297800110e61efc17283ff089a0dd4065814d05710b960a088eb117a22443de81c7100d085e0ec87e7042e0b94197c22d11c50b9617b833d0f7e0ac41aa86d505ca25ea10bc0311286001a018c1d90fce0eac63e88ed092a001c1a8880703f2210401d81970986032c64881710efe00c4219821680631efc51a803b000e14bc15a82b909f60a540188427019a0292189c0ad07a9085e66685dd11c5076600381d903630ddc1d581b083b3015c43941b180ce23b201dc7bf08b9001e471803b104a001c4398313028227c44754007807620940d8880719b20ddc0a088eb000e22f444887bf0f7a21044ee80f70fce07e40cc80bf02de28d201dc1b1100e1efc0ec87e700ae21cc33088ed007621020ecc033000e06c4403852f0f7e0764000821710b60c4c5ef821d108229d422680cb0a0d085e0ec81b1100e001c10b83138cc231f210bc0330a5e000418980950832085a189c7bf00ea0dca10bc33b006614bc00088730f7e085c0e189170702096c16b89691081085e0a088eb0a5e22f444887bd02b60594085832f10b60c4c09484b30b5a085c4c7877e865f2074019830f17be2e4c68e8989065d106607e89c700560c920ecc1b1100e07e466c83770f7e1eac42041b189b629841a88cd8800f05044758841000e161c0d8859711ee22a4412822d05ee076408183cb80f60cf414741d9828223ac0038597104a210447b81b106ee1efc33088ed007713743d540079082001c47781d9100e1efc1ff844d0fce015c439803b046d0766281856e800f162c0ec856f028223ac01680330a5e1a7400380e315ea22443de84d91816266420c835510b507660ec858b006614bc1e580e3028223ac57a884111221efc3de81c30a6a11cc0ef856f017e082c5d1447390821f9c23984e10add07662c580e3028223ac57a884111221ef43ab864b031a077c3f383ff03b2201a325c53b09b215ba2c5c0330a5e1a7400383cb10821efc0d0850f146a072440384dd017e15be1d588ec8393136c0e4418d97861a9a06ec4af154900ee08180dd02de06340828a35007615ba2adcb03071912561a8884108e7201c1ffc0ff02020ffa058c4dd01620e3222cc35506850d3e19e87028283238c0a0834e84af01bc23940c784ae031a0a0ccd902820d44403845910811176043897a88b31efc43982ff09ba02fa1a7c8e3028221cc33088ed16d20d6c47741418a5e0d3c1bb803318fa0d2c40388410bd20f2c477872509e213e40a08ccc869f0ddc2978033069e1a74003434f91de0d3c677444d90821efc043890e869f2e4c1878033117a22443de832100422f7a0e3c34f038d111633e84cd0d1d10c601880cc883319e422c8444838b043c0e2813c879b281428a40b186b22782012c4db0cd603cc0a1813d12ce2bd4521853b08620f34058810f004a10641d187310dea1bb43678b5d0a3107260e4853a8863136c5184429871a0d7c4ba43ab8cc2238a189c33b02420244682430d9726008216ac1750e1d0a2e1a88920846f13740cd41b18362188433088f6842f01ec1d48101045e156c24c842918620fcc25783c48363165445e889111da31f45e284d9091e079c0d886948377196c19041b189b21a2433e86cf15361cc453e802907450676123864d06fd01b6417887700da21bc438879910d2218c34f806709b2324417881bb033a038c0d8856d15ea302c2458a250faa088410f8c7b0b9a0e74210886d0dbe28742b487370b9e0e8c43a83c7140e167425c810b0786))) (q (q (ReplayFast.packedGroup 6 0x13241508802829720f417d80570fc60ddc019800111b208b42f2814b07a616bc19d88570db2056440143d3907a22942c7844c82b324a42cf414b9a2620f446c822d00ae1f8c1a682fb116a22243da814b0b5e0cec01088568297052c41e88d90bca08b4019837700ae1f8c00082fb114a056400783d306d606c415843d38bca16ac116812d05f601445eb864282b300cc41e88d9045a052c2d5812d073a17941bb80570fc6000417d81590dc20cec1e981b100a2105432183b51a610f4e158883c82b320f403780750fb2324414c884d0565052e41e88d9045a16ac096839d00660ddc02b87e300020bec14385330512015403d81590296010c25288a50b1e0f4c4664021861e00cc5ef832100420cb22d7c5af18491cfe1a0828e8e6f0a742ee82b68407080c2ce4735867a29aa299c0170a651c3e1a884e70d291c0e1d581228deb014435646ef8bfe1b7e53482a88dab050c09f81d112711b260288d0f0b3d19766038a3e86131a2419c838d06121682150cc910bc229d42cf4125824a0292010c2a1004107c62ad865d03e2169a0d9c019053232440d9400d801a2daa214c00d085100c600680308d13003452d455b801a156a058c00d01610d3e006834e879b00341e64237801a08da1cac00d0729178e00685e289bb003426e466f801a245a32ec00d0e05193600687aa831f00340c7464b801a21aa30fc00d159518660068a768c2b003469245d9801a1762307c00d12e918260068bf28c0300345ca45b5801a2bba2d9c00d10c9169e0068a34873300341cc440f801a103a2d2c00d12fd104600684108b4700345814405801a101205fc00d017d16860068aae84eb003413a4373801a0dca2cfc00d121d1676006899c876700341d942c9801a0b222c5c00d13c101fe006807e8b0b00344a44583801a26422c0c00d136d15fe006897a85e7003417940a5801a02922bec4d90d29122624487f28adf011c4eb456b909232243f945578a1e2c1429d454781e22cfa114c0570f3d001e11480068a673264003426984d2001a289c73f000d085610a80068a1b255400345079126001a25accc9000d12ce2898006894f30dc003449b894e001a24bcc73000d1256658800688e7307c003447198a6001a236cacd000d11764ec8006889b2f1c0034449948a001a223cbf1000d10ae5998006882b2fa400343ff95ca001a1f2ca67000d0f8e2b5894687ab245400343c594c6001a1e1c9fd000d0efe4c2800684c7098c003426784ce001a12ec25d000d096612c800687570efc00343818c32001a197c615000d0c36304800684bf097c00342f38ad61fe2172c5a5000d0b562d0800684db169c00342178ad616ca0f0c59f000d074e2d18006836315ac36a41678ad609b20a2c585000d04e62c08006820b15fc00340a38b06001a029c57d000d01463078006809f15ac1e2404d8ad6187a021c56b0785005e2ce8006802b15ac2da400d836204e4187804d0146010c179800d0642038c0f0804d0272028c02189e7001b0ddc00b800d002a1bbc3b0804f0d6219bc24d8414809f05343e54043809a0ddc0d8866b0f421eb4021804f0f96125c0a686ee809f028c02681b10272014c027810500a21ecc29084a10a0212b43c3410586ee005c00680150dde13dc3588c570ec101460298051199e001c026837d03620c3c19080e30cd60c7c051817f009a04e43d087ad0086140456e87a7085e069c01040a3802e003400a81450ef9013600b800d002a0c34026877d06a20b92026c139009a019c27b87c6809b05fc0d8866b027214bc02680e30f5a1e840e987cb04fe059c051891d002a0034082879b0402010c4ef82a90d4a083c2828b0b0a9e12b425887b30f4e11d44b9811507422d2a0e9c35b0f35059e00a800d0f36005c0b3835b0ecd059e09c804d01c605fc0d8866b0a5e014c02887a10f5a09fc35185f50c0217e43df87c305aa1602051c1b10cd60134071891d043a005400681050f360c3c09c80170d7e1ae436087c70f961f0c33c876116ae0cbc3c7821f013a059c23c865f014606c43d087ad08022bac2ae40a38146014c02885b90aae186c0e941678cf21e843d6804318f62d6450e409d89a21aa2026c1b10cd6013407b891d043a04e43cd8201061e14bc04e87a10086005c006801505ca019c0cc819f0ec2059c0ba808b01b2105414e821705620bdc3c7827318f60444087875d06b62c5457442178bba1eea026c1390f360804026804f0f0e056c19e878f036219ac1ad8aeb0f961efc3dd86610f8e19e455a8216861b1e6c0d8830f027201343d08043002e0034027801506420c7c071821d01f61df41008501012a1e1c56e815b067a1e3c63d87bb0ec234a4186812d0b3a2bac003430d8f421eb43e186610f8e27a45e281e714390a860d2837c84cb10ac238414581f61dd41724139802e00540068139026e05143ec81b10cd602743d087ad00860a843e384d9061a0bc41ad89df05521f2c5748b7313ee19e453d85090f66046c35184af0df21bf416085bb0f4e1d2c39e86f315820e7c29f80ad04c90c360068015002e0a843e387d9036219ac00b8015001a1e0c3d087ad00860c3c1a68321061a0c7a197c051009a25920f0c19f033205d420a808b0f2504e60d8830f065e005c00680150fb204e40f0850517aa0b920f0c04f088d04e600b87410702) (ReplayFast.packedGroup 6 0x2f2a04cc46509ee02641b1814102951bce2a28427029510a62d08209085110fe1e08052836b0ae415880bd036a10fa376c3b30c8907d60fa820901491286235814a887f0b34052442b80f20a22200c2090afd034e20086cf0aba034a133c42304cd0f160ba815884cf16ec34f426384c612c409483c307561284133843e84c7074c258846508560eac04b83c3088e0fc41d28263003a17b455981f307891b76262852a87a729bc2c240ad815a07a2049c09307a5008604980208dab024c36a41c78126071a36dc09313b9009604980248a7b024c29e42db81260b6a31ec0930c791b3e049891a80b7024c02d427f812609fa361c093174d1b06049895e8157024c05546bf81261c7a35dc09318511ae60498b9683d3024c0f446b581262d22358c093160d1abe049895a8d3f024c5af44018126100233bc0930d9d196604986da8c9b024c3a546358126295a30cc093127d178604986f28b5f024c516409b8126026a2ccc0930dd916160498a1c8af7024c36e45658126227a26ac093126d118604989388883136c51f43fd813e11842a48541095a14b21fdc45f0a810fd612f850c87d7165440c43e9851a15921e6c46707d50f1628a854a80bb017409f8143021602cc1dcca3906690afe3e88057105d09ee27b84ad093d0616049875d0eb61cec3a583b909a905060fa80a48133119c104814a812705040494097875612ac1f44093812606144504093878a0f341fe80930132025c1fa83fb0e460afc1d583c5118a09ec25584f7093d10fe257851f014a17b423383f0879b2324462843f088219e41e645438a8a03242a1457989ee2db22b2c4f30d3500960ea8024828f19dc0a344398cee10e2006c377001915561bb864c8aa7167457441ab8ce206aa0d4c671035115463398be280c31664030454f895e1c0a214c33708510e5605083948a9b16ac4b840018d7a0002297c52f0d8512e629784b889fb14bc27e44fb8a5e13ea237c52f08dd14ae297852a89ff14bc27f414b8aa6052a2a5c54d029515262a8814a8a8b153c0a545438a96052a2a0c55502950816102814a841308240a541ef83de052a0f9c1f3029507d60fa814a8a37146c0a544ef89de052a276c4ed0295081e103814a895b12b40a544ab8956052a258c4b1029514962a4814a8a4715140a5446188c2052a235c46b0295119e233814a88cb11940a545218a86052a28fc52302951476292814a8a2b147c0a545078a3a052a27bc5210295117e22f814a89eb13d40a544f389e6052a25ac6b5029507ee0fd814a83ff07fc0a544a589ee052a227c541029510f6360814a88771aec0a5440b8d62052a1e7c6b902950806100814a851b1afc0a540018d5e1aec00041d98756028a0c2c1d90b2a061440d8141169e173441b843d08760f3c1ce83d5117107660ec814b030a206c1e3814111820b9431a88c9096a0a321e2c66111710a361e083c4830b00cc2cd844f117206142f0814a84f7136413d41858cc20504019840b11920d6c43484b5094a23020c1c18503060c820ecc5e1117105060ec88b90ab2196c14688690282141c1a685ae8a0f21fc3d4831f0642009c111871101da29c2146c28d0ac9110e490831f004e088a146c1d90ca60a321e6c0330d41076645c803303b223042c4844283b3076440d8441087a00cc221857b0b1e08ec45083cd0cc2102a1e6c0331192145428387dd00ae113c1e688688a2b052c28a87dd163a21a42b2c35b1191145628a82fb106d145603d896b106d141e2d584b100f611945c183f1009e141c464851510d20c144b785650795145600f834d0696231439987fc8a0f119435a89c10b0a14520ecc0330b22110a0a0c5910066110c0a080570fb9050628388c1106e164421e8033088215e412388510ca610fc35088c90cb217840a58141008622845f181d91161050635a85e508ca12c42d4864902820ecc2c285250aa5178613d84d90b5f198446245078b221296220843b05c218ba221c43d088215ca20ac5df0a0d000601980010d3e105439487ec882b015c34f43d3869a02545ef89e903ce2f1422142a7978231ec07e8c8a82970f4c437814b054e328c6508d1287a70f4c1ad88e087a70a9c46e826110de344c41e83d3082a200c2d184a503f202fa252c14b08b110561fb8d1287a7344c15388dd0d3a1a14361883d04c221bc1e9850310050f4e26e855a854f0f4c1538803094a16bc437872911c2236441e8c910bc2105430c83c101061f6404480cb0759186641e8d110b3d16be019835b0b5d12960a5882107a612945758856894b199c25245af87a60a9c401883d1a262384000872903f20032252c36b06aa00021e9c7e300ae20f4153886f1006344c26e800c85d7021c2bf42a781f61dd468942a185f20bac052414b829621bc1aa82a1029621bc153861502960d5c43742a790ae344c15383d310050a86689814b05410f4e1a88a550fc50a9e0a5886f09ba344c150c83d0c9a21ba0acc2a70b0606620a5c03306ee015c3f180011a260d340a588dd04de22d44448bc513d2079c50e871302b20f4c27382a110050f4e3da88891a26052c46e834d012a22d45e289e903ce00cc1bb80570fc6000453e89bb01fa0c7c48d820f065633c2150c83d192217840198d13069a1324343861910ae0c3c4908bdf01fa11f4108822282b320f468986950e1e)) (q (ReplayFast.packedGroup 6 0x13dc183839588d616721b9c83f0b9e210c2dd85bd0b9a096c416866b123a08742b485870b56005c4a8880e86bf138c3af43198d46211a11ac0f717821a3411a425386220c64443825314950cd60198323043e31ec378888284b70d5412d412988ea12c40508077025224c40b2414f84be09b40a740b7816e1afa198c67900661a8a183c6b706c607d42a4424f8ae615dc160824e84b7096c1b5884684b720fc417801f0cc22962062c33b05aa097c206833108ba031212cc26d04b1076e45d884483830e7431441b783b6288a0bbc1b7098d053e19b835f0b42183c53f412b8a0e13b42a44129814a17b410283cd02c604861da831681bb1c7431a40cf8c9a2f6a01ac33b0242037425780350086097c4ff40358242053c19d8a2102ee038c12f81290952141401a812b019e2714190414f824204a425481c101920cec4c0814f081e0dac295414f824204a4064803502560cec12d85e7029e076c147c01f06d6203212dc1210676096c4ff414f806a053c09040dd81ba04840e18035029f04ac1be40dd824204a419d816300f601d44ff825b04be037405240c9824204a419d84ad13fe096c12f80c912ee029429680dd8382010c4da40c980ea08140b14035824204a4253835502420cd419d8129130203243c181010fea0a3c25684db029e0374433803500de038c01980430952141452186a50a7221e4225845306e621d418380cc851f0d54090833b02522604064878301ba189c12f804314310376037835506760374438827517ed0326090835502520cec1ca807b01ba12bc4bb8275019221c42d6828f0ace0fca1cac35502420cd419d8a2104be038c0958043143212b44c18708866b0cec094898106aa0cd43c18a2115ae097c257804302ed0cd6094833b00de056c019897706d60e520bbc33b15ae12b409480e118a206e41b586dc825705dc0948355067600cc1b58367066a0da443c825f014a01d41ca812b02b6058c02180e3095a193c65f417786960d3419d812906d20d9c052807506d600cc1ca815b02ee202c0a6880c82ef0cec0948981121a0534391412186d60d5443688d7119e34bc00f40cf84de04842cc8d0502ee22743e480cf0ae105de0bb80e08b33199c03a8121019e0cec137836b0f9222741ca815b0ae3038c07f880d06960ba4190855386221064363417782ee0d9c05241cb80de30f20b6c33b0b12163c45588a702da1b8441a416d80ea3414457835510ce09bc00f866102d9031e19d80c706d2072a296c07b0962058a248c075181107ce10281f30149120e027851288ff136438f443987ce062447984391995114623380a4887f0814233814a88731b6440480570fd2239442188950cc223c41a6892101c61c7c26484d903f617ba212c0ff0b3e0db41b781f7153905261158101011210940a4801284b309640ec442983b2126c11d841b82160ca21e4c5490a8a119425b415380b6080421e815308ca15242828b7a82a7123402d82010cd6054c21e84b70a8208de235857e82a710f4100848d0d3a054c2a285410a0a11ac2a94153887a02c410081530afe066404f846b02ea14b42a4406180c22f743e640f989622a5a030c7890fee01843f780f9046e1fd44fd8020846f1fc417b82370afd03e603087ef026e016c07c880900020f2410383ff867a320a1e4c42d0fe903e603087ef026e016c07c87f5051a00c2030c06105bf08cc405406180c219ac22d4061861e24d440287f70cc2202c03087f513f61892030c05b0bea1984405830f0fe20b7c3358377040e10f405f880905ae169c0d58597034201840f08ac302090b7e02d866110161fc433c8475091a0b7c40481890b2e1fd40338207017e0b5c2d381a10356018425881e10a8a14141ff40618f121fdc24683c10ff6051411d832900c209e408a83bb98f615ea16fc0170bca18fc232843e84a3119431f41398b46210a036c06d0fe9026e16c8a1b079214e2047c06508ea120c372843880cb0eec29d405b8e2e142c246866b083616c447d8ab90d4e271408b81150caa1a0433f85f50656124411d82c1076a15c409c84510b0e14e40478599013610e436186e30e36107c1eb805b00ca000c128408f8a1619ac55c8681083612342d886a70cfe23ec08b89c506560b0432a84910ae2114429c823b0bea0ed409c858713ee023c16f8be507ae107c23f86770baa18c21ddc0b50a71023e047850b091a16c455c86a705be1954340867f092211441dd85390e721cec3268773084618c430342df8a160b7a09fc28d085102b609e80ad027d178e33c8a790d460cb42fc81ad0cb2274a176c45f075d0b2e1a8803f908e00fc40640f5844203d448e40bb818202ec1f64237867a01d44ef82a9021608ec16582ed050900fe648803f0812104c0b58767011229cc2f1403f86ee324443c857f010e0d5c30483590b4e00fc1a3817102ea1d9c58c8c5a807f21e411b803f18b613e43a0403f807e1d0603388f48e6719ec34885bd0b761c42394c2c502cd0c0e181857e82570374094839512ed024609080ff012204ac052461d80ae1fb43108377113a198447a89cf0e3e1324273880d03f6015c3f6884719221874391c10101fe1d9a38fc9e90d262a6c34a867b08421a7a289c4a70242144a388c58f17411c3e0ff80a4813312ac04c47038a0e1bd20a0c6790cca0cac3518a790486) (ReplayFast.packedGroup 6 0x16d633b85d48b3b19fc5ac42cb8d0a0b2c4e740db82c6036c0b243b38766002a2ccc4650b5219222bbc4c9094a2a9c40244eb8b2224ba14ec2d709d506be0d7800a825f0a7400540a38756028c224823b0bea04ba2b8ca030c5e14fc17186c083cb114c2f08a890d5e1c345dd8c0503c9148613587d486bf177c00540d78876035c2b885770e8614845b640d788760d7c646843b06be035c35686330d35035e21d835f0a0e035c1ec435f899212943e6857706be2a9c3f0457789da15da2bccc6f001515de27983d88ae717cc00545718876143a2b7c94f00150afe2f2800a805327a43498695153629f433d842100520afa2b3c7250015111623284448a1f2a4400544dd8bd2002a1e5c6ed001508b62d6822d079506be2d184dd017d06a62878b7303521bfc0d7455d876a028a29bc4ef099914d60fd8379192213bc27a816b0f050bae10084ef02ea0bac0cd453380ae1f92296c0570fc114ae116800a880b101420784fa899b1334279863a899b2ce425287fe862714740a540b5816a0c4a222c1f30295090626686230889047608e856f0dfa1564120873d168904b6096800a895316d400544a78a0a112c2a442ff85fe002a22bc3b31065025e23281d3012d0bde2fd80b684071acc19e800b05ee080c1c64451851a0c0c1c641178dae045c2bd41e3839e078c2d741c189b215b410e8c0b038226aa1f9c1ef0e1d0bb623282ec87a7180400543d180b61f820d1c4570c610356367863501b21c1406a81a302d108462c485fb0cd625e432b80a9065a27cc35341cd839a08421e4c1d514450dce0fa85450a821474228435f896a15e2185c2f10da210741e8891c858b2dcc196425b83c61c82108c10f0352143c0d740d180ae075a047c3330a6e14d4047848501a2046a0edc57f014e1ad20adca9302b5002e00581da82a70a14040c0750afd002e12d882d061e1a140058081108e054c173831e8103002c106825b105a19ac04080fb0fe203dc3e8830f01c61a141088a59132a07e403382c4842319e418f8211151d0b160cc81710615002e005825b105a19ac04080fb0fe203dc3e880e30d0a20c4162841709c61c7c1af8a59132a211c0fc80670cf229ec0cc85cd02ea27bc35185f5068e172a162c08101da20c407e87910dae096c416866b061e1a1405882c5108e0d7c23e84d10cbe16142de81530d210d7e00586851062054c38f42c59062020407680fd0f221b5c058876d0016096c41682c50d1e174c12d882d063319ac45942c581620c3c335835e8017096c416866b010203b407e830f10621e4416288470cf22d5c18c86d700160d7e23e84d10cbe16142e086a280170204076879101fa20c418c800b058a211c12d882d0cd619e45ab830f0d1e173c36784770cbe30b42ae4319810203ec3f880e301ee1f44162884704c220bc0fc8067033205c4106830b8ec231fc2bf421188fa0842162c25b105a0204187830b058a0c7a185c0ed01fa096c41688310f220c744f481e7178a1b3c173c20f05510b163428152857f0f4c1d14235841e0caa058c67b0cfa1612040c23505ce0b1448f80b10fa208d4040884304b620b460584e3013a20c411e40b78c5a02dc315423d861e19ac5ee85e28163096c41680811086247411e82351816138c04e82c506a21fc4058833d0bb20f3c423825b105a0c3c137866b0656277c107825b105a19ac41887910bc625cc08a86cc847b096c490882c81031a1411e8847010220bc4ca801e810308f44238235010210f412d882d0cd629ec2648a790a0a08dc2a44081840202043f8423d858a08f41b181f4847b0afc41d84b504b620b418587d1144a132411e83c8861702c41628305096a2442162c68504b620b4417899512410afe25a823509ee0d6c15f84ad18161324273854503f61fc2138c111065102c612d882d0d0a02c4423892102a70d6c52c40b1846a096c416880f0cf2302c2718831013a02c42c28791061e0b12058c23504b620b460584d909ce1fc405881fb099209c442186850b7219ec3488a59087a0d6c4238153107612b42a0854508be146c4f740b1846a096c60584e70fe213641388843057e10f41a180b085e702cc5aa4271846a096c416880f1816138c04e868512421a2c52c827104b620b418788310f221614162caeb066909c612d882d0b2e247433582710c5a17e448f4271861e09c4195423584b620b44188791046a173c2e882c5101e02742c28921123a1a341788c7a858b096c416866b10621e4413783f3061e2474490868d09160bc4015832b04961b1a11ac35f107e16ec33d8843046a1f4412d882d0cd60b142d5830b061e331441782f306310c2e1f982c586be0b144d5839d06e50b1612d882d06be16f42dd880f095220fc42185cd058a129c42342c5896a014429980170c82343c162859d061512a6335859112a1129e1af85bb0cf6096c41683cd8cd61a8a1afc831013a0d7a11ac3cd013a08d21e6c5b90b9e19ec2dd837310860e7425388471356210c09b82bf12e6122c41d84c90799129e09b82bf04b620b433586a1091626ac28284c909ce10f43f8820118e2152422f89ee86bf0d7c34f4235894e20c41af85850f2208d2253c25b105a203c1f988310f220c3c190891d0d1a324c245802b0d8e103612582a887e7096c416883f0b9a0b541878321123a1a3410e893c879b)))) (q (q (q (ReplayFast.packedGroup 6 0x33da136c25311d1096604480cb075908ce11988f284a723cc1bb8b11139e23d4119c89d08fe187201fc233007d0906165889d0f920a9c00688f2846708cc474423d81f62bd2119c50319bd080609785ca8383015c43c4129840200a2093c5d30dbd034e37786bf0c61018630c876280170c0c005402f84da01ec12c854f0b4900a6119880b02521884147880d03121fd40698029005e0b743e6402f81a608cc4058129051e203433c862103121fd45ab87f701ee02741aa823d0fe500a60698233101604a4147880d0cf22d5c01487f70f121fbc2cb82a7005e1f3407b809d047a049c2c28719066201842ff8252824f17e41984061866a1612017c233101604a40698621051e20340c480670fea00a41aa82070fe602fc03085a704d2200428f8127095a151424d838b005d034e119880b02520a3c40686790c4206243fa8b57006600a43fb878909b20904247864705e2155c2e7858503821fbc2cb86db05b631ec07e831b01a609e41aa823f0fe50706119880b051e203409488050c4206243fa852f00520c0c16a834f15c60702147c28f0f9a015c15d42dd840e1552147c28f05770d6c3fa42a7812a27a40f38bc5054e1612147c233101604a46098233101604a41a687f713d22f140f38585100a1c4c01487ef018a1fcc1878bdf05ce110a011c023038602fa094c8090466202c0148805002e0a3c10e812d057e04a43e6805701ee1fd40e082ff087a15bc42682b88253202415f8029002e08cc40587f702520aec3fa801f08fe203425a86c8857708cc4058129057e00a41bb82ff07ca20345b48207017d0a3e119880b051e282c18f81290f990a3e119880b051e1f3402b80f70fea15b4200800c851f0c3c3f98233101604a41aa828e82531a2c4fd40cf85ba2ed45d5402980520b7a058c21f06220c7a014c2bb0fea015c3e686670fee1e24014834d003e15f440680950d2a1a44271865701620c7c63d87ef05ee1fcc19d8367006a34140f980cf013e04a217bc2bb0fea0d3401486910cae0c7c3c487f7012a1a5427180b10e2631ec19080fd0446083c333832a819f0aec3fa801f0052199c3fb87fb19c610bc54c86950d2227a40d684e30cf6033a014c2bb0fea0d3415d87f500ae1f3433387f70f120bdc38f8a7d012a1a4c2e885cf01fa195c329867d063e00a405886cf18f6083c3f7837f065600d43f9435d835a033a17bc2bb0fea007c40682f706d61fca147c28f0fe90bde34384d109c61e243338419061e025449084d50e150aee350826f0466202c2aa81c30d4a1f345788679057607d426c80230a76288c3238589005a02a42e78b8685772bc435082331016155435287cd01ee070c09e830304de0ddc3c482bb052a0d743f98501123a043c10e82b10b9a1a34404858905ed1a9635083030466081c1a78af110161a74345852e8d431fbc1aa8aeb0fe51a2619c868909511a3e2e785d10d9d1a361a882bf10091a2e00683570c290f9600b83e48c9f15042a4851b096d18ee0d68518807f00fc43c463786aa218231ac05701ee21e458888f50eea00fa14fc45f053d18ce14a82b08c5b0ddc187856a8c5300d442a446388c613ea22ac175084a17b422a840e8c4f015c3f5462580ae1f6a23cc069104d04765b9811c81d711e407584848c47212430fc0570fa5182631b8633056114ce16682c7055d08b62998870801708b400545358a6a002a175c2eb0015115e22b800a8397072c0054425884a002a0a4c149001506d60da800a8c0f1cdc0054415882a002a2d1c5a3001507c60f8800a836706cc00542a18542002a24ac4950015125e24b800a801b0034005455b8ab6002a226c44d00151806375800a874f0e9c00540418082002a1bac3750015063e0c7800a8a9b153400545f398be002a2f8c7af00150426084800a875b0eb4005416182c2002a22ac455001517be30f800a82d705ac00545ed9922002a2f5c771001517a662b800a8bcf326c00545e5981a002a2f1c8170015169e2d3800a8bbf2b5400545dd9252002a05fc0bf00151766543800a887329d400543e78e9a002a1eac6e100150216042800a852f0a5c00542a5854a002a155c2ab00150c06180800a85df0bbc00543b18bba002a044c08900150a6614c800a856f0adc00542b38566002a15ac2b50015022e045800a85fb17c400542b18562002a15cc2b900150896112800a846308c400542f985f2002a17dc2fb001509a617e800a81cf039c53240d58bd60ed4134406981aa10e443a835510ba01a456788088583016c0124173895a1512040c3d5001501a604087e90bbe01a406ac3e711e101a6034868501aa176429782010aa901a604087e900ae0d6c43a402381ee15b426c8a4f004601a2043c087001503562f18377035e03541c285e281ab178c04087e9066e217447880f7061e0c8c019817f112a1f041ad857f13be0cac47980a7021e083c0b98af501aa1a8c1d882c10d361aec264830a81ab03dc32a867f090e1d5401580d487631a9428283b10bb505ce13f81728bc702043f485df80ae21d2040c081067a054e21c88748103020421c887506aa217418780e306460874154823b02a610e44b64081887221d41aa885d03f202040ad45d583f215562aa800a852b0a5400545d385820aa2157c2af001508ae115800a8b7b212401a88128a13142434086650d49) (ReplayFast.packedGroup 6 0x10841be837b0c9a073c37c8293177a0af4025878516a22a6401a80450d3d0af60e7856508fd0a4e4fc832b057a078a142c1b1056508ce16b82b88407000428741e5896a00fa0d3c4f7007d06661bb8961067a066422888e683330d5442c830f0baa18e4014414b86aa216448e835510b2087403d833d060609f414240e58fca114c1e38ce70f7222341bb80e51046052c29c853f034e0d5442c866b06b600fc02d859d035616340f28941073e0a4a0a5c7e501ca208c3dc888d09ae0d5442c866b06ee0d6c01f859d038206ac0f240e588a60f1c67387b9111a0ddc137835510b219ac07284cb09ae13644738203007e16740e085b501a503961aa88590cd60c0c1a7833d04de18843dc888d06ee14e429f81a703860d6c2bf803f0a5e01d4284859d0d0a034c0ad85b501c61d7a04fc23311ce066404f887101be08b41a5803f082a00a420582530d3611540a5409f86b608cc473828d04de0c9c1ab81f50ab60d0c175802901f6247410e857f03ea0a3404c809f04d2042430d82a9047604140a285b707560f741ef80e485d70a341ab81f505d612942f4857f07fa3462119c23304c60b2e1ad803e84c70ddc16542338d0a1ee44468871046600820ccc2f504c60c3c01f80df06420a3407d819885eb098c2058abb033300a40cc869a84c7129455d8028833315cc1af8d1909e20c3c19080e3078905060cf802882770664014413588d234aa03bc09f08ce01dc1f8816301b60eac09a409790ea09bc04c846500ce0bd409d83ab0956098c04b83f1074a0ea445f8a330a36152a09dc875013221dc4368475007600a40a0861702761f520a0c02910ea0afc04c88770cf2119433284e3060e197c33c886310ea199435185f50b82190c0a083010b022122183c09910ee0c3c424836706d20fcc1d980be85eb125c43a42df91aa0b7602d885e85970fdc0d7c1af00510b1e2788028851f022c014428384a600a213dc59b1976085e04c88ac841305d401440378ab200da0f9c62710ed05ce28d8172825714544a940a189da1a6a04cc43b013213b428740998cc2028404c803f01bf034443840d78b22208a050c0a101ae10ec2eb86610d3607cc17f812b071a08244d480df0a4612c43228649042e0c3211bc4ad0a3e27b206fc12b0afe0d6423586450c920c342e480df042e0d2403b86d302b9082609b845883e70c1421d85d70d3604ac1c682370c8a19242e482830c1104ae0fa85250c19035e21d84a51919028617b84f30af1026626e80a103e6026410382cb08761a1409580d7099213cc266801d0026006c1cd80fb04f6289414740d7887607cc183851d0b161aac32240a1872a07ca04cc1f3072a02640f982cb08760b1c0fa812b014213cc17b40a1860e150427b84b68133119421d81f3058e07d4095809901ae0284104844f0af108260f982cb0d0a0c1c26484cd17c20a3a050c43b03e6119416380a104110b1e17a8a2e841302940fa8312814307cc21d809908ca0b2c34280a104120dcc09584c9099a2a9c14741f388760b7426e82df09e6198422f83fb058e07cc116431b80ae204a163c613058e191216fc2cb05be0bde3308d1885bf0b7421d850709da150c2cf42dd89ba10ec16e844f0d350b76165843b05ba117c23585230cc21ab430980a50372131c68c42dd9972167c21d82cb0d0a015c4d482050a9204ac27984cd06d61b6456c42cb8876182c16586ac85b7189443342cb8bae182c21d851d079614742eb846b0b26029215dc52d10d90a3e27684f319c109e62cf83010bb909b61bb82558b4602fa129c17f0a6d019e033887684570a8411582ae84830a5422b423980da204a119ccbd10e1089e115837483f70dac01f41df8e0600fa0e3c05b103d070601983db0dfe2eea0b0c1fb0051052e2b98d18827705840fd85ed0f0603fc0b88199069213bc27a85e2824b029c2bf40e58a82318c0a540dd83be2fac527403f807e09b2048c21f047e247409d8328807f31a4048882b059600fc474889d0f920a9c23f8abb005207ec120825310f10246048862101ba2c4436281250aaa23d2048c09101ba09bc23c843d01ca21e206ecb1111ea03741378479024a00fc165889d0f921554010887882db0ea42594125962223d4048889d0f9207ec1038029038e21e206ec091162223d409288e9040e037443c415f844e0952092c09101ca0ffc43c40e58c3a23a206ec621059608ca064c5ed005100be257802e812331a444e82cb08fe1a14310852f012200c443c409185962f4440e8d1d17262f144618b5a807f218401f882b0192024447a82cb0c6e21e42be8c010b9a00a447485810a560be42ee40918c6e02440e087ec812300fc41580c910c20d5443c8c0100520cec2f6836906ce160439182a1012210e43b386990be1032658888f5059603243f680e5007e22743e48a010aa608e2064c8e9007e20ac064815f10c103260928861007e20ac1aa8879019223d41658033113a22bc6628a7d0cae196c1888691084623a4062816d076e1ccc127847b01b90496474803310c200fc415835510f223d40648125115e0b2c44e80c5076e1ccc21782331532079c4f4835c824b038c430803f10560cec25883670249057e064848d096201ec241864a824b07cc0b2815f00ea0492136c6350fd900fe01f88e904f209b444e87c90cc20a9c47a427986ee)) (q (ReplayFast.packedGroup 6 0x74c35e81350afd0b96182830a8183137418382f1080e1af418680fb05fe026435e866110460b9423780c105ed0bc649383070cc212ec35e84dd061a0c4c35e8099180e00cc4b3865d07220e7c1d0821f0f720a6c1788a430afe161436885570d46029c30185ae8627137435e80fb061b0b1c34d430b867a07e41c64307860e175c186820085cb0b943a443078d7a198431085db1a320b8434d80fb086a1af417f82f785720bd610e865c85c3094c34d42dd90ea026443b422b869213142a480c10bb208ac2d942d1810e066a166c4ab0756069c24f42c58c9215240f783b284a3074c12841b98412131a0c9c863037232e443b847f037232e443b819310ea0794019886303bf274438f89e904ce116a0c9c1b9197221dc43a82c5059a21c400b82dd0326014401f81df045e069c168863e85bb218c23f42d188ca11ac22f83c1014a28cc168846c859b32e403642c5837221d415f88708373218c3cc8cb9054e21da0bec4130be606e40be428f82e21e0a13ac1710be50596192831f01fa0c44367407180e204040b2412b88c2277a039c07306920b3409585e3051e096c13a819a82570964263812b19520192039c16f02e2082415081b30f0601cc0448227014a07fc23380cc857b0a3c15c4279820203fc3c141dd834e0774436427583fe160a0bfc17f09f9041e0bf8106832f05fc27f408d82fe02320bec17f02f9040e0bf81028053065c014419b833600a20f7c1ef005107fe0ff802884cb1294014425b89ea00a212cc4ef005107ae0f5802883db07b40144087810e00a20cac1950051022604480288203040401441fd83fa00a20fbc1f7005107e60fc802881ff03fc014425389f200a20c8c191005105be0b7802882e305c4014424d8d3a14ba124c69d0d89013634e804c84831a7430d403f8d5a00fa117c51d007d08b61e7803e84270cbc01f420d86de00fa0f1c365007d075e1b1803e839f0dc401f41bd870200fa0dbc361007d06d6305803e80a3014401f41a98d6e00fa0cfc6b3007d05d633881a8815b2b9c056416b861e110a0adc53513f505663398710829b0de44fd41498962111209cc4db036d04c617f81388237000c4f840c78b56031a074c4b1087d033e13a81b481970bec1d34041810a010204dc22f0931023e06082648117000c5ef4083822a31ea035c3f300510196283803e808f04c428f84a28007000c023806180ae26a2023c003026e011c1a580290006018400084a480c30d2c01480cb00050126205803e808f10b401f4003869600a41a685ed008e2434024800300ca01ac030815880d717b40b8816f0f4602940448295045501962f6890d010e01d421c81f705f2065c0668175084e2ce2001cb7d069a000c47882e100920d2c01480470bda243403283c51672022c546819e80cb0d341a5804900520186000825280070124023834b00520d34030800304a501862f6890d078a10e40ac8b3902de022c12080a480930d2c014834d0bda1024209812f0be605ac0b787a3011208ac22b804910be0dac0c4803e80930d2c01485ed069a1024209816b0f46022409780470be605bc115804903ee2434035832710be0ddc19f815a80930d2c01485ed069a1024209816b0f46011c2f9816f011204dc052859f0a6600fc11881d6808f0d343134005808e0124194879480030194041804b000200140308c85006614ec1878b510552073c047820f061606f40f1408f80ae0c7424282a913be0ccc107830b0df10186030804a800b0014600802900ae0522032c083009600140008033180200a402b8c85061e24745a880e300ca2d4c26480e90fad019607680fd061e00cc02b80610a76019429c82c50552277c047830b0df2078c08d824d0136051a047c249049615ec37d808e80c30014600802906ee0182065c377019d020e025836b0009018626480ce80970184025800380ae1fac600802906ee17b4001890d01a2007c12c87a3010634bc1c482dc80c3012c02b87eb180200a41bb80ca80033004014804b00ae0ddc00087eb00c2032e0c4803f0bda10941b6890d0f46167c1b7836b0cde0224035885f032e056c1a3822b067d018602b87eb180200a41bb85ed121a000c068801f0a1634bc04182590f45000e2f6890d007e10941b687a30cde0224065819e800300141b58005009600cc600802900ae0ddc001800102a632141878b5100c205263eb8b1316a6038c26480e98872167a030c3db000a30040148377019e132427c84f104b60c2c2d780610b12105417b40cf8bda0bd2030c5d3019d000600280030a0a300400080610551000600080290ace1ab43058cec80c30124002850500021bd41ed824d00c208740028c010052137413c4061861e0c8c2b384c9083a18142d74005829a00fa001c311000a08342828033180200a41bb869d057a054c183820f04260c8c64283db047e0924030865f062616e41fc85c30b7e19840018ce9045a208c21281490eed000e001800513aa18ac2bd853108a629bc074406188ee11d423e851904b60182189c009000a12fc34185e10cb2135c12d43078552321217ac661045a10942cf8777020210e2175c5590ae90af600085670dea1ab4305840d19d90a4e1b6803e809700cc1a6804a819719bc04480cb032e02941d9817508c61942025c4d900ae1a4c5e8857d1536195c33d8a7d0722) (ReplayFast.packedGroup 6 0x2920b1c30f024e1b040d2832c81b303ec22040a1814203620aec0871115053e025814b847221dc0a4c35117fd04fe1688af90281049617f85c6823f0ce4100402180060082087c205094104260b0820d05260a84052808708ce2a8206bc0d7057103b64d487ea81cb138c33d853c81bf0a4c10680a481b3050406bc293041a053a024c2ef076608bc0a440318062239c2818048819b069c4da405b825208b402d40a183ee07ac06640498142000402440d183fa07b4066c2930149028643882710062098c4734085810e0504014820902e213ec2ef80850532101203cc06316de30e407383ba80b70e340f185a68093016c4388129009200c44738075870e02fa024c04900b70ddc06f8003111a1ee40fd802110b10126438812910e2156c01888e7070602fa018c03110e203440c5804901f600c44388003124101260188871000200c443880d10092099434d835f0ae6346403281b8806300c40cf87b9051a223403a829b00b501d6018828d00ea208c02d86bd11ca1f9407d812501ca052c453407580621af4472819f00b60a3444687b906aa21640d5850902fd016e02d823a80e31714224405b861e016c67a805b061e0c8407e80ed063e01d4064807080eb22343dc82e70d8d01c6187805b064203b407e888d0f720aa4038823f0805016e018828d033e016c07b891d043a2bd40e683770d0a22343dc83530e561c9c380816901b231ec4118303021203342b982bc80b71f940fc805b058e047a02dc031051a1a140cf805b0fca07e446786bd11ca0ddc0d983530e561cec0388823067a04942bf80e513be01d4453810b095e058a038c07900620a340cf805b0fca07e446786bd11ca1bdc2c683bd0142229c257854f0eee04040448071028200a41c5825302b9028664b80e480f300c43f281f90d2e0d7c2b9811f1a3100c611d80310fca0b2c03c888d0f720b04050835f0ae6033668c82c7013f0a9408f40318062027a060c4ab034e10a203cc2cb01420d7c2b98d19013e0304276830306ae07d42bf8a9f0456119c03c80cc8183027c04c819901420d7c2b98d1916c204fc42c87e511ca09bc2e687b919d213b41bb835703ea047c327857f038a112c05380d2813f08ec01988230182028406b817301ee2cb42e6888d0f720c3c07a891d043e09cc087809f1506049c140417381420d7c2b98d19165a17343f2868910b205cc093868910b202841af85731a3212ec44687b902fa05fe05583db039105ce276820702e5035e46780d717ba08ea06bc0a106be15cc68c88cf0fca035c5a0817d858e07e408fc20905a215fa06bc68910b2208c04fcaeb013d030637b80d701810286134803104d2047c34d8577119e08dc14880a10b4e05f460b8108823f02842098409023e0ad432e411f84d203ec08f814586060c2a08fc26901f607e4071817f180e02841bb868910461bdc47281370b7222343dc8859023e17d42758213035614240ba8570823f216441180330b9608645758145020a0ed42db847307560f8408f88ce82ff09a4060817f01f60c2442c82e515d6208a0bfc0a1082610242bc817f05ea0bfc2f282b105720a5c0ca8191010e02240528ac708210ad610e869b02fe17cc0c883e68523099434d42698d361f9405084c90afe09a457d81088143028468c82cb07d20b8444687b905221f9414dc2c104750a4617084db01f6105c44687b900621a6c41184350cba1a2410e821f0442216411e80eb02ea0adc15c86cf01560a4416b860304860b0a050c2cb06aa2164050830d111a1ee434d84c905821f94018857f1046029c154829b02ea090c2bd42818d6211845034271859621c2056c0ad160a04f212bc171005108ee1aa8858840312a40fe85a0831707ec42c416d842608020aec20902e234643bb812f01120ad20a7c087014904e6256822f031504862e682b8807f014c01f83c0810b0214219842708620ae2086c0890202050202cc8ad00b20d540864059915a0164086c13910ed016642f88ad04de00bc44c87c506ee016409087ea80b300cc1e481d501e2151c15184df099e01640a1810d09aa017c47f86b90d7e1abc12582eb0b762572090c33d0c4207c412682ca822300445df872904ad001e41488ad11ce16b418981d911aa19a4088807b0a26217c00384b1001621dc00186d91242058423880e3076a047e18b815c800f16b40034111905222b42d681d9023e2352017c5890b2e165441488ad022200bc3f5814f0476097c42f827111aa12ac20d83be805f165445688e70b2e20a42c4802f11aa01ec289885f0cd60444258830f001621dc001832101c603ec0b0828102ba0484238402f82da00ba140c003061e19ac19080e30501053e2c485870b2a22b40ec88d50b2e20a408fc7eb00ae21dc0a7885f0cd2157448041118b2a22b42cb882911ce16242c3831d03b2235400387eb0cd2015c43b814f10be044423883b51531001e0ec88d500f6144c42f800105ee21dc19e86150e6a2d04003860f08ba03fc08f431d8b12165c189c82904be09f442f43078902009217bc25d03b2235402d81bd0a190bc6043857e854b07f42bf426b861e335200fc003003d064e0c9881283af015c135403f834e00fa0e9c82909d6217a0dfc1e303ae02920bcc1e5007d033615280cc818303041654177837e05da09ac01b02f224ea060c4dd0182))) (q (q (ReplayFast.packedGroup 6 0x31ec3ae8b16819f070c0b087070a41030e07e86628147006c09483770146095442f40a38012006c0298079105222b444c87c502520ddc17880c30fd6028c14182b504ea0b02061c59b061e018c50080f50122039c39640bd874203f44b940a7887a0492029c00900360784029801f1092064c03380a710da03540ca852080a7002400d805300f204a417880a70266028c2648283144a0ad407182570581028e178810d058e050407f87a305320af203cc12904d901d62fa845a80e710f423282ff042e1922029c01b00120d0c02980ed10be0c3c0538a370265014e094837700ea156a004c01b00e602f403c8009019d00fe02881e5007d0026004885f10ee0c3c001832101c6028412c8283048605b2004c0a300d600cc06180030522054c09b82a904de03742ca80d306420c7c07180fd16a2079c4f48bc50012161439d86e7004203841e080530426028412c825b15b10386161813704de123425681a7077a2b14293819f073a02244294009872600241c882230a4e1ba438a40dd909e219c3d2887b004f0c3c045892103ce2f1401382350a79034e1618657041a037c34882a1010e0482067c079017a01cc00d8623061e07cc051806b00662d4406780030185033e10d830f140200843ea40bd80e6006c03c80bd02c20a440c488770187019c04040bd80f201cc154801b03ae07cc1a08067058602040f7806b04ba063a040c0bf054205bc0cd8bed0556020203cc01b00e601e204fc5f9079901e60948377060600b404f80bf048501ce00d80c3017a042406482cd0c460c3c0f980a300d60f1c10d80730faa265c3f08cc513d2106403c80e302a604ec0f38bc5099219dc50d8731074501ce02b80728187006c05e801f00ce030c0b084950371030e0eb8072817b006c1e3812906ee09bc18180bf000d027e12c809e80f309f402880170209006e0fa80790002006c43b814b05520b0c28180df05f202fc0fb80c30e7d02ae0f68224814f032414b40a3837a0a6a03cc2cb003707d400d80418096019c43b814b0cf20fdc1618647092a1734040839d1356038c067819880530784051401b805202f402080ab0052006c01682630f8a226442f882900f208f40e4817e80f322b4016882911321f1433281f905e201e44788509038206ac0698417014e15fa069c4fb167204340cd81b302e2104203cc30f00f102ae01480ab017b17343a28242815700a400d802d010b098c3f5889910be20a4017c0f7150605ca016c2c306060a4c040401b83660a5c16183030102026c15881ed073204bc00d4029805217340178217049a00b43a282de805b085c03882170b9a04dc25d83770cca07c419e8111010a1f1444c885f04d222b441481c108a606ac08b80ab0c56058c0168bc2810b17343a240298052010613182de805300bc0208ab7032e130c06482f1005203fc080840e80f3005c17f812d043a15fc19180e30109010625d82010082001404f84e11132217c41488f1035605fa020c4130402085400b82ff025a0b9404f402f86ee010426480bd0b9a29ec002821b0fd6217c308817511aa03dc2e6821704d201c40178271024e0374229807901a502f60208197098219941bb82a5017a0b542d880e10686071c2ad824d0c4215ac31680f503b50386161830303b102f6152841304020d0c10a855b0972128c12682ff0afe0d645dc80848083010413b407183c201c2020c2cf042e093420981fd045208fc1ab809f00e2090408184b900a604140bb85a7014a01041a182190ab602f41574041892a010420785b3098e127407042cf859e09de16a809f09c2151c13b885e82ef14a40bb84a2825b04b4149cbed057108560f0844905260b4c10a42cf8402104c1ab809f042a13843f58cdb105108560f0844907560a4c120821504320bfc158420188260aa4161830301020ae41588bed08920b3c12082c30afe08041c28c2285cb087406c41c7838e204214dc25d0535090e115824316710b8660a819285ab0f443e94205840a01a2088ccbb022211e2163c2090335044665d83ea806304440184097812e00c214fc29f0061057e0af8030846308c401842c38a5600c2005c00b00610b061e980308103020401842bf8b3200c215ec5e70061031e0638030818b031401842b787ea00c215ac60700610aa616a80308537143401841e183c200c214bc44700610a4e1e18030802f005c0184291889a00c2147c6010061026e04d80308197032c018428d8a9a00c2140c5ef006109c6657803084d3220401842658bd600c2096c12d0061094e1ea803084870ec4018423f8ac600c211dc5a9006108de1d4803084570bf401842298ac200c2112c5690061085e15f8030840b16ac01842018ade00c20fec55f006107d6330803083db0e9401841eb8b5a00c20f1c299044a0ac20ecc2f10571073611f83150655029e05383ee8393090c1544131826202fa0a1cb3508c104ae093812b17d60bcc0a140ad8cca09fc05641b984f206620d1c33d060615fc24882a880772b3c01d85bc822f0b8c0d14115822a045a0d4c899115a217c03181ab0da9069610b88aa833f12243c5413b827605040b88089045106660a0813b01120a3a0cac1610299064631981688317308c2d0417d859e0132038c44900e20764169824082e7199418780f50d6903460d482ff01a20e320b4c1f703d6) (ReplayFast.packedGroup 6 0xc440f80530c51018e1aa882910be014e16181a28063001c0fa84ad00e60d54108885e8017001c03181f5004e16242fd866706ee03ec1cb83f70f8a1fac1aa885f061e071400580310caa1a043aa805280c7005c0fa802706ee04a403182551051018e00381f500ca0166181812906ee02fa013c01708f202641bb82ff00aa081c01380bf11a9009e0038479087a026433384ad004e20a433c857f15c2043a02ac00700b2005c23c809900c6163c02a85031051015600382ff042e10f4102828d01960b0c320829f073a112c23583d700aa094c144833703620b4c0b382b300220232031c43d0132002445687db103203c4065828b08d61684427405988f2005c094802f06aa029a018c979000d009e1aa8026802f0b2c0fa800700b217ec310824d006201a40318009002e0512034c03106ee13840fc825480b300c41aa8007004e02041bb84e103f204c2018c355000e0ddc02c85fb0b12001401884530c5e01a403a858d00e101d6131885e80e3001c33681c102a21afa034c0b3015e266452787ea80b30214017c009005e01a2018c00904c622b200ec265003900be182802c802f005c003402d858601a4102802c804f081419e8069060a0096003821705860ac40d88286802f138402c400983ea001c0388031005e22643e2802706aa217c00b8025001203ec46a88f11052074c23a85f7090e2a9c20f84d30b0a19d4041891c80e3001c018802f004a23c42fd806300130d5400440318596001c01787eb004a23c42fd803100c70d540e94031800e00bc2c485fb000e07ac137802701e21f141bb805f06060d54161807110be071400585cd01360ac4031808c8017049c05b4009800e002c10384b1004e07ac19e8008802f002c11682070962009c0d385450de6005c569400980f603e40188008805f00bc1654073985a001a017c3f7004d0096039800b804a00bc1aa8007078e1f14013885f09b603ec00588290b22091c06c8221043e2e342424025804a00bc46a8b41004d00960178355004e1fac44c87c5091a009442f405b81de04f4649811c805f0524013c075005e009c005882900b6001c116811f00fd016e0038027001620a4017807311e2163466a402780ea00bc03988f1004e016c0db800700cb1fac33380f7113217ec13f86a280b7001c414805b10bd009e032802680b70d0c2c6805a80eb00bc03c4073847601ca017c007005e002c03b8075010320a403fcaeb10bd01de017811f00ee09340db407783f20bfc0ae85a080eb07e4136406583d60b0c19b818a805f0d5400383c700ca1f1444c87eb10be0bc407b830f00e20d0c41481d3005e034450588f10442087c2fe82a315061ac2038c00703d60c0c16185d906ea059c215857e80cb0ddc0d74063836210aa02fc2c303d608ac055404195d6001a013c00703d60c0c16183570afe03240b3842a800f07d4003804080370b643ac8a98800f001c01380c50036017c00f82e080bf001c01380c50036007c11c4027804e01060fd8006807f0c6c3e7402783ae009c00d83f710ed009e01381d7000e006c43b80670a4203dc01f88670082204c1a2859b00c6033c50380bf02160b5c1dc404184be0adc1548081058607bc03582c900fe0dd201fc00703ae148407b879910c6078401f8813068a025c2cb805d0cca027422d8a790bfe082c0d680ac807f001c3328075056d00a611b82310449009e020801b86aa001a00bc22d00ca03a40df400783ea001a004c0db020d001e00380090a06217c36c82cb10ed001e00480330036007c00385030f8a226442f8877105203ec1878029115a09ec191821d0442087c00b88f1035606a43f58207007e009c0998475144a1d542698053022e04544ef40538b6a19fc0bd4027861e03ec1918221095a014c3548a43091603ac1cf809f004d014e18780fb0646088410e827b0992134c2728053022e277c02f854b0a0a0634089859d004d017e225808f046618c2029c5b50cfe0c6201fc8ad035609ec44c87c50b9a090c08b89df0216045446a84ad0a36128a00bc01705fe00b610b812c805307841e3850310be0c3c07d8829003e21dc44c87c500e623c42cb80c31242247410e821f035600b43f58207096200a42e68071026611d451281470992061c28283db0a96112c0c086b105c62fac05c402983c200a411289e3026500b60a18272800f002401f885f003e21dc00388ad04d622643e2826f05860a440348595005a173412181270976014c0d187ea80a7165407d81c5016e17e4029848b14860e7c57f805f03a2293a029c4e503061abc02f8a4e800f09bc1e38006807f0fdc0044027839a1b3a004c01b0012014c051833f004e00fc3e2889910be008443b403f807e054c088800500ee030408d88630326019c4338091032a1f52048c0c301ee018c048812b013a039c34740779026014640a80211021009e0f0802703e60584258807701bd009e02881530066009c00280930183212c61382a68127078406080d502c212c4049819300ce0532049c30f0006024c190888501c62bb415640d584360a9c0498c4717ba21b2013c05102a600cc40988150f1a20445be80268147014c165403f802e00fa028c05103ca085c1284053801200cc00d80530146007c42488630f3221dc0c9806710ce204c1878679019e053429080f700c62f745058b6f01ce)) (q (ReplayFast.packedGroup 6 0x2400081610586002c13084ad034e2b14064800d04b60964523800f81120ad4009400d802a2b14064810d148d00260fa8009001e0034409879910c6002c0338877007a0a9a007c00d03ea00b2006c1f50012002c43b8067001a00f400780070012005c00a826f0f32218c2c486670a0602545e281e713d2058401b85850c9a02fc1da86fb0eb60a840d081390a2e21b42178b3110ce042c08c84b100f62794490400f80120034005887700ce09bc31082490012005400386790bf6162401d8161017e0b5c57e84a70c5d0036004801510ee019c0068503001e004607f80a0801f002400a88770a0600c406480e30f060664044822702d100360038009001630b443b400b83ea002c02380108017002400380110002002c0078153003e079401080430032006c00e800d10bd0076004800700160044000801f02a60084021801b001e079400c800500060f8c33389e900a20104425884f10aa009c05e80b101ca1c7a00dc015095a048a00cc28d05da032a008c0090016019c43b8011005a00f400d80070012005400c81530046079401088670a0607740b082790052073c00e85488047001c00488630cce077a00dc011005a002c00c80490071004600488770022002400d8152803b11ac22f81350149006e004801504de0bec05f803b02c10046004801510ee019c431815308fe30540a6821705860bec0c8400b83ea0024003800b004a000400880e302a6199c00e801f00060084021803f00461f1444c8829034a235423a8a25076e154425e801b17821d72011c0090006007c0a9850300460c92012c0090022019c43b8025005e00f60048015182a0652017c00901c6054c192821d007a00540048503005e09e2024c009002a212443b80e3159e2484080815a804b00240a9802d003a0094016401183ea0042010c01503ca085c02482be802300840088047803e07ea01ec503007900fe00a84ad019900f610b80d70602037a010c0150012054c008801d005a019c16e80210f06056c0178503014100be54784e70191008600a850302c2043200ec015040a0bec146833b018e072c1cc401183ea002e00e800b00220084020885f0a06067a010c02f10222df455d80c88017002400a801d005a0084017800b0082217c4258c270a0600f2005c015005a002c408881516fa2aec01ec1610e3e1324086402180121e0c397838f00421e2a01cc015001200b403382dd10922b3c0b08198805f00240038493102500b6004814e803b00240a98217040a0b0c17d828d004a00b41cc82ed0196190c0f2802f0072017c00e4039800e2fb41d782b3081205f2017c007002a101c20983af009a01ec0af402d802a001c161806f00720a141444025801200540a982fb040a085c000886300ce21dc23f814d005a00940f1815702aa026c2d24027800e212c42a83b70c79005e09b8015802a015c0768503000e0054030805701da265c3c287d70cce005c013809513d22f140f3858502ca106429e8887041e0cac0174037800e27a42c287190e2602540b280370a7a05ac07e81bb049d009e0048007002a0184025805701da265c3c287d7002e054c013871f09a2138c20c803d0f9e02c429e867b0d22099c275802e807b0bec0164027802e079410b8465004e08ec31f825904b606d41ec402f83f6187a011c0df041a08740438280802b002400a85030e1100560038009007e00bc0118621002e07d403380c901be07fc04382d1008e066409f8209002a08c401e828f0449011e00481f500ce07fc043846705a204fc104823704620a3c21b82b5146500fe00b802f01be00240fa887703fe0be405f402f8012001c01185890cce1f544318017005e07540798a2711f2136c5118af5027a061431d86ca805f00240178009002e1f5407b81f500630024161887709b2302c2e680df010e0be415c402f83ea08e2014c1b502f1008e00480230faa1e644318029102600bc4ac82dc805f001c33380f30b22075450984db060e289c02d40298012008c43a87d5051a0e7407989670916139c16e4023801207d40118238804f079410b823b08ca0afc162822f0765008e00487d510ea09bc14682fb073a03dc24584c9040607cc0118026802f0024003801703ea07cc6168152802f002400386210a42075c07b801701320b7403383f7004e00fc2c8802f0576013c4b9839d00520b6c50883b7016a00c2014c21708ca08ec01483ed00fa22fc05d813e805f001c00481d70a42005c31082dd07ee03dc013803f0b220d14017805d00620b6c255804707660d9c03580be80630024003879907ee03dc5088b6f019e07a405f82450539009e00482170c420b7416182fb017e0ac414a806a802f005c00486210d0a0fdc018806d004d00c60048685179e08e200bc1f5002d00be00480070c460d040128aeb007d0096310820505f60092013c2fb0045005e004805710ed003600388ad1052067446a400b88f2026441440098596002413181f500823352004c017001207d4005807300c5002e0fa802f105211e4103800c8013001c33381f500aa17ec004845b105100260038009001601540fa8589004e22b41db80a8804f001c00580550012199c00b85890bf60e5c33c8afd0a2201641a88bc509d21614389802706aa001c3e9884f01e206ec0ac4027800e199c0b5824b05d5002e00b80270016) (ReplayFast.packedGroup 3 0x7d400080090236002a000c00900160004022826103f60142000c00900060254137800101f6140c36c82e906421f1444c885f0622004c363802b12e50006161826f0012000400280c9001a132412d825914362d4c0078007050609d43d140078012000c0058007006610642468ceb03ce27a45e28585006e29bc00883a2802700d400a40078b12001a008c3b7000d003600a80090002058400582610192043400680110f45003600a80090016098400180d3198a038c0504005800e0054004800b0cce000c04a8035000a003431488d5110a0c3c045892103ce27a45e2858501fa08d436b400d802a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  intro h22 h26 h28 h42 h44 h50 h58 h60 h64 h93 h94 h95 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3972,(R u1 Z5 1),(R u1 Z5 1)⟩,Z800,(R u37 (R Z1888 u5 5) 37),Z2817⟩,⟨⟨Z190,Z4082,Z190,Z190⟩,Z1004,(R u42 Z2135 42),(R u57 Z3117 57)⟩,⟨Z477,Z1224,(R Z2380 u106 106),Z3441⟩,⟨Z664,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2643 u113 113),Z3868⟩⟩,⟨⟨⟨Z35,Z3992,Z35,Z35⟩,(R u26 Z878 26),(R u37 Z1911 37),Z2859⟩,⟨⟨(R u71 Z321 71),Z4103,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,(R Z2218 u105 105),(R (R Z3232 u64 64) u191 191)⟩,⟨Z522,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2414,Z3548⟩,⟨Z705,(R u42 Z1727 42),Z2677,Z3913⟩⟩,⟨⟨⟨Z87,(R Z4012 u22 22),Z87,Z87⟩,Z921,(R u37 (R u7 Z1974 7) 37),Z2907⟩,⟨⟨(R u71 Z364 71),Z4124,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1148 7),(R u101 Z2304 101),Z3310⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1443 u90 90) u124 124),Z2462,Z3651⟩,⟨(R u95 (R u71 Z751 71) 95),Z1813,(R u37 Z2712 37),Z3931⟩⟩,⟨⟨⟨Z160,Z4049,Z160,Z160⟩,Z954,Z2052,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4152,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1200,Z2345,Z3328⟩,⟨Z596,(R u95 Z1586 95),(R u122 Z2584 122),Z3756⟩,⟨Z777,Z1854,Z2790,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3976,(R u1 Z17 1),(R u1 Z17 1)⟩,Z804,(R u101 Z1892 101),Z2833⟩,⟨⟨Z290,Z4089,Z290,Z290⟩,Z1019,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3167⟩,⟨(R (R Z492 u90 90) u106 106),Z1228,Z2385,Z3470⟩,⟨(R Z673 u142 142),(R u95 Z1642 95),(R u60 Z2652 60),Z3897⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,(R u101 Z1934 101),Z2875⟩,⟨⟨(R u7 Z337 7),Z4109,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1115,(R (R Z2222 u105 105) u123 123),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z529,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2421,Z3599⟩,⟨(R u7 Z716 7),Z1754,Z2685,Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4035,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z928,(R u101 (R u71 Z2000 71) 101),Z2911⟩,⟨⟨(R u71 Z369 71),Z4130,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),Z2329,(R Z3315 u124 124)⟩,⟨Z579,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2476,Z3666⟩,⟨Z762,Z1819,(R u101 Z2742 101),Z3937⟩⟩,⟨⟨⟨Z164,Z4068,Z164,Z164⟩,Z964,Z2056,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u26 Z446 26),(R Z4157 u50 50),(R u26 Z446 26),(R u26 Z446 26)⟩,(R Z1205 u22 22),Z2349,Z3357⟩,⟨(R (R Z623 u5 5) u29 29),(R u95 (R u93 Z1591 93) 95),(R Z2590 u113 113),Z3774⟩,⟨Z782,Z1865,Z2794,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z821 1),(R u101 Z1899 101),Z2839⟩,⟨⟨(R u7 Z305 7),Z4093,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1023,(R (R Z2191 u44 44) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z503,(R u57 (R u26 Z1244 26) 57),Z2394,Z3488⟩,⟨Z687,(R u37 (R u1 Z1666 1) 37),(R u60 Z2656 60),(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4003 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,(R u101 Z1938 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1124 u94 94),Z2267,Z3293⟩,⟨Z538,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2437,Z3632⟩,⟨(R u71 Z733 71),(R Z1762 u106 106),(R Z2695 u124 124),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4039,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z940,Z2026,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z389 1),Z4142,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u95 (R u71 Z1172 71) 95),(R u42 Z2335 42),Z3319⟩,⟨Z586,(R u26 Z1519 26),Z2485,Z3690⟩,⟨Z769,(R (R Z1840 u44 44) u164 164),Z2767,(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z182,(R Z4073 u50 50),Z182,Z182⟩,Z971,Z2060,(R u57 Z3012 57)⟩,⟨⟨(R u26 Z452 26),Z4163,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1213,Z2365,Z3385⟩,⟨(R u93 Z631 93),(R u95 Z1597 95),Z2613,Z3820⟩,⟨Z790,Z1869,Z2798,(R Z3961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3987,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),(R u37 Z1906 37),Z2850⟩,⟨⟨(R u7 Z316 7),Z4099,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1054 93),Z2201,(R u122 Z3201 122)⟩,⟨Z514,(R u26 Z1293 26),Z2408,Z3501⟩,⟨(R Z701 u94 94),(R u101 (R u65 Z1692 65) 101),Z2666,Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4007 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z916 u90 90),Z1958,Z2899⟩,⟨⟨(R Z360 u136 136),(R Z4120 u50 50),(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1128 u94 94),(R (R Z2275 u106 106) u124 124),Z3300⟩,⟨Z547,Z1426,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u95 (R u71 Z745 71) 95),Z1787,Z2700,(R Z3927 u50 50)⟩⟩,⟨⟨⟨Z156,(R Z4044 u50 50),Z156,Z156⟩,Z947,Z2031,(R u57 Z2926 57)⟩,⟨⟨(R Z410 u137 137),(R Z4147 u50 50),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1187,(R u42 Z2341 42),Z3323⟩,⟨Z592,(R u95 (R u93 Z1582 93) 95),(R u57 Z2503 57),Z3750⟩,⟨Z773,Z1845,Z2783,Z3947⟩⟩,⟨⟨⟨Z186,Z4078,Z186,Z186⟩,(R (R Z992 u28 28) u148 148),(R u57 (R u42 Z2074 42) 57),(R u57 Z3106 57)⟩,⟨(R u26 Z457 26),Z1220,Z2375,Z3424⟩,⟨Z638,Z1620,(R Z2619 u179 179),Z3824⟩,⟨Z796,(R u37 Z1876 37),Z2808,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3973,(R u1 Z6 1),(R u1 Z6 1)⟩,Z801,(R u101 Z1889 101),Z2821⟩,⟨⟨Z284,Z4084,Z284,Z284⟩,Z1011,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R Z3129 u29 29)⟩,⟨(R (R Z489 u90 90) u106 106),Z1225,(R Z2381 u106 106),Z3445⟩,⟨Z665,(R u95 Z1637 95),(R (R Z2644 u113 113) u123 123),Z3870⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3993 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z887 u22 22) u50 50),(R u37 Z1913 37),Z2862⟩,⟨⟨(R u71 Z328 71),Z4104,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,(R (R Z2219 u105 105) u123 123),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z523,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2415,Z3550⟩,⟨(R u7 Z707 7),(R Z1735 u50 50),Z2679,Z3914⟩⟩,⟨⟨⟨Z88,(R Z4013 u22 22),Z88,Z88⟩,Z922,(R u101 (R u71 Z1988 71) 101),Z2908⟩,⟨⟨(R u71 Z365 71),Z4125,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1151 u31 31) u151 151),(R u101 Z2311 101),(R Z3311 u124 124)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1444 u90 90) u124 124),Z2463,Z3661⟩,⟨Z758,Z1814,(R u37 Z2714 37),Z3932⟩⟩,⟨⟨⟨Z161,Z4065,Z161,Z161⟩,Z956,Z2053,(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124)⟩,⟨⟨Z440,(R Z4153 u50 50),Z440,Z440⟩,Z1201,(R u42 Z2346 42),Z3351⟩,⟨Z597,(R u95 Z1588 95),(R u122 Z2585 122),Z3757⟩,⟨Z778,Z1856,Z2791,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z808,(R u101 Z1895 101),Z2834⟩,⟨⟨Z293,Z4090,Z293,Z293⟩,Z1020,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3168⟩,⟨Z493,Z1229,Z2388,Z3471⟩,⟨(R Z674 u142 142),Z1650,Z2653,Z3898⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,Z902,(R u101 Z1935 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z338 7),Z4110,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1118,Z2254,(R u95 Z3257 95)⟩,⟨Z531,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2432,Z3601⟩,⟨(R u7 Z720 7),Z1757,Z2686,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4036,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z932,Z2011,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z370 71),Z4131,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),(R u42 Z2330 42),(R Z3316 u124 124)⟩,⟨Z580,(R u26 Z1512 26),Z2482,Z3668⟩,⟨Z764,Z1822,(R (R Z2748 u113 113) u125 125),Z3938⟩⟩,⟨⟨⟨Z178,Z4069,Z178,Z178⟩,Z966,Z2057,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u42 Z447 42),Z4158,(R u42 Z447 42),(R u42 Z447 42)⟩,Z1209,Z2353,Z3359⟩,⟨(R (R Z625 u5 5) u29 29),(R u95 (R u93 Z1592 93) 95),Z2594,Z3810⟩,⟨Z785,Z1866,Z2795,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z827 1),(R u101 Z1901 101),Z2841⟩,⟨⟨(R u7 Z306 7),Z4094,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1050,(R (R Z2193 u44 44) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z505,(R u57 (R u26 Z1245 26) 57),Z2401,Z3491⟩,⟨Z693,(R u37 (R u1 Z1672 1) 37),Z2657,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4004 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z912 u90 90),(R u101 Z1939 101),Z2886⟩,⟨⟨(R u7 Z342 7),Z4117,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1125,(R (R Z2270 u106 106) u124 124),Z3294⟩,⟨Z540,(R u95 Z1373 95),Z2439,Z3633⟩,⟨(R u71 Z736 71),(R Z1763 u106 106),(R Z2697 u124 124),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4040,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z943,Z2028,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z396 1),Z4143,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1174 71),(R u42 Z2336 42),Z3320⟩,⟨Z588,(R (R Z1524 u22 22) u29 29),Z2486,Z3696⟩,⟨Z770,(R (R Z1842 u44 44) u164 164),(R (R Z2776 u22 22) u50 50),Z3943⟩⟩,⟨⟨⟨Z183,Z4074,Z183,Z183⟩,Z973,Z2061,(R u57 Z3013 57)⟩,⟨⟨(R u42 Z453 42),Z4164,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1215,Z2369,Z3386⟩,⟨Z632,(R u95 Z1598 95),(R Z2615 u179 179),Z3821⟩,⟨Z791,Z1870,Z2799,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z859 u89 89) u113 113),(R u37 Z1907 37),Z2856⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4100,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1056,Z2205,(R (R Z3208 u94 94) u125 125)⟩,⟨Z515,(R u26 Z1294 26),Z2409,Z3505⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1698 65) 101),(R u60 Z2667 60),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4009 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u37 (R u7 Z1962 7) 37),Z2902⟩,⟨⟨(R u71 Z361 71),(R Z4121 u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1129,Z2276,Z3304⟩,⟨Z548,Z1428,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u71 Z746 71),Z1788,(R u37 Z2703 37),(R Z3928 u50 50)⟩⟩,⟨⟨⟨Z157,Z4045,Z157,Z157⟩,Z948,Z2034,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),Z4148,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1189,(R u42 Z2342 42),Z3324⟩,⟨Z593,(R u95 (R u93 Z1583 93) 95),(R u57 Z2506 57),Z3752⟩,⟨Z774,Z1848,Z2784,Z3948⟩⟩,⟨⟨⟨Z187,Z4079,Z187,Z187⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2076 57),(R u57 Z3110 57)⟩,⟨(R u42 (R u26 Z459 26) 42),Z1221,(R Z2376 u106 106),Z3425⟩,⟨(R u93 Z644 93),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2620 u179 179),Z3825⟩,⟨Z797,(R u37 Z1879 37),Z2811,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3974 u50 50),(R u1 Z10 1),(R u1 Z10 1)⟩,Z802,(R u101 Z1890 101),Z2824⟩,⟨⟨Z285,Z4087,Z285,Z285⟩,Z1017,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3158⟩,⟨(R (R Z490 u90 90) u106 106),Z1226,Z2382,Z3449⟩,⟨Z668,(R u95 Z1639 95),(R (R Z2646 u113 113) u123 123),Z3895⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3994,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,(R u101 Z1932 101),Z2863⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4107,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1112,(R (R Z2220 u105 105) u123 123),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z525,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2418,Z3551⟩,⟨(R u7 Z710 7),Z1750,Z2680,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4015 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z924,(R u101 (R u71 Z1997 71) 101),Z2909⟩,⟨⟨(R u71 Z366 71),Z4128,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1161 71),(R u101 Z2317 101),(R Z3312 u124 124)⟩,⟨Z575,(R (R Z1446 u90 90) u124 124),Z2472,Z3663⟩,⟨Z759,Z1817,(R u101 Z2729 101),Z3935⟩⟩,⟨⟨⟨Z162,Z4066,Z162,Z162⟩,Z958,Z2054,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u26 Z443 26),(R Z4154 u50 50),(R u26 Z443 26),(R u26 Z443 26)⟩,Z1202,(R u42 Z2347 42),Z3352⟩,⟨Z598,(R u95 Z1589 95),Z2586,Z3769⟩,⟨Z779,Z1858,Z2792,(R Z3954 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,(R u101 Z1896 101),Z2836⟩,⟨⟨(R Z295 u69 69),(R Z4091 u50 50),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1021,Z2170,Z3178⟩,⟨Z496,Z1233,Z2389,Z3472⟩,⟨Z683,(R Z1658 u94 94),Z2654,Z3899⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4000 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,Z903,(R u101 Z1936 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z339 7),Z4112,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1121,Z2256,(R (R Z3258 u123 123) u125 125)⟩,⟨Z532,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2434,Z3603⟩,⟨(R u7 Z723 7),(R Z1759 u106 106),Z2689,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4037,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z935,Z2022,(R u57 Z2920 57)⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,(R u95 (R u71 Z1169 71) 95),Z2332,Z3317⟩,⟨Z581,(R u26 Z1513 26),Z2483,Z3670⟩,⟨Z765,Z1831,Z2753,Z3939⟩⟩,⟨⟨⟨Z179,Z4071,Z179,Z179⟩,Z969,Z2058,(R u57 Z3010 57)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4160,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1210,Z2358,Z3382⟩,⟨Z626,(R u95 (R u93 Z1594 93) 95),Z2607,Z3813⟩,⟨Z787,Z1867,Z2796,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),(R u101 (R Z1904 u69 69) 101),Z2843⟩,⟨⟨(R u7 Z314 7),Z4095,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1051 93),(R (R Z2194 u44 44) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z509,(R u57 Z1250 57),Z2404,Z3495⟩,⟨Z696,(R u37 (R u1 Z1677 1) 37),(R u60 Z2664 60),Z3905⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4005 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z914 u90 90),(R u101 Z1940 101),Z2890⟩,⟨⟨(R u7 Z343 7),Z4118,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1126 u94 94),(R (R Z2272 u106 106) u124 124),Z3298⟩,⟨Z545,(R (R Z1391 u89 89) u123 123),Z2444,Z3635⟩,⟨(R u95 (R u71 Z739 71) 95),Z1765,(R Z2698 u124 124),Z3925⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,Z944,Z2029,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z398 1),Z4145,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u95 (R u71 Z1175 71) 95),Z2339,Z3321⟩,⟨Z589,(R u95 (R u93 Z1580 93) 95),Z2487,Z3742⟩,⟨Z771,(R (R Z1843 u44 44) u164 164),(R (R Z2778 u22 22) u50 50),Z3945⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,Z976,(R u57 (R u42 Z2067 42) 57),(R u57 Z3014 57)⟩,⟨⟨(R u26 Z454 26),Z4167,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1217,Z2370,Z3388⟩,⟨(R u93 Z635 93),(R u95 Z1604 95),(R Z2616 u179 179),Z3822⟩,⟨Z794,(R u37 Z1873 37),Z2806,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3989,(R u65 Z33 65),(R u65 Z33 65)⟩,Z864,(R u37 Z1908 37),Z2857⟩,⟨⟨(R u71 Z319 71),Z4101,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1058 93),Z2214,Z3211⟩,⟨Z519,(R u26 Z1305 26),Z2411,Z3506⟩,⟨(R Z703 u94 94),Z1712,Z2674,Z3911⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,Z918,(R u37 (R u7 Z1971 7) 37),Z2903⟩,⟨⟨(R u71 Z362 71),Z4122,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),(R u37 Z2278 37),Z3305⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1437,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3647⟩,⟨(R u95 (R u71 Z748 71) 95),Z1791,(R u37 Z2706 37),Z3929⟩⟩,⟨⟨⟨Z158,Z4046,Z158,Z158⟩,Z950,Z2048,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),Z4149,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1191,Z2343,Z3325⟩,⟨Z594,(R u95 Z1584 95),(R Z2511 u50 50),Z3753⟩,⟨Z775,Z1850,Z2786,Z3949⟩⟩,⟨⟨⟨Z188,Z4080,Z188,Z188⟩,(R (R Z995 u28 28) u148 148),(R u42 Z2124 42),(R u57 Z3111 57)⟩,⟨(R u42 (R u26 Z460 26) 42),Z1222,(R Z2377 u106 106),Z3427⟩,⟨(R Z647 u69 69),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),Z3854⟩,⟨Z798,(R u37 Z1880 37),Z2813,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3975,(R u1 Z15 1),(R u1 Z15 1)⟩,Z803,(R u101 Z1891 101),Z2829⟩,⟨⟨Z287,Z4088,Z287,Z287⟩,Z1018,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3166⟩,⟨(R (R Z491 u90 90) u106 106),Z1227,Z2383,Z3469⟩,⟨Z672,(R u95 Z1641 95),Z2647,Z3896⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3995,(R u1 Z43 1),(R u1 Z43 1)⟩,Z894,(R u101 Z1933 101),Z2869⟩,⟨⟨Z334,(R Z4108 u50 50),Z334,Z334⟩,Z1114,(R Z2221 u123 123),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z526,Z1341,Z2420,Z3598⟩,⟨(R u7 Z714 7),Z1751,Z2683,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4016 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z926,(R u101 (R u71 Z1999 71) 101),Z2910⟩,⟨⟨(R u71 Z368 71),Z4129,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u95 (R u71 Z1163 71) 95),(R (R Z2325 u105 105) u125 125),(R Z3313 u124 124)⟩,⟨Z576,(R u95 (R u93 Z1487 93) 95),Z2473,Z3665⟩,⟨Z761,Z1818,(R u101 Z2736 101),Z3936⟩⟩,⟨⟨⟨Z163,Z4067,Z163,Z163⟩,Z961,Z2055,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u42 Z444 42),(R Z4156 u50 50),(R u42 Z444 42),(R u42 Z444 42)⟩,(R Z1203 u22 22),(R u42 Z2348 42),Z3353⟩,⟨Z599,(R u95 (R u93 Z1590 93) 95),(R u122 Z2587 122),Z3773⟩,⟨Z780,Z1861,Z2793,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3980 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),(R u101 Z1898 101),Z2837⟩,⟨⟨(R u7 Z304 7),(R Z4092 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1022,Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z499,(R u57 (R u26 Z1239 26) 57),Z2392,Z3475⟩,⟨Z685,Z1659,(R u60 Z2655 60),Z3900⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4002 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,(R u101 Z1937 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),Z4113,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1123 u94 94),Z2258,Z3292⟩,⟨Z535,(R (R Z1365 u28 28) u155 155),Z2435,Z3613⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1760 u106 106),Z2692,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z938,Z2025,(R u57 Z2921 57)⟩,⟨⟨Z387,(R Z4141 u50 50),Z387,Z387⟩,(R u71 Z1171 71),Z2333,Z3318⟩,⟨Z585,Z1516,Z2484,Z3689⟩,⟨Z768,(R (R Z1839 u44 44) u164 164),Z2755,Z3940⟩⟩,⟨⟨⟨Z181,Z4072,Z181,Z181⟩,Z970,Z2059,(R u57 Z3011 57)⟩,⟨⟨Z451,Z4161,Z451,Z451⟩,Z1212,Z2359,Z3384⟩,⟨(R u93 Z628 93),(R u95 (R u93 Z1595 93) 95),Z2610,Z3816⟩,⟨Z788,Z1868,Z2797,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),Z1905,Z2845⟩,⟨⟨(R u7 Z315 7),Z4096,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1053,(R (R Z2195 u44 44) u171 171),Z3198⟩,⟨Z512,(R u57 Z1251 57),Z2406,Z3500⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1678 1) 37),(R u60 Z2665 60),Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4006 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z915 u90 90),Z1957,Z2892⟩,⟨⟨(R u7 Z344 7),Z4119,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1127 u94 94),(R (R Z2273 u106 106) u124 124),Z3299⟩,⟨Z546,Z1425,Z2450,Z3641⟩,⟨(R u71 Z742 71),Z1773,(R Z2699 u124 124),Z3926⟩⟩,⟨⟨⟨Z155,Z4043,Z155,Z155⟩,Z945,Z2030,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z401 1),Z4146,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1182,(R u42 Z2340 42),Z3322⟩,⟨Z591,(R u95 (R u93 Z1581 93) 95),(R u57 Z2499 57),Z3746⟩,⟨Z772,(R (R Z1844 u44 44) u164 164),Z2781,Z3946⟩⟩,⟨⟨⟨Z185,Z4077,Z185,Z185⟩,Z982,(R u57 (R u42 Z2070 42) 57),(R u57 Z3015 57)⟩,⟨(R u42 (R u26 Z456 26) 42),Z1219,Z2371,Z3390⟩,⟨(R u93 Z637 93),Z1606,(R Z2618 u179 179),Z3823⟩,⟨Z795,(R u37 Z1875 37),Z2807,Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z866 26),(R u37 Z1910 37),Z2858⟩,⟨⟨(R u71 Z320 71),Z4102,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u93 Z1067 93),(R (R Z2217 u105 105) u123 123),Z3225⟩,⟨Z520,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2412,Z3545⟩,⟨(R Z704 u94 94),(R u42 Z1723 42),Z2676,Z3912⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4011 u22 22) u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,(R u37 (R u7 Z1973 7) 37),Z2906⟩,⟨⟨(R u71 Z363 71),Z4123,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1139 7),(R u37 Z2290 37),Z3306⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1442 u90 90) u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3649⟩,⟨(R u71 Z749 71),Z1799,(R u37 Z2708 37),Z3930⟩⟩,⟨⟨⟨Z159,Z4048,Z159,Z159⟩,Z952,Z2051,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u65 Z424 65),Z4151,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1199,Z2344,Z3327⟩,⟨Z595,(R u95 Z1585 95),(R u122 Z2578 122),Z3754⟩,⟨Z776,Z1852,Z2788,Z3950⟩⟩,⟨⟨⟨Z189,Z4081,Z189,Z189⟩,(R (R Z996 u28 28) u148 148),(R u42 Z2126 42),(R u57 Z3116 57)⟩,⟨Z467,Z1223,(R Z2378 u106 106),Z3430⟩,⟨Z652,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z3866⟩,⟨Z799,(R u37 Z1885 37),Z2815,Z3970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
