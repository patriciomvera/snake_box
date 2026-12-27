import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 286725) (lf 1053944579064422562) (lf 119311307530437) (lf 1711436586065690716)) (node (lf 11879587985) (lf 12148170899) (lf 6510338079) (lf 3490077)) (node (lf 981871590655615122) (lf 4362592287) (lf 9076870068535266394310) (lf 3375445)) (node (lf 3422871587) (lf 12101532526851584983048) (lf 16040943847) (lf 3408255))) (node (node (lf 13221601413) (lf 8707709976289488486540) (lf 9076798002144061571270) (lf 1720439936224313406)) (node (lf 46732801122323) (lf 103915996881045) (lf 1585320401323032608) (lf 3440941)) (node (lf 846763051944411276) (lf 1441187619047604256) (lf 15638257833) (lf 3277151)) (node (lf 125906229469349) (lf 1925325) (lf 1007735) (lf 1753174))) (node (node (lf 1155085) (lf 16040583343) (lf 6241869907) (lf 3482023)) (node (lf 117110136283269) (lf 105015911211163) (lf 15772475619) (lf 3391803)) (node (lf 14966579355) (lf 11953868503918762827780) (lf 15772442795) (lf 3408231)) (node (lf 15503515811) (lf 1712209) (lf 2056371) (lf 15503515811))) (node (node (lf 11678236816) (lf 106114751766673) (lf 53332555767885) (lf 3490065)) (node (lf 153933104447496) (lf 139100906021037) (lf 1044961022799544484) (lf 3375433)) (node (lf 4362346513) (lf 1630279) (lf 130307900350637) (lf 3391859)) (node (lf 32438747504683) (lf 6107619411) (lf 8389615675) (lf 32438747504683)))) (node (node (node (lf 1335429) (lf 1351106279510458380) (lf 972894631594852500) (lf 141304224653501)) (node (lf 3422740499) (lf 12550824099) (lf 123710025195735) (lf 3227943)) (node (lf 51129237069845) (lf 106115691405487) (lf 9076870068535266164902) (lf 3539285)) (node (lf 11476967587) (lf 119310502125765) (lf 17248936173) (lf 3539327))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 9076798002144061472918) (lf 141304224555201)) (node (lf 3556941829) (lf 1564823) (lf 1153045214564843680) (lf 3408175)) (node (lf 2080595991) (lf 12953559217) (lf 128108474212521) (lf 3408225)) (node (lf 125905692565637) (lf 5436448837) (lf 1007715) (lf 2064508))) (node (node (lf 9887797112474236461060) (lf 35737416622125) (lf 14967070931) (lf 3211529)) (node (lf 2080563219) (lf 9224227824150620029098) (lf 1876069) (lf 3408193)) (node (lf 1318945) (lf 125907840344261) (lf 68726792478821) (lf 3178857)) (node (lf 26940786663433) (lf 1513262256791060496) (lf 1126035161941164210) (lf 26940786663433))) (node (node (lf 2214731785) (lf 12953460881) (lf 68725987057693) (lf 3277079)) (node (lf 32437673631771) (lf 139101174472877) (lf 57731273482311) (lf 3490121)) (node (lf 87046201075363972919820304) (lf 179227241136199) (lf 16980484301) (lf 3449251)) (node (lf 10994736874783114616866) (lf 14698586323) (lf 8255266875) (lf 10994736874783114616866)))) (node (node (node (lf 4630585349) (lf 1351139265060642828) (lf 52232641470487) (lf 139105000063164)) (node (lf 10403094675) (lf 20669964338) (lf 123160269373598) (lf 3424553)) (node (lf 10478164982626875768844) (lf 12819325103) (lf 57731273498665) (lf 3490135)) (node (lf 8338730055520019054755) (lf 8560226109437932765320) (lf 17248919729) (lf 1409068))) (node (node (lf 2751602697) (lf 7449468971) (lf 123709622509769) (lf 3195139)) (node (lf 46732801187861) (lf 1581225) (lf 6913040483) (lf 3227955)) (node (lf 6375596055) (lf 9445602264933595480224) (lf 7315742819) (lf 3514795)) (node (lf 1368103) (lf 6241755205) (lf 811059) (lf 1368103))) (node (node (lf 95118293049477) (lf 35737416605713) (lf 16846119067) (lf 3244301)) (node (lf 10671546515) (lf 9224227823600260169882) (lf 1603340847951945826) (lf 3522881)) (node (lf 6509830175) (lf 125907571875973) (lf 68726792429613) (lf 3309933)) (node (lf 1333091880732508168) (lf 15101206729) (lf 7986798679) (lf 1333091880732508168))) (node (node (lf 5436088337) (lf 3557187619) (lf 68725718491165) (lf 3424537)) (node (lf 10404369013426501148690) (lf 139100905971869) (lf 108203214782563847118798886) (lf 3244363)) (node (lf 106113677893777) (lf 15436792007) (lf 139104127590573) (lf 3391869)) (node (lf 102815948431523) (lf 14698569875) (lf 16980598971) (lf 102815948431523)))) (node (node (node (lf 11074084997) (lf 103915728511141) (lf 12618104422856248672278) (lf 1720442135784570974)) (node (lf 1220629) (lf 20669964308) (lf 53332555735073) (lf 3195179)) (node (lf 6936696433977169445004) (lf 35738356162593) (lf 15638257893) (lf 3244381)) (node (lf 125905692565667) (lf 876621) (lf 1071986469257216176) (lf 1572928))) (node (node (lf 92918464454789) (lf 91277957943850287122169894) (lf 123159866687688) (lf 3293443)) (node (lf 117110136283283) (lf 11585104751532957909018) (lf 6913024035) (lf 3473717)) (node (lf 12819112095) (lf 46734143692805) (lf 109412288176133265261609002) (lf 3457381)) (node (lf 11342766243) (lf 14027432133) (lf 2023651) (lf 11342766243))) (node (node (lf 148437157003280) (lf 106114751783085) (lf 53332555816989) (lf 3260687)) (node (lf 2214780949) (lf 103916399665325) (lf 128108474179749) (lf 3227973)) (node (lf 6509830173) (lf 125908377182341) (lf 15906726117) (lf 3309935)) (node (lf 1333122667527872520) (lf 1728595) (lf 2056315) (lf 1333122667527872520))) (node (node (lf 11879456909) (lf 11289668610479358230546) (lf 53332690034775) (lf 3195163)) (node (lf 102814874558611) (lf 1564735) (lf 131407143526599) (lf 3178833)) (node (lf 864779649745649808) (lf 57729259970569) (lf 7449960551) (lf 3506557)) (node (lf 129205167022243) (lf 1531274456545771588) (lf 2072701) (lf 129205167022243))))) (node (node (node (node (lf 286739) (lf 1417261) (lf 119311307415701) (lf 208915598770268)) (node (lf 7674638256168252833928) (lf 1532083) (lf 6376087639) (lf 3522845)) (node (lf 981886983952629915) (lf 4228341807) (lf 9076870068535266394278) (lf 3391829)) (node (lf 3422904355) (lf 12101532530700077023240) (lf 16040943791) (lf 3441023))) (node (node (lf 11074183301) (lf 8707709974640019669132) (lf 8191327264458147414166) (lf 14093861976347205419070)) (node (lf 1946329093) (lf 846776247694688404) (lf 1153045214564909264) (lf 3457325)) (node (lf 846764701413179532) (lf 175926222913568) (lf 128108608430249) (lf 3318163)) (node (lf 125905424130181) (lf 1925339) (lf 974947) (lf 1835104))) (node (node (lf 24740957921293) (lf 8781505959783715651750) (lf 6241869851) (lf 3514795)) (node (lf 810733704834072708) (lf 138001528610971) (lf 15504007331) (lf 3440955)) (node (lf 14966579351) (lf 11953940561512800755716) (lf 16846250155) (lf 3424615)) (node (lf 15503581351) (lf 53331750395977) (lf 1859795) (lf 15503581351))) (node (node (lf 1187857) (lf 12953460909) (lf 68725987057749) (lf 3490067)) (node (lf 153933775552520) (lf 139100906021021) (lf 1062975421309026468) (lf 3408201)) (node (lf 6509830161) (lf 56630687899719) (lf 16980484325) (lf 3424627)) (node (lf 32438613270563) (lf 5839151123) (lf 1007723) (lf 32438613270563)))) (node (node (node (lf 1335443) (lf 1351139265060642858) (lf 117112082825364) (lf 140754468946156)) (node (lf 5570256915) (lf 12550824083) (lf 123710025195679) (lf 3309863)) (node (lf 51129237020685) (lf 106115691405471) (lf 9076870067985174806694) (lf 3359063)) (node (lf 12013838499) (lf 119311039013063) (lf 16040960209) (lf 1277980))) (node (node (lf 1122313) (lf 4228259887) (lf 9076798001593970114710) (lf 17248821441)) (node (lf 5704425477) (lf 1107989973884518550) (lf 9445746397715736690848) (lf 3178801)) (node (lf 4228112411) (lf 12953559201) (lf 15638012073) (lf 3440993)) (node (lf 125906229436549) (lf 6241787981) (lf 1007699) (lf 125906229436549))) (node (node (lf 9887797121270329483268) (lf 35737416622121) (lf 16846151899) (lf 3326217)) (node (lf 5838659603) (lf 9224227824150620029082) (lf 57731139264581) (lf 3440961)) (node (lf 2214846493) (lf 112713432342661) (lf 59930565189677) (lf 3211625)) (node (lf 57727649128487) (lf 123709085556937) (lf 2023543) (lf 57727649128487))) (node (node (lf 3288473609) (lf 7084346957107568115856) (lf 68725718556749) (lf 3326231)) (node (lf 32437539397651) (lf 139101174472861) (lf 61029942616135) (lf 3539273)) (node (lf 106113677910173) (lf 127008023060679) (lf 16980484269) (lf 3187075)) (node (lf 10994736881380318601250) (lf 14295916691) (lf 8255135803) (lf 10994736881380318601250)))) (node (node (node (lf 4630618117) (lf 103915728511147) (lf 47834326425623) (lf 140754468831420)) (node (lf 12013707411) (lf 169328347856916) (lf 123160269340830) (lf 3457321)) (node (lf 88521223397517) (lf 12819325087) (lf 57731273269289) (lf 3539287)) (node (lf 95119098552483) (lf 8560262138234951729288) (lf 17248886961) (lf 116560312827956))) (node (node (lf 4899086345) (lf 4228243495) (lf 123709622493385) (lf 3227907)) (node (lf 46732801122309) (lf 12886376616) (lf 7181475939) (lf 3375413)) (node (lf 6375858207) (lf 1613893) (lf 7315742763) (lf 3539297)) (node (lf 56627600613411) (lf 7315497029) (lf 679987) (lf 56627600613411))) (node (node (lf 112711552966797) (lf 35737416572945) (lf 1126021967331868826) (lf 3162383)) (node (lf 14429642899) (lf 106115557187757) (lf 1603338648727339076) (lf 3547567)) (node (lf 53330676293663) (lf 125908377247941) (lf 59930162339885) (lf 3162479)) (node (lf 1333122667527872550) (lf 14027399313) (lf 16577781975) (lf 1333122667527872550))) (node (node (lf 5436219409) (lf 3557187603) (lf 105180088500219139439820828) (lf 3490073)) (node (lf 87421711769747) (lf 139100905906333) (lf 108203214755541699262988326) (lf 3260747)) (node (lf 123705863938193) (lf 1646665) (lf 130307497500845) (lf 3416479)) (node (lf 129204227498147) (lf 1744981) (lf 16846250171) (lf 129204227498147)))) (node (node (node (lf 13221568645) (lf 103915728511117) (lf 12618104419007622332438) (lf 1720442135784570942)) (node (lf 1946329107) (lf 12685058213) (lf 1585320401457348688) (lf 3244331)) (node (lf 720662262378037388) (lf 1441187619047604256) (lf 128108608659657) (lf 3277149)) (node (lf 125906229436579) (lf 876635) (lf 1153052362329948336) (lf 117661166649416))) (node (node (lf 110510650499205) (lf 12819243183) (lf 123159866671304) (lf 3326211)) (node (lf 99516339626117) (lf 11585104751532957843482) (lf 15504023779) (lf 3506485)) (node (lf 14966595743) (lf 55530236715013) (lf 15906726059) (lf 3506533)) (node (lf 127004935774371) (lf 15906480325) (lf 2023635) (lf 127004935774371))) (node (node (lf 1302673) (lf 11879702701) (lf 68725718605909) (lf 3293455)) (node (lf 2214780937) (lf 103916399665309) (lf 130307497435301) (lf 3162439)) (node (lf 35736342732817) (lf 954875284611965060) (lf 16980484331) (lf 3342703)) (node (lf 15637749925) (lf 5839167571) (lf 1024123) (lf 15637749925))) (node (node (lf 14026940557) (lf 1482931) (lf 6510338139) (lf 3244315)) (node (lf 120409073885339) (lf 35738356244511) (lf 131407143526567) (lf 3211601)) (node (lf 1008911880453079184) (lf 57729796874249) (lf 7449960495) (lf 3539325)) (node (lf 837765199746654370) (lf 1531274456545771540) (lf 1711436586065690716) (lf 837765199746654370))))) (node (node (node (node (lf 141839281831940) (lf 59926672416811) (lf 118761551708356) (lf 141304224768237)) (node (lf 1543675923) (lf 1466531) (lf 6376054815) (lf 3178785)) (node (lf 981886983952621714) (lf 4228341791) (lf 8781695141208057757862) (lf 3424597)) (node (lf 10699552943005631823907) (lf 12101532530700077006856) (lf 16040911023) (lf 3473791))) (node (node (lf 13221666949) (lf 8707709976289488437388) (lf 9076798002144061571222) (lf 17249050849)) (node (lf 3557007381) (lf 1466535) (lf 1013431976446263456) (lf 3522861)) (node (lf 2214846487) (lf 12953575613) (lf 15638241481) (lf 3342687)) (node (lf 99517413499013) (lf 15705260236) (lf 974931) (lf 1867876))) (node (node (lf 24740957888517) (lf 1450033) (lf 6376087579) (lf 3547567)) (node (lf 954862087049461892) (lf 138001260044443) (lf 15772442787) (lf 3350935)) (node (lf 14966841503) (lf 11953940565911115702276) (lf 9224444023324234498218) (lf 3457383)) (node (lf 1035923583082487970) (lf 53331750363153) (lf 1859763) (lf 1035923583082487970))) (node (node (lf 2214731789) (lf 11879686289) (lf 53332555767837) (lf 3211543)) (node (lf 153933775536136) (lf 139101174472885) (lf 1062977070777794724) (lf 3424585)) (node (lf 6510092321) (lf 179226167279687) (lf 15906676941) (lf 3539315)) (node (lf 58827831877675) (lf 12470404365078758055954) (lf 1007707) (lf 58827831877675)))) (node (node (node (lf 10872832132) (lf 11068532859376786292748) (lf 118761551593620) (lf 1153060609606910140)) (node (lf 82814444134824463330082835) (lf 1482805) (lf 123710025162911) (lf 3375401)) (node (lf 10477894764999764770828) (lf 12953575599) (lf 1908841) (lf 3408215)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 16040960177) (lf 1376296))) (node (node (lf 2751537157) (lf 7449485359) (lf 123709622509781) (lf 3162371)) (node (lf 5704687637) (lf 1581237) (lf 1153045214162190496) (lf 3309873)) (node (lf 6375596059) (lf 17248559281) (lf 1925227) (lf 3473761)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 1007667) (lf 6641602578041397330052))) (node (node (lf 9887797121271134789636) (lf 35737416605737) (lf 14967070875) (lf 3178765)) (node (lf 5838725143) (lf 9224227824150619963546) (lf 59930430971973) (lf 3473729)) (node (lf 35736342749213) (lf 125908377215173) (lf 68726792478765) (lf 3359083)) (node (lf 57727112241161) (lf 14027432137) (lf 974951) (lf 57727112241161))) (node (node (lf 5435957257) (lf 1466419) (lf 51132995575837) (lf 3375385)) (node (lf 50031738724379) (lf 103915996946589) (lf 56631493189671) (lf 3162443)) (node (lf 123705863954589) (lf 14362935495) (lf 15906480301) (lf 3219847)) (node (lf 96218878664867) (lf 14698602707) (lf 16980599019) (lf 96218878664867)))) (node (node (node (lf 4630683653) (lf 97318390292621) (lf 52232641372183) (lf 7986733119)) (node (lf 10403111059) (lf 169328347856916) (lf 1843297) (lf 3506473)) (node (lf 86322065875085) (lf 864796144299262110) (lf 57731139051561) (lf 3359067)) (node (lf 125905424130211) (lf 8560262142083443769480) (lf 1153052362330144976) (lf 1474612))) (node (node (lf 4899282953) (lf 7449468967) (lf 123159866687700) (lf 3252619)) (node (lf 99516339626131) (lf 1531963) (lf 6778806307) (lf 3391797)) (node (lf 10805829787) (lf 55530505183301) (lf 7449960547) (lf 3391845)) (node (lf 56628003282983) (lf 5167947789) (lf 13651140118577370775602) (lf 56628003282983))) (node (node (lf 774704907479523460) (lf 11215841098488869093392) (lf 53332555817045) (lf 3211535)) (node (lf 14429708439) (lf 106115557187741) (lf 1603340847750594628) (lf 3178821)) (node (lf 2214830097) (lf 117111747289221) (lf 68726792233005) (lf 3211631)) (node (lf 1333122667058085896) (lf 15101206673) (lf 2023655) (lf 1333122667058085896))) (node (node (lf 82209907429036952849055752) (lf 3959840803) (lf 105181121531399715726917660) (lf 3522841)) (node (lf 102815008792731) (lf 7084401006900703232156) (lf 108203214782563847118569510) (lf 3293515)) (node (lf 123708011454621) (lf 44535120453701) (lf 139104127393965) (lf 3441021)) (node (lf 129205167038635) (lf 46734814781461) (lf 16846119099) (lf 129205167038635)))) (node (node (node (lf 10000375941) (lf 6936768500368374268044) (lf 12618104422856248573974) (lf 1720442135784439870)) (node (lf 3556941843) (lf 12685058197) (lf 1585320401457348640) (lf 3309867)) (node (lf 846764701413228692) (lf 175926223028272) (lf 128108608659625) (lf 3211615)) (node (lf 95119098552453) (lf 181426532859980) (lf 1153052362061512880) (lf 1638472))) (node (node (lf 110512261177481) (lf 11745452199) (lf 1794139) (lf 3350935)) (node (lf 117108525670533) (lf 11585104749883086422042) (lf 15772459235) (lf 3522869)) (node (lf 10671579287) (lf 55531042086981) (lf 16846282987) (lf 3539301)) (node (lf 15503532199) (lf 13758931085) (lf 2056419) (lf 15503532199))) (node (node (lf 1433745) (lf 12953460911) (lf 51133398294557) (lf 3326223)) (node (lf 1261025489326342152) (lf 139100906021045) (lf 1062977070778040516) (lf 3227975)) (node (lf 53328528777233) (lf 1026932878649892996) (lf 15906726061) (lf 3482023)) (node (lf 8560081976655523119240) (lf 6107603027) (lf 8389615723) (lf 8560081976655523119240))) (node (node (lf 10805715081) (lf 12550840499) (lf 6510338135) (lf 3326235)) (node (lf 120409073868947) (lf 4362592315) (lf 135805726941383) (lf 3342673)) (node (lf 1335331) (lf 12101532530700077023300) (lf 7449927727) (lf 3359103)) (node (lf 1053937981860438178) (lf 1531270608053633044) (lf 208915598884972) (lf 1053937981860438178))))) (node (node (node (node (lf 1204357) (lf 59926672416781) (lf 118761551708308) (lf 139105067180221)) (node (lf 1812127763) (lf 1466515) (lf 12913153249393756520478) (lf 3359011)) (node (lf 1286173) (lf 12953575611) (lf 9076843046387410583718) (lf 3490133)) (node (lf 11208532131) (lf 114912455614661) (lf 131407344877742) (lf 3506559))) (node (node (lf 13221798021) (lf 3288719403) (lf 9076770979996205891734) (lf 17249050817)) (node (lf 5704491029) (lf 1564839) (lf 1153045214564909216) (lf 3359023)) (node (lf 4228128799) (lf 12953575601) (lf 15638241449) (lf 3375457)) (node (lf 125906229502117) (lf 1679437) (lf 974899) (lf 1884262))) (node (node (lf 42334217805837) (lf 26941189365801) (lf 104576584825608357357961242) (lf 3178761)) (node (lf 1237015) (lf 7010609527555859234970) (lf 1053968771944571042) (lf 3375425)) (node (lf 8191210140627843104918) (lf 117111747322053) (lf 1941613) (lf 3506535)) (node (lf 1384489) (lf 1513254010118275088) (lf 1728691) (lf 1384489))) (node (node (lf 3288473613) (lf 12953460905) (lf 68725987057741) (lf 3227927)) (node (lf 1269787) (lf 106115557073053) (lf 1892455) (lf 3457353)) (node (lf 53330676293649) (lf 179227241021511) (lf 15906676909) (lf 3252619)) (node (lf 32438747488291) (lf 14430150867) (lf 1007675) (lf 32438747488291)))) (node (node (node (lf 1089541) (lf 1351139264859291660) (lf 1761367) (lf 140754468946108)) (node (lf 10134659219) (lf 169328347856916) (lf 122610245099679) (lf 3408169)) (node (lf 10478164982626875818004) (lf 12953575583) (lf 57731273498697) (lf 3424599)) (node (lf 15235113123) (lf 7969930299079227113608) (lf 17248919785) (lf 109962706092076))) (node (node (lf 4899020805) (lf 3154468903) (lf 119311441764553) (lf 3187075)) (node (lf 29139004465157) (lf 1482921) (lf 1859683) (lf 3195187)) (node (lf 4228112407) (lf 17248559265) (lf 7449976939) (lf 3490145)) (node (lf 8412490009117514285188) (lf 5436448781) (lf 811091) (lf 8412490009117514285188))) (node (node (lf 95118293082253) (lf 26941055115281) (lf 14698569883) (lf 3195149)) (node (lf 1252047977422446610) (lf 9224218816401005428890) (lf 13134568226422340206660) (lf 3506497)) (node (lf 4362346527) (lf 117111478853765) (lf 68726792429645) (lf 3391851)) (node (lf 57727649128457) (lf 15101206733) (lf 974935) (lf 57727649128457))) (node (node (lf 3288604689) (lf 3959857203) (lf 68725718556701) (lf 3408153)) (node (lf 10404368998033204142098) (lf 139100905971885) (lf 108203214782563847118798918) (lf 3195211)) (node (lf 123708011454623) (lf 15436677319) (lf 139104127590605) (lf 3375485)) (node (lf 102816082665643) (lf 14430134419) (lf 16980599003) (lf 102816082665643)))) (node (node (node (lf 10000343173) (lf 130304007577771) (lf 12618104422856248672326) (lf 7449862207)) (node (lf 7748434236364146507923) (lf 169328347856916) (lf 53332690051153) (lf 3522857)) (node (lf 103914654638229) (lf 1581121) (lf 1621353597059760200) (lf 3391835)) (node (lf 99517413499043) (lf 8560262142083443753096) (lf 1153052362330144944) (lf 1523770))) (node (node (lf 9740205152083120300036) (lf 7449600047) (lf 119311374647496) (lf 3285391)) (node (lf 117108525670547) (lf 11585104751532957909034) (lf 7181492323) (lf 3424565)) (node (lf 10805829783) (lf 55531042054213) (lf 7449960491) (lf 3424613)) (node (lf 1324114368627269666) (lf 7315628109) (lf 2056439) (lf 1324114368627269666))) (node (node (lf 918820095555379332) (lf 11215908654132681342992) (lf 68725987057755) (lf 3244303)) (node (lf 117658348609682) (lf 139101174472891) (lf 1603340847951945796) (lf 3195205)) (node (lf 4362346525) (lf 125907840311429) (lf 13429720636300764741676) (lf 3285391)) (node (lf 10920940892388331929608) (lf 1008921229187940496) (lf 2023639) (lf 10920940892388331929608))) (node (node (lf 10805715085) (lf 3959840787) (lf 1826911) (lf 3162395)) (node (lf 120407194837147) (lf 9298010295745849426076) (lf 108203214782563297027211302) (lf 3342667)) (node (lf 123708011454609) (lf 44535120437257) (lf 1957999) (lf 3473789)) (node (lf 129205167055019) (lf 51132995510293) (lf 1135045110511911098) (lf 129205167055019)))) (node (node (node (lf 11074117765) (lf 8707709976289488486564) (lf 119311441649815) (lf 1720442135247568958)) (node (lf 5704425491) (lf 12148056213) (lf 1585320401457250336) (lf 3391789)) (node (lf 846764701413228684) (lf 175926223028256) (lf 15638257865) (lf 3244383)) (node (lf 125905692598437) (lf 1794253) (lf 1153051262549885104) (lf 1736788))) (node (node (lf 92368641532036) (lf 16040452267) (lf 6376104027) (lf 3449251)) (node (lf 117110136348821) (lf 94905178124557991190806554) (lf 15369789603) (lf 3359035)) (node (lf 12819095707) (lf 55531042021381) (lf 16040943787) (lf 3359079)) (node (lf 11745419427) (lf 1062963875027648652) (lf 2056403) (lf 11745419427))) (node (node (lf 1433759) (lf 11879686313) (lf 68725718605853) (lf 3457297)) (node (lf 153933775552532) (lf 103916399599773) (lf 1062977070778040484) (lf 3342663)) (node (lf 53330676293661) (lf 1026937276964839556) (lf 139104127639781) (lf 3359091)) (node (lf 1400875) (lf 5704933395) (lf 8389615707) (lf 1400875))) (node (node (lf 14026940553) (lf 12148170915) (lf 53332690001951) (lf 3391773)) (node (lf 837756402579759250) (lf 4362592303) (lf 131407143297191) (lf 3277139)) (node (lf 2886000675) (lf 12101424440460528091144) (lf 1648378493627318318) (lf 3383707)) (node (lf 1053944578930204834) (lf 1531274456545656852) (lf 208915598884956) (lf 1053944578930204834))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1acc35fc77f0d7d04e60408138927b12fc0c847df8efe1f7a12dc26504b601823aac1f1059119ee2f982c88c6703bc00286330cf51bbe1ce857f0dde1db43aa493b8582087249cc5ff126f1f3c14c482b905617fa49ac00f0c6924c614182df126124ce14189318be607d4164492f8ace1392496c4850906201a440c3f507f11d5e3ab805886eb126c1ba84168eaf194c3b58684885302c44404423884616ec21446598bb617fa166c7570cb10b1e16685c1058d24ae1b5842087eb16bc1fa84d292530f6c1fd46b78bb61ada493c2f9124b15dc30d4923861e0c34030491b92361352490c28305aa0b2a48fc3db0835247629284dc91030a4c35bc6b7110217fa48dc333072d246625d84bd0b0d245e29f81fc922b07c40c8447987c211e420b49138eea17ea387c5db0c3918b63b5862d00091b663b386d886fb0df420b870b0dc118fe24e863f0e1d24462b4860a921f01f400b803e921b0a4c485c7e307f52426368831e920f102c20683e7087124162f084690bfd1bde37b839c92070a4c480c7e901b923fe056828e8fcf09f416c82a28d6b02b423180e50fce1ad247ec1b1055523ee07188a7064523e60fe82d091ef1fa414948f58a8e1842479c3e7085e101a478c433081923be39584a091db19d426848eb896e12e43da48e988c60fea473c5ab07f51c0e38183810ee61b8a267c337099d1ad635a870310430a542d983fa8d272084349486b8c0220ae43583fa904b06cc279473986c613ca12cc26104b20182355c6ab00b119d641587388ce7209433946718ed219c2322c6450ce9195632a805891cb1ebc371428f851e1fa407248e386c612c427748e18b7e12b41dc840491bf050408248dd80a6088a320c6410d25236e1e380590df21dac32948d980ba062246bc7c103b11a463b4869091ab069c15148d38a32137a468c0a7117d233e0ec88cd86421f063e086908de31bc41ce48cb82ae0c7a464c7e70e05133e25884ce918f059406f48af812a22ba462c4d30b5e0ff2461c3371035230619b83fe917f056445ec03501c922ee2de852909bd22e605683fc916f0d2c00e83be916b0d4c27146f38e3618de1ce86370de522ce0298224916316fc1a3842f080922be09e8104915b1cc433948ab8b7a182a454c35109c1229e3e08670914b12ec2e9836b0a36141a451c4d10b5217f23fdc5ad0b4e1fea450c165100217f244fc0ad05311c2e3bf870a913b0d4c202489b87d2102a44cc2e50c1d225e25d834d0a36138244ac1a306b21382449c58109821402448c48907da1082447c149063d22363e7888491170fa4202477d8efa1dfc35946ed8ab212f426e425d84d20974030462f8c5e1bb41ce488984de0a42443c76d0c6122162ed85fc910709bc14b87cf0bf922063b4877490ff184c307855b0ad2214243ec5c30a0d21ee2978535099d21e60a0844d092121de1ed841890eb02b4310c2930b660ff230fc6210b42187a439c5e7056d21c62d385ad0c3921be2d485ad10db134c3ddc7bb052121ae3ba87058ed21c12434c5790c31219e2d685fe90cb1a0403086a181ea0c4c165468183de1a02106c6a10419218e1a684dc90c316f4308485f86d610aa42ec4bf09bd216e377839c8d030c4416446438c861a0242cc1f1059d215e1f3840686170c24185485588fa1872429c3cb095921462f783a4909f0bac307484d8fee1dba425c7e307f921260f8821e908f134c39c86410d720a62422c4bb09b9210e1778197054519fe3b9867e90830c8c41fc80f053120f62b184de9077097c2b5859e9073128c256813b02f120de1dd860a906b0dac2e984269067176c2a885fc906317842ff482f8b5617fa416c5b909bd207e108881f0bf920ae3ae877690530d342704827852a1eec269430b86160182412c7310ef104e611d813900c1208e0ca84e09043190435c46838c8a1a0a40fc7770d471d7435147358ee61cd240ec3e9080d18fe31f872a90370f6c1fe481988de180240bc6650cf31db433c469f8ee61a7a3ffc7ff0e0520562b8860c90270c6c408c28f101f1ebc36446998eda1a623e5c7cb0cfd20361e884ac8e6f1da439b47fb8ff60c72405c7f70e4d202626285c8900f01641ce86550eda1bba402c333081110062e1840109c1200e2f8860e90031f1c191472f8e621cba3b8c49d0ee21ffe3b987288ffb0f9c21347fb8fde186a3fcc3210fdf1fbc3be47438ed21d0a3fbc77f0ef91fd62f885c88fe71e0c3f8c7690e1d1fbe3bf86c68d7b191435e47ed87ce10823f5c0e10fd31ad43f3c7730cdd1f962a385fc8ebf16d42ff875f0efe1dba3f1c7070d751f8623785fe8fbf1d7c2da464780b200dc329876b0c8d1f7605f82a28fb7013c112465d8dbe18f602c863d0cb91f66234849c8faf05bc0bb80608fab0ccc1fe47d38ace069c26f47d184de180414987cf8f661dd2383c6430e0d0806137829283130894110818904011f260b287c88f9b1f1c18f47cb8ee61b223e4c31f0bfe1f1e36487c58ee61dc23e1c3d509511cfe3bf873e8f831da436547bf8222043c02280eb01d21ef600280590c621db432a4635800a18ce31a86328f771ae43dcc75d0e711b4632286d08f6f1dcc38147b5800a0e7431987670de11ece31f86b68f6317842fe47af8ee61ad2355c6530ed61aaa0b9c17302da01823d6c45908f212723d5c34d0809) (ReplayFast.packedGroup 6 0xe941e784a90b36167c23b85770a3218642e687a681ef210c3ca826f0f3e02b407b82930f5e1b24468895f0f3123463cf80ad04de0a4c35c864112a20bac3c8878b115e1e8c2da87a50ac622ac30585ed0bde0e941e78349095212b43ce8437006a12340ec825d0a1a167a2dac6b90f721aec38386b30fee1af42f3826f015a255c3ce83d1095212b423b84310f420f6c2e788b907f616d430e86190762117425884b306061bba457c2eb0f1602b414986bb0e5e1c1c32188ad123a2534468896302b2119423e848107be037c08888af094103de2f3879504de02b430985470ad6156c2b48791074a0a5421e86b30d72023435f86a30f160844020811f01ce03dc15c82f905fa1e644b3c25d0661247605682eb05261e2c35d815912cd210e3cf8795015a189c312879912f61e8a304c4b309a109ae06380de820b0c1430e40c98f2e1e7c082887f05ca0bbc17887990f221e2c1268157014e0c8c36386c90d961fdc33f869f0f6e19c434888bd0f3a03242de85b70bb217b42f78607074a0bf41e683490f4a09ac0e981d9036200c430487a70b9a06d40d9861d0f7e11dc23287c389521e8a304c51f131d09ae28685110b2a167c3d385770b0a09ac30f861b08ee16943e189630f450d261a4891c8193029c30585470ab615a41d2843d0422082c4908047008a078c0f081e50dee18ec31e80c901bd041608281af855a1e62082c27b0f2e1e7c31287a302ca0bf42f381050f2209344c486c70d921b2c36787f70cfe1a7c3db87350ce21a44372872f12d21e842eb898b0f160bc430485bd0b7e17b42f78605074a0e9c4c887a5035e210c3d385cd0a22186c30e81d90af215f4018894e90870704421850d0a3e076401a879c9087263c28388430f3906be48b82a30246007c0d749918bae264428c852506de10ec4b2499189be13740cd83bd122e048a304c6090c21262e0b280a708ca2344463894d021e044425080e901d622be02383c7019e19ac37e46098c4a1e8c2a386090ac6156c2b487a5074a262c1f682110f16172402084af0246134448b8511053f130c3d3410582ca0bbc2b586110bda17bc1d281050f16029c23288cb0d921b3c33f87b70e5e04441ff84a100820ccc1e083be820b0bbc30885ed0bde0e942db827b00a6048c08f829f122e02d4457810511ba04fc0c682aa931f140c283857706d6186c4c6c5cf0f41262e053846512c6043c24e83d901ce11dc229455f8bda157c308498985fa1f6a39dc2fd11951886269873d0e761af43838620811b227c35c86a30d762484108820b008e011404649878f5e0a624c2c1b1018e0aaa046c0ad04de078c0f081e50de21bdc31a863d07be03ac064808c9307227c3f488bc930302b44bfc2010f5e1b244bec2fd063d1a4e34981d892f70bf41008165101e0c7a4b2c965084d25e62e686dd01060d9414a84ef0d5e1ae24bbc2ff060218e24bac73509a525ce36387f712d125c6258851109a125be1c084d30e6a1b8a4b6c7b909a125ae2b7855f074925a62f382fd10a9259e232872f0939259606a84910841258e053846507f525861a884dc8fe718643f9841692bf0bf418e495d8d921ebc444495b878a0f0c4a748558b9e21524acc6390dba0d9a4abc515066e23124aac5ef0c1d254e09f814508a525461748574929f11ec2408806929b00c40b180e49297078c25c8184928700b40ea4921849e010c1084917817602d400648838d921ebc1484865815a0a4a42dc7590afd210e1b080350a2a250a3edc24d063915d630786130bda17bc2ba83a48eff07843de477386720ffa3b6c4e109be0eec1ad476b83c621ca3b4c8a701c9195e02183c50cad087616f804f04391d9e2df84068ecb0b7c3ed47638c7a1c923b0c5f508a503f62fa80fd0912114a3aec423084a174c1b74753897a17223a7c28b051200323a6c34707960efa3a2c0fb0bea245a041c27104e618d201cc03901051cc625987de8e4712d43ef47178616018407a82c68a130a2416745058a0a16e428440578042015a38ac2210e2315741d246ff85be219237ac5e111051b162f788428c771b1431d467d8d8a19f2335c6c50cd5192e362864a873b1c8c1ce40598e460162002c723000909e63b382788d131d9c34446678ece199a36ec7670db9197e3b6865e8dd31db442d46318eda18c236bc76d0dad193e3b6864e8ca71dac32946db8ed61d4a33bc76b0ced1b4e3b586da8d2f1b4c34b46a58da61a92353c7690d4d1b963b486e48d0f1dcc34346638ee6198a330c7730cc11b063b986c0811b1cc404646578e62195a373c7310e211ac639886e880eb1d7403a46af8eba1d12354c75d0dcd14e63bf8538888f1dfc223465b8efe196a0c2c77f030916d63b285b48d4f1d8c2da46878ec216d229cc74d0a71198e3a78538888f1c5422346618e2e111a1f2c6ff07c90e7637a839c84f31ac413c465f8d5e09e211cc6a90471196e3538238830b1a1c0c2408d8cc6023203ac65f00e9195e330807480b3196c02c46538ca6016231cc65700b1001631c80048c7718ec00248658506219248bc3071241210e1f484528d030a0c340427f84fe210a11fc23f122d252647385fe928f174c1b58500859b0b3402c4887800a221c332442988de10a2318c6310009251636087730f01250e19b838083e707cc10f49418a32140249fc2b90522)) (q (ReplayFast.packedGroup 6 0x1372507c51d141d068e0d1835909c92afe2028407004a023c0064abd85d6184a29cc1e50a712aee1f5840a95730fbc069842a956f0f1424f4ab585be03e409047398a1e12c439c4ab3946a2972558c3c507092abe19a833b0f692ab623e88550b56105a555c5db0c312aa61ac8aa880530d540144aa9912a02f42e1840a954f0fac047840a9527151c26e494984de252204ac09515252526056846312912a962e682ff0afa186a50cc15f08ca2862551c0a708de20aa550c5f104fa0b74165494992920a5a54fc407153b02e40064a9b8eea20ca50cca1909392a6616e82e50f2e0bf43cc4a978bae11f43d04a9582ca22f2549c13d01ad2a46054802f01c92a3e216840686bf006c1af49498d761ecc383877512912a362378928951711a43b84a8983460654006474386c6173c23e87430b5216bc3f94a0387ce10b4501493f84de178449f4a878ade0e92542c5690ab60e92541c3f10122114a406c43310192a0647385fa94bf0bb43ee4a4f84e6293a4e4c45908f61272476c4b31391211e47688328dab117c52f462d8c5a1b541a0422b880e101404c8333108d04ce11584a1093a01cc09986388d131a2431c4a7f8a3221124eac51913a929f62b4861094f71604260894694f31604260850294ef097c459484d909a186a53ac5dd0a9a17f2539c165064520be3e287b708c620bc4744a718af2201a537c4850e1d29b6131856709ba137c2cf81a907720d6a535c3d70b3d29a60b2885501c619143c4480b8c3a202c24e4a67813e02ac3184a6588b6201a531c7c50d1d29863fb89f094b3177c23c8a590bfd297e2ef85fe94bb17fc2fe83b708ae1bc252dc25302ce0c8a52cc7c50e192406480829894af02940ab8a3a94ab0a641488a538152020a528c6550c7218c40418a4f813a0a4a526c463121702b4485877b0eea1af43828820921702b443385ff10ca16ac485486f8eea22123bbc4d710de1dda525c6c90f5e227a524c77b148f1af444f4a4585fe0c044034a4387b602b447447718ee217fa520c7f70e1d28fe35e8290947b0c7c45380e28fb305643ec4a3b81ca261e4c3866e94730f9c51bc099080d28d62a4888494670e7c1d084c30bee172250cca190e5128c618f89bd12ed28be05f8406945b11a432c4a1b850a17540e082aa93e712c44f9440981321022408c81113511ffe3ff849c8c9b286c26e40498ca619340244a278bc6289a515c3db082d28a61f38404944f17944034a2589821722511c5af09a9260e05689829443029445f4a1f8d7a0a6250ec8371437009c1ad47478a1e12c43a348f791ee037a50cc7b707f525d605282988fd30a643f488be8e8f25d4386474389de1d1c3a186e70f06105c2d589f0942f0f6c1fd84170f6e1c32095c515066e02b40954a158fbe1aca509c4bf033620a2508c15901bd1aa6354872c941f12ec28348d791ae0c8a506c6d11351282e2e38406941317b42e4483d8a4e20f2503c153063d0efe1e683be90eb02a442041fd847a07f23aac2890ea9193e14580f9059507f60c681fc8c431ebc3db8874825718842d885af10960a52025c10f022204ac025864f0ca9197627884ef036a1972502c5a512c5197632e8364940710142038a01804a0d724ffc3cf095927f601680a301c918262a5860893f70f841f187b493f30a14143800c8f7b033406587bc93ef0d3427089f58b8610224f9c9ef0aa21dde3dc87770bf927c62e7847d0c3123063e782909103118c2ff87750e6e1c1419b8515110223024f7c55109a123261fe88c901c127b625f87d293d70ae404389e9856e0ae429980ef0cfa1bda4ecc62b13b1279e0538157117927961ee845b13b617fa4f1c0d307de20d24f0c0e90296043a4efc6e50ee91f2623187c893bb0fc414085c893b71dd438283f893b30f4421884ac93af093445049d589761f4a4e9c4770e1d270604c89c08d0f09d425a868693a308a412b427784ee0f7c34341d3846a08b40e949cf824a03824e6c22d0ddd272e0db81d493931bc425a8634938f092c17f831c938b1a6432a49c38a3e1d462ea84c30382140a356c7350f6e0cfc462425780b21ab412b45578aae0e743a849c1834e26424dfc57b0c3526f6129816106451bce3798472937704a415c49b9806a0e0a4dbc4b509a126d601980e490bf174c42f49b38e16106a4d8c1610c7126be0eb80e2935b12fc27149ab8a6e07a24c2c053077d075e4c281d69353059418f49a78ac6182a4d2c24f03b1268e018815501c926861e884a8933f020c378499d85f223f24cdc03113330584072499782be0c7a4cac3b108e9264e22a849c932309ec151472387560ea41ff462f8dee18bc31d86d504ea1c8c1a1471b805a07621d8c3fb07620ff223ac6370e3611d2223c3dd01da11744c5844685f7053c17d831e931f053c09880de93170f7421f83fa92bf02b4100491d87b60f7c443c887019d04162f381310209234632986550daa18c41ef83fb07fa0ec41a147578eae05a21fac27507e922be2f3848102090fd625a83f50fbd218643084e2819303243c648438ac622ac26e45b58bce1f7a064c0c90f5103de34481b681931e5c06488430f2a09bc3cf80ad01ee091443f82930f5e1b242da879905fa0934465879105e61e2a2dac0ad04de0a4c35987f70bce254417587910f1622bc3d185b50f4a158c30585ed0bde) (q (ReplayFast.packedGroup 6 0x200a481c405004a101a458c2b112f61e62436c2830be2172425d8853880a101c41b8a00904f0b8430747d789762a4a24cc4990f4a172c4298b1d0b9a1e9c2e787a107e62b1c458879d0a2a209c2d185a70fae10b43d189030132102c199886c9207145401a85a30b4e0a5435d86b9115a19043dc894d01c203940ec81d513de04944e848b1885e29ec4f1836b0fda101c2028025068e27e400683a50986112e22585c8904f12643d285cf10a60fcc56387a1163a1e642e685cb0f521fac28a86270b4e1f5c43f842d05d60a443d1878b0d76029445847d78b46169c20287d7080d1fae3d483f3158e1e843d3879d085e259450484048d6f1adc148455d898217cc2ae47d781320ccc41344998b9e214c1f98ac70f4217343d38b1d0f320a342d385cb164a1e7401a84990f4610b4514840706b2026431589d9029205d40bb89030186031c14387d71246070c15544998b9a1e9c28c88530b9e1e841f98ac7164a1e744b18495006a1fac3cb85cd0f4e12ec58e87990b4e12641318567120a137c0a4828f013202943c5832f02e229aa24cc963006a1fac3cb85cd0f4e12ec42981c70b9e0a342d085a70f220a4435d87b30d621dd44188a750bfa119c22b8a5d0a8e1bdc36e84dd09be0da41998359035a0dfc0be8499051e2c5404e863a920b13242d085a70406159c26e84df06b2066400682910d661ecc35f8775106224142fe846708ae1e2c2ab82e7016e14cc08e80e705792c9621787aa91cb239414849638f5217343d38b1d0f32214c3138a7f134e22fe1a988518bda2142458c8ad117d1fae2e687a70976173c42983f3158e1e8458e87990b960c1c14185c90be617d41d283530b4e1014458840b085a1e7404c87a3006a258c3c580bd016e003450d80c70fd60a424b1c5a702b20a3a474c3ed0ec1214e58e85a50b4e1e643cf80ad11d21ea442987a3052a1aec383896316471e2c590c2eb1637189c43f4853815a169c14a88e90f522c743cc86290b9e1e842e687a70b4a1aec38388530f4a22e41998a7e90a7071c2e5812b10a61e7240bc08701de205c06749d98a32129c256848d09120f3c1d285590b0209742cb485386d610c428f8a7b07a2224458d83a5072a0d2c429807d007d23a62d280ad0b4e219435d870711d21e8c2e787a1163a1e642d084290f1605d459087a5025627643ce4b218b9a1e9c25d85a710ca1ecc3ba88850a8e169435d870711720ccc26e8b1f8a321e9a58ec1c7051a0c5c1594a938b4a169c05688650d761ecc383877507fa22141998a9290df218c3d9854710dd0f2e1a583cb071923861ba8a03004a0eec41b88e10186045c3094a0986ea00944f1836b068e003444883a5050a130c5044b1b8a3e0f441c649658f4e1e84563879f0f3a0dac58587ed12ca112c2e484051633101c58bc02513f122963d387a10f3a22943d24b158b4e00b4054828e875712741d5849e96271ea4588c791161f17c4586c56b0c212c2e26185c3085e2afc41a4b09866e22e2583c63b0dbd2c1604e80a90c752c0e1b18416960318843c046898756201a057c0af053106de34481b695ff12d40c24afd8af2155a57dc2e30c252be60d387e695eb1af444447c78bae1fb23a7c251100d14263dd897085870c743e38832827307c416f82c302720b1c07a825a8587142416f81f115f215b4110413982720b7c57c8afb0586047a284c2df00121d3c0f88af9074a142407a8af500121d3c38848a38d721ecc3dc87751145035e00580d714351fee3ba85b10e6e13420ddc31d0ff6220a0c9c1bb03252bee14481f105be0b24167813f15f200243a7825b0e2922d60cc8573116921562ed885495f300243a78053009e0e942f986fe95ef11f45204715844215b438a4af584b60882433c0a502ae210242cc7af0f8a219c14940af815e020a3f4c0a50fd11d3e16f80fb0bea1d3c42c4af3815a0fea356c0ab0d5929ae57884d906a60d345354af18816241c577c52513e92bb6460888495d7069c52f4a9b8f662a6a574c551111a0a6240fc551103d2b9e3138abc95cb187411b861895c7058c01880e2861317cc18481f705912b8634b81d895bf09bc460883090431edc41045098be6142256ec55909bd1f462f087d08cf717d407d82ca8a7714ec33d4adb810a033a334c2cd0cd2033a520c9a914821b1a56cc77b15af1af452a4ad58a9e119c3014ad38bb628d444285ff0a9e115c4034a538f5e1f1414c829114a62aca48ac31f0d8e1b243fb87af0c36169c14841938512130c0c9891495a314540ec4aad8e7a134a2aec1f50aba16042a24a8f88ca02c41ed890c8ec303ec3b049f58b86137246dc9f509b90dd61f38a8e825f118c2ed85ff0ede1fdc4f8870b07b6173c23e87750e0a0fe43bc872f06ea215411b8877025e127424d80710752236a2f5c5cf1559111e2f584468fe7173c3f94abf8b862afa567c1c7019125962eb89648caf057432b471785aa1c5a15fc275057d29de2b68a7693cb177c4f2494b84ea252a0f9c56103e5133e28784ce91a712ec46943498aca0d2207ec3ef01f92ae62eb8ab894f7147c53d4a7f8ac629fa4a8c62712a1015e1de805683e706640f942bf8bc2078c15f4acd81621194486480581322012565c1f5059d2b2619d84d2958f1e7c1f387a0958b12c428784d0941f06f42ea8a0e958702f40064ac18a52) (ReplayFast.packedGroup 6 0xb8c0e287a5015a0a6442086bb0d721ecc45686a30d96039450389a900d60be417f864f100e0a0c5be8b3f05921e4400681df0a96003c024820e96fb17c41718b0c96f70cfc45c46498b6609c41398b090c62192401b41338f461e7c056816510421b243378729140e26a419188c7093a04cc23e8667019e028613980a096f3071c1594b77890221c25b4c5bf0bea17cc5b44945928a21ca54dca9b05212dd609d8490944702bc31c484b90f20b421fcc77507bf1cdc3828a2307f102ce059833f10962dd20a9c48102a5059e059833f16ea1f8c1ff40a181420f7a039c167064201cc2504b7581660a52167c767161904061648101059d057e0af84690f992dce1a884e4827f0bcc2ba4101827e0402565c28b01f22b2c1d24b7181f204721efc3df121921260cb884884ff09fc0d2800c962b0a8c58a8b5a96df01b42504a8b8bb62a2a3e6c7cd0cb12db60e2855f0b7e2dae2f78b6992f6102a010c02106b92d9e12682c2960f2c1c1b34b6585162c525b1c7a7169f144c3ce406f80de2d3a5b0c1b10a092d7e19f84d296bb03e432785bf012d2d6e0d5819b00192c561f78b1496b314ac5ac4b4784de2d1a5a0cb41063d2d661e9839494631b4435e8a3096af15dc30f4a31815e05364e3814d14612d5623488588f5b0eac3d6880693df12c428889ee96a70d34292838c96a324dc5164b4f80e6127a0c6c2830319264e41f831e8d8711ec4c946a78d4e1b0a5a6c12f0f512d2e11484f693d70a1c4f54b498c362a942bc894e885311bc2144b47942a22223a3c3370e8d2d162b3825b04492d0e3cb89690fde25f2410c7af10412d0636386c90fee1ebc4388290838b158c308418d831a071259fc2e30be228e416480fb03f229f41d24b3d8ac6149426f418d8556063416441c585560b2411e81c4951711f40af8a8a956f093419149c588ca02c4494415d938a07a20adc15d156d05360a6815b0c712cee24e83ab08aa1ba2503c301140d2ce623e8a2a815f02bc1484b378c7225dc125832082a7054c24e4b3594fe158c1ad802711a51fe654c82ef05ba1e443cb824d0ff225a2306c5f10c1919d633a84d68f831bbc4e387c103a52cce57286ef0c312bd657a878892e70bf44b989969663176c5454b2f80a2048a596c7911657093442044298162176c21485b310552ca62df83ed164f2a143084b258d7a2c76444879693d70fbc069809710f22ae24ddc9bb13d516860b285a108c61f2430a877088870a1c1f780d30886025a477c705078223ba512c5ed14492b0e2618ac280330064013839090af02fc42b4b19817203040064b1581f2025a012c02509c12056174881483530d640d484e28e231e442b6871095db15942ac83a4901320241d24ac38382141a500c5471401267618e899d03a12a4e35f88729513276c32c4a7b8a8e2bb2535c0b71585205e094881694a70edc2ab4895880e0e24205451d8a3a12ec44a89f90b9101de08e8121026e01dc0bd4a3985c60b2a51bc3ef0b912826216897b14512806199884493b30f9c21685c9163228a24e8c4670bf525ee1a983a492c712fc2e448e186920e92458c3550019220e451829090db0d4c20548658ad20f342ca47eb86de10823ebc7e3161114ce18f8a530d911346514833307090de61bc84d08a47150c0c8449987ce2c92221c87908490d5605e8355081909ae00b840c8037172c24c878d0b9a1e9c2e787a104d60c543ce801b0f5216942d3844310ca1aec3838b090f4a14743eb444380361ea424c878d05621e642e585cd0f4e173c3d0826b062a16842d3879f158e10b451b82930d661ecc29186bf0d961dd43cb897d05f6196444282fd02c20edc15b82b9063a14cc2218227100d148e14187a90b9a1e9c0de85cf0f42172c35987b30fee1dd44428547080a240c1e587a506ba20cc1dc85210f22064c12f800d0b32034c2bb8425055611dc17c861e84d71e8c24c878d0b4e0ac43cc816504d61e5c441897c84d7006c3d484990f1a0ac43cc85cf149a2b1c3cf85cd0f4e1e842d385cb050609ac04c8407081610bc3ce83cb0f4a0a440b286bb0f661cbc365877513520bfc1808615156e2b4a1e5c4bb06a617242f9823b8bea0e9200dc01b0b9612643c685cd0f4e173c3d0823b062a1e742d285a10b4e0ac43cc83cb0f2e257c17e86b30d761afc38382b911722c2407383330f4a1474422896b09120fb42f78452879712643c6801b0b9617343d385cf0f4208ec18a879d0b4a169c14185f110ca1aec38388b916120ccc3d2851d097621142e483ed12d50c560de85230862278c1b588910a0e130426183a50796003211dc01b0f4602b424c878d11621e5c141826a8037173c3d0879f003610b451c85cb0b9a17e43f58373158e1e9c24c878d051a16842d382b10f32189443682930f2e1acc17e86bf056e077c11d85c1134e214a11dc62510fe10b44368521120610141ba81bd11c2034c05b842505560bd424683150ad6090411d859691c310b400688e109862a240c8401b8f4612643c682b10f32059400d85918f2e07764ae897c803712643c685cb0b9a173c2fc879f0fd61e8c1b98ac70f4e06f414185f10b9212ec290826b013202943c582e314fa241c308887f06ba009c00d859103b909ae24c878d05621e640b285cd0f4e06f42d385cb10220a4c17c86bb055622b4135490585c6)))) (q (q (ReplayFast.packedGroup 6 0x2b438488c28cef03bc33b868487bf053c1ef468d8be2209a1fac2fd0bce0cdc28a8035075a12541268ad10d1a1a3c34a86910f6e1cd435886cb12ae135c1c2831b07ea299c2a981610df60f223e9c9e7114e1cea250c76f0ef61c2c3fb86d109422a9430d831f0af2058449644f791fa13da384ca470e111f2e384877b10362804442479b913e1ecc50386cb0eea0bfc180890b137a28d42358a648f1f176c35b85ff0b621dd439b84d28ef318d4319869b057608c44d5465f8dd61e241c084150e1d06063688697137a271c32a865f030207523b2c24d15c11a2601a86c70dc21dbc4de82fb138e0e1432c8a350d110b0616081188ec7053c4d8401382ae11bc00989e68ebb05cc08f474f83620742391c0ad08b624e2361c5af09e119ce33980de8d83055c3b240f381a203cc04b467f83421272081c103012d1276312849c8c970f6c32546758c4a149c42141a5834a065c00646619066154433a464b88de276c3f045b78c4a179c3cb85a985ba21fa2afc5130f19133e2fe87750e6e133c3d244a187b62c0a24ec563115620f21fcc5db0d821f1443982050bf90fde116825487bf058432a43af8336217203bc0f900ee2ad404b80530b7e0fc456543ad80221e8a0d5c79103561e2a008c31707e6004219ec1a70ace1f4c2cc821f03de2462106c0ab133d07de1f780d3084906ae09c891680231b343ca82af0d9a00443ca81ab03ee1e340b2824d0f52118c400865883ef1e340b282ff0602083405387a9145a20bc3ba86c90cde1ca4382814d14b627f44f388c70db2199c0fb88d0841b059417f830105fa1ea4231878b0f221e5c16d813904f6245c46a87a50cb21dec3bc86d10e5e296c0fbc63d0dfa118c2ed86c3094207dc40383c70a920cdc1fc85fa83ef153c3ae8912835700443d481538bb61f22039c1df0415004600887a280971d8c2434037932a239a008c64b00220bc43c58a9908ca029c0b2899700e61b3c3978165009600da039c6cb0d9e19c43978b6f01c901b628884d6809712040a9880b0e521edc473403789421b0c36386c90d961fdc3db867101ca16a41ff401180220bf417c864b006e11943cb878b0be201cc5504037806e059400882ff06020bf417c864b0f2e09ec55080e7055e1e34126804b00c606ac3c580a700d906ae2f882c90d4203ec0308a7d03ee0e92025c5f11542039c0b2804b00da1e2c039c0fb164d01b619187cb021d012e32a85f10592077c55080e70132029c53382a30f1605f432780fb001a29f40d583a50f4a14b4025806d067a154c25083df0e5501b63ae83af075a0832025c94f100e289c24e83dd0cc21ca201bc01105fa2c443cb401180961e2c23280a702ca00444cb86c70d921b2c36787f70cfe1edc338872f02220ffc07286c302a612841da804307ed0046025878b08ca029c0b2806d0f121e043c386d10c8a1edc397832101ca0ffc0a984a100e600443918377078e00dc37c824b0ca501b6025878b08ca029c0b2855f0d921b2c36787b70ce21cbc1ff80e50d86054c250806d0b531c8c1fb455f8f22012c3c5873b161e1e5a211c2af0f190fde1bb842284ff17c44748b268097012c157864a80971e340258a0d0e65012e0b2864b0d8626a436386c90d961b4435f87f70e6a19c4348827f0f3a012c230855f0f4a16a4129894d006202ac04f83f703b20744476850d0a2206c426a87a70a8e18442de85b70bb2249428145a98f3a16a423b847d0f422ca43a78611161a2a143c888e908a61e5c07385e70576186c0f28231129d1d3e23e87a10b7a176430d8b490aee1d3c3d345a9893e18741e385e316761bea2afc1c50abe16f42f788e08097192c4d486d10d8e1fdc36586710d2209fc0b286c302a61274250847708fa16a412682530096108c3ae87a48b5326a43658165093a11f43d084770942054c32586d10d8e1fdc338869104fe1e7436185a90f4a1d74211803115c607640e880c70a1a14440d887a70ba60dac43e885e8ebb0ea41d683de8b5326a43658165093a11f423b84a102a6192c36886c70fee19c4348827f0d921a7c36184c9009616a4211894d00622b8c055809f03a206c445281b3110d16a61d783ad0421108e1e386fb0df21ba432985e3137d09fe0b28373006a2a5421d80e30132031c4c8827f093a18741fb85d90b5207143d28515155909fe1b9847708fa1e84211875d06de16fc1f78a7d04fe2cd43c887a5049a2b423a7c51f128d012e0e2855f0b7a16fc2db85ef11c210ec3c7879b13aa1faa009c0a70cde19c433f87b70d9604441ff8323063e271c4de8013076a0934025464b8d9a1e52221c5d70885007e00f80190242048c1e9813502f508ce11984f0806f0ffc25080e500da1c8c1bb83c7006e192c37e46cd80921e62328ca750e9d01362ed816514aa0a643288977015226f412980310d8e1b2436688a10fee1f1432c8a5d08ce29d4297804d0c32125c03a46ab8f8a29d435547cd940e227a3b2c46f0f991bfe37f82650ec9281e2ed86b30f661fdc36587750c360c7c4e389bd110a19640a78655076e14bc22d86e891a3234400180cf08fa206c1d58342933f00b4072483f8006033a355c7af10b20a4c22d899e88ab093441f831a84ab1aac12a4133867a0ffa024c79f00921e8c52687a880931e8c3cf813308ca118422a87a302ca26043cb85f10f16) (ReplayFast.packedGroup 6 0x5cc4c541818f42263438784830bb6186c01a8515063e28f436484150f8a0cd44cf40018f4200d43d2851505fe00043ca88a304a61a3a000c2f905060004363876f137a20cc51a88850f22153c16c893303022912000c28304f222843d0898d006a14543858001064109e601a8319112220cc5318ad080031fdc17c82830bb6000436486cb0f8a19c44198a35110a038c3c8854f082a0b644998b3303031b5437040018fee0be414682ff06020a0c15a85db137a0c8c4bb8059049a1d643c882d912661b8435b80cb082a104c0c08619000215fc13c87308dc31e443c581ab0fcd060617f830100b21d643fb85db01961ef420a8413096a18643ef857f03021dec51a43b385b61f72190c2830f42263401a8515092a176c1d9833502c20c821d9c2ff06020be401a85150bb60cd41d986cb0ce21a4437289af0e720e0a1d9c5db0a2a00d419a89bd06410cd619a854f0702277c2fe432185fe0c0432583830dc61f1451a86590d162912125c79d0f4a1e8401a8515092a0d8c3a383b30cda1b1c370838107060cd4125814f02c2271c325424b81c60c84066824b0e73094c32543b38f3a1ea43d284950e8e1e841b180350a2a176c3fb8aa50e721e541d988d68e731e843ce87a90f4a12543a3898d0fee1c3c24184b106c6145439f84ef0af21ce40d985db0d4e04643cf8283112224ea4b7c021081524ee01a8515063e28f436880cb155e197a448c7910292055c3c581ab1316297a3a3c7a106c6263401a851506020bfc3a386c70dc20e041c18335137a192a3a3c36309621454385873f0e7213bc0d986170af2105c1f083e3155e25ba325c6530df20f2208cc283131a1e8428a82b50f52176c09583370f2a192c330878b03561e4416f87470f4e15743f383130622096c0308173009e262c49d81188fcf0b7c33d83a50fce014c55a81a48e8f0f6c19b812b006a14542ed84b106c61d1c48f8381019a032c37086eb03021f7a399c9b111210d162ed816508fa1dc422b846706c60d142bc873313e119ce052867314592c062b284dc931f2bdc4c74ac38bea1722538c5f512f511e623e83630a2611e4354874307860f1453843b382c2053c01a87630ca61be452a86bb0f661ac43ba8381070622141d983c88e671e243c087870da21f143978a7314ea2b0a1a2c6f1100e1b6401983c5093e1ccc39586450dca2a441a2837e815f0bfc1808977015e1dec4428a750daa15544034af782ae02944bf498f84de0bf400d85db0d8e1b2435f87f70f5e1f1415c870f04022214418812d088a02744c7489187ce22443a98a0895c71b4435e89c7063e2b8652a876295bb1b4435e89bd14aa25da56bc09d0cd1294618082ff14a12b2e41982510ef62b5c31c4ac380de095254fc6f1148a020c31a8033013a0a3a4f4c01b01ca0a3c33685b30e161cfc4f4841691ef0bfc3de8977010623da451c2ff0602176c00d897700b229543ac86b30f661fdc3ba8885146a153c2bf892d0c311fee44287fb110512ce28784b1108e0bfc18085db005e00cc12a897710ce295452384b3114529f600d8af691af176c18f8b41122a235c36484850afa094c3d78a6994aa18e2347c8d703b21d8c34787af14a928c64338a3104a61dec36a8a449327055c0528992900b00d433886e5152a20141c04a65849a235a52cc1390f1d28ce4818a9e93970eec4c2c19703e2088a31fc03508fa05942e785db0a220d8c3a185790afa1aa41e183c508f2291440380cd14d111e623c84570c7d1aa624f86a907051e3e2038903016e003238cc3e7080e28a448180b7001a0d744fc813914651ade0ab85db147a23ec07182530cde1f142fe8a350daa153c522468b887e0f8420b44b38a9e1102239c6f308e612cc523871884e70f3c2b68984800b145435b878f0cb209c4139833b0ef6001436886970d16271c4e54a47803629540418a14888316cc44186b70a9211043794a398a2a0cd42a7877693af15444eb48478aa2211a51bc4bd15b9289e31289a690a71894429860b07d22a12115c5bb045528361ea84a494030f2c1b745198976146446984dd114a27ce013800c93d3185c27749db874a27662f6860a937f179c47349b18b7e17cc2fa89ab92f610120aec24d04a6057208dc0210235267e51a87c0932b17cc1684767903a189454287670c15263e1db89e88d4f14444f9453583c206d42be865a8737186c30e857f073614dc29a848710e60f6c353498b91aa06922eac5d5037a0aaa094c129010e19a24abc795165a1e32012c2a3004a1db249cc1a50fcd24960698b649233174c25d8a3716b523d616e85f111ea2482328c2490ca1244e2eb89d8806f176c01b45e585be179213fc2e304fd23f622b8a5891cf006c5a3451d8baa147218ac5d5062906ee12681ba91ab0b7c5b848d18c4a21fa463c5cf1671230e1458b5c81e70a1c07946a185061a8201ec03d16b11ce62e8873890930b6442448b58be228e2453c4bf116907de2eb81f6914b17545614021877a0082450c5d50f4d21f606a8060815f1af4057485d82ae029c06f4843931e262c40345e582720b2432781ef001a05cc59740378bc617942d58036907b0144006482f937a299432c48278f2a1e443cb81ab15f1202e235854f0bf5200630d833316011fae019828e8d2b176c53a86e9113e1acc3d987f70d962a941ef831e8d0b)) (q (ReplayFast.packedGroup 6 0x1bdc31d81d102fe0822012c7a30b420042009c31705661e743cf87a905f20a0c15a878d006a00042ed828d00261e2c41382db049a00a40a481610326026405a891700fa2d6c25f87a1004a175c286819d03ae1dec53a88850aaa29120ebc6450d2e075c070419d88b60f74415419385b604c64c88b7116b501f63cf83db0f3a1ea4009878b000200d42ed8099016a245c05d882b16b612fc3b6845b08d6143452287650ef629d2014c2db0f1a00d419188fb0d96031c33888bd013226444618b5a800304c40e387a90f4a00040c98796800304c400087a302ca1ea43d285db00520abc299879480530a0c09880010f4605943d287a9062e0be410e82af0f2a1b3408c83e70f220cd43c5813905be0cec0298a6b124a0484091800d01ea05ec03e819d00510cd62eb8b310ce611dc063842b0baa0dba10ec2f9026200043d187a90f4a1e844c6843915160abc1d6878b0f2a1e7c08c87910113022419d41318f3a1e3401a80010f4605943d487a50bb608743cb82fd0262057c4d48a3d081e1b1c36486cb0d7e1fdc3e286711566221432c8a950cce153c22b8085064326ec5bb80ce843b1ea43d280010f461e343ce821d0642057c3c582830bb6275c3c8888113521e7c36486cb0f5e1f143388ab3152a295404c8795124a069452f43218bae103c141878d05fe0c0417c80350a2a059419086c90d961f14338869115a6094c4d7432185fe0c0401a816514b62cdc56986670ef6191454a8adb01c508763d487a500021e8c2ed89d70f221e743d0898d087218fc54583ad0f4e1e2c3cf855d01120cec1d2831307d2124c3b040898272014c1aa821c80031ea43d280010f2e02240e38193832609e6157879483270bf42ed801b131e09bc161897d05f60c740b08255045a089c4a2861a83030f6c2ed86c70d921afc3fb87b70f8a1a1c387861b103620cc242809f01561de2044c0010f2e12543d4879d0f1a02243d2851505fa176c3ca898f04de04ac51c8af71112110417d89c7063a220c35988e70a921afc25a815d056d0226000879705fa1e943d48b670f221e7401a827b01121e7c0c0831f0d9619c409885d707ce10b45148903080e28cc1ae8099073e0e8406e85f7018e17243fe84c306dd04c63d0898d026106060a481570f160bb452f80bf034a048c1f5896e826300d417e85db063e28f436386c90fee1f143878a350cb210fc208868712750226000879705fa1e943d48b670f221e7401a8515092a176c3e983370f16279417686890d7e1fdc0988181081e02240a4814f02c2064c2d385a50572039c40b811d013223220c9c5db0e1e186c243871f0e421b7416683690af60cd431b4089863e28f436488170f8a1ab415c880b146a022413a87b483031e743d48515066e279434487f707e600d417e85db0f42263421b83db0e1e186c5448477090a11ac0c08149094a0f041c286eb0dc61b4439a87c5138e21ec417418185fa0c7c51e86d10cbd04c619b89e5006a14542ed85cd099e2a94387854f0a921ba438e83df063e28f4368865f0262121a000c0010f4a1ea43ce82af0f2a06042eb819313261e2c19087a704f21e7c21682c30e321e42161c83305861dec1248acb0da2053c18f42798f52264c3c580ad04f22ba43c8432193261e2c20784b10a1e211c3c8813904f21e7c563842d0f1d09e619b86210d92092e447803883271e940008181055e1e5414187a905f204643c882790f4e17540c980c701a600340ce824b0f160b0616f82c084f31ea43d28001055e1e5408c879105f206042eb840f038e12543ce84e706de09e43cf8ac7085a109c06380d306421e2c09c88b106750c8605281570966240213cc7a502321e442ed8337121602b421484cf0c422794235878b0a9219bc01c8a45029226d20c0c2af0f2a1ea43ce87a106da06044c9878b04f21e9c1908791037a148401c85050b0a05ca190c01b10660b0c3b7824915961fdc53742798f4206044c9878b0962143c42387910072052413c42c194ee0cea01cc13905be097c190833b06260c4403083d5009e00e4160811e86770b7c14189310cf60e92190c13905be014c53b811f033a0b0607c800c84f3176c18f8b41122a1b2424185790f5e1cd452a8ac50a9e1bc20c0c7a105060be408c879103021e9c2ea80c7012a092c3c582df126219ec16383a503de014c3ae424b82ae02944c380de830304643c882f9038e1a143cf8283092a06043c582df126204e433d83a514ee014c0ce821d801a02dc55a418186c6143c258868502ae029425989e882330bfc18088330ef62b2c36886bd15c20c8a000c001081e1e343d287a90f3a06045b3879102321e5409589930f3e2b1c3c5842d14b104663c687a50f5206045b3879105060004207879d02321e7c563842d11220b6418f86c90f8a22142a38a29146600844c2411996ce1e4416c86c102321e2c0d583130622249412d817300c2069402782c10439060618b82b305f20a0c000840f0f3a1e3401a87a50a2a1ea408c879f158e10b413c8a650f220b645148a33120600844e5835c82330a0c28a8337002619843c580058dc224c43c840018f1a26343d0879d006a12543d487a502321e7c125800103021e54002832115c61e22190c03514ae28e428a84410bb61c3c30d84830f8211cc2a4833b0eed06065b3828311220c7c3f781808633) (q (ReplayFast.packedGroup 6 0x38c084831f063a053c0b081830f021e1c3c287c50dce1abc4428659076e1a2c37985310a5e2d2c12a4183954a0952084c5db0d8e1b243fb87c50e1e186c4428659090615e452940e38bb6055c052831f0d8e1b243fb87c510b2186c44286d508e22bf205dca7d132602ec36886bd063e0c740a78161049229a2042c4c90f52176c15785270f2a242c22d846b0942221434a87910aae067c2978801125d00a600980010f521e7417c82fd0f2e0a0c014840f0bae02143cf8ac703ae1e8c0b282af0f2a0cd43c580e30f2204e419d8a6b10d9038e0b282ff0602060c071877b110a196453a8109076e115c335865110ea23ec41f8a9e81c70594368864514e60394071825115ad060e17f8301006625dc31e8ad90213221432c80af88ae064a042c2f905fa1e5c057878b055e1e54084890b08d6116c056807d0cde02140198998810b0bfc1808084815f10a413c40298002004c1b68a0f0f4e1e743d0898d05fa1e5c14182ff06020be40e384c90f5200a43cf816d0f2a0d143d180af0f22067c0c1878b05be04e419d8a6b0ae6014c46e85e5058a04820c1c36305f2055c052818301ca0a3c336866f0b6216cc385873f0f8a27a420b841b110a143430b80c70a8e20b427b4183814a055c17f8301005e00cc47b827105261ecc3658255064502be1b182ff015e08d405d86bd15c219140578a91030502ee389877b0cb21a2c05d418385fe1b44322832301c609444bb81830f7908d6057836305fe00bc019897703061ef452886350d660f8c4d941838106176c25c8291148e1ecc1f08775017502be52b8033015d05b6157801280530bf43cb82f90f52176c1ed8aa30f160abc3ca802902131e440cf82c08053242c235845b015a0bfc18085db005201f433780e502c20216403889f0f9e29d203ec0ad0c420ce4355402985fe0c04017803312ee201c44f8083096e2852009c0010f52176c3c680130f2e0bf401481090bae0f9c03e8791010a1e2c0c187950036263c13789a912fa271c3d183df0ec6159c216878f0d3229540be81990d66234c35f87f70f4e21cc30d857903d102163d482fd0f3a00d446586cb131e19c43ca815707ce00043d4815f0f4610b4203809901ba031c3fe89d506dd01f601481090f52004c3cb879d0f1a01f44c4898f0f2a1e2c05f86cb0ce21b243e286c70fee1afc1f3840f05fa00d42ed8a75110a19641db8407085a1e8c0b28a9514ba115c51e80850cce0c8203ec0130f2e1e3417e807c821300a43d480130f2e0bf43ce878d006a00042ed87a1131a0db40b6879102121e2c0c18795131e09bc4be89bd138e1d8c52a86b30f661afc3fb877510e61c3c30d8831110a14dc1db892c830709ec575410985fa00d42ed8157119628f436386c90d96032c35f87f70f8a19c4387861b13fa039424185db110a19641db852f02121bdc15d82b9030618ea0b6c2fd0bb608d205dc8850cb229d41db86f280531ea4009879705fa1e3400085db0f3a1e7c3e987c90f161e8c11d840f00521e4405d879500360d5205dc567034e0bb44c88917017612fc1d784e306b60ef41dc88b3168a164c246816d095100a62ed82fd0f921f4c4c486c70d921b2c35f87f70f8a19c4442865914ea0edc22d86f70dd21c74014814f07be121c0f08871056d00a601a8a3d0052205c15f423b80261e5c3c6879d0f521e7c3e9878b05fa00d400087a1131a0db411d879106261e541aaca0712bd0c4e2b383db0f1a1e740d382ed13aa26443d38b630132245c1b184bf09c60ccc38183fc84771ea42ed80130f2e0bf43c6879d006a08d61268235131100a645e820d013e18ea009c78d062e004c014823b05650ad609c82df0246235441e423b850600043ce823b0bae075c3d182b513521e443658af90ce2026454a42b58f3a0004141823b0bae075c3d187db0d9619c454a807d01321e2c49282db16b61f7203ec1570f521f6c36586910ce21b243e2869f049a1e7401a89fd147a0394042807c84771e7414682b5006a000411d8791104e2be40ab80990ed20c7a11dc79d06da263401a87a90bb609343ed82358d8e1b2c3fb86910c3615dc0bf41938aaa153437b417f83b207442868b6116c500a600982830f1a00043d4879d062e1e7c01482b3081e1b043c582b5006a176c1468827049a1f6c3e486c70d921b2c3fb87c50ce21a44442865914ea0edc22d86e90e3a05fc0a783df090e187c11a81d082ff0b6c01a88fb117a031c04c8b1480531e343d480130f3e1e7400087a1131a0db421b80290f9a1e52014c3ad0f1a1b043c582b50bb60a34413824d0fb61b1c36487f70f8a1c3c30d88850cb229d423b84830a8e0edc374802906260c440308173141900a6014814907be064c2be80b5021714643d340138f1a0c5c00982b300020bfc18082f905061e7401a87a901821e44126810b0f46059453986c70d961fdc3388691152a02640bf85d707ce26bc5b183cb120d05fe2ed879d0f4226341b6847913e21e9c450857709762502085c00105f203043c8828302fe1e2c085821d8bae075a104c5f30ea5075e21683e71452280439940c195f20b6406080b912660034453823b0ea905fe05f82db0fba19ec5ad88c3154e193c2f9897a821709343ce87a1006a1ea40ab88fb0646032c36486cb0d3e1f14338869101ca27f403ec8850cb229d436a85550216) (ReplayFast.packedGroup 6 0x29943c88b0f0f2e179c17e83e7081e1cec51e86c70d96031c35f87f70ce21a4445e8099013626440d281d5119e0a0404b822904a6039c03a866881c702ec021800100221e742fc879f08760eb42d185cd0f4e09ec07187a50ac62cd4469839f16b624640fb85f116ea0322071c78d006a1e8c0b28515066e2ab43228697117a02644c88443034a0764126879081771e7402187a30002004420782dd15320bbc17887970f221e2c211804b932e1b1c35f87f701761b2c33886cf0bce059401a824d117a27f432b88fb0136012a05dc5e701d201d624088710571012e33480cf03c2199415b82750c61010e00088d100020044207804300961e7c563842d1466054c25f89128097010c00082f10f160b743cb879d0fa601d2021c00105e21e2c177879105ba1e5c54c8011062e232c36387f700860f9c2168a03080a0ee41dd862513fe20e4251808108ee2d5c2cd404391961b2c33886c90f6e1b1c35f87a502ae179c008840f0f3a1e7c19b80a710ba03941fe80330b660adc15c81e10251004600087a100861e5c01487a300222342014c2fd01c50046008879500861e5c00080290f220bcc57b878a805300a4000804b0176289c45f8674817700443ca80430f2e00a43d080010f3e0f6c4af80ad0d7619d438387d48097010c3cb80110f2a0bf41b6879d0f1a00d44c4824d03761b2c2bb869102fd00460218797005226343d0800100961e8c00889730f3e1e2c1788085817e2db2025c00111a20004178878b0052012c03ac67f0f19012e021879705fa055c18f86cb0ce20004014879d006a279c072879f0132289c2df85ed16d5010e01480010be2071402587a302ca2634014879d0f420db400082dd05c20b8c3ca87910f1602944ab8a0f0f4e0d8c021816d132d010e23e804306c602940b2830105fe021414c404382ca00cc12883c50086056c03a872c810b11f435986bb0e161fdc39784170f5a16ac434404b800217c451380298f4204243d1816516861e8408487a308fa059405d8795168200043ce87a10f4a02ec3ca81090f46059408d85f916261e743d2828305f2021400087a101761e5408487a302ca046c2f882cb012a17543d3850f09620c5c36684390406012c3c5822b0051046e171804b0f15042600088d100021e743d087a501761e5408487970bce0bf4042898d0c4a046c12f856b05e6182c3c585ed0bde02941d28201079e1acc41d859b0e7e143429087a70aee238a08dc79d0f421e943ca8797031a1e7c137836d062e1e4417a88890d661afc15b82b903ca078c07381910f4e228429081bd114a14142838a6b0b0a170c20581730235064644486b90f7212c42878ac511ce2b242a989fa80b309bc2f382fd0f3a000457b878b05e61e440ee8889029e058435986b90f661afc3fb87b90d960adc30d831d03ca07841028059158a216a0c6c3db0fae257a084c7a500021e8405d879502121e7c46880010be21e74171878b014a295c14c86b90f720a0c312860b0a8e2a1456283e911421fd4257837909a90426342879c81770abc042c7a50f3a00042fc878d006a145405d87a302ca02143ca8a5703ba1e2c3cb82e314ca2c4a042c0bb0f46059421c8001131a06443ce878d006a1e943d087f902121e5c17e8973010a1e2c3c880bf059d04263c680bb0f4600040b287a10ff21e744c6819108721e9428a80350bf20424589824d119d042600085f10f1a05943d087f905f20c0417f8aa1012a042450d8b19103a2c9a084c0010be21e340b287f908fa1e7401a87a7031a0d8c3a185bb100a1aa42bc872b078a1eb4517878a817700043ce878d006a1e940dc879705fa189446880bb0f2a042452b824d0f1604fc3c840bb806a02ec17887910f16055c04241b980021e743c6803503721e5452b878b0c4a24120dcc00105ba23420c8c78d0f4a1e74000879f075a04ac312879511a216a4177879707ea1e420b6c6c70e161fdc2f541538b7e17b42f789aa82131454349888881c705944b489090f1102ee1778574810b09344668ad080fb029451d404b88fa029451d8299005e1aec35c88ad0e5e1ee406f83ab1392127c06588ed06f60ddc2694029850617c417188b50c220b2404a853b03fa0aaa009c27d076500063d48001002600a4042840f02da1e540258791033e02ec3cf8ac700fa1e2c0718797131e09bc4d487a3085a1e3c20381b9050a12fc04c81910526077c54986b281c71ea40008013005205b43ca804b0f2202ec3cf807d0f1602142eb82830272075c5358925001a0d6448340bb833e006c0e385db0a4e24bc19986210d921e0418f831d0c36053c0b083f680971ea40b6879500020214207802900261e74025879f158e01f43c580e301761e5a071c5270036103c4c7826f05f626a418f831d0f46058412483f9085a0b343c0878f0e421c3c0ca8487146e10f450440bb80021e743d4801300520214207816d0f2a012c3cf852700fa1e2c55489f9158e006c2eb820903ae1e8c0b289a914821b24365847708f61f1433888850cb229d454883b70de2020c3b0881112f60264483407d8f5205b43ca8001010a175c0148af702be1e5c3d1828303ad012e00d81531216116c235807d0d921e0418f831d0e1e053c0b08249009502163d0879d0002004c1b68a0f0f4e0d8c4c68029038e13243d485db010a05b43ca8a7d0176))))) (q (q (q (ReplayFast.packedGroup 6 0x176c31e8723113e064c446410d8002176c17c82fd0f2e019c18b8b7880cf0a0c1e884230a4a00e43c581570fc21dec3688323048a09343c882d9067900e616d867b0072245c4c88b5b0c9e16f42f988e08073149425f819b069228dc1d240058f3e1ea401287a50f3e1ea4002879500721e8400d879b0f1a02b4574800107a2176c18a87a700ce1b043c58a4b063e0c74086814f02c21e5c0c1877d040104363c8824b0f19019e00d879b0f1a02b4574879104be000429585db05f20bf418082ff0f2e019c3c580d905be24c4029856d044216640f7858680cf02b40ab87e108de1dec36886bd0d060c8c0338a22807302b4574879100361e6c3c683db08521e2c38488b9066609cc06c80390f2e26044c7820104de053c0b0831d0d66042612a86bf044e21ca01cc33b00720c440b940d985f20bf419d8796800b1e7c3d287a901b200140008431081e1e7c1e887a501b61e9c21185cd0d8212c424a85db00020dcc5b3851101fa1e5c08486c70d921cfc39a87c504ee2d7c4058659146a116c37886dd0c6a0d9441241098a2212c44de89c7063a0bec086876f146a0422086c00106e618f436f83650e4a17342ed86bf0e7e1fdc32e84f30e1e15e40d9848702ba111415d4005800210c4207879f07a21e9417c82fd05fe1e5c06d87a7084612c42e685db00020dcc28886a7000a055c3f080a708de1dbc3bd873f0da2191434189bd0646053408786dd02520d9406e81c909e5036e1b589e30a3e22941c68395001a0d2c1af40d98f52108c3d083db0bb6036417e80db0f2e22843538aa301f9036624a86c116ce03f43cb898d0d821e842ed810d01b21b1c36486cb0fee1f14348870f0c36202c4428a350906060437784cd03a503664c687a10bb600041b989bd138e0c7c17d863d0c722564392875b01b2202c51a882e81b31dbc3ba870b0fee1c1448f839b0196036413a8635067e206a086c98d0f420f6c2ed800106e612c408689bd138e0bec31e86550222116c23586f7146a15e4426411190561d7c13a8a66821b12c428883db0bb61b1c36486d10fee1f143568277155a1c3c4058a35090618ba084c5db101620ba07ec78b0f220bb413d800503560c4418c82a281b709ec4c687a107b6176c000837305f20bf418082ff0f2e2a8c002824d0d4e20cc3b7877b0e161b4434b89bd0646256448f80c701b62672002c78b04f60012079c4bf163103c62df85ed0bde038e20280bb868e0e92033c067022101fe1a68393071a01fc135803e8137170c2618a32810b0b8c061800b0516024404785c9084a131c1d1854109220514168407581e20432026c0290f2d010e51680a5126d00f6026880f156d00ce1e8803d107100be39e80a5143d00864428a350a9e28c2008c34109a50006010879500221e5c17e80010f4625744d44001800200bc4684011800200bc2f88011161a1e42008c001005e17c40e280210f2a080c0008011005e00cc02187a302ca012c17c8b41132611dc02cc27f0f15012e1f382830bae1fd42f882c9031e150411f860f098e07f430882ab0b1e2afc20f8504808717c41f3842d06ea184420289030776280c4b5848901fa23a40614033805e00843ca8001062e2344366402f80421e5400d879d00020c5c019879705fa179c137802f0f4605944d486c70d961afc3fb8671057221cc457861d152211ec021804b0f220bcc4c9878a8097080c0f182f5020e18ca021c09d010e037a017c001008600bc008842d02a6289a021c0210f2a00cc3cb801b00b21e92019c00100421e54171878b1326012c021803300020b842f88011005e0f9c17c85d7050614743fa875306de12fc293856300ea034c0d1800c80eb0a0c2eb82ab085607f4425404b808600041718011005e0f9c010842d06ea240c061828b0439010e01980210f2a0004171878b014a055c17087910be200bc008840f0f3a1e9414c86bb0d721ecc45686430f721b2c02187a31352219c06f82f905fe094406382830baa04a43d3810d040e2b12021c42d10a500ce010879500020b8c3c580a502ae0b844ab402f80421e543ce8001062e1e7c36680ad00861e34017879705fa179c137895f0d661aec35c87b30d7e1c1c3dc86cb05720adc025879105e61e2c0ab80e9051e0c6c019822704a9012e3cb84950f2a1e7c056879d0bf2080c0f282f5020e012c3d28675093a0ccc01388b907fe0d6c1ee83a708e9012e056833716120ffc2d783dd09aa154c23a402f80861e3400080210f2a0c5c366879f0c4a1e742f882e105c61e443c5802f0f4a19d450e849c805f055c056801b066e295c14c8621005e00cc35d86b90cde1e0438387b916120ffc32488c50b5616bc1ee846d0a1e13542a58a45102609244e688430c45010e01087950f3e02b43ce8011081e000401a80430f2e0bf42f3826f12be0a3c35986bb02ae053c0b086bf115a1e2c15b82b901c20bcc043879103c219a2021c2e314ae1e2a010c2af0176010c3d181650022103c3ce80010f1a038c01080750f2e0bf404288cb0d96012c3388791138222f2042c0850f1501d62f881c48043004407183e70f3a1e3401a80bb00861e8c0b28001062e1e9428a8a650f222c3c3cb82fd00ea1e2c05f813f161a241c4c885ed0c0a00840d28123119e03cc0bd824511b101d60008011008602ec07187a302ca1e343ce80350a2a) (ReplayFast.packedGroup 6 0xcfc31786870af61ef40188422804300143cf82f905fa2a643cb88d115421e8c1d6843510f21694009c61500b200460538a18800b1ea401280110f46001400080130f2a00e453e80208073004c0208005000200941a682f905fa1e5c02b878b01121e4401c878d0a521eac051840c807301043ca8005000200941a680110f4605941f9803916562b1c204405780261e5400887a900861e8a020c7950f52009426480110f46059400285db000210bc3d0847d14fa2a2c3b8878b08ce115c020878d15ba00e43bd8789110a27c4297855680830d342948aa9008206545358abb001901061a68401105200f620584bf14d500e63d480110f461e545458a7d0036059401e4013800a000401287a900221e8c00989a90d8e1fdc42a802189321e82009c001000a09ec012801300421e341a687a900221e8c17c82fd0f2e03043c8824d14e61b243e2852500721e2c23486030a8e03bc05c88da802700143d480110f46000421787a1131a11f45208005000200941a682fd0f2e01043c580bf00262aec5ad404180221e8c0028001085e1e8454587a8804b00443d18165000a0fcc3d487a5004a1e5400d80570f2201040338a7d063e057c52087a1158e263c3c58477152e1e5c21282a90111019e02087a9004a1e5402b8791000a00443d182f905fa010c3cb80890f1501063d480250f2a015c3c8800500221e8c0008317085e1e8453e8a8b00520c0417f878b0f2e04e416f80d9050629ac03b8053001a0484091800f01ea05ec0318ad312ee1dec0418a3e804b00943c8827b01361ea400887a3000a01040af89a90f161b1c05f8a5f0fee069442a84430f4101060128791013600143d480110f460be417e879701120b643c58933145a1dec3688a73048a0104033409b800a00443d187a9000210bc3d08a8b0f1602fc13d80250f220bb452f81a500ef00443d187a915161e2c18b802900ee1e5a008c011013e1e52008c011000200143d4843307e6176c04d876f0ef61fdc36886bd01fa0c7c18e822d15c1037621985c30f550046002800100220d34219809b0ef61af456e878d0a5225d43c588f10f56028e53585c31045027e0088001000a10cc1e88b5309321eac1b883eb16b6225a04dc005000200441a687a9086622142a38aef0f5500861a685290342138407989f6802300843d287a900221e5402b879100360004002843313261e2c1e8809b0f2e22240ee86b302921fdc4e984a48137022409c831114d605cc15a40218f4a1ea4008879500ae1e44000800508660be417e830105fe1e5c044878b0042219c3c680570f221e2c12f80010a560f4405287970506006c2ed831704aa018c50f877b0f1222142a385990aee186423b84a502f204dc09a805f0baa161c0fa899480431e543d28add0ef6008202bc119058500463d2842304f600943c88005000210cc04d80110f1628bc3ee83eb034900463d48005004a1e4404f80570f2e000421983f30bb60dcc0ab873b0d8e1b2436586bf0fee1cd43e2867101fa196436a8a3508e21bc436c80a3096214444fe801081471bc42bb87a70dde270c1188a3305760adc1f5800d01d609d449a409b8f5200140128791013e015c3cb800108660fcc2ed837305da1e2c0ab873b0d8e1b2436587f70e6a1f1433886590daa28d423886f10dee1b6407e809b045a273412985cd0962144431e8011020a00b405180dc813700043d485db000a0fcc21980250f22027c02b879705da1e2c39d86c70fee03f42bb86c90f8a22142a383d101c61664109821b0e9a04243d3809b138628cc2df83e90a8a0e92084c7a90e761b243e2865908e228d436a86f10db21b2c3488735000a0fcc00083730962144438d801081fb186c30f85cb0b9a173c4c684770f4e2b1c49540e38f521cec36487c50cb211c451a86d50de21b6436586910e6a00141f9800106e6143428f871b0f4e12c40084057800a00943c8809f04f61ea40008433062e0b6407e8891055e041c18f86c90f8a22141e8854700ce2124004819703e20994111803f1072015c2c98396813f000421982f905fa1e5c16c893300ce1d542df85f501c5019e51983eb163224e2020c2d90eaa21242fa856d074900963d4802516ce108a012c7a910661dec36880050bb60bf43cb8423049a207c19180410292055c3c580bf05b6048a002c7a90f3e00943d480050f3e04340338797013e1e5400d80ad023626044c7820104de053c0b0831d0d66281c084409f821a1b043c580010a4a09ec04f879113da069c17689170545027e21180670f2e043400085250fb61b1c36487f70f8a22142a3809f086203bc4f181f70f4e11dc2e6870e81df0ebc5ad8b730019027e3ed86c90f8a196422d8885032619f436387f70d7e1b043d0898d0e1e1214088809f015603bc15f863a82231f6c36387f7131a1c3c3d086c90f8a19642358a750d9619c43db86d1049a000429287cb1336210c29a87a680cf0434360878b0002019c3ca81110f1a046c3c8819f0ace22ec37f411b8bb602b40ce890b08d6292c18f831d029e2924328411180361f32033c10d0d821e2c00085250bb6019c07e82af05b60c443c681730fb61b243e288850a8e0ebc48b8130821b176c00082f905fa1e5c0338795021a1e34214878b02221e440cf825f0ace036416f88b2822302b4088816104a22102088c2ff0602)) (q (ReplayFast.packedGroup 6 0x1832012c55110661dec3ba86bd0e6e0094148405d806a28ea02cc1f90591015e18182b70462186a026ca7514b9012e2b2859e809325ec580404589620ccc26a4039814e2a3201bc461026500ce0f0865a800b1784002402b84de2432014c8370ade2112010c3dd07f5007e0d9894a802709d43b540118c9a137a002c26f142a0802000c033002600440028001069a007c3c880210f2a0bcc170878b15ee1e5a010c57105de069c430401f806600040088013093200843ca8317000200140088013003e1e8c0b283730f4200a43cb82e30f16029443382991326094412486bb0602194c397802a80430084019c317000200140088013003e1e8c24c81c50f4217c40264021862e000400280110026007c1a685630a4a13941508af0803f0d3421980dd0f560fac1f4896b09c62b045ad82b2802700843d18165000a004400f878b0066004c3ca81dd0f2e17c41418611150a0fa43b0867b08ee0be45a04013803e1e2c01080330f460014008800100261e5c01487a1085e215a009c0bf0be21a840098a8507d220743b0842f092500ce3d18165000a0bc417185910f290086002801f0f16008446840258b621352010c001002210cc00287670c4a045c406401f8f4a00142fc8157003e00843ca80a512fe1e5c0128b13004a1e9400f80210f2a1e8c0ab80a512fe1e5c008800500020dcc10182991082264c35d825104920be4180872f0096194c3d0802b8df200ca012c7a5003e00843ca87a302ae02944bf879700220014000837305c21e4414c884113261aec128824906021cbc32986f9004a00ac019c47d093e0eac1e3402b850617c41f987a1158e00cc2eb840712062c2c042402582ae029442082510492264c18086550cf20a6435d872f0c8622b4595897f002200041b9842f14ae272406f87a10c8e032c022807480431e8c0028011000200843c882ef004a03c45864025800a1e4417780110bf2000421787a112e62c4c3cb40218f46055c0838005002200040108025055e1e3412683230d921cd4015403387e61e8456385d70fe900ae157878d10fe00ac07886108057151c542858907d228cc20289c3066601b43d3402584f61e8c002801107e600041b98a9905ba0c7c3cb86c70bce00a43fb87a1158e175c4b285cd0c3a11dc0fb842501aa03fc3628a2914660d1c42888088043055c002801100020dcc21787a1131a11f44b98797055e1e3412683230d8e1b2436787f70d3e1cbc47a849f13920eac1e386fb00261ba42a385e3041614dc30c401f820e1e94002801100020c5c219801f0ece189446880990c16151c542856b07d21014481833313f20a743ca82f505321ae43dc84d5095e12c445087f4803f10cc07840138be20b74308401180021e7c0098525000a158c008878b003e0eb400d85cd131a1e543d380ef06d602d44f5401f8ac61894455834910a2289a008c0010f3e004c29280050ac6007c3d183ad0b4a006c2e6898d00221e543d3847701de0dac55c401f820e00040098525000a158c18b862507a22344455859f167a086400f82f50be2289a00fc005002600042b1862511562cf414d88d080271e7c00280010042004c00f87950036012405684950c4a0f4444f86b30d761ecc3fb87070d9600943c5813f095a128c3c8814908ee115418d878d048a14ac2ce8577006e188a012c79f003e1e540028049000218941e8889f0f661b2c35c87b90d661cfc056801300421e940ab831b00ae1e8406d87a714ae12c4122801b005600943c8856b0b3e166c286852b0aee13c40e4878c804b115401c878d0a8e14ac48d401f80421e7c0028001062e09ec012878b05e223441d685cd131a1e9c28f89e306d6229448b801e804b00843cf800102ae029c01287a3075a11942d2803311de0fea012c001000a1e7c010801307a200cc08387a5062e00943d080db0c4a128c2568839091201740408a850b36182c2f6858680730914126859f0a561e32019c5cd131a036c3d34013800200143cf802105f20bf43cb80130f2a01240568283007200cc3c5404186c20e3a01cc625008100ce01c83d10c4a1e5414185f1062e041c0ab886712ae0914295859f150a156c251803310721224226848b06e2035c02e88f880270bf43cb82f90f3e001454c8aa111a221e43d183ad0b4a004c4c6405787b6227c35d870711720cfc57980ad07621ecc36588ad000a00041b9815714ae217422e831b0196033447689bf0f2e015c346879080af01ac22a82490c8d009600285b711a20b7417782f10f2e1e443c58423014e055c1ed800106e6093418d86c70d921b2c3db86870ce20ff41d8844710ba266c10680cb0f7a18bc47681e10a9615ec33140218f3e1e94002800100421e5400d8049015a125431284310f420f6c0128993113e1acc35d87b30fee1c1c3658037063e18740a4847713410096002862500020dcc17c82fd06020bfc3cb828300721e44012878b00830b8c57d867b150900e6312868c804b055c0568b2b113e219c52b86bb04a21c1c5bd864680431e943cf800500020c5c13d8021004a1e2c17888d1075a10d42e687a70a3e0dac452891713d6007e151801f00190096002800102ae029c18f86c70d921b2c3db867101ca037c01287a3140a0eb2012c7b70fee029c1b984310b6e23443d0898d0c360b741ed89291036032c3cb83b108ba) (q (ReplayFast.packedGroup 6 0xc7e2f48730863b0c1c101431b84321f0c10984368097077c025431984ba099218ac2d710050136389870d0d7a1f140264313836a1d5a08bc26f006a144c444828f022e1aec35c81b1115a19040e880e1049e091c092875685932acc56a82c8862315440ca42f1814a2d52055c33f01562312131c2f10f21080e131879083f7080c0fd425b84b61e420d4c1a90f2104060808790800f080c003418183021e42180c7150f2107ce0f9879085ff229c3c842fd94da1e4212cc2590f210bee4a88790847f080c11f42f792661e4217ac6810f21013e027879083db07b43c84215842a1e4210bc2170f210bce2b0879080a301443c841f183e21e420d6c203035901561018054831306243c8422184421e42029c0530f2107fe10181fe843f087c3c84225844a1e42173c20305ed0986130879083a70b9c3c840eb80622692019c73f03a6091c0da80eb00650bc605c881483df07bc3c842dd88ca11f416e42ef83fa14942cf42ed83fa04b412442d38ace1e42131c26305a60cc2174c2690b310b8e1ed85db08fa1fca14fc29f0b8610bc55f81a685c30774124859f0f8607d412e411b81fe2bb4431817912f605cc09b813306da046a0ccc1990f210b7e44487cf0f610b763ff89c4824f09bc547407188fe049c24f406980e201a216dc2630f2108f6169879083f708fc0fd823d02310906174879084670d8c120841d07c2033440340eb846e08ca009c5e70572004c07540ed853e0534450815f01d90b662df85ed0bde02ec20542c58bae0b12168c40b081a0f9c11840598be60a2402c41578266055a167c0ff14f6218a166c3e7041a101a0edc1c303b508ee11d826a859317742ef86f082af0f9c2178156858b0a144b142c3838a183a160c20d145106f60a6829f025a06f20abc14502ae1fb40a1822a857f08ec43f42bb841a1ff215ac4c50a461722159c13d08a50abe3c6812180020ac43cc40ed86da0482074c0ed01d2201a151c54702f10a861f5800c853b1f0c10e81fd086d0a6e0e1829383fa0862148c1dd03fa0a2e12487c28503093c3ab401d823a007408f427f81fe137a13ec52f0afd09ee0f281e1100d09e62a887fa802b005414c427786160b22111c16f03f2088a075c0eb01da1ed210dc2070435096e12d859a82ef05bc0bb806084e7084c10d426b8172269a132c2d502ea0cc209dc1fd025a081c09d424983ba05dc0b7824883b70fa43d5419d84f622842e4409f826e027a0a0c13307ce0672064c0d31572025c0a0822a817306cc004c8510192076c00485630b7a030412a80b90f3e1e2c0ac898306921e7212fc0ad0f3d09561568794817302e455e40c9801217c40ed81c70bf20cac064425383f21f0a005c1df0431001e003800b0359076e158878c8183071430940b98be20cbc05c40098bde17b42de897b018217b42f7897b0b7e094c205800903362a72004c1db0f2a0004004879884a716fc128c0230815076e2f685ef12f616f40ed896b09b9030e08380c283b717b42f7897b0b7a076c060ca8709c5002606085ed0bde25ec2df85bd051a158c271840b12a2008c00481ac849b1124225424b889e11442e44131826203fc431419d828a067209dc21b043204ec0bb824980c2097409f859c80af179c02b406b8bce01aa024c39f0091001600d800484831744581406d8b9e01b2078c1c301e108ee31381b2846b125421a4231892a10e2116c49507ad08ae24a8490844f1254249422389561e8a10ec4a70f45086e25187a2843312b43d1417782ee1e8a0b7c16f0f45084e24487a2841b10b43d1420788621e8a102c3d50f4507f61e887a283f312343d141f589161e8a0efc3cf0f45077631587a283af18943d1417582ea1e8a0e2c6290f45070e21987a28383017c02d8716837b04cc0a281168377151c3d841b984da09bc2e485f50f2d06ce00087988013002c00480c2835702c4237890c834f10bc0ab4165869a0592082c5ed020a04dc2a24089802602220d2c6271221068e14f88a1050a172209cc30b0595040600581f102720402040c47d0101068645082aa833f0f9c09985c8833b10bc2104197814a2842026c5db0099065623780b1032a0a5c35d87b30e0e1dd454041958b5a16cc43540e389ce038a014c0290f4d064644987a6831f2cd43d3418d944a1e9a0c1c8a50f4d06062ae87a682ff217c3d3417b928e1e9a0bcc8450f4d05ce53c87a682db234c3d3416594fe1e9a0b0c9e30f4d057e4e187a682bb1d443d3415b912e1e9a0abc8350f4d054e0e187a6829f13fc3d3414d83821e9a0a2c36b0f4d04fe2c287a6826f16043d3413589f21e9a099c5d30f4d04c628d87a6825b147c3d341218a161e9a08dc5050f4d046628187a6822f141c3d341118a021e9a086c4fd0f4d042627d87a6820b13043d340ff89761e9a07ec4e706e103ce273858681df139c1b7409f8ab21652010c45b00410246048809e81c709042c340df88de2082034c0690705037618382830591036e35e820081b31f8c10040d784de0af2026ca55009903062b18ae6817f149443140b98bf22b3a057c5ff015e17f205ac419082e032c58340a382b201f204fc44d11bd026e00d826f0b6902262f382b910e603a4075877e810b06d427a408381561dca040c159166101de2f98a7080eb0f4c2ce406d88fa1072035c305057204b430e406785ae) (ReplayFast.packedGroup 6 0x9742cf827315d900f62e2896113f100ee000850d00ee1e6401d85110f4a01c4121834d055a126407e87a116a6070c040878b00aa02fc4fa803c80ab01545764071807614443d2850d00ee0d3437683cd074a0fa40388a1303fd01c61a686ed079a0e940fe823b0f5201563ca83e9069a010c3c5840b013229ac14c84bf10dd00ee03b803b00021e64026c1dd0525011e4ba8794807701dc286804d008e05142178141053e05ec247813f00c20f4c1ca803b02c206f40064047809a10f4286807700021e6403f80470f5201543d285db131a1e8423e81af0f2a04cc04085490a9e1e2c59981030f1101360ad80470f5201fc000879900ee14340ab898d0f42013416d815d0e4e1ca43fb87c505b6176c4f885770b320f341d2852d08fa01543d2807107c22ccc2a789d082bb11f43ec878b02ca0e9409b81910b320e2c1c3815d14d610320b2c347036d01c616d807108fa01543d28373082e0d9c36e82c880e311f42ed870b0fe21c9c3c1861d15ca27c42bb859907820f3424f849b00e20e940b1845708ce14b4403404d8f42263402387a90a1a01dc000879900fe01543d28373055a154423e85db0099056e02387a90a1a01dc000879900fe01543d285db06e6151c0ad8157131a1e8423e8711055a01363ca8a9b004a01342d982710bfa02d43bd86bd0029056e2a380010f32011c3d481af02671e540218132820b0b7c3cb4055869a03fc0ad813115da066c1f4879503720b3a023c07702ca00043cc850d0c4e21fc12082eb00aa06943c582e50f2a0b5c3cb807f031617142e381a313f207ec1a788890d761ae445686a3008e2a1408283a4808f02940ac843d1116182c21785471476268c0cb80470f41062e000879900ee189c43f82e50f2a0b5c03f8b1d0a1a189c43f824105d601540c581870f41062e14f819e80ab21fc2f685ef0c0e214405d82d9079a0efc45b80550b3d061e313887f05d61e2c172879505ae1e5c120850d034a061c2e183e9150a0e9409b810502ba07ea0c3c6b90f721a8c35d88ad0f4a06342e483a5095e10f4305854712421354199889b0132056451d8197008f073c066804680ff22842dc80010f3201dc28685110f4a218c2b18aed0f5216e44318547038e061c03f85d701f9061e0ed842f0f420ab43ca8081026722143c5877b02071d14592407b85e606a203bc2490486176c000850d038e1e645a780ff031609fc0bc833306b206bc3ca813300ee15dc09b897b07d201ec0dc89f901661e5c0818199001a07d43d08af513e1040e3ca879d038e001c08583610036222435986bb0f661afc3fb86b10eea015c5558a75006a256c1bf407b969e228203bc133114205e41a9835904fe03fc088811906da061c1f3800d035a27e406982db033e166403b822d00f6016c0fa897b0456150c0fb83010806074c08141f581a60f9c125824d012e100c0fb413382f20d6413f80ff03ba03442cb821b05b60db40d68133030e0462068c1dd02f20d6407f813f026e05dc4bd83e905c2081403081f5043a0834201836d114227e408580d10496025a10dc8a1022106be00081ae83370fa40cd81ff9632102a0c5cb4f1142092457683e905a62d3c07f80010f32090c0c585c90bea1e5c10d82ad0bb61e5413788c103fd086e3cb854709b6102c04c821b04a5062e1248b4f01fe14340e385c104ce13840c5825113ba2d6a128c3e904a206b2133c24906b227e2023c2110416011c13d42538dea1e52124c79d0a2a1e92121c0010f321ea4119c62704d5086e0cd8b1883ff1f940b641df87a60ba20ebc1dd0096077c12e824904a506de02983be81670a0c561404583ba06ca009c1d7002617bc13581b3113201143d287950f3e02cc3ce812b055d02ce022879f002617bc0eb81b311321e540ff879712be1aec38386b30bce097c13587a5087a07f405982ed0962026c1ed81b70f4102ce1b9870b04de006c10c87c3040e11dc3d083db103621dc06583b101660c7c31741ff83ae004c0d982d712a907a60ff8242836f084c10d40f1814e02943c940458366004c2f782c305ae075c427878b03d2151c44c82fb04d61e943ca8797014a080435c87b901e21e740e1829b1116011417640f1814a080435c87b90c821aec4568ac502421e3401a805d1346145456881d5029626dc12381b68027004c0d940e9860a188a009c1d70026143454280e904ce167c0ef885103d103a654280130a1a075c3c680e90f4a14543ce81fd0b3e0ca406040e983ae09aa055c30501d1004e0eb80130ab62762009ca85074a075c13587a501820b943ca82d70f2e09bc17d8abd0f160e9c05282970d661aec35c86bf115a1c1c3dc860901e21e7c055844700261ba418183050caa268c15740f181820b5c3cb81d7157a1e2c17282fb074e07a4078879d0f2a0294137823302aa1faa119c1d704d61e943ca826f014a0a5c35c87b90c121aec35886b30fee1c2c35f801b0bce03a418183050c9608cc15787a1006a083426842338bce03a4181863d125a08cc3ad857f0c3103a615b82b903c203a218cc1dd063101e62e284dd06ae004202ac07900a90cae2d784cb07f90c8e3c582a10f1d0c860e9878a83db06fc0f6893c8527070c176829284ef05d43c5426183ba05dc10141e9838a182a06bc1e901ad087e11e89ad03e20a2403b827704c2087a0d3c3e7034d)))) (q (q (ReplayFast.packedGroup 6 0x12201bc00f022e04b42f7862700320474305854704662c6c17280e300261e943d0878d1142044425785c5008e1ae40c3896c8033123c0bf401782860aca007c627022e04dc00783cd0b1604bc1d2400f826e2c6c17280e3022e04b400981290ad2181c00c8121006e10bc0078017007e22840c182a1081602ec4fc80950b92042419282aa807f10bc20180c307220e94541803f00b6089a00bc34f074a0e4400b889a801f045c00c8013025a2c6c07182e5026e04a42b48607024200dc21785470466090416b8361074a043409a838907d2226c2e4809904da024c061800f023201260ac829914761acc35c87a50f2e1e843c680310d7e1c2c35187b9011201b401d83030f7900de1d2881d11160fa41a780c31506023c04981a7044e016c4a9803f072a04340a782aa80330ac458d82e5025215a42a3813f026e15dc11980e305ae045c0968013074a10f4091806305ca038c12082d700261e943cf87970f2a1e3402380b1009209bc00d808d02b21acc35d87af11fe072438380370031048e0918145023d048e0938061046a0fb42478122825f17bc30541298c4e045c0968b1b0652167a08ec7a116360b9407182d7002604743cf4127871a0d7c1ca412390fa05fa08fc79f0f4204763cb81270f29045e08b81198c4e1e54172887e822f1e7415f80e3002604563f482ae80eb04b403a4095812a1b140a18226822703e410a82c6820f1eec26b410386c60e02080c04f01f103f601a89cf117903ee08382e681f3047c3c540f5823a1e2a079c16b0f15013e027878a80a301443c540bd817a1e2a076c1710f1503a616a878a81c70bac3c540b7816e1e2a029c0530f15037e07d878a81b304543c540d581ea1e2a056c1130f1502ae07c878a813f0a1c0fa407f83ba0a2a03dc199043d01de05880de80e306640f6405f8512040202ecb1f013d015625e807a8097175c06a81f9084901262d785b105d62b343c5403384de006c00980a502b225d435986bb0d721afc00f86430c821ee413587a50a2212c430485090aa603ac01985470f7e182c22c85d90156201a01ec1db03860d3429286ed074a01242e1889c807712d40f18275136e06140e5820a805319ec3c5401d82461e2a008c1dd027500160028009835e1e52002c0090f4a144401d879f00021e64124825f00220774176801302761ea43d083db003a1e5c00284cb00e100760ee83070406154418882990f161ae413283190d46091403981c0802300043cc803b0f3e097c52687a916421e2c14c86bb0e0e00ec3cf89c500221e8200cc7f70bce006400e8807129e03a200ec24703c20c0c11c40198a9614e2008c03b0f3e00243d2825f003600043cc840f149a1ea431383150f2e179c13782950d661aec45686430e0e253419587df16421e2c232819702b2059c072810f13c224740e6812903ce2bfa004c00900021e645a7803b0a1a00443d480b90c4e00a40c740118a1a00ec0048b4f00021e6415687950f3e02b444f86bb0e0e0044237819500320ffa008c50d007600245a780010f3200742ed82ad0f2a1e7c3ce80ad01fe015417e805d006a227c35d88ad01c2049438380210f661dd435c86410d661afc0a48a4d11421e2c16a879704de045c1b6840f0022205c2a38aed127e0af4300831b06060794235858b100e0464127874e803b00ec00480010f322d3c2868b1b0f52228407f879f0f3a0ab43ca8035015a007402a8a4d113e1aec35c88ad0c82038402580c7007a27e415280790b1a046202aca4d0089012e45083310096248c153820502e60c6c1d2403d848a0c9c0e881b10341007601a8149117a19bc06f878b0d6a05d2008c0ff03ae004200cc3330545002602f850d003a015445080010f3203fc1b984c90076145c3a587490dae1b4c36d8367001204440c1810b0b16003400c88a8801303fc1a487a10f3e00f4004844900ee158c3d4812f03ba0bb40fe87c280ef09fc0bc89f3070e057c170823b0aee0b8c3d4403d95da0e9413f8179026e03b44f9400991421e7c07f80b30f2e002400987a9007a170403b403d8f3e0f6c45080ff06e613242e4819d13f21e54007825f005611ac1a180708013228407f80090b9200f42b18b4c80bf143400e80550f42228401d879f00021e6407f837309920a1c02f83610a2e1d2436d807f07e21724004807680ff03fc1a48aed074a05e409b83870b320cb404f4009918e1fc43c1870d0f8a176400487a905c6118c42a823704fa17ea03bc0ff069207740fe809f074a093414540718f3e097c06c881a80bf0a1c286801d00aa1e84450803b0f3e00043cc850d01fe04442bb837309920d240c88517074a1d241f8824d0da617241b380090f520b8c1484055914203fc0a2817b0306015400689f907de2ae42e4824d0a7a238202ac0ff02f605141a8817909c2162c00c401d835e090c3ca803b0f3e00043cc85cd0a1a097c02a80fd0f420f6c02f81dd003a1e5c137895f000a06ac35984e90f161c2c20b817508ee0a7202fc5db0b9a118c23e8a43142e1c042758a60803b071c0fe805f04ba09a40b7889f0d761c1c01c881b0f160ccc16a80f50722007401f405f83fa0774177859d0a8e156407980e300be065418c878a80ab1e5402a87970bb60c1c526820703ba07f4111831904ba1e2c2cf846f0a8e24dc30040559292081c0ee81fd0446) (q (ReplayFast.packedGroup 6 0x8c00d832104ee00443cb895f0d661fdc003401184ee0c8400482f70e220e9402980f90076004400e40238f2a008c3d44029860e03a404940278f521e54000812d0f3e02b444f87b30eea009c4fc828300ea1e5c0dd805a804f1ea401381b3025a228405681dd03fa022402e83a5049a01fa013c7950047000400aca4d0f3d0046112802301560312004c283060e03a40144007814e077416d803f0662249c2cb400583ba07f416d803f0b3d0006000800f0365000600487a90002228405680050a8e22143bd86bd11121e5c00a809a800b0abc05a879d006a02d43ce82af000a071c14688a1015a029c051805b000e0ccc013800d012a05341b0836d01720e041f381b911c900063d480090366004445080ad0002151c38880150209000615780b50f3a00d400281b30002006c05680a700b60ccc02180370f2e09bc44486b30d761ae435f87f70d62190445780571562095c0ec409f850e0f9c04f80c880bf017c05e82d0813f003405b809f05a1000e119800280ab0154001403d807a000a068c2c5000501e603c800280f701ec001407180e2000a060c263000502fe17780028177066400140b98236000a05ac131000502ce05c800280bb017400140b1817e000a056c0ff0005029e58f8002814705b4001409b95da000a04ac10b000502465b48002811f0824001408d83e6000a045c2ff000502261a4800280fb1494001407586a2000a039c353000501be26c800280bf0d64001405b89ba000a028c4e30005013625f8002809312f4001403f85a6000a018c563000500961a68002802b0fa40594011800600f40ee8b1f05a60b6c0688596800700540d9800305f61ea2001c1b3055a1e5400180430021000e0d98003002a0c8458d40038f52012415680030f2a2b7c3cb804d0091000e3d282af055a1e5401f85110ff6005415687950022119c22b87a5055e00fc28885cd0962176c2a38549000600dc3cb40038de2295435c86410d761cbc35987f70d7e0e7434e8637004a004400a88af04de015c04d880700060f94018847d00de076201fc049007e0ab43ca8adf0f2e013600a82ad002201342a381330e21013600a8037860e00dc190801d05b600cc0f882c701b20882024c0250f3d00fe3d282af055a1e5402487fb0022119c22b87a50a9201343788a5508fa125c01f86dd0d761e741b486b113710126008846708ae0abc2ed801504920ab43ca801b007e0134024852d03022ccc57a8796809b006c008846708ae176c3d285490de22ccc3be8a54809300943cf8249002200540998711074a02ec02983be807f00943cf801108ee11f40a087a0806f0c8407980ed04b20c2c03081ef01220882001c0030116035a012c0250f5200043cc801505f500960d98255149a0046012879f00021e6401b8307002209dc00a832100760774198403b864200fc12c4037855e00043cc801104ee005419087a5035e1e54095879d03ba0b6c0fe83310f860224491401d803a03d402980510156037c1d280370019004601d846f00021e6400a8011047a029c18381af0f2a077414c826104061aec0f781490c86016a01dc0010f320054008823d0f5207142f8803b060e03740bb8331042e0302008c7a50f2e0abc020846f035e1e540588b1d0fa21acc35d86b90a8e15242a7812b0e0e1ee401c879d00021e640ee87a5002a1e8416d801103fa12c4288859b16be026c2bb83dd0119010600987a8807717c417a4025836600ec012801500760ab43ca82af0f4a029414c86b90f721acc39f81dd05b607f400d81c3038e013414d84b10a2225c426985470666166c2068577121e0104277403b84aa005401d832104ee077416d8331060e011e491820501121f0a01dc2af04920c5c3ce80a5006a0a6435c864103b2075411480a505321aec4568015134601f4070812504ad00de2f9805e806702dc047402f94162c5c514402583ba09dc14d401580021e6415680250bb61e942a88795002a00043cc82af005e010c02386b90f6619043dc87750c02206422f84710f3e01343ce8249006a26dc30481d515a21bc412380f6805f1e9401789ee804b1ea43ca801500021e6458d8627001e0b5c3cb8033055d005601b8795012a0abc3d2855110661dec35e86a5149e295454d802504f2222434d8271002a14543168399076a0844107824703d500de3ca8095055e02b40008799149a077413b83f30f4a154405186b30d761ae438386a30f7200ec3cb830701d201d401b824500e500ee38580010f3207741f987a5003609bc01d804906e6004412f87a1053a206c1ed8477067e02d2056c795055e02541f987a513de1cf435e80a384be0a6204ac0010f322c8c3d4409386620b2c06a825c812302b4163408f817a0032046c9790de1005e079801680e701cc1634089809e0404048801c80eb09dc074833080db09dc190833080b7043c07382c680931e943ce8249066e041a01fc0d5022500de06a827712cd006609c80d500c1005e0768060801f189c08b812d001e219400b8a8513b5005e0078b1b04820b5c08b86270746005c12e807500c2054c0af830d03d1005e2f78b1b05ca038c16b80130032050c09e80170d8a0fb408f401980320fa41f6811c803317bc1198b1b01c6090416b81170c4e006408e860b0a8e048401b8361112a026400981190f2e1e3413780a3005a) (ReplayFast.packedGroup 5 0xf64199817d06fa0f0c3da400987ce0abc2ed879d006a005c04c8009002a034200bc001053228ec35c87b302c60544320877503aa02bc0da863c802b00043ce80350b9a0b4404883330f2e09bc4448adf0d661aec3d9845708ce1afc3fb86b10eea015c0358ab114ea201a007c283011d003600081210f2a00143d4879d055e157c00682f10cde2882006c2af000a1e7401a803f05b600dc1908797001a08c43d0800f0027017c191400f8002013405d808b011a01441d28333103a040c04c80db0dd500361908005001a00260198008801b175c1f3803f05b60134142807b017603440468071044a17dc00b804f08a20934491806110fa051a004c0010bae0f9c077805f05a2003403989f9013e034c55c800f089a025a003c03f006d001600380130009001e1568009003200543d08795000e1e7a00cc009081e1e54157879f04be0054000846502b2001431380310182019c14c87971042028451d86b30d7619bc016801f0c86065c4f08886802b00140718b1b00090026012800500fa02cc3138031034a016c097800e800b1ea415685db002a0024002879503ba1e7c07881fd05321aec3d987070eea00e440c87a10a8e081c111825d017d005601e80098f52002400280810f4100263d482ad001200543ca4009800a23cc04c8b510f29001615680230f5200143ca82af003609dc01e804503fa1e7c12f889f0d661aec35c87070c8200243cb826f0bc2000438582190f86081c23b80210f4228ac43b83db01961f7c1d888eb09d213b44a1400980fa002414180190052009c1d24011860e0042002c07d0009008e156802300771ea45268794804f16f40444019860e0a0c07480590be60c2429d80dd003208fc0ef40238f3e0ab43d487950046013401d80270f2d00ee44487b30eea17842fe85470161009e011804d0012009c04483a4804f0124141830701d214ec05840238066009420585c307d2026c058400f80920e92003c15905b900060d982ad0366003c0d980230f2a1ea40138007062e0abc3ce80010f3e097c01a8983113e1acc35d86b90d7e22b438386410d4603f40708021018e029c2ed8053003a010c0e882f9060e00ec3cb855504de26ea029c89f0d761c1c2378195007202840c9866b019d010e1578001003a07440d881a1007627e42a380788077082c108822f00ca1d5a00ec2470501001e0d982af004e1e7401a80010f3e1e5412f831700461ea42ed800705f20c1c491879700c609bc4af828f0d661aec35f88ad0e0e0adc15c80fd01c20084043801d08de06ac01c80830cd2079c48e401d8cee05a2003c0010f3e1e543d484290f52176c000879f0f2a))) (q (ReplayFast.packedGroup 4 0x17e4002879d055e00d45a7800b0f420d8c14c8a3b0d761ae40a581550d621904081838303aa0ea40da864a801b00041b180a503ba00d400d803f05b60c743cb826f04020a3c35986bb0296055439f86b102060e0c1e083a90b36192c2bb808480170004001800501de175c10683e70f8e0aec005804b0426034c12e83a5001a003c07d82a90661003602a80c30599001e00080050f3a0abc01a8795169e000c18b80070f3e097c0068a3b113e1aec35c88ad0c8203f400e81d8801b000c0ee803f05b60c840068011061a0c3c4918205009e096c110853f0311001e00080050f3a0abc01a8b4f062e004c3d08363000e005451d82990d761ae445686b10c82038403481d5019a0c4a00ac00106c609dc0ee8035013200543cb88890d661aec35c801f0d6219045828103070603ac37e83a90791005614180910051001e13b81dd0642003400380468027000413b81dd000a03bc2eb820d07ce0b0416687c7005e0864005804b0066084c102806104ba06fc1d2809b056a160c0378596801b0b6c036400982aa26d2001c0030076002400287950f3a0abc58d87e901c500263cf80050f2a003400481150f39002600081210b9a00143d4879d055e176c01a855f002e026404e80a9001208c43d0836308fa1d0c47e857900020d8c20382d10026) (q (ReplayFast.packedGroup 2 0x4002879d055e00d43ca8b4f0006001c052800b0f3e01dc33780fd01c2002414c80530d761c1c0104009800200d405280770cde03940a4800901c203f43a0846f0142077400d831d001a1e5c334802b0afa06d4361400b8f2a001c05280050f3a0abc01a800b029228ea005c0010f2a001c052800303ba) (ReplayFast.packedGroup 0 0x6cc15680030082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h18 h27 h30 h44 h56 h58 h60 h63 h64 h92 h110 h120 h122 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u91 := (R (R (R Z4047 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1075 u69 69),Z2145,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u71 Z368 71),(R u121 Z1271 121),(R u63 Z2392 63),Z3456⟩,⟨(R Z647 u69 69),(R u63 Z1563 63),Z2641,Z3707⟩,⟨(R u1 Z825 1),(R Z1842 u44 44),(R u120 Z2833 120),Z3882⟩⟩,⟨⟨(R u65 Z68 65),Z1126,Z2217,(R (R u63 Z3236 63) u64 64)⟩,⟨Z450,Z1331,(R (R Z2461 u44 44) u64 64),Z3530⟩,⟨(R Z703 u110 110),(R (R Z1631 u28 28) u64 64),(R u120 Z2680 120),Z3754⟩,⟨Z905,(R u101 Z1892 101),(R u57 Z2919 57),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨Z247,(R u71 Z1175 71),(R u37 Z2281 37),Z3335⟩,⟨Z486,Z1487,(R u121 Z2525 121),Z3591⟩,⟨(R u71 Z746 71),(R Z1734 u33 33),(R u101 Z2745 101),Z3786⟩,⟨(R u91 Z958 91),Z2011,(R u121 Z2941 121),(R u91 Z958 91)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1222,Z2340,Z3397⟩,⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z1535,(R Z2591 u122 122),Z3652⟩,⟨(R u12 Z775 12),Z1765,Z2786,Z3835⟩,⟨Z1025,(R u57 Z2076 57),(R u57 Z3112 57),Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1097 u18 18) u30 30),(R Z2167 u122 122),Z3199⟩,⟨(R u1 Z401 1),(R u121 Z1279 121),Z2409,Z3501⟩,⟨Z659,Z1581,Z2645,Z3715⟩,⟨(R u65 Z843 65),Z1846,(R u120 Z2887 120),Z3886⟩⟩,⟨⟨Z87,(R u7 Z1135 7),Z2221,Z3306⟩,⟨(R u12 Z454 12),(R u92 (R u91 Z1373 91) 92),(R Z2485 u110 110),Z3538⟩,⟨(R u7 Z716 7),(R u92 Z1643 92),Z2689,Z3759⟩,⟨Z909,(R u37 Z1906 37),(R u57 Z2923 57),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R Z269 u5 5),Z1184,(R u101 Z2313 101),Z3352⟩,⟨(R u12 Z494 12),Z1495,Z2541,Z3615⟩,⟨Z758,Z1750,Z2758,Z3793⟩,⟨Z976,(R (R Z2035 u39 39) u56 56),(R (R u121 Z2945 121) u122 122),Z976⟩⟩,⟨⟨(R u7 Z339 7),(R u120 Z1228 120),Z2345,Z3427⟩,⟨Z602,Z1541,Z2597,Z3658⟩,⟨Z782,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 Z2793 120),Z3861⟩,⟨(R Z1046 u5 5),(R u121 Z2096 121),(R u57 Z3123 57),(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1102 u18 18) u30 30),Z2183,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u65 Z418 65),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R (R Z2432 u103 103) u127 127),Z3510⟩,⟨(R Z678 u30 30),(R u91 Z1590 91),Z2651,Z3722⟩,⟨Z859,Z1867,(R u120 Z2900 120),(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨(R u12 Z158 12),(R u7 Z1145 7),Z2254,Z3319⟩,⟨Z459,(R u92 (R u91 Z1425 91) 92),(R u57 Z2490 57),Z3557⟩,⟨(R u7 Z723 7),Z1656,(R u37 Z2706 37),Z3763⟩,⟨Z917,(R u37 Z1910 37),(R u57 Z2927 57),Z917⟩⟩,⟨⟨Z290,Z1196,(R u101 Z2322 101),Z3375⟩,⟨(R u91 Z531 91),Z1499,(R (R Z2563 u18 18) u58 58),Z3619⟩,⟨(R u12 Z765 12),Z1754,Z2771,Z3816⟩,⟨(R (R Z991 u18 18) u28 28),(R u120 Z2054 120),(R u57 Z3013 57),(R (R Z991 u18 18) u28 28)⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1244 57),Z2349,Z3434⟩,⟨(R Z625 u5 5),Z1545,Z2616,Z3665⟩,⟨Z798,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2797,Z3874⟩,⟨Z1054,(R u121 Z2109 121),(R u121 Z3138 121),Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1113,(R Z2193 u44 44),(R (R u63 Z3232 63) u64 64)⟩,⟨Z440,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),Z2450,Z3519⟩,⟨Z699,Z1614,(R u120 Z2674 120),Z3745⟩,⟨Z897,(R u37 Z1876 37),(R u120 Z2908 120),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z179,Z1151,(R (R Z2274 u76 76) u124 124),Z3325⟩,⟨Z476,(R Z1470 u30 30),(R u57 Z2503 57),Z3568⟩,⟨(R u71 Z739 71),Z1727,Z2722,Z3780⟩,⟨(R u91 Z945 91),(R u101 Z1932 101),(R u121 Z2936 121),(R u91 Z945 91)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1210,Z2333,Z3386⟩,⟨(R u12 Z547 12),Z1531,Z2583,Z3635⟩,⟨(R u12 Z771 12),Z1758,(R u120 Z2780 120),Z3824⟩,⟨(R (R Z996 u18 18) u28 28),Z2064,Z3105,(R (R Z996 u18 18) u28 28)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1256 u27 27),Z2383,Z3443⟩,⟨Z631,Z1553,Z2632,Z3689⟩,⟨(R Z805 u76 76),Z1834,(R u63 Z2817 63),Z3878⟩,⟨Z1067,(R (R Z2138 u44 44) u58 58),Z3158,Z1067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1076,Z2158,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z386,(R u121 (R u91 Z1274 91) 121),(R u63 Z2394 63),Z3458⟩,⟨(R Z649 u69 69),(R u63 Z1568 63),Z2642,Z3708⟩,⟨(R u1 Z828 1),(R Z1843 u44 44),(R u120 Z2836 120),Z3883⟩⟩,⟨⟨(R u65 Z69 65),Z1127,Z2218,(R u63 Z3237 63)⟩,⟨(R u12 Z451 12),(R Z1339 u122 122),(R Z2482 u110 110),Z3531⟩,⟨(R Z704 u110 110),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2683,Z3756⟩,⟨Z906,(R u101 Z1901 101),(R u57 Z2920 57),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨Z261,Z1177,(R u37 Z2285 37),Z3337⟩,⟨(R Z487 u76 76),Z1489,(R u121 Z2529 121),Z3593⟩,⟨(R u71 Z749 71),(R Z1735 u33 33),(R u101 Z2746 101),Z3787⟩,⟨(R u91 Z961 91),Z2022,(R u121 Z2942 121),(R u91 Z961 91)⟩⟩,⟨⟨Z334,(R u120 Z1223 120),Z2341,Z3408⟩,⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z1536,(R Z2592 u122 122),Z3653⟩,⟨(R u12 Z776 12),Z1773,(R u120 Z2790 120),Z3837⟩,⟨Z1028,(R u57 Z2080 57),(R u63 (R u57 Z3116 57) 63),Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1098 u18 18) u30 30),(R (R Z2168 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩,⟨(R u1 Z405 1),(R u121 Z1280 121),Z2412,Z3505⟩,⟨Z670,Z1582,Z2646,Z3716⟩,⟨(R u65 Z845 65),Z1849,(R u120 Z2888 120),(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨Z141,(R u7 Z1137 7),Z2222,(R u120 Z3310 120)⟩,⟨(R u12 Z455 12),(R u91 Z1393 91),Z2486,Z3545⟩,⟨(R u7 Z719 7),(R u92 Z1644 92),(R u120 Z2692 120),Z3760⟩,⟨Z910,(R u37 Z1907 37),(R u57 Z2924 57),Z910⟩⟩,⟨⟨(R Z270 u5 5),Z1187,(R u101 Z2316 101),Z3359⟩,⟨(R u12 Z497 12),Z1496,Z2544,Z3616⟩,⟨(R u12 Z759 12),Z1751,Z2760,Z3794⟩,⟨Z977,Z2048,Z2999,Z977⟩⟩,⟨⟨(R u7 Z340 7),Z1229,Z2346,Z3430⟩,⟨Z605,Z1542,Z2600,Z3660⟩,⟨Z787,Z1799,(R u120 Z2794 120),Z3866⟩,⟨(R Z1049 u5 5),(R u121 Z2100 121),(R u57 Z3124 57),(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1104,Z2185,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u65 Z421 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2433 u103 103) u127 127),Z3512⟩,⟨Z680,(R u91 Z1591 91),Z2657,Z3724⟩,⟨Z891,Z1868,(R u120 Z2903 120),Z4025⟩⟩,⟨⟨(R u12 Z159 12),(R u7 Z1146 7),Z2260,Z3321⟩,⟨Z460,(R (R u92 (R Z1446 u76 76) 92) u124 124),(R u57 Z2493 57),Z3563⟩,⟨(R u7 Z725 7),Z1712,(R u37 Z2710 37),Z3764⟩,⟨Z921,(R u37 Z1911 37),(R u57 Z2928 57),Z921⟩⟩,⟨⟨Z293,Z1199,(R Z2325 u110 110),Z3382⟩,⟨(R u91 Z535 91),Z1528,(R (R Z2565 u18 18) u58 58),Z3620⟩,⟨Z768,Z1755,Z2772,Z3818⟩,⟨(R (R Z992 u18 18) u28 28),(R u120 Z2056 120),(R u121 Z3039 121),(R (R Z992 u18 18) u28 28)⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1245 57),Z2351,Z3437⟩,⟨Z626,Z1546,Z2618,Z3666⟩,⟨Z799,Z1818,Z2798,Z3875⟩,⟨Z1056,Z2117,(R u121 Z3149 121),Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1116,(R Z2194 u44 44),(R (R u63 Z3233 63) u64 64)⟩,⟨(R u12 Z441 12),(R u92 Z1325 92),(R (R Z2456 u44 44) u64 64),Z3521⟩,⟨(R Z700 u110 110),(R (R Z1627 u28 28) u30 30),Z2676,Z3746⟩,⟨Z899,(R u37 Z1885 37),(R u120 Z2909 120),Z4106⟩⟩,⟨⟨Z180,(R u71 Z1163 71),(R (R Z2275 u76 76) u124 124),Z3327⟩,⟨Z483,(R Z1471 u30 30),(R u121 Z2516 121),Z3569⟩,⟨(R u71 Z740 71),Z1728,(R u101 Z2736 101),Z3782⟩,⟨Z947,(R u101 Z1937 101),(R u121 Z2937 121),Z947⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z1212 120),Z2335,Z3388⟩,⟨(R u12 Z551 12),Z1532,Z2586,Z3642⟩,⟨Z772,(R Z1760 u97 97),(R u120 Z2781 120),Z3825⟩,⟨(R u92 Z1011 92),(R u57 Z2067 57),(R u63 (R u57 Z3106 57) 63),(R u92 Z1011 92)⟩⟩,⟨⟨(R u71 Z364 71),(R u121 (R u91 Z1265 91) 121),(R u63 Z2385 63),Z3445⟩,⟨Z635,Z1556,Z2633,Z3690⟩,⟨(R Z809 u76 76),Z1837,(R u63 Z2821 63),Z3879⟩,⟨(R Z1070 u69 69),(R (R Z2140 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),(R Z1070 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1080,(R (R Z2164 u110 110) u122 122),Z3186⟩,⟨(R u1 Z389 1),(R u121 (R u91 Z1276 91) 121),(R u63 Z2401 63),Z3469⟩,⟨(R Z651 u69 69),(R u63 Z1569 63),Z2643,Z3710⟩,⟨(R Z833 u18 18),(R Z1844 u44 44),(R u120 Z2839 120),Z3884⟩⟩,⟨⟨(R u65 Z70 65),Z1128,Z2219,(R u120 Z3304 120)⟩,⟨(R u12 Z452 12),(R u92 (R u91 Z1369 91) 92),(R Z2483 u110 110),Z3534⟩,⟨(R u7 Z710 7),(R u92 Z1633 92),(R u120 Z2685 120),Z3757⟩,⟨Z907,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2921 57),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨Z264,Z1182,(R u37 Z2291 37),Z3339⟩,⟨(R Z490 u76 76),Z1493,(R u121 Z2532 121),Z3613⟩,⟨(R u71 Z751 71),(R Z1737 u33 33),Z2748,Z3789⟩,⟨(R Z966 u67 67),Z2029,(R u121 Z2943 121),(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z336 7),(R u120 Z1224 120),Z2342,Z3424⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z1539,(R Z2593 u122 122),Z3654⟩,⟨(R u12 Z777 12),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u120 Z2791 120),Z3841⟩,⟨Z1032,(R Z2086 u33 33),(R u63 (R u57 Z3117 57) 63),Z1032⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1099 u18 18),(R (R Z2169 u110 110) u122 122),(R Z3206 u122 122)⟩,⟨Z410,Z1288,Z2415,Z3508⟩,⟨(R Z673 u30 30),(R u91 Z1584 91),Z2647,Z3718⟩,⟨(R u65 Z849 65),Z1865,(R u120 Z2889 120),(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨(R u12 Z155 12),(R u7 Z1139 7),Z2250,Z3317⟩,⟨(R u12 Z456 12),(R u92 (R u91 Z1421 91) 92),(R Z2487 u110 110),Z3550⟩,⟨(R u7 Z720 7),(R u92 Z1650 92),Z2700,Z3761⟩,⟨Z911,(R u37 Z1908 37),(R u57 Z2925 57),Z911⟩⟩,⟨⟨(R Z272 u5 5),Z1193,(R u101 Z2317 101),Z3372⟩,⟨(R u12 Z500 12),Z1497,Z2553,Z3617⟩,⟨Z761,Z1752,Z2762,Z3801⟩,⟨Z980,(R u120 Z2049 120),(R u63 (R u57 Z3010 57) 63),Z980⟩⟩,⟨⟨(R u7 Z341 7),Z1235,Z2347,Z3432⟩,⟨Z609,Z1543,Z2610,Z3661⟩,⟨Z788,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2795 120),Z3868⟩,⟨Z1050,(R u121 Z2102 121),(R u121 Z3136 121),Z1050⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1105,Z2188,(R u63 Z3230 63)⟩,⟨(R u65 Z424 65),(R (R (R Z1312 u18 18) u28 28) u58 58),Z2435,Z3514⟩,⟨Z683,(R Z1603 u127 127),Z2663,Z3733⟩,⟨Z894,Z1869,(R u120 Z2906 120),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u12 Z161 12),(R u7 Z1148 7),(R (R Z2272 u76 76) u124 124),Z3322⟩,⟨Z472,Z1447,(R u57 Z2497 57),Z3564⟩,⟨(R u71 Z733 71),Z1724,(R u37 Z2712 37),Z3776⟩,⟨Z924,(R u37 Z1912 37),(R (R u57 Z2929 57) u58 58),Z924⟩⟩,⟨⟨(R Z294 u69 69),(R Z1205 u56 56),Z2330,Z3384⟩,⟨(R u91 Z538 91),Z1529,(R (R Z2566 u18 18) u58 58),Z3632⟩,⟨(R u12 Z769 12),Z1756,Z2773,Z3820⟩,⟨(R (R Z994 u18 18) u28 28),(R u120 Z2057 120),(R u121 (R u91 Z3040 91) 121),(R (R Z994 u18 18) u28 28)⟩⟩,⟨⟨Z360,(R u57 Z1253 57),Z2353,Z3439⟩,⟨Z628,Z1547,Z2619,Z3668⟩,⟨Z800,Z1819,Z2799,Z3876⟩,⟨Z1058,Z2126,(R u121 Z3150 121),Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1123,(R Z2195 u44 44),(R (R u63 Z3234 63) u64 64)⟩,⟨(R u12 Z443 12),(R u92 Z1326 92),(R (R Z2458 u44 44) u64 64),Z3524⟩,⟨(R Z701 u110 110),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2677,Z3752⟩,⟨Z902,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2910 120),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨Z186,(R u71 Z1167 71),Z2276,Z3328⟩,⟨Z484,(R Z1472 u30 30),(R u121 Z2519 121),Z3570⟩,⟨(R u71 Z742 71),Z1729,(R u101 Z2740 101),Z3783⟩,⟨(R u91 Z952 91),(R u101 Z1938 101),(R u121 Z2939 121),(R u91 Z952 91)⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1217 120),Z2336,Z3390⟩,⟨(R (R u12 Z567 12) u28 28),Z1533,(R Z2588 u122 122),Z3645⟩,⟨Z773,(R Z1761 u97 97),(R u120 Z2783 120),Z3830⟩,⟨Z1019,(R u57 Z2070 57),(R u57 Z3110 57),Z1019⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1268 121),(R u63 Z2388 63),Z3449⟩,⟨Z644,(R u63 Z1557 63),Z2637,Z3696⟩,⟨Z811,(R Z1839 u44 44),(R u63 Z2824 63),Z3880⟩,⟨(R Z1072 u69 69),(R (R Z2141 u44 44) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1092,(R (R Z2166 u110 110) u122 122),Z3193⟩,⟨(R u1 Z398 1),(R u121 (R u91 Z1277 91) 121),(R Z2404 u39 39),Z3477⟩,⟨Z652,(R u91 Z1580 91),Z2644,Z3713⟩,⟨(R u65 Z840 65),Z1845,(R (R Z2858 u103 103) u127 127),Z3885⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1132 7),Z2220,(R u120 Z3305 120)⟩,⟨(R u12 Z453 12),(R u92 (R u91 Z1372 91) 92),(R Z2484 u110 110),Z3536⟩,⟨(R u7 Z713 7),(R u92 Z1637 92),(R u120 Z2686 120),Z3758⟩,⟨Z908,Z1905,(R u57 Z2922 57),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨Z267,Z1183,Z2299,Z3351⟩,⟨Z493,Z1494,(R Z2537 u97 97),Z3614⟩,⟨Z754,Z1749,Z2753,Z3791⟩,⟨Z970,(R (R Z2034 u39 39) u56 56),(R u121 Z2944 121),Z970⟩⟩,⟨⟨(R u7 Z337 7),(R u120 Z1226 120),Z2343,Z3425⟩,⟨Z599,Z1540,Z2594,Z3656⟩,⟨Z778,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2792 120),Z3854⟩,⟨Z1034,(R u121 Z2093 121),(R u63 (R u57 Z3118 57) 63),Z1034⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1101 u18 18) u30 30),Z2170,(R (R Z3207 u110 110) u122 122)⟩,⟨(R u65 Z415 65),(R (R (R Z1309 u18 18) u28 28) u30 30),Z2421,Z3509⟩,⟨(R Z675 u30 30),(R u91 Z1585 91),Z2650,Z3719⟩,⟨(R u65 Z856 65),Z1866,(R u120 Z2896 120),Z4005⟩⟩,⟨⟨(R u12 Z156 12),(R u7 Z1141 7),Z2251,Z3318⟩,⟨Z457,(R u92 (R u91 Z1422 91) 92),Z2488,Z3555⟩,⟨(R u7 Z722 7),(R u92 Z1651 92),(R u37 Z2703 37),Z3762⟩,⟨Z913,(R u37 Z1909 37),(R u57 Z2926 57),Z913⟩⟩,⟨⟨Z287,Z1194,(R u101 Z2320 101),Z3373⟩,⟨(R (R Z519 u3 3) u27 27),Z1498,(R Z2562 u58 58),Z3618⟩,⟨(R u12 Z764 12),Z1753,Z2770,Z3803⟩,⟨Z989,(R u120 Z2051 120),(R u63 (R u57 Z3011 57) 63),Z989⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1242 57),Z2348,Z3433⟩,⟨(R Z621 u5 5),Z1544,Z2615,Z3663⟩,⟨Z794,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2796,Z3873⟩,⟨Z1051,(R u121 Z2106 121),(R u121 Z3137 121),Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1106,(R Z2191 u44 44),(R u63 Z3231 63)⟩,⟨Z436,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2437,Z3515⟩,⟨Z690,Z1606,(R (R Z2668 u56 56) u60 60),Z3735⟩,⟨Z895,Z1870,(R u120 Z2907 120),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1149 7),(R (R Z2273 u76 76) u124 124),Z3324⟩,⟨Z473,(R Z1469 u30 30),(R u57 Z2499 57),Z3566⟩,⟨(R u71 Z736 71),Z1726,(R u37 Z2716 37),Z3778⟩,⟨(R (R Z943 u3 3) u27 27),(R u37 Z1913 37),(R u121 Z2935 121),(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1206 u56 56),Z2332,Z3385⟩,⟨(R (R Z541 u67 67) u76 76),Z1530,(R (R Z2567 u18 18) u58 58),Z3633⟩,⟨(R u12 Z770 12),Z1757,(R Z2776 u56 56),Z3823⟩,⟨(R Z995 u28 28),(R Z2059 u103 103),(R u121 (R u91 Z3041 91) 121),(R Z995 u28 28)⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z1254 57),Z2382,Z3441⟩,⟨Z629,Z1551,Z2620,Z3670⟩,⟨Z804,Z1831,Z2806,Z3877⟩,⟨Z1064,Z2135,(R Z3155 u127 127),Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1124,Z2205,(R (R u63 Z3235 63) u64 64)⟩,⟨(R u12 Z444 12),(R u92 Z1328 92),(R (R Z2460 u44 44) u64 64),Z3528⟩,⟨(R Z702 u110 110),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2679 120),Z3753⟩,⟨Z903,(R u101 Z1891 101),(R u120 Z2911 120),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u71 Z1171 71),(R u37 Z2278 37),Z3333⟩,⟨Z485,Z1473,(R u121 Z2523 121),Z3589⟩,⟨(R u71 Z745 71),Z1732,(R u101 Z2742 101),Z3784⟩,⟨(R u91 Z954 91),(R Z1957 u110 110),(R u121 Z2940 121),(R u91 Z954 91)⟩⟩,⟨⟨(R u71 Z330 71),(R u120 Z1221 120),Z2339,Z3395⟩,⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z1534,(R Z2589 u122 122),Z3651⟩,⟨Z774,(R Z1763 u97 97),Z2784,Z3833⟩,⟨Z1023,(R u57 Z2074 57),(R u57 Z3111 57),Z1023⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1270 121),Z2389,Z3452⟩,⟨(R Z646 u69 69),(R u63 Z1562 63),Z2639,Z3703⟩,⟨(R u1 Z823 1),(R Z1840 u44 44),(R (R Z2829 u39 39) u56 56),Z3881⟩,⟨(R Z1074 u69 69),(R (R Z2143 u44 44) u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z1074 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
