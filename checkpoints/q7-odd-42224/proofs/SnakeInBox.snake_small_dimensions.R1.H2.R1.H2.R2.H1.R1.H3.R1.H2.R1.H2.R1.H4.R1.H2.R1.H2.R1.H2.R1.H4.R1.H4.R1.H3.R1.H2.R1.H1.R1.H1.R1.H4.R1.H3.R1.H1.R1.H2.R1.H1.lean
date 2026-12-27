import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123157785346106) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552483) (lf 8707854109071898083468) (lf 15839592656)) (node (node (lf 9961593105864873607174) (lf 138553901154406) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167055019) (lf 123709622509721) (lf 1139544861982818492)) (node (lf 30238650343447) (lf 1107986675685277846) (lf 140202699612375) (lf 3244383)) (node (lf 2214846487) (lf 1630403) (lf 128108608659625) (lf 94568469331996))) (node (node (node (lf 10000343173) (lf 15302418532) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 15101206673) (lf 2023603)) (node (lf 10805715085) (lf 1062952877763674252) (lf 16846119067) (lf 3195139)) (node (lf 7895918115861830975622) (lf 138001260044443) (lf 1013431976714764496) (lf 11274616839)) (node (lf 18144022470681) (lf 125908377182341) (lf 1941613) (lf 100066832859176))) (node (node (node (lf 1368199) (lf 14227767375) (lf 1368199) (lf 1368199)) (lf 8486285992611741450374) (lf 46734814781461) (lf 16577781943)) (node (lf 7748434236364146507923) (lf 1369121227842879504) (lf 139103053766869) (lf 3326223)) (node (lf 6789122479188201341064) (lf 68723570745373) (lf 15772442787) (lf 14227767303)) (node (lf 123705863905425) (lf 745549) (lf 15906676941) (lf 11543273516))) (node (node (node (lf 92919001391241) (lf 125358553464916) (lf 92919001391241) (lf 92919001391241)) (lf 1044936279962468516) (lf 1761367) (lf 17114816699)) (node (lf 5704425477) (lf 4094058517) (lf 9298154428528259072156) (lf 3277119)) (node (lf 981871590655615122) (lf 69823216672815) (lf 9003056068993060733092) (lf 94568200896536)) (node (lf 2751766563) (lf 5436448837) (lf 16040943791) (lf 12214460470)))) (node (node (node (node (lf 1597573) (lf 139650460008506) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 778319) (lf 811091)) (node (lf 1302663) (lf 1053944579064422562) (lf 123159866671256) (lf 572024230268092478)) (node (lf 47832447049751) (lf 12416639145) (lf 9371954918371161129118) (lf 3162479)) (node (lf 4228112411) (lf 46734412161093) (lf 1925227) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 16913031292) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 6107603027) (lf 1859795)) (node (lf 936836693155217544) (lf 7449485359) (lf 68725718605909) (lf 3285391)) (node (lf 13745439023113) (lf 1126003273486385306) (lf 1013430876934635680) (lf 12214255623)) (node (lf 53328528744465) (lf 1630279) (lf 68726792429645) (lf 11274879016))) (node (node (node (lf 40133852209157) (lf 15033172047) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 46734747664404) (lf 8389615723)) (node (lf 46730922074131) (lf 417827) (lf 139103322218709) (lf 3244315)) (node (lf 7969822190145161560200) (lf 16980091067) (lf 59380406698052) (lf 15033171975)) (node (lf 1335331) (lf 12175328519692063703106) (lf 15906480301) (lf 13892943916))) (node (node (node (lf 756688309946753158) (lf 123159664394326) (lf 756688309946753158) (lf 756688309946753158)) (lf 1400875) (lf 47834259308566) (lf 8389615725)) (node (lf 117108525670547) (lf 3355738132) (lf 69825498701915) (lf 3211591)) (node (lf 88521223397525) (lf 12617973920) (lf 60480052543558) (lf 13087473688)) (node (lf 6778298403) (lf 7315497029) (lf 140203773485287) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 1695811) (lf 1597587) (lf 1597587)) (lf 1026915284316102818) (lf 1827023) (lf 2023669)) (node (lf 1187857) (lf 103915460059301) (lf 14967087323) (lf 140204511772894)) (node (lf 118207768879251) (lf 101717040758936) (lf 123710025212121) (lf 3342703)) (node (lf 10805829787) (lf 55531042086981) (lf 7449960547) (lf 116558702215196))) (node (node (node (lf 7231862348606289805445) (lf 1695816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 14430150867) (lf 16980549861)) (node (lf 1812127763) (lf 7449468967) (lf 53332555767837) (lf 3178761)) (node (lf 17593863946248) (lf 4094124077) (lf 6778806307) (lf 1105987)) (node (lf 10805829785) (lf 963883583311200390) (lf 13429720636300764741676) (lf 117659019165736))) (node (node (node (lf 40134926016521) (lf 15435874383) (lf 40134926016521) (lf 40134926016521)) (lf 26391030824968) (lf 121510599237829) (lf 8523833403)) (node (lf 15944596496389) (lf 3691405331) (lf 139103322218653) (lf 3227943)) (node (lf 102815008792731) (lf 12684992669) (lf 128108474425541) (lf 15435874311)) (node (lf 3615787041520735256611) (lf 1925325) (lf 139104127393965) (lf 125355869110316))) (node (node (node (lf 112711552868493) (lf 139652339056726) (lf 112711552868493) (lf 112711552868493)) (lf 10994736874783114616866) (lf 9076798002144061571270) (lf 139105067049149)) (node (lf 117108525670533) (lf 34638307680279) (lf 69825364451415) (lf 3244363)) (node (lf 121506840682637) (lf 1507488) (lf 135805726941351) (lf 116558433779736)) (node (lf 2751766533) (lf 15906513101) (lf 16040960233) (lf 139650191573046)))) (node (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 53331750363153) (lf 2007219)) (node (lf 3288604689) (lf 130304812884109) (lf 14967070931) (lf 8523849825)) (node (lf 100615985488019) (lf 4501284810151336230938) (lf 123710025179297) (lf 10200743943)) (node (lf 14966579355) (lf 97926681115943859833552900) (lf 15906726059) (lf 126454307012636))) (node (node (node (lf 319495) (lf 15301640264) (lf 319495) (lf 319495)) (lf 127005338427555) (lf 14430134419) (lf 17114783975)) (node (lf 12013707411) (lf 16040452263) (lf 105181121531399715726917660) (lf 3211535)) (node (lf 88520954929289) (lf 68723570860061) (lf 15772459235) (lf 647175)) (node (lf 123705863938201) (lf 40136872591368) (lf 139104127639781) (lf 138549740404776))) (node (node (node (lf 79791760605864921497911300) (lf 17046683727) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521160359) (lf 9003002018649834406036) (lf 16980599003)) (node (lf 46730922074117) (lf 12282388627) (lf 139103053652125) (lf 3309873)) (node (lf 120409073885339) (lf 1135011022429847708) (lf 130307497435301) (lf 17046683655)) (node (lf 12013854883) (lf 1925315) (lf 13503516619794991923246) (lf 102266795671606))) (node (node (node (lf 918828891648401540) (lf 139653010145376) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 9076798002144061472918) (lf 1139548161054703804)) (node (lf 954848893111279748) (lf 30239925518358) (lf 123710025195679) (lf 3211601)) (node (lf 8117414157133615939732) (lf 581699) (lf 9076843046387410583718) (lf 126454038577176)) (node (lf 6778363941) (lf 13758931085) (lf 130857723298000) (lf 12482895930))))) (node (node (node (node (node (lf 1106053) (lf 125356808634426) (lf 1106053) (lf 1106053)) (lf 125905424130211) (lf 1695823) (lf 1007715)) (node (node (lf 1187975) (lf 139653412798566) (lf 1187975) (lf 1187975)) (lf 837765199746654370) (lf 123709622493337) (lf 2089087)) (node (lf 47830836387863) (lf 9076626847213796245654) (lf 140202699612319) (lf 3318163)) (node (lf 4228128799) (lf 1728707) (lf 15638257833) (lf 100066027552796))) (node (node (node (lf 11074084997) (lf 15435874371) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 1008921229322190992) (lf 2056419)) (node (lf 14026940557) (lf 1062952877763625100) (lf 9224371956933029675162) (lf 3227907)) (node (lf 7896026205551489900678) (lf 846779546229620890) (lf 1013431976714764448) (lf 11275395112)) (node (lf 53328528793625) (lf 1026937276964839618) (lf 68726792478821) (lf 102265856147496))) (node (node (node (lf 1630343) (lf 14228774996) (lf 1630343) (lf 1630343)) (lf 8486322021408760414342) (lf 51132995510293) (lf 16577650871)) (node (lf 1220629) (lf 1466419) (lf 121510733455517) (lf 3178773)) (node (lf 7969714099905612644488) (lf 11658900734477227884572) (lf 8634112179769926238370) (lf 14228185172)) (node (lf 15100813465) (lf 876621) (lf 15906676909) (lf 13087637548))) (node (node (node (lf 684626317392527492) (lf 126458065109076) (lf 684626317392527492) (lf 684626317392527492)) (lf 1044928033423917192) (lf 47834326425623) (lf 16846250171)) (node (lf 83418980732527781374738436) (lf 4093943829) (lf 9298167940976408625308) (lf 3178821)) (node (lf 981886983952621714) (lf 69823216672799) (lf 9003074083391570215076) (lf 100065759117336)) (node (lf 55528088969251) (lf 6241787981) (lf 17114718439) (lf 13893025846)))) (node (node (node (node (lf 1204359) (lf 589891) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 909391) (lf 811059)) (node (lf 1433735) (lf 1417261) (lf 1794139) (lf 140204578824415)) (node (lf 84022336846697872777953286) (lf 12416639129) (lf 9371950412022486253726) (lf 3244399)) (node (lf 4228112407) (lf 55530505183301) (lf 7449976939) (lf 10469572636))) (node (node (node (lf 11074183301) (lf 17046683715) (lf 11074183301) (lf 11074183301)) (lf 96218610196643) (lf 5704933395) (lf 1859763)) (node (lf 1204243) (lf 3154468903) (lf 51133398294557) (lf 3293443)) (node (lf 18143619751945) (lf 9224218816401005428890) (lf 1859683) (lf 12214919222)) (node (lf 10625756950164884652048) (lf 56630687899719) (lf 68726792429613) (lf 11274936360))) (node (node (node (lf 40134925950981) (lf 15034081376) (lf 40134925950981) (lf 40134925950981)) (lf 26391030841380) (lf 50583239688212) (lf 8389615707)) (node (lf 1946329107) (lf 417811) (lf 123709890928797) (lf 3178785)) (node (lf 1269787) (lf 103916399599773) (lf 59380406698020) (lf 15033491552)) (node (lf 2617548835) (lf 1695949) (lf 139104127590605) (lf 116559775957036))) (node (node (node (lf 95117487743109) (lf 125358687682646) (lf 95117487743109) (lf 95117487743109)) (lf 32438747504683) (lf 51682885550102) (lf 8389369917)) (node (lf 86321931657349) (lf 32988704571412) (lf 69825498701911) (lf 3227975)) (node (lf 88521223397517) (lf 1540280) (lf 60480052543526) (lf 10201137176)) (node (lf 3020234789) (lf 7315628109) (lf 140203773485231) (lf 125356540198966)))) (node (node (node (node (lf 1597603) (lf 14227767363) (lf 1597603) (lf 1597603)) (lf 1026913085091496068) (lf 1958095) (lf 2056437)) (node (lf 2214731785) (lf 95119232770189) (lf 14832853203) (lf 140204511707358)) (node (lf 100615985504407) (lf 1531963) (lf 123710025212113) (lf 3252619)) (node (lf 10805829783) (lf 46734412128261) (lf 7449960491) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 14227767368) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 14698586323) (lf 16980549845)) (node (lf 5570224147) (lf 7449600047) (lf 68725718556749) (lf 3211529)) (node (lf 17593863929864) (lf 4094124061) (lf 7181492323) (lf 1597575)) (node (lf 123705863954585) (lf 1035941177349128326) (lf 15906726117) (lf 123156577386536))) (node (node (node (lf 40134926082057) (lf 15436734566) (lf 40134926082057) (lf 40134926082057)) (lf 101716168335525) (lf 119311307415701) (lf 8255266875)) (node (lf 1946361877) (lf 3959840803) (lf 139103053717709) (lf 3244331)) (node (lf 120407194837147) (lf 16980091053) (lf 130307766132933) (lf 15436144742)) (node (lf 11208532131) (lf 1794255) (lf 9298226494919463764140) (lf 126455380754476))) (node (node (node (lf 95118293049477) (lf 125359358771296) (lf 95118293049477) (lf 95118293049477)) (lf 96218878664867) (lf 8191327264458147414166) (lf 139104664527037)) (node (lf 702645114753925252) (lf 34638307581975) (lf 105785658228184424664121374) (lf 3260747)) (node (lf 121506572181645) (lf 12617973920) (lf 9076870068535266394310) (lf 117657945423896)) (node (lf 6778331173) (lf 14027432077) (lf 16040960209) (lf 12482797626)))) (node (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (lf 56627600613411) (lf 12396644407632502292496) (lf 2056439)) (node (lf 5436088337) (lf 846771849111306380) (lf 16846151899) (lf 1040481)) (node (lf 118209782145171) (lf 4501275802401721630746) (lf 123710025113761) (lf 10201653272)) (node (lf 14966579351) (lf 125908377247941) (lf 16846282987) (lf 138548935098396))) (node (node (node (lf 581639) (lf 15435874376) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 14698569875) (lf 17114783959)) (node (lf 10403111059) (lf 130853629149350) (lf 123709890978005) (lf 3244303)) (node (lf 119307817394327) (lf 4094009373) (lf 15369789603) (lf 1695751)) (node (lf 10805813393) (lf 43985364631560) (lf 130307900350637) (lf 139649252048936))) (node (node (node (lf 84122371432581) (lf 17047347326) (lf 84122371432581) (lf 84122371432581)) (lf 128105521160357) (lf 9002984002601856041108) (lf 16980598971)) (node (lf 5704458261) (lf 12550824099) (lf 9298167940976811344076) (lf 3244349)) (node (lf 120409073901723) (lf 34638576148527) (lf 9003074085041039229124) (lf 17046757502)) (node (lf 8338730055520019054755) (lf 1925339) (lf 13503584176538449985582) (lf 12214362166))) (node (node (node (lf 918828892453732493) (lf 126459138850916) (lf 918828892453732493) (lf 918828892453732493)) (lf 129204227498147) (lf 9076798001593970114710) (lf 1139548161054572732)) (node (lf 1237015) (lf 34088551759894) (lf 140202833862871) (lf 3244381)) (node (lf 8117414157133615939724) (lf 680003) (lf 9076870068535266164902) (lf 138548666662936)) (node (lf 55528357404677) (lf 15906611405) (lf 15973843176) (lf 13893058618))))) (node (node (node (node (node (lf 1204357) (lf 126456320278586) (lf 1204357) (lf 1204357)) (lf 125905692565667) (lf 663631) (lf 1007699)) (node (node (lf 1302673) (lf 139654889193596) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 119311374647448) (lf 8523735103)) (node (lf 47832447000599) (lf 1107986675685179542) (lf 140202699579551) (lf 3342687)) (node (lf 6375612447) (lf 1859779) (lf 15638241449) (lf 102265050841116))) (node (node (node (lf 13221568645) (lf 15436636262) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 1728595) (lf 2056403)) (node (lf 14026940553) (lf 3288719399) (lf 1810525) (lf 3252619)) (node (lf 1253401) (lf 1126003273486450858) (lf 1013431976714698912) (lf 11543085063)) (node (lf 18143888220177) (lf 954875284410613892) (lf 59930565189677) (lf 11274838056))) (node (node (node (lf 1122313) (lf 14362001487) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 50583239802948) (lf 2056315)) (node (lf 15944596496403) (lf 450611) (lf 139103053766813) (lf 3211543)) (node (lf 7969822190145161576596) (lf 12685107373) (lf 1876069) (lf 14362001415)) (node (lf 15100813457) (lf 876611) (lf 16980484301) (lf 11543314476))) (node (node (node (lf 756683911430455428) (lf 138552693194836) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044936279962468488) (lf 51682885648454) (lf 16846119099)) (node (lf 86321931657363) (lf 4026941476) (lf 1826911) (lf 3195205)) (node (lf 1286173) (lf 11732696719070832476190) (lf 9003074085041038983332) (lf 102264782405656)) (node (lf 3020202019) (lf 7315529805) (lf 16040911023) (lf 116560447045686)))) (node (node (node (node (lf 1335431) (lf 1597512) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 1712335) (lf 679987)) (node (lf 1433759) (lf 59926403964965) (lf 6376104027) (lf 1148555360443678942)) (node (lf 84023517438318590189256710) (lf 101717107875993) (lf 1843297) (lf 3285391)) (node (lf 6375596055) (lf 55531042054213) (lf 7315742819) (lf 10469629980))) (node (node (node (lf 13221666949) (lf 17047249022) (lf 13221666949) (lf 13221666949)) (lf 100616656707747) (lf 6107619411) (lf 1728691)) (node (lf 1543675923) (lf 7449468971) (lf 53332555767885) (lf 3326211)) (node (lf 17593863946260) (lf 1126002723126591642) (lf 6913040483) (lf 12482723847)) (node (lf 10805829789) (lf 98530627489893313900199942) (lf 59930162339885) (lf 13892911144))) (node (node (node (lf 22541666230281) (lf 15301640271) (lf 22541666230281) (lf 22541666230281)) (lf 22542538801160) (lf 121510599237843) (lf 8389615675)) (node (lf 46731190509587) (lf 3959873587) (lf 139103322218701) (lf 3178789)) (node (lf 10404368998033204142098) (lf 139100906021037) (lf 55531914428452) (lf 15301640199)) (node (lf 6644080675) (lf 1679555) (lf 139104127590573) (lf 117659287601196))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 122610110881991) (lf 68726792364093)) (node (lf 117108525703317) (lf 4026826772) (lf 53332690001951) (lf 3342663)) (node (lf 121506840682651) (lf 12617973920) (lf 56631426072614) (lf 10201194520)) (node (lf 24741763391493) (lf 14027432133) (lf 140203773452463) (lf 126456051843126)))) (node (node (node (node (lf 873787397950718084) (lf 14228676692) (lf 873787397950718084) (lf 873787397950718084)) (lf 1026915284316102788) (lf 1712209) (lf 2007267)) (node (lf 3288473609) (lf 130303739125925) (lf 16846135515) (lf 140204243271902)) (node (lf 118208171548823) (lf 67624059232299) (lf 123710025212065) (lf 3187075)) (node (lf 14966595743) (lf 55531042021381) (lf 16040960235) (lf 123155772080156))) (node (node (node (lf 73735) (lf 14362001480) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 14295916691) (lf 16443547861)) (node (lf 10134659219) (lf 11745452199) (lf 68725718556701) (lf 3227913)) (node (lf 88520954929301) (lf 8389107771) (lf 6913024035) (lf 589831)) (node (lf 15100813471) (lf 40136939708425) (lf 16980484331) (lf 125355600674856))) (node (node (node (lf 79790579942186610048679940) (lf 16912449615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 92919941079177) (lf 9003002018649834406084) (lf 17114833147)) (node (lf 46731190542357) (lf 12550856883) (lf 121510330736797) (lf 3309867)) (node (lf 102814874558611) (lf 16980091037) (lf 130307766132901) (lf 16912449543)) (node (lf 11476967587) (lf 1925327) (lf 1957999) (lf 138550008840236))) (node (node (node (lf 112711552966797) (lf 126458870415456) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 9076798002144061571222) (lf 139104127525053)) (node (lf 954848893111279762) (lf 34088551858214) (lf 123710025195735) (lf 3342667)) (node (lf 6936696433977169445004) (lf 1597507) (lf 9076870068535266394278) (lf 123155503644696)) (node (lf 55528088969221) (lf 14832738501) (lf 16040927441) (lf 13087752250)))) (node (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 15101206733) (lf 2023651)) (node (lf 5436219409) (lf 1062952877763674276) (lf 14967070875) (lf 1024097)) (node (lf 118209782210711) (lf 4501284809600976371738) (lf 123709890896033) (lf 10469212167)) (node (lf 999887088878043286) (lf 117111747289221) (lf 16040943787) (lf 139648446742556))) (node (node (node (lf 1122439) (lf 16912449608) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 1744981) (lf 17114783927)) (node (lf 12013756563) (lf 26941189365801) (lf 139103322218715) (lf 3260687)) (node (lf 119309428007061) (lf 8389107757) (lf 15772475619) (lf 1105999)) (node (lf 15100813469) (lf 43985364615176) (lf 139104127639725) (lf 100067101294636))) (node (node (node (lf 92918464454789) (lf 117661971955796) (lf 92918464454789) (lf 92918464454789)) (lf 128105521160329) (lf 9003002017000365523092) (lf 17114816747)) (node (lf 1946329093) (lf 12550824083) (lf 8265136760400524181660) (lf 3309885)) (node (lf 120409073868947) (lf 34638576148511) (lf 9003074085041039229092) (lf 85772107743256)) (node (lf 1351717) (lf 1053962173398220994) (lf 16040943847) (lf 13087719478))) (node (node (node (lf 918828892453707908) (lf 138553766936676) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167038635) (lf 123709622509781) (lf 1139548160517701820)) (node (lf 30238247673875) (lf 828762948696850582) (lf 123710025162911) (lf 3277149)) (node (lf 8117414155484147122316) (lf 811075) (lf 9076870067985174806694) (lf 139648178307096)) (node (lf 6778298373) (lf 14832738445) (lf 15973843152) (lf 116560715481146))))) (node (node (node (node (node (lf 1335429) (lf 138550948364346) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 647239) (lf 1007667)) (node (lf 1433745) (lf 1053944579064430763) (lf 123159866687640) (lf 69826438225983)) (node (lf 47832446984211) (lf 1107986125593821334) (lf 8265145767599913156766) (lf 3244397)) (node (lf 2080595991) (lf 1613893) (lf 128108541542568) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 16912449603) (lf 11074117765) (lf 11074117765)) (lf 88858040197222780681601030) (lf 5839167571) (lf 2056371)) (node (lf 14027071633) (lf 4228259887) (lf 53332555817045) (lf 3260675)) (node (lf 18143619768341) (lf 1126003273486450842) (lf 1013431976446263456) (lf 11543830572)) (node (lf 53328528777241) (lf 1026932878448541828) (lf 68726792478765) (lf 13087604776))) (node (node (node (lf 22541666164741) (lf 14362992726) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 50583239802900) (lf 8523849851)) (node (lf 1677893651) (lf 483379) (lf 123709890928845) (lf 3277079)) (node (lf 7969822190145161576584) (lf 12685107357) (lf 59930162520101) (lf 14362402902)) (node (lf 8264866511433774596240) (lf 876635) (lf 16980484269) (lf 11543371820))) (node (node (node (lf 756688309476966532) (lf 139652204838996) (lf 756688309476966532) (lf 756688309476966532)) (lf 1044936279962452104) (lf 51682885648406) (lf 2072701)) (node (lf 117108257235091) (lf 4026941460) (lf 53332690034775) (lf 3342661)) (node (lf 51129237069845) (lf 12685090977) (lf 1892455) (lf 10201096216)) (node (lf 55528357404707) (lf 6241755205) (lf 17114718383) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 647235) (lf 1335443) (lf 1335443)) (lf 774711505958748292) (lf 1695943) (lf 67076786634802)) (node (lf 927837191354318982) (lf 59927477723173) (lf 6376087579) (lf 140204511772910)) (node (lf 100615582834835) (lf 12416524441) (lf 436900847076114464) (lf 3309935)) (node (lf 6375858207) (lf 55530236715013) (lf 7315742763) (lf 13892812828))) (node (node (node (lf 13221798021) (lf 647240) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 5839151123) (lf 9224480056518695862450)) (node (lf 1812111379) (lf 4228243495) (lf 68725987057749) (lf 3350935)) (node (lf 13745371906056) (lf 1548349) (lf 7181475939) (lf 12483354682)) (node (lf 123705863954589) (lf 98531217785703672605851654) (lf 68726792233005) (lf 116559507521576))) (node (node (node (lf 40133852274697) (lf 15302516836) (lf 40133852274697) (lf 40133852274697)) (lf 26391030841352) (lf 121510330785941) (lf 8523833435)) (node (lf 5704425491) (lf 3691405347) (lf 123709890863261) (lf 3211559)) (node (lf 87421711769747) (lf 139100906021021) (lf 59380406452260) (lf 15301927012)) (node (lf 2886000675) (lf 1794253) (lf 130307497500845) (lf 123156845821996))) (node (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 58827831877675) (lf 122610110881943) (lf 563017030879117372)) (node (lf 117108257235077) (lf 1499191) (lf 69825498701855) (lf 3195211)) (node (lf 121506840682645) (lf 1540256) (lf 60480052314150) (lf 13892780056)) (node (lf 55528357437477) (lf 14832771277) (lf 9372022478413690945710) (lf 138550679928886)))) (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 53331750395977) (lf 2007251)) (node (lf 5435957257) (lf 130304812884139) (lf 14832853147) (lf 1040509)) (node (lf 118209782161559) (lf 4501284810151336230954) (lf 123710025179345) (lf 3219847)) (node (lf 10671579287) (lf 97926090784102505085681668) (lf 16846266603) (lf 125354795368476))) (node (node (node (lf 188423) (lf 15033172040) (lf 188423) (lf 188423)) (lf 100617059360931) (lf 14698602707) (lf 138554908639444)) (node (lf 10403094675) (lf 16040452267) (lf 105180088500219139439820828) (lf 3162383)) (node (lf 119307280507029) (lf 68723570860077) (lf 15504023779) (lf 1105992)) (node (lf 10805813401) (lf 43985364631620) (lf 15906726061) (lf 126455112319016))) (node (node (node (lf 79791760533807327459983364) (lf 16913129596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402149) (lf 8117540287063797563540) (lf 16980599019)) (node (lf 1677893637) (lf 12282388643) (lf 139103053717661) (lf 3244337)) (node (lf 120407060603027) (lf 139100905906333) (lf 128108474179749) (lf 16912539772)) (node (lf 11476983971) (lf 1794243) (lf 69826438324327) (lf 139649520484396))) (node (node (node (lf 918820095555379332) (lf 138553498501216) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204361732267) (lf 9076770979996205891734) (lf 1139548161054703836)) (node (lf 954848892909928580) (lf 34088551858198) (lf 140202833862875) (lf 3178833)) (node (lf 8117288054694580748428) (lf 565315) (lf 8781695141208057757862) (lf 125354526933016)) (node (lf 3020201989) (lf 15906480325) (lf 15906709713) (lf 12482838586)))) (node (node (node (node (lf 4630814725) (lf 15301640259) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 14027432081) (lf 2023635)) (node (lf 9731940489) (lf 1062944631225090188) (lf 14698569883) (lf 3162371)) (node (lf 6715326495144419672198) (lf 102816351084699) (lf 123709622460577) (lf 10470088732)) (node (lf 1318945) (lf 125907840311429) (lf 9224444023324234498218) (lf 94569274638376))) (node (node (node (lf 1237127) (lf 17046683720) (lf 1237127) (lf 1237127)) (lf 6715398561535624495238) (lf 51132995624981) (lf 16577781975)) (node (lf 14161240211) (lf 26941055115281) (lf 123709890977949) (lf 3293455)) (node (lf 119307817394313) (lf 8389107741) (lf 15504007331) (lf 1695879)) (node (lf 10805780625) (lf 647245) (lf 16980484325) (lf 102266124582956))) (node (node (node (lf 92919001325701) (lf 123159530176596) (lf 92919001325701) (lf 92919001325701)) (lf 828755251310133384) (lf 9003002018649834291348) (lf 17114816731)) (node (lf 5704491029) (lf 837769598262853778) (lf 9298167940976811344028) (lf 3244351)) (node (lf 837756402579759250) (lf 69823216705591) (lf 8707908163813707907236) (lf 92369177608216)) (node (lf 24741763391523) (lf 1679437) (lf 17114718443) (lf 12214403126))) (node (node (node (lf 647185) (lf 139653278580836) (lf 647185) (lf 647185)) (lf 102816082649251) (lf 119311441764505) (lf 9335178535360133824700)) (node (lf 47830433718291) (lf 1107986675685277862) (lf 140202833862815) (lf 3211615)) (node (lf 8117414157133615890572) (lf 1614019) (lf 15638257893) (lf 92369446043676)) (node (lf 88255274378863047984037892) (lf 15906480269) (lf 15973810384) (lf 117660227125306))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179c4aa85fd04b2262c15d469594721a4e34a861b0d2528e62f388c106de28e451dc661112a133c1ac4a399182149c51bc6910c76121251ac4a5081a147420e85130dc21da444a86930d22177c31d83dd0ee612fc519c75d1463037c4e6489987a22262512c69d144928be209840d0bfd28b616a8347064d15962b286150abd28ae2138468944f0f341eb84da944b288c3ba8a270f6607ac512830b13d21fa2514c34706dd289e1878a258cce10f426f84e3836e0dc226fc4e3079e137a511c0db143d288629b8a06943f0cf450ec4a513bf277c1734a1b86120dc250cc72f011d285e33087f5112928562e182a2942714dc29c85ee942316741424a0f8c22185411985e50ae92836163833505d5139e21684e708c9282e38a869f0001282630484648d6b1c4c35a4a078c72178c2b94a058c4e1a3a501c6250706185c33d86790926262a500c61b0c2227fe2e28676860b0c2418249fd87fa01da37ac45d08ae10c424343c98dea0f224fdc2c505f127e630f845493ef135c22c49f586660b9a4f9c419077527c6331821488bf18b422d445788ae185c22f49ef8c360bfa4f6c6070cdd27ae2998535113927a6162898c93cf040407e88aa93cb07cc48849e3866a22da4f0c2e913bf183422349dd820a0bda4edc3ab0ad927662b489d78baa17f24eac6b9010124d616382e4920314b42b448a383862752340c655105a216c49a865b1012195c30986811146030c45b48a38caa222443386130cae196c404882d10b624d434082c71146189422e83f70736240443f8353118e1f5a4e9c6250c26274a09ec6250c26115409e845c93ab1894309848313a714a41f6845493a306640b149cf846a0bfa4e6c427088d272e2bf855c9393046c18146f18de20f224e3c0df138b12c44e049c38a9a182422448f1871a23c24e0c38d089526fe08b8300936f069c499c0530265222632a882d10b6195c4db888906aa1954309882d10b624ca4dec3570cf926ee1aa867c9373036c22449b78caa196c40482c70f3a0ccc4dac0df05cd26ce1f6860093630d540db867d07fe05fa37ec13904bd1a0642d882d065e0ccc198879d0fae22242e886808de70e6c2b146a98dfa0f2435486f2935f01d415149ad843a0d6c17a49ab856a075c14448a18c62188c29c88a10ced26a633786030a95269e34e8878934b0cc44d1c2c71195268611082f4933f00dc01c82f8933b0884125499b844209324ccc9330cf20fd449a49978d3a1e544cac1c313270c2c1b84991898226124c7c0db05d9085616a8326842308440038214931b0cf4172498b87f616641ee4989892e05824c3c1bf0dc30c3c1b846c38d7a1c3437040e38002038c34f87150d852616219845c930718d410583a10ac126062f18639112a15cc34684fb076125fe27d868c92fb1a5c3cd497b8bc617fa4bcc6310b7e19da4bbc65512eb17a434749738bbe16d42fc49718226023a4b7c4f70d1925b62d985390ab525ae077845a92d3178c11a857492cf1a743cd49658c461a3a4b1c65512312586296854a926719f433d85b50b8a24ca4afc58b0b2215224aec199093a14224adc42708cd025e1dc8097076d256606d82e70c1a11224abc651062d25562f385fe92a70d7c17b495183860dca33ec67d0c261a024a7c2c50f41253613a8324928309d44a0494b837a0dc2377c6ef0791252632a8690928f1f6419887bc928b1a6c404494389f618ec348494182a2023a49fc62508e924f613c832a9277196c3308884832306441934939869e19ea49bc62908b124d632b89338cb20f72498c655125f18cc26b892d86aa19ea495c26503a6099a494c231011d249e1048266924b0b7416d8014924714dc2ad49218b7e157248fc5a1094a19da48ec3f707ea19da48dc6550ced245e2df89169233178c34749178caa18c433b432d8cc20cb248ac61b064d0806100822b8456098a489c22d05ae0c0a488c2c505d1243e31e868e921b0b1417a490b865e0daa182c23105fb0bf43108304921308b416b82fc920f08c413249058b8e19e2481c43308b1240633c86810cae228a47fc6310b9a0d4c47148fd8386050a47dc6310b9a19e247cc4b1089523de187825e902b205400a48f58a5a1532479c7431086023a478c427089123be21a80c091db1fd4397801491d7070c43948e983320582473c08107921ae438b86ee91cb135c33d48e38caa19e2470c4c908b1237e218847691bb14dc2c0857491b7065c05d811e91b308842b548d7899e12fc1ee48d5886211c2469c5f30a492346073843508b1233e0d8837080b3020402c86b70e2a1ac2466c56b0c160be2360c0a504c51abe04086af0d81232e0f582e491930cf4463c1f905c923160eb824491870cbc1b748c1836a071404748bf8b4219ba45ec5c30ab922ee0308264917307cc17248b7858e0b9a45ac2a30542075414448b388421492458c52d115f07bc2a548ad8b0a099c05286009157000404086a10e2e1ae2352c0010d471a9435148a9865e0b92453c43708f5229616282e69147130426983dc914312f426683dc913f0e4444ec00107921a8c38986f09137132433b489987b61382356c0010d5e1ab244bc69d1079225632e865f07b9224e1a88891837a0dba447c7f710061ff41c6844487b30f6400a488d844215ac445c60b05e9222626284d907b9221e233860d05ed) (q (ReplayFast.packedGroup 6 0x1c5c35046bf8e2e1b9235bc7150d6d1aee38a870881031afc04046b78d6e0202355c6bb0101000635580008d4f1a9c000492587ae2492089c30d0225279e01b89e692ef18e44bb49eb86fa27aa4ccc37f1331016601a80589147131c45149d3898e274a450c385114126c626c89b0919f0c3c467455f8b02157a3fac7fb0fe928163108a0494eb0b544a64953859a254a493c585124d241e1848906844f00e4113410b806e042a114c0390451176e20585da8bb3102c2ec44f3881213ca1ccc37707310e5e1bb839680af00d402b4055806a01521d7c03b075d0eb601d83ac8837101420d410d806e0432507c583141d284e2098a12932318cc4c843a586fe0e92032c03d00c9018e01e806280d300f40344423881a108a090c03f0241047e01f811e824700fc09148c5856a2312120c041048108fe020823e848b01041224509882214221d1c37f07450e9e1bf83a68a870e142a1450b8822142a283c4110a0d0ec61c083b08bdf104c2f742438082090a1d9c3810765019e01e806694230adc508495d8822257246dc03f11b529ae296856a947713ec29146bd8d7a020246bc61d0c22158a44ac23305751a8635080008d9b14ec0ed469f8c16152a0ffc00103fe1a7c38a86cc8d93152c351c60b05d11a5613c832489bf198c19244db84f6076a0a6c14d00021a8c364416f8d2a05bc26f84db0f02037c19f8a1c89b722541b781bd09b522563e487c30cce1a5c34e87d70f9e18f451d89a711ad137e0b7889509bd2656313869089c30d9c15044df8cce10f44ca869709be129453784e101b6277a52dc49509221a42270c75d14d61d9226fca5b09be0d1416a836f14a629c446084e104ea29ce1fd83fd054129c601f80410eb618f41834a6d8c4e0bfa4cac667087a26544c94a6b81be278a533c00b007e000c01e80f7028129462f385fc912b224c44a4a198ff62862520c2d5144f198c13e8324934f177c3474895948205bc1a886970cce10f45288a2706de06ec0d689a7011e18f42f3868f112a29161f783fb0bf9290634e874a8d73170c2b2416f8d2a1ae43de82c502de29943c0488f8cc616542cc8a6d0d1d05be0b786950d721f243e188d7094a10f452287bf066a1a5c3eb85df148216842d9888e948b05bc4c0c1bd1451226634b87d68d7305bc21e86670d2e224c52d86b90e561fc43c18a45067e037c52788b70fb11ae65358a6f058a1ae44da878a8d7329bc1628a670d7226d438f46b98cce10f444c8a5b14de29c45228371058a267c17282e701c2037c06780db0f0e1e343ae830f0efe22e40f087970002260435087990e2e268411086b90d8a0d6c1ae82f90102043402883ab049e02741dd4a71858a26d43fa488f8cde1814326888e94df0cfc19a878494db18841924a6b868a199c21e8a5b14ce19841b78515036a2914348800b0c42294c534c161064d299e162879d14cb0cfc4da4a338bbe28cc5254a63888211120b7c69502de136e34e87ce82df10f4333869d0e96298c3ba80db02de278c400416f89be0d441b781bb02de136a531c66709be0d444ca836e94c3178c2fd46cb81021adc38a86ca94bf170c104856494bb17542fd447981b61df2239c4730c3e11e252dc3cb07a61382361c3650d86020235ec70d0d7929662f18965140d136e26f835114a2136c0b681ad011e0ca613a83238652189c1914a5783ba098a4a0c1f30fa1136e51384df124a25041fd84da94ab0b144d0494194a2289c26f892509b60ff40ba89410541249624b8a5302ea01cc4924a53892a125c1934a5187960f4c26d4a4f868a0dba3fac7f511ae1e12526c19f06dd292e2ef8a498b6e17f2523c0df1149291628a8a43918228962f3869294470c3c1b948b9858a22e249fc93f0d2124a613d859e88831824220854c8abf082429b855e8d2b288c34a8a2482270c0417f811312512896252869d0d2e21e43be81c3144a1b843dd4a258d2e1a7443c81c3067a07ac17282c5058e1fc4404830b13c20db406f83470f3926560db81c309bd253e249849108e11a5651289950d2a288c4a74a3d868e1e0a51cc41308221a4a4a7c33d094a253c4c08a1f13d21fac2d589ed93da0b9251ac2c505c9287e0fc81eb0f6926062f186390afe14dc2ba8a0700820e04207897b083a26024a7c94f143e037c51c8587146a0b143b181c3147928d619e88cb0f5a28d42d98a418d2628fe28985fc947b1e843c189a514521f6251cc33d094a28f4303866f0b4228e251ec33d119623243d68a350f6a16cc51cca330bf128de16288ca929f104c2ef833d146e037c17682e703d6253a51bc33d146a07ac4d288cb13d21f6416187dd0f0619841a3832702b2133c1ee4a358f4e235c3bf4a338a261a4a4caca25132a18f45128a230516199c3b4871b0ede28cc34986911476179c460836e94671dbc3b4828b094a199c28a84fb09221dcc1b78a3b0d1e177c1ee84cf1465262e06f875c8d2b2894511828b0cce1a5431e898b0ed21c6c3b78309146a1a443138661112a0bfc267823106b223041b64a358a2a0dc24c5c30d12ab070c1b84695944a288c34a81c30dc11a5651a833d087a199c3b182c513161d8c162876f0e361da41458695038a149c4aa860107f6225451b498b8ede1da424889550c0217fc1fd85df07b925562c282e503f21dda34ac6950a2a124427f8371011e) (ReplayFast.packedGroup 6 0x1cbc2ff85e7118205bc2924b7d96fa1fda5b6c7fb14962db25bec69d10022df43b28b7f0d3a25544004b7f86160c3c3ec87a3058a0b940f587bf05ce037c449878496fb2df44018959871a25625bec0db0d3a20042c287a313be12d44c7878503d6224c3df4a4394860dc25bdc3ab08d51bfe37f84f29157087410c88aa96f309240974b778b86156c2ae8601041a0fb41d24b7585f215b407d83a908ed2dce08283ab08d2183417c4b718a022a4a5b7c105075628aa575caeb02612db62e48a92859f0b3c17c4b6b83f21efa5b4c5370a7609125b3c61f08b52d96110899b076a15b2579caf30bb52d8e34f82e496b3064c0ca8b5896c30e343514ad98d1e0bfc2ea8ad896bf0e1c22e4b5d8b1222725adc0c308b12d664ca830092cb18e42f189650af902d623b8471033602d408f4b439686156a5abc3870ab52d56213846496a710c422a4b51808a0eea5a7c0fb08e52d362328b4b8c1215a25a4c53d0c5d2cb62f885df165a19da5a3c0d3136d2d160f98960968700bc1d24b41858a2a6a59fc3ab0ad12ce635686e6966f1964260867a952b2a543df40f98ff62cdc2da85c5165a2ce454940f581ea001407c4b3d8b6a2a4a351c0db0d452cee59b8a950b7a2cb259cc6590cf52cde33c867d0cae2cb63fd84c116592cd60d3812c966716fc33c89990c46156a1ecc205041a0f62598c5370af12cbe3408978965b134c54949218b0a2482595c7d90c9a1fba594c2f905ea1a9c0c58b278d8e0432592c6a10dd20eb258ec2b516392c8e0fe82e88d2b0b6c34a4b2185ba2c7e0aa8326963b075c1424b1b85aa0c02351c1f30d4607cc2a64b1989062c443168619162f115458ac459162700b41d34b11898e10742944b0f897613dc2914b0d808e034409949f581a627d24b8c30b05fe0c0411e897095ef169457b4b0b885a10bc44e4b0985ae0b641bf40ff820603fc45542cf859e0b4435042fb820a0bea583c4fb11a92c1630a862908b52c0e1a883728bd717ac3474b0186a20dba57fc5ab115d08fe15c823e95fb1524304844486bb1f3c1a8879486b70d741ad86aa95f717042d98a9295f310ac2244af78a5e22ba57ac5e10bf92bce15882a9049526b616689ac95c30b340808ae095e318242b64aef8bbe19743464aed8de214c43524aeb85e6093a0fac39503ea270a18ec2cd06be0c7236cc6d905811aa604c8132896f1aa425b437b86f60ddc2224ae98316061c18e4ae7933e1ca20f1c53103c52b0e01a8ac311cd2b9621b862e95c714ec2b14ae186ba0bda56fc8570026002400887688fbb210c3ee4a978cb2195c3b78009152d2b7632b8659154716fc5514adb809a06940994aa3909e1714009800915452b6610b856a95af16fc3e84ad58b7e1e5a569c2c715352b461b1836113a92b3e2d085cd10062b360f986c883c7078c2a54a978ede195c32c8a968033092c00c824e9597014c126424384860aea564c383070a18ba36ec0010db92b1e22383e708912b1635086ce95870dec1bb84488d971734318867e83571b2c0d54ac186f60df43074abf85a6078c29884410c1d2af63d68009002600443844abb86a60dca55cc429094e111a55bc6570b7219fa3eec0090fb92ad610b8ab381f60c1a548c009152125060f58940956310743004035806e00d4097411d823a11da3a1c0c301f604ba284c7e3002600240088742823b04742848470955f129c25683c8955b0884296856c952700245494aab86a62aa62e3867c89df168433e44e989d213bc4734aa7809a06a40994aa58f92171454cc00915312a8e0088712954310ac2234a958ff62a5254dc0db05cd2a5654d8a94953f164c54ec0010daa09c254dc67b0cfa195c32c85d100112a6600880130e052a5e00980110e8d2a5633d867d0cae19642e88a93802600444764a918026004438a47dd80261f72547c21d0432279a0efc21903be0932546c1ef04a12a2e309862508b12a262108528950f108430049378c2a24da542c34515070c2c1b44a8184f2137c0094a2785ba289c0084a7f8c260c9a53ec665094529ee23984750c7e0eca53cc6350a7218ba196c2d5065929de16e82db07ad28b60ac86651459249616482cb0d4924564628a7305420fe422e48c587f60fdc22e482d8cca057419348298cc20c92412c6211229208631a8562903b023c0a8832290331864316845c902b1dfc0f987968af70b1417b45778aee18742bd415d82ba0f5a406c84304f209f400487dd80221cfa3e1c6190c5a0b6c3d3c37f08b91e261a58924802b1d2c00a47698eae1f0a3a3c71b0ed11d0e39587a68e7f1d0c40a471f8e8e1e2238bc7530e2d1c5638f87148e271d3c389470d8eb61c32384c7230e111c0e39387028ddf1cdc37743dd8e7e0f721c0c04307010dd639883748e67010446243b1881e0ec21d9c40f07650ebe20383ae875b101c1d643af86f20eba1d6c37907590f7639983dc8027004c1ee400980120f72008c01107b9005640e80148f8720a400a47698ed200523d3c7dd00291e2640c80148e2f209400a47158f120052389c82100291c3641680148e131e9c00a47038f860052377c80d00290f5e1eb801487030e0400a437586ea00521c1c38300290f361e6801486ff0dfc00a4385870a0052040c7030101000638180008d4f1c3435346d18e261b42375c7130dd51b9638b86ee8d43))) (q (q (ReplayFast.packedGroup 6 0xf5e1eb871f070200fc31d88a6823f0f74008801307060e0438f84fb0c7611ec2388481023d0b7e00982de932b10ec05b84a2923307ac3d042df802200241ee82df1591228e5bc82f88e5f07cc16580c705d11cb622486090a9103e639688010d36202445188070d021fdc39780f9138e1ff43198b2d0d1d03e639688010d36202445188070c2218f431d87d90ffe0b145ab87fd171e03e4172835316d51cbe3fb8919100a29b445188070e5a200434d868110121cbc56c863d0c761f643ff83ab0ad215b45ab85d5042e1ff42fd85ff171e171421180a5132a099256cc9190fee201453688a3100e1cb4400869b0d0220243978ad90bf616842e38b6b0a952b6653688a3100e1cb4400869b0d02202439785d50bce177c2b483ab0ffe1a443fd85050a022864549841f15b1246639688010d36202445188070d0218e448c4b89858a2dc619d88c68e5f1fec397852b0a5a20142c186390bc62984503868d0b8a16d45b883b095db14bc5764b65822e190c23f88de91471cb44514b5d8c722e2a396c72d1712201a396cb5d0e5a1d925aeca6d12ca1efc19d81f905ca0bb430580c301be152c3fe85a1090618cc2648a8b0ced2596187835312a11cb60698b6503f207a40fe87bf06a625943fe8aab0ff61cb43f987f9094a133425e844708962a4c215842907222d725b2c2ed05d20cbc5c7860b0c1a1ff42a58447159f168458c4a6d8f4607cc536876501a62e2440382ed05d20cbc19d8b8f0c1a1efc3fe8acf088e2c66252867c94db1e8c3fb8b930ffa29b44028b1910122d943ec8b89100e2e3c45c4b89867e0f7a5b2c63916ca189c48c4b6586161fec3978971167b06fc1b84b198fee2e4c3fe85450ff61cbc34d86971002201c0e1848309922e3c2948b19084222e43ec89718c8225c2536c7a30fee2e4c3fe81f30a8a1fec2b3858714da202434d86971002201c0e18b650906226c5c78b89162210cc59e4b9383e6037c5c1c38d13852d963fd86590cae2a4c20e8ad98b8a1802536c72f0ace0ecc29687f703e62b644008b8311ea1ffc5b283ab0fb215a42b6830b0c7a175410b8a6d0d1d2b66341852d0fee07cc34e88070d0223d41c68b650ffa1f645c7830b0c7a2b6416182e49723177c4874b8f865e0cec4b287be971b282c3718396971717b43474b898c66132422c80c305d92e1e1ef8806913718cc44d4b8389022e0c27d863b08e12e1615482a50ad52e0e21284310ffa037c1c6844892c718e44b14b7f81960b9a5bec2e50c1615325b7c1e90d492db62bf8b4c96af037c4784b4d8a6e2cee318855a966707cc2a74afb83762bea585c5dd0a7a15d257dc1ad011d157e29b85c30412157c2ae82a3005218d41fc83a4950f18c45994a218d361a0250bc4a5155527e60db8a2292cb18cc59d48a38d3a20023fac6310cf1151e2bf8a2087bf1a7440086971012228c1ef87a30b42151c27284fb0ffe16843fb87fb0fea17f420e8a170d1e18e431e88050fb20eac110894395e211923fac5d50bc620142fac3ab1699151e39787fb15f61e8c34985df0a8e259429245478d26178c40285d50ff610743fb8a1712861a443ff863d07561f64110856e87bf1a7440086971012228c2d087fb0e5e290c18487d915f62d5c5b685df07be151c04785f50c02107450b8a93132a1a443c287f50c3e19a60a984a28beb0c243ec85f50a4a26543fa45478e5e1fec57d8a4306121f6445989f90fe90f7e34b88090e5e1fec34e8801114616845218b5716da177c18487d9058a19a439687f30ff213fc27b84fb011e2a4c3ff8a8707be161417288030a8e07f40f485a31616183a5b6c5fd0d26108427f808e96af16843fd85e70bfa17ec349841d0b0a096427b880305762a4c2d582770f7d2bee46085e70bfa146c3494a4386e2290c460851b14a12656187899493f3261c4cac76512f70b1406982e692cb25940b787fc92cb1fec26384bb1525228e34b88090d3a20045b787fd132a201431c85e30ff61cbc349868f09ee13ec50b88a3083a1d944bd8afb0bfa160c4018b6d0fee0ec43d187bf12ca014c0f782170499265639787fb0d3a200434b880916de1ff42b38b7f0ffe1fdc1d5899513f2139427b8465084a181433784a516ae105420e8517076e285c1c3868f0c2211525abcafb0bfa200c5b68b6b12c127e634b8693101126565b787fd132a1e8c39787fb0d3a200434b88090ace2dfc3ff87f7075617542f3856916fa230429586090a5a1294232880309ca18d42c28525082a17cc5ab83b6932b1cbc34e88010d2e20242b38b7f0ffe1fdc1d589f90baa15a42b78609042e088423284690fb2139407d863d132a0c1a4fcc72f0ff61a7440086971012159c5bf87ff0fee0eac5c188030c6a2bec20a841d076e285c1c386930d1e144c28b89f895f72e142fe87fb15f52e1627b86929707091c2b387f70a8a14b44b085870ada09241dd84150bfd2dfe31d84fb08fa0ecc46a4b7d8ad2180c3374b6f96fa1a5c404869d10022dbc27d87ff084e13dc27f84e50fee2dfc4bd880517030eac2324b7f8fee1fec3978421083a023c50b8a930bce17ec34785b30c72200c402838d0a5a15225b7cb7d0d2e202434e88010ff61cbc3fb8b7f083a285c52186930d22250c2ea85e30c7a1ffc40287d907562dbc2b7876504420c3c3d14b7f8d2e202434e88010ff6) (ReplayFast.packedGroup 6 0x47a16fc0ff05bd18a607f8628948703fc5214afb81fe2bea543c0ff150d25c607f8970801303fc004401181fe0042513c0ff144d207607f881c802703fc009411381fe044a501c0ff1405228607f88a0918303fc460408f81fe023a548c7d7092f0cf4442417582ea05fc24b8162951b01d414d8a73005605fa51cc38708ad215e2c08856937f0d3c60e402d88aa00b422c485b88aa116448e8b1290af2a441304853814a0992277c32f09dd213e24d862e909714f43318bd4908f03ec58d48439532170c3ea483190ca1e6c26a84c315bd204626b84c109a61e3a3f1c33b11491eb635686ec8edf031c06b86ac8e7722ac17c46b581be2792298cbf505d9074629881d089d3189423d441383d60bb2208c643137d103e06982ec80af015c35a86aa881b11742ab802f074d100e1038bfe87ab07ac4f443d3859a304a1e5c2ed094a0cbc33e40ff881a03fc20985fc81ff03fc2df885681ff213c3d685a11022100c1e983d5081a10441e58857154a07bc3f18a3910b622c44298831186e210c2078c2b15b213243c788470a421494241819f0ede014c5468131161a078c15e82bf01fd103e0f78831186e210c32088110e76103c209884b15ee22bc2a7852b0c120e2c2be82170496093415e82bf00a60ed4274876f08ca2d9442347e3909e07bc3f18a3910b630cc418884f186e2f8c4214c37871a153a619c69b10952f8e264840d08221484292847d0906067c4238be30edd30b60f9824c8f5b1eb41e985c7185a2f5a517c34506d51f2605682f88f5b1eb43e485a1081a104c51785ff109e160c6194c358b4230c2619c853186307e44b04a2f8b0a28ba42bc857185b28e46164c2f85a203f417c4c2d8d2e216a615c1bd09a21492614c34706d52a060c5812c927b218406d877684f324f41a582791502309e2e482a0927b0d2c13c8a8105420034003893d0b6e004a612c1f310f5308e27d83b098430e3441e4c1f86f6033c35046b194161ac2540c00d000e24f41a580751501307632d8c1b8c66239260cc2050de7173c3794c17858a27725f1c10517c5305633c83fb0cf527ce02889f298270d7c17a4bf581ba2492032c06502852fa61ab85cd0cb219fa49ec34b02b2199453b893c97cf036c22341f581b207d2064c0c91541251e1b781bd0fd22f9c4a387bd1556302a4a3cbe90516251c5f3836f037a2fa43ec82c70fd2304c5fa87ef0b7e231c3f54c138cfa302a5fcc62716f12fa639587e306de2bec5f4882518221fc40de8bf8982319845bc4c098bfe0fc42fd4be997ce30241b7867d17d21fba607c3b308f5303631a86f498130dbc0ac872b0fc62bec0de87e9181214242e28c0b8d3a1fba604c66309be16d431087ef16f21a643f84c07871a1cb2602c15902f5300e2da867c9803177c3494bff80e60a8a5fec04d02612fde040870e97e30a041924be797ee2fc45f34bfb8c461a424d3c65d134d2fde26587e90d3a2f9a5f4c1bd17e92f9e3f784d10fd22f9c26284d90a12184c30889a717d12f9e26284d917ce2fdc33c4bf98d361fa25fbc6570a112fd634e87e897e716cc2ae4bf182de1f925f3c3fb17cd2fbe12d85fa97db09d414d4beb8cca056419344df8b32137a5f4c69b0fe12f9e2628be58b6a14225f1c05302612f860f881e10d492f7e2e085b315bd2f76185830097b713ec240852297b3179c2fd4bd78b9216dc56f4bd584fa16dc2ee859e94fb056453e4bd38d0218cc5e8c4c10ced2f3e187806102812d6631e8b58905b002c41648e1886223825e6c6610cba197c3fd4ba586ee2e925e5c35106d522ae01c88aa81ff00dc07f44e9881213a25e4c30906d5157e2bf855e971b0ddc5c6411d8c86047240ec34710392a0616d8a809523160454846298c6a18a25d8c30917612e5e2e489ae94b318e452c49f5858e27d23e1c2dd0f85238631988e096db18f45cb497f8c7625fa4e5c537139524863188920954b171c55249c98c86272256bc5bf16d92ade3188ab69533171c56b4a938f922a623fdc7fb15252b263318ac88767010c1d94bc7869605fc0bc807302aa1c32148c85b00120a425e2c1d704812f0e296838d0a990cae13e832a978316f433c4bbf820a2cd25dec22116e50e3e25d84c700250a561c781fd0a990a4642d801300221c32011c06b000a00bc0118291052a0c9c054840102da0582416c2dd001e00144164b4b969611a25ddc61d0c2215725dcc2350c822cc25dbc2d505fd2cc62c08b30976b16e433c4bb3894a27025d8c90704622ec401182608763010c1d84bb1810e018c4834baf85aa2e5a5d6c35509b219f25d5c35306d5017602e8266975303544e24ba78a5a276a20cc41907792e961c5838f11392e8e2fd85ff07e2029c2114ba18cc21a3a5c7c3d1171d2e7e012825e973b0eac3b9462993060e84314853909aa130c0044b9b88b611641fa83a6973300fc0208302972f08c417f4b9584c2008c1324629930603c4314845c95e32bc42344b93866a0cc43ea41978176065a5c7c3db09b92e2e2cc828496f3179c34749998c6216fc4cc86790c46158a0cbc1970241238623e88e096d713dc32f869096af05140108146965b0b5c1c04213800a003c1094ae581be034c3b849c985b22722548c5370416080c1c085788f1f1e3c5484ad9886211f431984c9162d2b2632d866515bd29b632f863b15c9)) (q (ReplayFast.packedGroup 6 0xb8c3964b19963211123a3c00b00061d1a6a1c2f505ee089411189e69a831f4c07f832b0e2d349e31286570cb2349a69fc65718d516be3c98783177a1e622d3c47b11b6128a1e4c5af0b4e0f2253cc66314f11ade35b86f7083534f610d824c9a7717042ad4d398cca18ba69bc665188934be69784589a6b03c40bf4d3381d203c400a4d3199ae115a697c455005a03a41bf4d2d8c3e2c5a246c48d085a11925f9c53917e534ae1d080ef08ad08ee29b857f1396156c11d8d29805e0dfa085c6a7021526f62e389bc9a4f311422a4051809601425f2c5c517c928e60618a3880b703bc02d4d2597c20b92691c4d509860caa01dc03b007215b21c9c39308950d361a7834d0f01008e1e78022983f038460f4c638c6a318a690c63d022532363218c8c97d318c45f44c198c6a3062576c3ef07e219f2011c0850045216e319885a86fb0df45764c638c82318a615c63d18552f1e07f8bc69a0b0d2c6824cb5937e32d2659c6311965044e1868112965b18845964c05869e3012675c34d19d50cae1a5832a9a3f195433d4c598cb63162646c30b191909e62bf827891cb18cc4724c398c7a30e25f4c4c517d12f3e0df8bce983314ec60c4cd38c62334a23ac64308e931ae2648c6a972b18c45ca453f85aa14fa644c63b1911347631e8c64963718f458d49758c7225d263bc63918ed08ee320823a908715144214bd78b8e2f5a5efc5bf17bd335e1fc8cd69a37033c68cc2cb05cd2ad655a81309a2f171c5e24d158b962a4a377c01100121bba689cd0f1a23195c32c878e9a1f13342e8867c937b13444de4d0d89a224e2685c1cf045134261bb837d0a9134160aa8d0502f1341e3328b20849f014c1274d05897e133c195c32b0cc60042681c0610291340631885850b7e22842ad4cff8c3a167a67ec37906fa15a267dc427170133e62df88a1124129a61ed866314d1273e32089ce805300a41d24a15841a285267bc5c30c0111d621c811b08e933d62c185ee99e7014c1284a7394e60ff452282b711692a5633d865b152933c615b85ee99df171433e4ced8cca056453b832699c31b6c1a1489f83d2227a49cc65b127132d632d834f19c11bee4bc8cb515ad12e635286fb097133ae2de827d053930162628c0499d313642628c8699b71894332866319b5014602888aa99cf1ba41d74b958a722e5258acb1516a533960708b2295f3033c57c4ce384122eea4a1c3ab12852aa6213842b02192a860678aa086af0d5c5544473822a11ca670c67b182a19e42628cdf8b6a1f72195c2dd02aa0cac0084b4f844215bc46683a9169d29ae1108a6a99bb08841e94c6b898231aa66dcc4508b9336632d867a99af00a41d34cd58d3a1ee23d6c7ad075d08fe2bc857303a608fa669c5cd178933461ff8078999f1f441c687c4999b2e6c017845a99972f0c43f4cc983f20bb24fbc63301da27da663c00907492dfe21284648a6314c41658b7e998b14b457f4cc387d22e32660c65b0c6618ba408c8110f21075e16a81d6997f10bc05684688f4f0e0c3d34c838d3a220262fcbf518be0bf25e2c65b19050ad615a8bc4997b1a5c432410b8d8e042a120c4b11461075e0eb824099770eac3c541d7860e075c1924241860e0c9415a824089d713ac4ad4cb981f2200a65bc63306ae2392298cbe10a620b9265ac3f51965298e1c68a63138132ce56b85bf074a00bc4e54cb18cb619e229fc641047a0c1a11dc53f047532be1dc809700a9326664c8690995b134c6434cab8d3a1dea654c7d506a21e6a653c35311f53296185836a990f00240098c8699470e1c04b4ca1883a148264fc65d0cbe004a4b5c63512d5327602883ba99370c2c648823d05f925ae1d0896a92eb19744ba4c998a0a023a64bc661164132561d2807507ea05fa649c3a1041a2082648c1bf0362023a647c4150779323608b8b1a9917160c2fd4c898cbe14043464c8780221d1a53ec14502920454030808e8e27002400880130e251e263c48a7c990b130c6224c83869a19e208fc009023d320632e8c449733197c622423b847615e2089cb99022531fe2ea8c7d89ca1a4a02dc05b029131ee2808690871f12ec1c74c798b06178c2bb4c778bd214f42be49478fde1e0c1aa894698eb251c3c14c7390ca0cd43fe4c7186aa2f225cac5b90ac52cb631582350af22e545964c6f8baa2e82636c65d14f1318e2c085371306318c3174c6b89a63132634c1591899319e1f383b698cb0b541834c63846a2cb45984c61887a20444184c5f8462023a62ec65f18b731142b04c59869e0c9a62bc4d318ab13041484b2d85b22cb21c7c4c708fa0e3c004801107022352629c17f02ee0d1c0b14c5186661e6a627c0090022004c38f492d89a224b2626c0110012004c00a4c4b8d3a2192624c4150bf9311e004820e988b0e841cd83dd0022004c1bf4c438bc6243a620c0110026002438b4c3f8c6a134c2e5891a987b034c3c04c3b8d3a22122b2c39b0b9e15923a1c8df0e86116a4bfc5e312fd30e63308c388ddf004c3774c3985aa18ba619c0d30f3130ae348868f0a0a30762f3808e98270ecc2384bff90fa2d844324bf5807e010417e48e58d0223925f1c85f09a21e425eac18b0261229e28088a68aeb178c2ba4b13943e25043cf48bd85ba005213cc2090a6e22f207fc0ff04f10e3e07f838e933303fc4cc411f81fe) (ReplayFast.packedGroup 6 0xb92140cc83051e1edc34c81f310a21d44121886306fa20ea121c35509ae2a0460d42138b8a368a0c8c191068e0a3c10982850cc62fc42f0828105aa0b6c12142858322100c1a3836b03220a3c1888a2d1882320c2e28bac84271d4c14781910b3a0d1c3db86990a8a2bec047881d16020544414828505b6084c6c98326905306441a38753051e100c2ce808f02a22bec1b689f1062116761a381bb06dd100e0c881b71451084e047815118b106460c8834919050646597828f0d3215142868af906de19843a986190c22100c414832703222de434786910142167424e88e90a0e003c109828518f60a8a57cc66115f21a74440867b182a369433c4af999061e6443180df0cc21434482867b182a1f4c26e833b1ab2294a201c6610c3218446b2428f90762f2c1978699051e2014199833506621e6444087d313f20d5c3bc84a509ae218c06d89c0851f2f2c197869910a2208c3a883131b5e1de45d487990806218c06d838d06fa27046038af9051e129c2578ce088070cbc6ca840311020cf43e94ba997960cbc6d787790d321a745d488811b2a218a6d7c30f06d5365619789bf0cb618cc3cc867b0cf20cec690c4c115492f2e5e587ed058a1a6434e88811a420d4c46387d2993318ec64c4d3592b220ea690cd210ef21a74440869b17961fb469a879911ca2d044314d3592f61de2690c30f06d61a74440869906920d4c4028d7b0fa533b61aa89f888071d4c20182a1065217242db81591881100e07f84030e2e05540748d2302f1100e2018d350b9216dc2618c4097971a645e5879919da1de4184869d110227d462e880497970c246148bcb179220143e9832f058e231a676c753165e325e18483710c7a261c6488bf91a4131761a4836a965f1a6c441469990f61a64597422d845a317234cc699110216fc3188daf19621e6419988048d330cbc19f833d066a1e644028c970d32220a590c07300ea1c5c6ca8b2085432bec194827502d60a8264bc7d301fe325c6768a150e2d2cbe43d8b2f0f32320c6d7c5bf0c622eb41aa8da30cf13506218847f08b12fee163831a9377135c2df89ba965f21ec34d8d410f6e161434e88810b7e18c42fd860111062cbc2ef83ef18822f4c2488bfb168535066a088631b5b037c25889de9a8318d46a082e5119607743e98c831b570d4c4cc4d41858e1a7440288810b7e32c2676c7d306961d4c039807519da35026d4c4cd097a368c5da8c40950333bc6d14887820204b45408185110d2ff60d28bfc97f718745fd4da7897a31026d2c4c10b6a31026d1c6590cae31026d0c63b0d1d31ee31d85b70b9231ec6204d0591020cbc19e833f066a1f4c3cc8805037a132c07f8d350e2e03a46824d3580e634d26cfc4c91b3b1a5c4404d9b86960ca40bd4d998d2e220a6cbc65f0cba31026cac6650cc631026c9c881184a1a5c4418661100a362e163833505c931fe31a845515c62e542198d8a928716cc2e0800891cf13ec6c1838e91170eac63f44ed84420eac4a189db09ce15bc276860b0a6a14cc44582f90566041c4734b498c722d2266dc63519b534660638d1898df18f463749d1893a2742596c2c70ca2183a02ec20b00b9273e2c18b2d139d10e621c811108ed239e4f988e713aa105c350804b077536461f784229b1f0be417a818b021936366b082e48bd719742f54c5194de31426c5c5cb1b130f74009800900220dfc1c184549b0f178c5d04d8589ca2dea236c46d0761360e27d8aee9b03330c2a6473b859a2b8439d4985870e26126b2cd650d2206641934c7f820a2d2c63f846a9a6f198c69b4d7f977a21724a6c63d05fd1f0e309861912991e9e07f807500e61e9c3e18beb144d35f63af832f06a6268c3b04cb1869232c2656c4c1195925be32f896e9af70b1c0fc8d7986620b926bbc27d05410ca61a5832915f535d626487ad9a4e25e22bac6390ae91bae2358687169513c623e8b52875f109c3d684f10de222743758107075e11a23d6c42712b6119408387ac99ef161467b4c6d8c7a1a3c313830701f611aa4b4c63d0b0625a21bec38d1386033c070837d14c5281e2c18a06973311746368b990c5d2d2632e8b488a87197c251449b8a0e126c1ed85429ae710d421981629ae316141334d6f86e207144608c1d0c4e2db25eac18d0af509460f982508307060c5ea4bf788162fdc2ed4d6d8b821802642c45b190a11625afc0c316bd35ae07d84e508d534ee6228d3a98f308d463c4c5d840609825b7c6350c463172583c4d509863132334c501188912b623e8b06894f07f45b744438a0619a21bec4ad094e110c1be4aa58b6a2a926b4c49b0a15359e24c850a982712246094d6596f2023a6b1c7ef0c621faa60ec63d1839358616282c70fb1169e21b85010b4d357e2da8c4c9abb16d4551491f871a301c48f844a969b140c348491d923a172c5a64d5b8b8a1e3a6acc2c305cd355e0fc8b628a87150c3174d558852111a267c79b099e21da6a9c199093a141a5aac40916a92a060c18a809aa31a2c2fe4b55880e2d544224c1d8d221a3c27f8c1c91d31274474439381b20e4a1bec37d0a9909b6169826d12ad344e48289bd1a25353e2df86789a9b16d43c743f98b422b3454c402987f200a2558cab116872d0c2ae4d4b81fe1c5a6a4c659097a25e26a3c0e103ee0bb26a2c6a5124a07944c6472d986e)))) (q (q (ReplayFast.packedGroup 6 0x1fb2075c0e50fa6064443a8697110603ac0b788630976131c5198c4081d703ac431819110ea1a5c441821303862f6c43680e50fa6224c3cc824381be12d44e640eb8d2e220c07287d3032221d410981c30ea6120c4e98b0f1622110c5448c41011e177c2db827719fe2de2072c0e50486218c06f8799032221d410980eb061e252a075c0e50486218c06f8799050222040c888750426070c5148805058e0cf4075428185020394121886301be1e640618213032221d426886310d310a0643d81f90e2e07e4072824310c6037c3cc819110ea0d54268867d0b42154a121c2811102155412142818502090a38bc8810d970cf42a1c5ab16c5090e43d8543032221d426482130906070c5888da31136216c2da82428a87084c0c88875090607e40e188811a0a1a5c44189d3161e2c4462085df0a850396072887b032221d410981c306e20dbc185830f065e1fb445c87b68aa730dc41d40e581ca21b42a988630d9622043188a2d0b7e32c445b88048d97064443a821303861a5c0b78bdb1105154e109819110ea12040e1855511021a5c441863b11ce28ea072c0e510c6155444082818502154a2aac6350426064443a84831ae9154e109819110ea120c0e1869711062c3c5888c410b66177c2fd42818426064443a848303860a044408d050d2e220c4e98b0f1622161462087b70bbe07ac2a1c90f146a1fb2140c6350426064443a84830992349c44d82810aa6155463f40e590760394109830f0322255443a40e58f6e07ac4e684a501ca0bb2221c4ff0a4503ae46587b681cb0394440832f01d619f431885a115f230dc43d40e5865e05bc19e833f066a1f4c3cc80e5100910ee1878c5c81cb064443a821303860394365817e873b19843478691073a2844192832305ba23a21cec00f05b623a419342818426064443a84830c6a34ac4688716848710cc62042138502218c21d839d1106110c12183670d2e2204319867d042619ea221c39d11060a0443181911b3e21d2121c39d110610ec3bc844310da090c18487ed06de04141978779114a254c069875084870a04431839d1106090c6ce44438ef2064443a828110c620ec1d9839d110610ec23e84310a5210541b784430fda0c2432187b708ee014c07d812f14720ef2221c32f0502218c0c88875114a030c4708d9c873b064443a87790ea6110c1ce819f118207140de85e70f321a4c06984fb10da27d40968805020a198460e87ec8887064443a828110c6132426384bb1a0a31042ef8c01147e16842a1439d832221d41b7832f073a168422184f7104631042a1c5b30b6e150a411c5a10b8217242a1c87b1aae1f4a221c8d30d250e760c8887506de0cbc14088630886150c27f839d1b2e31042ef890f0d1e17f43f686110c3e145c5ad88a4873b064443a828110c610ec3bc8753083a18042fe85e7011e0e7403780710f321f4c06988a510460bb21cec40101520e7412e80668a87064443a8c010a4a107462044438502218c3bc819110ea1d4c219865f09ee2dac34988b30c7a179c3f6808f114a110c61942818a8622043bc80db1502278c3cc8805068e214414087d290a3150c440877908760cf45a0898f10471fb40f583090f6d1d463cc834710090a063bc819110ea036c2a1888115021e640de89e3100a05bc21e87530d960a022a1c77901b620ec44f832f0a8603ac33e86310b42301c43d4543913e0cbc0c888750ef2036c42888230ea2129426684bd0a86310443d85890c6d227e41d877915a62564402887b0692150c147463793c2112c6aa8aa103fa227a2a1c19110ea18c46d4443b8ef2290c43180db0a8618dc3bc8a4310c6036c21d87b7165e30944f089f1131d18de3bc8a4310c6036c21d87b7156221ec612863709df2784364898f094a13ba558c7791486218c06d86310a87220454085430f312a0619f84b513bd290e0c888750876090c68287b70ef2150c3cc80d313ea0bb440281eb145e1f4a2a1c19110ea10ec3db8c29100a26942a187d284871edc319819110ea13240758779141a090c3e9879903d6103a506c19110ea2a041a98d0f1b4510ee21d819110ea28346828633099203aa506c43b032221d450688810992290c2df85851561290e52188050876064443a8a0d1102132455587d3058e231c43d4a0d8ef2064443a8371037a1e64069875314192ac668089790c020fb46d14a438ef21d4c614879901a6064443a836b06922204506c697110635bc45287ec8a8706f4581443b90c62c845d4820b04061c5c0ee877901b6064443a87530b0a2284440816f0d2e220c52185b30b82310427b843b0a8605745068804914318c42df88a115612ea6590819110ea33e448588811b321de40c888750ea635bc5a087ec965f18c4516877901b6277c2528ad3051e2012590c77910f6242c69a4a81832221d41a9881d1a1e2a02140c28102fd274e0c8887513a6365a57cc1eb184a17343e94a819b4e19ea516c19110ea0cbc6d480ea93e3129407549498c7a25224d8c31110530b54192481d86a62f02365c0ff16411a664d883551b4619ea2cec399003a007c175413b992204ec18244a786a61b2a201c4a70db50a3e1a4863119b10a0607a836f02d305a419440eb865e19ec66c867d1b4620142e883310fa5039607280eb1a95064634c828f0f6e07cc0c88805058e0a043cc82858666) (q (ReplayFast.packedGroup 6 0x154c3174003800604ea0b4c00302d122060018c9890f7000c64b42a180060a8243ac0031b350ca600183288f4f000c3d3486d800634a2431c0031a5d08ee001823a8f13000c3c4485780063242428c00314f91c9e00187269097000c615483b80062bea411c00316110f6600183d88bbb000c2ee415d80060572402c00314ed0dfe001837e870b000c1c2438380060e0a1e6c00307991fb60018a7a811f000c04744f191d21a42209c633099213c2190c33b08250c7e1aa84d7125e2b7433e402380060d2c1f783fb00e605440b68a8d054609d4190831f0046023a3e9c0d31669099629e83d7046a09923dbcc7d18d91e660698779867e229234ccacf0895039634c80e48acf159c678475b9b0e03923abca0701c9126e2b3849a8ea72d240724751939e03923a7c96901c915d62ba80e48e97159c60747478ace304a39fcc7901c91cf648e80e48b5f159c2d7423b8476039239bcbb901c91bee37d80e483af159c0eb423f847e0392399ccb301c914fe29f80e48e632374072472b9916039213cc27901c91c9e64d80e48e4725d4072471b9246039238bcc6301c91ad64bf80e48c83310c07242b58ace0ad231fc85701c918e642580e48c6f2cc4072461596ba03922afc55f01c917be52c80e48bdb2c2c07245e9939603922f2c96301c9178e56b80e48a8f151c07245dd92e203922c3ca6101c9160e50780e48b032254072457f92ee039211cc23901c908f611e80e4846708cc072422f845e03922bec5e501c915e62f680e48aef17a407245738bba039211ac23501c915c631c80e48aa718fc072453d8b06039229bc58101c90f762b3858687af190407243b38ace1cca122c56704890a0e2be80e4850315dc07242658af20392075c57301c9022e2f180e4810715c407240438a7a0392020c53701c900f62b385ee8067159c1d9400d8afe0392005c6611b41000e01987570d3a1d2c001800b001a010438a80eb067e00f4452403380860034005800301161d2c264873f094a020c2c480410e2a1cc439e8033007a277c4f08637067607743a78dab0e05022e0418657008203ac045800d0006002c286869b171e1c3431985b50bbe20744718cb10e4e0cbc141859f0a721c5a041c00d0016000c02180830e7e129413283dd097a124400a869b0e1a0f5c001800b001a0104518871484cb003400580030086020c39f84a507de0fec26680150d361a0430082650e4616143a78737071a000c005800d00821c5447c80d514c61c6c0ee855284cb000c005800d00821c540758265182a18c435a874e84cb03ac044c32f148d020e26082648087010c3ad869b0e96000c005800d00821c545558727067600f40444043922e1d3c001800b001a010438a80eb15562e243934041801a000c0058083002a1a7434d87570e1a1a041aa804101ca0a040218aab122e19f43938c350e9d0a062da85df11c605d6308868e8087131426c83dc8083010c0208c770c72178c2be86151a3e305414041638b6617e2041c083000613443ab800d0016132c0b7873e8107224419781bd0106030c044c8a501d5020e0b183db07a20224041800300162c0403c8c5282c72c0451480890106000c00581630eae0d5433e8cd102e9058e0068003001628a4476872701d61a5c19b870d02c60f7427b83d70e6e1a640728a3503ba222c38d8553146e1c8a34cc6390bc625ba0b1c00d0006002c476833701d602241e7841d02c605dc1ff86990e2f1d3c379c1f914691a660758a370e4600fe2c28600807b030c0458089010600f401f80df01a623cc38d848311f9155612580950499154e020803d11ed084e029899a8323035c59140eb8e5603ac31e875b042606441aa872b01d618f43ad861b0c221a6c33d84d10e950646001800b001a064438a44438c36184448241918e5600fc02082fd0e5606440068554850313141ee426589a60f72075c443001a000c00585530e7e0a040c8872b01d62fd4538830906161864391874715a6269419789050e0503ae006800b000609940754443801a000c0058265002a288414042658e56010401f84430aa60a043958041007e099438d830b03860c0c53386191259099639582810aa6003400580030e7e0644020803d007e036c34c87230612099418185850c321d3c48f87368d33003400580030e7e1cdc006800300162d843a7897909a227d438a455385020644395800d0006002c2a980150d361c344988bf50e2a155618589f50e8d154e14084c90c6606443958041007e0b1c2a983030c4e19ec19783530e4e25e4463874e8aa70a0426481910e560c243918aab134a1c9a221c627060d0a060c8872b01160224041800d0006002c3ab82c7066a0a0422188f30d3a1a5c3a5870d17ea29c45b58309140a18ac30c87230bbe0f7417281dd03e607ac3a786f30e050a06020803f0501110e0068a9b0e8d0a0618582fc83231cac0458089010628640c8803f008231920c8c72b0c36184401f80410112020c0458a191a3a1d6c00581910d2e1d5c1a4867b131220920c8c72b0112020c0458a190322184401f80411a3a1d6c68682138d2e1d5a0c8c72b007e010404480830116286468e875b001a000c00580eb8d360052072c0e50fa603ac4408aab0426064443a80e50fa603ac44089650f6e2834318887b0c66218c1a984d10f32037c4a8830b13ca) (ReplayFast.packedGroup 6 0x2f22489c05d068a36bc3f48113056e1e5419f858192f61dd215bc2b7100228a4231c05d06a20a8419485c90b6e31a215bc96f10f201741a8836f10762894089836b066a2f243f481ad059a1934489877502ca206c3a48ae1056e09a413b8bfb08c621a42838105114a122c32f82f901ae031c30a82230299118e02e863b0a0231344b4825b172d0ade02e835106de20ec15b887312de21e42f38a2517921fa41b58113059a19342c082bb0a5a085c129860f0ada0be45cb829d08c616dc43485011899247616682f5062e085c13482ba856f08242e18585053a0adc2fd491380ba0d444fc42db80ba0d2c07f82db163e00523e7c217174e21a23a3c9ab053d1cfe58386f48e4f0f5c5db422d982208b41ce459d88e21a4c019808a8a8706fc68143c38a9214ac2968756865b06fc2ee405d8226252c02e83c30fd2044c3e7833d065a167439387b303d60ec42a3854310e51c9e2ce83b10e7d167608b830b0e4e0dc2196c05d07861fa418583c30fd201743e78113067a0cb408b8b1b10020b1c2ce82e4865b20dc089833d10d20eac196859d83d61672196c2e50586182c196856c8b3b21ec3d9450585aa2532196c217129901763ba83c30fd2044c3e7805d0f661a5c43c863d03d6044c19e89a505da20040698c110f2a08b641d8a2880bb044c3e7833d00ba21cc05dc5ab1aad0176089894b0b0a0f0c3f481130cce0c241b8836b045a2d645d88ba3011e20ec508805d06b20cb400a80bb16350f0e3e785050e8e1ecc4918585125a25c442f83c312de21e42ce88690c761dd431a82c502260cf44f482e703ba030c0698bf316de1e543488501123916763e785050e8e248c49683c310f21dd4445883687871ecc4b8885f0c6a16142a282c502260cf440d8749024a244c4348837075628d40ee81f703ca0b9c65f8d450d42282c38586b30dc632bc1c3859d0ac20f0c29586970ad225d615985da922718d42c282c5022610c423f8033146a244c0ee8bf30d2e0b9c43c80c30c76116c4a78c4492e3044c162833d136a1e542718a9b0ee9138e18784e2922710c44b586350b0a1154468837f0406244a496c7470f6624b4491496f8d2e044a496c11312961614496496594da3112496c08b113e1c8c32f896492471f3c089895510e51d1e3e783d5022514163e7892312e207740fb8113058a2434496895510e6085c424881b0b0a09841878775182e350c4348091129618ec4b7863b1102023c312865d16de14143a34971822627a43e7496f8bce32244b4c5eb0bce25966048c4c92c72de40474955867a1bca4a8c63b129524b610b8113125a252e34b8878925b0b140898575119221ca491c90d042e0b1408987cf067a1ecc4d0869710f215d445c88728aeb00340208574923b313462284d51819244e187826106e22e8c15c885691d3198444f4891808218ba43bc08b0d19137e29e8280822721dc44888e90226137c3e748bd969a023a26fc4c10cb218cc33d867712f20cbc2d08d5710e5044e43b889111d21f3c08984df0fd21dd445e892f0f2a242e19d897a917b1dd432b865b189a20042e28bad13ea1e5226fc7cf09be1ecc63888bd0f2923de1848c5c917b1dd406987cf067622f4173411391d21f3c43b88910226137c3d9459990ae0dc226fc633134a166440082c3069232c466c84df18d5227e2b8808b0d1d16664d288cb10020cec44f41138f9e044c1c38599189a31141fb83ed10e607e430088f50a79166608987cf0b321fa4485832f06761e5426b80ed036e05fc55b8cd68b33244c47b830f0b2a166433a837310ae08c415d49138cae0f4431989129217195c3e78633124619dc3e7892311ef261c6c88987119e24742fe41138f9e044c47b444f8a7a113a089cc6b09ae1e5419d811312161fa2491c5b90de621ca48ec5e1011d113e2da844d8ae617ea089c30f0226000c1b84113822618cc22d80e701de00541878909026a0dc2089c30f0c5a187c226844f120a05240308112920b187c31681bf022523de3e788f70c662414489cd5f0ced242e1628a35118e07745ca8872920b1f3c47b863313fd051e42b814691ef0c3c31986250c36195c32d8c6b189a200422a845d066204dc06180e701de0f3448988a50fd123ce319867a91db04cc09781a513cd23a6448887711cf0d4c31985c7155634fc33c4285858e0a12470c0d31265237631e8ba091a718cc32c8bd0913f26fc3ca489589223132448c8d31122225443b43cb8796278244ac7b310be036c44a889f13c21e5417484a506aa0b0c163867d100217145f58d5e91a7224442f887711a61fa463883090f2a31744fa880091a7036c48888a503ba0cbc4cc887303f21f3c55584a508960e3441b48bd86120b1c62e8800912321dc3ba8891117a1eca460c1dd05c922f6187885f117a1fa44c388cf06e21d4462f808f027208c4483825f0b0a07744398bc3106d22f61878ced0f2a242c523885e91370cec664489190ee225442f8891113621ca459c5a11961227e44a80df0642278450b87ce913720dc1c68c371386168406f879508820d5458c4891912a18c42df8cb110020b1c44882e4912b07740f981eb10e636ac3e748938c622ed216dc2db11792246197833106661f3c3ca85cd11f62eb45f486571899220e082895280af088416282f914aa062c4ce8c2d054e025402b413b8862))) (q (q (ReplayFast.packedGroup 6 0x344b7858710f1028e04c86d70581005613387b3014608843f480ab10d20d7400a88370066014c5b28774802b099c3d985a30156028c11087e9043e085c1ae88690c6a040c08e85a30156099c3d980a3043e0884081811310d21fa4321821706ba10c431a805d1092206c3a483a1104600cc5b288df0eea03ec08d80ad025e00543ca80c3040a14ec26d8c84823b044c1ae843108b6030c4f18697100221e468e80fb022e04bc3ba4103822621a43f4864306ba10c431a82670f660174424881b0e9211fc3ba80ad0f2a040c08e880101fe0b546998a790e7d0476089835d0c6a01742e18d8b13c6077406188210dea14e4583410386ba20dc1c383bd08a2114c08984150fd20d741d0882310d2190c218863500ba170c300855108dd02b619f80d30a622b6c099812f03021aaa051c0ab022621a44a882670f6602ac434835d020620dc23f877500a6168c12681dd049e06941d484310c6a01742e1884910361d2408e847b0ace02b42b58b850baa17f41e080a30186114c151813315c60cbc04c81811a661aac2988794815b099c3d980ab10d20d74081883708fe1dd402985a3022609340ee824f00ba170c40d87490a56182c301853510420e1c1de809d015a0b9c4f1832f067e200416d8794815b02b400d8a0b0dee106c17183e507c619ba2b3c35d015621a421882670f66168c0d283a9023a11ec081883708fe1dd40298113049a077431a805d0b8604bc06183c10baa15ac466852b0fd220841d08451104611be5cc894a878320dc13387b30eea014c1ae863500ba170c2fe8415077a0e1c41086f50a72291444a411d84ce1ecc055886906ba040c41b847f0eea014c2d18113049a077402e85c308de04742b585d50bfa10541de83871042188c346894a823b02ac434835d020620dc13387b308fe1dd402985a301f604bc061824d03ba10c431a805d0b8614ac305882105f20e1c1d084510fd20ef4411811b082a2e6431780150bfa166c2b3803d05721b32081c2670f66168c05581a507520d7443484310c6a01742e1883702061dd4029824d03ba0f041c383a1077a10542fe86010baa15442b5860b0b5203ec17c812f0fd2030c321882308b2253c3178c81023916a61ae811312a2237a1e0c4310c6a235c3a141a5906e099c3d981030eea014c02e85a30b8615bc1dd85d51891040e019835d015621a421885a300ba11fc4b58103002a248c29d82050b8618d4571863b034a23542ef8668834b3064102863515c6322464f89291889040e23f84310872044407386210c7623bc4ae87ec8157168c1ae843d04ce1ecc02e811310361d2441b8103024a06940ee820d040a00546c580ab10020f044ed824d0c1614d402582e505d20cfc07143c184ce1ecc089821704421fa40878d1d1295069641b83ab0b5206941c383b7012e0f020d2c1a50b52168c41b83ab06ba01742e1882111ae14ac31585690baa17f405182a3065e1adc30682e48d6f099c3d982210fd2085c41b83ab156611a21e0c2670f66087c2d1883700ba170c08988490e9210544eb83ab0ad22d2c3048b81031a1adc35783c10e0a1a5c27941a58b52099c3d98249034916a62d18837075601742e1835d13b615bc29585d510420e1c62483b6834b168c41b83ab00ba170c1ae83bb077210541c388210a562762081c5a308c2099c3d9883707560d7431a805d0b86151421e88490e921dd4243805307760ee41f083870206077400f882115c60e6458286bf018634cc37c81330f2a069420d4103882a014c1d58cf3049a0a9404e85fd0d6e17540818b4a8b4700cc41b88730a5a099c3d9811306ba212440d874907ba07cc6c58b45052a153440085a10b52168c37e87e90f4e093410d85fb0c0217542b483ab10d22d943ba872f113a122c4a586610bbe212c20f8c4c8f4f099c3d98873106e07cc29681130a9a1bf43f48d8b10020ed42b48c6f12451bf64cd83b515590fce007800701e50f663088b6685b70d7402e82db160e348c13e85bb07b20a7216dc35d00ba03fc6998635068a1e9c66d817f05b608341f9429b868a0a6a1f9c34517da20ea1aec3f30dfa1e5402e828b06ba06dc1b743f390be1dd437e879500ba044c58080db13c6118c40040a381460fca37ec11310be160625a833f0937037c4ef42b790ae08c437e830484cf044c489880104ce07746c542679226200415b87950b021f3c24d891310020adc3ca805d12d20dac0df80610532099c2fb80a88f9f248c02e849b0b6e1724626865f129a21cc4898801056e1e5444f8969061e0dac4678297106e023c51285e70a021f3c15d45eb96f2220224dc91310020adc3ca849b0b030c3c4b4449b924617ac24d863b0c7a1fa408982b70f2a244c40083390b020dc44678857144a179c28385fd079e108a24dc49b0bd7244c40082b70f2a27d44c387748937248c4898801056e1e544fa8775119e023c2f385eb0bfa126c1f9c3f30845126e491892d0a7a00cc4a6891310020adc3ca805d053e26ac4fa8775061e233c1b8825f011e017c09f8273144a2de400a86270c26189421c849a925b248c4898801056e1e5402e8bd90bf618042ef892d011e233c4b4c9f50ee92536491891300ba08242e185850d7233dc5ec85fb17760fb42ef8c4d117a24b605180a5053e26ac13148bd8cbe22f2491c96f10f1244e489805d068a) (ReplayFast.packedGroup 6 0x149e02586ae8a4b012c35e452380962752040c04b0101147e0258a8e87eb012c378439f80961aaa0edc04b13d504de02589e680b3012c02c400f83b6077409b86810cb2195c32d800f048e0fd41cf87dd0ff6145c16384a1152e0a1468881b719ba14241858aba8943036c17443f583b6196432b839f0022004c43685e2873f0e7c1fa83550cb604dc0ed81dd065e083a1f9c24908c9083e17282ed058e0fca007c51f0942148c32d87a3058e0cbc46081da800b0014007820e8a47147c1cf86230b0a26cc59d45218e6e08d44e483b08a3f0e7c0ed86590cae188c318801100262af443685850ab512861cf83f5944213da1cfc6590cae151455141db8c4618c40ed832f07ea196432b865b0c4618c4008801300121fec1bf83310ac6173454941db8cb2195c31186310a8a076c008801300120dfc551856283b7188c31885cb0ac60e1c09b865b03b60b9c30682c708921ff20edc5cb026e196c0ed82c7175a0fca0edc6310c46172c2b1839f026e1a0432d84a106aa076c28ecae50605076e0ed851b8d36070a28cc2b90bf9076e1f980c30c8a189431386231326076c1e6c78301be1f92085c037030e042a0edc95306be0f4c07d8319062e085c0a5826903b603041e644a18c4618c41fac5cb0ac60fd433e43f38ffa037c3c243038f222a6c3ae41d382ca03ca09bc6310cae196462286230a8a2a8c2ad8585026e04944dd86570cb2311421e86810cb6189431186310b7e20840ee84a108ba2aac01583f3041d04de32b8659188a1a0431185bf1042146409b8515027b1a6c072413783ba195c32c8c450cb6186c31286270c620cbc1a986711a4e117409e81370056083c0e983031b19146632b865b0eca32b46be85148a2f004c62345158b7e19f2289c0d5136d128632c86571022128414287fa89431a6c0de44998932213a24fc49f094218ba288c63b04ce1034238450d836a023a025c04b105d141e1ae869289ff10c43a9804112c913f62188b1489f711f4053846e89f318ec1338aee89ef06f433e44f581ca11bc2df85f310b6187c34644dd81ca19ea26dc46f08ca06540e284d1811e15f42ff44cd801a161a1bec04b06f9132e1e78d3a856f0c3c15b44c9861e1d42263c30f0a8512fe1898c50897b161452f44bb81ca2f8a244c50d0911071e28681c6895b143426e44878a1a121a211c50d0845120e2868506802b149c00a44818a4a005223ec523002911be290801488cb14a400a41c1838200520e2c1c5002906be0d78014836706cc00a41b5836a0052231c4f50029114625f8014884312f400a441d897600520e1c1c30029106e28c8014882711f400a440d89020052205c5170029102628e8014880f147c00a4405884200521f2c51b00290f0628a8014877f144c00a438f89fa00521aec4ff00290b6e27c8014858313dc00a426789f60052124c41d0029087e2638014837b133400a41b9899600520c0c1b90029047e2688014823b144400a411589060052072c4c9002902b60de8014801728a40de883b144a19845bc8621068e0c9c2f3800b1aa501fe1a4836e8097039400a804b0f5601fc29e80ad10b2022c2f78c230d2502b603f804b0f56039400a80ad0a7a10242038405089e047442683bb076e0e1c1c68841022a104c473876d108a1f1c232846b03f2183409482e8823b22846808d491889039634d811c809701fc203840502261db41dd83b7008a012c1c380e510820e345aa884d023e00542f18180823f01fc2f1807f10aa02b442c811f1b161fe433086b4823f13ec240807f0492047c3f680fb022e27ec3f0411f8c4a1ad2072c387101e0efc39c8409080e10f408f801509060394232846b0c1a10bc07d821f03e60784055421f85d2030c47e411f822a047642c807f0d3a179442a4115815a045434d8014822b18cc20484070906104c264884516fe1152072c07f108a10c408a885909f6039408b87ec822b1a5c42a81c30c66132458887ad15b1039642284310aa613ec3f6811501ca360c08f838f1941044e02983ba81572ce41cc407f823a2164055860b0a5a01fc00a869d10aa19544268631043e353c08987c7065e232c3d541818d3a215203fc0ab0a5a213408e8859030214d4304860b101e01fc39c84090816101c2028033105e2e04422863b095a2104172856f05ce2a6c68d83bb00361a8412480558d66015210fc11d10b202ac29688ff1099060610f87c704ce1e3419f818084cf26f442a833513021fe210fc33d06620cec42a87f90f1a18c4686418191fe215208ec0ab0a5a213405686310b7e044c3d58cb10ff218c44d2869b0f8e00541a98dab1a2607741424113815614b4426860b0a5624842c281dd11522a1a056c69710a902ae203840b0ad1017660a867b0b7a315200ac05d0c2600540898697113e21e202ec267015621cc3d9805d022602b43ca8181043e28bc40083390239087e055887304ce1ecc089830b0fd2069619f88b8830302b43ca8113015621cc13387b30eea05f60f9833f081d04760f98934815b0174580805d06a202ac08e801506ba044c0db883b0376118c0d6857d1746060437a8cd702fa35cc22c8487034a02b4644894a834b0a8c2fe83ed081906061ae805d160e3644524411d823a200408980150d2e23a443c411d8226040e06189e2815b01742db85c9189902ae02e80150b86)) (q (ReplayFast.packedGroup 6 0x6cc0474207886a0e0a100ca990cf1068631984dc8127121423e4059866a1dea026c69b065e0bd200fc69b0e3a0a843ae810512a61e14162857b13f60d8c1b08217003e1e440d080c3018e035c02c82e5065e01343bf8093026201141b786b506d606d404783910f360cf43c087c304ea0c8c15d85e1040217c412d829c840309d41318201040e1c540ae80bf122a1e3a1c8c65b097623ca049c059058a0b941978a4c809b0b143ae82e5065e27ec3c382ef048e166c188804d0262067c1b6405985421d7434d871d020a15ec1b183610342007c3c882e300b222e4315879680b31a6c150875d020a15ec4fd836306c21c740d080d70f0e072c06386a10d9e08a465d86ea803f0b1408284271372036c5158911025e04b400f88a3076a024c02c42bd99e6014c15e82bf035604c2150c97d07221dfc16281250d36070c21d830f05420dcc1e9832f06a6085c172878103ba35ec13085850f2d0e4628f890d0432295434b879b09861a6c1c881c3094e1e5c1d7c8c311710e46213871d0f0e1a6c25281bd08422734222878f01c20e1c2c485e30f2e0e341c883ae8a3f1a6c1af8785038609f41b744c38d361e4428f897d0c6a1514261462b8d2e1e6c07284a68a3f1e5c45c89e501860cbc08a897d01ca18cc545867a894f003c253828f0f0226943c244c3801e039456a8676892710bc083846687e3004400986aa86570d240ee89991626345c3e1885706dd0bc630682f108cd0a863d1876519da1e1213ec32f068a28dc3c041a1825a18ac0974173861208d439340c58cce0cd419f8a91101200843ce404b8432012c28f80c5026206842cd406b80d60a8a0b6c27d068a16ec14e4021868a03fc01083d107b60cac38680730b6e35da011c16d065100861a2802302e605a401082910cca056443a8073100a0c9a010c0ff00ea05ec0aa81510e1a00ac5468021054609d41f882938152023a0b9c023068a2f1c194883b02d6056413a8c270521008e011832905260fec148849309221e24011832902e6130a149c3450eda008c1a2832305260a82011c15900460a42150c3450542130a011c0ff02aa008c386476d81fe26bc151829d00e609f43868d0705210176340805d0cf111e63ac8681107e1db4497835510ce19f433c84a5023e18c443f837d03e61eec676847913811db641f85a10b7e171c43f87d703f20d544728c3710cd16361aa8c02898721d4261829109aa13642c644c3980a130c2c6c88502de219a2c5c58d0b162cfa3a9c5d5167d1d461d58cbf01c51d261d5852d071a33ec5158ba70ad2025c0c682b112be2fda0f3c5ad0b4a079c2e5401d803e007417647438c66039433b41678b42151412387e502ce17e61ee85fa8ab7156c1f685f88e7f20cc0598d7e8e7715742fd82b914251ce616086ae8e6f10840de87dc8e0b041c23446f984422e9a36acda10905191e1d880ea8baf179c047451d84ce11c2134c1b5038a023a0f6c00f12f1078e2e28cde82cf21842ea8a6a8167091c0b3886107ba02cc53585d50bf616842e388b10f9502ce432816710c214b412383dd106608843a08a6b15fe17543e585fb0b42073c0f185490916322443386470bae16a4168860f01660be20c3c4050029059e41981870c6221940b383d50f95061e0c3883283bf08840298213049e077c0f682bd057e04da0c3c1670f9607ac16282e5134a27a419d87fd10ca32d43c84167858a0bbc12386d510ce18ec47f886504d2059c3b8831100a60dac1b88351033e147409941678df21ff437a8b010f221a740b381870e091be65278c1110ad1b5666e87fd19a632f22c7c34705eb02b41b742ab880e0dc2134c86518e60cfc0058790833b02b4228848082cf06741b7835310ca2c040b38790839f17242db87dc833b06d404785e7144a0b041f28a4b0bfa17243ee416785161d044098a4f06e20dbc3fe86f9065e19343d782c713ea0b944f185310ee207c40f981e10196264c43087e502ce0d6c0ce808f144a099c0e7885c833b26b4163835d0d261754045822105f215ac07d8533033a2a740a58bfa839f170c2f38bd90bfa003420a8833075632720c3c33902ce02443a0881306b61be429887ae82cf0a2c19c864d059a1d0417b82f506320c5c0c382690556073c39b809101021b54138858f0cde059c4f14737842e1be43d7822101161a4c15d835d011d1be618786f88e0b1bdc37cc9f50ee11bde0e183708deb1a740e146f187562e9c10b8b5104bd198e31d82670d21075625d867a800b01042b98bf312da16cc331859f0c7200140ea886c8dcb023c2f085fa89a307140da84d08daf18d45f98c5a8d87087c20e82908d7b1af444246bf8b6a315a35ec6b710ce18cc34086bd0f3a32dc65a8c1b0fae202419789a28d7b034c35b88670c660c844fa83f90fae2f1440446b791121adc3eb83530b8e23ec43f80db03e60f2a35bc0db03d612841e5860b0b4216fc457887e82c715cc0b146b5838a0dba357c57110ed1aae0b08325011a2e2a338c21f083a1422334c6a5073d18ae04981aa8097012c47640578096015a276c04b09d90ebe02583ae8b9b012c39d43c980960f222e5c04b113916f60258d4280a3012c02845a980962e922d1c04b155d166e02588aa8acf012c361435b80960d6a0d5c04b035515460258ad0896f012c25b454380962b0a294c04b0dc9) (ReplayFast.packedGroup 6 0x18d415787cd0d3a04540e1845908fa10942728b8085fb01bc3de80c301da1de43c042af886211fc157863512d62d4c468839b0e0607b43ea8697096a327c3eb42af88fe0bf427e8613055e1f5425ac69d0d2e198c3eb42fd855e1f5423f869d04921a7434b85d708dd0abe23f843100de1ef431989f71a822d4c27e878101860fdc452832f0666147433f42298cce0cfc25a878083b7022c29e86930bde099c1d841cd82ca06043e581b904521f1400d80c30f96096c1578a8b0396073433181da855f030c3e5806f0f7a1f04392825b1516198c3e6888b0ea1096e03787bd082604543e6888b0ec108a606187cb0ae2022c44f86930c46189c309862515162e64589846d0ead002e0c087cb0d3a1f1403787bd0016031c1118535006627ec07d810303b7276c3e641038c76096a063c69d113e1c8c309865f02062a4a005c1810f961a743e2806f0f7a1f04392800b048e138c3b080d7018e1a8436781db0f9a10c431d8267082616720edc2c5020a277444589fb055e08a2005c00b03021f2c34e806f0f7a0b14333879f11720b943e8801b0c6a076c188814683b71f2c0dc80c302ca01bc3de87c10e4a049417e8d4101c6139424987cc830313bc06d80df0ec21e040ed869d03020dba25acb93096910fe2be82ba83b7076c3cf84ef01be1e0406d84e30ec1076e19784ef0b1610fc25984a900de1ef445c84ef01b6033c07082c50f821c940ed8d250c35076e3e8806f0f7a0b143e087250c1e076c17281e10d421b1434b87d70aea151c10b83b108c2363a2c5c32f00de1ef445c87d109de037c3c086970fae0d1c3df864d0b16003445f85868b171f0403787bd0e4a0b1427780db0f8a22e4067822105ca07845f08c1f0e0e29544fd86c50cde062c5548d8f0b1616c41f484448c37192432583f4802f005c00d824c85a30b443e445d784ce1f5a277c4ef15021e02277c6970fae002c4f187be896b002c3df428f930e233c2eb85fa80df12d430d87d70d2e1f540378843001e1fd2037c61b0fae1a5c3ea806f051e0c2c3b080db06121e7c3e8894109dd186e037828f06161d8406d83090f3e186c3e889410d920bb44f085a10cd60f2c3ea461b8c7a12d4037828f06161d8406d822d0f7e0b1c56982e9172607744cc44b5865e01bc147830b0ec2036c4ef8ad30f7e0d241a387d5096a1e0228dc69b0fad0fe60e18372851f01bc1b5828f0f02037c1fc428f851e0d543ea869d028d0fe61b5832f051e22dc3df428f86921f5434b869d0fae18f460881c48327064c047406f80de1f5c3e586ff0faa1f1438a879f0a360c2c3b0828f1626186c497878101a62d1c1fc8742851f003c4dd828f168e1e0228dc7c50e2a146a3bac00f0d360a3a28dc79f06e20dac0cf83550f02238428d87608e2b000c47b8c710ec21efc4fa87808dff01bc44c46ab84620712147c63301ca24bc33d8677051e1e0419784a70f7e27d421982c70ec20b9c08a8b5a8c37195c32c8a930c36188c312862719821efc1638613050a0ba43c080c3118a2eb2315c6330692305228fc63d06122ebc0e2440188ba030c173406f8c7a1f2c28f87d50c561c543938a930d3a087c12481030d561f4462285c10dfe01bc2004103843e09243b686250cc235443df83f702051db6512874784d21202355c89f121e14b42ea86aa8207040c22e406f8d222de41ae8269011e0dbc03783588dff18f434884e5113e1bfc61c87c5084a10c45c087cc8dff243c2ea851f0faa14ac37f47278cba2e4238ac51f0faa184c31a889f121e1f442ea852d0dff1a74355c89f0cc61aaa315c7cb0a3e1f5431e865f0d221a74160451f8d0619544a485e5121e17542ef851f0fa214b431585010d571f3459f87c48c5718cc5528a9309a619da2f1c631023e246a2dcc41316a515b655287428ad315a42dc856c8bc31a842b4856d0d9e16e615882268a3f1f5c2df8c3f17a62a4a165c2e516fa2d8c16482cb003a330a28ec65b0f7d143632a8d1f09d7348433c44dd8c622242264c22113f5130e00783550cf219ec26284a78b72345221ac0ad03722d4c27e83ed08c90f9e57884e70ada041c0ed430d89821964219885a85fb060408a81b908f90a861f3866e84b7104c46f41c5838a14341b842558662082e0fc82ea838b07141b8414786e20dac0568358805f00bc5cf414185821084240413981160ec414141358a521bfa038c3d107ee01c43a3410f93b62e9c29a81fe81cf0a84401400380060c3412a813906e1000e18681470006045c17e40038986129c0018135021e096c073820b0281039e00180e7094e04d407d84c904b6077443d84348987096c10184c910f6039c2538003026a03ec0ee8435886a1a6c4384435886a1a6c665443589d620fa001c0030869051e118814681cf039c483814790ae10d20a0c69b09b904d6186814681cf039c186887b0976219a073c0e70282130c09a84dd90f61c3209ac25b03ba21ec652832f026a095e49a8808826b096c1018257061a2edc48483710c22187c00181351735130e18684bb8d361bda253c30d0ded050612d820b005600bc12b830d086a24140018ccd07b2186417f40e7821e039c0a04147860a051a0a0c30d060a215c0a0425584b60c3412a82fc886b0c341b842b790ca03bc3b442a181f21e1212dc30d056e0dc20e0c413086218ec28e41b38382))))) (q (q (q (ReplayFast.packedGroup 6 0x82e2e28c1519620cbc1a9876500160b1c6be86010b0a082c3bb4393872625221e1c63d0d3a1c9c1c986910cbe321c124876d043e05bc3b843938e4e0cdc272826705821dcc643824904b21ddc2e085fd07861d4a12cc3ab0a8a14b43a98c090f6e0f7412c86aa866f18f4045875b0eca0e4c3bd86410c46184c32e865f0e9e321c3af839d0eee1a4c1f885a10b92002c19b81ef16c50fc632e865f190e1a741248d50873b00342e0855a8727022c32a890e865306f4643429b84ce1a4a149c3ab13e505ae2e1800a817f0d2431988e30cb618cc315839d111e3364310882509820fc205bc0bf016e11720b4c0e50cfd036606c85a315720e4c2a1413b8c66134c48d40ff8b0a338a011c0ff004620ec1948169055e09d40aa816b053621b440c845d0c4a0c9203ec69710f9019e34d84208057010431a841d0866019c1d0856100561172033c41d0cca0f3c402813b0762163c140807d0afa17cc13484650902045416d80670525121e2f685730aa60ec41404205840a002a21ac013001200441c04425867626d2104c2090015107e2ff8c09014b108c4298087014a24ac12243ff87fe06f426743ff95be047c3c743c7861e1bda1e1c60917010e7e166835f12ad0e4635c800a869b003c37d43459576002a11ac521046a18fa167c3630aa2166c167431f844223644668535026d0bf620f860085f7134c4ff42f1868a002a157c3450f85096e458800a84030d4c00541ff86a635ec00541d993ea32e20e6c0d3113506661a28353100d0626430887d063e1e5a0c0c6a502120e7a0bdc41311a905363b884130ee5050e2d285ad0a5104f636a869281a3022c39540bd8d361df2024c04900160d5405e84c509b21f74079886101a235ec3fe40f38cae224a068c0bd098a13643ee865706aa034430c8cb4817b0d5433e851510c235ec3fe89390c322fac0f1404986aa012205cc2c7078e09bc3298bfb062e06240a6404d88ba02e422b40498092002c026831e80df196c0078802809b24c40268d7b128901363198cb48093002c26b8165015a068428a83910c4a195c32c80490ff635ec389404989ae19f43198aed118a0ffc24080e913a205ea005c00b065e1f14037804d01e6047c05e87cb00920682079c04d00de02f43e589310a3502f607980db009a01bc3e2800b065e02f43e880c70b422ecc33e40f38ec2013403780f30f961f14005832f017a1f44667872d0b4219f425289c105c6298a063c0db180d02e62188486809b1f54026800a80df01bc3e5878101be06043ea800b065e02e431887d1199e112430486990a9102e60c087d500160ccc3df865b01be0cbc05c80c7040102e63e281810faa02e448f87d08173002c1978631017103465f8883b06dd01be3c0800b00de0ccc3df406f8f02034409e806e81a3002c31980d0827b002c32d80d1867e1f52037c78100160cbc19f87d509d63362005c0d10faa002c09e879e8017002c3e5806f0f7a22e43e886310986291c3c0413d80de1ef400587cb148e2d043c08ced0ec1034600581810f95031e2a28ccf11f102e60ec800f0cf1012632b8048812f0bec17882f8803712740cc84828017025c3eb800b0172031c3ea400b80de1ef43e288a501721f5404b87d701a2006c0058c3d0ec1034604b87d700de1ef416287c505ca229406180b90faa034412d81cd043e10743c08a9301a613e42ef87610f9a070c1d5813d0cba0e1c1ec868e827b0edc1dc8415008a00546b5814281a3034405cc7c5012e1f5c03787bd058a24c432a878105ca229406980dd01961d8400d84c101ca134c54985890172177c09e8da10f9904f60ee806f0f7a1f0439284ed021e0eac3cf81cb09ce0c3c0ff85cb082e1bc205cc4c109a61c8c54940978d2e1f5409e806f0f7a1f1415786970faa18cc00d8049012e1d8432b87bf017219ea157c6970eea1f52114c431082611620ecc4a7084214520d5c9e516be2cca079c7c501e6006a098c32f117103ce26b81b901a31a743ea40bd8c62130a025c131025e0b3457089ad05f206ac068804a809301bc3de801b0ec218cc02487bf01722a52024c049012f18cc00d876113ea1e0404b89310fad025e03787bd059a0d7c34d89dd0f9a104c21a4049812e012431a806f0f7a006c3b089170faa1a742dc87cd0762222c2a34049988a012404bc0970fad02e6197897b0699025e34b81ed0fa9012621983a1070e18d403787bd00361d8432f80bd0186114c02480970c5e02e440287bf01e624c45c988a4812f10cc03787bd00361d84020853b00661c0c05a89950f9a13940828b7a809301bc3de87c10e4a15c431d87cd020a0eac5b98223044a221c234812f012e10bc0248668817b18d448180bd03b2096c2b841d98cbe0b0434840bd8cbe10cc1d0863500de006c24385010c76128c2d3803309fe02f438181d90ae9006e00d863303da08a4197850d0fae1a6c08a830d154a19f2114c01b055e0ec403787bd03da1f4445c879f114a030c11487d70d360454545830d0ad908a6319891b0b422a944c883870785006e3ea869d0e4a01bc3de82af0f9a1f5411487d1058a0bf417286970fae07a4452801b018622e43cf83b1024a1f0408a893708ae0e1c00587570f020eac06586b1195d0bf602687d484530bf43ea404d867e08a43c0804d0fad0bf615783b105fa10942a38898884b) (q (ReplayFast.packedGroup 6 0x2432098c18f17a9005e162899f0442005c4f2410380061ec464687a2820319546d087931262217202ec88510ce0264319805c813b049416682ef15ce278c6c581f103c21302040c69304ce008c1a882f480471d7408287928033027404086970032008c0e18cdd06de0cbc0cc84e6813b006401182c500ae1034110863b04ce0be407d893e810320ac3ac80190046070c02b8461024a08841b7832f00cb0b1404081e105c9015e02b80650e8a0f54005881700460064092822111b214d4040833f0f26070c5804081858a0b9445281f108e9019603283d50015019604e80190046088408181c30e6a29ac41c85c310160a2c08a824713f6295446c80fb0316041c295808117c22c045278c9314de1fdc452835b01860244032409d8442040c41983d500160b1411081030046006453281c316021e2a02bc22100ae21bc081883c80af008c00c8221048e015c1e98101013a20d43ff8cb1065618c4319886b17862172080c1030fee070c03f405780ae21c41108103107d03662df874280af015c06c85c7001616fc2d08221020622c441c40d980461a04110874314d603642f181011066040e1d5856e820307b42528221146232ec2b740d9844215bc1d5883880af1a0404e80570cf218c4535886a80af0064011868100ae217404e832f026221ac0f685e3094a126c3c9409d8b4216fc2e3825b10d5015e08a874309ea16d42e282c1189d005e0f9801700ad008e34d888d0442027412582a70aaa008c466818b006e26942b3409d83d6008e04e832f0046223411088cd031600dc04081dd13320362040c24b0aaa0a9c04040d980161a7401185c3013a0cbc00c829d06de06dc42b84bf04ea201a04ec02311b214d43058221119a00dc67e8019024a229446582e505a2005c00581dd0d421b146c784ed0d3a36ac41e402394d6008c02cc69d10f9008e0118a6b044215bc1d488cd01f600dc67e805881330cbc1a988cb0015016632a824710720f74276886b0c76368445385eb0bbe357417e8712804729ac34d887e8033016404e802301b2088461788cd19fa23642b7888d006e03ec080852b0a6a0ea400c82a702060eb4029821303be077404c8843026e10641c388d71042158c24486170c6211dc4374137854e040401b808081330884466805919fa02742b78c2f11b214d4446860301b2151404c409d84420414466402380b2008c06c8545044230bc4668cfd11b215bc44686030a6a0266110803700320a9c0808099075a1ba437686a10a4e011c00b86a881330a9c08080370442084c0ef808100a6026404e8933077a005c35686e701b60b8c1cc83e90541020604086d880470364127813701b2093c0c4886f0066070444284130862209c02c821303ba03641108cdd100e23345a780fb03be0e3c23184770016210c31088d70332293c011839b188a289c534424f8442016412382ef049e209c3aa886511b2182429a8533185e2234466856f02020064153831f0f3602b4253c31106e10c7e06a8adb088e2b1c2558542849f016406c81ed094a23643048be70e7d062641e813781ca07b206cc059049e0364535887d0442236412382ef026e0f4c25a880281b308841238c2f111a233467e88d914d615bc01b8105020214d4299887d00320a9c08183ad03be03641ee800b15320244300835315da108a081c6e90dda1a842938017154d036611088cd020200dc535888d02060c7c29389b701b20622127c0590d2e1a7446c81378442182c296887f05f215bc07d8105075221ac331863b04ce13a200cc24f00322c92081c129024e005c57582a7026d0166253877b0d2e1df42678059058a088417c856f01f60ea4532877102062e743b54059894e0164177824706221d74056837306a2139e51b800a80b31dec17782470622016419e876509c728bc00544cf894e32aa261c01709830b4407144a794d61ddc253876505de091c25ac31118b9129e16289a1134a0d7c00588ff0ef911d61688b2887e309a45bc8a2507ca35421e1c5d106a629cc555420b8ee2082c3be872712c2168433e83cb19d2262a105c69b04a902f63b58255041602f21c9c2c11291057e231843708ea128c23e81b502bd095612a8aab001607b43bb81f907260d243b282c711510e4e12a867d0b8a2a5c0d087711556002c28a877703f2168461b876a84ab1dac0728771023e1d7425282550c621ddc57289c084ab1dac12a85b501ca1dc408f875d037a2a5c252867919621d9457289c1072614e43bb439395ca1dac3b889c11afa1ddc194c585168504ee38c868302760ca40de80e504aa1dc42da84f912e6161c3b983bf0ed62bbc30e861116861d243bb4329865217142da8c8705821db42e285b5190e0b041abc5f30d250ca632a89790eee1d0c33e8771065e1dac10587630de6002c1ab8a470eb904ee32a8329027616d42ef817582ea246a09dc32902761844500891b190e17dc160876c8277195434884e504ce0b043b98c870b8a04ec3b88427066e022c5c0876a866f09242fe4329894a047c3ae80e50ee2095427c8a310ee50956210832884170f0c3bd8655066e18f44a48727121e17541058c870a02296c3b98917075624043bb420b8b8a2eb409d875d15ca082c48b8aab0cfa1ddc00583490eca0b1c12a420b8b8a04ec5d6875d15ca1dc41c9865507de082c31889c50eed) (ReplayFast.packedGroup 6 0x35ec1cc4085894a02143cb80870eba036c225838d0f15021e3bf8785061e35ec25940858f0a1e5c043879d111202143c1822100320b342ea82f91b421e4c37c8105002d02163c280850e4e25241cc828b09221e3a043c7850f2e10f466e878303e60214100807904160b1c25040858f2e07cc1638d7881071e1447b878308761d7433387870e3a0d640cf80db168207f4096834301fa1b7203cc30b0965012e19786f506dd00f630c8a7e80570e3c16a832c8043008406c8c3a80430364442802110fe00f40cf836f018a02ec13782f10f3a27d44044021824a00ac3f884ed01b2221401e819f00421e7406989e306420d644044021807a067c0b484ff10ce18d441f812500a60364442808510e21d640b280c508ea008446581eb024e183415e818508cd00ae27f8867107e18d40b4803d033e20ac3ac80790f76014c0428871020a2ef4097800d008205b406184cb052210cc22e838707420ef420a809b09021804025816b1012201401585ff01061262042c4130b7211941c38c8e80f313fc433883f0c6a05a406c8885007a20ac3ac8585033a03142ac879d08ea01e451a81dd03ee229468c85291a8a030c095812705221c04114857b091621c40c183ab09e611aa03cc4ff10ce15643ce84750b0a18a41778169007a067c0928079010e021420284650902058c209846d0a1621c42c78123093a041414380e90e1a080c11786cd0c4218da074c0e911de188431b821713f501e62c28629033a18d403180790abe1c34103886301d21544209845d02ee053c2cd455f840608bc131455181d215422acc0d9110a03144bd44ff81b2221427f80d5150113fe3ce80d9110a049406d8021818a229401087f109db162c3dd422b88ca1204231848482db16cc006844c82d30364442816f10ce06e4361879d01a618d406c8885018a27d4176880903ba05b429483210f75036623c879d0d02036443380d502d221fc0058979067628720b4c03d033e0dbc06c8867065e156206cc03d08f21e740d386810a2e03640d0887f065e05a201ec03d065e031444284790d021e7419d8333001609d41cc880910fe19e431982af10ce1adc3dd855f0456108441f8291071a13fc27681dd11e908ae01e832f018a221423c879d067609d41cc833310121a0433c82af0c66219c35b87bb0abe08ac256455f87a22bb45228cf50c0108ae01e80c5110a11e43ce833310121a04197833b04ea19e430c8a53073100f601e8c3b08f21e7411587bb01a627d4452880911ee1fc2115c03d0d3a1af2010c2ed13c607ac0108808807b00f4433822b10fe15664ac883e845700f443380db0b0d054e1788bc8813f15f41198730807b157c43f856d0aea202416382e7101226943dd8585033a18d409280c301a61e740dc80ad0c5208a4438815302ee01e40438085080a027c24086010bfe359c6b485b308ba00f42ac871704c61fc410b810513f506761248d6c82a71614314819d02a6053c386853b04061b5a0cec635037208a42c28629015a35cc22e859b093a055c0ce870d080a080c04780630455166e2c2850b188a12042d984050dc915d62ba855f10fe161e2c3883e8b1716141848bb10389161e45282ed0fe2077449981330f7601141848d708aeb034c2c7879c8adb157c43f816b0016221423a879d01a6278c176880903ba0d6413482f1031e0a722afc54502d2157c3ce8475815a11d22afc0d30abd05a66bd81f9017620245b1888512760d242d0863302d11596056826f02fd158e209841d08c613f423e861104d2235401985828abf21fc45282ed03b2226c3f881f309c60c243dd455b88f222122aac2c51ac228f463a440f83d60cec207455182ae05da2a1c2a11579088e111821b0f4115060b38b448a6b0b54193819703ad0a260038289053d09ee2a0827b0b3d14a62c28bf289d310f402484e8819b10ac06684468a4f1e2c2d7875c8787195c28641df87ee0fec22a400b83be002a02ec05d00150206040800a85170f0c00540bf851602fa07fc0ff001500ae145802a89c3138400541478516051a024c28b009106660cc800a80e301c4005452194e6002a010c021001514761458b92839f073c005416d82da002a28dcc93001501ae035800a845b0a2c116451791ce002a28ac28b0a2d143640e800a89ff18e400544438886002a27ac55f00150abe157800a89df33dc00544bd897a002a276cceb001513ae50a800a89d332dc00544e78aca002a267cc95001509e613c800a89832f5c00544b58d2a002a259cbab001512ae5bb800a89530a2c58e44759602002a1fac28b12810e6e406800a87332aac005438f950a002a1acca4f00150d4e1458a1086a32904005434b94ea002a18fc927001501b6036800a84ef09dc005427384e6002a13dc27b00150a6614c800a852f0a5c00543198b76002a18bc28b0ba501ce039800a80f70a2c03d4079851601e2143c28b050d0bf645a800a853f0a7c005407580ea002a171c5cf00150b462e8800a84230a2c108429d853a002a151c2a300150ace1458358854f16dc00542a18b92002a13ac5c700150836106800a84df0d44005425b8696002a127c40d08f902be17281e503ee0b9c3268317063209bc14680af0cde038c6a284a909660fd20efc00f194d06c6187808d036221420c7c27500150626162895516e21e6a09bc2b10566))) (q (q (ReplayFast.packedGroup 6 0x99c3c9802308d632ec0ed4057803a1e5c00f87910d2617540458901024e32ec3c9404b803a1e5c0138783003e1e4402b87850096184c312865f0cba1e3c124821f0eda35442d081aa80af091c013878304fa0dac1b781c30621012e025879b004e1e0c00f8787059a0254331889f00ae08842ea809d01020be204ac04b0f3600743cb8cc5113d012e013801d0f2e007c3c886330caa145c05f81d503de0cbc6c64027803e1e44393804b0efe009c3cd8c610726048a025c63d061207145fc8b6c804f1c9c01382c10f1e0924133863d003a1e5c025809516f2188c6a885a1054222c411e8138812b009c13387930e4e0b043c78667003a1e5c134836f05661e2c12c8094809718f44748c11198a019a013c63d003a289434881c50cc20c243c288151b15007602580b70f361a5c3ce869d025618f41f880d90efe009c1978545003e1e443c3871d099a264c093878b0eba1e4c1d580530226346408483b907c20074055412b81b21dfc013804b016e1e6c34b879d0d3a007c3c887870f061334110827d024e1e1404e852681b3012c05b879b0d2e1e7434e801f0f221614266828f0f16049c3ae87930b16222c3c14027809602dc3cd86970f3a1a7400f8791004e1dfc6d78bc9099a1e2c3ae8783024e222c3c9404b81b202dc3cd86970f3a1a7400f87910b821e3c20e82c106ae1db2013c0b70f361a5c3ce869d004e1e0c31e83f106dd009e05b879b0d2e1e7426680270095049e01981c0809700642ea80b70f361a5c3ce869d0536049a013c22105de091c05b879b0d3a007c3c3809d0f0a009c2aa804b1195036605b879b0d2e1e7434e801f0f0e1c7439384f90f061e4c1d8878b0a8e222c3ae80d91b5e1dfc02581090219036605b879b0d2e1e7439387830d3a13e43c985b3003e1e2c1d8854711161d742ef87870bf616143bf827d044202743c240b7803e1e4431a85450cce003c0058ad503da32c433c8c61065e1e144d282c70efe0364172402786d605ac00f87910c6a1ad41ac81c304d206d4188818f06960c8c270829d0cca34dc0b0802713fa02da093c0230991048e00f87910c66246c2da8d5a821b229411084c281d303a423440fd891a12dc1f18c6681b30774294408382d617a2033c26906b1007e04180670efe14f400f879d0116302406c401f803e25f206cc89f0e46197c3c740958116227c391865f0f1e0a8419b406780ce02540f5801f0f3605ac04184cd01371a5c3ce4095803e1e6c04a84a105ca012c3ae4095803e1e6c30680950eba263c3358be680cf091c00f879b0f2e2054033875d00960b9404ac01f0f360b144cb878280cf036c4c78acd0cda278200fc08300ce196c00f878307ae0b541a4817310521dfc6528a030eba137406d8797102a01461e585a11599007e04180d901fa1e7400f806701360c4c33387870e3a0b1445c89e519ca036c067812306c20d8c04a89fb059e086435286db06860afc12880510f1502560f982f3021a30b412586c7012a1492091c90d0af6086410e86a50d4e1b6c38586c70686043457b81310bb21a24301864f115e16b42e540fd8106019c32d889e803f020c033865b003e227c3ce40d98f2e020c318843d0699026e3bf80670876019c16283490626199c21e87870e3a1d7418180db05d207744cc836f0f2e067c0fc812d068603f4201406782461e5c318800f0f0a0b1c033832f010610f43c3871d0402026c3c18135146e0b9418182e71a36351c3ce877f03ca030c2b886150afe14dc35280d90e7a03ec16f8bcf1179048e03381ff0f09019e3c281230c621e5c0418d7b024e1dfc1cc8275089e1484068878f00ce1e72093c2c703e612843ae8d7b0256049c03c878281b3020c30a871d05ee0d6c348809109ca220406c414f957e086418a81d08257020c2f2879c824f26b40f982c705d2110406784a119ca35ec3c3871d0ca22cb400f8953157e14bc54e86a715d22c9a091c78502461e74093812b0f0604d6166835f01061e1c38e833107a60e7c13688cb1a8e346c1358ac51a1504ae093809b0f09049e1cc83c304ea148468886788247020c32a86af1a3e19e460a84911a9904260f082c905c903a60c6813481b3256c3c9408381061e6c06c878501d20cf434e86970f3a04244cb8783146e0f1c3bf4109887a1d74181898f0aaa07ac28f877e81d303643c280830f360bc4074869d0d2e36bc3ce8bc90eba198433183590f06036c0cf8023025903a6041879b0d2e03643c2877f05e2020c3cd871d0f3a03a408487830032132452a85d5026e062c2b3804b0eba020406d8aa68213198410a863d0212075c29a811b09e103a606c87850f3a1984041879b1a3603a40928b410d3a1e0c31e86630a6903a63ce877f0f0a1e1c38e875d02121e0c16280e905ca2f8436f41098cc220a418582b50a0903a600c82210992295409b806502120d9206cc0830f3610f43c3871d097e362c16383031536346c34e81c30d2e264c3c183c70efe1e2c05dcbe10032088452a870b00ca25d42c889da81370cc4163843d0606268c001877e8107026c3c2808300160cc416386310a8a10f418182e5134607743bf830f15aa1614147873b04c1026e04186310a8a2b5465840858b0a2a1a041c797010a0c4c04d843b11ee1d742aa84a103d207e4041409b8f2e20545e1878a810b1e143cb8085010f) (ReplayFast.packedGroup 6 0xc05b808113461ff2040c049010e007409880e50402000c04080b781a20084043801d0b6a195c3a187af0f62037c05b87b512f212944e6413181ca08041a4832f010e00742da86570e860344010813102721e843f280df0277021405b87ea8273021c00e80e5065e0d2410081310272037c6b082e6827316d432b8743026b1ebc04286f310c104c651b824702473584080c91905c903962da867d06de09a42048af48133070c5114087823e1632042c5b507a214e431883288093021c04281010cce01241cc800b037a0ffc04c871301be07cc07382550616279428440498202199c024832f06760ffc33e4049810a07ac08080e50092039c091825481cf036c1e54049809202640f6867d0692039a091c0870616040417283cb01be1552072c9a3010902660728736810f02140808099037a13dc5d681ed010e0cbc1a4801d011206f40f683991402092406881c307e61204206850b03362f74079c3f51b1902660428101013207b41cc867d0e260cbc1a481ef126a1fea04cc6f701ca1cdc33383ff094a021412a80d5088e183404c836a810f18643138676810b02140de8101175a007427b834901e61e8c0de81ed010e1ed2079c1ed078e02260ec8254810b2af4080808904aa02141a483550ff627d400e40858dde199c33e8085094a0ffc07287370e2603544e04057865e0d5402b88a48113070c0798003061e33b43ee850906e6022400e410184ea2a8c0808255026a04c45f281f9058a048c37941318b8a0024009801107020e1455182750b42099455e81ef026104d65518c3504e904062e280f303c62a8c13a85a103f230dc37740f381ca04543198d8881a3040406885a10b8a09d407982c1154607e409a82550386264c3778be50de630dc056413583f204c65b1869f0247128405640f381e6048c3b640f381a209d408080f30276108407287370cce0ffc252812781aa043619d89de81e7040406885c508420024009801107020e0c07285110261034608086550cce1d0c0688135094a10841ff87370cc60432068c0d1038619543a181010cce050409384a5037a0ffc39b8013001200441c1838101be14444e680f2824f2944068865512f21db41ae808f0bfa1804045898707b9034632a8743027604e4528826901a2049a095c9f50f45034609d813914a209a40a0812b0caa1d0c0808667037a0ffc39b8abd007e034438986ef178627d40fc835901f104e632a8101049217943318135077e108407989490dde222c2844135880a195409a412b8caa1d0c080812b080a198c09881359236048c308835d12c504c633384a508420ffc0868736825704ec32a87430202199c52882690282049c0de83ff0e6e1bbc06a8b6107961c4c0f5800a824f1db423282670909048e32a86910d2618442f9891a821b28c407941018bbe040434941038a821eba080c5df0b6a17f42da8655077e05d2079c421037a313a076c69b045a008206cc6970041031620e8abc817f1ce401040b783f20cec05b87a90de60bac3d082c711e2040a05bc30f097502ae076801c81070074103886280bb291c013c26f003900860558027004221fa013c05d0106002c4424021804e219c05f801d01be02dc3dd89e5004102fe041855a80bb020c442805d067611e400e405d816e1eec0f58a350041009e01080b70f76009c43f8083110a10f402e80ad1171009e04188850c6602fc1978026817f02dc3dd8021058a232c02ec083016e1eec21e8021058a0172041c0b70f76049401082c510561d6406288b9146e0b94452887f03ba078441f80bf087a18d4041810d019602ea05fc0b70f76031401088b910fe1a7451b883f0386229406182c505ca0774092882b0eb2219c5238d1b02de007405d856504de003403984cf072102de1e3869d110a02dc43f81ed0b0a16fc187803f0bf60fbc05f830f1176108a05fc2b90b3102de05b88670d3a22140108479003a10ec4048333148d02de34e8885016e080401082c50d3a2214274801d0876202419988c6816f1a0431986790d7e19ea056c33b013b012400e409583720072010c0210f761fc400180aa80431fc404a802101361df204ac0950d3a008444280790ef9025604a801d013a1a742ad409d813a02ae010877c813b02540558497013902ae185801d06aa0fe204ec30b012a007461489a310110256010877d012a026e18586f6812b00843be8ca5067607ac34e88850692095a040c0df0641015e069801c809708dc13986cc804f003c33d80f318ad008e056801c803f03e40f98284803b008c3ce801d0d2e007a00ec01d0f0a008c3ce834912f9007600e8797004e1e6c0ff801f8f36007c3c88633009619e433d85b518c1012e3cd801f0f22195c6888c6119dd009e04d8023803a1e5c011808b0baa009c3c98cbb1201008e011805700961e1202bc057079e008c00e8797003e1e4433088dd0d2604f43158783032a06241ac40578046009c00e879700ae1e145e688dd17421a4c3c1862100360c9c19786f305e1015e011804b8d3a00743cb801f0f221e6c0258c61010d012e32a801f0f2218cc00e87971af61432013c63b0046007c3c889a7004e015c34585010f1e012c3c2862b0f361a74011405780461a4432a8966809700743cb8d7b0626008c1458966804f118400f810112cd008e025877f004e1e0c1e3805709ca)) (q (ReplayFast.packedGroup 6 0xfec2d084a503960a9c2608713086a002400980110dde2af40bd83750e3e0cfc33786450c061814324864b0a9203a4045826e8397025401883fb0b42129418b85970b2a072c43e87b510720d04137803302f621ac337860503f72e04272819a8397025401883fb062e16242cb859503960d0425285a103f226a2074c3ab071603a45c041cb8b4200c43aa8827107a1ee413780330a5a05ec4378ba707562cfc4b081cb0562176c0fd870b0da21a94113842f0e0905ee08b816d02f50aae0b481a085170f04145826883a7129420e81e10936219208ec0310b6605ac1fd80090026004456f86ef02de0e0c1bf87dd0d2e025431a819b09ca0f0408e811708b6313c0e98b8106e20c3c30688cb15790a6e3bd887d107a0354603429182fe0682147c7b900321fba137c53d02fe00841df85fe817f09cc05f817f04dd0a2e0c2819a850f05dc0ba871284fb05a40d5427382fe188c0bb817504df10d4075426d943e2442135c23b011605fc34081a084cf1d7c4d2876484cb1f7c3f287eb12b21d8a12dc36b06de215c18842598c662cda12bc1c1016e19f2128c1590429093e18781b706e506e60e081b90cf908f625284b1038219f211dc69b006108de08a80ab012a1162116c69b034108ae0558d40845302ac04a8456843b04c425a41df8862077c27e421182b20072107c043032600841418117076106be23e84fb035e023a105c2a70bf908160c281a083ff1754045852d167d079e30981c78c22060c0d040af858e02ba0b2c165038d078e0b284ac82f30594159407782ca01da0b0c16502c100760bc801c835f06bc00e411f823e00720f0c451003906b60d6801c80db01b400e417182e20072039c073003903c6078801c837706ec00e41b7836e00720edc4d70039075e1a7801c83ab0d1c00e41c186aa007203ac075003906f626a801c8373136400e415982b200720a8c1510039055e0ab801c82ab055400e40218d1a00820d5c69100410686347802083371a4c010419786ba00820c9c5770041063628180208317140401041898af200820c2c5e70041060e2ef80208117022c010417f8ae200820bbc65f004105d632e802082db18ec01041698c7a00820b1c6610041053e169814e81730f1405c415f8006162a0aec43b065500160068004810b0f5c042410b80820e72058c0b10215056e31982fa80970814025414980062ec2068c53901a10506100844281ff05ac07f413d840232a209dc61f0c220efc2058b16812f041404b4139855a2a7a09ac2c10041037606e80cb0b9504ce31a83d1099500de01b803913f61ca2098c25b0039046632682c71581045e133802081ef189c4f7405f81ee017c4d187b481ef1a6c31980210d020bec1b883a710ae04fc1ec8b78813b034c06d809c81771a7405d8803058a299406cc58f003902ee19a869d02de036421e80f701762294475893c81ef0bbc123836f06d623ac18840bb8176218402ec32f058a0b940f5805c81770cbc16286830e9a207c41c82e5119609bc178801d05ce076406180cb0eee02ec08a8571011611945458b790a0e1014047407d8d3601f207ac433022a107422c40ef97d60072072c17f0039034618c851a818318d438d83a1008215f42b98269188a10cc20e8601080a023c16d847d022a104c22983b101a20f5c411823b0232127c06040d18622071203ec03100f902de262801c81130b5469c4087806220f202dc0ef0616016c0a485dd004a186422f407f831e01ee134836e80d309dc2cf404988c6093a018c0b704aa012432c8421010e0e641ed80d1003a034c018848500d20d241b5867d0cf61864308803d064a12740cb84a9012611bc183819f0bee0c440728133008a0cec52b898e80d302dc068801d0092108408b403181a2007405b82550092196421081ed08c610dc25180890062236c3f6840700fe0762018c0d100920f3c21083990112101403d84370cb2118c25181ed010e0e8c05b80f501ee0d240ad882911ee023c13f821100d200c40ae40f7811201242108659010e02dc12a80d1003a0e640f6815f05560c2407b411784aa07b40ec4089811201242108087016e08ac0cf84370cb2118c068801d04aa0e640f680f70a7a034c09680fb0e96184433d834903b102260248421010e02dc1158269086e196423184a304aa034400e839903da134401980f71762236c23d86110cf60d2404440f781a603dc19087ae81ef0cec50f898e81cb1f9405688a481a30d5417a40b7838602dc1aa836e816f0074024842107320cec05b81f901a224d407c40d183f20cec1a4867d0b422d8a05bc04908420e6419d8659010e07b43338861016e200c1a4843b0cf632943da8a371ac502de06f833b116d021e024842103da021c08a830c810f0954024842103da19640d08349125e076400e408585fe0c0411e8192810307ec0f34049809216d432b8743010e007407283490102095405b808503b102de12a80e504020d2404385b50cae1d0c00e8ae513ea0c843d140b383de2f0a040c04901020f442da86570e861ccc22780e504020d241978087143e083a040c1c30092021c072820106920cbc2da86570e8603440108081081a007401980b70166291c1e68d61119604ec3d040b38fca02cc09a40b78c860c2c08b8439028a2d5c07b4081809203941008349065e16d432b87430262) (ReplayFast.packedGroup 6 0xdba02fc2c5005e21f419e805e81231ddc162802f10fa015419e8a9b10c101be01181d506d9016602c8043036e02ac08a809504521194545847d07da04d438981830276068202cc8610fd600bc43e80550d3a02ec3da830f1b5e07540a34055807a010e0178058807b009c0eb401f812a0454055801e805f010c0178777007a1fac47b8bc903b2070201ec03d10c20244017877700aa049c48581c0807b00f4021806f0fd623dc40182c7179226d40e0406f805e1ddc5a0803d80aa00f419d8a98807b0cbc02a80910662200c6ae80b719b2056401e402f8062010c02a874d00060c3c21d87eb1ac201bc6d782010cea19cc0d8886104d617146ae843310720c3423f82e5080221ac0fb8387074e0eac01783b7042e105c1f341b1808636bc0e082010876000c6b084248193062c0d5406f808610ec4018333041d010e3da80c90122287c0d88777131e218417282c7100601bc20780428363024450f80c903620d2449a88028363024450f80c9146a32943f5412784b23572064c055065e02440568a1f06760cc4401806f0192128416287eb04a23572064c0910662200c19d832f00aa1ddc0db8a830fd609b40618d5d016e0842048ca9900ab049c064843d0c6632c41e18803015a0b1c02a805f91961ed202ac0c90c6632c409386570cf2070402a81d90eed015606486331962200c16381270cae19e40e0843d078602b43a183d100060c3c3f5826b00aa21ac23f82e503ba229406181b100be131c12f808f0846146202ac125048e0f4440f874d0d360b940c181f703ca17f420a88a51072108c06583ab01221a8402a83ba81930324018420f865e093a064c8610192083c30881270cae09ac10e80df038232943f5824f0f6a00642ea822c843b218411e80c9024e0f6c1e883cb13be0774197867d194a078c3f58215049e09b2064c861024e162440f874d0eee24f4018823d043a039c0f281f701922ae422585cb071220e210ec03110c21ddc09383db07a208041cc81e3042a07740734215854605c60b8836e841f049c32b83db07a219e433b81c103c600c2093c12710c218cc107871309a619dc03e8680824f083c38981b9006212c410a877713ea049c073880305e20e640ee83fd0545085606f83cb13be0ccc0ae8802841f08ec32c820f0cfa19e424886110355083e197803104ae2f4c6d68860841b04d413e41e1876208fa0efc36f07ca17f20edc5d50032022a0ebc02306dd006e0b1819b034205b400d41bd837a01d40724151864e054404741d3820a0be20dfc08b1812044a0d9c1bb011d061e0d98187011d063e0b1818e821b058c086418f82620544193415583060aaa08ec9350ec9044e0bf808b04e604f2078c40d032e11ca042c11702f6066c1d485d51202022a035c1170355016e036836906161dec1a88163043a08540aa81590ed22b7c41e805b17fe03c463080e480b70834171806a805700ac08985dd00061ee416a880705860cc4465402b8bba0b5c16c8769023a00ac02d8085022900ae2ee886501be00ac6ac413d81160682089c1b7022504760e1808587ae0c2c34d808b03420dc431381bf0109044e185813d06e500ae19d83330056201a086c18f0649040e00183090ef627d43e98847100d03a609e8073096a1da416e8155064d037604a8413004634c4072401f803e08a2040c41303bd010e31981db03ae19ea00fccd701c9004e00f8013013615141ee803100122974147401f80621dec00987b9107a02cc432840f0129004e018801310ca15144138755094a20f4074838d088a112c214842b01021102009c031043e107456f85730012040c018809500261dec018833b01b9004e0188095043e107456f80090ae620f419d81ef00862b2c10b85fd082a007c009828282071cac3dc40dd946e02fe04d87ee803f20f41d483b10226007c3bd401387ae28dc3f740098062004c0048bdf10fa13042d084a501d2025419d8d56803f22e400f8c8d0fdd002634b80088027002434b841d00622194004869703c210742d084a5006203a40b584a501be0432008c10310c100261fd80090b6603740e98943002600441c2820f189e047405f420f822e066a08ec0090b660fec0e986ef023a037421381fa823b0024018811d17be1074432411d87f600242d980dd02d6074c4a187dd002600441c280950682047405fc00d017d047606e811d0011074e06e849103350376004816b006217542f8808b01ba05bc2d9816b07f61684252833d03a6250c3ee801300220e1436b81dd13d9074e2488495083a078413e87e500321ebc3bc83c715c903765ef81e10676074a004c0dd0012083c43040dd80120374419820f806212942d0816f01d1073e0bb81750ddd00560e1801481bb00c425285a1001203740744015802a17cc0cd40dd8b4212946848227071a0e2c3a0820f0a9607e40f481cf0916124424a81e104fa0cfc3f2866f0ef2192406e420f8b42129430586031192083a113c5a1094a2bf42a4854f0c0607e4107c66f039e0cfc0f040e9907a21f4432838d15f9002601883fb0b42107400480e9107a2b7c260887d0b2e16540f781cb10de22c40bf820f0042085c272824d115e153c1da8a088397045c0b6802081d303a42528009012a0d042d0866f0c0e232a074c009012a10741fd82a70e260cfc2d084a503e626a2004c095083a)))) (q (q (ReplayFast.packedGroup 6 0x1a0400b81f312c216840dc82570fba05540b34017802a01440f98bc3017a005c3b1414d84d6039c04e8079048e009c13a8c7503b617e2073c26b02c2027400a814d0f5e1d7c07381dd004e09d410a8398829b009c13a8399028205340be81b302e20bf20d9c027036a0daa0b0c26b02c2027413a81b904ae071c55e418d86de06340d941c7830617e20dac21503062fba0a8c1ad036502760a88015013a004c34e817f011635ec40381630341054604e826a8167189c0bb8411090502b6166835b0b7902760598013002a027434e877b1af6201c0e6801b82c607540be836f0c4220940dd83250036054413f8352813b0054059809d039a02f45c48762813b07e40da80e7015a027417641b583f2070405e8c750de60cc43b2817d12c21844459417d82c60754017836f035606540d941798ed6242c3ef414d8d020812079c16d08fe071a059c013002a02cc07981ef0d3a20f447a86fd134a1fbc403817903aa3292079ccd5000603cc5c48c0a81e7000c127832f0de6302a059c14d01660714009801503de047419d8247002218cc45888b301e502ce0e08247024a0054652855502fa232c05980ac829b004c00a81df0d022e240a681b50f41053600a801303be05344e38b890d02000c3f2815b03fe16844698509030617f44c3842283ff30c400a414d8f522e240a641df8382058465287a90e4215540fc837d015a0b920e3c43116e905e60b48189194a00bc0bc41c58d0206d61558199830a0626185859882fb070463a801503f2070434089610b42005c0dc82570cf2071c55e41618382093a073c9610b42039a0a6c0030fbd051e1ca81fd11e9014606d8050828705b40d0411d81be12c44f040bf80a62ad456540858d3a004e018801280f7062414840138026015400a80850fde01ec05f8b89018b008c1b840bf80f6021401e84e306e2070c0ec877a80f702143f78015017e2e2400a8013010a1fbc187877b017e01ec0ec406b82da01aa05fc03d0153008c1b7832f0de5025e6bd8806810b004c02a8013002a02fc04281c50dee0dc40c2802303360f940a385fd033604d410580a8810b00540098097061e00f4042826906ce06140cd81df026a0a9c054c2a1190e1e642844085807a005405f80f90672193418781b1015211840b68117010a06ac0cd86250baa24041d4847104ca0764523814c815300f418780a9018a066a054c1b1002a0c3c1b7803d01f21394054818503b21dcc3b1876b123a0eac5d382f308d502a60cb830f011e101405480c5802a07643b981ff0ed502a62fe85ff0532097405440bf81b2025c03dc16305e201fc1b78325036a188410e807a812f16ac61881b080f7058c178807f064a0c8c16e81608027005408e807b012e02fc13e819b02ee05d456f8013030a09243a340bf8f7205f43f7409780f604743dc8097134a201a04bc11d002a01ec05f87b9104e139408b886f0eaa025c3f7804303fe20f204bcaf703de0414249809708d6119c10c82210c1210b4457854d028616a4673407b823a031405f803d13ea07640cc816300f5031605f811d0f721fbc062817d83b6066a062c7ef0f72209c09284e5022e21bc0828493007a129c0628bfd033e201c58685cc823b005408e85ab03f2089a09ec17f0279047605f811d02fa066c01e818500ce04aa0bec015007a05f41ac89f501f105f609a826907ca06142fe820b0a85047600a80bf02fa00f2062c16305e2138c03f89b080f70d2c03d40bf818a02fc08e8015047e08b43af423f818a070c11f89930f4108fe08e8015045b07bc3654227867a2d8a08ec0c503ce047405fc0bf0121079e3d0809b0ebd047606281e70ec600f408e8269044e0a2c0c282ab0336184c312817702ea106c1f28455190e0fdc2fe411d802a07cc01e833f06b204720f3c01503ce07cc19f822c847b060c338422d83860dbc1b882f1061636320f3c02706d60c2c63a40c5818a02440e187b9075e0052062c0c512aa0052062c015018a1ee404881c3075d064e0bf8175032606820d2c02706dd031611681a50ebe070c08a823103ce066c23e81830189079e1188135157a05d407b818303ce34b40d04231843e0fca116c03d034a16043d741a5834a00f2113c1c304d21dc40c282430336045c3b941a5834a00520c7c1630355007e011801e826304c40c7810d011d087609a81aa84230b140e98105042e066c6c284de841f164c2ed41cb806221ba090c1750306072a07bc183077e082a05dc625039501460f98050812309543bd407d80621ee202fc1f3071a2df2021c163055500be0b18204802b010c03e8015005e015618483710612000c0b481b504d208c418282ff01ee0b6413e8117024100be3f5802f10fa015419f88a5002a01540698777061e23ac1b8401580aa1ed400a805f0136103c3bb405f8f6a005404d877700aa034c41c81d9126601660cf8358802b1fac017887d00aa1e643bb87eb0f6a00bc43e80bb10c223ac08a81db00b205fc1ee85fb0bfe302409d801480b301641f98287034101665228009050e17f41df802080ab010c02c80550046286a02ac0550f6a269406c880280b301f43f5805900861ddc162802f10fa015419e881f0e9a024402f883901b2200c51a81f703ca34646a280b903621c2c01981d702f621aa0ebc10513ba0eac4ba8b4a836314f40df412783aa) (q (ReplayFast.packedGroup 6 0x2762ae8002813314ec001408d8a72000a044c16b000502062c2800280ff16fc001407b8c62000a030c8ad0005017e31a800280b705dc106404d800618d40264039800618d42198088806b000c1eb83090469007e00180410a6e260c31a8237003e187c10383b1045e18da00fc0030aa611fc18780ab036e05144288111046618fa00ec003001a2fca00ac003001a05ac06085fa8023000c020800d0266044a001c05b0022007c00886970006008c030803106b2005401c880703e600742528a631079007600a8039006a01840f98003004e00440738c750ca2209c3aa8023107a0e3402f8b830186033c070814f003a1a944d6854d02961b4c297807a806b00c401c80910006209c00a81f300c207d406d84a1131e00d40b3407980ea023201cc0110d2e000c0308027002a00c43dc8099012201e406d803880f3018400180270132024406d801500f2031c04340798062209c3aa83eb107a0e345c1844903d207f4214842b0971000e0088003003f007c0188cbc800701e400140399382021a001c0030122035400a8061010e00c44ac829b17060cbc19985a103ba0a7403f80f8800701e4001801501be07cc5c180868007004403086970006037c01c80310f72026419788a48007070c001830b068a1ee201cc1c30f421fbc1878344803f00e400f80110d2e00e404d8031010200540f987ef013a03e41998a34813b018401c81c306b1025e08381808073004434b809101020184043803901a600f201cc01503e62b2c01c82e9002a07cc305854d06ee01846798acb12660a5415289250145023656480e8803f0184013801e810b0a9c2b9872a8103004434b80310f720f1c018806100221dec04287ef058a0234040809710de074c4418217100e019c03f843e812f14f40308413013a158c04b84c10899027610f824909b5025e018856315bd0206030801500621dec3f78011107a0234162852d010221bc08283ab167e2774343846a811b0cbc4bd8026810310c420980330102025401180dd046211f4232813b0169020603080d303b224440ee806700fe0abc14e8009010102160308bc902a60764013407b84e20c72030c0110d2e01ec030805b0122073400a407b80221a5c02d8061078e026c00a80310f720cec45c87ee80f31a5c008406180221a5c030805b00e7008c01889a5024e201a030c01500b600c43dc80a9128e2f240ea809680b71a6c008405182da05dc064404785e2058c12381db04b60684310810c802f06240cc808d055602cc0cd4013830a17ea008c085013a004c00a8011087a005c3aa804700a207cc02d81a701a601e202dc77b03e601843f7830b00b501860f982c500c20b9419980f902c604f2030c2c50ef614b4110883d0df203cc43740518022005c3dc8047013a004c03080d300a207640ee816305e2034c09287b906d60dbc18487ef177e21bc0b681ab032a062c0b284c101420a8a028c91100a1018604e8011002e011c00a80130ef601cc3dc81b10f721dec18784e3100e0ccc0f481fd03ba000c3f782c5104e1d5441e88a50186032c35086c500c2085c0878d8e80c30c3c1b5825f00c20dc442b813f030a0aec14b85fd08460fb4522845680e7004400b8047013a1ee4187805b89c60a144034047802a004400b809d002603343bd811d03e61cbc07287ef00b60644174804701861fbc0b48027032620f45658cf3054a0dbc03981ad037602fc047862700f5011e07280470fdd016e01382c3058e201c09881bb00b5011e3bd81f311ea0e1c0b48027087a0dac023836f033e02fc49986190c4e18b4061845d02aa3182023c1f30ef6258447a83e90a5a1cbc3aa82cb0252011c06b82e1072e2e34371821b0d76092c2b581d10552083a023c2e9025e0b240238b8c82531dec39781f3048e1d5407d812d03220ba45c681291a7904b60b482c3058e0c1c40382b502c626c2072c24705de0c440b0407398c2209c3aa819f0352068c0de80e5003a148c56f807302ae1a840e48768823b027400880170f72033408e81b10f710476013877b06d60c243f7836f037606b40478185033620f4019821110de062c0a684c117dd033604e803b836e069200bc633013a080412c8681154a19e2008c013002a005c008803b10c901463f78169020500ee06f8c2111f1004600b8013002a0044028803b0ee21d0457281f3034e01e63978acd05d22c345a3860b0592360201dc017002200ea028c09d04021a0401d87af0ee22b945e487e504ea0e6433c8619122207640ee83250546294c1fe839a8077004c04e801504d612c4066837b0a5a00ec3408ae5048227844e3814703d21a8437483ad028224042ea81a08023005c028809d025a01e41358013002a07cc08e801080a302740968013002a01443d7412d861e12ca028c4b101be277c4f0833302ba03e200bc09d0026005400b8865104e1d54028877b025a07cc351898f09420e540b3c2c7124a3382096c0270f720dac18487ef058a21943bd80db004e12840ee814d02ee0dbc0cf81ad037604b40478105030a050c437414d804e1304151829d00da01d456f836f04ee06b404740518eaa01443dc81f306fa20f2073c02719490146013824e802f027400a868101ce091c0a6801702c20c4413e819300f6059c05e80510fba0b440dc4167804e06320b0c02706d5005e0a6801501ce) (ReplayFast.packedGroup 6 0xc01e400f8d2e1ee2004c05f082610c404a802d08fa00e4231809901520442001c0030d3600240e28003001200d434d80490016003c03d807f196219e41978d610202001403d807f196235840078679065e04940058017148e232c17287210f4a1ebc0ee81f703ca2f4c0ad87e3157a032c0c180e70d420e1c3598caf0756050c3d84017946e1ea2004c0030d360124005800f00f601fc0678cb1002e02f413e84910012033c03f804900ba00fc1f781e2802f000c007869b00f6002c03f8679065e32c46b0801705ca07ac48c80570ebd005e007807b00fe19e465880cf009202042fd8183002e1d8c4fa87d8802f0cbc02b8cad148e1dc2001c69b0006006c18580168037000c34d801b004a00ec19d869d0fde28dc3dc403b800a1a6c001801b024a009434e8755104e20f43f787b9058a0884023880706662684298806505260d6a015c00517c2006438581370bb50096002830f01021b8420f818510ad006e01d81b70dc2006c34e804a80071a6c001802502d200ac34e877b081e040c66a402b8d360094001869d003600ac025c807134a1ee2015c30901020dc40a48150804b000c012869d004f1dec48587ee804b000c34d8555004a1a743bd8a9b0a3a006c4034025800a000c44b80370d361a743bd87ef004a1ee40f58212804b0014432805f0ef6209c00d8807066228d44528d1903ba07dc0f280c30d4a04ec0568831009e10641c3804c80071a6c001843d091200ac012802719aa160444b8b470ef5009e002802702d200cc044836f033e06ec0d68151030a0aac2fe819b0c4e18940bb841508461394241804b08ee01d4287811b01d212bc3b4402b800610f4014869d107a1dec3f78a470a260cbc0158cd4800701c400188971896018c0448309010204a407c8061023a108a038c69b000601c4013816901120dbc0cf81bb02a2061415585fd0c4e108c03a82a30d3a20f40ee80bf0ef501c60b0830919a9000e34d88970052312c001806399aa2d1c65540038112017c040812901f204742fd809d0846061400186c08053009c0b08311010200a40154035861e00d2012c309010204a4079802b016a098401282f100c601c41d2406d8bea001202ec309001e020403f815b0c02108c053837080a71a5c437403980be020a01ac005010201fc067860107de0292015c129010200e2014c005004e022407981290546028414e806d0766018c13140218ee627d43ff401d8a56168404e40138026023a006c163000a075429a400584d6001400e830b001a2cf4015400d8d3a026a002c09f001a1a6c002801d006a1a5c048883d0f722b9402989f5100e103c09780fb0a7e019a006c69b000a0074010869710ca024440382c7006a1ee44d284a1004e0032010c3d7000a0b540b981d5005232f434b8091107a1ee406d8053025e03ec1838217159607740f5802100f20a8a014c2d503aa03ba00ec01d006200a2020c00f00f6047c0e0867a8053027c045800500521a5c43287ef0f72037c162805d06420ba4006c1dd000a003401cc089007100a6002808b003a1a5c43287ef01be1f8c094853d000a010406a8131011203cc042810f0b0600a41d282f10511022e045809f801a06fa045c08b000a00740118cbd0d2e1fbc3dc805d06dd022e29e81bf003a022c18780c48117022c002801d0d2e219404887ef100e027c1988b40813f009c087408b81b20076135801c8093003c03d8667038219ec33c80b701c10076605801d000a1a6c0bf869d10ca1ee402e8049134a03b440340498116003404485fa803b1a6c00e853d02fe01040458646803b14f40bf869d011630242fd8273003a038201cc0cd00520a8a010c2a1054e2b7a00fc1190fe5004609a841d08f900160028010802b0ddc1bc801f1015001613580048013103c09540058012005434b805f006a1ee41eb8041134a201c00681330072001428a811080130124004805f02fe0104045800d021609cc2fd802101d603840c583b0801308ec00440498d2e004200fc053077100760c580208013007434b869b002a00240ee87ef058a030408a804100be007c11b8095045208ac30f80a303c100260e181150082017c21e800d021a044400480f509b62344024847d080a17cc15b82db0762023c11c8280803b1a5c00a809f0039030619d82e4813f00340208133013e0cbc198880706d60c4412980c10152121c3b4882d15bd027e0ee8a350fdd007634b87ef0ef60054485800d00be010405580a1022200741978331100e041c4028159064d00763f78041001a044402f869b003a10f4418877b058a232c3dc809f10de220c06c8b86813f154c2098463013e06ba00ac05f02261a6c00a400396d2000a099c133000503460688002807f00fc001413b8a52000a04fc09f000504c60ce8002825b057c001404b8096000a094c2090005002e005800281ff03fc001410b8216000a08ec4e70005044e13c8002801f003c00141118dae000a002c005000501060208002801b0034001410f89ea000a086c5e90005041e69b800281f313bc00140f3897a000a074c4eb0005039e5ca800281cb311400140e197be000a06ecbbb000503562558002819f07b400140cd8722000a064c8d70005031e41080028183260c00140b5863e000a059c5b3000502ae2b080028153080c00140a38aae000a050c3a10005))) (q (q (ReplayFast.packedGroup 5 0xeac01184e500da11ac09c80b10635008e0cd827d0306188c07280c6803f0cfc33389f5170d005e0b48026802b000c00680230cce00f419e89a5024e2e1a009c00300120034123831100260cf41ea80151195004e0028037001e00cc0b0833f09c635846c682e701a6032c572876b0ec600ac0bd82210a66276c010400d800a000c0048013067a005c3d4875f003e05a401687b1001a034c4fa82e70f46182c3a98042801b00143d4833d0ebe05a401687b107560bbc68c87a50e4200343d182c70c9a278c6c58ad301ae079435686a101721b3c07e85690cde18241e4828d1702123c18d400d82d20032016c005006605ec08b87af031e2b4c3d1401f800a004c19e80170ebe000c0048d190f4a1c843d480330f420c441628a350f3222945a0806f03ee07943b787af0f461c440bd80b903ae1ec200bc009000601540028003001202040988013006600b400b8581003e05ec57287790fc9007e0028037067a007c3b187db0fce346406983ab05ce0bb430582c903ee178200fc0050b020cf451a8799114a07740fb81e50ece1dc43b980c30196017c1d586a102761acc6438caf083a261200ec17b024201443ee4017800a15544c681e503ee077401b80d9003e0204098833d0cce00d400b87e70ec61f6459583ab1a322b4c05c86a10fca03f4367805f0cde00742b44017800a0204098898d03ba00d40f281f7067a0b9c06c801f0046005c1d58cbf1a8a1c2c1ef80b903ae038c21e816f19f613940494017806a0cf4017877315a6217402f80950276313c09a8177002d00d6002803302f601ac09080510c46184c66380aa805f0cf41ef402d800600243b587df02f203643fb80230262073c19e89e915a60774419805f012a04ec3778135002f066c0d584810be60372009c0030012004c3af801702d200f44fa87a3004f00bc033401780060024009875f00521e643d040138112020407c80ff0252101400981970356188c309809c8013000c00480170d2e00c404d8005048e0a3c3f7868514a9005e00486970017000c048800b081e000c039800b810e00f4005809101a627d44998059100d00563b1840f0aa9003e00a87668013000c00b8009000600c40078005000600c409686970122021c3f7810507560b1437589dc804b1dac4fa87f68013000c004801780620f1c0074009800600c40298017000600c4004800f000600c40968697004d00260018031001e008c018808100121a5c3bd8865025a006e011855511862a6a00bc01700061a5c003c031107a1ee40028089010203cc07c81290bf604c41c38415080a0ef402280b504c60c241d982b9048a0a7c0038076802f) (ReplayFast.packedGroup 4 0x2af41d580b3030605d451a819b000e06840ee81f703ca139411280c908d6328c04b400d87aa036400280330f521e8c3d28721024a00342ea8185001e1ec408b8012801f001419e83ab169615bc17980ae801b00143d28721067a066c27281170f62001c5c08a350446109c21781f701c6278a005c005007a0cfc0e18033001600343ef800f0baa0054272811700da1f9a00ac18500261f9c12187e5022a08f423e4013881a03c40c3400f8112066c2fe8135032e10141248509001e023a006c005044200642ea819b026a045c0cb80890bfa1014124808f001a001c627800f811a05d4034400d839e1bbc046806880170f1c0e1812503ce022452387af00be04540088231157a060c0ba80d104f6066c38480f711a1001e00289db0c1207ea000c001001a0024001800b006201543dc40018002000c00680910016034c00380310fc61fba000c005000600340488041107a00240078d61100e1fbc41387550066002c3dc80290102006c19881311b1a346400e81f703ca21bc05c80010e1e075a007c00301b100360018009001a004c00a833f0b02003c00282470066103c465876b04ce1dc4305804302f6175459f8772801f001419f81090b02016c177800f0066022400b8025003e1c643b8876502f60b1c326828513c600840ee81f10196)) (q (ReplayFast.packedGroup 2 0x45c0b6840d017611c2005c003000200240e183c700160cf400687df0f42246400887e7001e15544654011822e05b40c78122801f00143ed8729067a090c3f288cb022a08c4008860b0a62142459f870b0b122bca006c3c7001600141ea87a50e421ea419e81c30066003452387af02f6045411880110f62) (ReplayFast.packedGroup 1 0x180010386264c00180010012002c0028033010e0f1c03e800700621fba003c005044200642ea80070396))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425682 : (runProg 6 (evenMask 217) (s2425682,get4 s2425682 0) p2425682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h52 h58 h59 h60 h64 h88 h90 h95 h96 h100 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R u60 (R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59) 60)
  have u128 := (R u64 Z3264 64)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z891,Z1957,(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4160,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1064,Z2256,(R Z3210 u128 128)⟩,⟨Z499,(R Z1390 u95 95),Z2420,Z3753⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),Z2677,Z3961⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R u120 Z2057 120),(R u121 Z2938 121)⟩,⟨(R u71 Z362 71),(R Z1126 u88 88),(R u101 Z2322 101),Z3319⟩,⟨Z541,Z1493,(R Z2482 u128 128),Z3899⟩,⟨Z759,Z1758,Z2753,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z966,Z2126,(R u121 Z3040 121)⟩,⟨Z436,(R (R Z1206 u32 32) u56 56),Z2361,Z3390⟩,⟨Z593,Z1520,(R u121 Z2532 121),Z3921⟩,⟨Z802,(R u37 Z1875 37),(R u120 Z2791 120),Z4003⟩⟩,⟨⟨⟨Z184,Z4134,Z184,Z184⟩,(R Z1018 u88 88),Z2170,(R u121 Z3144 121)⟩,⟨(R u26 Z460 26),(R u26 Z1294 26),Z2380,Z3610⟩,⟨(R Z647 u69 69),Z1571,Z2591,Z3941⟩,⟨(R u26 Z866 26),(R u37 Z1906 37),(R u120 Z2836 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57)⟩,⟨(R u71 Z327 71),(R Z1075 u69 69),(R (R Z2275 u100 100) u124 124),(R (R Z3237 u59 59) u191 191)⟩,⟨Z512,(R u96 Z1425 96),Z2432,Z3818⟩,⟨(R u7 Z719 7),Z1723,Z2700,Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,Z940,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨(R Z386 u88 88),(R u7 Z1139 7),Z2335,Z3324⟩,⟨Z548,(R Z1497 u95 95),(R Z2487 u128 128),Z3905⟩,⟨Z776,Z1765,Z2770,(R Z3987 u100 100)⟩⟩,⟨⟨⟨Z156,Z4118,Z156,Z156⟩,Z973,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨Z444,(R u57 (R u26 Z1244 26) 57),Z2367,Z3445⟩,⟨Z598,(R u96 Z1530 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3925⟩,⟨Z811,(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120),Z4007⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4140,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1023,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u64 Z3160 64)⟩,⟨Z473,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2385,Z3644⟩,⟨Z679,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3947⟩,⟨(R u26 Z873 26),(R u37 Z1911 37),Z2843,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z912 u90 90),(R u101 (R u71 Z1999 71) 101),(R u121 Z2930 121)⟩,⟨Z334,Z1107,(R u101 Z2304 101),(R (R Z3260 u95 95) u128 128)⟩,⟨Z523,(R (R Z1444 u90 90) u124 124),Z2462,Z3825⟩,⟨(R u71 Z733 71),Z1729,(R u37 Z2712 37),Z3971⟩⟩,⟨⟨⟨Z87,(R Z4104 u100 100),Z87,Z87⟩,Z948,(R u121 Z2093 121),(R u121 Z2977 121)⟩,⟨(R u1 Z398 1),(R u7 Z1148 7),Z2342,Z3351⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u26 Z1505 26),(R u57 Z2497 57),Z3913⟩,⟨(R u96 Z790 96),(R Z1813 u100 100),(R Z2776 u56 56),Z3991⟩⟩,⟨⟨⟨Z160,Z4122,Z160,Z160⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2154,(R u57 Z3118 57)⟩,⟨Z451,(R u57 Z1251 57),Z2371,Z3501⟩,⟨Z628,(R u96 Z1540 96),Z2570,Z3929⟩,⟨(R Z833 u145 145),(R u101 Z1892 101),Z2799,Z4011⟩⟩,⟨⟨⟨Z289,Z4146,Z289,Z289⟩,(R Z1046 u5 5),Z2217,Z3194⟩,⟨Z484,Z1353,Z2394,Z3665⟩,⟨Z693,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z2638,Z3951⟩,⟨(R u26 Z878 26),(R u101 Z1934 101),(R u120 Z2886 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,Z2029,(R u121 Z2934 121)⟩,⟨(R u7 Z342 7),Z1122,(R u101 Z2313 101),(R u64 Z3267 64)⟩,⟨Z531,(R Z1470 u157 157),Z2468,Z3895⟩,⟨(R u71 Z746 71),Z1737,(R u101 Z2736 101),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4108 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z956,(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨(R u65 Z421 65),(R u71 Z1174 71),Z2353,Z3384⟩,⟨Z577,Z1510,(R u121 Z2519 121),Z3917⟩,⟨Z797,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2784,Z3997⟩⟩,⟨⟨⟨Z164,Z4130,Z164,Z164⟩,Z1005,Z2166,(R u121 Z3137 121)⟩,⟨Z455,(R u121 Z1277 121),Z2375,Z3550⟩,⟨Z635,(R Z1551 u90 90),Z2586,Z3937⟩,⟨(R u65 Z851 65),(R u101 Z1899 101),(R Z2829 u56 56),Z4034⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4152,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,Z2221,(R Z3206 u128 128)⟩,⟨(R Z492 u90 90),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2412,Z3690⟩,⟨Z701,(R u37 (R u1 Z1672 1) 37),Z2644,Z3955⟩,⟨(R u26 Z882 26),(R u101 Z1938 101),(R (R u120 Z2906 120) u128 128),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,Z1958,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z319 71),Z4161,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1070 u69 69),Z2262,Z3211⟩,⟨Z500,Z1391,Z2424,Z3756⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),(R u120 Z2680 120),Z3963⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4093,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,(R Z2059 u100 100),(R u121 Z2939 121)⟩,⟨(R u71 Z364 71),(R Z1128 u88 88),Z2325,Z3321⟩,⟨Z544,(R Z1494 u95 95),(R Z2484 u128 128),Z3900⟩,⟨Z765,(R Z1759 u100 100),Z2758,Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4115,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z967,Z2135,(R u121 Z3041 121)⟩,⟨Z440,Z1235,Z2362,Z3412⟩,⟨Z594,(R Z1524 u32 32),Z2537,Z3922⟩,⟨(R u96 Z803 96),(R u37 Z1876 37),(R u120 Z2792 120),Z4004⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4135,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1019 u88 88),Z2185,(R u121 Z3149 121)⟩,⟨Z462,(R u26 Z1305 26),Z2381,Z3632⟩,⟨(R Z651 u69 69),Z1572,Z2592,Z3943⟩,⟨Z868,(R u37 Z1907 37),(R u120 Z2837 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4079 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57)⟩,⟨(R u71 Z328 71),Z1076,Z2276,Z3251⟩,⟨Z514,(R u96 Z1426 96),Z2434,Z3821⟩,⟨(R u7 Z722 7),Z1724,(R u37 Z2703 37),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4101,(R u65 Z69 65),(R u65 Z69 65)⟩,Z944,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨Z387,(R u7 Z1141 7),Z2336,Z3325⟩,⟨Z557,Z1498,Z2488,Z3906⟩,⟨(R Z782 u32 32),Z1773,Z2771,Z3988⟩⟩,⟨⟨⟨Z157,Z4119,Z157,Z157⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u26 Z446 26),(R u57 (R u26 Z1245 26) 57),Z2368,Z3469⟩,⟨Z599,Z1534,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3926⟩,⟨(R u1 Z814 1),(R u101 Z1889 101),Z2796,Z4008⟩⟩,⟨⟨⟨Z285,Z4141,Z285,Z285⟩,Z1025,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u64 Z3174 64)⟩,⟨Z477,(R (R (R u26 Z1313 26) u58 58) u154 154),Z2388,Z3645⟩,⟨Z680,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3948 u100 100)⟩,⟨(R u26 Z875 26),(R u37 Z1913 37),Z2847,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4085,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z914 u90 90),(R u101 (R u71 Z2000 71) 101),(R u121 Z2931 121)⟩,⟨(R u7 Z339 7),Z1108,(R u101 Z2307 101),(R (R Z3261 u95 95) u128 128)⟩,⟨Z525,Z1447,Z2463,Z3854⟩,⟨(R u71 Z736 71),Z1730,(R u37 Z2716 37),Z3972⟩⟩,⟨⟨⟨Z88,(R Z4105 u100 100),Z88,Z88⟩,Z950,(R u121 Z2096 121),(R u121 Z2978 121)⟩,⟨(R u1 Z402 1),(R u7 Z1149 7),Z2346,Z3352⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u26 Z1506 26),(R u57 Z2499 57),Z3914⟩,⟨Z791,(R Z1814 u100 100),(R u120 Z2780 120),Z3992⟩⟩,⟨⟨⟨Z161,Z4123,Z161,Z161⟩,Z998,Z2158,(R u57 Z3123 57)⟩,⟨(R u26 Z452 26),(R u57 Z1253 57),Z2372,Z3521⟩,⟨Z629,(R u96 Z1541 96),Z2579,Z3930⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),Z2804,Z4012⟩⟩,⟨⟨⟨Z290,Z4147,Z290,Z290⟩,Z1050,Z2218,Z3202⟩,⟨(R Z487 u90 90),Z1358,Z2406,Z3666⟩,⟨Z696,(R (R u96 (R Z1658 u88 88) 96) u128 128),Z2641,Z3952⟩,⟨(R u26 Z879 26),(R u101 Z1935 101),(R u120 Z2888 120),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4089,(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,(R Z2035 u56 56),(R u121 Z2935 121)⟩,⟨(R u7 Z343 7),(R Z1123 u88 88),(R u101 Z2316 101),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z535,(R Z1472 u157 157),Z2470,Z3896⟩,⟨(R u71 Z749 71),Z1755,(R u101 Z2740 101),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4109 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨(R u65 Z424 65),(R (R Z1177 u88 88) u95 95),Z2356,Z3385⟩,⟨Z579,(R u26 Z1517 26),(R u121 Z2523 121),Z3918⟩,⟨(R u96 Z798 96),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2786,Z3998⟩⟩,⟨⟨⟨Z178,Z4131,Z178,Z178⟩,Z1011,Z2167,(R u121 Z3138 121)⟩,⟨(R u26 Z456 26),(R u121 Z1279 121),Z2376,Z3601⟩,⟨Z641,Z1564,Z2588,Z3938⟩,⟨Z859,(R u101 Z1901 101),(R Z2830 u56 56),Z4036⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4153,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1056,Z2222,(R Z3207 u128 128)⟩,⟨Z493,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2414,Z3745⟩,⟨Z702,(R u37 (R u1 Z1677 1) 37),Z2645,Z3958⟩,⟨Z883,(R u101 Z1939 101),(R (R u120 (R Z2907 u88 88) 120) u128 128),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z320 71),Z4167,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R (R Z2273 u100 100) u124 124),(R u64 Z3220 64)⟩,⟨Z503,(R Z1392 u95 95),Z2427,Z3757⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),(R u120 Z2686 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4094,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,Z2064,(R u121 Z2940 121)⟩,⟨(R u71 Z367 71),(R u7 Z1135 7),Z2329,Z3322⟩,⟨Z546,(R Z1495 u95 95),(R Z2485 u128 128),Z3901⟩,⟨Z769,(R Z1760 u100 100),Z2760,Z3985⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,Z969,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨Z441,(R u57 (R u26 Z1239 26) 57),Z2365,Z3424⟩,⟨Z595,(R u96 Z1528 96),Z2541,Z3923⟩,⟨(R u96 Z804 96),(R u37 Z1883 37),(R u120 Z2793 120),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4138,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1021 u88 88),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨Z467,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2382,Z3633⟩,⟨Z652,(R Z1577 u32 32),Z2593,Z3944⟩,⟨(R u26 Z869 26),(R u37 Z1908 37),(R u120 Z2839 120),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4080 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨(R u71 Z330 71),Z1083,(R u37 Z2278 37),(R Z3258 u128 128)⟩,⟨Z515,Z1428,Z2435,Z3823⟩,⟨(R u7 Z723 7),Z1726,(R u37 Z2706 37),Z3969⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u1 Z389 1),(R u7 Z1145 7),Z2340,Z3327⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1499 u95 95),(R u57 Z2490 57),Z3907⟩,⟨(R u96 Z787 96),Z1787,Z2772,Z3989⟩⟩,⟨⟨⟨Z158,Z4120,Z158,Z158⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2144,(R u57 Z3112 57)⟩,⟨Z447,(R u57 Z1248 57),Z2369,Z3488⟩,⟨(R Z621 u5 5),Z1535,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3927⟩,⟨(R u1 Z821 1),(R u101 Z1890 101),Z2797,Z4009⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,Z1028,Z2201,Z3178⟩,⟨Z479,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2389,Z3651⟩,⟨Z682,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3949⟩,⟨Z876,(R u101 Z1932 101),Z2850,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z916 u90 90),Z2011,(R u121 Z2932 121)⟩,⟨(R u7 Z340 7),Z1109,(R u101 Z2310 101),(R (R Z3262 u95 95) u128 128)⟩,⟨Z526,Z1456,Z2465,Z3866⟩,⟨(R u71 Z740 71),Z1732,(R u101 Z2729 101),Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4106 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨(R u65 Z415 65),(R u71 Z1167 71),Z2348,Z3353⟩,⟨Z573,(R u26 Z1507 26),(R u57 Z2503 57),(R Z3915 u100 100)⟩,⟨(R u96 Z794 96),Z1822,(R u120 Z2781 120),Z3993⟩⟩,⟨⟨⟨Z162,Z4128,Z162,Z162⟩,Z999,Z2164,(R u121 Z3132 121)⟩,⟨Z453,(R u121 Z1274 121),Z2373,Z3524⟩,⟨Z631,(R u96 Z1542 96),Z2580,Z3935⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),Z2806,Z4015⟩⟩,⟨⟨⟨Z293,Z4148,Z293,Z293⟩,Z1051,Z2219,Z3204⟩,⟨(R Z489 u90 90),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2409,Z3670⟩,⟨Z699,Z1659,Z2642,Z3953⟩,⟨Z880,(R u101 Z1936 101),(R u120 Z2891 120),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,(R u120 Z2051 120),(R u121 Z2936 121)⟩,⟨(R u7 Z344 7),(R Z1124 u88 88),(R u101 Z2317 101),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z538,(R Z1473 u157 157),Z2476,Z3897⟩,⟨(R Z754 u95 95),Z1756,(R u101 Z2742 101),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4112 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,Z2117,(R u121 Z3038 121)⟩,⟨(R u65 Z430 65),Z1183,Z2358,Z3386⟩,⟨Z588,(R u26 Z1518 26),(R u121 Z2525 121),Z3919⟩,⟨(R u96 Z800 96),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2788,Z4000⟩⟩,⟨⟨⟨Z179,Z4132,Z179,Z179⟩,Z1016,Z2168,(R u121 Z3142 121)⟩,⟨(R u26 Z457 26),(R u121 Z1280 121),Z2377,Z3603⟩,⟨Z644,Z1565,Z2589,Z3939⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),(R u120 Z2833 120),Z4037⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4156,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1058,Z2250,(R Z3208 u128 128)⟩,⟨Z496,(R Z1388 u95 95),Z2415,Z3746⟩,⟨Z703,(R u37 (R u1 Z1678 1) 37),Z2646,Z3959⟩,⟨(R u26 Z884 26),(R u101 Z1940 101),(R (R u120 (R Z2909 u88 88) 120) u128 128),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57)⟩,⟨(R u71 Z321 71),(R Z1073 u69 69),(R (R Z2274 u100 100) u124 124),Z3231⟩,⟨Z509,(R Z1393 u95 95),Z2430,Z3813⟩,⟨(R u7 Z716 7),Z1712,(R (R Z2697 u100 100) u124 124),Z3966⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4099,(R u65 Z67 65),(R u65 Z67 65)⟩,Z938,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨(R u71 Z369 71),(R u7 Z1137 7),Z2330,Z3323⟩,⟨Z547,(R Z1496 u95 95),(R Z2486 u128 128),Z3902⟩,⟨Z771,(R Z1761 u100 100),Z2762,Z3986⟩⟩,⟨⟨⟨Z155,Z4117,Z155,Z155⟩,Z970,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u26 Z443 26),(R u57 (R u26 Z1242 26) 57),Z2366,Z3427⟩,⟨Z597,(R u96 Z1529 96),Z2548,Z3924⟩,⟨Z806,(R u37 Z1885 37),(R u120 Z2794 120),Z4006⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4139,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1022 u88 88),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158⟩,⟨Z470,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2383,Z3641⟩,⟨Z659,(R u96 Z1644 96),Z2594,Z3946⟩,⟨Z871,(R u37 Z1910 37),(R u120 Z2841 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4081,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z911 u90 90),(R u101 (R u71 Z1997 71) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1094,(R u37 Z2291 37),(R (R Z3259 u95 95) u128 128)⟩,⟨Z522,(R u96 Z1437 96),(R (R Z2457 u44 44) u176 176),Z3824⟩,⟨(R u7 Z725 7),Z1728,(R u37 Z2710 37),Z3970⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4103 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R u57 Z2080 57),(R u121 Z2945 121)⟩,⟨(R u1 Z392 1),(R u7 Z1146 7),Z2341,Z3328⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1500,(R u57 Z2493 57),Z3908⟩,⟨Z788,Z1788,Z2773,Z3990⟩⟩,⟨⟨⟨Z159,Z4121,Z159,Z159⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2150,(R u57 Z3117 57)⟩,⟨(R u26 Z450 26),(R u57 Z1250 57),Z2370,Z3500⟩,⟨Z626,Z1536,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3928⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),Z2798,Z4010⟩⟩,⟨⟨⟨Z288,Z4145,Z288,Z288⟩,Z1032,Z2203,(R (R Z3183 u58 58) u190 190)⟩,⟨Z481,Z1341,Z2392,Z3663⟩,⟨Z691,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3950⟩,⟨Z877,(R u101 Z1933 101),Z2858,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,Z2022,(R u121 Z2933 121)⟩,⟨(R u7 Z341 7),Z1111,(R u101 Z2311 101),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z529,(R Z1469 u157 157),Z2466,Z3868⟩,⟨(R u71 Z742 71),Z1734,(R u101 Z2734 101),Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4107 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z954,(R u121 Z2102 121),(R (R Z2998 u90 90) u124 124)⟩,⟨(R u65 Z418 65),(R u71 Z1171 71),Z2351,Z3382⟩,⟨Z576,Z1509,(R u121 Z2516 121),(R Z3916 u100 100)⟩,⟨(R u96 Z796 96),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2783 120),Z3994⟩⟩,⟨⟨⟨Z163,Z4129,Z163,Z163⟩,Z1000,Z2165,(R u121 Z3136 121)⟩,⟨(R u26 Z454 26),(R u121 Z1276 121),Z2374,Z3547⟩,⟨Z632,Z1546,Z2583,Z3936⟩,⟨(R u65 Z849 65),(R u101 Z1898 101),Z2817,Z4016⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4151,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1053,Z2220,(R Z3205 u128 128)⟩,⟨(R Z491 u90 90),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2411,Z3689⟩,⟨Z700,(R u37 (R u1 Z1666 1) 37),Z2643,Z3954⟩,⟨(R u26 Z881 26),(R u101 Z1937 101),(R u120 Z2897 120),(R Z4053 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4091,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,(R u120 Z2053 120),(R u121 Z2937 121)⟩,⟨(R u71 Z361 71),(R Z1125 u88 88),(R u101 Z2320 101),Z3317⟩,⟨Z540,Z1490,Z2479,Z3898⟩,⟨Z758,Z1757,Z2748,Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4113 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z964,Z2124,(R u121 Z3039 121)⟩,⟨(R u65 Z431 65),Z1194,Z2359,Z3388⟩,⟨Z590,(R u26 Z1519 26),(R u121 Z2529 121),Z3920⟩,⟨(R u96 Z801 96),(R u37 Z1873 37),(R u120 Z2790 120),Z4001⟩⟩,⟨⟨⟨Z181,Z4133,Z181,Z181⟩,(R Z1017 u88 88),Z2169,(R u121 Z3143 121)⟩,⟨(R u26 Z459 26),(R Z1282 u90 90),Z2378,Z3609⟩,⟨(R Z646 u69 69),Z1566,Z2590,Z3940⟩,⟨Z865,Z1905,(R u120 Z2834 120),(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4157,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1060,Z2253,Z3209⟩,⟨Z497,(R Z1389 u95 95),Z2418,Z3752⟩,⟨Z704,(R u101 (R u65 Z1692 65) 101),(R u120 Z2674 120),Z3960⟩,⟨Z887,(R u101 Z1941 101),(R (R u120 (R Z2910 u88 88) 120) u128 128),Z4057⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
