import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2226074 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 117661971955796) (lf 286725) (lf 286725)) (lf 1423205655862673436) (lf 6913040483) (lf 3424599)) (node (lf 1269907) (lf 8486430125394151096454) (lf 68726792429613) (lf 3219847)) (node (lf 35736342749209) (lf 62128917192721) (lf 1892535) (lf 139648178307096)) (node (lf 12819226791) (lf 51133398294557) (lf 3375385) (lf 139650460008506))) (node (node (node (lf 1237127) (lf 126458870415456) (lf 1237127) (lf 1237127)) (lf 140200686117051) (lf 56631493189671) (lf 3375457)) (node (lf 84023517438318590189256710) (lf 8560226109437932765320) (lf 69826438324271) (lf 10469212167)) (node (lf 123705863954585) (lf 1744981) (lf 8523833403) (lf 136349911810076)) (node (lf 12953460881) (lf 139103053766813) (lf 3178801) (lf 13423370312))) (node (node (node (lf 647185) (lf 139654083887216) (lf 647185) (lf 647185)) (lf 4362477601) (lf 62129454227529) (lf 3424615)) (node (lf 972865490711134344) (lf 1925339) (lf 62129722695761) (lf 14362001415)) (node (lf 30239724199971) (lf 119311441764553) (lf 1720444884831944766) (lf 16107044908)) (node (lf 34638307680279) (lf 53332690001951) (lf 3506497) (lf 16912449603))) (node (node (lf 2214731789) (lf 46734412161093) (lf 7449960491) (lf 3441009)) (node (lf 2080595991) (lf 15906611405) (lf 1085497268139327664) (lf 100065759117336)) (node (lf 32438613270563) (lf 136903761928345) (lf 3547567) (lf 131953610063926)) (node (lf 12752216234) (lf 1585320401457348688) (lf 3260747) (lf 14362001487)))) (node (node (node (node (lf 1204359) (lf 131955623329876) (lf 1204359) (lf 1204359)) (lf 69823350956091) (lf 6913024035) (lf 3359067)) (node (lf 1286291) (lf 57729796874311) (lf 139104396091627) (lf 3441021)) (node (lf 53328528777241) (lf 132506252353741) (lf 25233924200) (lf 105563585773596)) (node (lf 35737416622125) (lf 68725987057741) (lf 3522841) (lf 12885549120))) (node (node (node (lf 40133852209157) (lf 139653010145376) (lf 40133852209157) (lf 40133852209157)) (lf 140200686117039) (lf 13208337187768711561254) (lf 3490145)) (node (lf 118208171548823) (lf 876621) (lf 140203907735787) (lf 12214255623)) (node (lf 106113677893777) (lf 186922681647172) (lf 1711436586065690716) (lf 12482723884)) (node (lf 3959873587) (lf 139103322218701) (lf 3473719) (lf 14228676692))) (node (node (lf 9961593105864873607174) (lf 12953567392) (lf 13282196226605860028488) (lf 3228009)) (node (lf 102814874558611) (lf 6241787981) (lf 13577312605488510795824) (lf 819207)) (node (lf 10847144907794593103878) (lf 136903762043081) (lf 140203706269886) (lf 102266795671606)) (node (lf 11437260579666835947542) (lf 105784551419033653416149022) (lf 3211591) (lf 13893173320))) (node (node (lf 5435957257) (lf 55531042086981) (lf 16040943787) (lf 3391859)) (node (lf 6375858207) (lf 909391) (lf 811091) (lf 13087473688)) (node (lf 7315267629) (lf 9150593986187708924056) (lf 3227913) (lf 105565599039546)) (node (lf 4362559533) (lf 1585320401323032608) (lf 3457357) (lf 819279)))) (node (node (node (node (lf 4630585349) (lf 123159664394326) (lf 4630585349) (lf 4630585349)) (lf 69823350956063) (lf 1603338648727339076) (lf 3195229)) (node (lf 1745053) (lf 12101532526851584983048) (lf 138554371817676) (lf 3383707)) (node (lf 53328528744465) (lf 132506252353681) (lf 206716307046456) (lf 10469629980)) (node (lf 62126769446957) (lf 51132995575837) (lf 3326241) (lf 123158187999296))) (node (node (node (lf 10268844169) (lf 16912449636) (lf 10268844169) (lf 10268844169)) (lf 140200551866527) (lf 1908841) (lf 3375461)) (node (lf 31338296188951) (lf 1695949) (lf 8855513644349823500462) (lf 12886007872)) (node (lf 123705863905425) (lf 1761367) (lf 16980476124) (lf 13422362668)) (node (lf 3959840787) (lf 139103053717661) (lf 3195197) (lf 15033983072))) (node (node (lf 1302663) (lf 1597507) (lf 15638257865) (lf 3309933)) (node (lf 1286173) (lf 7315628109) (lf 132507192107217) (lf 16107233392)) (node (lf 1035927981531652230) (lf 136904298930389) (lf 3252619) (lf 109963377180726)) (node (lf 35737953558553) (lf 140202833862871) (lf 3342663) (lf 13422592072))) (node (node (lf 10805715081) (lf 112163609419970) (lf 68726792478821) (lf 3375481)) (node (lf 10671579287) (lf 1958095) (lf 2089209) (lf 116558433779736)) (node (lf 7449468967) (lf 14832853147) (lf 3211535) (lf 116560715481146)) (node (lf 8389091373) (lf 123709890961617) (lf 3375445) (lf 16107044943)))) (node (node (node (node (lf 188423) (lf 136353804124246) (lf 188423) (lf 188423)) (lf 69823216672799) (lf 57731273482311) (lf 3244383)) (node (lf 30238650343447) (lf 128107668971721) (lf 69826572574827) (lf 3506559)) (node (lf 87046201075363972919820304) (lf 5839167571) (lf 8389615723) (lf 123155772080156)) (node (lf 11216124835161333678096) (lf 123709890978005) (lf 3227943) (lf 136352327729216))) (node (node (node (lf 24740957888517) (lf 138553901154406) (lf 24740957888517) (lf 24740957888517)) (lf 1581121) (lf 66528037642343) (lf 3506533)) (node (lf 10330428900450345598984) (lf 1794255) (lf 62129856946281) (lf 13422878792)) (node (lf 3422871587) (lf 1540278906820018198) (lf 69827243663423) (lf 14362001452)) (node (lf 34638441930791) (lf 1826911) (lf 3326269) (lf 15436636262))) (node (node (lf 1695919) (lf 811075) (lf 16712016073) (lf 3309935)) (node (lf 14832345243) (lf 14832771277) (lf 1085498367919587504) (lf 16912539772)) (node (lf 1450121) (lf 136903762026649) (lf 3416479) (lf 117659958689846)) (node (lf 1405189058732695576) (lf 9371950412022486253726) (lf 3490121) (lf 138551887888456))) (node (node (lf 14027202705) (lf 98530627489893313900199942) (lf 62129722662957) (lf 3473785)) (node (lf 14966841503) (lf 62128917192781) (lf 2089191) (lf 126454038577176)) (node (lf 16040468655) (lf 53332555817045) (lf 3326223) (lf 126456320278586)) (node (lf 8389140509) (lf 1013431976714764448) (lf 3490133) (lf 16912449615))))) (node (node (node (node (node (lf 286727) (lf 123159530176596) (lf 286727) (lf 286727)) (lf 1564735) (lf 7181475939) (lf 3473751)) (node (lf 10403111059) (lf 8486466157489704943750) (lf 59930162339885) (lf 3375485)) (node (lf 53328528793625) (lf 101553310987325458780586000) (lf 1761463) (lf 10469343260)) (node (lf 16040452263) (lf 53332555767885) (lf 3408153) (lf 12885450816))) (node (node (node (lf 1368199) (lf 131956428636256) (lf 1368199) (lf 1368199)) (lf 106115691372719) (lf 61029808136231) (lf 3408225)) (node (lf 84023517546408279781031942) (lf 8560262138234951729288) (lf 69826438291503) (lf 10470088732)) (node (lf 123708011454623) (lf 51132995625029) (lf 8255266875) (lf 138548935098396)) (node (lf 16174817457) (lf 123709890928845) (lf 3309873) (lf 1597519))) (node (node (node (lf 385055) (lf 138555109113976) (lf 385055) (lf 385055)) (lf 11806208975238511067168) (lf 66527500738633) (lf 3457383)) (node (lf 1269787) (lf 1053962173398220994) (lf 62129722499121) (lf 14362402902)) (node (lf 56628540137507) (lf 123709622509769) (lf 1720444884026638398) (lf 16643981356)) (node (lf 30239992635415) (lf 69825498701855) (lf 3522881) (lf 16913031292))) (node (node (lf 5435957261) (lf 55530505183301) (lf 109412288176133265261609002) (lf 3457393)) (node (lf 6375596059) (lf 663631) (lf 1007715) (lf 102264782405656)) (node (lf 10994520702001000833058) (lf 8265118743802991411352) (lf 3383707) (lf 136351656640566)) (node (lf 12752216218) (lf 12986944728738600452128) (lf 3293515) (lf 14362992726)))) (node (node (node (node (lf 1597587) (lf 136353669906516) (lf 1597587) (lf 1597587)) (lf 35738356211759) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 1745043) (lf 44535120437257) (lf 139104396091597) (lf 3473789)) (node (lf 53328528777233) (lf 132506252353737) (lf 206716307046456) (lf 10469531676)) (node (lf 62125695688749) (lf 53332555702301) (lf 3522845) (lf 13893107776))) (node (node (node (lf 40133852274697) (lf 15435874404) (lf 40133852274697) (lf 40133852274697)) (lf 140200686117023) (lf 13208364209916567142438) (lf 3514795)) (node (lf 7895918115861830975622) (lf 745551) (lf 140203907735783) (lf 12214919222)) (node (lf 123705863938193) (lf 186923151433796) (lf 16980476124) (lf 12885426220)) (node (lf 3691405347) (lf 123709890863261) (lf 3506487) (lf 14362001475))) (node (node (lf 1187975) (lf 106115624206496) (lf 132506789404873) (lf 3359083)) (node (lf 120409073885339) (lf 7315529805) (lf 13577312605488242360368) (lf 1106020)) (node (lf 12282355879) (lf 119311441666201) (lf 3187075) (lf 105565330604086)) (node (lf 11437233557518980268054) (lf 105785658228184424664121374) (lf 3227975) (lf 116561655005256))) (node (node (lf 3288604689) (lf 55531042021381) (lf 1941613) (lf 3473779)) (node (lf 86441664369572614550798358) (lf 1712335) (lf 811059) (lf 109961363914776)) (node (lf 11068532859376786292748) (lf 6376104027) (lf 3326217) (lf 13087752250)) (node (lf 4362559517) (lf 123710025212121) (lf 3178833) (lf 1695844)))) (node (node (node (node (lf 1170973287317045253) (lf 14362116182) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 34638576148511) (lf 1603340847750594628) (lf 3277149)) (node (lf 116558702772370) (lf 12101532530700077023240) (lf 138554573168844) (lf 3408255)) (node (lf 53330676293657) (lf 8265082710607389065360) (lf 206716307046456) (lf 13892812828)) (node (lf 62125695672337) (lf 68725718556701) (lf 3359011) (lf 12885721152))) (node (node (node (lf 13490069641) (lf 17046683748) (lf 13490069641) (lf 13490069641)) (lf 7084410014100092207262) (lf 62129454243941) (lf 3391845)) (node (lf 31337759301641) (lf 1679555) (lf 9372026984762365821102) (lf 1597447)) (node (lf 123708011454617) (lf 47834326425623) (lf 16980476124) (lf 647212)) (node (lf 1499191) (lf 139103053652125) (lf 3244349) (lf 819267))) (node (node (lf 1433735) (lf 565315) (lf 136905372803273) (lf 3211631)) (node (lf 2214830107) (lf 7315496973) (lf 132507192107185) (lf 16643981319)) (node (lf 1450151) (lf 123709622493337) (lf 3285391) (lf 12214460470)) (node (lf 66524816023607) (lf 140202833862815) (lf 3375433) (lf 126457259802696))) (node (node (lf 14026940553) (lf 116561924366530) (lf 59930565189677) (lf 3408249)) (node (lf 12819095707) (lf 1712209) (lf 2040039) (lf 117657945423896)) (node (lf 7449600047) (lf 14967070875) (lf 3244303) (lf 117660227125306)) (node (lf 8389091357) (lf 123709890961569) (lf 3391829) (lf 16107823216)))) (node (node (node (node (lf 319495) (lf 138552827412566) (lf 319495) (lf 319495)) (lf 106115691405495) (lf 61029942616135) (lf 3277151)) (node (lf 47832447000599) (lf 119311039013001) (lf 69826572574823) (lf 3539327)) (node (lf 106113677910173) (lf 6107603027) (lf 8389615675) (lf 10469802012)) (node (lf 12953460911) (lf 139103322218715) (lf 3309863) (lf 138551351017536))) (node (node (node (lf 9887797112474236461060) (lf 139653412798566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4362592313) (lf 62129454243913) (lf 3539301)) (node (lf 1261038684137005064) (lf 1925327) (lf 62129856946257) (lf 1105999)) (node (lf 6644129827) (lf 1540282755446259734) (lf 69826438225983) (lf 15033172012)) (node (lf 34638441930775) (lf 53332690034775) (lf 3350935) (lf 16107724912))) (node (node (lf 927837191354318982) (lf 1614019) (lf 1925227) (lf 3342703)) (node (lf 1302559) (lf 15906513101) (lf 8892402629997261095088) (lf 17046757502)) (node (lf 1908913) (lf 136904298930377) (lf 3449251) (lf 123157516910646)) (node (lf 1531963) (lf 1843297) (lf 3162443) (lf 139651399532616))) (node (node (lf 7674638256168252833928) (lf 98531217785703672605851654) (lf 68727060930637) (lf 3506553)) (node (lf 1318945) (lf 53331750395921) (lf 2089175) (lf 131951596797976)) (node (lf 11745452199) (lf 68725987057755) (lf 3211543) (lf 131953878499386)) (node (lf 8388976669) (lf 1013431976714698912) (lf 3539285) (lf 16913129596))))) (node (node (node (node (node (lf 286739) (lf 14227898452) (lf 286739) (lf 286739)) (lf 35738356244535) (lf 6778806307) (lf 3490135)) (node (lf 1253523) (lf 1646665) (lf 110016824881924623630630988) (lf 3391869)) (node (lf 53330676293663) (lf 101553901283135817486237712) (lf 1144050660230742198) (lf 100066027552796)) (node (lf 16040583343) (lf 68725987057749) (lf 3424537) (lf 13087801408))) (node (node (node (lf 1630343) (lf 136354475212896) (lf 1630343) (lf 1630343)) (lf 106115691372703) (lf 13208364209916567371846) (lf 3440993)) (node (lf 100615582834835) (lf 8560262142083443769480) (lf 110620845065368920025317422) (lf 360455)) (node (lf 106113677893785) (lf 1531274456545771588) (lf 8255135803) (lf 139648446742556)) (node (lf 16174686353) (lf 139103322218709) (lf 3359031) (lf 1695939))) (node (node (node (lf 647199) (lf 139654620758136) (lf 647199) (lf 647199)) (lf 106115624206496) (lf 66528037642313) (lf 3506535)) (node (lf 50031738724379) (lf 1679437) (lf 13577312605488510992464) (lf 15033171975)) (node (lf 56628540203047) (lf 136904298930391) (lf 14093884496544365527102) (lf 16912449580)) (node (lf 34638307581975) (lf 69825364451415) (lf 3547567) (lf 17047249022))) (node (node (lf 2214731785) (lf 55531042054213) (lf 16040960235) (lf 3482023)) (node (lf 4228112407) (lf 647239) (lf 1007699) (lf 105563317338136)) (node (lf 15704899755) (lf 9150593986187843240088) (lf 3178761) (lf 138550679928886)) (node (lf 104466155389082) (lf 1585320401457348640) (lf 3342667) (lf 15033172047)))) (node (node (node (node (lf 13020315782) (lf 138552693194836) (lf 13020315782) (lf 13020315782)) (lf 69823350956087) (lf 13134568226422340206660) (lf 3440987)) (node (lf 1286297) (lf 12101532530700077023300) (lf 138554573168874) (lf 3506557)) (node (lf 53330676293661) (lf 123709085524113) (lf 25233924152) (lf 13087506460)) (node (lf 62126769446959) (lf 68725987057693) (lf 3522847) (lf 116561118134336))) (node (node (node (lf 9739988966106397196292) (lf 16107044964) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 140200551866551) (lf 131407143297191) (lf 3539297)) (node (lf 7896026205551422750854) (lf 876623) (lf 132507192058031) (lf 12483354682)) (node (lf 123708011454621) (lf 14832836821) (lf 2072812) (lf 548908)) (node (lf 3691405331) (lf 139103322218653) (lf 3522871) (lf 14362894422))) (node (node (lf 1302673) (lf 106115624206496) (lf 16175145191) (lf 3178861)) (node (lf 120409073868947) (lf 6241755205) (lf 13577312604388730732592) (lf 15435874311)) (node (lf 15503581351) (lf 136903762043033) (lf 3195139) (lf 12214362166)) (node (lf 11437260579666835849238) (lf 105785658223678075989245982) (lf 3260743) (lf 117661166649416))) (node (node (lf 5436088337) (lf 97926681079912863791333380) (lf 62129722712165) (lf 3506547)) (node (lf 10805829787) (lf 1695943) (lf 679987) (lf 10201194520)) (node (lf 4228259887) (lf 104576584825608357357961242) (lf 3178765) (lf 109963645616186)) (node (lf 8389140539) (lf 123710025212113) (lf 3211601) (lf 15435874383)))) (node (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 69823216705591) (lf 1603340847951945796) (lf 3162463)) (node (lf 1237015) (lf 12101532530700077006856) (lf 1957999) (lf 3441023)) (node (lf 53330676293649) (lf 8855378520966094717072) (lf 16712007896) (lf 116558702215196)) (node (lf 62126769446929) (lf 105181121531399715726917660) (lf 3457315) (lf 126456722931776))) (node (node (node (lf 13490135177) (lf 131956831289446) (lf 13490135177) (lf 13490135177)) (lf 9371810785588751483038) (lf 66527500755045) (lf 3424613)) (node (lf 1261038684137005078) (lf 1794253) (lf 9372022478413690945710) (lf 1105987)) (node (lf 123708011454609) (lf 1540282755446358086) (lf 2089087) (lf 1695788)) (node (lf 34638441930803) (lf 8265136760400524181660) (lf 3277117) (lf 1597540))) (node (node (lf 1433759) (lf 581699) (lf 16712081641) (lf 3244399)) (node (lf 6241394717) (lf 100344827939109294114897932) (lf 132507057660081) (lf 16644104312)) (node (lf 1368201) (lf 136903762026697) (lf 3326211) (lf 13893025846)) (node (lf 66524279136281) (lf 8265145767599913156766) (lf 3408201) (lf 131954818023496))) (node (node (lf 11879587985) (lf 1630279) (lf 68727060930661) (lf 3424633)) (node (lf 14966579355) (lf 53331750395977) (lf 2040023) (lf 123155503644696)) (node (lf 11879702699) (lf 122060556427418) (lf 3260687) (lf 123157785346106)) (node (lf 4362444829) (lf 123709622460577) (lf 3424597) (lf 16643981391)))) (node (node (node (node (lf 581639) (lf 139652339056726) (lf 581639) (lf 581639)) (lf 106115691405487) (lf 61029942616103) (lf 3318163)) (node (lf 47832447049751) (lf 8560262142083443769540) (lf 69826572574767) (lf 10200743943)) (node (lf 123705863954589) (lf 5704933395) (lf 8523833451) (lf 126454307012636)) (node (lf 16174686383) (lf 123709890977949) (lf 3309867) (lf 139650862661696))) (node (node (node (lf 13691486349) (lf 136355548954736) (lf 13691486349) (lf 13691486349)) (lf 4362592305) (lf 66527500755017) (lf 3359079)) (node (lf 88520954929289) (lf 1794243) (lf 62129856913489) (lf 1695879)) (node (lf 10699552943005631823907) (lf 999917878962077846) (lf 1720444884832075870) (lf 819244)) (node (lf 31339772698647) (lf 69825498701915) (lf 3408193) (lf 16643981379))) (node (node (lf 1187857) (lf 1630403) (lf 7449976939) (lf 3375473)) (node (lf 4228128799) (lf 14832738501) (lf 1085498367919390896) (lf 85772107743256)) (node (lf 127555161342088) (lf 123709622395033) (lf 3514795) (lf 12214632502)) (node (lf 4228341811) (lf 53332690051153) (lf 3195211) (lf 14227767375))) (node (node (lf 1204243) (lf 98531217821735768159698950) (lf 68727060930605) (lf 3539321)) (node (lf 18144022470681) (lf 62128917192777) (lf 2089143) (lf 136349643374616)) (node (lf 12819226795) (lf 53332555816989) (lf 3227927) (lf 136351925076026)) (node (lf 1423172670513840156) (lf 1013431976446263456) (lf 3359063) (lf 17046683727))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458065109076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35738356244527) (lf 7181492323) (lf 3539287)) (node (lf 14295441555) (lf 44535120453701) (lf 110016382146554406048989228) (lf 3416479)) (node (lf 35736342732825) (lf 123709085556937) (lf 2039929) (lf 102265050841116)) (node (lf 1450033) (lf 53332555767837) (lf 3490073) (lf 109964048269376))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 140200686117047) (lf 13208364209916567371814) (lf 3473761)) (node (lf 100615985504407) (lf 647245) (lf 132507192090855) (lf 1105964)) (node (lf 123705863938201) (lf 186923151433810) (lf 2072701) (lf 12214255660)) (node (lf 132504104607889) (lf 123709890928797) (lf 3424567) (lf 14227767363))) (node (node (node (lf 647215) (lf 139654889193596) (lf 647215) (lf 647215)) (lf 12953567408) (lf 13282160193960349040712) (lf 3539303)) (node (lf 102815008792731) (lf 5436448837) (lf 13577312605488510992432) (lf 15033491552)) (node (lf 10846928735012479320070) (lf 123709622509721) (lf 17114718399) (lf 17046683692)) (node (lf 11437260579666835947558) (lf 69825364418591) (lf 3178821) (lf 13422420040))) (node (node (lf 3288473609) (lf 55530236715013) (lf 15906726059) (lf 3359091)) (node (lf 6375596055) (lf 778319) (lf 1007667) (lf 10201096216)) (node (lf 3288702989) (lf 9150562459341049888920) (lf 3211529) (lf 139650191573046)) (node (lf 12550750362) (lf 1585320401457250336) (lf 3391821) (lf 15034081376)))) (node (node (node (node (lf 872488965) (lf 139652204838996) (lf 872488965) (lf 872488965)) (lf 69823350956079) (lf 1603340847951945826) (lf 3178845)) (node (lf 1745049) (lf 12101424440460528091144) (lf 131957302051020) (lf 3359103)) (node (lf 35736342700049) (lf 132505178546321) (lf 206716307046456) (lf 109961632350236)) (node (lf 35737416605713) (lf 68725718556749) (lf 3178785) (lf 117660629778496))) (node (node (node (lf 9740205138888510980100) (lf 16643981412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 140200551866543) (lf 1071984270166769830) (lf 3195235)) (node (lf 1253401) (lf 12175328519692063703106) (lf 140203907735727) (lf 12885426183)) (node (lf 106113677861009) (lf 120960776315076) (lf 2072796) (lf 1597484)) (node (lf 3959840803) (lf 139103053717709) (lf 3277113) (lf 15033172035))) (node (node (lf 1433745) (lf 12953452704) (lf 16712016103) (lf 3195245)) (node (lf 981871590655615122) (lf 7315497029) (lf 132507192107241) (lf 15436144742)) (node (lf 15503646887) (lf 123709622493385) (lf 3227907) (lf 13087719478)) (node (lf 104465886920854) (lf 140202833862875) (lf 3293511) (lf 123158724870216))) (node (node (lf 5436219409) (lf 117111747322053) (lf 68727060930667) (lf 3252619)) (node (lf 12819112095) (lf 1827023) (lf 1666398938913718322) (lf 13892780056)) (node (lf 7449485359) (lf 14967087323) (lf 3162383) (lf 13893058618)) (node (lf 3959791645) (lf 123710025212065) (lf 3342673) (lf 15436734566)))) (node (node (node (node (lf 73735) (lf 131955757547606) (lf 73735) (lf 73735)) (lf 69823216672815) (lf 1892455) (lf 3211615)) (node (lf 30238247673875) (lf 114912455614601) (lf 62129856929895) (lf 3473791)) (node (lf 87045020344130017658339344) (lf 8855446076609906966672) (lf 8523849851) (lf 117658213859356)) (node (lf 11216124826914795126800) (lf 105181121517887267174711324) (lf 3211559) (lf 131954281152576))) (node (node (node (lf 900803498022609030) (lf 136354877866086) (lf 900803498022609030) (lf 900803498022609030)) (lf 9371806279240076607646) (lf 57731273498697) (lf 3457381)) (node (lf 1261038683667218440) (lf 1925325) (lf 1974385) (lf 1597575)) (node (lf 8264866511433774596240) (lf 1540282755446358038) (lf 69827243663455) (lf 14227767340)) (node (lf 31339772796951) (lf 9298154428528259072156) (lf 3309885) (lf 15435874371))) (node (node (lf 1695903) (lf 680003) (lf 16175145161) (lf 3285391)) (node (lf 10478164982626875817996) (lf 14027432133) (lf 1085498367919587536) (lf 16912449543)) (node (lf 1908903) (lf 119311307448473) (lf 3350935) (lf 116560447045686)) (node (lf 66524816023577) (lf 9371954918371161129118) (lf 3457353) (lf 136352864600136))) (node (node (lf 14027071633) (lf 56630687899719) (lf 62129722662989) (lf 3449251)) (node (lf 12819095703) (lf 62127843418185) (lf 2039991) (lf 10201366552)) (node (lf 12819243183) (lf 1810525) (lf 3293455) (lf 12483067962)) (node (lf 8389140525) (lf 1013431976714764496) (lf 3473749) (lf 16644694136)))) (node (node (node (node (lf 1122439) (lf 15033204832) (lf 1122439) (lf 1122439)) (lf 106115691405471) (lf 61029808365639) (lf 3342687)) (node (lf 84022336846697872777953286) (lf 7969930299079227113608) (lf 69826438324327) (lf 10201653272)) (node (lf 106113677910169) (lf 6107619411) (lf 8523833435) (lf 131951865233436)) (node (lf 132504104607919) (lf 139103053766869) (lf 3522861) (lf 13422362691))) (node (node (node (lf 253969) (lf 138554572243056) (lf 253969) (lf 253969)) (lf 4362592289) (lf 66528037642341) (lf 3408231)) (node (lf 10805780617) (lf 1925315) (lf 62129856716849) (lf 14228185172)) (node (lf 1368103) (lf 123709622509781) (lf 1720444884832075838) (lf 15435874348)) (node (lf 34638307680295) (lf 69825498701911) (lf 3440961) (lf 16644595832))) (node (node (lf 1140957193) (lf 1613893) (lf 7449960547) (lf 3408241)) (node (lf 6375612447) (lf 15906480325) (lf 1085498367650955440) (lf 10200907800)) (node (lf 1400875) (lf 136904298930329) (lf 3522821) (lf 126456051843126)) (node (lf 8254906427) (lf 53332690051105) (lf 3244363) (lf 14228774996))) (node (node (lf 1237139) (lf 127008023060679) (lf 68726792429645) (lf 3187075)) (node (lf 53328528793629) (lf 53331750363153) (lf 1892567) (lf 138548666662936)) (node (lf 16040452267) (lf 68725718605909) (lf 3277079) (lf 138550948364346)) (node (lf 1423205656265441308) (lf 1013430876934635680) (lf 3408215) (lf 17047347326))))))
set_option maxRecDepth 524288 in
private def p2226074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13624cdc04f009a08da32bc2ef05d60ff22bac6570ae926661b881e2932f1dd43c083bf0ee509ce12d8272932b112c25584de932703ec12543b781a20eda300c3190c0214324c8c319064d263e21c8508931b092412780f711e1088e112822300b5262e0d088f0931317f4338407b806201ea4c3c31906711ab6356805a930b11a40b24983834a2606019815c92ff0c7c1dd833492fb145c2a048cd887e142233bc03502b919d633a86770cc115a633785688c032334192455b8ab618024bdc48b0a5502fe03880bf006d25e643e868292ef115428a49758e4a07d43a345e58bca0aba342c46b0a61161e2c3862b0cf614322acc5590d0925ce23484da92e30c64132832911fa1032151c035054525be203840910d125b61c2832692d7114c4b4c35b0a29259e272832692cb026404b855092a709944a9468b813607222c4c589081918de08483e88b131a2c31b45858cee16122b0c5610b1115c62b8804892c709dc4b0c4010849257e02485eb0cfe15ba4aec1eb0f01256e338850c92b31e040f4874682a7054c127824701de060411b49578a12219443849558632143c46ac8cd064d17062e083e88bbf177c15745f391aa2522288c5110be5254e200840c87bb0a3419283dd06690f7e1ef80b492a309942208414929f044c05a48d991b210424a6c26511c5252e1c3894984ca0caa2f0c43d0a1d154e15785530bc1251e23c816a928b144c05a867b0c56161a43cc8790b09250e00c801b039517f634885fc9283086c0f1493f81020dc4067493d825e0684126493b8952122426b419d833a016a49cc45709c1176e0d3819f00b5152e2a585db055d24de0ca8935860213321b9c0f506e60f5a499c319066d24c61488069051924be273854082f3060c0bc815c925b1a242fac6770be924ae10a81c89253126c26249278bba0aba492c1e90efd248e117823100b523fe10e88fe92430efc2a0491d81da078c0f380ef1239212e22c884a8dd31a7c374800c8cbb08a4115805a8c7b197431e491f833a057248ec17d00b5246e012890e923311ac48bc3770a550b7616f82dd0a5524561af85148b9b195c2e649138cf221dc482491190fe10a2487c4f309ea0a0a137c26f11c924360fa87428ab31564485c6730a191a2e332868a9213093c0778246920f07bc371426f854a0a8c1378316920b100421a8410920704cc1af80c0920300342fcc25b04ba0a8a2aec5f90a12157433d48ff843e016a47ec6370cca17da47bc14b11ed18ce319855911f719cc28448f982ee03bc02d48f78446073a47ac19b02960572479c2eb05da0a92425c3610a29162e2b0858a8f431e8435c884a90cb219431948f18336016a477c65f11db1a1c31948d391a6233a475c6330ab2197c26648e98442078a473c1fb03de1dfa472c2a505460b5c139455b8ab61892471c319065123862df88df8ab619d428645c3887e170a46ec87b0485222e39786a71095170e121888b0b85236e21f850a91b313a419448d78da21eec42548d587d222c645885f291a7233428748d18e56068c3a04895912a18ca467c38706552336436867291970d5422c8514919310d428547a98f520032463c30b0549231621c850a91871afc3ef805a91831e8435c800c8c6b19dc31a476b8ed61ab400648bf8266030245ec1a302b922ee0d184de91731a3c310465d8d22197245bc2150a8122d602482af0ae21a042ee48b3876214ba2e0c5c10c5318ac31448b18d0e188a320c6770c8116b62b085ac915f0e1c08683e48d1f1a4434748ad8c8219dc34a48ab8cee19d2454c87d0ce1229e24d84c6914b0efc1f248a38d2a169e33b85a691431a5444fc6770c012226235852c90e707dc3c345118d0e160a269c87309a61f6428884ab09e21f5c44485088ccf199c277489d86320e4c193489b809200bc2b7867f0ac9226621384eb0395222633985590c661f4c39887d10802222244bc3770a5115e62e885578092155c2bc48958ab2224e339850a91230e341f2488f824604d402d488d8ce2142a445c50f0ac219f2444c481081d221e2ae85f8910b1a1c34245478b4a19c2269c51109561f4c43984f109fa151c3eb87510a5a11ac3e884d3048e1e1c20081d31107142c440c6730ab218cc207487f8c6221f6348863c8b4b1a442d2487b8cea21e633b85be8aa3001c024854d0d0215c22a7c0070aa2153a43bc6650c6d21ce43984f10fad21d62b085c290e7144425585630fa521b634385f28a2313c427c87d70fa614442b1c4350fa1144643687d909f21f4c27e875109e21f5c2b1878703a6144433985590c6621cc2964233809a013c119487388d61f44438c401081d21a600382af0a9e19bc2ef456389fa1d4427d87cd09e21f5c2a482030d721f2411582290442016c3b681a7035221a428786710ac616940e4809b0dd621be097824e90d31ae43d081d510d121b6398854910da1e1c11081f10ed921b60fb873090d70c440d284de8aab001c2ab855490d3212c37548678d0a2196343867290c701240cb856f0cfe1682430c44d029e057242fc76d0eee1dc4132832490bb059415fc2bf0019216e04d833890b30cdc27681c890af1d7c21c876090ab21240eb81d30e9e212c370485390a220ac21c882c90a310fc21a8834909f1d8c0e8884b0df921363be81e90e85212e042800c90931aac35881d30da9) (ReplayFast.packedGroup 6 0x6a404c8212945313a42144a278bbe10142a74a258d421c2c45a49e38c16280c4f188b4944727a4510c0990169194610a853e890f121c15786508943128429f4a1f830e131a50ec4990a7d286e38c8a19811219aa50bc38f08f711ec2944a1585c60b9c1f0494384ae094c19246a992861aa2509c2e305d21312508c7330d4a1cb445a4a0f8fd21ecc36488b4941b125c21249dd849e27741244213842607224efc46d13be11dc305495f898e13340b8895f0605282e3fd800b0cd128261dc85408d231f7c3484a078f6a122c3cb47bb905a1fac24587ba940b0c2c1fd4a038432085c2b84a0181121daa42ac4cd10aa0c042b849ff93d60c9c1cac60f072927f604486e893f705bc29f474d93ca06a43a649f986f20f924fbc019002e02e24fac2e305d2132a4f9c2c9058e0caa359c5e50a9615542e381af0d6609b24f8c2e305ce0f9a167c2cf0655184e17c838307c1183e19382cd06510e562a986130729164e4f5856f0a9a183c30d83c90632238c19382cd0729035606a8326818b0c6c062838113d6164a4f7c9eb079127b612b82530651039e08080e7016927ae18d836b064d27a606e80df0a81163e2c7811893cf0ba4173853c93cb095c12c866690ab133426382f910a9278e24e853e93c30ca4135800693bf11b420a82690c1526f604d83bf1379277611285da93b718841f249d9893614f24ebc3e7097e150a236c46d0806103a4eac31b06f20c9a4e6c821139a20524e9c381064d274627b8726939f13dc3a847b58f161ed24e6c319136d272e27884f70ecd272600c8017016d271e10782110abd2716182854b0bd5175647685d48c7718ec20849c380fe02aa4e0c113020e1c624dfc7550016198a4dec319129e0cdc4ddc5fd0b0126e647784c6936f0e1c19349b58a4224824c6c521109d261629e88a10669249e132841092370de41c185e4921f0bfc17a816090ab1264305484f893614fa3e2c55f0f87172c13d4409880210a20b0c3bd078622d209ec161081204f23dfc7350e82122c3d447bb801618ba3dcc31d064d1ed6005864e8f6311e44a847ad85f222d23d4c00b0c391e96005876a8f47002c3214785801619922bcc2e50af209f23a7c6bf0e5f1c0c0f487068e1b13cc27a88148d7f07ac0fa87288d7b11e4266455184a218442a846a38d46078a35bc4030ccd1ace20286668d47033415e4691801619ba02bc05100ad1a1e36a884e8d030bb448d467f8a0e2152006c6d1001919ae363866a8cd31b6433446658daa1992331c6ab0cc5193e358864e8cdf1afc3d4464b8d86192a324c6cf0c91190e35186428c5f1b2c317462b8db618aa30ec6a70c390b0e35e82c28c231aec30845bb802a16ea12ec02504b9094635a82508cdb0bb4487428385da0a0a140c2ed0501185635e861484fb0b9413e427b85ca09ea13cc2e504f109f612a827c84f7095413d427984aa09e2161c6b70585002e00582c2801b1eec006466b8f620032334c7c3001919963df800c8cc71d3c006464f8f0a0032325c7ad001919263dc800c8c871c34006462f8f6a0032315c7c500191876397800c8c2b1e9400646118f4600322ddc6b300190af615e800c84bb0974006425184a20032159c2b30019096e12d800c8b7316ec2dc45918b7616422b5c5bb0ad50abe30e82ae8093187402445cf8c3a173a306c66f0c91166633785988afb19bc2be45cb8cde172a205c6810815182e3408926800f1a0400346098d02193a302c6810c2116c634085b08adf19fc2b745c58cfe1852075c5c501d5004e2e280128b3f17142cf45958d0e16522c6c6870b1915de34385768bf318ac30245d98c56176216ac66505a915ce33285728bd3199433145e78cca190a2ebc6650bad118e34884628b271a442c9413d8d2204f2277c66b09dd178e33684ee8b2b19a427744638c96118a205c62f08150db6306836c8b2718241b6458d8c160db216ac5e905a915de2f382d4855f178c157413d8b2604f22b9c595027903ae2c680ea809315dc024456f8ade01222afc5730091004e2af801284df17e4137496f804226324b2c01912c9177617485dc923b09644b7405780ae2472472c5f911c9213e3df884e9137005c44d491b84ba246a42ac23910a9260e22b898290e310d4438492b835224aa0a3c01b028d027e00c809e8293006c0a4440b84b2102a182c2e3060909b6129826c894b0ba425243cd85ce0f321e4c2e707910f2e17383ca805f005c017402d802e00b213ec01d04f909ee00e827a84f3007413c430385c60c0a051c0190145028600c80a0921f09744874037803e00da18ac2eb06290c4e1758312862f0bac18b40ab804202aa056c021015912c617884b082a3008c0a843d785de0f5a138c25b04e112ce17884b287b30bbc1ec43d585de0f52141c25d050512d617884b485030974140493f82fe261205fc01f017d036606c893e86e70bbc1b949b38936100421345758632026c19b42a384fe0a8a2a6c5750091001e2a680068ab30e142ac49b18cf221dc20a48f980ea23e24d7c5170ab3156429446678d22199a2eec2af094a17743408652935b1a3c33846ad8ede1ab2433c8670a5126ae23381e09353110c28749a7844215224d2c3c7078a22d24d1c4ab09b1163e2c7804893430f841438334933f1b0c1dc833c822f012408b858f8ade19fc2c7499d892a)) (q (ReplayFast.packedGroup 6 0x2a2657e875681632a240588b04960f11644b44b059592022c0488b038c862c060fd861c959b28ac0fd87149597022c32740b19512116427a896901622b3450d40b181622ae456587169573022432540b1877e02c2544c463096e11645448ab90a2a0d6c22c852f0a2a14b41aa82e114562b0e57f848e9573116440683550a292a2627a845915122ae44b4882695730c8429a83db158526d610a89b4951311642318ab90a2a0c8427984b709ea0d6c5808a89104214bc1bb852d08d62bd447e8990960314bc29682e10c96123c0448aff85820ed255cc4f508b21d643b2851515d20d541ad87570eb6042455c4afd8116198a57dc1f50e452be60fc8af783ee28da57acabb103d2bbe31780890e352ba63828ae38112198a55cc3bf15c5118e2318ae91571118e22c8ab908c613c428a835b06aa13dc5778af18dbe27f40fa86dc95df08e40e88ad70eb61d5c3b283bf02262b8e5798ae29573116428a835b06aa13dc27a8a5115de2ae4578878f0f221e6c3c68a890e952bce1bb852e95e3116428a835b06aa13dc27a8ae5102e20fc411876110122a261df852f0aea0ddc5444aef8df62b943724ab988b214541ad835509ea2bbc572878f0f222ae43c64ae588b213c428a84f309ee2b92577c4590a2a0d6c1aa84f5102e208c55c880894a31164278851509e613dc5284ae583462b940ae829b09be138423284b5030a091a572c1510302091a55cc45909e2145427984f701620efc528c79d10821ffc36d81a3048e2ae447f821d02a2260a058c31915ca02c4528896c95db07dc3a04ae995ce07445744aeb83ee1cda574c4f703ee1c9a573c1f70dbd2b961c28ae387ca188c436899085bf0b7c1394ae18f1a064439b4adf8f2a064439f4add8f26064439e4a5194a224ca564c66f01122b2256dc08b0c552b66197808b04b52b5e3ce81d10ecd2b560be816495a71d1c31581fb01121c92568c01f00460572567c21b048d2b360fd873a959707ec39c4ac98e2a07ec39b4ac788ce0592562c31915830efc5604ac3908e206c40688270eca0c641df85750bfe21b433489b701121c8a560c1090ad92afe23a8aba957b280c2b883c30a812aee2008433081d2ae6123824f133603bc02d8181030a057414d84de956f05440ae4ab5877e17f4347893303762482559c87d136525e64bc85288307138426f8183097f119425a446389ee13d43ac81d10de503c63d684bf08c502ae07880aa8f471c4c3d14a5f84ee0efc52f84e309d22612558c7f7091612243c24a0989ca28241ba47818f0207cc3924aaf92ce14a2556c227048d2aae19484e908192aa62758882954f0bf41f04a278806289a1bec37d077a0f82053c0a701812a8e1d9897a953b04a455141539402054a54ac76f07422a72500ca010e9d054e4cb877d02a61de421a877682a71da40a98a94954b1dec550c1a3048d054e0a784f902a52a563b48aa10cfa158421889970efa1dac3bb843f0ef602140d186e302ba093c0138a949547046c02d4aa1932e14343be4a9f824a093a54ec3b30f492a6e4cb85130ef92a66034806507cd2a5e22b84de912b2254438403380660a8254ac0fb0175265e4cb877f0e5207ec549ca010e0d2a46145840c951f04b41274a8d84ee0cea1e5c61707952a2e12f832e951329444c84a87870a0f92542c4ed067122e62a088b907c92a0e04d8277130d264e34988ed0819175620685d50519156e10189928857126c21543c18ab60f821ddc3c1077622d2540c5e70bed22b624e8499116910ae42788ad0855156e2ad833492c310cc24d8960936710cc4d949638936258a53fc27b12fd29f62718a7b90ce1422531c1d30a15291e523833a9163213c27184248b5712fc3d6851d0a7d169e2d585a70bf21a54531456d870e26dc45883e4807715bc2b6803a815b030403f80ac94f30bf41f34a7791620c92537c51d14dd29d618c83348ba70a34212887d0ba529ce107818d048529c624d884f0a8614740b04a6f8a3e22d2536c263051929ae04a833c94d313a421247ad86021eb2533c09b0d1613b419b4a6590fa1092531c33709ca2482530c2750675295e23c84c6949f0e7c297463d8c7a10924cbc4f50ee6295c2188a4f0eea13c42798781132e1de422a84590eee1dec3b68401093609dc52fc4250c8a19042fc8695066a28c62728a3a8be70bf408483870be523c652e8a310446046c478824694bb04a452dc1a1049d217e436885e94b30c641938a510669295e27b8749149e1454278852f09e613d41bb87790ee6265c196877106320c9c2f885fd0aea0cd4371827706c21db2528c86d0bfd293e527851506b613cc3bc8777148a1dc427a87730eda25c6444843712e1293e296846b086213d43b98a510ee21ddc227877912e2293a52ac40d14a723f41924971880225c2528c52d06a20e9419782df08b209c242fc3190642217a527c4590ed92936045876a94970cdc4dd80b49493042405a4a478bf21912522c3a50a5d05ee0bd8164948703240f1419d834a0672520c4f51035175e132840104ee25c447185f10bee21f42eb842509760a3214fc25f053d28fe273853e947b06ac0d6800694770efc29e4a39881a13a41924a378e0628d6044861c94670c644b648a3842a06a44da88a30d1528c61118248945f1c74516c0890c9128ae044866e836306c418e85948427) (q (ReplayFast.packedGroup 6 0xbac17880590f16068c0ab84de80b301642468734966f10d444a448d966e2ce215cc73505760ac424887f300b20ae415d87bb166e123259cc1e90edd12363b7848d03d21e2a246c48d0fde11ac17582f1117610c422b8b38967718cc2074b398f9210042978377081e185431c808b110e25243ef4b3783ce020430a405980b20aec0b24b35825a0fea4d3c2ef05e2269a246c44d091923ae22082fd11d52cce52e88ff12d12cc607280b4937326e455d4b2f8d2614fa42dc31910b52cb628b8920965714b4170852e965308540e34b27873e0ebc4df4b25955e19ca4dcc49b13712c7e1d6852e85b7137c16d84d896370e1453d4b1384ca2aaa588c38506552c3e0d1824a82e715040b9853c95ab093c12481a70cb92abe4368885155d2a060d1824e944b0e842974a0d8a5e14b455183a113ff12244df49fd891214b24fac833041a1d724f1c0890cd1272e1af8976937b032c1ba49a5873e14aa2d5c2e30b55257e00d895e92a727b44a940cd80120332249c023004a10ba246c2ed05e210ba15bc48d056e124a359c2530d65258e4f389e281e30b8c078495f93ea257a2c9c2e70b25254e17389fe921f0b9c48748ad85d222b23d6c2e30f590eee17383ba91e70b9c4d240c58a4a03122a8c5bb0aa10586173816084df23cc13745d78876175a388c71114491f6e0e889bc835f10cc4b1413d835e04f2343c43712a502ce05780b28af300742bc4057809a015a33fc67f0d0d1ea60488a2a8f4b02344fe47858e6a1ea23bec76f0f4917463fb8784850700941414281804a0a022aac9970ef90f7618d831d0aaa17442f28279141902c62788ad5101e13d440e83dd015e13cc41d89cb150202c43ed8b2110652a062788ad5101e13d440e83dd139613cc41d83190d461c944198b210fb62c1c4148a490a2226da529c2650a5a14bc235837714a6254a1eec4f115aa203c27a881d09e620ec1ee8459161d19b6540832887bb2c44278870107ba2b5436d866d006a2392588c4f109ea207456a880f09e620ec587c7db10662c3618c8401086e09942088639110e0ca21eec4f109e620ec27a881d0e020d843ed827706be20a456a880f063220cc200843704ca104431886390bfa176444383dc9493026c524487990f202d256ac4f115b5130e3ff800b0c5503c626180f08d47022431540cd819a0b043518ad503cd08760f181e7043a059256bc43b04ee29a2264c06d00d61322534c5fd10fa29a419c4ab78a06020a545c8a1147528a623c818b098d19063208695131925a6123824903362a72059c0db09e207644b48ad7156e13cc5898b1f01662c3c59184f5162102ce21d849b09ea2c444b1863f0c8a23b444285d90bf22c6c5868a2906a22a2c0594a2986ee0e945148517052311d429440b384ee100421d85d305220bcc059833b07720fdc20683a508ea28a258dc26516352c8e21d849b14bd2c7647e8950956f1d840e88796881310dc204492783ee1cf2239c4370802249a131c2ff022a0fa20bcc2ff07cd036e55b845503b214540bc84f709e613d41318473033a036c59186eb0de61be437086e90dee09dc0de843708022c9459383510de22c744c34b2781160d8a592c26501161bc2591c4f509e625a45888b13163e2c8c3a5872703ea2ba2591c1d10c9e2c840458b0c9643100421b826515062c76585841088e71ac435581d10d3d098e3c586ef03a21d5206dc455156e13dc27a84f30a2a13c40ec80db04c61bdc37587010de61be437286e1086e100413b820d085218fc322864111da17e434a84730dea0d4449386f088e70efc49084e50669098e4b48b1115ae2c4c13b8b1f086e100458e8429161a18fc322864106a223b42ec85f90d2a2c3c4bf83bf066a0cec2728257003202cc04d8411081e0a4c3a9874b0e4e098c23982ff08c622d258ec27704ca10dc2008429163718fc4cec86d11c505e6279845509e207644ce82f302f126762708b1b09bd05e622a851502f20d141a88ab703b213dc58e896916222c34589899d163f1e4c0e8875c933b099413b8437080217542e9846b13392c7637586f10dee1bcc37c8b1d04ca09dc21b8401092a175423584d8963b1bac37886f70de61be41328277086e10042e9417988aa13c40ec84f702f12ade22a84f103b2068c28a84f309ee060c0bcc17909b2137c16d8313009e2ada0bccb1b09c205e425a82b706262ade0398ab69637119425a8179809e00dc0bc4b198a2e14f2435c4d909be0b6c03b83128307068c0c1815d006e013c4358311096a2c5e23284e08307068c0c183f5049a2c560c0815096271e540e8875e96231e3c0e88758961f1d6c0e88790961b1d5c0e8878c95ff0adc57f4b0b8bf218e2584c80d160b022c3344a4784ee026c523842494b3022c374463d8c7a1312514c76503a21e6a4b4c78703a21d422e6c1f70c3902ae51483388107020c0554463841e128c29f41d989ea02c4379846308b20a1428384f10e0225a437a83bf03b21bda2d7c3190ad907664fe86dd0dea1bcc36f84790dd2022c3788319070e15b41938a5903b217dc2d788770b9a2aec13d456d821a15b257ec319097617d44b644bb870a0efc28b86890c4a1a5429483e1097628ea569cae70dfd02c627b8463096e11640588ad309e22c1c423852f0a2a14b41708355091e0b04315808907692b4e05884f115a5) (ReplayFast.packedGroup 6 0x2bc25dbc50d0ce623b45dac68510e12ece3d286dc8bdf13d4379456b86560fa405d806913e60a2c182802f0ad617ba1d9c3b307421ed25d8ca99017126662978b2b13320ed25d7c26906552e3e1c182f907d1275e5398243171e0f0c4eb4bad82de14fa4a9c4e50a3a254a5d5c51f077a1502050c0a116e122c624d887d0d1e22c25d4c4e50c1e29ba050c0a116dd2e9e0b88a6e96ef2ddc38b40a181420c845af4ba5810a190a5d1c0850cd11576221855d12952e860fc8b9583ea1d122d7c72303ee1c0a050cb9f01422db22b6c4f50e2d02862d7820d0142021404686430ada0efc5a7c4f50c95246e01a845911c902865cf8b6d0b5e2e6c0578b4d0a1a19cc436891b01420e1c53bc085011a190a050c20d0a1a19c434785a5003219ec314867310da19f443a80a0923702345ca40a180de065c0e380a10391065e1e18b4e82df090c1f4816f032d04161c185431726246c2ee810514ed01be08a824300de0fa25cfc0850cdd2e7622185089737074c5a64b99811219925cbc1f50c392e562768085064e0e1c32140a197260c9c27280a10a7e15fc0b8854c97270ba4173854291d711e40c888eb0f6116be2d78b91810a198a553c3bf154d163618f858c819f078406781e685f71eb425285dd0cb60bec2ab41ed8e8a07b4394456d870e043445c84e50ad92e3e4568a6f0a7d2e362a185410a3e22b253bc9d70485028618c831d014103ce45c83e509ca29da067c0f3019d2e2e2978b2b0a5a0e842d5c4890d21168e24487be832f01bc02485ab0b46065a4eec115031e090a3f9c39f13b9041608287f28033006400d81cc96e70b1c19246158bee138c30a406b80d62dca5c4c17102912e1e24a813f085d29b651e81c68af315e45364b858e7a09943984b838b2a14e42134917922e0f925c0c20d04121d225bfc5e104ca244a482c265120916be2d78b70853f0bcc14f45af96da023c04285030cd616bc5b3499d888626725bec4370fad26761328509133a19ca5bcc93316f127664ec833685e310f413b82f096f72dac2844a078a5e14b44d58a068ff710f43fd4b79867609dc3e547fb84ee0efc178c5090ce217f417887fa96ef1c7438f8b230e1d2dd639c873116461d025b9c06f07cd27e61de89f896e30214315466d8632099433681ae89df06bc2f384ee96df021433547fb8d1e1fea5b6c0850c9d2dae314867a8b5f0efc04685ae96d31c740fc883896cf021432545af810a190c2d7866e8ac710f42b147fb8bfa21f419a84e509d215043fd842896cb24cc4c4c9890a19262e447898b039d2d8e29f8463093e05825b0c0d507c92d7e042808f0cdd2cbe203849f0b2a2cba12bcb2b104612241d0896884ab095412b87ab077e0cd25aec019003a0cea5adc989066d2d662be89c696af19c42844179821605e25aac3e505920de43054b53877e29d23e2c2e50f892d4600c801d130e1b024a4c86d12912d3e08283e4969b02143324b4b95d620325a4c3af167d2d1e097811f00b50d361a68514967f002c3744b35801618ba599c19d10c12b5610184950772152254ec3a1076626fa503c3a1076617424eec3af12d1269e4d3882d08861f524d3c445087e1f424c5c14b00b525be005864a92d3002c33549238016192247fc62907c123e62978b2b073e1742478c4ab0896135a477c7970912281a447c0210046073a3ffc803075a1c523fdc13f0fef080c0e7405980b22cca3f7c05913151fae02c8ad48fcf01644b447e380b223c23efc0591539067602c819c8f9301644ee400b80b2002a111c05904451e2e02c88f88edf0164491465d80b219723aac05912dd176e02c85da8e6b0164447471380b223fa02dc05900b51bbe19782dd04e1185643b840c80f301cc03c815c8b4f114c28a42c987ca0b241f344eb87620e7c1d787a285df2a0c30386030b5a179c34584eb08490bb61df85a685231a1c47784c480b30a443fd80590a590bae48c83e88577097c15042b183aa1a2a02cc059096e0aec158848e8523185417687f70dde1ffc02c84f90fde10e42848673167e1e2c4428291134e1dba148c51b00b207cc3898291167e1e2c17582ef06ee0e1459a87e68ddf185417687f700b21bbc3f387eb0a2e11d421f8b1a8ddf2cfc3c586ef05da1fdc28b805905d60bbc09683fb06ee1cd423e85290d1222ac284843f0fd51bbe38981fb0e6911be23789628caf080c0f142ed967e1e2c02c82eb05de2d1c058851709360bb43f38b0709ea195c3e487e30dde13dc3aa809b15ae1a0c5a487df06a20fdc1bb829185221faa5a4cb3f0f1602c417687e7160e1f2432b86ef09ea1f8c5a3805909ee1d5454186030bce06bc3f5487f835e21fc34342ed80b22d1c17682eb0a2e126c27a87e3164628ec3e4869308b223b45a487df06aa0a7412f87eb08ea1004219840c9693145c02c8b47093613d43f18a3b0d2621b45194b4789e61fba531c43f14c52ade55b81ce968b04941224b4388d605aa4ecc4e513b12d061328475064a24b649685288caf0d7c32b42f1812a0cea02cc2f10ff6016429642f185e22cfe0fb87348fe704542ab42f180b21fcc17582f10f16068c26e46158c2a1f7a546c3bf151918560458614965306a45944b3d866610a259cc3bf1242156c1f2491184ca26c428746578266195a246c8ed0d0d0ae6200827712221a1a02cc2b90fe6)))) (q (q (ReplayFast.packedGroup 6 0x197c27981bc8af71b840e984f30df906f604f81bd0af6197e5cd8b908af715ec0de462d88b200d434088e48af715ec01d84f50b7b0d7c190828312361e822bdc4f516ce15ec046857f8e3a07d439f457b961a14de042862e8857118c23c848d0cbd06f604f823b0dc21be40e986fd01b6076437d86eb087613d4379831904ee06f428b86ff14a61bda0dec84f08561a640de85f9130d118e0c88a56853f10dc417409f8b7a027c29b8501047200ec23185030fa60a0c40a835d006a18b44158851106a1424339867910da17a439f8adf11c611e414f84cc8a6f118c28185011056267440a446389ee0bc62808836813f16f427b809f05e10f1642789ad131d0bc601d8b4d082e140c14187a106ba00d4042862d10a6142433988ed0c5e098630e800d08f221c204fc5bd047615ec281843d0a1219c443e85fd03662d445b382f104ee027c27185370849027e1e383c504ee0c6421e85090ce217f419c868f172619ec2ec867311da14fc231849f04ee10f448287b30c5e01f4130809e8af713dc5a685bc84c315ec2bf860b0a9a0984498462d88ae231a2dec5bd0a021be22dec6f70b7a2b9c37f88890dfa189e21a89568b83016c0c284de85770aec20645bf886a099448985088b7b036c0ec86fb0dd613cc37c84f50dbe1bcc37b847910fd161e04081e28b0b1bfc0eb8842807714d411c803b0afb2be43a289e315f515de0fc8a3689b72284497439583ee1bfa01dc03b072a07d439d4449813609f21cac03b14350b564c389bb016d09f643c824284c7139c2728953038e183c5d38542832f0e544b3406f89ee02ca01dc03b177201bc0fa81970fb613d4107cab90e2d065e27b8ae8831f0224006406f977201bc01d416f8e16022412840f3832a0c042e08242814707ac51b406f89ee1c9c3ed84f50e7100ee5dc806f0406082401d81d702dd00ee037820904062ee4089858701e6028c1c3803b0aaa281c390403b847a143433e859f0ac20ddc10482030226063c05d805f0075063e089850d0cf618a44f8867d0b3e15841c1838706ee083c1088209040602ec007803b831e2802007c00f0075063e0f0853102be2d0a051cbb900de082410180a302df15540f180810cc9028e08985870a1a19f433d85610c520fa431381130a1a19ec31483e5077e27c4339886d0f7219f42b08211041a271c2be80a3129d03ce57980f2820b0a3c14a843d04f903ce5dc81130b0e01bc3a18211041a044c286867d0ce619ec2b0886d0c521ee44f883e507d20efc05a80bb014601a45ac406f81e601bc39081f50209059e2b0886d0c5202ec5dd832a820b1d0c037c0f31772044c29381d70a1a161c338867d0cf61a3c43a8629048604140b3806f03ea064438f416793f22e4c1c383830e16275c38f406f8226075c286867b0c5227e4338868f172619cc436867d10ea250c1f4806f05f2275a082cbb90226075c286867b0c5227e433e8875048619c43478b930ce623b42b0858701e605bc0fa81690312063c385819706ee1c6c5db81050a3a100c2a0840f0786110c0b34105870605840824197896e075c28686710d1e19ec314867d10ea19cc13189490e3505be25b8bb90226075c2c3852715e601be08981d70a1a19ec31489f90ce21a3c5c9867310da19f42b08875128605bc0cb83e900de233c4f980bb05162ef2079cbb901e62e6408981d70b0e2bcc08981d70a1a19f443a82430cf618a4339886d0ce21a3c068852712860f941f483b902de06440f4818904c61dec4878949137a116c3dd852c82df075c286867b0c52044c1f481970ce621b44a1867d10ea27e4338868f17262eb44a184e516e62efa079cbb901e6075c5cc4167882609ac44d80ba81e72bcc5dc81130b0e12dc079869b0d261a6434a887510da18a4455824300de27c40cb83e507d214340b38743031215bc2f589f30609059e3de83b913f61d0a079cbb90226161c25b8b9302de0b54310862d0c46189443e887510da22ac121850d030e1f5c22b874313ba07a40b3816903121554551858501e60ee41e183bf0abe20642e5860d137a09e455884ff106e112429f849509b60bcc2de85768893138c2728537064a1094134844881e703cc2dec269105d16163de81130b0e259c45c83b902c2116c4de85d085ab044c25b89f9032e0fa416a85bd0b7e21b42c288ab0a1a27cc3de8b930226161c5de862780d202ea16ac11307d20bcc1f283b9032e27e45c98587096e090c037818704c61ef43eb8bbd08ae0b143a181e90aaa26f42e8897303ce0324332426380de044c1f4819713f22e4c286867310da250c4f98bbc82df2ee4089858702de18b431186250c4e21d443688ab048614343a1816702d227745e088b916c60bd413082d482df2ee4089858713f20f941f4826305ea218c0b785bd10da2d8e1df88190f7a2f045b184ff106d2f06272832504ca20ba0b7c11307ca1ef41f482f507722e4c0688527048605bc4fdc1e90312155448789bd08b62a8c2e8486387d20bd41f283b904c6065c5c984b701a2149c286867d0ce621d443689490486250c43181e90312243c22d8777137a2a8c59a4863977e27ec431416f832e05bc29f8bbf8a42147428f82010b7217925dec3050bda17ac305856f0a3a12822c3c6d30b0e27da4ebc243032a275a5ddc0110ad525ce2448972937b0e844de4bb98142) (q (ReplayFast.packedGroup 6 0x162c1b1897709e611240648801100e2c8c40146bf84fa0bbc35f8555163e07ac38a46bf8a5e2cac296866f0736020400585af88ce079a2ccc2ef1005162e17787ca88930bbc40442f18116199213ec27d0b32210a169c40708490a4e04d85a50bfa0b4a00ec2390165005e00e8017052509f657c8b0504f90b4e542868a84fb0bbc5a54211813616943ea8b870399082624d843b084905be1d28b070ddd039e24589fe8187030c0478449173e030e2248a590de101be13e80c301ce01bc1048a9281cf1afc061c27d02de030c037c2d303ae1434339886d0cfa15844e489ed05a6075c286867d10ea16bc338868f172619cc436856100760f6c037852701cd030e061806f0a021f020b7c0c304fa0b4c0eb850d0ce621b433e856110ea19c4347810713ee27b40b78b93048622e40c885010e4d05be10682d304fa075c286867d0ac2205c04a820301ae21e2061c06f04fa0b4c0eb850d0ce621b4338868f00760f6c05780c304222e4c517816f032e0f12108c5070a6a080c10885030f8108460f180830a0a035e0f081e305e2223c04082be818709f416981d70a1a19cc436867d0ac221d4338868f020e27dc4f680c3041a2e4c45c40c384fa0b4c0eb850d0ce621b433e810710ea23b403782390186090c0c887f315be0ddc4b383c481871f1419882d304fa075c286867d0ac219cc43689ed020e02ec4fb887514e619e42f4858b0ce21a3c01d83db115612dc101821103c6030c281875310ae1d7c24d823d099601a406b47c585a609f40eb850d0cfa041c33988ed10da21d403782390f8a090c0c887db0fe71cfc5da8adc8f8b08f4037820305a609f40eb850d0cfa158440b80950cf217a4339886d03ea1f1429887db86ee264439c47c583c212dc23589ab05e2215c453875e85e305ec0e7427d85de05f607182ef121903263e282ef0ec600ec3fa86d300de20643ed841704fa1c841d6884d0e4214c433280c91486079c0be8ac684fb0b4c04d8319041a0744083827d102e292c0ca818d0b020f1c17847db85de206403787c505de1d8c01d82d303a2026c106883709361f542c088170e420eb4318853108d62aec41747d58b4a1a3c51f868a8f8b13dc5cc872109ee24323e0c203041a218a037c4b700dd038e5cc872081c31a3c2d280e301c224bc0e4447784d211dc51c42d395e20b4c53b43dd86320f72079c11501e51b5e28e8b2e8547110c488400f802e003a133c4510545065e28b81968027099c00942fb85d20bea316c9f116a90a4621d829080bf0d84316400f80be003a12cc259144d0ae621b82b888c722cc5c542a386960a8a1c8c01d0f890e061d287f285a70b4c1b6c1f511150b4e0fa86de81af153430d8ba913de14f41b688ad072227cc06b82d309990db618d838106d911261778263969a1bf2073c1970a82039c224406f85de2be4421806f0faa1434339886d0cfa158443a86710d1e20fc3fc87c10dae1f6c231876504c622e603785af00760f6c083881714e6026c04c854d0c3627bc2a08b8d0722259a131c06f0a1a19f443a85af0ac200ec1ed826302022882131c50d0ce621b4338868f0b4a098c224446395f2118c280883888c72be441f82ef108601bc28686790bd2118a40bc10701691f6e177884300de143433c85e9041a1d94280883908c7126c21c84630e891f5657c86ff172a0234391446388c620c22d7c10f032a090a2d4c84f0802264a2ccc1f70e85164e046870288ff222c36f41978a3a147c0cb44498a7e150424e8592832f13940cb442b871e11fc29442ef8076112421584f310560bbc3ed882c85df126c215803b00de14d427a8b0710261f4413b843b0b321bdc27b875d13ea0bba2ccc08d117110ae224842b0b3109f6083827c8b3300ec2798b1f0afd10ae01d844900de166421584f50b521f542d742dd85ba0a723eac4f712ee0d6c3a88b1f01361c3c08380b50b06197e4368af3132116a621584370b520c6452945a9807613d4296852f1656192c244839b001510ae27a806f007613dc21585af160e1d443ea820d093610cc40b84e70d16197c2d44817841a14fc34b865f8bd2118c39845af960e1f32215c4f708562c8433687608857205c24d842a8b3313d401d8449160e16644b885ae8b7b11ac34345af882e16f4375459996ce1bca215c42b0e71112648d844915f200ec4e586ff148213cc27b896b10721d9459087d8828f16640a344498cbe16bc037891309ea13dc57c874510361c8c3b28191020e0834224491381a22bdc4f145af80760c842d7835b0c5a2b4a2d7cad3011a13cc2d7865f95da20fa2d7cb690cbe16bc489891b924e20c2489c49b085607e43a2442b887610aa487c00b1181231e58f88b98e3607d439e48a1963e1c1443cc1f50e4d218e5c081e303c214bc2968b2b06e2119c4df47db8a5a14bc595848907362cd234dc52d0a5e2cac244839b167d17761cd87a28b0b1f8418c82e505d20b9c4c242f18abe16942cc868b039a06ac0a4425382e2177204fc25304b21032037c03b013e075c0378585037a0bc216ec2dd04e51a0626f84e1091212d2178c06f013e075c0e88763107a0bc40eb8743032220bc31dc479007310cc4dc4013807200a4009863a8b0b027c057806f15f21612037c23900de027a32fcaf90fb115ee4f18722837b14bc1cd8ab10a59027e04f81bd0af6) (ReplayFast.packedGroup 6 0x1bc20f4c1e90dc509061cf8b48840b125c16942018186203c007870083db0ad4160848e832b0b04248418d91fa25320c4c337066a02741c8416d8a7a150c0b68a6e82a707b43cd872b03e21da2087c4350c5d041e0078b4a8203022c30e40d788b21cc2041c4f1007501be4fe88f8807700ec0c440678a6a02c201dc7a9001f003c01d897500761a8c007c00f09fa0072007c0670e9e03442be8b1f001e044c50d400f80ce003c0378083146901be2be806700de063a041c1e90322054c121887b153501be297852d074212242b981e91529019e033822d015e078c281808280cf15f42b8800f00ce035c0838101021e044c12089c10e0a1c6c350870b00de14b438f846b040903ce55481c881af019c0ed8571032a0804007825700761a9439d87030e661c9c1c388e10a1a03cc12186710cfa19cc33d818d0ac221b431488171492026406b42578322151a100c19500ce15f42b8800f04ae08042a342578e761c0c0b3c3870a1a19f433981670cf508060c381f502d2143438f87190ce619ec29788ed0c520ddc38d83e910e22524179871d132a1c3a0cac57d00ce15c400788c70a5e14b459588a106ee0e6c100843f0b86298c0c8818d032a19f4339856110da23b43818785102e116c23b832701320c6c50842018ae607d42d440678afa15c400780670202043c0898241163e1d6c100850d0ce621b412b8377132213ec40842578d8a1ebc342881f040b10fc10242018a5e095c296406780ce15f458f80d103b6149c2b8800f0402151e4708242840306440c681950e761a9439982010e4e16d4286854d0cfa02642b0894e80cf15f42b8800f0a8e143433e887500ce090a2a3ca0d0ec1019e2be8b1f0ae2141c3b1850d0cfa19cc2b0886d017602d404c852f06ee0e84296832b047615cc00880668607143c2a382b0840b143433c85e9099a19cc476886d0ce216941028aab13e60c0a2cec3ab073a0b0a181c95f04d60c0c0e38a3d0bd9160e00485cd0db115ce3df84890e8115c62b8803b016115c65cc8188840f110c287867310da23b410345698f86177a258c8a90a1d101e3e28a4887ab160c436889c87770c3c49c42eb88ae24ea033c26500cd08fe1c18bae847b25a4244882284771eec244882c841711e455d42078886099458989190655077e48e842708c215ca072c5bd1025003e007803b15f2211c190820303be03944ac41df801e00ec57c8847163e1c9410181df12b90816221850f10ca2c4a072c1e31332032c59580e50a59077e2978b2b0a5a0e6c072c9ab0985003e11d857d0ad200ec058800f0312143432f8672801f15f42b48319066208fc2ce80e50a1a19c433d86790bfa18a42f48b510eb227c41ea84b7171e13f427c800f03be077410382050e9a199c3af8857080e0bac1dd8570801f13f42b4859d0a1a08fc33e8561001e1d2404d80b4801f13f411f859d0ad2143433d86290afa080c3ac83d5171e27c433e859f0ac20394068823d1486198c10181e102be082c04d80b9001e18744a3862e87ab2c7c10183d5040a13f425843d5963e0cc410183d48eb32c7c10187590f821dd23accb1f148619aa2cec03b0162213401d82030162290c33245698b3a15a438b81f50e7115a6281859d0ad207ac10287048ad315a427d87728ad315f41018af90ad2167419089988b3b16740f482050e72140c316c4fb0eb1167610184fb0ee6290c32542eb86020bac49b456989f62c7c41e871703d61dca1ddc3bb0c590f56297852d07aa1dec2448a9487ab14bc1d081e303c2031c1ea893f0a9112c618c875b0226143457986730cf621b431489b707ca1c141dc85690a9111a604d8b6482ff11a40bf84b08ad314bc29684651539157e24583a90a55058e18d832681e31c8c1d5882681af01242ce854d0c36157c2b480bb13aa03c41e6816314f2000401740838106035a078c54d0c36275405d89ed079a0f9c53c889b00220ca427284e901e120f640d8b2b0a5a14bc0f0846710791d8e3fa87e502261d8c4f8483d873625ba074c2e70f55037606e8b3081cb03940748b6483a31f840e847f38632292a3edc09b14951f1628889908f570b9453a87e08ec7237c31246c1931229d22d1c9910c9507463d586c1116900760eb81d1003a1d8a2ccc9e70a2e1fe2037c52d0a5e2cac58f8598807700ec03787c503ea1f6c3a0852f0a5a0e6c2d147db97421f1601d806f0f8a1f6c2d4c5a90e3d1f6e3e28b1f00751f1657b857a83db07b40fb892486db0db434dcb9f0de10db626d8a7706da136a2eec8df0d29136e26d806f0df61a6c56945a98a5a2cac2978599891217722c5c0090dd1136e29a8239014200ec378449f94ca19c20a2c1c7039205140a1896483132434390417d95e60f92061c0c305e205f2033c0670312226a0bec0c302fa202a224c4230399030e27a80c285db026c17640c38d7e030a19fc0910b150bbe04580c98c3a07dc33440c389ee0bbc06480c3015e07643ab8801041a026c19f859905db0efc176433f960e032213ec49f0a7d06f621985a88193032422482f081930324224803b1015032613e80c908921b540de883d00de202c1d2833f15b1032622480c900761f12176c2ed0d16136c53340c984fa11240de883d01921f16178880a88931afc22447c183d6286a35fc0910116162e5cb864288931afc27a80c3015e))) (q (ReplayFast.packedGroup 6 0x1ab432b897d125e15042a186d9038e138c298841d08d61034365447780a2012c029810d031a1ab432b8a0888df19f42b086710bfa04340ea800914920df41efc7a90c850df62ba809b07bd08d6004808f0cde19ac0128023003e008411a80c101f60494321838706fa1424218815d034623944d3437d804a0084339867b10da18a44c8899f07c908d6004808f0cde19ac086850703660094010864f10921434339867b10da18a40468643115e0e1c1dc8991067a1b0a0edc6cb087e1b42086c6ab00a604340ed84fd00a20df411a888e86fb1aac280807f09ee1b5408684fd0db614840108023039e080c1e286d108de0df4338868f0a061b0c49086c703462a3a1bec6ab09ee1b541be850888df0434004864303de18721bec023003e10c445e410d8d56014402580530d5a13f4004850109ee140c1be821b0c9e160c36d80090c9e043432180910829043636a86db0012193c361807f08de19ac05083bf021a162c0eb86cb11922cdc33d846b0c52245a237c6d500fe10541d2808f0b16075c298846b166e1b2a20ac0090cde0ec6007836c86fb223c35543798d1a09240d087128637061425a429b864616520b6c21b03c103fe17e837d154e0efc1c583e702f203fc456816d09950a2e1c386bc833f094c09487df0e26067a129c249049e069c389421f88ae068c123824f043e2c540ae421f81de01c414d85c0839b0c3c027845709be12fc1dd407f843e20e403f8795039a094c1d8857e84a7087c14541cd80fe1e543b18806831b148445b41838a2e0c0423740df809e015409b40dd813219f42b086710bfa169405a80dd01be216207ec09901fa02d203fc82b00fe20d40e6883706361c34410873f0c92201c58387d3031a1ec203fc253039a20dc18d882112d61f4c386873f00fe09941bc8839090213c44a685f710ee1054218818286f30c6c410855f0a5e14b41cd83788637073441b8761015e01fc3af821f10720c6c41a84f50a5e14b4595848912460e841cf871d100e036c28843798912248a18dc73f08f2073441b8761015e01fc3af8649100e28b438e831b0fa613d40ec851086372c744a5421f8e7e07ec51741cd8e7e087c0e6828b8a5e20e210fc3770ec20a2c0e6883900fe1d7c0ea852d165611ac10f82c1091220d442888db0ce621b4476831b0e3a0ec4403840f09d20c9a18dc3db01a219241da421f86f2073441c852d01b21de45958923074207bc38e40d9843e03642d7821c8517073441c837910420a2c10f852f0a5a2cac06c839b0b5e248a145c1cd10420a2c38e81ef0ef10a2e58f8838839b0734129c649100d07361bc828b00fe1d7c3b081d50f7e1c740e6885303462a3c410831b0ab107363b0807f0ebe07541bc850f0ce621b44768253039a0c8c555831b89021cfa0e6c37f071e0754287867310da19c42d2828b04061fb43db86cd039a16540e484050806025c434826b065107360ea850f0ce21694347867310da0e141bf81cd0516080c3db86cd035606b40d489e10ef2165c110883b171214fa0e6c1d504061edc36681cd038e026404b809b035606a44f087790c2e08841e4892f1075094e03f875f0ec21efc38e837903aa143c339886d0ce2169414582030f6e1b3c193832b09da0c6c13481c704a620ec52e865c84a719cc44286710d1e26bc29f847708ea094a145c51b0a2e1de4110883a84db0e1c0ea850d0ce219f4339867b0d1e15844368629017602d446789d512ce0f9431b828b00d2026400882c704da171c2e2856f0a960f3410b84a086f3192440382490d9e1d6437c82470fde1f9c091871d06f220dc278883b09ea1f021bcc6cf0492091c3f3871d0c92201c3f7812310421d6437c81a3030e01fc3af81d50a2213ec1bc883a8a230f6c40a89cd0a2229220cfc19f048d1af607f83e486f320d403f875f03aa143433886730cf21a3c43688ed0bd21af4180883500fe1d7c3f687b70d9a20ac429873f08f2103c26384e309d2101424e8abd13c2277c1bc87b88d7b20d441588530d7a1cfa31bc3870c6d153e135854e8f8b075428647bf83f61cfa39ac08110b901fe03f86498116192203fc7bf0d9e13f441d8503100e28bc324807f11ee1cd43e1c24f049208943f747c1902a20844e681090f811cd640a86cf01f61cd441089cd0f830e1c2d4c5f50b511efe3ca87bf100e02442bf47bf8f2a1d8e00787618df21d6604286488307145448a81828b13075421e82770b111d3e53e840e8e9b110c220873388a61e62346c24f048e04bc389465f811e2024328c84b034611544e58ad1048e093c5a3818510d5096e161800b04b60cba2f6c5fd0d1e27622e6c5210ca116f61c985290d1a15f6443832a8ae30d541ad8afe87671c2424483b288a71e5c2b8878708a615f428a45a98c4a22922bec5710f0e0d243c783610dca13dc3a583550f1a0d6c3c8857d0be217f42ba83bf14a115f618c896d13222bcc3cd45718ae213dc5b680b30dc915c63c984f70afa1e443a58b6d0dca13d43c7857101361e340488709149216042fe84f301622a343ca4589813617f41498a6915aa0cea2bec5470afa1e343c984f70ae115f63cb835112ed15c65b686e50e9625342f885fd150613cc3ca43d587aa29222a3c4f50f1d14661df83190aea17fc26dc86d12d9125e2c4852888ef1464238852885a70efc19d425789b6) (q (ReplayFast.packedGroup 6 0x1fa19ec44d00fd0ce6227807e8587114403f42b58a0201fa14cc44b00fd054620b8150850710bc03f4281882e214a137c4ab00fd08d620b828283b7105c25a41c9882e0a020cbc86100fd05ce20b85048127024c082c0230da1024e0498105096e149c15b410d84ca0e145a086150649024e00481730cd6008c00886d5021a012c012801f03061b0c0cb86b908b209bc1aa83610cde162c01586db0a32024a0cbc17303061b0c00886d5001219ac01184f1032d06fe3188abe832f1b4400886d50db62c8c27986ce8307004427a86d482e7004436a84f50d8605cc00886d506a20e8c15a805100ce0f6419782d707ed05ce00886d5001219bc010835b06be162c0b1c10d0d72004436a84f302e50086004866f00221b54086801f0042058c3588903160e14542c586b9089e05ce03f8b210d95058e00480110daa030c08cc4f10c55041659586d8812714b436c4023802200ac36d80c300461ac2015c01109e21b52011c0110daa1154011801f117900561bf81628023012c0298051002a230c008802b148a1b62015c0150f520024581401580220094010832102e61b0c00a800f0d3e0d1c19e83d1082a1b6a00ac00902e61b0c25086b10012024c321810d002205cc36181bf0b1607540c1867310da19f42b086710d1e0f6c35a86bb032e072458f82030db225f451180110d86009401083b9067a0d0c35c86b1030619cc43683db0d761ad40cb86710d1e043429f81d50cfa15842d2801513de185c30d861f0b2200ac08c854d017605c40148a6c805718642e580110d86009401083b9067a0d0c35c810d03aa19ec2ec867d0ac200ac05d806d077a04120e4c09300220024321812d0491024e00881730d8606fc190800901a2024a0dfc01f00420d1c45f4173864200240b9864f082a06fc36c810d0366141c0b988490a1a19cc4768009002218ac296852f165611ac1cd82c309f21224365807f15761b420dfc00902e6193c00781f90f4a190a0b9c31906620c84008810d0a0e00240c186710ce619e42fe886d0bd205cc321812d011a162c0ea809b0aea0ce41dc81c903b62c7c36c83f907f60d9c14c8285046a04342fe857506d60ee435c8a050da2026c2d2831900120e3c0df862b07f60bcc1a084c5092a124c2a4807f040611221a0c00908fa18720dfc6d1021a026c029802500461ad435d85350a2e0d043ea81bf0d9e09ec21785c90966116c30541bf90fa169444c81bf0842199a1a0c6b50d76126424d8568846b060c004867310da0cc42d141db8d96043400881830ce621b40b980090c8602342c581d503920ddc2ce8601075a1b640ed86d111da11d43a741db84be19c42fe81db077a115c35c41db821a009401182350d722a0c0ed86ce846b009400f830b0541076e253842e830707242844173863222741938af30db10046004866b046a00440b9866f03060e1c0ed834103921424339886d06962644361434b801219bc1a586b9077b09943654341801205cc337866b03060e1c008810d0a0e06cc42480a10a1a19cc436832706320d020edc00902e619bc3358183070e004408685070366076c42480a10c020d0627d86c283b700240b9866f0cd6060c1c381c90a1219cc43688ed064a13a41eb41c98046007c218815d0346076a0c1c0090c8602340084173811e004600483df0d8612840868183035a06ac27684e707be1b0c2c581d50a1a19ec314867310da19f42b086710d1e08d4004866b039205cc2a0821903820dcc2a8805300a2012c05b802900221ae4194834111850726028804b00a604340c183df0d86162c0ea850d0cfa1584338868f046a002433583c30392230c1a086b909fe01fc237810d035a06ac2738009016a02ec0e08029005614fc251855083930024335810d030606b42c582350a0e0c841b4800f0d6204340ea850d0ce619e42f488ed10da10420c1c0090cd6162c08681d50a1a10743378507046a0da40e483df0d8619ec31484770db20e1454383e909420bcc1c2810d03aa1434339886d0ce21a3c012801f0d6a00544d783bd07860b2c0c186d108ae0a8412f832a894313ec315447795e60024335858b083a19bc283823506d204340ea850d0ce621b43dc800f0d6219e42f488ed0821107620e858b07be1b0c08681d5001213fc03f861d0d962cdc23584810a621b6220ec32d046907260e485070b16002433581090c8608d420e83688393162c0e4810d012e002433581130d620f7c36181d50a1a19e42f4867311da21b411a83410cde1046011801f001210440ae845108ae1b2c130807e88231a9c4ea86bb002a061c0d186d108221b2c23c88d9081e1334163826b04b1104621f86ca8393162c08681d50a1a19c42d28411039111be0848643083b0c843d44411801219ac2c5820302261ac407d824887bf04342c581d50a1a19f42b08235001219ac283833106ca0c8452483de87af1044365437382222ec211ac41d021a08d42c581d50a1a19ec314867310da19f42b086710d1e00243358051004a008423786c3067a0ee41f281090c8613ec3d486db06e60f5c193836f08ed11be0868009149226441ef441d821a08d42c581d50a1a0024335841d08de1b0a20ec377001219ac20e866f070a14bc36c441d804a008419e83b90ce623b4338868f0b4a0434029805100960cbc27f84fb04be01fc36d8373031a) (ReplayFast.packedGroup 6 0x112c27a81d0889710ec3ee831904021fe417382e905ca02c428b8984881310d420442e384021fe417482e308ea10fc26244098802102221dc08b0c21080621d87f1040213d43fa844b0969125e1d48532887710ec4fe849688a313ec3fe443b840210ec27a87f4887710ec37682ad05560a9c023804500820b8c308808b01121f74388863716d612d221dc0850c21080622887f509ee1d4c3f0843b04021fa420084090c8a17e425987dd05ce0b9419d809b011e1bb2259c2e705ca29d2100c4510fea10ec25984bf0fe213dc3f484370f8e212c2788977040208443c444bf88760ab415582a7008e01140208433141d12ce22887f508761fa421b88cb0f8d11463f0843b0966114433884b58a1212ce21d82ad05560a9c0238045008211be21a8a0e87df11bc50740f98a5e0e6c1f780f907b1114617382e508a112b618584e0894f0d843fe428d85ca0b8c146444b9112129a21dc44b0f1212b41b082b50ffa1d4c0e985dd0875112e22584ad86821fd2225c2ad05560a9c02380450082112c2568a0e8897112c29782e705c60ddc5bd83e0895b0b9c22582e30a5e0ddc1f086210d1e10fc3f8836103461ff412382031725112e22584978a5e2cac1cd8496889714b423584890fe21fa42258a1301bf037c33044ab874a14ba225c2ad05560a9c02380450082112a253c2ad05560a9c0238045008219e42f48a13089710fc50741df80b6024c1d184de800b00140ef426d821209b21fec45708950f6e1d287fe86d30f6c1b4436587b60d9209bc3db026d0ed61ed83b486c70f6c1b1431387b60c4a066c3fd01990fee1fd80cc87f30fe406643f787ee03321ffc3ff019904c609880cc826b04d4066411d823a0332090c1210199048e09180cc873b0e74066439b873603321ccc39901990fce1f980cc826704cc0664347868e03321a1c34301990d761ae80cc87e30fc406643f587ea0332188c31101990c3618680cc86170c2c06643ef87de03321f6c3ed01990f4e1e980cc879f0f3c06643d187a20332184c30901990eae1d580cc87530ea40664307860e03321d3c3a70199049e09380cc825704ac06643ad875a03321f5c3eb01990d4e1a980cc874b0e94066435f86be03321a2c34501990d461a880cc825b04b4066434f869e0332250c50d16d6285224bc00b0c210a362218265051a176433d850889270e1450a435b86b6033223bc0590aa911be17482e505c6100421b82650ba511462fe887d066a13a4204444f889e08ac124444f80a6093a226c671131d112e0d18676887708345c9440985ca0ba4212420595c220220a3c4010876081420484250bbe05c40a340df91562332066c0df019a1cec5b786f5001e1e440f881fb0eea016438c432d89c62cea097c271048e04bc050424383460c5a11ec393125a2272066c0cd047a1e44061882916de020c37a423d96de08f450c80cd104a209c121852d165625dc2268ac2848708f450c80cd104a209c1218aff065a10161a084f7042214b4595848e865b090c066882509ea0d8a07cc0f90491090e196823d8a5e209a08fc11f01250356339886d0cfa21d406a8242819b2dbc06687910dea003c06fc44d10050336413844d1006286c0688b6f0dea101441181a3049e091c06f80ef00b601c403b881f0cd6033427e82b3039a1f3c28189711021033602d88230346091c3ad81d508960cf427088bb091608f413780cd046d112e0a88b7f13061f3a202c81f080a11e439d440588961d6c37a81d5087e143c33988ed10da11344018a1b155609ac13486c50f5e1f94335846d081e01f4274840513a621a2226c08b0cd5112e39d881f08f20ad4466886515e9112619e81a309120dac26c4441857a0302217c06703c510b6218843507ad1086086824c882f26b4462441184ee261c5858686815717f443e80aa8703022c006437986ee26ba004c0090f850cbe0048378833f00240cf42538012094a108c00904210c6e0048734862f002434642bf80122b6215ec009168d0ace004841080b3002402c427180121faa12dc0090fcd088e00487e2833b00240ce418380121f220b7c0090579058e00489008233002415f410d8012088a082c0090f150326004876e8143002432e40938012176a033c0090e25016e004805a80a700243f7405182fe0d82025c08f0dd100ce27e8662804b002411c802b0dd214d405082b3057a0afc012836c805703242978009001e19bc15f8b9709d500961ed83530702096a011c457061e00ca010c277087a126c56b80950fee22c200fc4af04521522008c3850882099423a810d09ca13a424b40098022002408c80090022007c22c88c100a20414010866b16462d3a00fc009004219ac082802b0c56007c00880510126012c0118317004a13d43258b2311820a94150835504e501461a0801080430044004802106be1ba4025805300a20d44461835b068a058c3254021820a00440498009160e14540c188c10672192c31782710042019c0b7862b0cd20cbc0d784750a2e0ddc4bc401180221b5210fc4170635084620b821e839b105c0e6417f882e05fa03fc21100fd107620b8680882b105c5bb4411966601fa1efc8f100fd099e133807e87af268c03f414d829a01fa1dec42d00fd09fe13f807e874712b403f436b894e01fa0a7c14f00fd0d8627c807e869713fc03f434189e6))))) (q (q (q (ReplayFast.packedGroup 6 0x44e0c184f3159d014603381e080272b2434d880d00a212c405780130f1a1cdc231805080270144009833d03460dbc1278247009e013403880770b320acc26f826f046d041e16384a081730e6c1d4869080272e7c3788553101602e408385970f1a004c0ea8aad0ead004e083805100261f2c22b85531016201408984e108d62cda089c5970f1a041c5cf80130f960144187836f0615041e5cf86f100a21cdc0d1878d07d2041a05ccb9f0de2004c3e5855310160144402880f039a02e43ab81d506d2061c0d1878d041a0724464811311b90da6028873706d21e340fb8463901a0fa60fa84630e290da65cf836900a2004c3e581cd06df093c515824701de04da1b4c05100261f2c22b830b039212b426f878d08ca087c2af41cd834a073205cc0b903921e34086855e8393014425b873703ee072205cc80f173e1bc42a9880b100a10d439b85090cf618a405c878d022607dc2a58377114a161205cc051034604341234013973e1bc402884b7002602e40e4c505101902e62c487570aa6202c0ea880501721cda009c5890eae154c40586f103aa201439b80130173120459b40138b121d5c2a9880b0de2075440289a90ce2169405c878d00a2068c21a84010e6e1e9c1278a2b048e1c54101859901de004c3b88137035201740a240b98b121d5c2b78801050a07242a9880b100a10d42008051096e074c287867d0ce619ec2b088ed0c522e7c3788aeb101a152c1bb80b90a0a14b4089846b15220fa205cc6f1096e14b4282851106d2044c1b78a6b017116262b785858a0620022b7c56f0b0a13f440745858ade154c40587370b0a1e340fb880d0a961fec0fa83da8b0b154c405856f0ff60144074c18301d2157a2b7c553101620143ab856f101e1a6c13b8285086a075404d89a90ce217f41498a690a762de22b7c55310161d5c2b785e10ce2162434d456f8eae154c40581d50d35154e02885070aa5014602884b58f1a2b242b787710b3203d21b6c45906b61452102c2030abd014602880c3101e020c34d4051900a1cdc404856f0ee216143ab8051101e16743c68205041a074c1b681f70b8620340fa81130969167639b80590e2a03d40fd8599901a162e29680d90a5d03d62c5824680a3165c3c688e90442014412380f500a5165e39b81f50aa11646110855e8b0b15bc3b885850b1f086c567858b8492015c029458590121e341028805087e1cdc23c84fd101e0db40eb850b0cf217a42c1c4c709360ad22bfc22b0142014c09a824e8adf1cdc51581ef0e2915a608681350011157e12382490246014a2abc48f05820ed22a9c3f509e21e34061880e8aa31ea438a405183c201442a4454d824604d402d454b8a5e2032288c48b0b55141640484b18a5a14bc59584890961140631283e0854b0c2c15244ff86220332275c12d15010fd622a84f509ee12dc32f84eb0a2a0d040d184df150208441b183f489d713ac55044f984a6091c279c057012513ae24a84f5100213dc3ab851509e2203c1a084b70406087c32f84650de2026c0d180db09c213ac3e5836304ee20141888401086e019c21287710c8e16b449544eb896e197c06d81a30de213d440084f70eae13c440782ed095b115c25644bf826a019a20bc517082e213a25ac3db0a5d12ce1cd83a901bd12c61cd869083bf04d409181de894f173c32c414780ca10ea020c041028d03fe02080fe84db010413644a180822712002c0410009124e0208868828b01040a24487808229ba12cc04104b1045e020811687bb01041ee446f80822af2228c04114e1112e0208854887701042c744098082280a1f7c04111690f7e02086b285d3010424342e78082277a157c041055d0b96020854a85c701042a942d78082182a156c0410bc90aae02085568093010402442a7808215ba146c0410bbd099e1e28740840307544aa41d193da0c6430788f281d304d408640df8f6a002c01240d58632035428640a98dbe003c395404781522a8402340a9844e0884571870503e61d22023c04506320a0428484db0ce5011627e862c808301040228047054e0aac15681d10fea037c054846f096502a60e887f501be0b94173843b0fba02a43f08a75055a010402382a70556011414686028153080405483d10ffa166434b85e701be0ab40208047054e0aac02281d104ce1fd2054c0df055a010402382a70556011421d87dd01520fbc3e340a983a21fd415682ab054e011c02280410a061d4c054878903a6283c0e887f501be102421a84b081530d0c06f81d10fea080415682ab054e011c022804101d202a405087fd0b321a5c146c5e704cf102450740a98a061d4c0e887f501521bb40ea84a108a102a61a180350266030412680a900a503a618681350199037e3f4843b0fba08043fc82e705d20a343e380df0fe203a414c827305be0b5c1ef84e10ffa145c29e86990c521614249827f0686056447240df83a21fd406f82e281d31fa414687c708761f7410087f904ce0c2c24986210bfa0d2c074426788761f7410082e704ce1eac44f86950b32129a133c1d10fea1fa414687c70532099c14e86ed0896075415a8752896707443fa82010ff210ec3ee8b7b09250a7613f834305390a360e887f508760a343ee44a183a21fd410085dd0b31112e0e887f508761f7410087f9070a12820e8c2ad05560a9c02380450082) (ReplayFast.packedGroup 6 0x5ea036c04902e6000410b8219042a083410183bf06621434338867d0ce619ec33c85fd0d1e167c47686290bd209545ae806d1476138c272851f0a3a0cd4085806b00c20ab4065827b0b920b5c16482cd05a20e2c2648413022e06da065c2ad06ee01842938179088611140db811705ca193424280ca822f0ddc16880cb8e7a05ac0af853103ca1c6c065823a82170e442438289022d01b6286867b0c520efc000820d0432085c0b986710bfa070429c85a50862125415081cb00da042c25e8af307c1042e1df86710bfa2d7419882550cf618a433e859f0a4e066425286550ca6196c2e5860d0c1218141558061055a0b1417f844302160ccc333840b02761cf40b582d10909042e33d8629055a2a642ec86710bfa29d44bf828f059a042a17fc67b0c520ab433988ed0ce217f4223827b14ea0cd44bf810b09d20b441668412858b196c15586550b960bec17f8a7e855b0f241f2406d80020efc28686710bfa2d7433d86290092085c10c82a909322bcc1f283e100da0a9c2f58305088600fa0ccc06b054e16840cc42a1827e0714530828281ff0efc33885fd16ba0cc412a867b0c521a3c07f8391031225fc5188295893222b43d6811785920f841c5811681ff0efc33885fd16ba0cc412a86790bd219ec314868f01fe045c53c41ff877e2d7419882550002085c10c84e5090e0624168817082170f841f3810b072d01261df809b0f8a19c42fe833b04ea16940ea80010382072c09f81730d1e0cdc2728a3b092a0a0c218821704322d7433d86290cfa15841b980490cb210242d8839109d20cc412a86790bd219cc4768527042a083414a80ff03fd0a5621884a508ba103c19e882c838313b40e0833685030a040e5428b8d1e17f41df84e904e60cd2140cb3d170505ce29a850703660cc40b9427389c6107c51d41b78dc61da43bd870703462a7a0a4c4890481041e3b8808f0dc500060008148813b10d414087930dee090c3bb40018002075418c8273077e0cc404e85f10c4219c4284898f087a10d414586930d3217e412a893316a606dc20c86d70b2a147c0e38387064a0f841f2806d020d0a2e18c83bf1242150c0e3851f0a3a128c20d838705160f0419283e500da0b1c507409d8002075418c8273077e0cc42fe868f156a09545ae893316a6150c04e81c70946106c1c385090ce619ec4368629064a0f841f2806d058e121a139c00103aa0a5415682950a4209cc0a483190002074c0ea83bf022a071c1c382a1134e235428442a18346093c123852f0a5a03ec1f280d910be188a14ac273029200040e981d5077e248455a86990c4219c42fc850916a604544d381a3049e03ec1f383e505120e1c3758a9f0e1d09ce00081d502920a1419083bf06620b0c14a85fd0d1e2ad412a8b530a86147c28e827504f612542e48283038e0b5c1c382c502aa264413982a10bea0bcc28042ad8a2e2e8c37f42958be200040ea8149063226dc0e3ca77176505c62228b7b154d05260a4800103aa022c34d414980020754031411596da1b92031c04b0d3500fe29b86f6800300044ad402d811a1bda000c2ed077e0cc42d285fd0d1e006412a88591242150c497809d09ca147c28e8495038e143419a813f02e219ec13a84230bb218a414182fb08620f8401f82a70092062424385650b360b3414a802d0002052201fc3bf0d1e2484286867b0c52147c2d28019066217f412a85430a3a216404e892f038e05c4272833508460bec1f083e7027e125413a82830862176459689b5007e2a640858115052a0b3415685b903fd0186030806307cd0f2603683e0807f00fc1df83310a2619c433d86790bfa1a3c31485e904aa24842a1806b09ca147c28e833505f609ec1f085c90b960b5c32a82d1099a1292109c133049901ae1df806a831b148428486710d1e248438b83c50695051e27e87250a1219e42f48247030e068c38f870308f2160a06ec5090cf618a4338868f1156145c11c8b1b070a12ec24088d1167101960078709028e1c94032871f01ba1c1c12984bf03c5051e474870701bb07c4381406583aa1434339886d002a2214338868f0b4a003c3858517142e063403287070e2e078c10180dc816f02d40a380b681bb105c1a540658cfa1584338868f0d421c2c04d80dd016a02dc032843b115a085c29f418d8352084c10a818d0b9a1a2c26183c885631f14592838f06fe08543e281d50ce219cc2d2868f10da0ac4109897d0b9a27bc261c49905c6186a18dc30b024e0d741ff416d96e21c040b6800f0a9505b6351879d0ad2211c3c084c304362dc44a0816d156e052c18d45698e4a1e742618adb101e20cc15a85530ad2140c40e4569863226dc2fb88770a5a02c423588711089154e2b4855e8987130c2a5cadb101d130e261883289e719cc3e244c396e21c043b380b1108a075448584c309e6211a261cb710e02003c3ce84c30a5e0ddc4368991103a13d442288ed0a5a11ac438834a8a0b014c0d080c7085d13ce351872507262abc2408746898719cc26180b11089130e595852f0a5a1a8c3b38b710e020754287843f086a210422481a30986093c123839b01de03644cd813689632bcc19544a191da21b421f84751555127e0a6891e88c721b44768a3887d30e94295436f833a13721b4c43d0bc209dc24f42b387720bcc1fb41c98256016a0c1c37707f5)) (q (ReplayFast.packedGroup 6 0x2dd412182770e6e0c643948b530e7a06a429085f90802178a09dc4f10e8d04863a1835f0a29045e1a087428107030c0418746821f002436f40dd84ee126c2a286990d2e17e42f3833509d20822065cab703c5029e26f84e108ca087a01dc03b0cca1d0c0408941014d02f60f8855480772d3437e803b0f3102ae112810d00a62602053c55503de038a01ac457006902961e7839b07f5025630789eb05ae0f2a01ac03506ba0a92043c4fd02d900c60fa8a768043022c46040098012056401880bd01b900260428009022e008415a810f0c6618bc130890507fa2302004c14b057a0022010c021173e02940438353056a045c27e80ca810f029404382b50a0623d415e81170242029c04a805302ba2304325813f01550296043835702c50086047802108ae20244028117056a233433988ed10e211e439b402182ae04ec010866f022e0ad40528503039e13f440082030436203c3b887fb0a4203a41e288088043021c01084fd0c55008604385030276192c29a8087056a140c0ab815b022e05540998353014e05bc1ec815f001a0084226415f8266084c27f810c82ab045c3fd82b482771f2c04388c0824323dc220411789ee2d32085c1ef0aa903fe4198b23105900c60aa8031021a073a060c03506ba0302055c277087a02ac5ab40dd80621082065c503010e192c46087fb0c550276098812100b501961fd83f906160d9a030cba500c21c8c00086dd0c86022c04080650e2901865d286dd03aa1434339886d000214bc1bb899107b501660998a8080930c2c26b402d890e28ea000c0490002085410683bf013a018418c802d037624cc2ff84db0f361dfc02c8722805b0efc030809d00921b04016857a80d707542344061813a0124065806b00c2075404d87c5005a19c42fe82d280d70234047871480c31bc404886dc805b0efc28686710d1e2c6400085fd03820cc412a867b0c5219cc33e859f0b4a145c04e802d042a083407f82ad00c201ac1c4837b01ba0ccc2ca827308be09ec2e5828c81bb072c211827b0b9216c416b846108ba05ac0fe40cb8e460244406409d8092032c286867d0ac2037404e838d101a023c52486fe813b032c06e850d0cf618a4338868f00920efc1f28109013a2c6437f808f101902760008219077e032c28686710bfa2d7410b867b0c520ab415385eb07ca04241f0833104aa21f4339802d042a083407f82d3066a25fc0e284e9052a0c1415482fb013a10a207fc3bf0bfa070443e85a5042e08641c8828b0836108c14040dd877e000428686710bfa07045ae833104aa19ec314867310da1a3c10b821906320e1c360810b064a0ab41f08273058e121c2ca40cb8092000410a820d0406032c09d879b01ea1dfa065c1d5000206ec0da802d0092085c10c820d0196037440640cb877e145c1c680cb0c42188c31285fd0d1e2214455833b163214a4284845d0972106c13d84a70949032e1c68517077e0ab41f080cb0bfa1a3c4f28b5d066e0cec58c82a7063e0e442f5829508360c1428482cb10cd032e28b86710d06142429484c103f60b2c18285eb0d4a0a9a016c001042e08640168117019603fc09dc38d0a2e0efc18c8ab50be218845b04117805a0124000820d04060efc3cd80ff070e05c441f8117037624cc58785fd01f6276a08bc50d0d82180433d828711fd032e1df850d0ce217f45ae833104aa032a07fc001041a03fc25a40cb8ce619ec3478629019503fe016804901b9032e0658b1881bb022c334808b160100b60248117005a1c8c38d844301ba034e38a80638116190a016c091022e000401680ff01a614e40248203077e2c3c0d1812500c61434338867b0bfa18a459c8a2b0aea0e1437f40638092075437886ff06322ad40314117800200b407f80d30a7208343848001041a01243cd80910f1a1e4c18c838504ca018c55a860081ff00b4000820d04060efc34c86950bf218a4455850d0a1206ec499833b05120f9c07d8b0f0026024438440d380020854106804904060efc51d8b1909ca1e6c3bf872303c6031c0498b450dfe026c5ad87c4805b000410a820d040600b40698b23088a0bf428486710cf619e42fe868f0c5217a451d84cb098a01ac0ff40d38f2e03d43bd402d80020854016877b005a00041068797040603d2016c0010a7211140b884990a1219c433d86790bfa1a3c31485e9077e29e407d8001042a0834101802d04921da2016c001041a080c01680f50e1100b61df8a7916ba0cc412a8445009200041068203005a03d43cd402d8002085c10c837b0712258c0358111089611d401640cb8a2e0efc1c6889102f226bc1f080d308ba0bd42c683ee80db066c15e40638be225b2024c3bf0002080c106804900c6142433d862900da032c5b683bf0002080c106821502e6012403185090cf618a433885fd00da032c339886d042e045c1df824301fe041c085c2ad06320c944d0818881ff090c07f871f070e041e1c0880881ff0494282824481971b9437d81a3049603ec0be406d80c6142433c85e90cf618a402481730002085c10c820d077e03fc03582ad06020ddc34284cc80c701240b98001042a080c1df806d0376032c2f886210216041c0f1808100c5042e18c810a822f2a943b4410b838e0e1c5b040cb88620efc2fe868f12660cdc19d810709ca09d451d84950506078c0f080810232) (q (ReplayFast.packedGroup 6 0x3c60a383a901e1051e50583ad0f45050623e84c682770c2c1fb4139871211ea091c3850a510486541834082230ebc4bd410f8a2e1a2433086950a52131429e8377056503de57480f30e4103ae18582990539018e124824f133603dc0bb805a80831c2c38d80eb0e42043c39184750a3604441b684f506821c3c38b8401086609dc03187150572099434383190c6217542088b410cce21f417b837f038604e4020411181d6043c391851b0e42018c38d84750e2a0e14294856d0d1217d4519410f8e42018c009852d174a1b741a0871b08d6043c1b684f50aa61c3c38b870501361042087c4b70a5e018c0ab41038802099413483dc81d703ac391810183e20022075c71b01d61c14079850d0ce21a3c25b81010e4a14bc2968b2b00c6113c08182470142155c09a410380a607b41da812281e70754079410181d61c140308717042a26341a540ff91da2542079cba50db903ae21f84fd0aa61c940a3843f04060632070c16910e1035e1a08842815704740e440a3832624d200ac0ff1025002609d801501c21ce4004872701ae222c08086df0e6e02ac0ea852f01460ddc203870281c3040439b80150a5a11ac06b888b0dbe1cf41a58401086a002439381d5110501b618b806d065d005600a87448133040c10c8098814714bc1d0852d0ae6035c004872703aa028c395873d11b619cc476843f0a5a11ac07980e104b6080c07540f38e7a21c406b40ab81ae1cdc004872703aa1cf4296846b01560a8c39840ab81461cac39e852d08d602ac004872701ae0b0c2af820301c203ac21f874111a20c2c0ef824e81d7075428786710b4a03ca070c0090e4e026c1a587388157002439380d703aa2cda051c0a30aee1d12051c0a304720482051c0a30e6d026604c80e1078603aa051c52d01461ca44598a4f16561e14233808b019d02a61d6852e803f110c28489490ce5005606b80090e4e005400f8385155e19cc3e2847e803f005406b801f0e8202a41c98aaf0ce6142421f873c815302a408787470a2e08e406b801f0e82005400487270e5a1a94381808d0dbe07543e28111135e19cc0fe838f06fe21b42d985b505c61cf420184a101560a6a088c1a90561043e2c8855f0e5202840f98a5d0e0502a639581f90b2602a200fc321003e1d1c08783b10e55043e00f8747002a2a04004872701ae04cc09686df0e0607541c989ae803f035c0048727021e1ce418c8111028203ec2a68133003e1b7c1dc81d50fb505065408111821e1ce400a80d700121c9c39580a903a614343398aaf10da0ddc1c988e30e060c6c5c2410f802a035c004872707a2043c39580a903a614341a38673155e0ddc1c983f9024e1c0a087c3d1003e15341384015802a11fa055c4ed035606b42a78328802b035c0048727021e02ac0a78014815702bc05480090e4e035c0ea800f08d61434339886d02d61d0446880ab095a2e1419583930e0604b412740ab81561cb40b582e901ae002439381d502b6143433d86290ce621b433e85610ce21a3c2d28517055e16dc16b800f0d4a2c444b6838504d60c742b58493021204440fe846f02822ca20adc74702b61d040b5c4750e79056e055872d051a02bc054846b096e068c174815b067a0f5a0adc0d700121c9c0ea80af0152068c216850f0ce623b40ad8457120a1cc20adc40101ae002439381d50a1e19cc476867d0ac219c443e85fd015e02a40d185cb09b2138424a8425120a002439380d703aa1cc413c830b06fa2552055c0090e4e035c055814f90da13ca087c4710e7902ae1c782ce801300242a9815a8013002427e87468013002439880d7056a140c3fd87388013056c087813b0a061ce418c800909fa1d1c5608a368013140c004815b015609240ad81350246270c4c540ab81ae056c101822704361d1c3948521015603a413340098012056a055c14f058602aa0b1c01f0a9a0fea0afc4010936258420682870989056e090813b82021cda090c88b0151035e09d87410107035c09080af0e86056c39c808309ee036c39587270162228c1768555040613e20adc4f50e8504ee09d873102be1cac09080af0e8611640ec851506aa0d2439b873902c61c0c0ad874501ae0484111825b14ba1c9c05085190e8d058e0ad874501ae04843a183d513a104ee25b80d70e860a1427a834116ea04ea0afc0830241056e090815b0e86035c39e8a350e060d040808737022e1cc422c8515080a15c42974117929617dc43b847281af045c3a1812109ee1c9c27a87390136057c235873d01ae1cdc208836d0e61035e06b84ab0e89057e06b852d0e89035e3a181630a2a035c3a181630a2a10c40af812106721cf423a840109ee13d405887270e72145c24d81af04ee18f4523863f05e60ee4442889707ed058e0af873d0e860d1439c83510e6e0d6c39885d70681057e3a1874102be1ce41a2897682bf1d043a1845506da1cc40af83410e8614541a8873702422a0c4e8415f8e8611540af851506a21cdc2ff886d113a13ac381415f8242056e041872a82b314bc296815785c2155a090c1210dbd052e1cf86ee82431d0c09d81170e86048439e84590e6211543a080c30e56052c099808f0e6e00243938401065e13d439487390352148418c84ee82ab0e94377414b89ea2dd2090c1170e86048427887470186212c28a834d13a21cac39883590e72) (ReplayFast.packedGroup 6 0x29e0b68507018602bc0368114811b00545af8321004e02340ac4015802a2d7c0b6800908f2029c1af84f50682043c40d884b10fe1f62053c32100be034c053801109ea1f32069c00908f20c84283805f0fb20bf406b80cd89360a42053c321019a017c19880a70681033600480ad83f629da00acb5f002a0c8402f407382ea016a026c13309ea13dc01381c5019a013403980ac802b009c06984f5002a0d02069c50702e6141c013816d026613dc27a834111ae01b42aa87d10eba204c290821501ba0ee40e2899b1279029e3ec8b231035005600a87d080c30e9c00f4055825a007e00f80d28083029c550401f803e010415a87048083011c020801f0e12015439086430b0e0884392806106961c5a065c5230d6d010602a80d501ee007c397870900821c7c38380cb0e4a035438280550e42143433885a5165204fc5d2833d03460574127824700e200dc07781370355035600f82b480831c1c39780410e11032e1b0801f803e1c24023c00f038d007e38d80090196035400f8723008e145c02a8721086a2c6c09981f101b61c1c129871e81b7126c28483c50cf2080c2f48a1f0489032e02a872101aa1b74065870503aa2cdc38d40cb81b61c1c10d80550e42011c065871b027e10d42848aa10ce22acc38f40db80aa1c8406a801f0e46011c28b86a10e3610d420085090ce219cc34788ed110a06c4343840d0a5210ac135832306fe199c1ef81dd04f9035638d801f0e4612040044047803e1c8c39280470dba002406a847d01b5035602386dd0e4a035406dc71f04e2047c09740d580aa1c8439281b5003e1c8c1c28b25131d011e02a87210e4a06d400f8723008e01543908725036a007c39183850f8a19cc00480d50e3610d408340d589021c6a00fc0db02221c7c0d1871b00aa1c8429784fd048e0ddc086801f01aa1c3a06dc0550e421c14079850d0ce623b406d871a82231c6c02a872100821c1c036858f0dba1c140ea850d0ce623b402a872101b72224438405580aa0724384405586821c6c013871f00aa002423c80b106da1c3c27a8717035e18fc476868701a5015602a83410162009c27a841480ab1164013871f00821c1c38586a10a2a01b42c7856d01620d541a086dd03b21c140168714804f12dc0e4845300aa009c0c780b1029e036a02ac34109ee02c401380db00aa145c14284b70392114c0c784550a2a13d41b18009012207ec14287170e0a09dc04d81a302ae0b4c24a8a8a81b7009c25b81c908a604045508997014f019c09a825280ab052401384b70392114c28381c10e1e067c0808554804f25dc013805503961f6425b81c908a6068c127807987e614ba013c977004e015425b81c908a6063c1a8834502ee13dc03c834104ca11cc31c8887096101e637f881b0eca25342f885fd0241009e02a84b70392114c1a0818f0dee115406d8977034613dc1b684f506a21d743e8881302ee026c54182770c0e0b542b08027016a05740f380fb0302093202ac4b70392114c0c780b100f201540bb80a70dee044438d810901b613dc27a875d1026026c1df87f28223289411d852c814f01e4418405580f20154418407983e6051c25b81c908a60fd402ac4b70392114c1a0818f09e211544bb81a309ee0d54459811100f2029c02a841c828f12dc0e484530682100427a81470162206c22a81a309ee05a41df87650fb210dc0ad8a4683e7052427a8321031e0d8c4bb4149896e07245728452828f12dc0e48453031e1bfc1a0897709ee13d40a48321028d05260c781490de1072627881c8831f13c428384b70ca2063c2294179934a05e40e641e98dfe003c40641e782a20572011c3bb05be008a053c0a7049907960ea830283c716a44c841df8e961d5c00786e082e305c4402410384d6040a0e7c26b11b10736005802b80561ba20b8c1710f25072e1ad85a6821f11d428a84310682126c0878635157d0726283818f818605b2083c8ed0e9d020628b8a7a801b0724006883f031e070438f400d8396041c3cb800d0102079c10e84670a59041e007810683971dec0c7871f03de00220e4c8d70df507161af80cd07f20b6418a41c183f600220ddc641136506de284867310da27520d6c51d143906461cd83cf0275052629781490a5906260be86e480ab013c02a813681ab073415a40a9801205ec38081ad031a1bec25580a90de21b740da86e50322062410180d4831305ec38080090a5a14bc0c481b50dca26ac0f440d58dfa13ec27e867f01aa1bca0dac57f0abd05ee0bd86e50abe14bc1d686dd0a5a002406c89068097022c02541ad868214bc37b818d0df60e9437884f509e21bcc380866d06da1baa0d5c30b0532077a0c6c18d0a5d0666184836e831b27f40c4c39b07522cfa0becaf90dfe095c00481f511661b720bdc009072a12ac12b4179875e14aa0bbc3f5101105ce41980c30f2505c600786f682df1bcc007880082d7141c27a80b101861e3a0b4c4f70eca141c22c884b0a2a1bfc0ec83550136203405883bf1266181c2b085ad149224ac23b8722805b0bb410b821901360efc24d85750bda227c2c086210d2a184c1b9802c829f053c378845503460d0427b897709ea0d5437986eb0dee10dc52f815b892a055e26f82db00f30c4c03c804f02a1053e0ab814f0df5055e57e85ee829f0c841a084f712ee13d40a3c21106c5)))) (q (q (ReplayFast.packedGroup 6 0x49459b811d10e504ee05e808301d2143c339813b04ca004a09dc46b06ee118c00941258fb220c4406844304ca118c44940bd8012018400580bd03f620c205ec08301d211ac59b80628107002c0138843010602f40fb8798817b04ec013812505c21744041800b017a02ac4d5413b804e0244094812e824b0b04092412f801604bc009806100120104473412f823a009c097856316fa20ba097c11d01d211ac1bb800b0276143c0408673025e20c209dc11d08d60ddc013882f0fae1a1c132857d0c7104a60908128823b0474170800b034604c40ca83b6823b022c08c82e1073203a423583770016009c08e8062826f2c94286412f891a1f62090c465024903a600582e1092203a4170800b004e0b04090801d034604c409783b682630154127412f81160462096c0b70166016a094c457061622ea00ec01d0dca1b840e986fc824b002c170849081d303a409280270076002c09480610012021c09581d702f904ae0fd879a82530494013803b08d605c4093c62705690496170800b092204860428118823b17444d78a0a81b320c405fc1f10eed02f605e884280f7018c011c52d004602fc0d1824f048e03bc14c811d09be0a5c03d80d8823b0e8c1de898300b5036618784d51212016a011c11d01b202fc0a681210046016a090c1a3154203bc127411d8a5a036405f82990016009c14184d105ba0ff41a5836481b3002c0378a4f0a5e0ebc2968489069625bc00082b5164d02fe0d1852f0a5a093c12380bf01de03640cb807b01b9046e06f824e822b1e4c0168799088623ec23a80fe80930a64024411183f60232016c02d021f2b2c009402d868200b4058410d8112193a016c4f7021a114c08a87830d5e1d2c00e802d0a8d04361b68787022a002422984f70e961e4c23c86870c6217f4541816a820f09d413f885b0f1d04160ce8a96814f029c02d40d181a204da07cc0d10769007e08e801e81ef04ac00f40f3875a007a078c3ab003d03b61ce801e81cf046c00f40e58252007a06fc125003d0226044801e818f031c00f40dd8a6a08da06dc53503b5034e2a4816c819f0f4c0b640c9845e05b205cc23102d902de115816c816708a40b640ab844205b2053c4af02d90296254816c814309bc0b6400589f605b2001c003000902564f68094813b272405b4023834a008a032c02700c901fe28b853e80f70cf424f406f804e01ba038c0271561007600e807080f30ec4009405980b21e6a038c74b016607543cc405980160032022c0ab003d00f60ea87c500fe19c201bc3a1003d00d6400809b0ead00ce18584de80170114005402983520792005c02902da002c4fe80df096625ea005c027006610c40058ab1034600f427087d70612174414f8448801700cc25b8059089201c424587bb0016097422188c1006a00da038c0590892068c0198431007a13841848b350886243a02cc033096e10f421a823b0fa200f60d184ac806727f401380331562125c2e840338a5a00a40b6805902f600f40198037867a068c12781ab0a9a04d401b849e807b075407480e6806712dc3dd846b112900a60da8029092e27f4019802907d21ed41b0803d00f2243a01ec691004e00f2019c029073614aa014c9fd006600a40534033804e01145584029891627f401481d3008a002c019402986c201c421a848b08d600a44fe850f0ce623b403d809d0016243c19f86870cdd02761e7814b00261a1c269407b93fa064403cc00b039a097401a4071891627f459a8045873614ba014c9fd004e12dc01483cf008a122c47781cd06ba0d4c4878511007a0d82022c02907d614aa014c02907e214ba01ec5d10b7e2cd2014c9fd005213ec2a484fd092a12bc022803d00b601c41f9809d01da25ec1ba81cc80e30d8401389fd07f602941d480d30ba226fc0e681d306ba134c1b48401166900f601484fb0a9201144fe807907f602941d683a9039a069401e807a808b12bc24a84fd06c208d401389fd0f3202843c9878f0e960fec4bd852b080210d404e87b508d6133c0c6837503aa03b4287836900b619cc3c3807111da0aea014c9fd019202e405083fb01f604c4082802909561e32014c18d004e1e641b08793086a10043c1805d04060c84067822d03be075428786710cfa169443e8561016a02ec04d80450f1e12541a184270f0e070c0148144819f0c841b082330a06009c11a802306cd02e6064804f13fa02e400780a902620fec05283ad0752033c27e8232819f002c0b280ce817303244fe80db06a604c405c83fa81b727f406d8179017214ca06dc0c9009e27f42458009039a029405581f5003d032606480d58956004a064c0c913fa149c06a80db07360ea407881eb0ef9036e06a800f01520fec093801f01af07d400440d593fa029e29780a187360ea43da404589f6029c3e680d50a9201143c780a1026a0c440d383fb09ba122406940a786420c2c175830b09f6034c053816302761e3c1ae816e814f13ec1e780a712dd03561e783d309f603544b7848b03310356244852b09120f4c1f6836e808b009c27d881906c201140e985e10ce623b406a89fd01a50356072852a81a70e6c1d4896e814f0ea44bd401589e20052048c0c30f310236048801e80c70d840b6404d84d2096200ac027001a00540b68507018602bc046835f014e045427a84f7026603e403180c10099) (q (ReplayFast.packedGroup 6 0x13e0fb8b6c806f000c0028015006e120428b8559163610d453b80890dd2075415a8ae8806f000c01b804f004615ea027c57b000a005401dc8890c4d00de0018025021900b65b68188800b003400281fb004e038a002c037000600140618733005a009c01d803f8346093c123858b01de037402780d0806f00340138b4c806304241c3856a80570e0c241809c8007000c00440079552103c3548258800b210c013883e8007018c0018005005607ec01880070efd00c60f7802b806e0684029812d01ce0922003c0ab01e9001600180150062001c015800500be0032002c52d0912016c002852d0912021c235852f0346091c09680b302a2260c59b81d5164e1d4408b8012800b021c29783770a5a11ac59586e70d3a1b841208b3f000a004c1b886f3043a0c6401f86e280b7068c01bc24f048e0394096402b965614b4018802f0056000c017808700620054013806f0346004c123812d016605444c181170fad00be595852d005a123c0448118805b14b4297803700e1001e001802d00da239c003402d800600bc0168006805f00bc123811f049100be05b8093025900b6018852d0a5e0b84015c0e901160464247400781be092408e811a800700c4004805b0006001c031878705fa014400a84790886263c339867911da17a407084cc800f018c02d8015001200ac0018787006207ec3cd8117000d000e02d8009002a000c031805f00a1000e031805b00560024095805b0006001e04a80128007016c00a802b050a019401880870dca0e1c0288435021200b43c186af0e960074100850f11a619c433e86730cf619e4134826b10fa15844368629017603f43dc832713aa13b4017800705ae050c001402f8ace185c01783cd00d20f8a032c05b16d900fe200843514aa09ac13481a910e218c431c80cb0cce221c29287b9007e124a02dc0d70055011e04680128057016c02380650056002400a806300bf10fc23c84011102263a023c6bf008e004a015c05b001200c402880770056014400a808f169a004c475805e80b7002402d8a77014d016e0508009006200545b6808d00261e6c372805b010e1d2a02dc3850f8a19cc02d843500c5029e0fb808d03d102961a5878e8143014417780510012004c0078a770729017e02f87a0813b09a423140958a5a293c47740778a5e14b401b8071001900ae044802a80cb1e5c29783b30a5900ce0508014806300c42af8031024204b2018c031095600c417780328063019403b80330026003c01880a880ef00cc0098065001e222c0544065806601940098009001e07dc02b406580122e8c0fb8033810e0194255803280cb0194095872a80cb0234019c01300ee002c0068065006501de00a872b16da00b400e805100261e6c2408033072604da032c01516da1b94028843f005a00743a5850f0ce621b4395867d0ac203f433885fd001602f43c380050f1e026c18c857512aa02d41dc809506ee03ec22d852b00ee0fea02dc8ed09021d3a019c0b1002a1cac5b686e5005a00743a58013017a1e1c3cd80050f1e016c3cb8457061600cc04e8065003e03dc0538104813b03b407880830f6a029426b405b8902014425b843f11b607c403586730ed20ee4442809d0406032405c81e500b6139c07b830d030614a2019c0510772033c2ba819d0bfa00cc44640bd80a202f4103879a817b120415140a1887e0032019c051086210d43a680a100661e1a03bc307091d015e05486fe80a300b43cc403f828604f200ac00915de02f43c9803f106200542af858b03de1dda00acaef002a20bc028886d0ce6015c41685370dee01dc3e2875c80ef0054417898f0569015e028886d0ce6031c00a882f007e20c405e879300f6068c12782470c5e03bc04280d1009e01dc284843100ae137a063c0510bf6158400a882f010e1d743178085000a1bdc40981d51491024e049886e80af2c5c06d4051802a20bc3d986c900a203e440285370dee2644409826d0a061d72028c38700ad00fe028803e817f068c098409d81a607840bf806280ff02744f4894480eb10e424d898f0cea0502039c42f018e016a02bc0f91009014600a882f017a1e4c3d986c901b20024028851700ae080c08087770436019c3ae805d03aa1f140fd86710cfa19cc072868f013222141298bab00fe20b409c88ac80af002405f80bd01ea1e4a028c009017a1e4c0928247049201d40f8877700ae01cc0284125817a1e4c05580be81b3002405e87930abe149c05e87930242019c06c4121826a296a08ec1a1025900563178009002a20c40fd8088802b005407cc08b0c5d0056577801501e7009c074c52f0a5a2cac0f680f8816303cc2974015817a1e4c27a88130956004c00a86f70abe080c1a0836d0aa61f443ae8a830bfe227c43686950a5e009c416837712ce213c05840bd801207d411c8a77011a05c2041c083056d009605e80790116009205ec2ef00f1020e00580bd023a0024041879b00f207d403040838252002c08e8083001202f4074846b06ee0494030812f001607d43cd411d81d202f4041846b06f102f609080bd0616047426f813b034e024c09680cf01a504ee05e800b0616041406780d30172054a08ec457017b047405e88050276020c0748377000a2554409413b8276020a08ec083023a04ee2b18062823b002c05e8009010603a409d837708d6) (ReplayFast.packedGroup 6 0x1a3c28b869d0dc60d2c3798019048a06840cd80728033080c03381ad0a8201740e840178006000428b80050016007c347884f040609140c38074802702b4000400f8a2e2c6c009400d800200340888001000a000c00980790229003600680030002001425b800b0066005423c800f002e07dc3c38081069e0ddc15f4017800600340008517000a002c25b8033002a01e40fd88cd0ce219f433986790d1e158447685e9004a00ac15a81890a0e00740ef807f01360292007c04f0003003c000801b16110006002800b096e00cc00085090ce6003c00a800508f203fc06a40018032003c002800b096e00cc00a8b9d05fa19ec2ec8017001600540028479001e2e7433980ff00460084000804a8043002c00a800508f2003c5ce867301fe008c34d800180020ad45444001802a001423c82fd096e002c0198003173a19e42f484cd030e131424c8025014619cc476809f0cf618a42ec86710d1e008c33e800103aa02642bc8020804b0014001800b096e00cc0138014804719e42f4867311da19c443e80050006002c25b8033002a11e40af401980060094007801b021d003e00c8023001e1d92011c023003200342a9855f15d2162c0f78748803300a400c8b088053003406a801980460034002800b096e00cc090855f00ce080c0168057002200643b6802906961f3200cc005096e157c101800b03aa000c00a88cd0ce2169400c867311da21b40908067006611e4161834b005e07541498275007900be325877300fa022455580c5081e073c026402d824204cc042875501822302011c003004a008c3a5800f8016001400780148057001410580148047000c012879b001a035400a800b000a000c25b80330a0e06cc011801d0a1619e42f486710bfa003402b80250f0e11e400882c3020e0d2c3c7806b013600f41e3853b130e085c26381930721008e001802516d9003e02f82b4801b0034002800b002a11e400781271511003e0058005002a11e4007812715d1003e0058005096e00cc00a84790a1219cc476886d136e13a4207400d8006002c000800d001e008c4004027893a28a2007c0050016005423c862706950036007800b000a12dc01985090cfa1584006869d03aa2722007c0850006002c00082510b76192c007834a804305845c6855b07cd006e00284b7001600cc00a847900590046005800500be0052007c0050006002c25b8033002a11e459b863b1576062c0c986310c6a21f43478661136624a40dc82f908a100360058015000a11e425b80330006142433988ed013e06dc33c85e9014600ac338868f065a11b41738963008611ba005c00d0006030c02880050036145c0058341003e1a3c102884e8017006c0888015000a006c00580111599002e00587cb002a001423c80030036145c091800d001e0d0200dc00d0016006c010835102aa2c12010c015000a003400180c300a2006c1a084f50026009c2eb80211035009e00180c300a2006c00587d90043009c058401b801a0d04001800b001a006c00284f500422c8c011c08b0c95006e006800b0026008c00d89ce8047001400682fd068200540028479019a000a00dc00d0006030c028800b0fb21e7c3e58341003615542c580f4801b0bc400681fb01c50036421800301860144006880b00161f5c002801501c617cc131400d804e038a005c00b11960032005c02f001a0db4001800d0016212c27a80f3101a1bfc562881a803700540028003042a06ec00d8022805f07ec005400d801607ec17880031086002c06180511016098c00680278abe162c0854023802a001421984010352000c2908479131a06ec0de86930d2e050c2ca85e70205003600183870212078c40c834b0006001436987bd002a11e40f785550cca00e455d85870316064c318863904061a3c443823f08a1002e005800c803f00540df80048017023407180050006002c00a847909ea154428b81230d1217d4519820e801f1a2431a8005157e0052006c36d01c5002e017857a800b003400581fb000a02fc005800f03f6011a007c0270006024400f802300160054240800f0f0e110c016401f801607ec002801f00260d3c03082be803f002c00180230a2e00542408005001e00c400f823d0b7a1e3c12f80ea803f00c40118003000a003c18580270122007c01b83ff07f60d0c1dc878f00d60ad43a540378062008c007800b0a4e001404180f101da01241b587b4803f0c2c022801f07460412018c003002a009c048800b0902189a011c00b004600140d181fb0261008e0018023031100b613289b10a11008e027800b801a0014001802500b2010400581a311ce04c2002c00d006e07ec0118005006e00b45848003015e00fc009811303de2932016c005000600940874023800a012c34d4005806e07ec0028037000600c4016805303aa00ec01182b50ec900ee00280310006005401b805303aa04241c381e30aba00b421a85090cf618a431b803b0ea2140c3e6403b85e6000c22b81a3117613841238465030a036a018c03703f600b4002801500621bfc01d807a806300b401b806d010a07bc3b5402d806e00b400280af0a0e00c402982b50039014e08481668063000c1908079021200141c3801503c61e3c0578507086a142433e86730cf615844368629119e09ac0188503003900b6001832100f200b201bc037008d))) (q (ReplayFast.packedGroup 2 0x1e0018005096e005423c800b0066000400782390006000428b8005001612dc019801508f207ec02a8017056a2ba4040850906fe0e3c338867d0ce619e42d2868f0ac223b42f48025094209ac00c81d500fe025c0034019801600040018005096e00cc0fd81f100aa005c28486730cf217a4012886d0ce2) (q (ReplayFast.packedGroup 1 0xe009800d0006001425b801508f2002c0198001001e08e428b80070de2004415a875703aa07ec28586710cfa19e434785610bd200941a5803500fd) (ReplayFast.packedGroup 0 0x2400181110001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226074 : (runProg 6 (evenMask 217) (s2226074,get4 s2226074 0) p2226074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h64 h82 h84 h90 h92 h122 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s2226074 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4132,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u30 (R Z1525 u26 26) 30),(R u57 Z2490 57),Z3719⟩,⟨(R u74 (R u65 Z418 65) 74),Z1814,Z2771,Z3868⟩,⟨Z764,Z2031,(R u123 (R u121 Z3040 121) 123),Z3959⟩,⟨(R u71 Z1172 71),Z2336,Z3432,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1583,Z2610,Z3758⟩,⟨Z515,Z1867,Z2821,Z3897⟩,⟨Z791,Z2117,(R u57 Z3118 57),Z3977⟩,⟨(R u84 Z1225 84),Z2365,Z3545,Z4080⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4164,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u30 Z1620 30),Z2659,Z3787⟩,⟨(R Z597 u92 92),(R u101 Z1901 101),Z2871,Z3923⟩,⟨Z928,Z2251,(R (R Z3234 u59 59) u64 64),(R Z4013 u86 86)⟩,⟨Z1353,Z2389,Z3618,Z4099⟩⟩,⟨⟨(R u7 Z336 7),Z1723,(R u37 Z2716 37),Z3828⟩,⟨(R u7 Z716 7),(R u101 Z1939 101),(R Z2911 u128 128),Z3943⟩,⟨Z1028,Z2269,Z3339,Z4046⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2456 u44 44) u64 64),Z3666,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1557,(R u57 Z2503 57),Z3733⟩,⟨(R u90 (R u74 Z472 74) 90),Z1824,Z2781,Z3876⟩,⟨Z771,Z2051,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3965⟩,⟨Z1184,Z2343,Z3439,Z4068⟩⟩,⟨⟨⟨Z156,Z4152,Z156,Z156⟩,Z1588,(R Z2618 u59 59),Z3762⟩,⟨Z526,(R u37 Z1876 37),Z2834,Z3905⟩,⟨Z798,(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R Z3179 u58 58) u64 64),(R Z4001 u86 86)⟩,⟨(R u57 Z1248 57),Z2369,Z3577,Z4086⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2673 u20 20),Z3795⟩,⟨Z631,(R u37 Z1907 37),(R Z2883 u64 64),(R Z3927 u114 114)⟩,⟨(R Z940 u20 20),Z2257,(R (R Z3261 u125 125) u128 128),Z4034⟩,⟨(R Z1364 u59 59),Z2404,Z3644,Z4104⟩⟩,⟨⟨(R u7 Z341 7),Z1729,(R u101 Z2742 101),Z3835⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57),Z3947⟩,⟨(R u30 Z1091 30),Z2275,Z3353,Z4050⟩,⟨(R u30 Z1502 30),(R (R Z2461 u44 44) u64 64),Z3675,(R Z4120 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1563,(R (R Z2565 u18 18) u58 58),Z3743⟩,⟨(R u90 (R u74 Z485 74) 90),(R Z1842 u44 44),(R (R Z2804 u86 86) u114 114),Z3881⟩,⟨Z776,Z2057,(R (R (R Z3077 u44 44) u59 59) u64 64),Z3969⟩,⟨Z1197,Z2347,Z3475,Z4072⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4156 u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1595,Z2647,Z3775⟩,⟨Z552,(R u101 Z1889 101),Z2855,Z3910⟩,⟨Z802,Z2170,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4005 u86 86)⟩,⟨(R u57 Z1254 57),Z2374,Z3599,Z4090⟩⟩,⟨⟨(R u71 Z327 71),Z1659,(R u84 Z2683 84),Z3816⟩,⟨Z652,(R u37 Z1913 37),Z2888,Z3932⟩,⟨(R Z969 u81 81),Z2261,Z3322,Z4038⟩,⟨Z1400,Z2414,Z3651,(R Z4108 u114 114)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1761 u66 66) u114 114),Z2758,Z3858⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z2000 71) 101),(R u123 (R u121 Z3026 121) 123),Z3951⟩,⟨(R u7 Z1148 7),(R u101 Z2311 101),Z3384,Z4056⟩,⟨(R u30 Z1509 30),Z2472,Z3707,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4144,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1572,Z2597,Z3753⟩,⟨Z499,Z1861,Z2808,Z3885⟩,⟨Z782,(R u57 Z2067 57),(R u57 Z3110 57),Z3973⟩,⟨(R Z1207 u20 20),Z2356,Z3501,Z4076⟩⟩,⟨⟨⟨Z264,Z4160,Z264,Z264⟩,Z1606,Z2652,Z3782⟩,⟨(R Z571 u44 44),(R u101 Z1895 101),Z2860,Z3916⟩,⟨(R u1 Z825 1),(R (R Z2194 u44 44) u59 59),Z3226,(R Z4009 u86 86)⟩,⟨Z1346,Z2382,Z3604,Z4094⟩⟩,⟨⟨(R u71 Z332 71),(R u37 (R u1 Z1678 1) 37),(R u84 Z2693 84),Z3824⟩,⟨(R u74 Z685 74),(R u101 Z1933 101),(R Z2907 u128 128),Z3936⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2265,Z3331,Z4042⟩,⟨(R (R Z1420 u20 20) u26 26),Z2434,Z3658,Z4112⟩⟩,⟨⟨(R u71 Z370 71),Z1787,Z2766,Z3862⟩,⟨(R u71 Z751 71),Z2025,(R u123 (R u121 Z3036 121) 123),Z3955⟩,⟨(R u71 Z1165 71),Z2330,Z3390,Z4060⟩,⟨(R u30 Z1516 30),(R Z2484 u128 128),Z3713,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4133,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1553,(R u57 Z2493 57),Z3721⟩,⟨(R u65 Z424 65),Z1817,Z2772,Z3873⟩,⟨Z765,Z2033,(R u123 (R u121 Z3041 121) 123),(R Z3961 u86 86)⟩,⟨(R u71 Z1174 71),Z2340,Z3433,Z4065⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4149,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1584,Z2613,Z3759⟩,⟨Z519,Z1868,Z2824,Z3898⟩,⟨Z794,Z2122,(R u57 Z3123 57),Z3978⟩,⟨(R u84 Z1226 84),Z2366,Z3550,Z4083⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4165,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1631 u64 64),Z2661,Z3789⟩,⟨Z599,(R u101 (R Z1904 u69 69) 101),Z2875,Z3924⟩,⟨Z932,Z2254,(R (R Z3236 u59 59) u64 64),(R Z4014 u86 86)⟩,⟨Z1355,Z2392,Z3619,Z4100⟩⟩,⟨⟨(R u7 Z338 7),Z1724,Z2722,Z3829⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57),Z3944⟩,⟨(R Z1044 u5 5),Z2271,Z3341,Z4047⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2457 u44 44),Z3668,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4137,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1558,Z2511,Z3735⟩,⟨(R u90 (R u74 Z476 74) 90),Z1831,Z2793,Z3877⟩,⟨Z773,Z2054,(R (R (R Z3074 u58 58) u59 59) u64 64),Z3966⟩,⟨Z1186,Z2344,Z3458,Z4069⟩⟩,⟨⟨⟨Z159,(R Z4153 u114 114),Z159,Z159⟩,Z1589,(R Z2619 u59 59),Z3763⟩,⟨Z541,(R u37 Z1879 37),Z2837,Z3906⟩,⟨Z799,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4002 u86 86)⟩,⟨(R u57 Z1250 57),Z2370,Z3578,Z4087⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1656 u94 94) u128 128),Z2679,Z3801⟩,⟨Z635,(R u37 Z1908 37),(R Z2884 u64 64),(R Z3928 u114 114)⟩,⟨(R u84 Z948 84),Z2258,Z3318,Z4035⟩,⟨(R Z1365 u59 59),Z2406,Z3645,Z4105⟩⟩,⟨⟨(R u7 Z342 7),Z1732,Z2753,Z3839⟩,⟨Z728,(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57),Z3948⟩,⟨(R Z1099 u18 18),(R u37 Z2278 37),Z3359,Z4052⟩,⟨(R u30 Z1503 30),Z2462,Z3689,(R Z4121 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),(R Z4141 u114 114),(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,Z1565,(R (R Z2566 u18 18) u58 58),Z3746⟩,⟨(R u74 (R Z488 u66 66) 74),(R Z1843 u44 44),(R (R Z2805 u86 86) u114 114),Z3882⟩,⟨Z777,Z2059,(R (R (R Z3078 u44 44) u58 58) u64 64),Z3970⟩,⟨Z1198,Z2348,Z3477,(R Z4073 u114 114)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4157 u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1600,Z2648,Z3776⟩,⟨Z554,(R u101 Z1890 101),Z2856,Z3912⟩,⟨Z803,Z2185,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4006 u86 86)⟩,⟨Z1341,Z2375,Z3601,(R Z4091 u114 114)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 (R u1 Z1666 1) 37),Z2690,Z3820⟩,⟨(R u30 Z655 30),(R u37 Z1915 37),Z2889,Z3933⟩,⟨(R u84 (R u82 Z997 82) 84),Z2262,Z3324,Z4039⟩,⟨Z1401,Z2418,Z3652,Z4109⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1763 u66 66) u114 114),Z2760,Z3859⟩,⟨(R u71 Z745 71),Z2011,(R u123 (R u121 Z3027 121) 123),Z3952⟩,⟨(R u7 Z1149 7),(R u101 Z2317 101),Z3385,Z4057⟩,⟨(R u30 Z1510 30),Z2474,Z3708,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4145,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1580,Z2600,Z3754⟩,⟨Z503,Z1862,Z2811,Z3886⟩,⟨Z787,(R u57 Z2070 57),(R u57 Z3112 57),(R Z3974 u114 114)⟩,⟨(R u84 Z1213 84),Z2358,Z3505,Z4077⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4161,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u30 Z1607 30),Z2653,Z3783⟩,⟨(R (R Z572 u10 10) u44 44),(R u101 Z1896 101),Z2862,Z3919⟩,⟨(R u1 Z830 1),(R (R Z2195 u44 44) u59 59),Z3231,(R Z4010 u86 86)⟩,⟨Z1347,Z2383,Z3613,Z4096⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1692 65) 101),Z2700,Z3825⟩,⟨Z705,(R u101 Z1934 101),Z2908,Z3938⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2266,Z3333,Z4043⟩,⟨Z1447,Z2435,Z3661,Z4113⟩⟩,⟨⟨Z386,Z1788,Z2767,Z3863⟩,⟨Z758,Z2026,(R u123 (R u121 Z3037 121) 123),Z3956⟩,⟨(R u71 Z1167 71),Z2332,Z3424,Z4061⟩,⟨(R u30 Z1520 30),(R Z2485 u128 128),Z3715,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4134 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1554,(R u57 Z2497 57),Z3722⟩,⟨(R u90 (R u74 Z469 74) 90),Z1818,Z2774,Z3874⟩,⟨Z768,Z2034,(R u123 Z3050 123),Z3963⟩,⟨(R u71 Z1175 71),Z2341,Z3434,Z4066⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4150,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1585,(R Z2615 u59 59),Z3760⟩,⟨Z522,Z1869,Z2829,(R Z3901 u86 86)⟩,⟨Z796,(R (R Z2138 u44 44) u58 58),(R u57 Z3124 57),Z3979⟩,⟨(R u84 Z1227 84),Z2367,Z3572,Z4084⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4166,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1653 u92 92) u94 94),Z2664,Z3791⟩,⟨Z609,Z1905,(R Z2880 u64 64),Z3925⟩,⟨Z935,Z2255,(R Z3237 u59 59),(R Z4015 u86 86)⟩,⟨Z1358,Z2394,Z3620,Z4102⟩⟩,⟨⟨(R u7 Z339 7),Z1726,(R u101 Z2729 101),Z3830⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57),Z3945⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2272,Z3351,Z4048⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z2458 u44 44) u64 64),Z3670,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4138,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,Z1560,(R Z2562 u58 58),Z3737⟩,⟨(R u90 (R u74 Z478 74) 90),(R Z1839 u44 44),(R (R Z2801 u86 86) u114 114),Z3878⟩,⟨Z774,Z2055,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3967⟩,⟨Z1191,Z2345,Z3467,Z4070⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4154 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1592,Z2639,Z3764⟩,⟨Z545,(R u37 Z1880 37),Z2839,Z3908⟩,⟨Z800,(R u74 Z2156 74),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R Z4003 u86 86)⟩,⟨(R u57 Z1251 57),Z2371,Z3579,Z4088⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1657 u92 92) u128 128),(R u84 Z2680 84),Z3810⟩,⟨Z644,(R u37 Z1910 37),(R Z2885 u64 64),Z3929⟩,⟨(R u84 Z950 84),Z2259,Z3319,Z4036⟩,⟨(R Z1366 u59 59),Z2408,Z3647,Z4106⟩⟩,⟨⟨(R u7 Z343 7),Z1735,Z2754,Z3840⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57),Z3949⟩,⟨(R u7 Z1137 7),Z2299,Z3372,Z4053⟩,⟨(R u30 Z1504 30),Z2463,Z3690,Z4122⟩⟩⟩,⟨⟨⟨⟨Z88,Z4142,Z88,Z88⟩,Z1566,(R (R Z2567 u18 18) u58 58),Z3750⟩,⟨Z493,(R Z1844 u44 44),Z2806,Z3883⟩,⟨Z778,Z2060,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3971⟩,⟨Z1202,Z2353,Z3483,Z4074⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4158,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1603,Z2649,Z3778⟩,⟨(R (R Z569 u10 10) u44 44),(R u101 Z1891 101),Z2858,Z3913⟩,⟨Z804,(R (R Z2191 u44 44) u59 59),Z3211,(R Z4007 u86 86)⟩,⟨Z1342,Z2377,Z3602,(R Z4092 u114 114)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u1 Z1672 1) 37),(R u84 Z2691 84),Z3821⟩,⟨(R u30 Z668 30),Z1931,Z2901,Z3934⟩,⟨(R u84 (R u82 Z999 82) 84),Z2263,Z3327,Z4040⟩,⟨Z1404,Z2430,Z3653,Z4110⟩⟩,⟨⟨(R u71 Z368 71),Z1765,Z2764,Z3860⟩,⟨(R u71 Z746 71),Z2022,(R u123 (R u121 Z3028 121) 123),Z3953⟩,⟨(R u71 Z1158 71),(R (R Z2325 u105 105) u125 125),Z3386,Z4058⟩,⟨(R u30 Z1514 30),Z2479,Z3710,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4146,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1581,Z2601,Z3756⟩,⟨Z512,Z1865,Z2815,Z3895⟩,⟨Z788,(R u57 Z2074 57),(R u57 Z3116 57),Z3975⟩,⟨(R u84 Z1215 84),Z2359,Z3524,Z4078⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4162,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u30 Z1608 30),Z2655,Z3784⟩,⟨Z577,(R u101 Z1898 101),Z2865,Z3920⟩,⟨(R Z833 u18 18),(R Z2218 u105 105),(R (R Z3232 u59 59) u64 64),(R (R Z4011 u86 86) u114 114)⟩,⟨Z1349,Z2385,Z3615,Z4097⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3826⟩,⟨(R u7 Z713 7),(R u101 Z1936 101),(R Z2909 u128 128),Z3939⟩,⟨(R (R u84 Z1021 84) u92 92),Z2267,Z3337,(R Z4044 u114 114)⟩,⟨(R u30 Z1448 30),Z2437,Z3663,Z4114⟩⟩,⟨⟨Z387,Z1791,Z2768,Z3864⟩,⟨Z759,Z2028,(R u123 (R u121 Z3038 121) 123),Z3957⟩,⟨(R u71 Z1169 71),Z2333,Z3425,Z4062⟩,⟨(R u30 (R Z1521 u26 26) 30),(R Z2486 u128 128),Z3716,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4135,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1555,(R u57 Z2499 57),Z3724⟩,⟨(R u74 Z470 74),Z1819,Z2776,Z3875⟩,⟨Z770,Z2048,Z3052,Z3964⟩,⟨Z1182,Z2342,Z3437,Z4067⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,Z1586,(R Z2616 u59 59),Z3761⟩,⟨Z525,(R u37 Z1873 37),Z2833,(R Z3902 u86 86)⟩,⟨Z797,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3158,(R Z4000 u86 86)⟩,⟨Z1228,Z2368,Z3575,Z4085⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4167,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2670 u20 20),Z3792⟩,⟨Z628,(R u37 Z1906 37),(R Z2881 u64 64),Z3926⟩,⟨(R Z938 u20 20),Z2256,(R u123 Z3255 123),(R Z4016 u86 86)⟩,⟨(R Z1363 u59 59),Z2401,Z3632,Z4103⟩⟩,⟨⟨(R u7 Z340 7),Z1728,(R u101 Z2736 101),Z3833⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57),Z3946⟩,⟨(R u30 Z1090 30),Z2273,Z3352,Z4049⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2460 u44 44) u64 64),Z3672,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4139,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1562,(R (R Z2563 u18 18) u58 58),Z3742⟩,⟨(R u90 (R u74 Z482 74) 90),(R Z1840 u44 44),(R (R Z2802 u86 86) u114 114),Z3880⟩,⟨Z775,Z2056,(R (R (R Z3076 u44 44) u58 58) u59 59),Z3968⟩,⟨Z1196,Z2346,Z3469,Z4071⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4155 u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1594,(R Z2643 u113 113),Z3767⟩,⟨Z546,(R u37 (R Z1888 u5 5) 37),Z2841,Z3909⟩,⟨Z801,(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R Z4004 u86 86)⟩,⟨(R u57 Z1253 57),Z2372,Z3585,Z4089⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u84 Z2682 84),Z3811⟩,⟨(R Z647 u69 69),(R u37 Z1911 37),Z2886,Z3930⟩,⟨(R u84 Z952 84),Z2260,Z3321,Z4037⟩,⟨(R (R Z1388 u89 89) u92 92),Z2411,Z3649,Z4107⟩⟩,⟨⟨(R u7 Z344 7),Z1749,Z2755,Z3854⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1999 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3950⟩,⟨(R u7 Z1139 7),(R u101 Z2304 101),Z3382,Z4055⟩,⟨(R u30 Z1508 30),Z2465,Z3696,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4143,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1571,Z2594,Z3752⟩,⟨Z496,Z1851,Z2807,Z3884⟩,⟨Z779,Z2061,(R u57 Z3106 57),Z3972⟩,⟨(R Z1205 u20 20),Z2354,Z3500,Z4075⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4159,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1605,Z2650,Z3780⟩,⟨(R (R Z570 u10 10) u44 44),(R u101 Z1892 101),Z2859,Z3914⟩,⟨Z806,(R (R Z2193 u44 44) u59 59),Z3225,(R Z4008 u86 86)⟩,⟨Z1344,Z2380,Z3603,Z4093⟩⟩,⟨⟨(R u71 Z331 71),(R u37 (R u1 Z1677 1) 37),(R u84 Z2692 84),Z3823⟩,⟨(R Z674 u10 10),(R u101 Z1932 101),(R Z2906 u128 128),Z3935⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2264,Z3328,Z4041⟩,⟨Z1413,Z2432,Z3656,Z4111⟩⟩,⟨⟨(R u71 Z369 71),Z1773,Z2765,Z3861⟩,⟨(R u71 Z748 71),Z2023,(R u123 (R u121 Z3029 121) 123),(R Z3954 u114 114)⟩,⟨(R u71 Z1163 71),Z2329,Z3388,(R Z4059 u114 114)⟩,⟨(R u30 Z1515 30),(R Z2482 u128 128),Z3712,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4147 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1582,Z2606,Z3757⟩,⟨Z514,Z1866,Z2817,Z3896⟩,⟨Z790,(R u57 Z2076 57),(R u57 Z3117 57),Z3976⟩,⟨Z1217,Z2361,Z3534,Z4079⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4163,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u30 Z1609 30),Z2658,Z3786⟩,⟨(R u74 Z583 74),(R u101 Z1899 101),Z2869,Z3922⟩,⟨Z917,Z2250,(R (R Z3233 u59 59) u64 64),(R Z4012 u86 86)⟩,⟨Z1352,Z2388,Z3616,Z4098⟩⟩,⟨⟨(R u7 Z335 7),Z1712,(R u37 Z2712 37),Z3827⟩,⟨(R u7 Z714 7),(R u101 Z1937 101),(R Z2910 u128 128),(R Z3941 u86 86)⟩,⟨Z1023,Z2268,Z3338,Z4045⟩,⟨(R u30 Z1451 30),Z2439,Z3665,Z4115⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1799,Z2770,Z3866⟩,⟨Z762,Z2029,(R u123 (R u121 Z3039 121) 123),Z3958⟩,⟨(R u71 Z1171 71),Z2335,Z3427,Z4063⟩,⟨(R u30 (R Z1523 u26 26) 30),(R Z2487 u128 128),Z3718,Z4131⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226074 ok2226074)
