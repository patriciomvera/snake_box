import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2467974 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1409103) (lf 155653) (lf 155653)) (lf 125905692565637) (lf 40136939708425) (lf 139104127639725)) (node (node (lf 7379454313395251101828) (lf 15301640271) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130303739125901) (lf 1712209) (lf 1144050110474928310)) (node (lf 47830433718291) (lf 34638307581975) (lf 1827035) (lf 3195149)) (node (lf 10805829787) (lf 12819292319) (lf 4353927054535982596166) (lf 11274616839))) (node (node (node (lf 872488965) (lf 126455917625396) (lf 872488965) (lf 872488965)) (lf 127004935774371) (lf 8560262142083443769540) (lf 140203773485287)) (node (node (lf 1302663) (lf 139653412798566) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 1794259) (lf 2056411)) (node (lf 118209782145171) (lf 1107986675685179542) (lf 6376054815) (lf 3277083)) (node (lf 2214797329) (lf 106115691389105) (lf 7047274597) (lf 1695751))) (node (node (node (lf 7231862348606289805445) (lf 109964048269376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468400752277372964) (lf 1695949) (lf 974899)) (node (lf 10805715081) (lf 4362477585) (lf 4353854988144777773126) (lf 572024230804963390)) (node (lf 101715094462601) (lf 16845725851) (lf 6913040483) (lf 3178821)) (node (lf 3615787041520735256611) (lf 581699) (lf 7047028777) (lf 100065759117336))) (node (node (node (lf 40134926016521) (lf 15302418532) (lf 40134926016521) (lf 40134926016521)) (lf 8560118005452542083208) (lf 14027432133) (lf 1040503)) (node (lf 3556941843) (lf 1482805) (lf 48934106505241) (lf 17249059068)) (node (lf 4093911067) (lf 69823350956063) (lf 486445941139456036) (lf 3244383)) (node (lf 10773348921001831055364) (lf 13490495621) (lf 15906726059) (lf 11274838056)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436447846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 3837319128084159971396) (lf 139104127393965)) (node (node (lf 112711552868493) (lf 16912449615) (lf 112711552868493) (lf 112711552868493)) (lf 1062944631225090188) (lf 663625) (lf 8389615707)) (node (lf 47832446984211) (lf 531454995955236886) (lf 14967070931) (lf 3162383)) (node (lf 10671579287) (lf 140200551833775) (lf 131407277777123) (lf 12080021511))) (node (node (node (lf 1409392645) (lf 12214362166) (lf 1409392645) (lf 1409392645)) (lf 100617059360931) (lf 8560262142083443769480) (lf 1144045712696787118)) (node (lf 927837191354318982) (lf 12819226795) (lf 14698569875) (lf 8389607484)) (node (lf 7896026205551422750854) (lf 101717107974297) (lf 105785658223678075989245982) (lf 3211559)) (node (lf 270353) (lf 106115288670369) (lf 7047274569) (lf 14362402902))) (node (node (node (lf 319495) (lf 125357211287616) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 1794255) (lf 811091)) (node (lf 14027071633) (lf 106114751783081) (lf 122610110881991) (lf 141304358953151)) (node (lf 6789122479188201341064) (lf 16778608794) (lf 6913024035) (lf 3211591)) (node (lf 11476983971) (lf 1630403) (lf 128108608430249) (lf 109961363914776))) (node (node (node (lf 79791760605864921497911300) (lf 16913031292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 163834346455083) (lf 1941709) (lf 8523800679)) (node (lf 3556941829) (lf 29140413874196) (lf 729113) (lf 3187075)) (node (lf 32987496529932) (lf 11732696719620923834398) (lf 130307497681093) (lf 3195245)) (node (lf 125905424130211) (lf 8412634141899923931268) (lf 9224444023324234498218) (lf 13892911144)))) (node (node (node (node (lf 1597573) (lf 105565196386356) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 3837319128084159954952) (lf 7449960551)) (node (node (lf 647185) (lf 125358687682646) (lf 647185) (lf 647185)) (lf 3288719399) (lf 114912724066449) (lf 17114833147)) (node (lf 84023517546408279781031942) (lf 135802102669479) (lf 16846119067) (lf 3293455)) (node (lf 14966579351) (lf 35738356260913) (lf 9076870068535266394310) (lf 12885426183))) (node (node (node (lf 10000343173) (lf 13893025846) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 745549) (lf 7449747505)) (node (lf 3288473609) (lf 16040583343) (lf 1777861) (lf 140754468946156)) (node (lf 396330512580509704) (lf 106115288703145) (lf 1144036915530023070) (lf 3195179)) (node (lf 4362346521) (lf 869299194036617376) (lf 57731273269289) (lf 15436144742))) (node (node (node (lf 1368199) (lf 13422362691) (lf 1368199) (lf 1368199)) (lf 97318121824393) (lf 1925339) (lf 2056439)) (node (lf 1543675923) (lf 106114751733905) (lf 9076770979996205891734) (lf 140204578693311)) (node (lf 7969822190145161576584) (lf 8389140541) (lf 15369789603) (lf 3162443)) (node (lf 1351717) (lf 55530505183301) (lf 128108541313192) (lf 125354526933016))) (node (node (node (lf 92919001325701) (lf 13893173320) (lf 92919001325701) (lf 92919001325701)) (lf 129204227498147) (lf 663631) (lf 7986798647)) (node (lf 12147925139) (lf 12349513876) (lf 119311441666201) (lf 3285391)) (node (lf 6375612447) (lf 12953575583) (lf 1044961022799544484) (lf 3342703)) (node (lf 99517413531813) (lf 98531217785703672605851654) (lf 68726792478821) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 12080242740) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 128106595147913) (lf 7449927727)) (node (node (lf 1187975) (lf 126459138850916) (lf 1187975) (lf 1187975)) (lf 4228243495) (lf 6107619411) (lf 17114816747)) (node (lf 100615985504407) (lf 135801968320663) (lf 1826911) (lf 3277079)) (node (lf 270367) (lf 35738289143856) (lf 9076870068535266164902) (lf 1105987))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 745539) (lf 60480119504944)) (node (lf 5436219409) (lf 4362477615) (lf 118761350267028) (lf 69827243532351)) (node (lf 84122774184073) (lf 833265998702641304) (lf 6308888608) (lf 3244349)) (node (lf 105563922088080) (lf 9445602264933327044768) (lf 7047258185) (lf 17046757502))) (node (node (node (lf 40133852209157) (lf 1695939) (lf 40133852209157) (lf 40133852209157)) (lf 128104447385737) (lf 7315529805) (lf 2056403)) (node (lf 945840594210685075) (lf 3557187619) (lf 5973401673) (lf 9445881521099197104318)) (node (lf 10671579283) (lf 35738356211759) (lf 8634112179769926238370) (lf 3293515)) (node (lf 29139809902597) (lf 13758963909) (lf 7449960547) (lf 11544100904))) (node (node (node (lf 110511187435657) (lf 138551887888456) (lf 110511187435657) (lf 110511187435657)) (lf 15771984035) (lf 1712335) (lf 17114783927)) (node (lf 12147925125) (lf 1499191) (lf 6376087635) (lf 3211529)) (node (lf 4228112407) (lf 140200686117047) (lf 57731273252903) (lf 3219847)) (node (lf 125906229469349) (lf 8486430125394151096454) (lf 68726792429645) (lf 12886310976))))) (node (node (node (node (node (lf 548869) (lf 1695916) (lf 548869) (lf 548869)) (lf 125906229436549) (lf 44535120453641) (lf 139104127590605)) (node (node (lf 1155085) (lf 15302516836) (lf 1155085) (lf 1155085)) (lf 792728653582860428) (lf 5436448841) (lf 2056315)) (node (lf 30238650343447) (lf 279253416822489110) (lf 1794259) (lf 3244301)) (node (lf 10805829783) (lf 17114325175) (lf 4353927054535982596134) (lf 11275395112))) (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 7969930299079227113608) (lf 131407411994799)) (node (node (lf 1433759) (lf 139654889193596) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 1728659) (lf 2072701)) (node (lf 118209782210711) (lf 1107989974220062870) (lf 8523603999) (lf 3178789)) (node (lf 4362346521) (lf 141300197744825) (lf 57731273498697) (lf 1105999))) (node (node (node (lf 1105927) (lf 12885549120) (lf 1105927) (lf 1105927)) (lf 468396903785332744) (lf 1679555) (lf 1007715)) (node (lf 11879456905) (lf 11215908654132681310224) (lf 4353854988144777773078) (lf 572024230268092478)) (node (lf 119307280507017) (lf 12752076954) (lf 7181475939) (lf 3195205)) (node (lf 11208532131) (lf 680003) (lf 7047028777) (lf 105563317338136))) (node (node (node (lf 40134926082057) (lf 15435874371) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 1712333) (lf 974951)) (node (lf 1677893637) (lf 33538661720085) (lf 5973401625) (lf 17249059008)) (node (lf 4093911061) (lf 69823216672815) (lf 468429893160960036) (lf 3277151)) (node (lf 10773348927598900822020) (lf 125907571875973) (lf 16040943843) (lf 13087604776)))) (node (node (node (node (lf 1106053) (lf 16912842876) (lf 1106053) (lf 1106053)) (lf 30239321546787) (lf 3837283095438648967176) (lf 1135037413930598604)) (node (node (lf 112159850864772) (lf 16913129596) (lf 112159850864772) (lf 112159850864772)) (lf 1062946280693858444) (lf 5436416017) (lf 8523833451)) (node (lf 47832447049751) (lf 531458844581478422) (lf 16846151899) (lf 3211535)) (node (lf 12819095707) (lf 140200551833759) (lf 135805726957799) (lf 12080701492))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (lf 127005338427555) (lf 8560262142083443753096) (lf 1144045712428351662)) (node (lf 1187857) (lf 16040452267) (lf 1777875) (lf 8389492796)) (node (lf 1253401) (lf 106115288719529) (lf 140202699612375) (lf 3227943)) (node (lf 532513) (lf 141300197695665) (lf 7047274537) (lf 15301640199))) (node (node (node (lf 581639) (lf 126456722931776) (lf 581639) (lf 581639)) (lf 101716168335525) (lf 1925327) (lf 811059)) (node (lf 14027202705) (lf 106114751766697) (lf 9076798002144061571270) (lf 141304358887647)) (node (lf 7969714099905612644488) (lf 137451705548954) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 15235080355) (lf 1728707) (lf 128108474212521) (lf 10201194520))) (node (node (node (lf 84122371432581) (lf 17046683715) (lf 84122371432581) (lf 84122371432581)) (lf 96218878664867) (lf 1679501) (lf 8523800663)) (node (lf 10182836929063844724740) (lf 32988905898004) (lf 5973286937) (lf 3195139)) (node (lf 1302559) (lf 11732696719070564040734) (lf 130307766132933) (lf 3342701)) (node (lf 99517413499043) (lf 1630279) (lf 1941613) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 56628540137507) (lf 128106595147973) (lf 8523735147)) (node (node (lf 647199) (lf 126458199326806) (lf 647199) (lf 647199)) (lf 4228259887) (lf 114912791199944) (lf 16980599019)) (node (lf 87421443301523) (lf 135802102669463) (lf 2072795) (lf 3326223)) (node (lf 14966841503) (lf 35738356260897) (lf 9076870068535266394278) (lf 12886007872))) (node (node (node (lf 13221568645) (lf 117659958689846) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 876621) (lf 7315529777)) (node (lf 5435957257) (lf 1450033) (lf 1777813) (lf 2089087)) (node (lf 396334361072549896) (lf 106115288703129) (lf 6376005665) (lf 3178801)) (node (lf 4362346513) (lf 1153027620231119024) (lf 860261) (lf 16912449543))) (node (node (node (lf 1630343) (lf 13423370312) (lf 1630343) (lf 1630343)) (lf 128104984289447) (lf 1053962173398220994) (lf 2023651)) (node (lf 10134659219) (lf 797232803100295312) (lf 9076798002144061472918) (lf 9445881521099734106334)) (node (lf 7969822190145161560200) (lf 8389107765) (lf 15772475619) (lf 3195211)) (node (lf 29139809902627) (lf 55530236715013) (lf 128108407095464) (lf 126454038577176))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 15772000427) (lf 647239) (lf 7986667575)) (node (lf 99516071190661) (lf 101167217803412) (lf 14564270233) (lf 3326211)) (node (lf 2080595991) (lf 17114341567) (lf 1062975421309026468) (lf 3252619)) (node (lf 95119098552453) (lf 98531217821735768159698950) (lf 8389501029) (lf 139649252048936)))) (node (node (node (node (lf 1597603) (lf 13893009460) (lf 1597603) (lf 1597603)) (lf 88859811120685952352403462) (lf 128107132035269) (lf 8523735087)) (node (node (lf 1302673) (lf 138553766936676) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 5839151123) (lf 17114816731)) (node (lf 118208171548823) (lf 855785096552431766) (lf 6376087639) (lf 3326231)) (node (lf 35736342749209) (lf 35738289143840) (lf 9076870067985174806694) (lf 1597575))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 876611) (lf 59380607877168)) (node (lf 2951695242168969035784) (lf 35737416572945) (lf 1761367) (lf 69826438225983)) (node (lf 101715094462613) (lf 864792845495894168) (lf 51682952740896) (lf 3244351)) (node (lf 1335331) (lf 1153027619828400288) (lf 7047258153) (lf 92369177608216))) (node (node (node (lf 40134925950981) (lf 14362001475) (lf 40134925950981) (lf 40134925950981)) (lf 6789194545579406164104) (lf 5436448781) (lf 1859795)) (node (lf 1220629) (lf 3557187603) (lf 729175) (lf 9445881518900173848766)) (node (lf 14698143899) (lf 35738356211743) (lf 1876069) (lf 3342667)) (node (lf 55528894308389) (lf 125907840344261) (lf 4501501009324950700074) (lf 98967321215016))) (node (node (node (lf 110512261177481) (lf 139651399532616) (lf 110512261177481) (lf 110512261177481)) (lf 1053937981860438178) (lf 1695943) (lf 16577781975)) (node (lf 810731505810817156) (lf 34638307680295) (lf 8255168603) (lf 3227913)) (node (lf 6375596055) (lf 140200686117039) (lf 61029808365639) (lf 3309947)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 13429788191944845590604) (lf 1409091))))) (node (node (node (node (node (lf 286739) (lf 14362706006) (lf 286739) (lf 286739)) (lf 8412490009117514285188) (lf 44535120437257) (lf 139104127590573)) (node (node (lf 1207006482650996740) (lf 15435874383) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1062946280693907620) (lf 663629) (lf 8523849851)) (node (lf 47830836387863) (lf 531458844581576742) (lf 2056411) (lf 3260685)) (node (lf 12819112095) (lf 17114325167) (lf 4353900032388126785574) (lf 1409031))) (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 8560226109437932765320) (lf 140203773452463)) (node (lf 1695903) (lf 16040468655) (lf 14698602707) (lf 8389607532)) (node (lf 6715326495144419672198) (lf 106115288719541) (lf 69825364451415) (lf 3195173)) (node (lf 270361) (lf 141300197744817) (lf 57731273498665) (lf 1695879))) (node (node (node (lf 73735) (lf 13893107776) (lf 73735) (lf 73735)) (lf 468400752277372936) (lf 1794253) (lf 1007699)) (node (lf 14026940553) (lf 97318524526761) (lf 4353827965996922093590) (lf 572022031244836926)) (node (lf 88520954912905) (lf 16778772650) (lf 6778806307) (lf 3227973)) (node (lf 11476967587) (lf 811075) (lf 128108608659657) (lf 10201096216))) (node (node (node (lf 79790579942186610048679940) (lf 15436636262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034107016) (lf 1679557) (lf 974935)) (node (lf 3556974613) (lf 32988906012708) (lf 729161) (lf 17249042624)) (node (lf 17593931038732) (lf 69823216672799) (lf 486444291670442020) (lf 3318163)) (node (lf 95119098552483) (lf 15369609413) (lf 16040943787) (lf 109962437656616)))) (node (node (node (node (lf 1204357) (lf 17047060606) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 3837319124235667931144) (lf 1067481769849749676)) (node (node (lf 112161729912964) (lf 17046683727) (lf 112161729912964) (lf 112161729912964)) (lf 1433647) (lf 5436416017) (lf 8523833435)) (node (lf 84022336846697872777953286) (lf 105015777091735) (lf 14967070875) (lf 3244303)) (node (lf 14966579355) (lf 9371810785588483047582) (lf 131407143526567) (lf 12214255623))) (node (node (node (lf 4630683653) (lf 109963377180726) (lf 4630683653) (lf 4630683653)) (lf 127005875298467) (lf 647245) (lf 7449976913)) (node (lf 1140957193) (lf 12819226791) (lf 1728709) (lf 17249050875)) (node (lf 13745439023113) (lf 106115288719513) (lf 140202699579551) (lf 3309863)) (node (lf 35736342700049) (lf 141300197695649) (lf 7047274569) (lf 15301927012))) (node (node (node (lf 1122439) (lf 138551351017536) (lf 1122439) (lf 1122439)) (lf 92919941079177) (lf 1794243) (lf 679987)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 8191327264458147414166) (lf 141304358756543)) (node (lf 7969822190145161576596) (lf 4362575925) (lf 15504023779) (lf 3293511)) (node (lf 15235113123) (lf 1859779) (lf 128108541542600) (lf 13892780056))) (node (node (node (lf 92918464454789) (lf 17047249022) (lf 92918464454789) (lf 92918464454789)) (lf 11745468587) (lf 15906480269) (lf 8523800631)) (node (lf 99516071190675) (lf 101716973625493) (lf 14564384969) (lf 3227907)) (node (lf 2214846487) (lf 12953575607) (lf 1062977070778040516) (lf 3211631)) (node (lf 125905692565667) (lf 56630687899719) (lf 7315742821) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 110514274869385) (lf 7449960495)) (node (node (lf 647215) (lf 138552827412566) (lf 647215) (lf 647215)) (lf 7449485359) (lf 114912791199888) (lf 16980599003)) (node (lf 100615582834835) (lf 105015642742935) (lf 2072781) (lf 3277077)) (node (lf 1318945) (lf 35738356162593) (lf 8781695141208057757862) (lf 548871))) (node (node (node (lf 10000375941) (lf 125356540198966) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 745551) (lf 60480388137040)) (node (lf 3288604689) (lf 35737416622121) (lf 14564237461) (lf 69827243663455)) (node (lf 396334361072533512) (lf 101716973658265) (lf 6308954192) (lf 3211569)) (node (lf 106113677910169) (lf 1153027620231119008) (lf 7047258185) (lf 16912539772))) (node (node (node (lf 1122313) (lf 1695811) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 1679437) (lf 2023635)) (node (lf 10403094675) (lf 864788446912512144) (lf 9076798001593970114710) (lf 9445881521099734106302)) (node (lf 1269787) (lf 1423205656265465908) (lf 15504007331) (lf 3244363)) (node (lf 55528088969251) (lf 11953832472922519257092) (lf 1925227) (lf 138548666662936))) (node (node (node (lf 110512261111941) (lf 125357748158536) (lf 110512261111941) (lf 110512261111941)) (lf 11745452195) (lf 778319) (lf 17114783975)) (node (lf 10268876933) (lf 12148048020) (lf 119311374549144) (lf 3350935)) (node (lf 4228112411) (lf 106115691372719) (lf 1062977070777794724) (lf 3187075)) (node (lf 125905692598437) (lf 127008023060679) (lf 7315693645) (lf 12081004596)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196643) (lf 128106595131529) (lf 69826438291503)) (node (node (lf 1433745) (lf 139653278580836) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 12470404365078690807826) (lf 2089211)) (node (lf 118209782161559) (lf 1107989974287311014) (lf 8523604059) (lf 3195163)) (node (lf 2214846489) (lf 35738289045536) (lf 1908841) (lf 13422362631))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 26940786663433) (lf 876635) (lf 1007735)) (node (lf 9731940489) (lf 4362477609) (lf 52232641470487) (lf 572024230805094494)) (node (lf 88520954929289) (lf 864792845361676440) (lf 5906235424) (lf 3277119)) (node (lf 2617548835) (lf 1597507) (lf 860233) (lf 11543969816))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123428) (lf 7315497029) (lf 137455464104146)) (node (lf 1677893651) (lf 3691405347) (lf 5973401625) (lf 9408965512754617893054)) (node (lf 14698111123) (lf 69823350956087) (lf 59930162274341) (lf 3277139)) (node (lf 55528088969221) (lf 112713432342661) (lf 16040960235) (lf 100066832859176))) (node (node (node (lf 110512261243017) (lf 14362001487) (lf 110512261243017) (lf 110512261243017)) (lf 95119232770189) (lf 1827023) (lf 16577781943)) (node (lf 1237015) (lf 34638307680279) (lf 6376087579) (lf 3326217)) (node (lf 6375858207) (lf 140200686117023) (lf 56631493189671) (lf 10200743943)) (node (lf 99517413499013) (lf 1646665) (lf 139104127639781) (lf 1597612))))) (node (node (node (node (node (lf 548883) (lf 15302230116) (lf 548883) (lf 548883)) (lf 8412526037914533249156) (lf 48933703852041) (lf 130307497500845)) (node (node (lf 95117487743109) (lf 15436734566) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693907596) (lf 5436448785) (lf 8389615723)) (node (lf 47832447000599) (lf 531458844581576726) (lf 1794203) (lf 3326221)) (node (lf 14966595743) (lf 17114325151) (lf 4353927054535982366758) (lf 1409159))) (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 8560262138234951729288) (lf 1076488969238724782)) (node (lf 1695919) (lf 11745452199) (lf 14430134419) (lf 68727664902204)) (node (lf 7895918115861830975622) (lf 101717107974313) (lf 69825364418591) (lf 3309861)) (node (lf 4362346513) (lf 141300197744801) (lf 860263) (lf 14362001415))) (node (node (node (lf 188423) (lf 117660629778496) (lf 188423) (lf 188423)) (lf 468400752277356552) (lf 1925325) (lf 1007667)) (node (lf 11879587985) (lf 106114751783085) (lf 4353854988144777674774) (lf 141304358985951)) (node (lf 119309428007049) (lf 16778772634) (lf 7181492323) (lf 3342661)) (node (lf 15235063971) (lf 1614019) (lf 128108608659625) (lf 13087473688))) (node (node (node (lf 79791760533807327459983364) (lf 16912449603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1400875) (lf 13758931085) (lf 974903)) (node (lf 29138736029701) (lf 32988906012692) (lf 5973286937) (lf 3162371)) (node (lf 32987496529940) (lf 11732417495893667069982) (lf 486445941139210276) (lf 3342691)) (node (lf 99517145063587) (lf 15369543813) (lf 15772442795) (lf 11274936360)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 3837319128084159971336) (lf 1957999)) (node (node (lf 385041) (lf 17047347326) (lf 385041) (lf 385041)) (lf 3288719403) (lf 663569) (lf 13946306041455445885018)) (node (lf 84023517438318590189256710) (lf 135802505339063) (lf 14698569883) (lf 3260687)) (node (lf 12819095703) (lf 1581121) (lf 127008828350631) (lf 12214919222))) (node (node (node (lf 4630814725) (lf 12214460470) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 630851) (lf 7449976881)) (node (lf 2214731785) (lf 16040452263) (lf 1728661) (lf 17249050861)) (node (lf 396334361072549908) (lf 101717107875993) (lf 1004422578034032798) (lf 3326247)) (node (lf 2214797329) (lf 141300197630113) (lf 7047274537) (lf 15435874311))) (node (node (node (lf 1237127) (lf 139650862661696) (lf 1237127) (lf 1237127)) (lf 101716705222823) (lf 1925315) (lf 549504032302579762)) (node (lf 1204243) (lf 106114751766673) (lf 9076798002144061571222) (lf 140204578824415)) (node (lf 7969822186296669536392) (lf 68723839311925) (lf 15772459235) (lf 3342663)) (node (lf 1017906985415508131) (lf 1613893) (lf 128108541542568) (lf 117657945423896))) (node (node (node (lf 110510650499205) (lf 13422420040) (lf 110510650499205) (lf 110510650499205)) (lf 11611234467) (lf 1695823) (lf 7986798679)) (node (lf 10268876947) (lf 12349513892) (lf 14564384921) (lf 3252619)) (node (lf 4228128799) (lf 12953575599) (lf 1062977070778040484) (lf 3285391)) (node (lf 125906229436579) (lf 98530627489893313900199942) (lf 8389501035) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 109963242962996) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 128107668906183) (lf 8523735143)) (node (node (lf 9961593105864873607174) (lf 139652339056726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 1728595) (lf 2072827)) (node (lf 118207768879251) (lf 135802505322663) (lf 16913219788) (lf 3211543)) (node (lf 4362346527) (lf 35738221944865) (lf 9076843046387410583718) (lf 1597447))) (node (node (node (lf 11074117765) (lf 126456051843126) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 876623) (lf 60480388137008)) (node (lf 5436088337) (lf 3288719401) (lf 1613973) (lf 69827243663423)) (node (lf 88520954929301) (lf 106115288604825) (lf 6308954144) (lf 3326257)) (node (lf 106113677861009) (lf 1153027620231053472) (lf 7047258153) (lf 17046683655))) (node (node (node (lf 22541666164741) (lf 1597519) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289445) (lf 5436448837) (lf 2056419)) (node (lf 10403111059) (lf 3691421747) (lf 1777753) (lf 9445881521099733975230)) (node (lf 1270064574955216914) (lf 1564735) (lf 15772442787) (lf 3260747)) (node (lf 55528894275619) (lf 11953940561512599404548) (lf 7449976939) (lf 139648178307096))) (node (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 15772016811) (lf 909391) (lf 17114783959)) (node (lf 12147957909) (lf 101167217803412) (lf 1794139) (lf 3178761)) (node (lf 6375596059) (lf 106115691372703) (lf 1892455) (lf 3195259)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 8389501005) (lf 12215222326)))) (node (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (lf 100616656707747) (lf 128107668906121) (lf 110621361574202983892762670)) (node (node (lf 1695889) (lf 138553901154406) (lf 1695889) (lf 1695889)) (lf 4058562945784431853606) (lf 1761491) (lf 2056427)) (node (lf 100615985488019) (lf 1107989974287310998) (lf 8523604055) (lf 3244315)) (node (lf 4362346527) (lf 35738154827808) (lf 7047274597) (lf 13422878792))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 12175328519692063703106) (lf 974947)) (node (lf 14026940557) (lf 3288670225) (lf 52232641372183) (lf 572024230805094462)) (node (lf 119307817394327) (lf 12819194011) (lf 1859683) (lf 3350935)) (node (lf 6644080675) (lf 565315) (lf 860201) (lf 98966247473176))) (node (node (node (lf 40133852274697) (lf 15301640259) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 7315496973) (lf 2023543)) (node (lf 29138736029715) (lf 3691405331) (lf 5973401673) (lf 141304359002305)) (node (lf 119857371898002) (lf 69823350956079) (lf 486445941139456068) (lf 3211615)) (node (lf 55528894275589) (lf 15369576645) (lf 15906726115) (lf 105564391079976))) (node (node (node (lf 7379382255801213173892) (lf 14362992726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130303739125925) (lf 1958095) (lf 16577650871)) (node (lf 30238247673875) (lf 30239992635415) (lf 549490837693284378) (lf 3178765)) (node (lf 3468267126628559306774) (lf 12819292335) (lf 61029808136231) (lf 10201653272)) (node (lf 125906229502117) (lf 44535120453701) (lf 130307900350637) (lf 13423181896))))))
set_option maxRecDepth 524288 in
private def p2467974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6a54cc69f04e60d1254bc6850d492a5634f85e106892a4e0af83469523149c292890a951f146429a43ff8a6a0ffc2604a8d8cee1b72545c54d0cf6166a544c20b0381134e10886170b0d1336266865509a52a1e1a98a4e8e4b1de43924a858cf60fd42694a838dd21d02540c5c50ad929fe15b82bf14fb0da439ec73d012d1c3e3b7870e94f712fc2c249eb8cc227aa53cc1db100d29de16b88d294eb1414283834694e71994333883294e30b5c1824a6f83b6266a536c2d7119929ae2a6856e94d30d4c1734a6783b60ba2532c117099d298e0fa854d0ae125b618f831d023225b2530c1150291297e2d385bd10ed140e28185010995278633089e094bb03f42614a5b86ee0dd4054492985a224a21c5c389071602a252cc11d02a11b6e03b80cc8db31b6c32886d894af122431d4a55844a18942c94a5393160b92528c64105cd293e34286a8949b03f428c84ce949719fc32e4a498bca09ea523c26f039d29164c582e69487126428d84c094831a143604a3f8eea1b9c00447458ee61d1251ec2910c6d28ee1a986aa9473041c0984a3780fa098a37dc7730df528d633a85550cb924d619589349467134426984a50a6128c616583b2945f11ac0454a2d86620bda515c34f109d1d6e3ad843e945303941734a2783b616dc1234a2585ae0c22511c48b081d24be190831f055a24ba510c65b0b35287e0728134943b01f42134a1b8a8e152445e4a19820603fc3774a1783b6230250ac5eb0ae5241e10f89069427041c339830694230fb42c24a0f859e0b1c054473385861ccc04b4a0d89ce27c24f2c4e713c9282e083812e8e171c2c04b4a098a821602503c0db05cd281607282e894070b4c1db4a01822e03624ffc227063927f60d5839e93f707ac40649f983f227de19882ee93eb07fc17a49f388ce15ca4f8c4890a7927be0f8880c93db048419049eb8cce20ea3aac755087d27a608e831e93cf0d5c18e49e5834a278e031813493c3198c45049df823a0cbc18f49dd827a096a4edc6630cce228441d811d1299276610f831c8eaf0f942b946f1887e1bc43ab49d780c613ac09849d581fa04ba4e9c273051127462e08489081d273e08e8320939b153433d83f50b8a165a469c67111a5272e2e3825c9393011c0248308938f19ac342897c938b16944e1c21104812706191834506861a840c4815e937f08442d88242937b0db41a349bb81aa26e6283815e877306dc1688337077126de19982ee86d7025c1b5873d8e1e1dbc39e49b58be61a9a4d9c0c7015126c62a683df0b8a15c24d7c1fb07ce15c24d6c6910c4226ae1b986d49353129426549a7823202a24d2c54f0ad9268e07a84b8934301cc1f084268ea3031c15280a88dd31ba43a8843e933f04741fa84d0933b185c28f86c2933715042b049998ef21baa4cbc3fb0b920fda4cac3470a1a1b724c9c0b1015e0e72362c18d0a1a14c2361c6c50c7a1b0a4c8c6410c8e1b024c7c1830371263649e87ec9317191c354498584da26124c4c3df0ad9261e30b863492031b7c48047538ea610fa4c2c37f0689260e33c831e93030d5c1ae834712ff1a5c34e88a2926f0dbc49b497d8a3e1b024bdc7f712de1fe24b1c181068e0d240c2896292f30e0c18f497784460dfc18d497589fa14e24b9c37b06fa02a24b8c263038609924b7c36d063d25b611180a892d70d3c3ea496984de0a124b3c34f101525961ab834692c70aa4054496183d209824afc49f0cee13424aec54d0ad9256e0f582f492b307fc4abc6050add255633186650fde0fd43f5495383d60bba4a8c34d073d253e1138260929b0fd433d84d09297128c25c49498ca20d1a4a3c1f105dd25161ef85709287087c1904941843e096a49fc3790cf21b5249ec5410b42158a49dc01d078e0f24213493985060a14236808a926f0dc40544935844624b2499c21f063524c6151892f830a02a2496c375063524ae164822304c524a616480a8924f079c177492586e60d1a48cc65b0aa2246425c492387ea165a38ec7790e39248607682f0922b2454408491f8c0a1ac248ec4f301de053a398c7790e61246e19a833710212466077801c922f128c06c491581ee13cc0a7491386660cd43ef4911831a057a487c0f705e1243630c86111217025c21f870b0ef21d4a484c4510a2d241e18e8321031e049a482c49f12070f3c25c49018d221ac247fc49f09a123f607882f091f7020c14548f9835614da47bc3e70ae523d634b865c91e7062406b812491e3147c29b48ef83460e7a476c49f099d23ae2f586b091d308442c148e789c621ca472c49f0995238e1a886a891c3015409948df812e01a438487750ded237633885830c960c2246dc5eb0d5523662f586a48e271d3c37ac0970dea1c4a46bc34f0d5123560e4823491a7084418248d1893e1352467c1d105c922e633888b8919b076c17248cb83620e6a464c1ab073512a6254865c918f003400b82048ddf002404b86eb0ef21c2a376c0090dde1bb2462c2d705cd230e07e830691830b5c17448bf81b60bd245ec009087e1bb43b987548e671c243ba87329177071413d844f889e007245cc2110b06192c18248b78ce6041c26e84c4916b085430c85829167042c290835b1163130c3268306915f121429e48ad8a3614da455c4db09ca21ca454c4db09d21f3a453c4db106522962d985a71131) (ReplayFast.packedGroup 6 0x17415f848f01752cbe31d8637090a2cba5aec61b0d7d2d563f48b5496b707f417b4b5981b60bc25abc5f50ea92d56008801b00321da25a9c6170cd21af25a8c5ed0a861582299c6390a661b0a5a7c6130bda18da540c3db15012d3654183d496970eec1da8377141d2c5e4228b169693166c4434b3b967613425a3c64705d12d161af83610de52d0e2a085a50ac12c6640d8b189683091c12281d104120bcc19080db01fa04c259fc5dd0c4d2cf6418801b002200643cb4b3b824614c42654b39855a08ca59bc1ff05dd2cd62c88597055e18a2599c3f50a9a27342c882af0c5208c42ee81c30add0a9615286269663122c2418b24965f184c3a94b2d879e2cae1f5840892fb19ac4be4abd8cd22af2594c6f30e960fc2593c671042216942a08584964b1474291890a96470174590c1af02692c7e03185c1048d288651084d4963b04d4097805d14312c360088b0c9637017415f82469633006c00c80110ef12c5e00d801900221dea58ac48512152c4e26684cf00a61294253801b07952c4628c8b0f87d61332586c01900361d9a585c65b09952c2615e839c93a3018c27389d0960f08341058a18960b11cc38983f285a7026c1694b038cea18842c84b018356059a57fc18901ae04a257ec2b90bde242a57dc6210aa617a257cc3bd0eb21bba57bc26f03ca087c0e7865306420c7408c837f015201dc166825a95eb03bc08a8865029225dc03b80a895e70db41968af107620b1c507811915d92bc6165833707612bbe33f815f024606342674aed86360c7c328867d068a09bc1194aeb95320062574c4e90f992b9e3bf84e30eed2b9627487c095c713a43eb4ae189d21dfa56fc4db112d2b7626d887e95b71f5c275887a867f0cfc1d2828691cf2b6c47387c895b7137c27587ce95b313a427287c895af1334267867b07f12b562a7865c940303bc5004acb85b20b6c37649db839e194c19149978d42215c1a349638706249634e834491ab01b4066486d8d3a249224ec51d0a3e1d6c378849d0012151432748698be61fb2432c4a30226056406c48618a0e1a841a4485d8cb212e242cc2d7060d16562ca86530b31215e0ae844c90a709b4137875d015120fe01c808a83c328fc37687230eaa17e40f0482b908a09cc008884504de09cc00c877a902b13944f847fd89e2276a3e3c0a112c500763da801c8eff1dfc3e347978f1e1e5a3bdc7930ef51de63c587788eef1ea43bb47758f621dd23b9c7ad0ee51dbe3dc876e8ed31e0c3b447678f0e1d9a3b2c79f0ec91f8e23d899688a71e9422947598f461d6239fc0430e7d0f2602983c8877b1e641de479b80a223521fdc47b07f50fde23d83f687f311ec1fc475d8f4a1d721f9c47307e50fc623983f087df11cc1f743f387820fca1f8c3c107e10fbe1e083ee88a71e6c229401b8036114a008c01108a5006600c8452803b21a400e47c78f8e00723cbc82b00391dee41f801c8ef3205400e477790ba00723bac86500391dce430801c8edf21b400e47698fc600723b3c7fd00391d96429801c8ebb216400e475990ae007239fc79700391136226801c87930f2400e43bd877a00721e5c3cb0039110e221801c878f0f1c00e43cd879a0072004c73f00111cde39f87368e5f1cfc397471b8e7e1c6a383c73f0e0d1bf639f86fc887f1d9421f40978eca025a3a6c7650e991c163b787048e571dcc395474b8ee61d2a386c7790e191d4e3bc87528dd71de437547438ef21da2388c7790e851c063bc87008e131dd4384468f8ef61a3a386c7770d1d152e3b3854a893b1d7424e443f8eb210fa04bc711012d1c2638480968de71c3404b40098de600221ffc4d907fd29fe15e8a7e92db0cbc4b64a19808e28624d6c675135922ce33988b294370f1450d49db8cc2276a4cac6a11329258e052896292330f3448c48df808a237a45ac6711169295633a8a54934313cc4d049d38c02274a4cdc5a11335265e1e48996931f03244c7492b865624aa10dc0490435085e0248216821b011c08642198092086224ec3c30939152e1e2854a8c3f11dc30f452988ea14a21ebc3bf07ad0f561df83d480d301140344067808a019a032c04500c90fce02583f287e3012c1f843ef80960fba088c0470221043e023810e8ea30e0c565449588fe1d42040c04d010101fe026807e88f311e424a449388f2124a093c04f024d04a60278128824b013c09248d5854e2352119c0510465189e23f862684630144118423580a208d2298c47d0a610fa61e383e88c5311fc314462b88fe18aa2acc3cd0ab114be23e852e87f70f241fd43f787920fda1fcc3c907f129261558a488d8b11f436248f3809e23ca569c61715a315042c14acf8c7a1aa2566c67b07ea164250ec3f514391c3e3878096933300244cc8716959719e4564c69d0db92b1e35f8637056e1af431b817d057e1cf639e8366958b041c1844ac38ca615ca375c6eb00112b0631b863501721cca55fc06d04b52af630b86be95770f143274ab98c6a18ec30982bf12152ade1388284956b146436e4931818e24c2559c551039d2ac63258560955f048418f46e78012078437387750e452ab62b0864b05d12aae137834492f71fe419682f90cfe04744bd4aa98cfe048c18f4aa78a0a140436b4aa588d211ac1434aa386a62912550c01f0dd92a7e08e84cc953b02a454dc04f00a2)) (q (ReplayFast.packedGroup 6 0x1a741c186d49a4f00cc12d4d2583ce07dc1e54d23897211941f44d21809e01441904d1f834a14f268ec2cd00da346e0f9826497772eec2624d1980ea0f8c2124cfb81ae33ea685cd0b063a098c03d8a5a9a2f185c5e54d158cd20d7c30e86be9a2701d40fd82649a231a1455e4d0f8d2e0d1a686c3f5084d0aa6154827a9a17013402882629a1319b45c3870b1a0f148c3604d058be62a5a681c66915a5047e52d811f0151340660884c28b3f15042cf8582823f047c18f4cff80f609922edcb150c62176a67ec1b119c533ee0c48126882f164c20b859a99f308b41904cf784ea073a67ac14d00620542679c00d002e081a061c25d01860982678c4510bca0d24677c0d702bd33b61a9834d109933ae2a681fb03d20f242cb4ce9869e339e15e839899cb0fb4335851f0b02190c35e49b3830226ca2ccc67b0b920fd42cc4ce380c6139c09a4ce18d2e1a845c849f38c0a2402236c46d13e5337e0f782ee99bb0ccc490423b84760c2266dc1db05b6037c1744cd98d0e17c43534cd78a3a14da66ac20904b52ee624485348a87150c5dc4cd3822a2472668c11d0cfe13bc47f4ccf8be61aaa666c353199703945224cc58cea3312664c1630a7928fe28e853487ff146c1ff49a78cfa269a3a0ca3f0e820f52663c35314a53316312837b0da9253e197894e99870cbc08c81509983054c0c1814e997f0a4c29e8537017205f43794cbd852a0a442c1440b8822102c26f83f29977192c4664cb383ae077c5658cb2997303841734cb785ca192c2b14cb583ae1bb2659c2e701c21baa658c15702c932be05880b30c7531ee1bc8679076a0ecc63d8494995b009c1eb4bdf87ea2f7a655c0b3015e14ea654cbbb098128a616b8a28994f0fb42604ca585ae0b92651c2d71425328604e807e95fb0b042fb8afc993f0fb42634c9d835e04ca64dc20d04161bba11dc23b026132665ed870a992f0c2464ac64d0989324e5ed830899170b5c6458398992317dc4854c8f8caa12e2646c6890d51322e182823905c932261cc839f17fa0d640d9890a990f0aec642c1b3073d320e290851b1215320607282ea98ff1c2c37986eb1596037c1734c7d95620b92537c5f314dd31ee0c1831e98f331442af4c778192108a2b3c1db0acd31d615e8c738b6e076c1204c7183a20baa637c1d118db036c1754c598b563162634c5ef18d131ae15c8afd121631a634386a698cf186c309890a98cb00c401d826098c712242d4898698c3069429b4c5f8412161a62ec0db1499316e2d48c598c3218e262bc0d1021931562d483ed081d314e2cf86690c2e2822569c59f15a5314632186a4989f147c290836a989b03dc1794c4b8c861aa2624c67d045a0c8a623c1d105e93116244853a9887036c25c4c4189a2132c0c8812581a6049261fc34d073530f655e86430b0130ee1ce86c312fa067c30d86130d1a2c5429a4c398a9e081a61bc4cd1466064c5544c318d1630c261ac35f05720e725abc5ed16ad30ce30b8abd0d861a2c5924c318d1a242a617c3d1081130b602d8acb05d130ae07e84cc985319242c04c278aa61972612c0f5097200cc0a74c238d1a1af2610c3e113452c562478b14983f041c26e8a130c9a130a60ec0e513c92d0e0ed8b42983706ac29c4c1987da160260bc4890b8218e260ac51f0a69304e0d8839c982319145e54c0f84222b12606c8b51431302e193890698130d7455e4c07857a2c7a602c1ed0402113a601c54d0b2d30060fc8a2c97ff13cc25c44fd89fa05a40b3802901092ff61ad8bfb833e0e6a5fcc6eb17ef1d241f74bf3854e2fca5fac1df05d12fc63368bf097e7072413d4bf185ae0d741834bef8412279a5f6c3ef0e961d525f5c1db0ac51c4e2c18581041e1c4a526c12f149a14da389c71307dd2fa6232885c97cf015c071813497cb191c35f49a7865a296c18e831f045e269a5f1c32906412f8624c849b11792f7e33f811d11fd2f7613c81ce820b041408086ee97b70b7416f86ea97b30f5438886f897af041c1854bd581ee0bd25e9c3df0ae22f4632d84b8979f08441224bcd86ba19b43604bcb8cd6147c35e4bc9855e08c25e3c2030ecd2f1609084a71299243631d8637091e12144864bc382da05ec29b4bc183c6090a5dfc61f0c712ef62a1855e977719242c24723947e1c8a5dcc7550a8a1bb25dbc54f0ae52d763a98b8716ba242a5dac1d30dd52ece3db886b12152ec60d6839e975f06740818132837f06fc3274bad8c261afa5d5c37913052ea62fb86a4974f11c423a8534974b04b41214ba393921e325d0c47108ee18d25c1c54517052e7e2a685c50add2e761ab839a97370c145838306973328fc12387238e46078a5cbc5510ae52e5612381bd04892e4e0d2812e9723222c00d8011003200725c7c5d30b212e3615e88ee9717199c4074b89857a1fe25c3c36506c61c2a5c2c1db15592e0e0ea856097030c941774b7f833a05e40974b7180ba2dc25bec1a90a792cbe31d8b2f091e1c2a5bdc241004a091230ac6eb0dda1c2c30a875496f3018c1214b778a9216125bac047008a04ca5b9c32505e12dc60d6813496df11c423b863896db06c45b44b6b87960f3432e4b6988e211d429d4b67911a1b7c4214b338cf617145994b65904a1b7c40840bb835e02ea5b1c99902212d860b781710d812d7e23b84750d792aee1e18aba8177) (ReplayFast.packedGroup 6 0x3b40af4e1583562c224c9c2bd0b7e215423d846f08fe192c16f8e1503a20904123820904220bec443839d132619d40cf859b1936153401385631105385616a881b08920be41c78237014a0bd4177833b01da057c0d5898116110b5633382d7057a21543d0846f05aa223c1ae8dd910fe2b7461d42d59116385444185bf013e08dc053838f05aa0af470b8ac90ca619d444382110482074440186050516386641f85729c2f0b5c333847b08fe29dc18288870412153433a859a9c2b199c15e885508de076c50b8c73144e271401188871c2e223c33a8ac91612385442c4e17942e0af4513802318e62154237835d17e20e7470ac99301a2067c64d4e138c8a2d4a708c1ef0406383e25183ca9c1b26ec4fa4e0b8a8a0702704c1c90461381e6ec8a1310fd287e0d28a1e9c0b03f42634e0388f611f426b88e515b92b2623e847f1591380608a83209bff214c1a449e98cfe27a26fec6970d6137ee1ae8df9869a23226fbc20103da1d726fac0a7014a112c1a2834704f626ec0e282f49be7019c37d86f2953f2a7c5744df1949e223a6f7cdc90d5136661598d989bdb03dc6f5c32905e137a610883029693194432b847b08fe08241088b489bcf11ec23f86570ca2166a6f2c06310e1378e05c853c9bc321543d0846f06120c0c6b5836306ca342464c8bdb048600ac0984ddf81fa377627784cc9bb711ec23e867b09de23926ecc47b08fa11fc4698305060e221c10480fd1441375e3d0846f0e7937560f581fd0eb9371e23d847d09ae138c6e34dd3865a19fc6e8c11d12dd2a7e23d847d09ae2a7a6e7cc510ac137362f58a96953f2a7c56e4dcb83b6090a6e4c47d08fe1a143a8888e9b8f21fc33f88e49b8b029c052834906861a741c68dc3864e251a6e0c0d106112b261ab8ac89b7f0c9c1774dbd8ea220c26ddc4cd10fd36e617a80f101f21d726dbc2df01fe0c226daca97111d36ce33d88d0944319ec5104db186e636be36f86d89b5b0cc44934dab856218aa69ac18f1a6a02a26b0c2111ac136a62f98898861722640ed882086070c2c32083029b4f0acc1cc4da58cfa08b4624813b0639368e335881c9b43192c31f83048a6714cc1ce49999332315a6cfc6e30d61367624f865c9b370d3c4134d77844235da6ccc35707311d5e0f686070ead365e2ff86070035365623486b0944701845114909888e24226c9c5130a2a2cf26c8c34d073e0e6c17582e505762d146c7c0e91595363615f82b71649362e346851d0d7a18b429a421b8dd61ca410d492586e624926c3c2791b0d3626360829d0d7909de1b782770689361e34f834894cb129c53241118e1e1c640884d858c8e0b926c1c5f90d5536060ec81d30dd935fe37e874e9afb0cb418f4d7b83d607f400e4d799322234a6bbc55503ca291a6bac2d70ce208441844d7397d233826b8c65b0ad935be2d986389adb0cdc03b8148893b2aec24e4b5d8cda2d726b5c05d19392bd60098af497db0f045f64c0b802a302a57bc01515ed267e33f899e82bb004c0ae4bdd8aae2f726b4c05100a61652635c47b08fe165224ec475093930ee28f8c3a958f2d7c5634ba1858231aa5aecb5f16b92ae65d08ab88bb711c42ed490d96de243230ac4770c290ffe24c83fe997f2da465f4d67869a27f264cc04519312cc623a8b30989f11d46274c6788ee319a58ac4711629320e23a8c82916319cc4584c9b8092326a60fc673183d2f5e3398bd6820b011c0824a9188ea2a426b2c4e916fd2bd61978af495f31cfc57c4b2588ea2c92614c66f1851248e195892297db11d45f64cf18d3e33c208fc013023d29be2d58a6e8e830efc3a04c0b802e302a5f0c3c317c12ece4468bb2967719fc59d4af7865e2bda497cd21125d267e278899e99d7171c6754907802a241a62cc2b718b12c061a88b00935b1b7c4d64ab78bfe2ada0aec6a102b92afe1668abe9a33172c68c4d138b96344a540c54d15012c160258b049403129c50047c781361f1a4f6c67f13d934be33f8d2e95f71a6457d4b038aa62c0a586c80316192196077886499c31a7c670483f88ce20fa3f1c0530fc50fee02983fa87f3014c1fc4ab783da2ada6a3c88f0022351a6b1c1c9046535862d582bd0481326602e80571931357e13683449abb03cc6adc1f705e5356606080809aaf036c4814d5584e60d226a9c3df0971354630086b09727041c26e8b929a9f12242d484089a9b1224204445f88be05a25dac2e705ca03a45da4205840a0bd26a5c3d303be158a6a4c15b0691351e447801b00321dba4cbc817046a20722edc6330bb50aa61b78349038a09ea0aec15d002e0034228899705520d226a2c5a907da30a661484c49a87194c2b74d41844e19f46014cff85a233fa69fc605051534e61b6831c957f07cc55f4d0b8cfe33ea491c67d12460b441648d389247089c2e48d0b12452fb628f851d17d9342e32982270b92342a69ec5cb0ad926961ef85cb134934ee1f385730a9e144c28a80109807171c6014c6586da1a5c63243f780a60fda69cca5b155202a269bc0c300fe098269ac22306fe0c72699c51f188931964de8cfb063d08d62d4861719c900c6007803118ca00f413285710542153411a4d318aaa08842c94907802e241a697c4a702421352696c48b036614f2508c48b0a75168e2d185411421063e190818f063934ae34286bc9a53))) (q (q (ReplayFast.packedGroup 6 0x2cbe1188a9106a6206c078881b152209fc1188351108a200c4fa886d110634144474a9184622a44422827f10da37c2548c231057a0e641ab827f068e2a2e34186a88a4f17dc355427f889202940af80d51516206c13f8527110509fe1188a8b10360294224815f04fe2a441a88cdd10892ac623e847f0d3a0dcc36e4a91999e08c2545c0a50892057c067823110aa1e84237847d08fe0d4c6348c8d1516223c3a8883105ae0b946c086ab0bee1d52545ca4f046129a623e847f0cc2199c6de888e8a4f27d4401427f84621f3413f881b0a4e36d434e8a8a8a4f09fc40d82310f9a2a442938a691516223a548c1d106a63202534c2310d0a1acc401827f10362ac42938a91110e29a455e8aed86ae2aaa558c7cd08f611f426b8dc709c623cc6dd4a69846e206c1188e1b1562029c1198685110e2af45a9817d0c2e1984534835710361f342df82370c960b5c2c188310532342c191833d01fa0e3c098805d1bad2ac611885f3110617ac11b8ac31a860f7c2e84a918462200c2f988830bd61f342df888f0cc208dc42a846f152219f4561867b173e20c41e7887f11ce21c40838063026204cc20880e701be02dc16b8e0706ca326c1844a91846217cc441854d0aee17bc2fb85bf111e1a1433088550f4211ec225847f0b362cd410485c510e213ac0318245057e0adc31786330d7e1af4207817d15222c12545c47d08fe1d44418866705ae381c1ab86dd0cee19d443f8c0f110d149e40182310f9a0d04341827f1036149c15982850bd62a2a293c2310d3a0d0432b809f0a4e0a2455885f31c32220a558c2310d062a2e1a986a68a4f08c42df888f0ca2195c351847b089611042f5860b0c6e185c4438de7166a08242e28de5048909fe3e6827f0a4e08c42df869d111e1984328865910aa11ec2378449014a11f40af82fb01ae035442284d505ea2dcc43f81d11062041c5a483090606090c1b283631931149e11885bf0892029c052844b068a057c00b80d504f627d444185f305ea07446e742fb86a22e3213fc7cd06ae09fc42282d5857a304a13fc7cd06da23cc1b6837313d6223c1ab82310d0a16fc35f861b148220c4703885508de029413f887f0a4e32644dd8a9705ea0744317824684ff08c43428abd110e11ec23e8db2846308dc053847d08fe222c16a884515da20c43338a8b103636c434b888f04fe0bec20587cd1c0e191c55e897d110e21fc55888f3144208c470481c3068a0e8c1774ab18816029c052834706920e8c70482f1024a2882205c449014a112c1998cdd05de057c6ea82a9068d0bee545881b0892222c34b82d5108a02941ab834705f61f3466e815e85f7029c11b8aed11161a5c1ab83451c120d1c16a884508fe11f46d8888f106216fc333812b11e60bec20583091562041c32186b710fe160c510888688172bb4545881b11161a5c1ab8347025623cc0538237068a382441882d5108a11fc23e8db1111e0d8c1b28e1d0b7e199c42a87a108de084418088871ad62884379887f0e96147c26184c707e2126c244806313ae102c0168c9a95632bb4545881b11161a5c1ab8347025623cc0538237068a382441882d5108a11fc23e8db1111e38742df8667014a3784083887f1442221c56988831c1a200a510c47b08fa11fc51042fb85aa2114445847f08fa36c44478a8b1036387457688310b7e199c32382fb05fa378213fca8b1036222c34b8ab106ae0d1c13f834495630b544228a8b1036222c34b8df50f9a1ac42f5847f08fa36c44478aed106216fc33388550f4211bc703864713221afc291851d0c362cbc15f88031a12247c5ed888303ba2ac270fc697111538765748df58666243a545caed1062199c445847b0892029423e82d70d2e2a2c26b8add15d237642668357022e2a4a545c88b05aa211457688310b7e11fc23e8db1111e0b5c1708667046e21543d0847b1516221c10888d30c2e0c241ab836506c6160c07e86430a8e2d4c5e5851d10fe2c54266853d0c72065415983b109de0ce2545c88b0d2e37d4401860505aa2114576883108fe11f46d8888f05ae199c11b847b014e2e7c43884890a6a147c43f8dd915160d5c5558230973f029c5cf85c503da08c46354df595da20c44418a171bea386e07287cc9beb220c57688310cce0b54422888b08fe11f46d8888f15a637d44434ad384222b4a6facaed1116220c41882d5108a11fc23e8db1111e285c5368ddb10fe2b7428f8d8f82c614da576caed1005342e18e8d0b06352bb616a884511160db434b8347089202940af82d5108a222c23f847d1b62223c1b68697068e08dc23d80a71a5e035c43f8aed065a1f346e38c3b8a3e31825c7c47b08fe07340e4859a8a67363c17542d591160b5441882bd0b7e2a7c70d8df5071e08dc42a87a108f611bc23e847f0d2e1d44401888f0dc614cc61d861710fe221c08e867f099a135435884f10cb618145c74e1b871e0d5c70a86e30d2e0d1c1a28e1704fe206a70bc2bd1acd385623e847f1c2937d615e847d08fe1f3460983571bea385634886790db937d615e87cd03620e7c6098357071e1b8c34b8347068a09fc1a6881a84ff1a5c05286b11bea26ec13f82f485ab0b544478ac986ba38524c9c49f01ee12e216ac2d51036199c15e85bf089202944c98e15159219d433b888710fe08444c08309020e1f3412081d105ea) (ReplayFast.packedGroup 6 0x39467e4aeb8a3214da574c6610cca13b444b40a58cc2213c0d8812b15c6199444b89eb0cbe029443d8063026603f44ae83eb13a102963308665112e27841fa89eb0cbe127c0524add809e014c2684ac198f624fa558c3830f412a7e0bc8132953b0a4c63f4a7983a22752534c20914cf0d5c18d4a5b8a2a2c5a519c87701ca338a515ca790fb1288632d84ad0ae5283e45b852893ab17ac2b749b5857a0e7a4d9ccbf073501fe03f8d34924701fc491492980fe24a24d3c07f1b2d25ce03f89b292db01fc69d411f80fe047a4aec07f186d24de03f89a6926301fc5a5401180fe004200cc07f003124be03f8aea91f701fc57a488f80fe283a445c07f15ed221e03f8b12803701fc00d488380fe2bca43fc07f14b521c603f8930871701fc1c5485580fe25ca429c07f12d9211603f8a9c906301fc497481b80fe28ca401c07f126d02a603f80a887bb227c1a7884a80eb01d41ee8d0c8fd3366c41c47cd8d8a133a248c06f07ba124421547a59456228a3d0c07f14ea0064008845316d51d7603f8a9915d600445b546b983ae07822edc5c70a9a33ac4d78d36818b031406582628b6f0aac314450b8a16197225ec3cf0821121e3208a6688ff03f44b7447d8b6e158223dc3e312b911061a68b8c883f22443028804814b23942808b3a80ff29a403f841f1036200c25e80a503e20bd46dc89bb04de371220fc07f108a1fa444588550f4211f423f844106ae121c23d834d03560e7c15982b910061d7435786050db2220c447835d06c220c454f841f068a14f429b8cd7110e099c35c85410bb51d763f4888b108a06ac1a6847d08fe1ac43718e150dba20c44a48ca502aa074426ac8fb02d1121e3f48e1e88f701fc422887108df06ac40a444b87da353a220c07f1bf2211220fc4bd0b92121a154c2c1176108c63a583ee814f06cc160839e80ff1fa4445847d08fe01fc6d8888e813f123c5be407f814e135443f82a910360d5c3f4844119c20db4418885914e203f41048a21110e169c30b8abd042a084c361864309f61a2c0bd844b046201fc0e888c11c3621fc23e847b1bbd01fe07e8a21110e185c23e847b099a135c25e825b04ba107c277887100aa21543d0846f013e1f3403f80ff003e3034004848d0eb618d422e841084631fa4445844119c20e3c11887a108de0e8c35885eb1581112e3f4888b05660e94475863685531fa425e844b08820cc46d68ce105de251c17881f7055203543ae44d58976029c1ab88550f422b744be851f0c8a1a2c34686c306da130c30d88310216102e58a8534814f102c44780a70f9a2ba426a8c3b10fd135625e84d510360cc44a3880289ab029c3e68ae908f611f40d280e5102a04bc43880fd09da1332224c9d50999029e20580a7111d102e3f4888b08fa11fc6d740a78816194422480a7014a112c1a28347169212f419b8449014a2bc40ca815f01ae135443f8add0a3e3114438807d1239135623d847d1bb9102e3f4844110a620c42058ab119c2223c3d289b5068e1fa42208ce1068a12f4053844b09aa21fc5978c6b0b922e3c438827b09be2bc40ca8d32965f112405380a50896221c5978b4984f6005c0af4b2f8c2e12f442a87a115e20654701899d0a3e2f2c66b836506c614ec3458b1489ab11ec22480a508fa1354253815e936b11240528cef13691e963f4844119c2214c3d288f3068d1e96558888f081612f43d28887144231ac2e488e710e221fc468c48918291e964298ab1111e1e943e6861711a221fc271851f1a011e963e68831020e234443f440b90a62cbc5a4879b1062102c40d820914e2376c3d24b498fd2110467083448f4b21fc3f4888b08fe11f46d8888f10620d8c1b2838f097a08c442a87a108de112c3cd8bf30f4a2bc4441819515ba16cc28f8cd70a76123c58a8733169d102e3f4844119c2102a597c20910621fa425e844b08821f3467088d110fe041c18482d7068a206c5f98331128d234646889b58fd21104670834691a311ec23e88f311a1214e3f4888b0d2e1fa44458e15111e12f41958853110e185c2d389b50412160c29f864316a62cbc6ce84bd06561fa4632888a965f1fa44458e15111e2a4428f887e952304746be49b5897a25961958d3890a727fc25e47e98d46112422085168f4b12f423d847f0a9a171c2c846ef86a626d22a5c5ef16b912f611887e8890f08c43f4822718d509fe0de86ee846309fc422823106a22a4213fc803165e121c40d8dd504fe09bc6dc427f890e206c429883104fe11ec23e834306920d5c32c865116920bbc181833301fa1f3426a810710fd121e429883105ae08c43338b2f04fe1e94052809f100625945cf835706e6234c1828dd910b2223c43f810b0d0a1b0435f81090a4a12f4309864f090e007c6ff448790a620c410582310b7e21543d0846f0dda002464d8755057e152c2fc84870c752e7e13f834692cb214c41882d70cce09fc2df823708f6029c23e847f0cae1964328868316921a741848a71111e03f41ab84d5068621fc704859b110e185c5a984bf0b0d214e597827f04621e94052809f1b92259432b8b9f108a0db4607881b06a61a9c40185eb0be6220c1a18df70ae60f9c4294c0f973e303c4224b9f973e37bc1184b9f86a208c24b2c231173e21141a88b9f108a0af413f89650731303e59788031baa2e025cfc27f1379)) (q (ReplayFast.packedGroup 6 0x334425c80f501de28d41e4475d8a5a281423d86910cca211c3338827023a197c24f8add099e14ac28a838312f62aac3ae452d8a5a1b4450286670c820d344e688cd1069273608e865f133e06ac4e684e51893127c57584ce939b19044668874933f0fd4668452d8da2199444881db0c8212461a682e4845f04741fa899f178a17144e68a8516061294028822f045a14b41e580a90922004259ac19510291b46502847b0cce199432f8e17108e209c363c49f11d6153408e8cd1099e197434c86c70da236e46248d9a944f0af44fe441f8fa2029433387c1046e0b8419e87c308f6197c1c1841f063928160528e170f85268e56787d4925b17fc2b947fd940a11ee3328661014a197c4f587d7112e047423d89a2890f07cc406447b8cc227ac05287d70f72199444b811d08f6121c1968d97045e24b2243c6611c2e213a23dc47b0cc202943eb8665112e27ac08e865f065a25ba23dc6610cca225c05287d709de198442780a50fae199444b89eb023a197c23d89a30cc2227415e848688f711ec1ab8661014a1f5c332889713d6047432f87fd134734043f947fd8cc2213c37187fd0f4a339a23dc661014a1f5c332889713d604744b287f309de11ea4b2c32f044e0c6a23dc661109e0af423d889d090f198405287d70cca225c4f5811d090e036c0a58055144d11ee4f58661014a1f5c3328897023a312423d48eb87ce268a3fec66116b911ee37185bf0cc2213c15e80a50fae199444b89eb023a198c320847b0f4a228c3fe887b09ca122417389b501b6067c0d9814b19d2305c02a829d160a103a3fec54d0b8a259223dc5bf057a198405287d70d2e11ec43d848911d618ea23dc54d0cc2199444b87b913d6197c3fe83f5178a17141e5847b1669320634d8c809b7312e45538ae89b6b14b40544db38d3614ac36e4db187ce36be10085729b3703bc1e44d97836e06d4054495783ea255a6a1c0190efd34ee0a68153023601dc0544d3786b20ae41cc4d358022006400d877295f709cc57d4d33865e34841c5885292c3087c4b04d0d95aa2ba2035c06b02a501e603c80a89a130af460b4d01865e089c1904cf580e233d40a788710076096a4b5c96b0f85320629586d698f70d4c41c49238656089c4f689230bb531d6195831c96232b3c41c4af58c42154c2cd49f1869a213a220c6df0d222b02091c0fd1621029609186630882199c41b89f115ea029419583790dbe28c44044c6b8bfa15ca53cc6630cca224a091cccd0245259631e864105ca29e435341238cce11044f8812310721b7c34886cb8d621fdc3008d928247197c05289f108821b2c113837900ea0cac18d804f024624a41d983b10dbe0654367c81510f11b2e22080a50cbe29cc1138964888327c4052865f0cc6199433386cb0d9e212c4238827093e01d44208441109216e433388270d46197c37285f3091218d43078d2894a31a6456a46cf95ee1b2a03ac227093e13b45e283f50b92166456e84cb0b2e2c0c29586cf0aaa2dac03a80108d97294405289f1109a197c331884b0cce209c3328847044e1b2c632c8411877069440a4c378a9a1972365c691093e13b41fa85c90b32132c581852b0d96365458b4a51869a294260ac81510ed29460728a50981f0e0c1914b3b8b7a16cc43a4ae3844602a24f8c0a50cbe27ac4f0822712ca27c43308af7109d27c633088a30cc204ac571884f0362199444b89e113d62cec4f8887a981b14545d8c5131a8d2e7e253865c95631a8457440a5999a0292502c65f1561029650280a50cc21fcc33387dd0cc61fbc3f886df16fa19943f5865f06f21a4436b852b1b2a2d525bec69916f92e3e008801900361dda5aec697123e203223dc5fd08f52bd6666889e95d30f9c1f28453143f006400d83c6940b281450f80e5090e279443a4a1f8cc6287c5744af38032006c0088774943f287c24f84ed129a03f42748a33834a2bd250fc66515e5281650f84e9140a1994331865f16ba127c22081a514652df6310893e96bb30744394a058cca198c32f8a051126127c27680e5169706945264a058c8226c40e88a04943f198450f8ccd1145287e3308665112e04ac57189e113d62cec50f887a9677127c27683f50a262cea5a4c5510cb92cbe1f083c695ef0d3c567441f841231d2052c63d083e02943ef88d70fe111062a68966814b107c31f80a50882213442481db0b7617cc2b04441883e33b45c640a5883e199433180a50cbe110442588470a9a2ac624f89678d3a1972220c6630882227c1ee8ace8883198427481b10882199432f854d15ee127c4b38acf143e21e24bfc01b0ec9259e1a7897f0cb9110633386650cc60f7c220889f07ba224c24f84ed0972036c52244418cbe26d42a685c5131226c41a789670fd207b430385ff12fe2ac220fc41f08821f7c3f28b1383622052220c41f02562b642208841143f018c50f4af7836221cc15e8b1f073e0b8c67e441f8cbe107c3ef866512aa13a40d887eb093e13b426880fd15e9107e20f866315ee212c2748b1315d32ba444c4b13836213b424f865f07be317425c4af7814a107c276849f0cbe0fd44a688e501fa14ac57b86910cbe14546138b1695ef13a40d88af581ca04ba20fc6630cca224c20f8af391222ba60728486883f156c2e2854d083e2622052c12b05c20cf433087f30cc2213c0528ae910f6) (ReplayFast.packedGroup 6 0x131c2628c290a4219242c282091506121c6a14a83914221ec1f685ad111a21ac3db825b04c20acc2e68489121a353c308855b18aa11745418cac93330fb42d6886b0f6e0cbc17c812b03560d343a6839b06ae0c6c10485850c9619242a482e70982131407485211331366e24d80d1098935fe0de85849a871dbc4068d2f83ca096c16282cd015133e61a6881c99d3088c12d4ce58dd61ca410b4cc59bd6249c07680f30eed21164228233193f0cbc4874845908a327c28f84ef108d327e42287fd1096135c66280fd023a211c2798c9f1081331642287fd109608cc19784d709de211c27988410b5a0fb4534c4c10c8a19243608a690b09211642284d709de2cee47c851f1663225459d881c908b08cc19787fd1662047408a8119028613cc26b869711f211d428f8893103a1e9c43985ad03560d343a689fd05660e6c1ab86bb15422d140558845130a2012550c85b0f4e14cc0e8825b0412087c2c187770a922a82598c4f304661ff4662851f065e135c2778893103a1e9c42d88730b5a06ac1a6839b06ae0d7c35d831b0412160c2a38b310a79331626b88f89973222c4024ae395362b8c18d4c818c861ad42c14b3996722f8a119cded0465315e362834897f70c8459c831e976b0d1418e8b7d854e358a59eca87109926ce4fe874d134626ca3e6c7cd14811b1e363891e96770d3c5274b299956091a1e1c3c10786216c28f84c0940b34b429b85350d821b0c0cf84830c3a30c2119c7fd09ae0be4095823310861e4442787df109616bc27788470a3e13cc42083ed19ca281426384c10c3a191424d897d02f21c3c38c810c84671ff426b8b29104a1edc435888d0fe622840d5834d0e9a268c1cf839b05760ad427784f30de6225c43d852102f2327a0e4c1c904652ca627784d716522c4658887ea965313bc26b8b0396062c4628f88f89607207457bc7a710fa216c4e6c1ab069a1d344fe839b1346273257ac0470096131a03cc04d00f12b763028b9683930c8c0e48344959f076c6c84ac1869a1fd2119c323068a0a9c1194a9183de080c3bd4a7381da03cc3bd47fd9bda1ff252aca4f10151ff626b87fd065e295442784ef14bb211c28f8a11844e19f45084a558ffa295441281ab065e089c33e84d70642047440e851f09e6311440b4a55869a19f4113832f146b06ac4f3c9e707352846508864514ba0c82508c2270cfa279c4be4a07833214da502c1a9142127863a686470c8a0b9c5da84c30e2e315a3fec7fd09e6210427784d7109e234442349cd85762d124d4c197034e1bca4d1cd810a651d3616d8cb88e5b1d3439647fd89e61ff24bdc36117f5248e2398b288ffb0be43fe8923104a25ae411895586a2293a491c4d719da248c3db888d0fe621ec0d5853713fa0e6c0be8d2d056a0daa491ca27123f293c3f845338a660b923fec67d0d2e12ae28985150956118432e84530022006c00c83cc8f9b0e4c29b46ef8cfa33e2363c7db069e1fc2320c6e3123d14b6253812101b21b1469744c9894e04843e680d888c31a4c613441f81e203e45b540a580ea368c412407580ea29e43318667106e02943e9865f08c201d453c86630cce20dc05287d3023a278432f841f065e25e223dc32f023a13bc66883f900fa24740a780f512861dd220fc0750cc6212c03a86631c2e1fba1dcc6fb00c901d633383b9083e20d403a88390c7a1bba20fc66708f60ee405287c1083e1f74264878f0b8e153452a8d9706e62bc43fb44c98cce0ee403a87e916210ee61dc807508f6029431e865f0992089c296837906560c6c54d811d12461f5437787d08a5b13241dc852d023a19044b2452d80ea02944b58075014a268a264c3b900ea107c052865f0f761fc457b87df08c30cb46e843b988f60e0c052866509921f3a03ac66700ea197c23d8a73014a1f0420f87dd0f1e1a4423088270dbe331419b8d9707720df449483ba87730ee46da86d688c301d4333865f08f629cc20f87dd014a1f04230846f1059118627883f500fa172450e8b030852118459e852b135101d623d80750ffa14b2320c38308f518fe08e84ef19a230941e4452d88f60e0c03a8641023a107c23d86650cc6029431f89650fbe1b1c3f685b312aa1f9427284891a960d34053852d079e13bc4bd4955823a259420f895519a11b1e23d865f0d8d08be278822e8c8301d423d83830993199420f87eb044e0cbc23d865f12ca276408a87771a662afc402407588f6107c05287bb00ea1f0c36f8379065628c43de407588f60e0c052847b083e1eec1a682270cca1f3c34886410cbe127c03a8c3715b21f2459d82e70912036c26489038a261454368452d881210441f98d7f00c9132624f862115ea1b741f584c91206102220fc52d0cce107c4e68838883f281420f847b0cbe0de454886650a5a225431e86a9140a199420f852d065a281c32f8dd08d8f13bc3634a0786a62252502c0a50a5a1f544e6c353159d1b2e50381488a5b11ec20f86df0d22199c29686cb0ffb0de41968a9b088114b6296847b083e1b7c3488667014a197c3e0837916fa32046ca86d18022006c6a1452d88f6107c36f86910cca029453987cf06f20cb454d8ac0883f1b44296841f0a9a1ff4368441f89de029420f475d960a1022368c665108e289c332834d108d14b632086d10a5a21240ed875d19da0b924bdc691093e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ff44244231934608c24a7c2270cfa171c675894e9347050c09d832f115719f469083191346136c45549a3844e19f41978cf9146922ae28f813b065e284218cc2270cfa0cbc08e858f13da25944a18cf5079108c66c889df046219fc32a813b065e050c67c881d112606ac1cd839f06ae0acc455807d13460c6412d81d10dc6266c2f58dfc93470cbc61289a2915706ac2d0839b06ae0e7c2a0855b065e22ac47c874d0d76160c104831b022a296c03881391a45296e15987a7154232fa513c07d144d277e118813b0286277a513c3df0b96109a4efcd910cfe1954329832f19f2224447581ab13fa0e6c15983571536277c03b8a27022a046418c8777015207a467b4a27865e24cc57188650eed277e32a88eb0cfe0cbc4d1811506321ddc0f4825a93470cbc0a7893301de1dda2cfc04d029d08c609d832f144e277c11888210b3e2072118c14302760cbc51389a313be34841fd807d065e08c4449851f09b606ac1a6839b0a760d5c24089d9063e108c08a8b2e84630ff419785410b42296c26d8cf910fa1e9c0d5839b06ae0c744298209015616141188b4494b716842a08d91065e33e40d5839b06ae0c7410485830d7614da4efc13b065e04744d1807d13bd289e09d832f1a42050c4d18a2707f6296c6c8889094b701f419785cb12c210a421383e3127604540a880c91061289e03e832f023a277e4a1811d093e247431f41cb865e01f408e81511a42277c4388d13123a072a4d1c13b065e34840a183f90b1e268c28f88ab11f1268e1978cf9103a21cc449887d0f4e22ac2d689fd03561d34159839b11f20d5c35d8853063e02ac03b811515422d12363c5ad07da1b1a4aec2350ec91b1e7028a688b3f185c2cf8bef1339163e08e895c827737b409d43678a26296a09dc6c702761f7c408884b167a19f43c8883d02860be4095858f108e147c26d87f90c8221240ed89a31b1e05041b382e493471a5c174899106ae2a6455587cd8a2a1e82320c6970c810d9e3e6873b0c9a26446c48367123f05e4261458f8cfa047424f858f099e0e0428985308d8f1b1c07b891f0fb604ec3f786c701ea03bc3b481ab069a2e746d2491f8d8e03dc48f46c79bd6268c58189a302761fbc36387db028606ac1a6839b06ae163a4d1cdeb123f04ec0d581431346350c48f49a39c2e25aa48fc1ab123e208440e867d023a23fc62483f509ca205a48fc1ab069a0e6c1ab891f15ee163e33e811d064623fc24f858f11e9247e3d78863110a273248accbb0ac505063a689a28277289c3ef81410276211c07b8791107a0be4095881101ea03bc3bd891f150633b209dc141144e04ec2bb81430cfe04744ae83f9023a19fc2bb832117f60c7c00b800f04520e0403c8acf05c22452567c0db1022072c4268ced1489050609d82f1144e204459e8141144f2b3c07b8aed144e1b1a576cacf01ee03d4077813b0396364434b8cf90eee06ac4028aed0735072e34b867f023a127c1908d2116d6072c47a4acf82762b3c5a182f10d8d2d0e1788a27944e25aa567c143027610545678b039b221faa567c13b05e21a5c0a184151606136c43e87a710b62074402864103562b3c4484b0382760bc40a18b03082b19fc08e814f029a0304418413b865204ec408841501ea03bc3bd8b3d15071a5c5af87f89483147c261441582760ca440884151679281e6768a4e93c326e41a3491f89b6147c3a689a30e761f346c4897d140e0d9a3e6c4db0a3e19144f08bc30985105609d8329028320443ef81430aee050442384db0a3e1a5c3fc841512fa0d5c1a38a990a0e296a20ac83d1086191c322868b0d1a13041f686411092076c5a1893d05d200b422e8b4c828304740a0418788ba1d020a0c67f11fe127c1fc84cf0972140420a8531030e052a09dc329028605043e6813b01ea03bc3bc896b0356247c6a1881c923f1a5c33f849f0cba133c0e68c568f9b05043e6811d0652364440e47cd865205043ed85af0286247c4118a41103a147c26d87cd149d29062bb867f11fe127c1f583f9099e14645208357064608242c285411aa6207a48fc32902821f6c2bb81430d2e247c40e84db1505247e33f84c911fe127c32e805307f2133c25c85010a2a0f841e38557163105060a0891f01b604ec07a80ef0ed206ac1a68d910fd619fc24f8c2911ea29143f84c2983962e74191491f828215dc0a1834d1b221fac08e891f0d2e30a26c8c1ab1a87147c62ac4db0a6d30a633f84c911fe127c02983f9099e197425c83d907c214041e6855716a9206e05c853a8283050406d834d10352d7e1378aab06920e044dd481b83560e6c17585af05ce191c32582db16be27f415d82390b0a012c1e08d8116890506194881b023a045408c8141061a0c4c513804f0d2e2c0c26d88ab100a21f43d3885b155626140d58d9116d602a40e8808707c2010240dc81b144f33b4513481b82860ca440d8a8309b633e45134a8386522c0a422c537032a052a40dc6970aee19fc5418985108a0d5c1c0881b07f201e40a58195187d2a0e3c288010ff606ac47f849f1b220fe425c83df145527be15d86f2908b1a5c0e447fd8a8216842c242338a0214c20a1c84504660cbc0a18825090f03dc4f782f28287211442787fd046613bc44b88a109ae13cc43d899909ae2284279887b07da290c2d687b9065e03f408a81190286) (ReplayFast.packedGroup 6 0x17dc3a94b3d856a2eca59dc75319120d641ca8de30e15121e079820305ed0a8e19a8486837f05840df882502760a8a1c6c3df05ea384425c42a381ee203417a895b03fa144c28a876f1a8e2194497860104e60e3404e82a3145e0a1a598c0ed01e61dba4f8c9f5101927be07a891889f31db45df41bf8276058441d884f111a1edc4f789f1035637e41ad8359167606fc44b8adf0e9a2cc41cf41bf911a21ac3db849f037e139443d8c21194a23140e880db0a2612e41ec8d4712d620320dfc35906b606ac16b82e70e9a0e7c0748ca50a6e2c0c65f84f909f606fc3764b3b82c2213c09d883b13e237e41ac835b035622343db84d709de1d341cf8897166322b4581427f87320e6c53880b5052209fa4f7c161109e04ec4f887f31076223443587b7035637e41ad8359073e05044f74af7832e14ca453c6171879097e0f2822104bd1fa62a78c6a82c3058445387e915070cd457b48a78fd220444538b3c92d7180413989d3050a0b3404548a793be1fa60b08a69114e25ac09d88a71bf61fa2453c161114e29a43fa85130a2a2a0c58c4b2f903a29a619a890e846b20cc11a882c914f37ec09d8a69114e2cba534c13b069a29a424f8b2f09ca20b46108df906ae0d841af8697166203bc3cb834504f2364a598c1ab093e12e41ef8835105e20a43c6839f058214ce38586f3196614ca597c1ab069a20bc3c68b118e9a30fc1cf836106be335c581c53d01721c3c38487210dfe055c0b3816901d2116e22d808494d304ec26b84ef14d12bde49389211aba1dea564c47708ea1b0a53dc1f304bd28160f981e50f2d271e4078335124e0bc46ae80ed0f2d268e06d8ced1189234607789a28baf13642d883ed195113fe28f84d917710c662ab88f482c30c6409d88270f2220f442188d1140a21343428a7b108e147c26d8a4f152e271c5e58d890a6e14d41b285d70352058422c890b093213fa53dc84d150e204407b8793093e12e423285170a0e14143fc8bd514020d240e281fd0899281618c89df8a26145458b8a830ff124764338685157523e61a28af706911b3e2aa88f4883306ac1a8839a86330c6420c86cf0fc21e043f581ab09b6147c1ae8bcd0c8e1a2c346830511661b0c29d829b16291b3e5648419863204ec419851f114e23e218cc319083225543f84419863229ec468813b093e04ac48e841903562554411889f01ee19ec25c890908ca2e4428084cb07ea1b3a48ec95510710c6653d88d102760c643ee87db06ba127c289851516aa24744ef87ee923b127c07b84b9079e24743f6893d03a22f5248ec577093e03dc25c87810fc21f9c1ef87e507f21394502851912390c6609d8a7b11a22b2418c49df8cf6118218cc49f101e03dc25c83cf063220d42dd8bd51366074433d893d106d0c6607b831888330d744ef841894f704ec53d8dfb0fb929ee09d8b0306ba29ea581c78d105220bc4e647fd8c2e1ff257bc18b02bd2bb60798b5a95d708442d7858711ba0fac6154ad184222b42571c291052a2b3e5f2830492d307ac4b4491d899a045c48e4aa196f6019a54dc1ef178d2a0e34986011b3d234627784f309ae2a0c42388d110812a4610885a2950713bc26b8b110276135c2778ac914d129ee1a68c8a94d306ac478883292b317142a6895894bb011c02483028fd320e43f48a4e87d300e41f44a5b869e322a51ac5970b22279e0e18bc893bf08442d78d791bd2368453d49b391ea0bd429f81d10ac5266600c80110ec925063028dfc903702d440d44198b5e0d7420c491d85ea22ae10181ef0ed1163e54882f4883308444698de9117236842c282df1322011c23b861d0782148c08787170e322f6c38782bb16f51056623893c863327d43fb41439a4600fc25c413b8276050c20c858f104a0cbc42781ab069a0c6433e822713cd0c6609d884f028610642c78825069a06ac19788ab00fa10541fd839f05660c6406d80ef01ea0bac3b781d112810c6603e832f0f72053c0a98cc1022a06e4064842307c2203418c876e882b01f4118c32f0cfe04746688415128608c2455c8a110f60fe466888970b1e20941a681ab0b5a13941cd83ed0e9a27f443587b7133203f4262864d0c920b9c172858501d206f43768cbe883337b409d882502761fcc4278143083221ac3db81ab069a22ac56f89b2915706ac33e811d17be127c43d84cf09ca2baa20cc13b109e1fcc0a1841915be04ec427886b0f6e06ac1a689b288331fcc3db888d101a21ac33f811d093e133c36281ab069a0e7c1cd814105760ad41ab86f302d614c4350834b064609b46b141cb88320fe209dc1430276072c2c7c32f123a163c455491d80fa01c402680f705e6079c0fc8e0f1a4522ae07b814f05e6357402781e71a4a0f1c25c47fd8b06190c5a9458f81da04540a74319843e34ba0e5c1cb063221345038810863304ec19781431156072c18c8b3b09b62cc218cc13b065e050c33f811d082a163c4a183f900fa08c648e80f50791072e09d832f028608c43c981cb0632211c26d8a5c839704ec19781431096072c423851f09b61b1c42089df0caa308451a807d065e24743bd87fd1265277e197851f09b61b1c42089df146b03f4508ce130985277e03e832f1286053c48e89a381ea1dea3fec3571339072e425832f028619fc2c783f9065e19fc08e8143064208242c783eb0396)) (q (ReplayFast.packedGroup 6 0xf225a1c3df18e215ca508cb430ff119ae3358a109c9f186410785869c9b0184725c2bf0489327602f8c9c9c9303945c94b438c022d0a624c1870ac520ae178882b05dd16c62d88c489c8f08446f485a506120a7464c4e4586ae29c2721c0d5068d2ac634f8ab09c830afc15b890a8be31a1c2f84e3f8d3e197257bc35d0cc21f2c3e2877d069a2bda71ec51f098d38e671c86b31c7a135c454867b093e0fd44a688e5032208ca71ece3d12aa1f5271ec9030aa606ac29b851f0f9e19ec71dc49f11e938e623787c896230d340d58b109c1319e47044dc78c22371a71bcc8d07320e6c0cb8ba09c6b09e41a24e318be631ba717c6070bfe00626c2c62f138920ae717881103a220ac6364c6f9b0a1a9a415cc6f0ff238bc408803b03ca1dec06a8ced0d2e0d242898515105531be3c98e3118de144c28a8b170ff23014719c0d51aa931be7198e2f18de2042719ce2f19da2042718ce2f007607441038cf3038a036c4088e3110c223e2718c2eb0d2e33b2717c03b01e21dec0f587f89c5b1a7c47c4e2b8986130408589229c53185c2d5821111b9389e35e86c3052630c267cc0f105e9283e10f8cf88ec706c42748351149e23bc1498b75191a1aac3548c610a7a2da422c86450d0e05f405c890b0e1e0dac1e08763141d385670a8b808b3f013c2cf4e25840607bc1e54d5b864e356a711c183024d309e34c8c269c43070c18e417b82f6216270fcd970275387633283ed0b5a161270dc325063938660ed8246953f05bc54f4e1591fa2f32709c4a116c12b7e2ff8ade9c2307d43f44e0f89da0fe26a7c3c1077e21446a78862996b077c65a43898cf2088c1c483229a4b07c46928013001600543b3447d8c8611f24a3c947101932563398c949c1b0b7c16e88bc9c130e0c18e4e07979a0bba702c345152a2fca701c5a70b0537fe19e831e9bf7123c29e49598b4e16fc2de85b30fde1f943f689590fb12a9e36a8aa71bef365435885dd16c137c62f282ab0c4d2d86229801916c137be6bd82f69bcb21f46f249118a1a24426eac2f11baa0bd26f3c6790ea226544884de590b61e9c485426984d2382a6f1c5430ac5087610e81ce9aab1a7c6aa4de183a224f26ecc3511bb1377e1a887d49bbb20841fa881c800b001410c4ddb81e60bc26ecc34d1045375e009800b0efd24560ed891489bb13744784dd583e20cea5e9c3df0b9607e42b88bd30ca6195c2a8841e983f147c60f4dd18c0208126e4c6a10cb9371e2a385808b5316a42d587e4992b041c64a4dc58412340a6dec8fd1af735ec4054dbb91fa03e400e4c95992a284a6dcc3d3081936d61ef85cb13df25144f78bd29b6700fc1e34da58d42006a035c0f500d5368e03e80711a45367e07c80f10efd35e602580490b0935b633e82270645358e1df83c510be16cc2b14d5d8bce07342ac4d4583e20bd25b0c01100362daa567c16d16c2191c18341778c360834567417382ee05cc4c883069a67274c01a896a996709bc47c42e38b8e32ca13fc2e304fd18361a6860c95d719c45754d018cfa34022d2c6710b49348633c8d32943b172450e4add83da2b72581c293160530963328c248baf19bc2eb47fd8cd21ff24b5c44712d5229e33488a68a870f142a14c378cfa30da31fc49f0c7d01fe690807e9a5f19bc6a2403183f600c2640c32905dd2b4631e8c808b4b16945684a918ce62a4267cc0151a5d28762788a1c88f719fc23d4ad38cd22b4a512c0751449248e0258922984313cc61045a38cde168a67bc3351ab9259e33c896694c7171c5314cf5836e35b23abc5510ead216603a885894e301d45384b9d8cfe2e72607c6771b6525e633c8c0e88cf19e44bc43e988ce0fa2153c2a71c1132ce2a68956995301dc12d4c8b85b60b9a63fc04500921e0415e8c3f8b7e091261ec1a3187d2fc65ed830695ef2fc41cd88c5187a3292535c5c714d5273e33f89ce835b181c2ff8b188337066c0d6460d87320e6c16082b915ed085e3958216840b18342f0834911f2003400b80d5040931ae3018b0c92ff0064008897e98af07f417a4c4980c6091261ec16d04fd30ae03b815298531a1435f4c258b360fac2624bfb8d2e23d447c850f06912fbe32985e897cb1dcc4a9880697bf0f041e285809527114434f8a92915707e445549ff8cfa27fa5e6cbcd03e2079c0fb8766979b1f640fe81eb0ed106b60d6870a978f20e419387f08223011c0884b9d894e048426745f18be21a925afc20d19312d6e19382f0969b079c0fb877e899319fc2644b438c122c5a59eccab02652cee300827305092b7e2a7856e93e31bac37c80688f4b02c40128c7e837f1a3428e86c082c30aec59e413b82c2213c0df88a30f4a20941a880f7027620ec4f8889d111a21ac3db8bfd19b21aa435586890bf2322415187f3190e2cf23d2c161109e04ec41d81bf11461e945a6889d1686223443587b71676135c56f84e510f637e424f8c2106ae2034446886b0f6e329435486ab19b2077c0eb86830d12078455580cf0edd2cee16b82e717fa329435486ab19b209fc34485f916752d365a187f3169a1ee426b8adf09ca127c43d88eb0b960f7c48c84b90ae203bc0f4876e969b223443587b7148a2ff465286a90d1209fc1ac81ab0e9a2c0c1cf427f80562164068827e9687223443587b7190e296c5fe83590d521aac38586870d12) (ReplayFast.packedGroup 6 0x22624a8c2cb066e1ec4145828508d6145c13689510a0e365c4de8af10f3632a440146ad91b613e604188211a921454732861f0fa61a5c4048e0f0106180413984f917de30e400b86ac9873114447c46ad8d5a09cc3008451001a24bc6d583a50bd230e459d4bef84e6180419b82cb16760a1c01b81e5145e1dd40db807701de052406b8d548d5b0dcc54a89008c570dcc54a461f8c3e39a43158e63010620841738e0d05ae227c41b86ad137a05540d281668c57398c7328e6f09d21b7c45086ad1cd21abc43187af0a2a144c57981a519ae17544048815025e14f429b84dd04e621dc07e8bc30a32224c58a849f09da0a34267862b17dd39be0418d49104113e628a84f89ccb020c73288209cdb0db41a24e6b891e0afc31d4e6981060394410461f9096020c41080e509d2187a732c34d1095398e706889f10121a5c3588d950c02383a706c083199a2082185c5f30615374658289d09b5301dc690430b8ab6020c41087ef061631ba6b2c5f3147504fe6cb813f1269289e2798a2684b309642b64c8580fa0cdc1324ab586ae2bc254ec21914e129662788a5893df0eec1da82cf10051dc62798db48c3f020c410834d034a221443187af073e30f43d282e705520ae46b282d706d5152e19b8e5489f31a5435844f787be13cc4f7419785ce0b6417581b1025e04d41cd839f02f202c40128a9c8107065c44f86970106212c289851515e606ac404827311f20d1467c835703e22c243f7446d81e60bd20cbc0831096065c0f3c837110a218c3d7816586a23212041cdd103ce152c1d18083113e29d428a8af28107020c40440898d121a92041c54b03ce1a8c37083330fa613a46e883ab0746020c27b868915e61a942f585f3113207fc142828b1be211b463086530cae2ad2041c77103ce0cc43f785bf032e20dc333888510c61ebc044820d056e2dec041863b0c6e121414e8e0d0609020e2a581e70d461b840cb883706621fbc19987d30b7e21b40aa82b7041a09040e883ab0bd617cc1458899010627d40d280db02c902263b8854b03ce1a8c37086b306661f4c27483310fde16fc0cb8837110a218c3d784f9033a040c044812f0902036c30f89f51b5113e658a861f0bee1d4c72084f88ee31a1c2f786a4811337440f3854b075a0eac1d183330fa613a40cb88370f6205ac5d780550d3a0d144368aab04da02a40668089010e215c579461f8c6a18ec30f82bf0ee21bd40ce853c82ef0d8c0bb4dd183ce111c2a583a312a239941a2454b83ce0ccc3e984e9032e20dc43187af1ba2227c73181a518c214f428c8e691cd6228428e854a9cd724941b985e50db139a657984f71cd222841b98a749cd31f4c27481a50a7a318443187af0a972a5c29184590a95399613988089cc711540cb883703ce0ccc3e984e91ba2227c43187af034a318429e8e6311422a5c66b85230a971a14247854a9cc7146449283731be21b626e8c1e70d2e1ac46ca83311cc6156c2898dd115e5398e44c85fd1c1f144c5794cf787e2248c3a4820d19252ce61488b048d2b1a543498af2899319dc36a41e7899223f43ba80f91671065e0cb832506da079c32882ef16e60c7c710803b01a61dd20f3c19706da1ec44de834519ee079c111832505de2dcc6e181f701aa22ea0f3ccf7032e26f41b683250636342c08a81e7190133de0cb836d068a0c945be831b05de2dcc06981c500761dd2296c3bb076a0ddc49444c992a620220cbc84b032e1acc330813b0fa61324733889e8993212c0cb86b30cc204ec3e981b119ee03c426484dd112513262968e0f099133de4048e6305ea1a5c07c851319661dd20cbc19711412ce673282f6832f19e44258cf70fde39a4735889f032e399c10181ef0fa62ce43ba4e6b909639a433c880903fe398c25188f51aba258a734c6790f620bbc19487d31cce227c34882f51012107c13789629ccf1d8c20c4cf79b86202259cc329002e045459c831e83cf33dc0f387749ccb398c4044e618fde0af46b3882088f70cbc10f8ca91a41069e42582bd0fde202416082b9110a218c3d887af069a13bc23d883717fa14cc462889901b639841fc81a69cc707f40f587749a930d4c44f4a4781ca0d4c46249518d421a7c57942538c960b9a0e7cab105660f9c3d881f5058a0b340548a4712a21f4c43287750aa209bc0e7825315be35245744a4783ea2cdc67c824f0eea154452349519096068c4a8882087bb269c5cb41a789de19dc24f8e591a1a12e20cbc351191a39940d3819707ba226466c888510c61ebc15a8d8312150f7673281a30fa622640d3819707ba03dc1a88c8d0732336444288630f5e1aac2fc890b06b2398a732c3511369398e6f5883687bb1a8c1c7882106160f745294e6183ea36d23d2c1a301ca30f4173839f06c20d7c16c82eb0f4a04d272fc1b109b916d62f985b50abd175e0d7805d0a7a02e4123405b8b86199410883ed0bae387452185870a42192c2a485471b420c2414e810900b5309e33a8c269cbb127c6a94e5b81be322a118c07d09de08c272cc075094a132c295813a9caf0adc15f870e894f129c08b84d080b7288c485870b09061bac02d840e9cab0eec1d981b71005394e01480d10dd93946184830502f2043a642cd370a4e2e841ad8e36974331a4646852712162e846424a1f87c20f6450f4c719b6a172c51389af03d2))) (q (q (ReplayFast.packedGroup 6 0x1ec41f886750e921d2c388805284b3073c3cc87a316bd066e00a800b0026073c333830b1bae041c11984bb09ea114c261851b0a42146445b8259082e1dbc1fe879900860d5c0cd87b107e219d43a4874b0dba1c4430780530f0635ac02b8cf680a70ff402980510f321e8c2e48c030b2e1eb429f85b316ae1d8c2af863508ae0f520cdc0150016004c0e786670616375c0838233097613d422984c30a42105c3cc87a30086169c24d87ad1c8e15043c187630afa0c2446e82dd05be2f6c14e8af90eea066c2bf457d87fa1e8c14c859e893700546eb81cf0cce0c2c0838233097613d420b8453116e169c26185210a3209641fe87a309360a642be82110f061d8c2cfc8df0af306bc2bf449b87be0d5c00a800b00261dbc0e786670f321e8c18488dd05ae0b7416f860f053a1e2c36e86d90eea32644558ac3071e1abc3724453839e199c185841707fa041c326849b14260c2422985210af206bc099857f816614f22bcc299039e0c2c3cc87a300861c2437b8579025e04cc0118c9b00d115e63d182990086167a229c1cf0cce0c2c3268a13020e0c2414c84990936192400a800b0026105c3b783fd098e114c2bc821104261e0c2bf861f15f21d8c098813301ce00ac016872e8ec7073c1858023004a009c09788c10e5f158c0d8878b0f5a30043c9461f8f32010c5bf8a9f004627c22bfc1af1679114e14c83fd0616014c02887990f461ec41f886750e9e1d2c39784530f06086460181bd0f5a16cc5ab856088a71d2c3a78299039e1e643d180431ad6082c379800900ae2a7a20bc3fd039e041c28f8c1f1c7a130c1b183650c9a19141848bcb0afe183c3d889231ad235ac2e4878284b3073c08380510cae1944341869d0f722f2c28f8e3d0c1e130c20b864d006615fc18442338466096434f86a117d2114a119c30b002a08cc6eb8053009e187c3d484cd0a32318230fc0db1726073a2cfc1b114f909660508053009e09640e78667061600541198dd70f321e8c02181070c3e06c4459812f026614f401180b30b3e0c0c5f8839d05221c2a2cfc3570ec61ed4289859e8c3f187c3c947758f321e8c0218a7d06d206bc39d812f0266008c376477181ce2fd238fc1af0a79187e00a82331bae187c3dc86ad834a137230fc0a100260dcc4f0459f8142004c0af8d0e8753040c0ce812e8467028404c804d009e08cc07b859f02960ccc0dc423384661ea43c583a90f72147c185804d009e2a1c3da84f901b6211227cc1cf002a002c00988c103a21d9c26ac5130132002c28a8a2f13a6114a1d4c1cf0f160b5c00a800b00260ea4173834d06a61e4c3da869d0ece145428986df09a90ea63c5804d009e036c2cf814b0752028404c80150016004c1a981b90f6a1a743b38515075a144c26acd5108a50ea6026804f01b6052c0ca859f039e0c2c3c582d704661ea400a800b0026028404c879900860b940e881b90e9a22b419b83a90f0629b40a087ad0ece1c7c4f987b50a6e1aac29081570bd61352119c0a100a6013c119430b8142014c02784d709b609663d4823391fe133433b8232839f1e3c0e78013014209643da86971372144c28a8b611aaa1e1a12cc04f00a225e43dc80150026002c191836d0ef60c843cc87a3008609645f1832f0f1627343c14259809e014400a801300160c8c1b6877b06ae0d4418541cf8f1e013c02889790cfe073c1b68258861700544658dd684b31ee400a801300161dec6c887a8839f028400989b91291069e1a687a480db01b453d4113866e39541da82d11005020e00b8911068d020603e811d14b224d46cb4033810620840d387ef0066385c4254033810620840d387ef09f2221443187af0066227c3558c690d5217dc34481410ea900ce0e788990106208427c830b106e0b5c172880903a218144a0808107560e94019408196760a2c2358e0e8067073c44c84f9010620840d3830b106e0b5c40489f31142181417281d1118a036c30f87d30f621a5c4a08aab04b20ec444782cf022605340a486ad112613c42e88081006615d2356c4ff09e621da089c11312da1dd2185c61f0fa60c2c404469589b62902185c7b103cd096630283af036e0a2c4b68a2e83cf1a5c44189851b2d073e0418821034e1fbc27c861f0fa61ec41858a6d113e20dc4048697130a073c6cb8882839f020c0d38e611095069e0f38899039e227c28a869504b2212c0d58083104201d430f87d3027613e444288630f5e18340538d670526069c29988930a42315212cc1cf113e144c28a8af30c3e1f4c5f7880883cf073c44f85130a2a2bcc2fe89a510ee12242a784f90c3e1f4c52f881509ca06540d5884b066e079c02a8411079e09643f441e78a26145457980831042079c3f481d103d207ec1758ca50eea036c530883683cf12c425b8152839f2024351861f0fa61ec4356884b12a2073c23489090356182c3b88c14839f1ab44258afd039e187c3e9832f03cd2bf6041882100ea187c3e986ad0276212c6d4807d106e21dc27c888510c61ebc40a86a90366067c34486871a6e324435541cf8d5a254442584f9110a218c3d78ca9039e16742e588770912139440a86a91a5a067c3558c690d1217dc57e890b0c720a741cc41cf84ca073c2ba4ca989f2333c44c49518106208427c8ca88d5b020c41086a309f2187c3e986ad12a232a60e881f51c62) (ReplayFast.packedGroup 6 0x24f24dfc0f713e920861ef84f3104110064df8401164d294e0ed834f14a52b5e0ed8cc688fb17cc23e86a4959b03e462b4a858be6076c6374a8186662bb253dc2cd058a02a24eec8a10446277449a4a798b260fd46204a6b865e299a021c2d700ea32941738043060d299e08a846694c709cc2ff828894c30d44665408386e6020c49287af0db9297e0db8c2a909706dc425461f836e187a452c3df00fa229451381e903f605b443b849f01de12e2520c551079928de19b8a36947b06e432e4a358a26253250fc357161111b60fe846c943b0fd42534a0d85720d641ce4a0b89da17124ffc8df1a4d27ce2fe89a4906f215441b48bb89e622ea4f8c3630c3628f45384131826a04c40d08a1893df15544f0c58b0cb9272e118805319a1271633c8d289363200c1a349ad81fa21624cfc337074a22644b9c1190635259630b85a707da317c3dc49518b1634e213fc32f0f1d010e021827e85430ed41508183018e02a24a7c21105ae01d41848a7702f227146e58293016237ca45bc931116e06d443f421d84ea087236dc2d10db5253600b8cb29277162c1914937893e164c32e452d81b62312005c00b0a59044e00581128103002c04041e78016079a09fc00b027d24c600589ee8a97002c2a544f7801613da496c00b1c3d24a60058e249233002c50f48df801636ca45dc00b18e122de0058e549157002c5e948a5801636d21c6c00b0719110600584409143002c6cb489f801634ea20fc00b083d226600589289127002c4b9488f8016301230fc00b0c3d22160058b6a9107002c49848578016215a43fc00b111d0f1e00583c6879b002c1e6444d8016113243bc00b1275113e005844e8797002c1e544438016110a438c00b15ad218e005888290ab002c43f4853801621c21c5c00b0715212e0058854906f002c429449580161252401c00b1005208600589188153002c0544809801622ea3f7c3ef16ed1f4e11085528f6b011c5b146b989da132a224c38f03361dfc33086b30275066e35c844902561fbc35c844903351ae60958ae08337002c0cd801d0ede0f2c1e687590e7e0ef41e389670f2e1ed43bc834f148a329472d86a90d56039c0e886870d1217ac2b9877314da1ae23dac00b079a0f2c4b3812b071e37543b3419b82562b84224838f0fa61dbc005812b071e0f2c1e6876711ea259c33b87971baa066c3bb4449871e1ed43e9800b02560e3c1e583cd079206c429b84dd0a321ddc3b388f50cfe375406d84b308911fbe005877f01b61dbc1e583cd0d3a03ec0d1841f12ce19dc3cb877715ce282a3e9c00b0ef21dec072812b15c20f2c1e687590e7e0ef41a687a50ede259c46287968f730fb42d686171a5e03f453388a68f6b255400e45778f5e0d12152c57705491ec62bb8d5c8f5f15dc6f8403394d600ca3d6ce3900651ea661380328f4715dc59f479f8aee353a3cdcd6d00651e6669880328f273094019478f93fe00ca3c5cd4100650b8e171803284bf097c01946cf8d9e00ca0e5c57703951e1e2bb8bb4895712ac0194783929e00ca0e4c57703911dd651a80328ec7267c01946ef8dde00ca230c461006508be11780328e5f15dc53c472d95f600ca384c96500651bde61b80328d03298c019467d943a00ca33dcd01006519d62bb8b7c8c4f2a1401945db8bb600ca312cd77006516662cc80328c4733ac0194621959a00ca30fc937006517465e280328b9f2a0401945cd966600ca2e4c9b10065171e4d680328b8b2534019422b845600ca112c225006508861108032845b08b401943f587ea00ca2cfc6250065166e31080328b2f188c01945558aaa00ca113c2270065165633a80328b2719ec01945918b8e00ca2c6c5c90065162e33e80328b131714019457d8aee1e6a2bcc5770c4d15662cd80328aa71654019454d8b2600ca27cc597006513562c88032893715dc45243fb8b1600ca1fcc58900650c2e2c68032846715dc2ac41cf8aa600ca0dcc54d006505b62bb83fa814315dc2e740998aee1732029c57707f101462bb85d0809f15dc340404d86e61a74264404382da0e6a00ac6d90cea37c2009c2410162090a005c1cf009a1e2c16b801305ca074400587b509aa1e1a009c00b0f6a0c2c026878b0466014c279879f09f21224664400b809a1e2c1a981cf009a1e2c16b82e503a2013c119805309de1ea4279879f002a002c00980510d52190c3b3804303a606f40eb87831c3a1eb419b82cb13961ec2021c1cf05ae0b94173802b191a1d3435486870f321e8c02185271179013e02980150026002c3bd804d0f1608cc27787a90616073c45987a3008606ac6fc834d1ace22b43a68b02809b014c0508099009a013c07b849b0af20cd40dc81488af3073c333849b002a002c009830b0ef6014c09d823309de1ea4279879f01421e643d180430f06016c3d886750d3a12ac4dc87b5068e0d5c20c449b9bea014a12cc33305e1014e12c80151bae014c3d4823309da28343cf445380c62c7c4df8b390485105e0ff854f1259096600a81a51bad014e0e780151bae014c0cdc0db1725014e00a81cf0616375c0838053034a04ca029c0150016004c0e786670616375c0838233097613d422984c30a36148445b84170ede0ff40cd8a130606192c16e82df04b21e0c029849b0b4e1d8c2bc8af889370fc4396821880a70ff40e7829b042a)) (q (ReplayFast.packedGroup 6 0x1a5c60682731aa2156c06a8ac9160f0e941a240d5960e303434b8d510a26145401b8a2f013635544dc80d519e624bc1d182f0960f1a5c60682731cda20ec15182cb104a2cec56481d103e607943b78a2f1c6623046aa80e501ae33d43eb4b03868a0d241b889b8832f1a5c0cb86b095fb08342dd82b704812bee4908aed12a61dba20bcc0d082e12dc4fa4af991fa1dba57bc05d1c952b866b288a2959f33344518acf15c220343008c0c95c333346fe88a2959f333445181a50dc6303440a887b09da225c724883b101a0db454c4ac984e60a1c14185eb0c0217fc0e888a3113a2b2441282a308fa1fca564c35318dd29fe4508a7d999a1f5a52cc5cb1289251e20f82f48547251c42782a31a8a2032151c2a30fae03c407c819b14b2399c4514a59981a144c13c8e2c928f0cc44a3483194b2047404e883094bf02740544a1b805e00b417545b58be631442da478397fa321c28482b506b20e6233dc67b022a1e0a50cc5ad183127b6401834492cb137c4b249e7962a14f2305c561133614fc4f04445888a114430548938b260fd428140158d3a1b5c00a834490a7214c6af8892939b02f412d49a98b26127c56443d587aa1d163a2850a93272f64034471181ee256a138c2710c020a1222dc71107a90086010845a8277183c26a4091812204ea021c091008504c60488130929f02444a741a78122069a0b2c09102c9016e048805a9217024472b48bd81222d5a446c0911c8122260488e26910302445d0486f8122297a421c091117920de0488de28c1b02443064533812214ca417c0911861206604889cc8a8702442a1473d81221cf23e5c09113511eb60488c988e6702443994761812230ca3afc09119351d6e0488c888eab02445f04753812229f2082c09102091c4e04887128e1f02445cd470b81222d1237ac091170d1bce048890a887f024421f46e981221ba2378c0910de11ae604887528c7b02443ad462181221bd2294c0910e1d1446048870a812f024404b450f81222c1a285c0910ea9142604886f288ef024458e41e18122078223ac09114fd11ce0488a1a88e3024450c436b81220daa224c78b044e27b41fb44378b7a1f9221ac651106d0b4e05182d2885b07bc078844285ff2c5c00c801b00221122117c64b05fe3872088c5090a15025628785110cb9024e29480910ec21d7c3a5875307de371a048c111111210dc21a842d012a024c048822f0cbe18f433086630cca199c4468de5105e127c570886f09da0fd42e886b91222238c4368842845f08bc5678880845f0444444847508ee08bc695888c845f11c440c8ae110de0f7c3d685c90b1206e421b8435085a02540498091174e136c2748de50f962b94310867d045e279a238c471174e10dc21a842d012a024c04884d709b613a46f289930f9511c62398471079e0f7c43784e508120f7c57b4acf8222222423b8471159d2bde2de886e95cf16240dc8988959f17cc5734ac987ea1ae20fbc1f701f228b2088c47508e2306c0888842956b246425c411188ea11c429a8111103213a46fa87ca94bf0d4471b46c78cd21b1a4b2c66912c928763398e2a93bf0e0c6f349dd82de2b3a465c66f119505de3368176925b012467241738cda05ca452c33713b921f627988a4900319bc65347e78b56393a2e0c5c11c99139e2738c9c8eb30c9470a472d866e297a36dc4f11439173e0db86da81030cb4040400b8656002a04ec09d12590446570886f0f5a044444081b90b122bcc2e741118e5a210c08887e708ee11c415e8d6e8e5b0444570886f0f5a11dc238807505c20e3c3ac85891102277c6b782b30a2a144c400872d1aa22e9c5b384db159221f459d827306ae164c1fa849f19e60d0c48886b88eb31eb43ac81cf15692bce2fe8988956b0444570886f0f5a2e9c27484db0f9621f42c9876315ca188424f86cf17911d6628a875893bf11d423b86830d221af444645cf95c221bc3d685cf0eb3144c39645cf8c06173a088c7ad02220b8c400472d80360064008875882232b84437811109e62bca088cae110de2ad442189df0f961eb4088859510021cb45d384db10fa0fd433e8e5912312ad64408ae110de1eb455a8af38f9613a45d34ab5871e16342d98b6f0566152c51b880116ce089456488a115692b9e2d9863495cb164c1fa84f8806707d401944c7820e131a3d6c7ad10de2b862728ba68f5b2b8444687ad0a82220429f847708e611c403a83df0b4e161c31a85eb1a7a15cc3f38211100220bc10081ed0eb2128c4b34ae18f5a190c23a847700ea1af23d6c0750b4e1eb24efc4e916d9232e26f8ca68f5b11cc23b8580869f0d3c1cf86ab0c6614f2396c6010e591e9629e85370172320a241c4830a79065e6ca860117610446570811113be213209dce5b09d201d451980e5034a0b9c09a82eb118a191c16c802502761ed428f897d1956362439e413b96fe341a088c13b036213a45ba8b69022221ac1a680e5032d04461a6813b09d206c403a8b6912f6232c1cf8e5b05260d743d283c31466039425d8135016204423d2c13b09d206c45ba8b690f4904ee03a813b0efa1f2c3eb8b1100ea04ec57087d50fae135c4548ad9093e0d343d683df0972240c06d85fd0a9e2d0a3d6c8a9093e1eb457b8ae51bf219fc34b835711ea1ec41a24ae18d4633b403a813b199a293c3eb44018802) (ReplayFast.packedGroup 6 0x56405480d90702195418f42498cc601dc08a832f14d6027407781488083198c020832f0492299c43d424981de045448b832f0d6623ec04e815982b225dc054413d81e6356a043c2c519d102063d78750808304f443d8da9010204f443d832f0492087c3b28d2101ea09341f38041010e1ffa126c0991a3a1ffa124c13d10f60cbc704413d8b4e198c19786b30c2e272c439813d0eca01c407a8249013a093403f8653126a096c13082b3013218dc1f38a14849b082445242498292054c07e84d7062d04f644587fe811b0474233408192ba24d43b2403f80e2346a005c00b007e0954197824d027a094201fc03f0492002c47b832f13960204046803b03e6124c07e81191132098c1048805062a1ffa124c00b065e070c4b8889906ee25ca046c08115fa23dc4e5800b089e1ddc04682d104920a9421a899f127e2352046c081065e098c1048afd11ee272c3bb8765065e0c5407e849317562c42040c8f7139605b457e892b11420cbc27989a1198621dc44c8970807f23dc0058257165202040b6803f09e602342118b3306da06dc57c408d865e334c005825711be106c1ec81c503ca02340db843510aa0d12046c32f011a173c335403f82da00fc01d84f30e5a108c599c46308f12ca647b800b15fa2ca4599809903ea1d9a599c00b11ee07a404c4b2991ee002c0fd809895fb0454077849292bb07943ff493583e61ffa249c32f126a22840a44443889a110c28b424d80160cbc126807710aa0c6a09fc0ef01ea1dda005c13f0926002a46ac95d0edd229628f87fc8927248c452431589be0fb42d686631775094603b866a827f04fc249822311420cbc18a815100ee0944335c85507610c56249822311420cbc08c831511320ec2249c32f133e096c03b885515f90c5e28f866a827f04fc47b832f09e60c5c44c82d1133e0464690821f04a2052407a8b10862f13cc09f832f076221541bc80770dc2096c10f8315062e052434b849301de2212249c03511aa118c2494b1180a633445884b1d912e340c4484b1181de1ddc3b289650edd2c2e280852e960f03d400e4afd914a0ec257cc32f076119ee0be8536846301f41188a2702da19ea57ac4a3079528261f58a0889230b5c2484ae1869a28a235bc209144908862aa822115c917665858ae50c4e052e10480fd144901ce07a8073029515ee2bd83f117961d2434586b88af71adc327857b0bb20fc4567c74b0a152b266fa87d4954b08dc53ec8fd1c0d248e16488a0860b0c1426d851f0cce0d941b18a7d12452a2648987c306621eea542c8c11b1e0b9253fc51f09b614d250ec1b90add248e40d851f15ea12ec1e184ff124628745218c110817184c205481b8a6a02dc29b46498a3e136c40d8b2885fb193417e84c28af7147c32484c10c8615ec5e54a7d860a147c26d866b0b4e0c043fe497d8f7e1f6c40b8a27103d22c603e84f302a512f602a84bc860b147c26d84bb0cce29741e188b112fa1b0c4c8810b0d1a1a2c182829b0815206e28f881a93830d7402149b181e203e4221495185762f3a498c2b918b5242666a830891ef0cac113895081cf076407388c08fdf041c081850908e21d2c3f745d797b62fc418280ff04161baa140c9b102b202a20a3c6ed0a86075416e8a8881ab03544518147050220ec1b68a9914ea351c23285d7104a23dc48489311382035c0698115068e1f5c567885c938335f453e4931850220ec2eb882501aa228c3288985199a29fc43187d692131dbc13781c3129a19444e048f78bae20940a380d51146080453145d7850220ec0a38325159a07ac57c428181aa242414043418ebe090a140c14703a2035445183410a0a0a046a3845508ca175a1a0c14701aa228c1a08d470502051c232845503a2035445185d78bae2094429c3531949175e0e8886b0f6e0a8c0ff81eb0fe622743b780cf094603c466e84b90fae135c0d285bb17ce2bf42eb85f118c2320c44b84ed10f6018c1d0c243175e1d7a1a0c14703a203544518507069229d41408341104a0a8c0ff87f308fa22721a0c1c512621dba140c1fd104a08040f98353113a29b43f94147828e0a0441d4147874209cc06a88a3068220941a98147137a195c2828d4708d2214a140c3a104e609bc1a08825028e035445182810ede23dc2348d47126229d247bc3a104de0a043b7827301aa228c1a0882506a6051c47b834712630d5c66687d701de26b448b48f78cae14146a3885388ca11ac2b9828b113a0b2c54287f285030e841a08825028e03544518853126226c432b8353050223da498c2cf010e0a2a429c341104a035442948f785160b2c3f98a8511ee2272429c8a30bd628ea140c281007215cc53143a1828e0d0c40182cf154a21846aa8d468683051c5668cf905de35543b7826f10c20d0c6a383a11549051e2838147159a33e43b789b904de026c7168a2f1a8e11a414441478a0e035445188251592351c234846508d60a24145826f068221fc42981590ede1b84666893115c21f5c44e80f5144201040a384b8959303544518825107e298e6b2889c907f09cc2ff854f14c60a142b982cf107d035634b8c0d04e6354406a8b0716750cfe56787d681ab303434b8d5104e639b441d86010a2614540e880d5113a07fc447854f104a24bc71985e9118235541d3880306e20e8c67880e5067e02f40a487d681ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f419787f902ba0be43c285a105a220346e28d030c2e061c0e881d704b60acc1cf83991ade02dc1af82170e15061e1728cb718fa0b6416d8a1b030d0b463ec8081097605b40e287ff00fa0cbc33c8a67070634844ec806b0ecd0a7e0ae825185c22b043fc41c58ff205741708ac102ba01d43ec808109be16e419782f90ff61e1414f864b0c9a0b6416d8d4b0dda09442c58227038a0c8470481d101fa203463e84c30a4a22f2128c5a304a2286214fc15d00ea1f6404084df05f21fec17382e5005607440eb81c50a82168c1f68a191b3609420e2c7d9065e1fe42c5822704fe01fc1ab80771b4e096a0aec3170d2e07143ff87f50ff2057424f880509be0a7c3ec8ded0f7a0c443de87d90ff2068c45f89e2853f127c2518655064e349417980f7120e107a0aec7f90fea0714189880d02ba19fc4028ded1cbe1ef20aec7f5062a1fd432e87f9038a1ffc168838b0702154456a830f1536057414f438b89d6036c20f81c70346278c6df87d887031fd41c081c705e90e063d887f5046611447168b5b118e0bd2189c313062b37b43de43138ffe0c5433c865d025613d4189800f0aa2302c69187d901b62792189c679083e12e428985151a1a2c340a18312862b1ffc168805319a21ef40d184eb0cf20c5406d841f19c604bc3ec80fd064e250a18ac2f506222d6c3ec431183a2301a186c3cf136507163fc83150f7a071433c867f101a397c402429f8a2a2c320e2c317053e0c340e281c7002e2fea186c7f50ff20c5418b83770fb21ef4186869717121fe43718c130d6236541ab8513152a2c32186c7d90d22068c584835712c6343c52489950ea2277c0c6852f01ae13b418885d0853f1fd418b829f061a0c3e34b8946861b1fe43fa83150f7a0c5c1c0829f061a13b440284e9034619e4478880c861b13a40d1830f0a2a144c58685370a320c4c40684dd100a19fc5ce8aef099e0c3468743138d2619e44a3430f8caa19644a3429f862a1ef427487f9062a1ef43fa831703460ddc3ec829f093e19fc58483570d2e1b3c47a83450aa21ec214fc1bb0ff20c543fa83170702201414f830f0d9e12bc17a430f862e1fd43fc831506ee0c3c40687bd0d22068c17a80db025e03f4188c38303910c3e3ec85af0f7a1fe40d187f50ff60c3c1888313020a22fc097431383462f9a188c61d041e0d7c68a8ad10d850c3e45f8b70853f06ec3fc87f5062a0ddc3ec87bd0ff6162c33c8313061e0c4440689db04ce0bd406d8b23053e068c5f38105025d0a7e30e820f056a0d7c14f438185de1ef427483770fb21ef40d188fd1536201c0e883fd0f0a2f9c1c081bb03860bc406d812f01fa0c84377867f127a266c402845d02021d021c0c76701f20bc2110c58d04410dfe2a88a58862f1fd418b8377864e249c12a8b5a862f1fe440583150f7a0d440d189b50fb10c566f687f485a3162c28a851308c22c32152c3f50b8a0a9447242cd839e38fa162c5ab09a50ab606f875e854b0644298427984f22c3212bc6851a2d095647e80f90ecd09262fe8c6a832704742778cd10cfe127c02984cf13d2273c41882ad032601e20c7c42b09da05b20c5c1f5139a34fa0c2c1cf0bd101ae27983e118ee01aa09ec4fd0a6d03260648c8081b30d444fe40c99bd627ec59840c795f62032062c081062a0102052c1d119a9023604084bb065e023407e80a504620fdc40b878b062a08244cb8e091049029604080a5104a147c26d8665011a03f4261864517961b041ab861704fd029669080a5011a031411380c6818b207c040808d022a12ec0b680c5102e168c10480c781b21fd2062c077065e13cc4d084290ef2087c06240a5903e02040468119022a12ec19787e3027a01f4279858d1a42031c03580a50ef1031e279807d018e032421183cf07c224f43bc81d108f504f604680990fea089c69080d9823204541978077157e283c3bc40a5941e1fd2046c081011a1c24337832f126602943bc80ef063e19e406c8077013a0522052c1ab011a0cbc03880f5029e135c4c1808111e22092046c32f08ce020404682270cde088c0528081011a089c337821f04460cbc3bc807101ea0e0452f8148811b0dfc046832f027a1de4700865f0cf2029607789170316029209ec081065e250c377865f0cf220941c080a900ee02740a884f312ca205a052c0a9013a23ea046c32f011a0cbc03880810976029407a8149030a02741bf80a8811b0e2c55f87f481030204197867f023a0c844e58226810332e412b832f14ce20140468257065e36a446f83c70102096c55f8a7b071625ca040c257044e1a741c18345068e2444040408d900a02341138257065e19e47008da91a42063c55f8a0f0eed023609e808d013213cc09e808d013201f43f184230016095c197846704aa263c458413d84ae0cbc690809b00ee04f44028a0f1a3a09243bb413d84ae348403b832f044e098c1668804811b095c33c800b108e0cbc1c18a6b1a4209fc4ec816d0eee04f440e808d04c3344c0658d1884af0cbc12b8cc51039095e005889704ae224454388950c82201212bc00b108e225c1a6885b0f4e37e44bd835f014e14ca12accb9027d0236197808d00821e9c359834d05f2348405589fd09ca06ac6fc82930cf60daa128c29b125909361c080a884930cbc08a824901de03620acce1d0b46152437340d992ee) (ReplayFast.packedGroup 6 0x1fdc16b878506ae0d741ad8359101a06ac15582e7073e1d3407482c10a2222bc380871d010a04f40ab816885571a5c26b84e509b61ffc40283df093e19dc47584b91692390c3b3427b869a019c51487f68497019c3fb88070b6608141c786670ff61e1415287f50a26145437181ab161a283440a85d50ffe092c1ce82bd0fb229a43de84e90a7a22bc29b86310f4a1464402849f0cee13b43d48a0911c9092e3c287fb00ce1fdc4038697054a1fd42898515161a17540d58a0d040a0e3c3718357068a17941258a690f7a13a429e88af0a6e123c6418519151a2012125c7850ff6019c3fb88070d2e0a9435187f513020d5c2898515161a08141c786e30fb2092c17782f501ee0cea125c1d1118e3584488859504f5081634b86b1040a11bc3ff42058bd61a5c03387f70ff61e142898249100e0a943fa8d9503562c341028a0d0baa2a542f085dd14d20d5c71687bd073a03c447e84e905ea22bc0e8824b0f4a266c2cc8804854b0d3430680a71a6e0d6c29942a181ee0cd4458429f8bca156213dc59b0db909864d6814884a71ff428c8aea84a318d414a873280bf016402f8470827717ac2b58569027618d20f0c0e103c109366fa87f48047008c0158242848f0b7c6e04239988e090a086c637021a18d210fc1d10385042e38b82bf04721444728810b0611087633385af11d1085e37a870e8387170c5bc415d89a2129429841278076034c3b341198d2e28f2057c2a10765019e05787f500ce04640ae8e1b0cfe0c9418d812711fa243c71183b082bb02bc3fa8067064a2dcc5c081c304a9049e0ae8067015e1fd41698217043a231c5b9811900ce02bc3fa832501ee095471081c30cfe049c18d421d815e1fd45c08066842f02bc3fa8067064a23f454d8b8083f723f454d415d815e0ddc3fa4121879e3782057c0af02330db403340c5893e13b415240c388ba116420840af815e2034062880b0186341440340c3815e2034062880b0d0a030c2c5867f0c2e2f2c402410d81721cca061c10d00ea203406181190c2e04841048e050b0e160c29f865d093e20141f687ff07be34f433a83448243185c0868067071e0be43fd8785063a0cac3ec81210bee01fa090c68500ea2b1a08cc80d00ce06e432e8937092e128c402811906560cb43ec87bd09c6048419180fd19f6049c3c980a30c5217941a54121894606e4104822d1c0a1d9c1f385731ae207442c4824300c61ffa08cc1b9126e201432e849700ea0c7c07e8694821b019c2df85a70fb2162c1138c74818b02bc40680c50b1619fc40285a700ce0e3c17c878509b6147c452899d0a6e206c14c816f0e7903160618067068a26f428a8513161a179c32e84a3093e2a4c402818909b6147c6be8537034a1ef2061c0c5018504163c78dc50639031632886570cb223d2061c0c30fb2202c3fd87850d421a7c586845500fd030e405865100ce01d4005832b0f7a1e3c18e85a70c2e08241a980e504a6160a057c0c30d3a19e4033837900161ef40578ccd1015030e33c806706f21fec3c287d90d3a02bc40580b786a6149c03f40af8dbe2a9a03fc353191a0504634850a80cf0574128815d00fe1fe45c485bf00ce091c0ec8ce7048a0a645ca89b50ff61e1405786ed0f9502be3a6815c80cf1fe40ae807f0ff61e1440c807f0ff22e340ae87f900fe2e242df8ce7136a02bc0b782f90f0a0dac14e86370bd60a6412081d303a22dec05b88070ff61ef406187ff00ce1be437582db05ce036c27983df17a215ca061c15d00fe1fe403a8b890b7e339c4da80af02de0be43c2836b053209040e9829d0c722dec3fd80b7101a201c20384030b0e1d343758717021a06e434e8967126e125c2628804816f01fc3fc815d05f21fec3c281db0b762e2470c8c73053e24544da82e519ce286c0b780af15960a64385836a80ff057403f82f90ff21ef405b88070186031417087fb158203940d1874d187a0b9c175812f026a2dfc1cf82d903be1ed40588104818b0b840628ac111dd03161498c3c818701fc27487bc816f01fc05b815d0ff21ef43fd878509d2069a05bc07f0f7a1f643fc880d0cf20e0c34e80b7018607ec0cd84a314a20d145f9827b055625e4051875102422c2a061c80d0d3a0e0c33c80c314a203141a28bf312f2035c1a340c58fb2203434e807f0dee19e452880b707061d9c2bb8751138a031413d8911069503160518389024e303c00885150dc9030e3ec807f101a02dc0ae80750cb6125c251849f14b21d9c40287ff11ce0fdc1f3878b0ae60fb44658519098a1d4407e83890f4502de00b855103d2087c5ee896714b208744bc849f07ee049c3c581910af21d4204ec5150a262c3203fc07f04121f6404084bb016e201c0e2816d02ba01d42d3809d101a185c3fe8587097e289c062409d8fb201fc10f8209010212ec05b8807038a05b41978a671a42119c3b380fd04c2031203fc7d9016e201c0e28081065e3824406807f0b961ffc26f87b880ff02dc40387d9065e01fc32989af013a030c08c811501521d9c0f4821c818725dc126831a813b1f6419780b7100e01fc32989af1c12057403a8077013a258447d876680ff0cbc700807f00ee030c4b081fb0ecd0716197858b0b22089c700807f0c46030a05bc7d9065e1fe40e287ff00fa0a7c05b82270b1a09fc6cc8262816f0a7c3ec81c50ffe)) (q (ReplayFast.packedGroup 6 0x49e3af8308809b13b4026409d8a96248c089404d809a127c00a80670fee194434b86a10d3e1a744058b0d101a0d4c5f487f501ee29e4620812707d60d2c3ec404d82ae1fe402687f51bea0574436834706ae203410a880b0d0a2af4168404d813a00540ab87f900ce1fdc1a9880b0d6236542898b0d0bba177c54a804d126e0d5c091880c82bb127c03381570ff237d447985c50f7a027425d83fd0fee1fec3c2831706621f6418d8807071a26ec051809b0f8e0dc4501409d802a055c3fc809d101a19dc36f880b093e0d4c3fa892510da1a7418a82770bce073420f88571569049e00a81570ff20d4c3fa8331062d027635986e102ba06240e387f5042a055c3fc809d19ba049a0e3c1890fb216fc03387f702ba1acc37081c70b260fd42e6880714562d442ec80670fee285c1fa81770b7e1acc0ab87f90cce1fec3c286c50d2e094c104855315ca178c314836f068d094e639824700460afc13441c78b7e185c12941278fb2019c3fb81570ff20ccc54d880715a6164c1fa87750cb615542e2812705e1062635986e1018a019c3fb81890247169c09141898b4e185c35986e10d2e08dc0ae84bb07fa055c3fc80670fee199c3fd878506ae0d941b181c7100e0c1c2c083eb07de06243a785190c42123c0d48538860f169c30b853f02ae1e1408685eb131106262668345068e23cc0c4857d06ed071e2d38617038e314a0aec4bb07fa055c03387f70ff61e142ce815d046e172c2c688070c2e150445a812318a60d940e3c3ef021a1d2c2f685f5117a2fb43468b528247185c3338abd0c8e229c18381230d85057635986e10d4612ec1fe801502ae019c3fb87d907120d5435980670fee16241fa85930dc2055c3fc838107460dc41b781c710b203f40ae8626838f1fd417882ef118e00ec3b38809038e2fea1aaca7706aa1ce43a583ef06950e263ec86b30dc2019c3fb83570d2e0e041a386c5071213341f5834a8713019c3fb80fd1c510e06370869700ce0fd41a283470d8a0e042f285b68703164c265865b0cb21564153834484a708441294377913228da1a5c66705890c861a987f4863b089451b41fb833a0d940fd409d82ae26dc3fc4015802a1ffc2728489013a1fd40418d1f0f7904a6251849f02510bf65eb82fd06110c6e0d284e917ce16ec33382110b4a2c9c6db83ef0e92175c3758bdb053a075418480130fdd0c5e0ab87f91bea1ef40d284e900ce1fdc24f83150ff623f417882ef0ece2a6c5e680db14f207440dd88070b5e08442a08241043a0a540b3cbe708ed005603387f7002a20340b384ed060a20120b3c167002a203404e87f514aa085640680670fee0c14402849f062a1ef42748785034a335c45780c50c2e08543ec8e29043a2f9c07f8472842b055c3fc8dad066223f43b340c58a2603120b3c09d0fea020e0ab8df50ff1005604e87f502ae1fe400a8df50f79005604181570ff2005436f880b013a1fd44368155034a333c0b3880701b60e32041c1570ff2005436f880b00ce1fdc634866709d232343fd878509da201408381a518c2262c29e852114260c2414c8b14802b055c3fc8373042a202c545809d0fea055c3fc8067002a19dc24f84ed099209dc36b85e30a562c3448c84b901ee26c40418a78862b0f8407c84b8802b055c3fc886d002a0636286818d0a5d09de33b8d9c842b055c3fc81bd9202144c3488d950c562c320b8c0a306f6132458586d8813b027403387f705ae05c440581bd07be145428982e504922c340e88bb6837b055c3fc809d00ce1fdc16b8667118a036c07287bd05ca13cc0e88a2b066e01f4660814f113203f44844171813a019c3fb82d705ce036c17281d10d5617ac2f9880707be17242b9857517a2172c27684f3100a1f643de8159820e35d204ec277101a05642ca809d1016019c3fb82d705ca074435486ab0d0617ac2f988070372288432e41598ffe122404e880b00ce1fdc27285ad18d21fec3c286a90d56205429a86430d1217dc0b888b50d7206a4288409d8ffe139413b880d02ae1fe436f8691013a0c5403387f7118a038407482d705ca055c3fd87850912205429a81a90332146418b8677100a016c0ac81bd042a14cc37343178dae1b4c1ab860f14e229dc31c82150e650c562898515161a1a440ab87f90dbe13942ca859b0da61224547409d901a055c3fc85ad0b8e0272189c4ed05a3224c062c593018909de527880b00ce1fdc16b81570ff20b442898515161a0c143498805118a039424f84ed01b61ef425c83df05ca28ac19b872d00fa330413b80a8861f185c10e42d180ce1fdc16b87ff05ca23141688a2b01b6019c3fb81570ff20c1440280e5093e1ef42778da3066e2cd40a942d38352066439942d180ce1fdc46281d1149e202c168851304910b4603387f7060a201424f87ff09ca25b4289851501ca2ee458687bd0a3213bc438811b022e057c16842178dd6085a168cd870ecd055e0ab880b00ce1fdc3fd878502c90aae2d3890c84f722d410a83591b4109a616b8a2514e205e428885090e621bac65a826884972a8461f4205872e0e5402141fb820605cc291817e82af092c13d87bd02ae1fd41028067071e144c28a86af03622c3440a87ff07be26943f4833b03f509ee0ab87f501ee06ac40a87ff09e60e320abc0670fee1fec3c2834d008609ec3de834d00ce) (ReplayFast.packedGroup 6 0x71c3ea86670b5e087432588d304220c240bc85490b4a12ec20586670c9614fc3e8877d0f8a31442f58433019e10f600a81ff1b6215cc3bf84b512b510ce72887170e321bac4858b7a8817199c2d78211038e1f542c383eb043a192c18480fd15d61464695895f0fad0dc62d287d1038e1f5426b84e511521f2424f83df1aa6367c10e81ef0c8623645cb41c78d2e071c30b87d70dbe0c3e2618014838f0844002865f0b5e22e42c385a50fa208743218547038e0d5c34b8949068a141c36882c384e600520e3c0050cbe1df43e284550c0624043eb86bd06c62fb42e08b24800b1a5c23d87c10a260014187860308ca24043eb81c706e214fc0dc89f905850dc62b98b9f03de080c3bf430f8a261b4428980050a9e11ec3e085fd120238ec0e342c3861e1eea002c7d108f60b0c36f8004858711ec34b8df706e200163eb800507fa11dc3e1840b08f60b0a205c47b0d661f0406281c685871f0456985b30f820c141c787c50303150430b866d18a622d40d983ef0e9e1d2c39b88bd0c6a18dc24782c2800b16cc3e0866d071e1f143e4848909ca001456986170a82318c0d98639116a17b42fa86b90e6a0b0c05a853c800b1f0433687c909ca12242d983050ab61df43e28005046e05dc2e981810a46277429d41818912060403084330bda2ae2030c4890936122451182bf00c218ea0c0c431087a06cc257860f144617041f582090aa500163e084e5091216cc182877d0f8a00141b28363147e12240c086bb081500163e0866d09ca12242d983050f8a06fc00281810d6a14d20c0c6350c7222f43a586fb07e6102420783d301620192002c7c10cda06fc27284890b660c143e286c10d7e148c309861b000a102420883f3160a060465740058f8219b436081bf0f761df43e283d107a61ae439484c50f7e0b5c5388005093913161988dad11fa367c5a68a2c8987354448144c188ee1f0a24ccaf50cb911ee24c87c306da11ea25eca31002912be2448a3f0de5126e5828621185e18f224cc4770fae0e0c23dc47b0029125e30080148927354400a448d93ea2aac20f40af815e0c7a245c5eb086a15ca0fec1fd002911de23b848b06ae2322245c01512aa1f5423dc697068a09cc4814477802a25543ea8697146a00541a687bf159a367c3bf89550faa1a5c00a86b3071e128c1a687bf13ea351467c8dd50fa21eec0e885bb0c1611ce2f586e31bf911ae6e1801488cf182400a446192a60052224c64100290b8e171801486ff127c2518af507ee188c1bf433f89e60cfa14ac63b052a18d2046c08d101d110e2d586170912123c24281b308821ff436186bd041e190c322868b105e160435c83e117ed11062d586170912123c242851f0a461c4c2a38b2517da1f9a01cc2010ae600e469f417f881e32b4204406187e62c143a4806101861ae20b9c52306ca2f0c0b989dd02fd10d60ff8014885707b400a441b8036004400c83c8880f15541e641f583ea0052144cacd19f2110c13788610a2e11a4235828887cf16f452b416f8a4205bc29d43e18a42247a1ecc51f179606cc36186470c8a15ec26043d78bea17b42df86610912018c208855d163e18bc6c682bf188a1b0c0b788888777362c0444399953200521cbcdaf00290e2e44180148713112411385da8703223460b43778cda0d9437a875f19250dc634e89aa86df084433888e911ba15242384355810a1c1c31e42c58b5608443388e290ffa229416280fd0a322c3c40e434b91b22622190c81510e50c5e36f82cb866e00541658a3110960eea183c3bb053f0b2c00a41818e9622f206ac69701aa060400a40d5802a002c195836d0d2e26f46858209088223dc24d8e6d0f620a7c58e88a501a90a7e195836d0d2e26f433f8aa9155e02540af4181859607d469f846b06560db44de8b3b14ea0ec40c0801902bd09e61df874507ad09de24c864f09f62002134c7eb19a21eea12ac08119a21faa0d9c51d1845067e0cf81b30a2107e62d382f503a207e43ef8b891385093644780148493181400a4215829a35640a741e98cb6195424f84a3094224a42b7857315d20f7c1f3844f07ee0144116829f156507360f4837e838f1f5c0dec3050f9d06a640e8b6503130c144074157901e0c1440e4113801e27fa041c22504b5019e246863a809b1a7c71a4015822600540de87bc802b01343ff80831016139400a81570ff2144c28a8b0d102a058c0cc81a9049a01343ff87d90b8612240ab87f900ce1fdc50b88c1100e074412487e90a9e24041e7856f101a1024028830502ee2c12089c083101601343ff84e502ae1fe403387f70b7a12240c481bd0f7a0cdc40a819502261b7c4068305100a127c27784b9097a054a0c4c08310161a5c0de87bd01de0624289851504f223e20dec04d18761ffa0c4c0f501de1d9a041c01502ae1fe41a987f501061f64198892704aa0572041c1570ff200541a987f51bea1ef402687ff09ca019c3fb87fb00c627945d78d1f01b60374071848b05ea1d7c10f404d82ae1fe403387f70cce1fec3c283fd009a201418284db031206f406d80830f7a041c0ae87d91ad6318406e80e30a421d7c18183090ea6192c3268bdb053a13143a4821d07e106f60c4804d100a019c3fb808317261ef20c4c18910160c8400a4189809a20140ab87f900ce1fdc182880d0dbe06f20aec33105e1))) (q (q (ReplayFast.packedGroup 6 0x1f740e8896b0029028627487c109b620cc272882d014202fc41c811b106a076c03c849f09ae364c34981cb0972036c07782eb0f2e0d3400a882704de2c0a08dc03915e6364a05fc07909b620cc24f84e5105a13a43e084d714de20d401c8d5309ee0d2c06d81d1168d028611b807909b620cc24f84e5105a13a43e084d7017e1e5c07780a0817f01e4272882d09b620cc05f86771076072c5438839002a046c56e883483970f3c1ef883503b624f205fc0bf09b620cc24f84e5105a135c0f684130396354c06d801515ba2a8c41c41cb906a076c03c85af09b620cc27281cb0f1a07fa0e5c5571b26072a0f6c0790b5e139441681ed079e0f7c41a854117d507b626b84e5105a07b421140a19aa602820f6c4db1066135c24f850308c6006c18c851683972b5c41c40bf80f2139441684db106613a43e084d70396107409c80bf0f2d04e60778c8f094d02fe272882d083a01e40e584db106613a43e084d7017e323c09c84cd0a02005408d883503da0f7208dc2370ab6028205fc4e5105a107403c81cb09b620cc24f84e90f82135c47f8139097101e626d8833093e139441684e90f82135c1fa85930b8a1b6c08d8c210f2e101c05f8079045615642cf82d0817f135c27487c109b620cc272882d03f21f742c986db0f1a101c05f859d0b1220d40ed81ff830e38ec63d40bf89ae13a43e084db1066139441681f9093e171408d859307ea10a426a84f90eea0a9c15780a9017e032c141801483f3164c36d83f500fa163411089a110ed07be0f9801483c7209c04087de816b123c31c80b50a71076630b801683531a2c5d6419f89d21efa0cbc01506662bb43888cdd0039031e19980c682a30f041e2858481a3065c00a40c392820052059c15101a6054a025c9bf002900e632d8c211041008e0ed8023129d005e00b84d7042216bc333821d0b4a161c46e864307d603f40258aeb0a321af401c895f113900e600b84d7007216bc10888dd01fa012c2728057046e030c10e86430cce005c26b804b15d6146435e82110b5e237426d864b00ae04ac272858707de1d3c38d8e5101a2033c07e83eb093e23fc4758677104a21ec3b782e711820d4c1ef81d11146144c02dc3dd0029012e10885af11ba005c26d821d0c96199c02b812b09ca161c1f7874f0e36394406880cf00b605e4025853f0b4a00e426b8891108e21cc1ef810b103a23040e880b282170ccc07b82f3125212e2061c49f11d603dc6a988410666085204bc0f71cb9016e2d788b8807316bc45c82110b5e199c2c3801709ca136c1f7874f06b6012c1ac86210576005c26d82110b5e015c095805a802f08442d7866711ba2f7c10e85871172011c0bc8549002e0d6401c8109097e025c1ca8536812f2dec12286ed1956142201cc5af1172005c10e85490c96084446e8179008e199c2c385a517be015c095809706b205e402382110b5e199c06180390a52188438c874f0a7a39441f780d1080623141c882448187199c102839316f61e0c17382470dd9025e1ac8211012e0e540cf824116f61c940f14097842200e429480970c421c64393874f0a7a39441f7800108062f0201cc57f12a1005e0b8821d0c9616bc45c821111ba05e4023866700ae04ac00a801703a207fc0f682010482242c38c80391ca2033c06888c10ef100e60bc8047060a11d200bc01702e208742a4853f0b5e22e410888dd02f2011c33385870b4a2f7c02b812b01660c14084847504822dec01c8722816716bc11b805b05260afc310874f07de0ff4244805113aa18d201cc21d0a8e190c2d788b9042223740bc80470cce161c2d28bdf00ae04ac01c810900b60a4c15f823f0c4202cc3a7876b07de122431a80c30bf502ce5d484750366223202dcc170c720fbc247874f0dfa092a01cc1d9043a151c2a4864b0b5e22e410888dd008e199c2d28bdf00ae04ac37583530071005e10e85470a92190c32582110b5e237402388b90b4a199c5ef80570256005c462824700461bac3548667118a091c17280398cce02cc149810a802f05c410e864300ae1aa401c881100b6005c07b858e80b729cc4fa81f8807305c42d788b906ae087429f821111ba011c02b866703520ccc66e8cdf0072121c00e403980b609241998cdf19ba2f7c01c82410c7207442218b3105ed00e6159801503fe00e41e38572835305c402b82f910461a5c12489010d6220940d484ef058905c610e86430b4a05c444d86a903de16940b8889b00ae0d4c4248df5103d07be2d281711136087432188e282e305c435985a50d4616bc45c8211043a151c46e8179008e015c09584750167305c12286370c7202cc22c824b0bf61d0c37c41718b4a0874321866700ae227418286bd112214642778aea80ff36543588a75152a34d202dc6910dbe0ccc1da83b3114206d424a817080af016c10885af0cce13a46db88dd17be08742c38af7008e041c081854900fe0adc284836f0e96015c1f78243091200bc208407f8b622dec5fc405b83de1f5402d87bf0efa1f1410e8643175201fa0f7c05b0f7e1a5c16b88d306ae240c2238451002a09cc4978c3880b708dc17c805b067616943e881c7966e005202dc1c70faa0dc410e85a50fa21df43e2840b0f9e016c3e4853f07be10cc1c68d9f03de15cc2f58c50886710cc24dc0f1087b27d400a44338a7e31442f5843c8817) (ReplayFast.packedGroup 6 0x8a41358ab2827b16ec48a40d189b2112a064c83b012e228c02b882501920d34427836d0b31032602b88250b7e20ec04b88a3019222740ed8c7d05d603943eb81e708e5032606480d1109d0326064886b00ae209403a87b70282058428580971146092409e84e509b613a443d88970fae2b9c1968192827b1c0c04f813d034a079c3eb4161812e14cc45140d180ae385c41240c980ae209443587b7028210c406880c9113903462df81db197622f42b040c9812e228c02b88250b7e092434b886b0f6e05042428c0d0a9e121c06482b3056e0afc179850915ea066456a85390cfe148444b40c98492153c24286970c72031e30782c30bd1025e02b882510d61edc05b40578192213c292832513d620ec06887d7012e0a8c3f9816101b62c8c2df80c710d61edc0d289e517262f9c097887b112e143c2e680570c321fba0b0c43d018d032606488a301a2399c3eb40d18096031a04bc0c709ae139426d84e910f6225c04b87d68193105c063c0c7109e163c0688c3b10f5031e2c380c70fae03240b0883a818f228c063884f05460bec3f9416185461fcc451889d018e213c1a88c8d02c1031e06388a301a221ec44e87d715b613f441d85b5113a0a8c3f980d110f6018c2dd85f3170621ac1e9828901b6275c4f1810301fe068409882b70a8d0a2615187f3188e11f2068c89d0b06213c144852501a20e8c2ccc22b05863032292c52505e10a2615187f3114611f40e882888b1f031c3eb4583913a160c3eb82a30fe6161c17d88a28b0f0e3c2c24583871e13cc2c188a30b0b1b8c068458385461fcc2dd80f706a22f5417881d105da0f3c62585628b030e3c19b89130fb515fe1d5838c8af702fc31b8291052629c22b5c9f10e6618ea2b4c18d068d04ee1e78b2b027515161398037145d092e5cb826f156227b4125827282170f7c27980f71296042a28dcaf517fd132629e853708ae146c1ea442d89421322138c1ff052d093e138824f17b9104624484e50821080e101842c876704dc205829781ee03c407c819b1b3d094e24f8a0a8443163403e82210db621da0e0c1db05ae15141058a7103820a5c129406d82b6215c20e806d01510e2e104857d14e20dd61ab822a850f074c16c82e4847b005c6c2899a841f0cb41c588a106ea0a1c1d941b38b42198c30b8d03088606cc1078d6f130e0afc11e85ed0bea1d8454f86f28aaf074c238455581ea23ac61084b902860fa413645538c3e091a176c4cd05da12e22a8cccd1021016e215805a8a8f1edc43582a30fe62e5437682450ebe142441d820f064a162c5a045338baa3032297c0f90879149607c80f108c21dba080c10101ba04ba27ecb73170203e407881eb0edd130e19d82ef086607ac47e84c289f7035441d416199b221ac3db8bfd1b0605843ad44c5803613121e5c3cb0ec91166146825908b21dea1e5c3cb078e03dc5ff44f9886a09242b944f7851a24846ed877289ab10d40f687ec89a7125c1b344cf8be631e2266c1fd03d62bd2264c659086610a457a44af851a12bc17a44c580320044261c19b0efd12d607b8d9e895f07f457a44938d26124a1a5c34b0add129e0f588de806b230c4434015806a0052246c48d00290a261448014807f00fc00a418b831600520d6c1ad0029021e0438014893b34fc00a4495907e0052138c2710029121e6d8801488db1c4400a4417882e0052231c8b7002911662368014888f2a0400a4433959a0052214c94d0029107653d8014806700cc00a44138d020052036c06d0029097e12f80148817189400a41e783ce0052201ce3300290fd6717801487bb375400a43b59c2200521cacadf00290e4e6aa80148723281400a438d967600521b8cadd00290dbe4ab80148697269c00a42f3956e0052168caab00290b3e3ab8014858f24bc00a42c595e2005215dc87f00290ac64458014855f274c00a429b930a0052146c95b00290a2e49c801484fb09f400a426b84d60052143c2c700290a162ff801484df09bc00a4283850e005213ac607002909ce142801484db0a2c00a41e583ca00520f5c1eb00290806100801484970b3c00a424790c60052115c697068908761b68786840b0cc455241ff92d200520dac33704b622640da86ca83e30ac42bc41ed83e2005209bcd450029044e19b80a3036a227a038c8a1036e01c404e83a7075e06d418b800b066e07b426b84e509b621cc24f85130a6221c408b81370eca26e425c8113068615f411241ed83da22840db8071032a0c5c16b8075139207fc40a887a83ff0a3466b85150a26205429e817310a22c542ea899883e709b400a41ed91420a340ca83170016271c41d807919ae20a43c68d930a6e14f42ea81e18a462c52038c69704ea27b201ac283066e29c4512835701fa2bc40db893900e200d40a741cb866e156c00a81e102f6072c1048e45076507860e881f303ca230449e8af51aad072e19b80810ab605ec2be86af050905ee12d825d00fa026205fc29b053a29c2050c17d02f5008e16b8075139208440118a1680f3136c27484e50f8220cc416849f184201e4272882d09d21f0405080bf0fba046c41a883910521e340e585f103ae077c1a98a3b148a32340f041cb998e20e208dc5cb10f902fe05087dd00f2136c419849f09ca20b427487c109ae364c4f98835017e24f41e784b9002a03bc5028d32817f)) (q (ReplayFast.packedGroup 6 0x2c82157c3e9055d064612989a90322144c23944c989a61ac2254c4d1094f064423944a58c1e110a24ac38304fd112e0bb816683e3112c0f88448891b1acc37144838d661b82027c6b3009d11ce359853088a71acc31440098dba0022225c6d30011112636b800888871b5400444418db20022218c59b00110e161c28008870f0e1c004437d86fa00221bdc37b001110962958008883f167c004437386e6002220bc6c900110de61bc800888231b340044383870600221f8c6df00110fbe2ca800887c71a6c00443d78d3200221eac67700110ebe33c8008875313b447643a58d2200221cbc3bf09910e2e27583d687130b5c542437f86a222020b9c66d02e50da62e1845286b719a422143558cd211021a5ca5d0bad0bce26f86c684ef19cc179424f86c62b8a08ac66f04ed02460d38090801b003408a41e583ca093a1a4c2a90711062e14f818a868719bc50c433f89d20ea218bc6631c050c4e2de8410849710ac12542fd877e0f52037c42b069501ae037806a804f009c4c9426b8d4212a20c2c69f030905862158160827313bc09c407389e601ca023c0471ca502b62a7826a804302b401042fb8b261b6a179c4e3020e0bf203bc03900ed0aa6040878b09760fda08ac0ef0229096e17286ab03a2096a153c12b02be121a0d3cc3d0346298427482a710ce2dd415481a700110aa61a684e905e60e7c15c8b7505521acc570836a85e713a40728b7e854f04ac04d415f84ea0a14262409b8a26145426281ab0586125c1a6839f07360acc1ab82a706860b1c04d815e85cf03a40708842815f0c940578e1a8597011c0248a250f190a9e2a282828517184430c8b1484b717ac50e423f8d3a00220fccb0102d200a46468cd91b060d520bec17d1b1e2dfa0c2c2c3030906d60e8823f0369053e2528dc8825313cc0fc4015949e00241b9801510ea20540ca82c4802b0b2c0058835103e005429684f300fa0cdc458814f075e03f435b8a36802b0b2c0058835103e13cc03e82d7066e005406d88b10e5a053c66083af114204a417281f3184207441454015903e002c41a88c511820054004831706a6226a00ac00b106a16340e8807d066e0c1444884f1053e096c104857d00290a8e47e877285130da43a9873b1b02004a0a4c253112102f605e8148831f063c212426d86661182135c285090d085615385e8822f045c10a4261894e133425c424d8a2a0bfa11dc4a11b9108c63428bca84532a1c40b422781e203e43bb42258a9235fa110c3e3072d074e2c5879b1bfd072e3cc87d30b260fda0e0c0751715064e4da87ec81c71fc40718009032634143f641b5917e04d20c9c4350f76399c3ef8a97087a17ac07880f904961da2071c7bb09d21fc40c987df064a1f740da86770b2a1fac08381a51a3e2e4c456813301b6038c17a81d1087a1f843f6898d0be2115c20283d4836b1fc40c987df124a1a741b9826f091a107c17a87ed10d207442d98dce8327399c3dd4115822a08520a5c49f09da354a064c3050fd5031603a80a113ba3112059caff0691027669b80578a4e22041ad886e801300242df85b30b4e16f43f9889d10f600fe0fa85c88013015c41280c905ae00fc3eb809d05ce0d4c45182e903a200243f98ae1109e0a7c1c68c0c804b0b5c17484e9034a04d40128a3301fe075c3758c3b0df214f42478068814b06bc6578134813b00fc3eb805701ca2092004c03f0fae032402b882509d2025c00482d700ea037c07f823b05d1025e0e9820b11822e945124009807e1f5c0648057104a039c274807510d61edc004874f034a30740728ccd1c92059c43d83ef1146225c3f380c4807f00fc3f98097113a032402b882514da00fc3f98097113a16ec02b882503b603245a8823d118201d443587b702c603a407081c1102a002443d874f06260fc444b84db148622bc4214097812e228c0648057104a2d74124809d181a1454289884f092a0b0c12680ef058e0d5c1d383a3074a200c13080bd050502761c78448812f00fc04b87f280ef0f7c45d80ef09462ffa038c4f10b26088201fc0c9007e227404e88a305f21124171824903ea0cdc14f826d04e625b42be818b145d00fe04e88a30296161414f83370192015c412803f10f601c42728489076233241ab8803118229c403b80a4807f015c412814b013a228c2c285b3053e0cdc2ad80c905ae21ac1fe84f3007e072c059817b03a20ba45a8893d01d2058c26d84c8816700fc0648057104a0be41c5403f80fa0a7c19b858d081600fc51b876f044a2284059414b813a228c2c283370192015c41282d7053e0b9c06d82e503a2064c19f807d029e052c12d41938f6e21ac02b882501920b5c04e88a305ca077c0eb829f10f61d34375872903260d5c03882c483270b5c17281d703a216cc19b855b046e216453880fd041206d40bd8055043210442ae857a813b1a8c3708193013a213a0c9c057104a0d4c0648c8d014e34dc5fe8c690a4e2eca064c2271146064c4278057104a0d4c06487f3107621ac3db82290fae020426d823110f61aa40d58d671bf21a1c24182930f4908c606487f3107608a43eb8057104a089c451823114c508a602b88250326213c1138a611145064e11388a3019220ec3f9800b03261f5a113c585019213ec3f941a18f16164411381b90b161bdc4d7837e8327015c666882482c3) (ReplayFast.packedGroup 6 0x16fc40f87ab03ce20d418281d902ee224428a811110ea139424480c50a261abc04f8d350c422c140c28747081205fc307845d0c6901fe6fe849708ce13da023c193109203cc0f581fd0ee6011c41a80f116e5011e07687d109d2011c44d80cd12b21fb407981eb03fa1dcc06781d1034a2f9c170885f0f56199c096807f02ee07ec093845f068101fe023889b0d2e064c42483f106e601fa096c0ed0fa2033421684e90fda06946718b93029221d444881d909da0f5452640f3808e226c06689590fda03b43e881a509d2064c424885f0f562e0441a80f3086633e43b94127825a049a0a4c1a509d2338c0978b9310ea03f40a440f397ce0b840dd828d01b6059c09782b7041a03fc391824081db064c424833319ba111c5f240cd8326081442440bb89d206945f3885f0f56338c591812f17260cfc43a80fd01fe224430a817104a5011e02387d1017603cc0768773032609b442440bb808e1f440c982591091011e0c9884905460cc43f685bf019a064c4248373032621241518325106a13a406683570cce0cc43f6885f0f561a140fd8c29037e06a45d48c670a162c8c6b58af70176082c023427d8de6210c07f8d6a819b03340c9884905460cc43f68325106a13a461d8c6110ea146413e830503b226a4448427d847e11041a284490f5e0fba066c19310920a8c35183ab075a120c274819310920a8c19887ed064a20d442f823f070a0d1416881a51a3e027c5f3848108661dcc0678cf90502074413e80cd00aa0e82093c05d0f5a049a22fcaf7057e082c5cc43358cce2b12151c2ef03fa07ac1514301875e0e0c18f4193866a0d440c981ed17aa11ac3e8883503460e6c1ab830083270cd442f87ab0326059441a435986a232340d58bfd08321aac354835706b21a1c1a386f302aa117a0c9cded0fa20cd40d1835103250e1611f838508fd0cd619a80f71136021c28a829708c213543f681e509ef144c69a44d58fa2068c1d28b0906ae0b4219ac89b010e0e941c7828d066a1f440d1851507ba0bd41d784d516120d5c1cc87a0866b226c14684f7066a1fb425785150a8a06ac40a887518421dcc50f82c68a8b144c44d45398862061201bc28304e600dc045450f89422c62263c80f098e1efa1b4c9551021018640f85bf0f12204c40b848909ca13fc40e849f177228fc29e85190a4606943df84ef10e204744078ad302ee01821a5c4ad1a190c462a7842b090e1262180c35d036b08fc18841038fe2219c18080630206076c0ee88230a1e09140d281b48207018c07f8103020e090c1b48db90ebd0c060838895093e03f443387b310f20c6c50542398fe216ec6b5805d0472041c07e8867060208441a58749112a094c1f98a2310f114ce42381a7103914c603183128a5b0fbc21883d7042a1562057c3af06f202ba231c87908c611bc426446390f230ec3ea846310f111fe0f9834488c70cdc14f846309060dcc59a83b088af002c19587d508fe28ca197c5bd10f2169c2df87f10b6600fc44d431d863a2282179c35706da328c41c42b1924e36ea150c4ef1209041633f832b06da0412043c2a1082a1ecc433889b10460d340d387d50b66270441c88190fe2020419784bb0a5a115c2a0816d00d60bcc35d834280d70cbc3d98879030e13cc03e81d119a6021c1588b07003a330403580a88a5b208c3d988670c19115e1ab835d04fe20e2126c6b10a261a4c126440788ae0bf2088c49f18420b6c4d482fb0b26101c088452b869a270223bc0fd04a50a861508415871e0bfe24685151bfa144c24b82fe86fb03dc292847686230df409b42d589da224c16d42a191360c4443c82a101ee37ac41c8305112a03dc24f8bff079e2f5420a82fb1af50a8618882a10fe2226c16a87d482430bd409084b886fb0b4414b42d589d206c416a88f106ba20e4274887910ce1ecc44a84ed093e19fc18a81b30ba20b6c2038dc886230a843f8837d0faa0c44292c0db19f90c4615087f106fa1f5418882f486fb0ff407b837d065220e4182889509de127c2198d2286fb03dc6f68839060a2254277849f06f90a8615084fd06ba0e7427d83350a4913f62358838854329a415084fd0a4b068c3ea44fd90f2198411b886709f60cd45e387d5049e13a409b805f81b60a5c09a812f0376017a150c23709f62f1c1ae82a1073a0acc09b8297076607fc60484450d0610a227dc2f1124e0a5a150c19503460a843ea40c7818e1f7a213c3af084d13ae1f7844289c7005c5aa44e18fe2005c41c437d828631321bdc37d06f602a2268c4c5162d129e1d7837908910b6e12984a713510a1e1e886f284370ac446840c7818e21242dd81db04361e440c3421b818e21240ed85bb00ea1f0c41e879105ca018c53682870c960b6c70c81c31a960a4410d44ab89b6211a09ec383073101d626f807509de13cc423884109fe0fbc1d284aa80eb137c03a85bf09a2036c41e87910282031c42481db027a31f40c383cf0d2e22f45e8893707fe211a063c83d0f22050426f81b90d2e0d9c2fe8ae71082139440a809f0332142415b80c7182d137e41e8791016e2132268c4d1118a209a268c58b05d607440ed884909a2291442644d18492288408c44cd858630e2239c0d1108d109e1c1844288430e0c2bb805880f7109c210807b08f10fa62708a3880b308fc1c18008805b09e43798059005a)))) (q (q (q (ReplayFast.packedGroup 6 0x16cc08a80d1068638746a583d10c22084c21f87550d1e193a01ac7c3005201ac11b884703c6020400a802909de127c035803501ea07bc61084b9055e0d9a01ac3a50a2a2a0c40882d709de127c1ea8237024e0334468842905a20c64212835700690336277849f0972144c1b383cf085224f43bd81d110ca10741c6408186ce01d624b853880d701ac0668075034e208c014823701022f1c27d408180d604ac03a80cd034e208c01482f902fd01ae03a8029002a03343ea85b3028e20e404084bb0292327c411849502da048403541478faa219c3d982a514d2208a090c489126213640d5834d10ce1ecc30680a7189e14ea066c0cd00eb0054426802900ea1e4411b8121005f17cc04485b309d231e46e785f1005e0bf40758485035e0674128863a824300542f985b3107a1e44079c489052a12242f980890b6613a429e8c790be206bc0ce828680eb08dc3e1807503da244c626407590223594426402980ea1f7c07981a70fb600a409584c30a2a144c09e8b5481e701d43ef80150f7600a41d285b3035603cc3ed80f7095e2f5413f81d10ac60f3c5ff88150fc903ce0d580150f021f841d2834d054a0e6c3ee8357075e0e6404e87cc81db1454358851301d901d603a84e902560054014812103622c2415e839f18fe14540be80f309860be41d7835709d204ac1d2851318c2027c262851906d6002414e82990862150418b40f38a2a0d5c0d3822b058603ca090c075002a00a40a38155108e0f5424f81a509d2318440a8519108226a42768c5d024105560d284e9115e2f9c45681010f22150c41e85bb06ce20542ea884305fa07542b1414789d204ac408833d01ca28cc50b80fd0602209a03ac02900ea051c0aa847b098505a614b82f482ab06ac28a801501ee37ac28982bd073a0d5c1638242828f00a403a812d8356385c15e85150a262c641618375073903ce2898b18819f026c3df407f802200641e540758f8600a403a8029002a09041d280f7095e145403f83cf188e00542dd827f0ac501fe2898bff0972284458b84ef00fd01d600a8075104e04f41b34075902201d42f581db06ce08f429c40758b7620440ed8791133623041f7807502c6038407488151706159c4208741019e12ac45740cf893e30840ed899b0d9e0bec3bd40298052033c3ef8e670fe1033e0678029109a069c411812b01e6069c41183af047e10cc2168383027a19741a382d1079a08cc06b8cf906460744104830b0386016443c8253031903ce261884c819f00a473380ce81d7022429e85f1080e31e2067c029025633342748811010b318428c823f10560cec1d783830dca1122014c12d00521fc43dd808501ee37ac3ee82f5047e1f843c08385179a219405480ab06b1021609680290fe200543c087e101e61f6a014c12d00521f5404280f71bd600542dd80f710ce20e40d5823f085a2f54121838504fe074406788650152158c05583cf09722ffc26b84ef10f214dc29e889507a614842028340810b219c3d9801510460d340ed85bb1976061c2728d4b119a2b2c0d58d67197e37e2014c12d002a00a43e2877d028d00a60fc8ded03f204b426181f9025a08fc00a82e1086611b41c28243019e21940d58351015202ac20c8357068e055442b8b0102d20b1c014845501d602143828714848711b45ea8433047e03dc1308797110a0f2c27783ef15221dda0fcc12d002a294c4098789028f06ac1a88419191a17c41cf8c871b060ad4379817503f104b600a884d0f86051c0968241865220aa0a3c7df002a16ec41e8791104e199c6b2881101ee2f5411f842d070a17c422c8c4705e2033c43280a9015609fc2b08563048617e41e7819905da2ffc2778841108e0f4c1ff875f0de6142c120828f028d09fe29f854107de1972121c5bb107a1e446b2881101ee0bc42f8842d17aa15842b185f9079e0bb45ff84d709de210429b853d108e1014641820d048509be26f87de84b3107c27541bf916a1bca0dac5b30029066e6b287be832708fc1a2417f83da0f7414b81b5047e09bc2148387088a107413941719aca00520b3c60f0011052664f8dd8825b359440841278cca199c0f140f386a2360c66381d703be323466c884305ce322a076c49716a9011e1d7823f0706011c219842d068e0e641c282d10336197406b8579061624ea066c01506a2333a05dcad7101d02761c182d080ff209c423884107ee2a440e7852c808f08fc213403786ae129200ac09d008e00dc44d881f06a601fc6668014813b01fc01b889b008e207c1a98849034e06ac3e8809d01021aac26d853d0c660e7a04ec849106a011c40f803711360d4c42f87ab013901fe42f8047103e00dc44d87ed0f5602da00ac0150fa100de023881f006e212470b87ed0d46021c1d281a70fa201fc41a83af01020e0c25d834704fe0634210407f806e2124023881f0a2a06ac1a68491073e074415980ba806f011c40f803700fe035441a8515053e039446081d101770e3427b407f80fe00dc0d284e907e2335c45786970fda16fc28a80bb106a39b416184f68177011c40f80e5012e02ea01bc07f07e21f4406687ed001620d41828891053e1eac24f84ef0a2a00dc20581290b2621d435784e51772155428c8a650ee500de14f838f0b4e185c091835706ca0d8c162810d036e22842f581f3006d033603f804707e2) (ReplayFast.packedGroup 6 0x9400a87c10f7e0c1456980050b261f3a0b3cdd31039055634b829a82270a7c08940b9802a075c0128cb50dd6210c45e861303522d3c31a80b90de9012601280150a82185c45a810c808b01140248dcb0f11054e19d882a829f03dc1998cdd04c20bda033c2bf00cd05263df814796e60c9423084b4827b0c2418182df06ed04c643388791072018c0bb8130824f00542f98a97004904865238826822b0a5c3bd40f38a0612a426540eb8a221424375872b043236da071c33101c501c641c8191106500f648d867d09e201c401e805881c736b447e81f70ec902ee2d085411af208440a8831a812300542dd80f7004a0c14423849f09de164c18684b88107009400a8305108e0a8449e402f907a1e4404884c08053198416b809701ce085a012c015004a020c01484e90b7606940754029810604ac014802f004a1a8c057ca7d0662038a041c029005e005401280830b7608fc1b982d10be6373c0e884b505e9020e0178029071e2a246fa8082805f005401280af025602ec0cf81a5005e16ec075cbe70be6205407540ed86f20ebc14f823f12de23dc4de83b1030610842868cee81af1bcc288845b177900be00a8029004a02bc05d85b30be6204c3c4838f01e600ba05dc0af199a0092057c0250052005405780bb15ae1efc11b823f06e603b41d780d681db16ec11f847d03ba17cc40987890d46070440780890be2133c07686a481770054012819b015e00542dd80250d4600a419681c1017617c411f837315ae1e2440985f308fa133c04486a503ba03b632380c107de03b440b83e7102a0f440cc888c81db0ff417e8455090a145c074c6350a02059a068c0ef01ea1de2060c21111a60c240bc84750555008e0ed85bb004502be01280150336009401480151aca03443ed408186e60b12012c029002a009404080af018213a407480ed10720ebc1bc831f01fa06945ac812e81db03a40d288fd01c2036c6f740e989d216ec11b87b3064a20e433381a517ce038406d80dd095e08e40818133047e0dcc0c982f500c609fc13381d10ac6158422e874104160b7470540e189d216ec11b8b23020604ba060c029004a020456440af804a020401487f1014f0cc4158815c810300a400a83f1074a1ac405784931b2a17ac04081b5014e144c6c9801b0022006439f83bd01820fbc5b040c1834a13a45f388150a82005c18d855f0c220e5a053c3a500520fc46fa830e810300a404081a507e2124c27483a51b2a205429e84810a2603b400d80110032106c4bf8331060e12f40ae83c706f612cc060842281030e3c54484610102020e55287ba8103020c2238cdd0ed1009601480150102208c3d980250b76076c05384e9034a039404a40a7846e208c3ea823f06e60b440538839075e0cb406bc21d0aa5029e0ed85bb16a21ecc4608a6d047a03a40708163102a21e4053889509b622b41cb88af106d029e24f82fb18420072012c0810fe2005441188670f6600a406b84e9004a029a06bc08101ae1f52089c58d1909035e04080290fe203461b982c5070a2282065c12f1bf611c205ac3ef039e10c42a640238802008a040c029002a0fc41d284930a2a144c3588b190022006400d85eb15ea1cfc1de83c701020c3c07d80e50972135c0da8c610a32129c5c280251b25020601483f10926144c1d285150032006c00883bd16321ac42f58015041e020c6c980ed036a076c460899b06e603a407083ef04b2228404040a790720ebc22b409599b62e141748be7183a192c16c8c4881070cdc1f88307097a06dc1bd4081888611241db860f0a320acc15d80b518e605ac3af407d89de050c6d1811302a6226404188a080b301f42c6805902a501fe2c688b111420b2418e406b81fa041c129881c80b3330444c831c806b368c0a18264805300d4035802900fe016423581ed05de0bd414b81e51b2501b6013855e80b3020404d880f074a14541d78383027a0b4414d834709a2143404a805908420fe4185806c810329a4046834d03560e6c04083a50a2a0d5c16883a50a26364c00c8011075e2212040c515011a06ac1a6839b06ae0e7c1598451027a0e34163839080ff00d403583a50052005403f85150102032c0f68451086633e4214844e810314543518081035628343df80a70197144c26840a790261e241d285d5092e0b0c1c984cd0d6208ac06b8417082230ec0538817075214ca03fc6a3010206ac506851500fe29a4409878903560e9422885d5092e0b0c21486b1102a205c27980a7165e0f5424f8c21089e08ac2088a64814f06ac26d88ad1166279a03fc513102a2c6400d807e810306ac506866705f20d3416b82cb014e2ff41528511087210ec3868aba806b01ac1d28035025602040658827075e027409e80cd0a2a1344119814e8197005401a883d0f2201ac1d28029046e009440881ed19f213341b34081806a13a4095806b00520054040882708d6204451980fd0706074a040c3ef107a1e441d28237004a20440f6840b128d00960728024806b01ac01480150f8600d425d80810196209c066c3af074a0e0c2b48420819716cc26d8541116a2a0c40882f9097605b411b8127107a1e441d286a30a2a033442084f300fa032c2f685f506ce144c04f82c30852320c05988d11089032e2a0899b0abe07441e784230a2611e4065838d162d033616b854109b6)) (q (ReplayFast.packedGroup 6 0x79c0108dd302da00f41238195036100f600a825515ae2252013c0010aa60012010c02103ce0122010cdf5004a154c0108257103900866fa84bb02cd0036005832d09de1d8c08e800d0dde18fa002c005004205c4426802385fe0092010c0050002009400a80270b76076c1658cc7004201e441c8b51007a20cc011861713360d6c6b785f51b1a14d201ec0250cc200540ed85bb0a3e13fc32481871b1e0ba4323864d132236241f0873c80470054012849f09de164c08880f3105a364c1f58bb90912125c0c284090a3a148c30783d1070100860028027004a00540ed8cc7046e0b84000812b060a008c4608a6d01b6058c01a817f1ae600f42898515085200841908b8f092e124c0c282c30b2e02cc4508073029a081c2bf4021804a0c140bf8513093e008425c8143055e25fa01ec025060a22540108878806b058c40a4027800a00040128015004e00d43ee829f066e00f46818c5304120fac0bd81d1072224f407784a3079e2ffc09c8234807b0094022882d09fe00f44194045866e13cc089805901de0e4201ec49f0b260b346c94035800a009400a8305006a15042d082cb014900d60128305000200140958015036a0b2c01a87eb093e13bc2c9802101e61f941f584e50912031404f8409081e28fc2b583d3077222f201ac001002a00940da802f066e0c14095840b027e01fc43984e500d900be19b8025093e13bc2c9802100fa03d4077840b079203ca013c025150e1fc414f84830a9500160008025000a204441380f7060a211c013802f0122311c041402f81ee127c27784b908ca145c2838a0108b1009e4088a690fbd00160008027000a00d40178025002a2b4c40740359bea00944078305103a008428a85131632175403040058002009400a8581003e203c3ed8005060a0a7c597849f09de00f40c08d0302460ff410483570132098c1628145006900f624f812900fa102c06840278002049c013402f81ee064a013c197104500860888024803f09b42238a6911fa1da2002c0150b72168401281890079000600280250042000401782ff19d90006038800109d211ea000c0710a2a000423d8025002a0b842dd804503b606940728be719ae2e141748acb11790006038869702d6005401281a501ca28cc66b813506da03540aa89bd07320b445aa81b502b6215c4578c3b0152007c00080ab00d2009c37c8bbd0d7101c600a807109d235943ea4071804a005454387b30faa069407280710fe216ec0ed809480e3009454387d5002a069408288f1112900860028025002a029c01087c1060a1f3c0da807109ca1f240c88023030101c60028025002a00840da877d0f8201c40ed8a1714da05dc1c48b51199214740f04071804a005401081b50f820c143be80710a82029630b8181116a12246b782d3102901c60028025002a008405381b50f820c143e7877d03221f24036c489018a28fc03685ed117a060c3a586fb07e6027c20483d300c901b62448025060a18d4070856a804300140538025002a13a407282cb004227940d980d6804306d427481a501ca04d40978015115e30ec0008021014a15040364021834a13a40da80e5026a04bc16586a3002a000455680cb00e1000601288af19ae00542f688bd0de21ba437d87210dfe027c29e8bc300d200840008cb0814f00940538a870fa9029e0128661002a06942748ccd01ca1ecc41c82d705d204bc66b877101fe16cc45780b8800b00940028127109a1234269824c800b00140a484e9034a009400a8b7519ae029c2dd8be701ba2e045b9832508c223f40e881fd01b626c44578b51089e11344f281b305fa25fc41b82db02021dda06ec4e9002a00940d28be70b76335c5ba88af0366162c0718b83102a06945ba881703360374080812f08ee2072071c015004a06942748b75036622bc330838b102e038c28f83d90c5a14ea071c025103a377424f84ed01e5029e00280a70eb203543ed40a7800a049c024c823064a36f45c04005800a2044024823702a5012600a8025000a130441381fb014e1e4407185a1009212342f5824c81c700944138305108e13040c88c64800b029c0718005004a005407180a7034a13a45ba81b309d2009400a81a519ae2dd42dd80d700c613fc1c5848901d6060a06bc4e9004a198400a81a519ae2dd45f380d7105a22bc0c888330a3e0f64080853b0c26150c421862d05fa07542b240d789d2009400a81a519ae2dd45f385bb03f605dc45781030bda39ac06b41038de609f41058af681d7184c31a40e383a6029c07581b7020600940db83051876009407187e503221faa071c0250662057449380e30322089a075c0a7101e03ac081cc3b002a16840128305030103ae012880f060a20740c88c3b102d038630980ea814f00943308015024e1ecc3ea884d1072208c0d284e9014e1fc40fd85bb17ce038406d80dd04721d7c081813c83a71eec10287be839f0b5401241b7840a1f720d8cd43004906a60128087109904363ef84c30fb503ae657818280e313a4012882d11e201c2065c01503be075c012866109d216cc0fd857b019603ac08680df091e1bac29d87290d762a720cec81d1352205a0cdc0150a861d042af4193866623f422c41838912139400a840f06260fcc1e88ace82ff13cc277887282fb0d6c53f87ce82d703543dd403d8fb6207401e8816800b) (ReplayFast.packedGroup 6 0x12c425680e5034a0c842c98a4c81bf06241e384b7051901663ed87bf0a62205a003c00707de037c41487c500b207440b58853102501661df83c10222041442884e90b7a103403187e10226102c01480a504d60ef2003c68501be1f144148667000e05ac40982d71575001e4148667077e0f04351810510a213a42de891d05ae1034409805900c6001a06fc6a3002a037c66687c0820300cc09d8152816b060c0ae817f07de04443ba83c90202021c06583d70862085405a4129847e1972090c4d711522b6424f8a790295037e00a835305ae0b2c66680b70322044c3dd400f802a003c09488390f6614ac4264099802a003c26081a701322132063cced018d02660d38120801f003c0948099107101a60348b91019606b2034c1110052027403f809d00d102661828895093e164c16a887909ca0cbc244809901de2c1c0628ce102890266277849f09722cb4079406789ca08a2014c09901ea032a007c015025220e43d987d5065e003c0e8817f11821fc406f8b1b0051003e41c80150faa0cbc08284e9001e039403387f1012e039c09840678222044c052803302a60074080810304d6215c49b894905e62252007c10510f2005419787d50f6606ec00787f102ee039c0c585eb00ce00a423880df13ad008e3508144801f003c089829f01ea008a094ca870029029e2df84368047044c0e5825f1942114a00ac0150046068409481110b1621340d4815f007e053c0b58c8102d6029a0d4c03f029e05ac3f88879109a0df417a414f8b160c9c0a7415f82220f8c25089e0814f057c05381b08253162c08881a900d5045607c8114814f0f5c09480a68363032c26881ad812a01fa0b4c1690fbd04560788114835300fc02241a1802a008c002c325000900061a58000805b29040004003800600b20cec311000102b6056800082bf057c000419b844200020c9c2a90001064612d80008317092c000413b827600020c4c49b0001061e0d0800080ef01dc000414b82960002085c10b0001061627c800082c305840004183840200020c0c3b5000105fe0fa800082f727cc0004039807200020b8c249000105ae21a800082cf0b8c0004033806600020b1c487000101be037800082bb10ac000415b891600020aacd530001054e2098000829f0d24000414d835a00020a4c18b000105165a4800082870714000413f839a000209ec49d0001046608c800082732b9c000412f800609e2094c1e90001049e52c80008247000c37340c38186000208ec00312f9046e08d8000822f080c00041138b220002088c1b9000104362c48000820b1724000405b80b60002081cab1000104061fa800081ff2d0c00040f7972e000207ac395000103ae455800081c71fa400040e186e2000206ec8eb0001035e1b7800081972ba400040c5859e000205dc96d000102e64a280008157344c000403180620002054cac30001029e56a8000814b26bc000409d850a000204cc5710001025613a800081230f9400040878ada0002041c56f000101fe2b9800080fb15d400040798a9e0002039c3db000101c61ef800080c3172c0004023802a008c411836900c20002011c0150aa6008a030c58b037200f6000823f0476027401e865c80471efc0cf8023102e012e2448d1e804700042c581b915ce08ec0d640158046005441187d501ee0182012c04b000100560008015004a008c0258001098201c200ac02500460054000807187de06e40354015804a008c00a406d89de045a00ac001087a005425a406b800210f4216865d096a2ac4350805a804b008c3c487bf101e00940b28810804b009400083ef037208fc1b9865d05a2128401e4025804a203a034c0010372121c125818515622bd41fd865c804b00040dc8305103a127c27789370d422ac402d80d10971008e011802480c3000424d828d0a5e0072012c001104610d42e48c3b10f1008e011802500b300040958059046e0cec0e34059800210d4095843319f204341d9840b0ef501167338c64804b000409581b910220da41f7823f0cba128c25082a702be1de429c82cf09a1008e0118025000213a40d28815086a126c2e4882d087a10cc06d8765172606ec439844b0089012621e8000808b00040dc823f126d00fe00084350b9100961c7880f09d2318461d8519102e06741828024807b06b425184870ef100be38f8b04804f083415b8c3e804b00041f781c1101e13a43c4812b046e06e42e4858900d61dd46b583eb1bba131c64a8c970a420a643a94023825602bc00087db187600fc40b40159b9a092a002c1c70001000e2ad8001802a001400083bf107a000c010881300461f1400587e103b624f42a94023800a000441e80030042204c00a8ccd10ce03543f081db1ac500861928b7311fa03e423083bc80070014000883d078a0efc1e08025002a20a4182885b00061f14277814f1026008c3f08c530041008e2dd8bea80430014000882900061f1441e8025060a00bc42d4003800a00040128829060a216c1df83c1002a13a40018813146603f40da8c5304a635344284003804a00540028001060a216c41e8661000621440e780bb000f08143f04003800a0004274883d087210bc1df800700061e541e080150b72103441b806303a227dc3f04005804a25540434001804200040028ded1022008c0128a07035100860028001004e))) (q (q (ReplayFast.packedGroup 6 0x18b4014c0290d4900de0ec8000803b081400cc00d00321f5444a882311520694072801d0fe2017451980fd06da00dc00083af047e072201bc00110ce1ecc28f835b0a7500764118e49002220e200cc00d003a0e3c454801900861f143be80370f7d010e0008ccd18c2207428c851f047e0ebc21040198032333416587c5006f02dc3dd40199152055c00c401d80c2003400888a900e200743e087bf05ae0d4c17286ab03a217ac03e401d800201c40d28ccd1a3e20744078481020e23840c7400d801a00dc02a87f1000201c424f814b008603e40788839003a07ac07b84690a2e076428283d50289015627680ea806f00dc33f87d5104603940d2849f09da015201bc7d51046039401b805d800220e427488670fe213846ba80bf1182039c5918556806f00dc411405589d2293201bc4ed093e1f5407281a509d205fc5268653024d00360068005006d010e038849f029613b418a80f1005a292c2828517136211a408b80f6806f003400084ed093e0c540a580f1005a00dc01f87c10f76005c30b83d500d500fe0a580f101b613b424f831500e20694274853d0902293409a83d500aa2a5c211816b0bd603dc1e4403783da049a006c00d0cfe052c06d8aa30296036c276849f0085003600684ed0296127c01b83d501b600fc021c7bf033e2d2a01fc353199a23143e0403780022a1c018c7db03b2203a006c03f0296018401b803107aa03ec06983a90a02003428b403f867200dc00083d500c2052c0bf800d024e03d428b8657084a0ea40f881250746028c2bc8008806f1a14030807102fe236403e40298112191c060402782f21d4a006c17f00c2025400640218002198c2d780e7012e084400b8a771aea36dc05f84710dda01740d78cbf0489006e000835b130d0066000880f0f121efc3ed881d0422005c08382771ad637a4290829d0ea5005632b807916c10046195813f00c20a7c0bf80ab04ba02e467f83cd0446194c08f400f97721f92006c07300f9001e06487dc800300540088019001e05c409c80150b161a5c0038111005e00342898515000201fc0ce8b8f09fe25fa00ac00f02e204e400d801500ea14541b38513035620544bf401b802a006617f800e802b003c28a851302e21a5c061802f0222058c003818b15ea005400c8797060a1dda00cc0ef10ca0b1c00c82bb10060e8c1d382c3050602cc05e40158222164c47a400f802a003c008c3ef022208ec11f865d003602b40b1809500210056013800f1072219c3d9801507de08fc01487f1004221e401f884d0dca0d3402180371a1100fe1f78029004221e424484e5065e20e416b811100c6332401f82e880c70cbc16b83ef02220b9401fc1d100d208fc1b982d104d611340b185eb01d1008e250826b004603742264027802a0b840078063004e018c1f7802904de029c1a68e170fba1f8401f87e48053044408980a502fe054c205802904d60f1a031c35307de044411f837305a2236c0b18498807f1224003812b194a23146468c690a4e00ac35c812f0df21db41898065011e02c45df402187de001c08884f3021a041405a877502ba060c25083c901de055200ac00f07de001c095811100d60052007c021001e001c6f68015007e1ecc433884d028620643f8403f8d0a0084003800f1bda0054013819311ae09ba013c015000e01dc279810504de07440ae8183069a2bd46368154802b204c00a4021801e154c003400f801e20a44338661004e20f41ae80210fc200fc52d8812807f00940034021800e29a401040278cc2001c414891d05ae37d4409402190260b5c48e4007800e00840138095013a008411f80070b16384c003858b02221972013c11102c6162c094801b89422bd4062822d02ba2f7400d4021800e009c3e28063004e219c54380270f8a001c4098867004220f401f83510346053c4da87e0804f001c013847b00c7018c34b8187022205c409c858b010605c434b85130a2a000460e807f033a25fa041c171027230ec3f240638222037c34b8063018a08b40ae8bdd0a1e27ba031c11102e2058c2c58af50231009e00a8007004e1f5426088f70f7600ce3be80b6804f0054003858b0222009c0198095013a08ec5c84033834e213447b87f10b16044409c887901ca275c07e823b06da0e6419180cb0412087c03f4027802a069c0038027018e373401940279b9a162c088816306a6039417581d100fe0244081823b06da062c1638884800f001c0318867004e018c003808310cd018e04c8101004f009c031802f01361f0a031c0270222037c3df402782e204e401381a718ca00be1f880c2804f05c409c81670222037c0908163101e205c3ed80590912018c4e883cf175e009c01780e109760fa457a84f51885037e0b8816301be0612080c0070faa005404c812102e621e400a883905ae0fbc197848902021fc407389d100c62ebc013802f020e0cd41f484e7055905ce3ea810503a2057c41c409981060262098c1bd0f81020e041816b03a205c409c81310f821efc3e482d705ca00d4460413182e204e40b3813102be1f7460e882c82bf03944604131901e1f6c40b830503f6070c58f8291057e3742041c11102e201fc1e780830b3a04e40b38121026204ee3e087dd0a6220b2098c16702e204e41e7811102c6037c02c8305026205cc3dd87c9091205dc04f875c8263) (ReplayFast.packedGroup 6 0x4260800f0346069c4098789186a1054004837f06c23442007c0030982003c3ef800300220054009884c8023000c3c8883d102202dc008400f801e00040018015109a34441ab8137022a0314168804d1b49004e00080030c2e08c4022803f108d003e00184c1001e004617f8008801f000c2a884c08013000c41181a71099001e0018001104e1f7c0ac8810800b000c40b81a71081000e0018005001e0024003800315b200440258373047e012416884b48023001c0018373047e01241688e4308661d92004c0010006002419986170022005c2238cdd08c21e5a008c0130013001c01d800103b200240088c3b0f75004e0018333003d00461028002801f37d400140098006001c10287e48007000c01780090006003c00c8001001e001c56c879f0022002c009802d00661f52007c00900060cac0764009800600bc0018007071e006c0108009059600a4272802700021e7c16585a706a602dc2938c69191a1aa4007809f0fba190c05081be804f000441c84e10fe2186401380008053001c43c8851016e1f92004c00700120b2c011c00109ca198c3cf84890b4e118c1a9852718d23234354809f0a7a190c0cc86f3197a316a004c00710f205fc14f83530d560dcc2f5800905890086000801b0006001c1c78ad905961e7c0118021091200a4016cc1d001500a600087c10f763164013c2111aea29dc2e080268043001c3e4882d00421f92011c0070002169c3cf82cb08c60d4c0098ccd0a4e1aa46348c8d013e20543e08643033206fa00dc0010006001c1c78789102e203c2728489006204ac00d87db18b208442e0853d033214a43a9871911a637a416f822f021d006e00388170912139429e8195010100661968018802721e466687c880171fc466687ba801309cc0f988a08007000c00481e7000600240038ad901aa002c40a81a508f5002e00080070f3e1f2401187e480070024009800b000e000c003802c800700042d4866910261e2441188170f7e067c3ed80590d0a12241dd8b530a462ea400d8c590bde000a009c001000e0cb40298cd100262a1c43c89651129004e000881712ca2072005c0070012002c56c8029000e004640b804b0f7d00260008009006e004401e800700a2000430b800702e2030c28a8513002601e405680f500de021c0e888df096e00d411a806d07460b1a01ac00105ae005c46082e5006a1f9201ec337000205c428a829f02fe04f405d8273011615f40a4401182ae0044000849f09de0374003805302e2145414f817f01e604f4054808b096e1cb201bc001001200dc008800700a2000430b800702e2004c03c80f5010e07441e7813b000207640af87ba806f00240188007006e00ee4168c3b0f8100de16580010b4e185c11b8669000e0e3c28a829f02fe144c01b8489102a18e412782d2806f0e344bf4031800e205c61d87be801300240008011150e185c270402d950e21e43ea8c1d0fe10026004800700532a1c2314009800208dc3348007071e204c3c48823101e205c03386850b5a185c2448abd07762ea463184830c720d941b185ef05661ccc058854b0626000c3df4007800e00a40f38008805300240178001000e185c0008039023601c4004817101c2066c009844f15ea03bc5ff4007800e0054004401d8002169c30b8663034a13a45ef8b7506b618e200ac0df031210cc01640078012001c017400d893e052c1ea84ed18b9001e004800d000e005400e8001115219a41e180230efa05f2011c001034a318429e8b7506a900763dd86ad0fd5005634b849f0cfe144c28a80150cb9001e006838f003a000430b8007115204c40ec883310521e3428f835b0d8614ec62c816f035e1cf200ec00d0012052c000861700e2004c071803b080603ea009c0010a2a144c2718d92802300c4000400d801200340088001009e018428a80d70a260052006c17b00c201c427685130a2a106c03d40098012004c0cb80010026003444a8009071e046c3f8801d00460004196811b0031008e000882302361fc42d788670f6620e427082111aea29dc05f817902120a2200ec00109b6219c3d9835b14fd00660008379075e08fc3c3401380120ff400c8009002601c42798039003a0d4c12388a102c20a6c068885c803b01c452783af0d5617ac03f81d1198e00f2009c001001a1cbc004801d071e01c401c80231316004c5d18829016e203a011c03900e20d4c0ab823f06e60b440688bff09422bd40a681628027000410880170b5e1aac527898b0bd62e8c469830900fe0a740bc81d100261d4a00ec00d001200040b6812b07fa01c408d8039023a1f741a982d70d5617ac467807e801b00240068dd3107213c40388039029603bc583801d07aa008c02d401d8002046c0ec87f0801b0034004401986663374230844707950036085814b01b6127c038800d07aa2a8c068823f028900363428a870d4a03442f5815d01ed0026000800d0e5e006400487d51152007400280010fe2225441c84e10002041c10881a510ce09dc1848521026618643d640098002007400c800d0e5e01c401b814700021eec3be87c50f8204c400b823f06e6183c1a3818d0012194c0ad8028806f00140d288a90a7a2dd4630803709ba22b42908189015e010c11f837308660b443cb40438002169c00b821102a20a2a01bc00110b620cc3f58017006e)) (q (ReplayFast.packedGroup 5 0x3c000812d1c2e208a000c0010006001c11b883d0f22204400881710012002c0288841091231641b38815013e01e407a81990a12021c0e88141079e332461683128013000c002817100e200e40cd80e111a2146a003c001001a001c009834d002a006402987e509ca002400087e10f0206ac2d3834d0cc60e7c160839b052622bc00b87dd04d231141f68dc719050066002817100e200e407f819b01c2036c28d40158002001400180070356004c1a6839f0566003408d817f00a6006426b84db09ca21443ce801510e627041ea838d1cb214544bf4019800a000408d81ab0f3e005c40a8014802f0024000834d0e9a06ac2d38663073e0b041cd829305f20b5c2488bfd118a0b2c01581230a52084c1128719144a394425f853680270014000800703561f6c08d8815102d00360028001001e1fc408d8462800f001400080030fbe046c029800f109a1a5c006848909ca13241b3848d0a6a060428c83cf0962001c239400f801e0094002400f80021a8c33185a7001e036c00981ab06a20e6c40a839f0d560b0415c86330bee17bc3178b01148a306c5ef897502ea293c3c48c830125004e0028003102209bc4d1821b104d003e00786a300220af406c40118006137c408400f8002169c00784db09ca004c00688170fca21443ce834d002a09ec02b400f801e00440d5834e802b001400080411059004e002814b00ee1faa008c00510261e243ed81650119003e001800500021a8c3c888110fbe003408d8022801b000c00280010fbe046c420400b80061394420400982560012003c3d511c9001600480070356001400a87d51bbe1aac1cf85eb056609c40244009800e399c27481ab000a05ac00a8867001221e402482ef0a4a2f1c506805e8013000c0028015000e003c3728049052e011c09f84c2800b000c00381ab001600240b8809b019e0044002800d0fb62c241ab85150456144c16184d0801b05fc00640119626001a006c0710019002e00386a306a2399c3df846f0f9201c470b86ab001617ac0bf800d80c201f2004c0090fa9001e001800f0f8600442748007002a0212003c003000200443ef81a509d220441378c1d1082003442380cd000d0046001817f0026204400a884d0022011409f84330ef5004e00181a5199a21341b3881502f62102008c003199a33e4408400f8006130400780130022005400b87f1057a007200bc003001e13040d1801102d6004c3428351073e1a9c15982bd0bd607fc0b440138006130400781a30022004c001801510ce13a409b8115027e21e461a805f09f9004e00085a70c2e19a43428d1118120d7c1b08bdf06fe11ac3c640118006) (ReplayFast.packedGroup 0 0x28025000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467974 : (runProg 6 (evenMask 217) (s2467974,get4 s2467974 0) p2467974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h28 h48 h56 h58 h60 h64 h89 h93 h94 h106 h110 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u48 Z2435 48)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2467974 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4006 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,Z909,Z1822,Z2788⟩,⟨⟨Z190,Z4120,Z190,Z190⟩,Z1112,Z2011,(R Z3050 u124 124)⟩,⟨Z497,Z1358,(R u110 (R u101 Z2304 101) 110),Z3373⟩,⟨(R u71 Z733 71),(R u93 Z1591 93),(R Z2615 u179 179),Z3899⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4029,(R u1 Z36 1),(R u1 Z36 1)⟩,Z947,Z1865,Z2843⟩,⟨⟨(R u71 Z327 71),Z4161,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1161 71),(R u121 (R u106 Z2096 106) 121),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z535,(R Z1391 u89 89),(R u48 Z2389 48),Z3446⟩,⟨(R u14 Z769 14),Z1637,(R u60 Z2649 60),Z3918⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1889 101),(R u57 Z2922 57)⟩,⟨(R u71 Z365 71),(R u56 Z1202 56),(R Z2191 u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨Z580,(R u93 Z1493 93),(R u57 Z2490 57),Z3632⟩,⟨(R Z833 u145 145),(R u37 (R u1 Z1672 1) 37),(R u56 Z2666 56),Z3943⟩⟩,⟨⟨⟨Z160,Z4092,Z160,Z160⟩,Z1020,(R u101 Z1932 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u14 Z446 14),Z1288,Z2232,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨(R u14 Z655 14),Z1563,(R (R Z2563 u58 58) u178 178),Z3753⟩,⟨(R Z887 u22 22),(R u106 Z1753 106),(R u101 Z2736 101),Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4012 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,(R Z1839 u164 164),Z2799⟩,⟨⟨Z289,Z4128,Z289,Z289⟩,(R Z1127 u94 94),(R u56 (R u48 Z2028 48) 56),(R u57 Z3111 57)⟩,⟨Z509,(R (R Z1365 u28 28) u155 155),(R u101 Z2313 101),Z3382⟩,⟨(R u71 Z742 71),Z1597,Z2621,Z3903⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4036,(R u1 Z40 1),(R u1 Z40 1)⟩,Z954,Z1869,(R Z2856 u120 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1169 71),(R u121 Z2109 121),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z545,Z1423,Z2408,Z3500⟩,⟨(R u48 (R u14 Z773 14) 48),Z1649,(R u56 Z2653 56),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4073,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z997,(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨(R u71 Z369 71),Z1213,Z2201,Z3244⟩,⟨Z593,(R (R u93 (R Z1498 u89 89) 93) u94 94),(R u57 Z2503 57),Z3644⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),Z2683,Z3948⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u110 (R u101 Z1939 101) 110),(R u57 Z3010 57)⟩,⟨(R u14 Z457 14),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 (R u48 Z2242 48) 60),Z3318⟩,⟨(R (R (R u14 Z676 14) u46 46) u142 142),(R Z1577 u29 29),Z2573,Z3811⟩,⟨Z894,Z1761,Z2748,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4019,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R Z1844 u164 164),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z306 7),Z4141,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2050,(R u121 Z3132 121)⟩,⟨Z519,Z1376,(R u101 Z2322 101),Z3388⟩,⟨(R u71 Z749 71),Z1608,Z2641,Z3909⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,Z964,(R u37 Z1875 37),(R u56 Z2869 56)⟩,⟨(R u7 Z340 7),(R u71 Z1175 71),(R u110 (R u106 Z2154 106) 110),(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R Z570 u28 28) u140 140),Z1431,(R Z2432 u112 112),Z3519⟩,⟨(R u48 Z777 48),(R Z1653 u94 94),Z2657,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4079,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,(R u101 Z1901 101),(R u121 Z2935 121)⟩,⟨(R u1 Z389 1),Z1225,Z2220,Z3253⟩,⟨Z597,(R u14 Z1516 14),(R u121 Z2523 121),Z3661⟩,⟨Z864,Z1724,(R (R Z2698 u120 120) u124 124),Z3954⟩⟩,⟨⟨⟨Z181,Z4104,Z181,Z181⟩,Z1056,(R u37 (R u7 Z1962 7) 37),(R u57 Z3014 57)⟩,⟨(R u106 Z476 106),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2258,Z3324⟩,⟨(R u7 Z714 7),(R u93 Z1582 93),(R Z2591 u122 122),Z3825⟩,⟨Z901,Z1788,Z2758,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,Z1854,(R u56 Z2813 56)⟩,⟨⟨(R u71 Z319 71),Z4153,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1146 7),(R u57 Z2076 57),(R u121 Z3142 121)⟩,⟨Z525,Z1387,Z2382,Z3427⟩,⟨(R u48 (R u14 Z762 14) 48),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2645,Z3913⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,(R u37 Z1882 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u7 Z344 7),(R u56 Z1191 56),(R (R u106 Z2167 106) u122 122),Z3227⟩,⟨Z574,(R Z1444 u124 124),(R (R (R u48 (R Z2459 u46 46) 48) u64 64) u176 176),Z3601⟩,⟨(R (R Z808 u78 78) u112 112),Z1657,(R u60 Z2661 60),Z3938⟩⟩,⟨⟨⟨Z156,Z4084,Z156,Z156⟩,Z1012,(R u37 Z1908 37),(R u121 Z2940 121)⟩,⟨(R Z436 u89 89),(R u57 Z1244 57),(R u48 Z2228 48),Z3261⟩,⟨(R u93 Z637 93),Z1558,Z2537,Z3668⟩,⟨Z878,(R u106 Z1749 106),(R u37 Z2712 37),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,(R u93 Z1067 93),(R u101 (R u71 Z1988 71) 101),(R u121 Z3038 121)⟩,⟨(R u106 Z486 106),Z1341,(R u37 Z2287 37),Z3352⟩,⟨(R u7 Z722 7),Z1586,Z2604,Z3868⟩,⟨Z905,Z1814,Z2770,(R Z4002 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4007 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,Z910,Z1825,Z2796⟩,⟨⟨Z247,Z4121,Z247,Z247⟩,(R Z1123 u94 94),(R u48 Z2022 48),Z3105⟩,⟨Z499,(R (R Z1362 u28 28) u155 155),(R u110 (R u101 Z2307 101) 110),Z3375⟩,⟨(R u71 Z736 71),(R u93 Z1592 93),(R Z2616 u179 179),Z3900⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,Z948,Z1866,Z2845⟩,⟨⟨(R u71 Z330 71),Z4167,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),(R u121 (R u106 Z2100 106) 121),Z3158⟩,⟨Z538,(R Z1393 u89 89),(R u48 Z2392 48),Z3488⟩,⟨(R u14 Z770 14),Z1639,Z2650,Z3919⟩⟩,⟨⟨⟨Z88,Z4068,Z88,Z88⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨(R u71 Z366 71),(R Z1203 u22 22),(R Z2193 u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨Z581,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R u57 Z2493 57),Z3633⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1677 1) 37),(R u60 Z2667 60),Z3945⟩⟩,⟨⟨⟨Z161,Z4093,Z161,Z161⟩,Z1021,(R u110 (R u101 Z1933 101) 110),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u14 Z451 14),Z1305,(R u60 Z2233 60),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨(R u14 Z664 14),Z1571,(R (R Z2565 u58 58) u178 178),Z3754⟩,⟨(R Z889 u22 22),Z1754,(R u101 Z2738 101),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4015 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,Z919,(R Z1841 u164 164),(R Z2800 u120 120)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4129,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R Z1128 u94 94),(R u48 Z2029 48),(R u57 Z3116 57)⟩,⟨Z512,(R (R Z1366 u28 28) u155 155),(R u101 Z2316 101),Z3384⟩,⟨(R u71 Z745 71),Z1598,Z2625,Z3904⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4037,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,Z1870,(R Z2857 u120 120)⟩,⟨Z334,(R u71 Z1171 71),(R u110 (R u106 Z2144 106) 110),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z546,Z1425,Z2420,Z3501⟩,⟨(R u48 (R u14 Z774 14) 48),Z1650,(R u56 Z2654 56),Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4074,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨(R u71 Z370 71),Z1219,Z2217,Z3245⟩,⟨Z594,(R u93 (R Z1499 u89 89) 93),Z2511,Z3645⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1703 65) 101),Z2689,Z3949⟩⟩,⟨⟨⟨Z178,Z4101,Z178,Z178⟩,Z1050,(R u110 (R u101 Z1940 101) 110),(R u57 Z3011 57)⟩,⟨(R Z464 u42 42),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u60 Z2243 60),Z3319⟩,⟨Z705,(R Z1579 u29 29),Z2579,Z3817⟩,⟨Z895,Z1765,Z2753,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z932,Z1847,(R u56 Z2808 56)⟩,⟨⟨(R u7 Z315 7),Z4142,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1137 7),(R (R Z2058 u112 112) u120 120),(R u121 Z3136 121)⟩,⟨Z520,Z1377,(R u110 (R u106 Z2361 106) 110),Z3390⟩,⟨(R u71 Z751 71),Z1609,Z2642,Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,Z966,(R u37 Z1876 37),(R u56 Z2875 56)⟩,⟨(R u7 Z341 7),Z1182,(R u110 (R u106 Z2156 106) 110),Z3211⟩,⟨(R (R Z571 u28 28) u140 140),Z1432,(R u48 Z2444 48),Z3545⟩,⟨(R u48 Z778 48),(R Z1654 u94 94),(R u60 (R u56 Z2658 56) 60),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4080,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨(R u65 Z415 65),(R Z1231 u120 120),Z2221,Z3258⟩,⟨Z598,(R u14 Z1519 14),(R u121 Z2525 121),Z3663⟩,⟨Z866,Z1728,(R (R Z2699 u120 120) u124 124),Z3955⟩⟩,⟨⟨⟨Z182,Z4106,Z182,Z182⟩,(R u93 Z1058 93),(R u37 (R u7 Z1971 7) 37),(R u57 Z3015 57)⟩,⟨Z480,(R (R Z1338 u89 89) u122 122),(R u106 Z2264 106),Z3327⟩,⟨(R u7 Z716 7),(R u93 Z1583 93),(R Z2592 u122 122),Z3854⟩,⟨Z902,Z1791,(R u56 Z2764 56),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4024,(R u65 Z33 65),(R u65 Z33 65)⟩,Z943,Z1856,(R u56 Z2815 56)⟩,⟨⟨(R u71 Z320 71),Z4156,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨Z526,(R Z1388 u89 89),(R u48 Z2383 48),Z3430⟩,⟨Z764,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2646,Z3914⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4049,(R u65 Z69 65),(R u65 Z69 65)⟩,Z973,(R u37 Z1883 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R Z360 u136 136),Z1199,Z2170,Z3231⟩,⟨Z575,(R Z1445 u124 124),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3609⟩,⟨Z811,(R Z1658 u94 94),(R u60 Z2662 60),Z3940⟩⟩,⟨⟨⟨Z157,Z4087,Z157,Z157⟩,Z1017,(R u37 Z1909 37),(R u121 Z2942 121)⟩,⟨Z440,(R u57 Z1245 57),(R u60 (R u48 Z2229 48) 60),Z3262⟩,⟨(R u93 Z641 93),Z1559,Z2541,Z3670⟩,⟨Z879,Z1750,(R Z2722 u181 181),Z3981⟩⟩,⟨⟨⟨Z186,Z4113,Z186,Z186⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R u121 Z3039 121)⟩,⟨(R Z487 u78 78),Z1352,(R u37 Z2290 37),Z3353⟩,⟨(R u7 Z723 7),Z1588,Z2606,Z3871⟩,⟨Z906,Z1817,(R Z2778 u22 22),(R Z4003 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4009 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,Z913,Z1831,Z2797⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z4122,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1124 u94 94),(R u56 (R u48 Z2025 48) 56),(R u57 Z3106 57)⟩,⟨Z500,(R (R Z1363 u28 28) u155 155),(R u110 (R u101 Z2310 101) 110),Z3376⟩,⟨(R u71 Z739 71),(R u93 Z1594 93),(R Z2618 u179 179),(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4033,(R u1 Z38 1),(R u1 Z38 1)⟩,Z950,Z1867,Z2850⟩,⟨(R u71 Z331 71),(R u71 Z1165 71),(R u121 Z2102 121),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z540,Z1421,Z2394,Z3489⟩,⟨(R u48 (R u14 Z771 14) 48),Z1641,Z2651,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4069,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨(R u71 Z367 71),Z1209,(R Z2194 u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨Z583,(R (R u93 (R Z1495 u89 89) 93) u94 94),(R u57 Z2497 57),Z3635⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1678 1) 37),Z2676,Z3946⟩⟩,⟨⟨⟨Z162,Z4094,Z162,Z162⟩,Z1022,(R u110 (R u101 Z1936 101) 110),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u14 Z452 14),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 (R u48 Z2240 48) 60),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨(R (R (R u14 Z674 14) u46 46) u142 142),Z1572,(R (R Z2566 u58 58) u178 178),Z3756⟩,⟨Z891,(R u106 Z1755 106),(R u101 Z2742 101),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R Z1842 u164 164),(R Z2802 u120 120)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4130,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1129,(R u56 Z2030 56),(R u57 Z3117 57)⟩,⟨Z514,Z1373,(R u101 Z2317 101),Z3385⟩,⟨(R u71 Z746 71),Z1604,Z2633,Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4038,(R u1 Z44 1),(R u1 Z44 1)⟩,Z958,(R u37 Z1873 37),(R u56 Z2862 56)⟩,⟨(R u7 Z335 7),(R u71 Z1172 71),(R u110 (R u106 Z2148 106) 110),(R u110 Z3187 110)⟩,⟨Z548,Z1426,Z2427,Z3505⟩,⟨Z775,Z1651,(R u60 Z2655 60),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4077,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨Z386,Z1220,Z2218,Z3247⟩,⟨Z595,(R u14 Z1512 14),(R u121 Z2516 121),Z3649⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1704 65) 101),(R (R Z2694 u120 120) u124 124),Z3950⟩⟩,⟨⟨⟨Z179,Z4102,Z179,Z179⟩,(R u93 Z1051 93),(R u101 Z1941 101),(R u57 Z3012 57)⟩,⟨Z469,Z1328,(R u106 Z2251 106),Z3321⟩,⟨(R u7 Z710 7),(R u93 Z1580 93),(R Z2588 u122 122),Z3820⟩,⟨Z897,Z1773,(R u56 Z2754 56),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,Z1848,(R u56 Z2810 56)⟩,⟨⟨(R u7 Z316 7),Z4145,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1139 7),(R (R Z2061 u112 112) u120 120),(R u121 Z3137 121)⟩,⟨Z522,Z1384,(R u110 (R u106 Z2372 106) 110),Z3417⟩,⟨Z758,Z1614,Z2643,Z3911⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R u37 Z1879 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u7 Z342 7),Z1187,(R u106 Z2158 106),Z3225⟩,⟨(R (R Z572 u28 28) u140 140),Z1434,(R (R (R u48 (R Z2456 u46 46) 48) u64 64) u176 176),Z3546⟩,⟨Z790,(R Z1655 u94 94),(R u56 Z2659 56),Z3936⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,Z1008,Z1905,(R u121 Z2937 121)⟩,⟨(R u65 Z418 65),(R Z1233 u120 120),Z2222,Z3259⟩,⟨Z599,(R (R Z1522 u22 22) u29 29),(R u121 Z2529 121),Z3665⟩,⟨Z868,(R Z1734 u42 42),Z2700,Z3958⟩⟩,⟨⟨⟨Z183,Z4108,Z183,Z183⟩,(R u93 Z1060 93),(R u37 (R u7 Z1973 7) 37),(R u121 Z3036 121)⟩,⟨(R u106 Z481 106),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z2274 u112 112) u124 124),Z3328⟩,⟨(R u7 Z719 7),Z1584,(R Z2593 u122 122),Z3866⟩,⟨Z903,Z1799,(R u56 Z2765 56),(R Z3999 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,Z1860,Z2824⟩,⟨⟨(R u71 Z321 71),Z4157,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),(R Z2086 u42 42),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z529,(R Z1389 u89 89),(R u48 Z2385 48),Z3443⟩,⟨(R u48 Z765 48),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2647,Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,Z976,(R u37 Z1885 37),(R u57 Z2919 57)⟩,⟨(R u71 Z361 71),(R u56 Z1200 56),Z2183,(R (R Z3232 u64 64) u191 191)⟩,⟨Z577,(R Z1446 u124 124),(R (R (R u48 (R Z2461 u46 46) 48) u64 64) u176 176),Z3610⟩,⟨(R u1 Z814 1),Z1659,(R u60 (R u56 Z2664 56) 60),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,Z1018,(R u37 Z1911 37),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨(R u14 Z441 14),(R u57 Z1250 57),(R u48 Z2230 48),Z3263⟩,⟨(R u93 Z644 93),Z1560,Z2560,Z3703⟩,⟨Z880,Z1751,(R u101 Z2729 101),Z3982⟩⟩,⟨⟨⟨Z187,Z4116,Z187,Z187⟩,Z1108,(R u101 (R u71 Z1999 71) 101),(R u121 Z3040 121)⟩,⟨Z493,Z1353,(R u37 Z2291 37),Z3359⟩,⟨(R u7 Z725 7),Z1589,Z2610,Z3895⟩,⟨Z907,Z1818,Z2784,(R Z4004 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4011 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,Z914,Z1836,Z2798⟩,⟨⟨Z285,Z4123,Z285,Z285⟩,(R Z1126 u94 94),(R u56 Z2027 56),(R u57 Z3110 57)⟩,⟨Z503,(R (R Z1364 u28 28) u155 155),(R u110 (R u101 Z2311 101) 110),Z3380⟩,⟨(R u71 Z740 71),(R u93 Z1595 93),(R Z2619 u179 179),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,Z952,Z1868,(R Z2855 u120 120)⟩,⟨(R u71 Z332 71),(R u71 Z1167 71),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z541,Z1422,Z2401,Z3495⟩,⟨(R u14 Z772 14),Z1642,(R u60 (R u56 Z2652 56) 60),Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨(R u71 Z368 71),Z1210,(R Z2195 u171 171),Z3240⟩,⟨Z592,(R (R u93 (R Z1496 u89 89) 93) u94 94),(R u57 Z2499 57),Z3641⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1692 65) 101),Z2677,Z3947⟩⟩,⟨⟨⟨Z163,Z4099,Z163,Z163⟩,Z1023,(R u101 Z1938 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z454,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u48 Z2241 48),Z3317⟩,⟨(R (R (R u14 Z675 14) u46 46) u142 142),(R Z1574 u29 29),(R (R Z2567 u58 58) u178 178),Z3774⟩,⟨Z892,(R u106 Z1758 106),(R u101 Z2745 101),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,(R Z1843 u164 164),Z2806⟩,⟨⟨(R u7 Z305 7),Z4131,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1132 7),(R u56 (R u48 Z2031 48) 56),(R Z3129 u29 29)⟩,⟨Z515,Z1374,(R u101 Z2320 101),Z3386⟩,⟨(R u71 Z748 71),Z1606,Z2636,Z3906⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,Z961,(R u37 Z1874 37),(R u56 Z2863 56)⟩,⟨(R u7 Z339 7),(R u71 Z1174 71),(R u110 (R u106 Z2150 106) 110),(R u110 Z3198 110)⟩,⟨(R (R Z569 u28 28) u140 140),Z1428,(R Z2430 u112 112),Z3506⟩,⟨(R u48 Z776 48),Z1652,(R u60 Z2656 60),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4078,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,(R u101 Z1899 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z387,Z1222,Z2219,Z3251⟩,⟨Z596,Z1513,(R u121 Z2519 121),Z3651⟩,⟨(R Z859 u89 89),Z1712,(R (R Z2695 u120 120) u124 124),Z3952⟩⟩,⟨⟨⟨Z180,Z4103,Z180,Z180⟩,(R u93 Z1054 93),Z1958,(R u57 Z3013 57)⟩,⟨(R u106 Z470 106),(R (R (R Z1336 u89 89) u94 94) u122 122),(R u106 Z2253 106),Z3322⟩,⟨(R u7 Z713 7),(R u93 Z1581 93),(R Z2589 u122 122),Z3823⟩,⟨Z899,Z1787,(R u56 Z2755 56),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,Z938,Z1852,(R u56 Z2811 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4146,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1143 7),Z2064,(R u121 (R u93 Z3138 93) 121)⟩,⟨Z523,Z1385,(R (R u110 (R Z2379 u78 78) 110) u112 112),Z3424⟩,⟨(R u14 Z761 14),Z1620,Z2644,Z3912⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,(R u37 Z1880 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u7 Z343 7),(R u56 Z1189 56),(R u110 (R u106 Z2161 106) 110),Z3226⟩,⟨Z573,Z1437,(R (R (R u48 (R Z2458 u46 46) 48) u64 64) u176 176),Z3551⟩,⟨Z801,(R Z1656 u94 94),(R u56 Z2660 56),Z3937⟩⟩,⟨⟨⟨Z155,Z4083,Z155,Z155⟩,Z1009,(R u37 Z1906 37),(R u121 Z2939 121)⟩,⟨(R u65 Z424 65),(R u57 Z1239 57),Z2223,Z3260⟩,⟨(R (R Z625 u5 5) u29 29),Z1553,(R u121 Z2532 121),Z3666⟩,⟨Z873,(R Z1737 u42 42),(R u37 Z2703 37),Z3959⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,(R u93 Z1064 93),(R u37 (R u7 Z1974 7) 37),(R u121 Z3037 121)⟩,⟨(R u106 Z482 106),(R (R Z1340 u94 94) u122 122),Z2276,Z3351⟩,⟨(R u7 Z720 7),Z1585,Z2594,Z3867⟩,⟨Z904,Z1813,(R u56 Z2767 56),(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4028,Z35,Z35⟩,Z945,Z1864,Z2832⟩,⟨⟨(R u71 Z322 71),Z4160,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1151 u151 151),(R u121 (R u106 Z2093 106) 121),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z531,(R Z1390 u89 89),(R u48 Z2388 48),Z3445⟩,⟨(R u48 Z768 48),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u56 Z2648 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u37 (R Z1888 u5 5) 37),(R u57 Z2920 57)⟩,⟨(R u71 Z364 71),(R u56 Z1201 56),Z2188,(R (R Z3233 u64 64) u191 191)⟩,⟨Z579,(R u93 Z1487 93),Z2488,Z3613⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1666 1) 37),(R u60 (R u56 Z2665 56) 60),Z3942⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1019,(R u37 Z1915 37),Z2999⟩,⟨Z443,(R u57 Z1251 57),(R u60 Z2231 60),Z3294⟩,⟨(R (R Z647 u69 69) u78 78),Z1562,(R (R Z2562 u58 58) u178 178),Z3752⟩,⟨Z884,(R u106 Z1752 106),(R u101 Z2732 101),Z3984⟩⟩,⟨⟨⟨Z189,Z4117,Z189,Z189⟩,Z1109,(R u101 (R u71 Z2000 71) 101),(R u121 Z3041 121)⟩,⟨Z496,Z1355,(R (R Z2299 u46 46) u173 173),Z3372⟩,⟨(R Z728 u143 143),(R u93 Z1590 93),Z2613,Z3896⟩,⟨Z908,Z1819,Z2786,(R Z4005 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467974 ok2467974)
