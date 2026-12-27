import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2434379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654620758136) (lf 57349) (lf 57349)) (lf 483373) (lf 59930162274341) (lf 3244349)) (node (lf 14026940557) (lf 1477220814650114056) (lf 68727060930661) (lf 3211631)) (node (lf 11476967587) (lf 123709085556881) (lf 1085498367919587536) (lf 92369446043676)) (node (lf 1062944631225090188) (lf 68725987057741) (lf 14093884496544902398014) (lf 14228676692))) (node (node (lf 13221568645) (lf 17114325167) (lf 13208400242012121219110) (lf 3424585)) (node (lf 46731190542357) (lf 1679555) (lf 130307900350637) (lf 3408249)) (node (lf 88255274378863047984037892) (lf 51132995510293) (lf 13651140118577370775602) (lf 94569274638376)) (node (lf 16040583343) (lf 139103322218653) (lf 3350935) (lf 123158724870216))) (node (node (lf 79791760533807327459983364) (lf 1613893) (lf 136904835915945) (lf 3424597)) (node (lf 10404224882845128286226) (lf 7315628109) (lf 62129856929895) (lf 3473791)) (node (lf 15503532199) (lf 122060287918278) (lf 3080313) (lf 11543273516)) (node (lf 16174686383) (lf 17114603743) (lf 3375385) (lf 16107823216))) (node (node (lf 253959) (lf 125907571875973) (lf 9150666052578913616040) (lf 3514795)) (node (lf 6375612447) (lf 1712335) (lf 140203773452463) (lf 11274616856)) (node (lf 8560118009301034107016) (lf 14832853203) (lf 16980599019) (lf 647226)) (node (lf 3959840787) (lf 1013431976446263456) (lf 3424553) (lf 131956428636256)))) (node (node (node (lf 1335429) (lf 368669) (lf 1603340847750348836) (lf 3350935)) (node (lf 11879587985) (lf 128106595131529) (lf 68727060930605) (lf 3375473)) (node (lf 1351717) (lf 8265082710607389065360) (lf 1085498367650955440) (lf 13087506460)) (node (lf 4228259887) (lf 105181121517887267174711324) (lf 140204511707326) (lf 15435874371))) (node (node (lf 13221798021) (lf 12752126112) (lf 1071984270166999206) (lf 3162443)) (node (lf 5704491029) (lf 1925327) (lf 132507057823917) (lf 3506553)) (node (lf 95119098552453) (lf 1531274456545656852) (lf 1859795) (lf 109962437656616)) (node (lf 62125695688745) (lf 139103053652125) (lf 3490053) (lf 136352864600136))) (node (node (lf 110512261111941) (lf 46734143692805) (lf 132506789388457) (lf 3359067)) (node (lf 1286173) (lf 14832738501) (lf 69826572574767) (lf 11274616839)) (node (lf 1384489) (lf 15101272265) (lf 16711876792) (lf 13892943916)) (node (lf 11879686289) (lf 53332690051105) (lf 3490073) (lf 16913129596))) (node (node (lf 1695919) (lf 7822338331541218279556) (lf 16040960235) (lf 3424613)) (node (lf 53328528777241) (lf 1712209) (lf 9372022478413690945710) (lf 1597464)) (node (lf 129204361732267) (lf 16846151899) (lf 2072701) (lf 15301640250)) (node (lf 169328146415636) (lf 7181475939) (lf 3309867) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 1423205655862673436) (lf 1062977070778040516) (lf 3227973)) (node (lf 1812111379) (lf 8560262138234951729288) (lf 59930162339885) (lf 3482023)) (node (lf 3020234789) (lf 5704933395) (lf 974931) (lf 116558702215196)) (node (lf 7449468967) (lf 139103053766869) (lf 3162371) (lf 16643981379))) (node (node (lf 1122313) (lf 565315) (lf 132506789404901) (lf 3293515)) (node (lf 14228299908) (lf 1053962173398220994) (lf 139104127590605) (lf 3391869)) (node (lf 774711505958748292) (lf 990910679573217476) (lf 8523817079) (lf 123156577386536)) (node (lf 62125695639569) (lf 9298167940976408625308) (lf 3326221) (lf 14228774996))) (node (node (lf 109962438189188) (lf 97926090784102505085681668) (lf 136905372803273) (lf 3277151)) (node (lf 121506840682637) (lf 14832738445) (lf 110621361578709332567638062) (lf 13422362631)) (node (lf 1333091880732508196) (lf 136904298930389) (lf 8389615723) (lf 126455380754476)) (node (lf 16174686377) (lf 12986944728738600452128) (lf 3178785) (lf 125358553464916))) (node (node (lf 2214731785) (lf 12027628456416746422278) (lf 16846282987) (lf 3359079)) (node (lf 10625756950164884652048) (lf 53331750363153) (lf 1657386792662171728) (lf 14227767320)) (node (lf 3288703013) (lf 9224371956933029675162) (lf 139105000063196) (lf 16912449594)) (node (lf 1466535) (lf 15504023779) (lf 3244337) (lf 139653278580836)))) (node (node (node (lf 4630683653) (lf 1432179320012783646) (lf 1062975421309026468) (lf 3227975)) (node (lf 46731190509587) (lf 745551) (lf 132507057873125) (lf 3391859)) (node (lf 6778331173) (lf 1794259) (lf 1007667) (lf 131951865233436)) (node (lf 16040468655) (lf 139103322218709) (lf 3252619) (lf 17047249022))) (node (node (lf 22541666230281) (lf 1614019) (lf 136905372803303) (lf 3342673)) (node (lf 153933775577096) (lf 7315529805) (lf 8855504637150434525356) (lf 3359103)) (node (lf 56628003282983) (lf 990910679573102740) (lf 25233924214) (lf 136350717116456)) (node (lf 11879702701) (lf 69825498701855) (lf 3260687) (lf 15302516836))) (node (node (lf 112711552868493) (lf 125907840344261) (lf 9150666052579048063176) (lf 3408225)) (node (lf 990879889489084556) (lf 663631) (lf 132507192058031) (lf 15301640199)) (node (lf 6789194545579406164104) (lf 6376104027) (lf 8523833435) (lf 139649520484396)) (node (lf 483379) (lf 1013431976714764496) (lf 3326245) (lf 138552693194836))) (node (node (lf 5436088337) (lf 1646665) (lf 68727060930667) (lf 3195245)) (node (lf 123156108116112) (lf 101553901283135817486237712) (lf 1657386792527724592) (lf 16107044888)) (node (lf 130303739125901) (lf 51133398294557) (lf 16980476124) (lf 1695811)) (node (lf 2039993) (lf 15504007331) (lf 3473717) (lf 139653412798566))))) (node (node (node (node (node (lf 155653) (lf 139654889193596) (lf 155653) (lf 155653)) (lf 483357) (lf 1603340847750594628) (lf 3309885)) (node (lf 10805715081) (lf 1477224663142154248) (lf 62129722662989) (lf 3244399)) (node (lf 12013838499) (lf 132506252353737) (lf 1085498367919587504) (lf 94568469331996)) (node (lf 1062946280693858444) (lf 53332555702301) (lf 14093884496544365527102) (lf 15033983072))) (node (node (lf 13221601413) (lf 104465954111648) (lf 13208400238163494748198) (lf 3457353)) (node (lf 1677893637) (lf 1794253) (lf 139104127639725) (lf 3424633)) (node (lf 95119098552483) (lf 1531274456545771588) (lf 2056419) (lf 11274764328)) (node (lf 1450033) (lf 139103053717709) (lf 3416479) (lf 125357748158536))) (node (node (lf 79791760605864921497911300) (lf 46734412161093) (lf 128108608430249) (lf 3473749)) (node (lf 10404368998033204142098) (lf 14027432133) (lf 69826572574827) (lf 3506559)) (node (lf 11745419427) (lf 15101272277) (lf 136904835801273) (lf 13087637548)) (node (lf 11879686313) (lf 17114587355) (lf 3408153) (lf 16643981391))) (node (node (lf 385031) (lf 125908377247941) (lf 1925227) (lf 3539297)) (node (lf 6375858207) (lf 1695943) (lf 8855513644349823500462) (lf 11543085080)) (node (lf 32438747504683) (lf 16846135515) (lf 16980599003) (lf 1695802)) (node (lf 1466531) (lf 1013430876934635680) (lf 3457321) (lf 136354475212896)))) (node (node (node (lf 1597573) (lf 1024045) (lf 130307766132963) (lf 3547567)) (node (lf 14027071633) (lf 128107668906121) (lf 62129722466349) (lf 3408241)) (node (lf 2751766563) (lf 8855378520966094717072) (lf 1085497268139327664) (lf 109961632350236)) (node (lf 7449485359) (lf 123709890978005) (lf 140204511576254) (lf 15436636262))) (node (node (lf 73735) (lf 104465954111648) (lf 1044962122311188646) (lf 3195211)) (node (lf 5704425477) (lf 1794243) (lf 139104396091597) (lf 3539321)) (node (lf 125905692598437) (lf 119311307530437) (lf 1859763) (lf 11274936360)) (node (lf 26941055115281) (lf 9298167940976811344076) (lf 3514795) (lf 138551887888456))) (node (node (lf 110512261177481) (lf 55530236715013) (lf 136904835899593) (lf 3178845)) (node (lf 18143888236565) (lf 15906480325) (lf 69826438324327) (lf 11543085063)) (node (lf 26940786663461) (lf 16711950553) (lf 136904768684216) (lf 116559775957036)) (node (lf 16174686381) (lf 53332689952801) (lf 3522841) (lf 17046683727))) (node (node (lf 13825851536) (lf 8412634141899923931268) (lf 15906726115) (lf 3457381)) (node (lf 53328528777233) (lf 62128917192781) (lf 1974385) (lf 13422362648)) (node (lf 129204227498147) (lf 14967070875) (lf 8389501021) (lf 15435874362)) (node (lf 1515699) (lf 6778806307) (lf 3522861) (lf 131956697071716)))) (node (node (node (lf 1409359877) (lf 1564735) (lf 1062977070778040484) (lf 3293509)) (node (lf 1220629) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 3506545)) (node (lf 24741763391493) (lf 12470404363979179180050) (lf 974899) (lf 123155772080156)) (node (lf 7449600047) (lf 121510733455517) (lf 3187075) (lf 16644595832))) (node (node (lf 22541129293829) (lf 581699) (lf 136904835916005) (lf 3342667)) (node (lf 18143619751945) (lf 1679437) (lf 139104127590573) (lf 3416479)) (node (lf 1026915284114751620) (lf 990910679573217428) (lf 8121147495) (lf 125355600674856)) (node (lf 11215841098488869093392) (lf 1826911) (lf 3162383) (lf 15033172047))) (node (node (lf 1155085) (lf 97926681079912863791333380) (lf 136905372803241) (lf 3318163)) (node (lf 121506572181645) (lf 15906480269) (lf 132507192090855) (lf 1695751)) (node (lf 1333088032240467976) (lf 136903762026697) (lf 8389615707) (lf 131952938975276)) (node (lf 132503030800529) (lf 1585320401457348640) (lf 3211553) (lf 126458065109076))) (node (node (lf 3288473609) (lf 12027736546106338197510) (lf 9224444023324234498218) (lf 3457383)) (node (lf 10805813393) (lf 62127843385361) (lf 1657386792662171696) (lf 15033171992)) (node (lf 7315267629) (lf 1810525) (lf 16980590828) (lf 17046683706)) (node (lf 1564839) (lf 15772459235) (lf 3309873) (lf 131956831289446)))) (node (node (node (lf 78582687194285503361908741) (lf 1564847) (lf 1062977070777794724) (lf 3342663)) (node (lf 5704425491) (lf 876635) (lf 139104396091627) (lf 3424627)) (node (lf 55528088969221) (lf 1744981) (lf 811091) (lf 136349911810076)) (node (lf 12819226795) (lf 123709890928797) (lf 3285391) (lf 13422420040))) (node (node (lf 40133852274697) (lf 1630403) (lf 132506789404873) (lf 3227987)) (node (lf 1261025489527668744) (lf 6241755205) (lf 9298240007368015970476) (lf 3383707)) (node (lf 10847144907794593103878) (lf 14967054535) (lf 25233924214) (lf 138549740404776)) (node (lf 132503030849709) (lf 12913153249393756454942) (lf 3293455) (lf 15435874383))) (node (node (lf 95118293049477) (lf 112713432342661) (lf 9150666052579048063144) (lf 3440993)) (node (lf 990878240020267148) (lf 647239) (lf 140203907735727) (lf 16107044871)) (node (lf 8560118009301034123428) (lf 6241869907) (lf 8523833403) (lf 548922)) (node (lf 417827) (lf 8302034753247350751392) (lf 3211559) (lf 139652204838996))) (node (node (lf 5436219409) (lf 40136939708425) (lf 62129722712109) (lf 3244397)) (node (lf 1335331) (lf 123709085556937) (lf 132507192107241) (lf 16643981336)) (node (lf 792728653582860428) (lf 53332555767885) (lf 2089087) (lf 1597519)) (node (lf 16711622825) (lf 15772442787) (lf 3506485) (lf 136355548954736))))) (node (node (node (node (lf 286739) (lf 1024059) (lf 1603340847750594596) (lf 3326269)) (node (lf 11879456905) (lf 1477224663142137864) (lf 62129722662957) (lf 3285391)) (node (lf 15235063971) (lf 132505178546321) (lf 8892402629997261095088) (lf 10469457948)) (node (lf 1433647) (lf 68725718556749) (lf 14093884494345342271550) (lf 15301640259))) (node (node (lf 11074183301) (lf 12752191664) (lf 13208400242012120989734) (lf 3490121)) (node (lf 46730922074117) (lf 1925325) (lf 139104396091621) (lf 3449251)) (node (lf 125905424130211) (lf 1531274456545771540) (lf 2056403) (lf 11274838056)) (node (lf 26941189365801) (lf 121510330736797) (lf 3449251) (lf 126457259802696))) (node (node (lf 92918464454789) (lf 55530505183301) (lf 136905372803301) (lf 3490133)) (node (lf 1278107) (lf 14832771277) (lf 69826572574823) (lf 196615)) (node (lf 15503515811) (lf 14564368585) (lf 16712007896) (lf 109962706092076)) (node (lf 97318390276241) (lf 1144037465621479630) (lf 3424537) (lf 16644694136))) (node (node (lf 9961593105864873607174) (lf 125908377182341) (lf 7449976939) (lf 3375461)) (node (lf 1318945) (lf 1827023) (lf 9372026984762365821102) (lf 475160)) (node (lf 10994736874783114616866) (lf 14832853147) (lf 17114816747) (lf 14227767354)) (node (lf 417813) (lf 1859683) (lf 3522857) (lf 138553498501216)))) (node (node (node (lf 1597603) (lf 1024029) (lf 128108474425541) (lf 3178821)) (node (lf 14027202705) (lf 8560262142083443769540) (lf 68726792429645) (lf 3441009)) (node (lf 55528088969251) (lf 1728595) (lf 1007735) (lf 10469629980)) (node (lf 4228243499) (lf 139103322218715) (lf 140203706269886) (lf 16107044931))) (node (node (lf 319495) (lf 12349472928) (lf 1071984270166769830) (lf 3244363)) (node (lf 117108525670533) (lf 1925315) (lf 139104396091565) (lf 3187075)) (node (lf 125905424130181) (lf 121510330785989) (lf 1728691) (lf 13892911144)) (node (lf 62125695672361) (lf 8265136760400524181660) (lf 3547567) (lf 139651399532616))) (node (node (lf 92368641532036) (lf 55531042086981) (lf 136904835899561) (lf 3244381)) (node (lf 6241394717) (lf 13758931085) (lf 69826438291503) (lf 475143)) (node (lf 22542605918217) (lf 16711885001) (lf 2056315) (lf 123156845821996)) (node (lf 132503030833297) (lf 53332555735073) (lf 3195163) (lf 17047347326))) (node (node (lf 1187857) (lf 8412670172895966150788) (lf 16846266603) (lf 3506533)) (node (lf 53328528744465) (lf 53331750395921) (lf 62129856946257) (lf 647192)) (node (lf 128654538793122) (lf 14698569883) (lf 1711436586065690716) (lf 16107044922)) (node (lf 1515687) (lf 7181492323) (lf 3178801) (lf 136354743648356)))) (node (node (node (lf 2483101701) (lf 69823216705583) (lf 8707908163813707907236) (lf 3342661)) (node (lf 1677893651) (lf 647245) (lf 110016824881924623630434348) (lf 3539313)) (node (lf 55528357437477) (lf 1745107) (lf 1007715) (lf 125354795368476)) (node (lf 11879702695) (lf 139103053766813) (lf 3195139) (lf 16912449603))) (node (node (lf 22541666164741) (lf 680003) (lf 128108608659657) (lf 3211601)) (node (lf 153933775577108) (lf 5436448837) (lf 130307497500845) (lf 3441021)) (node (lf 1368103) (lf 972894631594852500) (lf 8523800679) (lf 126455112319016)) (node (lf 11216124826914795126800) (lf 69825498701915) (lf 3211535) (lf 15034081376))) (node (node (lf 9887797112474236461060) (lf 97926681115943859833552900) (lf 132506789159081) (lf 3342687)) (node (lf 720662262378037388) (lf 8707854109071898083468) (lf 140203907735787) (lf 14227767303)) (node (lf 1333091880732508168) (lf 1117015867454554312) (lf 8389615675) (lf 136350985551916)) (node (lf 16174686353) (lf 1585320401457250336) (lf 3326241) (lf 131955623329876))) (node (node (lf 5435957257) (lf 15503794375) (lf 1941613) (lf 3506535)) (node (lf 15100813469) (lf 62128917192721) (lf 13577312605488510795824) (lf 15301640216)) (node (lf 7315234853) (lf 53332555817045) (lf 16980590812) (lf 13422362691)) (node (lf 104465954128038) (lf 15369789603) (lf 3375413) (lf 136354877866086)))) (node (node (node (lf 9463472261) (lf 2089151) (lf 1892455) (lf 3375433)) (node (lf 15944596496389) (lf 12175328519692063703106) (lf 132507057873069) (lf 3252619)) (node (lf 6778363941) (lf 51132995625029) (lf 811059) (lf 138548935098396)) (node (lf 16040452267) (lf 139103322218701) (lf 3293443) (lf 13893173320))) (node (node (lf 40134926016521) (lf 1728707) (lf 132506789404841) (lf 3277139)) (node (lf 1269787) (lf 7315497029) (lf 9298226494919463764140) (lf 3408255)) (node (lf 11342766243) (lf 1827033) (lf 25233924214) (lf 139649252048936)) (node (lf 11879702697) (lf 15101321435) (lf 3326223) (lf 15436734566))) (node (node (lf 112711552966797) (lf 125908377215173) (lf 8855486620552901755048) (lf 3473761)) (node (lf 990879889489035404) (lf 778319) (lf 140203773485287) (lf 16912449543)) (node (lf 8560118005452542083208) (lf 104576584825608357357961242) (lf 8255266875) (lf 1597498)) (node (lf 417811) (lf 1013431976714764448) (lf 3227943) (lf 125359358771296))) (node (node (lf 82209907429036952849055752) (lf 44535120437257) (lf 68726792478821) (lf 3309933)) (node (lf 2617548835) (lf 132505178579145) (lf 132507192107217) (lf 16912449560)) (node (lf 1062946280693907620) (lf 68725987057749) (lf 14093884496544902529118) (lf 1695939)) (node (lf 16711622825) (lf 1876069) (lf 3522869) (lf 138554572243056))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959791645) (lf 1603336999258325028) (lf 3277119)) (node (lf 14026940553) (lf 128107668906183) (lf 68727060930637) (lf 3342703)) (node (lf 8338730055520019054755) (lf 132506252353681) (lf 1085498367919390896) (lf 10469531676)) (node (lf 3288719399) (lf 105181121531399715726917660) (lf 140204511707358) (lf 15302418532))) (node (node (lf 13221666949) (lf 12752191648) (lf 1071984270166999238) (lf 3539273)) (node (lf 5704458261) (lf 1794255) (lf 132507057823949) (lf 3473785)) (node (lf 125905692565667) (lf 1531270608053633044) (lf 2056371) (lf 13087604776)) (node (lf 62125695688749) (lf 139103053717661) (lf 3482023) (lf 131954818023496))) (node (node (lf 110510650499205) (lf 55531042054213) (lf 132506789388489) (lf 3539285)) (node (lf 1786011) (lf 15906513101) (lf 62129856897071) (lf 10469212167)) (node (lf 15503581351) (lf 16711885013) (lf 16712007864) (lf 11543371820)) (node (lf 132503030833321) (lf 1843297) (lf 3473689) (lf 16912449615))) (node (node (lf 1433745) (lf 8412670172896167502018) (lf 7449960491) (lf 3391845)) (node (lf 53328528793625) (lf 1958095) (lf 9372026984762097385646) (lf 548888)) (node (lf 96218878664867) (lf 14967070931) (lf 17114816731) (lf 15033172026)) (node (lf 303125) (lf 6913040483) (lf 3195179) (lf 139653010145376)))) (node (node (node (lf 13020446852) (lf 8388976669) (lf 130307766132901) (lf 3195205)) (node (lf 7674638256168252833928) (lf 8560226109437932765320) (lf 68726792429613) (lf 3457393)) (node (lf 6778298403) (lf 6107603027) (lf 974947) (lf 13892812828)) (node (lf 4228243495) (lf 123709890977949) (lf 1148555359906676926) (lf 16107724912))) (node (node (lf 581639) (lf 1597507) (lf 1071983720075411622) (lf 3260747)) (node (lf 10470203524) (lf 1925339) (lf 132507057627309) (lf 3219847)) (node (lf 125905692565637) (lf 121510599237829) (lf 137454121795762) (lf 116559507521576)) (node (lf 62125695672337) (lf 9298167940976811344028) (lf 3326217) (lf 14227767375))) (node (node (lf 109960827576452) (lf 55531042021381) (lf 128108474212521) (lf 3277149)) (node (lf 6241361941) (lf 15906611405) (lf 110620845065368920025317422) (lf 1597447)) (node (lf 26940786663433) (lf 123709622493385) (lf 8523849851) (lf 125355869110316)) (node (lf 11879653521) (lf 1585320401457348688) (lf 3277083) (lf 123159530176596))) (node (node (lf 2214731789) (lf 1630279) (lf 15906726059) (lf 3539301)) (node (lf 10625473221738958618640) (lf 62128917192777) (lf 62129856946225) (lf 1695768)) (node (lf 1417261) (lf 16846119067) (lf 139105067180253) (lf 16643981370)) (node (lf 1564851) (lf 6913024035) (lf 3211569) (lf 138553766936676)))) (node (node (node (lf 4630585349) (lf 69823216705567) (lf 1044961022799544484) (lf 3211591)) (node (lf 46730922074131) (lf 745549) (lf 110016824868412175078228012) (lf 3359091)) (node (lf 2751766533) (lf 14698586323) (lf 1007699) (lf 126454307012636)) (node (lf 12819243183) (lf 123709890928845) (lf 3227907) (lf 16913031292))) (node (node (lf 40134925950981) (lf 811075) (lf 128108608659625) (lf 3244369)) (node (lf 153933305774088) (lf 6241787981) (lf 139104127393965) (lf 3473789)) (node (lf 56627600613411) (lf 990909030104334484) (lf 2039929) (lf 131952670539816)) (node (lf 97318524526761) (lf 53332690034719) (lf 3244303) (lf 15301640271))) (node (node (lf 95118293082253) (lf 117111747322053) (lf 136904835670185) (lf 3375457)) (node (lf 990879889489084564) (lf 1695823) (lf 140203907735783) (lf 15033171975)) (node (lf 1333091880732491784) (lf 1794139) (lf 8523833451) (lf 138550008840236)) (node (lf 1466419) (lf 1585320401323032608) (lf 3359011) (lf 136353669906516))) (node (node (lf 3288604689) (lf 1035941177416278210) (lf 62129722712165) (lf 3178861)) (node (lf 15100813457) (lf 101553310987325458780586000) (lf 1657386792661942320) (lf 15435874328)) (node (lf 90673421184014633310388236) (lf 68725987057755) (lf 139105000063196) (lf 13423370312)) (node (lf 1515689) (lf 15772475619) (lf 3391797) (lf 138553901154406)))) (node (node (node (lf 11074084997) (lf 17114325167) (lf 13208400242012121219142) (lf 3408201)) (node (lf 1946361877) (lf 1695949) (lf 139104127639781) (lf 3375481)) (node (lf 6778298373) (lf 46734814781461) (lf 679987) (lf 139648446742556)) (node (lf 16040452263) (lf 123709890863261) (lf 3326211) (lf 116561655005256))) (node (node (lf 40134926082057) (lf 1859779) (lf 136904835915977) (lf 3391829)) (node (lf 50031738724379) (lf 5167947789) (lf 1957999) (lf 3441023)) (node (lf 11745435815) (lf 1777863) (lf 25233924214) (lf 11543199788)) (node (lf 132503030849705) (lf 140202833862875) (lf 3490065) (lf 16107044943))) (node (node (lf 139271) (lf 117111478853765) (lf 9150666052579047833768) (lf 3490145)) (node (lf 4228128799) (lf 909391) (lf 140203773485231) (lf 10469212184)) (node (lf 8560118009301034123400) (lf 14967087323) (lf 17114833147) (lf 13422362682)) (node (lf 3959840803) (lf 1013431976714698912) (lf 3309863) (lf 126458870415456))) (node (node (lf 10805715085) (lf 1477224663142154308) (lf 59930565189677) (lf 3162479)) (node (lf 87650737709102135901454371) (lf 132506252353741) (lf 132507192107185) (lf 17046683672)) (node (lf 1062946280693907596) (lf 53332555767837) (lf 14093884496544902529086) (lf 14227767363)) (node (lf 94905178124557991190806554) (lf 55531981545509) (lf 3359035) (lf 138555109113976))))))
set_option maxRecDepth 524288 in
private def p2434379 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181e30380648b731a142dc40d381a614f2467c4d7119e25f2069c6a10d6618fc35186a50d6a0dcc04980d30bee0c940848517030611d42b649ab82321d3a4d4c2cf0755269e174826f051d266614f82a7075526364c6899884db08e413649a58876135c28449a381ca08a24d0c8ad00d606e4114499f80620a4a4cec2750681178e0f485e302a10c7e28d831f080d105609583f10829266e17382e308592666284850b059e11a41584997897e15fa4cac36106be0d02459c5311165264e16482c50519264610d806a931f04740888732931b08e411d828c9317073c445498983e60562358c2e705c214222d1c5a30d61261e15082ab07550ec61f88426875f0ec415183ae91c70124471498587e225f20e0c50b0a0207540e082e700d5199e12386669307074c4c0c04b02bd16463568591000d184634e861092ff1a8c352868c92fb135c213497b87f214ba4bcc1c3044925de41c832492eb0e9c4b9c315066d18ce319829c92e304640ab496f862a0d1419948178d62205c29e496d85de15042d2c5a50d4525ae32d83d692d3029c05d428980420a2402749679126100a4b2c4c1103d258e1be832492c3145c192492f848e24ba4afc2ef050917de2fb863f111f07a428f83248bc7223c2f1495d869615224adc22312b307240dc806a902306cc4088064902b03a41eb45c58d4a17122e5c1e9102a15022d6c5ad0b95255e1a383328b6b16d403249559026187a4a9c3e7083d25461208280929f0b4c06380d8929b14941f182c30661252e21f8544913f227c2f1494980ba24aa2d3c5a70bc5251e22b8945869a152a4a1c4b711f125060a081f4927f14e444688c8927b0d342a445e18d4a178249dc2cd083124e62188412926f028448a490b85de0f5a316c62d0539168e2d1866b8d421502333c6670b461a8449b86430b4e19ac4858406926f0c9c28885388ccf18fc3338922926b21e448d49338bc61a442e3483b907618fa498c3730af124be1f38402925b091c204492b818e036a494c0a9124f0dfc48d492587ce12142024923880e146c1934921869a151248fc0e9016924761a587e69237091c1944919889a245e0fd8546922b03a4488491388961512488c03f0175243e0e18182921b1014485c50f0a7d22ce29987f8900f157c3cc85610f9a1dcc40388b2921304240f4490786aa0d02482c4370825240e0538326920314cc29f48ff83a2142a47ec4550a15201e3e687990406080438f8759100e12dc2bc48fb827a07d2317c2630831044e08981568b370a742cd862e91f301740c148f78a4a095c1a2833091eb00fc2a088ef91de02da479c54111e302d4477c6a90b9319842e448218a460fcc410857091db2364096815d0826105c165802104d123ae177828291d30fc413a8435085522c64588573059222ca473c4450a8d23761c888dc91cb0b3c23782b08c0f16e4342860691c704b40ae48e1811201aa46fc2630661237618b833691b70fc412e8435082d23660968265082d235e24d850091ab0ef418c834088e311c429741bf837e01aa469c49907e61042468c21d084e233e2918588919b135c44b48a38abe228a465c1d5038201aa314c5310a750666044819900d5164e2c98629053923261f38404916315e42ba849b095622c22c2c51f064d160e2c2850d0b05231e08c87ec8c831a9432048b9838622e2462c25d0821230e26284f09183148c2bb48bf8c560a7245ec55f0b1522ee1e0858a9173048c0ac48b7874e0c5419948b585f60f8a459c5611163158c15848af91422262456c21f00d5219e1be83d68ce3219c33848ab90720c9a454c1c702560582453c3f1082122962af85709147135c2c448a18cd614ec44fc5a70d4d227612e8416913717f40f4489987ce101a44bc21d0b1122560f48827080d224e33586910c85065e0cb806a912306f409f815e911f169c2fc488d902e199a445c1bd00d5222627c8409110f1a2c442c6b30ccd220e25685728b4b0f5c2d2865a91030c0c285487f8abe207243ec275085521ee1bf83288b9b1abc2e6487987ae196632c863e90ef070c0e8875290eb12cc2b945e78d5e179a439c8230d411e063c0800e90e31ec403546698d4a19a2437c75d001d21b60e8850890d715f435c865690d30b242bc48678d761a22432c4c70982218e032829d0b6a1abc3154861868e1522195c5290656105a42fc4450a8921761d3857490b7157c2b9485987320cca42bc4330a8d197e330865e90ab1ac432cc6b30cb1214e418868a90a31a2435cc6bb0d71213e35286a2909b20b434f484b898a13ca424c3150a5d211e1d38576908b0d1c2a5484388ea15ca2fec5ad0bf9210618a8340907f02dc41ec5f710771acc2e148398b5617ea34bc6970a4120de01880b8906b015c0c145bd8c36168603285a10b7920ce079806a8c8b03dc03545ab8b561912080c18302fe04040b648318d661ac2417c665105b1aec338482b8892074c0b080870a15166622985468b2f001c2cc859690531014413c5f9104b1a4433548238d6618fa410c38d073a0ac240fc007053a165c34e862c903b0e642b8481b860e074c28448198d62205e35986a0902b1a84409c6b30bed20462d986ad0bd9203e2b285670561203607a8228901710f40a0815e9013091c19142ad855a003a403c39507520ac21c1c2eb07060f5a402c25d0661) (q (ReplayFast.packedGroup 6 0x4542024a2b88d2138a514c88709e5289e1e28340944b02841bf832494470fc421984129443156c5054a1f8896251250ec4270856067c2724a1b8482101a50bca170dc9286604d80ab103d285e4f08a1584021b8a444c1ad090a0bbc4444a13848e101a508c8070ae9283e2618630941b0d3421f854a941714d4262857e9413091c491496b801625aa503c4ad0af11e2e005878a8bd31f142f449e588ea15e22f4c9eb13c9173e03285b90bd2173c0b280c303fd28161da83b910c5280e01c80ed0175280601f815693ff00d40a947978f6227ac3cb49fd8e921d4c25589e693f7029c10081e90e9204642bc85750e9e15842b184b113cf002c4f349f98362055a4fbc5750ac61ee44f5800d0cf127d6188832492ab07a44aa828493e7179431349e18dde27824eec76313b927c6242892c924310fc49049dd93d627724f0c9eb13c127be175886293db001c2f4816493d715d42bc85610ac612dc00549e98872151a4f3c00d0ca51e1e074837f0f0e24da4f2c5750af215842b184b70f15278e1a6870a93c315d42bc85610ac612dc4efc00d0d3127762ba85790ac2158c25b896b801a21ba45fc00d0cfd1e6601f88ea8f2f15d42bc85610ac612dc3c9c00d0f011e3e32883ba8f170034348478785de17144b54783835a13e23bec4f90bc21a323bdc2db0b7a09ca3bbc4dd084d1d0e29283328e4f0fcc297470983b607742cb46e9859e0b2c19b46cf87d21a5a35dc3b50c66166c2d9859f0d670fac34b46af8e66120439b46ad8a5a0cda352c70102321c52158c239066d09de171827684e70b6c139427185b609c2139c23304e509c61198270801b0034158400b80160ac2007c78f001d1a763c1800e8d371e5c00746998dd2003a348c793001d1a3e3c5800e8cff1c2400746798f0e003a339c799001d1986393800e8ca71d0c00746498eee003a31ec77d001d18ee3bd800e8c131b3c00742ab8556003a11dc23b001d08be117800e847b08f400742a18542003a11cc239001d08fe11f800e8b3f18242cf46058c1218122ecc6090bb1175630485d48b6318242d845af8c1216ba14ec653053901963298064800f194c00346138ca6184a189c69d0625177634e85dc8c331a7430c46318d5e22fa2cac6af0b29189635786788c1f1abc30745a98d5a16a2305c6ad0cfd179630585e48bd7182c2f545218d4a1482310c6a50c4116de35985b680fb198403e401b8cc2006a311c6610c49175e348868e8b7f1a4433945bb8d22188a1aec6bb06b903fe35d80fe8a431a6c29045b78d3214821aec64906b90c4e31d83128b6718f4189429d8c620a7207fc5d701fd01f62df807c80cb16ec03245a98b6601922cec5b700c9006e2d4801a800f1674003459f8b3e001a4edc3f10a5d2636358898c91db002c4764667814e199a315c2df0c5522c611c88b0929b0e5c4a64821847e20824c1c4551305105621b841491531124454489183ee224209dc02d02750c4e11a831289a30b7c26842f985b20be2129c23104a5133e16f84ce87770b741dd425584620952128c23104a1010e0158042808300ac0204273805e09ca138c02f04e10bde16c82f693b307f42cc419985ce0662470c2e511c109a611c826886170b84185430985c20c22271c2e709c50f1617283c484cf08e4133426b847209aa272c2e709c9139e17384e689d30b9c2744277847609da058c0b11361275e26289d587ce10824e9c3c107b9274613a8426939f11942be45b98b720192058c0b1139308143b140b18636034c05882288c0f15fc27981a90afa13cc07181b10433181c10c40b18436264402b80d901ba02c40638009004a0abc4e449cd86d6031a4e5c21d045116562ca8006939305b40bd4045808a05624e3c4f109f2130c0d88862938b05ac0be49c386fa205a4e0c6a7104a10222ffc6bb0bfd26fe1be81cc832f02240cb49bd87ea041a40bc8170ad926de1e083de935b009405849998a3a07a234bc6bb0d2d1a060b581068c570a74267862b0d5e1a024c3c6b90d3d034e10580d3120f081439f40d381a626c247cc5c3016923961b1835f0b15206616782d102fd203e29381f48ebb04a40ac40d381a61d740dc81c9040a1d8c035475d901a08141c783730ec61d744c880570dca029c0e68109030623940bd45a38a9e18a440c856c81a7034c0e481b90ad20c6c4cc806a87571b8408c86f481a70eac1b980d3044a07dc2d1863f840a1d9a2d1c6a3014e08143ad86cd0ec21c8c2a085a30d421acc31f89630a2e15b4243847913591a8e10286e4875715a418d899912b20dcc06989b7101e153c298853d040a1a8c350876d0e461a9435986b50c7e15b423a87670ad20c6c4cc898706e614dc37280a7039a258c194810902320c3412088f90ed20eac20d835f088e10c413b8906901f15a418d8999130e08a407989b500d626e426d8589101e26ee16282cf0a0d26e6102876c936f07dc11240d38ad20c6c4cc821d1322034c29889b5840a1dca4bbc0a7039917de08c87ea839b17dc35986a10a7a144c288897703d106ee0e681bb00d526ce254841a936308344d7c2050e0926b631f85f7064a045c0858311061e207a4bec31f06450ebe1d780648d0b0fc421745d180ca03bc1d7c5b30d5a17421b2c4a90256106a069c56906360ebc03380f30392015c06980d506ca0eac15282cf0201) (ReplayFast.packedGroup 6 0x3f60ab80fd02a9290635585ad0d3e1ae42988a88942f03a44794a0f827605524efc0fb0d35271e52d8a73090618c2425c09711e51e4e2418477080218cc2cf8311012e0c9a05fc7c9001a002c34d40038bc2000c3b285790f6228440ec86290d5617f4100874b09661f4408c81e90406024c388895901ba02fc11445eb8f621e4a001c003142d179e2b185610dde002c4ef40038bc2000c3b185750a4615842b1880712d614c429e86a70bae1aac2f2857913ba11d425584b10e7e1db43b481ad022a212c2798a0102a21dac25f875f026a299202ac4a50ae1000e00180551421058e1ac816280ab029c02a41ab8356055a02ac5790aea15842b180550b62081c4fe45b1895a12dc0bb40558af215d42b0856306b2058c23a8a4100aa27f21acc4a5096205de3e0800d0016003a0b1c7eb0f7212ac006800b0cf10156298853d0d42208c4e786ab0b5a28e434f86b91512156c53e88850bca17ac08a892311921014126824f0a360fac1f4832500aa0d642be8581042a133c34186870bba168409d81ab02a1015651c8375140618c431985b50b6206940b1805502ed05962568a9481871d4c252874e800728440538002817f015c4c840038a62150434f86b90ab629f453a86a70bae1a8441186ab0b5a0de451c8a890b42195405f85410d3e1ae42988a750d5616b451c8a890ab629f41bc85b50d42208c4e786a70bae296400182130af211d45538a0e800714c42a086ab0b5a1a7c35c8a890ab61a8441186a70bae28e453a8a7d06f216d444289cf016a271c28f8a5901d217345318003018629dc2f385ff0b0215fc0ff83c9098605940858976817f2a94109857908ea02fc553c1a304512a961dd8580817f28e42d086390b6a273c2ad84f909e60adc17b84c3122218c405f83ae9547043420249df8dde15842b189de81d703ac1eb4aa189f2283c17a85b486b30d6419283878b360e1a54fc03f02a52a761ba83d2953700ac05c43b7876e0f4a54cc2d905be13da15bc2b7056a0ca254bc5ad01692a5625987ea9527213c2a04a91847a08fc2974603835213dc27c819108020542003c0070c051ace31985930b3e18340ef86b304a52a0e16c82dd07a9193e175837b09f2078615e8328800b06a435385d70d56179401f82ef02aa064427b4003800a000c0f08a8a8b370c9415d8326870f166c32783868f1f0d643c743798a6214f435585ad15050d762ed813a817f0c3c05f837906b20d721ddc3590775273e11a8231064d271e52c8a7d064a0c9c1bd83cd079208c44e389cf0c612a3e3ac87f1151b12cc2bb4a8b8a7a1a84411869f14f61aac2d68a3911ea2a02544c55b14fe02d23c7c5b90f1d0d66187835906492a1e01c80ed0171298e5318097014a29e42ca4a6394b2298a03ec0ed00f92a161878375076a0d72541c039016d2a062d485b50c1a16541888325064e0aec1294a7f81be03842c043af875e03c253ec2df05ba15f253dc235046e1a5a03ec03903620bd403e4a7983be29e252ac55b0772295253cc10d07d60c7c34b4a77835a283c23d848b0c61283e27c84f305d6283a53ac55b042a13242bf4a6394c6147c0ef81e1064e093c2ca4a6394ea296c531892294eb043408d859506221a5c1ff832694e7296c2048a63849a18c2460c8c1083117862f08a630e7129be3968a6e8a43148435f4a6394c61c8a538c4830c5929be005800d0cc1298e0fc872d040208b44ac87208bc317843b88a630ffd29b6228894494d70bbc49a4a6383f21f2410085e30ead17862f08a630edd29a626285350af9299e2f4875494cb09d42174a638bd2294a530c0e9145d297e101871a94bb04bc0938690946728cc0f44a5b88ee0fa42024a59861e0dd41924a57898611dc2794a55842e1602529c2010ea929463e285790aea126c25585630f15293e1e18586949b096421a841080b3016408049fb8ac2127c2bb45e18bc21d943cb89f784021d2a3c9c00b0f25178650b85e113ee29144fd8111135611143a949fb814e27ec3b68451088a10e43af87690ed6091c1f38a4b880e19bc33685fd0b5607a428f890293f728fc0ec89fb0bf617240538a47149308043a24a47807e02da4fbca070f82253e0fc85e392b208b22f0ca17014e13ac2f185e11356253c2fd85f90b5620944fb81ad0e9e07e45048a43948615224fbca17014e13ac2f185e11356253c2fc85d70b4e29144d58151026a13ac2bc857508ea148c27984bf13ee28fe0fc893c93ef117421781f9067e15224a7c1e903b215e42ba873f0ac2158c10484b9129e1c122f0c5e3148a10cc2f081a3035a1cfc3a881d903f227ec11585f50426087435c89f68bc3291422580a70bc2044439f874503b200fc41f89fa93ef28843ac45e1948a10cc22589f70ebe1dac50085e10d1a212a4fbc1d913f617e42d385d714021e94425c5790aea11d442588068bc7029c51f84eb0af215d44ee84a3096e148c2a6855f100e07644fb811903f207a411682270bea068c0dc81c904261ae42f184e51322282c09a82e3085e1ef2522c1f90a8d290e1a68744917f002c45f4a41895a128c25b85750f82158c4f5800d001d26ae08889aa947f12cc2bc4a3d85fe142a51dc5fb0b56240a51cc02b016d28de0888a00946b20e45124a338bf628be2e480b4926f02841bf8a2f126d28c6442861e945f170c411891a945b))) (q (ReplayFast.packedGroup 6 0x1dbc3728a17813e285a5a4c2ef079d2aa61f48aa8964f149419b4ae1898a108248fc09f123d277657089dd16c62d224eec9dd15c308343b849dd8dca1a84411809f16ba0474087811f0e7e2b843b289dd0ec61b343ad876106e60e741c68325065225ac188830f049a2c9a5aec6a1110a208c35585fd03d22d7428e851f0eca1014192847512612d8e33a876f0a621dcc40384c096c30ed41e749a582a2227c29f48a39146232c4d24b5f86620ccc1208093133326642034b5d84122b8439f45918b221834128488d911a1012478c8f10a792d6e2038405057a09422eec5dd0b392d660c5818708412d5e087859696ab10c44534b53823210225a8c3a9169f12ac2bb4b4d89a60fdc4e84b4b84ea10b25a4c6750a7a1dba4d2c9a5060a22b25a3c07300ea13e20ccc21d044e06641124b4581ca23ca577c35f11ca2bbc2c3498588622612556c76315592d0e1e0858c92af0c544ab4b418882115c13b4b3f81ea08b259ec0a3012a165259dc109082d28c62018a3104fd214e2a7856d10a6230a2a5c4330a952ce60fc88608ceb19d43b887631362082c39f81f9129e22ae079899111552cde0fd8afa966b091c5724b33843a0cf42c54b3182320542597c241066d2cb626384f69657115c1a9854a965313242618862964f118c40f4b25804200a40ae4b2385de230a237c12900b6060c0bd846f02d92ad655a828496372c6c39f48558ada21541e74b218a6a13144a94b1f814e1b9258ec50f0a2a205a58dc127025e21ba455c9590449199e1238667021e240c28d830f11552c6617783d4962f04440ab4b1587660f52589ca2315fb2bf42084b11867e10aa32cc65906452c1e2ab8b06961f09fc20f882d0c3929c623b8a70961b09cc13f4b0b862a0cc2584c4c51416160c2ab8a04960f15644314b05848a09fa361c6bd0d861b0444286230bae101c14284f7021200c40d18158960715642be49ef85ea27ba580c09f12292bfe08c88c894330dd41bd8a1895fb00a41344afb8882151a57cc25315ef167c30a4af585de13da579c563072215d24a5c35312952bc601f80b88ce319c420f4aef843e138a33ac6750dc924d629285728ceb19d439181fd10c21d940538a45089a1da422b875f15761d9c229876d05de1d8c49b870501d20dfc49a493783fa222e49b89911116089249bc0f3039e08b233ac965069a0d1c3af8765014e24dc3828aef0ed2091c33a4aef95de15d42bc856315a52bbe3b1839507522b4c4b58aed8ac215ca49bca4515761d9c49b8769088a1e1c3b64aeb835a2802574c35112c92b9e201889306452b96053867495c70d144024ae195c227742518aca95c315cc2bc856115952b7e35585ad12292b76013823e95971d8c1c88aca95b712942b988b10a46104256cc44d0a8d2b5e2dd865c95ab049c09782ac95a71d8c24f84b112d52b461f8842a959f14b41994acd8ac214ba565c3a312d52b261a28334958f0d1c4204a6b8a220c4421185951497185c1384a2f823e07a20dfc1d3037d25960fc854891571e4c2014675823219d428e851b115607a2086cabb021919d608c8a4a8b7b108420f81390b7904363f2837f01d2028456487ef021a1cec22984570ffa29ac3d5410d8fca2b243f789370f5611443fe843f0fee03a4050810d158e2892086c3e70f8e1e5436e8511061e0c4451786750cda25942038403023604342418477103d25961f3824f049a259413886170b2a04344e349658846107c09b896495931f94222844b089a1ff43d587870e7516f62de8270958f2a5c323409d806a027405d4aaf88fe2aba562c1e304712b0e12e84170a520cd2428c57d10a213c226fc4df0b1117162e2865a9583072c1144abf864e20ee41d80b6957b100c28d8322957707e44ae486b90d60f3a55cc95d0fbd2ade4ae874c956b16ec321486589f213cc17a82eb10c92ace0fc821d044d2ab6253849912d52a9e0d98aad154e1d92558c311064d2abe1f48a2c955b08140d945b783be0fac2db41918322062c0a84aab89aa15942c34aa98c5a0fac2cb43cb87820f2a553c76304161cfc4ac80b0954b18b430c8270906b20d41114aa3910a208c127811b124517ce2da80650b2a17cc0da80fc952b17cc0da449389260a7433e4a8b898615fa53bc38514e7121c2b64a4185b20b741e749cb846a08c419149a185b20b7c278464f87d62a8a2f6c3f1086a104a2f0ca39139e218a2d4c2010e4106ce001872303661782260c21d11750f2e1a483dc83671cec0d987370af215d4255849b0ac629ba0d9c72f0dc2150435088230d3e1ae439d872d0d921cac50885310ab629d40538a410366080439089590452084c2c0899100da1e3a0d9c5410d5616b439286c90e56080426085410d42208c52c85310d3e1ae452a8a750ab61a9c2eb86ab0b5a16d42d485ed0366193c31884c309ee15f41e580b4898303b405a43798982107a001c5e100061bf43ec87710f92150435585fd06f2029c0ec820103d21d5c10181090232072c38e87ef045212a441ac8351321044e01a811286f31bf43ec85410d5616b434f86b90ffa2684298855b06f2085c52a8a7f0b021f9405c83b3007e0f741a487aa86f3150434f86b90a6229d42ad86ab0bfa1f1c05381d903d20de408b810b02322a2a4d0c80304021d5c3e489a10392272a532c3f50831298e01a811b02ad) (q (ReplayFast.packedGroup 6 0x1f343de858d1706148c0f9842e8a8714c45ff40cf8f721f0460485430f8a1ac423a82a70552033c4fe85550f9a24fc3de843b022a1e7429882e305ce14fc35586a10bca221451683e5085e04d46008152927f15543e68531022a24fa4e0c247138214fa067c7b90f8230242a187c50d6211d43e480cf0f7a2404350888515fd033e21d85550f9a14c4067455585ca0b9c5fc40cf8f3a1554577853b0aaa0a9c15482e105ca0a7c35586a10b5a20c42b6837307be039407a86ef117e00fc06780ba95df1e7436982d70f6a14e435586a1023217f444288310c9e1014204856d07d20ddc5778b690ddd30262a187c50d621f0460487b908ea0b8417385090346072c3a48115181a302c3de4c0d8f721d2408a82e305ce23444cd87cd026a14c44d24c0b97fa1ee2604c7c1054e2fd6254816517ea1f222a1c7c10a861ee4603c4451489150e2a18749180b14dc601c2010edd300601f86ee8a871ac43e082a706b22dd42a187bd167f10e4522454388ea300c2a782e3054e0aa417082e5053e0b9c57f86690d6a072c284820d117e150c3da856d06fa30022a1c2e105ca2cfc07a854307c1300e14f87cd170608145404c01958e1ec22aac2a705520a7c2aa896a8d631f0435882a706b227245ba4bf9843a1632358c72d0e921f0417082e703a21ac428487b9087a2fe43de4bff97fe1f321d8c2e305ce0ec25ffc55f17052ff64648bfb910a1a844804bf997ee27643e24bf788ea14cc29d86a1110a04744644bf584161d22358c44903a21ac2107c54f054e0aa417082e5053e15b41078373117e03d41ef4bf38282266a5f8c0f507420f7a5f7c373074e2f2c3d84a29945223225f6c7d1014e1bd25f5c1190fd124ce01f8155126602da5f4c0b10fc52f9e59a87ac97cb029c37d4be382fe05ec23a8109080917de2fb87368c5f049c25a862e97bf12845ef4be1896e128c0064bdf896a00325eec48108112f6e12b83a506612f6612f80ad06692f5e2088bd5805208e25e9c55f17a315cc1678574967b2a1c05b8b3d0b692f3e25985630aed2f365ae81e8837b029c51781bd03d12f2e0538324814b02945514097812e27d25e4c1b1035228125e3c559076a15f427683ce964f2c9c2bb489f8a82227c500424b807e150435586a10bca221450081531192102432781a904960d762ca835c921b19a4427890c945313145144a11874228425e2c24711110b1e28482c70a052f0e1238b649137226c3554bc186fa0ca25dfc05b03052ef64278538977716040c9857c9773208c4188b6c976f208c4474bb58932104a5d9c49b0ae52e6608b810b0b2d2e462538499017d2dd6257849d017d2d5629484109653201c56ec3910ae11aee53d86ba94d708d45354889822a222254cc56715b923b611988ec90b30c5442c4a818aca159c4b546bb85ba1aea359c2310d65181e53e8606939f273c540478f85ba1e3a432ca9910c929ae28d8a6a95df08c45cc4add855e2bba552c2df165127be16c89ee940b0b74502475d83ee1d72476c2dd1549222e2948adc8b2307dc445446f84621642004c00908dd000e0a4800291c7238c4764b2d886e2dd200fc1f7003d19ce0d48b2c838b12843394045838a01125a6c44f172124e61f88938950b15645424a4d87e229323bdc02f0ef527f61ac89fc93cf10ec5a645b1894a2d521acc4a30b61059624f835881870594061477787ee1dda4e2c74913cd25ae3b1896a8f171f143c5476f8cea1dba339c1271389167e3e6800b0ce50de618783110b3e186c319827106f12ec6043804c975f128c2b94bad85de09fa5d5c38b072e00325d4c24b023e101a339c7cd001a19ca5d3c1fb128d2dfe18a87d6839f073c5bf4ba58966060a592c7c502820fc43ae8437174a007c214869116ea13945928469083521f6056869088e305040f188fb07f2086c18a8471085d0c9e0538247064d011609480448ebb262c43e404980921d725c5c15f02b6048c348487d8282110c5c5887c954b0ed45524ba591f604945bc899091c7113c4714b8b8a5605042218b8a9747113c2084b89815a25d2568c43715a12d8e2b481b29123127c2b941bd821e2d8a00fc891027e06f45c4801f02b52e8624286c1110e230a589c3f1084e2874152846916252e26033804f112105765bc804f02b92b761988add06652ad655a8322924b0ea42bc46c383ea14b41a046c1823a24922dfca2107ce1b0436185bf171121e6074837f10f202844934b9f86fe0f5a5cec3b310d52e6e1f38a1297330914125881e972f153c2be4b95821a1f62338c67109e12e4e43086f082bf056c00f815e91f7078c47d4b91809209841474b8f840a2e361008756971707d40af804b13212e2609a89d4970f087c26d8588970b0ee42c049d78a6a275a5c1c2e705ca161a5c0c46909d12dfe02581609163129445885730a461062143c429050e10ba42cc34310b12df61df85670b1509b6010826c96f7078c11d4b7982b602140ae4b778152027c378447188e213925bac3f1025a049411d842a917f1c3c45f46598cb20f3a5b9c7c5093e12c43c54b718f8a12ac24d878a9697110c5a5493b8966216a169c2d312752dbe00580ae96db25842b64b6b96d207a400c859096d304640ee8b67812a07a25b2c3270a36100a5b1c4010f260c3c1934b5d8a261474446c88d0a7d27764ee87670cea) (ReplayFast.packedGroup 6 0x444298848f0ffe14d43fa85f90b4e20943028a010fda1fd43d482bf04ea0d2421a814511aa1a445b98261114d18160a4850f166a1ea402687fb0bd3121451645c18bd20e741c6878b0ac22eba2dfc5310fae123c3ff80a70a6a1fd40a485110a261dbc100875503961fec2df8bcb0c8e17f40f48109118e0fc425984190bda09043d4803f05de2ad22dfc01103721f5c1b9837f036620cc38d448f8a620b9e102876e84b700444ac404d84ea0d2421d89e706062354173878b0526096c16488b5010601321d8c859004e09d412b869111aa1e2c0f183f915990b9e21d830305190b8e01f82e285cb2cd43ea42e38a22029c41d8bca85c30abc1c8829e83e31fd45bf87d70f5209d40f88841144e0da41af852f06620ccc16bc0271589030e061875709521ff215fc7f50f5223a43f642a9907a07a2153c7d70e360e9c3ff429f8fb21c741d28393017d09ee1d38391074622fa125c50f16b507c61fc852904ea0d144208a2706be222a075c6a110461aac2fe85110a26029c48181e904822cea03ec7f503f6246422b88610fd21e9419387d2803b1fd422987f28023004400e87c5127e14d403e401d8d62004600887c5003a1502067c92f110e13c2008c93f0022033c0fe8afb0f7a251c4ae8ad90f3a1ed43dc82ef01d6084c4bc8ba10e9103ae3b180cf127e00440fe8afb0f7a131417182e5158e25743d887b5048e0bbc2df401d803a1d8a029c3730aed007600e87c50d42221441186ab0bfa004406787790da60b8c16b82e503fa2bec3de8919148a1ee422b879d158e1ec4377892f03b206f200ec01d00a608743e640db85ea03aa029c01d04261a8444288230d3e1ae44e487c90022033c3bc86d305c60b5c173876314421ef402980db02821ee4221848f085e1e741f286ef1752080c333870f10ba1ec2034c6050421007629b869f105a27243e48011019e0b8c17082e50b8207dc3e688fb04961ef4262801d0a4e14940fa8763026a27543dc8341040618f43878b4d17e20d541328b88803b033c2e087cd002207dc12587bd098a23ec35088230d5616b434f882d05c60b8400e813513aa108421287b907ca146c37781f10c7a14bc5a683150f3a1ec4053890304f602da00ec0cf0b821f3400881f704961ef426288fb0d42221403482a902da18f400e87b9025a033c4e487c90d4e175c35585ad053e068c42184f2853f00440fb8159044600c407280b90ddd007600880cf07ce1b043a481c302522f8c00e81588497004417182e7028207d4295842e841f070c05841818902270a0bdc2ef06fa214a03ec07d0f790046008872c81b700445f9872c80a70044029872c80fb004439681410882266a029c141086e266a008c9c9041e1f143e4824b0abe1f3429880cf0a461d8c15382a905c20b9414f86ef0a821a7c35586a10d521ae42fe882314ea080c0ec8201117e1d245f887b514aa031c00880fb00a607a408481190f7212cc20c82410af20dcc1d383290f61014e06787790da60b5c04980a7014602543d88597074e167406d805300f900462af87cd041e1f1429880cf0a821a7c35c876314aa1aac2fe82010e920a7c15382a9040622fc0ec8a750bca16b429187790da60b8c16b82e70c7a05ec0088135085e1ef409b8a87167a16740a68b670b2d05ee154806902da0a9c063863d00b605ec084802502a2036c0d1856f020105ee0c0817b0966068c59887b884971bbc5c187cd019e083c3e287630a62150434f86b914ea1a8444288230d5616b42fe86a90f921de436982d7054e0aa417082e5053e080c0ec8201117e1d245f887b514aa092c1b983a717de1ec41888977014e2e64501859c8497083c3e280cf0ef21b4c16b8a8d0f7204645b481e9014e028c1d88b530c9e092c2378597057e01f42ce46018c0208422eec1191799171e2ee813a8b830b94173858c8763033c23a84810aee1f22121cb990c59083e37789650486084c49f80cf05c60b940fc8ac715760d343d887b50f3a029c177803f166a1ee410787bd076207d409a8933034608921d8c0cf014e149c3b18205016e1f242e385730bae11d446140ff87d603fa121c96505c60b9456387b10dde029c49f834d06961e743da803f166a1ee410787bd016e033c26282ef0ef21b4c2e085c70d7216ec2eb858314160a1457a855704862f22107c4330761033e3e0820f05ce0b84067850108a61cb45df87b908a21e7417182e50dde2b1c59a87b097eb0e9c2bc4bbf8f82083c17382e1019e1114280420f841e033c3e082e105ce1402107c0cf0f820b84173820f0e5a07442834aef82522efa107c20f0f89123e17182e70a4610ba107c6ef041e1ed424787b1019e029c5778749022226fc3e48b17926225da577c0cf0f820b8417385558396141a2a1c0e50169123e3bc86d305c60b5c1728841068a1e7401f848f0f92150447a86ab0b5a179454380b901ce0254051820b0be6079c0ab818702a5123e01f80cf0f820b8417385430a0e14fc0d181cb0d561d242f28b16841f1f0417080cf05ce141c0e587490d621bbc15382a905ca0a7c29f86ab0d4217f4411820f0f922fc445f857906e60e643d880a10222223a107c6b10a7e1a8441886ab0bca072c3a485550f9a068c107848f0f72111c3ce8175807e05d40ab493f8aaa1f32067c7c1054e2fd406746b185c60b9417385310a66)))) (q (q (ReplayFast.packedGroup 6 0x1f262af885c8f8b263c4d587208ebb0c54571401180221d723e0c01117c11ef60088bde8f7700445d547b9802220d23dac01111611ec600889368f3b00445b74591802216423c4c01111551de600888328ec7004445147498022253a396c01115b506fe00881be8e1f00444ad45e38022178a005c01100151bbe00889ea801b00440064667802226420cbc011032d191600888ac837700440dd46418022232a301c011104111c6008864480d70044035433f87e212a446242898eb2082c401426182321204202413384061dba00ec531003a04cc0f8c2e70ffd0086010826a82bb10dc0ae41338a62007429a87f504c21ce40a0864102661fec21e876f03a22e2c52941338a62007429a87f504c21ce432081330af613ac59287ed0022029c298801d0a6a1fd4130873902821444289875d13161ea41238327157e191c01885fd12120562099c57b0a6214d42b4801d0fae07c413c87f504c21ce4301864102660a243fd4133828210f40e8815d02b62e2c0af813307f22c42144c531003a19043b785350fea098439c86030af61f5c27581410402080c3aa871b03860cfc5c584710d22011409480ad02b20a244ba46418a62007413081f70e71180e298876f0a62007429a87f504c21ce40a087d703ee15ec2b481f104f2180c3fd843d03a2202c0af804f010608b2301c531003a1f5c130873903ee15ec29a856903e209e45bf87f509d62c9410187ed0fae15a415383310762009c1358109023a0b2c166890f0ea9009e19880270665123e008898a80fb0e441d1878a803b14d4301848f0fee14d43018965069a1e941a587df068e1f4c3c487bb04c21cd429885110a1e1bbc00e844d00fa0bbc3f486430c82091c2dd88250cb609fc201827308ea120c23b86170cce15e2377c5350c06098448b87348c0725941a58b370c060984369c73b0d8308143914603966e180a0aec3f1165a238c0ae460384c21cc4301826112ca0d3439483470e5e144428782ef03f2151c2df8327048e21e43218701104a100c23a89e5124a15cc1ca856114dd0f3628980a7079a14445e546af8a22143c39787290e761ccc35786b1864e091c4b34603967e1cda2f9c2030e4516fe22084330e650b96220843f0e510986247826085c7055c0a98187150e02e407385f284c30b8c29885bf0ff60b944638261063614d42bd85130ffe07c452882a70732027c15487e28b7f14c417382e50a620b8c4638261063614d42bd851303e216fc1a187e30c060a9c04f82a985522452301c57b0a6214d413082e303e216fc1a187e305de052417284eb04f2118401f87ff0fda231c18d8b7f0fea143c2898603080e10141208475066e15dc04985230ac207a450e85fb04de188c3cc46038a2619bc33685fd0c4607a41428093048225ca2dfc53104c20b8c3ff82e50fda231c18d8b7f0a260ec41538399013e16fc3f143b18a1e144c1988603066507c63ff831b16fe1fd43d4834503e20e641d883308c07024c12088948b8307e442245bf81d228ca172c5310ede0814298876f05c6098418d87ff05ca080c153454b8ac2158c3c542e58a621dbc29a82e30fea0fc4130831b16fe294c2598a8d13f6158c3c582630c5e0cdc46080250d210b8e59c82618a6a098417287d303f2029c2a587e9143e2ae43d2803f05c617041b987f70af212cc2df81110ea1152e59a8a3f0f490b96130860305ca2aec3e742e584c2180c0fc877f0f5e0b9429a8531141a1e7c01f82ef0a961f4408c82e70fb2181431386630cde23ac14282d314b609cc122874b0c2e1e5c333c63106e62d82302c1190a2617f42f281e912e2027c0d18711045a0894079821b10e1152e2bd826105ca13ac0fc8a0d0866152c19f8b128c070b9427582610af6144428980a70c060fc4219860504ea28742138469144610440848241147607a2302c60304c210cc17284eb0af62c4c0fc833f0a95180e13086031242181231ec50f0a260464240882903d118161308605166a2aec3d0460584c22aec3ee46038022029c17282610292144c30181e9023226ac0fc8a0d0f461e1c35285c10fde0b8c1b988ab16c5180e1e380a704c214442fd85f90b9216ac412896317960dcc49080a70292169c301891101ca2d8a301c50f0f4604642f4c9e50809169e2d387ee85cb14d417282608b830df417145bf8a2620fc0f445a78232144428980a7166a07a43d587a10bf616ac4b143cd907207a2172c2e50fa61fcc4b281f911ce0d343f48b350f490b9649081f9148a215c21c82bf8fd60b943d342618a6a14c42bd85110a261fd43eb80a7091e1ffc1308755022207a42fd85f90b56169c4128bcb12060dcc12082bf0fda0b4c52887fa85a7143c2f442bf87e227ec2d887fb035a28043d48275086a2872130c2bf0a62123c3ff85350fea098408488c707e212cc20c85ed0306008c169826884c314c43eb848f0ffe029c288851303d217ec2d58bcb12060dcc1208a070ff609843f684b314ba2302130c5310fae09843f185110a26029c0f485fb0b562f2c2cd89030bf2175c41285a70b921f0c52d80b514b2280c07383cd0c061782130c531091e1ffc13085c10ea90986298848f0ffe029c29a87f50a22144c08881e90bf617e413085ab104a06b430287fb0fda16c41208902857f14c43eb80a70a26068c2df87e304b61d5408881e904c3) (q (ReplayFast.packedGroup 6 0x1a6c3178b8c81ab22c444980d50a661f4c12582e38fb2098610287648497087444b858b17a213741e185ea81ab224c29980d505c6092c10687168497224c06a84d505c60984458824b119a1f82130c20d0a821c54350888504c10b8e26a80d51162224c29982e30fbe1f7446687e104c2221433542e389aa035445888930a660b8c3f4821d041615043a886a1110a09843f98b8711450b8e44980d509aa22c4302824b849623343f585f70db61efc3c687a70a82082c2e5803f0d56028c04a85ad0bca0b8a125c50f04f20d1413a888710821fac2fb83b30a82172c35586a10d52028c2d688850cbe2a1c12584050c1e12342b5863505f20f3a302c89301aa13542a086a1110a098418a8605115a1e8a302c8930a821a844428261062a0d145ec867903c625ea26ac0d509aa26c22d3c20d0e25135606a863f01aa22c444985330b4e1abc3f9821d112e162c26a83c30c0a1e942a086ab0bfa16b43fa809304c625cc1d2868e84c709941318829801a08e23fac51303d2244408880e515821d42302c21d0b160f0c18a834515c6111c43c86048d5f23344dc45a79126035429985a70cdf08143b545a79126035414883fd062a163e45680fb840a1d7a002c6a90c461aac2d680050b4e1e6206ac8b1112614cc2c7866f0fca1fdc3f788cd0ffa031c2e5809f0e39031e06487ef02320c5429987f70512143c27585410b961aac35086a9012617f444286230cbe0b4c20384050eae090415e80c70f5611843cc826f0eee0a7c19b40c78482046428980c90dba1e5413c834504ea2dac420833901f60ecc1e18373053e0ab41e9805b01ca031c06a466f9126143c289885d0cde1c4c3ee809f023207a42fc8825080a11d441a466f90ba19bc2a086ab0d4216b444286af013e172c48a87a28d5f143c3fa88290e2919be42e85330cde1fa438b809f0b951a3e006800b0d1d19be1a2827510820f0c42e83150a821abc35586a101d217f444288cb0fea1c541d18b5e8b1f22c4449858f0cde20f638e87cd84061dc2337c8930a6620f433787cc907b23543ef83f1062a087444b852f0b1613740f183c3107923561d184b111491f3629985410d5616b42ba83a30722235438b80e90f992356465809f122a2346101875e919722fc45bc4dd112d19be29988b70fbe0c5457183910cdd22de29985410d561aa42fe88b70e2e027c53048b784ba144c1f888db086a042446281e9093e12c4049809f11ba22fa2c7c533019221743f287f7043a0fc414883150a5e1eac46681e30ffa1a6c1778265015a0cdc1b9829f09ba163c2a083b3116b1aa432f83ce916300743ed8827904e201c45548ad8a821aa431186a110621aac2d6803f0a66143417780050f320a1413982410c2e183c2d3809301460cdc12a8373057a15b22d3ca030b4e2442413c01d104e22ae4da880284c3143c1304827803a21742ba8bd10ae60e4441348938512007440087e3112622ac2af81f09157029c14485110a1e144c45587ed118e07a42fd85f90b5620944b18bcb0ffe17a61b985e891570074144880103e215d442d887516e61d541ca82090e35228e3bc8ac091270a243eb889303e1225613184b50835224e00e82891002157c42e885b10e21c6c25182090ea9221e13a84d70876234243cc1d5060a2632438c57517a20e443c548598692267241cc4a50ae520ce223872c8ff3135c21889850a0209bc17482828f6314cc3e987e9014e172a148c31504ba10d41a2827505220a345ec8bb08d63003432446af862a143c47985410126027c35088b7066a221438a86a5143519be13a8345062a09745718435066a0e8c1d387770f39172e28981190b951816322858909b601aa172c73b05ca1eaa144c01d03f21524144819512390b963f78b350fb10a26172801d03f20a240cac21d1566089404481990a4e07d40ca806a8333066444b428990060a24106871f08af1e243a442e5803a0b9459c88070ae611d42ba8bd1078e07e428884570cde18142cc86af15321ec41d646af8ff21fc43ed892f11260c9a302c66f04f20074403857303f2151c22e8605107119be00e88070aea0dcc5e8857303f22b644738875093e16fc54c85eb14de0f344e245bf803a1cf43ed8759079b04441e64457803a201c2ba8bd105ca0f1c0fc8547167216fc337859908ae1eb454c8591075919be00e88070ae607e42a4854710720d3422e860589f6225a2dfc8070ad2151c29b844b180620ca2d3c0e70ef50b960fc8547087e215c21c84410a6e0b9459c85bf0d5e0f1c01f82bf0c0a0b9c2d346058fa21f6424086048b7f2ce417281f90a8e0074403857308ea19bc22085110a1e16fc358872e8cdf0074403857506e615cc23a81f90a8e110442b82e516722164288803f0c0a029c5e586470b5a24440728ab28c0b143c3e88119080a181433748598e7a1fc459a87da904f1c7c2cf820909461d62172c1f90a8e10fc42b8439003a144c17287ad0f4e1e8c08c8b390f3e029c31e882703d1214e403885c907f1f7449787de907b002c34e483b8f9e0e84388483983f2152400e873d0fe221841a68be70fb520ce3d588750e89208604982411041209e4138832906b216c3f248338a1e1eac3d18829880a11d442d482186e60ce23fac1190d4a1f243f747cd8f4a1c5c04f8910820b0cbc20d8411020a14ac1f9800b1521) (ReplayFast.packedGroup 6 0x1f7e0698aa68b4f169c00285cb8d461bf22d3c5cb0abe001410e83cd0b4e2f44282c00b001a1a62043c0870a09171e01685c68cd703944b6463d840a1bf22e5c1950a62001437f4195800a065437d45a78ace169a0eac1d50a1510e6132812f08310656002843903f206542e54439800a07e442b886112ca0d2c1a686f30dea1bc437584390dfa0df43358643104a2cdc1d5863c887300140fc885712ca1bd443086f1069a1bac123834b0de614442a38afb08721b841d586f90c7a222433686e30b560c8c1b989e08fa7159c52743cb87961c6a3ddc00b001a19e23d8c2ef146106fe0df880a8f4b0234281473589661062393c14508551b0639382628cd71444404463f886e238a31ec50f142518d62b085e98ac6098a2e5c6ff0a6a1bda2d3c3c30b15144e3b982030b221c7a260c4a30f1511c61fc888a8333157c0cc43cb872a0ea43c5401d893e1062002c005003a08740fb83b1891e0892193c52b028210ac0af8b7a85cb10dc1f888d905c90c061d184d485cb14bc15fc14116f62b42144c31b04f60a7a06ac24111b9007600e877301aa007415f87db100e0a24400800511661dcc00887ad0a221504350820110462f2c1938373151d0afe00e882681ab081440140c7872a15d2026c315068a2f6a002c0050d82001400e873d05121ce429987350e760f3410e855f0b160f0c5e88a6e800b001406380d5009a087417380d316fa0f0445d856504c20e5c1a187bb001608ec420404d81aa087400280d5018e0b9402680a704c1013600280c706020354026853305ca0f042c683b10c7a19bc00280d506020b941e0858d09c2135c15f847107950ec628987e885cb2df41e088bb068616342b289d30e8603d41d8879c809b001406a8b7d0602031c14487ed078222ec2c685250aca1e2c1d887d7014e2cd431e87a90ff60d2402682e4876314941e0834307620b942708470879b159445b430181aa087406a83cd0ace15942928301018e001426080d30b4e1d942f5839f0b7f080c38845a7872e0e6c1a182630f3a0cd2260c00501aa0f342b38565060214cc063866f09820f042c6851389c211c455344c18686098c58543cd800a130406a430185ce031a172c34107b20bec13b40eb812623d206ac0c7003a26d2063c00501d60c0406a8533018e1fdc10e83c111762df42c685250aca138405f84710762216417243b18686253206ac28901a90c0600280eb003a1444287851310061fc408c83010fb6029c1e6430187320c541a183b081d703ac29985a70982157c2b285670fee1dc405f821d078216342708471060226dc1cf824a86030c0403545a7803a200c508871f100e082443a875881d70a2400e880101ab1ffc063c55f098100162888893018e001406a85a7014e17a206ac0c7014e1444287851301d618d42df80050c7e224c29980c7000a03ac06a80a70a22144c5f5866b0e2d03560758893018e029c06a85ca8cd728d40f440d581aa03ae2df88930a6603ac3ef87e5043a157c44b858b09ba0f0c5e884d58016003434e40eb8b7e001444980c701d6135431fc55f1079135626a863f0e3a1eac46687870ff918fe28885410d42208c2ba8373179503ae44980c7000a03ac26ac5330a221c5c26a8a2481d7224c06383f101d500160638893000a19ac3d88893018e001431f80a70a661e943ef87dd110e18f43f047b19126031c00287d30cd7029c144866b0f421504355820b0b5a1d3448880e50f6103ae21a80eb0a811f4e44980c7000a18fc29982890f4a1f7c1f8843513a213843bc820b0e9a1ec612d8be88f4b224c0638005014e19ae28885e88c7f029c00e85110fce17a64b184d5904619aa002c893018e029c2df800509aa157c2e544d59126031c00284d50bd118d63f287dd02320f322f4c31b0f6113560028893018e029c26a85cb8b961fba26ac00501ab03542df43cd83d217ec2fc85ab104a17a45e540d59126031c05385110a26172c10e88970b1613742a083c30d561a842fe882303d22f2c3e283730af212dc3e0800b0cf100162df8893018e0c6c29980d50a46157c2b285670fca1fdc05f84d50f5614cc3fb80a70a8203ac00284310ff9035606380d50fca21d42ba874d06e60f3206ac5bf1126031c05385330c7e18d43d287ab119a03543fe47a587fa21d442d857517a2127c1ca800b001a27140b1864902221abe0d6889e8c7f14cc3fb88750aea1d441b9811112ed18d644980c70636144447481470ef215043508823179618161b980028b7f224c06380a7003a200c2df85cb0fe116fe063801d100e0c6c2ba887506e616fa06ac0050a81031e45880d50abe031c17144d591d229340a389a90ef22a9a063c8b101aa031c2af89b110790cee38982030ecd092e101871c818f22c406a855f112614cc12580c70fee0cec3f440c7849622c406a889309aa031a2c7c0e515e11356148833b8a821a8444285250a1e04642e58407012609041028337074a2a02148c2050ed1031e12580c9116203542b2855f0a4a148c44987e50ee20a7c3f780c7043a04643fe83b109ae163419d842f028e1de45608b8c849722c406a855f112614cc125866f0fed092e45880d50aca159c2af85250a46224c125863f0522159c1fe85250b1e15043548623040a1db43af8aad007e1fe2098c00b0261092e13180c90ee202fc14f8337015a))) (q (ReplayFast.packedGroup 6 0x19ba49cc9390cdd252e4a5866e8b6316c433749d395f619ba3b1c7630cdd17b62f6866e8eef1ddc33748e993b619ba342c6850cdd105620a866e91b7236c337488191d219ba0a3c1470cdd05160a2866e84eb09d433744d989b219ba270c4e10cdd137626e866e89a7134c33743f987f219ba0a0c1410cdd117620e845c886710cc337443d887a19ba21bc4370cdd1106220866e8887110c337443f887e19ba21ac4350cdd10ee21d866e89c71074271442f885e19ba216c42d0cdd10a6214866e885710ac3374427884e19ba26bc4d70cdd139e20e84e687ef0fdc33743f187e219ba274c41d09d1116e20e845a88b3107422c4277883a09da218c4310cdd117e20e845e90af215c3374073934a01cc0a947f7814628ba0b6c00d02d91d462bc84751799180e25286031102274a38bc55f043a162a347c2f5036213e2337c66f15521c5a337c66f0fee1d4455983a9072a1a3c5488bae9577158c4a4476b800a14e43508831110a208c1be84810ed6079c52e476b86fa12045b6473582561cd23a8c75104021daa121c0050a7a1a84411837d113e29645dc89bf090e11e41214ab9891e088a55ac9fd0c592ace3378ab30fed115e0fc8456956715d42bc8a910ed612dc100875095630fd4556c1e30a5d0dc6182806708aa14245c083709553080c3b54313800a0c4a553c4a50af12a76120801c952f111c46245538aa60ddc2b64113835a044a548c5630ac21a3a40ac37f10292a3e247822c95031ef4532417582e605d253bc0ed00720f5c03d815694c309745644a5d963a1012528c0050a761aac2fe80a712ee15ac5e6490587e22412527c00503b2156c34b4327887a0c9c4a04a13835206c42dc407d94a2284c2b0807c84bf157c2ba425784be095a26fc56509bd092e4d8824a8dd300340058613847208f419845df84a2184c2ef426b8a4a158c2b083370dd2002c13544c7898e04e421248778362055242fc11102a1111623a8aee820b1114082885e82c3042408e887702c120d641a8406810b02141474a4d8232054a2a8c55108fa15b231bc6110c6d28f6182850894771fa42ba40d588ea128c5a980d50a0925fe4bf85388fd30e443f44a278732289a3e0c5790aea158c3e04a35804a02ba44dc89b0a75213e15182af09710b4e334884f05a614ea519c3471615289e1a18b0a8d8720b435c89d71642282c534813504de084c1d986c2944715f42c18189160d22e609e88b88cc71124331489997f6226250fc0df0171287629683171309286e42283b316822b1a50cc12b0039130625b84c090e32ebc43848d581262cba082c8d50abe15ec2528a0d16520412509cbb310e128461a387ce941f08cc1188bad0ee928362af805494130dcc3ae49fd823e2d5a4f0c37b06ea0c844f049fb8b6e094a1acc35913fa126c3a948798e8a12dc43c4371860a23f2062c319018a0dc24fac7dd0f422cd4398492186f624824f5c16502c6126c3f549df93be16521cfc71d073e1f924f2c0df0169278e53e854f0f8d27864be84068a87150c0d949d58742281a166c19b00d509a6166826893a728f44e7cafd082527262b1838d00a926ee2b087ba9053009c198825784ae20a24dbc561060126a609a89d6933b00bc0158282933702b434e49918a2e0ce24c5c331004e08e24c3c3f317691036198840d0a5d108e017802d08451e161188237080e1e124c2c00b001a2a4240cc1ad10312436240890c8fe7049c3f943798a220de2451c8ad1145233601588cc870f153c1c342ed85be0bb24bec237155125ee0a48aa6867f10c419f4975872a2f3a317c3f50c5d259e002853a86030e6418040c387fa030a170c31b05c1258e2568b74911712945c84517859a222a1c3c5570ab2145c1c3495d977a1afa2d7c4750a01010602085af05ed256e25889c48d63002c35848798e8a1f0443c49598ac2158c45f40fd81fa283a4a7c231046e100a4a6c5090a16126c2744947889212943018410927f282c4c38900926f08cc11b841e903304542428a2884d3008c13441bb825e06ea331c4a90a1518e640c82d1137606760ce8100870f0e1c4b042f993c6152215bca970cc502ee43d80bb002e010a04bc4ab0af101d60538a59012e090a021c32907ae02ec03a82b704fa0be402185af8b5e18e2499c24f0e110c4e38483130d2d00a602a80290b6124861268328923b0ea41ca8504921f2d442ba8573072a126c28249098752238e25b857691b3204c5db48cd802a029c08c8039007e042c4e748cb8ab20ed42c048bb846a08c43bf89030dcd0aee15d82c1081100761f9801c916f251c38548b3815628ba458c09b156122b616f82dd0b0518ae4e289fb0e9d0bb64f784cf0c561a1c17685a091472a94583857e913f026c4fa4893893617aa180c3910601222e011826a9113153c53b8aa490f3128c0058648904f01dc4134281850216ee2dd86a690b31fe429c484d909a14e241ec25d088e0a3241ac2bd08dd209e03d83d490170ed454e4809827e05623fcc65f0d510ac611e82b0837712a40dd81828feb0ea42cf47f389662992393c9dd0ed100a616480288c7f091c4428823023218fa37bc135134918fe20385a714120fa41f58a188b4f091c442882312fa246a014c5b1094a09a40148938832b0fe43934005800a065429985a70ded0afe29581410c7e0afa3f4c3a30a09) (q (ReplayFast.packedGroup 6 0x4861a58020820b1bb408281210f860b7416f82db05b2001414a872b05321e6c01f82830c3a20b435c8425172e04d439887ca852b04843e1800503fa113414a89450f350a5600281210f86113414a83e50f5d113616f82db05b2114c22687bf0f6e12041f3867087cb07f4422429582421f0c0fe800507ca2b643db410582421f0c08287af052a1cac5d381050f5e0a5439581210f8600143cd83e512321eda1f2c2df05b60b641f38247161d0a5614a8299824228fc3e1429582421f0c16d82d9000a1e6c37680a7007e0a0c30e8627105a17f42d687131222147407281e902221d243a341058242041412ac02115d21f0a082c1210f8e001412a86570cb6197441686b90c42175c0828a7d0ab61dba082c1210f8600141a387cb05be0b6c16c85450e2610941f387b7020a244c22687bf0f361cac27b814f050509563e382dd05b20f3c541837304aa0334386425585ba0b7c16c80050ec208043a38853140e2fd42ad87bf08ea2142090c29505ba0b6c16c80050e9a14741f383ef0f6e1afc3e5878f00420f943cd853f0d561aa42fe86230cbe09fc141801702421f1c1e78373141a1efc3e782550c22193414c829505ba0b641e78a83019a0e22090c01704820a5416e82d9079e0dcc1be87af04aa0c5430a83370bb2024c37681e9007e082c09043e58f1e008416e82d9000a0f943d787dd0f8e0df445a853c8fbb1d341f387b707ca1ebc3e788330f7d1f3e3c780210d7e1f2c16f82d912021aa4353865f0bae2904278837306fa11d445287c687cb1d341f387b707ca0b7c16c825d0f9e1efc48086a70bae13dc27884751746106439581ad0e8e04bc093863a8f9f2a5c25284a90f8e1ed610587468f1f1d341f387b70d7e1f2c3da87bf0f421d1c3e7870d041a1e3a3e7c9d50ecd1ed635f87cb0e9a0f9c3db82df05b2259c35385d7043a1e843a3893b0f8e13dc0d1880d041a1c323d0c2010ec11e3e49d87c68d7f00143a6851514fa2a4c35f47678f8e08143b0474d800a2134389473183f208744b281f50a4e2cca389c2db05be107a36bc6290d5616b448f45f193ca2e12249cab5092501de03b85f1036900860108766888311044224021840a008234ec1f7044518de01f88ef0a7d0bde15a82510c6e0bda286c50d0a2a2232193c14103ee07444c18667064d0cae12e8ac306560cda2f4c11513e1135626b8586804300843c7433b8ac22eca180c30110510a2e3208224833710f40e8849b09a6140a0a6c4b1024a2992010c76700422b3209ec4b3118217a45464129928226a40fa402183361f8c3f2814d0dae04a419d83010d3a1cc40e1894309aa158c18b8975108e1f7423a89670d422214010840304822374198899b03ee04f40ac815b05161164356c3f9155900863f2819b029a0cec34e8731038604a44a184d512ea1f742b1831706020f941f381f702822ab40ac815b0a5e266c4c5828b00421ab2379c09311b904a60cd814d0fca1a7409487308677128c19d46d7895a281c4db85728d3b1f8c34e885b0fce18a435585fd0dae0cee2b0884706751b5e18085770ece158c0ec84d50dae07a4101809315761c4a36bc3010aee158c08481190fba098c460469d800a11d425984a3096e1f7426a81190a761aac35085fd110a2d4c20282410a3a23740a8c09303d104a609481230d39053636b873103361f8c37987cf014e00143f281510fc214e435585fd029a1e843d9414d8dae1cc43e786f3014e1f9408c81110fba1d3449d87e7029a1d9a3d9c6a1126223623d0c4750bba1f74259878f8e9a08043b341518e621f3c053800502a214e435585fd03d207643b346d78b220cea0a8c10902321ed43ee414d829a1f940cd87e30dae13140a846d783361f8c37986290d561a7c35c800514ea156c35088230bca1b5c3d9857d0afe085c46688770f1d05360cd87e30c521aac100874d0fca04643ee84b302121a7c35c800514ea156c35385d70d52188c35088230b5a1b5c09a814b029a20fc10b87a10afa13dc379896900f21e3a3d0c4bf098a0fc42f687a0907f282c2bf83f10bda12fc3d0c42f08321e84137895082a318a435585e5107e1d3405388f50f42054408481190fba12cc2f64151814e18a435585ad016e00e405a85e50bfa1a7c35c80050dae1ecc4bb815103d203340d4851914fe0eba41fc1ad10bd066e3f28a110f9e2b6c379819b147e1e820cdc0a70fba09e412389f503fa28bc1f38ac906e60ca43218825107e101c23a8109023a1d340e189790ae6060c0be85630ac20b440cd816c959319d45688ac895b714dc3b7820104061d3438984b310ea24944ba856109a92b5e12c844b08212b463e086ef0d39284618d8a10959b080c3894ac984021d32508ca1112c922c645880ab12f92b064858ad70f312afe0a9817102a92ace1dc8a7f07a50cd61a9833495530d141a04905835a13ca20ec43d028210aa10fc4db043e16321b8c41d06e119be482866e864f0c9c3374a2b883a28aa238c4710cdd253620e894c928325043374029805219ba4f4c9e90cdd0afe15f866e907f107441f41bf837e19ba1e6c3cd0cdd0b96172866e910f221c3374195832a19ba19fc33f0cdd05760ae866e802300443374a99969619ba143c2870cdd2a46596866e945f2cdc33749e7883a2a624e8c9d10cdd233e467866e914f229c33749db93ce) (ReplayFast.packedGroup 6 0x80431542cb8ac2158c131852504f60cdc2918419004a0b2c3af86490fe62922165c56104f61d7214cc5630ac212c456984b3052b08044e242938cea15842b18263040609ec519426d8ac615842f58765096224942df42678ac615842918411082e12c42598131801a04c212ac0a115be14e20fdc7890bc5065e1e084d4820b0db41b7852e810b1fe41e94053820a07ec3e183190f6e014c3df84d30e25014e18c87b703f61f0c02987af06020b6c16c80850f36091c13f861d0d72065c3e5853113c5065e18c87b7010a1e6c02987af048e065c12a82ff09ae0f043e98760810b065c02987af06021f1c16e82df05fa0c0c1a582550cae090435c8085172e276c3a387ca832f099c0cb826d06ce1e6a136c19706321edc0fd87c300a60a543d74197832e099c18c87b703f61f0c02987af05b60b642878531010a1f2c3cd84d7048e16bc518419786321edc0fd87c300a61ebc16d82d9087610f43cd872b048e09fc12a861f104609b428785110a621d8c51883230f9611d41b984d707be141c0cb858c84db07ec14c87c284cf090412a8267087616c212ac3010f8e014c3d782dd05b20df432c851104a9099e18c80530596099c136834904ea0a4a165c3190f6e07ec3e180530f5e0b2416585010a16135c26c87cb0a620a543cd834907c623841ec4085887607ec3e185310f96135c13a89db0fa6233c1f2864505fa0214163436784aa0c0c21d828d84ea0d2414643198b6207ec3e1830106321afc3e5431983f61f0c13a80530f5e10d418087c705be0b6444387770f7e150435486a70cbe175c1a584f106920f0423a834116aa0c6412c83e484ab07ec3e180530f5e0c0422687c680a7197400285b104aa014c3a687bf068a14a4198852b0a46041433883f704ea10ec1b389931309014e12a80530f6e18ec3df8471109a1bb2238c34508e209d44ed899504ad1d9e21d89d084ab09542d8474d80a618ec3db425580a61edc31d87bf020a095231dc97f0e2509563a687cb0876135c4e8405380a61e6c504863b00a61e6c12e8105086a0fc4208847506021f1c12a82dd05b221542a688488c77014c3cd810511b6040c31d80530f36041446d83010f8e04bc3da471386021f1c16f82d9090213c212ac2550ce21d8c1e0874d0f951bb61f3871286cf0d7c1b3833085330a64376474d86021d3214cc2db05b20a623b1c53107821f2a3b0caab07c91d364ae89e28e8f135c3e983e48e630c1c322470d886a0fc446246bf8f8e0b7416f854f0a8919c618a8053020a1e6c337c275155119760fd87c28cb70f045554301820a0c0231fc1210a9118d61ce85788c43201c2b946038606142a14ac2db05b20a522ecc66704490c0618085b180a61e6a2a2c5310a1325742be44d395261a320cdc19b084b0e642ba430183f61f0c00283010f7e1d8c3e5842509a614f4320854489a710ec181834907c603dc035864109b21422212c43b03f61f0c0028373084a0e74181838d09a60f92180c1fb0f860c043958603000a0b7c16c853b0d3e1a9c35c85d70bb213c427b8475035a1d1c43a85790f6e0dcc08c85b08c2b014c31f43e183ee2a3a0cdc34f03350d962248364878f0e6441d4355878e0d5207cc3c701f10eb61e383ac86130f1c18443c5878e0f12010c3e100410f6e1ed802087bf0f7c01043dd87ba00821ecc3d900410f8e1f1802081ef03dc01043bd877a00821c7c38f00410e361c6802087170e2c0104343868600821a4c34900410c1e183802086070c0c01043bf877e00821e0c3c100410bfe17f8020872f0e5c010439d873a008217dc2fb00410e6e1cd802087430e840104399873200821a8c351004103d607a8020869f0d3c01044d389a6235a301c7af0c0615842ba839900420dcc0fd87c3000a1092301c1fb0f86001429d869f0d7217642ba83a307220f922ecc2dd05be15342af857d0f9516c64bb86ec884b14f43fc8a4087cb0034005863a8603041402980110f35066e29285610ac60c02066c2750855014e3b3810500a61ebc0fd87c305b20b6c00285390d52188c13f82470f6e0fc412083e50e561cd43d0874680a7014c23a81fb0f860334002842480a70334029802107ca1cac082800503361d9c16e82df05b221fc40e87cb0a9a21420cdc5b10f6e10dc0cd88a70e8e12243e38635103916c624087c7073215e20cdc12b0cdd0336029802107ca1cac08287bf087a03343e584d71036191426b8b42819b1efc00281fb0f8604141f2872b00a6008429e869f0d72278c3548623087a0b6c16c819b019a1edc13f8241048e289c3d740cd83a2180c4a389c904c5014e1f2872b03f61f0c00280cd00a61efc0e886290a8b1a7c35486b90cbe22b454182131345014e16e82d9084a14e423a869f0d521ae432f89e314fa0f3c2a68052819b033412082db05b215142dd827e884b25fc4d040cd8a8a1aa432f8a8305ba0b641e787cb084a1ebc066870d0f921d9a2a2c1fb12ce1f0a212c1fb0f860b6c16c8005084a1edc14ac247052a09fa212c3e50e5607ec3e18105000a10dc2a287c712fe10922a2c1fb0f860014226c859069510961f882df05b216c420887bf08ea13c21f2c1fb0f860b6c16c800505321bb21a5c37d14810a6601f8283052b16ec29f41fb83f2151c0fd872b020a215c3db86ed087e1e6c59a88610f5d07ee0fd810513a5))))) (q (q (q (ReplayFast.packedGroup 6 0x16041d9878907bd1d2e39f8205000a1d14064831b0f1214f435585ad0dc6029c05a80e5157206ca28bc0e512d103263a580050a2e1cfc5c786ab0bfa080c381878f10ba16443e280c888870504221874c8f0f0d143c347a1857a0ae4142407b80f6164a28bc53b0e8903262b08563138a0e8c292873f03b2009410181e90e06024c06483370a2e24aa10fc21f0cae0f7a3cec3431615032629285610ac6095c06489c48f270d1419c46b587ea1ad23c4c74b0e8a034c3ab8373000a1e24381839507520e844e2853d0d42208c3c986e28f370ed42ac880b177601e4559859c8f271d1444f84630e821b2c053897714b20ca40848241003a1d3c49089fd06311e263a58745000a1e2429e86ab0b5a247c37147898e8a034c3ab8373073a0e344e280a9000a14f435082f7104623641948109153a1f123c3c275078a21023a2c7450eab241c3ab47458eaa07e452187550f0e1c844b287450e9e1b8c59a83470e951e1e2c8870304061cfa3a2c75512321c843aa878f0e061e2437181f9148a301c22587530e8a21843c3874a8f1f00942b98575072a127c4ad47898eaa2adc0fc875486a30d444b24777900e1092157c25f17a60abc42d47638cae08aa3b0c7390ede164452f474d83ee199c24789808e8f1ce40a087fb087a1d1c0e381f717151d1e6018754836f06dc404419d86860c540ce432b889e0caa39ac3570b610f8e0d08a2a86df0d3c18183e280d301a41b7472b84b61d4a266c619063101e61e98079079d06d625f842c82ab055455f81b4837f12fc03681f70d8e1c1c1f0808b0106141c43681bf08ea11541f384cd09961c2c201824514090ec62ad85310a721a7c35c8581076a15fc25f8a550d52188c3638707127e050453a84c311461dec1768a99160a1c2a17bc1f705ee0ec2389c1f703a20bdc112413d816a04f405b414b829613e2379ca3f0f59046e08d89fe8ddb00e443b46bf872a1fd235ac44f11391ace41188851579055e1cc8570806706c401981568d070c1c0354089844a02241134671804a15d2337c02511210b0e20882c30a010dc61c6839d0bd5074e0e98370858b0f7416280208cbb0e742b84659927a117217bc66701ee0f8213ec53b05a61aac350868d0bca22142428115035a055c20484f9168e005c13e82f68113022407c42af89720abc1d642cd838e23f20cec3c1068101fe0c1817d00fe0b3202cc25b054a089410d80590ccd05fe0ce817e8caf03dc03542958902243435a850d0ad90216042854080ab0a5402a46538956224a325c38907ca192a0fdc1f903f516fe25f8667060e141a0fdc7650b7e07ec4fb464584021d92257c4af093a17aa301c4550c0518ee34184ce8c67153c4ae8a0a805300940144631862e0e2c402462d804a20e2308c7b30a7d16a650089f30f31124e18a866e85330944308831884db0904379413d80e20eba012c29512320094136813d0926049c31682950cea0a642b185610b5229bc49282030e0118b614a8299027a148c2258bd68b530a54249813d025e049c08486990cea076405381e90bf617245238648892715842b1813d0262124c14a8675053204f408489250b52285405381d903d217ec2e482010e0602a43a28a470dc518ae09089648bc3081c36f4493852a0a642918ad680a7014c24945d180a622c2121c0530485171e02985c68b9f014c50945bd80a629c22dcc053144516d602989e08b63014c40f438780a60e1a03ac05300e916be02988cc8b43014c4be421980a608622cec0530ba10de60298378837b014c0de459380a620422b7c0531611152e02985bc89ab014c3c944d380a62a821d7c053075d11c60298862889b014c359440f80a6271a1fbc0530bc10a76029829c87cb014c2c943d980a618c21b7c0530c650db602985a086cf014c2dc434b80a616d2032c05300c90c66029862c8603014c2ce42ff80a6173a16fc0a711350b7607488d911f10b6e0ec81e885b32f943eb429585320a54012813d0212158c16c876f14be158c4d6876f0596294a16cc00505b21d940ec853b0402080c355874b0e2217f40a882ca85b3001429e86ab0bfa0b6458f87b285b30764101820103d2024c05386e30dbe0b2e1d48948852b009409e8109100e158c2b085eb001a002c4b5854b03b218a435585fd03d2029c34c429381ee199a133ca7514aa0bbc13f8267050904f6291813d096221a420c4267807a1dea0a6c2ef098a2c8c0b984f6827b158c2b08523001a002c4b582390402106425989c481930e8c19b4025827a15842b182630a4a148c0648419096215bc0058024819304b42b080c91596080c13d40c98ac2158c1318525004b0cdc01280af819202ba09ec02505960a4c16c82da804b15842b182630a4609ec0128419027a0a52012c5610ac6098c13d802504ce103c2bc40258ac2158c131852504f60cdc29182dd12b212c40a68419004a19fa16ec5610ac6098c292827b066e148c39a82dd08320a56258829515a50b76056812510de080432942db84061b9216cc0c9100e0b6c16c86d70e710b6e2b0856304c614941cc83370f3a12c42bc42d9813e24542e486a90a8204ca165c5610ac6098c165852505b20cdc1018aca85b3148c2b0856304c60b2c06482d9146a106216cc5610ac6098c29284b10ade002c0578336859715842b183fd04f60b2c2588ad30966) (q (ReplayFast.packedGroup 6 0x131c338866f17a215cc48e850508160d8429781ef0111035603886fb0a92151c2dc83fd069a1172038c5b9098e066437c80d50de2001436286e70dc214e434f86a10d521a9c41186230cbe175c03881090756009408b811102160234259893b151a1bfc1b9889f1732165430b80e107e217b420c86eb04820bbc58640e1898a0fb433984f7079e0f5c0d880e1060101c60cc86f901aa1bc40e98071011a08043724071804a001426385390d4e175c354865f0d42208c35585e50bfa1a7c35c86e10d8a1b9c49d8a8d0dfe0dcc26f879b08a6131426184c90dca295417683d70b3a01c44fc44df8152223a229c4c712761bfc3a68025151a0dcc36286e70dbe2474372846314ea29544f784f707ae06c42ce41e181562a8a0e9c6f50dca035437881990df2001426385390d42221452d86a90cbe208c35585fd0dc215a436286e70c2a0764100820303d222cc04686df01360c7c2da8323049a074c37f871707660f4c403889701ca0784234891d0365078610e8579123a137c3bc825b0451074e350882306461aa432f869f0d72156c3cd844c8333035431686f503320eac37086f1000a1b14373853f0d561a842fe888503a611d424d84ab0812101432785dd0a0a093c12683e901361cd20e9c57906e6001429c86a10de2236405486df067624720ccc62d0dea035437884c7000a07dc0e885910dbe0dfc1f08199044a199c0e980830dd607840848988864f15ec3c340d58dca0c6c002853901aa023402685e0859712143c140d58d42221435585fd08a61bd42dc86e103b20eac10181e90dbe024c06a85630596179a06ac90901aa211a0e9c1d3064d16e637285910b07080c36f4443914227c21eec3bd07b9057e221815e818b0ef406244c7898e15e426385750bce1b942c0c4b70e41131e1ce83a1098e179c36f8baf0a4308240464515948a301c22886f517361baa263c38d098d129e21882c3894e0b0a263c39d0a0912a6503808c88b32a3404642e5862a0b92229c6710cde1fa2222c4a90119107e27c818b09e10fbe299895287db131417782eb105a1ae43a683b10afa14542ab841f07b2292a1d8c4c505de0bd417583b90a960fb450288ed098d008e097841900462e9203fc1cb095a01fc1124127824e02321cfc00d001608ea15fc3f9047d0ade1f3852114d10abe0128874825704ac046427b841a164436f41fd968221120dfc1bf073a0e7a0dfc0bf074222fa0afc2bf1281037e24184770a821aa432f86230d56179434f86b90a620bbc01f8285080228042778bc903622c642c180df0b7105761c08a7282472eec03c834a81f30fbc09b8ae081a326cc04640cf8bc60232045c14102b901b607480a1056e2052025c1cb011901261d18b4e8013002438d81fd0e2a13ac102871d145e012438f88070a920484430885b0aea2f4415784a313ce22fa024c2050e3a01240fe855b0c7e28bc262800503fa0bbc4308ba10dbe1c4404680a7019e070c4bc8475045a084c2bc807f0afe0dcc08488d90d7901260fe88b68013092c0048714808b15d45d7827a801f16dc2cb400983ee150434f882d040202340e1819905ee1c7c0248223008a0024007404583ee050447d867f008a03e2024c2130cce01b41d8400f93ae04d40ad815f024619fa004c08b0012003c38c80d10e41003e004844f004a0bdc28986290d3e1ae40fb8a210426080404681c3151a034411183730cd61c2a004c2f70a2618a434f86b90a6a295435385d7011607dc00487eb0db21c542628a2114ea084c47d867904020524046807b03861112004c5370116116413c81d905ee144c314869f0a6a156c53d86a70bae1ae44168149040202340df8719038607dc024821b0cce002402588b9001d01260e181f7044623ec3bc800f027e01220dfc53507ce108c52a84c514ea2c843a6807b04e218642de408b8a2614d417b81f7033205240e883e10b220894109821b0cce022c4a6845308921d8429c869f0d421ae444287270e0a1c542ad8581037e15fa393c2030e4d144e0fb81990a25034601281f7038604ac2598a8d174a03443dc475384822c9a3a8c34310811d3e23f849107b11d361da8b0282e305cc0b888c88e970dd419146b586460c4418785b084d71e94184404d84d60234026864584021d7a026c645011a013442e85610ac61c0a092c1250d690136026864484d709ac322c64501191d163be8a0084d71d1413c83a70ce215e4135885c8e8b02343a2820110ba00943b4474581261f241d38201023a1dbc3b986290d5617f43a84741823a102239fc2f309f11c86100808c8e0708044b546e394b216c2318c1e7012a297420283810b4112ee074896c86670c541a18332882f0d3c31843b781ce0eda1c2c3f1082e106421884ba83c314fc2d386a080f713cc03d84f081930e140f0408d8e8a032404680050a7a1aac2fe831b0f121b8c05381f70e421c0c3a789ab179a25dc23a856b0af21d5a381c0c906361e2433887548d9711d43d940f7804a23a2046c74b011a08743ac86670e8a03dc07986e30dae1c0a046c74b043a1d6439f855b0e8a14c4333806d0426032418d87410d96023411681a30c821d4c29c869f0d421a9c35c88310bae16042bf8a7514aa0ed4269888908ea1d5c3c48578811b1d2c10e87590e7e156c3a285310cce084c064831b045a023429c869f0d72) (ReplayFast.packedGroup 6 0xbe40c986a50e02023438d8715012e1c642a086a70bae1aa431186a1110a1aac2f285ad0bfa1a7c38386c702420d843858461153e1e6417780df026a09bc0da84f086c30c541a284930f0e0d7c5af43238abe01120c9c0970e320be40c940978e0a081438e80090e22025c2b9857509360a2204bc71d00121c442b089590512025a17cc7050402096c4d7871d08ae0024388802508b20a241f98439038a19fa178c3970f39099e222893883bf14c453a4015802a039405840098e0a0024102871c82bf029c2ee856b111d022e23a85dc801f1574367400980121c64007807f84021c12007c4a902de012c24b862f12b215ca004c7050012003c4ac85810c69003e00485690aea15cc1c681bf0402128a004c07f001e1c040fb800900e7057c045400f80fe0bc4046871b0e3e14c429c869f0d521ae4311800f0e2a00941f8820108b2115c03986ad0cfe04bc20c85ed0482099c385407386e601fc1f886a110460c341b083230482072c20c812f0cfd003e046871b0a6214e434f86b914aa29d435088850d5617942fe855b0e0e1b1c08c800f081e01ca007c375001d01ce03f808d0e361b1c2ed834b00e604ec53c81df03d10bc62af857517a201fc2b482f1071a0f340df42f186360eb41af87168497029c5a2407f8e0a092c382807f04020aba0a7c4490e5901fe1788719011a1c6c38a85330e0a053c38086df03ee076416f8109023a01fc067429d892a0a7433e42f1829e064c380414f8dbe0524046871b0e2a14cc29f86a1110a1a9405386cb15fd048635c882d0a6613144eb83ed0e9a04e427b88c30362053c23b84830ade287c238408d83f60bc40fc843f0a8e19644d8871d03f2151c0fd8719011a1c7c315843f098a0bc4380844b055e1c2c0d68af50d2a1b7c2f28a36811b07e42a4812103f20be40fc808d10c21c42046c1fb03f226c438e854705e210fc13c845d0abe0c6c04682ae887f07e42a3843f0e16215c38a8b390e220bc43808b350dbd18fe4098885106207a45a988210ad90bc648c81fb0e32064e004870480f30bc454f8a01030e0192029c6b9000a2acc02988cb076a1d340c980790431014e18c8709000a18a4354865f0d3e1ae455983d90246014c4bb86ba8c1f232c1da8bbb0431171641380648397049c0e545b9847a0d0c4c54599877a0f7a239c1d1089207dc00f876283f707e40fd82078a6e0b9a0fdc1fb08e6239c27585990e2a081c1048496840f13ac29b85990e2a15cc3b785610ac61eec10380888b330d344f58573124a26ea239c1fb180e1fba0fdc1fb08e6166439d447383f630142dc816f13b2158c0448a6e83f7030429b81fb14da1eac3b7820108e516d608c82dc88e716e40b7856301121ac20fdcb3510c207ea1fdc59701ce0c02192c4510e6d05ae1fd816b08e50c46224898681330c4404c832487c7296c2048923080e120c2da83eb0d69097e48585c5122105be2b0860e811b097c5e98573075a05bc1af88e510ae0f8c2c3408981120232070c0e10119008e011808c80ff01fc046416f82de213a026c16f00990e160b78384836f06dc0464639974a0232022c045011918be31c808c8aab155404644af895e0232316c8e301190b36166808c82ff05fc046443988720232098c16f0261105620a808c8c1f2ebc046433f867e0232205c40b0119179e331808c8bc71f0404645e190e20232260c4c10119173650c808c86cb0d9404641bb837602322dcc8830119167644a808c8b23258c04645838f7a02320e2c1c501191486317808c8a2b1d24046450995aa0232271c70f0119137e377808c84b7096c04644bd8f2e0232058c0b1011912e6454808c80af015c046416982d202320bcc1790119059e0b3808c837306e4046416b82d60232251c4a301191286250808c896f05bc25e44b582de12e202dc05b0119070e0e1808c82030404046405d80ba0232259c4b5011912b625b808c82fb05f404641838306023224ec49d0119125e256808c88af12cc046412f825e02320e3c1c7011907260e4808c835700e40d544538342138a228c76d0b22080c38c440b87f61a02021c2010ed90056002853d0d52197c35088230d5616b405389bf06fa25a400a8042841f082c107808c87cb08343fe434d8ac6031a157c2af01190a5e10687fd055e1482065c9250ae615842b181768183016437e4091861e0ed42ac82970a62142429c84c90d3e1a8435486b9150a208c32f8ab3024629643a58b4900f20f4c180860f0b9a006406580910b2e27ec06042ed8a621314284400f861e0ed42ac85310a1214e4264869f0d421aa435c8a851046197c4658ab314b21d2c03c821906020064048800e83df0f9433b849683a7155c54541cb950202320ccc7ab0eba1f6206ac47509660354279406580ca2a5206ac1ad0119022625b81cb0c72281a02cc4c700e21bec2dc86e1011207e452289e910ae10fc37c86f507561bac0cc85e716721bc45e280d5011a11d402c419980e21bec04481f913d21be4522843f0dd616e442b83ab0dea1b8442180d5172503865d78a3a81ab131c17781f9125a2f14336808d0cbe115c2f186df01ca2e7a044c08901aa179c37284ab124a160a06ac08900e21bec52284510dd616e460383ab0dea07e426388610de2145433685ab121e24a436f408980e21bec0fc80d50dea01c437d8547004a))) (q (ReplayFast.packedGroup 6 0x53e2ae854b0f7502d610e85668113148c2ae854b073e109a041c029100e020626b8067843a1592023c53100cd00a60148275008e07cc0f6828a80cf169429e40478102158c0148067087615cc21684fd08560fe426c857506e20dcc0fd80c500b203a4155806b008e0a3c04f8241016a170c2e488230d520ca431487d681030204014843b032a09d40144081810200a421d89db00160bf4255858d0a1608240254081805207ec15682bf0d220a84298876709b210ec282816303aa01aa033c029018a2bcc193402980ce01f40144067805203142b48067095205bc044828907221b5c282406780520c6c026402985a200a424b8563041217b2014c06705a2020c0d082a302c208245bb804b018a0014014814f0fa21ccc1e083090102167a0a7c4a906e6031429f814f0d521cbc32f83c105d20f5c07486f0834307ec2758746829f249c439853e8107019c168802903f6020c0b0814f0342095419d87ec84ab0314002814912ce09541d587b2834305841018764829f020c0b081fb029e020c00285390d42068408c843d009a12a45bb8370887b24c42d341a18fa202a40b0c3710af1020e0a48475092e263c041816117da00144e0804c82c307ec16c4083892e11d40fd80830fda0cec3eb40838292263c002853904021aac2fe8bcd0ed1019e01484eb089a1e8c3cf85310bce019c39485390d5617f408c86cb1799019e01482d10f461e7c0fb81d1087a031427582a307c208942fb837f0106019c0d0830910d9020e226806b0dd6020c0b089768bef158c2f6c3710ae9179e3cf80a70dd50cee59a86fa85a30cec16843c1887a23fa168c02909d60f0422687a30d621e7c255893105a204744bb86ea85a312ac2c680a909d6113400284a900960b442cfc183021218421e0c3c10bd6194c2c681fb0fae031420ec6d700e10f060fd8029018a13ac20e87ed13d61eec1e0858c883b001406281fb0b3e0e7c3c5800d00160afc304822f0a7e1a8430a841d14dd167e12380c50956163449480a90c8e190c2fe88250b3e12a402582d1030604244cc459f895608242c6c3a90af1162e21d8a3c8b130174080458580ae002200cc813104616140f440138032004c4af4587815a08f22c0c1d90af70d1c4ab8b0b012609044aa4075814e208c03a88d88adf031c00e4453803a114c2b340d989b61592004c0d90011035e06b800887430e84004438f871e002202bc0570011016e02d8008815b02b400440f381e600221d3c3a70011017602e8008874b0e9400443a9875200221e2c57b0789139e2bd84e689d315ec27444e58af6139200ec5870039159e2c5801c8acb162400e455f8b1a007226ec4dd00390886110801c89c3138400e421d843a007226dc4db0039135e26b801c8abb159c00e454b8aca00722a4c1190c7d048e559812286f3146c1bc413d947204f22a3c4230a950fb629a83ec876314d41d842b78a6a0ada011c457004514062998420853308c414c44a787e2129a07cc53501f10c3e187874a893f12143a0449b80961caa152c54f0afd01560fd805481eb049c07a4089854a022203ec1fb00f9071e0e385e6873b0fcc1ce439787fa0e5a22ec4510bed116627b84f305de12243d5444d8f5207ec3d3439b87360022225c2010ee10efe1df801c887f1e440fd878c884b0e8c316440f94b207a4491893306310f0e1e1801c85730ad415c840887bb11bc20343cd882e0d3c12e8303088e0c5441e88d3069a0e7a1a2c3450876124c13a83b307aa02e4174899e832f065c00e43c7805600b40a9439b87361e721e0c6d70de90a5e4f5857281230dd4048426b84d6140206ec0dd0011032e0fd83fd01960a5c004430586920ef401041d5860a07521d6c91f0df501561c880548207040c43e8a34873b128421c41c189b21a0c0e0439793d6222c3fe439584b602c21c9c20d0fb10dc61ca800886c30e4c004434d872e237a11dc1470851053e05487d6818f0f0400e40c5829e0e342b180c70189087e123824d049e11320dfc1d10c05053e19d81fb029e2dc431a878a829f053c11d821f003a14c40df84a9055e0e741a687bb02320d820dfc23b0ad208240df857886c3131c29c80a70f650d361cc8370829f053c11d8634829f29bc11d821f003a14c4263853f0d42208c0e886030d6215a42bc814f06e606fc1cc83710f76028448d423b843e007429884c706c2058e255800b001a08ec11f84eb02c6125c23a841d14de04545ae834c86c313ac0b18bf7092d087e1e0821e869b0b7c026421f869a087c39888bc869b216c24b865b071a15a410481be86471ff406987d4833b067400e42f9862a2982125c25d082e072a0fecbbb0c75032e0fd80cb069a27aa0dac1fd158d064e0768b4712d1059e012845882870e341ee404d84120134004401d91560074289873c80e707dc03941358736002207ac14302ce26f200ec0f5001204d440089b51006001429d86a110a61f6c41186ff014e064c3b9897b03b20dcc35f82df0652042408c8241003a1fc20c9c0f5026a26d440180091002214c12587da826b03d400488ab0a6e201c2b98bd110a60d342cf849f0fe21f6c40086ff166a1bca07ac2030ee5025e07a8008811b080c4ee407f84b608a2004c07f00121c444d7871d012e0c8c046871e812f00243888425078e25642568578811b15ec36f80090e22) (q (ReplayFast.packedGroup 6 0x464154408b81160274086828f004104363ec80210dfa0dfc0548291021a16d439d410d8dfa1ffc0868916839b04640e6409d8116008414881fb04aa0a8c37886d516ee259c08c80e90d561a842fe85ad110a2da42ee81e9013a2c0428e81db10690a8e0fd808b0042201c1bf8059016b02d41d9808484ab144c2f941fb82a2201c04581fb0546188425684a3097a09542f542a3852204645bb802106fe0b7402c41fb83f6201c10e87610a2a02d416281f9067907ee28988070e7207ec31084a3087a15d41af845281170544148845501161f6400287950dba1bf40b0811915ca0b7c0bec24f02db0764384860082c31cec0e181f70449036626b804b0545022e0a88291100e03640b0821d016a11ac162816d00e2022c2f584ad0b1905b61b8836a82c3008414880d9100e054408c896717fa1aa423a865f0af20dcc10e80b507660f4c12d89a281b3201c0a880d90a26087405a846b058a05841b883a914dd05862bc836b0879036601088070a6e054414883e70a66144c39286c90e5e1b84053853f04fe1a7c35586a10d521a9c084811f021e20b42d68823110a197c2eb8a5901b20c9422d84d5125e100c10e8067016a1ca41208469097e0ecc4b483d507de00c44d340d9892e012c06c81690b1a05840b6817c893b0dc42f5445582a2127422a436b844e0daa24ec80702a210240b783cb0ae90cee3ff81fb0ff90b1e0d1833a82a3054420f42a789ae1904151422d8ad208b20a8c2c701060542116c2a70ae90896112822d01e60752163c2c7083d11a607280e70452068c432441f8416112a04cc37f0142026437142c798060a4408e805904fe0132110c20b0e750546403815100cd0366403822101b109fe5fe8475162d091e4118247061e2214359837b058d00ee12382ef061e257c13f803b04e61dec30c85bd083d119e002853d0d42221435585fd0c622f3221ec4ad08790e3e212857315e610f2045c0a7011509b635088850d5617f45a9826d0bb90736054837f03990cb65978406858b13842b2428b91920a42010c021100e0e3a0a8c57317a211a425a40218456008208ac1c308d9031e4e68584804312ac0a8802102c61ff2010c4670956031c1488151016a15742a580bf043a157c25f873b022a12145fe84e10cae0b141488485035a00841a483430d161eac3ec88850bd1054624e846709561cec14880050232031c05a855d0a961dc405f81d905be1f6429f86ab040617f404b81510659008627a82e900420f7c1a4834306e60a2a255c20b0522087412d808d08d91276216820b085a087424cc25b091f0834236c097045111ae2a584dd0ac9119e233862b041a1ffa233cc0300ff025c10e807e88ab10243ff444d88121ce459a87a883eb04fc0fa443d894629ba21dc46709a1022e08c89670d561ecc2fe808a885b131c37e442b8a3a0d0c2a44427874215d2163c2471786174420142a38876162c16382a284bf03a404f825e845707dc115821d03ee195c09f880f071d0a4e04b821d03ee2ae2148c29305221fba204c1f906090fe60e1869c852f2bcc14b4327800a029c16f89770032076c0ee837b15f10aae1d3831512de0c9c05685630d5a0aaa1e0c0a70636280c08b810b0b5e0c044b4859701ca181444f439f88d611a44e8433d91c20892168c965067a02d2149c39f0526128c25687bb0ac61c9c168436b86d6096c2c281d5045105a6025817d030605a41dfc05700d50eae1d08578873f08043b4429395da0a4a1c7c0c701690a4e14987bb0b1a080c3b443638ac62b72149c5630ae506e61df80b4819f033c14981b8867701ac0798228865b0e9402e80dc827b04f453f88f28457123c1154305819e03cc12d85d8844f03cc03541b9844a089c0dc865685fb0bbc3a241f5844207d2168c5730aea2f4425183710f750b3e1968265158a1b02042c0e901090a8e26b81d501120a8a15fc03f12be16ec2a042a389ae1592115c21d04550a3e002853904eb1aac2d6891f0df908fe09a8343012e264406e41a18a3a2ea20cec5770ac204020b1c0c50895053e062819d0dfa06740628275026a1f640b1859109d60e5c3f782cf017e11a414781a10e76045411f814f0a6211d4150cb5d05bd09d60b1819d04e90a3e062837308ea08fc0b184eb033a0e5c145813504eb08242c8419d829e08fc23a83730b45058e1c7838b047e053c23a8373018a058c2d1828b041211120b1c38f071603141c9823f018a058c06986fc82c708fc0a7838f01420c0c298830501ca23c20a7c27502c613fc23484fb029e0c0c11f82cf018a02fc4c6834f01a617aa0a7c14f02c7031c10e855e829f053c22284eb09ae09dc147816309320b3c13a819d0bd50a3e1cb8209071d058e069823e829f08fc167847506e603140b1828b0542053c234828f0f75053e16782a1029e15ba150c2cf05420a8c2b78163054203141b98475047e0a2c1678469051e1ac2151c55d0a961ac2150c0c506e611d411f8163051608fc002853f0d420a8c123820b05410a8e442847506e61acc204811d054312bc147c20d071d0a2e3d587ef0fb2091c35986a10a7e143c2888ae682c70e2c1678163093a0e7c0ce4163818a0b3c0b184b684eb0d8c12ac35f016908fe06281fb03e107ce005839f001a08fc21741d5844201aa0d0c455060621b20cac54f102d058e23684690add) (ReplayFast.packedGroup 6 0xcc0b4819b0ffa1c9c05a407781ba015c333846c808b0a4408c86ab0bca2a7c01685fd03d20a4435088850232147420382310d5617942d6801714022a7c4888ba9030e1c2403b4033885a0a440b18119002e0004314869f0d561a842ff86b90bfa17944428b690f0a296c0b4834f0066066c09a80970dba1dc42ad81d903be07a43fb80930672035c12080bd080e22641f5835d13da165c376804503fd00ce13c829102c6000431486ab0bfa2da435088850bca1a7c35c81190a620c6c04f8203033607a436e85190a3a076c2028407090611bc0198a63035213bc2bf857d01c608620b4c29102c6046400086290d4222143c286ab0b5a17f4216872702d2024c11f4169802e0a4451c81e90a3a05b40ec8ba90ebd058e17b80170da60e64579843d0af105861cc8a6682bf02b434d4151959e0b5c58540c184260fe200ac0b300860c9400b804b002a1a8a059c3250002010c2988537002e02cc3ec872f092e12a4014853b0d52197c060827706aa24d40a3c99502770f141a040c1802e12a41b98497059a0ba41eb80e507c102ce02180c10e7600041928029002e12a424b82910dc202cc13f83a906e204240b48a6e8183005c0008043018202cc099c1f70609047600b80010aae156c034404380861d8206cc22707f102ee1d4849c808704cc00b840880830a441f38001098a232451486650cd220b435c868d164224dc2118b590e9a230c13882eb05ea02da00bc20b002e0a440218001180614c408e844301b1005e09d80430002300c2988291090a047405d81ad05a614e413e868d0d561a8415082cb0bca221415c8971093e2d1c00b8040827702ec1488c030086000440c81ad0a62121416985390d1a1aac3508905059617f42f2888509920bac59889710c9e253c24f802d002e17741ae813b0136177a05dc001180614c414880bb0f560474026875f0dd6076416f40bb8086300c1488485023a2ff40a3804d0175051e1488c0300861214000811d0a6214e43508885080a147416f80c0819b27441cf80cd033e139205dc0110e7502de30b861b07b20db42ab83b914d102d604b813506dd02ce05080e906fe18a435586a10d5216b4411865f0175022e36b86fc8087082c60181470116058c02140a3818a10b405a82de811708043b6808b000214c414885390d56080435088850bca16b434f86b9023a00a436e87950dfa06ac0518a01153e2bc40d280e70b8e08641a5864f11961d3a051c291023a000429885390d5617f43508823110a2abc04580290dba1e5437e80b70d3e17945b481ab0d52197c35c81510146079405981a502e6193c286815f0b2a0aec559834a816714e436e86fd023a1aac2fe86a1104622145578795016e05443d587d90d52197c2f285ad12e202cc1a2415f80020a442988a2d0a1a01f20a8c11d0d5617f45b486a1110a17942ee81e9092205cc28e81db14c60f7205bc0a7124202da045c291023a000444c85310a721a844428aff0d561794045804d0dfa05d435585fd16d21a844428aff09220f9c34f882d0846179408e8171134a298c09b846e828f051c19280010052112a0a3c325028e0314389873a828f300c14880010a62022c06cc04d0895022e1f3811d06362ff429c849108fe1a7c35586a1105a17f44118885084622ec04586fd016f029c207408b84fe016203ec6b900020a441f483eb0b421aec2cb81fd0e99011610b830080431fec03e87d680170d9c2d94001800208340054001800a0114148800b02a20084045853d0d561a8435485fd104622144188623016e036408c815f040a051c240829517ba296c0868553070200bc00087990531051e02d876c81b3016c192821d040a001429e86ab0b5a1c8c36683f9021a0394079810900d620dc0db40b78042002c022808b000a14f43508831110a1aac2f285fd0522054406c84810ed6154c05b811916a6177414a8a5b021a028c1c08299005a2a7a05bc0b700150436002853d0d4220c424085530d5617f45e680e18146119a06cc0050a7a1aa432f86ab0b5a02dc08c820514a202bc07280f300d61db410e84db0eca157c03383b30aba152c1e98af112d60dcc47b875e815f02bc025876c816f08140fb8722815f0874114409d815a1a42045c76f040a002a02dc04b04490116351800b8116002c02d802104ea259c022405b808a0a44045800b000a054401086fd013a046429c86ab0bfa2da405a87f703d202bc049821d0a721aac2f285ad08d602dc54f8a01030e016c57840b7843a11ac14480930a721a9c2eb86a1110a1aac2f287ab01b21ff407080b707d6101c1208792816f1e5436e85950b2e176c05b813b058e2692070c14709c20b1429182870e8502de14487950352064427b84f305d211d42de835704ae02fc02e82d4815f00140578538816b07643b840af8dfa046410e86ab0bca16b418d80af1402068c2c78228815f046437e8bfd000a22bc15e83e70d5617f45b485ad0d3e20b436e80af01460794128846f0c1a04dc30589a5084203fc0c584ef087502be0f480b703b600d4237405b85121e5436e80e501da039c06e834b00b6277a04ec1510116002c0b0404582661152005c15100420a44403816f0aea01142128af306e6002c07080af013a02d42f0409d900e01140b78af3084a027c006800b047208f42b98335130a21e40eb8513071e)))) (q (q (ReplayFast.packedGroup 6 0x132c2108139026e151c180803d0b2d002e0198291008600b401780010c521aa432f86ab0bca046401a8a770c461a8444285fd0d3e1ae436e853100be002c14d8559076a1d341db8bbb079e183c1b680610d0e146c26784ed0809017e14880030fb200cc15c83cf0766124c3d5803f048a0a12005c0330522010c016802f0006000431486a90cbe1aac2f28119006a29dc2fe8b690d42221434f86b90dba14c408e8ab300be0fa420284650afe1dc452782150015017e1ec8033000229dc36e80030fb214c4559812308e20ecc0c8857f0926062450087aa806b0a440178017008604640008033005a18a435088850d3e1ae436e85310576017c14d8559076a232c1ad806305da2eec1f38aff092a00d434b87090cf5017e1488001006618a4350888502320aec35585fd16d216b434f80030712192c32683e90aae101423285450792017c189406385220004019802d005e18a435088850086046415d86ab0bfa179434f86b90dba14c42ac83b506b62eec3b8806185222da435c80030066000452a81d90b6e293c3fb8595007201f2021c02f002e010a029c057020100be000854f005a00cc298829100a614e434f86ab0d421aa435c85fd0bca20c432f811916d208141e3810d00c215b42a88ab314ee00bc246860f08e2298c0c3811a80c30a440008531006614e435585e502320f1c2fe83770ad603842ee4035800214c414880330a721aa432f86ab0bca16b400b803514c6287c2e2405f806a02e2029c20500761c8a01ec1a10fed00ee00b8132805f0a4400080330c520814354865f0d4220c434f854f002e168c2a8848d00a500b602c85ca805300cc17782910506257c1398245099900560018017097a05bc05d400f852200cc0d8868f007a1a542f28970800700040018531002a003c29c86a11046005c01487950f1a272c1b984a8805300cc18d8015001e02cc0168001000614c4019831b002a003c05985390d5616b43508029014a01c400140298002000c29880330636005400780b30a721a8435585ad014a1bf2007c003000214c418d85390d42208c45d8029001e00040018531052200cc29c86a70bae1aa431186a110461a7c416805f005e01843648b21002200ec368405f801e00040018531052200cc29c86a70bae1aa432f86a110461a7c35c809100be0dfc07480a1144a21ec06d89610706147c1278ab300c62a942bf8219031e06240c68a5709e6026420080fe80c700040018531052200cc29c869f0d72295453a809100521a9c2eb80170b26295c238405f8066000c1488001012200a400785310a721a9c2eb86a1110a208c35585ad0d3e1ae400a8017014e0584490819305422d94087811f07fe018c552805f14ea01ea031c2910002000c29880330a721a8441189210122003c35585ad0d3e1ae407380d680bf0a4401980170006000429885390d4200a4123875f0e46024435385d70d3e20b4552807b09e62d64008404382661cea01cc5db069600e40d880fc805300a4016c0030522073401940298002000c29882910a721a8444286ab0bca17f408c81e1005a1e141e3802905b600cc0018291000202442ad85310a721a8444288230d3e026c05581e714b60c7c10f83e2805b077404d81e8805300cc00180010a620a4429c86a1110a1e140488a5b1046005400b83e3049a01a2001c2910066010c08c800306fe02a416e800f80b2003a001c0170812000a007c0150df9000e01982910df6000c02180a106fe046446c85c30759000e019801700020c6c00a87ff0f22010c14888c705b21dbc0ec81e90bf617e42d588250006248452c87fb095200a41e58aff08c60a72001c6fb00660c6c00a804300020b6414888c70ede07640f485fb0b92280c00285f50d722a242d58ae5005a093418e837306ea000c079806b030a003c1fb402d80660c6c02182910df60004002811905b22b9446c824d0b861af4501876f03b22a2453a81e90bf617e42d5882514b2296c1fb401585ce00cc1be8291000214c400a85390d42208c4e586ab0bca0654246847d0a9e06043518075005600b402f806302a6055420085ef061e0f6203ac01500660df414880010a6214e4350882313960654246847d00e90056000854f063600cc1488043002a14c40c04033806603ac07187d7002e033a075c0e305ce005c393842d0812005c071809705221d843ff81490756113426083490285033e0fc80ce81c7038c393803301d61d940b182050fb1058e04b83a112f5038e01980e301d705a40b1800101d618a434f86b90ad21c9c04b80170a6200cc4bd8323029e012c23682130b7e0a920b4c16300020a4407586290902168c35088850d5617f45a983210bb9058e393829101d6000431486ab0d4216b444281190f0a10b4052c291023200042988017014a029c16f8a3902d904f629883870279058600082910c521a8441186ab0bfa005c0de851f02fa240a075c0eb0e4e025c00b839481d71c9c04b803305ee1cec1d081b281c70bdc39740dd897e155206bc9e51096074c2d840bd805600b452640b581d60cca019c0b500660b9a05ac01700660d4403bc1610ffd01160d8873e806700cc05e820d008a02d44dc4045800200cc314820d040a02f43728135002e126c04b81630ebe01140498076817b058c14880010c521a84442854f0232120421584048067) (q (ReplayFast.packedGroup 6 0x2050c0d10001026e25c8000813312840004091825a0002046c4470001022e007825280fb12cc000407b8962000203cc265000101d6208800080e7104c000406988320002031c41b000101861fa800080bf0fcc0004053888a0002021c449000101062528000807b0964000403b84ba000201ac44f000100ce4158000805f102c272842e805b15740dc402b80e60002014c00107e21c3421a833f0199005e00083f111b610d408486f7085100560008431088a012c0e08502801f0ff4000c291011a0002005c20d0df9001e106808a8007295403c82848003000c00b80010522001c119877f00161e4421f800f0f2a120400a8b21105e253a00ac29100061dfc11b8231046600cc4a587b10ee9003e1d385e309be08ba005c007046e08d400086290d3e293c3ad4007800e005c0058409002a0e9c5334007801615a401680030066005c00082910a62001c36a800f0a721a7c35586a10d521a9c41686b90bfa16b42f288850cbe175c01481210faa12a41b980bb02322bfc53b846311320af402f803c80530004298802d052200cc00785390d4e175c35088850d5617942fe869f0d72000c00386d50016020c3ea80290c9e1a3c0158a5503be171c180811b16d2165a015c0290522003c00180070daa002c2b4802f005900a600180070016020c3ea800f005a1b540158764801f000c003803b0e5d001e0168033000214c4148800b002e0e9c25485390d3e1aac35385fd0b5a17942eb800f017a001c1f381210eda11740ec8a4f113207a418688d4800f0a4400583a7000214c401680330a721aac2f2800f017a1a9c2eb86a1110a17f434f86b9000e2954014864f006a077c34780390b8e046c5b48594806b000429882910a721a8444286ab0bfa005c13685dd16a60d6404987528053001c148801700160e9c25480010a6200b429c86ab0bca003c05e8475005615dc29285610ac600a2015c29108ee120c0008531006614e434f86b903be29542ad86a90cbe1aac2f285fd0d4200e41ec8bc706b60182014c0010ab614c414880330a721a8444286ab0bfa1a7c00186db08ba05dc0ec8b6905661fdc0f4807d01260cb2003c02d001e000429882910066002c00b83a7095214e435585e50ad21db408c83c7000e037c155875e801f00042988291005a00cc00580170a721a9c2eb86a90cbe1a7c35c882d0ad2000c00780350ab6077c52a802907ce13141f782ed08461d3403d848308ee23b4502864b01da242a014c0010a6200cc00580170a721a7c35c803514aa003c0ef86a70bae1aa43118537008211d401586c9087a01ec1ab82ab0986134c3948593168e00a2015c00b002e14dc01a8041094612b423a80010a6200b401985390d3e1ae452a800f03be1a9c2eb86a90c461aac2d6814100861dec029802b055623ac36840538066005c000807b0b2612fc269835703e5010e0768b470171010600583a7002e15dc29385610086070c020821b00a6199a021c00b002e0e9c2bb85630ac212a4537805d11ee118412d85770ac2148c0bf823b033901060fb8940806b0004005800f0a620e9c29c86a70bae1a7c35c882d006a00042988033098a1d3414883e7084614041f7804108ea2c8c46184f304e20bac17a8187016d010614880010aee1c8c293854d03ee04a4109893e806b002c00b8035094612b423a800f000214c401680330a721a9c2eb86a90c4615a4155875f05de267427884f9000e130c0d181090e4625ac0fb814106ae05640188028806b0e9c2bb87230a4e15842b181c303ee25044b5821b0b1100be08c8007800214c414885390d42221435585fd002e2d745e684050fee084404a83eb000d003e2b48033002e02cc19283a70951002e01980010522002c01787ff0676001401a80430e7604640078063051619a43468b230081018e148800f07ce002c001802f0fb21ffc19d8005006a010c39d8119000207e403187ab0cea0d4c2ad81d9062a1b0c2fa866503d2101c04982410669003e14880170016000c01787d90ffe00b419d8005006a010c39d8119000200cc0fc86dd12961eac01f82ef00c6003c17e81a3035219d42ad81d9068e0c542bd8289028e118c1378ac10f320394073861d0c4e187c11185ff0d7217f4442821316d2193c46582fe80c700cc005802f06760bbc01687ff00061f64002803500861cec01f82910232000436e848308ee19d42ad81d9068e0c542bd814704de16a42778bc910d5010e000803303f2000c3ec8b2b008619d43d584c50ab60bbc5ce81b4806b0a44005802f0ffe0cec36e8033000200d4031873b023201a414586650cd21a34038c3ed118501a6148800b000600bc3ec87ff067600d4031873b02320dcc016803312961eac01f82ef0b0219d2031c005000200cc0fc80030fb22cac33a87ab0ab60bbc02184c514362142021c1f9088100d61b982910016000c01787ff005a0004019833b058211dc3258559076a0d6c01a873b0cea076415b81d90522046401980030fb2252c3d5803f05de15ea01ac291000207e400187d90cea076415b8440805f0b9c005c02d0066005c00082910a6200bc36e86290d3e1aac35086a90d4e20b435c85fd0b5a1794442865f0bae010c08c803514ee002c0908aff11320af401e829b00bf15641da84950c4a048a01ec29115fe0f9c5b48033002e000408e8ab3053a) (ReplayFast.packedGroup 6 0x1c01cc20d0f99001e00385310006025c01c803d0fb210b43d580a700d618dc39d403d8006028410787de8073001c04b80110142000c3ef842d014e1cec3b887950dba043429881b30a7a08041b9869f0d561a8404089770d7216b42f288230ffa045c0858a89113e077c2ca8038801b00f417d828c800f001c006406b8282046400f81f7015201aa014c73b014e23d2006c531005214f435088230d5616b42fe869f0d72028400686dd0f2a1bf43b880a703b2295410081e9021202243fe830503be07dc1e0873a815302cc5bc400d86fa000c298853d04161aac00685ad01a608143af87230dca00fc28b897a8143000c1714029800600441718029021a14c408786dd0f2a1bf439d87710c52029c0ec855b0d3e1aac35086b90bfa16b44118a5503d20f044e88215132d00a600182e30d46153c1be810d0a6214f44e186a108ea208c4bb80a7021200a45e0407b804a01ec32e409f8412026601284268113000c07e804b002f014c00b400d8b4611d4006407d81fa01f2041c097018e096c0ea846c81030c0c02580530a1501f60cb810f09ae0484044404589ae03f4029804b0a0500a61208062801b000c09581c3001a05b200ec0d304c1005e050800d84d2060a004c3a702a9000e00180eb0b81000e18d8003001205bc3bb800d041203da006c003001201640128181000a08740b785650ace12fc1d9800d08ea14fc35385d702ce2414014400d804a00542b88373010900260f885cb0012000c10e802b001a00b423580d705e204c4099400d80560024002800304161cec088800d025211d404081ad0a7e005c35384bf0bae2412006c01d0d5e1eaa004c003043a0024016846b001a01f424c80be801b035c076810f02d21a6c06b80ed02d20032004c02b000a000c369800900fa0264041853f0d5616b4022801d0f5602fc58082bf062e157417082410d5a057c4b94045800608341028045143a1ab44b5886f06c20692041c101024e04bc05482050d3501162ae896a801300ac369810f025205a4004801d030e1eaa004c10f02d20674004852f0a96157406b80ed001b08144374009862e08f405e8145024e102c006400380061e44373800900061e4429886e70f2a00ac392818b046208cc0cd877480070c6c0018059008a1d8405b80830f521fec02680778ad205c40aa8077002a0dcc12f404580060164004c31b009a0022014c2010e45005601283a70aed0026012817102ae00940c0810f02e204a431486ab0b5a00240aa8171004a0e441d183a700022c0403481730d6100260b881290e52020c0aa832506e612ec1d3400383e2172c20f8003000a002436e802b002a1cec3fe86290d3e1aac35386b90b5a175c014847500fa026405f838b023e1eac3b88045040629d4199809312222a241d7402980561cec09487ab005200be04f88f4805304a43d5802b0e7604d405a40098006043c01484750b460dcc1068333012e02b42dc816303c605140938107020a05e40044029841a043c002802902d2067400a802b026a0ccc04982050206049c3af872300d200bc120826f0335040e0158661018723d432440038b96107c01586290d4e175c35486230d5617942d6869f0d72040c002831b03261cec3d58b01000611d404c80c3053e0afc1778799048213c41378973097e057c0a2811a80071eac015873b021e05a400187fd030f0afc1208069024e1a6a001c10f007e1b7427580fd030e01d408487710482000a0c9c02b0c521a9c2eb86a90c461a8441886ab0b5a1a7c081820d032611d402985a3040a0dcc1c0876d034a11d410285530a9e1ae4002819f03c606820d2c079015a25ca0d0c2050132014c07a814501f61394391879904de046a0cfc6090cc20ac4303868f012617c4552402f821e01a411c80f5028a00ba0c9c103033e064c087862902d206743548623000a01a4120823901ea051420584e5023609bc0d08bad01f506863d3819b0649067e08780fd030e01d40938bd4833b2b140348193840a02a20c5c20b0051040e20f802881ef009411640b7807604a408080b7062e237408180f682cf00940c9401d8ffa135c07e8167011209ac00e83c3031502063fe818b0aba02020cdc53f007e0a02021c04308a106660888aea80030b3c0004195954e0002007c00f064d064e007829683230d34000418f873a000202ac055000106361e6800083170e5c00040cb819600020c4c3110001061e133800083030b94000417f85f200020bec24b000105de239800081eb03d4000412f825e00020bac5cd000104ae095800082e7142400040d581aa00020b8c457000105be157800082db10540004023804600020b4c4390001059e253800082cb167400041638b0600020b0c00f03dd049e093800082b30664000415582ce00020a9c6710001050e558800082670e140004125824a0002096c639000103de07b800082531c3400041238cde0002012c025000104861618000823f105c000411d8656000208dc6850001046621b8000821f0fc4000410d886a0002080c8db000103fe440800081fb10c400040ed83960002075c4330001039e0e3800081c70d9400040e1939e000206fc40d0001036e0dd800081af098c00040d18eba0002061c0c30001033e4458000819b071400040bd8a42000205bcb73000102ce548800081532c6c00040a582ca))) (q (q (ReplayFast.packedGroup 6 0x70c095817504d204b200cc003002e240435385d70032053400386448033000c0008015002e2404354865f0d42208c00c82ef003a205402c401d803a016200cc00312021a8441180070dd6234400e4017802a005c1048046802f05bc00ac1f10006001c00b89010d4e175c00a814d00e10056001800112021aac2d6801503ee018c1824017883e000c000831b0a6a002429c86ab0b5a0056007801500521bf200ac31b040a1f7c372872301ca029c488400f800e03ec3d54009800e11440e880168003000c00380010f3e1f5c29a853f0d4e175c354865f003e09dc1aa86f1001213ac26282ef009a13dc0aa81a306e6051c485852901d2008c01540098dae011a000c01f004a001c00086fb0f521d84010807716fe08240a183a700d1000600f80070002150434f86a90d4e188c2eb8167141e002400a800f05de2674016815506e625b40748058801f001c2a086a90c46283c35385d70d3e1bac3688729005a00641b981548013000c262847501aa2c8c39440018006000448086a70bae00245918475083a0052004c0070ebe080c0268008800300942288043032a0154000800e803f0b8c0f8801f00ca107c0018535098a240434f86b90e9a001c41689370d4e175c35486230d5616b4275845f00e61b743d586fd0e76011401f8b0108ea1e84030808102c2118c14f4073800614d4480869f0d4220c4003820d060a18cc109854f02ba1a9c2eb86ab0b5a07ac12d822901ca089c0c280f500e625b41b980810da501ce0018535098a1ae45cb83b90e9a20b449b86eb0da21ca40228a8708f211c2032c41f00c901a604e807880cb01944dc87fc80cb01943ff820d00fa027403c83a506c201cc3c540658006007c29a80070a761aac2d68065009308340244065803e1b4c00185350a761aa432f86ab0bca1a7c35c800700a609dc18a807d01020dcc1d28361028e0044197816900d2192434c869b0c1204242a78a77153e2804559813900c901f6029804b00f9020600381a500f2024c0af80c30d4501f60f1812701ea0efc0c14073831e0ab2030c061024e01ca03cc1a50561007e003807908a2007c0e887d90416005a03cc003000e05243b081f70a6a1314480869f0d521a9c41686b90c46197c2eb89370e9a018c182807108b20bbc59181a7035e2674244848b08f628143258b4880c70834147401f800e07dc228804303a2007c20f806280e3082c3d54063800604ac071809b00a6062403c804f09d2021a016c02d0dae1b82024c7ab0dfa2c0439d4017825611440218016808f00942ba857306e20292016c003098a00b2020c09f02dd001e003803b801a00d60b7802517a215d409183710e0500b61f681ad09ed00ae0018171004a02ec3c081e301ea139c0b5401d814e05c40aa837306e20ea44bb83290212090400880688033000c2a086ab0b5a1a7c41680e9010a011c54d83b0801f0094020804900ea0d8c0084007801e1f34003400f841a001e51f81f10006003c13c8533003a1b743ca86fd000e1cec01587fd005a044401d80a70a720b7c35586a10a3e076c0ee85e510460064089859b006900ee01d87d8805b0074007802b0ffa01fc00186fd0a6600b43ec85390d42208c35585ad0d3e1ae405387950ee229d409e402b8006001c39d8533031a018c3ec81110145001e00186fd0f2a14cc04b802b0ffa001c3ec80a70a721a7c35086b910460a4c0fb84c5070e15fc1098ab8800f04d4003812502bd00ae18181bf029e1664067401d801e00ac105802d012e0072015c00f041600aa01dc03b073500ae04b802b005a01ae1ca872e80c70234040402d80760d3c09a817d0672161c198400f801e112c105800f83e2000c015800f04f214cc03586dd0f2a1bf439d877103b214e416f869f0d561a843538117021620b435c85ad1046175c01687fd00c601c45e5837914d60af415a814a80e3000c29985390d5616b4053831b06e6150a031c003014e0ca4481837b06f100b6001810b022e0424299827900a6012c046802d00c6295412083c1120604e4535406b800614cc015827906fa14f435088231396227c10286e50e461b34053897717722f040648117021600d657b808a805b0874281822909b6089a015c035038604ac0fb815b039e04fc33380d8801f0b8c015844b007609e400780ed06c20562015c02b041600b2022c071000500b601d80ed06c20342015c20502fe02b443740118a4614ac02f8984801f057c0bf4007824a00ec08e8337012208f2001c00301d62912001c003180605bc00187ff05ce000e0038003001b08240b74003800e00ac02c8003004a05bc091815317a200141b98371017614fc53780a70d42044446c4007808a1f3402286fd000e0874007802d00fa0a4c3fe846b0e7602fc4b386ab0bca00343d5819900fd003e37e800f00d61cec00187d9014e23d43d5400f80061f6437e87950dba09e415380110ffa1cec4b386ab0d42179404181130222003a041c10d0106089c10e80ff03da138a041c10f09c208ea022c20d00890036086800c808b001c04180450113082c03f40458416000c002853d0d42208c45d806b008a00f40504083800e0874001801101420224016846b01a6082c04b808307be0bec4bd8a6e811300441538003000a14f43508823117600f6102876d0dca1c8c36680a70485007600e897a800f) (ReplayFast.packedGroup 5 0x175c00781ad09e611d4009802502ae15c400a807b071a0042009c1990f55003e003842d02de1eac017816f001e156c3b8400f800610b4003816f0f5600fc36e85410d4e175c35088230d5616b434f86b9098a13ac299857f05da287c1d9800f0fb2029c4b483bb0ca219542e785d509ee0bcc078400d800200341048001001a0264225400d800e05240b787fd0096003404b846d0cce0c1c02b808f01b60142006c16f0f99002e00186290d3e1ae42a78001001629a4106820b076613ac00780970ad20e54171400b84160024000800d0026005c12d800a802f00bc37c400b800e025c058800b0fa9004e00186290d3e1ae42a785330096123c02982130cce15fc18380dc801b001c07d4009800200241048099083d0026004816f00710026001800102de002426284eb012e003439d854f0a8a0ecc035800f812e001c1a18315026a002c0c883db03920c2a006c003012e05bc00381c30016003c3ca86fd0fb2240405386a110460e1c006400f8006025c2a7800c8017000c13b8343062a04d40c880270c26033437483bd0ea100260008325018a002400b80010e2500260048001064a031400582208013000c0048001064a0314299800f0a721aa4311801701c6039c12082e9050a00c40fb809a801f0314003802080130c9400080c500121b4a006c0c1127d002e04b83e08013039c18386670229000601d81f1000200d450b8058800300240008003001e001c48086a90c46283c006863d00062404354862305de267435385d70d5617942d6800b0039003600189010d52188c177899d000e283c35385d70d5617942d687230dca002e339800b11ea000c01f809503ce2a7c54380b9026e0fea005c01311e90006031800300122404354865f0002003c20f800305de07dc10e800704ee04ac0e1822301ca03cc11383d7163207d40db8373076614b40278341034a0d52004c009001a011a004c1f1083e000c00385330002002c18d80090a7e1aac35086a90b5a208c32f80490636002445d8019007a1ff200cc21d000e014c025822901ca03cc11384db00ce141c2af852705d20c241d980f500ba0f4406d837d0d35002e00c83e50006001c00c8021072614cc00f80170a7e1aac2d68b010015008610687aa803f014c00381f7008604ac073803302ca0c2200cc001000e007c4b386ab0d5216b432f80190ffa1e9c37c82050b1e02ba00cc21d00a6012c11480e50032089a00fc32500b607dc369401d840a1cea00cc4db0a0e157c1748b14802f083439d401581c20b2403a4001802e000400c80150df6300c00387a905de13ac18d806d000605540b8800707960ea402f80e108be)) (q (ReplayFast.packedGroup 3 0xdc12480ab00de006a00ac16f001e001c177800d00221f64036801388120002008c2070001001e00386450002001c0b782070f55003e00085370196081c19d400d80060004003827703f22b1c18a8347108a04ec0a3836902a2037a005c0030a9e057424386b70bae2c8a004c003098a20b435c80f90e9a16c2000c0090002002c02087fe80170b9c004c003001214cc0008007001e10b4005853f0d561794115800d013e004c39d400d82de1f3403f400b801e0024000800d064a0314005873a801f083400480010111002e003821d02ed0026001800902920004003800b085a003427584c508be150435586a70bca) (ReplayFast.packedGroup 2 0x452281f9002200144308003004a2e5437e40038002000c1684005800a004a001c0010c56000c002cc050001000e001800f000e0bbc262800d000a05bc00a86e70d8a1bf4378854f00160df40bd827b10d611e437083b9076a2f241ec831915ea174c344868b0d26208c32f889f041a219c0048b9901de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434379 : (runProg 6 (evenMask 217) (s2434379,get4 s2434379 0) p2434379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h52 h58 h64 h75 h91 h93 h96 h107 h122 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2434379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4166,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u30 (R u26 Z1505 26) 30),Z2560,Z3601⟩,⟨(R u71 Z364 71),(R (R Z1842 u44 44) u52 52),Z2764,Z3820⟩,⟨(R u65 Z843 65),Z2052,(R Z2906 u128 128),Z3960⟩,⟨(R Z1127 u94 94),Z2343,(R Z3234 u64 64),Z4086⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1597 91),(R Z2616 u52 52),Z3654⟩,⟨Z453,(R u101 Z1890 101),Z2786,Z3859⟩,⟨Z887,Z2135,(R (R u57 Z2929 57) u58 58),Z3980⟩,⟨(R u71 Z1175 71),Z2371,Z3328,Z4107⟩⟩,⟨⟨Z163,Z1712,Z2682,Z3710⟩,⟨(R Z620 u5 5),(R u37 Z1913 37),Z2807,Z3884⟩,⟨(R u91 Z952 91),(R (R u107 Z2217 107) u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4003⟩,⟨(R u96 Z1217 96),(R u107 Z2414 107),Z3432,Z4125⟩⟩,⟨⟨(R u7 Z311 7),Z1754,Z2699,Z3763⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1988 71) 101),Z2850,(R Z3940 u76 76)⟩,⟨Z1022,(R u101 Z2307 101),(R u121 Z3136 121),(R Z4054 u93 93)⟩,⟨(R u57 Z1254 57),(R Z2486 u128 128),Z3510,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u30 (R u26 Z1517 26) 30),(R (R Z2567 u52 52) u58 58),Z3613⟩,⟨(R u71 Z368 71),Z1860,Z2768,Z3826⟩,⟨Z864,Z2059,(R Z2910 u128 128),Z3967⟩,⟨(R u7 Z1137 7),Z2354,(R (R Z3259 u123 123) u128 128),Z4093⟩⟩,⟨⟨(R u65 Z71 65),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z2642 u123 123),Z3661⟩,⟨(R u26 Z459 26),(R u101 Z1896 101),Z2792,Z3863⟩,⟨Z902,(R (R Z2143 u44 44) u58 58),(R u121 Z2942 121),Z3987⟩,⟨Z1189,Z2375,Z3336,Z4111⟩⟩,⟨⟨Z183,Z1727,Z2686,Z3733⟩,⟨Z652,(R u101 Z1936 101),Z2815,Z3899⟩,⟨Z970,(R u107 Z2254 107),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4007⟩,⟨(R u96 Z1222 96),Z2439,Z3437,Z4129⟩⟩,⟨⟨(R u71 Z332 71),Z1760,(R u101 Z2729 101),Z3778⟩,⟨Z771,Z2011,Z2858,(R Z3947 u76 76)⟩,⟨Z1053,(R u101 Z2316 101),Z3158,(R Z4059 u93 93)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u57 Z2493 57),Z3524,Z4153⟩⟩⟩,⟨⟨⟨Z35,(R (R u30 Z1524 30) u32 32),(R Z2588 u122 122),Z3635⟩,⟨(R u1 Z392 1),Z1868,Z2772,Z3830⟩,⟨(R u26 Z875 26),(R u57 Z2074 57),(R u57 Z2921 57),Z3971⟩,⟨(R u7 Z1148 7),Z2361,Z3317,Z4097⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1666 1) 37),Z2674,Z3668⟩,⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R u101 (R Z1904 u69 69) 101),Z2796,Z3874⟩,⟨(R Z911 u90 90),(R Z2164 u122 122),(R u57 Z3000 57),Z3992⟩,⟨Z1201,Z2381,Z3380,Z4115⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z1734,Z2690,Z3754⟩,⟨Z693,(R u101 Z1940 101),Z2830,Z3915⟩,⟨(R (R Z992 u28 28) u52 52),Z2261,(R u57 Z3110 57),Z4012⟩,⟨(R u96 Z1226 96),(R Z2457 u44 44),Z3469,Z4134⟩⟩,⟨⟨(R u7 Z339 7),(R Z1787 u43 43),(R u101 Z2740 101),Z3784⟩,⟨(R Z782 u32 32),Z2029,(R (R Z2880 u52 52) u64 64),(R Z3951 u76 76)⟩,⟨(R u30 Z1087 30),Z2325,(R (R Z3205 u122 122) u128 128),(R Z4063 u93 93)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R u121 Z2516 121),Z3547,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1574 u27 27) u32 32),(R Z2592 u122 122),Z3645⟩,⟨Z447,(R u37 Z1879 37),Z2780,Z3835⟩,⟨(R u26 Z879 26),(R u121 (R u107 Z2102 107) 121),(R u57 Z2925 57),Z3976⟩,⟨(R u71 Z1165 71),Z2367,Z3322,Z4102⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1692 65) 101),Z2678,Z3696⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u37 Z1908 37),Z2802,Z3880⟩,⟨Z924,(R Z2169 u122 122),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3996⟩,⟨(R u96 Z1210 96),Z2392,Z3386,Z4121⟩⟩,⟨⟨Z289,Z1750,Z2694,Z3759⟩,⟨(R Z702 u94 94),(R u37 (R u7 Z1962 7) 37),Z2839,Z3927⟩,⟨Z1017,(R u37 Z2278 37),(R u57 Z3117 57),Z4016⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2482 u128 128),Z3496,Z4138⟩⟩,⟨⟨(R u7 Z343 7),Z1818,Z2755,Z3811⟩,⟨(R (R Z806 u76 76) u79 79),Z2034,(R (R Z2885 u52 52) u64 64),(R Z3956 u76 76)⟩,⟨Z1112,Z2336,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4082⟩,⟨(R u96 (R u91 Z1427 91) 96),(R u121 Z2529 121),Z3568,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4167,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u30 (R u26 Z1506 26) 30),(R (R Z2562 u52 52) u58 58),Z3603⟩,⟨(R u71 Z365 71),(R (R Z1843 u44 44) u52 52),Z2765,Z3821⟩,⟨(R u65 Z845 65),Z2054,(R Z2907 u128 128),Z3961⟩,⟨(R Z1128 u94 94),Z2344,(R Z3235 u64 64),Z4090⟩⟩,⟨⟨(R u65 Z68 65),(R u96 (R Z1653 u94 94) 96),(R Z2618 u52 52),Z3656⟩,⟨(R u26 Z454 26),(R u101 Z1891 101),Z2788,Z3860⟩,⟨Z891,(R (R Z2138 u44 44) u58 58),(R u121 Z2939 121),(R Z3983 u93 93)⟩,⟨Z1182,Z2372,Z3331,Z4108⟩⟩,⟨⟨Z164,Z1723,Z2683,Z3712⟩,⟨(R Z621 u5 5),(R u101 Z1932 101),Z2808,Z3885⟩,⟨(R u91 Z954 91),(R u107 Z2250 107),Z3098,Z4004⟩,⟨(R u96 Z1219 96),(R u107 Z2420 107),Z3433,Z4126⟩⟩,⟨⟨(R u7 Z312 7),Z1755,Z2700,Z3764⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1997 71) 101),Z2855,(R Z3941 u76 76)⟩,⟨Z1025,(R u101 Z2310 101),(R u121 Z3137 121),(R Z4055 u93 93)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z2487 u128 128),Z3512,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u30 (R u26 Z1518 26) 30),Z2568,Z3620⟩,⟨(R u71 Z369 71),Z1864,Z2769,Z3827⟩,⟨(R u26 Z866 26),Z2060,(R Z2911 u128 128),Z3968⟩,⟨(R u7 Z1139 7),Z2356,(R (R Z3260 u123 123) u128 128),Z4094⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u96 Z1657 96) u128 128),(R Z2644 u123 123),Z3663⟩,⟨(R u26 Z460 26),(R u101 Z1898 101),Z2793,Z3864⟩,⟨Z903,Z2145,(R u121 Z2943 121),Z3988⟩,⟨Z1194,Z2376,Z3337,Z4112⟩⟩,⟨⟨Z186,Z1728,Z2687,Z3742⟩,⟨Z653,(R u101 Z1937 101),Z2817,Z3901⟩,⟨Z971,(R u107 Z2255 107),(R (R Z3102 u122 122) u123 123),Z4008⟩,⟨(R u96 Z1223 96),Z2444,Z3439,Z4130⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1761,(R u101 Z2732 101),Z3780⟩,⟨Z773,Z2025,Z2859,(R Z3948 u76 76)⟩,⟨Z1056,(R u101 Z2317 101),(R u30 Z3178 30),(R Z4060 u93 93)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R u57 Z2497 57),Z3534,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1553,(R Z2589 u122 122),Z3639⟩,⟨Z440,Z1869,Z2776,Z3831⟩,⟨Z876,(R Z2086 u43 43),(R u57 Z2922 57),Z3973⟩,⟨(R u7 Z1149 7),Z2362,Z3318,Z4098⟩⟩,⟨⟨Z153,(R u37 (R u1 Z1672 1) 37),Z2675,Z3670⟩,⟨Z557,Z1905,Z2797,Z3875⟩,⟨(R Z915 u90 90),(R Z2166 u122 122),(R u57 Z3001 57),Z3993⟩,⟨(R Z1203 u32 32),Z2382,Z3382,Z4118⟩⟩,⟨⟨Z247,Z1735,Z2691,Z3756⟩,⟨Z696,(R u101 Z1941 101),Z2833,Z3918⟩,⟨(R (R Z994 u28 28) u52 52),Z2263,(R u57 Z3111 57),Z4013⟩,⟨Z1227,(R (R Z2458 u44 44) u64 64),Z3470,Z4135⟩⟩,⟨⟨(R u7 Z340 7),(R Z1791 u43 43),Z2748,Z3789⟩,⟨(R u96 Z798 96),Z2030,(R (R Z2881 u52 52) u64 64),(R Z3953 u76 76)⟩,⟨(R u30 Z1091 30),Z2329,(R (R (R Z3206 u94 94) u122 122) u128 128),(R Z4064 u93 93)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R u121 Z2519 121),Z3550,Z4158⟩⟩⟩,⟨⟨⟨Z61,(R u96 (R u91 Z1584 91) 96),(R Z2593 u122 122),Z3651⟩,⟨(R u26 Z450 26),(R u37 Z1885 37),Z2781,Z3837⟩,⟨Z880,Z2117,(R u57 Z2926 57),Z3977⟩,⟨(R u71 Z1169 71),Z2368,Z3324,Z4103⟩⟩,⟨⟨Z159,(R u101 (R u65 Z1698 65) 101),Z2679,Z3701⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z1910 37),Z2803,Z3881⟩,⟨(R Z943 u27 27),(R u107 Z2201 107),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3997⟩,⟨Z1212,(R Z2404 u43 43),Z3388,Z4122⟩⟩,⟨⟨Z290,Z1751,Z2695,Z3760⟩,⟨(R Z703 u94 94),(R u37 (R u7 Z1971 7) 37),Z2841,Z3931⟩,⟨Z1018,(R u37 Z2281 37),(R u57 Z3118 57),(R Z4051 u93 93)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2483,Z3500,Z4139⟩⟩,⟨⟨(R u7 Z344 7),Z1822,Z2757,Z3813⟩,⟨Z811,Z2048,Z2886,(R Z3957 u76 76)⟩,⟨(R Z1123 u94 94),Z2340,Z3211,Z4083⟩,⟨(R u91 Z1429 91),(R u121 Z2532 121),Z3569,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u30 (R u26 Z1507 26) 30),(R (R Z2563 u52 52) u58 58),Z3604⟩,⟨(R u71 Z366 71),(R (R Z1844 u44 44) u52 52),Z2766,Z3823⟩,⟨(R u65 Z847 65),Z2056,Z2908,(R Z3964 u93 93)⟩,⟨Z1129,Z2346,(R Z3236 u64 64),Z4091⟩⟩,⟨⟨(R u65 Z69 65),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z2619 u52 52),Z3658⟩,⟨Z455,(R u101 Z1892 101),Z2790,Z3861⟩,⟨Z894,(R (R Z2140 u44 44) u58 58),(R u121 Z2940 121),Z3985⟩,⟨Z1183,Z2373,Z3333,Z4109⟩⟩,⟨⟨Z179,Z1724,Z2684,Z3713⟩,⟨(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R u101 Z1933 101),Z2811,(R Z3895 u76 76)⟩,⟨(R u91 Z958 91),(R u107 Z2251 107),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4005⟩,⟨Z1220,(R Z2432 u79 79),Z3434,Z4127⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1758,(R u37 Z2703 37),Z3775⟩,⟨Z758,(R u101 (R u71 Z1999 71) 101),Z2856,(R (R Z3944 u76 76) u93 93)⟩,⟨(R Z1046 u5 5),(R u101 Z2311 101),(R u121 Z3142 121),(R Z4056 u93 93)⟩,⟨(R u30 (R u26 Z1294 26) 30),Z2488,Z3515,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u30 (R u26 Z1519 26) 30),Z2570,Z3632⟩,⟨(R u71 Z370 71),Z1865,Z2770,Z3828⟩,⟨Z868,Z2064,(R u57 Z2919 57),Z3969⟩,⟨(R u7 Z1143 7),Z2358,(R (R Z3262 u123 123) u128 128),Z4095⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z2645 u123 123),Z3665⟩,⟨Z484,(R u101 Z1899 101),Z2794,Z3866⟩,⟨Z906,Z2148,(R u121 Z2944 121),Z3989⟩,⟨Z1195,Z2377,Z3339,Z4113⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1729,Z2688,Z3745⟩,⟨(R u30 Z668 30),(R u101 Z1938 101),Z2824,(R Z3907 u93 93)⟩,⟨Z973,(R u107 Z2257 107),Z3105,Z4010⟩,⟨Z1224,Z2450,Z3443,Z4131⟩⟩,⟨⟨Z334,Z1763,(R u101 Z2734 101),Z3782⟩,⟨Z776,Z2026,Z2862,(R Z3949 u76 76)⟩,⟨(R (R Z1075 u69 69) u93 93),(R u101 Z2320 101),(R (R Z3179 u58 58) u64 64),(R Z4061 u93 93)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R u57 Z2499 57),Z3545,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1568,Z2590,Z3641⟩,⟨(R u26 Z443 26),(R u37 Z1873 37),Z2777,Z3832⟩,⟨Z877,(R u121 (R u107 Z2093 107) 121),(R u57 Z2923 57),Z3974⟩,⟨(R u71 Z1161 71),Z2365,Z3319,Z4099⟩⟩,⟨⟨Z155,(R u37 (R u1 Z1677 1) 37),Z2676,Z3690⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u37 Z1906 37),Z2798,Z3876⟩,⟨Z917,(R Z2167 u122 122),(R u57 Z3010 57),Z3994⟩,⟨(R Z1206 u32 32),Z2385,Z3384,Z4119⟩⟩,⟨⟨(R Z269 u5 5),Z1737,Z2692,Z3757⟩,⟨(R Z699 u94 94),Z1957,Z2834,Z3921⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2275 u76 76),(R u57 Z3112 57),Z4014⟩,⟨(R u96 Z1228 96),(R (R Z2460 u44 44) u64 64),Z3475,Z4136⟩⟩,⟨⟨(R u7 Z341 7),(R u107 Z1799 107),Z2753,Z3791⟩,⟨(R u96 Z800 96),Z2031,(R Z2882 u52 52),(R Z3954 u76 76)⟩,⟨(R u30 Z1094 30),Z2330,(R (R (R Z3207 u94 94) u122 122) u128 128),Z4079⟩,⟨(R (R u91 Z1389 91) u123 123),(R u121 Z2523 121),Z3563,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 (R u91 Z1586 91) 96),Z2594,Z3652⟩,⟨Z451,(R u37 (R Z1888 u5 5) 37),Z2783,Z3854⟩,⟨(R u26 Z882 26),Z2122,(R u57 Z2927 57),Z3978⟩,⟨(R u71 Z1171 71),Z2369,Z3325,Z4104⟩⟩,⟨⟨Z160,(R u101 (R u65 Z1703 65) 101),Z2680,Z3703⟩,⟨Z599,(R u37 Z1911 37),Z2804,Z3882⟩,⟨(R u91 Z945 91),(R u107 (R u75 Z2203 75) 107),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3998⟩,⟨(R u96 Z1213 96),(R u107 Z2409 107),Z3390,Z4123⟩⟩,⟨⟨Z293,Z1752,Z2696,Z3761⟩,⟨(R Z704 u94 94),(R u37 (R u7 Z1973 7) 37),Z2843,Z3935⟩,⟨Z1020,Z2299,(R u57 Z3123 57),(R Z4052 u93 93)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z2484 u128 128),Z3501,Z4147⟩⟩,⟨⟨Z360,Z1831,Z2758,Z3816⟩,⟨(R u1 Z814 1),Z2049,Z2888,(R Z3958 u76 76)⟩,⟨(R Z1124 u94 94),Z2341,(R Z3232 u64 64),Z4084⟩,⟨(R u96 Z1438 96),Z2541,Z3570,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u30 Z1508 30),(R (R Z2565 u52 52) u58 58),Z3610⟩,⟨(R u71 Z367 71),Z1852,Z2767,Z3825⟩,⟨Z859,Z2057,(R Z2909 u128 128),Z3966⟩,⟨(R u7 Z1135 7),Z2353,(R (R Z3258 u123 123) u128 128),Z4092⟩⟩,⟨⟨(R u65 Z70 65),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z2641 u123 123),Z3660⟩,⟨(R u26 Z456 26),(R u101 Z1895 101),Z2791,Z3862⟩,⟨Z897,(R (R Z2141 u44 44) u58 58),(R u121 Z2941 121),Z3986⟩,⟨Z1186,Z2374,Z3335,Z4110⟩⟩,⟨⟨Z180,Z1726,Z2685,Z3715⟩,⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),(R u101 Z1934 101),Z2813,Z3897⟩,⟨(R u91 Z961 91),(R u107 Z2252 107),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4006⟩,⟨Z1221,Z2435,Z3436,Z4128⟩⟩,⟨⟨(R u71 Z321 71),Z1759,(R u37 Z2716 37),Z3776⟩,⟨Z765,(R u101 (R u71 Z2000 71) 101),Z2857,(R Z3946 u76 76)⟩,⟨Z1050,(R u101 Z2313 101),(R u121 Z3143 121),(R Z4058 u93 93)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R u57 Z2490 57),Z3519,Z4152⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u30 Z1520 30),Z2580,Z3633⟩,⟨Z386,Z1867,Z2771,Z3829⟩,⟨(R u26 Z873 26),(R u57 Z2070 57),(R u57 Z2920 57),Z3970⟩,⟨(R u7 Z1146 7),Z2359,(R Z3263 u123 123),Z4096⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1659,(R Z2646 u123 123),Z3666⟩,⟨(R (R (R Z487 u73 73) u76 76) u90 90),(R u101 Z1901 101),Z2795,Z3868⟩,⟨Z909,Z2154,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3990⟩,⟨Z1198,Z2378,Z3359,Z4114⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1732,Z2689,Z3746⟩,⟨(R u30 Z671 30),(R u101 Z1939 101),Z2829,Z3912⟩,⟨Z976,Z2260,(R u57 Z3106 57),Z4011⟩,⟨(R u96 Z1225 96),(R (R Z2456 u44 44) u64 64),Z3446,Z4133⟩⟩,⟨⟨(R u7 Z336 7),Z1765,(R u101 Z2736 101),Z3783⟩,⟨(R Z779 u32 32),Z2028,Z2863,(R Z3950 u76 76)⟩,⟨Z1076,(R u101 Z2322 101),Z3192,(R Z4062 u93 93)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R u57 Z2503 57),Z3546,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1569,(R Z2591 u122 122),Z3644⟩,⟨Z444,(R u37 Z1875 37),Z2778,Z3833⟩,⟨(R u26 Z878 26),(R u121 Z2096 121),(R u57 Z2924 57),Z3975⟩,⟨(R u71 Z1163 71),Z2366,Z3321,Z4100⟩⟩,⟨⟨Z157,(R u37 (R u1 Z1678 1) 37),Z2677,Z3691⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u37 Z1907 37),Z2799,Z3877⟩,⟨Z921,(R Z2168 u122 122),Z3052,Z3995⟩,⟨Z1209,Z2386,Z3385,Z4120⟩⟩,⟨⟨Z287,Z1749,Z2693,Z3758⟩,⟨(R Z701 u94 94),Z1958,Z2837,Z3925⟩,⟨(R (R Z996 u28 28) u52 52),Z2276,(R u57 Z3116 57),Z4015⟩,⟨Z1235,(R (R Z2461 u44 44) u64 64),Z3477,Z4137⟩⟩,⟨⟨(R u7 Z342 7),(R Z1814 u67 67),Z2754,Z3810⟩,⟨(R u96 Z804 96),Z2033,(R (R Z2884 u52 52) u64 64),(R Z3955 u76 76)⟩,⟨Z1099,Z2332,(R (R Z3209 u94 94) u122 122),Z4080⟩,⟨(R u96 (R u91 Z1425 91) 96),(R u121 Z2525 121),Z3564,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1588 96),(R Z2615 u52 52),Z3653⟩,⟨(R u26 Z452 26),(R u101 Z1889 101),Z2784,Z3858⟩,⟨(R u26 Z884 26),Z2126,(R u57 Z2928 57),Z3979⟩,⟨(R u71 Z1174 71),Z2370,Z3327,Z4105⟩⟩,⟨⟨Z161,(R u101 (R u65 Z1704 65) 101),Z2681,Z3708⟩,⟨Z609,(R u37 Z1912 37),Z2806,Z3883⟩,⟨(R u91 Z948 91),(R u107 (R u75 Z2205 75) 107),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),(R Z4001 u93 93)⟩,⟨Z1215,Z2411,Z3397,Z4124⟩⟩,⟨⟨(R u7 Z303 7),Z1753,Z2698,Z3762⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1974 7) 37),Z2847,(R Z3939 u76 76)⟩,⟨Z1021,(R u101 Z2304 101),(R u121 Z3132 121),(R Z4053 u93 93)⟩,⟨(R u57 Z1253 57),(R Z2485 u128 128),Z3505,Z4148⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1839 u44 44) u52 52),Z2760,Z3818⟩,⟨Z833,Z2051,Z2889,(R Z3959 u76 76)⟩,⟨(R Z1126 u94 94),Z2342,(R Z3233 u64 64),Z4085⟩,⟨Z1473,Z2551,Z3589,Z4165⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434379 ok2434379)
