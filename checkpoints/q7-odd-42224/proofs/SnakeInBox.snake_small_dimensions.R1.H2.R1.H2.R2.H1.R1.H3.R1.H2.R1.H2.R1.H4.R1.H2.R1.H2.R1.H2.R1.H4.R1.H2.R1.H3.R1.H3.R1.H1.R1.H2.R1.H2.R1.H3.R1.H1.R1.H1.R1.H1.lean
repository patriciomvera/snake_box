import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2477452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274936360) (lf 57349) (lf 57349)) (lf 100617059360931) (lf 14027432133) (lf 139104127393965)) (node (node (lf 86321394720901) (lf 13423370312) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 123709622493337) (lf 68727664771132)) (node (lf 87421443301523) (lf 4501284809600976371738) (lf 69825364451415) (lf 3277117)) (node (lf 6375596055) (lf 97926090784102505085681668) (lf 130857387475110) (lf 1572999))) (node (node (node (lf 1089541) (lf 13892943916) (lf 1089541) (lf 1089541)) (lf 128104447402149) (lf 1827023) (lf 1076488969238724782)) (node (node (lf 1302673) (lf 16913031292) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 53332555817045) (lf 140754603065534)) (node (lf 17593863946248) (lf 11658900734477227884572) (lf 9371950412022486253726) (lf 3342663)) (node (lf 10625473221738958618640) (lf 98531217785703672605851654) (lf 7047258153) (lf 15301927012))) (node (node (node (lf 319495) (lf 14362787926) (lf 319495) (lf 319495)) (lf 10994520702001000833058) (lf 1008921229322190992) (lf 1007715)) (node (node (lf 2951695242168969035784) (lf 15034081376) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 864788446912512144) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 1153045214564942040) (lf 3277149)) (node (lf 3020234789) (lf 128107132035269) (lf 7315742819) (lf 13892780056))) (node (node (node (lf 40134926082057) (lf 126456320278586) (lf 40134926082057) (lf 40134926082057)) (lf 59927477723173) (lf 531476438915366934) (lf 7986798679)) (node (node (lf 117108257235091) (lf 125358687682646) (lf 117108257235091) (lf 117108257235091)) (lf 104465954168998) (lf 121510330736797) (lf 3195163)) (node (lf 414364153214640154) (lf 1153027620231119024) (lf 486445941139456036) (lf 3252619)) (node (lf 125905692565637) (lf 1679555) (lf 8389501029) (lf 10469629980)))) (node (node (node (node (lf 548883) (lf 123156577386536) (lf 548883) (lf 548883)) (lf 8486322024707295297670) (lf 13758931085) (lf 7449960551)) (node (node (lf 95118293049477) (lf 1695939) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 977398781112287384) (lf 16980484317)) (node (lf 118208171548823) (lf 12752216218) (lf 105785658223678075989245982) (lf 3244351)) (node (lf 14966579355) (lf 125907840344261) (lf 57731273498697) (lf 13422878792))) (node (node (node (lf 4630814725) (lf 125355869110316) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 6510223437) (lf 7449976881)) (node (node (lf 1433735) (lf 13893173320) (lf 1433735) (lf 1433735)) (lf 3288703017) (lf 51133398294557) (lf 141304359002337)) (node (lf 119307280507029) (lf 1432179320012783646) (lf 53332689952801) (lf 3260747)) (node (lf 6644080675) (lf 8486430125394151096454) (lf 7047028777) (lf 16912539772))) (node (node (node (lf 1368199) (lf 16912924796) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 6107619411) (lf 811059)) (node (node (lf 11879456905) (lf 15436734566) (lf 11879456905) (lf 11879456905)) (lf 3959840803) (lf 139103322218715) (lf 3350935)) (node (lf 102814874558611) (lf 140200551833759) (lf 6913040483) (lf 3277151)) (node (lf 6778331173) (lf 7969930299079227113608) (lf 4501501009324950700074) (lf 125354526933016))) (node (node (node (lf 92918464454789) (lf 1597632) (lf 92918464454789) (lf 92918464454789)) (lf 95119232770189) (lf 122060287959238) (lf 8389615675)) (node (node (lf 117108257235077) (lf 125359358771296) (lf 117108257235077) (lf 117108257235077)) (lf 104465886920854) (lf 8265136760400524181660) (lf 3244321)) (node (lf 121506572181645) (lf 680003) (lf 1062977070777794724) (lf 10201653272)) (node (lf 1026915284316102788) (lf 1925327) (lf 8389500973) (lf 123155772080156)))) (node (node (node (node (lf 1335429) (lf 139649252048936) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 8707854109071898083468) (lf 7449927727)) (node (node (lf 253969) (lf 14362894422) (lf 253969) (lf 253969)) (lf 12819243183) (lf 6241869907) (lf 572024230805094494)) (node (lf 118209782210711) (lf 4094124061) (lf 140202833862871) (lf 3350935)) (node (lf 999903581552459926) (lf 117111747289221) (lf 7047274537) (lf 1695879))) (node (node (node (lf 11074117765) (lf 12483739706) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123428) (lf 6510223377) (lf 60480388137008)) (node (node (lf 1187857) (lf 126457259802696) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 53332555767837) (lf 141304291885280)) (node (lf 972878684850667668) (lf 140200686117051) (lf 53332622835744) (lf 3244369)) (node (lf 11476967587) (lf 40136939708425) (lf 128108608430249) (lf 92369177608216))) (node (node (node (lf 22541129293829) (lf 13087752250) (lf 22541129293829) (lf 22541129293829)) (lf 129205167022243) (lf 51132995625029) (lf 2072789)) (node (node (lf 3422740499) (lf 17047347326) (lf 3422740499) (lf 3422740499)) (lf 491570) (lf 139103053766813) (lf 3211535)) (node (lf 120409073868947) (lf 106115691389105) (lf 6913024035) (lf 3228003)) (node (lf 6778298373) (lf 647245) (lf 130857723322538) (lf 92369446043676))) (node (node (node (lf 110512261111941) (lf 14228652116) (lf 110512261111941) (lf 110512261111941)) (lf 130303739076749) (lf 122060220711062) (lf 8255266875)) (node (node (lf 954848892909928580) (lf 126459138850916) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115288604825) (lf 9298167940976408625308) (lf 3211559)) (node (lf 990878240020267148) (lf 1613893) (lf 4353927054535982596134) (lf 11275395112)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 68726792233005) (lf 139648446742556)))) (node (node (node (node (lf 1335443) (lf 11543273516) (lf 1335443) (lf 1335443)) (lf 468396903785332744) (lf 778319) (lf 69826438291503)) (node (node (lf 647199) (lf 15302418532) (lf 647199) (lf 647199)) (lf 16040452267) (lf 14832853147) (lf 572022031244836926)) (node (lf 7896026205551422750854) (lf 68723570860061) (lf 140202699612319) (lf 3342661)) (node (lf 18143888220177) (lf 8412634141899923931268) (lf 860261) (lf 14362402902))) (node (node (node (lf 13221798021) (lf 13423263816) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 123709085556881) (lf 1007735)) (node (node (lf 5435957257) (lf 14228774996) (lf 5435957257) (lf 5435957257)) (lf 97318390276241) (lf 68725718556749) (lf 3162371)) (node (lf 1269787) (lf 140200686117039) (lf 141302345474265) (lf 3342675)) (node (lf 2751766563) (lf 468414498119122952) (lf 128108541313192) (lf 12886147096))) (node (node (node (lf 40134925950981) (lf 116560715481146) (lf 40134925950981) (lf 40134925950981)) (lf 33538393350187) (lf 6174711876) (lf 974951)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 105015777091735) (lf 139103322218701) (lf 3211543)) (node (lf 1286173) (lf 106115624272048) (lf 59930162520101) (lf 3195245)) (node (lf 125905692565667) (lf 876623) (lf 7315742765) (lf 12886179868))) (node (node (node (lf 110512261243017) (lf 15436611686) (lf 110512261243017) (lf 110512261243017)) (lf 1062944631225090188) (lf 123709622509769) (lf 68727731888189)) (node (node (lf 47830433718291) (lf 139653412798566) (lf 47830433718291) (lf 47830433718291)) (lf 34638710399019) (lf 53332690034719) (lf 3195179)) (node (lf 4228128799) (lf 46734143692805) (lf 130857454854342) (lf 1491079)) (node (lf 100616656707747) (lf 7315529805) (lf 139104127639725) (lf 12886278184))))) (node (node (node (node (node (lf 155653) (lf 13892911144) (lf 155653) (lf 155653)) (lf 127005875298467) (lf 14832771277) (lf 1135037413930598604)) (node (node (lf 95117487743109) (lf 647235) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 119311307448473) (lf 68726725247036)) (node (lf 100615582834835) (lf 105015911211163) (lf 69825364418591) (lf 3309885)) (node (lf 6375858207) (lf 97926681079912863791333380) (lf 1908841) (lf 548871))) (node (node (node (lf 872488965) (lf 116559775957036) (lf 872488965) (lf 872488965)) (lf 101716705222823) (lf 1958095) (lf 1144045712696787118)) (node (node (lf 1433745) (lf 17046683715) (lf 1433745) (lf 1433745)) (lf 26941189365801) (lf 68725987057755) (lf 140754602934462)) (node (lf 2147688456) (lf 1564735) (lf 1843297) (lf 3162443)) (node (lf 10625756950164884652048) (lf 98531217821735768159698950) (lf 57731139051561) (lf 15435874311))) (node (node (node (lf 581639) (lf 15033876576) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 5839167571) (lf 1007699)) (node (node (lf 9731940489) (lf 15301640271) (lf 9731940489) (lf 9731940489)) (lf 483379) (lf 105181121531399715726917660) (lf 3285391)) (node (lf 87421711769747) (lf 140200551866543) (lf 1153045214564942032) (lf 3162463)) (node (lf 24741763391493) (lf 114912455598217) (lf 7315742763) (lf 116558433779736))) (node (node (node (lf 79791760533807327459983364) (lf 138550948364346) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318390292645) (lf 531472590289027094) (lf 8523849851)) (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (lf 104465954168982) (lf 139103053717661) (lf 3244315)) (node (lf 86322065875085) (lf 140750441873584) (lf 468429893160960036) (lf 3187075)) (node (lf 1026915284316102818) (lf 1794253) (lf 7315693645) (lf 13892812828)))) (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 15906611405) (lf 8523735147)) (node (node (lf 112711552966797) (lf 14227767363) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 1008925627771322520) (lf 140754468831452)) (node (lf 118209782161559) (lf 104466155389082) (lf 123710025195735) (lf 3277119)) (node (lf 12819095703) (lf 125908377215173) (lf 57731273498665) (lf 647175))) (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (lf 128104984289445) (lf 6510223433) (lf 7449747505)) (node (node (lf 1695903) (lf 116561655005256) (lf 1695903) (lf 1695903)) (lf 3288702993) (lf 68725718605853) (lf 141304359002305)) (node (lf 119309428007061) (lf 106115691405495) (lf 53332555735073) (lf 3293515)) (node (lf 2886000675) (lf 8486466157489704943750) (lf 7047028777) (lf 17046683655))) (node (node (node (lf 1630343) (lf 17047142526) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 5839151123) (lf 679987)) (node (node (lf 14026940553) (lf 16912449615) (lf 14026940553) (lf 14026940553)) (lf 3959840787) (lf 123709890977949) (lf 3178761)) (node (lf 120409073885339) (lf 7084410014100092207262) (lf 7181475939) (lf 3318163)) (node (lf 55528088969221) (lf 8560226109437932765320) (lf 16040960235) (lf 126454038577176))) (node (node (node (lf 110510650499205) (lf 13423345736) (lf 110510650499205) (lf 110510650499205)) (lf 130303739125925) (lf 999917878962077846) (lf 8523833451)) (node (node (lf 117108525670533) (lf 126458870415456) (lf 117108525670533) (lf 117108525670533)) (lf 106115288719529) (lf 9298167940976811344028) (lf 3277089)) (node (lf 86321998758028) (lf 811075) (lf 1892455) (lf 10469212167)) (node (lf 1368103) (lf 1794243) (lf 7315497005) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 12215222316) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 1695823) (lf 8523735087)) (node (node (lf 385041) (lf 15033172035) (lf 385041) (lf 385041)) (lf 16040468655) (lf 6376087635) (lf 572024230805094462)) (node (lf 6715326495144419672198) (lf 8389107771) (lf 123710025162911) (lf 3178821)) (node (lf 18144022470681) (lf 125907840311429) (lf 7047274569) (lf 14227767303))) (node (node (node (lf 13221601413) (lf 1573046) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 101553310987325458780586000) (lf 60480387940400)) (node (node (lf 5435957261) (lf 138551887888456) (lf 5435957261) (lf 5435957261)) (lf 106114751783085) (lf 68725987057741) (lf 141304291885248)) (node (lf 7969822186296669536392) (lf 106115691372719) (lf 53332488618016) (lf 3342673)) (node (lf 11476983971) (lf 44535120453641) (lf 128108474212521) (lf 94568200896536))) (node (node (node (lf 40133315338245) (lf 109963645616186) (lf 40133315338245) (lf 40133315338245)) (lf 1053937981860438178) (lf 50583239802948) (lf 1876181)) (node (node (lf 5570224147) (lf 117661971955796) (lf 5570224147) (lf 5570224147)) (lf 409636) (lf 123709890928845) (lf 3244303)) (node (lf 981871590655615122) (lf 141300197744825) (lf 106993846205060452603936802) (lf 3260771)) (node (lf 88255274378863047984037892) (lf 630851) (lf 1941613) (lf 94568469331996))) (node (node (node (lf 92919001391241) (lf 14362869846) (lf 92919001391241) (lf 92919001391241)) (lf 792728653582860428) (lf 123709622509781) (lf 8255135803)) (node (node (lf 954848893111279748) (lf 138553766936676) (lf 954848893111279748) (lf 954848893111279748)) (lf 101717040758936) (lf 1826911) (lf 3227943)) (node (lf 120956816359564) (lf 46734412161093) (lf 4353900032388126785574) (lf 11543085063)) (node (lf 10846892702916925472774) (lf 1679437) (lf 110016824868412175078228012) (lf 94569274638376)))) (node (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (lf 468400752277372936) (lf 909391) (lf 110621361574202983892762670)) (node (node (lf 647215) (lf 15435874371) (lf 647215) (lf 647215)) (lf 12819226791) (lf 14967070875) (lf 141304358887615)) (node (lf 1253401) (lf 4094009373) (lf 140202699579551) (lf 3211591)) (node (lf 53328528777241) (lf 1630279) (lf 7047258185) (lf 15033171975))) (node (node (node (lf 7231862348606289805445) (lf 1491023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1400875) (lf 123709085524113) (lf 974947)) (node (node (lf 3288604689) (lf 14362001487) (lf 3288604689) (lf 3288604689)) (lf 106114751766673) (lf 51132995575837) (lf 3187075)) (node (lf 50031738724379) (lf 140200686117023) (lf 141302345441489) (lf 3178845)) (node (lf 55528088969251) (lf 468418346611163144) (lf 128108407095464) (lf 10201096216))) (node (node (node (lf 22541666230281) (lf 117660227125306) (lf 22541666230281) (lf 22541666230281)) (lf 33538393350181) (lf 990910679573102740) (lf 974935)) (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (lf 101717107859607) (lf 123709890863261) (lf 3227927)) (node (lf 51131384602653) (lf 1153027620231119024) (lf 55531981545509) (lf 3309933)) (node (lf 95119098552453) (lf 745539) (lf 68726792478821) (lf 10469531676))) (node (node (node (lf 7379382255801213173892) (lf 16913006716) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693858444) (lf 123709622509721) (lf 68726792364093)) (node (node (lf 47830836387863) (lf 139654889193596) (lf 47830836387863) (lf 47830836387863)) (lf 67624059232299) (lf 69825498701911) (lf 3178801)) (node (lf 6375612447) (lf 55530236715013) (lf 130857454854310) (lf 12482723847)) (node (lf 127004935774371) (lf 6241755205) (lf 139104127590605) (lf 11274838056))))) (node (node (node (node (node (lf 548869) (lf 116559507521576) (lf 548869) (lf 548869)) (lf 127005875364007) (lf 15906513101) (lf 1067481769849749676)) (node (node (lf 95118293082253) (lf 1695811) (lf 95118293082253) (lf 95118293082253)) (lf 4228243499) (lf 123709622395033) (lf 17249050861)) (node (lf 118207768879251) (lf 104466155389082) (lf 105784551419033653416149022) (lf 3326269)) (node (lf 10671579287) (lf 97926681115943859833552900) (lf 7047274597) (lf 1597575))) (node (node (node (lf 2483101701) (lf 117659287601196) (lf 2483101701) (lf 2483101701)) (lf 97318121824393) (lf 1712209) (lf 1144045712428351662)) (node (node (lf 1695889) (lf 17047249022) (lf 1695889) (lf 1695889)) (lf 3288719405) (lf 53332555816989) (lf 1153061708313116862)) (node (lf 84122774184073) (lf 69823216705583) (lf 53332690051153) (lf 3195211)) (node (lf 1335331) (lf 127008023060679) (lf 860233) (lf 15436144742))) (node (node (node (lf 1122439) (lf 15302312036) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 6107603027) (lf 1007667)) (node (node (lf 11879456909) (lf 15302516836) (lf 11879456909) (lf 11879456909)) (lf 417827) (lf 105181121517887267174711324) (lf 3293443)) (node (lf 102815008792731) (lf 140200551866527) (lf 1153045214564909264) (lf 3211615)) (node (lf 55528357437477) (lf 128107668971721) (lf 7449960547) (lf 117657945423896))) (node (node (node (lf 79791760605864921497911300) (lf 139650460008506) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390292621) (lf 531476438915268630) (lf 8389615723)) (node (node (lf 86321931657349) (lf 138552827412566) (lf 86321931657349) (lf 86321931657349)) (lf 101167352037526) (lf 139103053652125) (lf 3178785)) (node (lf 121506572230805) (lf 565315) (lf 486445941139210276) (lf 3219847)) (node (lf 1026913085091496068) (lf 1925325) (lf 7315693613) (lf 116558702215196)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 14832738445) (lf 7449960495)) (node (node (lf 918820095555379332) (lf 14228676692) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702699) (lf 1794139) (lf 2089087)) (node (lf 100615985488019) (lf 12550750362) (lf 140202833862875) (lf 3309887)) (node (lf 14966579351) (lf 117111478853765) (lf 860263) (lf 1695751))) (node (node (node (lf 11074084997) (lf 138550008840236) (lf 11074084997) (lf 11074084997)) (lf 101716168319113) (lf 53331750363153) (lf 7315529777)) (node (node (lf 1695919) (lf 123158724870216) (lf 1695919) (lf 1695919)) (lf 3288670225) (lf 53332555767885) (lf 141304358772929)) (node (lf 828746454143238280) (lf 106115691405487) (lf 53332622934096) (lf 3342667)) (node (lf 3615787041520735256611) (lf 1646665) (lf 128108608659657) (lf 17046757502))) (node (node (node (lf 1122313) (lf 12886425658) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 102157552558725185994768402) (lf 549504032302579762)) (node (node (lf 14027202705) (lf 16913129596) (lf 14027202705) (lf 14027202705)) (lf 4094058533) (lf 139103053766869) (lf 3211529)) (node (lf 102815008776339) (lf 9371810785588483047582) (lf 6778806307) (lf 3342687)) (node (lf 3020201989) (lf 8560262138234951729288) (lf 15906726059) (lf 138548666662936))) (node (node (node (lf 92919001325701) (lf 1572943) (lf 92919001325701) (lf 92919001325701)) (lf 130303739125901) (lf 122060287959190) (lf 8523833435)) (node (node (lf 954848893111279762) (lf 138553498501216) (lf 954848893111279762) (lf 954848893111279762)) (lf 106115288719513) (lf 9298167940976811278492) (lf 3326241)) (node (lf 120956816408724) (lf 1614019) (lf 61029808365639) (lf 10470088732)) (node (lf 25841275035683) (lf 1925315) (lf 68726792429645) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 102266124582956) (lf 1204359) (lf 1204359)) (lf 468400752277372964) (lf 663631) (lf 69826438324327)) (node (node (lf 647185) (lf 15033983072) (lf 647185) (lf 647185)) (lf 11745452199) (lf 4501428942933745877018) (lf 572024230804963390)) (node (lf 7895918115861830975622) (lf 33539064438813) (lf 140202833862815) (lf 3195205)) (node (lf 53328528793629) (lf 125908377182341) (lf 7047274537) (lf 14228185172))) (node (node (node (lf 11074183301) (lf 1491011) (lf 11074183301) (lf 11074183301)) (lf 8560118005452542083208) (lf 123709085556937) (lf 60480119504944)) (node (node (lf 2214731785) (lf 139651399532616) (lf 2214731785) (lf 2214731785)) (lf 106114751783081) (lf 53332555702301) (lf 141304291655872)) (node (lf 972878684850667656) (lf 106115691372703) (lf 141302345490653) (lf 3227987)) (node (lf 93469629776035) (lf 57729796874309) (lf 128108541542600) (lf 12215058456))) (node (node (node (lf 22541666164741) (lf 12482895930) (lf 22541666164741) (lf 22541666164741)) (lf 1053944579064422562) (lf 6174711890) (lf 16913301716)) (node (node (lf 369322658980085779) (lf 123159530176596) (lf 369322658980085779) (lf 369322658980085779)) (lf 4026941476) (lf 139103322218709) (lf 3260687)) (node (lf 981886983952629915) (lf 141300197744817) (lf 1876069) (lf 3342691)) (node (lf 95119098552483) (lf 745549) (lf 7315742821) (lf 12215091228))) (node (node (node (lf 110511187435657) (lf 15033958496) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693907620) (lf 119311441764553) (lf 2072701)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 105565532782744) (lf 53332690034775) (lf 3309863)) (node (lf 1302559) (lf 55530505183301) (lf 4353927054535982366758) (lf 11543830572)) (node (lf 10847144907794593103878) (lf 5436448837) (lf 139104127639781) (lf 12215189544)))) (node (node (node (node (lf 1597603) (lf 109962706092076) (lf 1597603) (lf 1597603)) (lf 468400752277356552) (lf 1712335) (lf 140203773485287)) (node (node (lf 9961593105864873607174) (lf 15436636262) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 122060556427418) (lf 140203773386943)) (node (lf 2147688470) (lf 8389107757) (lf 8265145767599913156766) (lf 3227975)) (node (lf 53328528777233) (lf 56630687899719) (lf 7047258153) (lf 15033491552))) (node (node (node (lf 73735) (lf 1695926) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 1008921229322191048) (lf 974931)) (node (node (lf 5436088337) (lf 14362992726) (lf 5436088337) (lf 5436088337)) (lf 106114751733905) (lf 68725718556701) (lf 3195139)) (node (lf 10404224882845128286226) (lf 105015911309487) (lf 9445746397716005191888) (lf 3195229)) (node (lf 3020202019) (lf 468418346611146760) (lf 1925227) (lf 13087473688))) (node (node (node (lf 40133852274697) (lf 123157785346106) (lf 40133852274697) (lf 40133852274697)) (lf 59926672416805) (lf 1761367) (lf 8523800679)) (node (node (lf 84672462880915) (lf 139652204838996) (lf 84672462880915) (lf 84672462880915)) (lf 105015642742935) (lf 139103322218653) (lf 3277079)) (node (lf 270233571774644236) (lf 140750441922744) (lf 59930162274341) (lf 3285391)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 59930565189677) (lf 13087506460))) (node (node (node (lf 7379454317793297612932) (lf 17047224446) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1433647) (lf 119311441666201) (lf 68727664902236)) (node (lf 10256524826167014998022) (lf 67624059232283) (lf 53332690001951) (lf 3195197)) (node (lf 2080595991) (lf 55531042086981) (lf 127558852591782) (lf 12483354682)) (node (lf 100617059377319) (lf 7315497029) (lf 139104127590573) (lf 13087604776))))) (node (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 14832738501) (lf 1957999)) (node (node (lf 112711552868493) (lf 1597519) (lf 112711552868493) (lf 112711552868493)) (lf 4228243495) (lf 1008925627905638600) (lf 17249050845)) (node (lf 100615985504407) (lf 12752216234) (lf 105785658228184424664121374) (lf 3211583)) (node (lf 12819095707) (lf 117111747322053) (lf 7047274597) (lf 13422362631))) (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (lf 128104984289447) (lf 5436448841) (lf 7449976913)) (node (node (lf 1302663) (lf 13422420040) (lf 1302663) (lf 1302663)) (lf 3288719401) (lf 68725718605909) (lf 140203706269886)) (node (lf 101715094462613) (lf 69823216705567) (lf 53332690051105) (lf 3244363)) (node (lf 2617548835) (lf 7896134315035445444742) (lf 860201) (lf 16912449543))) (node (node (node (lf 1237127) (lf 15436529766) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 5704933395) (lf 811091)) (node (node (lf 14026940557) (lf 15435874383) (lf 14026940557) (lf 14026940557)) (lf 417811) (lf 123709890978005) (lf 3326211)) (node (lf 120407194837147) (lf 140200551833775) (lf 1153045214430691536) (lf 3244383)) (node (lf 2751766533) (lf 8560262142083443769540) (lf 7449960491) (lf 123155503644696))) (node (node (node (lf 84122371432581) (lf 1572931) (lf 84122371432581) (lf 84122371432581)) (lf 130304007577771) (lf 122609976533143) (lf 8389615707)) (node (node (lf 117108525703317) (lf 139652339056726) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552431766) (lf 9298167940976811344076) (lf 3211553)) (node (lf 121506572230797) (lf 581699) (lf 15906709733) (lf 10200743943)) (node (lf 1026915284114751620) (lf 1794255) (lf 8389501005) (lf 117658213859356)))) (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 15906480269) (lf 8523735143)) (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 6376104027) (lf 69826438225983)) (node (lf 118209782145171) (lf 4094124077) (lf 123710025195679) (lf 3326271)) (node (lf 14966841503) (lf 125907571875973) (lf 7047274569) (lf 1105999))) (node (node (node (lf 13221568645) (lf 139649520484396) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 5436416017) (lf 60480388137040)) (node (node (lf 927837191354318982) (lf 125357748158536) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215841098488869093392) (lf 68725987057749) (lf 141304224555201)) (node (lf 972861642219094152) (lf 106115691405471) (lf 53332622934048) (lf 3178833)) (node (lf 11208532131) (lf 44535120453701) (lf 128108608659625) (lf 85772107743256))) (node (node (node (lf 13745036271621) (lf 12482797626) (lf 13745036271621) (lf 13745036271621)) (lf 129205167055019) (lf 1744981) (lf 2072805)) (node (node (lf 936845489248239752) (lf 17046683727) (lf 936845489248239752) (lf 936845489248239752)) (lf 4026941476) (lf 121510733455517) (lf 3162383)) (node (lf 120409073901723) (lf 9371806279240076607646) (lf 7181492323) (lf 3195235)) (node (lf 6778363941) (lf 8560262142083443769480) (lf 16040943787) (lf 139648178307096))) (node (node (node (lf 110511187370117) (lf 1695936) (lf 110511187370117) (lf 110511187370117)) (lf 130304007577741) (lf 118761685827734) (lf 8523833403)) (node (node (lf 954846693886673028) (lf 139653010145376) (lf 954846693886673028) (lf 954846693886673028)) (lf 101717107875993) (lf 9298154428528259072156) (lf 3178789)) (node (lf 120956816408716) (lf 1630403) (lf 4353927054535982596166) (lf 11274616839)) (node (lf 56627600613411) (lf 1925339) (lf 68726792429613) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 12886310956) (lf 1335431) (lf 1335431)) (lf 3837138962656239321096) (lf 647239) (lf 69826438324271)) (node (node (lf 253959) (lf 15301640259) (lf 253959) (lf 253959)) (lf 12819226795) (lf 14967087323) (lf 572024230268092478)) (node (lf 7896026205551489900678) (lf 68723570860077) (lf 140202699612375) (lf 3227973)) (node (lf 53328528793625) (lf 7822338331541218279556) (lf 57731273269289) (lf 14362001415))) (node (node (node (lf 13221666949) (lf 1597622) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123400) (lf 114912724066449) (lf 59380607877168)) (node (node (lf 3288473609) (lf 14227767375) (lf 3288473609) (lf 3288473609)) (lf 106114751766697) (lf 68725987057693) (lf 141304157438144)) (node (lf 972878684850651272) (lf 140200686117047) (lf 141302345490649) (lf 3277139)) (node (lf 1351717) (lf 468418346611163204) (lf 128108541542568) (lf 102264782405656))) (node (node (node (lf 40133852209157) (lf 13893058618) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 5704925252) (lf 1040503)) (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (lf 491556) (lf 123709890928797) (lf 3326223)) (node (lf 981886983952621714) (lf 141300197695665) (lf 59930162520133) (lf 3178861)) (node (lf 125905424130211) (lf 745551) (lf 8389501035) (lf 102265050841116))) (node (node (node (lf 110512261177481) (lf 15302393956) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693907596) (lf 119311441764505) (lf 68727732019293)) (node (node (lf 17044108140563) (lf 138553901154406) (lf 17044108140563) (lf 17044108140563)) (lf 1531963) (lf 69825498701915) (lf 3326247)) (node (lf 2214846487) (lf 55531042054213) (lf 131407277777095) (lf 1490951)) (node (lf 96218610196643) (lf 6241787981) (lf 130307900350637) (lf 102265856147496)))) (node (node (node (node (lf 873787397950718084) (lf 11543371820) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 1695943) (lf 140203773452463)) (node (node (lf 1187975) (lf 16912449603) (lf 1187975) (lf 1187975)) (lf 16040583343) (lf 1810525) (lf 140754603065566)) (node (lf 1677901832) (lf 8389107741) (lf 9371954918371161129118) (lf 3293511)) (node (lf 53328528744465) (lf 98530627489893313900199942) (lf 7047258185) (lf 15301640199))) (node (node (node (lf 188423) (lf 14228570196) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 941365585509941392) (lf 974899)) (node (node (lf 5436219409) (lf 15033172047) (lf 5436219409) (lf 5436219409)) (lf 797232803100295312) (lf 68725718491165) (lf 3227907)) (node (lf 10404368998033204142098) (lf 105015911309471) (lf 1013431976714764496) (lf 3244381)) (node (lf 6778298403) (lf 128107668906183) (lf 7449976939) (lf 109961363914776))) (node (node (node (lf 40134926016521) (lf 125356808634426) (lf 40134926016521) (lf 40134926016521)) (lf 59927477755949) (lf 531476438915366982) (lf 8523800663)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 855785096552431766) (lf 139103053717709) (lf 3326231)) (node (lf 414348759850500108) (lf 140750441922736) (lf 486445941139456068) (lf 3342703)) (node (lf 125905424130181) (lf 1695949) (lf 68726792478765) (lf 109961632350236))) (node (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 123709622493385) (lf 68727664902204)) (node (lf 10256777031044682629126) (lf 4501284810151336230938) (lf 69825498701855) (lf 3244349)) (node (lf 4228112407) (lf 55531042021381) (lf 1071984270166769830) (lf 1572871)) (node (lf 127005875314855) (lf 7315628109) (lf 130307497500845) (lf 109962437656616))))))
set_option maxRecDepth 524288 in
private def p2477452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93649f894b12e22012046c2451335008e307862e8003013c0468021004a02c43dc80010f7a1da43e080230f5e093448fc7b702bb0b0c16940238f821da43de831106361edc3d98979060e0c241228247123d0006046804f0042008c01280b1016a00043dc815d0f5e1f043b487bd049a24443db424d92f20c1c1848149028a007c12680ae93470e94238491f923e02ba4d0c14901b9262612383048e4b1c941ee495b867a0c1a4a8c5150d45023600080f5016a014c058802500460134010808d110222a43c4886b05e225443ef812d01be007c4ad885312220c3c40e82b703aa08bc0fc883892b70bc44c4495190d60bc43c488a912c6214c4bc815d0636207409ec2b706b1023604680f5004e013409e878105e2223409a879508fa25143cc413d92a200840268027016203d44d0847d02b204f44ad89a5025925ae418830f1025256e010804d004e00944d0848308fa03d416b812d01be256c4d1830f12d6007c4a2889092d7009c0268945104a0adc0ea822f03f225aa4d3c343068a02ba4d2c95b1312251445e498992f20d6415b82b5015e26240a2801d07da094c18549a390b2251442d49a181ea01344a88134933f1444351498993122676184899b828a02ba4ccc1d5045d265e2578458932b091c1864991867e0b8a4b5c9451081023604680f5004e01344b587d905e204d2364c3dd0d921cb24b5c48308fa1f944a287e6811b02344a8c2ef05e220ca046c04d0046009c01280b500020234024878102ba0c6c3ba82b7046e25442d887a112b21e924b1c2c306220b52046c021009a009c05880f512d60c4418d899112c624f4460808d0906252c45c4963826a1214241899512c6209a4cac135090612144ca82b706b225e61968978932b21d44a58870932709141968306932324f442e81350906252c42c496b804602d4000815c811b2084437896b127a02344a588c0931f13ec34a498d902625fc40b498b856202ba4c4c0df003e0934183497786820b8a4b7c1fd067a0b7a446c48301ce04ba29bc4350a8d04f609e8135090621c445c888d0f2a20fc4b7812d015e037c19a8976827b25c43f240018a6e013c04880250006000416980fd05861b6c09e86c10dc5261e19c833b015d261611b81af0471260e257853292ff0cac171497d83fa02ba29bc53700a2013401380f500a61ffc02787b10ff225f43fa848305da04d24bec7f9100a252c49f897385da1fd24b4c1ff046925961d2846e92bf198c2f7867e928f19a4340453780a6013c01280270a6e1efc4a3804f0a6e1ee44af82eb0f69257e02785370f72257c15b804d046e08e40ee87c90f6a07fc0278025004e25643e5495f809e14dc4af87b2928f16c42d987cb12b21f2229bc0f500a60094013804d0042259429b886b128e0bbc419495b928a21ca4a3c9470b6216cc43c895392b221da4a7c1f905c9251e3c0894710e2194c4c1887703aa08d40fd895a928f252c49e88748a6f259409c80f500a602c4013804d00420bc415b894711021e2429b88ab107204b4070801f03aa07e411745378f1222a415b82f1107225bc4a580af115a0cd409a83610a6e06424a3c96502b203d40588025004e0134010894f0b0616c42d98969011a1e844a987a483ef0cdc350408d8b6207dc178893d056e25f4110808d03f225cc4c28946811b2474046497d85e224f415b822f03aa25cc41f8947066a0b7a0fbc2f1127a02a44b7897d03ee25cc41f497d85e225bc054893d056e08bc41f81d512e7120c4a68973003d25a6178893d056e25fc4b4897d129623040578985866a0d624bec93d12f925fe178893d12de25f24a7c2f1056e095c11c823703aa01244bf894f130620fc0ff895911b1260e241894d1303007c1b6836f079925fe178893d026a11f44a5894511bd25f64a5884292f70d8c1ac83370d6102361398275081e02324bcc32f015d25be0fe896e92ef007c4bac1f905bd25ce1b6836f07c2222422083c892e3120c09a496f86660b7a4b6c2b503fa08da4b5c41d083e0f3a4b4c94b0f392596029896512be20724b2c0f5004e01344af896492cf194c4114965902e0bc449e8827026a120c4b1c94b1045258615a80ae92bf009418d82d692bb0cc4184495b90f225662a485870ac5255e01282d292ab0e942be46e18eca1b824a9c5490ac525460ee85b30465253e4a781dd03ae205c411881b0eea007c178894d890625324a7c87710521e8444c88d705e20754241801f129b0384099494b8962116237cc7650df12526446801e928f1e5445c80ae928b110c22b494390a21df400f49418d5221d249fc809127b121409a493b8312054a49cc6110c1224de04e83dd0da224d63b2872483170b84172818b02290bfe09c82fe926716bc2bd4113830a036c089493189e61a42497c187093924b626d84cb07e124ae25e86808d97027403286cf0ec61b2a494c1450611249e042827a924b1c8436bc09d0d921b5a491c1c1059d24860e782ce923f053400f41018202037248ec1b30411246e1b8845692330724167491785860b420d8c27b04ee06c412a49158016027435e87650da1244e00586c10d7d244616182ce921f002c1ee86bf121b1d84393490b87de13ba484c6690cfd241e36787630df52416181827692070ddc229490187da007a25ac429096a14ca47fc5990b1a23c247ec5991089) (ReplayFast.packedGroup 6 0x190c22280290cfa17843914ab5893e2ad4364ca9915861dac3ed87e10fa2289c22a81c70372190c2238445001619f436385d70bce1b22561ca99144e115422c81b70c860dc433e85d30bc22b0c3f54ab5893e113c41b8779107a24b452683131062289c5678ab495af16f456ac66315a7289c22a84590cfa00a40dc8447088a179c4874acf85760acc0578979028a0c2c1258265125a05ac00d801301dd2ad61258455036e09d43218ab4958716cc2b445138c1e2182029c813159e127c41e805315590d4e21286070c69014e1a982b305762b0c242811b093e014c2894a338d5a2542029c78500a5144e0578a3306de282c28988909587121424f835506a22b4c5618421083a1512569c047008a24f21a9c353159d2b4618f82d0959f127c54c87d486a70d4c564405380a624b40b2824b06152b361898a5c9593127c556435386a620dc41e8ac1951624b255ec49f128e2a544328a9f863e29721a9c675089e0d4c24f894715322af455f8a9e957b046c55e8ab700a52afe1ef83e709dd2af624f89470cea113c1a9883d12f220c21a9c485087601d40678a9d010a020c24b854506a624f409b80d701e12ae6538883315822ae440947238bce1c8c1ee4ab9958e2af424f89470cea113c2758aa315720acc3bc899d10612ae65638abd0ef22ae255ec675089e13ac15d8085157a2afa563c675089e2a8c24f8ac5155a1de44bc4ac58cea113c27580a30576021455b816b0932139c1f2840b120a06c2560ca71102619d4227883315462994275849f158a2b0456382b30ef22b22565ca33015d2b260578aad14670514185824704ca28cc0b54ac78cea113c275849f1592011c0228ab7158e04ba564c8330cea113c5628ac1093e262455649cb9396027236ac75d0da92b1e23e8a0b0f312b1656087790cea113c551849f158725e45564ac18cea113c27582bb00ea021455fc0cf0806139c24c816b0cea113c55b84ea957b01dc1798358957706dc5134ab98cea113c275849f128e2adc5558830956f127c0b48a2708aa06dc321827b156b174c33e4ab38cae212a558c1c91051262653284eb1556037c0b280e51312007a555caa515562abe20584e6955b251c4184aab954613ac55284e7081a05ac554c08d04ed2a9e212839b07952a9624c830895470f7c1f384e69543196c4204a9f8eda25e43eb4a9d819e103404284ee95370c8c1af4a99863e28f254bc33106bd2a56428892d0fad014e023804500a61da2549c2f106c52a464c380af05660d7a547c44308a52a364268a8b84960c1a544c16706192a1e0ee8568950b042c236497d85c60b84083897c950707f41704a81864629fe303869293db195c4f649318c0e24c253ec335066602ba53dc1cf0382202a53cc7fd125a1f424b0c2bd12c129de1a38349015d29d6085813494e707fc4eb4a71893e299a537c39d14d129b603980ce92170f944854a6b8c86114a534c44308c5299e18e8a6094cb0f841f584e694c7251c3fb4923885618da278c31d009e248a275c4f107c613aa530c5e90d05297e31f82d094bb198c3404a5b808e012c2384a598efa02ba52bc5cf04a529560ea824704e5294e12381b494a305240b64a4f80ee08da526c04f05a1292e3318694949302140b94a4792e205ca522c7630d72002a38bc7610e2d290e2158634948312bc5054a3f8b5a15e251eca2505a128ee25b86808e5b1cb41ee4a398392167410e4a3786220b4251ac42d0775251e18989469467039406f801e879b01e41e64a31895e1152517c04d144128b61d2857894570c4c48b4a0386ee280a514c42b0779289e1698a258c961152511c4f308e128860f5821a831707e40c54a1f828a0c1250ec2bb056602ba483c2af120e0272368c6d10139286e1ce8a198a9215ba50bc0d902ad28560c481569427027439787630d9d284630089e0941f07fc17049fb8b0e27ea506c4b108a9282e2218454941310ac29946c180161afc36087270baa0f72503c10f05c9281639383dc940715242af4a01821611ba4ffc3770b3615924fec04d043927de25889f693f715242f2856093f3158c323845693ef0ddc22c49f582160b8a4f9c19b13dd27c61b8845893df018409149ed8cb223e24f5c10b05de0b8a4f4c3770abd279e345840f02e527960fc82e093c7070c10e47298e821b0e1ee86c30e512786045827a93bf018408f49dd8c8215824edc30f0586248a4ecc5a908560eea4ebc10b05c927561d285ad0af9274e32f8663131d07a6195830883c7078c00881e893a30c7416749cf881617341f849cd857a0bc41b049cb8daa1d7438549c98bc219fa4e3c1e103b2007a4e2c50b08d1144e28984689387041c05749c1836e0b3a037c06f071a0f324dfc67d137b190c22a472387061c8c3b187128d771aec39183dc9377042c4b249b98c1e13ec34b49b78a9215824dac7650d7926ce1d585b1074d26c6184849b0d4d26be331867e85ab0b0c18982d48d371a6c31149ad8b96188c14f8299060d26ae0c4849b0a3d26a62218460934b0b444cdc64b08ad1a662a4865d0ae11a5e34c86390d2d25ce31f86450d2925c6042895a849b0adc4cc4053890a04ba027c6450d0100060008051009e1ec402987ff01ea009c026824d12e61fe24adc93f015e22360a2833f0611093612687d1111a04d4402847d128a201a49fc24512b5)) (q (ReplayFast.packedGroup 6 0xae4057408d95322634046817302de09cc0a581490b9a03bc1f8802b155310140674a9984ea09ec1238089003e2a560a4830894f309941834a7182e6037c072801f14b3091c1834101820228cc52c8269060d2966554816e94670214524827701be039455b498d84da0c1a046c16f011a09ca080c27b010a09ec13a8089048a091c057801f028a037c080492d94562132485c249036914d6257894689d705bc0b3c30304e5014e538805309d6205c0b387d3063e127c5264251902e0bb4085898c82cf20843ba881b093e14d44858a27149a06dc189881502ce127c29a890b04a20d5c2278675128e205455282e1060e139c14781b307ca094a485c251093e14d4410881b103e20643b98a4d0626205455289510fe6242c49686ad0b7a2b54417499d89e611a24a8c2eb06b11b26176835884a3127c29a82510fe60bac1ae42518d92127c29a88210eea206c5138a4d036e0c4c40a8aa51216059e49681e902ca059c0a28149060e0a3412880af003e03244f8803a9217127c40f88190ee6113c33a84e707e62b2433285d70cf91b2624f835f0a6b0cdc195882f159a2052275c053093e14d436484eb152913be08882e289d719d422784eb157e254415982bb093e0adc52c8aa509de0fcc485897d14662672485c49f153219d42278abf121613ac24f876b0fb61f8453c8ab914c92af617682e29557125c35149cf8816103413b49518cea113c55f890b09d6273c3468abd12a219d4227849f154a13bc205840d15552a564f08a4c939f254433a844f09d6127c1af86ad133b2b743f8497d808e0124174495186560cdc33a844f157e242c55e84ea90a30bbc4be46c98a6a127c56e87d88a6b014c364899d13d2127c42882b705660aec52c853508462a3435686a08f0b042c2354535893e214415982bb14b214d43c28ac10ef914d624f8851056e0acc15d8a590a6a0bb41ab8159089e02bc5678951139d14d624f8851056e0acc15d8a5902b2113c1ae86ad0a7214d456180a7152a2b3c4e74ac3815e2a8e023804905bd2a56083819102ca04c252cc32b066a251c4b8c85714b1214624f885106be0d6435682eb151a251c4b84a8d88261e3444288d1100627065618a6492e3132c0ac849f144e06dc4e089cf151625c43c2892c939f127c427877b10aa21943fb8ad71529270624f827b04e6174c4e78a651149214624f89470656132c24f88570efa214453e8085144e06dc13d89cf04e52676364886f10d224b4546886f0d9227041488869125a014c24f8aa3010a26743c0886904960d04186887d029229942e985e104f2271c43b4aa38f0221bc029849f015e0cfc4ce4a9d80f204da4e0c6c910de21a449689c1151b2a344f4c49f128d2706364805310de21a43c084cb093e27a42e989cf14ca21f41a08a77109a02141618313138209ca532c6630cf927a64378869093e27a44ce46c980a61b24532849f153a0adc24f8aa315c52ba608382e295470aec33a844f1546256a573c7b103921f22532c6c900a6127c5328a9d953a251c3be4ae5866e0b9a54ec049008e0cac1744a658d92014c24f8a65153a0d641758ae395962b86515885c95bf0c4c1684acb949a0c4c427877b10aa1fdc562ca310c8619f4561c5e71573175c5644a9d8cea113c5518ac514f9299633a844f06562a94273840b093e2ae2364c49f0d9226764a3884c8d9319d422780530f022a7443e86570cc621d443688670efe2a8c24f867d0bce175c3648a650cc619f42eb85e70f0221b4433877f133a2b243fc4ab7848e007a4cec2b105722672532c66306460cf419f8a4b0d2602bc27f84f70c2602c449b46c9893e19d422780530f022a7443e86630cfa178443b85d31546299455b8ac30ba60cf419f80af010a1b2254ecaa314ca0d04183830912b62a9412389cf02ca059c0a484e7003e101c2018a9d04c6032401d4a9d84f600b454e405394e2014c4094a898b961a824f0c31f06261f5a245c1530611014e2458053093e113c56589e110721de441e8a4d063e0c4c3ea8831159e2a22565c48b00a6127c4f08839155a127c56587d515bb0c7c5264acb907a1de441b8acb151320f441b892d04962a244f482730ba617dc0db89ff10892b2e15982bb12f22b2a56dc331060d2b662f38ac9944e11540e381b9088e11144874ac78a06140449b4ab5888a1152519c3310d5a28cc5484aab957609ea4f4c92d04962a2413b49e18916014c24f886910de21ac54c87d9125a251c426824b15122aec13c85d30bee19f443b86410b4a27a2245ca710916204a4c4c63d1461122e2458ac88dcb1b9404e43af8a5a0ebc22f448b80a620cc33a844f154613ac24f898913c2122c5638aab008e012c3ce87890856282c296879909e611aa555c2bb056626724f0c7790cea113c15d82b309d62a8c5328ab5159526260298833089e262424589e1008e012c3ce8a31088611bc3cc49e18cea113c2758ab714ca2ad4555808506b22a940b582f309ce052452a840b13c2076c00f498990661de44c44ac3954a139c55ccabb13c1262633a844f09d62adc5328ab513122a9404284e702d6100c0a48a9d00ce102c00f824704ed2ad633a844f15462b144bc4723813a0684372c6cf0ec61b92364c16b04f605244e3405394e2127c1d688331572014c55a8819103e206c41086c9125a16f4513845508b2) (ReplayFast.packedGroup 6 0xeaa1d3c41f074d0ea620f83a887e31e443a543a3882e0e8a1d0c41707410e7e20b839e87470d9c1d143a186ce0e821cfc367073d007600e83f08027004c1f8401b80360fc200fc895003d1ff6450801e8f7b1ef400f47dd906e007a3b2c869003d1d8e448801e8ec3227400f475d8fba007a3acc899003d1d56452801e8ea71ff400f47519036007a3a7c881003d1d2e444801e8e23221c00f43eb87d6007a1b7c36f003d0f861f0801e86db0db400f46c78e221b1a387c7110e1d1c1638887048def1c4437b46ed8e221bb236fc7110dbd0f763a583dc80171d2c005471f8e961c7a39ac75d0e69154e3b08552889b1d8422646f38ec21bca36dc7610db51c763b0871c8e571d9439547258eca1c9235cc7650d711d0e3b287588e7b1d9439e47158eca1c5237ec7650df902763b1809c8e731d8c3a145538ea2154a39bc7550aa51cd63a985528e571d3c2a9444d8e6a1132369c73908991b3e39b844c87bb1cac1ee409d8d9e0272362c6d30139002e362800a8d8f1b1c00549ad884626b2365c03d0d95279e27289e6950f16bc543406f890601ba56fc587136d26ce1b789b292db0bac4b641f5808207d20f9c04103e503f601f80fc889b0da4226455386d6154a1c1c3650705186e20d861a8a131064284450588321412283c4190a0d0e161b2838487030d941c04065807a0192031c03d00c50e8e02183a28743010c1d0439f80860e7a219c415086503fe01f80fe94af0d04353439786da0e5a03dc04500f510fe20e843e88831074220443d883a10f208ac047022904660238118822f011c08b491d852a2472103c049040d1886211862084130124104451f8842147a1ccc36d0731188e21186228c4b108c31245218842148228ec4210a390eae1b783aa874f0dbc1d343a986de0ea203ec04500f928ce14c8a56935710844d54113808e044a1f6c421083a0fb24e0c987146506c62d38a2b109e21544e082d10cc619ec0d8863094671ab428a83538d4a0d4c2a1490d884a18d2046c08d121a28ca56cc60f159b15242b84ac5937a1a02546c6ad0a221502519c9e1159a28ac3eb49b5863e12f452e490d956e2434519832b06b20bac1af89b505ee02343e88a8d0fe2195c33187af0fc21f6c3b58ad8951b1f843ed876b0d5a04043f449b5946624344bdc2ed06560d62486c08d12190f361d283cc921b2adc3ea41b18c16183c57c890d03611b562df86908d7f1b5404e4157801626d436c4101895e2b12046c1570d3604040ab87c1110a1e3420984210846023451982f706560d6417588030d4e23443318657151a169c35f8ad3060b175c3934157811a28cc227805302020c140ab897b06be1ab4578863f0cae2b7c4324af1811a28cc227805302020c140ab835905d625ec1af86ad15e228ac331884f0ef621543db87f715b3169c35f8ad30bae2b64393c67b03620b4416b872715eb0b1c16281c712252b4e3498631054e2bd235fc6630c16184c30786bf0ec21c9c56981b1894e06c235fc6bf0de62be432582c7058a115c00581f500aa00a410c4af98ea21afc16981c703720724005855315ef111c3264af58d2218c40c182ad1397272c1944af1945621920abc333066a29f4042816f02e603640778157002200d41f78af092f70c140468a3312f628ac42e8acb895e2b2a4bdc67505d625ea182c08d020228cc029844f06560c1400d801301de291a046c83d01192bce46489358b5e15e2046c08d15911bbe2ad84568d7b14141ee89350e891ae635e800a811b04045198053089e1bbc1ac82f3106e023435c81db03aa09a400f814906152bc612a8272938f01a411746ef8dde25e2080ca33020220f4176835906561a6e515885687db14fc46041b189720f72080ca3300a619d408082ed06c60d64191833706560ccc19a8a7d010a29240b780df01ca055c1f183ef07d606c400f85d30d36180c4e3827303660fb44f68ad710ca21843318aef8c1e1a4a1f6c5670af5040602983ed02022b224c6c36b0c9904064c6883702012bb631786370c160ab449b498d906e2632575c4af15592b8e257867c95af19a4189867e87db014c51983ed159328ac41849058cea1ac2275c5230d610fb633a8979010a2924275816f01be039448285d307da1fd404284eb036e0b4c41b8649138e169c2b08844953312bc51343ed94da29540ee8405003e0fb43014a798cd229c2519ca33159129c62578680946724b4434883315322a2c43780530f0228cc53c816f02960fc40a48173089e29c4077803712b603342088267060d29c63c08a3300a621a454c8a7914e12a664968a3305220c8c419878110de014c33a8341067e21f405786570d6603140668a4b09e6150c43a84af15762a62567c6490ac128ce519878110de21a4029844f156e1f64567830512592b5608782e2860b2a2c04686b9011609a41f8814b06092b3e51988330f0221bc029844f125a0cf419f80af0ddf021427586b982e605bc01a814901dd074e00581d30d721d8c3774a33946624b2566c4bd149928ce5198ac98fb22ade25e8adc94671e04437886900a62adc419878110de21a4029833d067e02bc0428a33149213ac2e980df036e271c561c8771583166455fc561157319241694ab7820226364c68a70953321bc3c0886d10ce1dfc2578a310c8619f42e985d70bce09e456482450ff2))) (q (q (ReplayFast.packedGroup 6 0x2cd45ac8b6303861b445a78aed0daa192c5a0819b0dc22d5c3a1813f16b61be434a86930602149c30582430372289a399cb4f16c61a543498b6d0a0a182c2218b7682772cd436b87330da22d3c33786370c622e04219860b13de1c9409d86e4974b169c34585d30c9e2e945d18bab0c0e2ea43184bab8d421a7c0fb833b08420bcc1b182c305a6072455887a114392ea61508ba786c60d7c19b82f2974b2e7447a4ba390ee2e761618b9b83920b4a5a9cb530f6e213435588650b4e1abc42e8855109e1dec58a8b9d17360a9c327885f0392289c1698b43095a2c5c4b94ba18ba617f442f8b9f83922afa5cec7b7162a21543bd8b9717360a9c4e54b9b90aa213c3bd8b9b0c9e217a5cdcb410b4e072451c8b3f144e0b4c02a84ad1733224450241bb837615825cbc197172b05fc08e4b5396a60b0c1698b938c9e2b9a5c8c19d0a652e3e0db8214971b18dc59084310da12e2e5b6845517131d043954b87842a009410d4b8580c2086227cc4f90a5d25064a086ab0d5e23ba4a0c94110f92e0e20a841b0c692e061fb83f508b11c0e005870296ff105420c853096fb10a4256863716f70ff422c4557854e0184215821b051218d20d4c2a7166a2d045a784570e822dec0f681a90c9a0b244898a45140a1c4c30686350c6210ac2ea838283530a9c0d4855683db0154014821c835307b40d4821496f70a9c0038003059619342abc5570b8a17043184557854e1aec502871316f618d4318842b0aae0e0a5bdc2a70c220a242a9855b04292de646786ab10d92dde3a0872496eb10a4256852c8e87001c00182cb16c91d0622a83fb08ad1cae361874109851bbe5b6809d0d7e1cec3a485050886251422a83fb0985070e32b805b024602f405d8093169e2cd42d38637043618d410e85bf0c1e069c0e1864b0596115c0fa80290d721bc20e1c1a7169e19bc3958b750e861bbc35c8029038611641ff85f296eb1bc40fa472b834e111c22b864d03ea157439586f0892b056c22a413b888a04ec2548b6d09292d465b68504969f0da41b2845695db048c02a89ef166a027438986d10b4e19bc32b8b5716a2282c5a789448dab2d045b1845508ae12b4295852706ca2bb436a872496a72d4c16182d303922dc43558b738c9e21da5b8c64f11e92d962d38b41131a2cd436886c516ce1ae438e806113be10ac1de83bb088e03e41b983a316ca19325b7c66f02f62cf408e4b6d888a123c22a4b538cae193c5a94b6189f603fa5abcb4116ad2d4e3378b6305860b4c59a898d0372071c0e488770d5e23a45ae8b1516b22d844f78b528183067c0604b6b888a128427b849496d3110c223815782ae03fa39acb350cde26345b1873513de047459e8b5916cd2cf6337818116792d9e04e86d10e261ae4223845508ae0fec1c147358cde26345b1817b03461b9437486eb064a244c34984470c32185c39a864c82f705e40bd86948dcb1b940d14b658a9e1c925b1c41b08321a424c6c36913192d865a086d10d72111c22a84ad0a4e1c945afc60b0d21030602d82ad086203025a8c11d02462d0458a80550da21afc38a8b570dba2d4407f4b5d8cde13fc59e4b5b85522c842ec85eb0e492c8631b863108522c825acc66f064a184c3494b5796ae192c16482cb08ae0dfc35c4b578dde2d565a18b5513f11bbe0dd81cb0d72111c377864c96ab0df43924b538f3e230c44b86d10e2a1ae45a8c44708aa115c5a7c4ad07052d2e4018b4a969b178c5024b4b8026007400d8752969309bc50e817302de03640a3801301dd2d1e307865d0d212d1606c80ee968717542a58560968311142508454967f182c2ea8630967b0c9c34a479d80261e7259dc36306ba0cd450e4b3981ea0ba2586c86f16192cde2218a0c9603004c5804ab183822ac259ac03f007a047a599c39b0c0e15e22c5c5490b161582598c1c50ac12cbe41e801d0026006c3ba4b2d8536081a595c66f131d2ca63378aee853b15e42be829d0c450a4e1498620964f0ddc2b14b25894212b43964b238c0e18c2590c60b0e49263e32f898e95df19745774b1f8b462c761bb89f89607004c5814b1b830e063c24e4b198ba61a2a58bc4f709fe24da58ac05b033e048a589c0610b520872588c05504312c160098b04961f111c22a4b0d803a006c00987649617182c4874b098bca27fa583c429126d2c1600d801d0ea12c0e00e801b12852c0600e801b0eb92bfe03089d88f3b00743ce4afd8e92141257dc417124a0e8a57cc5e50c6d2bc60e2821c95d318742bc4a1f91d2168440449b3830a036c08c4949912622fc3cd8914923b091c0ea81f90369229619582ed06b22ba450e48a1856e0bc41ac489d9516006a44cc1510a16127244ac14b03d1224616282c71225053e0a781e89113195c4f682030ea9221e1a0830680d301a4067481b85660aec40d48818a961932434c54d0c9920de2f0880a903725e450f80ae8ffb1f440e487ea8fbb05441f547bd9172091c12580130f3b006c3b64799848a091c1f880ae8f2b21bc125801310de091c125801b0ec9007e3ce801e8f131ea43fe47698ed21ef23bac7790fb91d963c087648edb1e544a447638f321d8a3b0c7a50ec11d763b6875c8eb31e843ac47558f5a1d523a9c7710ea51d463ba87508e9f1e243a7478f883e26ca388c78f0e210dbe025836e8e97012448e43ab883e) (ReplayFast.packedGroup 6 0x7ac0ff81dd10c21a6442f4b4d8baa2d325f6c37b11212fae3078aef0d2e19ac58b4be98cda24da5f3c375076d2f9644882d297c7191c2b74be18cda1a42583c431160d2f7e15086348b1707242c54bdd873a15ba5edc38317b31b1c38c4bd7885616a431a4bd58bca18c2079c3390c4103b6076800f01e52f4e15e83628e071c0c1904bd185522c4a203c4070ad12f3e418866910912f3631e8443088e15cc35c8bcb8e360e7a5e2c29517892f260148456978f07441694bc58366094a5e1c97f10c52efe0e48ab9177d2f061cf871d14092efe0e48562924b15c42b781f1124a0e7a5ddc2ed02162eec49e4bbd898e14342a04b3180aa048a4e1c2ed14fa0b841718205138517762ee8b3088931124225890e922b03ec07c891497770bb403a8a7d06c12ee627d852c976f197c27d86909667197c22f8b330d212ed622c8b4106e624da5d4c55f1427191c22949838bd219fa49cc10f12c90d4e218819f13050c1631b8631086210a449c41b18a860f142a0413f8b4e000409f8ba910b206c442a884f0ef60b445268645060a19fa0d8c7b7109a21543bd88570efa0c7440a808d05420aec50e8175159621741a988650cc6195c5b281b10c960b3422a8b13043a085433d805b14252ece15d89269663152c5984a3f82ee0604297486980b628fc09142c9859221a2165c2cb15ed2ec6144828304292ebe2ad864c975b277c0bb89ee944b191c2b94727940a1534489413f80022ea442c813f109a2154427877b0efa175c2f48acb102a217404686ad0542219432b81b10e4e289209fc7b7109a2154427877b10ae1df45d6831d1596205442e808d0d5a0a8450e88650c6e18c40ba865714ca2e0430586130362129c49b82cd027d2eb64d7868310ca12bc356885c847f08fc1ac4bab86fe072c4fc4ba9945600025d3c0ff02410ee603083b8974b182c3494ba3874a11a2394c35909de2872260c72909812df619182e296cb12e45a4c5e70cf928fe15680bd0c6d278e20a84190a5927061b4836508a51cd60f683828df7105420d862e837715340dd45c3888e03520becb35169e24da000c13b0fee05f400042af866e267a0bec80f0b32193c4054001900a1ec40be880f10061dbc40087710ff20abc32b866f16b2245c2e18001061e0c4434587f30fa218042fc8b4906be0d8c19182f30d2a29f405886ee855f200c3b88811122e0c3c188868b0fe61f4430085f916922e9a0bec8050f62203c3fc86ab0d5e204440480018cae2d745ac87fb0ede20045a082c3122e0b4c187817d0862067c091811d0a66000405b84ad171a18d430583dd0eb617cc0df8b5282fb2d0432b8b5d16b219bc368809d0df60abc5be87250c1618d4348842b0a52195c5ac812302fa04720d4c6090add05f636286cb0db6000c013894501fd04ee2d3817d027606a4431423f924e29f20e1c05513c506a63e688db0352195c33781c3064e2cf45ae817b0d2a23b409084f30a0601842a088e508f222ca0e1c65716b219bc46582c3122e0b4c0e18311038e06e40e48b650e6906a643d88fb0f5223340d4817513b620b450e8ba6835323ec43d8ba911b61f3443d88fb047e06a447689db105a1ea4466835305760d7c19b884886a7270454841a991f621ec465889f0f4e2df45a08b150586276c48b82d3105a0c440db81c7037207240d487ee847f1ea44668849066e0d7c150823f02ea28744ed882c847f212419b865b11ca08fc476851106a5276602a81cb0439183632186710ce61d04396417d8b4e05f22e3c21d034e086a2e1c65716dd09f60cd811c842707d410d417d82761f3446d88631196227c3d382c3122e0b4c18881c70372072451f8b4104fa065c5cb812316ee0474109891302fa2df450286710602171c2e1863084fb0b0c48b831105a6071c0dc81c9147e2c545a088cb113e1e9c30682a704262d9c362811f13b2244c06980f90e822bec32c827c947f21ec47686ad11f6195c0e187348c1b245c18887ef05860b4c0e481b9038e06dc43d89db105a232c44f87a70a462d0458a8b7d0d6208fc0d4c27d0aae06a439686bb0d8e1c4c223838308ad06a62ab88b3168223cc2de860d035218c431a87430ba610941c487398116104213ec6d716ca19c4396423f96fa2c545a082c305a6072447981b9038e06dc465889f0f4e18e431d863d0cb6196422b88e511ee0dc413e855711660e0c2d683a50e2628fc2b486bb0c0e174c11f85c884fb2e8c5b341a996fa155c34688cb0ce209f40d487ef0886252c258819b03da0e0c29787130e72142213ec27d0f52233446586710c1a06a431884430ba6239428b849d028e287449380ae97472bec57f4b7781ee04725adc33705c12d5e19b82e296a7178c2ea855d0e5a1b1c590c44708ad284e31886370512284c2194aed8c0e17423a1c8cd003a004c00d8788827704ec3a1479d89e61a523a1c8590586193c5cd88d68e6722e43ce413b82761edc3278b9d0f9104ee5a9813b0b4e1a2c2e9864f10be2e845588abe8333016c0cc81228dc307ac2b842438cb626a209dc13b174904fe02d821c8277195c2d3866f16c62d640e18b3516de1b4436b874d027e1ccc191868b0ba6090c09d86d585420d7a09fc5a70cae2d6459a8b6f0cde2d8c0e186d1169e2d0409f83230d16174c59082a106be090e3278ba2827f195c2d38b6f0cde)) (q (ReplayFast.packedGroup 6 0x721bdc37b03a2158a665c8d1003a006c3aa462b8c5a18aa5f1c5f90d15098e041802d04c6033a231c58f073a2f8c2314cc183fe3302644c2bd191133261bb8456938f076c4e34cc783fe25562d88954978313ec27b8bc0998b087c1ac4cc386ba2f4c53e4cc18b5e15f265fc3231655144e0df8512856b28343f7407b92da07f415a807b005a08c21d3c04b074d01ee051807b12d932f653e84ef015d32ee19582e0997307f419e82e0996f321c1714cb589ca1a2a659c58f0c1e31ca0c5c019031532c60878470995f10b42984cad97763082655c37506f6243a0c7c18f08e132a607a8a68994f0d04350423d8c1208f42e44ca5821e1e22651c5e5039e2b7a650c04700920b9264fc231005a08da512ca2508c53276189830f1059326e2f489ae990f036c643418586560b8c17081fd06b20af4057818503d124c61d28a2d126211a264cc60f176d325e0ef8238992b198c577435b86560d6a649c5e115bd324627f8694991f17845324ad98cba2b62646c42308421a7a645c5490b0a15c2644c077047118ae583862b0b91321e0c28114877f15ec1df858080af015c0914c858a1a1a8a641c20305c93206098802b026931fe25e8a0a98fb003c00c81e4819308c4064823498f70c7c43d4c798cc628ea63ac1df03ae0dbc2be4b018fc62c02639c39d0cbe13ec2b786410d2115fe2d883a50afd31c614b829b036930f606c849c987307043fa4c1783920b1c1694bbb8cca176c33f45ef8bde073c56789d08d3317bc18e81cf0b32306229bc4570c8e157a289c55d16a6111422b404f809e20c2252c4a509ee14ba1d8c66b0c99013e34c87b7009e21740cd8bbb0246013408e80f50a6e213418d8815056e1554175851315ca0ec40db85b504710ec629b884d17760c6c40a86990f6e013c42e819b023a03d409182eb15ca21842898853182e30e4432895907622ffa572c1ff05c9144e4268c1717760c6c40a8c3910ca195c29b82eb0d321edc027885d033630f4091804d056e1dec42783ad096a144c2d888610a922b9430781b70ae207ac1174c399872218a572c95905a6009c32582c5058e283452246998a6e21345dd831b102a0adc60b82f1106231c403c8c7318ea144c2d888610a922b92289c2370d3207fc2894ae585e22b9415b860f0ae207ac117824d03b6250c63bc10305c931d6431886518731aac61c4c738b06161c11b81ff10c131c6027885d182e218c429865113ee216262ec42b0a591c9e2a587269777305c431804f10ba31745dd4c6f8c1e15c2636c2f1057a0ad453e80af05cf041c1734bbb947a216460b8bba98d7040c4a64c69821611dc2374ae58cb2196c32b886110b621940ff810b15c9319e35586a298470af41ac4c17809e217425bc4b7063e17843414add896e2b723bec6631391013e3bd884f10aa1df4431831f18a6074402782d0895712ac611404f863e191402788910cfe12ac25f8c1698cb17bc631c9d118c3191433f477d8b321df262fc31b039e0b5a3bec84d0d5e14dc42b877d18be073c40a883105d62cea62fc2d30ca2192432588590ac21154624c5d31743127c34545378a6e1edc3fb81c90b421dec4278ba110ba066c16989f31662192432582c5058e15842b18a0d18912e863fb81c90b42213416b831f10c61abc18d8651102a2164513849f17421a2a29bc7f7039214dc4318c53863e0b5a29bc53710a627f46294bbb8ca2218a4fec1c9163d14de29b885d039227f44318bbb18bb12c46294c5786e22ae42b14c4987fa29125ddc1c90a6e21744fe8863144e314a522ca450e260e024fec4b7189114de42685370d5e1ab443188650bc224f618f89ae8a6f21340e485a110ae1df429b849f1892218c26a88591416216c4188bbb02160bb415089fd1279312618f804f059d14de24281c90b42151c29b843b18ae218c18f85e11892158262bc84d0a82315c62dc1c905ad31662f2881498af215c3be831b0d1620542fc8b030a1e28744b8835f066620c262ac61f06721a82629c65110b131462588a3c92d30bbc4b44c4f85de041c09a4c4d850214cc29780bf03061b12625c28304fe15c2624c6491231311e16786490ac531160df891298870ddc4a24c3f8392159261ecc3d187e218a620c64308c130fe327859910bd30f63be85990b4e217c3fb884d063a205415b8653011a216261dc0b7017218da61cc8630ca2216442b877d066e1a8c555835f05da0bac50e851b10b6282c61bc49f000130d62588a2695570cdc1ae40f3892e2aac079869e986702e405a85309863289422f4c2f8c9215c2616c1a7059d177e33285df0cfd30ae1ce8464985312cc2964c27895e14ba612c4a31847199c3404c218d0219fc1ff84a3140913d627e84f5126d307e07a82e4983b19042af4c1b8d8a22441684c19959e0b3a4dbc5e1039226da60bc5db140930562ce81c90429304e280865f0c1e1a42601c591180530462eb86650cfd303e309860b126d2bd616b8af505a1303601580350469302e215858f004530260ed808904f609cc2e68254980f07ac2ba4c0580be10bc6004c038c2218d2600c58f073a0eea5ffc5850cba183c50c4ad98b0a2b6250dc65f0c1e286a5fec49f0d012fee320867c97f3080c1744bf7885614c25facaef0c8215ba5f9c1c104392fc61ce857497d319ac5f44bef8886117a34cc2370472) (ReplayFast.packedGroup 6 0x22e22b3c3230f82169c3248571107a0a1c17480f5023e016c69644938ca622e2224c3ad04a6198c5778b470306178446285d70bce0b4c16881b9038e19ec22486470ca6115445c44498c1e094c33186570b4e22143c684130ade19345e0849308921af214ec7c104a61784462856b0bae179c2d388d10cc6195c442878d083e0fa42118581053a07ac2d688a900c2086c15682a70c5218b434986910776060c5638afa81ef094c3e085a71a362344331865705ee04e43c6841f07ce0fa41ef8d19104226bc437831f1602052441e832b15a6296430786130c160fc4464802101120a742b3864905a6191c32485a7110a1e3420981b903921cdc43486c701ee1b5a2b3c41f084616040f585a71a3e072446285ad115201842b3821b054209ea68fc5a70432158403088c50b5a22a268dc4210846347a68cc2530842108c18e89af177f347c46848c183d61602129c83d04a6215c46682c30c9e2e6c462425390de23342d3820b110a1e3420983e7015a02ac05283e9083a108421182f71a320cac4688309060e2efc41082bf04a60aa40e08019042a08740a98d1b11821b243e0805b1a8234f4464860f03e218c42f58bea9a83169c0e082a9042a0a1c10e805b172e34b25dfc8cd0b4e0bdc442878d0826095c3278651118a22e40e48b43177e289c16b8bab06fa0b4c44886ff140a12a41904d3f833614ba69ec41f084606cc2c04d3b8842108c3534d398c862d1a69bccdd140915362a681ac9a6b03d42324d3383820b5a698c1e103b20fc2675c1db19d534be18f8c788f331e4405580a507e21e640ea82749a5b1e3420989ca9a5709fc10c4d2986560d72646c657191a2342693c1c9043134961f383e908420f7c21186690cc62c0c52b88d086b70f9c1f483df06262c0c43782eb06b5348e19189d29a431a341a64d1f94ae20f268ec16f02e6052407583f08c5718c4315862e9a371abc26e85429a330cc435586a49a2f193c4624d158d563232689c1eb19753446195883c9a1f2f4c4bc835c9a030c8c52c4cff839223c2148c05310e109c667f824704e20a4433a89951a021952685c20317f2049c1704c5798ae0cac52c4c57848e005c4ca82911036005c62b499d802e26540088019048e09c440d8cff052219d44ce817301de229462b4d07900a168446b4c57811a20fa529c377107126764e784e693172ffc5a3839b13390a461488247110e2b6c419475b87ba1d6c2f9429194a633fc12382711a02095c17b887b10fa21dc183830d0646061c4c587f91a0609dc1508291058203342cc865710ce21b443d815903922d0c62b801d15da18c434985e30c8a19b416786c30e020c8262bc4e518ae1042529c01719fe091c1388d011036295413b8d0304e606dc479880f0b42342a4caccff048e09c4680899503f6341c6878a5914a606d40db85a71a220cac16988450c923412688cd0b10ed343e123899514a607ec1388d07002e33fc680881b1a1e169c0da81b710ee178455f4d0f802e091c40d8d0d8ca221ea529c99503f609c4683801719fe091c68081eb035e09cc150881b182a21da138c27114b107ee0fd8a529a0f005c1238d0719fe091c680880b04e606dc2cc8d0b95723412683c81b0ff1262e00b8a550572262a4cac99514b1341613b82730ba606dc2b0499584e219444ca8cff048e34046828273036e341c19588471092324c4224d05932a005c67f824704e23404328881b1a0d2656138801714aa0ae41488d051329341e3fc88791a0e21ea684c4d70a7d341e4db88769a03076413c85f71a0109c6123801719fe022c042801d12f2269c186818712b60d34638829f04e21742682c187015d340e30085f9003934062ff801c8b0b16142ce859111e116164058585101928d602f8a3499ff052c4ca4a9182de02145484513978e144c1694cfd855a0a9c58b4cfb8c4e184c299852d033e2c5a67cc66d09ee1a44313852c81ef03dc06a4cf7888613ec32f845e99eb0a5c1394cf38646292a678c1cd112133be2cf83770a6d33b60a5816e99d7022413d432d8d2a0a2c348424f865a093c1834ce989c2133c5974ce7848a09ca672c14b0611338e2e68306810302040b940ff8d7e1b7407f4ce18bda337e259868299bb071c0dc891294a707545294af18b462bc266dc14b093933661788c4d80e604b25c5cb4f17152f361b48bcc97830d9c5e04b6986d22da25dac4af14b92b4e5b18ad296cf2d3c5b3462b882a18aa5c1c9c117691bbe20c86ee860b2e0c1824b8b88322e2a5e6c64717992dfe5bf8c4c99570d9465540f387de03ca607c41b181d2c1e20a8b0689eb106427a4915807e2452563c419158d155e2d48556962f106458b4bc188322f020c2c2eb0309330e1758cc2936f16444db4a4586ca2912604c0111811304e3368c1288930da42244b69807e2da209dc20b0275335e23e89ba98eb16bc63a418b802e062a03dc2eb00f5300e1538c029437161450d4a03858628da4e3c2b9138d16262c48a0296d719b45b54afb80862bea444c88915652c164108b049607215c581478f80961e3a1d5c04b07550ea602583a899ab05cc0b6808902921d52665c8d10026332a0d4c445088e1b1c0d44cd38366081a0d4c7210e5a0e7c0d44521892e1482668c5490b122c9a667c24b06193336215858f076d04660508073023204d2263c4c709a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1cca101c9c50cb2236441f865b11a6046c32788db0406155c4554203866e16b44ea83a5145a080c57489e9152a2254443876d0e660e4c51949e990b227a409f439198da194c1c88639143e1fa435e88e8943f169c56e87910fd50e463298c6d072223a450f87908723194c6368659072223c42d08790872331b43298a770cb619642d387910722155c4574391938a169c3c88845066e196c4708475074a24e423485170c7e28ac169885f12c224d454587590722004a2abc55716062bfa636c6530ca2315e24988f297e3006c00e80130ec12e8e30e81f694ef195c53b88dc96072c544f7819715f529de32b865111f6169c3c8865311e91e4631d8790872313841c849c58ff229dc50e811b05ea271443d8b0310d620cc31f89df05a203d4189897710992c0e32d887308f2144432c8ba310f1271658188710cb621cc288865910f21aa434f861d138a2efe4358b9193fa2dca4e2c3a508f2271458684d9086a14f2581c65b10e6144432c887908e611a423683a501ea277c4354a7790ea29dc31e88710ff22c0c59dca3110f52c0e3278af3892621da548c65914fb124c4784a778ff2194431d865310f621dc0e485a10f190e361c6845a94a3196443c4a478cb621ca50ec65710f9012e023804b08dd270e47989fd11b526ae32788b2934f05fc090499d8572200a4cac1eb130f0c8c16f4979990e0c224b0ca7b15621fca052c0a51a1d09c6052827092b7029462b4935814a2672481c0a512c123460528d02898f0294263423f814a08fa466c0a5132923260528c6c830b02940c248c5814a32f245ec0a5198522e605289c28e53029439448a9814a2cea009c0a50025006e052801a913b029444e48a5814a287240dc0a510350076052801c910b0294452486f814a29f2434c0a514ed215e05289a690a302944c3483d814a2142410c0a5148d200e052895a8fc702944bc40af814a02ba3e0c63d095e240a1a6c24506991e66417831d11f51e460e4878d8bc2158239bc7f50e5f124c422470d935611b237cc08b04e6273c01a81728daf0294548469b90f60c7440b43938bfe0e4a1c8c0eb0722116a1c9c1e1072615a2316cc7b0fb100be0ed8233005e00ac22d45c9814a25841aa811105bd13362ea8936892718fc5cd44238a1610862658cda883f03d44bf441d8b3a1582209c6b50d150fde1c5845a87db14bc1fb853087d3236c3f784e1099e1d0a0d5c4e3099a137c58040a5814a06ac4668c8d0cae2344355886e814b0294437434f8e3a0e7a120c60b0b9102b605c8634814b06ac46680a51a2a2342055c431172102961208323014a107c05680ab08461a341f48857069e2ca446481ff0b010fa6688824087bf1c14190435b81ea0b7a14ec6c70e41090641e81ab119a34ec46880a505d60904464860f053a07ac6458d16853b029412cc2eb05c1090650780a4835728ac0d588d1053a21ba0d5c675014a107c20e842108461a341ad86b107be06ac1f488b900a614fc23d8485117a22a42498af283570fa445c8241117a110c1ef80a5035616cc3e0886f083e107436b8a2b08ae215c1b883cb009a047c07a883d06560b7c1128358848306ac1f4868d0cea0d6c358847907d906ae1f488b907be1a3433a835b0d62148c32b8663110a104c45485a516ca1c34244845d0d36129c31688c90c1e2bbc5a381830a0a1d1437c87251822175c2a786310b9215c414082f904b206ac120469b8cc621bc05287910cfa17a434d470d87d20fb645c868d0cea0d6c358852300a60fb21f4c65307bf1a3433a835b0d6221bc052879107d2107421083df118a180c2f089af14ca0c7418f8313093e20843f18857056e14fc04688b908e611fc45e88a9092623240fd8d1d01121e640718a508d7b0c7c4e4435b8dae195c43780a506b619241618857107a0cac17081eb03fe23242c68c6e86b70d6c43780a50f221af236bc86f014a0bac41e46bd85a20c7434dc8210acf0adc046435b9172159c2cc866310de029441e89c90bde0d6c15b88208c5b029420f84231269159e32988c48927183c2c686570cc621bc052839d08c615d457780f503d60c8c41e83f185d60b7a1f3c4af14990296052880287bb0e7422f42538bce1a0a052c83d10de094c05281e90d3503de2f384bf0d05029605280f6853b0fa41f383df1606108421183310d4d03de1f383df07d22c0414e8b0304a61084211831f177e094c4d78a5d0bc212f424988c4814b20f41f483e707be0a74581886f06560fa41f383df053a2c0c211842114ae23441298d250ace052407b86750b4e082c442878d082602b405282ed06ba0d6435882a1057e148c171810b117a0fc4464860f15de2d1c5698635030614042f385d707ba1aec386872f0652024c1438bf108650fc62d382e103d6080c10d83f1009a022407281370a7205ca2b3c4210846195c5df40f781ee0a7442b44498cd20e5618989c8853b28ac12940f784a6169c1f383e907be0a7468c80f7104206dc68d88d1135e0c7c58081491a622afc462429d84a60e5414e8d1b11a10e562f488210bc223141f383e907be06dc698814918a62c0214ec2530cc61a342f48821053a23241ca8d0115dd0e5610585d304a6178446280ad040e198c4648aef168e060c307865705ee0f9c1f483df0ace112416885b9063e19ec2b48b0106e2052422c83f1072a) (ReplayFast.packedGroup 6 0x237429a82af11e914d632b802f0f9e196c4738ab302162874176897f10ca222423b88dd08f614d24e2c639062629c229ac65711de193c29a88fa91132acc32b802f0f9e196c4738a1d02160bb464081310cae00bc3e7865b11ce2acc08582ed12fe219431f82e51112037c51b87f0919307fc464451b8a3602ba4cec1ff119208da157c1c9055d1f0642288390f8220fa4aac10b12fd21a600d87688daf004c00d801d0eb11aa65528cda8c770bbc65088691079168e03a81368aef01d405744c785de2b92157c63b0b462c9a101c0df0ec900be36b802f0cb2131c356820314fa0abc42342d98c72194c4e488448407046c10186d7005e131c4e28a5f0d5a14442bb82d910920c4c18e883110260cc415b835e85b31ab428885770d521de416c899f18aa187419888511062255418887d48d531944354884913330c7c3ea49898ca223723c7c2eb03fe281c66385af18ea01ec06488c48d5311cc26b8a8c8aef0cdc35142d98d521a7a025c5810f1e15ea017ca5f14a220cc36b82030cae262443e8a4719860d044be862d0d3600bc438887b062602344ce884c805f11cc025851108e611a40ff846d021e044401786a710d20b6415c89c71a120dbc0658998805f135c30f8577015e0ae4684802f01960dbc0ea823293131b5c1018657023621f43548a470a2219444cf869f0682187465a8a5b068e0d04354886912ab1374345864f0a8610e406680c70c0a05cc0b78c0916891b5e10184c70cb2255436b884714be0bac47e88f70626061443048fd8d562aaa36bc955098e080c36b825910851b5e52f89551312131c101863d04b220fc36b8a3110911b5e4c48203098e255412c883f0ef218f431d86390c7e1aac680832306760cc44288903106225ac188864f0faa211404288fd08aa341424f823b0dae04e41804d018d561de455086a30a36240c1af4ce991ca0c4c42d4cbd91b60c4c42c495590ea196443c89551979330e43d8313109932f64c488710c7a2cea4f4c015001a005c3b249559066080c523898903fe21c44aa89e8996b213418887d893d318f44358cc916e526261018639131227a432c88470ca623c432888f7030a0e54430418585d606140248cba94fb196432d88e293d3262426389e914fa210a4f4c989098e080c31c89e915ba29f43ea8653108a2724642c313063a3214418881301d60adc0ed808904e6092c6748172990b0c4c18e883110260cc40fd8a950ee929f612c820293d327a450fc651109127a610184c704b226224e2caa104b307fc19b82589313131c10186590cb6343443c88731066331c435865310ee21d42cf88330cea18e435b89c90bc210ac189862f109a181c65347ad829632320d5c44f03560fa239bc1fd015d131e10186570c7e2acc4f681ff143a0bac65d8865098e0b4418988fa898f195c26388dd1566080c4f6865b11ce331c45a863d19922dc2263c6571566287410189ed03fe0bac65d88650c72194447d83130ca6272447a42038cae271410188110cb6201c3fa8337098e134e356899e898f195c10189c51012131c56e87d109a62014329880b10221fd419b863913921a6418987f30fee2a2c54a889503d205144ad893f0ea62d2c4be80af0aaf03ac270808089a7080c4048989098f080c32b8811138a1fd419b865b100e1964406863d0c7e203c3558ba30d46145c5a584c70ca2201422a82d312c218045d044c78406193c40743918722187434f439189a611cc263801300360dbc2344203938a0e442ab8203066e1cda101c9c504060e443568557133e32121c8c6570722155e4e282030f5a1ab42ab89e900a6287c53e899e943f196c50f84d311a527a64e282030f5a046c4f4844f196a0cc409f4cb58aae271410187ad0cb61ab431f899f0d462a8428a82d1063a0d7c4be88a5104927a64f48a7d866e194c41f49e98cb61ab44cf865311a51eb62ab89c50cae2acc3d686750c7e194c46e8ad105a21fc4189879910ca023415d88028aaf080c4e2855714fa1ab432d89e90d5a32142888651133e0cdc19d8339108a20fc3bc89fd015e20e421d84790a89321632d863f1736238253ec9c50406155c32b83908aaf29f42ab4c5786221fba53ec6ad0cb6193c4f44a1f8d5a196c32c8aa111c60cdc0fb8c850c3a23424f4c849055e2392468c013003600743b145578cae0ad632788fa840718f431f82030aae0ad45188ad10fd10ad632c82b514fa0ad462b82b511a227a215ac2b5143d323600d8013003a007a581c9f311652a4624f8454856b155c101863d0c9e0ad24f4c5570406195c31e88ef141a1fc22abc9c50406155c4f4863f1312210c19b82d106260c7442e882703d225f40a288a5011927a632b863d146223ba2abc5571522155c62b855713d223464e286ab0406196c31e863f09262384422833703ee1a8c30e851705a611544b0849f0d161804468801b00261d622abc557143f193c47645578cb619645818a1f0c9e155c4594c6d83822f42581c65914ef193c47b4a1f93d2080c227865b138a046c31e863f0b5a193c42488e5074a2ba4169845508ae06dc0e0849f06e215a4416813b0bfe22543a149e98cae23ec3278391892623d2101ca770722235410187e515ba236c249864f11ad080e4e2865911b220fc2d3863b0406235c0e487910ac2236c2e986ab0d1632d40fb84d10c3a)) (q (ReplayFast.packedGroup 6 0x21b408d810b08ee11f443883a9095e288c30cc32d0a5e14b40bd80bd0e45112e27d86e707b910b602c811b10da1dfc43e87f910ea21e42ca86eb0fb221a443984fb166e21c4241886b073a31cc216846508be1864321844b131e05fc35f86dd01f921a63ec887508ee11f4438886b0f2327dc5b946eb80b21e4443985570adb21d443e84fb0ff221e422182430a6a03d45058821102e1bac426866f05862edc2b6864c8dd71fe4138864f0dd621dc19181c912e60b4a410c875094212b42ca877f10ce21b40e0864f10ee17744ac87c1940a0dfc5f247918ff211dc23e8bbf10e11c7e36f88248e2b05fc61541b383661baa37ec39d0fbd15de01f804308c90116022857683670ba40d983068dd70ba41838295040d1b7e27d824280bf21cc27d81ff00be190c60f846080b321d443e80590dd621cc27d82ef03fe0b9417080f506461b7c241824310e11bae1778a728dbf21cc43a84870ca2274c43d4617809e217a02fc1ff131e0c8c170405990fa21d402c805f0fb234bc43d8c510aaf1944438442d833a32ba02fc05910ea21f43fc877f10da046c0ac861710e211dc24183a710e621ac27d805f0a5e0fb4298842d0dce11842ab817f0dbe263a2abc5570db21b7439e86bf065a198c33684c48dcf192c16846df90fa198c686405f8b5613ec3bf886d00be1b7c0bb8c4102f51b7e36f872280bf02ec02f860717ad1b7e19686398c8a0b4230bc05910ea21f4433886d0ad6046c30b886b08fa21cc27d853504860e8438d87210dbe155c0bb817f0c7219ac4c7461790ea016443e87f9176a2e4443d405990ea1fe402c862d0fb2194443882a38962289c068c1c916e5016643a887d0ff20164438847709060e9c439886b09f616ac5fb887510fa21cc27d81590efe21b408d80d1109a19bc5db832d0c0e017c5ae872280bf02ec02f88c10435034643a887d10e613ec328869b0926127c62e405982b221d443e87f910ce21b42b5811b00b203441d6847d10e613ec29a824307421c6c39086390dbe1c3c3358bb7131e0cb42e2817f06520b2c07e41a1895e0a8a068c7f910ea21ac0ac8059177e21ec2578a0880b321d443e856b023601641d6847d10e613ec221853504860e840bb871b0e421c5436f80fd0e82251400180d117360e0a02cc44f10ea15ac243886b08ba16ac02c80930176017c51a85c70e3e086a02cc87510fa1dfc4368059109a2d740d086eb16b21afa02cc87510d621f44fe8877089e121c02c84ff02f2292c151c64f10f501662d588670efe21b422e856b03421ba437386eb0dda1c7437e86bf07460a8c43d866315c60cb427b852907760edc02c837311221cb430b85c10d2619341408287088e337410a42a385ee16ac33a832103820a8c5d88bd68f1f337416b472f858e0b4238fc1f507461c7c37a46398a5e0fb425087248aaf03f406882d08a6b13ec5f7451b807e010c53487968927039c20088cd1042011c00680490f521d8c69182e8887f037c07287628803040c4d043cf85b2223405742d9840a0cf41744259821e1c3406e402f84b229f432c8847005e1f2c08589ed0a36096452842af929e1d8212cc02f0a6a0abc16c825915421ed43fa851108f60f3c20082f10d5a2a342a2840317a610fa200c83304b31cbc0ff84930f22096216cc2d90a6a2a8401787b5055e1fd41e7878f108a155c4218401109218e43e085e10cfe32144cc478f8a6a0b6401787b5055e1fd420088490aae1e3c4218653111220fa3c7c3130f1e0cc4418478f863a2284409455790660b6624984010a6a00bc31c872f03fe0b6419b82eb05be2a8c085878f0f9a1f242ab89c88f23042c17782e48e5f124c1578535005e1ec408587f90a370cdc55e4493855e14d432d802f0f8a201c17781ff16b6291a200c4930a6a2a8401787b5055e1fd43bc88330d56315417884010676240c1b14401939a146c35143cf88fa0e9403c85b1079a2ba41e78401165e145c23444938a6a096431f82d984b2291c08584c705b10e4640a8971138e250a16cc2af0ff1096629a82af005e1ec412c87b8855f1cbc24982af0a6a0b64356802f15421ed4424851108f62a34029883f177a0e42397c2af0a6a0cdc017865b05b21ab439782ed06b91cbe3568337133e1f1216cc4930e5e21a442188490f22222416c883e911318e45384791855e14d4189831f063a20c43ea88130662256c54a87750b4e0394044817300a620fc3298791108921a652f8535055e0cdc39782ed1546124c32d886902162af2434c8e519d20c7444288248e5f00bc29a82af0f6a124c3e685570f8e18e44e487c90ca629c43e14557866e0c4c18f831d0f6e1ebc3d9889503d224d45458a9512fa00740a287691006229404685570f85124e29a82af092618fc327872e8c7f0bb447e4493805e193c24987c8803b004c00e8868855f00bc4448a47055e11ec3dc42af948e222429a802f0c7e1ee4419887508ee042c43882af10f6014c2578ad1138a13c43ec884d102e0d0452d8976855f291c444802f0f7211f4435847710e2193c157887694b725f40958820911314d432d888914b621cc41985111509296e5798a1d10ea18f43278b3a80cf0394033812e943b194c4384889805e1ee229ac657005e1f3c32d88e71566042c50e82ed0a6a2b9440845358cae00bc3e7865b11ce222423e88b508ee) (ReplayFast.packedGroup 6 0x129c5cc496f85a233c416b49698bf2092c13a4091804a115422c8643088a1a4c3098c0f01220dcc365495b89a233b24a6cbc5167124d61be8458918312b42148532911313fc60746d99682243a048c0250392016c03081b916cd019632582c5058e332422b837f0d721b3436c806501222d846194821837e2da23cec66d09ee1a523c7c36906ca115c44543af87f60eba39bc5a1173d1c360dc8b688e0f183c5fa405980b220ca369c6c70da50c6618c89c88dc7178443b46398b32158a30cc5871431171620d84190d2d166e1588ce688db0384236415f860e057c186456d8c9e20a202fc60f00bd11ae0f08764888f166c1bb83b68397303c5f4869282bf061c0a94109821211aa0a0c149199e006a059c4b10926115437186c5088e06740a085330166057a033c1cb00cd124e5138455088e33721ccc0330731080e0728202853b0a741d044018cc62d9460743cf86fa2a3c1d7c3ff0ac90a8e05d873680cf0dfc2b1405980b221f202fc5710c822d1a02cc87500ce0bbc02c82a300be21ec1d788c10fb10ebe43c866300ce01641d7863886df2534074836e8547019c17780590546017e1e7805e8547019c02c8879080221cc15187d905de13ec093886b166e21c424980f50a6b34e4230449380f20bbc4a78133129a11b6074876485470bbc27d812710d601e415180f50486155a093c593073a049a151c2ef0546253c09980e50ec910061778059021628041d4807902690fb60ff85af18ea25a21e7c1ff05de042c5008a07129e32041b743af85de129406f82ef02161294500894f01ca0dba151c10301be04ca12cccb30e9d05c632282ce824f34d4383406790ea049c3fc817100ce21343288a2b10f5019e033895a840305fc230406790f21dfc436805902360564328887b0cc6019c43984fb0c32127c249887b102e1a6c64d406781ce100417b87810efe21b4085846f13760b641cd846d10d613cc2d58695065a28d419189cb17f205d41b78067015d05c63fc812710e208043c78871109a276c40b8b5d058619bc43c877f10ce21b408d815902e221cc27d844308be2edc30c832d0c9a0e6c30384ad094217142c08579126e07ac2c182ad1866086a0b8c84d0cde0164085846d09e61a540b8832301ca037c5fc876482e3016412c810b02b22134337877f10da046c30c8695093e0c8c5fc876501121c340b842018efe21b402c811b040221ec3318d2f095e186427984fb150a21ca100c7f904020a8c3ec42018f02049c43c8059075e21cc27d824301ea0f3c033820101be1d946858271064624d44c74201848603d40978075018621ac0b9849f04010ebe3fc8cd7177d080622183af151d049e43a856b0ff214d40938873040221341618a0305a21f6466180e70ada21c2100c2f70efe219c436820110e2039c3ec83ed0ca218b2100c821166e1f62093c7f9024e15ac02c810b08de0ea4100884d0cde042c02c879c8403042c2b582e50dba0b8c100833f008a04d229ac12700b214d4252887309f621343378b468a6b14d43fc8059024e129443984fb0ad6222434a8323089512960858130824f049c43884a501ce256e3ec865110f623063168c788f1f213465a8916894b1fe40938871094a2134161865119860b3c0e487098ca621da252c4a50a6b21ec331856b00b214d431ccc9910e514d60858534894b049c2ab43ed89f61cbc3c787090c720cb44c78bb7065218540ca84a507d92226322864f173621da434c3fd14891cde05f853087db0fb450245358e6e21a40d941278ad6016429a81270ff2256c42688890cde280c46087d892b71fe441087d9096234bc51380d110f5208607280df0eca09c440b81c105ae289c410869a926b191416988cd8c9e258229ac53501ea042c36f88728a6b14d4426866f111223343ec8cb518a123363fc856b00b223062b6879d10e5222643d8cc317691e762ca8b4709e611ac1cd879c8a6b15ac0d9856b00b221a439b886b0a6a21ca434c33f067a0114097479d8c1e15bc2ba864103d62bbc19182e88e6f0ea4500405980b221f20d3c1a70ae51c560ea822f05620ae405746eb994620ba373c1fd045d10b6337869280b3016443a418f8d721bc40f9405980b2063c27984fb10e6042c23e83a908e1063e02c8879031e03d40858873085a21c42418c2b10d510b61218872831f016443c842d05de1b9c3ec818f10e61bac438848310d6164c1ce870788be190c3238695132a15ca375cb3710e5063e23b818f10e11b9e3c0805910f210b417786eb10e211dc24186e710e621ac4268593073a2cac19182df03d630c2375c05910f210b4177844f031e21cc243807913720c8c4ba829b0eca037c096418f885a0bbc5be818e853701b4072812c831f016423e83a9085a1a5414d866f109a063c50687d8831f0bbc650896f13d60cfc057894f189a063c10146e785de039c626896f0dce0cfc05746e785de31344c886e6831f03940c746e795461cdc16f429b8c861e74238418f82160bbc65082e305ca0a6c0968073031e02ba29ac39d0a691b761728b2d05c5112e18382e1052b0a54669442d80b210b443e887510f221ec69786dd176a21c423b848310e6112c43546dd90f6198c43c877f10ce21b408d83130dba21cc27d89d3176e0cb430c8615096612bc251872510e21c1c24183290e2a21aa36ec6630efe))) (q (q (ReplayFast.packedGroup 6 0x704631420390f62b0c5fa88770efe21b443387b9199a24440e081c70372205c101884d0cd219fc2f385d7143a2b963978ae4999b3334661491190f62b0c4888203102e1a6c631c5e918c5333634d820384e2080c5c84bf58392168443d86991222205c1388cb310e22fd45c8849f0bc22a62659c2d7144e19ec55f4b9184e205cc0b6808902921d92561c05309ae21c211ac0790b6208d236cc4910c9911de2cc8a2703a206fc5c8837d161e1b621b7c27102821e545618764826701e423b82ef021631a44a7836f026518ce2ef86330916281250ac49b142932be01782c30cde1932237c2a7055a1afa082c10508dd32860a5816c98af14441838b390d4d27864f08c5683c7078c0d7804a8d971b2c40b45358cbe14d2308c61103e215d2645c5ff0bee2c32642c1c1042931e62e98cea8d9717e43654911909a330c4884aed83d60a54576857098e721a42b14a41948221ca632c30716721a8262ac2710f65119627d8464921b24341e54c4584ba18d2546c5df0d0612cc50246098c122a32620c2c3039e0c3c1674c318fc6338a613c24b103609da60fc3411065079601a81b70ca6194461381e303ca307c16b4c278ca221ec3298877006a06dc613876501c618b4615c5e102e1309e43d81b703aa205c34d8c64983f18b41388cc2803717fc2fb801a82e305c433f4b2785522c9a604c6910d2e0a045f44bf581d6038c3b2471583f21c525f2c5a103922eac5f2475b8c6a18dc2df875a97af00d4018816a934f05e44d34979868225e44bb4bc98bc2235a5dfc36706ca21fc666889a977b13842678c8c976b28143338c20973707446224b9997362e643504b9b811233d46044b998112302414c8272972b14342104929925202ba5c8c5130a6d2a665fd8560911305244448a9902812e26320841c96fb0dfc4874935895a24d25b9c2c310612d8e1a082e096c316342b84b3b85ea0b8a59cc5cf05321882596c49f02752c9e2ce81c504292bce3f784db11d92ba60bc8b9495cb122c487479791761e5a52bc41717de22ea4d8c13f0fed24ee32d8bee911f295c4d8893a8f2f223c3cb89368c6712e457244338b9e2f121dac093051618cc31883b508652b962f8868284a712e4129448b8cce122a568c0b702451c9e5b1866311951bbe39385628b8b17145a7865700ca1bbc34a4ac3811209e2019c40900652ace1388812955709c43b04aa3837a27460e682d6837b244c44881bd13a12a86415827102821d82089c11309392a66045816e951f059c0b54a8d8a9e15ba53ec0eb02e529ce021803d0775297e07180eb003d296e1cc845a871b03a41c6458f8c1e163c2b74a5180720db2526c1bd121d291e07180eb0ed1290e27084cf028128d602180410ae51d7e37b875e9447239408587cc943307fc174463986ca0dac31c889693f705243b049ed86fa178c5d441a9888606a211ec5d904790f362d883cc8c7b100c202868a835318f40d441cb8b8a072a4e2c60b19f501963318064933b0bac4ce472995461ca202fc65d00bd1c1e32e87068e4f0dac39345c986ae1722231c66108c526ee1388cd4847b19c411e413f841604fa38ac0170e290f3623e83cc92ab0bb44aa439988120e624d0c5a70f610196335866d0c8601920a1c2d1149a192c25c814317920b5a4cfc4b90bda19f24ccc601165d171e0a4816e8427171c109499186ca0dac2af4975829205b4444c4cb09b605020a1cc1112e90436086814301b91c0e2138ac68d6b01cc09b468f86ce0dac2b7448b894e1a02209c1270b260e74347857485f32f141f7848a842f07144fd41a180c6085a07fc20f024500ce0198396812300fc07f4065971226f202cc0590f7221d4438806505f2024443d81b7095e198c3bf886710da2b8c2e985d70bce178467d887719f211641a981a1140a0dc401489370e2e15a414083830b06290a048c87b095e0242193cb41161e34da17cc875153221ea0d0c4ff02f2309a0bfc2870ae1019643a86b500ca21c43bf886710da2d04068817f109a19bc1928327122e0be4187864f10ee06fc0e8859916a614dc5c6855b120e0a8c347862a82ff0c8c43a817f093e12c43ec81a1082621dc0e7830919c6205c0a586cb8c022c320bfc0590f7221d44368a3d08b22c3c505802910e61c0c3ec819b023a048c2998a090a5e03d40bf843110d613cc347864f13461b2c43b8879050e322a381c2f70cea1dfc43381590e051ad6438888910ea127c35a868b0ba606845614889944e21c2381c64f10ee06fc0e7870287631bfc190406590ea01644c888710f721dfc4338b41012212b41d882d10c8a25cc444852703422c5408e812300ca21da1d8c87510e201643dc8991012212b424f8b410d6a19d434585d3133e1fe41d8884d16562ca44398879133207fc41943b1859a21d425884ad1682219c43682f7034221dc0e78599064214dc380855b08a20ec4361499f8ba61cdc0e088770bfa205a048cb410efe219c43684551416190c43986950d262bbc27984ff0c26182c43c8b070a66067c5c1809110d6047c07a89a2932321c402c87b9132221d24ccc77f10ce19bc59486950d26222443c85270c0e15fc091805d10d526561bf889091131a4c444869493231dfc4338a2705a6191432582c5058e25cc4c7845709fe149c091811d004e055a4bec891089a19324baca4d05a2) (ReplayFast.packedGroup 6 0xadc1d08567152e1aac47b43a190f20adc47c8861058628ac16988f7036e1aac3458be3173218040778bf10a2e30f2157caab10c228ac43c88f7056e1aac54942a3948623640178b410406095c291868d00b20e8415184fb11c6117c46086b10dfe14cc25887ed14ee23c43e08cff108e20340178b41118e226c3d182eb030a21841618b59055e1f2c0918513171a02dc48342af8216037c07282ae8f83231c44d87a316861f044fc46ff948600bc291868d00b2080c46c83a10d6223dc15184fb11c62d04463889b0f4610c42928b0f08aa192c37f886116b22c1c3628cd50ec32e6c5a146ff91ee095c17b864f11e2211c4aa82d111b2226c3d180ed144e05645cd83b08d63236401785230d1a01643d28675095e2b144a386b118c221840b381e9108d117e15183a1148623645a0820311361e943d1852908be067c37f808d08022f7a37fca4311b20a8c29384550c96117c1688a2703362c3c101825711361e8c47b876105ee193c19088f117361bfa3b0c45f033e046c52188d9005e0a8c29384590a520e845a0820304ae231c44d87a310c204ec5ac8907171a18d41fe89c488bf290c46c802f0546149c22c8b0f0a520e845a08203118e226c3d187cb08be1fb455580e501be21843b08b59128e069439188f70176193c5c6863511e216fc1fe8b7c88bf290c46c802f0546149c22a864b08b226f41d085230d1a01645a08203033a117c697895785a61d6e60f88f688bf00bc12b88c711361e8c40688a106461a4c3098c0f120e0ff45c642a38742290c01785230d1a016446c8b410406095c463889b0f462dd422f852b0126067c21882a30f9614b45c68635095e16fc3ad8a0517ca20344ab819d0fd9255e0178aab10c219bc34a8323114114ae6078691181226f4295863488bf290c46c802f16ea0e84291868d00b22d04463889b0f4614bc29884af086223dc60786910cde19ac3278861140a23c44238be5030a20321d0ca43005e148c346805911b22d0410188c711361e943d1817516ba13fc452886116ea0a943f68aab0f9602340cb8b9711ee2ddc34a89730c9e19ac16988f117362812152c4b108bd080e52188d9005e231c44d87a31056080c5678b4114f2218443c8a6711ee1aac47c8ce7054a255c3e58b8309fe2dd41d087250cd62d7a1d0c71b074233dc66d4b838f46226c46389570f9600bc5a08b83192e13ec66dc8e312df25544234957805e2d044ab8b83192e33ac3098c0f171a1b142568cdb12dd33ae31786310a4a28f466dc25b144d325e5ba8a4c9707024c64b4a4d981e30243184957805e2d040cb84ff172e23040918b770d2a25cc33582d312ae2932152cb41118e226c3d1842b0c6e18bc66d82a505561f2c5c1819709fe2fda673c5e519a9336e215863705420aa440682f106b20cac4234b838c162e0c2568c0e94f3290c46c8a7910552b3e47f8a4311b22b3c4154a67895e299a101c82b1486236410188ff159f2b3c32788f718cb12bc5304acf863a29da101c82b1486236443c8c65101a070410188f70d16193c2e98ace98cb319443087a5014a335e175884699ab193c4784cd385e2029264bc2ab171929d623e8a7498cb290c46c8a79861e319453c88f698cb193c18782c3124223c20b3c0ed01b205140b180ef114a00d40b3835e98c70d8c1ae82bb0fc53186189831d063e218441587ed1557037c0728aaa98af33fc4064a439486218416182d1062629f260fc64f19fd290e521882b0ca22fd647b8b958bd20c745c8cc6105a12b3e55f88f095870c6c6994a4394861fb4544cadd14fb194447b4a4381d6038c5554a3b84e21e9452184e1099e1d845f88089184d27ee138816d084227ea494c7e3132624a24beca4302d925e60368c9692eb021404487e3152a1d8249cc02f12f922661688645147629da42bc82b0f4a0224042808b1542215c67248898bc226fa3c0c667094619f20e1c2a9038500b601680ce862f0c5c4c14739866231922e3c5d30cfa29942e38a8911f11c262e98a6489a70cc426946dd8ca623c234dc5e10a6d171e334866310c20cc447c446b8bca2b3a230c4bd191d117e0ca852e863319a418c443991ee0c7418f831310561fb4430842389ae09c4210876101c625d2210c08914f91026357868a872f1924168429d88c2117c07c829c86df067c02d8533017e08720d8c87b036221d45fa877f10da219c384810110e10d362e0864c840712bc27841b197ea21dc43d820b1586318c2278a2b109a06c410188170d3634ca101c78104e22e44101834d0eca02240f0816f0296322c1b7827904f61044122843905810d360a4816f011602140a08b95187a339418688030a1e0d32101cb9104e200dc1cb87650812171a0d8cc6310f62fd443b8a2b109a2b0c488881704e206c41b88389071e25143b28873113205020d8c20318c621ec5fa88771456213448888170416046c17a84210b5a06c44bc8c1f18ad06c65fa88770b5a21e443d8ac310fa1acc3318b4709e606c2210c02f14562134138820b02360bd4561842110fa108c439846b191615a40f08765028210d439c446b88d613cc66d446b949626a419180f505c620ca211ca2b109a09c423c846b0ad2108c645446b83c220cc3b2810f12721b72210c27112f214442108c8b111211ac2b44979823625e44194c6397ea287443b4911863a)) (q (ReplayFast.packedGroup 6 0xd7c1ae82b705e501262538ab4808f085405b8218802f166431a401595be00a42af400d801a27a416180150ef2012402382e505d61dc416981c90c9e1e8200ac00d14561ea2006c7790152029c04f8049002e0034023801512e20ba41958764814b036450a4059814a21e402c82ed108d0c5e1768d2884071d7c30d419589563044211405990f2016446c80a5081a10e20b3c669062d016602c88f710f202943d281951056059c1ab808c832b01645fa416790f2016447b8ab70fda28ac4308053089e1e94101816680b3193c0ca88f100b223ac43c86af014a23fc34585d3157e072421cccd71019065643c805911d613743f68a0310c213642648bf1049e1a2424f81950c4a28f42e8831b049620aa052c43911b20294406846b11e233fc266865509c716845138c49157d11ae21c88d910f2029440687a50c9e23dc5158861156e1fb4488882b011a0aec4944439814a2034206ca7d00b223ac463889b0f4619d421c8911182220ac48b8861081a1fb4255842381ee11aa206c059084623aa052c879014a0164475840d0ca210e2206c2d1081a0b0c4238d2910c11036052805911d61abc47b84390d5a23e43be86dc814b016447587a511b221e405286af0d5a23dc47c85671056050e18e8c9a814b23642068a7710f2231c44d87a3014a050a206c40d099b23c443c805911d600bc35786ad11ee23fc47c85e119662994331877d0a6e0b342ad84510c991036478887911fe103415b882b08ef17942f7440d86c621e2052c7a506260294430416782e6059c0b7416180f229d2079c33718cd0166206880d01e6016424f88c711361e8c0b088f70d06304434085e70cce11ae57a8a0482c3058466a445f85da0d6415088a5020e04b451782de82c3103440685a701e605843e587a50392117c167884710560b0c430888510f110360798059093e103451e88d8881b103453e445f9242073c235440d80b2127c206894710c110360798059093e1034530882a881b21e433a80f302c21f2c266840d036e077461588f0881b0adc17880590a461e9413d847704ea1034276849903d2117a266c0f300b2127c2e9868288ef0adc4508aab04062a3a22fc74b045e228403987e2877702d41dd41958d561ce20b0c879032a23640798059093e0b4422f82c311ee211c43084e303d21fb409c819b02c1065635880f381e60164343805910f2127c3d288f7063e0c4c18e87ed10c220ac10181950ba6102c23b88d9099e2fc455085cd0bee206c4788273036e076c2c28a9888ef016402988f6832b01640ca887881e7016426685c710f203cc0cac8f7063e0c4c18e80530fda21844158a3b11b103ce02c8879093e194446c8a27036e03cc272840d0fda0c6c415827b0c9e0adc62b40f380b2127c32888d9144e0b3443c88c711361e8c32788f111fe11dc2de862b17e21fb4079819511f1171e02c840b0b8e2fc426686c111ee0c7c02987ed099e2362360c68900b1171e2e98059093e21e42e388f70bf217d441588f111fe17be0e78abe8a670bd4179852b86560c1a266c52b099a23da295c52b00b2127c43c8a3d108e236417582d709c6203467f88990fd914ae2f788f70a6614ac358c059093e28f2295c8790f4a1ac43f6831b062214aa358c5ef11ee18ae02c84e509a22fc42de84e311b2127c463889b0f46193c4788a27059a11da2f7c7a5099a21e4189831d0a572184631882a899b21e422fc3e711b2016424f8add0fda251c34188610ba617a451d882a840709c43d2897480b3016446c845f11fe13343f682030a5623c42f78a2b105627ec430452b80b229f446c405988be23fc4788059095a27b202cc45f11e223fc29488f70a561ac40df81d11682231c44d87a300b214dc59086c080b313343f688f7089e00bc291868d00b206dc22f88f1039e20ac67f880d056e28440df81d111fe080c463889b0f460ddc2ae855b116218ac2fc8bf119422184657875b08861f2c37f88e28c5713343f6844f005e148c346805908be23fc463889b0f4a1e8c5d98275125208ec430866f16b22d741658b0b0c551d6e017866f16b22d74165819d171a067c56846ff85e201e423e81368d632d044fc837d0f8114ae47c845f099a1fb410187a510f21aac0b989e70d1614ac4158a4904de21441af452b91e2095c620860510c20cc46714529895e2222266c45f11fe23c425b88f71512236443c819511f21aac501873910c106763628761126d0656258802f13ee22c450588e313da2d044de88c711361e8c35887cb08fa1bfc0ca819d0a56303c29486350d2618bc14084cc8dff14bc2798a85108d1ac6258802f08aa192c4de8b0f0336289c23b8b9b167e182c5bf869288bf117c32988d88a67194446c445f88be203453b88c711361e8c080445f8f4a21e422f864f11ee0c742b3882a88bf0f9c53b43a1934a0abe01482d6854701e4178823884070a8c2d3880d040623fc52188d910f21e94327856711ed0a8e1018a43054623e4157880d07421fb422f8861058628ac4ab445f84ae23643d28aab10ae21e40b78167028a1aac452808d11ed0e86157880d148623642588a27156e1d6a157ca4311b20abc3f680ed09622cdc22a887911c6192c51b896f10c10abe15188f91486236415788e3088628c447b87a510f21aac45e8846855f0a8c47c8a4311b2080c3d282af10f2) (ReplayFast.packedGroup 6 0x178446584d50811111e22388b70fd2209a421c5a50df51fa622388b7083610542cf862f0bc2210a223c417082a1fa422388c290bb12bc4f148438ca2232a3d6c15b05a11b8642188b70f5a007c370854911861fa64f184af0fd1210e3708549104f194c46147ad90da16343d688cf08361054356883b066e202636a86348fd3193c46547ad8dc2190420c841b0f3700bc34846e1805e163420b841b0add0096397802f04fa280c0cd82d102460b5c32282c5004a10840ab84fb131e30cc19689ca88432ba464841958392314a023c5e1171219f200fc01f104e011c0ca831f06261fa442e827114be1b8421088a88dc3209c02381950626217418f87e910ea007c5de824b0dc22b6c47746e1808e127c43c8c8f11d106563708809008e22fc449879b1086217444388e90f5a0652443c5e1039205c20cac1950fd121e6329801e8f5b007c413827114be22b40f087ac9087011c00f8669139221e23d6c01f104e22b4210808911362ef200fc875008e235445e88b110ba231447788270662296454a801f01121eb43d1824510862ecc057814512b9210e458885d104e2314477833114b22a5400f80890f5a1e8c122824b008e19d413388d9154a2aba3d1c7a304e51eb6458885d118a23bc413833114b22a5400f87ad04d6221c42147ad904e00d4044817317ae098c3d648d9904e02240b9816f005605140a580af15523232464c4f30321231646a8875008e22c442e8827118a1fa4463c0530bfa0232462c047136a235245ecab70fd11eb6413816b10561eb245cc2b9056202ba370c04715c221d441382b70dc20d7c19588428dc321d441382b70dc20d6417588428dc31b8443a48b19456011a456c82704e222a600f814912f9226e12585f704f10be617c852a91330c744af48858af201e431048279086011c41385e91222202456b885d030a21d243cc65311d11f1e18e82d08dc3011c19889048bfb1e8c3e08265028a05ba082c3a50209011e4768651008d17d60f583ce84c3200c1ac4133826602a4634404790ea210c130880911aa011c47685a70bfa17d42fd45fd84c21b8440445fb9742289a2fac5d3173e23a42fe85f50bf6209c64689db1586217444a87e88dd31d84184426190861f8c023c261008e0b0c16986e18dc223b2023c26110ea217402387c70b4e210c176832b0f42209c2e2c3cf041f07ac170404791aa23b442e894104c2210c43a832b005e1e6c449804703d60ba407a811d023e016c1078055144e0b4c16b889102b61914374817b0345011e2e286e10b4e00bc10a82d3008e08641538645058a0b1c02a894915d2060434a45c58b8a1b860e488788b8b047c02d811d0b4e00bc3cd88bf144e085416982d702b60a9c322817b0dc90f3e1548c8484c323b443a894111aa00bc40483cf10860bac13082d1122e192442e832b0dba0b842c6860f0dc1098643a82eb0f8e00bc47685c5023a047c13080b502f6221442e832b05c2226436e4885805e1e6c45f8a0316b21b922e2c2eb005e1e6c442885d14062d641878b3d104e0adc1ac83230efa02c42e2488581ea0bac4bf4261912622fc321849500c9096e130825b0c610f3e421887511da25041e782f111aa00bc44288df0886222445680791136229411b85b311d215246518caf104e1e8442e48a585e20d541738802913723b444cc1eb15b221e2444c60f0b1a0e74603856a910b0bc44aa885d16520c8c4fa43cf879e07fc42143cf910a00bc32788e910ea210c17888d50f36224c2d88687016201cc1728cbb045e03d4085885d036e237c5ac8b43079e2b1c4d448858b3221e632788e890df0bbc36e423585de07fc11a4861820e02ba42bca8105c1214615e8a6c82bf0064123827102bd206e040881a801b0034669445f801a117a423c00d18c520f6006892890570034613481b801a30c2406c00d14a1159e00685668d0f00343434621801a18822e4c00d0b91200e0068902847f003411f47ed801a23123f1c00d117916c600685b08fbb003445447cb801a1f723e0c00d11490db6006836c87d700341f547a9801a26023d2c00d12011e8e006881a87c300341f047a1801a2212046c00d01191df6006886e8ef3003441e4771801a200a3b0c00d0fc502be00680ae84c70034201840b0112051445286f904f6091413180ae8ebf20c455987d482af00fc0ab475b89fe05ec297447588ea11a22b5c39d0b26183c23180f5130e1c1a149c56b0525078e2b58b3880b3078c02c474b8ad62bb211ac23500b11ce62b58bbe8dff286402c46dd941e0162360ccc100b1112e2b5844a87db0fb402c41b38ad606ca16cc2d900b11ac664180588d0f232402c462b92660162312cba300b10f361e680588c43267402c44c7898e0162025c04b00b1187e6858058852b15ac14a461d998e016230dc9a300b107ee0fd80588bdf24c402c457f8afe01621dfc3bf00b1171e63a80588b7328b402c45b797f201622dacb3300b116c645c80588b5f2a1c02c45ad93aa01622c2c96500b108161028058874b0e9402c45818c3e01622bec61d00b107fe0ff80588af716bc02c45798b620162276c5ad00b1081e2b58206899b15ac31042098ad60822253c58100b111ae2bd8058887315f402c44238af20162206c56b11fd0eae2b583aa875315ac2db40b78ad616d2054c56b0751029e2b585b8813f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c2d880a30c42160c1f681b70d0e09c4442881b006a00c40ed8069026e109441586070c460f9421e84810c5e233c216c8f5085a217a467c02f11861794349866f1029230e45a88dd161220ba415c1ff00951e363c688fb1446236c431866f08860b0c326481b8f4a188c02547df85de0d622cfc8f310be059c41440818d02167c259867f0bb60204453878a8c67230c31947a386261f323ccc3df0d891be62428a9c8bfb1edc3d78c55148d06c60d887d88a5f17f429746a980f2120c09b45fd817a14b21ebc66f0cae263c3f3869509ee1a4c3038b5d0ed61f6c57781ff16b2182c0e58afb160e15fc5f387de8797083c56c430385d61b7213ac6af0fc502d608e80b5023d05c63618afc810305c42ed82cf188e2fb4040427185d607fc65d42698cea0c4c18f879910ca00ac3f8414d818e030c1e540878dd20534057401b86fe284c033400f86562a2c00c800f003623ec32781e9127e1f2c0a680db015e332c3e082e3010e18041758c7d04f5006e01587f106560c7c5458019001e09a417182eb10220b5c0db81c911ea0c243e5814d1996006c3e0827504f6091404380ae84d30cac06d830884c70aec041827a82d3083431b41418ec20d7a015c27100560f941f7824b02821d54044882b0f4617dc2fc81b703b623d447d881102d2127c023416984e200ac1f283ef02821d5412580890f4620ac01a881a805705a42fe82630056332c0a5816f010a1ba2015c271011605bc0a481450eaa00d437c802b04f6091420280cf015d098e4dd816984c609a42058ccb092e05a435483d702d505a61318169119d09a6131826917661d8446a830b04ca233a134c30304c60c2c13488ce84c7052c66582710292098c3aa48d584e209ec0448a950ea90cbe2f0831f17210c0e138887d0ec2021419787c1119e0c0c0a4814b0eaa1be466548cf82de235466584e109ca233a46ac95b099e233e47d805311b9232e3be8a830fd90a3e1478208918b200c15e81450dd11a6e2cc869a821b040c06f8c4d021a02ba461c72f154522fe07280df0ea90146156805104390fb6263810307d922f62c98bdc8a7b13cc212853c917717a431848b789921364399412789f6049a458c1eb0736129a456c3a7084522a65e48a648e77131435d873a846701dc11948a78e5e2e6a449ca2b10b1223e08582ed026a01d43be89f48a3f126c28f47178e2e134a444c2490bf209d2441c5f9133102d605a86e4810302045da402581020092080c08102010676040819c90f30204572487581022a32237c08108dd18ce040863290db02045a6485d81023022395c0810e552156040890e8ddf0204377406581020192193c081064d02460408090908702045f4483d8102272a391c0810e4502ce04080b2835302040d445138102144a413c081120d207e0408cac9003020465547e181022c923cbc08117d51e2e0408c208f0b020460d474781022452396c08112491836040860c8e4f02045a9472581022e32372c0810dc91c460408b668dc7020449b44c181021302370c08116a905f6040817c8d77020435d46c381021b0a368c0810e491b16040872c8d7f020435f462b81021b4204ec0810139134e0408a04888f02043624207835e081a20dc6c103fe281c1d3441983fe18aa20bc6af088d1056357868a84bf10ac3078c0b04be18d2204c2c3061e0b421ecc43b07910f5e04287608177016c08f812301ea02ec1e8ca2105c90f1e371887a874b02043a387450e3a1c941cf8608813711ec3c2401f8876007a040c6e1010102661d2847908d102561d28479078d02060408409114d0206040841907b2025404d809907a20f5c20b8797074a105445b80811196217423c851108d1105e20a8417116d106620c88ce882b0204465841b082a194c46185e109a5106646584190836198c3cd4475874a11d2223c4d90d150206040886c882f106420b893a8103220c1eb83d1013202543c58419083610540178727088e20044138b790d5e278c25885a7093e1f8434886970c6a1bec337832305420aa42e98855103e2a54138883d0e22249c01a8080907712142a348278e4e2004223841b082a169c31785d30c9e1a2c461849f0392289a37dc6fb1499104e32e8412824f197409347e98cba22221dac2810769197e1a0888e831f01040c743dd8cc20f72308c5910c21119632f84648b1f19742c746b585e21ad2082c47d02091ade17681608a470bdc4f0438d89060e32243c523090d13a629184e889cf148c27345458a461ada220c523088110f6291843c8a3f148c28f451d8a46147200fc545003d14fe29f801e8a87150c00f45418a82007a29ec53d003d151e2a3801e8a17142c00f44cb8996007a264c4c9003d11ce239801e88f711ec00f447988f2007a242c485003d14ee29d801e887710ec00f45158a2a007a287c50f003d1436286801e8a23144400f44db89b6007a26cc4d9003d10d621a801e89af135c00f44dd89ba007a29cc539003d1206240801e89ab135400f46ad8d5a007a357c6af003d11fe23f801e880f102c203472790761b8420488a70832105c30e88bb1276111a269c5990c5d111e32888b68813102445b886d088e007c20c802f14ae1fa446587271456233c26988548fd3102445b8415082e16941db83770c9e230a204c4090ba6210a204c86d0b4a111c00f86fb104e) (ReplayFast.packedGroup 6 0x23a086c10b05de01b4096408f85de129423d810b021a037465881870936147c4bb815480df042c01882ef00de21344f5897705ca0c8c43e81eb011e07fa037c2ef0216253c01882f7196a01bc14d8764825300c44394103867e02ba037c2ef13ae07f40864059858a0e840e9403985621b9a018c225006208a4177859e80630bbc03789d700de0bbc11588030072089401883c101ea040c0948059026600d43b184430dbe28c43aa87890d56232a099c03105de04da02cc06f05de08ac4018237044a075c0ea858300b206dc1ac897b06460cdc471882b0dd504a601881290fc600e403782ef0456200c11b82250782113c4bd81d70b06016432c81b702361abc35688850a921e32094c22500620bbc09b80350782040c02c83ab00de08ac4018039036e20343b181290eb233443a783c9087610b2094c039044a00d408180f500de0bbc1158803046e016432c85b314de1d3a018c06f05de04a463b8030825308940eb81d500de0bbc1158803046e016405b848506b20c8c19b832b11c618ec4dc86ea806301bc177822b100608dc02c8225025210b40ef8031078a02da094c76300de0bbc1158803046e00e402c8659044a04cc07a812914d20e743a785b30df2079c3ac85290dbe1e243aa86ab0fb904ce02c82ef05be0c8c19b832b0eaa2ca44a1406f844a0bbc10f86fd00dd00c6018806880df07e40f58059103601bc19183370266023c45f4133864607ac02c808f06560cdc11281b70fe2258c432408f8cb2164a037c2ef198a089201cc2ef011e06bc03780390eda040c40d813516ae088409982de8443237402c832306561d42099c225043e07ac1778b5700b227d41b088d3119e0af42094039811e01bc4b6822500b20bbc0ef80350062206c34381070216200c057823700d20b744e6853b0072121a037c1af12da089402c82ef026601bc11081df006a00c40ed881b11be03d40838803015e08dc03481eb05ba2734113843d07c60f9428e84cd0d4d089e113844111c1089e130881d115e22d444c8226835f089417781af130a200c115c33505cd0886110848100de235402c8133044a1e943b1822b043e0a4c45281f704b108ae037822109020bbc11b81eb11aa016409987630e9e0bbc13080f510362d5c21f422180de235402c813305de0f0462780f51006261411b874f0ec607ac130406f80b204cc1d588d505de120c0378c4f0f52200c4c2408f80b208941778583045608842b586b70b660eac01c838d090631ac04783c9084a0f0407a86b5070e1f7c3b182390ea91f7e11281b700b207543ef83230656236447185e5105e20ae32c860f1055238e47a8b2910bd236656f802311e91ad602c86b70756120c1e482ef08761df417043c185de04d21c3c2ef16b5023e1778c6b044a08ac40683c1070e0754047463f8cde2eda047c2ef0d52039c0478851085911066518824871b0bbc02c82250ad61adc2d980390442234c46b838d044a06dc02c82ef15be324c2f288db10461e840ea88590eda18fc08188dd197e0b7a1c6c2ef00b208942b586b70b6600e415e81030eda075446c4039875600e401a81db11b2120c1c688df0d6a0f24201844091b3235c65188228ad7089411080590ad62364471822500b223ac3b648d980b20bbc08182df16ae0c8c19588dd0ea32ca442c456b80b20894110822b05de2354474856b11b21d5405b8cbb03ba250c3a888cb0d56059c3c448cb866e0bbc1b0456b91d2235402c80a918d2232c112856b11d61d8a2b5c059044a0884177856a91d7075c05b48e980b20894471c1df016d237e24081369197089445588d511b21d3c0ef88ca91b308940eb88ca91ab040c070881a919702dc02c481b85de04b22c9c58d0c1e2bbc2b8c6410ae10af603c84850269089611287e284b309643aa4261873a164c32c8a24844b0af413082248dfb0b741ac4225844a0bbc09a80730efa1de2130c2ef020e0b74130468785de1ad44308130857b0bbc452859f045d089e11388b30d5e08e627d8534844f1a1c09386ae844b0164177822508f61ab424284810d5e089c1ac83230efa0cac039822f047207e416e8583025a1a1c31d86fd057a22ac3f488dc8dfb325445f42bd98fe0af438387f08c77239c594885a857b31fc37e4227857a0d543bc422580b20bbc113881b10060af445281070c76232c0fc8225025a121c074843e9037016411382ef06b21df419b807309d608e432780b6887f02a4634881a844f016435b83ab090601e417788d50542200c15e88a5020e18ec0f581f9044e04b446c88e711a610fc2c6860f0fce243425889f091b30164467c58d119d235624186b700f201641778359054608bc3be833705ba160c2d981eb03f2336446188cf90de237445f88ce9187230c47348cf966e1fc2461cad911c121be27d805e88271abc209481b81c21d8c3a781270ea9104e4fa8b5705be13ac0f5848111ba236c45588d30cc6104c577468791f622cc3f488e48c431bac47a459f80e610b63be835880b30bbc0ff868700b210b4117405980b210b603985b080b318842c183ed036e07fc177886f13ae0c8c19b881b03aa0164303842d0ca2167a442c8f305aa217a2cfc02f0c42160c1f682710b3e20ac43282d511f510b61388885005e10b4461882b8d2627743378c58903707fc17789d710de0cdc01782e50206)) (q (ReplayFast.packedGroup 6 0x11c09982b718f102de05b83ad0b060b0c13a834f0cba19bc4c6820b188219742a48a3516ba19bc3078b5917fe114c5db8133073e1c74436447d9406185a1a7c47d08ba0bac47e802f081a219416188a30f5609d4105858d0c9e23d42a48bc705a606fc32888dd16820f2c49a81a90c9a183433886f709a60d3c0f3447d8c9e0bac47e80310f9e239c206886505860b44169802f11461eac47a8549178e06fc32888dd0886193430682fd0d8e03e406a440d8c9e0bac19582e103d623f41388275081a11f4461848710de1882243c2eb065604f223ec2eb06560b840fe8c230fd911de1b28717070911a6239846888a713dc5f0428b8942114a0bfc28b02fd110614381f2887f21d433f81bd0c8a073416743fb8ca20fea209c60f0c7d0fee023864f11ae0f962cc847687c717ac31743d985522be21e5c51319dd0f165a08854878324d442a43ab9866048a1d0cc0f0df61494317438d8936062428e43878cc626bc2ed85ed059e297445385590db2134a1c0c5e10b32307433f43058b1a0c12013c381004e048a171c19709f1056e0ad811c84731994107c66709a504ce31882390c5d011e40988190ee6205c023820f05d61fcc171882d009204cc12c82e7051b12e45bd425995ea19ec2494133808e205c10782ed0f6600bc171882d0092113c09982eb0fe60a3409f82f710321dcc4df84b9095e1ab441785a7045226bc3318b9f04b2182c30984d30de60be4190c2c5059a22440fa8b1085f300bc16981b919ba154c57b42e3902e083c17587f30b4e0b8c5cf856c85c7205c10782eb0fe60a342d380470d5e2d0440c87730c9e20a45d5886d1122144a146c047041e205c227813305d61fcc14688291562168455f8a2705ae174c33d868b10590a3640b820f008e193c416804905d61fcc40c8773051a0b8c5138b0f08b233741fe82e78bae134a171c28d008e012440c8773097219ec168872f07420b142eb8854851b011c1078817005e0bb43d98ab70fa628ac40a888d05d614cc1958049089e04cc3f988190ee626fc25784b906be0a8414680af0b4e18c405880cd0c0e150c65384f3105e292c57486fa857b174c2fd42af8b562e1214dc6e10c5501160228a7480df110c24280a3123601ba110c485111e0d741b18337066a1df4066801f0a42151a107c221102e083c19b832b102a1df40588323105e19bc32b804710321dcc57782c30d2a1a4c5ac8b5d09ee181c6078447095a2c3c169893519ba20a420c87f28443205c107832b102a0884357829a8443205c1078337105e0cac40a866f0cae1df41918047089e0d8c066869509e604cc2a1420f8442011c10787d3156e20b440b88fd105e011c56a82e3104a03d41ae86df0d5d088640b820f06ba011c3e98817156e20b43578b370962209451e8311102a32ec27782f8841f205c02388190ee60abc40a81e90a5604e41ae8359054223143f9820f105a088402481010d5a20bc3318b6505c207ac5e28215170e16f40dc84d305c6215444880f50b85083e1578815102e0d6446287f3054215b41078c14855f205c515882d11fa20bc17b8047089e04cc15782bd05be03d4000835906ba09d42e4871e857b205c1ae81eb008e205c47e882f05ee1abc15e87f303fe16344378359104a13bc40142bd889e04fa157c81711fa20bc01886c90fe60a841ae86af055e0b7c0f58c150ad90abe02380f502161c7a14dca2b1059023e0ff8579011d089e1fe83f90779011e023882f102e00bc113882d12ce20a42cc85e115ae205412c82710fe62584144cab9083909862dd88ac84b3198c3b98c950c1e2d1c0c18ad304a318c43178281047302fc41342298cc600bc56b8ad2844f1944411421f87961b72023c823008e205c175821f102a08a447e882c843f061440b4047843e205c41188190ee61fcc11c88150ca220b40238b05112a1f4c094c31f01ee089a023c823102e194c4b088290fe6169c4db85e1187e011c31283fb02521ab211cc2390fe508a62248228847319444168c9d110e08a210fc817047220540c288230ca220b410f83f30ca604a63f98773105225842f081288473208c328882d193a19a44e48228843f087c114c6531051089e18f84ab044b2bd460884d28443205c2d3858d04e21fca10fc8170d5a07dc30383370b32194441685e10daa18c2106c1eb159a07fa0f3c56f0ae60a240f941df8e5e063c1628c2c83af0b3c6238c19058a0b1c1578868835f0d040d941339046014c416849f02661f4c26884e509ba06bc58241d386420b3a0d7cb0f0b7a20643b98a271682193c414893502c32e6c26941339046127c0ac8133147a0c4440a8a0b065614ac4128aa504a213a43d983e5129a09f2099c053105a127c13a88cd144d04a660b859d025210742b281bb148a19245e341298bc216a460b81bb187e2d0c3c08800821b083431840e9888613ec2da40e18d5a0d82047c2eb066a1df44018a4e80df02bc02283d9026a0e6c654406d8252042c26380310252023c177810b129e01bc3b280e50fb203a443880e108f612c4036886b015211c42798c5c81c300c409482ef0216253c0378c810ec901b603682ef14e901be09482ef02c200c4094808f01c221c406f87d905de281c0ff806f10d602a4500847b07ce1e4443d408f85de042c4a78031021a1d945038ad5094a07f40ff847d0152) (ReplayFast.packedGroup 6 0x21b401142178fd6084435786ab0fe21f6c3b585df042e005c3ea86010f5d177e2ef87d0842308443e880b70fae177e20687d48b170bb428e421184161fac3fe82bd0b15005e2c386590c1e2b6402f845303e2005c01182ad042217542f18797134e1b8a2c1c79d09ee0cb441e45098302142221fc0f9023906f621f85df037a160c3c5470185ae28ac0e086fd80562192372c1770dc91bae03187cc8dcf207c67082388b2f165c5ee41af8612321c0d745b58ece1ddc3bf80310edd092612485d0894b0dfc25241dd8a0216d2023c1dd008d0fee463804684af095c1fd40398072011a015c02b008d1b8644180468db32224023400f801e011a131c263008d1b3644d804682bf057c02346c99172011a2d7c5af008d07ee0fd8046813f027c02346bb908e011a22fc45f008d1ade4c980468d6b322c02346978e2a011a343c90b008d166e2cd80468cfb333c023443384ae10ca333c969008d0e4e1c980468ccb3414023464394b2011a31fc9c7008d08fe11f80468c771ca402346378f7a011a312c795008d188644e80468c33228402346178f82011a306c91d008d18164e780468c031e84023408d811a011a2ffca55008d17e612b8a328bef2a2c02345f3927e011a126c24d008d17c612b896a810b021402340838106011a136c26d008d09be137804684cb0994023426784ce011a159c2b3008d0ac615880468497092c02342498492011a2e4c5f9008d170e2fb804684d709ac02345bb84ae1812044c089008d091e1238046856f0adc02342bf84ae0afa13cc279008d09de13b80468117022c02345a98bfe011a2c9c601008d09ee13d804683b7076c02341d583aa011a0f0c1e1008d0ae615c804685770aec023444b8656112a2c1c5f1037a08e22b9c47b0a81159e1bf8854853f0a7c26644c7809a048a250c31d0c65121e2b38046848b091402344318d5612821ecc1c912b109ce1398046855701b440389550fed0a96419806d0ff10a6e35d87570be509a63358ba4847b09a443e4231945623ca117c1c916e104d602387c106bd035e09a80d7026d07de472864f11c102b615680ac8343194c46d40f391ae194447940b38e462302031c0e10ece1eec01787b90ca21f0c03182eb081a1edc05981a101e607dc3e7866f16b22d7429e87c906060c8c3be879d01620a6a0fbc7b900c61aac3f141a18f72018c1a780e10b1a02cc3dc8063081a1edc175802f0ece1eec3378b5916ba183c2098b29168e114c3e2832315aa27943b481a1047a2c1c26386350bd60aac58b41a1881a1edc3b3848712c61eba059c7b900c610343db82eb01c219443e1802f0ece1eec05981a116b22d743078b2908a60c8c0fb813d827a011a0fbc58d047a2c1c62284c683431f0c1a780b3881a1edc17580e1016623f43e740b381e619bc05940f385d616942cf87be816707fc0db82eb005e14f43e481cf008e0adc118822f0af201343df83771451018e5c9864f0f7219444d087c30f621f2448f832b03d2018c3e786ab03ee03cc30385730936007404980470c0217ea049c2a917a9018e3dc80e10ca2268448f81e902721f243e187b10f762dac37086cd0de2018c023821707b20aa458485e5086218c42b281bb0c260dfc0fa81a080c7247c3e4865113421f0c3d88bab01c226843d887bb0ece27f412b87b903d204e45b586e105ee2d0c33a82a500c6024c05880b30ee21eba031c6cd00c618ac6958a38854b13fc5ba82a509a61b0c448870103a5038607086af0f71038607087b4877f10ec24440e18f720efc3e783370b060bac07045838ca21f0c1df87cf0b261f1407984f3066e193c3e487b1048603d417481eb0daa30521dfc64f0f92166432882750f622b9c2d487bf077e1ebc4b18c5f05a61edc023864906562a2c2b0858316310efe346867509ba000434589ad06561b542e9863715be305421281eb077e151a2d4c64f0f92194458f87c28b3f023c36e45938a2203ca2c8cbfd027d160e26484d9003915be1be8a6b133d0a0e31b82830c5d080632c861883bb16cc0ee82a280bf1644307842b086210a4229858300be1a5c34881f10c82190c33588430ade1b441008bca8b071644307842b086210a427d84ff0e5a153c58b8bc10c2115ce2e783068ab3132c2ac4571890a15020ecc1d9008d15b645584af116515ae0ee804687d70f841f584e68ab3156426c8af28ab31d0c26e8b00898f2c1c317423d8a9e08f2070c6ad01c2131c35145538cb215c229ec41903fe215a1ddc5a51245080627e8200817b02f41dd407582160bb455e8a7500ea1df229dc6c50e1e0ca20bcc5e30baa169c32b842b00c20ef42ae8b130c5233f41568bf70d2e05e442e4533894633e43c0452f89662d22290c4731315147e196852f0c5507be2a881ef18dd14763ee804689f313cc212854289d3198c33e862f0d22127c29e44c78a2a200a250c2f1094112962a4837706fa06a205bc7eb016e1fbc2f086690a4619fa05bc0b70fd512861ae83630676200a05bc0b70fa9124e2bc823287af19443f240b785d6310402382b711fa09d43f8866f07ae0c0c05b849287af1664191877d01620f5a249cad90c1e2ffc5a381eb176e0e6c2798231193e1f9c65881d50eb902de327858304ea0d3c32e8b5d0cde0bac05b879f0fd6183c5948b59176e0c8c47089e515aa1d6420484878416))) (q (q (ReplayFast.packedGroup 6 0xa0a1ebc07708760214067429780e20c24186829707ae189404584db02dd0f5e265849d0a1e34842864071828a05240a586c902be1d9403883d68d6707540ed876487af02241eb80af0876033a356c08b04f51aae05786c904650a7e34f829f0d451a9e2688b0c867f039406f876482d71de41a380ae82b30cfc0a2819081e30564078415382b2054a0aac15902a903b60ac80ec804705ac011416f82de008a26ec4dd0045136e26d80228997132c0114085810a008a044c089004505960b2802281cb039401140eb81d6008a06fc0df0045038e07180228117022c01144e189c2008a272c4e50045052e0a5802282c7058c0114147828e008a0a2c145004505260a480228d1b1a3435946238d1a188a007c6a7001d1a7e34f800e8d471a8c00746a18d42003a352c6a5001d145628a800e8d3b1ab4007457d8afa003a28cc519001d0d0e1a1800e868b0d14007433b8676003a19cc339001d0d1e1a3800e86930d2400745178a2e003a2c0c581001d0cc6198800e866f0cdc00746618d3a003a1a0c341001d15de355800e83bb19b40ee451f8eb6147a14ec577053906a632381a8816b2cd405a405f8cba017a00ac5490029088e0ea8222870319841c0456f897215ba3b9c661117918b6666862c8b3b19645b045978cc2165a222c5a5145100ae177802a8127167404941ef8cba07ba145c4450515088617682208ee3198c349459f85d6167a2eec485111d007e242801e80f700c403d422b85da08aa26ac4d50bb91dae03686c108ba0e9a3b4c24b06150ffe1ff89468a1b1434007476396820b4c4fc899509a51d7605086c90106076c13d4757941222aa2e8c1db0075159612585d087f30fd41fc85648eab00bc33482c31319144601e804104311306288800e87ff2b5c1ff84c08ea3217c18782b6886310c400746858c02211211fc40d10be11f416180230ea20b4c3f181b70d0a0adc175823e8ea31024396c85f0e531034422471f9a5e0fee1fd80228e333394011417382e6008a0b6c16d0045134626880228ab3156401147178cc62eda267c4cf004516de51588528ae7081423541a78aa2069a08ac019022a16da285c50b0ae51c5618d870194f60b5a287c50f125d1bfe37f8b3a8dfb21dc677886a8db32dcc61c82ce8d0f282c420467189aa22da319ca030fed177624f88b71416132426c88d08b3718d445d859a8ab305642ac43cd8cc60f322cdc42b116513ae5f9880e89af24444024291852221ea246c6c903b609ca216c1b10ff1109e651887687af076c2cd43cd8bd22b8a1c0c39d14490ad64bb800e82330f34420407380e6035c08c428982fe060c09940e781ce008a11ec5e719bd083e18d8a3c839f067c61d812280b30adc549400f90fa073c02c800f1096204427587e2839f212c0078811039e21f4175834f0b3d073e32788f5116a003c408884b11461eac43e840d10ca0b0c1e5898880b301644a0887d1096003c3f18810830b121403c8c4f0bbd016645187ab11f608f40c288b50e5e304402c88f518560e044e48b9b06ea083a02cc8fb047a1cbc00788a30f56155432988dd0c660b4402c82d6830b21f447d800f039e23d4408884b0512059c0c2886485130bac2d9856b045f0adc644842c839f08f41978c2b10fa008c51581cf0df9080e26b8022805704dc098807310c100860528542801f003c011887d004223ec015800f10fa008447d820316e100ae0158865058608bc16940278c7632da010c023047a1c02007c84b051223ec15a8311063621f443286010656003c3e785f70c861d540108b710b4e228c3d581c9182e0b4c32482c5112215842b186c70ba621b42f18719091a332c20b8b4113e6066c01342b5856a316c47a4321884e18d215ac2b50513228c3d5812884070aa42f281c50b422b7c31881f58bca07145938bb10bba06ec10181f4816f013c0e48962804702dc01187ee816f0c8405b87fd0fa21fac2f0828884230a9c0fa402380460f5a05bc7d9064202dc3eb82110fb20c8405b87d70fd61f5413882eb194604f21c3c65706260b0c1c343218046194c3f241bd8e5e27440de42238db2088c34342f98cae2d62023c2b7008d08a615d8358804708a433887ef0fb2008c51587d704e21f52114c6710fde1c543f8866316ca008c3ed876b0fa2169c38787170f5e012438f84d30de609645cf822905f2184c190471f8bae182c11442f985f2134a38bc6710fde1f4451587d712221f6430087d48e2b19c43f780230fb61dac38a84af07ce04044cb8529137e0c743e883710fd6174c2d747158ce21fbc51587d70fb20cc401186ad0d4614543ea82710fa2244430b808c8e1f122c12982248ce3193c33887d500461f6413887d10b4e0bdc33a87db0ed61fac3fe8bab05a60b5c5cf88910bca0ec2338c7d90fae193c3f58b9d016e1f4232fc6711101008e01187d88bbf01bc0574523814201ba0d7c1970dc5008e01187ef0fb61dac25081af0046121c3f741e38d1a13aa0d7c0230fde06bc33187d10b2a1f6c3b580490c1e08a42eb8b6504b2134a0d7c5230fae08443f887d50a5607a42ef81b3035e043c0f1865e8bbf14ac176829516c5148e0118523122d085e323817e8047193c011421186561f52011c7eb0a92161c32c87db0ed6084435586af0fe2183c22982170fae02dc33787d10596017c0f780671226) (ReplayFast.packedGroup 6 0x1b5a016c35510ee0d7c13684cf09c2185c36b81450ed1008e04281730046052c0a484e70c0a00b412383ea86ab21dc09b800d11e6235c44b879f0202121c40543178676185a118c2b712a104de17f81370462235c101864304db0c5c135c0e301d61d6209bc23111ae080c00688f304d621dc34e86630646057c42f82c306262114136877c81b7080c24080e70f1a0c3409b813102da0f0c06d8a150a7d057e0af8760846321dc135800d11e6014c118808d10be185c1aa8343828a099218bc16d02e605243e8430f9456217a186c2030902039c1cc426b84d60bfe42f8231801a08c2136c2ff0f2d09ae43b826b11ae080c0af876104d9057e042879702e6052c0a480eb02be1d62135c8770d760034479826b04db0d7c15d82b306b509ae1a8808c82a31a8c079c35f0a2a185a072c4dd12821a2c24285410a8e145431e843b0b7602bc1a18ce2801b21dc00686af01ca03cc18d8c5102a103ce00685770f3e1abc44b80f301ca0094188885f0e52003435780e501e6066c2bb880b16620544133c27d005e12c45068a27137a1d6c38640f38f92039434287d481cb211407280f3081a102442f40f3801a1abc42280e501e61f2444b879f101629ec2d38bd10386054411fc2d3144e19f416282c7095a2f6a079c03105da202c2d389db079e344c42f40e582a20034357857701ca03cc42f82f9005e2d741618675112e1e7c1698255047e202a12bc359011f0c8c594808e847f08fc4224255889e046c58a81c70372111c4898b2d161d03ce42281e90a5617cc170814502921e2c125835b0c2e1d6436b808509ca062401a817281cb211400686af0aee19d43e480310c02202c42f85a701e61f24018880b05f200bc5ae82ed112e1e7c5a080b308be039406f87590c3e18ec20988e081670c8c3be80b10166072a0c4c5930d5905060a5879702de1d84136830a801b1264006407786621c6201dc4c9056e09d404f814116360c3421d8077084d004600882550919003601d87010019054632888d68077202c44b879f0b4e003412b8a7b00760b4c32582c5058e19f43a082a91626070c5ec873480770034187885f0f920c5c422400d9016003433a85c90b261b5c32881890236211413386890276235c08d81e90a5617cc0a782e102a209ac1368247015e03b44f9894b0eb222bc1b8806b0075099e00685c90b261b5c32886750992099a03fc4d100fd0c9e264850a84cf046c09d824f8a560cac133835e83131f5c3e440c18a32126c30b8797010f11b41af407f8d6e052c3cb835a80530cc4351400d8ca200a446b8ba10bf628f40068a7b0fad00360068751152500a646b87c9031216f444b879f010e2e8451381b7161e1164127802904f60adc30b880b02ea169c1938cdd162a111c21483fd050500a651384590052225c3cf807f0932202c2d383270372030421483fd11820dcc14181970e2112663f18844849f10243968a7a810f021c107c4dd0d15021e34588d70312127c10784990622217c1f7824f010e0aec55d86668933127c51e88d6841f083c46b41898312235c24c86d709be1a2a0c4c4990dae07e43ec84170962062442f8299862228f20c4c4b106621a843518309060e062414c8a3d015e0c6c15d835e8fb3105c0fc88970f3e12c43ec87c9144e0094188884510be1034405827d08aa06e40e387db947e2da23ecc1f9096228f418d87d78b16211224cc84505ca1a2c24c81e90fab280c42f47d38a1a11720bdc4e1011605ca05ac0b502f604723e8c0890eb11ba62c6860f11750d6e3748145015d04861ad8120868b0d143e747b386861eca3e7c14506111f1604280ae887f10fc42a47c186c2200c28a86a288f70cdc350410988f6145408447ab89821a8a21bc0610889100e0308af0805b020c2058403005a09ea0d5c08505760cdc2fb878b03d205240a587890e8608a44598263138603ac0d5817284c707842d48262845301ac21b80ce83eb0cdc17682290b61024e19b85b105da08a42d28031101e07d404946b1966e236a29cc3370d3a0d82061c2ed0d6214743d5853901861e243dfc08901ca05ca061c2ed01be04b40b980c30b611eae0988c810f550856018880f05da169415481c1042a07ac4ed8cbb10c51ebe3d788488f7b0cc41ac47b3848a0c1a3d7c87b083f00c417587cd140609f420f8862851f0044606828f12f116962d288b30b4e203c2c6887b0b3e21223d5c0df0f111ea60a483088f4300c442446dd810a02243b086430f120524374469782921e222ffc6b7015d173e52d8172843f0bac195821e87331e341cc817281a303443fc4469898211a2236c33b067202ba22ec3370d45109e13680ce85cb134434542e1829607a20fcc4e50d150796177846d03f2079409282e483cb0794213886a83cb11b40fc820b054a117417781e5075a0e9c17085ff0dba129c0da8c710b9e188a170c46d03f20bbc1708341109a059c686442783ca194c21382348bff082c3f482a4824b041c0928696861b0c3424d8543018e17fc24687ca8f2f02140b7467d93360b4a132c16f04ca0c2a068c2d710ce1dfc0e4887701a221ec3878a1c87df092c1f7867d060e061c0a9479581c603ac3b2479186821a823c6c0e70406116a3c5c24702be052c1864781828a0c2a3bcc1490ec91a9e27286a68c4b181c352450f82920f8227ac4f50a4a)) (q (ReplayFast.packedGroup 6 0x5ae008800d0bc21664215862f0c0e1e4441941558a5200320a9c87b10ce1dfc4268cc3018f031c16a406f80de1fe20a8c593093501be0378651001a00443bf886710e204ae2d081c9022f289c5a184ad0ec503961a0871881bb15f42b240cd8f1604dc19f86a70059031e45386e68127039c24185a304d501be006842d10f6219c3bf848c804327d40b583470089007e216887b00330c7c628401180de004400c869d17a611b41164019802201bc116806f0d3a024c198846d00220d8c06680c500320cdc03782bb0256003200cc4dd02e600840b74011830e024c037801905e21a740068651003e13043d58331067611b419c80e50d16150c2e480c700220374076c797168a05ca072c69d003e1eac19880dd09b9007e34e801f04310376501804e803f1a7432882f105d60cc419d846d022e03940768151003e0bc434e8651066211b407280ed05d60cec08b84c902aa13542e4875d01ba088c3d2415188da0cec198869d0a1a19840aa81510dc21a2a0a8c68901ba1d7426a82490f49039626e80a5003f15041df8542803301bc00c82ed012601bc34e83370fa611ec3d5845d0a2a007c0728715003d039626e820f06be172c14985bb022a103c2fc817302de0c1c50b401f80de0cdc0a8401985e6007c037869d0d46143428a806f003e024c0a8869d001a1a8432887f505fe20fc0e480190bca27fc072883880330c241838153003217e20a8c06f0d3a054200fc2f3003e01bc19882ff8be21b62095c04f062a1b6200fc06f0236024c34e865108da0cc4006812b009e0bfc00f8395107e20e4188835485ff1944260850d107e1b845d08686825f1664006412b89ba04aa049c06f0d3a024c3f1812e845b1a741ae412f825e2122079c22d10061454079422d8d3a0d7a10cc2b706bd04be097809300de086400641c58d3a0d8415081c48433166434e835f05420adc0e2c8030a2a1a9430388ba825f04bc0378331038a0032097c00d0d3201bc34e8093067611b40978bd3100600342cc85e10432109431786070d3d08660428543019e136c116827b04e617343014073890201ca097c06f0662003409781c58632013a097c00d00de11b41988699014a080c32a40a5810a1e5c052817281e71a74351407385e201ca049c06f0d3a04bc049845d1091024e0798093025e203c006889f09e6130447285a1038a0aa42f281c308061074323842681e701bc34e821908ba01bc34e8219066e03ca10cc849025f003434c812f00de003410c85e10b321a741f24219801a01bc2f0833115ae1fda097c00d0b4201bc34e85e1025e0cdc1f2412f812600342d0811b00de07240ca844905e632cc097815f10b1024e037800d05fe086407088491946024a10cc2ff04320d2e48887b0843301bc34e834b04321fd21a5c91105ff01bc34e839505fe03841a58848872b1a743fa87b106970bb41a542ff80de1a7400682ff0f6a0cdc1af85a10d3a0a8430b85150d4a178459142ff801a0654037800d0d3a0e541ae835f05da185c0978515107e1784029857105fd0e56198833710622f3c1ca44b993b6218a24ec57d0d4110a621d883a825702140b9879701be04ac50a854087cb0d7c15086170c62145431243c38d3a0866176833706b908460308b13042208621a5c539062f185c28a845c825f01bc34e812f05e6027c18b8362825f080c037869d0902039c186878d0a8e05b41e1812e868b1a74198809e830b1a74198815080db01b41778184847316642f0872f13223064341867f173612e411c406f80de061e1f2800c82d70d24277406f868a21ec328834510f62504006842910e201bc0b5847d09c620ca0b5c941005e166426e868b0ba61b2c2e48cef157e143424e829f10d606dc34f86a30296061c2bc85810c0e1b240578233041a0d2a037c02f001a10a41058833054a110c22b837710d6121403c8c4f05de01bc0b54345868a137e197800c891b0c7c246434589be00342f08ad7109a20cc3c582030be60d041a28309015e0524042876501d605ca285c78b03b61ea43b244e38f2217cc09b8341099a1bfc35183090982321a270c65b0549137e00685990bc221c4433877f196626fc2b78537037e07442ad8451097e2eec43c44bf805e0b3433c864c885310a43fc448d891a314c0df81d109562eec3978854893717245a5448d897e17b43414429801a10a4246887b0aae250424cc1c909c51236433877f025110a621487f881c303843e64429801a1684214894109ba1a2c22fc5d3173d10a61f5887a884f196c2d08adf03760a721f5c00d0733178439b4355839216841bb8c4685ff33bc41c426b8f660d14057412f8a8204bc26089b2805b05cc3d983450f89003600688f3005a2b7400688f3005a0c7c1aa8663108a09ac43b82ff13060dce195823086ab09ac422830f10ed09b6083861684d7202c00688f3005a225c3cf8128805b0034479826b108a00b41368877066e0bac204885f06a332e4611835a861f1a7419b82eb0f8109b6016800d11e62444405426b828600b20afc69d06620d7209bc3410bed00b6016826b026e00340f1402d801a23cc187826b06aa21dc00688f30d7600b40af876106a2127c26784e10dae0214125870904ed00b643b835f005a185c123878084d70034479830f06aa21dc198864304d621dc1aa817b0662190c13684cf0bee) (ReplayFast.packedGroup 6 0x62c1b98777049a07ec141817302da02140a285fe85070034008866313920c7c139c0e301d61dd2126c00d0022195c2cc85e10cc6061c2a4860f192a0a245a3418b8022198c00689c9063e11242f08a65093e061c4298273049a11cc41882eb046207fc0c58333066a1df41c8808501c605ca126c0110cc600344e485e114ca127c224885304e60c7c0c3883101970bac11881ff0efa021431f80a502e614fc07180cb049a250a139c0110cc619d40068a1b0a4233a2125c00d0efe219c246830c844712340064201830e0044335866f0f3107e6272828a83572c84006893513f2074442a416b85e205aa0beca7f094d05ee328880e823304643fa413d821e1d3a063c0f50dbe288a04fc0d3023901be3d3889f004a1f32034c8670efe00943dc404d83d608aa016c3370279009e35f86ce8023013404f802d001a01340c3806f00220e6408d8069066e031c01381e8818f112411887f680d3051c3de82b70fe90046026800d0b3217845cf8011009a003403781870a52112403482eb0fee20143c581e901ca04dc0a48b4b018e1d4a034c00d009a00b4037818702fa06dc08d867505e60adc0a3878b02f6021413d82730496180c205840502de01a4287417d8bc22b020bdc187001a01341358147889220c2092c76f05d61dda063c0eb02f500b6006804d07320134008800d096e00b204fc011012712dc006402d809a061c0378011001a027c01680930f620adc3de84490f6d024e2f08449024a031c3fb833101260d643ff82a107750496402812510b1031e30c80e702d611b40bd843d010a2142016c011009a01bc0c3809f001a04bc01687c30f761d9c0a380c70f6e0cc400ec17b06120c1c0a5824b0039031e18980c6828f28ac2fe402d809a061c037800d05e22014073817b106e2b5c3fb83310f16051c1ab802d093e133c5fd8b4b0c42092c3a980890cc9051e198835f057609aa04fc00d009a14a4008404d830e01bc008800d009a113c32887a702fa027c2d081c9028e1f3405b8601109106362bc82a282fb00340268651030e01bc04f81c91092044c169416181161042089c2c310c606ac135409f809a19440c3811300dd0136008800d009a027c46d812b002201bc407841f109104ae0e48c34824b0cc430c409f809a004400681250256168404f87c30f2607240a3c19b026b305c5cf82d3166227cc32482c518e5027e0268125013d04ae0378577013e20143f1883e813f004403785770962027c031845d09e634fa04fc0110962061c0378577001a027c1988299009d0496026800d050601bc0c385770b1600440e48c35107d01360c3806f0022003402687a7113e236c0958113901e2124060c337046101de1618891076101360c3806f001a15dc026820b022601dc09282f3066e117424e80c109321ccc2c981f8818315dc26880c0824b15dc1b182bb02f901de006804d0b42082c0378577030e152432c807703922b7c2e981f905ca1ccc3a5883f066e1174174818d0269044e026806f0aee061c2c5883f00ef00340378577093101360378577030e00440068283009a04bc03b87f5066e117424e811309a213945a541138aee1a2c060815080ef15dc3f1883f0aee1f8c03b849f09a213944e08777165e2c3c51385bd126a2d040b040778aee00bc34585d30b2617244c887b50eee2cbc67781cf00ee2afc49a883910622dcc0e881bf02262104221829d1416197c27a404d80220a0c0378577030e00342a48587024a1fec3b788050f62051c0e881bf16820ea439387f50b12157c19b847b08ba1ffc1b882230c0e13cc0918531040201345534125869e049441f428b89a21cca092c34f0b0e19642a48a350aee20d40d28147126a2d040df87270b1206a422a849f1742172409286e0850701bc2bb81870862162c3fa412581820a7a089c51702260492124c805006220fa0bec46d02f908b619882eb06a1088e0cb835f05420c120d6c4b1161e0f120bec57706b905ae07386a880df061c0374147857a2b7a092c5170c3503560a3816c80df05ac0378556819b03d437f406f801a00440b5806f01aa033202ec59906ee10ac1458445076e01741d18afb0e3a21b414140d590ce035406ec4b1166e09f44a58a27161e28fc1bf81bf02ad0356105877f10ce20cc49a8b41005e166406e8549034a049442682c3122e0b4c1e581bf0352115432f864d0fc21b4442a82fd0dee1c6c06a81e701f20e7a092c78b0682039409b812481bb1dfc4338833126a2d04017859901ba213416182d3178e144c1e581bf039e21ac30e88730886282c14e865f0a4a13f4141817c81bb1e2c1a080e501ba049613583090d96088c58640cd802200340b5806f04161ee441982a508862cdc621886b00f208d40668125109906961bf81d112b10496092800d041613842cc854905861934339865f10ce1dfc0d281ac824b0bbc19f8125129d06b65e3872f059e06fc5cd885510da12b411641a5858600345e3820b09c21524326865f05de219c3bf82fb05fa0a4c12481a5037e06b44a981eb06e231dc3b280890ba10a4e17780d501ea04b2124c673078108d617781ff18ee1acc11a422d86fa2ea206ec5c901b9020633d86770101088e0a4875d07c105ae0088545001a166443d806f005e2b740a9816b10d620cc1a081370f2217cc285860704d6133410682b90925)))) (q (q (q (ReplayFast.packedGroup 6 0xa0a036c01100da006c0c3800d0bc2299424f808f011a112415d86170fee05143b08264811f01b40c3848680db006c0c3802b00da203c26e841502a205040bb800080db0044006818700da09d411883730f4e227c431808f05860f2c459406d830e04e400d818701c201b4065c84909ba212420a81410dc101b6008800d0b32006c32b8187106a20c43378b5910921abc10782190ba60c8c134869500da2ea41bf8abf08aa2dbc41080b480db006c006848f0e560df429b401b801a032c00d802b032a236c05b818700da07242d082d3107e192419585610bee174c33884148197006c01580cb11b6222c3c98222819701b4015801b100a02fe13a883e80770044647800c803702fc00d80e1001a00ec5a78b3501b500ee0c5806d00360414070800d002216640c98b35161e11545a789bd156a27b4323803b04ea18cc5138b9b028e14ac06584d28077061c036803b0fea132426c8a2708fa0adc59781b70ccd062e082818b032701b40c3880f08fa06361b988488317127c03681870d5e105401d8275049e18ca01dc18700da10542e485930d5e006c3fa8b2f007611f2082c01b01c200345a781051992192c59a83ca820b01b40c387ff08fa0dcc41c4067957a09b41ac401b817e00340c585a10022019c00d806d030e072405b8a0b163a0b4c30087770d0e192416282c7109220d441c85610d8e1abc2e98721064e105c1cf8b2f17fe04141f74067831612ec254800d0b4201b40c381c9016e0b4c30087770c920b14163883500ce15842ea8854831702fc0c3806d02ef04e40adc03105da203c357851c8273062c3fa4089856e0632036c089027200e6008800d00561fe443388710cae061c41982a505de310c4a2886b06fe01e403682b103fa00e411b81b70af20b4c0868ad882730224008802b0efe219c438800d0b42072458e886b090a20cc1698649058a0b1c033856112261b1c43687210952282c439839f02162ffc2c240bf802211840064089802200ac3bf886710e2195c00681870f721664501884d01b61fe40a386fd157e14dc0e881bf0ab60df441985f3017e07fc0b584a908a2022409c815b059a125423c864d10e619ac21f416b8efe219c5878a0b156a215443985bd0c4615fa0adc0110056003443888670efe1ee406d8599028e2afc0e881bf017e1bf429b837d0ab6195c254845102720b340ad864d01ea19ac42a858501f221ca09cc00d005621c41be80110b321dfc4338657030e0b44397889110aa1cc43058269076a04ca05fc00d005621c400888670efe1ee406d8599028e2afc0e881bf0a6e1bf43078ad9027212943178631021a11e422a80bf04fe0b44439874702b5051e2f185d50a26192c16282c708aa115c25485668273003400880db0b32183c56c8bff034a0e6c08682d105a6144c0df85370c5e12941b88425092a131c1e4410d8c8a0b141638aef050e063a06dc59917562e7c0e48c170bc617542898a27058a12a442a40898cae064c028cae916ee09a442a404b8efe219c6078ad30c620a9c421402b80a23434028818700961204015820301ce022406d82ed143d00ae025802b001a061c0ca80b70c02287a075c75f0ee9038e00685a10022183c56f810d15b1012e025805187d600aa025c0e1001a00ac0e481870096014432881d501b305744314051875a00340158011182e07242d08657089e258c32882d30f4e191432482c5083a158c2f18a4500a2276415386290d261a440c1883c8097003401581c901c2012c32888b30f4e2c4c03082a7055a048c372811e8097003401581c90c72305c16981990c920b1402586511165012e0e485a11626277c4f7837b054e1d1c0bb8156805700ac3fc802b009612040c38651101e0034224832f0fee080c07380898f160222025c04b08fe00ac0c38651101e0034224832f0fee080c06c878b03d202240a480eb0ea5036601587f4809700ac00881870ca2203c00685e10cc61dbc4e48a65093e1af4189824d0fee012c23987f5065609142fb862304c1032e11d82408097061c2e780eb01c61e2c3a9402b81b2012c00681390bc219d400880cb0056330c4d7402b819601e423f8187028e0bbc0f2860d18d600ac3b281db0071051e065800d0272061c197829682733434065c16b09be0a2a025c00d0272032c06c847f030e219c3bf844904460934426820300960a5a09ccd0d019704e40fd8147001a178406c847f030e00444d7844914ca0c7c3bd849f049a032a0a3c1fb001a051c09c41fb830e0dcc00681390bc2004406c847f135e299418f849f0eee09340fd8273011305cc22d816d011205241b641398022061c15b80d90ca204e450f886305d6095a06cc0d90526092c686429381b20034186828b0bc224f4008428b8062061c0c5c2b715261abc42440d98316343409c80d883ab080c32881d50f1606d20eac6dd02e506d607180eb0f1104e60c38373143d036623e8203143e00440c382eb04ea08c443183230efa19bc1618aef010a1e5c0ff81730272036431f83010f1208ec0ea81b48317003400885e10cc619d40c389c914ca127c18f818b0efe330c126828983f61e54141c17302da02243bc4245848a0b6419e8c870615012e0ff867500221a3400685990cae178427486070096129c2a0846709e633cc37f418b8022198c00689c9063e1784532849f030e) (ReplayFast.packedGroup 6 0xf201dc00d073200ea027c00300aa2e9a01dc03b001a00442a486570b0e28d41264015801a004400585490cae161c51a83870cc6128c259804f0cfe2b7c00a81bf097e1084028879b14960cb430a853a809f002c25984a3007200342ed80810cf6134c45381d6807700f401d804d0edd00ee01d800d0022002c00e83870cc6195c01e84a3009a04bc03889af009e152c2b081bf03a212fc210805114960cb441e819f075501460058011007213ec293809f0da5013e008800b001a12cc25183870cc6195c36184d30e16013c525832d15d20ca2027c71d0022002c0068071135e13ec2928527009e0e8c3ff83b7157e04742ad84bf01a62e6a027c00b002213cc27d8475100d0136008800b030e017201ec8490022198c00e800b0cae00343bb85990bc200ec299852f0842073c1d0401d830e00e40058011001a00f400e806305da1804018865110b220143c98d07005e07243378b5d16b201345a1835906460ccc3be833516561a5405888d3162e1c8c02283af0ead007601e804f00a2007202ec2eb03c6147200ec7cd030e00742fe80598f46245a00ec0110ece061c00683870f6e0cac00e4051830e002c0218010809f00f40c38039001600443e1804383c6162a01ec03d0ca200e441f403d8f6a00440c3803d00161fd40f18058807b00342d08043007a01046934043801a00440c38039107e1ed442480e70bc229941c3849f106205b43df814901d500e6005800d009e00e42588a0d129609f4513837f147e208201cc00d0022195c0058599009e061c2278039011201fc3c780430ff224d43bf8b41020a073c55f86fd0a6e03640df81d10ab6213402885f3181e1bec3178133041a18c42928c4b02d5010e03f8089009e004432b800d001602ac01f8043012e1dbc28d86df17fe187402e87868157013c0088657001a002c2cc8b41019612c40cd8a0d129602ac4de84b50c960dfc3ad80d9181e1a4c41e828705020a1459f8631035a15742a640d98022195c006800b0b322d745ac8b410112061c4138b3f0dc5032e065800b001a16640088b4100fe022402786570072061c0828935039e2afc29b81b7037e07442ad80d900a2303c06d8b590265014600680110cae002c49a8b41009e065c02840db801a002c0c380110cae16640448cef10a61fdc5a0807f0df6303c27d81330c62216c625861c81b30cac20685f70f9e0b8430b81891695032e0c3807f011200e40058011017f078c40780b585d6147203fc833169e1ddc03f40b384f60214015407f809e003400580dd030e0224006804f00161fd415b80110cae166449a80b5168200e408281cf157e14dc0db855b00fe20c43378b5916ba0b2c0ce407f8312199c03f8b2e80b71bc4315805b055a084a044c0b3017d013e0088657001a002c2cc8089096202ac4e08b0f16822cdc49a8455137a191c3ad80b3019616d4607819d0d262d640bf804f01b20a943dc40d9855609c43d840cb801a166404480b30016004432b84b1137a1d6c22c837108aa191c49a8b3713ee2d0405589c1161e1ddc607819d0d2605fc3da8119107102ce006812b001502260448011001a002c0c380bf01661fe43dc82a518861b7c43580f500f2032c42684130469032e177860d067e04b2059c08900721bac0c38089002202fc2da8657001a002c17680310c021fec3fb8b4116b22d7405983590576185c11581eb15b216c205fc00d0392057405f40899066004432b800d001616640658777030e036441a8b4101b606dc0df87b50fea18641918b2904d2022452981aa81b7057406cc0cb0eee061c05a80d9036e20c43fa82b70cce062459784d102961ed430c87970ec10366006800b0b322d0449a8b4f0072061c5a189f909a61b141bf88910e0a074a065c00d001616640e487770c72045a05fc00b001a166431c8b41168600e40c389f906fa1b141ef82d6816b00e442440778162072a026c187001a0a8430b804d182900e60aa800a80571adc1ad401b8686185a005c02b007221c40c3800b00362164300883e80370034015803911161e4c008801b070e236a00dc00b005600e443881870d5e162c41f400b801a01dc2d0820b003600ac01c887111161e4c00881870f8602d405f88db1792299407181bb0392305c61f841d075e19245e3800b148a1bd410840bf8d5e137420a86bb049e0bca05ac077003600ac01c8011016a236c09f849f115102d626e813e80ef00e4015880500ee061c4388373107d023e0a4876c80ef00ac01c880500ee236c006844910b101de0158039017e21c201cc0b5007101c62f0800c8073006c0388077007221ec26e8187011e21345ce800c80e300e41f5807700721ee4433801b00e101de03b80b5801a0e6401c40778036003401c8187039218e403880e100ee18040654077803600e400681c90c7201c4070818700ee1abc2c58b7305a501de01c800d03920362038c00d039216840c38bab05a60b5c59a807680db195c03280b48073004401c806d0efe00342cc85e104722994659869b0ab6114425f403980da01c401c80e080e301b44198187003621ec26e87f90efe219c06d884d0be6041437e80710f2e040c1844105801a061c289864b08ae0dfc2ae807705ad036e008806d001a166400d886700ca1dfc32b82c316b22dbc5e382d30a2602d40df853716d22eba047c78b067e)) (q (ReplayFast.packedGroup 6 0x34bc0ddc4b10f9a203c51381c704cd06d656e88da82bb002c078859f05c206540ae81b180fe195c3d3889f0f9a203c43182c30cde03a45ae88e505a609542dc832514fd057600580f105c2065403f866315c6174c2578a27036e05744cb419590b232f448b40f18072065206bc0d701e1041609d86dd00360414097827a835b002c0d04195832a21240058ab7107d06ae06c866b069906960058ab70343222c3c981291009067e53285d302a1067626584db0ab2014c39940a58d3a1504043c69d0a2a029430b8086832b20cc0058195107e21243bb8835094106560c988490283014c515808d1062006e15d87610035016e01e805b02821cca0c9c00b107d036e00580db10e1062618e85e90312062e0b3884f0ef612820c4c90910b10516204886281b70a44019c00b011a1b240a2816f006609bc06d41878286212204cc4c1013105ee34e82b704320f5c23641798286121a0bbc4790bdd050626581408127024c273416d857202320b5c1c11869045e01c800b02d620fc3bb8835109204043fa40df804e00ea06ac00b0f26222c42c8cbd0cd2045a007c00b0f7e003c06f8a2b0eda1e2c42c400f801605b40b9838d01160214236800f0afa160439980d5015d05ae005883f0eee212424384af1382128200fc00b10e221ec433877f003e198c2508ae30ba6036c1b8899682bb0dc401d415591161e4c08c41518016038c15b815101b5054e24f8053128e2162059c0e3056e02ca0a8c03304f5051e69787cd1606203a09cc4b9101d04d618e89110bd20042097c03d00b61d0a096c36506ce048443f412b98da22ca068cc7b01a104862d583b882330c7461281bc822f14bc1124105829605ba002c28f0009040e1318004800f001c11f40f38ed60012075c1e10009038e2b58004808f011c00240dd800e07da06dc5af00090366003829a81a7076400240cb8342001205fc53d000902de00384768163106400240ab87da001204fc6cd0009025e20d80048127101c00240898af60012040c6c1000901fe276800480ef0fdc00240718b5a0012037c6b5000901a64d5800480c70e4c002405d8b8e001202dc5c3000901561c78004809f001c1c1404d800e0e1201ec5a9000900ee2b480048073193c002402787120012012c38b000900762d98004802f1a743e94015855222cc2cd806115fe181c458821a802319fc33487f6801b0cc4079400b8ca60012003c555000b001c01c888b0022002c0028d2f0ca2227a003c0050072061c006801d000e21c441f80170491001e0038014802f180405b4007803a005c018800d000a061c30080b7000e05ea00ec00d000a00e40058011003a21c43c987c303362b7401288db0622216441f840d100a341c01d401d800a002c0088017003a19440058011001a001401c8d2f0f4e1f340cd8027101e168401dc1c90269009e0028011001634bc037831110c6087c006401d80d2194463d40178ca2002c0028add1091005668680078016024c002c00510ce00e400288710ca2001c008800510f6198c00581b1002e005464c82a4802b00443dc801514c9005e002800b085a001c008887b001a00e4438818714ca054c24f8288800f0f1c002c039000e222c328800706ca003444f8005002e0f643fd4017800e061c00b837300131d544274005800e005c00683db07a60dac1b28009000a1e0c1b48011195e213c13887fb0b4207243774017906a001e00e803900160044006803b0f26001c00b8027001a001c2d0803c804f00e401d8027009a003400385a1003a1e4c08d81870016004402a817910b222ac19585f305c214ac2fb835b0c6e07e400d8085045203b2003c03900761e4c00580110cae00340268027030e20142cc840d10b22d7417c804f0a922b643078413195e114c099886d0de6113400381f2809f009c008803900760134402840d10b2195c00582f916ba1e4c02d804d007600e440281ff004e004420688590cae003400e800b0b320be45ae818705d61e4c02e88270e4a0f54027405b801a178c027c04f0605015600685d50bc6004432b800b05f22d74337805b0da233e4248805480bb02c40cf8c3b0efa0482027c00b0022195c191877d0f3a01da01ec1c90079013601c803b107d00f655f800c80771944013c01d00160044006803b0f4e00f400b800b001a00f42d0801d007600440e4804f06de1e9c32b804d004e19b427b845305c60cb4296858300aa191c3138560809b00342d0803911b6002c00883f90a5a2ee427988e508ea22cc03083750779009e005800d007a168400e803b030e00e446d80110392013c1b78c170f4e195c031875b00ba16f42a583e90ac2174c2df8693176e0c8c0268863195e0c940134063801a1914100891880bb1b44005800d0b4200441b787a70072236c32b875b0a3e1b8c27984fb17622394349847505022c4c459404f807600f4008800b003a1e9c027866d09ee2d1c02e404f801a004400581c90b420ebc60b8039098a1cec39f854b0cd61b6c2b085bf0f362edc27f8527009e24e202ec00d0022002c00e803b030e00e446d803d0b42127c3d386570cda13dc3ce8491065a0c8c02a886308be013202ac00d182e002c0088b5d05860b245e380518d72016a026c6dd02e6006c0da824704ed00f6008800b0076061c05f803c8077003401c803b009a0e64402404d809a) (ReplayFast.packedGroup 6 0x5f200fc143001618040198892802b000407882ed0062046c005801511b6203c063897f10c6276c0214015800203c4018800b0cc6005418e8a7109ad005602180f0801f000407882ed0062005419b800f101e07d42d285c4801f01fc04b833705da00c4005800f0d3a14e42c5849d057e0674214400f85da00840078a670065003e018800b09ae18040a9800e802b01fc00080f105da002c32b801511b616c405180a1008a23942ef800b11b613ec12180e901ea19bc5e14015800203c400a801f028600ce046802f857616c200fc00b0112224a00ac00101e2005425781e30b160c7452e401580fe03c403a80f10016234c38b86070846274c1cd832308ca03d455e400180160004438887b156e002c000801f01e20054435802f05ea1fe43dc829113be04fc07a82b4805f002c43d878f0f72002c4388b350942036c4964015800221ec00f80f100fe0054017800b10e221ec3fc8911012e0a44046813f0582031409b80ed01ca004e0318012805f002c03f8097005e21c40ff808101320e6c439851b14d21e3c25080f501c60ba41a486aa802b0004005887110f603c421681ff00e22902000c01f01e200cc3e68001002a0174459880f13e6280c43180179586061200ac00b11b6167c4078a0310c62b0c0c2819b096230d413e8a0d166206e43ed400180661f34078801f066e000400b869d061e127440785a50ab21d0c00a88b318da021a00ac02f0016236c03f8027086a025c04a854311ca13cc28a8bef015e0e6c0a68439082207ac1e7812e80031f34000805d101e002c4598061023e2eb42d5801511b6044c16981b7038e06e40828b691521000600588db0f9a227c3d383ad0b3e203c2d28001000f070c0e08006800301fc00588db0b3e203c19b811305a606dc01a8001093e024c505849711ca186c03882db0c75025e2c08572806b0b84069403381e200cc01a805d034900ce078801f066e002c019805d012e1a7424e819d010e02dc26b40878d3a03c40c2808708b9025e005809714ce055204bc00b0f1e017404b84af128e01ea04bc00b00ba20140478cbd184a0352047c2e1026e09ac0f487330576040c0a480ef004500ce078801f066e002c2cf8033011e005c34e849d00a6025c05bc05300161f1c16189b10d3a0cdc3c886a30a561eac28a81150bf1025e34e8185010e150c21a813f1695023e2cf800b095e1e3c4a3807b023213c43b7407b87f6072a019c59f0016201426b8033009701ec06440338016224c170808e803f002c019801f10e226d443d401f8066007c00580f10096017404b88db0f4e227c07088b3101e16ac0308a0310c60cac0cc89ef175a047c07a82e903d60abc10d81c703720a9c5b484950f09025e4da805d0359012e019801f01e200d402580519406218a025c32b05ee002c46d80e10b3e203c44f87a700fe195c56181990bee169402581eb040a188c2dc842311ca0e6c22181dd128a24ec53480f90a061d041b88c0f00a2191433582d319ba134a028c69315a620f42e982a7171e00ea025c07f00e211ac1228622806b167c0d24033803e002c078803510e221ec14887b910ce1dfc2508a2b109a012c43580330ff20bd42d5806113be023407a82a107a1012e078800b10e21ee432b8a2b0092198c3bf886700a21fe417a85a716ca02ec04b8ae9009602c612c82e6812f195c02487711496184c200818100d90146078800b10e2195c0ff80b1010201c4303839b10e61dc45348323019900d600f800b01e2014401a809711b6038443188b305860174407806105a6071c0dc8bad023e2da461b8454812f002c04b817902b9025e3318657001632f452e849f027e02fc402403580160cac13882e10036025c0de80e08037236c26b82e10656016c2fb8733033a022c00d817302de09ec01a814901dd014600f80f10b3e02dc0a3800b02ba03844078863113e1e9c32b8001093e289c0e381b916de2c3c2d282f900a10576029813f02a328ac3fb41478016236c40280c982a604fa05bc089012e227c03282e10656034c2cf880f00fe195c1848177190e16942fa82e8812f050c1fd40898b3e002c46d84d700f70b84195805b0bee1ccc0ce8027086a058200fc0f1003e057405b814700bb07fc044808100f60bac1d387ed012e017205bc657003e057406480b70362067c3d3889f0f9a218c1618b5d08120b4c0978151101e0be412a41b1816e06c205fc2eb017d02de064801f02ba03c41958271016e07243e681bd9166203c2d5806113be03d417481eb055e086c0db81c1054204bc36e827a816f007c07882710656032432b800b02ba222c3c988db11561f0c40281190b5617dc39983f303c61b542998437077607b42eb80b68193195c00f815d01e20b840de819f0f4e227c3e6886305862d7420482d303c6147417c82eb04aa203a02ec05d0191067e33184af00160f34538819f00a60c4c4d841bd81e2007c17081b1801606520aec01f001603c42cf81bd001603c400f859f02ba06fc0ca8acb0361072e3fb877b020106fe00f859f00fe0cac04781c9101e034c0e082d30c8a03a447285b9037e01c2069c07f025e17dc3a1802700c600ec18480d30d2d07263318a71063a1c7a0dfc4330a55023e03f800b11161e4c46d81190bee1ccc013803d00c600ec069808f06110576078801f0b3e002c0ae81bd836a))) (q (q (ReplayFast.packedGroup 6 0x144598853128e002c2b6404f93e600aa022cadd0f5d010e4f78b15035d00b656e88b280572b7440740178072005c015802d079a0854424402d83c600ac0288017005612bc021802c80570004002860f0b1a00ac00c825f0b36302c12e82d68057000400b804503c61974307858d0d1e114c05a802b0856302c0278a730c6a1f3440782ad054e018421b81ef175a277c223822706f22da444881aa809f113c38f815c808b005c0c38849095e00b638f8aac80570014459871f0b6d008600083dd0c8e165a00bc0390002064c0028017001622ac402802105da049c4698955009e010a010c00b11b634bc0154019916621fc3c38118802f002c46d81430002236c33182b715de078c54d400580720012007cb8107c5001e000858d144e096c51e4005801e0064003800b000a203c0108848800b00c4002400f8032003c003802d1406218c0228017101d01161878848805b000400380190f9a196444f87a7001e0eb400588db0c1e16345018863005a203c4248ac303320cac2fb80450e860fcc02f8aef168e2b4c02e8ae90a02036441e85c102fd017e0008645137a154c16987ad01fd0176000858d0cb22bbc5a38ae916da0e945a840458656053c30b8643061217cc3e580af087601ac04180ce805b000400380190b1a280c3078659113e082c00e831b13a20b440868c2e803b063443140058002003c2428007003a0bc403c86f9000a035a00cc0190016001c55b831f03420b4441f864505d619fc2f4802c8033006454f80068033002c00384bd063e06844d782d10bd20b0c41f801186e62162007c00f00220062019c44b00010046008803300ea2122019c0110016001c03a831f18a220fa00cc8e5000e002c3584011801e00043e680071092002c46d801103760cdc5018863036603d413e4011883e001a007c00b000e00640da4007800e003c00880330d3a088442440338002001c0078045002200cc46d889f0f4e196402e880f0b2a0aa4307884905da177447289db079e13ac318886303d607c405685eb0bb2148c3b082df158e03d429a405d80221e840074033800e003c019869d00a3162c42440338002003c003804511b621242ee860101ba218c221866f168e32bc2a78b8a8023001c0078011122200ca023c2a90dd1011624280e7040601da019c001000e003c0088595090a009c2c5869d0cc600042c5869d05da183c5778323168e0d6427982a10c2e18d40838425026206440b2853e804f002c00fc141107d004601385e9003e00c4176831d135e057c008401f803e009c019818b001a1dbc3fd84a08067050c013401f803e009e0008485008e002c402808d07f6014c15982bb0c2e1fdc05283130cd226bc3fa85d305da1df41158107052a081c0988279168e058c464400f8002001c1d6800f0f4e227c3e68033101e165401381c101960b4c32582c5058e19f40e187410089009e00780071092009c01ac69d066e0c5c1af402780021f3432c8033101e165400588db113e183c03281ef0d260c8c574802710c604ec1618b59093e0b4c0368b0f1416071c0ab402785c21b742fb812f0ab21d0c21a8027082100ce000889f0cb200cc00588db10920c3c175860f00ca1024349886306460d42019c0351091003e003800f1222002c019804b80a60fec09f40338016012c41f400f800e2e54007402f80162012007c00f006a0096005880507f60542007cb95001d007e3fa831d0bd226bc33f800d0cd2002c42c400f8016003c1fd848702b9003e005880500021ddc2c6865902f6198c3078c950d22060c00785d304a1003e071801d0076009400f8892800f0004003800f005e299c019803105da203c4ed844b10c500ce003800f006600be0038051005e2122028c00705da162c0f1833700cd00be00784af008e27040178777020100be1fd8a62801f032c017800e809f276c42c402f805e082c00584d6805f002c124400f8016064c3008194800f003c0038145005e299c007c001001e00d4003802f075a013c3d3889f101e218c2ca82c305a6071c0dc805100ba11540d48bcd07fa0fd40b4405d889e30da028c00108b2115c25681a8809f00d41d684af13822c3c4a387f70ef6289c4df8997051a071c0dc804597b2013a01ac01d01c60bac117400f800e00bc5758848800f003c01783ad006a00f453387a7113e1f3440780010b2a001a01ec22d03c61f8a01ac00f005e00ce42484af13821ddc08c400f805e113c019832b05c217dc1fd800f0e8500ce42483fb005f002c46d802b91260004005883f11b61e4c445811906560dcc04788050b2a078c307805f1011008e071801d007a037a00fc001003a0adc07186b700561e2c1048232802b00040f48c870365003e19585f303d21f3c1ad81490c2e008c08180ee800300e40788001002a003c06880f100020054007842c802b03cc03c80aa801f000400580f10062003c00a801f11b6203c0fa816b0785007e018800b005e007c1e1402f863e0bb4018800b03420f9c0178538802b003c00080f10062005440780219586180402840158cc60c7c018800b12560682007c0f100020bb4018800f002a1a740af858b026a085200ac00101e200c4007800b002a085400fc31d18ca135a00ac1f501e1003e007800101e20bb432b8015003e16c410a860101860aec431810b06b219bc1d3832305ba) (ReplayFast.packedGroup 6 0x2972008c0030c5a0012006c00b000621c2004c11b0009001e000848b09a61bcc16b81a7072e079a002c003000a000c00687f9000e244400940078002000c0068007001200e443d800b052228ac426878b04d602143cb8011050603b40a580a701d600dc037803a8023000c01c8291010a10ec3cb80ed02960154075806f0822027c586400d80061dfc433800b10e200342508012801b000c004800b10e200e443d8a2b109a09ac001803902da21ea003c0030002163432c87b910ce00240058871000e066c59b84b5096228245a0811d074a142469f4007800600340088003000e004e01c887a8023000c004800b10e200e4007c00301c621ec25783e7137e330c2e9826b010a0ae413d400d807210b2004c003001200160058871156e0012004c0090286001601c80048013000c000800b10e200e443d866316ca1634307877f10ce19740248a2b00121fe40588ad28013000400180e3001621c43dc860f0cba19d4331877100a628ac346879b064621342798009106617dc38c806f161a008c045827b0a821b24244811102b1002600180010cba183c3b88ae9145616343bf83531462085c41e40078006219c3bf8118800b21ec001c003000e00341e1801d000600340038005001224443fa40098eee001400783310676002430b808d005e04a4013400f8eee001441a87f502520042002c001000a02a40098015066211b40078188802b0004178858d0389004e00082f104161a7400280a9090e0adc1b0846d0492003e2348072801b001c0018005001a0384007830f006a00e4095880e801f0074006c00d000e000c18780351222003a006c0070026059c4188003001a0bcc0af40138006001c1a28ac8801f0c740078151066e0052007c69d098200a448b87f6800f000400180070b2a003c009860f002e0aa40e089db079e144410e863503e202e400c83b30e0e163c41e864103062d1a00cc00500d1005e000860f0cb20014054803911662124176860110c619bc3f4869101ba13cc04d40138002003c0038003008e000430785950cb2001464a83230d1e004418f8129004a005a008c00b0032007a007c001000e082c0018005001e03840538011007204aa008c001000a03842ca820b0cb200e43d388b31092004c0088a0313be218c07a832b0365004e00080610c1e1a3c1ce8c010042301430486110e050046105803910920374008866f10c60b843c5832b000217dc0d980131949004600080e1000a00e445980610f4e165430786590d262d1c4d3800b11b6048c5a887490e9a11bc3768635085e068a007c001000e1654002800f002200940a1812900350096000803f00820e043c3401b8002001c2ca80110c1e325419181ef0006006c00080050416003c2ca865905e620e43da8359073a301423182a1024218440f6874680230014003800f0006050c0088025063e005a012c1430037002c33186750416012c00d8cbd0b2100463bb81290016012c41f400f825a1eea003c001000600140038025001e00ac00082f1006216343078659000a1a3c42486af10720e74609858f0e0e18242ba8551064611041b086f105420c84368400f8006001c0128143007200440008005001e00ae3ff87f505da1fa2012c007004a00ac01c880e805700e400080051166212417587e8804b050c0008005000e196401c860f0b1a1a3c012880f0ffe1dbc3d88771073a304c23187730c1215d407d8551050e07cc09986f10bce1b42012c001000a001c32c80390b1a183c01288b3073a118c383857501ea0c8c0f583f1109100960008007000a000c3078025063e00ac000800505d60dcc3f48a0310a500ae0008839072e1dca012c001000a198c5a385030a02183c32c858d0ee20c8c15b868f090e0d6411881250f6a20e41ce84630ee618242ba80f90aa20ffc143818f107a02f402b401d8072212200bc0010cc6183c32c8771168e12ac60880f7002d00460ad8848801f000430c83231929001e000858d0c1e19640018011000e0c6c16886450c922bbc2ce817f0d1e0b5c0e681de800f00e400580010b1a183c32c868f0286236c032800f000e1e6c577848f03061414261873d0e89004601c8025002206944074011804a00e4005801114060072008c663063e1a0425e883f14060042012c003007200ac012880e8057000401c800b0056227c46d806515de0c8c118884880570adc046889300b602ca00bc18302e1000e01c8117002e00f400182ed066e006401981350271006617680668007000401e80050e72000c015802d009e1f343b38128800700040028739007a029c08b80170032000c021834b0f99010e000858d085629cc6368119101d000e0008019000a1ce4022800300b20004161858d085629cc02182d31456203c6018bad04a9010e01780cb0626010a001c0010b1a10ac53980050e7202a43fb87b710c610dc57f8c0300f60e74001885b13de277c58a819701ea0274238871309e630a40264043800216342158a73047a010a022c001066e001417081b30bee190c00a87cf04d6004c0878617010a01f41f0843d019d006600288b3003216dc0008337000a0b840d985f70c860054009813c8007000c4f789df162a065c0484043800210ac6018c11184a010a01ec045000a045c00b803d00a20304000842b0b1a29cc39c84090232218a028c117007a)) (q (ReplayFast.packedGroup 2 0xa4400780110026000400680030012001410588670b1a19643978c1104a6122c00384d30da202341cd86db0e8a1b240ba81090a0e21cc07e82428027002c001800f10f60a44346800d0002198c307858d011a0a845a384f90c69003e009800d000621ec55b800e8027002c0068005000621ec25782910c5a) (ReplayFast.packedGroup 1 0x72002c001800d00021fe43bf8867052221ec008870e800300e4001877f10ce21ec00084a100190006005800310f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477452 : (runProg 6 (evenMask 217) (s2477452,get4 s2477452 0) p2477452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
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
  intro h10 h26 h27 h28 h32 h44 h56 h58 h60 h64 h80 h94 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3988,(R u1 Z3 1),(R u1 Z3 1)⟩,Z954,(R u101 Z1932 101),Z2799⟩,⟨⟨Z284,Z4080,Z284,Z284⟩,(R u7 Z1137 7),Z2262,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z520,(R Z1473 u157 157),Z2394,Z3602⟩,⟨(R u7 Z723 7),Z1734,(R (R Z2646 u113 113) u123 123),(R Z3910 u32 32)⟩⟩,⟨⟨⟨Z35,Z4007,Z35,Z35⟩,Z1000,(R u101 (R u71 Z1999 71) 101),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z320 71),Z4100,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,Z2330,(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1524 u32 32),Z2434,Z3651⟩,⟨(R Z779 u32 32),Z1788,(R u60 Z2662 60),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4042 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1044 u5 5),(R Z2061 u120 120),(R u57 Z2923 57)⟩,⟨⟨(R Z360 u136 136),Z4119,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1233 u120 120),Z2351,Z3322⟩,⟨(R Z625 u5 5),Z1592,(R Z2484 u80 80),Z3746⟩,⟨(R u26 Z875 26),Z1856,(R u37 Z2706 37),Z3950⟩⟩,⟨⟨⟨Z161,Z4060,Z161,Z161⟩,Z1094,(R (R Z2193 u44 44) u171 171),(R u57 Z3013 57)⟩,⟨⟨Z470,Z4141,Z470,Z470⟩,(R (R Z1389 u89 89) u123 123),Z2373,Z3443⟩,⟨(R (R Z675 u10 10) u142 142),(R Z1657 u80 80),(R (R Z2563 u58 58) u178 178),Z3854⟩,⟨Z909,(R u101 Z1890 101),(R u56 Z2764 56),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3992,(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,(R u101 Z1938 101),(R u56 Z2807 56)⟩,⟨⟨Z290,Z4084,Z290,Z290⟩,(R u7 Z1148 7),(R Z2273 u124 124),(R u122 Z3201 122)⟩,⟨Z526,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2408,Z3609⟩,⟨(R u71 Z746 71),Z1750,Z2650,Z3916⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1008,(R u56 Z2025 56),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z328 71),Z4104,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u56 Z1195 56),Z2336,Z3293⟩,⟨Z576,(R (R Z1574 u27 27) u32 32),Z2444,Z3666⟩,⟨(R u1 Z821 1),Z1814,(R u56 Z2666 56),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4048 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1056,(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z366 71),Z4123,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1253 57),Z2358,Z3328⟩,⟨Z631,Z1598,(R u57 Z2490 57),Z3754⟩,⟨(R u26 Z879 26),Z1866,(R Z2722 u181 181),Z3954⟩⟩,⟨⟨⟨Z179,(R Z4066 u32 32),Z179,Z179⟩,Z1108,(R (R Z2217 u105 105) u123 123),(R u57 Z3112 57)⟩,⟨⟨Z481,Z4147,Z481,Z481⟩,(R (R Z1393 u89 89) u123 123),Z2377,Z3471⟩,⟨Z696,(R u37 (R u1 Z1677 1) 37),(R Z2590 u113 113),Z3896⟩,⟨(R Z916 u90 90),(R u101 Z1896 101),(R u56 Z2768 56),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,Z976,Z1957,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z304 7),Z4088,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1163 71),(R u37 Z2281 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z538,(R u26 Z1506 26),Z2414,Z3613⟩,⟨(R Z754 u80 80),Z1756,(R u56 Z2654 56),Z3920⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4034 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1018,(R u56 Z2031 56),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z334,Z4109,Z334,Z334⟩,Z1209,Z2342,(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z595 u80 80),Z1583,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3691⟩,⟨(R u65 Z843 65),Z1822,Z2683,Z3940⟩⟩,⟨⟨⟨Z153,Z4052,Z153,Z153⟩,Z1067,Z2122,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u1 Z401 1),Z4131,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2365,Z3384⟩,⟨Z644,Z1637,(R u57 Z2503 57),Z3769⟩,⟨(R u26 Z884 26),(R u37 Z1873 37),(R (R Z2748 u113 113) u125 125),Z3960⟩⟩,⟨⟨⟨Z183,(R Z4070 u32 32),Z183,Z183⟩,Z1121,(R (R Z2222 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨⟨(R Z491 u90 90),Z4153,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1437,Z2381,Z3500⟩,⟨(R Z703 u94 94),Z1712,(R Z2616 u179 179),Z3900⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2773,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨(R u7 Z315 7),Z4092,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1171 71),(R u101 Z2311 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z545,Z1510,Z2424,Z3641⟩,⟨Z769,Z1761,(R u60 (R u56 Z2658 56) 60),Z3924⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4038 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,Z2052,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z341 7),Z4115,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1220,Z2346,Z3317⟩,⟨Z599,Z1588,Z2473,Z3706⟩,⟨(R u26 Z866 26),(R (R Z1842 u44 44) u164 164),(R (R Z2698 u120 120) u124 124),(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z157,Z4056,Z157,Z157⟩,Z1078,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u65 Z418 65),Z4135,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1373,Z2369,Z3424⟩,⟨Z652,(R (R Z1653 u80 80) u94 94),Z2548,Z3811⟩,⟨Z897,(R u37 Z1880 37),(R u56 Z2757 56),(R Z3965 u32 32)⟩⟩,⟨⟨⟨Z187,(R Z4074 u32 32),Z187,Z187⟩,(R Z1127 u94 94),Z2254,Z3168⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,Z1449,Z2386,Z3519⟩,⟨(R u7 Z713 7),Z1727,(R (R Z2641 u113 113) u123 123),(R Z3906 u27 27)⟩,⟨Z945,(R u37 Z1908 37),Z2788,(R Z3984 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3989,(R u1 Z5 1),(R u1 Z5 1)⟩,Z958,(R u101 Z1933 101),(R Z2800 u120 120)⟩,⟨⟨Z285,Z4081,Z285,Z285⟩,(R u7 Z1139 7),Z2264,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z522,Z1487,Z2401,Z3603⟩,⟨(R u7 Z725 7),Z1735,Z2647,Z3911⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1001,(R u101 (R u71 Z2000 71) 101),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z321 71),Z4101,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1183,Z2332,(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1553,Z2435,Z3661⟩,⟨(R Z782 u32 32),Z1791,Z2663,Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4043 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1046 u5 5),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z361 71),Z4120,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2353,Z3324⟩,⟨Z626,Z1594,(R Z2485 u80 80),Z3750⟩,⟨Z876,Z1857,(R u37 Z2710 37),Z3951⟩⟩,⟨⟨⟨Z163,Z4063,Z163,Z163⟩,Z1103,(R (R Z2194 u44 44) u171 171),(R u57 Z3106 57)⟩,⟨⟨Z473,Z4142,Z473,Z473⟩,(R (R Z1390 u89 89) u123 123),Z2374,Z3445⟩,⟨Z683,(R (R Z1658 u80 80) u94 94),(R (R Z2565 u58 58) u178 178),Z3866⟩,⟨(R Z912 u90 90),(R u101 Z1891 101),(R u56 Z2765 56),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u101 Z1939 101),(R u56 Z2808 56)⟩,⟨⟨Z293,Z4085,Z293,Z293⟩,(R u7 Z1149 7),(R Z2275 u124 124),(R (R Z3208 u94 94) u125 125)⟩,⟨Z529,(R (R Z1497 u94 94) u125 125),Z2409,Z3610⟩,⟨(R u71 Z748 71),Z1752,Z2651,Z3917⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1009,(R u56 Z2028 56),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z331 71),Z4105,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 Z1198 56),Z2339,Z3294⟩,⟨Z588,Z1580,Z2450,Z3668⟩,⟨(R u1 Z823 1),Z1817,(R u60 Z2667 60),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4049 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z367 71),Z4128,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1254 57),Z2359,Z3351⟩,⟨Z635,Z1600,(R u57 Z2493 57),Z3756⟩,⟨Z880,Z1867,(R u101 Z2729 101),Z3955⟩⟩,⟨⟨⟨Z180,(R Z4067 u32 32),Z180,Z180⟩,Z1109,(R Z2218 u105 105),(R u57 Z3116 57)⟩,⟨⟨Z484,Z4148,Z484,Z484⟩,Z1425,Z2378,Z3472⟩,⟨(R (R Z699 u80 80) u94 94),(R u37 (R u1 Z1678 1) 37),Z2594,Z3897⟩,⟨Z917,(R u101 Z1898 101),(R u56 Z2769 56),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4000 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,Z1958,(R u56 Z2815 56)⟩,⟨⟨(R u7 Z305 7),Z4089,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1165 71),(R u37 Z2287 37),(R (R Z3233 u64 64) u191 191)⟩,⟨Z540,(R u26 Z1507 26),Z2415,Z3632⟩,⟨Z759,Z1757,(R u60 Z2655 60),Z3921⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4035 u27 27) u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1019,Z2033,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z338 7),Z4112,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1210,Z2343,(R (R Z3312 u120 120) u124 124)⟩,⟨Z596,Z1584,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨(R u65 Z849 65),Z1825,Z2689,Z3941⟩⟩,⟨⟨⟨Z154,Z4053,Z154,Z154⟩,(R Z1072 u69 69),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u1 Z402 1),Z4132,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2366,Z3385⟩,⟨(R Z647 u69 69),Z1639,Z2511,Z3771⟩,⟨Z887,(R u37 Z1874 37),Z2753,Z3961⟩⟩,⟨⟨⟨Z184,(R Z4071 u32 32),Z184,Z184⟩,(R Z1123 u94 94),Z2250,(R u57 Z3124 57)⟩,⟨⟨(R Z492 u90 90),Z4156,(R Z492 u90 90),(R Z492 u90 90)⟩,(R (R Z1444 u90 90) u124 124),Z2382,Z3501⟩,⟨(R (R Z704 u80 80) u94 94),Z1723,(R Z2618 u179 179),Z3901⟩,⟨(R Z938 u27 27),Z1905,Z2778,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z2832⟩,⟨⟨(R u7 Z316 7),Z4093,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1172 71),(R u101 Z2317 101),Z3246⟩,⟨Z546,(R u26 Z1517 26),Z2427,Z3644⟩,⟨Z771,Z1765,(R u56 Z2659 56),Z3925⟩⟩,⟨⟨⟨Z87,(R Z4039 u27 27),Z87,Z87⟩,Z1023,Z2055,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1222,Z2347,Z3318⟩,⟨Z609,Z1589,Z2478,Z3742⟩,⟨Z868,(R (R Z1843 u44 44) u164 164),(R (R Z2699 u120 120) u124 124),Z3946⟩⟩,⟨⟨⟨Z158,Z4057,Z158,Z158⟩,Z1087,(R Z2165 u105 105),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u65 Z424 65),Z4138,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1375,Z2370,Z3425⟩,⟨Z668,(R Z1654 u94 94),Z2551,Z3816⟩,⟨Z902,(R u37 Z1882 37),Z2758,Z3966⟩⟩,⟨⟨⟨Z189,(R Z4077 u32 32),Z189,Z189⟩,(R Z1128 u94 94),Z2256,Z3178⟩,⟨⟨Z500,Z4167,Z500,Z500⟩,Z1456,Z2388,Z3545⟩,⟨(R u7 Z714 7),Z1728,(R (R Z2642 u113 113) u123 123),Z3907⟩,⟨Z947,(R u37 Z1910 37),Z2796,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3990,(R u1 Z7 1),(R u1 Z7 1)⟩,Z961,(R u101 Z1934 101),(R Z2802 u120 120)⟩,⟨⟨Z287,Z4082,Z287,Z287⟩,(R u7 Z1143 7),Z2267,(R u122 Z3195 122)⟩,⟨Z523,(R (R Z1494 u89 89) u94 94),Z2404,Z3604⟩,⟨(R u71 Z742 71),Z1737,(R u56 Z2648 56),Z3914⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4009,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1002,Z2011,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z322 71),Z4102,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 Z1186 56),Z2333,(R Z3262 u123 123)⟩,⟨Z574,Z1568,Z2437,Z3663⟩,⟨Z811,Z1799,(R u60 (R u56 Z2664 56) 60),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4044 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1051,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z363 71),Z4121,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2354,Z3325⟩,⟨Z628,Z1595,(R Z2486 u80 80),Z3752⟩,⟨Z877,Z1861,(R u37 Z2712 37),Z3952⟩⟩,⟨⟨⟨Z164,Z4064,Z164,Z164⟩,Z1105,(R (R Z2195 u44 44) u171 171),(R u57 Z3110 57)⟩,⟨⟨Z477,Z4145,Z477,Z477⟩,(R (R Z1391 u89 89) u123 123),Z2375,Z3469⟩,⟨Z685,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u58 58) u178 178),Z3868⟩,⟨(R Z914 u90 90),(R u101 Z1892 101),(R u56 Z2766 56),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R u101 Z1940 101),(R u56 Z2810 56)⟩,⟨⟨(R Z295 u69 69),Z4086,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1158 71),Z2276,Z3211⟩,⟨Z531,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2411,Z3611⟩,⟨(R u71 Z749 71),Z1753,(R u60 (R u56 Z2652 56) 60),Z3918⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1010,Z2029,(R u56 Z2875 56)⟩,⟨⟨(R u71 Z332 71),Z4107,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u56 Z1201 56),Z2340,Z3300⟩,⟨(R Z593 u80 80),Z1581,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨(R Z833 u145 145),Z1818,Z2676,Z3938⟩⟩,⟨⟨⟨Z141,(R Z4050 u32 32),Z141,Z141⟩,Z1060,Z2086,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z370 71),Z4129,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u26 Z1293 26),Z2361,Z3352⟩,⟨Z637,Z1604,(R u57 Z2497 57),Z3757⟩,⟨(R u26 Z881 26),Z1868,(R u101 Z2736 101),Z3958⟩⟩,⟨⟨⟨Z181,(R Z4068 u32 32),Z181,Z181⟩,Z1112,(R (R Z2219 u105 105) u123 123),(R u57 Z3117 57)⟩,⟨⟨(R Z489 u90 90),Z4151,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1426,Z2379,Z3475⟩,⟨(R (R Z701 u80 80) u94 94),(R u101 (R u65 Z1692 65) 101),Z2606,Z3898⟩,⟨Z918,(R u101 Z1899 101),Z2770,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨⟨(R u7 Z306 7),Z4090,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1167 71),(R Z2299 u173 173),(R (R Z3234 u64 64) u191 191)⟩,⟨Z541,Z1508,Z2418,Z3633⟩,⟨Z762,Z1758,(R u60 Z2656 60),Z3922⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4036 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1020,Z2048,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z339 7),Z4113,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1213,Z2344,(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z597 u80 80),Z1585,Z2464,Z3701⟩,⟨(R (R Z859 u89 89) u113 113),Z1830,(R (R Z2694 u120 120) u124 124),(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z155,Z4054,Z155,Z155⟩,(R Z1075 u69 69),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4133,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154),Z2367,Z3386⟩,⟨(R Z649 u69 69),Z1641,Z2541,Z3774⟩,⟨Z891,(R u37 Z1875 37),(R u56 Z2754 56),(R Z3963 u27 27)⟩⟩,⟨⟨⟨Z185,(R Z4072 u32 32),Z185,Z185⟩,(R Z1124 u94 94),Z2251,Z3158⟩,⟨⟨Z493,Z4157,Z493,Z493⟩,(R (R Z1446 u90 90) u124 124),Z2383,Z3505⟩,⟨Z705,Z1724,(R Z2619 u179 179),Z3902⟩,⟨(R Z943 u27 27),(R u37 Z1906 37),Z2784,(R Z3982 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4005,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),Z2843⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4094,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1174 71),(R (R Z2325 u105 105) u125 125),Z3257⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u26 Z1518 26),Z2430,Z3645⟩,⟨Z773,Z1773,(R u56 Z2660 56),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4040 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,(R Z2058 u120 120),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z343 7),Z4117,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1225,Z2348,Z3319⟩,⟨(R Z620 u5 5),Z1590,Z2482,Z3743⟩,⟨(R u26 Z869 26),(R (R Z1844 u44 44) u164 164),Z2700,Z3947⟩⟩,⟨⟨⟨Z159,Z4058,Z159,Z159⟩,Z1089,Z2170,(R u57 Z3010 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4139,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1384,Z2371,Z3427⟩,⟨(R (R Z673 u10 10) u142 142),(R (R Z1655 u80 80) u94 94),Z2560,Z3823⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),Z2760,Z3967⟩⟩,⟨⟨⟨Z191,(R Z4078 u32 32),Z191,Z191⟩,Z1129,Z2258,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z514 u27 27),Z1457,Z2389,Z3599⟩,⟨(R u7 Z716 7),Z1729,(R (R Z2644 u113 113) u123 123),Z3908⟩,⟨Z948,(R u37 Z1911 37),Z2797,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,Z966,(R u101 Z1936 101),Z2806⟩,⟨⟨Z289,Z4083,Z289,Z289⟩,(R u7 Z1146 7),(R Z2270 u124 124),(R u122 Z3196 122)⟩,⟨Z525,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2406,Z3608⟩,⟨(R u71 Z745 71),Z1749,(R u60 Z2649 60),Z3915⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1003,(R u56 Z2023 56),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z327 71),Z4103,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u56 Z1189 56),Z2335,(R (R Z3263 u123 123) u125 125)⟩,⟨Z575,Z1569,Z2439,Z3665⟩,⟨(R u1 Z814 1),Z1813,(R u60 (R u56 Z2665 56) 60),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4045 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1054,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z364 71),Z4122,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2356,Z3327⟩,⟨Z629,Z1597,(R Z2487 u80 80),Z3753⟩,⟨(R u26 Z878 26),Z1865,(R u37 Z2716 37),Z3953⟩⟩,⟨⟨⟨Z178,(R Z4065 u32 32),Z178,Z178⟩,Z1106,Z2214,(R u57 Z3111 57)⟩,⟨⟨Z479,Z4146,Z479,Z479⟩,(R Z1392 u123 123),Z2376,Z3470⟩,⟨Z687,(R u37 (R u1 Z1672 1) 37),(R u122 Z2578 122),Z3895⟩,⟨(R Z915 u90 90),(R u101 Z1895 101),(R u56 Z2767 56),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,Z973,(R u101 Z1941 101),(R u56 Z2811 56)⟩,⟨⟨(R Z298 u69 69),Z4087,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1161 71),(R u37 Z2278 37),Z3231⟩,⟨Z535,(R u26 Z1505 26),Z2412,Z3612⟩,⟨(R u71 Z751 71),Z1754,(R u56 Z2653 56),Z3919⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4016,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,(R u56 Z2030 56),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4108,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1203 u32 32),Z2341,Z3306⟩,⟨(R Z594 u80 80),Z1582,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u65 Z840 65),Z1819,Z2677,Z3939⟩⟩,⟨⟨⟨Z152,Z4051,Z152,Z152⟩,Z1064,Z2117,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z386 u80 80),Z4130,(R Z386 u80 80),(R Z386 u80 80)⟩,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2362,Z3382⟩,⟨Z641,Z1605,(R u57 Z2499 57),Z3767⟩,⟨(R u26 Z882 26),Z1869,(R u101 Z2742 101),Z3959⟩⟩,⟨⟨⟨Z182,(R Z4069 u32 32),Z182,Z182⟩,Z1118,(R (R Z2220 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨⟨(R Z490 u90 90),Z4152,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1428,Z2380,Z3488⟩,⟨(R (R Z702 u80 80) u94 94),(R u101 (R u65 Z1698 65) 101),(R Z2615 u179 179),Z3899⟩,⟨Z921,(R u101 Z1901 101),Z2771,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4002 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z993 u148 148),(R u37 (R u7 Z1971 7) 37),Z2821⟩,⟨⟨(R u7 Z311 7),Z4091,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1169 71),(R u101 Z2304 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z544,Z1509,Z2420,Z3635⟩,⟨Z765,Z1760,Z2657,Z3923⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4037 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1021,Z2050,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),Z4114,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1219,Z2345,(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z598 u80 80),Z1586,Z2467,Z3703⟩,⟨Z864,(R (R Z1839 u44 44) u164 164),(R (R Z2695 u120 120) u124 124),Z3944⟩⟩,⟨⟨⟨Z156,Z4055,Z156,Z156⟩,Z1076,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u65 Z415 65),Z4134,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2368,Z3390⟩,⟨(R Z651 u69 69),Z1650,Z2547,Z3810⟩,⟨Z894,(R u37 Z1879 37),(R u56 Z2755 56),Z3964⟩⟩,⟨⟨⟨Z186,(R Z4073 u32 32),Z186,Z186⟩,(R Z1126 u94 94),Z2253,Z3166⟩,⟨⟨Z494,Z4160,Z494,Z494⟩,Z1447,Z2385,Z3506⟩,⟨(R u7 Z710 7),Z1726,Z2626,(R Z3905 u27 27)⟩,⟨Z944,(R u37 Z1907 37),Z2786,Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z997,(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨(R u71 Z319 71),Z4099,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1175 71),Z2329,(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u26 Z1519 26),Z2432,Z3649⟩,⟨Z776,Z1787,(R u60 Z2661 60),Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4041 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1038,(R Z2060 u120 120),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z344 7),Z4118,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1231 u120 120),Z2349,Z3321⟩,⟨(R Z621 u5 5),Z1591,(R Z2483 u80 80),Z3745⟩,⟨(R u26 Z873 26),Z1852,(R u37 Z2703 37),Z3948⟩⟩,⟨⟨⟨Z160,Z4059,Z160,Z160⟩,Z1091,(R (R Z2191 u44 44) u171 171),(R u57 Z3011 57)⟩,⟨⟨Z467,Z4140,Z467,Z467⟩,(R Z1388 u89 89),Z2372,Z3430⟩,⟨(R (R Z674 u10 10) u142 142),(R (R Z1656 u80 80) u94 94),(R (R Z2562 u58 58) u178 178),Z3825⟩,⟨Z906,(R u101 Z1889 101),Z2762,Z3968⟩⟩,⟨⟨⟨Z247,Z4079,Z247,Z247⟩,(R u7 Z1135 7),Z2260,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z519 u27 27),(R Z1470 u157 157),Z2392,Z3601⟩,⟨(R u7 Z722 7),Z1732,(R Z2645 u123 123),(R Z3909 u32 32)⟩,⟨Z952,(R u37 Z1913 37),Z2798,Z3987⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477452 ok2477452)
