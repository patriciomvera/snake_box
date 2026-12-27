import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (lf 286739) (lf 62126769446929) (lf 69825498701855) (lf 3211553)) (node (lf 11879587985) (lf 11732417495893667069982) (lf 7584161833) (lf 14362001415)) (node (lf 6241394717) (lf 8560262142083443769480) (lf 140203773485231) (lf 12214460470)) (node (lf 56628540203047) (lf 50583239688212) (lf 16577650871) (lf 138553498501216))) (node (node (lf 1122313) (lf 3691405347) (lf 53332622934048) (lf 3277119)) (node (lf 14295474325) (lf 565315) (lf 1080992018976014504) (lf 138548666662936)) (node (lf 12819112095) (lf 7315628109) (lf 141303419314353) (lf 15033172032)) (node (lf 468396903785332744) (lf 122610110881991) (lf 69826438225983) (lf 468396903785332744))) (node (node (lf 110512261243017) (lf 135802505322647) (lf 128658297356515) (lf 3293515)) (node (lf 1253401) (lf 15369609413) (lf 132507057873069) (lf 138548935098396)) (node (lf 53328528744465) (lf 53331750395921) (lf 549504032302579762) (lf 15302459464)) (node (lf 130304007577771) (lf 123709622493385) (lf 141304224686305) (lf 130304007577771))) (node (node (lf 1433745) (lf 12752142490) (lf 131407277777095) (lf 3342701)) (node (lf 119309428007061) (lf 57729259986953) (lf 62129856929895) (lf 12215222326)) (node (lf 1351717) (lf 1728595) (lf 2023543) (lf 17046683727)) (node (lf 11879702695) (lf 68725718605909) (lf 3178761) (lf 11879702695)))) (node (node (node (lf 1613961) (lf 97318524526761) (lf 123710025195735) (lf 3178789)) (node (lf 1543675923) (lf 12819292319) (lf 128108608659657) (lf 85772107743256)) (node (lf 87971467575444) (lf 745551) (lf 9372022478413690945710) (lf 123157516910646)) (node (lf 127005338443943) (lf 972894631594852500) (lf 8523833451) (lf 16913301628))) (node (node (lf 40134926082057) (lf 303125) (lf 141302345441441) (lf 3195205)) (node (lf 47832447000599) (lf 1613893) (lf 8255299691) (lf 100066027552796)) (node (lf 12819095703) (lf 1062963875027648652) (lf 9445818464106941382832) (lf 16912449600)) (node (lf 101716705222823) (lf 9076798002144061571270) (lf 572024230268092478) (lf 101716705222823))) (node (node (lf 112711552868493) (lf 9076653869361651925142) (lf 9003056068993060733092) (lf 3342673)) (node (lf 13745371906056) (lf 56630687899719) (lf 139104396091621) (lf 11274813480)) (node (lf 87046200935750735069642768) (lf 101553310987325458780586000) (lf 2007219) (lf 139651399532616)) (node (lf 1062946280693907620) (lf 1008925627905638600) (lf 141304157569248) (lf 1062946280693907620))) (node (node (lf 1187857) (lf 532509) (lf 9076870068535266394278) (lf 3285391)) (node (lf 6789122479188201341064) (lf 468418346611163144) (lf 69826572574767) (lf 1409103)) (node (lf 125905692598437) (lf 6107619411) (lf 974903) (lf 126458065109076)) (node (lf 12819226795) (lf 68725987057741) (lf 3162383) (lf 12819226795)))) (node (node (node (lf 1351829) (lf 132503030833321) (lf 140202699579551) (lf 3211559)) (node (lf 5704425491) (lf 140200551833775) (lf 128108608430249) (lf 10201071640)) (node (lf 2214846487) (lf 1794253) (lf 62129722499121) (lf 138550679928886)) (node (lf 126455515512999) (lf 1098997070629994644) (lf 68727664902236) (lf 139653412798566))) (node (node (lf 10268844169) (lf 279253416822489110) (lf 1153045214564843680) (lf 3227975)) (node (lf 84023517438318590189256710) (lf 117111747322053) (lf 1071986469458690218) (lf 10469629980)) (node (lf 1318945) (lf 909391) (lf 974931) (lf 1867843)) (node (lf 8560081976655523119240) (lf 9076798002144061472918) (lf 141304358887615) (lf 8560081976655523119240))) (node (node (lf 253969) (lf 101717107875993) (lf 61029808365607) (lf 3211615)) (node (lf 101715094462613) (lf 127008023060679) (lf 139104396091565) (lf 13892911144)) (node (lf 88521223381137) (lf 132505178579089) (lf 1859795) (lf 15033172047)) (node (lf 1433647) (lf 1794139) (lf 3219847) (lf 1433647))) (node (node (lf 3288604689) (lf 1564735) (lf 9076870067985174806694) (lf 3187075)) (node (lf 7969822190145161576584) (lf 128106595147973) (lf 110620845065368920025317422) (lf 15033794656)) (node (lf 1368103) (lf 14698602707) (lf 7986798679) (lf 123159664394326)) (node (lf 16040583343) (lf 105180088500219139439820828) (lf 3293455) (lf 16040583343)))) (node (node (node (lf 73735) (lf 1466419) (lf 1843297) (lf 3309873)) (node (lf 5704491029) (lf 4362592289) (lf 132506789159081) (lf 117657945423896)) (node (lf 6375596055) (lf 6241787981) (lf 508966138500743216) (lf 647232)) (node (lf 22542605918217) (lf 531476438915366934) (lf 17181941996) (lf 22542605918217))) (node (node (lf 13490135177) (lf 531458844581478422) (lf 6913024035) (lf 3162443)) (node (lf 118209782210711) (lf 14295834821) (lf 1639371844329750604) (lf 123155772080156)) (node (lf 35736342732825) (lf 1958095) (lf 1007667) (lf 13422420040)) (node (lf 11745468587) (lf 119311441764505) (lf 1148553160883421374) (lf 11745468587))) (node (node (lf 647199) (lf 12819194011) (lf 4353927054535982596134) (lf 3342687)) (node (lf 119307280507017) (lf 1646665) (lf 130307497500845) (lf 15302197288)) (node (lf 1008894837821505680) (lf 132506252353681) (lf 16980549861) (lf 16107044943)) (node (lf 4228243495) (lf 14967070875) (lf 3285391) (lf 4228243495))) (node (node (lf 11879456909) (lf 69823350956079) (lf 7047274569) (lf 1409031)) (node (lf 14698127515) (lf 8560262142083443769540) (lf 140203907735783) (lf 16912842876)) (node (lf 30239724216359) (lf 50583239802948) (lf 17114783959) (lf 138552827412566)) (node (lf 62126769446959) (lf 53332690034775) (lf 3277079) (lf 62126769446959))))) (node (node (node (node (lf 1161964990027153414) (lf 11215908654132681310224) (lf 69825364451415) (lf 3244321)) (node (lf 14027071633) (lf 11732696719620923834398) (lf 62129453998121) (lf 1867783)) (node (lf 88521223397525) (lf 8560262142083443753096) (lf 140203773452463) (lf 13893025846)) (node (lf 88858040197222780681601030) (lf 119311307530437) (lf 8523849851) (lf 139653010145376))) (node (node (lf 22541666230281) (lf 3691405331) (lf 53332622835744) (lf 3326271)) (node (lf 1237015) (lf 581699) (lf 7449976939) (lf 139648178307096)) (node (lf 10671579287) (lf 14027432133) (lf 9445818464107210014928) (lf 1867840)) (node (lf 468400752277372936) (lf 122610110881943) (lf 572024230805094494) (lf 468400752277372936))) (node (node (lf 10537279629) (lf 135801968320663) (lf 9003074085041039229124) (lf 3342667)) (node (lf 18143619768341) (lf 15369674949) (lf 139104127639781) (lf 139648446742556)) (node (lf 53330676293657) (lf 62128917192777) (lf 2023669) (lf 126457259802696)) (node (lf 95119232770189) (lf 123709622493337) (lf 141304291885296) (lf 95119232770189))) (node (node (lf 1433759) (lf 12752076954) (lf 131407277777063) (lf 3211631)) (node (lf 119307817394313) (lf 44535120437257) (lf 69826572574827) (lf 1409088)) (node (lf 2751766563) (lf 5839167571) (lf 1040503) (lf 17047347326)) (node (lf 12819243183) (lf 53332555767885) (lf 3211529) (lf 12819243183)))) (node (node (node (lf 1220749) (lf 132503030849709) (lf 140202833862875) (lf 3227941)) (node (lf 3422740499) (lf 17114325175) (lf 128108608659625) (lf 92369177608216)) (node (lf 87971467575436) (lf 876623) (lf 1974385) (lf 15302311990)) (node (lf 127005875314855) (lf 1098997070630109332) (lf 8523833435) (lf 17047519358))) (node (node (lf 9740061028098951421958) (lf 3355738132) (lf 1153045214564909264) (lf 3227973)) (node (lf 47832446984211) (lf 46734412161093) (lf 16040960235) (lf 10469507100)) (node (lf 14966579351) (lf 663631) (lf 9445818463007429755056) (lf 17046683712)) (node (lf 128105521160359) (lf 8191327264458147414166) (lf 572022031244836926) (lf 128105521160359))) (node (node (lf 11611119757) (lf 9076626847213796245654) (lf 9003074083391570215076) (lf 3178845)) (node (lf 17593863946248) (lf 98530627489893313900199942) (lf 132507057823949) (lf 11274838056)) (node (lf 88521357631641) (lf 101553901283135817486237712) (lf 2023651) (lf 14227767375)) (node (lf 1062946280693907596) (lf 977398781112287384) (lf 3162371) (lf 1062946280693907596))) (node (node (lf 2214731785) (lf 1024065) (lf 8781695141208057757862) (lf 3309935)) (node (lf 7969714099905612644488) (lf 468418346611146760) (lf 69826438324327) (lf 1695916)) (node (lf 15369314469) (lf 5839151123) (lf 8523800679) (lf 131955623329876)) (node (lf 16040452267) (lf 53332555702301) (lf 3211535) (lf 16040452267)))) (node (node (node (lf 1613973) (lf 132503030833297) (lf 8265145767599913156766) (lf 3309863)) (node (lf 1946361877) (lf 140200551833759) (lf 132506789388489) (lf 10201096216)) (node (lf 4228128799) (lf 1925339) (lf 508967238281003088) (lf 139650191573046)) (node (lf 126456052433063) (lf 1761367) (lf 140754468897004) (lf 138554572243056))) (node (node (lf 11342585993) (lf 531458844581576742) (lf 1153045214162190496) (lf 3260743)) (node (lf 84023517546408279781031942) (lf 125907840344261) (lf 1941613) (lf 13892812828)) (node (lf 35736342749209) (lf 1712335) (lf 974899) (lf 16107044931)) (node (lf 8560118005452542083208) (lf 9076798001593970114710) (lf 1153061708850118878) (lf 8560118005452542083208))) (node (node (lf 385041) (lf 12416630952) (lf 56631493189671) (lf 3244383)) (node (lf 119307280507029) (lf 117661570236615) (lf 132507057627309) (lf 116559507521576)) (node (lf 123705863938201) (lf 132506252353737) (lf 1859763) (lf 1867855)) (node (lf 3288719399) (lf 6376104027) (lf 3227907) (lf 3288719399))) (node (node (lf 5436088337) (lf 35738356211759) (lf 1908841) (lf 3219847)) (node (lf 7969822190145161560200) (lf 128106595147913) (lf 132507192090855) (lf 1867948)) (node (lf 25841275035683) (lf 119861130461395) (lf 7986798647) (lf 15302574166)) (node (lf 1450033) (lf 105181121531399715726917660) (lf 3326223) (lf 1450033)))) (node (node (node (lf 188423) (lf 450611) (lf 53332689952801) (lf 3326257)) (node (lf 10537345173) (lf 35738356162593) (lf 1080992019110461640) (lf 15302066200)) (node (lf 6375858207) (lf 7315529805) (lf 141303419363561) (lf 1695808)) (node (lf 26940786663433) (lf 531472590289027094) (lf 16980541676) (lf 26940786663433))) (node (node (lf 13490266249) (lf 105015777091735) (lf 15504023779) (lf 3195211)) (node (lf 100066162573463) (lf 15369576645) (lf 1639378441399517260) (lf 15302098972)) (node (lf 53328528777241) (lf 1712209) (lf 811091) (lf 116561655005256)) (node (lf 15772000427) (lf 123709622509769) (lf 141304359002353) (lf 15772000427))) (node (node (lf 647215) (lf 12013887643) (lf 4353900032388126785574) (lf 3195245)) (node (lf 119309428007063) (lf 44535120453701) (lf 139104127393965) (lf 126455112319016)) (node (lf 1008894837821472912) (lf 8265082710607389065360) (lf 16980549845) (lf 16107823216)) (node (lf 7449468967) (lf 122060489244826) (lf 3293443) (lf 7449468967))) (node (node (lf 10805715081) (lf 69823350956063) (lf 7047274537) (lf 12214255623)) (node (lf 119857371906203) (lf 7969930299079227113608) (lf 140203907735727) (lf 17047060606)) (node (lf 56628540153895) (lf 50583239802900) (lf 17114783927) (lf 139652339056726)) (node (lf 35737416572945) (lf 69825498701915) (lf 3326231) (lf 35737416572945))))) (node (node (node (node (lf 1220745) (lf 11216124826914795094032) (lf 105784551419033653416149022) (lf 3277089)) (node (lf 14027202705) (lf 11732696719070564040734) (lf 7047028777) (lf 16912449543)) (node (lf 88521223397517) (lf 647245) (lf 8855513644349823500462) (lf 116560447045686)) (node (lf 88859811120685952352403462) (lf 117112149942421) (lf 8389615723) (lf 15436906598))) (node (node (lf 40133852274697) (lf 1499315) (lf 53332488618016) (lf 3350935)) (node (lf 30238247673875) (lf 680003) (lf 7315742819) (lf 92369446043676)) (node (lf 12819095707) (lf 15906513101) (lf 9445818464107210014896) (lf 15435874368)) (node (lf 468400752277356552) (lf 119311441649815) (lf 572024230805094462) (lf 468400752277356552))) (node (node (lf 11611021453) (lf 7010591510958326464662) (lf 9003074085041039229092) (lf 3178833)) (node (lf 13745439023113) (lf 1026937276964864197) (lf 130307900350637) (lf 11544100904)) (node (lf 53330676293649) (lf 53331750363153) (lf 2007267) (lf 131954818023496)) (node (lf 130303739125925) (lf 119311307448473) (lf 141304291885280) (lf 130303739125925))) (node (node (lf 1695903) (lf 11946770586) (lf 131407143297191) (lf 3244399)) (node (lf 119309428072601) (lf 468418346611163204) (lf 69826572574823) (lf 1409091)) (node (lf 160531382312994) (lf 6107603027) (lf 974951) (lf 117661971955796)) (node (lf 16040468655) (lf 68725987057749) (lf 3227913) (lf 16040468655)))) (node (node (node (lf 1351821) (lf 132503030849705) (lf 140202833862871) (lf 3309861)) (node (lf 1220629) (lf 17114325167) (lf 132506789404873) (lf 11543969816)) (node (lf 86321998758028) (lf 876635) (lf 62129856946257) (lf 126456051843126)) (node (lf 127005875364007) (lf 9002984002601856041108) (lf 2072701) (lf 131956831289446))) (node (node (lf 9740205143287027277830) (lf 1499191) (lf 1013431976446263456) (lf 3342661)) (node (lf 47832447049751) (lf 1459208065542299714) (lf 15906726059) (lf 10469531676)) (node (lf 14966841503) (lf 647239) (lf 1007735) (lf 14227767363)) (node (lf 6789194545579406164104) (lf 9076798002144061571222) (lf 141304358953151) (lf 6789194545579406164104))) (node (node (lf 13758603405) (lf 9076653869361651826838) (lf 9003074085041038983332) (lf 3244381)) (node (lf 17593863929864) (lf 98531217785703672605851654) (lf 132507057823917) (lf 109962437656616)) (node (lf 123705863954589) (lf 114912724066449) (lf 2023635) (lf 14228774996)) (node (lf 1062944631225090188) (lf 1008925627905540248) (lf 3187075) (lf 1062944631225090188))) (node (node (lf 3288473609) (lf 1024029) (lf 9076843046387410583718) (lf 3342703)) (node (lf 7969822190145161576596) (lf 114912455614661) (lf 69826438324271) (lf 14228488276)) (node (lf 15369347237) (lf 14430150867) (lf 8523800663) (lf 138552693194836)) (node (lf 12819226791) (lf 68725987057693) (lf 3244303) (lf 12819226791)))) (node (node (node (lf 1613989) (lf 132503030800529) (lf 9371954918371161129118) (lf 3178801)) (node (lf 46731190542357) (lf 1144019320927797406) (lf 132506789388457) (lf 10201194520)) (node (lf 6375612447) (lf 128657491869900) (lf 508967238281003056) (lf 548928)) (node (lf 1384489) (lf 52232641372183) (lf 140754468897004) (lf 139654083887216))) (node (node (lf 13490069641) (lf 531458844581576726) (lf 1859683) (lf 3293511)) (node (lf 100615985504407) (lf 13758963909) (lf 68727060930667) (lf 116558702215196)) (node (lf 53328528793625) (lf 1695943) (lf 1007715) (lf 16912449603)) (node (lf 8560118009301034123400) (lf 123709622509781) (lf 1153061708850118846) (lf 8560118009301034123400))) (node (node (lf 647185) (lf 12416630936) (lf 61029808136231) (lf 3277151)) (node (lf 88520954929289) (lf 126457663258823) (lf 139104127590605) (lf 117659019165736)) (node (lf 123705863938193) (lf 123709085524113) (lf 1728691) (lf 1867983)) (node (lf 4228259887) (lf 4501428942933745877018) (lf 3252619) (lf 4228259887))) (node (node (lf 5436219409) (lf 35738356211743) (lf 7584161895) (lf 10200743943)) (node (lf 1270031589472165906) (lf 128107668906181) (lf 140203907735787) (lf 15436447846)) (node (lf 30239321546787) (lf 1744981) (lf 7986667575) (lf 126458199326806)) (node (lf 35737416622121) (lf 105181121517887267174711324) (lf 3211543) (lf 35737416622121)))) (node (node (node (lf 319495) (lf 417827) (lf 53332555735073) (lf 3195197)) (node (lf 117108525703317) (lf 4362477601) (lf 1080992019110461608) (lf 126454038577176)) (node (lf 10805829787) (lf 6241755205) (lf 141303419347177) (lf 14227767360)) (node (lf 26940786647049) (lf 531476438915268630) (lf 2089087) (lf 26940786647049))) (node (node (lf 92919001391241) (lf 135802505339063) (lf 15772459235) (lf 3244363)) (node (lf 117658348617879) (lf 125908377247941) (lf 132507057873125) (lf 126454307012636)) (node (lf 53330676293661) (lf 53331750395977) (lf 811059) (lf 117661166649416)) (node (lf 15772016811) (lf 123709622509721) (lf 141304359002337) (lf 15772016811))) (node (node (lf 9961593105864873607174) (lf 104465551409306) (lf 4353927054535982366758) (lf 3244397)) (node (lf 101715631349909) (lf 40136939708425) (lf 9298240007368016167116) (lf 131952670539816)) (node (lf 2617548835) (lf 8855378520966094717072) (lf 16443547861) (lf 16912449615)) (node (lf 7449600047) (lf 53332555817045) (lf 3326211) (lf 7449600047))) (node (node (lf 11879456905) (lf 69823216672815) (lf 57731273269289) (lf 524295)) (node (lf 1286173) (lf 8560226109437932765320) (lf 140203773485287) (lf 12214337590)) (node (lf 30239724199971) (lf 46734747664404) (lf 16577781975) (lf 15302656096)) (node (lf 62126769446953) (lf 69825498701911) (lf 3244315) (lf 62126769446953))))) (node (node (node (node (lf 1351817) (lf 11216124835161333678096) (lf 105785658223678075989245982) (lf 3326241)) (node (lf 7674638256168252833928) (lf 12819292335) (lf 132506789404901) (lf 17046683655)) (node (lf 720662262378037388) (lf 745549) (lf 9372026984762365821102) (lf 117659958689846)) (node (lf 100617059377319) (lf 1098997070630109380) (lf 8389615707) (lf 16107995248))) (node (node (lf 40134926016521) (lf 417829) (lf 141302345490649) (lf 3178821)) (node (lf 30238650343447) (lf 811075) (lf 7449960547) (lf 11544002588)) (node (lf 14966579355) (lf 15906480325) (lf 9445818464107209818288) (lf 16107044928)) (node (lf 101716168335525) (lf 122609976533143) (lf 572024230804963390) (lf 101716168335525))) (node (node (lf 95118293082253) (lf 9076653869361651925158) (lf 8707908163813707907236) (lf 3211601)) (node (lf 17593863946260) (lf 1630279) (lf 139104127639725) (lf 100066832859176)) (node (lf 87045020344130017658339344) (lf 62128917192721) (lf 2007251) (lf 138551887888456)) (node (lf 792728653582860428) (lf 123709622395033) (lf 141304291786976) (lf 792728653582860428))) (node (node (lf 113261375897744) (lf 104465551409306) (lf 9076870068535266394310) (lf 3260783)) (node (lf 119309428007049) (lf 468414498119122952) (lf 62129856897071) (lf 13423181896)) (node (lf 11611218085) (lf 5704933395) (lf 974935) (lf 15302557780)) (node (lf 11745452199) (lf 53332555767837) (lf 3326217) (lf 11745452199)))) (node (node (node (lf 1613965) (lf 97318390276241) (lf 140202699612375) (lf 3326245)) (node (lf 46730922074131) (lf 17114325151) (lf 132506789404841) (lf 100065759117336)) (node (lf 87971467526284) (lf 12175328519692063703106) (lf 62129856716849) (lf 131953610063926)) (node (lf 100067236446375) (lf 1098995421161226388) (lf 8389501021) (lf 138553901154406))) (node (node (lf 9740205152083120300038) (lf 34638307581975) (lf 1153045214564909216) (lf 3211591)) (node (lf 84022336846697872777953286) (lf 1459212463857246274) (lf 16040943787) (lf 109961632350236)) (node (lf 8191210140627843104918) (lf 778319) (lf 974947) (lf 14362001475)) (node (lf 8560118009301034123428) (lf 9076770979996205891734) (lf 141304358887647) (lf 8560118009301034123428))) (node (node (lf 112711552966797) (lf 9076653868811560468630) (lf 1892455) (lf 3277149)) (node (lf 84122774184073) (lf 98531217821735768159698950) (lf 139104396091597) (lf 11274936360)) (node (lf 123705863954585) (lf 123709085556881) (lf 2023603) (lf 14362001487)) (node (lf 1062946280693858444) (lf 1008925627771322520) (lf 3195139) (lf 1062946280693858444))) (node (node (lf 5435957257) (lf 173731159212060) (lf 9076870068535266164902) (lf 3252619)) (node (lf 7969822186296669536392) (lf 119310502125765) (lf 69826438291503) (lf 14362706006)) (node (lf 125355869667493) (lf 14698586323) (lf 8523800631) (lf 139652204838996)) (node (lf 16040452263) (lf 68725718556749) (lf 3260687) (lf 16040452263)))) (node (node (node (lf 882795696851353736) (lf 1080961229026295952) (lf 9371954918370892693662) (lf 3260721)) (node (lf 5704458261) (lf 4362592305) (lf 128108474212521) (lf 116558433779736)) (node (lf 4228112407) (lf 5436448837) (lf 508967238012370992) (lf 13422362688)) (node (lf 26940786663461) (lf 531476438915366982) (lf 17181942004) (lf 139654889193596))) (node (node (lf 11342651529) (lf 531454995955236886) (lf 7181492323) (lf 3342663)) (node (lf 118209782161559) (lf 125908377215173) (lf 68727060930637) (lf 117658213859356)) (node (lf 53330676293663) (lf 1827023) (lf 1007699) (lf 17046683715)) (node (lf 8560118009301034107016) (lf 119311441764553) (lf 1153061708849987774) (lf 8560118009301034107016))) (node (node (lf 385055) (lf 12416516248) (lf 4353927054535982596166) (lf 3318163)) (node (lf 119307817394327) (lf 126458200178887) (lf 139104127590573) (lf 123156577386536)) (node (lf 123705863905425) (lf 132505178546321) (lf 1108019663920054450) (lf 15435874383)) (node (lf 7449485359) (lf 14967070931) (lf 3260675) (lf 7449485359))) (node (node (lf 10805715085) (lf 69823350956087) (lf 62129454243913) (lf 11274616839)) (node (lf 10671595675) (lf 128107668971721) (lf 132507192090799) (lf 16107536496)) (node (lf 56627600613411) (lf 51132995510293) (lf 17114783975) (lf 131955757547606)) (node (lf 62125695688745) (lf 1826911) (lf 3227927) (lf 62125695688745)))) (node (node (node (lf 581639) (lf 417811) (lf 53332622934096) (lf 3211583)) (node (lf 14295441557) (lf 35738289045536) (lf 1080992019110232232) (lf 131951596797976)) (node (lf 10805829783) (lf 7315497029) (lf 141303419314385) (lf 14362001472)) (node (lf 468400752277372964) (lf 119311441748167) (lf 69827243663455) (lf 468400752277372964))) (node (node (lf 110511187435657) (lf 105015642742935) (lf 15772475619) (lf 3260747)) (node (lf 117659959279767) (lf 14295867589) (lf 139104396091627) (lf 131951865233436)) (node (lf 35736342700049) (lf 62128917192781) (lf 679987) (lf 123158724870216)) (node (lf 128654538801323) (lf 119311441666201) (lf 141304358904033) (lf 128654538801323))) (node (node (lf 1302673) (lf 12752142506) (lf 4353927053985891008550) (lf 3309933)) (node (lf 101715094446217) (lf 44535120453641) (lf 1957999) (lf 138549740404776)) (node (lf 6644080675) (lf 8855446076609906966672) (lf 138554908639444) (lf 16913129596)) (node (lf 11879702699) (lf 68725987057755) (lf 3350935) (lf 11879702699))) (node (node (lf 14026940553) (lf 69823216672799) (lf 7584161865) (lf 14227767303)) (node (lf 2214830101) (lf 8560262138234951729288) (lf 131407411994799) (lf 109963377180726)) (node (lf 56628540137507) (lf 414377900465750036) (lf 16577781943) (lf 126458870415456)) (node (lf 62125695639569) (lf 53332690001951) (lf 3178785) (lf 62125695639569))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b42e8805c8bff17fc02e45dd912e0dec0b1836706ca000c20385dd0c4a196231ec0910b2212d4114830f0c7a18ec33786730ba6180400188b702ea009c0d04903883e0b6c1cb4901814621ca47fc43b0afa11c247ec4df08e123ee02e81470bff17a433885fe91f315f423448f7899a05a422648f58e5617142d284df0a4923ce24a87228763125c22643ab875615341d848f1839e12b40e348ef8afa0b441d848ed812e0dea475c5cd0c4d23a60fb81ff0506219e433805c8bdf19a42f748e7872a116a472c59102c212cc0e748e382c2225a470c1610f61221e2b1888691bf086c3dc48dd8ace15a438347bb86ae1eea46dc36306f1236613686aa91af14dc2c8444782d210ec22348078492091c05a880690fb158c43e48d581460e62469c555075923462b4870c8f831f0424284790db51f063e086cc919f0264446429385220a4c03348cd816e03c2465c22504c111362268545088d23261b1839a918f0d0c28c48b5887622d2462c0a307ee0eb2461c55902d61112460c0470066059c04381c7069e22fe0dd831487f30da41fc8396917b160c2d348bb808e22ea41ac549105e20d445dc151021d172e33885cb000518ae337862a917302a437e48b7812e02640a345118e421c9c2c687230aba172438e851107ca0d8c2b385430e361c6438a867d083e109445083f707fa0ffc04b809101321cac2db8271051a0a3c14580670dfa01a410d8233028e180c302866f0cd2174c2f7800302fa0172288c7230aba1c741f287190e2a0d0c19f86390a2222dc36487230e2e125c2ae871d07ca0d8c38c8715067e18e42ae871d0a8a12cc3718169088e0aa41bc48b78e46157438e83e506c6159c38c87150902223404b809906f222dc18f84b511760fe445c830f09be18f428b866f068618ac15648bb8b52107c210811106860d1c15681470c5219cc30048b98a860fdc1fe85b30e5522de1f2851906860c5c31c45e58cde179245ac57709f2119a459c3af07620dc420a48b18ab60f361c7838906da0f32457c26b0e55190e321830e915b12cc2cd48ab843608da454c34505d11f96125824903da1f92049c09301990e4604b80cc87130e242a38390914f0334115802102c206b2452c0a3018d228e21b84390f5922861f2837a9137226c44fc53706f5227605380a50f65226e1c0859105522266259844a912f08ac29f837a912b02a42ba823491270e5417447a584061e9402e45eb8bd60172448c04f0399223e26d8874911b0d8c1bd488b890e1112444c3430849221e2b48712910b18f41874883816e0eba440c143018d21fe01480cc90fb15943c8487b816e09441244879809e043a43bc09706f918fe32785d9861e176431f4875809e073a439c029019121c60dd81cc90df05ac0d9800908911f0e0a787c290db10ec2be82d1091211b23dcc5730f7121ae24581ae90d3006c00e8236850b017414288678bde19a431048658102019a431c2bd070d21861b7838e90bf10ec15b8489089121762ae816b0586112242dc4bf0a45216620483710751215e10d823490ab0dbc1c3485384ee169a106c20d00cd2146360826b0d551e6e2ae879a909f12f421e8442909b027c1c6484b80720ae417f46398b2214dc2c3858506f20c3c15686390ce2189a2e6c5cd0c720c3a424c0b705a20eba423c4e507fa14b2422c235046602ac0c0817f0f65210e33985ce908308041a38518907f0b5c24882d2907b09841ec85b8907712ac28381f103d6097a41cc06d00d60a7a2d5c12707b210522d4c363073114b62d5852d0b5120de29985390b4d20d62a48047105d20ce0a98720906308240d6482f904e206403348278372209a410c1b9104120b615b844290570b441d948298c760c3a413c28704bd1ea614687a8904b16f4411c40d0af216da410c0f700cd207e04e881d8ab60db41c5481b844a206607b828904c1205e2ad838a902b0ff42d34813823a1ff6130826502421ff2408c28b0491203e0c38287048920360a98353078e10ca405c6b90d821b0c2de87e290130f942124807830e019a402c26b0d41200e13586f8900308440b481b68fff09c413047fd83d2019a3fdc43b08851fe626b84448fef0c9c2c947f587b60c523f9c4f90b6918ce33486328fe30b442be83ae8fdf11942dc47ed8aba0adc22447eb8ad21fa610d8232849b153c12647e783c61f9609080668fc7156c2cb47e18af20eb23efc55909ae16523eec169092e06c23edc3e707011f663a680668faf0d8c1be47d58b7a1c8207dc12701f5139e27384e10fa7017418785eb0ce618ea3e8c551070611223e7c36d075d1f361f3813d08411f2e21d848b08d11f260bd84588f8f0db41d447c584d61d1a3e1c15700cd1f0623d8742805f017401785e90ce217823dfc0f704c11ef62b984590a7a08da2f9c047039d177e02e85df0be51eee02380868f7305ec11947a18ae61e823dbc4cd08891ed61b185408f67000c02e85cf0ce617aa2eac0030baa174a3d8c21b04551ebe26485928f5b000c18785d30cde18f21acc359042a14a23d5c0030bbe17723d4c28f00cd1e9e02e82050f4b17a433886148f4705540a680668ba317ac2f685d10baa173c2fb800302ea02ba3d0c17b08b214f4119479f8302139c22c479d815a0ffc13a83990a7e08d21f5c33f07d610923cdc2b7070d1e663c284750f0d) (ReplayFast.packedGroup 6 0x104e19b8412882f0cdc20b4509867214222d5c3370b5517be2be82d108cd17762fc85d38bde01722e7c003108617d2229c57b0b7110c62d2851503ee168c28a811b03fe0ec6433828086bb152c2a1844a84bb173c0014203806606b20efc4e50b49070e0bd81a08383144c28c84e303fe1f4a092c3e50b2104861f2889680f301e446c410381021f9a03cc10300f20204092871b120d01e646c812500f2242c38d81030096042c07c8315021e08940098907010a0ca40e0825e80f3236408181e304e2049438d858d05160a24395863d00ce158c2e18079010a043c04688bd07ee10c439083e511c6174a081c26d0d56070c092871b044a040c1f2872102aa20ba081c12504061a4413686ab0242242c11281c30e3624140b084510096098407c8103062a0c9c00b807b105d04860e1812104061a4413686ab024a1c6c14582870e56019c3d1858300ee1c841f288e51209070e092871b04da1aac1d882251216077c1ae804f03860c5407c825c83bf114402581de8763049438d82870512019c023845306bb0044087420b8fde093a101c203024a2364112871b02a220ba101c8d90337012c331412591b21bf40cd8255024906662068353077610aa092c691024a0d740258639010204c438d804b012e15a41c880c70f6205840cc8727040607340dc87a3042e1c841f2842507020d0c154871707621c8a101c71b0382098c07c82028333029c0548131012e086c38d87190e2a19f4108820b0d921e8c011816303321c8444e823307ca108413e85dc8c731c6c087810b01ee03e400880130c7207340dc81bb00ce0c5431dc085065118e607c871b0405174e38d863d0e4e1c6438a867d07ca228429b8591096612d425b81cd0f5a06e4364820f00cd0d7634880970e361ec40b084510966012c0e381df03721e8c39083e511ae22820efc63b021e042c0e380f9095a0c540028325010d049638d81df03c6049403380470102043c08580f904b200441ae41df84e21a440ef8131012e086c2b4823307221ec40b88199114e1b220efc69104e2025c10d85690e361c6438a867d112a08cc11a87b1014e02940b08453009e011c3d4872b0b0622f41fb85d307ca077a2e9c59106f612cc1b081c904b206ec3fa41df82ba0f8420285d50ca5066e37e819b0e36174c02587190e2a198c09888330102052c1f280670c7a077c393880911120cfc391863902da12cc0e646638136043a31ec2130416019a2e9c71b0ba605440a580670372098c08281c702da1c8a2e9c21b0e36185c31e81610ba608aa31ec04b0c77042c41081c68c2f026c45d45d3811a1746025810e88a3012c0e7442d807e1eea0cdc19b0dfa078c38d812500ce011c04088bb0216023407c82590f6205841aec1cd04071c8c26c84c50629049609081250096042a0cdc6fd03361c6c2c6820302a605443d485c4840710b437e819b0e3617441ae827104061bf2183c3f70b4d080e2c685c30a161cac2c184190182086c2b487190e2a19f41198235117a16942c880a307ee04640ed84a308a2080c36487b902ea13c433286670cde19a42e985f70caa185c20280b1060e02443d646178156000a2e8c71b0b1a17141aec35d0f5110b62e886fc86ab0d5421645d187ca20cc39083ef07c2066c138821b0ad21c6c38c87150b1a08cc11a835d02e2028c3d4872b0b86160c45e85a50a160fdc26f81db08a2080c36487b90e4a149c25385410e460d8c21d848711f21c7a293c30f09e218ec339866288a30f1c1a9842c8407137c0b8871b04060ef41d5842d05aa147c2be83ad0aa211a2101c4df02e21c6c38f82d306c6150421a84510e4a123c235419b8a4e080c3648271043615a438d819b026220cc0a981510f521cac2c185910f72169421287250a1a185c393419b8a4e080c36482710182086c2b4871b0e321c5431e8233046a0d743d4872b117a0fdc21783c7077a1c5c38f84851126066c2e8463d8a4e080c3648271043615a438d87190e2a19f439087b904660d7439281710f521cac2c188bd0b4a0fec1fe84010b221c7c25186170e4e12dc240850d0f5a1094391863d10da1c5a30bc72b0b06164425985690b1a23d424387228a4f0f94419872104061b24138821b0ad21c6c119823506ba1ea439588bd07ee10bc21883c7077a0cec38b871f090a0e5444982e503320ddc3d8435d808e22ec229808d11c1080e101852708320d72293c8c104e215a438d87210c2e04c40a88121084a1ea4033833b0e5607c42c185a50b2212cc28685270e4d185e0b3804b08a7042c12c81c684072304138891301fa086c2b4823302ce05c40ca80c10ad206b40d78021008211cc47987170e4e1c8c1a1888910d6107c17481150e4a114c3cf84550a2e01c410181470c2e19a430248c187ca244c1aec8330e4209c42b4871b02ce0d741fb812d117a1cac146840b1182019a1aec42f08620f1c07088bb0212043c07c8259009e072418a84c106b9244e419872104e2086c2b4871b046608d40b38171035a06bc010803d008211cc38b8893117a1ea4395489387ee10bc21883bd0676224c38f491187ee0ea2487c58101720922486c0b701d5242e11289098376097a483c225105d241604b8896916f133422647ad912e0dec0b1836706ca1eb22e8c569043621a41b188db111a024411481a5033e009c16e81790736)) (q (ReplayFast.packedGroup 6 0xee43e749e3914a093a08fc0f3023e03ba08dc1d5084a108403a811b0bb527862ad85928fe716ec2bb87f293bf121c21d89dd8ab2110a4edc4cf0b352766279843f08d1275e1088874916b121c45a49d5881a16fc2d9482d8aba20b24e9c4f90aee16cc09685b493a301bc0358422939f197c1cb4895843622524e6c2c90739272e0a080ca9393058422449c58ae602a416489c490d70b4443549c787ca10824e2c2370a7e0e6a25cc4b90195270e13b856f0fd1270604e8388937f0f7c4424403880615b427285a2937b09e413d87d2937713a427187d293730d8c04b88a0936f001400881b2815f022405749b58a6a1642095c343084502ee1d783a9025602ea46bc1df0a6a115a287c50f10ce16242d24321853e14b440a8137028a13a4271858b0fa6235c4338321083d26ce1d583af11661554096890e93630b2422e49a58b1226924d7c363072d26b641b8232935709e40fc829e8117022c05749a986da0e1a4d3c4e503be14b42c488a6934b162c3e949a381460eaa4d0c02103e606b24cfc53b08ad26762c585a290cf0d1c433499b8592115a241c3430906145a4ccc143053d265e0fe889c932b10ec236499381460fdc413499184ba18bc165498f83ce06fa4c6c56f1319083610a820c931b086c13b8234931718c44424989813a0e2a4c3c3870027004c1c542218442088c12e438d8aba0adc22485450aa20e324c2c17b0345260e2b683fd0b4526061c0891d05561f4a4bfc08d114120261a381411011139e2538540867f146428a8347067e139a4bec111023210824bdc7450eee21b43c6465f8a76116a25cc22f03450c3e25c830f0cbd18fe323834a87e318fc1f8497980520ba21f7c3ef12ef12dc2c8497586560cbc20f4973818a06824b8c2a505420de233dc8690cf525be19583310a2525b621d848908891a0e3a987310d061f4a415c57d1055212e119884b046925ae025801692d306940ae81a292cf076c0d149658ebe0c523a6c74d0629258e2ac87ae9127257c4494961922a133c393475b89a2136c3ad495f899213543adc75b0629224e3c387551125252e268894a92bb159c2d4495b8dee1324379495983fa1b8a4abc27f04fa17aa4aac117018d254e011813f0199235e28c88d7068e17aa496c92d06f6192e4a0864a92a3006c00c80ca8fab1f54395494f86560cc428b494d86320c5c1c0494b89ae1e1a4a4c1fd053d251e195832f0845251615687d692870cfc1f1841e92830dec18e837c8c97176432783f2880b24b42f485d30c96195420283630fae0dec18e83f2927f04041bd493d925a101249dc2a505420df20f7c57d091207ba49cc72b0b761c9a49bc6fb0f1624d626b89338ab2166a498c1fb027e0a7a497c1330232031a496c36507a60dea495c3fd0165173e1b183670b9e02ca494c5e90bd6189c12e836706f60df418e82ac924f044c08a85a6924b0cc419785a291af146428a833f11ad1b463688314924705c447e492189ca15ac2d1491f8846143c296491d86ca0f741bd491b8a2e106c29649198566122422149178986166a48ac71b0629244e00d8019019123e620080b291eb09e413d85da91e70d2c2e6864491d312ac20a48e5828604e435c47038e060c52471c1ed032107be168843b10da119c0f7818e91c30f741f1864291b30d1419e88a691af138c31448158ada20520efc56b03bd23062ed8631059922fe2688598914f0fec20087d29147008c0a080cc913b00a424181a4912f033406380230fcd224e267831490e30d9c1bd486b87560ebc2d7886a8cd7017433584f090d715442334867867e1f4a430c55107510dde0148483068621fc17583770849212e0bc884a90bf0fdc2db484b82ea1f9a422c57709fa119a421c047038d20fe2ef86589077083c104806689bb0b0c00a84dd039d20be1128245049220a62bf8190904f0eac1d6857d05a920862ae8813887a155a407c03f06ae021a403c21d043e1752339c2250516097a338c033010d19be2a782608cd3157422540bf81e603a41dc80be8cb715242aa838e88d711ac2a5846e8caf1d3445f46418396130418a46258e3622fa19ac335107d0b5e19a82d685a70cd416942d5866a0b52167c32d059d0b3619682cc85970cb416542cf85460b3a166c2a305990b2e15182ca8c471894311461b8c4a186a307c6250c1d181e31286068bf718942fd45e78c4a179a187c657061d017632b805c8007195c00146358cae18d22ebc6690bad182e337860a8bef19bc2fb46318cde18c2314c67310510976339825c8c3b19cc32d45f18ce618a22f6c6730c3917a633885e8861f1904187405d8be201722f4c5e900b9176e2f6805c8007176c00145d78bae000a400c57110891fd60fe88e88fdf094440347e7803622723cec5750f39149e19885268f770a9c4514339867220ea032c065102500be00c802e888f122c22347ad878a212a3cfc4c710e1199e11288268cc708944074639892a20020c2c01d0309060e00e8182815f006c057434b86560d2a156c2a1055913c619884f0880f0cbc2034405865e1012157c2a1055d00b600c802c8057006401542cf803e0b3a166c01f05990b2e00f82ca86930cac1a440b3803602ca058c01b0161114e14584528a0b157442f435b8ab62182199c33306b50d7e199835e882b0ce42824337866e1052283c3390a0d) (q (ReplayFast.packedGroup 6 0x2112548c9350de91cfe21d84890ab214cc535409381261cfc51c4a8b84d61b7a39fc73f0e461cfc0498a0694d309ac3c04a0784d61e2244ec2b907111cfe049873f0fe71e0413587208e7f15742b485670aca2a242b0873f0e4a1c7c37e843b152d1cfe2b289570e7e15742b485670ac210ec44e836d0eff2a5451e473f8ace09ac37587788daf02841c440939512156c53480930d921b5c36685650ace15a436d86d50d8e0db439f86dd05161fca39fc14302560fdc13486a50b361b1426d84c707b61b42049ca690ab62a240498a070aca1c9439f877e940f024c5348a890aca1f04392877f15222a2c3c6409394d22a24049877d151229a40498a070e45258639384bf12c1281e2ad873f8e7e265e2dd85968e7f1d044f487870452265a049c0c115261c8439f80290586024c50386b8952710ec2b485670ab61584549871f0dfa2a5e1b68a95844a155a549ca8b01822a34548874513d2023416188b09523156c547c1fd118f166c49a84b3118e1b9a546c48509021d1244ec2d30e7a22d43bb81fd113a08a44f44a8b8b76258a534ca690aca2a2c3758784951729a41db836d0fe2028c37587230efa050c063808d103929a62b285670eea1dcc244843b14d220b2544c5630e56158c50a44fb852616dc2da841109f6019a224c43b02d21122543c171150b09c41224a7586de1b4242fc85f025528de21283d3080d1ede0b4843b0f6d1bae1b68a7482531bac09444d38dd6134a432c6eb10c926ce37589b2841b1bac10643158dd60c5241dc6eb1075040e375810285271bac14947a98dd61ea23f7c6eb0fdd18f6375863c8fcb1bac3f248b38dd622ca41ac6eb10691f0e37587c28ffb1bac3fe49078dd6241a033c6eb00cd1e8e37587a292af28dc3c7403b80760ad44ab4a3d947a1c42541c8030dc52a0626c8a7c806b00d415a834d060529fe05082bf071129f60b682c108992146359885094f71bac485831494f30aa41c4400582ce06c40048005071129de03f8085036929d61db879a88131024539c37107b529c62ae838a812704e40494a6f908a1be4266879294db171c2cc4a6b8dda24d43b34a698ee6135c3774a6788420c642114a65908a166a531c0a31393089412545338a6214cc04b887704560aa44e44a61859211da43dc581044a21ea52fc201053d2976037851694b70d0c28b471b85920e5a375c71b0dd52966025810c94af02641bd4a09848e28241224a558276108249fc15303351d7e07f893e8dd71bac3af4a538a6e2482528c3fd0f99293e051839c949b14d422c4a4b8ab6166a524c097110121864308470948f05142ef461582f608c2228c16708a1081e30a8206948b031c051882e8eab088c05282368e3709ac38d46eb8eaa15642cd84d70dd5229e2c488a6825304a4502806694871d9c04b869a847304c414f4231847214cc1184a41812e0482297c53d0a5e08ca462c8c50b4d246e48d829e947f09743238348947b09ac37e4a3b8f1209ac3914a398dbe09ac3644a3784d61c9251ac8af0f2d28ce4a48792946309ac3934a2f8b062052320c29f02862012269c1cb09a619022d0c027115115d623e817b059215d43dc845b08ba14ec2d08396811f023c438450d8a1a13a4212841f0282229a516c58b07f6168c286841e8a5314a41928524945703e40854a298b4e07742d14445897a1112513c1b9038d289607c8260895b12b412f4a238086043a510c1630ba9287e2068a1d877a10ba50dc11102f217fe2ff8148943320dc3dc4295843615cc0bd8236825b099409682949417134c2608964940703e408644f38376130427984b087b703e41ed450f8656143a496c93b1259137615f84dc9303009445445cf854a173a424c58110910c861fe8320886324942184929927624a20e0c96f03810dfe1bf8980880b0cbc202433f929e0cfa496c32f1259046e4a3811a89bb003c26e48d9865e23624fac56d140526ee19889ba90cf0cac43348a7865e229a4cfc571133d27ce0b58a0a90d715dc43544038b16100a2e7c01b0b9d21261df884893af134c4eb4203841e080a4efc49713e9275624b89f2923315e44ea48838b02220a445c43b1115019621d891880bf017c032495f8992277a48bc559122d1d6e263875a92b7130c4af48459296256a21fc43f1089285e37583148ec71d8c18a4a1584d624dc3cb429583d20a52509c0a3026203b2508c1bb04c911de1a1847705c90f5e2638598838b011400a81c506510cde09683d7066d283e23b82c9133f267c1cd4a0d8a96150c2224a0b892e0aec4fa835f089926560c5857f1329080e0b38202941316040914a07814222c24cac48b132928161128187050e091a1a2c345028a1092501c3fd102a14dc1cb4129849604a41234a018d4227fe135869093fb160c2d149fb841e00cc0b381b693f3197c1cd49f786ae0bf24fac03b05760bf24f9c03b02d606da1afc32506bd27c62c181de93df0f941fe85830b22107c286898293db19141a549eb8c36190a4abc2d105fd15be2b789570bd610042d3437f854a0a841bf49e9828621fa091c1230179214e20585b68a2303b400280f0835f1c7c288872880fb06bc03e81b28d6709b41348728849b1acc18a4245849a0912414c56310a5063e414818e90cb0474432446f8afa1244168846e91370f9444d49e7913e16424f2c0b70b02) (ReplayFast.packedGroup 6 0x10ec243895f0bde148c29287f7010a0cca458c037110f026c4b547f98ab205a43fc481d82a2019a3d7c18b0526019c2a9842d8a06024a109c21302a210b227dc4f9090e132427d8523010a1492176c8b50992257c16982ed15350a4e14987ee8caf05ac02180168a2300c4079403f807e14422d7c03f00cd14460a880f289fb07f42414335891621ba11dc0370a2203bc08180110359085645d8906821716f42d9409388e20cd4234403b88fe0b92002c00500761594468403b800a21f411f82150aca0c344ab4005800a00ec2b48a3c807700144438215012603042b085bd0ad222c437e840d04d216cc35486e109fa165c2cc854709b60f6c3814005842a024c2b180c10ac2042c51a88b10516214454180050a5210342dc84fd0a061e8c01d826b00f100ee5418851044a241c130804b0066083c07c8087069e2592002c40d076a1f1c1b6803b0316209c05c80050b720a4c11d8202800b140c2308067041e0012085c2150126158c060810b0b7a1ebc458410b8e5609a436186fb120e05541078047021603e40b386710f3e0d3c3b142158ad225ec04982150e121c84134826b0d721e042d786f0842b15a42b2897b01260854392870d12ae09a435e86f50b5f0a2c299c22512161246130890701f2059c10782ef911e0c5210ac56901260bbc51e818b042a14a404b8569147a25ec29885611526025c24845298e3a11be135876c85df15a44bd809301820bbc23782550dc21ea44fd848b0e1511be177828b12f50bbe2b4864712f6024c10a82ef012614a423787228a53025c049818b12f61584248c14313c511be245843b0a650bbe38e82690d6a1bb4112867304c203e448381670cae083c26d85f2847f15942b38774842b15842b285670ad20854392871f0dfa0db411f8722842b09ac10a403b86da0edc1688491075210fc207803b06290ac61c582ef071d08562b485670aca25ec049856105621c9438f86fd0e52062c2378727091e13e44ec821488df0ac4049897b0e521c842b085650e4a15a437e85670e3e156c0c5846f0e2e0d0c23f859b0966144c26f86e309b6131c48a840f08a511be2ad836d076e0b4423783a90b5e165a158c97b0126030440e82b0842b16ec27d85b3042a103c2948314903b15a42b2856104d222c41b68aa1103a062c24784f908d62ab41d3c3a708a522c62b38565153d202e554878685632a941b685690aca25ec2b1856104d22a8440e82b10f02202c378855b0516089442fc59b04c2242c26d80f9062920763c786f50ab60a2c54a893512161102158c97b154a0ac40a1856904d22a841b6809301821584553818b155e023442f87930d7e1bdc2ad881d155a166c1d183db0eb5217e2b088b10b921d1c145885e9163156c37987410d7604ac458828b07ee166c19383db14f52a861b687110d521b842ad859b09b6131c5508702955f050c0c589e2863b0c741724aad85162aae112824e93c70a2c11289e2955311fc3a04aa7891610ec42e42b182860db40498561076e2aa41688491154e0ea421f808d081e0e241c582b10ab62592554c36d0ad215942b0878f0e1a1bd4375855b0516242c2208a94954f0db41db88a50fe12a962b3856512f6024c0608a9f8ac223743ba818b0516089454f82609543103c1ed4a9f8246093a4bdc56312f61e2a53cc0a3149125ee2b1872b012621f4245843b12f61dbc13587970a671564299497b90fa10ec049848b10b9216e26d8598902312143a0473f94fe0c5211fc55d08762a52049c23f0d9209ac11f80931512159c36a85690d8e1b7c186c5bd0f5d08fe0498a890182095c11f830d0e3a025c39f87170ad21bf42b0887301461dfe11288108e7f159c38f83bb0ac210342b2872505a20ea42a38551061a1c7439184890a650c362b3871f081a1594392856106da0ed43e387e1058e0b44051871700521214439808d14f20b9a11fc26b0182095c04984190efe0c342b385651512158454f823f0e7e103442d87870b6613e43c2485b8aca159c39f8a9f10b6258c48c878e90b715942b3873f153e15a438787af8516208a39fcaa10ee508fe54480930182095c20c877f061a2a7c2b485670aca216c11f809307762a24206873f06a610aa3c6c2690d791cfe04980c104ae10643bf830d0f0d08fe54f823f0f1e1cfc3c9423f877610342ac88230f5e0b643c6870f12f608fc477485b953e159c2b285610ef21dd43bb848d09f20d4c42d85b31536102c32ec4cf06290c3604b85690a6215840fe848104d209ac4a988ed10ee2504186802910e6068c0518171139228f4323c70b07e724d4370430d855a17c431586470c9a19741a483f30a320c3425d491989f22462551c5670ee52a861698775116a1dda54fc5bd0b7e1e4a3bfc26b01262a243bf87890b7a1f8c3b3477f953e15a42b385650ac21db43c787790aba0db421d877e953f16f454ec5590b2d2a6e27c848d0a45024e0498a998e4229a454bc77d06ef24d43784093812614c41bb871d012e2914549c8a10e51291639189350dc50dde2b480931512030412b856102860ddc36986c7012e0894452881086ef0ddc0a1856901262a24060825704d6200c51e876d012e29121bbc14301260ddc54485690126030412b8767012e1c2c3798a458516199c522473f85a222d21bbc56515221cfc2ac814314d624d42cd86e706ee)))) (q (q (ReplayFast.packedGroup 6 0x166c07c826f8a162582029c0fd01161c8439586c90e2a1c64227822d00a6118c16c83bf0e3e0ff446e895d059a18bc31b80db0c46162440a8a29022e0a020c2c5c70b2d014e390872b089e08b4060805305b20efc38f83fd06c623744ae82cd022218bc31b85f10bf602bc4a0894480a70dd4390844f045a0f2438b8393090a09bc0298071004e16844b48185034509be3908717090a1cac391843b06ea0f242bf822504de1004089852d117a137c39485590aae0e7c23384870b8e1c34393426f890a1c5433e87190726113c0a386030c02181430386310bda174c167826f0e52160c0928a2907f6106c17282ab100e190c27684a50b4a15040ea81d906ce28840cf426f8b1a09ba045c08b1315184e42986f0830b061416786350c25262e13486b909f61bc206dc42114ce0f74314408b81b60f141df808b0c77214413486b50d861a9c49a863a91bb0ff44d748c1865a2302045c0db011613ec37d408b878a022c37682251032199c04d88bb0fb1022e060822d089e0b641df84fb01152326549877690fb0a8c4fa872e894f006c00f88c90d010c5e1fe881513ea236c20f85890b160b3418b898a81171bbc37286e907fa0d8c4ae8397059a18bc31b86310bf621f42108a6707ba18a42c48983102a129c13d808b0a8121f61b18137053202bc40a891d1282162444240db81b6214406d84ce90db09a435a886b90a61a9a2f7c5ef0b2d1b461fe8345083e108419e829d026e0a6440a89f50a5a269416f8966899f09a411fc6bb126a1a9a06dc0db08c608942bf85291006027402588bb021e035c11f40db88c6036a20bc6d30772156c3f184170b36171c25f84cf0ac21b42429c55b0ff31f8c2f7c59b09a2171a06dc2250afe036c17e85ef016e034c32e83c88bdf026c2f740db844a206407080e501b60e943fc865d8ab61f8c084859b0b8e03e425f865c8ff31f6445d86ec8e1b16541a1886a88c7026c231404d809a043a231c70d01ca0dd41e480b708c51f864af85c70fbd118e1128a2308c51ebe09b84208e1b0dd41e480b70bdf08942f7469d92be132444545ef8afe0bf4125824901d2063414485ee8c771dcc52886ba8c2f1b543698a510d490bf606b82fc8bdf00c4033456186de0f6a299c2590211140e0a88a2288c70e9440c8066874b15fc0c68287049d0dde07282fd82a21f9211fc0e50fc900d6003801505f9001601a823f0aca15a438680050d3a02dc43e856106ee09443bf4377806a159439280350aca08fc2b4870d000a1a7405b887d0ac209a435e8aad0dea241c0308190861b0b1c1d282e9004203a201ac569006a0c3451e4035806a118c28180b706ee278a281c30d000a280201ac30d006a28e2231c567061a1de41f9c26b0e3d0c361868569006a1b1c385843b09161fe4370437785162a2219ac5490aa6062c19a430d95120a2c1868377016e00d44f186c904d21a9427d86c486ef0c34544828b0ace00d436a818b04a22a242b089e3016a1ebc10186ee861b00143488a890516001401a868b04d21a24299868c841715642f74035951215a4002803504160ddc1de868f061a28021bbc20b006a2a242b480050ac20ddc34886fd016e118c394826d0d560fcc371446386ee1c8c1bb820b006a001434883bf0e2e21b439043778ad2118c1bb8a8310a228f427dc617120d0dde1bb85690e16082c01a846306ee2a242b080b715421bcc1f9c77f01c208521bbc20b006a118c1df85610ad22a241f9855909f60ddc5478a6488c709a42b085691512082c01a8195000a095c3478a010d121a343bf828b044a242c13083a3048e03e4229831508c6136c53e869a8417159c021c63b0ee500d654485690ace158402180350a061c7c37e840d016e1f841d585550516082a281c0430ad2140c4298a8d1479214e2b388488f8716f43e18a1e8a07010c01a8a890b7a1584429840d0b66140c3e1842e90a716f42b3856111ba1bbc1eb828b0b32214c49cc4db062900d601a89390e452a3605b8a9e927324e401a80430ad21c2c5468aa184d21aea546c0b715361bca4bfc699150524e601a8aa2909b0854377484984d61de234cc09d042900d634c884d10921c8454480430ad21bf401a87170a6221b43948851150625fc10a486d8ac621b4393893912c521b62ac84850686166c435c4b309ae256428c48498ad221ac1f9c3f3147900d605b82d11092122443688ef087e0dc40c6841100ce00d418a44fb951a16ec27d486b8086213405b886b153f21445418a9b920e2a5604d88c7806222d60a880ea90d709ac544855906ee21ac45a8a6f0b3522d62ac81fd0902231a435c559016e12244358596909b159c31d42ed8b760bb231dc63b0e3d1a6602185670d321c7c426871c8d331a6445a890f94d614a245ac43b151215a42b0855d116917be26485ee909b0db42ae884c916b0db413582690aae089455046998ace18ee1358779126a1bba021c00500861a6a1d3c5bd0fbd010e0028691032a095c00285690d1e159c34c8a890ac2010c34f84f9116a0e9c3bf4043800a15a434785670d322a242b081fd090209a4344828b044a091c4878171031a067c033816100861a34485826101f20c5426c82c10c7621d2549c213120d29ee13486c29117005444549e384a2062c122484d858621324bdca150e55234620785b88fef0b0c0b686688bdf) (ReplayFast.packedGroup 6 0x25044f5827104f609e4124854d006e03a409889470846299c1c782a9002a217c471802b00be0562015c19500d202042f489a5036e1784322892108e600ac173834a93d7250412881950b4e14b42c4858b06621394277803701d204c414f842314ce01d44f549bd8772233a48dc0e104a207b41e4881d813a1dde1bb877685cf0b2417347778cc628e21bbc03d02a203a20f6c09b14c506160c281ed077e1ddc42483fd06ee028c4ae477784d2129e13586c086ef038402082510cc6026c07482fd829620720f6c18506ea038402982d50792160405b81ed07ee0ecc2aa885105b7026c52841ed81c20dd41e48185016e1604112887b03da09c40988377117a287c21041ed816e0944331887b0512019c01e80e9013621420c2c1ed01460b6c1df8185066a217a0c2c0e105b607b405a8053077e028c25380d706f209042a1854f01a60944026806705fa0612026c26104be03e40de804d0629129e19a877486f3129c4de83fd065e010416c8251044a2814033806905fa1ddc272847506f209c447a82470c6205c4165845c86f313941fe825103be246c1bc81f30dde05c40b381ac937b09444de8a0500cd26f60348941094e25743a782fd0eee139449089430a5a16242c589bc85fb010424c820d101e00340db41ed83da0bf441ac6db0c0d1f3603a829e85fb038412882db008220d40708251049705440a5866300cd07b616d80e100a608941df82d7008209440ca8249049609c40f682fd10be1e341fe8a7d01d202343e6828900ce211c3eb86bf055212644fb4a7d849209c41fe81310fca108403483e707fa1ab435888470b4e14b414f8a670b12162c27789eb93d6081217ec2fd10690b6e112837500a6038453e825105b602341e480b70b020924138833d85aa167c19e837a8b3f0d8429b830707650b6e11282da86f314d42cf845885b703841288375079202dc2c0824b02e2014c16a8a7d006e03a409887e500d201dc3c682db04d21aba16dc47905b60cf61f380e70d750b6e210842507ee0fec200833d07660d841bc82a905b6005c22d845d02d610dc277868294fb026c1ba83c914c70894528c0b70b020944124824b05fa07b4074803d1473206c033475f88421d7c4ed4a238592237250fc3e70d8125a61f289688fbf133431e81ce8c87089432145ed844a17b2070c0e10fbe1ca41368a8309f61aaa4edca290842107c493807311f51f7e07087df10a125a645e8961853210823efc0e10fbd250615182a50e5e0ff41cb47df84d6180627d86f881c303845224417926a1c8a0a3c88d0842107c4be80af00e617dc3018146848b039c39141078296041a073c5590b36165c26485c681c3038406980e70426085437840e781ce29ec07080b701ce028c436885f07fa257446740e781c2035c06980e70ba21bea073c0e1016a02dc05180e70daa0ff44ae841681cf089407080d3016e028c10a870d0dda0cd437740e180a6039c070821384d21ae2070c0e10de2241c42983c90426171c3ef877c80d701ac2ff40e1844a1bc42c086670322092c070860081cf091453d824501ce1bec42983c90df6241c10985c70fbe1e2a122c225048a039c31d886d86ea21b209ec3fd10fa20544fa852d0b12162c196853303ea04f4479c6bd05921aba471c01b003e0e72467c2690d6923261fe895d045a0dcc13886db0bd90dce19682a306c60ff442388150a5a16242c584ef06e607d242fc2690d6d0916073824510a61b14386c55b013a166c2cb85c70a1613444ed84bf0e1a1f6e138826101f2285a386c87d0dde0ff440a89f50a5a16242c581f502621c320fac32d053e299c25681f50592149a386c10901f2233a36dc5430bdd0dce09b814504cb26942e989410bf202ba122c0e70792014c12286db0daa1b143338265105e09c44238a930db9099636280e101ca1742122c81901ce0f2416c805304ca155c0c885af048a09c443e87db0e1a0dca41ac09b01d11f6e377870d81360ff440a89f501d216242c5801f065a04c429984ac8aaf0a1c12281e704bd12b614f8a67084607ec479426580a6039c07080e5095a20d4132453383fa1204190426584ca217a220c9390b35099611e853304c90dce3ba847b0e19099613280f906e6155c2cd84c709ae1102386c775119207f4272891a895b03940708053103212b42a1870d0bd912b607280e10fb6097c13080f9119e06f425648cf809a285a256c25f037e12b42cd47e192ea09ec1fe888d12ba108405781450bee23d23edc8190e1b0a1c511806681cf089407380530b02190e12588e30491181613486a481cf08940708053077e039c1dc86050c86156455046438b0217b414482870c0e019c0228623002e1504162863589b6166a2a0c4d70fbe15040e746238c0e05b4550460784d21a9a302c0e100a618062c088190bda0a1c28180668bdb093c12f81e70321150631e85c6866b0ff44ae408b8b4a14b42c183fd0ef1014e029825101161cac3908335094913b61f388ce894b1c7c1fe818b0afe118e049853714c60e6219ac251031615fc05b824b066a1c8a20dc251031615fc13486a7044a080c094409387fa062c2bf88150b4609c426f82470aa6024a029c08b0e42014c42886ab0dc6214c38e80990fb60aa43f0872280a7022c029871d0afe089420d80d706ed106e04e897f073f156c3f181090b8e)) (q (ReplayFast.packedGroup 6 0x160405b80ef01da01ec3f2400b8016003438e809f001a05bc0bbc6b30e52160c33e87150e32113c015822d01821aac0bb871f07fa28bc4c18a291242276c27583e907be17342ec86450c420a040288927022e108c1ce82c9069505de05b80d882df003412241478eb6166a006c00b001a1b4c0a3809d0c09051e006860500160034369802b01ba2a2a09ec075084503762ad89c10fc6166c1c585c7097e0c9c53a400d8016003404d8269013e1ad2006c00b0056037405b800d10a2037e051885f07fa0e641b08269102e1ad2006c0db0056003410a86ec81bb037442880dd0056002c06f86070cce113c015885f12820ff447180e10db617b2070c3fd089e09c4144813d102a211c4fa852d0b5e16242c581f5026203aa06fc44f0b0217b414488b305aa09a435a855b06da0ac206ec00b01ba036e40186990a5103662c080d901b617b206ec225103200ac00686ed0cce231c3ec400d844a207c386400b801a002c04d80d18d5609b404cc2450e51002e006800b04d2026c352400b801a037406f80d1089e00ac11680c104d202bc04c86b70b0217b413484a70b0211ec046844f04e20a241438607067a22cc16380e100ce1afc31e83570016021a04cc09b001b003404c80a3016e0cd438f4099801a113c0608099028e1aac276816f0e3d051e11680fd02de1c7c1fe895d148a051c1f2872882df16042f64099805609c411e816f0d5602641f384ed06f61c7c1b08537060e0eb20b7c44f0056036c06c871714461c7a06dc289050e019c2d788b4801b00341fe836311aa003406d839306ea18ea06dc00d01b607b411680c1015e1b1436d86de815f237419683fd12ba238c1c9894106c60dcc13d82790fc20a5c1f183dd015e274413281850fa502be1ee83e308f60b2419683fd034611542d1858911c222142fd862b015e251206dc00d11ba0b2419683fd12ba238c1c9894106c6113c015822d018205bc36686c5044a17b440c866704e216bc40a88470a5a03ac277813101b61f34211416f818208b446e83fd12ba238c0f683931282113c16b802b06e611ec138827b02de0a5c0c880eb0262108c19d82fb05521f5c0488229015e067c2fa817704b9064601081a302e22aaa0b7c2c9089e1d1c37382251191003600681599092034e073877280a7054448386ee801b02dc2c0844f001a014c31180b70b0200ac45982c704d609a406986c101c21afc0b780eb02b2020403b81910d4d05be22780b70b0200ac459810580720b52069c26908f61a92006c00d01a5014e03182250512014a069c02b089e036401c80d30056113c06c80b701d6052c0a8858100ce0a1c112824f03c2079c082816f0de5041615d8017020a1ff20c8c4d1039d05be02581c681a700ac22780d90072113c06c80b701d604c40a88581002a0c0c19d842307ee0eb42a8854706e2034c483816e81a7110c192835f097a0c52006c02b089e03642c080b7001a0bcc069400d8056113c06c80b701d6052c0a880670b0222cc17882c7001a005c02586f308e6124c37b80e189ca160422b845d0a6a05c40ef85a304e20fdc469824e801b113c00680e102de1274135863d0a161e2442281b903950386239849302da1bdc272844f08ae14d40ef82710bd9036605b858105aa034e44188b307561554031833700a70644127402b80561cac3c1805301c2034c3bd82db0bc21e443b783c50e920b241fc847904a2028c05a80d9073a0e6c4cf83ff0a76116c0b8863f0f221d2416484790ec21cdc34381ad03e608343ca833f08ee138418f88eb055d178653d85e10edd0b6e015872b01c2034c1ba826907921b0c04d82da8c7f059c37d42db80820b6c05a804104a218fc37d89fb02ce019c0c381b28c7f0bd437d837782ce25aa16dc25101d2198c12140d384d21b0c04d80b701a507b61fe8968836b061c0d640d384a21dda015c02b0e4203840da80b701a6035c06c81ed05b6084a17bc2bb0cae27cc10689d485b709443788907008e083c04382f713f507b639083c904d209ac35c865d0f0106d60da81ed0136084a0f6c25103da010407486630426090e1bb824283db0f242f08212836b089416d821280570384029802b03da0fdc1fe871f0b0202dc1dc83bf0e3a0b541d9855506c20b6c0da41ed8056014c39281ed014602dc38f863f0e3a0f144e687168c7f257438f41ed8056014c39280e104a218fc35581ed0e3e1fbc38e83c50e2e11e4164880f872e14dc29d85a7150e116a3f7c4ed0e3d07b61dc81ed0e3918fe07082510cc61fba06dc58904ca25f408883e301b618fc21141ed81c207b4138887a8fdf00dc04d837701d2090e0a5806683db014c1df82d50b0203842cf81ed036b1aac1f38a56830b13ac4c1402b830a014c0158243036a028c05b876b8ed6255c424839d05921f12121c3c50a5106d6015818501c206d412183c88ed70ff442442438bc221420dac1ed137900ae0c280e104a2014c01580a3016e02d406980d701b2233c1e287650ed20ff41cc85370b4e248411282710ed6126410681b7036a090c3f7800d101d233e1e4865d103a0ff442f481d90be0e743c6c26911e500ae0c280e100560f1446782510cc6206c3ec809b06ed00ae0c2802b12360ff44de885e80570614070805300561da43c685e184a22072015c18501c2246c4de83c9013e08942ad82510182) (q (ReplayFast.packedGroup 6 0x136005804d089e035416c83bf03221c1433f872d0e961d941fe88290a6616242c587e90f3a12b40bc823d828a041a0c8c3bf02b30b64227811f02b1035606a85290ece156411e40d5809a035440884850f8a156411d40d58016013404983c90322092c2a280d50abe09ac3e287e9100605c40bb82650f2605b402580d90fbd03562ac821b0cf61bcc3a087e902ea05e40b888570ab215142be87310ea603541f182b108d211b426f82c70a5a16942d088a685631564250854509e613442a3857d0b32148428f851b08e20e841ed8315009e21d400a83288497002c026809307920644125826b0f8a1fa40b881770f1210ec132879314de0a06243888b0ff509962be8949068613f4098830d11f9092e11e82418bde1bca11ec04d0477165c34e85c6812709ac3238710809b002c060804d05b20efc049822301a21da2111c0d1023d024e0498774809b1f04005821507920e4c060823b044601344ab423b809a1e12111c0c10443013454840d5868a25f406a85ea842b09ac388820d81ce1c2a0f6c0f9021101ce03985fe83c305ec23d8a190c2a14bc47341918016094a09ec071027906161fe8815106e14b42c4858b046618a40bc894309e1047e1c9887d11ba205419682cd0b12162c18b862f07c618a2083c829106e14b42c4867b066219aa06ac97104ba08841b3823501120dea069c3fd0d8e1b4c13b88290a7208cc46e84550a5903461fe88e3102a27d441b85370f720e641b987048127030404983bf0e0e1b54057c47b04ee0132049c6ff0d9a09dc3e0804d82f61ee430a852f08b6088c41b801b0546100405882210be9002e005897a807f0aec0b68886801b116429a892080170034390800b14d100ae52983988017002c00682510efa15642cb85c7020e1bc2006c00b04a200ac006803f030a1ca442887250b0619f438c800b04a200ac06080af05ae1c7c1fe80d10e2e013438e80d303c101361fe858306c60f943af403f801a002c015803f023e0944424804d0146024a026c18b04a2035201fc00d10a200ac01f85430a9a2624006804d001609440158191007a01043b580a30cc6019c0a5809b01d90646006804d109207b405183fd12ba14a2026c00b005602bc428400d80160944015804d001a061608f84a4801b002c0158725001a0b5c38f81850d5609441fe80d10e2e13b438e819101460e64069853703c32484393419180820944077c09f01dd061612883fd01a21c5c0208185014625741cc871d06c2156c4c4418584a2026c077400d84a200ac2c0800d05aa00ac0f08722809b06140c8804c81270ff41cc85370125064620d800a830b00ac005804d023e062c2bf8251030a0ff4231418589f61bba08fc18b04a202dc06ac23b13c501360268559154201342a18549001600ac128819081a712643d640cf80820adc24b82fe809b013441a811e809b047c2c082d7001600ac026804101aa00ac2a689890b02033c06940d5841a1e12067c3fd001601042a581ed014609044ae83990cde1d9c29b80f9092e24844ad88c2809b00ac08f854d1312047c02680e70f0901360058185007a153c128881900ce198c14380cf01aa01320c2c58101a60ff40c280a303db002c128802b049603c20c2c95d073a0b2439d403f801606140158251044a281440c8067013600fa0c2c00b04a200ac16a800d030a002c0158251044a0646502881900ce00f40a8809b01e5047e005802b023e06440f682d715420104106c49705760bfa0f6c02b154207861288041016e03c443d810313a90646005825100560b54006818590be094411283fd103a028c12482710f1a27d208fc00b04a200ac0c28041023e1e140578225140a2064033803f02a20274078876701460de2057c251015d047e1288041015e026c16b811f05ed02be04d80ae830b002c128802b05aa003407387730f0a1d041fe80d188f20b240684107806e18e2068ca4f101d00c61b08396801b02dc4d9400b801a00c40058107030a03420c6c26d0e510616392802b12fe0274112857f0ab627041cf859b1032165c1c58151064e019c2e3836f122a063428e89d8820f00c438e80310cfa1c6401580c1020e1ca42c1826d07ca276c4288a8307fa1c7c05b8a9a820f0914018c031020e05de134809b094d041e267809b0061037607386d881b70d8c48188da806309a40708031001600ac083895707fa0374051895d01b505be0348906820f13ec082c0e70de500c601880e18d4e214406fc9350d7500c6015803081bb08941d2880300962a5403380d981ee041a018c84d044a206405b80d9074a231c033400b801600364c5872080170034018800b0e3e037404f871c81bb026c27686aa8017002c05b8581089e190a057c581016e26cc08280ee806300340bb8245001b003404f803080a70adc24982f8801b00c4006885106ea036a006c02b0062003406e8604801b002c112802b001a00c43868375044a003442f83fd11c62504303866701be089400680e1105d00c6018805304d2026c35a4053889e002c0298031045a02bc04d8616815f0304057809b10bd014e2c080b70c8500c6134802b0016089401886b50dda206433387d902a21442018c02b0016089400680310d4a1b5440c83fd11ba257416480a30d9a03bc2ab85ae80630894006822d018202bc42f805301e61bbc0188906801b) (ReplayFast.packedGroup 6 0x52c14f806703e6289a06dc0e51489015e1ee80570802036a096c29f025a109206ec27707fa03744d6403f86c214dc01f413d88021eba02ec29f084a075c02e412d83a60172028c051016205f42ee40e581ae09dc0018039001626344e180a3025a21f406e86ef10be026c01b8167009603ac3cf810d026203e414f831503e6223a06ec277044200741fe80ed01ca1e7446e852d028a0b240ed80dd020d04b606b898d0146000c00582650a92150c2a383ad0b5604b206dc52d0442238406d861b059a139414f813d0409036e1f1852d0442238429382cd01b504b60968260826f051414f80750849039613b83fd023e2374296883708aa08ca001c0d700720414001871d0cfe1cb43a5898d138609a405181710d6a026c01b8167009624d400b879f026e0efc07282b501da1d3409881ec826f059c01b804b002e04dc2e84003820a000c20b40518f56175c12e85f90162015c028897d0ade162447040038072000c1e482d901ae09dc10d8869020a21f44e1822102e206c4072c85f013603920d8c0ed023e1e740a2880081cb010442f81670096005c3cf82f5056a06cc18a80e503d904de0728243058a0824447400381ae041401c8935026e05844e181950362000c048836706fa0aa44588aa0836308a449d400382ba09dc00e80030c1a059209bc2770442270c0b8898d014609a41df8393043608ac0468091026e06c2110c331065e14b20d8c6af006e059c2e880e51062090a09bc171032a030409b84731016084401b8167036104de3988277003a088402b8051080204dc4be882902560a7c2c482050c362382110c0b10bea17e42fb825d0c6605f40bf82cf0bb620e445441c18ab21bca0c8c1691419035e00586fd007209a435486e102ce026c025810f1176052c0458066815f035c072824301170824513403980721c845348039152d013623e82c9139d00fe46288568073022c01c8191031a1aaa01cc00b01161b2437e8039009a027411085c5007e1c7c1c481c1056e1c8a01fc6c90dfa0db4394803f04e202bc2a48a8304be09840dd80f90e7d02be1b68988807f086c05788df007e1c92110c55b13120dbc2ad85970b3609bc2e341f58aaa0dbc12f8a7f03760c520f0ca17122e1bca076c3fd04ee20a429c85370b12162c119879d072e14b421181db08aa035643384f10a4e19b41a085de815f08d44c988bc807f1fc4168803e8117002c076819101aa030451e8277015e09ac39a86850eba1de41fe882910ae14dc2c4858b015a14cc4e1839705e2022a0c8c2b1007102be13b81e1015d03b601c804d01da0db45038a7102ef027442840ed809a00e440f886c801b139400640dd8a5a169c27489431349036e48f829e81a7024443840938f3e0c5201cc03905b6024a068c17b08f611743de82c71345024e01c87230d56064438e405d80ea01742878619040900e61348039094e00e4267403f8146088201cc09304ee002c01c803f0d9e1b2c33b86d30daa0ff4069811f105216242c587e901b614b40ed83e311c2149c166812a807f00e4049800b04a6013406080d1007e21240bb83fd12ba284c0fa40d184ee007443e874b0eca0ff43ce89f5102a0344299827e807f024c01c800b01ba00fc076415983b608ca076c277003a21f446f87e902f21dcc3a983fd0f3a14cc11e81f481bb09dc00580c105b2056411180af0ee900fe2ac8277003a237c3f48179047621f43e087750eae1d0c1fe88150a661b4429685890b160f8c293403980722a2c01c809300160134503825304ee09ac4c686f9014605dc076804b02da04c40a587df146500e606e809300720e4c13b804d018202bc01f87850afa0b4411080a311de1fc41fb8551106e14b44918232844315f4118823502e214e441b85a507ee137c430403f812600e4026803f0a8e263437980a3104e16ac0f7c09b14b100fe0498241007303041c980af001608840f786f5007200fa110c393015e08842ac823b0e8508862ac839304ee121411d82208127002c04941f587fa09dc4a488290a6e16242c5887d072e07d4296427f906e14b42c4858b05e208ca026c04d04fe1aac16dca4503190b3609b8a4684ff0134428804d099d007600d801d0461037e13480de809b013439082cd14d1013602683c50772002c16d86fd0d921c7c17b85c503831c5c3948a2f01821c641fe80fd0cfa160c4ed827f145227f404e821b0aea1c9454188bb0e460f7c1f484df0e2e121433e87150aba0be4393858f03810be621d84cd090e148c2218323066507061a181c085ef013416d82f38ab617bc37142db809a0ee400582cd05b6035636386d50dbe0ff406a42db947a0b6c1dc8277043621a41fe88290a6e160c2c4858b10fa07843ae89c30f3a0e5c296853305e305e4083814503e90b6e1dc8848859b0134158c55b04cb039c120424b8ab617bc370404d809a1c84534804d152d0856073877c809b01343648a8b01ba0136026871d0e46064612281858e52160c0928a830966026c0b6804b039a073c087810d03722192026c04d001609dc10a40d58b0620a2026c00b0182013438c87150dfa1c7446f80d505b20efc38f88dd059a18bc3188665030903563f4817902e2237c39288570e3a19f438a871901fa0f2438b84850e460914394858307ca049445e85a512fa128c26f88d911fe109416385a111f5))))) (q (q (q (ReplayFast.packedGroup 6 0xe440838021009e199c48387a3041e0d3c0434111812e0a64063409184d6039c3508803127e2142039c13f14bd00fe2ce85c301ce106413586df0d0a1cd43ae879303fa09a407f829f007e025c099813f00d601762c4858b00b901ae2d285a709d2101201fc6df0d0a1d7439a848104d21b0407380ff0d42026c0fe829f0262106401f85890b1601740488229033e06940108839025a1c440358115022216a43bc83bd121901ae035814902e61754301405d8a6e017201fc6a10902039c07f880303fa0a7c342875d04d21b0420c81df0b4a169c493878f09c613a403585ff034a01a43c4822900e624b42a18363120e1de438883bd007d03fe342875d0e6a09a413c827b01fe025c09ec953053223d41c8880701ca08aa07fc2770e22089413886c10d42054c37c890b013621e40834073887612040fe829f0d421d7434280e7083216942d3892709d203fc039806b0a3206942598161089625b415482eb0e8d03fe1fb813101fe04044468a1d0ef101ae00c806a826f135450b412d8fd2286c42b411f8052068a083ca2512c904160dc821681d70a8c153845681cf16741ba800081bf05b43ef40d5899a14aa02ec64b113d00d60e987a68003000c000871d00ba1ca406f80350e4e058439086910e3a0f942c180970e2a1c6409284b31372247445083810e3e0d84154831f0e460c3c226835d0946121c24989fd079e0b5448840358002000c34887210e3a017406f80350e52025c0b083e50b0619f438a8719024a12cc25a84b70a1a1c8c51683811012035444282a90fa618ac22681d5055a11cc52d40358e52025c01a83e50b061c5438c81250b4a24741c084a3063e0c3a01ac3e50069037e00187210d22290439440d58802044c4e340c983b21162059c4d50b350176000824480a3179c3244035812e247433e87150e320dec44683610a6e1c7c2d385a503be0fdc20084e909c61c9406a842502820dfc01a87170192028c4154039862a012c3cf4035812e0dec1c0853706ca169427489bb01ca0aac0174001806a14a401a8003140209ac4288a83012e1e0439a86850eba050c44080cd00a2089c0008277046600e432040018286025c066826b0e6a1a143ae8051044e2204388805d04f609e406f83e301ca05bc13c827b11ea26942fb860b02ca00040af87b50165039604b80230052058c49440df812e23b41c084250b9e0b8c0378163005d0176135871102c2025c0a180cd0eba1a1439a8641107207cc0ce8a8b00ba0f8c3c482250eba1a1439a8819120e011c2f987df14de0ce44d589a70f1e15fc0c587ca80bb025c48e814311da04f429b805c80a3025c0a180cd11021ec4482822b07c6014202ec05d0b4900d601a821480af03344d0829e806b09a401a80df0d4d00e641c80e6806b00d400180ed01ca00e4535805704ee270c4c68221020a050c1c88097053e20e43d880e783a603760ae87e680af039c1f1810502860e44524809701461b6437986db00a208ac0b0805704e21c2c112890b04c2092412780f903520bba02bc9471072037420080eb00ad037614f81f302c21bcc06e800102ca012c30481cf0bd226ac4a540dd81ba20542d280b303ae177206ec3e30b12269447081d70bf624ac29640518a7e087410f887704ba172c2fa8627055a0b8c16e842311ba23e201cc035000603b4072813d0072041c11682771386263409b811f02861a5c06980dd00a1047e09e8975025901464ba8050820f083401a82251032041c36986ed0cce1f64023811f0ecd05160e285f2823f05a42a04107827a034c08281430722292404b8425111a0e044a680b305c617d42f882ac820b000c073869a806b00d40738aa0806b000c01a820d04ee270c110817502f2039c076869b1486050c44b408f811e288448240358006065412b80e7020a1b6c01a890681db0a94150872d10ee1a4a075c5890b4d00d633381950d36290c3b38143149227a40518741105e190c138844f1292047c4cc8787108a1dcc0f98357091a0b4401a85f281cb006c33f8a490ce900e62c583fb12c2169a001c003007228d206dc8530df500e649b8003800600e43f940af89ca235a01cc0030c26000c05787210426000c01c86f10082026c0b3804b0f3e005c15a8a03062902be0018721007209a435c86f1013600dc0b389350096005c162832713ae29b2005c43d0986230a001c00b015e1bf4001803901b605dc07280ed071103960bb872907720f14136871f0e2e0b4c35583fd145e27f407284df0e4a2a0c07580ed071e15142a181af091e119a076c2c30e4503ae1c1803706ed039623c82c9073a0e5c117865e81b702bc1798002815f02bc00580db0006002c05780e5007228f41b688511506027401b81670096005c15c898d0146209c2d5810c81cb0ee406dca3d04d603943bc40af81d602bc001800b04d221ac40f80da81d702bc001800b0772036e06d80e587fa09dc10d886910fa270c11080ed0f3a27d42968145053a11540ed8107118211fc19040db8ab61fe437740af8016092c001c0030a52000c01c800b015e1ca413680da815f02bc51e880304ee21444c680a301c902be35980af01b71aac0c28722815f129c401809b0096059c05784a70ba2200a06bc0f903dd000e01c80d70006036c38e8277131a09a405186b50dda039604d803702ce012c54a80eb0262) (ReplayFast.packedGroup 6 0x289418a8451028a23a42e485b4830b025c00c80c1147a095402bc7eb0f6205c40b0805682bf2a0c0af82250516199c4858907144a1e8c18a80470571057e5418019018228f412a815f0f521fac0b8820282bf030412a8a3d150609ac00c81670096022c0d288950fd6028c3bc81710af20924101855502bd05f620583da822310340884077821a01dc084415f8f7e019a0a3c7110ab21c2a088c5470a860ecc10f83ac81cf0eec1aa40cd92b6224c25f8786812716fc0cc405d8516091a00cc03f04d600643cb809304d2006401f80cd053209ac3cb82710d86025c2cd80c70df6131c26d80a90ec6017438940cd807e09ac00c87970126006401f826b0f2e03343bd82690d861bec2f784c709b610243b140cd803200fc135859b0f2d024e2ac878a80330a6404b8019019a09c413480c7014602a40498393018200bc11f40938c8e0332024c5bb117d00be339817904ae05f40c382250af6206c5128069048a16e42da85bd0825006614c80cd00321bbc49a8772803300fc066809706ea03040d8829704d2254400c839101da247413881b7018e028c0898579018200bc35486bf0d4e09fc0bc817d0bda242c33384150d7a069c0d485b9030a11d419f8411049a12cc0338049039d00be13881b70af20a8401782190a92089411586e102c2012c31a8092805f030413880c70146097c01781d1001606ec034870301661c2a034c25f0376098407b827f02f205f42f681a70352019c49c85f280171b8413f817902fa17b40d5898f00161bca017c27104c2251c0898285114601a200cc1b112a209a4138803f019a20942bc809706ea03041398275053a044405187b10722247400c81b7047e0a8407385490aaa051c0af802f13a20ac41fb83ad076604fc49a83cf05a21e620a3c1470ded039e13a827304e21ffc034c25f144a03dc073815f005e01a44e883f70b7207ac03340e78dee1b743ad80e6836f15e428585bb0b6e16d420784f5112616620d8c271019a209454b417381661df20afc12b004a0aaa0a2c26101ee097c0dc8067144a05cc31e8351028903360668225019a15542a7854904d61d7404b827101821c4412a827304ea0444117829915061ec41c8801910a21b7c010816101521de4051804b04921e040af85c90422073c28e81b682bf1b7c05487350eba1a1400285b70b6a0fdc26f89d10bbe1f9c017863702be04ac13d87890f2606c43c74249904610342dc83b3075a0eec21482d5021e118423289b6819b214413580cd012e15ec13880c105322a0c4858107018e028c124817d04ae06ac5408788819b21441358711022202a413a82730eba1a1404b8271007e0aec3c081431506097c13081bb03721ec41c880f7020e019c0b0801900d21b7c2ef89d70cb203343c942bb84d61c4413a82730eba025c13882991506097c13087b1072206ec0dc80f70f46012c00c810700ce1b7c15cc34f041e19c215ac09507ce2232158c8ad10810aae41f8406854f12bc0f58414854b16f42cb42a386ca0dea150c40f14e5033648e80cd080e04ac017429d8ea20a4e0a1894684f30cbc13c427f844a079c12b81788227044c4aa427b88be116417082ca84971d3c1254279865a26bc3a7426f8ace26ba07dc3d901f509962bd8453107a03ea125c72f0d021f4a122c4af131d08ee49285830eb904ce2e0859681ff012c0e640e781ee20ec228405d844a289201fc03f0ac6039c0358245140e00fe2b1824b007e09a411d826b0496200c2b1803f01ce10643ae87350d0a025c4a9805d02da09943a38485005221fc07f8133053a16942d389670809099624982bb116d092e035855914c908ee5458803092a13340b48211039e003c45b40918476024434b82690d6a054c0cd86ec812301ac11d8091048b1e1c2e088bf0de5090e048806b04761a7c2e088bf0d1909062e0880c847b09a434440918ac6024211dc5630b3a000c0738696846b299c4f684228463132c2214227886e115a000c005000107d60fa898684470f4c1b48396843b10f4222418f892e027c1c6413d944a0c52035c16f04d204f404b806a827b158c0b780e704d20874060837504e209dc13d8279012e03b4489813d052e0a6406383910146191c20c858d0a1608940f38223126a242c3cc894f00ba063c24886bc84471ba437a805d08ea063a0f3c57f0316093a0c7c4e51242145c0378404827b05bc04b891301820dd4076827904f609dc12b818f0e0204f4363418f818209c4112825f04c228240f3818f0492028c088406b82de244c49d816f0ac601cc11080e7083208742c6806a843f0eec16a421d8a1608562b1803e82df158c10a80e70a1600fc10e8153033605ba10ec50b099e00fa10bc9330de50856285812d007d03462b980d08253089409440e58af60a4a00cc01901c9007600e880080bb160c02e404d8ae20132109c5310b3d00362b5800c815f15ac057420d8ae2283a102c0330cad07be00288aa83db15743e841b1890e1eda0d7c48b089106960028856830b15e4468417d8af62ab20bcc57b0efd05ce2688a0a82df04fc0a4c09b03d904fe0f086f301671564059412d8d1a24d434d41158902068a043c5150a2e0c6c1a4403f81ce106401f826b0d0a1cd43ae87930122025c043807304d201ae02e85a7125e01aa043c0e704e209dc388822504d21b0440182991216)) (q (ReplayFast.packedGroup 6 0x10602082110dd1010602087dd0dd103f638c826b04d21d7412086b081b709dc11040a580161d2c029c0530dd6070204cc00508f6012202fc331065607f428b4049865a0cc422b4033928e046c1f489be8003000401980988003012453d8049000221b442840498066029400280030092002c3b6805f0aba1e2202fca9902861be4005876d0142012c501805f062a06ec050804b030a043407b815b0102210c0e58167002a130436f865b0f262424138894880bf002c3b680a100960afc0c2865b079a017c0ad834d052213643c440a58092002c05280db0edd0296000855b0bde2a6402480010016029428585c70fc50126002800301fa1a8a019c26b000a000c084858d001204e436486e30092028402581670116061408680f710ca056c019803e82131634428407780ee1ff4084429d837613140e6418f82d6063a0f6c55d056e0e340f6838e841716ec10540ff862203fa127c4c3149503be07781ab13c9082e0e8820b049d03762ad80dc85230afc19442858802249c21040af859211e4272820d01462a140574199889e0a9a039c07303310a0622788e884ff0a040cc427b932a0662132c7cb0331082e105819884af2a9c0cc424f85da0662126c919033106be0d781988493257c0cc424793a60662032c0650331091621f81988487111c0cc423f8a0a06620c4c189033108ce1688198846313fc0cc418b83160662117c5770331089e2be8198843f123c0cc421989160662101c57f033107e6244819883d7113c20a4193889e064a0f3c46b0331074627c8198838710ec0cc41c1889e0b5a0dbc44f0a1106c6227849a8357113c16a41a9889e127a0d3c3e1054501b60cf806d0341069601481c28337025c446419983321e12067c3c5019d0666548895682fb0efc466415d86da0ee41c54133892620b2090c58707be1642029c3530782014a07fc91705860d6c18a40d38aa6152444d40578ab604ca024ca8304220122026c4850ace05ec164804d00ae11741ff853d087214bc11b81dd01560572004ca830e52002439087230cfa1c6438a817d0e3a0f94069816d01fe023404d8121123a279c1c088a1111a1a440b18a2109660aa418f83610e3e1eac442844d06ba18b425a82ad0e4e0b644398487079e028c16a83ae81ff174409884250676012c08680f9028e03fc160832882fb1c8c0b680a10586066a004c009019701e439440098e3a00243938a8301421c8c26685d1029a1e8c31e81b90096072a004c7230e3a15740be850b0dc6066409887a300120f041da87170e3e00a433388b90195066e2ae838f0aa20dbc0a3866883331c743718185814217420bec4190d2220cc0b9c19b150503fe31280fe81df01041dc8251016e03ba03cc58d00f22a0a0b4c00506e20ea442c840f0005057e0fb81ff0ba505762d087b2820703e452c40b1846e08cc08b80b0805715b40154009950621440ae81f5130e0e1400a804b001200fc081810e82bb1b5c428415783fe068a0a3c4d9098a2452012c0251395047e23e811e82730004395404981420122091c1ff03ee1f4a07ec1110b3a03f2088c2430d2d03f63468853140101762bd805c81db138411340e786de1e6a06ec3b51351035624a80d4814b1bb407e81430ab616342b186e90dca166c06683d106de03e41ed83f70842299c1fa864f0bb2162441485a70dc209c44654073831210b2034c1570005015e2b382c908f2116a024c167009611444eb8a0309820c5201fc04b002e23c426e4039893205a415b88b6806b0b0c118402f844a0a2c05989170279002e005803f142900662bd81870522093a005c0e7006a15ec112828b04c2002c00c803911c900660058143006a089414580e70182289401788250de2242c22085590ef9002e0738035044a0a2c130857b0032002c30386671216012402b8949007209a435c86a51492028c0f3841504c900e62de80388093089414582610af616ec01cc0fb0b6d002e01a828b044a15ec07380c1144a002c333803900d1002e01a80c101ce00bc14588250ce615ec11686f11492028c005402f844a0a2c1308123005d00e604b88a4806b039c01a8039027223942de8a9d0d7500e601a8039009209a400c829f03f201cc05286a8809300d430380e70092015e13486be807300d400c8039053e01cc0fc82690d5a1ac435481a5012e1fac06e87b08073039c2de80350032165c13486a90d7e04440d2403581ce006401a814300ae1c2404b88950f621bc43b88161054205cc01c405781ce16f41528a9d0a8e05f4379885b07ae0c5201ac0c104aa039c2c68019053e00d44a4807303f2015c07681470b36135c38540ed81ce02942de82a510b6151c1eb817d062902964a8801906ea030414e8097034a1fac3d880ed014e02940ae87b280af006437086c5012e015a01ac95100320a7c0af870f0e661d6401a415f81ce01240af4035834a0e443f58185014e20e401a415f81ce1bdc0e0899681cf039c4284111814602a435b89190221039e060826b0eba1cd40af8a8b04ae039c3c08185147a29e40bc40e78182057c12b8a8b04d62a0c04b8199044a0a2c333890702f209843d180a30246103407388730e8d06660af8a8b04d61cd43ae8a3d030b086c00280191262212a0afc26b15060064060815f0f02050c3208a4903e6028c0c2857b044a0a2c333890b03ce) (q (ReplayFast.packedGroup 6 0x70406086e3000a1bdc23a802b0df605bc272800d0dda11741ca80cf002d00ae362805d02e200dc1c986f3010a0704128822501ca05e4051802b002d017636286f3010a00dc128822500ba1bec03e8497092a1b9c05786f680fb1bcc362825100fa152c2a1886e80fb094403e408584a2080c10c818b00fb04a40b5807c80d3130c09b403d82121f3a00bc037053a005a01bc037010a160405b8251000a089443d8179140a272414482710e5605c40c5806701de00f4034871d02fa03a407881ab011a040415287270426228439180550e510216134826b0b02094405b89c9031603bc43d8289140a019c01e8179000a01a407480f10202026c36086b50d860116125806b052100de38f86ef09f6217a015c9d5010a277a00bc6e7055600dc1288017041206d200bc2b1002e1cec155802b0e920abc15680a3016a1cf44ae806710760fdc02281c70332114a00bc037055600ac3a487170562094400b822501c9005e04f80f30586005c10280450c0d03ce0d889fb0dcd00ae38b82b10e8a0a9c2b282510b3a1394035873b01de1cf401b809f005601a407981290a960aac2a181ad036607cc0d8851505862262079c171030e0a8c085402b81d203cc051802b00ad0ac638b826b0dce1d1c00088be855f09440bc42ad84a202dc0bc42ab82ce1b9a153c47908ea1d143a08251006e18e437342a58aca11d42728a4d03bd0a8e1fe800c853b0b2423c856513f100ae1fe802a83db125c0f6410b8216019a148c00b052621142ca41058f0e1bdc49a82a280ff0b0c025801714060a7418a84d90522224443a807f02090a8e13587928527156c2ac809084ff02ac510816884f300042c9400980121aaa137c55b04dd081e0e5820684df092c2cb424d83f6261210fc21f0ca9055e01181568267037404980fd0265092e00081548493125c3f6417d82fa02dc03487e4848f015451a424588f2266a032c06500cd01661018058848703e403b424180021f8a11fc6330ca908ee164839b073a0dac1ff804d8baa05a2001c0030099057e001815e8247000c091423380060ec2115c0030f49089e00187d28443000c1f8421f80061762105c0030c5107e600185de83cf000c2e941d1800617aa0e5c0030bd106be001888482d3000c2ed413980061fd2066c0030f75016e00187e6803b000c00e40598316099202ac00112c500ee346800b0dc500c600186530ca218c431482cb01d9000e38c800304d61d72008c14d010604e2001c003002200c439c401186160c24182805b00b2015438c801106ea002c0d786950496089c11983bf02d200ec048806b0ab21d64066827e80771c64008800b0d2a0c2c02a805b00b20c1418481af04960efc113823302d21d8434181f90076091418a41af865e0cb413741a588fa06920c7c3c5031d06262b8871a82cb125447b415b883217120aac4190b8d054e20c85c8829f1064199414d885e2a6209cc42b153104ce2198a988237053454c410b829e2a62084c3b5153104061de8a9881fb0f1c54c40dd86a62a6206dc40b153102962068a98813316fc54c409382a62a62032c1551531017e2138a9880af0f0c54c40538b822a62024c5bd153101061e08a9880231d2c018873900061d4c0e181f900820042000c5bb0b820002020c4c3105900460188739000600ec11f82b7062a00441ad403b8ab213540324031807611fc01886cf000625bc25986e9065a0cac17282a904861d4a01dc03b153200c436782d900061d6410f80410ec207442df8359049a0b4c0f38189048e019a020c0310d9e1d6401d8a99065e0cb4002823b0e32036c3808925044214dc13883970e9e21ec34a800b00ae1d2a01dc41900761674000403b865a0cac02082a9009200ec3ac404980821d8420c80030ea6082c3ae805f05861d2a020c0310d9e000c020874b0ea615740d786e880831d4c01886cf0006086402f875d03860cc4195824913ba1d64259847f0a2500c6001832d0656001424280410d2a0b9415480310e9609e43a980491532014c3ae805f87ca25d2029c33104921d6427e87188093000c02482490eb2014c035871880a7000c1138761081a209408581f10f850126001800504761d8438c824d00be1d62018c0050552014c54c80310091014e002832f065a014c3a7839706c202643ae855b065e0cac20f89470202024c1c74099865a0cbc00280530e9e0e5c1b0832b083e0fb4358809d071e15743a94053865e0cac1dc80530eba107c1f683890127027435840538772156c4d440318ab60cbc19683c301ba1d3c0188386808312144bc4003860a0cbc196832b000a000c29e853b0872010454c80530e7211e438d874f05ca0ba404c8093055e18ac3268309060a0cbc195841f128e04041fa409985521d4c182832f0656107c1f2874b055e15741b689a90c5a0e3c1dc860f011a1a54115802902c9014e029874b0127010454c875312ea0f943ae89350dd1014e0018753086a0cc4195855d056e014c3ac84750a2612cc225816d0dd1014e09984cd0dd101263ae826b0e31010602087610ea61c64374826b074e1d72020c005000614d449240038ea60014001875908ea0122001c0990d9e0cc419680050092117c23c81710e7201042ce805301fa000a029c6950e3202940004041800a1d8402080530e96024c13c40419532010434a82930e31) (ReplayFast.packedGroup 6 0x2942d1878b048e1e52006c071018205ec23d8569001a006c13a800f08b900360388003003e040400680d1014a1caa00fc02708f605ec01581a303fa1c7c0fb81ff0342006c2b480eb08ba1ef400f811704fd00ae013800300e203040bd847b0ad200ac22e804d0a2e0b7c0168051010d00ae015802703fa001420b8728809b07fc52e402b88f605ec03880c1004e006c2b4845d0f7a045c007801f00b210e429a80eb00061c7c4d880ab072a168c0158139034500ae09c85150a2e12dc0378a3e801f007c13981fd0a2e068c03782df001e00b2013c02707e628c4015800302f611ec2b48099052a016422e8535072a168c457402b8ad211ec0bd89b1000601c4136826b0d5604cc38b40278382000c038817b08f615a401387790f2626c43a380fd01ba1e24249830100421ca40d180f10006026400d82770f2d009e07380f30006014a00dc47b0f41003e2f28168800705ec23d85690f7a03ac02c845d0f42006c08b8439001e09cc013800301560e5401581fd03f60a6c0e582348057068c2ea89d102d1009e23d87a1001e05ec3de856908ba09cc13b8117003605ec23d8299004e079c0fc86550c6e00ac16582df052e068a013c24d00de009c015823f059500ae51b8422801f016421c853d08f61e840bd87bd022e006c2b480eb00e203040078161033e01b40af85f9005602c404487b08057045c00d80ab0099003e02a8005014e016421c847b0f4205ec3de8117003615a422e80eb00e20304393800f01560134015819e809b07540ff804c801f11ec0ca80c303e607540ff81f90c6e0b2c16c83430352144c25981cf001e1132015c059086e14d423d87a102f61ef408b801b0ad2117407580710182017405580c303aa07fc0ce81f900e618dc33082cb0686144c01584ba80e702dc09c80730245030e241851705960d1c31b85e70059017602c8437087214ec29a853d08f61e840bd87bd022e006c2b4845d01d601c40608a2104ba17f42fa805d016202dc1368395019a03d41ef83d480ab029c02a80b280db067c03681d5040d02ce394808f84da002202ec569011e075402e40a78e46281c02c843708f605ec03880c10b1a1c8c0538787108a00042cc40a783fa023e24181a30a2a145c037831b005a12ec30e85e280e3036c038817b08f602a43de407181b6023c0bd847b0ad21d543de80eb00b211743d0843902f6006c062899103aa029c00d847b034a01c40618207053621fa038c071045221fa047c17b08f615a40758157011e047c0fb80b2811f11ec0bd81570ad21d54075805908ba1ef421c801f018a0b2c05381f7011d031608f89908187031406184b903aa016a06dc12d1401012607d86908027036c02486a300261a4206dc6910b2e151c07d86a304d21a2400283d70b32136c18a80db07b5014e029859881f727fc35080130222167413740138026201202fc4d70009004e08880050526166c2638635062a1f8c088836f0526017c009885480bf017c0888561047903ce2688004810b160404240f183e614ac077c4cd000903a624a819081cf041439340e5926a0012067c00b0d3503260a78a7700c2064a05ec3df145a048205bc3e912ed02d60d3821f127902ce0bd85730f921ef421c805a815f0b244c08571138a02a40bf8181047502b631e84d2813f0a3412f408f8c6205a2042c1090f8d01ce1fd899c80d30774064406582360192002c0050dc5003624084e502f6003201dc0a9052900761b681090715005e02080e6800b200c00e82170de601a41e88085011e001437084b3002e01ac37d803b0ad21b9433c821b04d21a9c15086ef06c61e7405781c300e61b1424085150a3202b404f886680e708bc150807305fa0522057c475067d007610b86f3098601a42ac8085011e0014370801700d61bec01d86e5040207f4362821b04d21a9c15080f90b2e1bbc3ce80af052e02cc2d885ad003a0992059c0f905422894337855302920bf400e8072815f05c44c787eb04e2098a056c4a909cd027e1398158811f021400b806b0df6012454e86f2805b00b408a40178de61bdc2c68016810b1bb437982690d4e04fc05080fe80fb002c0484075876e2272006c00d07ee0342031c51303ae08aa00cc5150032144a02ec5f503fe065c0e880b1015a08da02cc56908f61f22017c58f011d00ae18f831b05d5006603a822a800b001437986e304d61bdc37c801794de156413c40058de6001437189591506181c11280b300561a3401d80170dda0a7c00c87da80572a0c37186070de602cc01786fb03c201ac487809d01fd005e37980b30ab2002c0a186ed0fc607841b7856100be261a002c6f3002e00ec015801700761bb4002836f150601a45254005802e00ec37680050033093c54140058dee1b8c002859d0d8a006413882870a0e016427289f10df214b41fb860707b604fa00cc22504c21b8c5418607016603e40f040058d8a05ac002805d0d8a1bec00b803b0dda095c2ae857b044a204c14582c300fa114c00c81bf04ce049c07d80670142081200cc063003202f41d1898680fb066412f40058d8a005c01d86ed0df601742ae8225000a15441b0836d04921bbc37382d3058609ec22582c903120fdc1cd845301460064140405d802e00ec015c6ed1506000426489e0802f005c37980551505005e02e81710d8a00dc1c986f3010a)))) (q (q (ReplayFast.packedGroup 6 0x33606680d881d303a402fc05f1495033e06780e681d3000c04080f501ee03a202bc057001d04160018008810702ac0ae40138026020a00bc0170105040e081808280bf017c0414005800a020a07fc0ff01050396072808281f707b404140f9831e020a07bc219010503d60e1808281a7034c04140df81be020a01fc03f0105036e06d8082807300e404140f3953a020a078c821010503be334808281d3217404140998132020a038c071010501b6036808281c30af404140dd8586020a06cc44d0105035e21e808281ab03bc04140cf892a020a066c2b30105031615b8082817f125c04140ab8aba020a052c04b0259017602e806680c704d40a0841d00c50226433842480df01ec025805500de016425780fd00fa0222033c0a50156019a04fc04b00b1018e0318518813b01e4487402781ce027401380bf013d03060018080817f0294016408181661b22016c081005a019a058c12100a5027e040802d016204b2041c0030e450206040809e805b020c016409f813e0982058c04700cd009e02580a100aa0134013825b016100b6016825e816b000c394400b81f6002c091408794c21c7a01bc089006e021a056c289013e04ba008c14d002202b403340b1821a0382056c11b01c102ae0a580e0808f011c070404b80960382050c0a101c102960a880e0809f013c070409f81ee038204dc59d02b5024e2ce85c2812316740db40898b6625ea043c5b712f5020e146897a81030a3c4bd407f881e25ea03ec41112f501ee2bc897a80ef15ec4bd4073927602d2035c5630b4501962b8824480a705cc42840458b06169201fc04d01a9004e21e8128800b03bc002400780ca0382001c26901c2001c00180130ab6292c01f80c5023d00fe05080f08027048c00580450025000e003826901c203040018047007e01cc0528a4b00a6024409b403f84d203840018151008e001c51580c100d609a4070809b0161000e060800704d20384001803f01ea01cc3d48a4b12f60394048403f84d203840018007018200fc07c80f700ce027c035c97b0526033201fc26901c2000c00380c104c21ff43d4897b01ca03cc048400784d20384135803f0136000c003807b0e2201f403580d900ee03dc033804b005a024a03ec003013609c413b810712f6013c04f82fd021d01ae545826b00d61e4c0fe800704d2038401f80030136090c4b2804f0472043a035c007007e09a4070826b0006026c121850300ee259407b804f00d6019a03dc60101c1001e13480e1007e026c281826901c209ac1898087007e000c06b80f70096024c54580ad0f2607f407a82710136030403380890f5203a44bd8053000e0244129829f026202fa01fc26901c209ac08280a1009603cc086807f00f6020c04080cf0142012c501808704b609644b2807d015600fa067c26901c209ac08280f300fe020402580cf004d01fe08280a100960434079811d1406019c0168015015a1e24029807e819f09ac029878880fb037407a813c808b011403e40b18006033a03ec0b104d601f2058c26b0246002c350826901c2085409b407d8246002c350826901c2026c09b80b100f904de04d800312f6033e04f8503026d0116091804504d2038407280cf0006027c09c4045808a25ea09cc0e5019e000c06780d9026f019c3d487be82471d9c072846e813f00b404f40358002039a00bc55d002e010415b8493109e0c5401a8551024504ce51280e0825b043c070412980e203fa093c58d04da0022092c5831305048e2ae8862803b023400e40e3820a1ca2061c6c900161b4a001c04b0136000c087409381fa015401340038006024c2a480c3019b031418a40939476000c17e804b005a014c061806f00da0c52035c02d0159000e03582fd037a154c00184b100e228ea004c0090d9101ae17e81bd0aa6000c03984b0802b0154045400385fa024c2a484df09ee12ac0f282310a0225ec0aa8597002a089400186fd0e0a01ac38740038006039c07180cd0d91038e035846e802b167404981550a92165c2a485550136261c32d80e3002a00fa090c09301c1003e0078850813b0274070400f801e028402580f30712019400a80e8807f028401f411f80e60c5208cc16302ea1ec44b981ee81b3026c28140b1809603640584115805614540e981d50fd50446111822106320c72068c585096a0492000c00101a101a629d8068811f1634047410b8232101a02ec02d00b90416350800b0ed9040e24a821c82031bf4382800b0d1d033e067876681d307a40f18026819f033c391400581d20012056c0ad000903fe3fb800480ff01fc00240fd9076001207ac909000903ce0c2800481e3040c00240df828e001206ac0d5000903760a28004807f00fc002408b8116001206dc165000900e601c800481af284400240d1917e0012066c4510009031631a80048187035c00240b181be0012055c1c50009029e4858004814b1e7c00240998c720012044c9070009011e0238004810f06ec0024073898e0012038c4c50009012e025800480df0734002404f809e0012036c4d9000901760e4800480b3073c002405582ce0012029c16d000901461078004809b0844002403783e207aa016c1b9000900ae0ed81dd0fd5009e0e38004803f1bf401b86c880371394006400f83ea0012006c00d00e2000c00f81010ad20164068853507ee) (ReplayFast.packedGroup 5 0x11c0288058800f0b6c003800981ca0022003c001000e1c5c1a180e50e52142c0a98055032a1a4433e8005001601dc007800d07ee107c2c7805a801f01dc03880e901ae089407780f105520db4043400d81d2001401b400b81d21c5c02a8691000211d4285867d0e2a001437e80af008601ec005803700fe01f406f80fd013d002e038806e8003002c0c680010e4d002e005890f0e4e000406c400b81ca002401f8726800b001413680e50169001e05080f4800b03a4007890f000a039407180e70092160c1f7847509ca002c33e87150ad6025c0d380070186006c0178430800f03a402a8195001e243c0248097000a039c23a84e5001615ac2c68583008a024c03583ef04e2044c1fb800d002e040411280a70266037c18a8023009e022c02c8007002203f41e580b90159005e04b867d0032163c25a819b00e5003607480970ad61394022811308ea19f4404800d114201a4119400f81ca0414074804901ca02d400280e7032a005c01581ab018a000c074856b09ca11d4075858300d60fdc0ef8375001e08b4042804308060b2403280ed08ba044421c89b503b201b40c1400f81d21bf400780430152083200bc049000a039c00180e901ca02d4272812500860db42c1847500d610041fb81950cfa003437e8581002e06ac06283b30686028c28b8025008208aa00bc0a100e90036074867d0b0602dc2b584e508ea03ac0358401017a077c13e8019096a219c113814100650016002890f001601e40104005801a0014024803b007e000c0748017018a11e40d586c90052007402182e70552163435980138142004a00ec581003a00f201fc0dd01b500ee2c6809b0072000c093403981d2142c06780ab01aa00fc06d8055009a00e407081030a4a053c0308090800b0014010c00101690016002800b01390016002800d848202d2002c049001a00140078043000603a437e803b0d91003e084858d0156003a002c0e9001a005c062847904aa001402180e901b60264154802105cd001600680e906da042400b81ab000a02ea006c58d04aa012404d80bf00061bf438a867d001a1b22062c0030e2d02fe074850b019e00e401f80db0646032200ec0ab003900f6480803c80db184425b820a80c70aa4009405b81d20d0c23a812b00c6107a020c0e903a6075415240338b1e109200cc115003100ae062804101420e22011c055017e01b4066400d81d2159423d811902f6003446f82950eaa00ac08b805b04ba175401181410c3e068c01984eb0505004e055838f0aa20dbc07f801300da0c5207ac05501f5030e061868a805f00bc25a81ae81d3039405a800301d2027206cc07901c5)) (q (ReplayFast.packedGroup 3 0xd400180810002039c359805301aa0154026805c800f000435980b0800b243c0728001000a02ac02b40058006001402f8728800b16340028177000100162c68005000602ca002c0050006001c07480090e3e018c530400981060002002c0050006023a003c0010d9203e438b400580060014364858d0d66009c000400581ce163404d800300721b22000c003000e0004002826d0e521f540794007800e243c07280ca800f0374009400181d2000423a85650d221c540028007121e002409d8095056a0fac1f38889123a031c018810b14a900260048007121e1a44002809701ca002e02a872907ca279c06984b3005a) (q (ReplayFast.packedGroup 1 0x4394826d00160234052804b002a019a004c00501d2000400487290aca03441f2867d0e2a27bc27280bd0b06007c0228053050a09f409880888013) (ReplayFast.packedGroup 0 0x300020394060400181ca001c0ca8009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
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
  intro h22 h26 h28 h30 h44 h50 h58 h60 h64 h66 h90 h93 h96 h110 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1202,Z2392,Z3470⟩,⟨(R u71 Z368 71),(R Z1574 u29 29),(R u60 Z2665 60),Z3923⟩,⟨(R u30 Z668 30),Z1869,Z2847,Z4039⟩,⟨Z935,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3041 121),Z4151⟩⟩,⟨⟨Z141,(R u57 Z1250 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u66 Z484 66),(R u37 (R u1 Z1666 1) 37),(R Z2699 u124 124),Z3958⟩,⟨(R u71 Z739 71),(R u37 Z1913 37),Z2903,(R Z4072 u96 96)⟩,⟨(R (R Z994 u28 28) u148 148),Z2201,Z3231,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z187,Z1386,(R (R Z2537 u81 81) u97 97),Z3668⟩,⟨Z546,(R u66 Z1757 66),Z2783,Z3978⟩,⟨Z776,Z2026,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4108 u50 50)⟩,⟨Z1106,Z2260,Z3304,Z1106⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u93 Z1496 93) u94 94) u125 125),Z2626,Z3817⟩,⟨Z588,Z1828,Z2807,(R Z4000 u22 22)⟩,⟨Z864,Z2064,Z2999,Z4130⟩,⟨(R u71 Z1161 71),Z2335,Z3351,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1209,Z2409,Z3488⟩,⟨(R u1 Z389 1),(R u93 Z1591 93),Z2676,Z3939⟩,⟨(R (R Z701 u94 94) u110 110),(R u37 Z1879 37),Z2858,Z4043⟩,⟨Z950,(R Z2165 u110 110),(R u57 Z3116 57),(R Z4156 u50 50)⟩⟩,⟨⟨Z161,(R u30 (R u26 Z1305 26) 30),Z2480,Z3633⟩,⟨Z503,Z1712,(R u37 Z2714 37),Z3963⟩,⟨(R u71 Z748 71),(R Z1957 u110 110),Z2910,(R Z4077 u96 96)⟩,⟨Z1001,Z2217,(R (R Z3235 u64 64) u191 191),Z1001⟩⟩,⟨⟨Z289,Z1390,Z2591,Z3696⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1773,Z2790,(R Z3984 u96 96)⟩,⟨Z780,Z2033,(R u121 Z2934 121),Z4113⟩,⟨(R Z1124 u94 94),(R Z2270 u124 124),(R (R Z3316 u96 96) u124 124),(R Z1124 u94 94)⟩⟩,⟨⟨Z334,(R u30 (R u26 Z1512 26) 30),Z2642,Z3823⟩,⟨Z593,(R (R Z1843 u44 44) u164 164),Z2815,(R Z4006 u22 22)⟩,⟨Z903,(R u57 Z2076 57),(R u60 (R u57 Z3003 57) 60),Z4135⟩,⟨(R u71 Z1169 71),Z2343,Z3382,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1221,Z2427,Z3500⟩,⟨(R u26 Z450 26),Z1597,Z2683,(R Z3945 u96 96)⟩,⟨(R u7 Z710 7),(R u101 Z1891 101),Z2875,Z4048⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2169 u110 110),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4161⟩⟩,⟨⟨(R u66 Z178 66),(R (R Z1362 u28 28) u155 155),(R Z2485 u110 110),Z3645⟩,⟨Z515,Z1749,(R Z2748 u125 125),Z3969⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),(R u57 Z2921 57),(R Z4091 u50 50)⟩,⟨Z1019,Z2221,Z3246,Z1019⟩⟩,⟨⟨(R u7 Z304 7),Z1428,Z2607,Z3752⟩,⟨Z575,Z1799,Z2794,Z3989⟩,⟨Z795,Z2053,(R u121 Z2942 121),Z4118⟩,⟨Z1129,Z2276,Z3320,Z1129⟩⟩,⟨⟨(R u7 Z342 7),Z1553,Z2646,Z3866⟩,⟨Z597,Z1847,Z2829,(R Z4010 u22 22)⟩,⟨Z917,(R u121 Z2102 121),(R u57 Z3013 57),Z4140⟩,⟨(R u71 Z1175 71),Z2351,Z3388,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1235,Z2435,Z3550⟩,⟨(R u26 Z459 26),(R u30 Z1609 30),Z2692,Z3952⟩,⟨(R u7 Z723 7),(R u37 Z1907 37),(R (R Z2885 u64 64) u184 184),(R Z4068 u96 96)⟩,⟨Z973,(R (R Z2193 u44 44) u171 171),(R (R (R Z3208 u94 94) u110 110) u125 125),Z973⟩⟩,⟨⟨(R u66 Z182 66),(R (R Z1366 u28 28) u155 155),(R u57 Z2503 57),Z3661⟩,⟨Z538,(R u66 Z1753 66),(R (R Z2776 u22 22) u50 50),Z3973⟩,⟨Z770,(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57),Z4103⟩,⟨(R u93 Z1051 93),Z2253,(R Z3263 u125 125),(R u93 Z1051 93)⟩⟩,⟨⟨(R u7 Z315 7),(R u93 Z1487 93),(R Z2616 u179 179),Z3757⟩,⟨Z581,Z1818,Z2798,(R Z3993 u50 50)⟩,⟨(R Z808 u96 96),Z2057,(R u121 Z2977 121),Z4124⟩,⟨(R u7 Z1146 7),(R u101 Z2317 101),Z3324,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z363 71),Z1562,(R u60 Z2655 60),(R Z3901 u22 22)⟩,⟨(R u93 Z635 93),Z1865,Z2837,(R Z4015 u22 22)⟩,⟨Z922,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3037 121),Z4145⟩,⟨Z1191,Z2383,Z3427,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1203 u22 22),Z2394,Z3471⟩,⟨(R u71 Z369 71),(R Z1577 u29 29),Z2666,(R Z3927 u50 50)⟩,⟨Z679,Z1870,Z2850,Z4040⟩,⟨Z938,Z2145,(R u57 Z3106 57),Z4152⟩⟩,⟨⟨Z158,(R u57 Z1251 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩,⟨Z493,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3959⟩,⟨(R u71 Z742 71),(R u101 Z1932 101),Z2906,(R (R Z4073 u50 50) u96 96)⟩,⟨(R (R Z995 u28 28) u148 148),Z2203,(R (R Z3232 u64 64) u191 191),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u66 Z284 66),Z1387,Z2588,Z3670⟩,⟨Z547,(R u66 Z1758 66),Z2784,Z3979⟩,⟨Z777,Z2028,(R u121 Z2930 121),Z4109⟩,⟨Z1108,Z2262,(R (R Z3312 u96 96) u124 124),Z1108⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2627,Z3820⟩,⟨Z590,Z1831,Z2808,(R (R Z4002 u22 22) u96 96)⟩,⟨(R u26 Z866 26),(R u57 Z2067 57),(R u60 (R u57 Z3000 57) 60),Z4131⟩,⟨(R u71 Z1163 71),Z2340,Z3352,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1212,Z2411,Z3491⟩,⟨(R u1 Z401 1),(R u93 Z1592 93),Z2677,Z3940⟩,⟨(R (R Z702 u94 94) u110 110),(R u37 Z1880 37),Z2859,(R Z4044 u50 50)⟩,⟨Z952,(R Z2166 u110 110),(R u57 Z3117 57),(R Z4157 u50 50)⟩⟩,⟨⟨(R Z162 u2 2),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2482 u110 110),Z3635⟩,⟨Z509,Z1723,(R u101 Z2729 101),(R Z3965 u96 96)⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1962 7) 37),Z2911,(R Z4078 u96 96)⟩,⟨Z1005,Z2218,(R (R Z3236 u64 64) u191 191),Z1005⟩⟩,⟨⟨(R u66 Z290 66),Z1391,Z2592,Z3742⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1787,Z2791,Z3985⟩,⟨Z785,Z2034,(R u121 Z2936 121),Z4114⟩,⟨(R Z1126 u94 94),(R Z2273 u124 124),Z3317,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z339 7),(R u30 (R u26 Z1513 26) 30),Z2643,Z3824⟩,⟨Z594,(R (R Z1844 u44 44) u164 164),Z2817,(R Z4007 u22 22)⟩,⟨(R u66 Z906 66),(R u57 Z2080 57),(R u57 Z3010 57),Z4136⟩,⟨(R u71 Z1171 71),Z2344,Z3384,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1224,Z2430,Z3505⟩,⟨(R u26 Z452 26),Z1598,Z2685,Z3946⟩,⟨(R u7 Z713 7),(R u101 Z1901 101),(R (R Z2880 u64 64) u184 184),Z4049⟩,⟨(R (R Z969 u67 67) u81 81),Z2170,(R (R Z3205 u110 110) u125 125),Z4163⟩⟩,⟨⟨(R u66 Z179 66),(R (R Z1363 u28 28) u155 155),(R Z2487 u110 110),Z3647⟩,⟨Z519,Z1750,Z2753,Z3970⟩,⟨Z764,(R u101 (R u71 Z1988 71) 101),(R u57 Z2922 57),Z4095⟩,⟨Z1020,Z2222,(R Z3258 u125 125),Z1020⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1442 u90 90) u96 96) u124 124),Z2610,Z3753⟩,⟨Z576,(R (R Z1813 u67 67) u97 97),Z2795,Z3990⟩,⟨Z797,Z2054,(R u121 Z2943 121),(R Z4120 u50 50)⟩,⟨(R u7 Z1135 7),(R u37 Z2278 37),Z3321,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1558,Z2647,Z3868⟩,⟨Z598,Z1854,Z2833,(R (R Z4011 u22 22) u50 50)⟩,⟨Z918,(R (R Z2112 u73 73) u97 97),(R u57 Z3014 57),(R Z4141 u50 50)⟩,⟨Z1182,Z2353,Z3390,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u26 Z1239 26) 57),Z2444,Z3551⟩,⟨(R u66 Z477 66),Z1614,(R Z2694 u124 124),(R Z3954 u50 50)⟩,⟨(R u7 Z725 7),(R u37 Z1908 37),Z2890,(R Z4069 u96 96)⟩,⟨Z976,(R (R Z2194 u44 44) u171 171),(R (R (R Z3209 u94 94) u110 110) u125 125),Z976⟩⟩,⟨⟨(R u66 Z183 66),Z1373,(R u121 Z2516 121),Z3663⟩,⟨(R (R Z540 u67 67) u73 73),(R u66 Z1754 66),(R (R Z2778 u22 22) u50 50),(R Z3974 u50 50)⟩,⟨Z771,Z2011,(R u57 Z2926 57),Z4105⟩,⟨(R u93 Z1058 93),Z2254,Z3292,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 Z316 7),(R u93 Z1490 93),(R Z2618 u179 179),Z3811⟩,⟨Z582,Z1819,Z2799,Z3994⟩,⟨(R Z809 u96 96),Z2059,(R u121 Z2978 121),Z4125⟩,⟨(R u7 Z1148 7),(R (R Z2325 u110 110) u125 125),Z3325,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1563,(R u60 Z2656 60),Z3905⟩,⟨(R (R Z647 u69 69) u73 73),Z1866,Z2841,(R Z4016 u22 22)⟩,⟨Z926,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3038 121),Z4146⟩,⟨Z1199,Z2385,Z3430,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z1205 u22 22),Z2404,Z3472⟩,⟨(R u71 Z370 71),(R Z1579 u29 29),(R u60 Z2667 60),Z3935⟩,⟨Z680,(R u37 Z1873 37),Z2855,Z4041⟩,⟨Z943,Z2152,(R u57 Z3110 57),(R Z4153 u50 50)⟩⟩,⟨⟨Z159,(R u121 (R u93 Z1274 93) 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨Z496,(R u37 (R u1 Z1677 1) 37),(R u37 Z2706 37),Z3960⟩,⟨(R u71 Z745 71),(R u101 Z1934 101),Z2907,(R Z4074 u96 96)⟩,⟨(R (R Z996 u28 28) u148 148),Z2205,(R (R Z3233 u64 64) u191 191),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u66 Z285 66),Z1388,Z2589,Z3689⟩,⟨Z548,(R Z1759 u97 97),Z2786,(R Z3980 u22 22)⟩,⟨Z778,Z2029,(R u121 Z2932 121),Z4110⟩,⟨Z1109,Z2264,(R (R Z3313 u96 96) u124 124),Z1109⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2639,Z3821⟩,⟨Z591,(R (R Z1839 u44 44) u164 164),Z2811,(R Z4003 u22 22)⟩,⟨(R (R (R Z887 u2 2) u22 22) u50 50),(R u57 Z2070 57),(R u60 (R u57 Z3001 57) 60),Z4132⟩,⟨(R u71 Z1165 71),Z2341,Z3353,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1215,Z2414,Z3495⟩,⟨Z440,(R u93 Z1594 93),Z2679,(R Z3941 u22 22)⟩,⟨(R (R Z703 u94 94) u110 110),(R u37 Z1885 37),Z2862,Z4045⟩,⟨Z961,Z2167,Z3158,Z4158⟩⟩,⟨⟨(R Z163 u2 2),Z1341,(R Z2483 u110 110),Z3641⟩,⟨Z512,(R (R Z1735 u2 2) u50 50),(R u101 Z2736 101),Z3966⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z2919 57),Z4085⟩,⟨Z1017,Z2219,Z3244,Z1017⟩⟩,⟨⟨(R u66 Z291 66),Z1392,Z2593,Z3745⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1788,Z2792,Z3987⟩,⟨Z788,Z2050,(R u121 Z2937 121),Z4115⟩,⟨(R Z1127 u94 94),(R Z2274 u124 124),Z3318,(R Z1127 u94 94)⟩⟩,⟨⟨(R u7 Z340 7),(R u30 (R u26 Z1519 26) 30),Z2644,Z3825⟩,⟨Z595,Z1845,Z2821,(R Z4008 u22 22)⟩,⟨(R u66 Z909 66),(R u121 Z2093 121),(R u57 Z3011 57),Z4138⟩,⟨(R u71 Z1172 71),Z2345,Z3385,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1227,Z2432,Z3545⟩,⟨Z453,(R Z1604 u96 96),Z2686,Z3949⟩,⟨(R u7 Z714 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z2881 u64 64) u184 184),(R Z4065 u96 96)⟩,⟨Z970,Z2188,(R (R Z3206 u94 94) u125 125),Z4164⟩⟩,⟨⟨(R u66 Z180 66),(R (R Z1364 u28 28) u155 155),Z2488,Z3649⟩,⟨Z525,(R u66 Z1751 66),Z2755,Z3971⟩,⟨Z765,(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57),Z4099⟩,⟨Z1021,Z2250,(R Z3259 u125 125),Z1021⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1443 u90 90) u96 96) u124 124),Z2613,Z3754⟩,⟨Z577,(R (R Z1814 u67 67) u97 97),Z2796,Z3991⟩,⟨Z799,Z2055,(R u121 Z2944 121),(R Z4121 u50 50)⟩,⟨(R u7 Z1137 7),(R Z2299 u173 173),Z3322,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1559,(R u60 Z2652 60),Z3895⟩,⟨(R (R Z620 u5 5) u29 29),Z1858,Z2834,(R Z4012 u22 22)⟩,⟨Z919,Z2117,(R u57 Z3015 57),Z4142⟩,⟨Z1187,Z2354,Z3424,Z1187⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 (R u26 Z1244 26) 57),Z2450,Z3599⟩,⟨Z479,(R u30 Z1620 30),(R Z2695 u124 124),Z3955⟩,⟨(R u71 Z733 71),(R u37 Z1910 37),Z2896,(R Z4070 u96 96)⟩,⟨Z982,(R (R Z2195 u44 44) u171 171),Z3211,Z982⟩⟩,⟨⟨Z184,Z1374,(R u121 Z2519 121),Z3665⟩,⟨(R (R Z541 u67 67) u73 73),Z1755,Z2780,Z3975⟩,⟨Z774,Z2022,(R u57 Z2927 57),Z4106⟩,⟨(R u93 Z1064 93),Z2256,Z3293,(R u93 Z1064 93)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u93 Z1494 93) u94 94),(R Z2619 u179 179),Z3813⟩,⟨Z584,Z1822,Z2800,Z3995⟩,⟨(R u1 Z814 1),Z2060,(R u121 Z2980 121),Z4128⟩,⟨(R u7 Z1149 7),Z2330,Z3327,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1571,Z2657,(R Z3909 u96 96)⟩,⟨Z652,Z1867,Z2843,(R Z4035 u96 96)⟩,⟨Z928,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3039 121),(R Z4147 u50 50)⟩,⟨Z1200,Z2388,Z3445,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z1206 u22 22),Z2408,Z3475⟩,⟨Z386,(R u93 Z1590 93),Z2674,Z3937⟩,⟨(R Z699 u94 94),(R u37 Z1875 37),Z2856,Z4042⟩,⟨Z948,(R Z2164 u110 110),(R u57 Z3111 57),(R Z4154 u50 50)⟩⟩,⟨⟨Z160,(R u30 (R u26 Z1293 26) 30),Z2467,Z3632⟩,⟨Z499,(R u37 (R u1 Z1678 1) 37),(R u37 Z2712 37),(R Z3961 u22 22)⟩,⟨(R u71 Z746 71),(R u101 Z1937 101),Z2909,(R Z4075 u96 96)⟩,⟨Z998,Z2214,(R (R Z3234 u64 64) u191 191),Z998⟩⟩,⟨⟨Z287,Z1389,Z2590,Z3690⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1765,Z2788,Z3982⟩,⟨Z779,Z2031,(R u121 Z2933 121),Z4112⟩,⟨(R Z1123 u94 94),Z2267,(R (R Z3315 u96 96) u124 124),(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R u93 Z1499 93) u125 125),Z2641,Z3822⟩,⟨Z592,(R (R Z1842 u44 44) u164 164),Z2813,(R Z4005 u22 22)⟩,⟨(R u66 Z902 66),(R u57 Z2074 57),(R u60 (R u57 Z3002 57) 60),(R Z4134 u50 50)⟩,⟨(R u71 Z1167 71),Z2342,Z3359,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1220,Z2420,Z3496⟩,⟨Z444,(R u93 Z1595 93),Z2680,Z3943⟩,⟨(R (R Z704 u94 94) u110 110),(R u37 (R Z1888 u5 5) 37),Z2869,Z4046⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2168 u110 110),(R u30 Z3178 30),Z4160⟩⟩,⟨⟨(R Z164 u2 2),Z1358,(R Z2484 u110 110),Z3644⟩,⟨Z514,(R (R Z1737 u2 2) u50 50),(R u101 Z2742 101),Z3968⟩,⟨Z754,(R u37 (R u7 Z1973 7) 37),(R u57 Z2920 57),Z4087⟩,⟨Z1018,Z2220,Z3245,Z1018⟩⟩,⟨⟨Z293,Z1393,Z2594,Z3746⟩,⟨Z574,Z1791,Z2793,Z3988⟩,⟨Z791,Z2052,(R u121 Z2938 121),Z4116⟩,⟨(R Z1128 u94 94),(R Z2275 u124 124),Z3319,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z341 7),(R u30 (R (R Z1524 u22 22) u29 29) 30),Z2645,Z3854⟩,⟨Z596,Z1846,Z2824,(R Z4009 u22 22)⟩,⟨(R (R Z912 u81 81) u90 90),(R u121 Z2096 121),(R u57 Z3012 57),Z4139⟩,⟨(R u71 Z1174 71),Z2346,Z3386,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R Z1233 u96 96),Z2433,Z3548⟩,⟨(R u26 Z456 26),(R u30 Z1608 30),Z2689,Z3951⟩,⟨(R u7 Z722 7),(R u37 Z1906 37),(R (R Z2884 u64 64) u184 184),(R Z4067 u96 96)⟩,⟨Z971,(R (R Z2191 u44 44) u171 171),(R (R (R Z3207 u94 94) u110 110) u125 125),Z4167⟩⟩,⟨⟨(R u66 Z181 66),(R (R Z1365 u28 28) u155 155),(R u57 Z2499 57),Z3651⟩,⟨Z529,Z1752,Z2767,Z3972⟩,⟨Z768,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57),Z4101⟩,⟨Z1022,Z2251,(R Z3260 u125 125),Z1022⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z2615 u179 179),Z3756⟩,⟨Z579,(R (R Z1817 u67 67) u97 97),Z2797,Z3992⟩,⟨Z802,Z2056,(R (R u121 Z2945 121) u125 125),Z4122⟩,⟨(R u7 Z1139 7),(R u101 Z2313 101),Z3323,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z362 71),Z1560,Z2653,Z3899⟩,⟨(R u93 Z628 93),Z1861,Z2836,(R Z4013 u22 22)⟩,⟨Z921,Z2135,(R u121 Z3036 121),Z4143⟩,⟨Z1189,Z2382,Z3425,Z1189⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 (R u26 Z1245 26) 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u66 Z481 66),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2698 u124 124),Z3956⟩,⟨(R u71 Z736 71),(R u37 Z1911 37),Z2902,(R Z4071 u96 96)⟩,⟨(R (R Z992 u28 28) u148 148),Z2198,Z3225,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z185,Z1384,(R u121 Z2525 121),Z3666⟩,⟨(R (R Z545 u67 67) u73 73),(R u66 Z1756 66),Z2781,Z3976⟩,⟨Z775,Z2025,(R u57 Z2928 57),Z4107⟩,⟨(R (R Z1072 u69 69) u81 81),Z2258,Z3298,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z2620 u179 179),Z3816⟩,⟨Z586,Z1825,Z2806,Z3997⟩,⟨(R u1 Z821 1),Z2061,(R (R Z2998 u90 90) u124 124),Z4129⟩,⟨(R u71 Z1158 71),Z2332,Z3328,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1572,(R u60 Z2664 60),Z3921⟩,⟨(R u30 Z664 30),Z1868,Z2845,Z4038⟩,⟨Z932,(R (R Z2142 u58 58) u170 170),(R u121 Z3040 121),Z4148⟩,⟨Z1201,Z2389,Z3469,Z1201⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
