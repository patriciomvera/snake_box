import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2226074 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138552693194836) (lf 286725) (lf 286725)) (lf 66524816023577) (lf 8265136760400524181660) (lf 3424567)) (node (lf 117108525703317) (lf 680003) (lf 1908841) (lf 3424613)) (node (lf 10805829783) (lf 14832738501) (lf 140203773485287) (lf 14227767303)) (node (lf 3288719399) (lf 999917878962077846) (lf 16980476124) (lf 12214632502))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 8389140509) (lf 9371954918371161129118) (lf 3522881)) (node (lf 963857191877664902) (lf 116561924366530) (lf 16712081641) (lf 3408241)) (node (lf 53330676293661) (lf 62128917192781) (lf 1085498367650955440) (lf 100065759117336)) (node (lf 62125695688749) (lf 119311307448473) (lf 3227907) (lf 109964048269376))) (node (node (lf 1302673) (lf 69823216672799) (lf 1859683) (lf 3293515)) (node (lf 119307280507017) (lf 12101532530700077023300) (lf 16846250155) (lf 3219847)) (node (lf 123708011454617) (lf 5704933395) (lf 2039929) (lf 10469531676)) (node (lf 1466419) (lf 16846135515) (lf 3211535) (lf 15033983072))) (node (node (lf 5436219409) (lf 9371806279240076607646) (lf 1892455) (lf 3359067)) (node (lf 6241394717) (lf 1679555) (lf 131957302051020) (lf 10470088732)) (node (lf 127005875364007) (lf 990910679573217428) (lf 8523833403) (lf 1695788)) (node (lf 34638307680279) (lf 68725718556749) (lf 3440927) (lf 138551887888456)))) (node (node (node (node (lf 1409359877) (lf 126458199326806) (lf 1409359877) (lf 1409359877)) (lf 1126004372998078634) (lf 69825498701911) (lf 3359035)) (node (lf 1237015) (lf 1728707) (lf 66528037642343) (lf 3424615)) (node (lf 14966579355) (lf 14832738445) (lf 1974385) (lf 819207)) (node (lf 7449468967) (lf 136903762043093) (lf 69826438225983) (lf 105565599039546))) (node (node (node (lf 9740205138888510980100) (lf 138554572243056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1423205655862673436) (lf 53332690051105) (lf 3227975)) (node (lf 31337759301653) (lf 98531217785703672605851654) (lf 7449976939) (lf 3359091)) (node (lf 53330676293649) (lf 62128917192721) (lf 1007667) (lf 109961363914776)) (node (lf 62125695672337) (lf 136904298930329) (lf 3326211) (lf 12885721152))) (node (node (lf 1433759) (lf 106115691405471) (lf 7181492323) (lf 3342673)) (node (lf 972865490711134344) (lf 12101532530700077006856) (lf 68726792478765) (lf 3441021)) (node (lf 8265006124671624741008) (lf 14698586323) (lf 206716307046456) (lf 117658213859356)) (node (lf 3959840803) (lf 1810525) (lf 3326223) (lf 15436636262))) (node (node (lf 3422724115) (lf 4362592289) (lf 61029808365639) (lf 3244383)) (node (lf 720662262378037388) (lf 1925315) (lf 69826572574823) (lf 12214919222)) (node (lf 1450121) (lf 1761367) (lf 16980598971) (lf 819244)) (node (lf 11437233557518980268054) (lf 105181121517887267174711324) (lf 3326241) (lf 819279)))) (node (node (node (node (lf 73735) (lf 126458870415456) (lf 73735) (lf 73735)) (lf 4362559533) (lf 69825364418591) (lf 3326269)) (node (lf 47832446984211) (lf 55530505183301) (lf 62129454227529) (lf 3359083)) (node (lf 1318945) (lf 778319) (lf 62129856913457) (lf 16107233392)) (node (lf 16040468655) (lf 123709622509721) (lf 1720444884026638398) (lf 116560715481146))) (node (node (lf 900803498022609030) (lf 35738356211743) (lf 1585320401457250336) (lf 3408201)) (node (lf 31338296188937) (lf 8486430125394151096454) (lf 109412288176133265261609002) (lf 3375481)) (node (lf 106113677910173) (lf 132506252353737) (lf 1666398938913718322) (lf 126454038577176)) (node (lf 12953460911) (lf 9150593986187843240088) (lf 3514795) (lf 139650862661696))) (node (node (lf 1140957193) (lf 140200686117047) (lf 15772475619) (lf 3473749)) (node (lf 10404368998033204142098) (lf 7969930299079227113608) (lf 68727060930605) (lf 3383707)) (node (lf 1368103) (lf 46734814781461) (lf 16712007896) (lf 131951865233436)) (node (lf 12550856883) (lf 68725718605909) (lf 3227927) (lf 16913031292))) (node (node (lf 46730922074131) (lf 12953567408) (lf 13208364209916567371846) (lf 3375457)) (node (lf 990879889489035404) (lf 5436448837) (lf 69826438324271) (lf 12886007872)) (node (lf 32438613270563) (lf 1540282755446358038) (lf 16846250171) (lf 16912449580)) (node (lf 104465887019174) (lf 139103322218709) (lf 3309863) (lf 16643981391)))) (node (node (node (node (lf 1122439) (lf 16107044964) (lf 1122439) (lf 1122439)) (lf 8389091373) (lf 140202833862815) (lf 3408193)) (node (lf 100615985504407) (lf 97926090784102505085681668) (lf 132506789404873) (lf 3244399)) (node (lf 53330676293663) (lf 1827023) (lf 13577312605488510992432) (lf 16912539772)) (node (lf 12819226791) (lf 123709622493385) (lf 140203706269886) (lf 138550948364346))) (node (node (lf 253969) (lf 34638576148511) (lf 123709890961569) (lf 3162443)) (node (lf 10330428900450345582600) (lf 57729796874311) (lf 16040943843) (lf 3473785)) (node (lf 106113677893785) (lf 8855446076609906966672) (lf 1859795) (lf 10469343260)) (node (lf 16174817457) (lf 1794139) (lf 3227913) (lf 14227767363))) (node (node (lf 3288473609) (lf 140200551833775) (lf 1603340847951945826) (lf 3424599)) (node (lf 119859250970779) (lf 8560262142083443753096) (lf 110016824881924623630630988) (lf 3506559)) (node (lf 10847144912193109417990) (lf 1531270608053633044) (lf 8389615707) (lf 12482723884)) (node (lf 31339772796951) (lf 53332555767837) (lf 3473689) (lf 123158724870216))) (node (node (lf 46731190509573) (lf 12953452704) (lf 1071984270166999206) (lf 3514795)) (node (lf 6375596059) (lf 14027432133) (lf 140203907735787) (lf 13422362631)) (node (lf 15704899755) (lf 119311441748119) (lf 139105067180253) (lf 109963377180726)) (node (lf 855784546461073558) (lf 139103053717709) (lf 3178801) (lf 14227898452))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139652204838996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1531963) (lf 1826911) (lf 3473719)) (node (lf 14295441557) (lf 811075) (lf 62129454243941) (lf 3457381)) (node (lf 12819112095) (lf 15906480325) (lf 8855513644349823500462) (lf 14228185172)) (node (lf 4228259887) (lf 999917328870719638) (lf 2089087) (lf 126456051843126))) (node (node (node (lf 40133852209157) (lf 136354877866086) (lf 40133852209157) (lf 40133852209157)) (lf 8388976669) (lf 9371950412022486253726) (lf 3547567)) (node (lf 1253401) (lf 1630279) (lf 16175145161) (lf 3441009)) (node (lf 35736342700049) (lf 53331750395921) (lf 1085497268139327664) (lf 102264782405656)) (node (lf 62126769446959) (lf 136903762026649) (lf 3252619) (lf 116561118134336))) (node (node (lf 1433745) (lf 96114251527134608856825886) (lf 6913040483) (lf 3342667)) (node (lf 720660063086346376) (lf 12101424440460528091144) (lf 1941613) (lf 3375485)) (node (lf 123708011454609) (lf 6107619411) (lf 25233924200) (lf 13087506460)) (node (lf 3959873587) (lf 14832853147) (lf 3244303) (lf 819267))) (node (node (lf 11879587985) (lf 1581121) (lf 57731273482311) (lf 3195229)) (node (lf 6241361941) (lf 1794253) (lf 138554573168844) (lf 360455)) (node (lf 1368201) (lf 972894631594852500) (lf 17114833147) (lf 14227767340)) (node (lf 34638307581975) (lf 51132995575837) (lf 3522847) (lf 14227767375)))) (node (node (node (node (lf 4630585349) (lf 131955757547606) (lf 4630585349) (lf 4630585349)) (lf 1126004372998078618) (lf 53332690001951) (lf 3522875)) (node (lf 30238247673875) (lf 1859779) (lf 62129454243913) (lf 3457383)) (node (lf 12819095703) (lf 15906480269) (lf 62129856946281) (lf 1106020)) (node (lf 7449600047) (lf 119311441764505) (lf 1720444884832075870) (lf 13087752250))) (node (node (lf 10268844169) (lf 1564735) (lf 1585320401457348688) (lf 3293511)) (node (lf 31338296188951) (lf 98531217821735768159698950) (lf 7449960547) (lf 3391859)) (node (lf 87045020344130017658339344) (lf 101553901283135817486237712) (lf 811091) (lf 116558433779736)) (node (lf 62126769446929) (lf 136903761928345) (lf 3350935) (lf 126456722931776))) (node (node (lf 1695903) (lf 140200686117051) (lf 6913024035) (lf 3375445)) (node (lf 972865490711117960) (lf 128107668906183) (lf 68727060930661) (lf 3473789)) (node (lf 6644097059) (lf 14698602707) (lf 16712007896) (lf 123155772080156)) (node (lf 3959840787) (lf 53332555817045) (lf 3195157) (lf 16107724912))) (node (node (lf 5570207763) (lf 4362543137) (lf 61029808365607) (lf 3277151)) (node (lf 990879889489084564) (lf 1925339) (lf 62129856897071) (lf 12482723847)) (node (lf 1908913) (lf 52232641470535) (lf 17114816747) (lf 15435874348)) (node (lf 11437260579666835849238) (lf 123709890977949) (lf 3359011) (lf 1695844)))) (node (node (node (node (lf 188423) (lf 136354475212896) (lf 188423) (lf 188423)) (lf 4362559517) (lf 105784551419033653416149022) (lf 3277119)) (node (lf 47832447049751) (lf 55531042054213) (lf 66527500738633) (lf 3195245)) (node (lf 53328528793629) (lf 909391) (lf 62129856716849) (lf 16643981319)) (node (lf 11745452199) (lf 136903762043081) (lf 140204511707358) (lf 12483067962))) (node (node (lf 1155085) (lf 69823350956087) (lf 1585320401323032608) (lf 3424585)) (node (lf 10330428900450345598996) (lf 8486466157489704943750) (lf 16040960235) (lf 3408249)) (node (lf 106113677910169) (lf 132505178546321) (lf 2056419) (lf 131951596797976)) (node (lf 16174686383) (lf 9150562459341049888920) (lf 3547567) (lf 13423370312))) (node (node (lf 2214731789) (lf 140200686117039) (lf 128658297348290) (lf 3490133)) (node (lf 102815008792731) (lf 8560226109437932765320) (lf 68726792429613) (lf 3408255)) (node (lf 56628540137507) (lf 51132995510293) (lf 2056315) (lf 136349911810076)) (node (lf 1458324) (lf 51133398294557) (lf 3277079) (lf 17047249022))) (node (node (lf 46731190509587) (lf 12953567392) (lf 13208364209916567371814) (lf 3408225)) (node (lf 4228128799) (lf 6241787981) (lf 69826438291503) (lf 1597447)) (node (lf 58826892337187) (lf 1540278906820018198) (lf 16846119099) (lf 102266795671606)) (node (lf 104465887019158) (lf 123709890928797) (lf 3309867) (lf 16913129596)))) (node (node (node (node (lf 1237127) (lf 16643981412) (lf 1237127) (lf 1237127)) (lf 8389091357) (lf 140202699612375) (lf 3440961)) (node (lf 118209782161559) (lf 97926681079912863791333380) (lf 16175145191) (lf 3285391)) (node (lf 35736342732825) (lf 1958095) (lf 13577312605488510795824) (lf 17046757502)) (node (lf 16040583343) (lf 136904298930389) (lf 1148555359906676926) (lf 139650460008506))) (node (node (lf 385055) (lf 69823216705591) (lf 1013431976714764448) (lf 3195211)) (node (lf 119307280507029) (lf 44535120453641) (lf 16846282987) (lf 3506553)) (node (lf 106113677893777) (lf 1728595) (lf 1859763) (lf 100066027552796)) (node (lf 16174686353) (lf 6376104027) (lf 3326217) (lf 14228676692))) (node (node (lf 5435957257) (lf 140200551833759) (lf 1603338648727339076) (lf 3473751)) (node (lf 1286173) (lf 745549) (lf 110016824881924623630434348) (lf 3539327)) (node (lf 12282355879) (lf 1531274456545656852) (lf 8389615675) (lf 1597484)) (node (lf 34638441930791) (lf 68725987057741) (lf 3490073) (lf 13422592072))) (node (node (lf 10182728842672787832836) (lf 1597507) (lf 1044962122311188646) (lf 3195235)) (node (lf 4228112407) (lf 14832771277) (lf 140203907735783) (lf 13422878792)) (node (lf 3288703019) (lf 122610110881943) (lf 16980590828) (lf 116560447045686)) (node (lf 35737953558553) (lf 121510330736797) (lf 3309873) (lf 126458065109076))))) (node (node (node (node (node (lf 1589382) (lf 123159664394326) (lf 1589382) (lf 1589382)) (lf 94905178124557991190806554) (lf 53332690034775) (lf 3506487)) (node (lf 14295474325) (lf 1614019) (lf 66527500755045) (lf 3506533)) (node (lf 14966595743) (lf 13758931085) (lf 9372026984762365821102) (lf 14362402902)) (node (lf 7449485359) (lf 123709622509781) (lf 69827243663455) (lf 131953610063926))) (node (node (node (lf 40133852274697) (lf 138553901154406) (lf 40133852274697) (lf 40133852274697)) (lf 1423172670513840156) (lf 1843297) (lf 3195205)) (node (lf 18143619768341) (lf 56630687899719) (lf 16712016073) (lf 3457393)) (node (lf 53328528744465) (lf 62128917192777) (lf 1007715) (lf 105563317338136)) (node (lf 35737416605713) (lf 136904298930377) (lf 3260675) (lf 117660629778496))) (node (node (lf 1302663) (lf 106115691405495) (lf 7181475939) (lf 3178833)) (node (lf 7969714099905612644488) (lf 12101532526851584983048) (lf 62129722712165) (lf 3391869)) (node (lf 8264866511433774596240) (lf 5839151123) (lf 206716307046456) (lf 109961632350236)) (node (lf 3691405347) (lf 14967070875) (lf 3260687) (lf 1597540))) (node (node (lf 1543675923) (lf 4362592313) (lf 61029942616135) (lf 3277149)) (node (lf 121506572230805) (lf 1925325) (lf 1957999) (lf 1105964)) (node (lf 1908903) (lf 990909030104334484) (lf 16980599019) (lf 14362001452)) (node (lf 11437260579666835947558) (lf 68725718556701) (lf 3178785) (lf 14228774996)))) (node (node (node (node (lf 4630683653) (lf 138552827412566) (lf 4630683653) (lf 4630683653)) (lf 1126004372998013082) (lf 69825498701855) (lf 3195197)) (node (lf 30238650343447) (lf 1613893) (lf 66527500755017) (lf 3506535)) (node (lf 14966579351) (lf 663631) (lf 62129856946257) (lf 15435874311)) (node (lf 11879702699) (lf 123709622509769) (lf 1720444884832075838) (lf 109963645616186))) (node (node (lf 13490069641) (lf 35738356244535) (lf 12986944728738600452128) (lf 3342663)) (node (lf 31338296188949) (lf 127008023060679) (lf 7449960491) (lf 3539315)) (node (lf 87046201075363972919820304) (lf 123709085556937) (lf 811059) (lf 117657945423896)) (node (lf 11216124826914795126800) (lf 9150593986187843240136) (lf 3416479) (lf 131954281152576))) (node (node (lf 927837191354318982) (lf 106115691372719) (lf 7181459491) (lf 3391829)) (node (lf 32437673631771) (lf 128107668906181) (lf 62129722662989) (lf 3506557)) (node (lf 6644129827) (lf 981902380739748034) (lf 2040040) (lf 10469802012)) (node (lf 1499315) (lf 68725987057755) (lf 3277077) (lf 16644595832))) (node (node (lf 1220629) (lf 11806208975238511067168) (lf 56631493189671) (lf 3318163)) (node (lf 990879889489084556) (lf 1053962173398220994) (lf 69826572574767) (lf 12483354682)) (node (lf 127555161342088) (lf 47834326425623) (lf 17114816731) (lf 16107044908)) (node (lf 11437260579116744491030) (lf 139103053766869) (lf 3457315) (lf 15435874383)))) (node (node (node (node (lf 319495) (lf 138553498501216) (lf 319495) (lf 319495)) (lf 8389140539) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 55531042086981) (lf 66528037642313) (lf 3309933)) (node (lf 35736342749209) (lf 1712335) (lf 62129722499121) (lf 16644104312)) (node (lf 12819226795) (lf 119311441666201) (lf 140204511707326) (lf 126456320278586))) (node (node (lf 9887797112474236461060) (lf 69823350956079) (lf 123710025212121) (lf 3457353)) (node (lf 10330428896601853558792) (lf 1646665) (lf 15906726115) (lf 3424633)) (node (lf 123708011454623) (lf 132506252353681) (lf 2056403) (lf 136349643374616)) (node (lf 132504104607919) (lf 9150593986187843141784) (lf 3178761) (lf 1597519))) (node (node (lf 5435957261) (lf 140200686117023) (lf 57731139264581) (lf 3359063)) (node (lf 120409073885339) (lf 8560262138234951729288) (lf 59930162339885) (lf 3441023)) (node (lf 56628540203047) (lf 1531274456545771588) (lf 8523849851) (lf 138548935098396)) (node (lf 1499191) (lf 53332555767885) (lf 3375385) (lf 116561655005256))) (node (node (lf 46731190542357) (lf 106115624206496) (lf 13208337187768711561254) (lf 3440993)) (node (lf 6375612447) (lf 6241755205) (lf 110620845065368920025317422) (lf 1105987)) (node (lf 58827831877675) (lf 1540282755446259734) (lf 2072701) (lf 105565330604086)) (node (lf 100617260679318) (lf 123709890863261) (lf 3391789) (lf 117661971955796)))) (node (node (node (node (lf 1368199) (lf 16912449636) (lf 1368199) (lf 1368199)) (lf 4362444829) (lf 140202699579551) (lf 3473729)) (node (lf 118209782210711) (lf 117111747322053) (lf 16712016103) (lf 3309935)) (node (lf 53328528777241) (lf 1712209) (lf 13577312605488242360368) (lf 85772107743256)) (node (lf 1450033) (lf 123709622493337) (lf 3187075) (lf 12885450816))) (node (node (lf 9961593105864873607174) (lf 69823216705583) (lf 1013431976714698912) (lf 3244363)) (node (lf 88520954929289) (lf 44535120437257) (lf 16040943787) (lf 3539321)) (node (lf 123708011454621) (lf 5839167571) (lf 1728691) (lf 102265050841116)) (node (lf 132504104607889) (lf 104576584825608357357961242) (lf 3178765) (lf 14362001475))) (node (node (lf 3288604689) (lf 9371810785588751483038) (lf 1603340847750594628) (lf 3490135)) (node (lf 18143888236565) (lf 876621) (lf 139104396091627) (lf 10200743943)) (node (lf 15503581351) (lf 121510599237781) (lf 8523833451) (lf 13422362668)) (node (lf 34638441930775) (lf 53332555702301) (lf 3522841) (lf 126457259802696))) (node (node (lf 10182981046450943836164) (lf 565315) (lf 1071984270166769830) (lf 3375461)) (node (lf 86441664369572614550798358) (lf 15906513101) (lf 132507192058031) (lf 1105999)) (node (lf 7315267629) (lf 999917878962176198) (lf 16980590812) (lf 117659958689846)) (node (lf 66524816023607) (lf 139103053717661) (lf 3359031) (lf 131955623329876))))) (node (node (node (node (node (lf 872488965) (lf 14362116182) (lf 872488965) (lf 872488965)) (lf 855786745484361882) (lf 69825498701915) (lf 3522871)) (node (lf 116558702772373) (lf 1630403) (lf 57731273498697) (lf 3359079)) (node (lf 12819095707) (lf 15906611405) (lf 9372022478413690945710) (lf 15033491552)) (node (lf 4228243495) (lf 119311441764553) (lf 69827243663423) (lf 138550679928886))) (node (node (node (lf 9739988966106397196292) (lf 136355548954736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1423205656265441308) (lf 53332690051153) (lf 3211591)) (node (lf 13745439023113) (lf 98530627489893313900199942) (lf 1925227) (lf 3482023)) (node (lf 53330676293657) (lf 53331750363153) (lf 1007699) (lf 13087473688)) (node (lf 62126769446957) (lf 123709622395033) (lf 3285391) (lf 123158187999296))) (node (node (lf 1433735) (lf 106115691405487) (lf 6778806307) (lf 3211601)) (node (lf 972861642219094152) (lf 12101532530700077023240) (lf 59930565189677) (lf 3416479)) (node (lf 8265006124671624773776) (lf 14430150867) (lf 25233924152) (lf 116558702215196)) (node (lf 3691405331) (lf 16846119067) (lf 3293455) (lf 15435874371))) (node (node (lf 1812111379) (lf 4362592305) (lf 57731273252903) (lf 3211615)) (node (lf 121506840682645) (lf 1794243) (lf 69826572574827) (lf 12214255623)) (node (lf 15637815463) (lf 990910679573102740) (lf 16980599003) (lf 15033172012)) (node (lf 11437260579666835947542) (lf 105181121531399715726917660) (lf 3211553) (lf 15033172047)))) (node (node (node (node (lf 1105927) (lf 15033204832) (lf 1105927) (lf 1105927)) (lf 1126002723126591642) (lf 69825364451415) (lf 3244349)) (node (lf 47832447000599) (lf 46734412161093) (lf 66528037642341) (lf 3228009)) (node (lf 14966841503) (lf 647239) (lf 62129856913489) (lf 15436144742)) (node (lf 12819243183) (lf 136904298930391) (lf 1720444884831944766) (lf 13893058618))) (node (node (lf 13490135177) (lf 69823350956091) (lf 1585320401457348640) (lf 3375433)) (node (lf 31337759285257) (lf 7896134315035445444742) (lf 7181459499) (lf 3252619)) (node (lf 88521357631641) (lf 132506252353741) (lf 679987) (lf 10201366552)) (node (lf 11216124835161333678096) (lf 8265118743802991411352) (lf 3449251) (lf 138551351017536))) (node (node (lf 1187857) (lf 106115691372703) (lf 106993846205060452603936802) (lf 3424597)) (node (lf 10404224882845128286226) (lf 128107668971721) (lf 62129722662957) (lf 3359103)) (node (lf 10699552943005631823907) (lf 1744981) (lf 2040024) (lf 126454307012636)) (node (lf 1532083) (lf 53332555816989) (lf 3211543) (lf 16912449603))) (node (node (lf 15944596496403) (lf 106115624206496) (lf 61029808136231) (lf 3342687)) (node (lf 990878240020267148) (lf 1679437) (lf 69826438324327) (lf 12885426183)) (node (lf 1400875) (lf 1540282755446358086) (lf 17114816699) (lf 16643981356)) (node (lf 105015642742935) (lf 139103053766813) (lf 3227943) (lf 16107823216)))) (node (node (node (node (lf 581639) (lf 15435874404) (lf 581639) (lf 581639)) (lf 3959791645) (lf 140202833862871) (lf 3375425)) (node (lf 84023517546408279781031942) (lf 55531042021381) (lf 13282160193960349040712) (lf 3211631)) (node (lf 53328528793625) (lf 1695943) (lf 13577312605488510992464) (lf 16912449543)) (node (lf 16040452267) (lf 136903762043033) (lf 140204511576254) (lf 131953878499386))) (node (node (lf 13691388045) (lf 69823350956063) (lf 123710025179297) (lf 3490121)) (node (lf 10330428900450345598984) (lf 44535120453701) (lf 15906726059) (lf 3449251)) (node (lf 88521223381137) (lf 8855378520966094717072) (lf 2056371) (lf 138548666662936)) (node (lf 12953460881) (lf 9150593986187708924056) (lf 3211529) (lf 1695939))) (node (node (lf 2214731785) (lf 140200551866551) (lf 13134568226422340206660) (lf 3408215)) (node (lf 119857371906203) (lf 8560262142083443769480) (lf 68726792233005) (lf 3473791)) (node (lf 10847144907794593103878) (lf 1531274456545771540) (lf 8389615723) (lf 12214255660)) (node (lf 34638441930803) (lf 68725987057749) (lf 3424537) (lf 117661166649416))) (node (node (lf 46730922074117) (lf 106115624206496) (lf 1071984270166999238) (lf 3490145)) (node (lf 2080595991) (lf 7315628109) (lf 132507192090855) (lf 1597575)) (node (lf 10994520702001000833058) (lf 122610110882003) (lf 1711436586065690716) (lf 13087719478)) (node (lf 104465886920854) (lf 139103322218653) (lf 3522861) (lf 123159530176596)))) (node (node (node (node (lf 1630343) (lf 17046683748) (lf 1630343) (lf 1630343)) (lf 8389140525) (lf 8265145767599913156766) (lf 3506497)) (node (lf 819742003801809030) (lf 112163609419970) (lf 15638257865) (lf 3342703)) (node (lf 53328528777233) (lf 53331750395977) (lf 13577312604388730732592) (lf 10200907800)) (node (lf 35737416622125) (lf 136903762026697) (lf 3195139) (lf 13087801408))) (node (node (lf 1187975) (lf 69823216672815) (lf 1013431976446263456) (lf 3260747)) (node (lf 119307817394327) (lf 57729796874249) (lf 15772442795) (lf 3187075)) (node (lf 106113677861009) (lf 6107603027) (lf 137454121795762) (lf 105563585773596)) (node (lf 1080969475564880016) (lf 14967087323) (lf 3162383) (lf 14362894422))) (node (node (lf 5436088337) (lf 9371810785588483047582) (lf 1603340847951945796) (lf 3539287)) (node (lf 2214830101) (lf 12175328519692063703106) (lf 138554573168874) (lf 10201653272)) (node (lf 15503646887) (lf 990910679573217476) (lf 8523833435) (lf 647212)) (node (lf 34638307680295) (lf 68725987057693) (lf 3195163) (lf 131954818023496))) (node (node (lf 10537345173) (lf 581699) (lf 1071983720075411622) (lf 3391845)) (node (lf 10805829787) (lf 14027432077) (lf 140203907735727) (lf 1695879)) (node (lf 11068532859376786292748) (lf 972895731106496662) (lf 139105000063196) (lf 123157516910646)) (node (lf 66524279136281) (lf 139103053652125) (lf 3408183) (lf 136353669906516))))))
set_option maxRecDepth 524288 in
private def p2226074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x241a4c6c4e9088611ca4c5c25104ed11de156847693130cf4047837085ab0ab416a42fb85f600f24c3c56f0b35167e2cf80028b5b0f5c2d6460b8c46182a304c6d10c1116b62d685768d531b4435449858ae2082231dc2df09ea18ec360869693071b3c358498185ca05e204ec09d03e50f061e083bf0b2d210600d801d03f11e3e25d859702b614dc0f846ed8f1e1bb2309c8410aed179606b820a881f1044207888686a30d441aa4339867200f22e2c70508060e02095c03d02560ce62df86bf0bc9090e121861300790bee34d85c4841b0bec19c4207841a14dc103479b8456257c38d88c30f350a8614282a092ff126427d852092fb044413a489b867a226c2a343518a560d4422d497b867a0d5a46cc1f303e2026446c49798912150a4bbc49f08ed21ae272886a916b09cc13c810b116925d6127824d009925ce0db88b4897716642cb831b0a6e12ec0f8815f0a0525c612c825b009925be04d80c892db1954358496b8a4e0d524b4c1b70099259e19e83728ddb1bb402644bd897a05e24b2c1bb12c700b40b64961868610141b7495f8aaa163a4aec48f0a85256e017816c8d6b1ad435b86a28bcf04ac31286c10bcd256604483728b731abc2dc42d98756129401782d89137226c1aa495785820dbc4aac6550c5d196621785af8b5e19624a9c37f07020d2c210436786ca0d9c1a383b48c87190c16f4951874a226245dc3fd06c1176e2ed86790d76151a362c1f503e6066445d45ad8b5a1b124a7c53908fd253619e829306b2230422b42d5805e0b52225c449089621124a5c3d706ad25262938356928f023404585a2928b05440fa49278526249a4a1c403070525061c7854e927f023c0f346cb823a10ca341c5770d961a0a2eec39b0a9d175e35b85d68a9712742a545b38b6617722e0c5c1007924f622184709277020c0e94939810a074a084c10901b124de3588546926b057c0f84933894a1532498c4cf107f150c41f8846925f0bf417d858090ff21fc219463d8c7a0b7a496c53703a521f643e8916925701b40e9492987921602493c44308ad24962b187d38e361f4c002492381360dfa490c4290165247e149849108bd247609380b2913f227c22d491b8526229a48cc3d9122f0a4c1ad4915845607c2489c3a90a9d18fe0dc85228b4f0b7c2d3863e9223152405986bb121f19e42ed490d839a07d2485c09b03e92426009801503d119563688654920f0f0c06b4905827e06dc13b46138b8a1a6c3094063820a018c0264903813201320d9c1b3009918e60de81b5009916762ce863905bd240627484090b2123fe0d588fd8652147a47dc2b3093e0aba47cc05900ae09b247bc4a90956115a47ac33d06e123ce294858e91e31b24327c6b70c9d23be11d81e691db13a428b48eb855a0e0a474c63b05bd239e108879891cb07340e948e3882e165a461c24711852386204858e832b03fc105820f0206065246fc44108b51c9e36f87270009237612982550099236e1eb843291b3056c02648d78746020406348d58ad215ea469c1b302d906560ca804c919f233c17c48d1843a1dba2d6c5ad0d66151a365c6a70d95233e16b82d5053a0ce2466c443090a116a465c14107520322464c2510b29231e127826e918b0014329c285050e0b522d8c6530a8616c435d48c384920132460c6830d4e194245fc15b049a07da33fc67f0b5a1acc2a148bd8c9a10b245dc103009922e60d8815b02d922de18a831705ad20fe41f867e916b06c402648b38d4222c6363867e915f19fc2d686a10a3d22b6125820a9157088c10b879891530d241b042f985ae0b5417c82a08b5f16bc33a48a7867a0d62452c61b114716bc35a85468eb71d6c372800491430ab423d45df8d82177a2fac6c70be9227e29583588f971c443e5800490fb10cc326c87d0c9915162a2867e913b0f641ad489b90961aca1cfc39f113312942a847bb8f76001244bc33105ad1f9638187e500991ece3d986fb00091a0635b86808f171e2c3768004912b050406448938b5e193c1ad489183721482447c6cf0ce1223608480d691170e242a748898476163a2fec5fd0da21752443c03d05be1704360863a910b0fcc1b0488387fa15f2440c5630af521fe30f86778cf219da43ec6c70ce521ee1a3837e8d131adc34446078b66181a43cc74510ef0f6443ac121085d1b3e36886ce90e707340f948718ad214fa437c6b70d6921b6204842e90d7100c2c548698daa180635b860090cf07340af81f108f611f4228819b0a0921961b888638daa218635b865890bf0d1c1be46a98d5214c21f2c33d07ca0d5a42ec03d005216fc35f85b48c5b11cc29681e88b9318b42d5c03d0b5617222a2c5ad0d66151242dc3df085d21662d8865290af1b1c36248558746153a429c5450d6616b433f84588d0f1b4434348518da217f2427c4a10a99168e001803d0b3e1b042e045a18006168c2d0484d86960e0a310c5b30c41212e363864c909312143ed484788861162422c00305be1684357863c8b53000c2d585a890871e3410a87a090831b1441fc6c70d6520f601e81ad0b7e1afc2fc483b8936057c0b648398f1a1e4c3c8829306a90ba61748004906f023c1b942318126102c118883586e214bc0f3483386420f742194831879e1014217482f905a205c2448818905b123c242882090571ba437881fd0e29) (ReplayFast.packedGroup 6 0x282e27487bf0b2215743cf4a098abe221a148c2910581281e2e0860d0451281603f81d2940714ac2384a0187da0d8237bc3290ded27fe047893f0a5e0dc24fec52b08b927ee1b8852711c127e6151837493ef12742a649f58806164a4f9c4cf0a3127c61f6857c93df212c1ab49ed88e21a3434486370daa0dbc4f5c52713a121f603a811d07b221f24f4c13b13cf06dc13c49e5909620e24f1c84b0cad230622b88c106a920e619e834f1071278608e80b293bf18dc34649dd87e215f24e9c4b30af5273610a89d2929b17b430e485f90a2079240ac38910bd064e0c98178837724fc4e68988836706ec0d94651890201d440a84a11052129424e87e1104a20742868941101914361498443054a2534453864b0ca21a1c2f184710a1a0b024edc28d05a124560a88914854f0a9c4cec6290c79205603a8815023a0f6425084a510521f844ce881c93b317ac30149778a7625da357c6af06021b42481c5290b1905864ba81f103e6058448149d786860d1442249d5838a071c2cf46598cb226224e9c21f0eb12746204858a939f115c2958354939b18dc302489387ae224c2bb49cb8bc61942434c23b0386233c434893e93930f5c1928577059218cc36449c78d02117a4e2c43d059e10ea449c8930d91270e4c1858e8393072422385e08397072c1a085e08473070c0468238938314ac23a49bf8c7a111c2d049a58cba26dc4d28886937b03d404680b28d2b08ec2c642df85be1a52278c4f10b1926ee273858c921309440f947e9850209f41aa46e792121b9a384c7e90f861c24443434b869614fa4cfc279133e09ca4d1c417087908e611c81e6899b26544d184cd0cb90cbe197843c93730cc421e49b7848208fc2e047c18a3e1f0419485c087cf169c1f349b5879610ba4d9c013002202da4d8c2f305e20d6a4d7c289051614fa4d6c30d062210c2332c32107aa10aa2d3c35705ea0d621f3c5a70cca0f9a070c0e106ad0c564d4831493570a0413e835893530cfc1dd8356877b0cfc1e58407077903d607980f50b1d0ce619c812c934f0c4c188858a8f83147c28c83210f8108f62b0823d134b13b42c649a3932a117c14a865c9343133431e499f849e18e24cec32510f9266e1088770933313a42c549978862144c2c84995898a111422c4993867e0f2c1ab499189ca16524c7c013002202d24c3c235046e16922cec32b0b3a1912318c8b10c6125962b0822f11c1253e0f881f5021602824a3c12702361d2a477c8b30a3123a603a83d906ad233e2b088e0915b15843df47d18b16218c1b741918322140a3e6c29308b51f261e583d50c851f16193831f0f3d1f06273865c8f7f13a42c647bb8b4a1ede31482a88f6b110c23a479f880e10344434777929e0e0a3a1c34106ad1c0e267891e8dff00f434e84148bb3178c2ec46f78642221a379c93f131208ac20185968b930c3c2e482aa8dc31b8439c82110e791b86109821d0eb11b4629a83608b4709ec33185a28d8f0c141b246c1860e0c0c1b246bf8ade082235bc56f11591abe29a83628d5b14f41b246ab850a0d92025c0450095001638380048d4b1c64352469b8e2a1a6a349c6e90d251a4637886908d4f1c0c3dd468f8e0a1a3a345c70f0d1519ee370867a8cf31c2c33c4317862e23ba176c6ff05d9198e37e86628c2b003c30a4287803e0a1a13dc6f504f50ace18b82b2855f0c5c15742b1862e0ac2336c6ff0cd90aae18782aa85530c3c15442a7861e0a9a155c27f05550aa613f82a8854f09fc15342ed8dee0bb2002c7c100091a963e880048d371f3400246938eee0012348c79f00091a3e3df80048d171f24002467b8e86001233cc7c5000919b63db80048cc71ed400246158de60012173c2e700090a1e143800484f709ec002428985120012170c2e100090a16142800485170a2c00246118c2a18422f4c6150bd116ee30a85ba85bf19b416f403d8cda00f2315c66d0c55000e34d80028cc31abc34745ef8d5e17ba2e8c6af0ba118a63578628889f1b04227465d8d8223a22cfc6c10b3d190636086928c4b1b0433146238d821892306c6c10c19172e36085ca8b7f1afc2df40fd8c4603f22fbc6230bed18ce35b86328bc31b1c2f046378cf2197231ac6790c6d171e35385c68bdb1a9c35245eb8d4e1a2a2f1c6a70c6912c636884b0877b1b441de414f8da2053a298c6ad0a611786355853089631a44258444f8cf6113a1dec66107790b7e32082de829f17ac0a745c78bda053a07ec5e301f9170e2f080fc807b171c01e45bf8b7e00f22d2c5c30079000e2d280028ca7194c46748b5803622d231dc013128d112e189863a832b0a0c225404b8096065217cc65305f12176008885c920f07440f948fb89462592423c485108d23be14388fa89eb070c4774157802a055a0acc01502b1113e141844e86570c34195429b84fa0a6a20ac31309e9104e1888414862b0c44209429984fa0a62014c0110051009e00880268557005c15542a9802e0aa2153c017054d025e0098096812b004c04a420d862a0832283c257130d018e18c8062806300640184337862a0cda050c01b0141027e00d809e8a070c6c2814421863210821a6c28906990a7e142829e8a0b0c6c28244538516114a211c3190845107e18c841e85670a1c15942af850e0aba25ec31b0a0d0ac614382b0832f065c25e40e581ca)) (q (ReplayFast.packedGroup 6 0x24cc050838f071202a40588843021a27343d3410d8f16156c44989cd0f4502c61bc825703a228a2054c4cb09721a343bf83d711260a4c29285271181028605681670a9e27dc284872701520e6c0508512815324cc39389f70a9a12040b380ad099602a4050c509039a15340b2810d03ea096c05040a9897202c434680a90f5607ec3c1416782ce02b2054c9270a1a0a9433e80a90c61018e125806282cf153412c816702d609c2031c06304e1096612c87610dca237439c827904e2094c18442598436088c3c5856f04960c6c46e827082cf092c10c878a815b02b438587eb103a10e4056881d13ee142439387a903f61e04057c4bb06f61942056c54f0a9a12044fb87271266059c2838259097202b4058842d0f561dd4152808f08321e9c1cd868d052614344b380af12a910663d584430ac6142421283af13e21064201841f13a6043c4c8442d83f61a4a058c7a503f61df2056c5630a9e15342408509071e0e2432884030d1a1dfc4f18325015a02bc05888bd122d02b619282930e0e0b2405686330cea10b23bfc77f03f61e9a383c293064a272448b468d8ef607ec3d146518ac610662cb85930336106212cc56313ee14240e684bb04b20dec20c859286f7153c0e6854d06f605940fa44bb839a158c086825b014207d400e89ae869b0d3429f410d839a096443984bb021a0282283c1670a9a1c9c3d78507039a19440b281f08ca3095c4cd878a886f18dc34241678e4e24cc0b3825304aa1a942a7854d090227dc2848563063610e42be857b007e1bec38783c909860c1c27082eb0966164c2018435083e1c1c1c483250fca0a4c49389c70d0a19d431a842d01620b2220ec4e513e9059e28481670e4e24cc20e81b104e1107628489f7086e153424085830ca224942b5856d0fc220943c385030b32100c3b884cf083a2034152808f06ea195c45889271002177420f810504e510763f9854f083a1532328c50913ee10dc2a7854d09020c6c2cb8595080613944b487e1104a1e1c22189d3101a10761c4841d1002013432881b70d1a1d524e9c2a5011e277c2384969863610e221bc0470e32158c2ca841993a6140a0b3c25102ce0c6600d801d03ed059e128854f086e12ec18c854d0832292c184816704ed10de1288049117e096429b859706f6028220cc54f1282106402480a1117d106612884bb063210dc20c89691315292e1288a4d09760c645254a4d808601240d88a4c949709442a684bb1496059e0db8167009a04340fb48dd8dca018a21cc5630a9e213c03188810afa09e413883070872040c46e89e909c20c1c17584b30802164c445841e94d316542c9810f083d0c061b1836106020a7a52dc01b003a07d2289c93309721a440fd85130efe1e043c18325099612444578a568a0f1e1c0fd87ae89731e840fd877884b3056c12c81f086f315bc12b81d10a0e07c40f9815b06f2140c25c853e938327041b9402d94b607c40b6802d12e921ae156847710d60df2533c23509e616324f7c33d02420f644f74a658cf6298e111875a8157102405548cf8476233a0cbc1970b35297e10f875a93c70f242be40ab867a297c05680ab13c6252a530c21f0ed9297e1eb842f0ce219cc32a884b11ea02a44bd4689867a102434484e902a2219252ec7ab034e1daa346c30904dd1a2627489ed0d1a1a2404486d503e608ac48049e393c623d2289c1fb0a25296e00c801d02d92966122827089ff094c27f859494af132c5294a55936e1704206858e94a7110c241845893df27bc2174a518812195436788f503ba2382527c3d9111d0c6e18d83190b2529360a282768d1b102427489ed0d1a1a2431b86d513d60dc20f6c1c3047607b24f6c443090611ca289c757034e1e12258c6f70a2612c2165c479059611fa326c64d08551f46152840913da149429587d0938707f42a3823313850d2e2b6834a909b0b9c347828700362132525c25104e129261ac852b08ad214e2968852879f0f3c203842e948f0c9421549bf888a26fa522c1b7036225d4026809903ed290e04d838b10f529061e78407085528fe04c80c8861304ec1844a3d8f2e28ee0dc8270861304c402640e981d603a41848036947304e413c4a3780b6015c21845458a8a211a51ac02d05a5018e0db81b10372237413980630b2e16642b589f70a05276604782a5146a0dcc297852b03d2276423a4a358cbe196c30385eb03d214b423a4a3387ae10ba518c52f06e5223e2c7888f085d28be1a38389143928b604782a512cd22160428884945701c403b859e8c6319544b342c188ae18c4160497d845625f22d7c5af085528a61bd81f2944f13b4273888692ab25541624a25823a216a4e5c49d08f927264e582c89127132c1498491112602bc4e449ef93de19ca46dc4cb064a249c46d86770d09288e24582a5058d16be2d7836e927b120c274893c931b120c4c64a218552258250fc5250c27184c2a149df93be0dd250ec37f06fa043404f4a1b8f7e14942384a198a261bdc2ae858c93f7181430086370daa27ea50bc38106fe254c29e810f013921960f881f5045602244328590942b16fc2de8034929b0c94218451b84da253428d466587aa0a3c332864d8c9a0d524a2c1c1128928262ae8a0894270cf41b74a1191e60792507c2c108e21a1c31749a1846a068c13644c5898a2682506c34706bd) (ReplayFast.packedGroup 6 0x101c4da40a98fa6001405483ab14ea1d2405d884f0f4102ee20481cd03a6073452d83a300fe02ec439822b0d4e26bc33d8553122d1d261cb868e84d31024134471786f21ff2380c3790f9502a6054800482cf1b3c4fa40a98d2229d4054801b013602ec34d81670742261434784090e2d059e1d6868f02ce2614204854310ea07ce33b86ba81531a6c53a80a903e60e8438088090812261438b470181521c04204868e8e030e843808543090a261438b88068e031aec33b89850e021c5e472806d0cf627bc35347018fea21dc3a441f38152073449d83ac82cf059c3ee8493102d059e24688488153073453a838b072a296c0f982b10152059c20182890705059e11587170ff61f543a3848d0a861ee438087e30d62059c36783df0b1e20042b08a710f211c5e38b874f02420f6444785550ac2209453887948e2f1c5c36c86d50cee21bc2a1848d10f11c5e2c785610e2e29c43c547178b220c4c4af87cf0e2e1f843aa848d07b2059c2a140a9839a01fc05449f58caa1a1c1b785270a56163c4fa847490eb1aac33d83c910e91aae14486aa94cf23d44b6c96d0a8d063e0c7816c949f19c433a86550d9e21bc1b7859108ca150a09bc58d14ce13bc32940a98136296c0f981f5026e0664061802b051202a402640e181c210ba48bc121149d1ef62a38983122d1ec60e980830d4d112610e8762863f112427785e10f6109a61eb826885031d4c1d1874684d3257c134842e84ff09fc14087bd08120dba0b3c6bb0cee059c35886cf085e10ac2c7859102320c7c2798a0894f7004c00b837494f325b41b84a778ba2261a53ac1cd14b6057c48681f1015a026c0608a4b05160c5c0cd82e90a0929ce145819b062d29c60e68a5b0ad226ba537c6b10a8514ee204815f11c2162c11584e503e214ec18b410d823e0432315c62b0be129b621782f307961972535c40914251eee18787ba815f1b3c32a827f015e1ef24cec6bb0cee1ac4367865508122384057889b085615742af82a905e2267248bc74912ca1cf21a8c2931162212c1a889168b9304642174137817e04dc2e449e982be27a2530c06d018504ce09f8133009929362b6841b0b25292e0d9883a92e3296c4b888d888f308ac27284030b310c5e23f831708f11406280845108fd291629d815f050e11ea514ca291032124c3ef4a29892a123c3ed4a2785da0a1250cc04b0589285e00d801f06fd280e25982ec93f703ec05b49f582a227c611581f68cdb158c2c943098cda0c22016c66d005925ce336897293d319b452249e18cda285a0b0c66d02c106ce33681b2933f19b44cf49758cda25d24b8c66d12e122d633688b48f3719b43cd48d98cda23622e4c66d0b91254e33689528c7319b431c48c38cda230a433c66d10cd0136336804c93bf0f5c47842f3885e0bcc21849d787fa19ea32dc1d103e917ae516865f0cb6181c2f5893f0a5a11c24e4c40913f522ce24388b30a2d06fe0df816c938f07fc49f49a7839a07c2341c4cb0d0526961cb8380848f091c10540df81c6037c217499b827209ba4c8c4c302fd038606f80e0930b01fc4724969839e24e2478c29309960d54478857692ab02241ba492791aa1e2a477c1cf1409237609485aa8fa3070c3e848db86da11d2460c40911c225f421748bd9162121a341c3d70d06121a45bc4850a8922be33f845891430fdc2be489389220c94457430993d2230c1844843874a0e3c157481d81f602ca3e2c7c514a510d621a85928f631b4c2c647ab8ae215bc28247a78aaa23823d0c7a70f5a1e843d883790f551fce265845e8fdf158c3f5c57b060e15f23e8c23b03c91f360e781d28e8701c43a146bf84961afa3e2c4e911dd1ed61fb879e8f4b0cec1ab42a7854e11c227fc53709fd1e7e492857c8f0b0f5c30940d581aa03b23bfc1b904e9062e2c7818b0b151df60dc82788eeb12dc4c2476d903e08cc3c045fd816e17f40f5430d861a2862289c0250a250a9e13f82a689c7007400f847c89bf137c17284e28ec3269c4d244b1861a12c2383c48b11b51bde18887c48d8b0c4c513468d861a1bda207c311081d168e30a85a28ca70c443cf4651916e194a153c311054d18ce14089d68a1b122c28645c994b61b12243c487124d0ef62af83bc8097005c2e440418082012a318c0850d4d176603f87268a63073c3c54317803e0c5a159c01f05650ac600f82b08a2b24fc30385308a270c9c09282c70bb202da283c08f13c112c628a84b0848f083c12381788977122c15282458caa1a1c5018372813b09140e881f0805b127c0af82ad005a11ec0db81b1013900b60af849f005a2282153c409080e0a9a016c53b02be127c01644b98aa615fa21cc4cf0342146204ec53b01390abe00f82ae813b25d404e804c883308443c5437b87fe1602184c27104e606c418441fb8d2607ec3484379891613a43e8431b80ea246212dc4870f69096624384430f99059e19381290865043619384308163110c2438293145a10dc22d40af88122384293836e815b07d408581f08153043c1c140a18aaa162a031c84f00c6028438887ef105210e40508063105227dc39387ad03f602bc3c240638142018c4278a610f59018e050884f0e221fbc031878b04321db2050c7270a9a02b40b380a10f5207ec3c081cd02ca07c412b89cc8143059c056854f0a9a12044fb85090e4e))) (q (q (ReplayFast.packedGroup 6 0x136c504444b8a8e1ac436786b3116214242c785250896136e13e845d0f85112e2a386b10d9e163c2ae85530b220c441e583d50896136c33c4713824e151c35e862104da1ac436783110d7618d42d983c90bb606b42c788e10b1a100c2068427030a20f447c80b9016e0d4c04482c90586124c1518381100d06b62a9857c82f705ec3b886d482f7192438987b102f61dc430d417b824e176c284869b029f0184093826d085e1024219830d01760c442a386b10d7a1acc2d9884b0e861fa427882dd05e226c41aa80770a5e149c295858d030a06b42d2866510ba05ec2e885a1016e053c0a980968f6319d43b8c86f0a8e1a6a389c69b0a8e1acc37fc07b0cf11b2647c80b68c9b15842ae855f045218443214647935a10c42c7832b0aba29b432344f18656191c322865d0b7e157427845db8e26176c4d945b184da06ac2d845bb913a02e425cc00b0b750a9e2a386b311621ac43678575108e0a9c26184b90b1d192603287268b770d6c21980b900b626c415e832b005216ec324459f8b1a167c2c745fb946e02da06ac3ef01a9178e1ea8321086516de36285fb0b6e13ba2e4c4e9141616442dbc1a3084e146a2d8c9a104da17ec20689968b3f103436243cf8b3e16dc0144349835a16321a0c55f080e163a032c0650fa50a0627486870d9e286a032c00500ca1a42040c349140101960328081010602a635287cd1399020603280a90106074c29e81cf01021b82054c0a900ca0d3c10985310f6102a6054806507161a4c1a78341050207f43d881cf0f790d0603288830a6e2812118c6c90d02193c4fe83548303124c2d88918824308743b840af843e1ce2032c6a70d22019414380af075600bc25282f8815f1ecc427875b0cf220443e5409588061932032c6a700ca1a4203dc49306a1019640785cb015208cc051869b0a8e1ac43598851109602540f3806501120f6403d8369015e08c203dc67b00f61a3a032c2330a8e1ac4367831110a21f3c35d86770d66212c35e862103021fa4186806100ca087409040958382281404a4181846209f444d41218466018418681e500ca04841e7826d030210ca118c5470d621b3c4288233081208c4508406583ca01940f3430f8f721e2a186c40d0b9106b61368433030a06b20c0c181035908c611985470d621b3c18888510f9e195420487fb061e08c4535859102520a940c483410bc504661ea859106221f24225811906190186094826d00c210ca2e9c4930a85172e0fe869a861f151c35886cf0caa21441198409061e29ac2c888f308de079216fc21d0eb502560e0852f03a601b41ab83d90cf501ee37f8a0480cb0c4403283570a4e0b7c2c685d303120bea032c31100ca02542e785d30b960bec03d8189001a1f52188c31306221642408c4cf034e224c381480f81521a4a402c409148d1ffe04187cc8ff710240fe82330a8e270c35886bb0a52149c2ae855f10a21954367867703ca08c41b785910862062423786658d1a1054225869f064616aa10ac771042a1d622fdc6c514121632277c5910b1e157c36243418b22163c27685270cca2822186c99704d90b7e19e8341012906b6030803d061a17ec0d642a78886121420385470d6622c435e86210d621b3c34388cd05260a54153858d0f7e04dc27782df0fef04a40d2826c854f15742c282a689b715d42a386bb0cee1acc45884e9116e0b7c26184d50afe190c1e48119085d0b7e45b88cd052a0b7c26d47f58f161f6603687cc8233046446e47d592d616323e7c013002a07aa3dcc5690af91e8617883548f2b073c438405d80ba1e523b9c4e502a211f2187c3690a8e1ac432a86cf015e29ac470830f055215742af899d0c4e0f5432e46ff8a7a1a4c29882870ac20e0c20189c28d1327540f245e3938623cc2c8855d0dce0c4c37f429180960a42239c5e10b0e11ca250c233045e1dca180c293119902a605487d284d30c744ed40a98152153c13440c78602031a134c691039a02a4134801900560c0425087a102be23640568a7300990c06017801901060a2418044a1815209a401782b10f720084250881310221fdc3ec8805101e121415282930a860b142f186b8894300bc01580190d1e1a6c20484a10ff61fd43ea44a1839a2364115868b067a102452787f510ee26143a24269839a02a4063826902be20940568a4b0942127c143886689431284002453b80da246a250c1cd02be02b452587a1055e219c240890d01121a6c347853b14dd031e04180c700360a24142836284d3128405487a1056622ec002868f081209a441188170ff62084439895c84d310240e6881b04d21ffc3fe89790f9e1ac2134c1cd0d12209c41785430d621aec367867712ca09a43cb8a711051206e0e6881b0ff22064417833d09d225e443286b102a21a1c36784730a4a266245dc4a305f121ce35d867710ee21ca43cc1470191128600280a905621ee42504873930a1d3a250c68f0d361a2c33c88730f6506ce25081b28feb123415287f483e707cc2a1453b8812195436783710a4e14ea0d9c1b302d921d600c80c6909312344244081810222ea439c48510930a9420487f58fea150a412c01b003a011402383190cb609723fac1670d611f8e1bc87b282cf19544aa81668f9f13a434386cf13da245448047b9813627823d0c09b050e27823cac06108611d2618e84328177) (ReplayFast.packedGroup 6 0x1e639380070b060d3c13181cd031e06ac0fa807902be20940f880ad04520c5c0cd825d009a00ac525823080f3098c2c1800702b207d438687ed0f8e1f741598809074e00bc0d28817105a20842a186b30d72212c45885ed130a1d3c3b58a5d00f2133c134851e82b307d40e6822f02be20940f880ad04520c5c0cd804d0056292c0ac869a845f208c3ee83a9113106ae0d582b5039a001c2c1834f04c607d4157822f02be20940f880ad04520c5c23d819b09360974118c5050f560bac1a6422f8e1a1fb43e3881710120a4c24989850a861d3c359884b116201e2114c533135d01e619e88a706aa01e403983e307a626fc22d41ab800e244c34d418f8e4e063c0d580070d3611842c1826303ea0acc3d983a7005e069441785430d6622c433c82018eb61f2c267884683eb0a1c10041ab83ea06aa100c3911246209414441f98b0a11c20fac48d0a861acc45883010cf106ae0c7869a834b128c44b418f8e4e05ee489800682e7069c26787c482b312742a5884310cd048e1448794820f0bac2b885e481771c0c397406582461702003c58304c60d3c003806194be1a92028c86311e500d61188576800f001c002402187ce2522003c6490042001a019c4bf02f100860fd875b0832073c2b48060800f001c324875b004208cc117878b039e15a403086928043106404b87cd00da01940ea81cf0ad2049c0d3826d0c32186c30e85f50bae17b405c80210066012c02883c902b215fc26188ff02fe12040b7820f020e097c0cc818e8067049c036861b0bae02cc046861f0cee178c05d86170d9e0c4401a856900660f242bf84c304f616da032c065012f213c3e540658f9a01b42b48127034e09b430d85d701660224032804b06520f242bf84c30a3613a4345869302be196a032c12700da186c2eb80b30112187c33b85e31366185c3678311039e15a401983c90afe130c13d86930b9207d4024c15f0d1500ce30f8677024e01240194061904a26ba025c1ab065221fc1364049881a0c34447867310962522019c4330176185c30c861b0d9e212c2eb8032806b004c00880150bf900ce4d9831101720d6c4a489b104fa05ea003c649026e012c324812700ca176c03080970d36099c2a386bd0bee16cc1ec83c9045e08ac0938007006601b405c8051034900ce119822b024e05cc02786bd0bee16cc2b481cf02b208242bf803300a21dd405b819302f20224024814901e207e439d4007824e151c35d8677135a1af42fb85b307aa0f641e48235046e08bc11580350172001c0d2c1590f15001e0038a14806b08dc11a85bf0b7a0f24115806d00ee00d40ac817391ca12820acc569039e08242bf816f1321025e030864900961a6c09385db046e08bc11985470d7a1acc35d85b30bee212c33b87e90e8626b405d842f086610240ac8323034a016c02a80b9016e025c2e7865d145605cc0bf84c3124d056609385470d7619dc2178589081210cc4d686b310961d0c3f486bd0b661ac434386b9046a08dc11989870b8217442f78097123a02dc03b8a2b10ba0af437b82bb057e0d540b9844d02b106b60e7820882b311c429781590b8d0186025822f00c20f2408c418585860b2424682aa823315f42b4875880c3192409385db009615d43b782370466049c2a386bd0d661aec2d9884b0cee1d0c4d6842f086610240308075016602e404b805b14ed018609385470d7619dc217840908661acc42587430d7a16cc11b822f0466018402d80b7012e08a430685ce80c3049c2a386bb0cee26b411a8237045e281a025c04b00c21d4c10e811882f70af42cf84f0829f16cc4258677017212e41ad41198ede01860258649024e15d410085470bb61ac435e86bb0d9e188433b826d0232053c030821d034e1d420a7c0bb06220f641ea87410b621d42030c1270402151c35d867701761ac436783110d66212c35e86210fd210cc03083210b61046632481270402151c35d867701761af4310826d0d621b3c18886b3116216cc2ed804b02f608740be819f034a1d040a783c90e9a0a9c08c855d088a163c22c840d0926109a08cc3d50ca604620a7c5090402151c35886cf0d7619dc35e86210d66053c03d874c82f7142432481270402151c35e86210d621b3c2d985db0aea0614030c1270402151c35d867701761ac436783110d66212c35e85b30c421fa40bd830d0866018403a889d136202e415e84f080971924025869b024e08042a385db0d7a188413681ad07921ee43ad81a704221e5a0d6c1270402151c35e862104da1aec33b86b30d621b3c06d857502f6069c37f814e82f708042a386bb0cee049c219830d0d66212c3f486bd0c4202ec35886cf06220d243f485270f421932025c649009604de100869a809705ec1e4804b0ede0844187404b82f60f5432481270bb614242a386b10d7a1acc35d86cf0c4216cc4588677062209b402581850fee05f40cf81ad081a1dc42c6844b026e194a225c4ab0cf2109e22e8353052e217405c41ad8b1e191c29284da830b049c13683110792176c28481ad0b1e16342068185107a23e405c806d125a15f2025c649024e151c35e862104da1ac436783110d6622c40bd83cb07aa176c2848065056a0edc38987f702fa067c225840d084e1dc402581378506136a025c58d081210341888137110e012c25586790526124c16047718a4a)) (q (ReplayFast.packedGroup 6 0x7fc2a3418d831a05e2114c27904e6093c4b941a38c9e068a110c00d0535085650f845883e30a1c5214109878a04220e8c49b148a24d209fc27904e204fc46141a78ac21a52066c40b019a0dd443085c2834719d4436419f811e195400b824508f20dd20a5c3d70aaa102419e8051011e19644c48241047e049432f86570b82181c425894b00ee052a0c1c40906e905f604280f081f701d4283409586aa192c42881e503d208ac07d859b0d1a02520bbc3891419053e1b8836f0126059a035c58b0b22060c5044069816602dc004807d00d601a435440a9810a02a2097c01b10e903be0a78115053e0b8c477808501e203bc09780d8829f021435681d282431a2c08dc4850cf103e61df83648197020c1ce80ca81e703cc4fd40af838608b44e340978a6e166a03cc079015e025c08d80f9000e112208dc0af012e01e4003874701f31b842b180f90a9d02be03c80ae812f01e4157407b8b2a01ec2cb4079800e01e42b1857d07fa1a9a03cc215000e01e203dc40309ca274a03cc1cf12721a9a025c6bd0d661aec2d9884b0cee16ea003c0070fa6001c025842d0452095c0f8404b8452001c03089250096095c0e8823480970184090804b02360b544a3404b8242080c04b822100f60d340a780070dc61d9c39c875f0eae0f6445280750a8e012c13686b10d7a1acc35d81a30b66212c33b80790a0e02340bb414f834e067a03dc2210242018404b834d029e01ec0cf414f8ece1ce41ec80750a8e1af4359814f0d7501ee0ce821d02fa151c3a8874b0d661aec0af88b10cee0f243a68433108e01ec18e874f12fe1d12110c0610eb6087416a4121800e018409081270f6a00120cfc8a504d9048604b834d0d26151c35e862104da1f6400380610f6a025c2a083130a8e1af435985b3109602e4059808d02be0f241ad86790eb6002c0cf40af8242088405741c983920a6a1e0c3f507d60bb21a5c33b128506ae52f8718812f018434d8097035624cc0038925069e028c2bd857d0fde213c2a784e1075e12cc21a41ab8dc2001c492857b0afa1fbc1a789f7039e25040d5834b0801025e34d893300c2001c492869b114219e4002875b012e20443d9435f8f6e18f21aec07507c9067e149819e865f133c52942bb804a008c15d431f8b2613e418f83f5065d0d361a680070fa50d361a681cd039e1e2c1168692869b001c1158061124a0d32090c1210ea90d362ca857d07820d263f5857b09660c7a191c08f14cd0c7e17689ae82ef00f42f982fb0cd616942dc80b913260c7c2098177129a0004014431f85f619ac4c980b91356104c218894d10ba002c1ac85270a5612c2189c7f10fce049c18989ac863303cc40e414b945627540a585e08627228c33a431192da284a186c3c511190bae036897b0d1d07c60e7884105d608240f882e903250bae2b787d28297052c0f442d582f619ea003c2df045219ec030817b000d083e2b8820e842b085410f88e6858f1c9c16f875b057f084415ec67b11de1e2a15dc1e503ce05540a9863a855f23443a942ab8ad2278c217419f80b2067c42e42a789460b4a141c46f03d50146047840900a109a61af8267853a289a028c9c9127e01444ff406580ca1a6a07cc7cd06ba15f2032c065045225a407c406580ca1a9a107c4b7041d09961fd836484bf135c2648642802f023c428865504bd004600b8011058d097e518893e84bb023c428822f0ee607aa12dc53d03a508de00b801508e908d618c89ae846312fc229422f90a21b3c481893e845310643ad40f985be19ea07bc6cf10a203e407b88f303cd012e094804a83f7157418f4173893e05ca0fcc563110500862aa802083eb0c4c33241bb891622ca0c7c283137d05ce1ca82d482cf005c3dd415f8ac615f20acc3f100090456182829e8177073434940ad8bb21f3203cc11b00ea02ca010c55d0abe149c010406580ca27dc40b8079109e206203cc4e900ca001c03c85831282254440387db054a122c489872f01761e043b685ea80cb001c03080ad022a213c032411593ee25443ee4065800e0454051800700f227dc4a087ed0e1a1f1c4108809067a02ec3c18233011e057c3c58561038613d40ac81bb0bfe18144288601088e1044425890f0c2e1b5448d823d1456019436485c082bf27dc0bd818e822b27dc4898730815b045442780ac82b3070c28a40ad800e250403c8007015a05640b389510ef21f7c11984e9090605cc294893f02be180a0d5c4b508a505ce119858d0dae057e2f6815f0eb9059e4a887d682b302b40b380b10d2502b600389510a9a120405687df02e61d72056c54d0902059c15280ad0ac205643c5864b0a761f32056c33d0526110c056867d08b5059e40584e902cd045608a800682cf059c3b24115909e254448987290e6613a40b3871e815b0a9432a89590159019608a806482cf122c0b3417b87ee1ee209bc27d0506115a03cc17b026e01e20d2c4cf09061f120bdc26300f207ec0518007128202ee2a681cd02ca253a03cc07902f6001c03c80bb034a0ea42a541a58e4207f44fb8734817701e405d817b8b961a4a05dc17b0175063e3a7821d0ed5059e0af84cf117a1a8205dc07904ca001c390873103fa1cd42a789330e52213c399848b071e1cb415282810cfa02ec38f415f834e27ca0acc5250d0e07e40b340ad8d0e110c12d89450d51) (q (ReplayFast.packedGroup 6 0xc4c39381ff0a8e1af42d98081000a15041b483b1069e00a4036850701f500a618980050e4e07fc2a386b110a2195436786bd0b6615040408369076a038c1d8808f00520dc402c80b7023a19ec3e9812703f21c64092840508160c4c04781ff0a8e1ac442886fd001e031403481e9030e04bc2ad824280d30c4c0238045007e01a2062c313008e011401f893f00d3070c02dc9690dd9016600283130e4e07fc2a386b10caa023c2a0808106d20ed41d8802906e21014205883710a21b3c06286bd0b66038c3e9834f056a1aec33b86f5001e016449f81eb0a5214b40e281c701e603e408d82650b46000c092805b0b9a10cc03483c907be0f8a07cc2a90c56055a079c2b50626007c00e818902aa1c3c154849f0c4e18a423e862309f61c4415a831303fe151c35c85ed0d6622c400f801d0dea1bf424f847b0e16110424784c504ca115c28b82f10531016600283130e4e07fc2a386b10caa023c2a0808106d20ed41d8802906e2100c42886cf018a038c1e987d280530c4c002808103fe151c35888510caa1b3c06286bd0b66038c3e982b5011e0da435c85ed0d7619dc19d852f0a4e0d0c4e381e9045603cc205836b0052049405980b70012016402d843301f21a2c0a98121079214ac19d86b311621ac437e800f048a0d94146870b11ee115c17b863281f3020407c84e509f61c2c388848f0a3900a60c3831303fe151c35e85b30dfa003c2df85b5025e02cc05b8009005104be37e8187001e16ac3e9831303fe151c35988570dea0474214867b03f21c642bb825f0eb503ce18981ff0a8e1ac4428852f138e023c0f4818706860d14295833b000a020432a86cf0d66031435e85b301c61f4c15a83690d7619dc4588375025e119c0a9820d01e6168c13280b5001a096a132c31303fe151c35988b10016096e22d870a81e71bd4007831901e600241e7420d824a17ea097c22b056a0c4c0ff85470d6622c404086f50dfa1c3c154862901f213ec388870b091e131422c40f9808a166c271841f059a03e2071c313011e10240c183710a5e149c0f489d108de1394387849f09c50316189808f003a14cc2a9820d018a1c6c4e88409030613941b882cb0a5e1a2c23781e8818b14d42b1856f0ada1c643c582ed04360a74132867a8103001418980c50e4e07fc2a386b10caa038c040825b0fa624942b78719025e1e2a12dc01f0a6a006c1bf8705041a0c4c0238045007e102443489890dda1f942b986af05d90836189856b0ae21c6c434878a81c7038c18980c50e4e07fc2a386b310961af42d98005041a1c14036831303aa007c00d887b143a1e94353420d80da0c4c283897b01f718c433d408181021c1400f801b04b60dfa040c03f008e011407d87e5018a1c9c189808f01c607fc2a386bb0cee1ac4367865510a2001437a800f01021c6c204886900a2060c120823f10da10ac1b886ed0a6208ac08e833b0a5e149c1a1820b0cf60d840f489d107860fec23782ed094e07d2040c03f008e011407d87e5018a1c9c18981ff0a8e1acc45880810e32074c298812f84321d6a040c01f003a0204440857d07f20bb438584dd0a021b94388832f0d1503ee06287270626023c07181ff0a8e1acc42586bd0b661ac432a8851000a00fc00f801901f625ec4c4889b0cf6100c2048405051a1f4c157812f0e3222041ff83ef05da1374106870b05a20a4c37d412f8fa6001c038807710ae0c4c09781e707a708ac2cb42af862607fc2a386b10caa262420487d30d7a16cc07d86b3109625ec003840500e201dc42b88510afa1c64379812f86261bd437e800f0a5207140e185770b4216a412f860f0449038e18980c50e4e07fc2a386bd0b661ac432a8851000a0abc382812f00da0fac1e980050e0a0c4c0478047008a00fc37a800f127e27fc0e281c7038610a437680b70012000c2e683e701c601f21f3c3c9000a0f5c1f343eb87920c4c36886a707ae262438c840912490f4e00280c50e4e0c4c0ff8547055e1c14097806d07920f4c45486a707ae0f8e2be871887a70c4c062872703fe151c1578045083e08ac0028705025e01b404786b110a20f8c3c584f507a50f8e022841f04561c141e48655000a0f8c1f3c7b90e310f8e1e48047008a00fc1eb87e506c20cec1b8840907a7165c3e942af879200141e986a707ae1c641578a1687a7007c00d887a825f0f2435e85b30d62195418981ff008e011401f808f0a0e04bc059867b0fca10a41b8833b0c620d82157c5350af904be4c4808f1241031615786a7000a007c00e801900360314064812f022204e4036867b07b20f4c2a1848102da06e417c8a2887a7007c00d86b30d76212c33b897b0b8a10ba062c2af0d4e0014189854103aa007c00c801b0d2220ac2a386b30d76212c33b83d3018a01b403f867b10ee0f64201897b07021c121e9c045007e051c03f812e878b1c2c247871086b7085c3ad434d92ae107450743138dd202ec52d42d5873a0abe041812e85371a9c00382c6822704fc13981b711850436017809b053622fc099406b864a2904402840907ba10c408681130d8a01ac28e40bf826602fc45f425787b2095a14dc39512dd06f61398279037a230a136c1b91316241409984ff12e109262b08888848f073c35f420f849615bc47140e5839e1f3412480e5041e091a12bc113085d08d61ec86ca845b) (ReplayFast.packedGroup 6 0x19ec00587271312100c09e86fb06d20bac07889c5062619ec005872703fe226c14686fb000600fc00f801905a60cb401b40818e160c4c001807d0d66212c039867b00161c9c0ff806907920f0444d83f70e32020438888b109960852040c28d0d62195404080b709461bea040c313003e007405486fb145a020438740a9803e006419882d2810313dc23e407d80d2150a039c0730dbe000c0a080190036030c036833d06260754023804506ae0f941e487190f3e160c3dc826104e501ce19e831303fe151c04780750d621acc428884b06ba0d5c38c83c90f3e00a63dc800989ea1e2a001c541003e006400d80050102000c00486a700520f6403e828d015201a42a186b30d761b944258677018a1c141d6897b00da01cc006870b01860444219883101e60c741538710818b1a9c1ca86fb016f0a4c38540a980121a9c002802907b2036c00183130a820754022803f0032006c348882b028e151c35986bb109619dc43b8403014a29841ab40a5803e006c19d833d07061c1203ec0090d4e001401483d9062615040ea801f003601f4348882b0a8e226c35986bb0e0a212c33b8355069621da03ec0090d4e001401483d900d2150c359884b11620d54295825a80d3007400c848102da06e41e24059848e00ce0838178805300a43488003057e1b92014c67b0006002e09c8019003601fc0614009800602041d08045007e006400d808300121a44061814701de0ff405440098006020c00c801b018604e433d808107161c141d086fb000a0c4c0e985370a6203142a186b10d9e086c38c88cf0fa615f41f6857d11020fe45018a688007020400283130a82011c022803f003e006c39381ff0a8e1acc35d884b0cee00a43828059038214bc0e186ed00121f4c2b7800300161f941a38387070614fc201841b00661c64512867b00d2091c06a84bf022202941764069808a00fc023831300b2001439381ff0a8e1acc425852f0012000c00587e5003e00a438287d300360d1c1c1841b01f100ce20180330d22049c034842e80671adc0fc830c80170d5c4a583c90f3e1c62001c045007e011c189805903861bb400487d30ade00a438287270102000c1c386a7000e1bc4123824b00160ddc0cb400b8382011c019853e80070c4c02c80090fa600a438281c7038a14b439381ff0a8e1aec33b86b3116202040028541003e1bd4007801b0df60edc1a783470706100c00580030b9a01f408e885b085e1c64034c3c902bd002e00680c504b50026022803f008e0c4c02c81c7038a14bc29480290e0a1c9c0ff85470d7619dc31a86b31162212c35e85b30d621b3c040800500d2062c2c7824103c208342d1800b00ee002400687e5070e1bec06280e31431002e0238045007e02d4011800b0df60d641c387e480d3011401f804700521c1400f801b080601a43f28347070501a6002831300b2071c0e08727010215041a783b71256001c378831303fe151c35986b90bda22c442580b680b30014393831303fe151c35980690d4e016401487050d7619dc425801f0036048438c83d71466100c1c1853d067624ac1ab4121800a1c9c18981ff0a8e1acc03486a70a8202041db805900521c1435d86770d621b3c428801d02421e2c09783c90f3e1f442b081a70492139420181490a720cec16585e108d61a2a0a4c01f00360e0a097c0070de21c14189801b085e10cc201831d0292101c2b081a709ca061c475868b09d204ba0c3c84b0e86007437e800f0a720cec165835706aa1784345807705e206520a4c705003e006c3e98925109a0e0c2c9853d069104be38884a3112104862b489e3000a1c9c03486a70a8202041db831303fe151c359884b0e86001c37886b90bda22c43ec80b681f3011401f814900521c140408387068e0c4c39381ff0a8e1aec33b80050a82007c00d80f90706100c210815f0e32289433d808501e204541b340f98d221b94030821d13ad01a6034805901ab035400283130e4e07fc2a386b300521c1404083870df60d1c35d867711621504022801f003a006c0628383080610844a6871102be1c64512867b010a0d9c14680e30e1e13ec23f88df0e15038e466870a81ab0014189872703fe151c0148705068e1aec33b801f00360f244a1842e80d300a43828347003e006c03483bf070501a6022803f00d21a440a482e3008e011401f875b00c2087410880370cf6035437640c589261c2a034c2e300521c1404083870a82011401f8069028a02140624069800a0c4c39381ff0a8e0ee417180290e0a02041c386fb00b21af42d986b110a2007400c86f50dfa01a433d80e300da02cc05c808b00461b94385849301e61c440dc826f02da08ac24d82bb0d1503ce35d86770d6622c437e800f099e20cc0c7845881c71504062c29f06cd01a6171803f0189016602c8068818b00dc0be40698a8204443938005023a19ec04083b7005201a438240a5810a0fec0be830506cd01663938059014a0c4c0458005024e1bc4014870503fe151c35c85ed0d6622c44258081070e1a9c05bc01d003202dc0b6849f09461c2c100868a816f1b944c986fd001e06740dc8711016e1c2c267889f08b2147c1788297031d02de247870a80b31c9c18981ff0a8e1ac4428805903cd01a61a78631068e00fc00f801b01d225a4084838280b30014393822b024e1bc408882728053))))) (q (q (q (ReplayFast.packedGroup 6 0x11401f800b0fca0e8c019400b801e0bf418180030e2a0b6437d80090e220b941718047003e0074014800b001e0bf418180030e2a0b6437d80090e22001417282e3008e160c0198081072e1c2c2818705004a29a2014c005001e0bf418180030e2a0b6437d80090e22130c17282e3008e1a440588065093a1f4c34585030e16121c04a82930d0a1c6442c83d712d61a0a007c2e505c6000c38a804700121c4402d800500521a4403287d300f21b7c0588481093a129434585030e161bec04a8719016e1a9c007826b0e0d02de0018715008a00fc00c801b0746235c43c40958ac6153c1cb8a68801f0a4c192844306261bd400783d709961a0c16081bb0a52154c29385590aae13ac23780948163011c01f801d003206fa03cc00300ca01e43e9402980061c5401486fb094a01f6001854d0e2900a602d82e3008a01f420f870500061c5400280090e220b9402380290e4e029403180810e161a2c28182a50b26158c38c8491015f1c2c040868b0626067c054c67d14ad029638880030e2a011c00f801d0e3614141bc80a48053002438882e505c6000c38a8047003e0074014800b8a0a002c052c9cb0e1d00a603e80290e1501f6001871500b6002404080a50df601f436f8397006502960018715007e007c00c84a507261942040c00313ee1c5203ec0090e22000c38a870b0922222c35382930d16110c22d831300061c5403e804705ca002428180210f16070c34587110e16124444586a70526016c00283250146018c37a86fd0cfa1a14428863510b20b2418d82bb0cf608ac1bd85950e32154c341407d80061c5402d80090e220b941718047008a007c00e801b0e3614142108953139620541cb83930d161a9c39386fb09d2016c00280090e220c94385887d037619ec265837b0e31016e001871512821c1402d80738006177438a405b80061c543538037074a0ea4393805986261bec001871513ee016201bc6a700061c541898019003600dc37888cb12a2154439386fb093a016634580b10e1500de35380030e2a001c48986de8067000c2a787148053000c38a801b0032232c1718045083e1c1400288550d4e160c0048711004a165c125878b00521fbc38c4029867a0f5c2ad88f0804b0cf42a9892513be1c62010c24b0ade1652005c71b00061c54022801f0032006c465800508420de44d287048013000c4278714800700fc023804500161f94001800905aa1b7a004c003007e011c022800b0fca002418981fd0a8e008438286b110a202bc37681ab07e21ee2004c0210e0a00fc023804500161f94001831300321bc403e86b110a200cc39381ff011e009438c83f113ba1ee40048924804b008438283130032000c01f8047008a002c3f286f100661c9c04781ff00fa1ac44288025080629941f9813d0c6203ac0148203038613d406c89c70fa615b41e94029807e011c022800b0fca016c532402580421c141898019000600fc023804500161f940198727011e01f4358865506e20cec012888507e604f4318817d073204541b24025804a19ec10d8028806705040654029808e011401f86ed0a62092c02c402580fa1ac4367803f008e011400587e500060c4c38d82490dda14c43cd8025005208240198047007e0fcc09e817d130200da014c03f008e01143f28535078e15c406b82ed07e604f431886c702f900960238207041613040bc4021807e011c022800b0fca000c1a38385142d002e1a7829b0006002c38286f100fa1ac436780810cf604f4010806d004a1f342c1831303aa011c022878b04c2092411d81a708061394014868b115a1dfc3884029803e007400d8776804b04f43828045007e1f4c20b820f109a036407440218de2020433d8003027a01f4359884b00161c14022803f003e006c01087d3082e083c1c080a5109a0e0c1c6835701b214f429a83c901da0c7c01489a280431bc4040867b0626000c005870500e61c9c0ff807d0d7618d4359884b0d7a16cc35886cf0c1221442128047008a00fc37a86fd0042030c37680a902f608ac38c895f137a000c382801f0036100c1c0838d0df61bc403e86b31096109437e86f500421ac436783130b1a07fc35e85b310a2003c18a86670cd619bc2f48025025a0bec05c818900461a22012c6690c52000c382801f0036100c1c0838d0df60c4c0ff86bb0c6a1af42d980250172017c05b81848187000c21286fd0dea008418981ff0e0a007c007801b038608e427a87d1049208ec0d383150116100c4d481890cd2199c33583810c52177c17d838d01a21bec1028025095a02e432e805f051e0612054c081000619ec09e82728103000c005870500e60d6c298834f01b6021c0e940738032006c1c8889480170d3c005806985361a42014c2ff066d002e19e8369069e000c189854100fa1ac435986b910a2195442585ed00e619ec09e800b0e4e07fc047898906e6100c034808100521c6421d843d07660b3c15a80c3015100a618980290f69030e189865513120eec20186fb13721c440478851067a0f8406187d3087a0c74062851709ca138c2cc868b04560a0a062c4d10eb5030e3888313011e011c00f801d0dea1bf42c18555018608bc062870f055211f43138505094e1972062c68710a218b40ef846d0d51030e37a86fd09ce13a41af40a980060204189807d0d621954359884b00e6) (ReplayFast.packedGroup 6 0x14646780210d4e00e604187268003000449b40278e5e1fe403f80f080030144204836910a2195436787cf04fe20d4470859111e6024c293855f0aba13940f2854706de05440c486bb054611bc31a867700e607d4240842b007207ac01e814f046216d42f882f50592009c00081568073102436788e10a8e1aec33b855f10a21f3c1b4865504fe16442ae8835012623cc0f281890a4e0dbc23781f5085610c40a884e5054601cc24086350f4e233c01c8a37023e04a416482f5041e1844113405380a60154218426580be10aa01cc03908120da42a486b10d761ae432a86cf0cee17b413f88e10b220174293855f0aba0dbc0fa82a90856189c31482110d320bdc28f8414816b050413b405d88120172059c049134d015e059805701690276024809c84b7096c09a425f9162212c24784cb1491032e06588d284bb212c45889ce820301f452c8101007d090e1788242838f01f40e38134840f08ac09a40ff8ad22354072857c8083073c1388273004a010407f818d8ae20634103425b808e050c001413584e209cc09a8024849b04d40a180288493260c2c542478cea10aa0d9c1ab05ad00160d980048297050c09a814a832306442a7421b839a14fa02bc057043509160cb854e80d7198c03540ab8cc602aa121c6630b3908e633188448463198c504418f8cc6063a095c663025508be3318a548453198c505421d8cc61f0210dc6630671085633189b68427198c26642118cc61972107c6630c85080e33185aa83f3198c2e0403d8cc600f20f5c6630b7d079e331863c83bf198c2d241d193560cf42d3840e838f050c02340458a6e01120cac0070d21061e0ca854e82e705cc0ac857c829700a401f80c30a4102ae055814a82bb128c0ae4101820604020b9c18702e5071621283b6828b10940a241c3884a107a002c43f0009070621e80048287050c0024135826a00120a0c141000906fe1c68004837b0e9c00241b3866a00120d5c3310009069e1fb8004833f0e740024197875200120cac38f000906461cd8004827b04f40024187873200120b9c5350aca159c0b94059818a01620c2c6b112f105760dc895a8017057400541018202241a0bec0c5143905ee29288ae82f306e409640e9816e03a2083c04911f6011c08341778af61fac270417382b209a2022c0470089042e06680c8813f027c085810104e90586019820a82bf06e403e8271049a03320aec1070056011a0aac04704ed04be128812e82930a944b38437090d051e32a8687138104fe1a3853e8007000c11441138006044a086c003021902fe00180be8267000c0de412f800609b2096c003027d048e0018122824f000c0d940f180061aaa06ac00301e103360018132812b000c184402d800600b2040c00301a901f6001899e80f7000c142407980060a2a037c00305cd018e00188c480c3000c174405b80060a22026c00305c1011e0018974808b000c46c403f800618e2019c003118500a6001804c804b000c4b94023881a03d421740218f9a1e2a003c2c700c2008400180070d4e1aac318867b04260c3a010c0070d4e0b7c4eb401f89460ccc51a401b854a123427484bb011227c414040098172012402c40038006153c001802500b60014014807d094a1ecc192867901020c4c0ea8047008a00fc00f800909d20de43478a2f0fca00cc0dd400980fa000c012872700f21a4402d8005094a1ecc0148325010219e4221848106261f4c03180090042006c347808f13b20a9404a807b0a2605540a9819f0d4a08ac12585d50c5e07e43c58a230cf6008c08e8507019a01bc2d14009801215ac2b682ec804319e401480210986132c2bd86a480431f4c010800300fa129402d803f008e01143f280050f6600a4192867903760202010c00300fa12943d98679007e011c02287e50526016c01283af00c61c9c03c8691000a00a4192808108861204189800909ca293401082ed0f1615ac0e185950456049c24382c10cfa11bc42f41278cf200a4019c4cf0eb5009602d80050052000c03e84a50f660c940408679088612040238045007e00cc1cb83a30d1e1f941bc82a50526009419e834d0fa5006e001801f00360e2443d400380061c52090c461032104562308230820f074434540f984ba1a2a079c9350d1503c64f4868a81df05cc34540eb862e1a2a016c02d0d1503a6435868a81c711dc34540d993ee1a2a06bc9770d1503560b0868a8197057434540c5855a1a2a061c4fd0d1502e624d868a816f127c34540b189321a2a057c4610a05029623f868a80e711f4345405988f61a2a01bc4510d15007623082b28033118425e400f88c20ac2005c83b0d150026005800900061c5400783a907360e3c39386a700b21c12007c009001e1c140398036801f000c4a087148017002400782fd0606000c38a801f00320e941684009801e0bf418180030e2a007c00c80090df612941694009800a003c181830705ca0b8c0018715008e011401f801d0fca05dc382841f0012002c4fb80a50a0619b2005c00500121c4438c800b00061c5401f8047008a00743f2800f060e0c0c0bb8705012a0206040870e812b1c2c24880a300061c541bc82a50fa6018c057401d803a00a60048710803b003c002801d0e32000c38a870b064a130c4fb868b0fde06ec274871a803b14242ba84de80171b7c0018715008e)) (q (ReplayFast.packedGroup 6 0x8ac204877f037204e402885470d621aec32a867711821a9c4c483d70e6d014601e8001047e0904119840903fe1b743958737067a2944028406b8002009c02f803f0b0e08cc39f8001047608cc3c4803d0f5e1e74377823f048210244b487a30f520cf405583d705260144528889a80bf009c000823b046608ac20486d90daa18dc33b886f0a8e150c0ee88f506ea0ae421881110efe1e2435389690e7d00fe000823b046600f4115840913a202842a985270f5e1e643aa81cf0416034c01f899b0e6e023c53c822c804f000411d82330456009c02f8379092a0c942a186b10d761ae432a86cf0cee17b44e8851d0a2e017408a405f8f5a01043cb4027800208ec0138797004e000411987ad04560102013c0010b0e125403f84e70a861ac435d86b90caa1b3c33b85ed081225340888001047608cc115802704e61e22013c001046608ac01380410e7d009e204894d14f60da413f8495007a0004119822b004e01043d740278792000411f824107ae0f341ed876100ba049410e84cb004d01560d880cc80a30f5c32586711296076421780df025500f600082330d221024000822b046608ec01e80510a861aec33b805500be03840bc87ca80bf1c943918733037209d408882aa80ab01442a186b90bda1aec33b803d0106000411f824104661024035805d03b20ca41e4851f09861602028c03d0106000411d822b0812017c0ee80510c9619c402a833d0159038651e8788815b02b41ec80e080a3120420486550d9e23d41b8837500a2149c15189d109ca01cc2b481cf041201840c9405f807a020c000823f048208cc20483690a8e1ac435986bb0caa1b3c458867704fe29ec02f89d10a4a149c2af855d06de03940ec81e10552189c10882f505ee117433c40e582ce08c415c811e80bf102400085470d62195406b8a7b06d209fc35d867710a2120401e8083047e090411984e50b0e053c0f4805f01ca125408c816712c2062208cc00104761e2c2a386bb0cee10240008233048208fc04186b10caa035c2c38851090213940a781e900be0394287805308560f242858511045615a408c816f0359046600086bd0bee08ec0bf811881cb1024358865514f60da413f86bb0cee1af42fb8575035e105434c86970d3e18a433086410c4a080c02981d903c6079424980e506da1aa4227814d0ed205fc17b84d881cb1aec33b81d9146e18d435886551426258416182f501c9079635d867703b21acc45886b10caa125c1548a1306de2584072852b05ee0bd422e41e38d3e080c34c862903ea0c9c51041d984ca10ba02fc0010812151c358865514f61aec33b823f04820b7427381d9085e10ac02f81eb0c8a0cac0f0c4930cf10766000854708121ac432a858701ae1acc25585e1067a00f411d83c903b106be02e81eb0bf206ba0ecc7b900a1053e0a881e313f201ca035c4090d62195453d836904fe1aec33b86cf00d6059c0a7896113d6062627386c50d1a047e179842b07ba04aa035c4090d62195453d836904fe1ae42f686bb0cee1b3c035812b129904562048a7b06d209fc000823f0482149c118814f05ee01fa072c42b0862047c1f4403d8812023c11686b10caa0dd4151885103fe000406b81e902a2020c36783710a4e27442728073090208fc1208a7b0d7619dc35e85b3041a00f434e82150c1a059c295836904fe1ae42f686b3116215d411d823301ca01ac11340e589021054254845901722062041c0010812020c0ff808f0a8e1ac442886550d9e035c1b8837503d2149c23789d081af14bc0f08370812302440f440d18d9e1954204852b01260dba048c8db08e5020e000823b0456024435880830a850246048833d000208ec11584090caa1a1c36788f514d607740f081e30a8e1acc04984730107121404187928127149423489d08123000411d822b00a2020e2b481cf0412045402d853e80a31e44391808300410006028800103fe0cf4048840906d2024c32586710d62150c4bc848d090a034436986d90c6e09fc47a8a6b03b2118c0fd85e10ac2157c05683d906aa10ac217805f0485034619e8409119e23842c880ad0abe1574279846507b2095c2d78355085e017c1788708812700040ff833d012210241b486550d9e294413f8a7b11ea29ac4678591012602b4279846507b2150c35986bb109619dc1aa842b085e017c17882308123035c06880d70ac2154c0488051067a00040fe81ff08121a4405683d901ca28a42a186b310960d5c3ec883881cb06e413c82710afa15ec088842f01ca279433940d78122014400081fd03fe10244708a510db219c435886370a8629ac3488a29037209e40888431085e0ae41ec872914721d12048c00103fe014415a834f08120da405b80910caa1b3c528827f14d6233c2c8855f0aba0a8c15484e50c4e01cc056821107b20bbc06b81d300da058c4bd82a105a6193c18e824681a3155435240918c9600040ff8051067a02442b080ad07b21fd41ab40ad857a1c740568722812300040ff80510d62150c338864b056a0cf4204836911c21b6c36986d90c1618dc13f88f514d6024c04881d90552178431386230bbe04a41e583d507b2084406884af088a081415e872e82530d5c1aa842b08aa0bc4110407f892a07cc4024051800207fc02886d510de150c02ac6a70072016c393807b0cf20d8c24983a10f65) (ReplayFast.packedGroup 6 0x10e0dc827904e203fc08180b10086032a05dc3d509aa030a020c041017624ea015c02b0eb5028642984590dce063a020c0030ef500ae0ca8041042e02fc0db80250056031c13940418f16028402040bf84f209c405f802a819b054c2e340c9891e24c2061c29504b9026604c87ca811b022404680c8817315ec3f584b309c102ae05586788167054c11c40ad843e1a42055c48f0f9501be458848f0996097c0378456813f02242c0405780ae03d44884083891213a44bc86b50105006e00d80b28053058405a802880ff01fc0e9408f8286279a03fc07f0a6100f629a803c80470e1c01180cc80f30a1c03c80a480e7020413c402b815a02ac014401f890a20fa004c02b109e016c03c828700f61a6c039808f0186002400f81b9012a00a404f8383021e041413a407380161a3c00080090d2500ae015875b00160264067828700f2034c3dc80b903720024039827901a209c2069c07900b6275c2bc821b0d260004347813f042e14c2067c02b001602642bd85810a6e0f244eb893b0f6619e439385d3023a1aec33b8749019d02f60dc80bd04f1034608180b08057213c35386790d361ecc14984930ba61acc458802b0986117a015c9290055033e05c863e804308641118085004103361a3817c814f275c2be4005899e121c34286350526122c152850d000a029c16240cb81b60512064c0ed0cf5031e098867a8183039c33d40bf827619ea05ec1390cf502d6069867a8163160c13040198b060062057c5830a0902b612a87d28157094c3e940a184961f4a02bc98f00ad026e3d7800b0f9500fe01f815680470e84011400d87960032048c1ff045a03e43584073836a09c4061819900e500c6024894e804f05c40ba823880170654427869b004e024433c828709261ecc00580308123046c013c84f004e1a6a043c445098e1162013c0270af6160429b81a702b206e413c81d30282021a013c0270e4e028404d8031817206e413c8091049a050c01880ca814307fc0e38692813719e426185448133213c34d4085810a19ea04bc4e9037502561ca8022811b04240e04081827a19ea033c067147501de1a987f280cf00cc0a1813280c7068c4bd405d852e01dc44f402f8aaa184a011c02f016e018a006c33f080e157c16d808d0a8613b435886b30d761b3c1de884b0cee008c040899300ba291c0ec842f03be188c2ef800d01ba019c2d081c9019d024e2ae89ba812306ac058814a811f02c4071408d8492150a044c1a70cf5020e26885188103062c0ec81f880e30f5c2bb406f80ee01c40c740619162247a02ec3cb06a901560d488fc80a714d42b2856704ce0d9201bc533006e05da028c12d00aa044a022c11704820112023c1590aca15f2022c08d01ee103407e403f8bde077a01ec3650d820a7a015c4930a860d44359401b809202dc00d401d888613a449e8457056e145a00dc24f008e00944b1400b894600bc0de81b2800b133c0a44003800605a401580bd007d000e001801d000a002c08d867f0cf20804180815d0f65000e0ad80cd0005001600286a700a2067c00d800b03e20184347803d037206dc09087cb008a232402e403d803601440cf88b9019a05b40a888c7001607c4347806f00c21ecc00e81c300a6022401e812f04a22424057809680a3006c00581f11172033400e8051147e0224012816d0f661a3c0a8805280370e840314005800a006c1d080c68037001425187fd0ff20074005895d0d6622c442384cf0ec50016353800b001e05940b58a43000a01bc3e9825103ee026400d407f84321a9200dc251025e1e3c13b81c302810016005800f14861ecc34785830016003c521816502d6007403f8141033e28fc0378423000a1f2c00d8184800b050405a8005008d01fe00e88490015014645f810a803b1a6c00e80510f650076005802f021a12941cf83ab003a0be2028c051013622fc01580cd01920e5c34d405180a21a6a035c2170f1501460358099010602fc0608051001600944c5819707460224347807f01020a944b3843704b101460128051024d020e2a7869a80ff207c1bc881880d722fc066802b01921a6c03581968057058c015804703ed01ae0af88bf019a01fc03540818e2e200a03fc98b02d61532035c00b0fa61c04347405f805e06f4064405d8fc61f4a029c2a5091a051c537405183de09ba01fc02b02a900f60078a430d1e1ecc42487d2801703540058049007a010c0e680f31216094403080790a0a03aa01ec1cd0101009e0a0877c800300f40008241047608cc204802700a200fc19e805d00a6075c0ee88f50cae195433886b10a86017c425855507ae17840ec842f0bce04a202fc7af0f3202543aa4053881200fc01e831100a61a9202ec1ff064500fe028803d000208ec035803f00ba07fc047822d00a61ac432a8182807f00fc39e87ff0e8d00fe477803f0f210176395872312d21c72029c4090a8e1ac436780a10002195406b836904fe1aec33b86b30d7a17dc428855500a2009c11d823300be0764029805d07b60f3403f836d0bc2024c25582a90c52079a03fc1e908de0aa4313860d042212b4254817f044901ae3cc875512d2200202fc4090caa035c3438851047e09040b380d108ca11bc0484027804e014601e8a630d49009e33d80010476009c01fc9690f15009e0358001004e017c01f8587007a))) (q (q (ReplayFast.packedGroup 5 0x10e2009c007000a19e4267801f03aa001c01580050a1202ac33c84cf0e4e08b40ff86b10d7a1acc35c88510d9e011445885ed08b2015422084470246004c3c680230f21004e3e8823d007d0026005802b000a001c28480ab0a861ac435e88510b66002400980150dba07b40ff86eb0fb2263a005c02b000a000413d86150f661a3c00580948077194c277897d086100d60df805b01d100360028007019219e2005c0070056001428480ab0cf2133c45b81a514a606840d4867d0d021a1c36786a3131a23b40ed8321045100260028679000e133c28480ab0056150c35988b1026e003435c85ed00aa02ec35886cf02f626541098761007608ba002c69b005601943488007000a155401e80d900321b3c10387be800b1a6c01e81910cf2001c34d802b00ca1a4401e80d9048a1c9c0c386a700120014005880c801300ac0328691007a00243f0800b806a002a01ec69b01b200ac004869b007a001c44587b306f21a3a01ec0090d4e1ecc003869b064a036433c8007099e025c015400b8056019434880070a120204044809f0f7215f42b284e1125e002a01cc0070a1200ac05c819b0aca02ba01ac13501fe01aa013c0b7037e031402c816305f1006633c80a9000d002e185808c801324cc34d40078f96001c00580090372088c039400b815a001e3e58009000e026c033800b037222ac03940098f96009c1118009004e0654352802b0146010c080806a8013002401580990d4e0654007c7270072016c020807b00020d8c1c5868e8013009c11186790132009c015804b00ea060401e803503fe003c00487e1020e1e1a007c099009600ac33c8027023a0f6403a80630302028c01e834f0a8212142a186b30d76212c33b88e9046a10bc19d840300320714007837d0fad006618e802b094606e4448852304e212cc0cd801880971c9c01e802700a201aa01ac075023a0f640258546804f009c2ba807f01f600ac01385550cf2134c04c87850b5a1214249803d00a600ac04c8679004e134c2aa83d70f0a121424980710d8600f43678035051a1b3433b81b911821ecc39380ef0d1d014e0ff8693020e1eca01ec34f00d1009e01386a50d4e02144eb80a70b02014c01e40278056065401380090d49009e35280b10132009c472869303fe19e4242802b0886150c3588687046e1acc05d88b110961b3c428801f00ba021c46684c304fa2354059878a804f026433c8485088602c42a186b10d0e08dc35980bb1162212c35c819500da264c4d584850886007c02e80870986160449488d501821d0c1ab878b00fa08e42978027019a1a4a059c5610476072c3e88341016502c639380bd0329) (ReplayFast.packedGroup 4 0x8ac137819d0105003e000822304320af2005c5550f0a1a9a001c0ad00031a9400380050a1202ac00085430d66000c33c8007099e142403086a7008e05642c0804d09c100060ca8003000e001428480ab0cf2174c19286bb0c6a00440028679000e133c001802b0ba61acc030850901560c9435c85ed0a2e13940058015001e0004349804900f100560028679000e133c00185d300271acc03086a6800319e400384cf064a142400280ab0056174c35c85ed0a3e067428b84e7001a015435988b1026e1aec33b86350d621b3c00586bd000207fc022829100750036003802b000a142405580150cf1002e35c85ed0d6622c43588687000e00ac0028509015619e4267801c80070654005800304b61a4a005c6a50006002c35381730f65002e0ca8003000e00ac00285090cf2023c09a80330072002c39381ff12ba1ac4428800d006e004c3c687d102a20a1c0524013800e142401b813504560014015867912ba1ac41a780b7004e1a3c0ff801705460242005c08f028222d402f87b280131acc45886b10d9e001c01580050a1202ac33c84cf08b205ec2208034800700240ca8679000e133c002800300161a4c0e6801f0061002e00280070cf2133c349801f005a1eca001c0030d250026352800b0056001400080090d1e1854009401589da)) (q (ReplayFast.packedGroup 3 0x2437c87290446257401780810d621af435986b907a20f8410c801110a21b3c2d988b10bda01bc3c68077001a0a5c04e80150ef10026131802b0002155400380050a1202ac33c84cf04460204008801b0d2600bc2a183d107c21ac435e86b30d72214436785b3116217b403b800d04be0a5c004801583fe015c04580a0801319e400280010056001c28480ab0446086404080110a861acc267802f116201dc35c85ed001a212c35886cf0aaa1b7439181cf00121cb400a826f036e00940d880b5031a00a200ac22b0066024c2c7804f03a1002600280070a1202ac0048542802300ac0008555000e001400c86cf0f7e) (q (ReplayFast.packedGroup 1 0x88c04280f08007000c00380050a1202ac33c84cf0026150a001c00300420002001c00f00061a9c01580070a1219e426780050156000400582630aaa) (ReplayFast.packedGroup 0 0x1d6c0158001000e142400280ab0cf2133c001802f0792))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h73 h82 h84 h90 h92 h122 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226074 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1413,Z2377,Z3575⟩,⟨Z479,(R u37 (R u1 Z1677 1) 37),Z2647,Z3778⟩,⟨(R u71 Z736 71),(R u101 Z1936 101),Z2843,Z3921⟩,⟨(R u7 Z1135 7),(R Z2221 u123 123),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4044 u114 114)⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,(R u30 Z1516 30),Z2432,Z3619⟩,⟨(R Z541 u73 73),(R (R Z1763 u66 66) u114 114),(R u84 Z2691 84),Z3827⟩,⟨Z774,Z2025,(R Z2910 u128 128),Z3943⟩,⟨Z1186,Z2264,Z3321,Z4067⟩⟩,⟨⟨(R u71 Z320 71),Z1572,Z2488,Z3668⟩,⟨Z581,(R Z1839 u44 44),(R u101 Z2746 101),Z3868⟩,⟨Z803,(R u57 Z2074 57),Z3052,Z3966⟩,⟨Z1235,(R u101 Z2310 101),Z3384,Z4090⟩⟩,⟨⟨(R u7 Z344 7),Z1605,Z2594,Z3733⟩,⟨(R u30 Z668 30),(R u101 Z1890 101),(R (R Z2802 u86 86) u114 114),Z3898⟩,⟨Z961,(R Z2166 u122 122),(R u57 Z3118 57),(R Z4007 u86 86)⟩,⟨Z1353,Z2346,Z3463,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1495 u94 94),Z2388,Z3589⟩,⟨Z493,(R u101 (R u65 Z1703 65) 101),Z2652,Z3787⟩,⟨(R u71 Z746 71),(R u101 Z1940 101),Z2859,(R Z3927 u114 114)⟩,⟨(R u7 Z1148 7),Z2252,Z3231,Z4050⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4163,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u30 (R Z1525 u26 26) 30),Z2439,Z3645⟩,⟨Z549,Z1788,(R u37 Z2703 37),Z3833⟩,⟨Z778,Z2031,(R u57 Z2925 57),Z3948⟩,⟨Z1198,Z2268,Z3327,(R Z4073 u114 114)⟩⟩,⟨⟨(R u71 Z330 71),Z1582,(R u57 Z2499 57),Z3696⟩,⟨(R Z597 u92 92),(R Z1844 u44 44),Z2762,Z3876⟩,⟨Z809,(R u121 Z2096 121),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3972⟩,⟨(R u57 Z1253 57),Z2329,Z3390,Z4094⟩⟩,⟨⟨(R u1 Z395 1),(R u30 Z1609 30),Z2606,Z3753⟩,⟨(R Z699 u94 94),(R u101 Z1899 101),Z2811,Z3906⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2170,(R u121 Z3138 121),(R (R Z4011 u86 86) u114 114)⟩,⟨(R Z1365 u59 59),Z2354,Z3475,(R Z4120 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4148,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u30 Z1502 30),Z2401,Z3604⟩,⟨Z509,Z1724,Z2659,Z3801⟩,⟨Z758,(R u37 (R u7 Z1973 7) 37),Z2866,Z3932⟩,⟨(R u71 Z1165 71),Z2256,(R (R Z3236 u59 59) u64 64),Z4056⟩⟩,⟨⟨(R Z189 u66 66),Z1559,(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨Z563,Z1814,Z2722,Z3858⟩,⟨Z787,Z2054,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3955⟩,⟨(R u84 Z1213 84),Z2272,Z3337,Z4078⟩⟩,⟨⟨(R u7 Z335 7),Z1586,(R u121 Z2525 121),Z3712⟩,⟨(R Z621 u5 5),Z1866,Z2768,Z3881⟩,⟨Z917,Z2126,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3976⟩,⟨(R u121 Z1274 121),Z2335,Z3425,Z4100⟩⟩,⟨⟨Z444,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2615 u59 59),Z3758⟩,⟨(R Z704 u94 94),(R u37 Z1906 37),Z2821,Z3910⟩,⟨Z1028,(R (R Z2193 u44 44) u59 59),(R u121 Z3149 121),(R Z4015 u86 86)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2367,Z3505,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4154 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u30 Z1509 30),Z2418,Z3615⟩,⟨Z525,Z1734,Z2679,Z3821⟩,⟨Z768,(R u101 (R u71 Z1999 71) 101),(R Z2881 u64 64),Z3936⟩,⟨(R u71 Z1172 71),Z2260,(R (R Z3262 u123 123) u128 128),Z4063⟩⟩,⟨⟨(R u7 Z304 7),Z1565,Z2474,Z3661⟩,⟨(R Z572 u44 44),Z1824,(R u101 Z2738 101),Z3862⟩,⟨Z796,Z2061,(R u121 Z2942 121),(R Z3961 u86 86)⟩,⟨(R u84 Z1226 84),Z2276,Z3353,Z4085⟩⟩,⟨⟨(R u7 Z340 7),Z1597,(R (R Z2563 u18 18) u58 58),Z3719⟩,⟨(R (R Z651 u69 69) u73 73),Z1870,Z2774,Z3885⟩,⟨(R Z942 u20 20),(R (R Z2141 u44 44) u58 58),(R u57 Z3111 57),(R Z4001 u86 86)⟩,⟨Z1344,Z2342,Z3436,Z4107⟩⟩,⟨⟨Z458,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2642 u123 123),Z3763⟩,⟨(R u7 Z720 7),(R u101 Z1932 101),Z2834,Z3915⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2200,Z3192,Z4038⟩,⟨(R Z1393 u123 123),Z2372,Z3545,(R Z4134 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1447,Z2382,Z3577⟩,⟨(R u90 Z482 90),(R u37 (R u1 Z1678 1) 37),Z2648,Z3780⟩,⟨(R u71 Z739 71),(R u101 Z1937 101),Z2855,Z3922⟩,⟨(R u7 Z1137 7),(R Z2222 u123 123),Z3211,Z4045⟩⟩,⟨⟨⟨Z156,Z4159,Z156,Z156⟩,(R u30 Z1520 30),Z2434,Z3620⟩,⟨Z546,Z1765,(R u84 Z2692 84),Z3828⟩,⟨Z775,Z2026,(R Z2911 u128 128),Z3944⟩,⟨Z1191,Z2265,Z3322,Z4070⟩⟩,⟨⟨(R u71 Z321 71),Z1577,(R u57 Z2490 57),Z3670⟩,⟨(R Z593 u92 92),(R Z1840 u44 44),Z2753,Z3873⟩,⟨Z804,(R u57 Z2076 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3967⟩,⟨(R u57 Z1248 57),(R u101 Z2311 101),Z3385,(R Z4091 u114 114)⟩⟩,⟨⟨(R u71 Z368 71),Z1606,Z2597,Z3743⟩,⟨(R u30 Z671 30),(R u101 Z1891 101),(R (R Z2805 u86 86) u114 114),(R Z3901 u86 86)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2167 u122 122),(R u121 Z3132 121),(R Z4008 u86 86)⟩,⟨Z1358,Z2347,Z3467,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1496 u94 94),Z2389,Z3596⟩,⟨Z496,(R u101 (R u65 Z1704 65) 101),Z2653,Z3789⟩,⟨(R u71 Z748 71),(R u101 Z1941 101),Z2860,(R Z3928 u114 114)⟩,⟨(R u7 Z1149 7),Z2253,(R (R Z3232 u59 59) u64 64),Z4052⟩⟩,⟨⟨(R u84 Z184 84),Z1553,(R (R Z2456 u44 44) u64 64),Z3649⟩,⟨Z552,Z1791,(R u37 Z2712 37),Z3835⟩,⟨Z779,Z2034,(R u57 Z2926 57),Z3951⟩,⟨Z1202,Z2269,Z3328,Z4074⟩⟩,⟨⟨(R u71 Z331 71),Z1583,(R u57 Z2503 57),Z3707⟩,⟨(R Z598 u92 92),Z1852,Z2764,Z3877⟩,⟨(R u1 Z827 1),(R u121 Z2102 121),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3973⟩,⟨(R u57 Z1254 57),Z2330,Z3413,Z4096⟩⟩,⟨⟨(R u1 Z396 1),(R u30 Z1618 30),Z2607,Z3754⟩,⟨(R Z701 u94 94),(R u101 Z1901 101),Z2813,Z3907⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2181,(R u121 Z3142 121),(R Z4012 u86 86)⟩,⟨(R Z1366 u59 59),Z2359,Z3477,(R Z4121 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4150,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u30 Z1503 30),Z2404,Z3610⟩,⟨Z512,Z1726,Z2661,Z3811⟩,⟨Z762,(R u37 (R u7 Z1974 7) 37),Z2869,Z3933⟩,⟨(R u71 Z1167 71),Z2257,(R (R Z3258 u123 123) u128 128),(R Z4059 u114 114)⟩⟩,⟨⟨Z247,Z1560,(R (R Z2461 u44 44) u64 64),Z3654⟩,⟨(R Z569 u44 44),Z1817,(R u101 Z2729 101),Z3859⟩,⟨Z790,Z2056,(R u121 Z2939 121),Z3956⟩,⟨(R u84 Z1215 84),Z2273,Z3339,Z4080⟩⟩,⟨⟨(R u7 Z336 7),Z1588,(R (R Z2537 u81 81) u114 114),Z3713⟩,⟨Z628,Z1867,Z2771,Z3882⟩,⟨Z932,Z2135,Z3105,Z3977⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z2336,Z3427,Z4102⟩⟩,⟨⟨Z447,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2616 u59 59),Z3759⟩,⟨(R u7 Z713 7),(R u37 Z1907 37),Z2824,Z3912⟩,⟨Z1030,(R (R Z2194 u44 44) u59 59),(R u121 Z3150 121),Z4034⟩,⟨(R (R Z1390 u92 92) u123 123),Z2368,Z3524,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4155 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u30 Z1510 30),Z2420,Z3616⟩,⟨Z529,Z1735,(R u84 Z2680 84),Z3823⟩,⟨Z770,(R u101 (R u71 Z2000 71) 101),(R Z2883 u64 64),Z3938⟩,⟨(R u71 Z1175 71),Z2261,(R Z3263 u123 123),Z4064⟩⟩,⟨⟨(R u7 Z314 7),Z1566,(R Z2484 u128 128),Z3663⟩,⟨Z576,Z1825,(R u101 Z2740 101),Z3863⟩,⟨Z798,Z2064,(R u121 Z2943 121),Z3963⟩,⟨(R u84 Z1227 84),(R u37 Z2278 37),Z3359,Z4086⟩⟩,⟨⟨(R u7 Z341 7),Z1598,(R (R Z2565 u18 18) u58 58),Z3721⟩,⟨Z652,(R u37 Z1875 37),Z2777,Z3886⟩,⟨(R u84 Z948 84),(R (R Z2143 u44 44) u58 58),(R u57 Z3112 57),(R Z4004 u86 86)⟩,⟨Z1346,Z2343,Z3437,(R Z4108 u114 114)⟩⟩,⟨⟨(R Z461 u26 26),Z1659,(R Z2644 u123 123),Z3767⟩,⟨(R u7 Z722 7),(R u101 Z1933 101),Z2837,Z3916⟩,⟨(R u30 Z1078 30),Z2203,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4041⟩,⟨Z1400,Z2373,Z3550,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z4140,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1473,Z2383,Z3578⟩,⟨(R u90 Z485 90),(R u101 (R u65 Z1692 65) 101),Z2649,Z3782⟩,⟨(R u71 Z740 71),(R u101 Z1938 101),Z2856,Z3924⟩,⟨(R u7 Z1139 7),Z2250,Z3225,Z4046⟩⟩,⟨⟨⟨Z159,Z4160,Z159,Z159⟩,(R u30 (R Z1521 u26 26) 30),Z2435,Z3633⟩,⟨Z547,Z1773,(R u84 Z2693 84),Z3829⟩,⟨Z776,Z2028,(R u57 Z2923 57),Z3945⟩,⟨Z1196,Z2266,Z3323,Z4071⟩⟩,⟨⟨(R u71 Z327 71),Z1580,(R u57 Z2493 57),Z3689⟩,⟨Z594,(R Z1842 u44 44),Z2754,Z3874⟩,⟨Z806,(R u57 Z2080 57),(R (R (R Z3074 u58 58) u59 59) u64 64),Z3968⟩,⟨(R u57 Z1250 57),(R u101 Z2317 101),Z3386,(R Z4092 u114 114)⟩⟩,⟨⟨(R u1 Z389 1),(R u30 Z1607 30),Z2600,Z3746⟩,⟨Z685,(R u101 Z1892 101),Z2806,(R Z3902 u86 86)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2168 u122 122),(R u121 Z3136 121),(R Z4009 u86 86)⟩,⟨(R Z1363 u59 59),Z2348,Z3469,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4145,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1497 u94 94),Z2392,Z3599⟩,⟨Z499,Z1712,Z2655,Z3791⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1962 7) 37),Z2862,Z3929⟩,⟨(R u71 Z1158 71),Z2254,(R (R Z3233 u59 59) u64 64),Z4053⟩⟩,⟨⟨(R u84 Z186 84),Z1554,(R Z2457 u44 44),Z3651⟩,⟨Z558,Z1799,(R u37 Z2716 37),Z3841⟩,⟨Z782,Z2048,(R u57 Z2927 57),Z3952⟩,⟨(R Z1205 u20 20),Z2270,Z3331,Z4075⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1584,(R u57 Z2506 57),Z3708⟩,⟨Z602,Z1858,Z2765,Z3878⟩,⟨(R u1 Z830 1),(R Z2112 u73 73),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z3974 u114 114)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2332,Z3417,Z4098⟩⟩,⟨⟨Z440,(R Z1631 u64 64),Z2610,Z3756⟩,⟨(R Z702 u94 94),(R u101 (R Z1904 u69 69) 101),Z2815,Z3908⟩,⟨(R (R u84 Z1021 84) u92 92),Z2185,(R u121 Z3143 121),(R Z4013 u86 86)⟩,⟨(R Z1367 u59 59),Z2361,Z3483,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4151,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u30 Z1504 30),Z2408,Z3613⟩,⟨Z515,Z1729,Z2664,Z3816⟩,⟨Z764,(R u101 (R u71 Z1988 71) 101),Z2875,Z3934⟩,⟨(R u71 Z1169 71),Z2258,(R (R Z3259 u123 123) u128 128),Z4060⟩⟩,⟨⟨(R Z269 u5 5),Z1562,Z2462,Z3656⟩,⟨(R Z570 u44 44),Z1818,(R u101 Z2732 101),Z3860⟩,⟨Z794,Z2057,(R u121 Z2940 121),Z3957⟩,⟨Z1217,Z2274,Z3351,Z4083⟩⟩,⟨⟨(R u7 Z338 7),Z1589,Z2544,Z3716⟩,⟨Z635,Z1868,Z2772,Z3883⟩,⟨Z935,(R (R Z2138 u44 44) u58 58),(R u57 Z3106 57),Z3978⟩,⟨Z1341,Z2340,Z3432,Z4105⟩⟩,⟨⟨Z453,(R (R Z1656 u94 94) u128 128),(R Z2618 u59 59),Z3760⟩,⟨(R u7 Z714 7),(R u37 Z1910 37),Z2829,Z3913⟩,⟨Z1032,(R (R Z2195 u44 44) u59 59),Z3158,Z4035⟩,⟨(R (R Z1391 u92 92) u123 123),Z2370,Z3528,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4156 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1514 30),Z2427,Z3617⟩,⟨Z538,Z1749,(R u84 Z2682 84),Z3824⟩,⟨Z771,Z2011,(R Z2884 u64 64),Z3939⟩,⟨Z1182,Z2262,Z3318,Z4065⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1568,(R Z2485 u128 128),Z3665⟩,⟨Z577,Z1831,(R u101 Z2742 101),Z3864⟩,⟨Z800,(R u57 Z2067 57),(R u121 Z2944 121),Z3964⟩,⟨Z1228,Z2299,Z3372,Z4087⟩⟩,⟨⟨(R u7 Z342 7),Z1603,(R (R Z2566 u18 18) u58 58),Z3722⟩,⟨Z653,(R u37 Z1876 37),Z2781,Z3895⟩,⟨(R u84 Z950 84),Z2156,(R u57 Z3116 57),(R Z4005 u86 86)⟩,⟨Z1347,Z2344,Z3439,Z4109⟩⟩,⟨⟨(R Z465 u26 26),(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123),Z3775⟩,⟨Z728,(R u101 Z1934 101),Z2839,Z3919⟩,⟨(R u30 Z1091 30),(R Z2217 u123 123),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4042⟩,⟨Z1401,Z2374,Z3572,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z4141 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1494 u94 94),Z2385,Z3579⟩,⟨(R (R Z488 u66 66) u73 73),(R u101 (R u65 Z1698 65) 101),Z2650,Z3784⟩,⟨(R u71 Z745 71),(R u101 Z1939 101),Z2858,Z3926⟩,⟨(R u7 Z1146 7),Z2251,Z3226,Z4048⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4162,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u30 (R Z1523 u26 26) 30),Z2437,Z3644⟩,⟨Z548,Z1787,Z2700,Z3830⟩,⟨Z777,Z2029,(R u57 Z2924 57),Z3947⟩,⟨Z1197,Z2267,Z3324,Z4072⟩⟩,⟨⟨(R u71 Z328 71),Z1581,(R u57 Z2497 57),Z3690⟩,⟨(R Z596 u92 92),(R Z1843 u44 44),Z2760,Z3875⟩,⟨Z808,(R u121 Z2093 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3971⟩,⟨(R u57 Z1251 57),(R u101 Z2322 101),Z3388,Z4093⟩⟩,⟨⟨(R u1 Z392 1),(R u30 Z1608 30),Z2604,Z3752⟩,⟨Z691,(R u101 Z1898 101),Z2808,Z3905⟩,⟨(R u84 Z1003 84),(R Z2169 u122 122),(R u121 Z3137 121),(R Z4010 u86 86)⟩,⟨(R Z1364 u59 59),Z2353,Z3470,Z4118⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4147 u114 114),Z88,Z88⟩,(R Z1498 u94 94),Z2394,Z3601⟩,⟨Z503,Z1723,Z2658,Z3795⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1971 7) 37),Z2865,Z3930⟩,⟨(R u71 Z1163 71),Z2255,(R (R Z3234 u59 59) u64 64),Z4055⟩⟩,⟨⟨(R u84 Z187 84),Z1557,(R (R Z2458 u44 44) u64 64),Z3652⟩,⟨Z560,Z1813,(R u37 Z2719 37),Z3854⟩,⟨Z785,Z2051,(R u57 Z2928 57),(R Z3954 u114 114)⟩,⟨(R Z1207 u20 20),Z2271,Z3333,Z4077⟩⟩,⟨⟨Z334,Z1585,Z2511,Z3710⟩,⟨(R Z620 u5 5),Z1861,Z2766,Z3880⟩,⟨(R Z833 u18 18),Z2117,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3975⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2333,Z3424,Z4099⟩⟩,⟨⟨Z441,(R (R Z1653 u92 92) u94 94),Z2613,Z3757⟩,⟨(R Z703 u94 94),Z1905,Z2817,Z3909⟩,⟨Z1023,(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121),(R Z4014 u86 86)⟩,⟨Z1384,Z2365,Z3501,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4153 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u30 Z1508 30),Z2414,Z3614⟩,⟨Z519,Z1732,(R Z2670 u20 20),Z3820⟩,⟨Z765,(R u101 (R u71 Z1997 71) 101),(R Z2880 u64 64),Z3935⟩,⟨(R u71 Z1171 71),Z2259,(R (R Z3260 u123 123) u128 128),Z4061⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z1563,Z2468,Z3658⟩,⟨(R Z571 u44 44),Z1819,(R u101 Z2736 101),Z3861⟩,⟨Z795,Z2060,(R u121 Z2941 121),Z3958⟩,⟨(R u84 Z1225 84),Z2275,Z3352,Z4084⟩⟩,⟨⟨(R u7 Z339 7),Z1592,(R Z2562 u58 58),Z3718⟩,⟨(R (R Z647 u69 69) u73 73),Z1869,Z2773,Z3884⟩,⟨(R Z940 u20 20),(R (R Z2140 u44 44) u58 58),(R u57 Z3110 57),(R Z4000 u86 86)⟩,⟨Z1342,Z2341,Z3434,Z4106⟩⟩,⟨⟨Z455,(R (R Z1657 u92 92) u128 128),(R Z2641 u123 123),Z3762⟩,⟨(R u7 Z716 7),(R u37 Z1913 37),Z2833,Z3914⟩,⟨(R Z1044 u5 5),Z2197,(R (R Z3179 u58 58) u64 64),Z4037⟩,⟨(R (R Z1392 u92 92) u123 123),Z2371,Z3534,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4157 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1515 30),Z2430,Z3618⟩,⟨(R Z540 u73 73),(R (R Z1761 u66 66) u114 114),(R u84 Z2683 84),Z3825⟩,⟨Z773,Z2022,(R Z2885 u64 64),(R Z3941 u86 86)⟩,⟨Z1184,Z2263,Z3319,Z4066⟩⟩,⟨⟨(R u71 Z319 71),Z1571,(R Z2486 u128 128),Z3666⟩,⟨Z579,Z1837,(R u101 Z2745 101),Z3866⟩,⟨Z801,(R u57 Z2070 57),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3965⟩,⟨(R Z1232 u86 86),(R u101 Z2304 101),Z3382,Z4088⟩⟩,⟨⟨(R u7 Z343 7),Z1604,(R (R Z2567 u18 18) u58 58),Z3724⟩,⟨(R u30 Z664 30),(R u37 (R Z1888 u5 5) 37),(R (R Z2801 u86 86) u114 114),Z3896⟩,⟨(R u84 Z952 84),(R Z2164 u122 122),(R u57 Z3117 57),(R Z4006 u86 86)⟩,⟨Z1352,Z2345,Z3443,Z4110⟩⟩,⟨⟨(R u90 Z478 90),(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123),Z3776⟩,⟨(R u71 Z733 71),(R u101 Z1935 101),Z2841,Z3920⟩,⟨(R Z1099 u18 18),(R Z2220 u123 123),(R (R Z3209 u94 94) u122 122),Z4043⟩,⟨Z1404,Z2375,Z3574,Z4137⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226074 ok2226074)
