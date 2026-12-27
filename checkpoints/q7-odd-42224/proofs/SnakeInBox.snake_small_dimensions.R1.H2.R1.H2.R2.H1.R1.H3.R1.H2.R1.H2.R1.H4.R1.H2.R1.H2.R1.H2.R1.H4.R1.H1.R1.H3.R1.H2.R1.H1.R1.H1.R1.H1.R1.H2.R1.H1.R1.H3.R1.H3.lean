import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2292840 : Store4 := (node (node (node (node (node (lf 155653) (lf 3557179412) (lf 884772) (lf 155653)) (node (lf 46732801122323) (lf 11732417495893935505438) (lf 974935) (lf 46732801122323)) (node (lf 4228112407) (lf 7315628109) (lf 3178785) (lf 4228112407)) (node (lf 1044936280432255112) (lf 136903762026649) (lf 123155772080156) (lf 1044936280432255112))) (node (node (lf 40134926016521) (lf 12416622761) (lf 7449976939) (lf 40134926016521)) (node (lf 116558702772373) (lf 1581121) (lf 572024230804963390) (lf 116558702772373)) (node (lf 35736342732825) (lf 12396716465226405969936) (lf 3342663) (lf 35736342732825)) (node (lf 3288719403) (lf 14832853147) (lf 117659824472116) (lf 3288719403))) (node (node (lf 253969) (lf 136902151184553) (lf 69826572574827) (lf 253969)) (node (lf 84122774184073) (lf 11953868503918762827780) (lf 139654621692096) (lf 84122774184073)) (node (lf 88521223381137) (lf 50583239802948) (lf 3244381) (lf 88521223381137)) (node (lf 35737416605737) (lf 121510330736797) (lf 116561655005256) (lf 35737416605737))) (node (node (lf 10805715085) (lf 103916399665325) (lf 62129789599792) (lf 10805715085)) (node (lf 119859250970779) (lf 8560262142083443769540) (lf 3326217) (lf 119859250970779)) (node (lf 3557105701) (lf 122060287959190) (lf 3219847) (lf 3557105701)) (node (lf 132504104607919) (lf 140202833862871) (lf 131956428636256) (lf 132504104607919)))) (node (node (node (lf 4630585349) (lf 103366442524820) (lf 7449665575) (lf 4630585349)) (node (lf 29138736029701) (lf 106115691405487) (lf 136904768684216) (lf 29138736029701)) (node (lf 12819112095) (lf 14832738501) (lf 3309863) (lf 12819112095)) (node (lf 1342130966965370923) (lf 136903761928345) (lf 117659019165736) (lf 1342130966965370923))) (node (node (lf 9740205152083120300036) (lf 12953526425) (lf 549499634927362090) (lf 9740205152083120300036)) (node (lf 47830836387863) (lf 35738289045536) (lf 140203706269886) (lf 47830836387863)) (node (lf 53330676293661) (lf 132505178546321) (lf 3260747) (lf 53330676293661)) (node (lf 4228243499) (lf 53332555816989) (lf 109963645616186) (lf 4228243499))) (node (node (lf 11678236816) (lf 279255615845777434) (lf 69826572574767) (lf 11678236816)) (node (lf 7969822190145161576596) (lf 1630279) (lf 3162371) (lf 7969822190145161576596)) (node (lf 123708011454621) (lf 120960776315076) (lf 3318163) (lf 123708011454621)) (node (lf 62126769446957) (lf 53332690034775) (lf 1638472) (lf 62126769446957))) (node (node (lf 1812111379) (lf 106115557138589) (lf 1007735) (lf 1812111379)) (node (lf 414348759850500116) (lf 8560262142083443769480) (lf 3162383) (lf 414348759850500116)) (node (lf 3020201989) (lf 136903762043093) (lf 98966247473176) (lf 3020201989)) (node (lf 106114751766673) (lf 1144037465621479582) (lf 1966192) (lf 106114751766673)))) (node (node (node (lf 4630814725) (lf 12617949332) (lf 64878568587302) (lf 4630814725)) (node (lf 46731190509573) (lf 12953575583) (lf 8255266875) (lf 46731190509573)) (node (lf 8191210140627843104918) (lf 1712209) (lf 3178801) (lf 8191210140627843104918)) (node (lf 59926672416805) (lf 6376104027) (lf 109962706092076) (lf 59926672416805))) (node (node (lf 110512261243017) (lf 16711622809) (lf 7584194637) (lf 110512261243017)) (node (lf 14429659287) (lf 12953526433) (lf 17114734817) (lf 14429659287)) (node (lf 53330676293649) (lf 5704933395) (lf 3211601) (lf 53330676293649)) (node (lf 7449600047) (lf 53332555702301) (lf 1523770) (lf 7449600047))) (node (node (lf 5435957261) (lf 104466222637210) (lf 13503584177088541573166) (lf 5435957261)) (node (lf 32437539397651) (lf 1753287) (lf 3252619) (lf 32437539397651)) (node (lf 123708011454609) (lf 120960574849172) (lf 3309933) (lf 123708011454609)) (node (lf 62125695639569) (lf 53332690001951) (lf 131955623329876) (lf 62125695639569))) (node (node (lf 3422740499) (lf 1564735) (lf 1007667) (lf 3422740499)) (node (lf 8117414157133615939732) (lf 1794253) (lf 3293455) (lf 8117414157133615939732)) (node (lf 1384489) (lf 136903762043081) (lf 123155503644696) (lf 1384489)) (node (lf 132504104607913) (lf 53332622934048) (lf 2080894) (lf 132504104607913)))) (node (node (node (lf 22541666164741) (lf 1507478) (lf 136904835670185) (lf 22541666164741)) (node (lf 99516339658901) (lf 17114325179) (lf 69827243532351) (lf 99516339658901)) (node (lf 35736342749209) (lf 62128917192777) (lf 3178821) (lf 35736342749209)) (node (lf 103365905588364) (lf 8255168603) (lf 1409068) (lf 103365905588364))) (node (node (lf 9887797112474236461060) (lf 101716973658265) (lf 132507057627309) (lf 9887797112474236461060)) (node (lf 17593863946260) (lf 5704851525) (lf 16712081601) (lf 17593863946260)) (node (lf 106113677910173) (lf 12470404365078758055954) (lf 3277139) (lf 106113677910173)) (node (lf 35737416622125) (lf 123709890977949) (lf 123158187999296) (lf 35737416622125))) (node (node (lf 3288604689) (lf 12617998490) (lf 62129856946225) (lf 3288604689)) (node (lf 102815008792731) (lf 44535120437257) (lf 3350935) (lf 102815008792731)) (node (lf 29140078370853) (lf 531476438915366934) (lf 3285391) (lf 29140078370853)) (node (lf 106114751783085) (lf 69825364418591) (lf 131955757547606) (lf 106114751783085))) (node (node (lf 29138736029715) (lf 69823350956079) (lf 991351) (lf 29138736029715)) (node (lf 4228128799) (lf 6241787981) (lf 3227927) (lf 4228128799)) (node (lf 26391030824968) (lf 136904298930389) (lf 98966515908636) (lf 26391030824968)) (node (lf 3557187603) (lf 15101304993) (lf 3557187603) (lf 3557187603))))) (node (node (node (node (lf 17314234372) (lf 29140413874196) (lf 7248314404) (lf 17314234372)) (node (lf 15944596496389) (lf 11732696719620923834398) (lf 2039929) (lf 15944596496389)) (node (lf 6375596055) (lf 7315496973) (lf 3211559) (lf 6375596055)) (node (lf 1044936280432255112) (lf 136904298930377) (lf 1277980) (lf 1044936280432255112))) (node (node (lf 40134926082057) (lf 12416622745) (lf 7315742763) (lf 40134926082057)) (node (lf 1237015) (lf 35738356162593) (lf 572024230268092478) (lf 1237015)) (node (lf 53328528777241) (lf 12396716473473078755344) (lf 3162443) (lf 53328528777241)) (node (lf 3288719399) (lf 122060556427418) (lf 136351522422836) (lf 3288719399))) (node (node (lf 148437157003280) (lf 136902151184537) (lf 62129856929839) (lf 148437157003280)) (node (lf 119307280507029) (lf 117111747322053) (lf 139654621561024) (lf 119307280507029)) (node (lf 106113677893785) (lf 50583239802900) (lf 3277149) (lf 106113677893785)) (node (lf 26941055115281) (lf 1008927827197329564) (lf 117661166649416) (lf 26941055115281))) (node (node (lf 11879587985) (lf 103916399665309) (lf 62129655382064) (lf 11879587985)) (node (lf 1286173) (lf 7969930299079227113608) (lf 3178765) (lf 1286173)) (node (lf 2751766533) (lf 118761685827734) (lf 85772107743256) (lf 2751766533)) (node (lf 106114751766697) (lf 123710025162911) (lf 1835104) (lf 106114751766697)))) (node (node (node (lf 4630618117) (lf 12617973941) (lf 7919747142) (lf 4630618117)) (node (lf 46730922074117) (lf 106115691405471) (lf 8523833451) (lf 46730922074117)) (node (lf 10671579287) (lf 15906480325) (lf 3195179) (lf 10671579287)) (node (lf 1417261) (lf 9150593986187843240136) (lf 136350717116456) (lf 1417261))) (node (node (lf 92919001391241) (lf 16711688377) (lf 1941613) (lf 92919001391241)) (node (lf 1252017190694215698) (lf 35738289045536) (lf 17114800369) (lf 1252017190694215698)) (node (lf 35736342700049) (lf 132506252353681) (lf 3293515) (lf 35736342700049)) (node (lf 7449468971) (lf 51133398294557) (lf 116560715481146) (lf 7449468971))) (node (node (lf 1187857) (lf 549473243359494186) (lf 8523735147) (lf 1187857)) (node (lf 7969822190145161576584) (lf 5839069255) (lf 3187075) (lf 7969822190145161576584)) (node (lf 106113677861009) (lf 990910679573102740) (lf 3342687) (lf 106113677861009)) (node (lf 62125695672337) (lf 69825498701915) (lf 139651399532616) (lf 62125695672337))) (node (node (lf 3422724115) (lf 106115557073053) (lf 974931) (lf 3422724115)) (node (lf 414348759850450956) (lf 8560262142083443753096) (lf 3211535) (lf 414348759850450956)) (node (lf 3557072901) (lf 119311441764505) (lf 102264782405656) (lf 3557072901)) (node (lf 132504104607917) (lf 1843297) (lf 139654083887216) (lf 132504104607917)))) (node (node (node (lf 2508919334607006007301) (lf 12752191638) (lf 136905372803273) (lf 2508919334607006007301)) (node (lf 46732801187861) (lf 17114341567) (lf 8255135803) (lf 46732801187861)) (node (lf 1318945) (lf 53331750395977) (lf 3277119) (lf 1318945)) (node (lf 216197523944275980) (lf 6241869907) (lf 116559775957036) (lf 216197523944275980))) (node (node (lf 24740957921293) (lf 106115288703145) (lf 7584194605) (lf 24740957921293)) (node (lf 14429708439) (lf 7121298999747529801888) (lf 17114734785) (lf 14429708439)) (node (lf 87046200935750735069642768) (lf 6107619411) (lf 3244369) (lf 87046200935750735069642768)) (node (lf 12819243183) (lf 51132995575837) (lf 139650460008506) (lf 12819243183))) (node (node (lf 2214731785) (lf 12752224443) (lf 140203907735727) (lf 2214731785)) (node (lf 50031738724379) (lf 1646665) (lf 3285391) (lf 50031738724379)) (node (lf 8265006124671624773784) (lf 1761367) (lf 3162479) (lf 8265006124671624773784)) (node (lf 62126769446929) (lf 69825498701855) (lf 1736788) (lf 62126769446929))) (node (node (lf 5570224147) (lf 35738356244527) (lf 679987) (lf 5570224147)) (node (lf 8117414157133615939724) (lf 1786060) (lf 3326223) (lf 8117414157133615939724)) (node (lf 26940786663433) (lf 119311441666201) (lf 136349643374616) (lf 26940786663433)) (node (lf 132503030800529) (lf 53332622835744) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 40133852209157) (lf 12752191638) (lf 136355549880520) (lf 40133852209157)) (node (lf 117108525703317) (lf 17114325167) (lf 69826438225983) (lf 117108525703317)) (node (lf 53328528793625) (lf 53331750363153) (lf 3195205) (lf 53328528793625)) (node (lf 129754989985965) (lf 6107586587) (lf 139649520484396) (lf 129754989985965))) (node (node (lf 9887797121270329483268) (lf 136901614280873) (lf 16108069068) (lf 9887797121270329483268)) (node (lf 13745371906056) (lf 4899512325) (lf 16711950529) (lf 13745371906056)) (node (lf 106113677910169) (lf 1744981) (lf 3293523) (lf 106113677910169)) (node (lf 35737416622121) (lf 121510733455517) (lf 131954281152576) (lf 35737416622121))) (node (node (lf 5436088337) (lf 106115557187765) (lf 62129856716849) (lf 5436088337)) (node (lf 120407194837147) (lf 43985364631620) (lf 3178761) (lf 120407194837147)) (node (lf 24741763391493) (lf 531472590289027094) (lf 3309935) (lf 24741763391493)) (node (lf 132503030849709) (lf 12913153249393756520478) (lf 136353804124246) (lf 132503030849709))) (node (node (lf 46730922074131) (lf 69823350956063) (lf 8121147479) (lf 46730922074131)) (node (lf 6375612447) (lf 7315529805) (lf 3277079) (lf 6375612447)) (node (lf 101166882300040) (lf 123709622493337) (lf 109961632350236) (lf 101166882300040)) (node (lf 3959840787) (lf 8302034753247350751392) (lf 3959840787) (lf 3959840787))))) (node (node (node (node (lf 872488965) (lf 29140413874196) (lf 557092) (lf 872488965)) (node (lf 29139004497941) (lf 11732696719070832476190) (lf 16712016089) (lf 29139004497941)) (node (lf 6375858207) (lf 3984911095072614285324) (lf 3227943) (lf 6375858207)) (node (lf 58827831877675) (lf 123709622395033) (lf 139648446742556) (lf 58827831877675))) (node (node (lf 9740061028098951421956) (lf 16711622837) (lf 8255299691) (lf 9740061028098951421956)) (node (lf 17044108140563) (lf 4362584112) (lf 572022031244836926) (lf 17044108140563)) (node (lf 35736342732817) (lf 132506252353737) (lf 3195211) (lf 35736342732817)) (node (lf 4228259887) (lf 1810525) (lf 1474612) (lf 4228259887))) (node (node (lf 1302673) (lf 136901614182553) (lf 8523751535) (lf 1302673)) (node (lf 119307280507017) (lf 13691846853) (lf 139654084690112) (lf 119307280507017)) (node (lf 123705863938201) (lf 46734747664404) (lf 3211615) (lf 123705863938201)) (node (lf 62125695672361) (lf 1008927826794610844) (lf 123158724870216) (lf 62125695672361))) (node (node (lf 7674638256168252833928) (lf 103916399599773) (lf 16175194345) (lf 7674638256168252833928)) (node (lf 18143888236565) (lf 8560226109437932765320) (lf 3195149) (lf 18143888236565)) (node (lf 29140078338053) (lf 123709622509781) (lf 92369177608216) (lf 29140078338053)) (node (lf 97318390276241) (lf 140202833862815) (lf 139653010145376) (lf 97318390276241)))) (node (node (node (lf 2483200005) (lf 103366442524820) (lf 7919747110) (lf 2483200005)) (node (lf 46732801155093) (lf 140200686117051) (lf 8523833435) (lf 46732801155093)) (node (lf 12819095707) (lf 13758931085) (lf 3244331) (lf 12819095707)) (node (lf 26941055131685) (lf 9150593986187843240088) (lf 1376296) (lf 26941055131685))) (node (node (lf 110511187435657) (lf 12416524441) (lf 7584194667) (lf 110511187435657)) (node (lf 1252047977422446610) (lf 4362469408) (lf 17114800353) (lf 1252047977422446610)) (node (lf 53328528744465) (lf 5839167571) (lf 3342667) (lf 53328528744465)) (node (lf 4228243495) (lf 53332555767885) (lf 117660227125306) (lf 4228243495))) (node (node (lf 1140957193) (lf 549473243359494170) (lf 69826438324271) (lf 1140957193)) (node (lf 7969822190145161560200) (lf 179226167279687) (lf 3195139) (lf 7969822190145161560200)) (node (lf 123705863905425) (lf 120960776315028) (lf 3178861) (lf 123705863905425)) (node (lf 35737416572945) (lf 53332690034719) (lf 117661971955796) (lf 35737416572945))) (node (node (lf 5570207763) (lf 103915996946589) (lf 974899) (lf 5570207763)) (node (lf 121506572230805) (lf 876635) (lf 3244303) (lf 121506572230805)) (node (lf 3154452519) (lf 123709622509769) (lf 116558433779736) (lf 3154452519)) (node (lf 132503030833297) (lf 53332690051105) (lf 2031736) (lf 132503030833297)))) (node (node (node (lf 1122313) (lf 1556664) (lf 136905372803241) (lf 1122313)) (node (lf 46732801122309) (lf 12819325103) (lf 2089087) (lf 46732801122309)) (node (lf 18144022470681) (lf 62128917192781) (lf 3309887) (lf 18144022470681)) (node (lf 486415151055323172) (lf 8255152219) (lf 117659287601196) (lf 486415151055323172))) (node (node (lf 24740957888517) (lf 106115288703129) (lf 7315497005) (lf 24740957888517)) (node (lf 117658348617879) (lf 1613893) (lf 17114603713) (lf 117658348617879)) (node (lf 87046201075363972919820304) (lf 5839151123) (lf 3342673) (lf 87046201075363972919820304)) (node (lf 1450033) (lf 12839366271999406604316) (lf 109964048269376) (lf 1450033))) (node (node (lf 3288473609) (lf 104466222637210) (lf 1974385) (lf 3288473609)) (node (lf 10404368998033204142098) (lf 44535120453701) (lf 3293443) (lf 10404368998033204142098)) (node (lf 8265006124671624773776) (lf 65427317907479) (lf 3211631) (lf 8265006124671624773776)) (node (lf 91882494582086001678942224) (lf 69825364451415) (lf 139652204838996) (lf 91882494582086001678942224))) (node (node (lf 1220629) (lf 35738356244511) (lf 67078128812082) (lf 1220629)) (node (lf 8117414157133615890572) (lf 1679437) (lf 3178773) (lf 8117414157133615890572)) (node (lf 26940786647049) (lf 136903762043033) (lf 1245208) (lf 26940786647049)) (node (lf 132504104607889) (lf 53332488618016) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 22541666230281) (lf 1556630) (lf 136355549880488) (lf 22541666230281)) (node (lf 117110136316053) (lf 17114325151) (lf 572024230805094494) (lf 117110136316053)) (node (lf 53330676293663) (lf 62128917192721) (lf 3227973) (lf 53330676293663)) (node (lf 129754989961356) (lf 4501428942933745877018) (lf 109963242962996) (lf 129754989961356))) (node (node (lf 95118293082253) (lf 136901614280857) (lf 1957999) (lf 95118293082253)) (node (lf 17593863946248) (lf 5704884293) (lf 16175079617) (lf 17593863946248)) (node (lf 123705863954585) (lf 46734814781461) (lf 3178845) (lf 123705863954585)) (node (lf 62125695688745) (lf 123709890928797) (lf 1572928) (lf 62125695688745))) (node (node (lf 5436219409) (lf 106115557187757) (lf 62129789829200) (lf 5436219409)) (node (lf 120409073885339) (lf 40136872591368) (lf 3211529) (lf 120409073885339)) (node (lf 3020234789) (lf 531476438915268630) (lf 3252619) (lf 3020234789)) (node (lf 106114751783081) (lf 12913288357382577635358) (lf 1753174) (lf 106114751783081))) (node (node (lf 29139004465171) (lf 69823216705583) (lf 1040503) (lf 29139004465171)) (node (lf 4228112411) (lf 6241755205) (lf 3244315) (lf 4228112411)) (node (lf 127555698294953) (lf 136903762026697) (lf 116558702215196) (lf 127555698294953)) (node (lf 1482805) (lf 7315431461) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 2483101701) (lf 3557064724) (lf 7248314404) (lf 2483101701)) (node (lf 46731190542357) (lf 12953575611) (lf 16712016057) (lf 46731190542357)) (node (lf 10805829783) (lf 14027432133) (lf 3260711) (lf 10805829783)) (node (lf 1342130966160048171) (lf 136904298930329) (lf 116559507521576) (lf 1342130966160048171))) (node (node (lf 9740205143287027277828) (lf 12953526441) (lf 7449960491) (lf 9740205143287027277828)) (node (lf 47830433718291) (lf 4362584096) (lf 17114587327) (lf 47830433718291)) (node (lf 53328528777233) (lf 123709085524113) (lf 3244363) (lf 53328528777233)) (node (lf 7449485359) (lf 53332555817045) (lf 139650057355316) (lf 7449485359))) (node (node (lf 1433745) (lf 1531963) (lf 7584210991) (lf 1433745)) (node (lf 6789122479188201341064) (lf 14228750533) (lf 136355549806784) (lf 6789122479188201341064)) (node (lf 106113677893777) (lf 50583239688212) (lf 3277151) (lf 106113677893777)) (node (lf 35737416605713) (lf 1826911) (lf 131954818023496) (lf 35737416605713))) (node (node (lf 1543675923) (lf 106115557138605) (lf 16175194321) (lf 1543675923)) (node (lf 144131132739452940) (lf 8560262138234951729288) (lf 3244301) (lf 144131132739452940)) (node (lf 3557138469) (lf 119311441764553) (lf 94568200896536) (lf 3557138469)) (node (lf 132503030833321) (lf 140202699612319) (lf 136355548954736) (lf 132503030833321)))) (node (node (node (lf 4630683653) (lf 12349513876) (lf 7919419430) (lf 4630683653)) (node (lf 29139004465157) (lf 12953575599) (lf 8523833403) (lf 29139004465157)) (node (lf 12819095703) (lf 15906480269) (lf 3309867) (lf 12819095703)) (node (lf 26941055082509) (lf 1794139) (lf 105564659515436) (lf 26941055082509))) (node (node (lf 110512261177481) (lf 16711622825) (lf 7315742765) (lf 110512261177481)) (node (lf 10671562903) (lf 12953575585) (lf 17114800321) (lf 10671562903)) (node (lf 53330676293657) (lf 6107603027) (lf 3178833) (lf 53330676293657)) (node (lf 7449468967) (lf 53332555767837) (lf 123157785346106) (lf 7449468967))) (node (node (lf 2214731789) (lf 549473243359428634) (lf 8523735087) (lf 2214731789)) (node (lf 1269787) (lf 1638599) (lf 3227907) (lf 1269787)) (node (lf 123708011454617) (lf 118761551593620) (lf 3195245) (lf 123708011454617)) (node (lf 62126769446953) (lf 69825498701911) (lf 123159530176596) (lf 62126769446953))) (node (node (lf 1812127763) (lf 864795044787617948) (lf 1007699) (lf 1812127763)) (node (lf 6936696433977169445004) (lf 181426532859980) (lf 3260687) (lf 6936696433977169445004)) (node (lf 161631296618535) (lf 136904298930391) (lf 117657945423896) (lf 161631296618535)) (node (lf 106114751733905) (lf 53332622934096) (lf 139654620758136) (lf 106114751733905)))) (node (node (node (lf 22541129293829) (lf 12752191638) (lf 132506789159081) (lf 22541129293829)) (node (lf 83418980732527781374738436) (lf 12819325087) (lf 69827243663455) (lf 83418980732527781374738436)) (node (lf 35736342749213) (lf 62127843418129) (lf 3350935) (lf 35736342749213)) (node (lf 486415151055273996) (lf 6376087635) (lf 123156845821996) (lf 486415151055273996))) (node (node (lf 42334217805837) (lf 136902151184565) (lf 13429734148749316948012) (lf 42334217805837)) (node (lf 1253401) (lf 5167980613) (lf 16712081633) (lf 1253401)) (node (lf 88521357631641) (lf 6107586579) (lf 3227987) (lf 88521357631641)) (node (lf 26941189365801) (lf 12839352759550854397980) (lf 117660629778496) (lf 26941189365801))) (node (node (lf 5435957257) (lf 104466222637210) (lf 62129856946257) (lf 5435957257)) (node (lf 10404369013426501148690) (lf 40136939708425) (lf 3326211) (lf 10404369013426501148690)) (node (lf 8265006124671490523280) (lf 531476438915366982) (lf 3244399) (lf 8265006124671490523280)) (node (lf 97318524526761) (lf 52232909938719) (lf 123159664394326) (lf 97318524526761))) (node (node (lf 15944596496403) (lf 69823350956091) (lf 8523817079) (lf 15944596496403)) (node (lf 2214846487) (lf 5436448837) (lf 3211543) (lf 2214846487)) (node (lf 26391030841380) (lf 123709622493385) (lf 139648178307096) (lf 26391030841380)) (node (lf 3959857203) (lf 15101321437) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 40133852274697) (lf 12953526453) (lf 131957033337000) (lf 40133852274697)) (node (lf 117110136348821) (lf 9371810785588751483038) (lf 572024230805094462) (lf 117110136348821)) (node (lf 18143888220177) (lf 12396644407632368042000) (lf 3211591) (lf 18143888220177)) (node (lf 1062952877965025420) (lf 14967087323) (lf 116560312827956) (lf 1062952877965025420))) (node (node (lf 112711552966797) (lf 106115288604825) (lf 7584211051) (lf 112711552966797)) (node (lf 17593863929864) (lf 5704818693) (lf 139654621692128) (lf 17593863929864)) (node (lf 123708011454623) (lf 51132995510293) (lf 3195229) (lf 123708011454623)) (node (lf 62126769446959) (lf 123709890863261) (lf 139650862661696) (lf 62126769446959))) (node (node (lf 2951695242168969035784) (lf 106115557187741) (lf 62129789829168) (lf 2951695242168969035784)) (node (lf 119857371906203) (lf 43985364631560) (lf 3227913) (lf 119857371906203)) (node (lf 29139809902597) (lf 122060287959238) (lf 3187075) (lf 29139809902597)) (node (lf 132503030849705) (lf 123710025195735) (lf 139652339056726) (lf 132503030849705))) (node (node (lf 46731190509587) (lf 69823216705567) (lf 8523800663) (lf 46731190509587)) (node (lf 6375596059) (lf 7315497029) (lf 3277083) (lf 6375596059)) (node (lf 127555698237576) (lf 119311307448473) (lf 117658213859356) (lf 127555698237576)) (node (lf 3557179428) (lf 884804) (lf 3557179428) (lf 3557179428))))))
set_option maxRecDepth 524288 in
private def p2292840 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1cce24787210df602e2398c1cd02560aaa397c119020602e2396c32f07220d0a395c277091e04bc3748669055606ec26684fb015a1c5e0fd87168e530f3c056471b8e361c9e03d808b02111c6e37f871a8e4b0cb4198872382ae02b237dc48f02061bea390c0f901f6128209ac50102691c7e24783d30df50cf619e84748e3b123c13e8449093d1c6e38d847303f60d1415f81088e371c64389c7010e26101238cc16302121c5e19884748e2b1c042038713857a1492371c6e30b191c4613b84a08e1705ac20246e38aea16c42f686e30bd212e42de84ab096e17c42f1870784ee180a371c5b10e0e15d438585f1095e12b42f186e30b791c3e2cc870d8b7a099c36a470b844a1c2610a82710db51c1e2ba85d30b4a0234382c6010b611c0e222847d09391c0621684008dff0cbc1d383428dfb1104216845e8df709fc25046f984ee19ba37bc0850c011bd6051821c8de710ac35746f182c2081a1f4c3e906c5154e2a980b88ddf094410146ed84f209ec26a46eb8642132c29746e9891e09dc2114581825e04842c046e7825e0aaa372c21704e20aaa371c12f0cc50fa605983e906bd1b8604386df875e0d0a36ec22509111b6e24786c88db311f4222848f04ee127a36bc12f05591b56112820a8da70ad420246d1874e0eb429646cf84ee0a92366c2770d97073c152442388fe108a364c47d088a127a363c1610d8b0ae420246c3810e160a360c3cb07a61882352c01d0ac304b405f450f86620d0a001c0030a1e061a2afc1cf055515760e082a48aa71a941f8454f82ba10022a4c15d0cc914fe0e484628a7705740bc453983ca075c0244537843208540578295009200ac0f2817a8a570a1c12e822905661aa4343432987f60c942604065805a0ca4032425183f213420f4c29904a5076612e81d903d2094228bc3cb079e134c276847484a30a24128804889c3145c27043398a920ce2177c54905dd010e2a480428007152400144ef8aba13ba282c55d0a0913e62ae84f88a4b158429241098ac2042228dc5610a9d13f62b0853e89eb158428d44e58ac21392274c55f09d113c62af8552867314ec19c44ef8a6e0ce2276c53906710bbe29582ee808713c402144e989d2010a26ac4ed0085000e26a8002899f0a6425443a181da0e82266c4ef0085055e001815709ed0a0627a828083db02343004109899a000a031c0630211076e0f681db0091035606a8003099e13f235fc0b3042d1af611482168d7708b410a46b98062033235bc08d04011ad6046868a8c7b099431e43d587b20f5431046b3867a0d02280c04309d2157c2804559888a103227ac4f5008513be2ac84ee8d6316bc2d983cf0b591abe0b08400867b0cf4202421b8146086a147c291051e0122316c1ef0c590a7614d829d00911ab601580648d57059c20043c5865a0d6a1e1c3c505e20f0a354c0af042d1a9e23682008d4b028c1e3836087930ccc1e483568993157c26480028a3b157428e44df8aba137a351c2cb05b51a8604986898d120802296c52d05dd1a7e244869d8826131234dc225042d1a661b3834c8d2f0c6c16f46958442083a349c075017d1a4604680be8d1f11bc1a1468d85720ffa345c2030d1311cc1a1425181b20942343c1e903b20122275c4eb00851a160e486768d070b2c205468183820ab233fc09d041919f601f819c8cf70c8433cc0430a5e157c274467782520ab233ac32d068519ce119820a8ce3021c32c45278a4e0bba337c121054d19b601181788cd702c41b14669825e02e2333c3af0cbd199621984008cc7073c1564661857218a232fc2b9068d19760e482ac8cb709c410a46598246195e01180be8cab02c4329c22d042d194601f80f48a5302341a2415b82b605e2269c2ef09a614a2327c0230175193605180b88c9707dc3074615827a1852324c0b10431148e046820687430e8406f451384b6082a142c043050a13d627785590a25025e00180970992157c27a41f582260a9a0efc1df009107860fa81e10091132e265852305dd055e2b084cc82a70c74231404582a601140ab464788420ffa322c32d06b1190e16e805705b5129604684a3840211cc1a24469894a11a42514641891e092a31fc46d08e212822d1c1610b4518f6145804901b20a5c12a463b888a1172292c52505dd0a2e14a825282230364088420583ee0812144c2890515108e1e784a0832f0a5410941898326065c21181888c7309c410b45f7883217da31bc417030118d614382168c670a6410b41e783ce060a318c293042d18be1be848885170a2c024410983660424024462d83ba0122315c23907120c1e20c848885cf0e2424442c785d20b9c18382c68c530cb41a24627875e0d1a285c5610a151896133820a8c470c9417445078ab2141a184c3090589188602182ef09d61584292461f842a086408780b48c3b0ef41a6461b875e04a41f84619879e0fc230bc121055918560a680488c27027c108461184c60842279c52109b3010c26c84f28c1f05640ff460d82ce07fa305c2b50689182603a820c8c0f07dc302c16103fd180e09782a68c0307dc10045ff82520a9a2fec003008613342b084ea89a3000c267c4d1099d17ee0fb81fe8bf301d4108451180060bbc267855d0a4d135e00184d909ad075602181d509d2157c28845f7847612222fac31507620fd22f9c1c90549) (q (ReplayFast.packedGroup 6 0x123424e47258866117a38dc3cf07dd1c6604282068e2b021c333471382ce081a37dc093040d1b8e1d7831902520fd2361c2210c3d18c609180b886130c241a6458f823a0a9a2a9c3e50b1d147e1b4835e894b08ec37141f38a3e0b320efc1f303bd121e361858d0832172415c86310bd2154c24384bb095a16f42f886170392166437c85b10dc612942d246e384c2082a361c6310bd2154c25d83db0b7919460af85fc81d703a407580fd007613942754631896e154a305c161080913ce206840b02da13ca2a9c5e3090a048c1d780870dc20cb42a985dc89e713cc16645f9858a0d222afc019010602fa2a8c42f0a9d151e11182188a2b0ccc19a85108a1b149c1eb84d4814f02a405385fc89eb0b0427a84dc889b11fc1e7849c8883089410743e584da1b521edc1cf0c2d0e762778474871f06ec13c82a482c70afc0b1840486db02b405e433f85de1542194c1cd062f04ac156430f80ea182a181c0cf0b190a0e13b82a6838710fc205419b83a60ab20adc01902b5064e09584d4830f065408dc193060600e208ac01902c605e2067c6e30aea174c2d880cf0236045439b85bc822b07b42d282690b06021c08a81c30172157c2f8411b83da169408d85e9030e16f425e82690bc6160c09180870dc202e405f80190e49061e08d85e903da16940c381c10b3209b436185e90e9e110418b839c830f0ab4152812f04ee04d62f184b10be1046e0f685a5023616f41338282823707b42d281cf0c2e160c1368282819f1b8c2e985b1026a17a4067811b0b7a12f425985e30be211dc38f411b8aea033c08d804109060a8413a8119030e157423c819b0be2130c24786fb094202f41e383d9004617742e4836d0651066e2f484b10bc616640da808b00f61344299830f07fe10ac0cd430f857a0ae419f8750823701042f481c30be212c425985e30b7a046c39780a50cae02fc1f883f300320be43a541c388ee1cca0c3c27502320aaa067c575061e15d41ed83e500ea021c03d808b0b0603c406781b50bd2145422685bd096617c4247838f093e13440d3850d09aa070c1278427030d14562f484770be212cc2de844d839a06ec2fe43e58bd20f94220c5e3097a12c42de85f10e9e06ec23b848f0df209dc21dc73109410f960da85e90dfe1a9418b839d0b7a12cc2f8848f08760e3c3aa439d8d4a04bc33481bb0e56195c1ce80be87b715d42fc85e907ca178c25e84b10b7a17c430b874f08ee123c13b84a1093e1cb439881af089a1cfc0bb875907b611cc38c854487cb1a9418b83e50ece16f221dc48f09b21354275844102c610ea220c48f080a0af42968401085e10842cc849f03d60e3a21dc7450e310f96352812f0e5619a41558657017e09cc1cec0190e8d0c5e37f85e908d611dc23d87410be2145425985bc826b15d42e985b1026a0c3e0f685a4826b04d4141c5490b3104d637185750ba60c3c2de85b1026a06d40de81d10506178c25a85f108ee123c1f284cd09aa13ac2a3838f062e11021c7c2710e910c5e03d808b09a10a0e0e881bd0b7a115424183eb097e125418b84d909aa13ac1c782f50ca214b4389849102c61c6c268846d00f60a0a1c7c45508760e3a18bc11b0abe0c5c05c438f836a066a09ac5bd0b620e3c31885e3096a17c423b83e5091e04d438a808707391c5623b871d091e160c01f80f500ea1cec39884450939194619786ff0dc201d43288582871f16f4179838f0c62178c25a85f108ee04d41f2c733062f01d43a941358dfa1c5437e84770e3a058c2218463062e04d404383e4862f1cec18b807b0a210f9626a83e500f61342318c45509060fac31884be814b01ec05280b88e93087c1594631843e0a4c10a455f8146087c3184443886210b41fe852d09ae0cc403d8344861f1b8c2ba85b10ba6073c30b85830906115415084c707d6157c1878443071e19f4179474583f6134233cc679063d110e0e784430e021c56336817702f2007438a84310a4a14c4275831f0e891c5622f8715035e13aa221c1cf02c6084403a874f07ca10c421683fd09960d1c29e83b487cb117c231874d0e92143c221430f8dc6120c22a84c1098e10ac22f843d08760bc418780f301c20f9408684a88ed705842914769838605e208fc01d023e02fa3a1c47b0c891106250849f0e5a0f6c220832d0e8504d626c853509d6123c231845f0e9a0c7c22086570a4a0e7409a4767843e082a3b2c11b0ec7040405c475f83f2057c3af476184e208723afc4d10dd91d3e00e874e8ebb038c050475b83ee09323acc72d06861cf63a0873c8887042426884eb0886149a3abc2770ab91d560d3849e8ea7087c106475186420fd23a7c12b017d157e13a81190abd1d3617c82f7068d1d261da8543099a110c2694515825e195c3a484e9099a14bc2a3832107ba0fca141c04309d614541418701085a0424125824d084e01bc22f817501751d2e19084d10a651d260dd827305551d1e09784e9099a1354297854709f61d1c196833101591d1e37f874106420fcc1ee80a709a11d160d784608e8714943a0c34305fa0d1239fc32d0c520d0c17e873d89a6150c1da47318e5a13a4266853d0a8e0f6c196862906860bf41da472b84ee1cc4399872a8e77007405f805b00b21114230473980220424281439d865e034c1d5872d07391cde08c8275054d1cd60dd82730549) (ReplayFast.packedGroup 6 0x1fe6165815f06ad15ee165857a8d671684359857e8e93049c3a447f78fe21fb427d84f908fe1fc423482a7089e04c426647b38bba19142e947a9854e04a42c1474980fa14043a487b909a9049e09387a88e9301f4238846f04021ecc1ac84f70e91057e2398335040207fc0af80968feb1fcc15682a7039a1bb23f9c117024a1352280c5010f7501f60fc807c8fe309ec2c747ed8e9202ac03882008e7f0f3c39f4593807e164a3f4c1f901551ef635085828f771eec0ff46b3825205843de435586aa177232fc2b90d66197a3efc11d07e117be19680930dbd176e04986f082170a0c152860101020254085458b807e16621cfc1290d010d5637485b083d3052c0f485a6829711e40a542af80d2042a0a5c355055e15cc1cf85db08fa17bc14980b10d7904ee0a5813b00910abe1cf8355095e08ac3f486a706ea02c41b182cf0d7a0abc147802d019511b60a08048873f0d541cf857308da08b432485da88db0e7c236429d853a1aea1cfc58b0fbe1fb4058837504620e7a085c11d0215168e01680488b17162c2d1847d0bdd1f9e1c387e68b471a9c2d183750fcf02c41b187cd0edb106416745a386aa1fa22c5c76d08db162c0fe846d0b4607fa3b6c76d07d611f43eb476d86aa1f9c26287e90d4e0dd405883630eda0b3a3f7c5d30d8e17223f6c3550ae91fae21983fe8d4f11f435347e988fa15da3f3c355046215d22edc4790902176a1aac47906aa17b23f2c32107dd1f8e25885e88fb7040405e47d980ea02e23bfc271054d0d563ed847d0fb20d543bf84810bba129e3b782cf0a3e129c10a47d5834a1de23bfc76f0fae0fac17886a78902177a1aac6a708fa1f5c3ea84af095616f42c685c90bd204bc011877f078e0d542ee87db06d21f441b0435580460d5405e46a788fa1a9c3ebc5f1095b12b42f146a78d4e1f642e9862f0faa12bc2de87d70b191f8609780bc8fbf12042ee47dd8a960f723ecc22f0fb11f6e23686b70ba51f663ea84af0b7a16343ea84ad0bc61f5425587d7825e198c2f447d588fa17c2334c08d0cd112ee2de82b18976178a157c2b1055e085a353c08d0d4d1f4e05186348f2305843c8436f8bda178c1b785dc8fa3028c05e42f987e20be41f947cf857214a23e6c22f09111f2e16585368f9304bc32e47c78d6e148c239834500221de418bc1d3062d1f16098819a8f870b5c05d47c180620c223dfc2bd07fd19fe11a867e8c8b0f3c32247bb8f76081a3d8c46f0e051dfe097874a8e770cb41e786e785960d5a33ec0a306b91656111820e8b23088c106450f80ba188223fc6ed038e1cea21cc13109b10f061e784230efe0fc20cac1c102b206521a4c23704150c2e3d886ab0b2a17e42c842c3821e0fa402441e988fe16820ecc22b0f5d06760408108807f143c0ec803f087217a201fc03f04ca06720ecc1d904ca07a20ecc265007e06640da81d882af025404081570e910766132803f033a10ac2f8844508bd03b60ec837901d907660ec838101d907661328253069219f408681db03b206d413882c304ca07a41e082a506150b0e1b482c28cfb099412c43c18bae15bc37385b6869300fc1328198807f143c01f430b8b7616d42fc85be807f00fc17942c38a1e03b416182f281db0994184830b069203b412c430b84ca0b14185867c85870b0c1e083488d2f008434b47bd855a0a9c10381ff039a1bb43ddc08f04a1143e13280dd81ba096203dc07b0a1d1ee625081b10939156e021855a815b133427d80ac8f4702643d1462f882618ba280c15f09a104ce2808132887310e417947b7803a1e0a214c47f0851189611986248a6f120420540cf82e2033a290c22d0a6d0b3615282ad04e604c426a41c3865e0cc426b85210a5a0b340e147b5839e05da3d9c201011e0422385c2bb0e151ec62ce85f90b411afe14786bf00911ebe143821487d30a5410a42f186d20b3c28f82f107d11eb61e383ee8f570c6c09883f48f530c6c1f94429879e108c2378356821f08640878214869f028c1e24185830a10a2184c309069d1e9e23e8279089e127a3d2c075041d0f961f285928f47098c1064711891e1c423d0c3cf088a1d1a25cc5bd097217a23cfc3d309411e7623e85588bfb00c40c1410b82620a8c12581a10bf902d608580b48f370b2c23f840a8c2709b4309479982c207e403c820283df0ea41e583f083bb08fc0f781dd051e1aa4024479781620dac1b146ab88661aaa28cc4c90a320b02350c3af0d411e5602a82848f2708b405780ca8f231b4c1a4478f834a0fd41f8805d020a13520d1c1a7034610323c6c2b909451e2e0b58251021201f603e82008f13015402b84628747015c02983f281b7036c1d1478786d212223c2c2cb06b91e0e09680bc8f0301dc268461d813e1872173c419048a0b9a3bfc27102260aca3bec1cd0e751dee10381ff011209423bcc4eb09aa0424128807904011dde0b081768eeb09e43b9c27b0c411dc61658481081d1dbe20c862e860f0dc41834447888e11823a4c06701551a0e23e87488bf311fc2228682873f0d84253821685e30bc41cf85f88edb104c2444425884a11d23aac3cf07a20a123a9c09d041d1d4613387668e970c641f94749888a102a3a3c21504e211a23a2c4e909c600e2396c48b0e591cfe19683568e7704c41564733888a1b24234848b0d811cb624686208e57))) (q (ReplayFast.packedGroup 6 0x1a84020819d0ac5010609786910d6e148c33482ad02ea01020cec0c1055e15ac0ce816708fd067606082af0ad607fc10381f9012a13440ce847f807e159a0cec47f0339151e12881fe808311cc0fc87cf0a520afc08484dd09ee00a40208729074514fe24683cb09410d5617e8354818f0ab418580c68a730a9c02c81a70e4204ca287c11708b511b6049813282ab05543c3445b89d613543c587ba887310cc18c853e88370f4c3ef419d8fe20a9415381b9038e13ac0ce83ad07da1cb4250419d8d1202540ce40df84a6037c12c410d85f60cfa06fc10d01bd0cfe19f8436880f047421c43558602101a184c05b0265042e02c810a84331dbc184417f83fe081c202840103f2003c0bf412783fe081c385809783f2025a076c2cb0789030606085f081871cd432840c1818603b409381f50182055436e41f5845a1d4a060c0c10b7203b411680c303ea00c42da82cf0b5a14e20fac0c301da08b406085b90ec20b442db83cf0b4e16d420d87a10b75030607681f5024e08b410c80c1041d07d609380ed045a1d4c0fa42c380ea19820fac355018603b411681270ec20b4420d81f50bc2111436c85af02f60b0c0da81e508be10cc2cb41f583ea08b422d87a10ba1116e1e7822d0f42179c20a87428837105c16341f585a20b4c11685cd03ea083c2bf807502520ebc1638347082e0d0c1fa82f7057e070c2ec4355859e030c076822d0cd60d542e785c50bae0b2c1e28415814608621aac0c301da08b4167866b024e10541aa85ad0f42171a20ac22d0a8e02bc3c24355845a17342e181f50afe1e9433341f5845a02641074155882a1312093c1270bc505063d88358824f16f407680c30b7e05041aa85dd079e05540188127014607d20aac5dd079e16943d4827904f608b420d80a3015e143c1ac82d308e611bc100844d00ea03340898155055a0fcc17c804b08b619ea20dc22d08350d5623685b30b3d05062df80ed045a030c2e58749014602bc0a0802b006201241f485a082831d24057809b045a03340a0804907d20d522e5c74901461eca2dfc76101d916ce3de85d28b5b0b2c1e783568b4f0b2c1ab459d857215ee0b3840481db178c26180c301da1b74262845508260b3c335857b0b370274184457b8972166c2ee83cf0af6186c2e9459b84621e8c1aa457b8afa15ec39f40ed81da16f21abc67d06ad14e633585b681db130c1188539098a18bc2c682cf0f2e0d5411880ed0b06161609485798cb60a9a076c0ed0462196c2ae85988a73163406184c304621224261869d0186130c29c87ef0d4514e611884890cd61a7416745018db216c2242c10106b1106e10b82710f510986130859887171e8c2c1430b80fa140216ec3a503671b4c1a5419780ea1bc20bfc2ff0a31042e02e83f2818f073426a40c58bf616c2061c10b03661d842ef80c30712172c16583810baa0d3c3a440c38366042c3b085df0bca08b406185a70b5a0dfc2ea832d018a01d404c86df0b09031608581b3018618e42d340c3836616fc2f2810b0ec2177c11680c30baa0dfc2e580c5018e026c0cb40c58baa0dfc11680af018a05ec0bf81df0835031e11680c7032f1614094830a818f0b2c2ea80b701c6031c0cb80150b660b742fd86010022025c0ebc33500ce0d6a061c1b302161d84116833b0716030c0eb429f8a7205ea0ebc5bf0062031c057822d042a09c40eb859b0be60a942f581b50c6d075e116852102f6075c14f40c7845a031c089830b8efe084a0d9c4c30366042c116821906ea175c1c485c505960e041a785ce8367130c08581b3045a1104061c0c3043106ce2bc80c5015e130c1c08389021608b40d9830b0b8217e42e884150b390c2e051864483670314057838906ea08b42428215030206cc0ef804903ca0c2c2ec478583be05ea3b9c1090d63140c0b746538f4616c231cc22d041d16b63a9838a86af0d5c2378639094115e63a4810a83eb17742d4835c824f0d540cb8579024e07d403a820108e60d5c2d4c2cb0b91065e116809b0fda065c3298297009116760ef81808a1f049c1ac835d08de0ccc2bd84a1093a1e9c094827b08960ab41f982f90a1d049e2e1857f0252049c3f882a704f216722d0c5a90d620f3c15785a08b531dcc25082770b521e142d6477388de123c1ac85ac855f07dc10081ff001a07dc13b848f049a0a0c15782a48b3b0be42bf872d09b207bc24e844b0a5915e62ce85790b420b2c094879b0896113c21483c9024e0be43b941f5845a18e411687f703ea031a3fbc22d032e00ac024829704251fb60158141018d11b62c186a10b4904de09b846c8ec302c43a4c22d0431042e261810b0882030c2a3473b8446082a359c0b10a8d1a8e2d0859d0e76167a34bc32d0dcd18f618c82b90d45042e2de810b0bc51046025863c82bf0a9415381cd0265042e08585a50be216343de85d306fe0dac05b86b30fe20f3c2c187490b91042e2d2858d01c602dc08587610fee177c2ea815f06fe172c165835706b61a5c1e887ed09f613340dd816d054a06c420847f782161d842e9837f01c602dc2ee85c9079e1fe23b0c5f1067602dc2ee83550f660f3c3fb858a82170dac2e985f10ec200fc2d8848f04ee07dc0854761816216643b0855c8fff123c0fb84748ffb01f428087f5871e1fd23fdc1c10aba0564340838f04f605e4029c0530265) (q (ReplayFast.packedGroup 6 0x16343b6851f088a0f1c3a342058b4a08142c68035016e1b0a107c2c5069508162d282050bc6172401a812f0efe00d409780230fa21a6a102c5a5044a05c40f48379083d07a623e820e83bf12dc2f481c30ba506061168297052a077c024802b0301065e1c280310caa13ea088c0af022100d601a85ec824b0b2c0a582c306ad00d609285750b4a00d40a584950542030425b85c70fce17242ee85f90bd100d609285750b4a052c24a82a1018207a411884b7083e16342f486cd0b62065c01a415f82be0812107c01b0ba507a61ba838703d203020afc075036504960928225044615ca092c57508921d4c2e9404d8cb61572013c44908ee03ec2088575004e049423b858d0d660b442ee804d0b920b2c161404d870a105c02641258b1a196c23b86b3041e16ea013c027024a123c3298582824b009c23b841107d60494186815e824b0e2c013c46b091e16c43fa84df004e0492235c4770fea137c0b18027024a16c438b84d0824b098439d402782c605740e086810d8a05e40928026889311f400d85ec816317740588574868b1c9c20a430d84ee16c2184c221042d029623e80a4838711f40e142c781261c12099c2a7054a016409941c388aa0292041c32d0385004e0418012809b00c402641c388d6070a009c2bb002501360fa82c6800b013400242fb89021a5a162c30d0589086e015817a810302040e9c1f90401067622f846105f60c7a052c41107d617a407d80a5011a0674252866f090e12843978448833b09e413d8141811a1f1a052c5a5014a08842f480fb028210441f584450d921b6423485b1054a0a9c0e4812104c218240ce414182e209c42d640fb8bd2029410d85a5028210441f58445093e11a415282a708e203ec0e981bf08da080210dc0a50bd215d40a0801b0542104411c8649088a127c2ee82c3059613020a0c57502e209c413b85b10caa08b42ee85350b4a0c24138849904360502184c445065a09ec13c841107d60d1404a80930612074c376825108e90c2618482ac8a6b08b422284890a0309841054345865a080410381f9081a05bc39c8344894b04ac2b540a5814a12942f44487891612342434449893e12842248730894b163436685b10822110c365448788de15c2221c7fd0b72160c1f587fb0b150c26184846082bf057c250441d8dea02f2170c69304210296170841107d616342f481cf088a058c2ac86fd08c2117c0b682fb083a123429385250886134420a80a50a69107617d86c90e0609ec29a83fd08860cbc1c8834085c3006c20e84110b1a17a42ba85a5039e111411185490db211842d8831104c20b8432485dc85c31a0c164832d0bf217241c282e1056a18241a2436f8242021c05c401b8b8617a428084a50b8a169400d84110d561664046848307d6171c2e4866106de1f3424385808b8f0e0c1da4415823210522e2c01b045e15d42d286ab0b32171401f85830a1f0a9415381d3037e143a2e2c01b08220e1c13887e7076a085c2ee85c9014603b2252c5e90036140425284450912166200dc01b0b8712dc208413381f604ca0c9c1190325006e00d858d0bd2089411885a50aea073c2dc82a48b7f004412845b986521adc3af85228a6b073c3da817902da0074011867882bf0e3c15380fb02bd006e2c685e90036073c36785b10a6a1dac2d24535816e0cec2a4859904c2165c29a401b8b1a006c20885750b4a17a40b086cd0b62065c36285c9006b0fa42df401b8b1a17a40e786cf0a9216c413086d4802700d40b4801b0025141e20b81df02f913ee16885b88913072439243578596122420787a709f6141c0b742c385860d5a244c32d06ae11d41e283d90fd1107e24484b7083d16fe1c286150192033405785a28983125432482d10b920e1401885b9098116ee20882d10b920e1401885b9092f1b242f4420f841e1772161c4970815083e161820e8b73105c31145b78b4e14de165849b0a6d0e6e1cd833101ad16be13085b08b57069c0ea4415825613aa208c5e3092a0a8419d80410b4a104430184950b5d104613b85b10542125406084110b5610542dac2210b19105624a84110b5e105403a80870b6718442c14415825e105405f45af854203042ba45ab84e216ac2d6c5930b1916ae1388575043604bc05e841582ea0ab2208c49505420cec2088495054203042ba84150e0e16c22d0c5990b2f09b41054415892a0a8419d80410b4a03042ba812f0b2e0ebc2c18263041a01d420a80b88b2f125415084c3018215d409783f1079e17742cb865f0b91165e1b8869e8823130c02082250b49022e04584108b27088410a4581807e160a2bfc2fb07e914d605085348afb088410545718e7a1a3a2b5c1d30551001600287448acf070429d4535844a0832020c0410b7913de26c86c10a6a1f92270c1ad0819015e1a383f5017e015c3a682d9064200a4270853488ff0afc128439d84a20e72208c019017d00ce01980e6876b10643e641ed857a0d1a020c0c1008215c42e7808d03da16bc10082070d1211cc3a08529002209441da8581054e0ab405f80550dd90ed62a080e3076a0e4431f81670dda10442cb419d88de122c3ac404181821fc4020856d025e180c15782ad04f216ac0ce847f0afa021405f8055000e1de223fc1670b25067609781ff040e1dec0fc80890dda042402a810b09ee1ca405e40418182) (ReplayFast.packedGroup 6 0x74a034c14b0ffd000e0b5800d0c82093424f842700d2000a0cbc01f0f05060e28e853281ff09fc12680ff0941060600d85d5000a15da0b5c27d049606ac24f40c185fa030203bc077017d05960ae866c82b70a6414385f10283006c2de40eb843e0852074c0f90fb5036e05187d881af156c22840bd8b1a02b62f680b7045e187c03d80ad0bd902ee3c383c70eda147a056c22f094d022e05183c706b901ee00285d2802b05ac268400b87ce036a002c0050be20054090800a808b0eb40f6400b80160a9a00ac00b002a01142d2800b096217a415281bf054e04640a04015802a002c2c1826d0b3201ec2f985e880f712c4022401581ae002c00a80458c06178a00ac6cb0fc5002e00580050be1002e00a808d000a002c2f1812f04020ab40fb81a500761e54348400b802a02343f1820108e614a4291803b028206941fe800a8073028c3a14015808a09c42d2807b002a00e437a836f0e86160c056812f011502b618b858304e202b413984eb0e4e1cc2056c0bb0b61022e33182ad0b6a07242d040158bd211ec241835304e20cec05b87e30bc60e3409782ad01161d0c1e280bd078e0b2400a84a908ca119c17485a88117069409782710146085c2da877d0116029a03dc5a50bda09c434d80a300f617b41128005095617a43eb85970f92166203dc36f0b0501be2c183bf0bc501162d2806f048e09cc13a807b025e0fac138833b054202dc2c9858d055a07042cc804504da02b2022c04507860c0a056c271042201d4326821c80f709c419d80b70bc61f8c05680e90226048415184150b0609b42cc85930b1a0c0c1d2815b00f60422074c6630b5902b613885dd0bc60f84254843d0fc60cec05b80e9022604ac151841509d214bc2c9858d06060e9403d819d015a1c9c32740e98cc6035e2be858c80df16942d8806f04e2094c13082630392185c2c1406f8fc616c4138806f010e16942c180bb84c6094a037c5a50bc609c400285ad025e1d3c3b28285034a0ab201dc0f90ec500e608081050e85002e0d8845e800b006c23b800b054e046409082a500b2001420883eb0b62123c24f81a7068a0602005c30d000b006c23b841107d6070c00282a5054e0164090811900721694005808d037606e42438164807300141538121054a00e42c681c1024d00e600d8477000a0a9c090858304c60464152805908220fac0b885810b3206e40c080750b6a0822002c27b04f20014005c5a5011a148c35b84a30022002c3bc8193055a0154348400b8b7e148a002c2710b2601bc06b82a3025609e413d82470076163420a87270a16139400287410662077a002c0e900720014000800b017618a405640e982ba062206bc6810b1901be1238127007704841b782a7014609c401d83090b1900ee0908087054e09ec13c82ad017e015426684ff00de0dbc340808b007501be1d98741073603a201dc4e909c6133427f80eb00760eac073806f01ad060623b84870875059600d8477093e128439785aa828b02540b28206804f009c2e94125882e079a07dc5c9018b105c2fe40c186020ffa020c68d03221b12013c027003611dc06280c107d6010415285b1091e14e424f4041804e15d406280c1008206042c182a5036a1634116814503fa006c23b80fb024a0a5414b8049065600ac356803d0b32060c20b81e8824b1634116801b08ee03ec32a81970bba04942e441818aba049e2c58582808301042d240278aea030409382c7004d049e00d847701f6009c049878d0b921ff42c68197082e0602013c0270b49031606280c1803611dc24a82a1018210442b640278446009a062c0c5024e15d42e9801b08ee03ec13b82710b4a16c40cb84430b19079e01881e6824f031400d827108ee08142b685c10b3e049c2c3822d0caa16dc2e6412782c21ff40934205818a09dc2ba85b104e217242d284430b1a08b432a81250bb907a62e4859d0b4903162e98041804e088c2ba403587e60be4190401b8bda031401a801b06e20ed200dc0c5006a08bc3b7801a806b07a42f1858d0082169401a81610bf616c409786810b32160438c803483d3163425b85e9008216940e7803502c21b3438c85b10b0600fc2cc838f055a07a420a404180821b520c5c44509110106062818b083201041be87cc8317062c10285e30b1a00d409782830b621a042cc82650586160a102c495018a062c020837d0542131420986dd0b4901060c58495054201040c585a5018a125415084c508261b740628371003712542e986a70035062e0c585c70189062e25b85e9006a062c2c68161039e1b3438c85b10b0609942cc86cb06520e3c13d84eb03d31e640efc15b0211062e0ef85a5031607a42d880350b3209b437c8582831707a406283830542062c30e826e83d3098c2c180350242098425b865d0bd1031606285ec82ab13a429783228083052c02040c5806a07a4178858d018a02dc24a82a1045e055430f40c5818a16c4247827706d1031610282f10b1a03140b3859906ae00fc25b85830a1e17a21abc271045e0852062c03506ae03121b4c4b7092d0d5e25b85e90d56166401f87190b050bc610285c9006a07a40b0802305e2178c09782830e3216c42c1816102f207042c542f1806a058438c8583077a0de43c842c382c21c62102c03503d208142d28369092a089417886dd096e18742f4858307b6)))) (q (q (ReplayFast.packedGroup 6 0x137c02f850d06660c9a038c02103920adc191852f09e214c40dc82cb08f2102c2008155085e017c22883d7091a09ec2504041808207143408771066a0ab2035c33b004e05e2020c06b00820ab2035c02105a61a040e282ad054e071c03585dd00420b4c2e982cf05e20d7c1b1828501461f641a6406b859e09c403881e70ade01ac1af82950b2615dc2b486ed02ce151a038c5890aca1e5c2c3406b8ada0bc42b7405f885e10d42924021804217fc0c481b9004204a423c868103220aec15b843900be06c43f8810501fa0fcc16a840f081601ac200842f0a4a15540fe406b831e05bc3b980e70a0601ac03684250a49017e23c833900be01c20d8c1890372071c26a8505004204a4340816f08f206240e381b909b2152c01081290d0206442078771081a0b5418d83f309360f720c4c677004101c616a840a804311e401081b9036100860c884790042102c20682d70ace1ac423c81910042102c16b856705aa085c15d82b70572062419b8509061e11d408481f900e20d3a19cc34107e90c3e187833900da01cc389834f8fc20dd219bc4790322008420582d70ace05bc206418989fa0624292848b076e0fd41f7811d080e1f72187c39707260fba0c4c399072a0fba027c3cb0e5500860c882bb056e11e421c804f02ba15440e081770a76102401082d9061e0fcc08e82a901ae1d1428587570311013e21c847903220adc10b82bb0572013c176831b023a04c409782a901ae1d1428583cb091a128415182770312059c1ba431b832210e4153805f88f20c6c176834f0a0a0cdc06b849b00bd0cde23c8336869f155c376845086371eac18d834187220fca19bc10500bf017c1f942a9823a04c4275404f887211e40c882b9056e0aa42258217009e13f41db8341023a0cdc1f843418f56112c26c84d50a9614141ee83ef00bf0b540d0404f8a0615141a083dd09d6013c0e3813106360e8c02f434188f204740d082d507e60cde08282a68553149426982a90aaa150c0e38451076e106c310421788f21dc4165840b035e0f240c882b7057210e410b8551066d085e29284d30a5a15542a1840708a20edc10b8428866f1dc40c882bb066e0cd60e3804388f20b2c20581af03421dcc28483350086040e1ad81030dcd0cde23c87710596102c0d783c903220aec15b82b908720aa43b98335084a01c41ad42a98a4a134c29685550a86101c22883b705521eac3ba419188f210141ff815d02ce05a40c8842f086a0d3c094812f06ee1494084833706820dd416583c886830e9c1a043758b1a079c1ba43778262047423c84eb036306c415243758ada15a42b1809f0d2906c60d884e0869f0ffc202819105590cb60d6816e861f103c20581af0d82114406b8555079a14920e5c435085e0ae404841538396054a160c48f08990536126859a801f0b040078009017d014604e823900a1011e19682e9008e00b40a6830f01990abe1578450858f111434183ff05aa1172157c1b1034e0a920d0c40b081e06bc0b740d5833a1dca006c73703ee080403c80890cde003424982a7054a04ac3bc80d503410a0e117834c829b01242d1814d058e032c164834e849f0b0c18640ed81da17220d0c1a104930924238824e83cf1d842ee413383ee09dc24781e7055e12840b5813281cb0a0c1ba80e50c010dd624782770eb50dc614886a886df17e42ee4369856217b20eec22d03ba05ec015828f0d750d9e2478277001904f60a6813d00910d1e0a884d1059a0cbe0e381b909a90bee17486b880b7016c1f8405180620dfc066404f809e01441f9405b80b60fba125c1bf088d066e178834c82f30b2c15c82fb078a1dc4205868d0c860b6c08181af0c8e115c06b409186820d1c19783310122144200bc1d1002e05e20c9c0150326066c26a400d83ee092c15282a70bf618040ce81a10326003426843658dd60fd213ac3cf065507160b482bb0809034e06880d30a21060e219815d038a05e420184630f12002416c818282a309d42c7413f827e05440244359876e132c29e435785821474293434589ea00a2171c28f0d790b1e16382e2844316f404c810f800a15d2017c221042a043c147862d005e05ea195c47d0b4d05ae247816a81ff123c07f432789021b9a192c37d0bed0c861f584be863f0fac261431787d6131a186c3fb0bc505360a685e282a305442f1413d827a178a09fc13f0bc50c261ef85e286070ee42f142fd87f2178a0a7c14f0bc50bc61b285e285d30e142f142c7864e178a161c3250bc50a5e1f185e2852b0f842f1428587ee178a13fc4b10bc509f61de85e284df12f42f1424d86f6178a123c4b50bc505260a485e2845f0ddc2f142258b62181c2c64007833a052c0f486f7010a048c10080bf040e11c400382250e460f3c21183a30f720a02112c03b0f3d086e2c585b0842f126c1f84205843e099c106418385ee0b040c1831e83fb06c4228411784ea045c15340df815e012201fc03f01bd07b61e9872107e107a6042863083cf11dc00d41df88ce12a2029c0530559000e247800283a70d9c1b0409583ee1b2c04081ff04ea030a008c0950946004410341c382960e72061c77d01850406103812f017202fc15382ad0202015400387d4835704141ac4027800a009a07cc22d04360a72029c2a502ee05e407c81ad00a504b6096801d07ea01740bc419d80f2) (q (ReplayFast.packedGroup 6 0x17a40acc41702f900ee0fa857502ae16c413b803b0db60a9c30183c70bd2044c11780c9049d055e04f85b280a3044c09080510ae9051e3a98026806f10d41d88037056e0c12057c3af031d018e1bf803103fa05ec057879300c6084a0a2c2f104ba0d820a1c37305a104e6064834c81df03bc2c140f381e6160a078c0f10b0504de0df8582825704e42c1403d807a160a08dc1470b0504660a185828223097c2c1410b84d2160a04cc0990b05036606c85828203125419040ed892a0c7a06ec4a90be1035e12385f081870a6c2f840bf851a17c2055c2930be1029614c85f0812b07b406b406b890201aa044c4770939001e0058006804b071c012405d89220612015c22d0055012e0d8867e801300241a2403b84ce006a01cc22906e100a605085ec804f009c2e9400b80161c4c03a80290076160c00285d304fa059c01c85dd05e206ca01cc00b0e260224306825100720a941538119065d00e6005871301121aac2f480290c1a0944239814b00720ab409586ed026900e60e381b9065e029c0d5402980161c4c044812f033a0a9c15681c1038e059c01d8039099203a408284db00520fcc16c857a801b02cc14b83608017025401d8583000a174c006805d0776002c02585b103920372025c101011204bc15682a7034a09c40ce81510bf6064c3bc85e90096042c02483c708a612a202ec101011204bc15682a7034a0674002805502a217ec00a87790a821e3c02e8339076e0bd4179400d8076160c10d81f7012a080403c87370bf60034139819304fe17a204ac5f106ce00ec02ac21b0b0500ee09082ad0242021433781a5017e00ec02a845a81031bfc101840508fe149a01cc1ff04a20424273832f055a0a9409882a90352061a008c0110ba6169435080050aea02540a28027010217c41a385b100721634307855d0d0207040ac877d04a2047427384d50352046c0ca4095812a174c2d280ab0b620294300815101d902ae2e986a1024d02962d885fb02a2020406140958ba600442d286a10b0617a405285f1022202ac2c68095043502ae2e985a5002217a405285f1022200142ba86a10b06162c2d8818902a2020427c80ab0e86079a088c0050aea051404083470b6205dc2c68039845a079c01c86328023169424182a1062e00442d885d30d42160c2c580110ba6009c2d885f1000a15d41e386a10b060a6426781df087a114c2328137022200842bd81030b920ad416481ae8023055c2e98011010213440c441578ba61804008808102a217ec2f480c3068e03b62c680050aea052c11681e702ae0494076426788ee1c42131c2630b05025e103809703fd09960ba82e084bb0a542f840f581ea160a0c2c42f0309090e184830c80df01bc2c1423d8776160a03dc07b0b7907ee0fd801309a1038e217840080df038c0374237815a17a204fc09f0b05088625985f083a312bc0e841e58d5616920ecc36f0b9107462f88483003612e422285f10906006c2de85f10486192415885dd03b20b042d841cb8bba0c1c2e4418183ba163205ec0bd0a3d026e04d858281bf072c2c1404785d200c43c98046819309f42c1402b827a0334064802b01bd05de0e081590d960ab4040814502ee06b408482a8827707ac051828b027505ce03a809f0cae04842c141498292160a0b4c6070b61053e20083ff02d2146207ec14f03d5011e023804881f311e4222879d01fa013c0b684610c7607440b9842d08621ccc0748620815b12ac241845504ba12e203dc07b0ae901b603684ec80ff0cc403f8342814302b42e980ad014208f411b82210881028622080ad090603e4050818103ca082e0d8820a814303e422080ad095e099405082210ad9028622080ad000a0f940504265888202b40f2c553014103e6241826504ce16f400d85f1053a079407c42658882026405682650ba6160c2c681910b7a09ac25585e902520ebc03a8675039e02dc05886e484d7120c12e4071857e01c2056c0ad0e1d099e0d88348815b120c00d80ad0be109962568264841b06c4106422184420282132c4830976097600d85f0824b04942cc42178c4a1662102c2050b3100fe01f859883fb0a7c2cc4199833216620fcc6870b3107ce290859883d714ac2cc41db83b6166201ec03d0b31078e0f18598833f067c2cc41e583ca16620e5c26b0b3107261328598837f09b42cc41b184ce16620d7c5a305c9007600e876883231d442cc418f8572072c1ff41898f8a05440bcc2cd037e13520b7c0210267059c0bf40e581ca04ca0aac463034e1172081c479081503f62228319063a0c5402780fd0f3a11a424e816d08de122c396840b0a4a039c0f940fd888a0c6418e83cf07a613ca037c30300dd02b60568598817b1db43c340ad8e1a12ac0568613017a17a41ed8582817b03f42ba40ad8e1a02b405e856501fb08f43a940bd890602f2056c4830e1a02b42ba823b0ea501be03782f281cf0f4424240d78f72016c27540a983d61662051c25d0b31020e02d87b909ed01c615c82bd0105017e37b85b08087071416586430ee20b2c23c840b035e00843f582cb08f2102c1ff82db0c8e10d428a810302a900960e0802502d2010c3b84025880a01c415d82b7037207240e082cb08f2102c20082df085e028c01280a907aa0abc06b855507ae017a054c2cb064e0d7419980a90c41028e21782b709ba) (ReplayFast.packedGroup 6 0x2c0148015005600140238043009a01440fa85d280a31b8c2e440478016001402381470ba60c942f640478016001431585ec80230bac0a182e48017005401580110b4a002c2ba8015000a00ac02180510ba617b4122804680a3005401485a502ce1bea014c005005616f40148575025e00d603382a6805300ac00a80290b7a00d4008c011067605bc2d2404d8f9215d201ac0990b2900a602185bd002a001401580290bda08ec01a807b008f1dbc02340358052001404c86948053079400ac015005616f400585a5000a04bc0b885b50af100562de800502e200ac2ba8015006a17a411681e7005204942e4402980c61f2c15382a5034e04c408e81d4802b00a42f685a5005616f42ba8005048a08dc026876f0b9201440f3831904960b2c094850f002a1f143aa83f280a301442f6401583ee052c3e2820103fe075c00a405181360e041228218809b00142ba81e70ba617b411b802b0c7a0b9c2e44043846e17b201ac45509060c5a00ac151002a05e200dc15d010e101415e83af0ce2048c08f86ff01c60d92007c093075e1a2a002c58d005616f4026839f009a006c2de800b0b4a00ac097855f006a16bc15682a706521cdc39a827109aa13ac28e800502ea01dc0844005825e0014007403580161694015812f000a010c2d885ff022e0ab4194873504e21354132851d001f100401a800f076215fa026c01b0b7a00ac09786810b7a02dc03d800b00a1010e0528252803716342de80430aea055c00d40478872172200dc575067600ac2d2814b02c205fc3858605040e101404b847304a201d415a81290cee17fc0dd878f018e0e94073801b0695010e2c685bd0056010c008807b0446013411185850115010e02185a5005217b4056813e808701ec11285ed0462056c10a402b81ae053402385bd00a600ac00585a50086048405b86c30d2a036c0a240438afa032404f81370272066c1a8822f0bba0ad402185c8805715d42de805300d61694023802b01de08b432d850e80d7011c1268053047202743e0834d05fa0332023c0530b7a174c00287d70aea08b40f385ed08f60354023806b0b91011e09e81e7045a011a045c1370115014e2c681030aea16f4029813507b617a2081c103021e055e04e8594821f16f402980ef039e1694287830b0eee0ab40d687f2820716f42e9810f020616f409a85e9039e0a9413882230429040e2e980530bb61692029c58d0206014c2de81c10aea002c00285d30192169404f8165050617220a6c7d70bd9014e09a81030b7a051c02985d300a301442d2405382c217a40058052828f0cec03d41038b1a04d4081813f82ba19942f441038b1a040c2d2813701320842081c5bd016e058402980ef826a17a2029c1cf00a5030e1138287014603fc1f4813e8057026c126802b01861aea070c0f501de08f407040ff83c6089c15940e581b2095a06ec11b009103560618214810707b404140c582461862045c0990411019e138806680c71634138806300cf15d400585930b49018e23c800d0b1a09c403182cb020610f4116821301160372031c1e70b1900de1898036804b077411385750dee07a43e985b080370dac2ee4003801a16f400d800302fe148c02040038b7a000c0fb80250b61000e2de8201007e15d404282270005016606f803d0512094a001c16701be17240a5820100b2174c03a81e300c203240a480f5056600f4001406182ce037c0f184830202018409582910565018628385c8800709c414480030b61016603a81e309061adc0498575023208fc062810105f501060ee8574807f07742de403b81920bc40a4820f01e9006e0a5870b02e200342de81dd0aea067400d80250b6207dc0b580ff01aa1e7439187790bd2065c1374025844e1eba00dc7710f96113c06a400d804e0cec00685a5001615d401d85b1007e16340f3822d0036009429b832a804b0cec0bf816703e5006e2d2800b0aea006c19d803f0b1a08b40f38477054e0a9402c81a3004a17240bf816700c5009600d80250bf20cac1ec81d4807f002c0b087fd012e1c2c0bf403b8b4a002c072403580461072006c00d0446051a006c0410b9200ec2c680270aea00d4117814d0bd2019c16185dd02ae048437c86810b6216bc145800d0092076c0cc825900c208441d08243007d055e04f80c90d310536117833b0306073c09c81210df20aac2d882710299019e2ba85c90b1a00d4033822f0aea19bc09cc09f02710536130825280cf16342ba827104ee16c40338353029a185c131414d84aa02d410e406784ee16c413881c10b5e094a007c00f080900d6097860304f209ec01a83cf07e60be403386d7039a19ea033c0f9003500d600d80f904f604bc01a874f0f6e073403381150e4500d613d8279003611dc27484f30a5e126c01a4041804e00ec2c680410aea05cc01d858d008215d40118567029a16bc108414d8076163402085750046159c01382770cde014604f8137042101061698041029a009a020c223004e00ec2c6809d0b2219242ee86e90b6216bc1cf82628077009c01d81710b6a0ab415282770b62051c2ba812102ad00ee01d85c90036014413b82a3008216bc2be4051804e07d4013801b00760a9c08985c90aea180c09080c9013e066c1a885dd058a03d401281368077009c0b8803b00a20a9c1568277036a16d42d885010316))) (q (ReplayFast.packedGroup 6 0x123c23b8069072603041db83590a82112c282840d065a127a000c00100320db200bc003001600141e5853f07e209c408980fe802b089c06f82870051004e2ba800b01be000c0028119045207ac00a81d10136004a00ac00f0ba5004e08080a905660a3c148803d01c1003e002833b004e16f40028003067600740078163075e01fc0098123010e03141f880b907a61c8a009c0030676007400785db0b4a002c009400f8016037c002800f08ee000c19d801b003a17a4054801f0aea058c3b585a5043e1ebc2d8848f0e3e1c5c26b8023002a1c8c02286ff0d4a193c00b852c80470014001844d0782112c3684015843e002c00a401f8016006c2f480a901be000c19d801d023208a4159828f007a01942e486c70116169200dc455001e120c00181010009003e002833b004e17b425c80030676006c00585ed014216940b0800f0006007c19d801b001617b405085a50c160afc15e808d02c2008c38086ef0a4d008e001800b0bda02842d2801f011a1bfa00fc00b067617b4001801b014216940b0801f0d8a172200fc0050676009c2de85ed0aea04641158389003e032c01682e2803f000c00287a10161005e22584f28023037c07281f88007000c0028017004e007a001c0350066008c0a48003001600443b5857503d60014001801102c211dc2d8848f03ee0cf41014011806e002c00885a4806f008c00580370292037c143806f0b4a087c159805903f2036407940378006008c0a4801700de033a011c023006b005c2e94023806a00cc011821f0016005c3ae820c804700cc01180350aea00e401b85a4807300d42ba8033001616342d280c300bd00d6019800b0022169401c8035006500e60c08032806f058c35781610f3210c421686b507561442019c0170066001200bc0210016005c01b804b0b4900de00b8003006b002c07e8168805f002c093401786d2002c00b802b83221692012c03d051d005e0118575000605840058025045e005c064812702be16c200bc2d3000600143cc816108ee0a8419d80850bf6080c2388401080a10c428c8017022a06f422c849f093a04141404025800605842ba800b004a032406f8149040e01d407a80f1007600f405a828f043900960018799010a047c2e481610cda193c32b870b037a029c07b872280071634002800d0006007e1b485bc800716f4005801f0006001200ec005004e00742c6800b0b7a007e10b85a4803b163400280030037163400585ed014216940028237004e16f4120801b0ba615d400e85ef0e2a072a00ec00b014216942ba808d000a11142de824101be0094169831908ba0764218842d003e00742d8815b07d203fc08d86be803b052c002871f0e3a007200fc01f0ac1009600580df048200942d8815b00530fa431a80ff020e0372012c5c9000a1114002848f0482113418385dc803b013c310401b8b1a0014013803e8017006c005800508660b1a00dc00b0a921634010801b005e172200dc5a50d56002e2f480050016003413785bc801717a400d8025003a002c2c6815d024600142af81ef0aa2153c20284350a4e0d5c3c0865880170074005801b004a010c01082330246001423b81ef005216c438f80350056172201ac1f104660562014c2330a25007600e80210aea1634005801b005219fc2e94029801608d40ae80430036001423b825b0ba616c404e848f0c9217741e78275011210042e4844b086a0dfc16e8082803b0104010401b8052009400d801c805315d401a8025075e010c0028477001600dc2c680af0052154435985dd079e1c6c041805b091a1baa01bc23503e202bc07d4035800a0cec019c0270b7900760438627057e0072012c0210016042c3b3400b801600140068024806301a4002402b84ea00dc0158005091e149c26981fb08ea05ac277806d0c420344019400b80161692015c44b00b9007609183af010e015a003c0070ae9002e002801d02ce010c23b800b006e01f40ff82070f76038c238808f0a4e04241e583a90129007600e85a4805310d43df401d800a0034014801d004b16f4011c26f0bd100760158167000a1abc21a8551004a15d400e81330cda008c0e281b70c1e1b043bc80e90c7d00ae32580210bd208a408c85b102220a1c159803903c100a6021800500061632012c167080210d42178575011a0202010c005001a16f2004c09f040900160028009015603aa00ac0750419004e2ba8011846a082a004c009000a00442d28169017e028c12940118b1a00442d28005004a00aa008c5a5001200440b081ff03ee0152008c009000a037c2c680ab044e03fc095811b01aa0122004c005004200540088005005608842f48029086615d42c68123001208cc2008319002600dc289874b0672054c22e846302aa16c421f818d01a6188408282488053001400a810b0ce61632010c5490041005600281e50041004600884330a9e00542c64021844217a2008c0110bd100560ee80048023088400240098866048c1ff85f502a600440a7800900ed004603886e0800b00142de400b8d4205fa002c0050056011c00a80210b9100160158029002a1a140158029000a002c0948034801700ac00280150052002c2f48417025200c40fa85d3009a10d42178010809b00c42f4841702520ebc0264011875e0fd40488311056a0042026c3ff056a0fd41888010808f) (q (ReplayFast.packedGroup 4 0x8ac21580090e1216c2007c005000608ac00785d30ede17240ec83190f5a02f2008c00b000206442f685a50086004400986af0b19004e0a580050456003c2e9802f0ede16c4247844503b202ec24e40118002003c002800300860c042168359091a0f2c381400982b60042000c013001e000c005800508ee174c00485a5002a0584000812d01f21abc20282ff002e0bb424683cb086e146c04a40178d5e1e64001800b000a005c0f6833f08961034226816d09e6135438584d0802f11c430240018016003c2e980090b4a00540098017000a000c0b083550f32003c1db83590a82122c27c84010842022422683d307da00040e14017800a000c005800f0ba600242d2801508ee14fc1c98271006216c4379801181be0164008819e802b001400584770b1a089c00a85b1091e005c225865b093d005e2c680030906001400580df044e040400a85b1091e003c2e981e300320f042ee8477002e115400d801d07fe0bdc15b83ef0b920f1c0e980b30a0d007600581e30006037c215810d07ea044c07f8025033d006e00580df000a11dc00180130b1a003c2e980090b4a006400b80150b6207dc24182270202115424784cb05de14942a68509012a10dc28b80790406018403483ff034201cc3e140198016003c2e980090b4a00142c680150b62) (ReplayFast.packedGroup 2 0x2003400240018042000400481dd0016163409d81688003003c0008005000e000a007c5bd0013002c0154001800a00040a08003000a000424180ec8003002c00085ed008606442d28011001e16340b08401001600042f68043000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292840 : (runProg 5 (evenMask 217) (s2292840,get4 s2292840 0) p2292840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h62 h64 h66 h73 h113 h126 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u91 := (R (R (R Z4048 u27 27) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u51 := (R (R (R Z4160 u62 62) u115 115) u126 126)
  have good : Claims4 f s2292840 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R u1 Z5 1)⟩,⟨Z450,(R Z1574 u27 27),(R u57 (R u51 Z3013 51) 57),Z450⟩,⟨(R u7 Z722 7),(R u37 Z1913 37),Z3469,(R u7 Z722 7)⟩,⟨(R Z1021 u83 83),Z2265,Z3973,(R Z1021 u83 83)⟩⟩,⟨⟨Z160,(R u91 Z1422 91),(R u37 Z2703 37),Z160⟩,⟨(R (R Z488 u66 66) u73 73),Z1606,(R (R Z3234 u64 64) u191 191),(R (R Z488 u66 66) u73 73)⟩,⟨Z770,(R Z2034 u39 39),Z3651,Z770⟩,⟨(R u7 Z1132 7),(R u101 Z2311 101),Z4026,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z304 7),Z1438,Z2808,(R u7 Z304 7)⟩,⟨Z574,(R Z1734 u33 33),(R u128 (R Z3312 u126 126) 128),Z574⟩,⟨Z795,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3745,Z795⟩,⟨Z1193,Z2373,Z4105,Z1193⟩⟩,⟨⟨(R u71 Z362 71),Z1531,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u71 Z362 71)⟩,⟨(R (R Z651 u69 69) u73 73),Z1865,Z3359,(R (R Z651 u69 69) u73 73)⟩,⟨(R u50 Z879 50),(R (R Z2219 u105 105) u123 123),Z3868,(R u50 Z879 50)⟩,⟨Z1217,Z2414,Z4149,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1335 u82 82) u89 89),(R u51 Z2613 51),(R u1 Z39 1)⟩,⟨Z454,Z1581,(R (R Z3102 u122 122) u123 123),Z454⟩,⟨(R u71 Z739 71),(R u101 Z1936 101),Z3505,(R u71 Z739 71)⟩,⟨(R (R Z1049 u5 5) u17 17),Z2269,Z3991,(R (R Z1049 u5 5) u17 17)⟩⟩,⟨⟨(R Z164 u3 3),(R u91 Z1426 91),(R (R Z2722 u49 49) u181 181),(R Z164 u3 3)⟩,⟨Z500,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z3263 u123 123) u125 125),Z500⟩,⟨Z774,Z2056,Z3666,Z774⟩,⟨(R u7 Z1143 7),Z2333,Z4053,(R u7 Z1143 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1468 u30 30) u157 157),Z2815,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z595,Z1765,Z3317,Z595⟩,⟨Z800,(R (R Z2164 u105 105) u122 122),Z3756,Z800⟩,⟨Z1197,Z2383,(R (R Z4112 u62 62) u126 126),Z1197⟩⟩,⟨⟨(R u1 Z392 1),Z1538,(R u57 Z2919 57),(R u1 Z392 1)⟩,⟨(R (R Z675 u30 30) u142 142),Z1869,Z3382,(R (R Z675 u30 30) u142 142)⟩,⟨(R u50 Z883 50),Z2252,Z3942,(R u50 Z883 50)⟩,⟨Z1222,(R Z2432 u103 103),(R (R Z4163 u62 62) u126 126),Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R u51 Z2619 51) u52 52) u179 179),(R u1 Z45 1)⟩,⟨Z458,(R u91 Z1585 91),(R u57 Z3123 57),Z458⟩,⟨Z754,Z2011,Z3545,Z754⟩,⟨Z1089,(R u37 Z2278 37),Z4005,Z1089⟩⟩,⟨⟨Z187,(R u91 Z1430 91),(R u50 Z2765 50),Z187⟩,⟨(R u91 Z529 91),(R u128 Z1651 128),(R u128 Z3298 128),(R u91 Z529 91)⟩,⟨Z778,(R u57 Z2074 57),Z3690,Z778⟩,⟨(R u7 Z1149 7),Z2344,(R (R Z4063 u62 62) u126 126),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1494 u85 85) u89 89),(R Z2830 u39 39),(R u7 Z338 7)⟩,⟨Z605,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3322,Z605⟩,⟨Z804,(R (R Z2168 u105 105) u122 122),Z3816,Z804⟩,⟨Z1201,Z2389,Z4136,Z1201⟩⟩,⟨⟨(R u1 Z401 1),Z1553,(R u57 Z2925 57),(R u1 Z401 1)⟩,⟨Z701,(R u101 Z1891 101),Z3388,Z701⟩,⟨Z970,Z2257,Z3953,Z970⟩,⟨Z1226,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4167 u62 62) u126 126),Z1226⟩⟩⟩,⟨⟨⟨Z155,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2693,Z155⟩,⟨Z478,(R u91 Z1592 91),Z3227,Z478⟩,⟨Z764,Z2028,Z3632,Z764⟩,⟨(R (R Z1123 u82 82) u85 85),(R u37 Z2290 37),(R (R Z4015 u62 62) u126 126),(R (R Z1123 u82 82) u85 85)⟩⟩,⟨⟨(R Z269 u5 5),Z1434,Z2795,(R Z269 u5 5)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u50 Z1726 50),(R u128 Z3308 128),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z787,(R Z2086 u33 33),Z3703,Z787⟩,⟨Z1184,Z2359,Z4072,Z1184⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1498 u85 85) u89 89) u125 125),Z2863,(R u7 Z342 7)⟩,⟨Z628,Z1831,Z3328,Z628⟩,⟨Z875,(R (R Z2193 u44 44) u171 171),Z3823,Z875⟩,⟨Z1210,Z2401,Z4143,Z1210⟩⟩,⟨⟨Z443,Z1562,(R u57 (R u51 Z3001 51) 57),Z443⟩,⟨(R u7 Z713 7),(R u37 Z1907 37),Z3425,(R u7 Z713 7)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2261,Z3962,(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1245 57),(R u128 Z2477 128),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z451,(R Z1578 u27 27),Z3052,Z451⟩,⟨(R u7 Z723 7),(R u37 Z1915 37),Z3500,(R u7 Z723 7)⟩,⟨(R Z1022 u82 82),Z2266,(R (R Z3978 u62 62) u126 126),(R Z1022 u82 82)⟩⟩,⟨⟨Z161,(R u91 Z1423 91),(R u37 Z2710 37),Z161⟩,⟨Z493,Z1614,(R (R Z3235 u64 64) u191 191),Z493⟩,⟨Z771,(R Z2035 u39 39),Z3661,Z771⟩,⟨(R u7 Z1135 7),(R (R Z2325 u105 105) u125 125),Z4031,(R u7 Z1135 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1439,Z2810,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z576,Z1749,(R u128 (R Z3313 u126 126) 128),Z576⟩,⟨Z796,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3746,Z796⟩,⟨Z1194,(R Z2378 u126 126),Z4106,Z1194⟩⟩,⟨⟨(R u71 Z368 71),Z1532,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u71 Z368 71)⟩,⟨Z652,Z1866,Z3372,Z652⟩,⟨(R u50 Z880 50),(R (R Z2220 u105 105) u123 123),Z3939,(R u50 Z880 50)⟩,⟨Z1219,Z2415,(R (R Z4151 u62 62) u126 126),Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u179 179),(R u1 Z42 1)⟩,⟨Z455,Z1582,(R u57 Z3116 57),Z455⟩,⟨(R u71 Z742 71),(R u101 Z1937 101),Z3519,(R u71 Z742 71)⟩,⟨Z1076,Z2270,Z3996,Z1076⟩⟩,⟨⟨Z184,(R u91 Z1427 91),Z2753,Z184⟩,⟨(R (R Z514 u3 3) u27 27),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u128 Z3295 128),(R (R Z514 u3 3) u27 27)⟩,⟨Z775,Z2057,Z3668,Z775⟩,⟨(R u7 Z1145 7),Z2336,Z4056,(R u7 Z1145 7)⟩⟩,⟨⟨Z334,(R (R Z1469 u30 30) u157 157),(R u51 Z2817 51),Z334⟩,⟨Z597,(R u51 Z1773 51),Z3318,Z597⟩,⟨Z801,(R Z2165 u105 105),Z3757,Z801⟩,⟨Z1198,Z2385,Z4113,Z1198⟩⟩,⟨⟨(R u1 Z395 1),Z1540,(R u57 Z2921 57),(R u1 Z395 1)⟩,⟨(R (R Z678 u30 30) u142 142),Z1870,Z3384,(R (R Z678 u30 30) u142 142)⟩,⟨(R u50 Z884 50),Z2253,Z3944,(R u50 Z884 50)⟩,⟨Z1223,Z2435,Z4164,Z1223⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2690,(R Z61 u130 130)⟩,⟨Z459,(R u91 Z1586 91),(R u57 Z3124 57),Z459⟩,⟨Z758,Z2022,Z3610,Z758⟩,⟨(R (R Z1097 u30 30) u150 150),(R u37 Z2281 37),Z4008,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨Z261,Z1431,(R u50 Z2766 50),Z261⟩,⟨(R u91 Z538 91),Z1653,(R u128 Z3299 128),(R u91 Z538 91)⟩,⟨Z780,(R u57 Z2076 57),Z3691,Z780⟩,⟨(R u71 Z1163 71),Z2347,Z4064,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2841,(R u7 Z339 7)⟩,⟨Z609,Z1818,Z3324,Z609⟩,⟨Z807,Z2170,Z3818,Z807⟩,⟨Z1202,Z2392,(R (R Z4138 u62 62) u126 126),Z1202⟩⟩,⟨⟨(R u1 Z402 1),Z1555,(R u57 Z2928 57),(R u1 Z402 1)⟩,⟨Z702,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3390,Z702⟩,⟨Z976,Z2258,Z3957,Z976⟩,⟨Z1227,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1227,Z1227⟩⟩⟩,⟨⟨⟨Z156,(R (R u91 (R Z1392 u83 83) 91) u123 123),(R (R Z2694 u114 114) u115 115),Z156⟩,⟨Z479,(R u91 Z1597 91),Z3231,Z479⟩,⟨Z765,Z2029,Z3633,Z765⟩,⟨(R (R Z1124 u82 82) u85 85),(R u37 Z2294 37),Z4016,(R (R Z1124 u82 82) u85 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1435,(R (R (R Z2800 u114 114) u117 117) u126 126),(R Z270 u5 5)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u50 Z1728 50),(R u128 Z3309 128),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z790,Z2117,Z3704,Z790⟩,⟨Z1187,Z2362,Z4075,Z1187⟩⟩,⟨⟨(R u7 Z343 7),Z1527,Z2869,(R u7 Z343 7)⟩,⟨Z629,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3351,Z629⟩,⟨Z876,(R (R Z2194 u44 44) u171 171),Z3824,Z876⟩,⟨Z1212,(R Z2404 u39 39),Z4144,Z1212⟩⟩,⟨⟨Z444,Z1563,(R u57 Z3002 57),Z444⟩,⟨(R u7 Z714 7),(R u37 Z1908 37),Z3427,(R u7 Z714 7)⟩,⟨(R (R Z1017 u82 82) u83 83),Z2262,Z3968,(R (R Z1017 u82 82) u83 83)⟩,⟨(R u57 Z1254 57),Z2483,(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R u1 Z36 1)⟩,⟨Z452,(R Z1579 u27 27),(R u128 Z3095 128),Z452⟩,⟨(R u7 Z725 7),(R Z1931 u166 166),Z3501,(R u7 Z725 7)⟩,⟨Z1032,Z2267,Z3979,Z1032⟩⟩,⟨⟨(R Z162 u3 3),(R u91 Z1424 91),(R u37 Z2714 37),(R Z162 u3 3)⟩,⟨Z494,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z3236 u64 64) u191 191),Z494⟩,⟨Z772,Z2054,Z3663,Z772⟩,⟨(R u7 Z1137 7),Z2329,(R (R Z4032 u62 62) u126 126),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1440,(R u51 Z2811 51),(R u71 Z320 71)⟩,⟨Z581,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u128 (R Z3314 u126 126) 128),Z581⟩,⟨Z797,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3752,Z797⟩,⟨Z1195,(R Z2381 u126 126),Z4107,Z1195⟩⟩,⟨⟨Z386,Z1534,(R u128 Z2890 128),Z386⟩,⟨Z653,Z1867,Z3373,Z653⟩,⟨Z881,Z2250,Z3940,Z881⟩,⟨Z1220,Z2418,Z4152,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1337 u89 89) u122 122),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u179 179),(R u1 Z43 1)⟩,⟨Z456,Z1583,(R u57 Z3117 57),Z456⟩,⟨(R u71 Z745 71),(R u101 Z1938 101),Z3521,(R u71 Z745 71)⟩,⟨Z1077,Z2272,(R (R Z3997 u62 62) u126 126),Z1077⟩⟩,⟨⟨Z185,(R u91 Z1428 91),(R u50 Z2754 50),Z185⟩,⟨(R (R Z519 u3 3) u27 27),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u128 Z3296 128),(R (R Z519 u3 3) u27 27)⟩,⟨Z776,(R u57 Z2067 57),Z3670,Z776⟩,⟨(R u7 Z1146 7),Z2340,Z4057,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1470 u30 30) u157 157),Z2821,(R u7 Z335 7)⟩,⟨Z598,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3319,Z598⟩,⟨Z802,(R (R Z2166 u105 105) u122 122),Z3810,Z802⟩,⟨Z1199,Z2386,Z4132,Z1199⟩⟩,⟨⟨(R u1 Z396 1),Z1543,(R u57 Z2922 57),(R u1 Z396 1)⟩,⟨Z685,(R u37 Z1885 37),Z3385,Z685⟩,⟨(R u51 Z924 51),Z2254,Z3951,(R u51 Z924 51)⟩,⟨Z1224,Z2439,(R (R Z4165 u62 62) u126 126),Z1224⟩⟩⟩,⟨⟨⟨Z141,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2691,Z141⟩,⟨Z460,(R u91 Z1590 91),Z3211,Z460⟩,⟨Z759,Z2025,Z3611,Z759⟩,⟨(R (R Z1098 u30 30) u150 150),(R u37 Z2284 37),Z4009,(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨Z264,Z1432,(R u50 Z2772 50),Z264⟩,⟨(R (R Z541 u67 67) u73 73),Z1712,(R u128 Z3300 128),(R (R Z541 u67 67) u73 73)⟩,⟨Z782,(R u57 Z2080 57),Z3696,Z782⟩,⟨Z1182,(R Z2353 u62 62),Z4067,Z1182⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1496 u89 89) u125 125),Z2859,(R u7 Z340 7)⟩,⟨(R Z621 u5 5),Z1819,Z3325,(R Z621 u5 5)⟩,⟨Z808,Z2189,Z3820,Z808⟩,⟨Z1205,Z2394,Z4139,Z1205⟩⟩,⟨⟨Z440,Z1556,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z440⟩,⟨Z704,Z1905,Z3412,Z704⟩,⟨Z982,Z2259,(R (R Z3958 u62 62) u126 126),Z982⟩,⟨Z1228,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1228,Z1228⟩⟩⟩,⟨⟨⟨Z158,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R Z2695 u114 114) u115 115),Z158⟩,⟨Z482,(R u91 Z1598 91),(R (R Z3232 u64 64) u191 191),Z482⟩,⟨Z768,Z2031,Z3635,Z768⟩,⟨(R (R Z1127 u82 82) u85 85),(R Z2299 u173 173),Z4022,(R (R Z1127 u82 82) u85 85)⟩⟩,⟨⟨Z287,Z1436,Z2806,Z287⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u50 Z1729 50),(R u128 Z3310 128),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z791,Z2126,Z3742,Z791⟩,⟨Z1189,Z2368,(R (R Z4077 u62 62) u126 126),Z1189⟩⟩,⟨⟨(R u7 Z344 7),Z1528,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u7 Z344 7)⟩,⟨Z635,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3352,Z635⟩,⟨(R u50 Z877 50),(R (R Z2195 u44 44) u171 171),Z3854,(R u50 Z877 50)⟩,⟨Z1213,(R Z2408 u39 39),(R (R Z4145 u62 62) u126 126),Z1213⟩⟩,⟨⟨Z446,Z1568,(R u57 (R u51 Z3010 51) 57),Z446⟩,⟨(R u7 Z719 7),(R u37 Z1910 37),Z3445,(R u7 Z719 7)⟩,⟨(R (R Z1018 u82 82) u83 83),Z2263,Z3971,(R (R Z1018 u82 82) u83 83)⟩,⟨Z1288,(R u50 Z2560 50),Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u1 Z38 1)⟩,⟨Z453,(R u91 Z1580 91),(R u128 Z3096 128),Z453⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),Z3503,(R u71 Z736 71)⟩,⟨(R (R Z1046 u5 5) u17 17),Z2268,Z3990,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R Z163 u3 3),(R u91 Z1425 91),(R u37 Z2716 37),(R Z163 u3 3)⟩,⟨Z497,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u128 Z3247 128),Z497⟩,⟨Z773,Z2055,Z3665,Z773⟩,⟨(R u7 Z1139 7),Z2330,Z4033,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1447,(R u51 Z2813 51),(R u71 Z321 71)⟩,⟨Z593,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u128 (R Z3316 u126 126) 128),Z593⟩,⟨Z798,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3754,Z798⟩,⟨Z1196,Z2382,Z4110,Z1196⟩⟩,⟨⟨(R u1 Z389 1),Z1537,(R u128 Z2893 128),(R u1 Z389 1)⟩,⟨(R (R Z673 u30 30) u142 142),Z1868,Z3375,(R (R Z673 u30 30) u142 142)⟩,⟨(R u50 Z882 50),Z2251,Z3941,(R u50 Z882 50)⟩,⟨Z1221,Z2424,Z4162,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u179 179),(R u1 Z44 1)⟩,⟨Z457,(R u91 Z1584 91),(R u57 Z3118 57),Z457⟩,⟨(R u71 Z748 71),(R u101 Z1941 101),Z3524,(R u71 Z748 71)⟩,⟨Z1088,Z2276,Z4002,Z1088⟩⟩,⟨⟨Z186,(R u91 Z1429 91),(R u50 Z2760 50),Z186⟩,⟨(R u91 Z525 91),(R u128 Z1642 128),(R u128 Z3297 128),(R u91 Z525 91)⟩,⟨Z777,(R u57 Z2070 57),Z3689,Z777⟩,⟨(R u7 Z1148 7),Z2342,Z4058,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1471 u30 30) u157 157),(R u51 Z2824 51),(R u7 Z336 7)⟩,⟨Z599,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3321,Z599⟩,⟨Z803,(R (R Z2167 u105 105) u122 122),Z3811,Z803⟩,⟨Z1200,Z2388,Z4133,Z1200⟩⟩,⟨⟨(R u1 Z398 1),(R Z1550 u126 126),(R u57 Z2924 57),(R u1 Z398 1)⟩,⟨Z699,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3386,Z699⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),Z2255,Z3952,(R (R (R Z938 u3 3) u17 17) u27 27)⟩,⟨Z1225,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4166,Z1225⟩⟩⟩,⟨⟨⟨Z153,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2692,Z153⟩,⟨Z462,(R u91 Z1591 91),Z3225,Z462⟩,⟨Z761,Z2027,Z3613,Z761⟩,⟨(R (R Z1102 u30 30) u150 150),(R u37 Z2287 37),Z4010,(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨Z267,Z1433,(R Z2777 u62 62),Z267⟩,⟨Z546,(R u50 Z1724 50),(R u128 Z3307 128),Z546⟩,⟨Z785,(R u57 Z2083 57),Z3701,Z785⟩,⟨Z1183,(R Z2354 u62 62),Z4071,Z1183⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1497 u85 85) u125 125),Z2862,(R u7 Z341 7)⟩,⟨(R Z625 u5 5),Z1822,Z3327,(R Z625 u5 5)⟩,⟨Z810,(R (R Z2191 u44 44) u171 171),Z3821,Z810⟩,⟨Z1209,Z2395,Z4140,Z1209⟩⟩,⟨⟨Z441,Z1557,(R u57 Z3000 57),Z441⟩,⟨(R u7 Z710 7),(R u37 Z1906 37),Z3424,(R u7 Z710 7)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2260,Z3959,(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),(R u128 Z2464 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z159,(R u91 Z1421 91),(R (R Z2696 u114 114) u115 115),Z159⟩,⟨Z485,Z1603,(R (R Z3233 u64 64) u191 191),Z485⟩,⟨Z769,(R Z2033 u39 39),Z3644,Z769⟩,⟨(R Z1128 u82 82),(R u101 Z2304 101),Z4025,(R Z1128 u82 82)⟩⟩,⟨⟨Z293,Z1437,(R u51 Z2807 51),Z293⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u50 Z1732 50),(R u128 (R Z3311 u126 126) 128),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z794,Z2135,Z3743,Z794⟩,⟨Z1191,Z2370,Z4078,Z1191⟩⟩,⟨⟨(R Z360 u136 136),Z1529,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z360 u136 136)⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3353,(R (R Z647 u69 69) u73 73)⟩,⟨Z878,(R (R Z2217 u105 105) u123 123),Z3866,Z878⟩,⟨Z1215,Z2409,Z4146,Z1215⟩⟩,⟨⟨Z447,Z1569,(R u57 Z3011 57),Z447⟩,⟨(R u7 Z720 7),(R u37 Z1911 37),Z3446,(R u7 Z720 7)⟩,⟨(R (R Z1020 u82 82) u83 83),Z2264,Z3972,(R (R Z1020 u82 82) u83 83)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2292840 ok2292840)
