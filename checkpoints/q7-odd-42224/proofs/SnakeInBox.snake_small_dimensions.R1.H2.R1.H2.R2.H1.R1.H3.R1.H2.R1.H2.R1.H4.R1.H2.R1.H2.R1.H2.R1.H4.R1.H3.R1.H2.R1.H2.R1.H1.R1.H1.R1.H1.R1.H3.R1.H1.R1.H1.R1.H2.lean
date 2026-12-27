import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1597524) (lf 286725) (lf 286725)) (lf 1368103) (lf 68725987057749) (lf 3522857)) (node (lf 112711552966797) (lf 12282306713) (lf 130307497435301) (lf 3228003)) (node (lf 1237015) (lf 44535120453701) (lf 1957999) (lf 13422362631)) (node (lf 14966579355) (lf 5436416017) (lf 1153060609606910140) (lf 123156577386536))) (node (node (node (lf 2483101701) (lf 117661166649416) (lf 2483101701) (lf 2483101701)) (lf 162730472669192) (lf 139103322218653) (lf 3506497)) (node (lf 2214731785) (lf 137451504222362) (lf 1071983720075411622) (lf 3285391)) (node (lf 1261025489527685140) (lf 8560262142083443769480) (lf 1007699) (lf 16912449543)) (node (lf 123705863938201) (lf 46734814781461) (lf 3252619) (lf 125355869110316))) (node (node (node (lf 1105927) (lf 16643981391) (lf 1105927) (lf 1105927)) (lf 130303739125925) (lf 1585320401457348640) (lf 3244363)) (node (lf 10403094675) (lf 680003) (lf 109412288176133265261609002) (lf 3539321)) (node (lf 1269787) (lf 5436448837) (lf 2039929) (lf 125354526933016)) (node (lf 24741763391523) (lf 972895731106496662) (lf 3211535) (lf 136351522422836))) (node (node (node (lf 79791760605864921497911300) (lf 126458870415456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318457376912) (lf 7181492323) (lf 3359067)) (node (lf 46732801155093) (lf 125907571875973) (lf 7315693613) (lf 10201653272)) (node (lf 10478164980977407000588) (lf 15906480269) (lf 16980599019) (lf 123155772080156)) (node (lf 95119098552483) (lf 104576584825608357357961242) (lf 3244315) (lf 1597626)))) (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 68725718556749) (lf 3522861)) (node (lf 1187975) (lf 16711590057) (lf 1062975421309026468) (lf 3457381)) (node (lf 1252047976952643590) (lf 1477224663142154308) (lf 7449960551) (lf 688135)) (node (lf 2214830105) (lf 941365585509941392) (lf 974959) (lf 138549740404776))) (node (node (node (lf 4630618117) (lf 136352864600136) (lf 4630618117) (lf 4630618117)) (lf 129205167038635) (lf 1826911) (lf 3227973)) (node (lf 10805715085) (lf 103916399599773) (lf 136904835915977) (lf 3457393)) (node (lf 10268893333) (lf 745539) (lf 679987) (lf 94568200896536)) (node (lf 1335331) (lf 1531270608053633044) (lf 3326211) (lf 12215287860))) (node (node (node (lf 581639) (lf 14362001492) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 141302345490653) (lf 3244369)) (node (lf 945840594210685075) (lf 1728707) (lf 16040943787) (lf 3391869)) (node (lf 102814874558611) (lf 6241755205) (lf 25233924214) (lf 92369446043676)) (node (lf 55528357404707) (lf 136904298930391) (lf 3178773) (lf 1597622))) (node (node (node (lf 110511187435657) (lf 136354743648356) (lf 110511187435657) (lf 110511187435657)) (lf 29140480991253) (lf 15772459235) (lf 3277149)) (node (lf 46732801122309) (lf 1026930679425286276) (lf 68726792429645) (lf 11275395112)) (node (lf 121506572230805) (lf 647239) (lf 16846119099) (lf 138548935098396)) (node (lf 125906229436579) (lf 14967070875) (lf 3522845) (lf 1523796)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 105180088500219139439820828) (lf 3473717)) (node (lf 1302663) (lf 136351657132200) (lf 13208400242012121219142) (lf 3408231)) (node (lf 118209782145171) (lf 128106595147973) (lf 24696963180) (lf 15033171975)) (node (lf 2214797329) (lf 6107603027) (lf 141304224751841) (lf 11543273516))) (node (node (node (lf 13221568645) (lf 14362001487) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 6376087639) (lf 3260743)) (node (lf 14026940553) (lf 139100905971885) (lf 136904835899561) (lf 3359091)) (node (lf 14563877015) (lf 1679555) (lf 1859795) (lf 10201096216)) (node (lf 11208532131) (lf 12618104422856248672326) (lf 3482023) (lf 109963242962996))) (node (node (node (lf 1630343) (lf 16643981396) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 8302034753247350751392) (lf 3473749)) (node (lf 29139004465171) (lf 55531042054213) (lf 7315742821) (lf 3506557)) (node (lf 981886983952621714) (lf 14027432133) (lf 16712016089) (lf 12483526684)) (node (lf 55528357437477) (lf 136903762043033) (lf 3293463) (lf 1491028))) (node (node (node (lf 24740957921293) (lf 138555109113976) (lf 24740957921293) (lf 24740957921293)) (lf 169328347742228) (lf 8634112179769926238370) (lf 3342687)) (node (lf 86321931657349) (lf 98530627489893313900199942) (lf 139104127639781) (lf 12080701492)) (node (lf 8117288054694580748428) (lf 1695943) (lf 208915598884956) (lf 12483625000)) (node (lf 99517145063557) (lf 1810525) (lf 3211559) (lf 15436562534)))) (node (node (node (node (lf 1597603) (lf 16913031292) (lf 1597603) (lf 1597603)) (lf 1333088032240467976) (lf 123709890977949) (lf 3375425)) (node (lf 927837191354318982) (lf 103366643761306) (lf 1071984270166999238) (lf 3539303)) (node (lf 1253401) (lf 128106595147913) (lf 974947) (lf 15435874311)) (node (lf 10625756950164750401552) (lf 14698602707) (lf 3162371) (lf 13892943916))) (node (node (node (lf 11074183301) (lf 15301640271) (lf 11074183301) (lf 11074183301)) (lf 1351139264859291684) (lf 1008928926708908190) (lf 3457353)) (node (lf 1543675923) (lf 2621472) (lf 1925227) (lf 3424633)) (node (lf 119307817394313) (lf 1925315) (lf 8121147479) (lf 13892780056)) (node (lf 15235080355) (lf 103367511432038389123694614) (lf 3227913) (lf 117659824472116))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 1859683) (lf 3408215)) (node (lf 29139004497941) (lf 97926090784102505085681668) (lf 59930565189677) (lf 3408255)) (node (lf 51129505521685) (lf 15906480325) (lf 8389615723) (lf 10469629980)) (node (lf 29140078338053) (lf 136903761928345) (lf 3424537) (lf 15436529766))) (node (node (lf 95118293082253) (lf 12282282134) (lf 1603340847750594596) (lf 3473761)) (node (lf 702645114753925252) (lf 7896134315035445444742) (lf 139104127590573) (lf 1523847)) (node (lf 8117414157133615890572) (lf 5436448841) (lf 139105067180221) (lf 11274936360)) (node (lf 125906229436549) (lf 68725718605909) (lf 3408169) (lf 1695811))))) (node (node (node (node (node (lf 548869) (lf 14362001475) (lf 548869) (lf 548869)) (lf 56627600613411) (lf 53332555767837) (lf 3391789)) (node (lf 918820095555379332) (lf 16711606441) (lf 1062977070778040516) (lf 3375461)) (node (lf 47830433718291) (lf 40136939708425) (lf 7449960551) (lf 1695751)) (node (lf 999887088878043286) (lf 6510223377) (lf 1153060609606779068) (lf 125355600674856))) (node (node (node (lf 4630585349) (lf 123158724870216) (lf 4630585349) (lf 4630585349)) (lf 1400875) (lf 139103053652125) (lf 3522881)) (node (lf 5435957257) (lf 103916399665325) (lf 136904835916005) (lf 3375473)) (node (lf 1261021641035644936) (lf 8560262142083443753096) (lf 1007667) (lf 16912539772)) (node (lf 123705863938193) (lf 51132995510293) (lf 3260675) (lf 126455380754476))) (node (node (node (lf 73735) (lf 16644694136) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 12986944728738600452128) (lf 3260747)) (node (lf 10403111059) (lf 811075) (lf 16040960235) (lf 3187075)) (node (lf 155033018785810) (lf 6241787981) (lf 25233924214) (lf 126454038577176)) (node (lf 29139809902627) (lf 999917878962077846) (lf 3244303) (lf 138550545711156))) (node (node (node (lf 84122371432581) (lf 136354475212896) (lf 84122371432581) (lf 84122371432581)) (lf 3557187619) (lf 6913024035) (lf 3391835)) (node (lf 29139004465157) (lf 125907840311429) (lf 8389501005) (lf 10469212167)) (node (lf 10478164982626875768844) (lf 8707854109071898083468) (lf 16980599003) (lf 125354795368476)) (node (lf 99517145063587) (lf 14832853203) (lf 3277083) (lf 13423296584)))) (node (node (node (node (lf 1204357) (lf 15301640259) (lf 1204357) (lf 1204357)) (lf 100617059360931) (lf 51132995575837) (lf 3375413)) (node (lf 1302673) (lf 16711590041) (lf 1062977070777794724) (lf 3506533)) (node (lf 100615582834835) (lf 1477220814650114056) (lf 131407344877774) (lf 1106004)) (node (lf 53328528777241) (lf 1008921229322190992) (lf 974943) (lf 98967589650476))) (node (node (node (lf 4630814725) (lf 138551887888456) (lf 4630814725) (lf 4630814725)) (lf 102816082649251) (lf 53332690034775) (lf 3342661)) (node (lf 11879456909) (lf 139100906021037) (lf 136904835915945) (lf 3482023)) (node (lf 119307280507029) (lf 876611) (lf 13651140118577370775602) (lf 98966247473176)) (node (lf 2617548835) (lf 12544200348022960848916) (lf 3350935) (lf 12483723316))) (node (node (node (lf 1122439) (lf 15033172052) (lf 1122439) (lf 1122439)) (lf 8707709976289488486540) (lf 141302345490641) (lf 3342673)) (node (lf 1220629) (lf 1859779) (lf 15772442795) (lf 3416479)) (node (lf 120407060603027) (lf 5167947789) (lf 3080313) (lf 94568469331996)) (node (lf 55528894275619) (lf 123709622509721) (lf 3211543) (lf 13423263816))) (node (node (node (lf 6198790635083801870468) (lf 138553766936676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 169328347856932) (lf 15369789603) (lf 3342685)) (node (lf 83418980732527781374738436) (lf 1026932878448541828) (lf 68726792429613) (lf 11543085063)) (node (lf 121506840682637) (lf 778319) (lf 2072701) (lf 94569274638376)) (node (lf 99517413531813) (lf 14698569883) (lf 3178785) (lf 14362820694)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 105181121531399715726917660) (lf 3506485)) (node (lf 1433759) (lf 136351657033880) (lf 13208400242012121219110) (lf 3424615)) (node (lf 118209782210711) (lf 110514274869385) (lf 24696963152) (lf 15033491552)) (node (lf 53328528744465) (lf 5704933395) (lf 17249042680) (lf 13087637548))) (node (node (node (lf 10000375941) (lf 14362992726) (lf 10000375941) (lf 10000375941)) (lf 1053944579064422562) (lf 12913153249393756520526) (lf 3342663)) (node (lf 11879587985) (lf 139100905971869) (lf 136904835670185) (lf 3252619)) (node (lf 10805780629) (lf 1925325) (lf 16779067602) (lf 13087473688)) (node (lf 11476967587) (lf 12618104422856248672278) (lf 3514795) (lf 12080242740))) (node (node (node (lf 1122313) (lf 16912449620) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 9445746397716005126304) (lf 3490133)) (node (lf 46731190509587) (lf 46734143692805) (lf 8389501035) (lf 3539325)) (node (lf 1286173) (lf 14832771277) (lf 140754200363224) (lf 10469531676)) (node (lf 29139809902597) (lf 136904298930377) (lf 3326231) (lf 14362787926))) (node (node (lf 9887797112474236461060) (lf 12148056213) (lf 1876069) (lf 3375457)) (node (lf 99516339658901) (lf 98531217785703672605851654) (lf 130307900350637) (lf 1490951)) (node (lf 8117414157133615939732) (lf 1827023) (lf 1711436586065690716) (lf 11274838056)) (node (lf 99517413499013) (lf 53332555817045) (lf 3227943) (lf 16644522104)))) (node (node (node (node (lf 873787397950718084) (lf 13422420040) (lf 873787397950718084) (lf 873787397950718084)) (lf 162730472685604) (lf 139103053766813) (lf 3408193)) (node (lf 1187857) (lf 137451571470506) (lf 1071984270166999206) (lf 3391851)) (node (lf 18143619768329) (lf 8560262142083443769540) (lf 974931) (lf 15436144742)) (node (lf 88521357631641) (lf 14430134419) (lf 3187075) (lf 11543412780))) (node (node (node (lf 13221666949) (lf 15302516836) (lf 13221666949) (lf 13221666949)) (lf 11068532857727317475340) (lf 1843297) (lf 3490121)) (node (lf 1812127763) (lf 1597507) (lf 7449976939) (lf 3449251)) (node (lf 14563942553) (lf 1925339) (lf 974951) (lf 10201235480)) (node (lf 15235113123) (lf 118211661586583) (lf 3178765) (lf 123157382692916))) (node (node (node (lf 40134926016521) (lf 136353804124246) (lf 40134926016521) (lf 40134926016521)) (lf 1071953480082866342) (lf 6913040483) (lf 3424599)) (node (lf 46731190542357) (lf 97926681079912863791333380) (lf 68726792478765) (lf 3441023)) (node (lf 10477894764999764770828) (lf 13758931085) (lf 8389615707) (lf 13892812828)) (node (lf 55528894341157) (lf 1117015867454570696) (lf 3473689) (lf 16644489336))) (node (node (lf 112710479126669) (lf 12282405033) (lf 1603336999258325028) (lf 3490145)) (node (lf 810733705035423890) (lf 8486430125394151096454) (lf 130307497500845) (lf 1597447)) (node (lf 10805829787) (lf 6510223437) (lf 141304224653533) (lf 13892911144)) (node (lf 6641602578041397330052) (lf 51133398294557) (lf 3424553) (lf 1597519))))) (node (node (node (node (node (lf 548883) (lf 14362894422) (lf 548883) (lf 548883)) (lf 1324114368157466630) (lf 68725987057741) (lf 3440941)) (node (lf 918828891648401540) (lf 16711606425) (lf 1062977070778040484) (lf 3391845)) (node (lf 1252013892092182534) (lf 44535120453641) (lf 909419) (lf 1105999)) (node (lf 1318945) (lf 101553310987325458780586000) (lf 1139548160517701820) (lf 126455112319016))) (node (node (node (lf 1409392645) (lf 125357748158536) (lf 1409392645) (lf 1409392645)) (lf 102816082665643) (lf 1135030266232520908) (lf 3547567)) (node (lf 5436088337) (lf 103916399665309) (lf 128108608659657) (lf 3408241)) (node (lf 1261025489527685128) (lf 630851) (lf 811091) (lf 85772107743256)) (node (lf 725166411895472272) (lf 1531274456545771588) (lf 3285391) (lf 136350985551916))) (node (node (node (lf 188423) (lf 16912449615) (lf 188423) (lf 188423)) (lf 130304007577765) (lf 1585320401457250336) (lf 3342667)) (node (lf 14161207443) (lf 1614019) (lf 15906726059) (lf 3219847)) (node (lf 155037179535378) (lf 7315529805) (lf 25233924214) (lf 136349643374616)) (node (lf 55528088969251) (lf 999917328870719638) (lf 3260687) (lf 1523894))) (node (node (node (lf 110510650499205) (lf 138553498501216) (lf 110510650499205) (lf 110510650499205)) (lf 3557187603) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 46731190509573) (lf 1026932878649893058) (lf 8389500973) (lf 10470088732)) (node (lf 88521223397525) (lf 1695823) (lf 16980598971) (lf 126454307012636)) (node (lf 99517413499043) (lf 16846135515) (lf 3391773) (lf 1523791)))) (node (node (node (node (lf 1335429) (lf 15302418532) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 68725718556701) (lf 3391797)) (node (lf 1433745) (lf 16711491737) (lf 1892455) (lf 3539301)) (node (lf 118207768879251) (lf 1477224663142154248) (lf 131407344681134) (lf 14362001415)) (node (lf 2214830097) (lf 1728595) (lf 909407) (lf 12215222316))) (node (node (node (lf 10000343173) (lf 688207) (lf 10000343173) (lf 10000343173)) (lf 129205167055019) (lf 6510338139) (lf 3211591)) (node (lf 10805715081) (lf 139100906021021) (lf 128108608430249) (lf 3506545)) (node (lf 10805780631) (lf 12175328519692063703106) (lf 2056419) (lf 12215058456)) (node (lf 3422855203) (lf 1531274456545656852) (lf 3416479) (lf 12080144436))) (node (node (node (lf 1237127) (lf 15301640276) (lf 1237127) (lf 1237127)) (lf 8707709974640019669132) (lf 141302345474265) (lf 3391829)) (node (lf 29138736029715) (lf 1613893) (lf 9224444023324234498218) (lf 3441021)) (node (lf 120409073885339) (lf 7315628109) (lf 17249018089) (lf 98966515908636)) (node (lf 29140078370853) (lf 136903762043081) (lf 3227927) (lf 1491023))) (node (node (node (lf 7379454313395251101828) (lf 136354877866086) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 169328347856916) (lf 15772475619) (lf 3211615)) (node (lf 86321931657363) (lf 1630279) (lf 59930162339885) (lf 11543830572)) (node (lf 121508719763613) (lf 909391) (lf 1711436586065690716) (lf 98967321215016)) (node (lf 95119098552453) (lf 16846119067) (lf 3277089) (lf 15033909344)))) (node (node (node (node (lf 1335443) (lf 16644595832) (lf 1335443) (lf 1335443)) (lf 8486322024707362447494) (lf 105181121531399715324264476) (lf 3522869)) (node (lf 1695903) (lf 136351522816152) (lf 13208400238163494748198) (lf 3457383)) (node (lf 6715326495144419672198) (lf 128107132035271) (lf 24696946768) (lf 15301640199)) (node (lf 6509830169) (lf 6107619411) (lf 17249042656) (lf 109962706092076))) (node (node (node (lf 11074117765) (lf 15033172047) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 123710025195735) (lf 3408201)) (node (lf 14027202705) (lf 139100905906333) (lf 1117020816129425576) (lf 3375481)) (node (lf 14563877013) (lf 1794255) (lf 991351) (lf 109961363914776)) (node (lf 15235063971) (lf 12618104419007622332438) (lf 3547567) (lf 13893009460))) (node (node (node (lf 22541666164741) (lf 123159664394326) (lf 22541666164741) (lf 22541666164741)) (lf 11745452199) (lf 9445746397715736690848) (lf 3539285)) (node (lf 46732801122323) (lf 55531042086981) (lf 7315742765) (lf 3359103)) (node (lf 51129505521691) (lf 15906513101) (lf 2056315) (lf 13087506460)) (node (lf 55528894308389) (lf 123709622395033) (lf 3375385) (lf 15033876576))) (node (node (lf 9887797121270329483268) (lf 103366241058964) (lf 59930162274341) (lf 3408225)) (node (lf 99516071190661) (lf 98531217821735768159698950) (lf 139104127639725) (lf 1491079)) (node (lf 8117414157133615939724) (lf 1958095) (lf 208915598770268) (lf 13087604776)) (node (lf 125906229502117) (lf 68725987057755) (lf 3309863) (lf 16912957564)))) (node (node (node (node (lf 1089541) (lf 13893173320) (lf 1089541) (lf 1089541)) (lf 1333088032240467976) (lf 139103322218701) (lf 3440961)) (node (lf 1140957193) (lf 137451571470490) (lf 1044962122311188646) (lf 3539307)) (node (lf 18143619751945) (lf 7969930299079227113608) (lf 974899) (lf 16643981319)) (node (lf 123705863954589) (lf 14698569875) (lf 3195139) (lf 117659287601196))) (node (node (node (lf 13221798021) (lf 15435874383) (lf 13221798021) (lf 13221798021)) (lf 1351139264859242508) (lf 53332555735073) (lf 3539273)) (node (lf 3422740499) (lf 565315) (lf 7315742819) (lf 3473785)) (node (lf 14563877001) (lf 1053962173398220994) (lf 974935) (lf 117657945423896)) (node (lf 1017906985415508131) (lf 999917878962176198) (lf 3195149) (lf 125356405981236))) (node (node (node (lf 40134926082057) (lf 138552827412566) (lf 40134926082057) (lf 40134926082057)) (lf 97318524526761) (lf 7181475939) (lf 3490135)) (node (lf 29138736029701) (lf 125907840344261) (lf 8389501029) (lf 3539327)) (node (lf 85837127537679366701088780) (lf 15906611405) (lf 1007723) (lf 10469670940)) (node (lf 55528894275589) (lf 1794139) (lf 3490073) (lf 16912924796))) (node (node (lf 95118293049477) (lf 12282405017) (lf 1603340847750348836) (lf 3514795)) (node (lf 810731505810817156) (lf 8486466157489704943750) (lf 139104127393965) (lf 1105987)) (node (lf 14966595743) (lf 6510223433) (lf 141304224653501) (lf 11274977320)) (node (lf 8412526040113757855906) (lf 68725718605853) (lf 3457321) (lf 1695939))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774371) (lf 68725987057693) (lf 3457325)) (node (lf 148439304372230) (lf 12148088985) (lf 1044961022799544484) (lf 3424613)) (node (lf 10256777027746147745798) (lf 44535120437257) (lf 909415) (lf 1695879)) (node (lf 18143888220177) (lf 123709085556937) (lf 1153060608667254972) (lf 136350717116456))) (node (node (node (lf 2483134469) (lf 126457259802696) (lf 2483134469) (lf 2483134469)) (lf 102815948431523) (lf 1008927827197264028) (lf 3178821)) (node (lf 9731940489) (lf 139100906021045) (lf 128108608659625) (lf 3441009)) (node (lf 1261025489527668744) (lf 745549) (lf 811059) (lf 92369177608216)) (node (lf 1008894837821472912) (lf 1531274456545771540) (lf 3318163) (lf 138550008840236))) (node (node (node (lf 319495) (lf 16913129596) (lf 319495) (lf 319495)) (lf 6936768500368374268044) (lf 1585320401323032608) (lf 3178833)) (node (lf 14161240211) (lf 1630403) (lf 16040943843) (lf 3375485)) (node (lf 102815008792731) (lf 5436448781) (lf 25233924214) (lf 138548666662936)) (node (lf 29140078338083) (lf 123709622509769) (lf 3326223) (lf 1491011))) (node (node (node (lf 110511187370117) (lf 126459138850916) (lf 110511187370117) (lf 110511187370117)) (lf 1482805) (lf 15504023779) (lf 3178845)) (node (lf 46732801187861) (lf 918844288368394372) (lf 7315497005) (lf 11274616839)) (node (lf 121506840682651) (lf 663631) (lf 16846250171) (lf 136349911810076)) (node (lf 125905692565667) (lf 14832853147) (lf 3440925) (lf 1695930)))) (node (node (node (node (lf 1597573) (lf 15435874371) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 68725718491165) (lf 3424565)) (node (lf 1695889) (lf 100067639099544) (lf 61029808136231) (lf 3359079)) (node (lf 118209782161559) (lf 1477224663142137864) (lf 202317522370640) (lf 14362402902)) (node (lf 6509830173) (lf 5839167571) (lf 1720442135784570974) (lf 12483657772))) (node (node (node (lf 11074084997) (lf 1695828) (lf 11074084997) (lf 11074084997)) (lf 129205167022243) (lf 6510338135) (lf 3227975)) (node (lf 11879456905) (lf 103915996946589) (lf 136904835899593) (lf 3539313)) (node (lf 10268893321) (lf 1695949) (lf 2056403) (lf 12483493912)) (node (lf 3422871587) (lf 1761367) (lf 3449251) (lf 13087703092))) (node (node (node (lf 1368199) (lf 15435874388) (lf 1368199) (lf 1368199)) (lf 8707709976289488437388) (lf 9445746397716005191888) (lf 3424597)) (node (lf 46730922074131) (lf 46734412161093) (lf 1941613) (lf 3473789)) (node (lf 981871590655615122) (lf 7315496973) (lf 17249018073) (lf 12215091228)) (node (lf 24741763391493) (lf 119311441666201) (lf 3277079) (lf 1695926))) (node (node (node (lf 1155085) (lf 138553901154406) (lf 1155085) (lf 1155085)) (lf 1387137825643986964) (lf 15504007331) (lf 3277151)) (node (lf 99516339626131) (lf 56630687899719) (lf 110016824868412175078228012) (lf 12080021511)) (node (lf 6936696433977169445004) (lf 1712335) (lf 208915598884972) (lf 12215189544)) (node (lf 125905692598437) (lf 9224371956933029675162) (lf 3195173) (lf 15302344804)))) (node (node (node (node (lf 1597587) (lf 16912449603) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 139103322218715) (lf 3350935)) (node (lf 1695919) (lf 138001260044443) (lf 13208400242012120989734) (lf 3506535)) (node (lf 7895918115861830975622) (lf 128107668906183) (lf 1007735) (lf 15301927012)) (node (lf 6509830161) (lf 5839151123) (lf 17249009888) (lf 11543371820))) (node (node (node (lf 13221601413) (lf 15034081376) (lf 13221601413) (lf 13221601413)) (lf 1351104630041640972) (lf 123710025162911) (lf 3424585)) (node (lf 1204243) (lf 1135011022027194524) (lf 1117020815994978472) (lf 3408249)) (node (lf 10805780617) (lf 1925327) (lf 8121147495) (lf 10201194520)) (node (lf 11476983971) (lf 12618104422856248573974) (lf 3178761) (lf 12080283700))) (node (node (node (lf 40134925950981) (lf 125358687682646) (lf 40134925950981) (lf 40134925950981)) (lf 16040452267) (lf 9445746396616225063072) (lf 3359063)) (node (lf 15944596496389) (lf 55531042021381) (lf 68726792478821) (lf 3383707)) (node (lf 18143888187405) (lf 14832738501) (lf 1024123) (lf 109961632350236)) (node (lf 55528088969221) (lf 136904298930329) (lf 3408153) (lf 15302312036))) (node (node (lf 86321394720901) (lf 12282290327) (lf 1603340847750594628) (lf 3440993)) (node (lf 99516339626117) (lf 127008023060679) (lf 139104127590605) (lf 1523719)) (node (lf 8117414155484147122316) (lf 1712209) (lf 141304224768237) (lf 109962437656616)) (node (lf 125905692565637) (lf 53332555816989) (lf 3375401) (lf 13422362691)))) (node (node (node (node (lf 1409359877) (lf 13422461000) (lf 1409359877) (lf 1409359877)) (lf 162730472685576) (lf 123709890863261) (lf 3473729)) (node (lf 2214731789) (lf 1126003273486385306) (lf 1071984270166769830) (lf 3195245)) (node (lf 10330320810210796666888) (lf 8560262138234951729288) (lf 1007715) (lf 16644104312)) (node (lf 88521223381137) (lf 981902380672499858) (lf 3227907) (lf 123156845821996))) (node (node (node (lf 7231862348606289805445) (lf 15436734566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119232770189) (lf 1585320401457348688) (lf 3195211)) (node (lf 10134659219) (lf 581699) (lf 7449960547) (lf 3506553)) (node (lf 7969714099905612644488) (lf 1679437) (lf 7986798679) (lf 123155503644696)) (node (lf 1351717) (lf 999917878962176150) (lf 3162383) (lf 126455917625396))) (node (node (node (lf 79791760533807327459983364) (lf 125359358771296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318390276241) (lf 6778806307) (lf 3539287)) (node (lf 46730922074117) (lf 112713432342661) (lf 7315693645) (lf 10200743943)) (node (lf 10478164982626875818004) (lf 14832738445) (lf 1007707) (lf 117658213859356)) (node (lf 88255274414894044026257412) (lf 6376104027) (lf 3522841) (lf 1523779))) (node (node (lf 112710479093893) (lf 16711606453) (lf 125909316706469) (lf 3539297)) (node (lf 810733705035423876) (lf 1646665) (lf 1067481769849749676) (lf 1597575)) (node (lf 10671579287) (lf 53331750363153) (lf 1153060609606910172) (lf 117659019165736)) (node (lf 8412526040113757855876) (lf 53332555767885) (lf 3506473) (lf 688195))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd741af824a934b26942b84a09821e0f0a503c2a9140b159c114829a9407155c4918a0190f615b24ffc72703aa1d024fec14f053927ee21888c493f30e841d245eb8bd6021a4fbc43f06020ec24fac467094117ae2df86c30bd5273e07389ce93e7155c2b845ef8d8a17ba4f8c2f7078527be029813e8b8b1a842e249ed83aa1e824f5c35d08490f961f283e7053927a63f6842f0fd5279e03c816e93cb038439242eb858a0baa4cec1d5133923461c788d10a8d278e13785fd0435278603e81ed04990e8629283a108f5277e08683be93bb0e3c1d3460f8aae183a4edc1db039a1e0a4ecc1ff0d69275e1c783b493ab0cec21249d388ce12624e8c51d0a3626da4e7c60f04d927362ab8535139721f42b8460f8c1e24c649885709393040421483be938f132411849c583c2089c12349c3844e06f2215c39508560ec24e0c079033e05e22ccc6c30b32001a314c6b30c5126fe29c8542937b1ae435d86a68b731acc2dc48d191a20e921f1c17302de0f8c1af842493770f041e18399087126e634785f6936f09b4451c8a3074d19162a386b70d96193407388e110ed0cb6322832c936b0a8c13a49b383aa08824d8c20104f126be4a982b8935b133c2c2493d89ba24f42a548d786fa152c46b86b8935719dc22345738a46149c2b986898d1211e2281c5031105118e2308463110526a620083a692fb0b444be49a784de238629483a68bfb23842fe49a592360e9a4d1c201043d26862b788bf0a29239e2b6868991ce1a222efc4dd0add176635d85d88b6b16d42ef45c18b82021a4cfc45b092126764a28548933712a42a9499981020932478c8f10bf916c62d885fc932f021c32386c30b7d265627e895a9327063c2d7499186aa0d4c2c3498f8a720e3c2a488d1074d263644a82208bf71aec2fd498b83ea09d22d7c5af0a9525a606d8968912b22542fd498986fa111a320c64106592306460896a930f06544c2c05d0442260e09389818bfa1aac2ed497f8ba217e24bec45b08ed25ee2978979821e0f024bbc2d108f925d6029822092e706540904959818625624b8c0e7080625aa4b7c47b0a4a0ea24b6c2d1113525ae16883ac92d3062c4b04967859a0eb24b2c3d312c712bc2a9496180ba049a4afc08102f1257607083a891fb14dc2a4487790ee151a1eac3d511f9190e43b854a8b4b19a419685a50c85256e040824e92b305fc0a849578a96048435f85dd8cfa1772443c52d08d2221c2bf495585c2121a4a9c8950bb1254615582290499253e1be830c929b119c17b84a5093924b6254892c929711dc23e845b03b607543d184ab0ed521de43b826c929311e428f856e928f0654461856e928b21dc135465781c209c20ffc6d70cad07f60fe800d03fd250e060894187ce053a2cdc0a50442021c2df859b0bd6191c0cc805d070924fe26e887e927b21ec2b745c981660262075c00701d6166436185c8927710d41cc83bc9273043c476493788b611e249ac6c50b3924ce1c1851492631aec366492f8986143412b829a925b0bdc476892b8a6212721f4c18107d210e2494c38f0765249e070826d124b14a41d449238a6a151a490c51f0a4611ec48fc89104d524763e081d510d1246e366864f8d76193a48cc38d077d245e2918570922b244404c8913828e0a72488c2250535243e1c883f90755243629685848c7f18fc196490b8aae15ba484c5970b05241e113829e920b14742a349038a0e144a480c25d013123fe156858291fb0e1c22b48fb8802111a47cc8a3075123de23384828bcb1b2c2f248f586b20d5c2bf460d84e216b62d6860c91e7237c18f832105ba0e2a318c5cf0d4218c2478c5b10d7916b62d688ef8c360ae2476c2f7078116be35c85af11d7187415c48e98aae13ac2b746238c460ae246ec4e5047a23742b748e78d561b3a472c45b08f5238e00d82c5058e0c7a470c5b10c21237e1b78371064117a62da85e891bb1b3c303c6ab0c0d21e611e86030d491a1643c868491b7145423e88d98d4a174636586848b4f169c2e848d7888e16bc33b489b871e0ea2311c62311361512301c6cb0c05181630786bb0c09230622388c10c99235627c858091a721d430d48d191121ada400c8010035233e1ec8850919b1c2c41780988d0f1aec34347e18fc21be400d48cb87b20f3c42d48c98946154a463c503118b021c19685c10d8a18fa461c899057119ee33e867a8d93110436488c18d9619d245fc8970d4922f62d886a9116122ee36a86a28d271aec34948b98806063c22046d58dae1b5245bc5650a6522d635d86b89167119c253849a822b05fc06181149163141c28848af83120ae2456c4290b1d22ae311858f0b6a1b72454c6db0cb71aec32d48a78b6a1852452c60d0d96175a451c5b30c251ac620685708a571ac429545b7837e1212030c08700c216fc36185b6914301e412745c78c6616ae04385ab0b8d227e0e6826a913b076c135489b8b6a1b02329c8810d9916ce2d986529133186c44bc6cb0d911a3e36b868e912b1aec30e4893800e021c2ce86c50b811686003859f8b42167a448c611111f1aac344488d87320f12445c5b50c452226365864c910f105c20e833c910b032c13a4883800e0cb42cf86b30c8122062d7860e90ff15bc43ec54510f71b2443cc6cb0d6d21de35b88758d961832439c1a3033a026219cc3390035) (q (ReplayFast.packedGroup 6 0x240c4b387ef03aa260c4c3805500b21f8c25487f108b6141c29d86638b4618bc38282f104de1244331861092cf12bc25187e30fe2141c48c490381c2065454289030fde29fc27c82b50c1a0ae43a881bf0c36100c245888912cd2a163c78a83839a1832481c1950fca1f7c37b80e11306015402c890315031c142d1490381c206544c1805303aa261c3f183cd04de278c3098611040217742d9888f0cca25cc4b78101059a24b419187f106ee240a4c1c983136529fe3f384f90b0a14b42b085630906121440881bf05ba261c3f14a7d8b52192a53dc88f08f50de628382ef0a7e0e3c31e865f0d320c3418583b1076a12441bc82d30862040c231495992b205d253cc2b314ef0ae40c4875094eb065415c4a7389ee13c4515c7b5145529c60e8847894df06540c4876094531ed42c185630ac2161c4b484fd145129b63e78019001e005c3594a6b8f8a29a613f87aa94cf0ae43a8861b1112297a532c38f12e60ecc0ff85d492330df428986af0d4e1ab42da8918922b245415c4a6391b21442530c11308720ef2522ca450a25297e06d8403074d297623384a309092456310867b0c3a18dc2ec891494b714b4297849d04ee0f0252cc4a308ce0f3417b894d0932013c13b820f041a23b4286839b0672130c52bc2e10905295624c849d04b21432529c21b04420804029849d063e1164166847a94a30bdc233894d093209642868211098606c42424a4f81aa220e07488829153163c45483b091b713841be88da949b0b4423d4a4b87e60ffc1964a4988520ddc2294a478ba21a944584a458d5a19ec2234a438a0a18fa520c4670c72199428a8513099e14042418499059a0bb41844a3f8b4618bc1794a3d88b6125251dc3cd12c528e6168896e9023003c4084a378952126a404c00f101128d621688c4946701640c98126946301741104953801e254a517c0170d3528b61c983a69457006400b800f0d5528a600c80170d55289e07b80ef0d7520563f38814944b03841364a2389c225da510c4a9143f0f342a9481592d220524d5c37b118925a62c185870ac2158c27e800e922b065448a4953802e006433e49198c6e19ec48ac05d06fa258418783a3088d228602e897712fe088240cc1bf11091ff60c584030ffa25a240ac5830b0e15842b184fd1023006400b87e08d3b006400b869c901b10a448c46e180321b82404c019002e1aea402c3ad088e0b341bb83229003074449b47fd86fa17644d542f586d2171c17a47fb89521d923e4c4a308ce1ebe243848506b20b9a3c9c953024d1dd60e882208eab1de43b988928e67201c41a871111251c6e26988c48c2f0aa445042bb8576185c4494717844e283400c470f940a005a1f7c56907dd1c2e1218241007d1c1613182650b411bfe0a382988df7117c29546ed89ba1e0a374c74903aa1d8a372c82f044e08a400786e1802e1aa236bc225044e1a0404c4083806e020a365c2a91229006e389801a8d8b1c8c36246c38dc21b0a35dc71f0d751ace37a86b28d571bc435546a98e162002350c70f0d511a7e38d86a08d3b1b9434f469b8e2e1a7234ac6e90d3519f63768694867b1c1c19e46178e0a19f2020c0410c2d0b1e02882c685771bf415d42fd86e20bf217cc37105f10bee1b882fa8d031c1c34042f586d20bd2179c36905e50bc61b482f085eb0afc17a42f3857e0bca178c2bf05e10cf637f833c8033006419e400f801e0cf200bc0170679006e404801a8d8b206400d46c38e66006a35dc81500351ace3e4801a8d571ebc00d46a9900a006a350c81100351a7e3aa801a8d3b203400d469b8eea006a34ac79300351a063fe801a8cfb1fec00d46178df6006a163c2c700350aee15d801a85930b2400d43318662006a162c2c500350b2e165801a8b53185c2d445d38c2e174a003c6a1000d119635984648be71acc2f945cd8d661732317c6b30c5d18fe362863e8b3b1b142ce46258d8a1a7a2dec6c50b79021e36180868c03189430046098c4a182231bc6bb0c6d198636586608b7f1b2c2df465d8cfa197231dc67d0c75199635586a88cc71aac34a46398d5618e22e1c6d70b85130634e84c08cc31a6c26044658d0211921f0c66507c1170e33083e08b7f198c1f040878b7e021a2d1c5c3010d001e2d180068b5316a4003459b86ce166a231c2c308c524be1ba892e80c3010c03048878596221a496c3cd1259254627a8950840b011c1024105808a0412232c2c308c90b6e15e82da88670dac21942d9857a0b6202fc04300bd0bd602482f485e7012417942f180920bc21c2c367070904260228108820f011408342e7858a0b9a036c04b00d901ae025806a87130dbc1c4438b86de0e2a08bc04d022d085602782148427013c1094211809e084221cc37308710e7e164839e85cb0b1417242e9858a0ba2285c3750a1514361ba850c88e30b2c23842fd858e0bf217cc2c705f10bee16382fa938f095c4e3494382d2250a1f4c37307d104560268114943b141c249c45b0925286e17b84988b8b17140434935800e24d42e549cf881a273a50cc26504c6074c2d04a17814a144a2cec59d000d285609682789427149c23c4a1188f2149c137452b8dae14aa507c227053528362b3829a8b3f001c2cf85e0926314c424d46b98d72155c498464d88520ef230ac6c10d6e189436586150c9a282e470826c86bf) (ReplayFast.packedGroup 6 0x18f6177805d0c7a197c34c830b061a275c24a82d30702040c1018892966b09fc3e24aff8d5e1b74289858f06ee2bfa48ac7e9032a100448a82b90fc6186c25788970fde13742ba44eb8fc612a43f8425984b213ac599c88f0d9e15ba598c53d085e163a596c4dd03aa15bc329826a954b0b3c46244e9880215c436686870c9e1b1c168896b165a2c641d284e909ae14a428d839307420cb455281d70b5109662758a708423127424c825904212cbe1e48552965b0b4423b852507492cae06d818912c12c661c883f9163215c2594c4e513412c563b280f716292c9e3a780f70d652c96088839b11d92c8e15780ef04e9231e28a851107060dec4634b218f6212a43df4b1f918615c258ec8970ae12c6e20689cc96331b3432783a4939710044e54af9906a2be258bc82305ee215258ac76501de1a7a589cae30aae2b8c3f4872f0a961adc44b857108120fe42b786c111161f943ef86f709a62c462d288c4961f11745384b0d81ee03bc3544b0b86ee115a584c3850a252c1e320845f0b412c16371875311892c0e237820d09352c062d2856f0aea15642ad840911892bfe214845095fb174444482d703ae25ba57dc1c30b392be63888807118916960c882b8882316942084af78ec203bc07b801a95eb1024271856c95e70d9c1b5843e95e30b0415e83a495df07d43c64abb95760b6a576c36706da143a569c45f15a52bae23384a509092ba65308ab511892b9e3cb86eb0f222312572c83910161c544624ae381561dc2570ca890ac613dc54f40ab81561fd256fc1910b452b764c1812488d711ac1654adb80aa075c1104ad78a02286c42e41ab844206ac10f4aa3840a087a4c1c983043d284654c8aa309be18fa4cbc2050435264626f84d108ea0cb42d48393019e0ea2370c9970709190e2888501099915e64238019001e005c36240ab81561fa218bc37708a108f641786e081571cbc055823d0fce284429685610ac6204429a85470d821adc4538889062e15e456d87ab01c2190c32b8529037e07544ae87ef059a122218bc5470d7a199435b85d10d82180435a81ff0b0e20544c884cf09ee1e3c3f781d1130e1444518821b08f21fc428087e30402149454784a105da0bdc18b87eb08ae27a41d84a118fce152c36086b7114e22242e8858315b61eac07086430cae14a40df81d5039a2b5c4ae87ef0f1e1fb41668a11110e122256dc2b3121a1d420c3c059030e049a56cc53912512b5e0ca85ae815702ac11e4a11899e13e43f781d514212b56382864095a7071423c40ab8e5e02ac3d589230d8216d40708ab1114e1f943ef86f714f3289432b895984c609940e9889281571cbc49186c1111629e439789230d82180405580cb12b209d2568c9b1043525660df8221023a16ba055c5410b2e10ec49186c10b6a2ac435e86650d6e222430086b50daa1f9437b85a30f8a18a456880ab121b06242d740ab8fce133c2c285630ac2204419f85550dee1f942e085350fbe1d44333858f0a0e14143f8863f07220ea41668abb01561e3c27087ef05b624340df8a30815702ac040895904f12b4628a85111582141c2d185ab0be6192c1c28acf80ba28c410f81ab0409290e28a8a4307061702566c21b0042087a565c0ef01ee1b0a564c3f308812b1e21d85410b2d2b16022804302492b0e1b3836d0a252b061a1834107592afe16482cb0a652af61b3836b08892aee02a802b04412ae61bd83ff087d0d261d383490751199e55780870b8a199c3378433071e226c1d3834908252ade5578432956b0b0415e83a894a312945284ab389f21612558c0590322049a557c39107be0e9a556c43b0b2d2aae1c883f3085a170a49ac38f072624d40844aa9810e1704313859d07260e9c1d4834905b52a9e1b6836b0b1d2a960e2845f074214aa521c5150a220dec5214aa3953211f416a863e921b2434244423d847a1dc2550c2cd007d2a7e3bd800f0032005c34a423d847a1fd248ac195122929161be8a44953b17cc102423d847a1fca54dc5070a76163a54cc4d108ba11e254bc39107e60e9a54ac50509a21442549c67b0bfd08ce16e84a5090502ae100820f041a086c11981bf049209340558260952314f442d4a8f88f2086c22c820109352a36049808b04c12a2e45d8510951315842788584847b08f43f44a8791a609aa370c00f0dc129fe1598582847b1cbc11e8a6a94cb11ec346868b114e16cc137852912b927b6254845b0fe1261e2c384cf1161260e1008903820209e2452c657114a258234ec00f0d3916de0e689ec8b37184c2d9895c847b240c07085b7130e278c0ca81890dee1fbc3a881d513061e3c32b84e10c2216c4303888f0cca08f44a585150696166a530c0450086048a4c3c0e1095e1f8c02e898713061d440c489af12c116de48180e10b6e278c0ca81890fda1fbc3a881d51306154c3c783d30cae13843f18611111e25da4f1c7ef03aa18322dbc90301c216dc0ca81890fda1d442a983d30fc601744c189878f1e073432b85fd0441260e15a88148b6f2a1427c857f0c1a14b42db43c194c20f02481c59101c21bdc3ef87e50fda0654542890313d21fac29e8a65071e040c53389830fde259c53f49838a7a06540ea8983130e015402c85a30c5e1c142d0826f13c6182c10181ff05e60ec2533c195056a299a481c1950fca1f7c37b80e1075e))) (q (ReplayFast.packedGroup 6 0x23062838b368d27083413c418b837e09d2081c37d088902b63e28103015a1fb4141827f050a1dc43d5872f168e03843f440ad82061fb43e282850e5e065447581030fda1f14142872f032a1f8c0568b51075e1bdc3ef87e50bf61a1c349818b0fe2141c15c86190c3e1b5433285130a76141c1c1837b15fe147c2308a350b1d062e0c5854f0a9a0bdc4c28a5914a61fba056c7e30fd6040c4f480ad05da1fb437b87df0fca1f14142872f032a2304475498584fe1eac141877103aa2612460c1950a7a196c1d8842b0a4223042c7850513562cf2460c8c10db902b60c5810313d2153c2a6856b169a1fb439781950572188433d844508820ddc1f88321063600c43e2828300d602b457149e388ce0ccc27885bb94ba278c2414073810e16ec0394a678aba299a5a5c1d50fdd2d0e1c783b08c6f18dc35385128f271e4c2894b3d888a2c3e460867e950b02f40824a6b832e0ae2533c55f11892996236853293570e0c4d54a4f8a520eca452c0e11149287e0ea893693db0fcc1ff8a4e93c700f4173418b96a2062c3e249c986fa144a4b3c18f01ce0ae4469c8d304d9253e2708510902b20543c7480191120e9a0c5c18b14d51ff60e6848f913e09c4158c26504c603a4449418b82061fb40ca879302061fb40ca89ed03160ae430d861d0c3e21d42fd863705621fbc3fe827f0f56123c3f18a3b0fd21fac400838f14ce1e3a247c37d00ba144c520821f129e123c3f847fd895e128c3f187f106fa0174289821f091e253a158c4e10f1e0ac415a87ab0ea2075434bc0d904e1062e08187ed032a27b426786f70fbe1f942c3858103161fa41f8852d0a5e158c3a8842701b61ff41ab87e313c6259c25487ef0fe2141c29d8b0f08b6144c220838313d210bc1e68aff13921a5a4f1c27f0906278c3d549ed82061fb4532827f0f560a14397819513da1f8c50f87eb0fd20e3c0708a8514ce20541f883a70c9e19dc59e4a6594ca29ae142872e94cb040c3f6819513da1f8c25487f10f2622c24f6c19506fa1e4c28a48c191160ae232ec4910d2e1a4c32e86db07621484598418b8fce161c2c0841b08462d2a07fc0db0316100c46040fb81f6002c07f49878ac216024c2c7ef037e073452e84f90f1d040e3f481030b22154c1eb83d30e5e1f8c3e2828304fe1dc43d589850fde252e1688a64912307342cdc65709d717f451841038b36164437c855109d62d0c5a084f9094612bc258878f0fe20bec3f1877112761fac3f486f70fbe1f9444887ab05660a2c3a8872f02062caa448c1cd100218442d88a31169d20060e6894a89d7166c26787ef0fd213ac40082b1056a1eac3a880e713da1dc40ea82711122261a4f6c4ab16b61fc24c3c97708f227b43f148018fd21fbc2cd84cf0f1e200434688a714d6076c4a5c657169d20063c7894b05a21f8c25984a90ee220043f844eb96a61fa43f785510b36133c2c887e7102a160c2b1856110220d5422b81850572186c30f85d10cca252c4c382d109d5252e4a5878e96a71fa43f7859b099e1f9c20e8421082e1d4440884f50f1e2d4c3f182d116aa1a344a5c47d129607443d582890ee12d564538b550ee20a2414687ab0e5e03840ed827096ab16d445381d116561cbc14587ab01ce09c25a9c4b309521dc43f881d108b62d3423c872f0f8a1a3406d827f114e09c43d5459b8fd22d4c3f7859b14d616445aa8b5b0fe212a425587e30ee20b445a78a6581c229925adcb5108b62d3c0ea80e104e21844440888f0c3a11e4270878f056a29da2cdc7ef0b222d542cd87e316b30f4c2a9459b8b222cbc3f58b4f05a20e3c2cd875101b6226c32a85b516562d422cdc2b3056a1eac3c781db0b352d5e13888810c3a22ba5aac7e70b02161c2b18561083a20425a9c7e9130b26145a8c77105061f122cdc59b0cad26164c28b4f8e5e2d3614287c4930b16444c289650fc5261608c82170b222d0c2b582d30ea20acc21082b50f561e3c07081cd130a06140554b4b8ac220425a4c2ef11512d1e0ca805d06fa049c2ed85d90cca19dc289858d08892d162c88b2e96871f9c5a185630ac22d04408841d0b0d2d0e2c18581082e2d024c0c22113020492545ca8b16611e4e3c982b896831f9c27884f710212cfe233849c931b263415c4b3d93d211023c9c6650c3d008606e860d057200843c945d584aa175231ec149053917560db82308a7f186430e861f0d1e17643328491024e0c14289446390ea222449342d3967a188445741038bae22242ea81ff0b6a036c29f838f05de277444d834913ae0fec169810308c618f2281c4630a052ce659e868b167219542da8b2a96730b4406d83ad075228e41fd852503ae2ce259ec5dd165529960ea8a650a4e149447c826e967709fc3ee4b3988ee07144c84a6583aa299257fcaff09212c3e20180db0ce619d434788890ba20eb452f8a9713ba0e4c5874b35911622ba587c45b05ae0b5428182f10c5a16740e28a108a07125424882030a0527262ee867b024227242204aff8b8e0bc206bc05501ae049a26cc4d9161d245608188929187230c2ba43798fd21f943ef86f7122a2cd43d58b010fde12bc25187e30fe2155c02e87ed0fca1f7c37b83791116180445385a51462256451243798a76141c3f286f706f22bfc1e487ea966f242c45f8510960313740ea865710ea220430d86cd1601) (q (ReplayFast.packedGroup 6 0x22d423c85190a892f8e1c683a691b70b4446d4985880226125f0c1d90e092f7e168868497bb07a413a4bdb8c0208824d3c889134d2f66112824697af15a45eac14d05392f4e2628a0c93bf0e6c4ef4bcd8f8a15943ee8bcd0aaa15c45e8c6d3179f222c53a4bcd88021f425e5c5c50b9e04225c2c1d3038616822f5c5eb03312d764bf8976938711bc0f089c29033195434683a9103211ea5a4c94b16331d1c582c2850fb90fbe0a683ee926b14c4241419380b2064a46dc1d111b5234616089348a7314e44684aa9809e014424f462f86e20dd424f436d8802155c2b886c70daa2cc40ff838f0a7a10bc1d886cd0c9e0e94368867b13ee24a41b68045088210fc05285a30c5e141c17948f9956a2aa2333c4a511f10dae1b5866683270e0c0c948c79586231a4fdc36d16b926ae1b389aa922b011448a42bb86d627ea020c04105752b2e2af8b48926b011449a49398eb22c12055c21701551d56373875491bf0f3c49c455b8ab62c62454c8a911bd2aae2af8aaa8467119c11942f580920bd24a9c0f3159520463cc89528fcf1f9c4084809908620221adc5671709020e1ad808285fb014417e42fb80a20bea3f9c0ad0fe52f260db82128bfb17f41354bc78b56292a5e2c229053d2f0e00f80ea95f709b413580e315f52f063d8851f0f712efe26e8b32977b0ad427a8586928325042c24bbb859a038444d4b3f84122cfa5dcc9ad0a212cfe2538b3e95c3161c57085828b7713c42c0449988ce126452a8333098616ea17cc05105f12ede0ed84e1126d2ed626e87d7099e139452e81ef0f19147e283851e97670e6c08883c486ff0dfc0cb844697630aa40a48176975f0fa41e24bad8aae163a5cfc76301ee2e7a1dac56f0a420ed25d5c4cf09052ea6272890a9717030c5c548bf89ba100428888bf0ad92a2e2838a8a873b0e7400b4ba7874a03a416d4ba586aa0e2a400c18f080620025d1c4dd166d2e8615380ac973f1a6c0778762973b1594153829c97370fc42c14b9986b20baa5cbc501093d2e4626e8b6117212e562e8893697270bdc18f4b9189ba24da400c80108812e3e283884e91530cbc1b7837111520c6a5c6c2a70fe525860ca8960971705fc08b4b89801a084a454c03105d51d6e58b873f10961e044a5885e8d3b039c06c873a8cbb1d6c34e452588ce128c24e8a55093208342b384c3099214cc52e84830542031c01e82c88a3f0bbc29e842f0cba147c29288a88b93210c27884f7101105ee0bd85c8970f12b417b849e970b15942b4857897071e340e6876e8a93076c2a48945928a152a342c3a90a4a11da2a4c51d0a4e1a142a443f787ee10b42204b8186fa10fa583c45d160d2d8e32083fd87fa2d8a31bc27104d60344071852304c6245c2d0856f07fa103c31b4b7f843623c42a4487b90f6242a342c68508f12df62018644920b186c30e8875116a24141364b7b831a0ae25bcc0ad0a961fca5bbc18d0b45072e0e581dd0e0a16745bac0d104d92dce0ea847c96df1f9c20d8b6e96e3028c28a4b6f884620422acc0a30142111226dc55909b615ba0c9c193024a145433285da96db0b34029831e96d70654200844096d3033c06f859c96cf0fe44624b658a4615ba056c0ad0f892d8e2ad857094d315c42b7834d07ea1902490c4cf14b913a60ea82d1124213a2455c197118902b60568a68861b14ec2838b49061a2c444fd88aa96a709c413580dd0e092d3e38280cd04d90de626e81d5136617e443a85d1142609aa056c7e9015a1fd41bc8b4f07a20f245b14b4f86f22d3c1eb872f05061dc45b287e30fd602b43fa86f70fbe1f9402e80e10b362d4c09181c303a62ac448a4b4f96ca1f8c0568b4f0fe92d961bc80ad0fea0f641e98b638e5e1fb4451c4010df3038437c86d30d9a229c3278a0a8df3038448b8571144a1484451463789ae19021bcc6f90aa60a1439780e1015a1fd414187710df21bdc3ef87e516c61fc45b287ef12c61f8c2cd81c303a62d4c4b08b67030a19543278379114e1b341f8863696a7175c2ec88970c3a2d4a5b3c05d015a1fd437b87df12c2048c0c28379126a0fc41d34b65815a1fd40ea845b0cae184444784dd08f12d8e25184a90fde252c3f14b618d0e1b344854b3383aa11f44908b3294f3222c45385a514f123e62338aeb090606fc16688f904e12d261ca84310a7a141c5a44b5f89a62d7a38dc71b118a2d7e2ac856e96bb141446246c98d9215c25adc201092d200640086748df30a1439780ad0fea1bdc3ef87e504fe0a0c3d587710df216942d187e901c22d4c36988a716ab09b450c827096a7155c5a8c90b0ae22bd426983f916211be6141877104fe1eac142872f0c361be443a81bf0cae1fa231bc91714490c3602d83810c6e0c3205cc0b902090c36177830c969f1fac1c787ed080227a42ab853d0ae21b1c36686d103fe193c33d89f707492d360ea821a933f14ec283899e918313744604b3d8da6294e44588a70b4a294c0e981c315ff2bfc540826c95ff03344494a5384e209ac06e8a80946b16942d14a0184e2256413649859402150a475c53112f11be630f86650c36225c30c86d5015a1fd410b86f90dee1f7c3f28557121616542b884cf069a134c26e843b0fde29743f8853b0a0e144c2c7837707be231431f809b070219b43f18433095e0f4c1d7848b05fa0b84142806b0641) (ReplayFast.packedGroup 6 0xdb443141b5896e0aa41138907138615dc237820d037a079410381330ad61ef43db876d09ba06d42ab85930f8214d450189850e2e0fc43dd829503420f5225bc2a9044e11bc10681bd03ca081c48389c30aee12dc4bb87bd036a1db24bbc4b70552089c452846f041a06f41228907138615dc0df8207026625dc331884d104a166c5824b6191462c16142874092ef1bb44bb44b78552089c4528907138615dc10384b7160628145ff42e98f7a155c17448a5844e11bc10681bd03ca0aa41038133120e270c2bb8bf3030a2c145b082f9114a1a4c0878294914b089c154824b099e11bc10681bd037e081c4524b61960a2fcc0c2822713860aa412584cf120e11bc10681bd040e15dc0df8133093a12dc452cbfd050a25dc45286671099229610382a9044e11bc10681bd037e079412584cf17fa25dc5b28741114a20924bbc7830efa1ddc5b08976960b0aa4113846f041a06f40f282071386092c37f8b0518060bdc250892f0a5e237c14a4c0397e6089c15486ff022f0054349812d022d2ff611382a9049611bc10681bd03ca06fc10387bd16ca1db25f9c2a9120e089c5f9835f0e2d2fce154800d044e11bc10681bd03ca270c00a817901fa2e560948692836b270c09981bf036a0794331824516ca133c15486670f512d96267822705521bfc5828b650ccf089c50785550ade2cb436685270d0e199a5b2c7b70f6225dc346860114622d76142872a960b0054254849d05ee1a4c14281168cc70aa411389c303ca04cc125866309ba2c145ae87b68c8714f43dc42e98f6e137400687b105d225dc00c86870ace1a9c3214b5d891a07840f281bf140a2ffc1428b0309522c845ae84c2960b06fc26e8a0f0aaa15bc59689c58d9a149c343847891cf155414d42e98f6e137417487b106c625dc1f888e68cc7079411389c30552092c0da8133141e159c5ff849b09521ea43e887cb05a22efa099c2a9044e04cc14d464d948e287a099c00d120e193423f82270552270c331824703ca2d94438801506b60d7c0998179160a03f20b2c3d708a104ce15489c300260034483864d08fe2d9443882270cc6091c0f2835b06be04cc0a3814106aa159c4e287890f8606c40df8577173221ac42984cf002a05945ca8747129620ac5f9887303460f4c12d806b063a15ec17b850a97e71e243e1886b10ca16545f982790fb92fce3a3894b10560384080811712e628842eb886f0ba2287a5cac817108a06a400989c103420264432825b0a02142c288848d0d461abc3528aab0c0217445088be7043504ce006801502ea05dc09980fc8cc70aa44838227138615dc3268b6508fe21c4267824517e621ac154866316932cec3e1466383aa089c507852d037a08043ee8b4d041a17e45ca886e8c9b2d941548907044e270c2bb8015049a06fc0d881e503c22ff44298721108a205c43588710f861e245a4886f0a0e1f7437f8a0f04f214bc2aa82850e8e045c070894b075e20ac1e686630bee1a3c36a899f15360bb432646638a76116c1108adb00b2198a5a4c2a91386089c1268bfd16ca21c4483824b036a06c400a8b49180312a424d849d04a60bdc1cf85330ace14325a4cbfd0552270c113824d03c21e240f287c3120e15dc435885310562d945a4887097ff094c2864bfd8552089c5fb4bfb95e203542ce4a9d953a168a5b2c2a9044e2d945fb885296cb0aa448389c316ca07940f081b10a82248c35a81ff141e1c5c2b287dd04f20a540808129021e04b40bc885d083e2b64217886497ef159414d4b658552241c11389c3049a133c23f8b6497e71e2437f890096cb14d42a286bd0cca1444283886f08de06f410687dc9387241c15480810e2d081e10389c2962f1bb443dc87b1245240600989c504be2402333c24b048e133c0df84788afb21a426e88708af70c8c18e84a905f915de0f383b5049915ce2ba86d3114e09ac2b987d689871cac3d88a310ed90ed627983b48903217442b8b9110b111fe27e84f500310ed627d8018873b1e043bb877f0a3e1e120fdc7830f122e443c240398a9e0a0c14281fb04fe296401c885483f7128c13f87bb0e7e0bfc233849d09362c5c28081fb15d6121c267884b059a038444d86510cca14420fdc4a308ce126c0fd85950986120427b850d011a0e2c191802f00d507ee251846705fe127458b827f0f7607ec39f4039852a128c14787bb0f021cfc41b8201009e08341da8865073a06fc3dd84670e7e20dc5ab8761007207ee42580e1071e199a01cc57709ee13e4278857d0af614cc0fd8039006a003c1f58176873b119c57584870aee13dc27882e10a660e7416243b58946119c1da8aeb090e133c42582cd01c2226c32a864f114e1b345b2826c876b128c23381bf17fa2fec0df854f04e2182c3098611110207fc2d985b10d9a0864029811b08fe0c7c24182ed099e2fcc1da447f837e11cc166847f1096226c42a8a31032220d4388821b04422fdc02a8861040623e25fec60d17f703844254b5781b22d5a5fcc3d107b20be25fbc3af1462086c4118b17040212a424e4bf58b020d742c14bf38a2e15ba054c17302ee02a404249d58666275248bc875112e245c1364bf18b462fbe0718704920f0aa40a68569120d2fb607083a695fb037c57e4beb819e28b25f4c5651512161427b8a6c91e3152c4788a3097cf17c41024be58d0e)))) (q (q (ReplayFast.packedGroup 6 0x7345ab40558f9e15043f9821706f212340b5884701860a1439c8223065e0d6c38183650d5e1a9430486010ba205b40d28055087a1e640e6823705762d5c039443d8556160426784f9143e20ea15dc4e70629069602c870a82db26cc110883b039a1e6415588d482d71f3c1bc853b0a0e1fe43818365166e138c269816b0a261abc351888b16221c2a0b5c3790a0e2e8c41d816b07060e0441b8965103905ae1bc855b0a0e2cdc2728799174620ec26984e3099e155c29d87cf011e085c04b82610ff21c0c1b88365012a0dbc1b988c5087a163c21682bb106e20cc1e48bb3050a11542278681034a05b40b5824e887b1c0c1b285c50bda1fe436e86d91116229c3008897057208840d5857107fa10f40e98aff0331156e2838b3709a6138c2ab853b0ff21c0c1b2836f06e61b5c46285ab0c961a8c289855b15361b7436c888b112e0ae42b88185087a0fc422988368ab710b41c283070ab620ba351c5570d461a9436a88970b1e0f7c2b846d78142028c3c943798ff21c0c1b2883f096a20ec36b8557177e13741bc8b2d1342008c38280a30b451b5e41f84b5107607543e78541066a0cdc19788470fe60d6c36b865d16ae1c2e14287388daf12d43fc87070e060d9404a808f066e0cbc15682530c7a0a7414d85810b0620bc41b81411286133c27f86d70e1617dc2fd89c395561a9c521470b896a20ec19789b3169a014c100870b0c5e12a417244b5894612d24c2c4df065901ae18d803100d525de50c865692932da42e04937839a09c2483c421055a161a340c1f703ce1a02480c7f90e060d94473c8e70b4522f6124824f00fa1b5a38bc097012a0cdc14d829d0462250c0d982748dff29ac2d1405780ae2a02331c057044118160fa89b48af7065c2d54407880e27322bbc1ed0066093a061c565066a025c04a829b05420ab40a780c3002a084c13c450b8312188a25ac37106ea274a240c60504710c560e6823885fb05d40bc814901ee1a0217cc42308360062174c3f117da20ba12dc335066e0cbc1418a6c84a716442108582844f13845318bb6842b2edc34386a709c222c2103c3d307920be20dec4a9143502be0fd8207036a1dbc0fd8245036a1ea40f28215136a032c154828b044e270c12381fb08de081c38b825b062a198c05781bd04020d5400689070aee2e6426781b50fa21cb42bd87cb141e094c5e687d484b70bac0fd421583f606d4103846f0e2e270c11382a9042a0794123824d0cc60d74059817901e60a4a10ac1fb048a06d43d441fb8552241c11389c30aee04cc38b833f042a1bfc4808a0f0a5a15540fd81e5049a09fc33181bd099e026c100835309020bf417486a30d1e096c47e88690a76124a240c6c10d6e1af430088970cca087c2b685110086141c427880f07f227ea1a9c785117a1e1a17ec51105d3141c12dc92310d907ee09982a9044e08544e187170dfe096c50785550a5a0a64483857712020cfc4bb894903f60fc420f835d06ae0d4c12681b104f20ba4142850b126e15c436988a70c0209c4110811d06be2e443a142e98ad606a425a8295021e04c424082fd06360ba42b886d30d9a222c4538601116a0ae4138826b0442007c28e826501421514399857d151621b24a4c2270552003448389c30aee04cc10a86ff12021c5c12d8977141e14b400a81bf049a198c1ae80b302f203f4142894892ef1e0c460878492930aa40df824d099e229448e88bd91fa22f435e41fb8ad607ec49b8013129205ec0bc80cb0c1a09c430888810b621b34110856f0ae22d7c05084dd15ca0fe4426417b82f6094450a4949801a005407e850b030a05e2285c50b126f1ef45c887be8ccf291c49b450b8c1a0ae430d88970ade13741afc84d01c21d0212dc2a90026089c4e18717042a1bfc199850b120204cc2b589070aee091c1af81bf036207940fd827904b625240bc818510e6089c12381e50496133c46189770802213433387b692ef089c12381e50496133c42f86670f7525260068015025203f2473c26b04e212de0748704842b0854154822713860a640a389010edd085610b82a9044e270c25b81e5048e08540de852d053508561288214896f0aa44838227138615dc25b87d703aa1ea225bc1330552270c48382270aee1ea43eb84dd096d1c5e15489070e2d229643381d50f7d198e12381bd04a209822bdc05d05a2087c2fc88890ba21a12175c1b50552241c11389c30aee1f5a122c1b50552241c11389c30aee091417581d50fad0bae0da82a9120e089c4e185770fae0aa41138907138615dc09981b5048a0bac18a84cf096f15cc59983d504e20e8c3e843d58c22220444786cd12910c564e18227055209340d8866285d71f6c3eb84dd17ca1b34473856e84a70f4c2548322848b081c3b781b5840e11bc09982a9120e089c4e18577002a083445284b7036a2c5c6008786836b06d425b82a9044e22940068907138615dc237820d037a06fc1038133048a213418a8869146e12a45b0825317fe127442f826106660bdc1e980af016a0bac2bd43158aae14d42a2887b0d821adc26984e31116180444b82b9044215c4050831187f22b92122c1330552241c11389c308de08340de88a5048a198c25b81bf002a281426e801917fe2c0c250831105ee0c541b1839f07e2107c29985550ada1b3434388b508f214642a2885110b6) (q (ReplayFast.packedGroup 6 0x174227449989320f241e6884b1046252c42f84670946121c0df859a86170d9428d851d059a0c2c25a83c9109615d64ae85378caa229c51244b58a7a126642a820707a62124410894b10ae0dc6251849886170b341b2853d0a320c2c42a85911192154c42b84a903aa11ec410897f14610c2e10b811904ce0a3c16683650a32147425a80e10a6e0c2c52c837110bd0c2e28d882300ba252c42f895d08ce128c4f1865114aa18e4176830a8a6f14d42c88a2111920b9447a850f8aca1fca25ac2cd06ca146442585911442232440f884d00ba07544d9897f08f5103e08c821704ce0a521e0c9b1043d0dd629a851b0a3a0fc420783c106ea21421e0c3f106ca14f428d851d07820fc428d851d07920dd4424445390e221941e4885c881f0fc428d851d081e114c1ba885288a70fc4210853b0a6a114c1b9876688a716442a9845306e61fec3ab445380ba114c42780e113a1114e464844f042e0dcc374444f8a3a17f4110440f87e20d9428d851d0783212c1bac0e1136d0dce28e80d911a622ba1b8c1d504de29ec3084365832a14ec08c85170a3a0d940df81d506e20dd41b989470572133c30d887504da0d7c52e884e86eb0dc429a885086e70dc429d884f06e20d940ea884d039a06fc52e885309f21e6a1b8c19501c20d940e981d50a360cdc1ff8a750c36187431088890bb219ec4ae8ac512c228cc55e82db0c52168a19bc1950a362fb43278677066d0dbe2c586c886cb065419a43378b16110219ac51d150e0ae2197c5170a3a2cb2186c79b1566213217ec44106861112174c5cd021106b6277851080d70b444ae405580aa06b4421853b00d506b629a805580aa210c0d6854684b725f446c850e80d720fc03587ce80ab096c02a41ad835a1ed417487ce80c3008c03042e984f60152121c5970b0106b641780550f9e0a0439c80e10d6e222436088a711161fe43818365144a195c29481ad075200ac0ccc5a515fd015602a877a82d714dc43f406b80aa1dec10484ab0c5d0156035855700aa210c2b587f90e060d941b783730a6a164c2a2887f0d821adc27184d31116225c15c8571030a0fc4229883707ea22aa081c4e3081e15d204bc4cf04750256217892880d7211c02a88430f9e02542a586bd0cca1b04453888b066e0cd419787e70aca040c14d806b0ff21c0c1b285a5115e16bc2d1865d030a108441780970f6a289450c8900812f159404b83370b0a133c2888507107e05ac118824305f905ae1b88375037606dc250409580aa210c49186bd0cca1b04453888b066e0cd419787e70aca040c14e806b08760ae404a818d014a197428a84211359025639c83350ff21c0c1b280950b4617142e085ed0332054c0a780b704fa1ed45c28afb02cb2fbc1384103866e0cd419787e700aa210c29a87f90e060d9415382ad05561ed432e8799039a1514360888b114e0ae4138889f031a2fc2035c055106e0cd419b832f0b2e1f9c2b28165053a0a6c081806b0f69059602a8843066a0cdc19782ad13261972081c0551086152c36088a7111620dc3fc870306ca0ae40cb85a3105e24040e980e3970a1c1406a826c811f133c2c0406b8aca02542c185810e2e250c12089b480ab1f3c071816b0f6a01542a082170ff21c1c381837106ca025c04a808f06e601ac5d98165105e1ce408188370b22211c1308b01107612d441f8507166e1fcc26784e50f321a0415488bc820701ac0b2873906e20dcc417843b00aa05ac3da80e101c6150419a8375168e165440e87f3079a0ab42b283c307820404298838d12e606f42eb85db107e2224332850705d22ee2035c833050a0c3402a82170c96040c40e806b0a9a22a2035c43b06e2023c1b7844f00d623ca081c30d085e0a1408187388c97153c02a44518aca1612081c195161e040a186c64b050a1ce40b587b500aa1fe43818365106e1644423855708a20f4c40e882f1602102441d84b5107e141c18686d789a62cda228c16b0f6a015441b8591108e0fc407181530ff21c0c1b8836506de0dcc22881850572186430d86d51112225c5af890b069a137441d84b5107e2a6c1868431103a10442578bbb0635192e0b587b5050a1ce402a864b106e164442386f9105d192e142873902d61ed4217882f071e2fb43278677032a110231bc5591189156e5a68ad30409113e25a84af107e147c40e416586e20dcc1e88a0881c70594440816b0f6a113c0e9855b107612d441f832f066a0cdc32e80e3108e1fe438183650a0e1f3c59b84d309c60a1439c88af01b2186c13688970e0a2d8a0b2c32f066a0cdc32e80e3108e0dbc1b9861d0d9a22bc15c8739030a063c41b816507e227ca227c16b0f6a0cbc19a8337089e19722adc16b0f6a0cbc19a83370cba038c42387f90e060d940ea84dd07aa18dc4e2826a81c70cbc19a83370cba05ac3da80e3107e12d441d81d5089f2d5c38587ce81c701541978335066e19742c88837031e0ae430f86650a82141c28887f3099e159407187990556109c2c240e380aa164441b816b0f6a063c15c861f0cca141c289838313921c0c1b281cd0c1a2d5c4c685a301c616e402f443d871e10bc400437989ca2cda0d2c24104e905b60df898c80ab01543da816b84fe1f3a02ac3790a0e1f3c2a08335066e0cbc3f9816b108e0d6c142873900aa1444267858105560ab43cc865d0187) (ReplayFast.packedGroup 6 0x247401c87450a7a216c087875b8a3a09ac30885b113622d32383c8630a7a00e43a2871d102621043ad88cb0e0d1d6e431853d10b614ec43680390e8a1c7440988410ef61c1e41488510eb61c1a3bdc10f05ee129438784ad00ce022c4794717855a1fca387c94d164a083435d470b8b62087a032c06500720a1439387170e8e00e414286df0e621cdc19787410e760dd4227c1bf14ba133c2c48b3686eb14741ba826b066a113c1fc840911020284366871a80cb1c2c01c85190a3a0a1438b853d0e7a01945a2873509461d044ff826b0e7618441688a7a8e170a1401c87170e1e14f439e8a210e6a1cfc28e870b13fe09ac308875b8cca1d6a385c0390e161c5a3adc58913911c2e25180390e4e1cdc39886df0e7e1cec29e87070e161cf239cc53b0a7a216238bc53b0e851c3e01c82850a7a1cf429d87430e7e1b7c39887370e4e15342a785190e761c1c2d8888f0e161d044ff89b308f6014c16682d117261cd2385c73f14b21cd41be8a408e0f147430f861114d609b413585a301aa2e12381c4fd08461142365c01100121a7a340c41b084629b230bc25f09fa185a329c41b08462022328c4fd1011192e27884888c73133c272848503de1e92317c2ad0539183e1cd85328bdb003c00b80190d4116de00b800f0032006a2d6c047153915d615a8ab28a6f212c210875c8a1f160c27a84eb883608f20b8c3f102e1132626783f108a1131e4ed85b70ed50be625c89aa80ab015417c40af80aa02ba0fdc05503f505ee02a817a85d70154175424580aa09120dac055036911fe02a847e876b01541da413380aa04ca007c055001d005e02a8016896b0154387401980aa0062256c0551375126602a888688ef0154365409980aa0262229c05510e510de233848487df05bc0bc83e702a10e1e1f483be86e713ec1b2c1f705c6122a18dc05507ca005c007833d157d03fe02a8a050e1e003c55f406b81c225ca01cc0ff0a6a00e43c3853b10da14f442d87db06e60c6c41483ef10e2146c28e8387144a184c2d9806b10d2129c1b244358ace15a440443ef8a6a1fcc29a80ff00721e1c3ed83870a7621b429e885b06e60c6c414851b0a3a159451286130b66257403582cd10d2129c23388f70a660e642e4431b841212b41e38b2505ee24ec24e846d08de202418d86ba86e703fc29a886306e60e1a1e4c59717350e1e29a885101ff0fbc07f853d0fa60f241c343ef81fe00e429e83ef07920a0c3bf43ef850600e43c0803906e61df207fc0390a7a14ec28e80ff0fb21f4c3b787d109560fbc5a287dd144a22043668bb512150fbe07f83878fa21f541b9c51d032a0cde2d68a2481ff00e429d84350a7a00e41c380ff00ca0a0c3be833700720a0c3be80e101fe114c3c484370f060d962338364866f1ddc28d851d0b2223243c1853700d503fe01c82830efa1e0407f83f1066d03fe01c82830f021df428d851906e60fbc25184a9086e01ac1688651111e11dc376878901fe1dc21b9c03905061e043be853d070e154c2ca87710aca126407f84670a660e641b940ff8eee0df42b2851b0a321e0c03582d101fe19443a4888f055a26b423b43738efa146c28e89e3153e13dc1b9893489330bdc24c853108da23b41de827707d2127c15082570a19126617b81bd14aa1274264827705420fa44f844538a3a12642558452893314742a982830b22114e3c484dd04da194c485444b8556114221bc4ab09461e0a21ac2830f090fbe25584a90eed0e1e3bf82830fa50dd628e860f04d50dce166857486bf06fc52e430b8a32138453840398a6a00e442088130e3a0dcc428428f865e21a201cc35f007220e438a880b06e6213201cc28f00720174185846709460d9441687090ffe113c0df8a5d099e2cf448543658a3614740708a250c2622042d986cd0752242c1668baa851f14ec14740398a7600e4147c83d101e1c641b9884e807314f401c88030e1a20c41b98848807314f41b2835f0072085c08c8267051e019440d87010fee207c1b9c30b0a2e147451288810c3a1b345a8406589522cbc1e48b2506e612a4032437380aa0f2417b893b0952127c496849d098e013423782cb001e0c6e16f83870635019602a82f714b62c94027820d041e09dc55f89f1086e112c04c8065064100e642a87d51046217c1e6803911910d7e197830b86ca14f429d85350a3214741ba830b0e4621c4432885d10de1f7422983730ed20d7c1f7826f09d6184441585b1111e0bdc3f9840f095221ac4d98b6d08f5103e17b852487df0384429435f90e206fc0ea81cd10d61e9c52e84f309f615e421a839907de1fca185c37506ca14ec207830b10c216441af849910ce259441384eb06e607343b287a3056a13e42c344998a760c2c1af836510c2164429a85190a3a07541378611111e11e4267850f0afd0d7e070884e86170d9410b853d0232147418584990bda0d7c42587d501c212d442f875b03aa252c13788230c2212a418f85b112e912d652c84670946121c41181bf09d50d7e02a830b0a7a0d9424c85ed0232164451088c9096a0d7c41283730ec613ac2db82b5177a25a412985870ac611fc27e8a2e89d71474275826e896b164429a85190a3a075425a881f01c20dcc13787570c22223c23c84cf120e1fca25ac1d5096917b61b2853d10aa1644464855310ae12a40ea8821096b))) (q (q (ReplayFast.packedGroup 6 0xfc420d84230282003c55584b90d160e3455283a485bf159444f826b037e075416f80090f2601dc3ad817908ce0fc43cc42df8cfa1a6c173846705bd221e2b2876d0ef21dcc37387770d2a002400e879300ee05e40b783f10836108c0a08a9f155612e4236868b0f320e340df83a504d60b3c56a48798fea21ce2ab89ca908f1eac4ce87ee806f09f401b484386da20aa01bc281050a00da3fcc8210ff21d5a41fc77f0efa1d243fcc42f0ff120ee3bf836d0ef9083604d809880f31594057847700f203b4106407980f2067c0578565138205bc20d842302920e7c55f868b001d20de0318098906703b407886c4905f03b407886a08fcf03b407886a887c7042c0a480c902760f8a01bc03710c6216c21787e71046216c274c85106da13a23f3c863006e216c21787e710471d9c3fdc7c110a21fe61c7851c8fcf04d43e080370fe60f6c431878710b610bc42887e710e215943fc871f0ff61e9423b89c1140a194a3fdc85110b610bc38e881310821fec08089290cbe07fc40ec88b14d6123a3fdc00b0fce21c42b2871f02761e4c03b81790ca6106c1cf868a8ff31fec3fc87a48ff71c7c05784770d76067c03c814902dd1fe609882ff071e1c7c38e8813108212343c9809b091e07fc51f83b0891f0734305848e8fcf216c1b68850806f0f441e787c110c61e1c428882905d604d401b42eb85d61d9c0c780e708061fcc3da887105562a0c3d247b581ce155c4e7852913490bae17584e98e2e21c2175c71d1026210420085570ae21b4433d837f0f9e07343d2813985521fca01bc3d10f821e1c43183cf1052214438e8813108200dc43884010aae15c436686d10c9e19ec1bf87cf039a1e943f982eb02721d9a175c9cf01ce238209cc3d1079e20a4431871d1082204c428887109d20bac1e8886310a221c420083cf1052155c2b886d10cf60dfc38e8841102613a443484670e3e043c09c87b50d7614bc29e47cf8aae10042b886d3114e239a3dac10f0a660e6c244c693059104e62ab84010ae21b3432786d3114e1c744098841003a1fcc09c8435837e2a04135413988ce04e438f84350f3104e603f82e3007e122409c835d02f11e662998793071a018c03b8aa107491d6e0cf875a8f271c3c48980988eb7018c03b82e582f200fc21182e48e1f083c13c403787a21e1c1e7882910a2218c0878037073603243f98565029214cc3b384670e1d00de1e88787021e1d6c01b86930d750e2602a8172806f0f443e08863079e20a442880370f4a0e243b387f30aca1dee387871b8b2e2352387c7c101ce21a448e871b12e10e261e887c1006e1e9403e870e806f0f444318851039a1e4c1e88863079e20a4428803711b621a201bc46707a2218c1e788290b2e0df43bd806f006e1224267887907111d6e1e887c110c60f3c4148851021e06fc34986bb006a1d6c0fe85970ef61e4e3b3818f01ce18323bdc3d1027605bc0bc83e70ca617244c3475b806a06fc43181f710d21c3c3b3897101ce1c6e32a88a704e11c3e387813b02f11c3e329856109ea090a383c39b022203241f48bb286df065428b840106dd0e1e1cd8111070e0322345c56114c90236237808c8c870654018876d0b1224620bec4ad078606040be816e8bfb00c4321453d8292032228ec0e71001132620b8a6c80f701ec0bc432f801e0064197449f8a961adc44b86c1111629ac38d445794d62312227c42313810e2e01d84888713133c28a433d81e2018c0cf813e81ff0cf407f40318a6a00c21bac0cb13490b9e173808106ae05e21a8c35708490cd629e885c865f005c36143218556160218fc50113910c6e07880ed0d750b7e27c8488851f028410f420d81e22afa046c20d093900e60348098806300c43ed80390e5a0a34097876f011a147425184a90fae1f2c0ea87d1123e1e62046c76f025e02340328b450fba0cbc3eb844f0f9a1f1c37983750fa104be29d87d8811b1dbc04687d50a36128c25487d70f960754197837d025e1f743a787d105a2236c3cc878d0d161a1c15a85b30d4e0e9428a84c901590236147876f00721cb403287d50dea0c6c3eb81d5011a1f2c1be87d105a21e6434586870c761a9c184877b139104be0c78334811b0f4417b892d093e1274086812f08da11bc4718321063e143416f808d07150c6e01c872d00ca0f442a985950a3a119c4a68350851f1dbc28e82010636128c147431b84021dbc28e828f04020c6c01c872d00ca0f442a985950a3a119c1a8c0ad0aca14cc3ea83990fa2278c536896709ee1d3c156868108a10c6e3b780650a3a2944147c7d703aa17f45a640658a7a1f4a018c03900620a0c1408744806301943c38707063621c4018828e816326c410c403180ca1e1c383831b10e2164c3ad81cd0f4a06fc29d886d08ce00e43a2853d10b60f2c08785170a3a21444e7876703421c3c3c9826d019604fc0588457083e106440484f3091200c417340b18a2e0ddc05889a10712133c1a884888f27184444086650d9a27cc2c483f11616144a387c467094a2554387475b80721d1429e885b021e1e4a18dc0390e8a14f442d810f04ce0c6c434891d0eb51e6628c8a4c863700e43a2853d10b6043c29d886d0f2607343d284f90fe615941558693140a161420e831a8f27147413586110b622b42383c0650e0e1e1a3bdc2ed172d1c1e383886904ce) (ReplayFast.packedGroup 6 0x7fc217898f15b2110405c819705f1015e09d8135006e0f3c17d854100ae1db43be8b7d0e9209a4173898707110b9e02b877d079e1db45be874904d204d401b82fb0e0e04ec34a8771110e25d202bc54b0d82222c1f782e712fe159444682ab11b20f3c3a680570eb90b9e1f7813b026a00dc1e7854b0d82180445382fb0a82261c1738389886a0e2413c81b908fd0e262978561071111fe299839908fe090a1c4c3c507d20e224c3c565055a223613c81b705350fbe09a8037079e0fbc446897f8f56235c3f4488d85f61c1c2b282790426024c12a82a107d222340a7497d8e9a1d4c37187590eba1d5c03f876287df04d401b83cf05f61c1c4be813b026a0f3c2a586c10c02229c17383ef086a01f43f04435879e10d21f7c3ef04f2024c10942e784d20ad417387b692fb1594156897584f20a6c4b8c255042525ae15c832d031a16aa4b4c2a70fd925862178ad8812b217404a885292ab239c3ae483b90761e2201bc27d050200da17cc5c50b9d01de2a386c1114e14a41cb887704d6074c0e180ea806f00dc03b82f9109503463b080d10c8a2ddc3114645970a0592068c26501a221da17cc7bb0a8e1b04453878105f21d8432280e707e21034138886503aa07343f6856510be1e7c4a5c2ab15650be63dd87810c46054c2a386c10e261adc44b8609114e1c444038835023206142f5809b013e1fb417c8865139a0fc420483f911061e7c50384770ad216dc04082a9026a05e2441c1cd113e136c138826304ca220a17cc7130aca0ab423b829b0f3e088c0e6823680ef00dc246811900ee0bfc1e782f90dde1eb43d987b90f6e10bc49ac38f0a8e1ad435f81ff0cf6246456c82f30c5a18cc2e984bf125a065c480492d88820bf41f9863e897f1b542ae8b31097e2a1429542f980ee0f3c17f8037091a046417c891f885618c64c9875c8857151c35a81ff16fa18c43af42f9806e01dc1e782ff091a046417c85470d6e225c360888b0d6a1b542158849105a1ffc3848853085e2734485831f863e2eb2215c5470d6a07fc439863110b90be603b80370a8e1afc33d86b503fe0f3c17f848d123e21243ff87090efa1fa421782ad0aca244c212879b015e24443f388cd1382026c1f8841b0846240421f823d08560be248fc0370a8e1ad40ff83cf05fe123408c891f0efe18c6217891915b20bcc31880bd8172041405e8876923f0f3c01b85470d6a07fc17f848d123e188c3318197120224643f5491f806e151c36083cf0d6a07fc453848d0c460ab433182ff032e240448c87030ff924662178b428ffb200c3fe490186d228fa3fec8310ffa1e72381c5650c5e053450387030bd922f627e84508cc7011402489d70e1901de01b80770cc622f247ac7c3080e1d3245ec9930ea61b8c3ac88bd0ed123ce5be88e790e61da2331c077006e198c469c9930e99198e4698077006e198c47387508cc7046415580570a8e1b0430088a71116198c3a488e7831e188a0b2c16504d5198e47381cd113e0ae4138826304ca063c3ab87530dc6198c07540578a8e1b0430088a70a822df41ed87570e921d4c37187590e96043c02b48d380ee00dc46989930ea1235e5be875091a701dc01b88d30e9a1edc3d8818f0806235a469c5470d82222c2b288d311c1239e4c9874a91c31d7446cc18f0571234e2a386c1114e1adc2a0848d16fa1d5c3a487530dc61d6403f87630e361d2c0e6889f0b5e2dfc131819715390c7e1fa84050976115a03bc31f00ee00dc41687ff0e12214c45ec9cd093f0fd4202849e87c702bc3f383e302f222ae03e86a88fc70fc45c0431f806e0c7c15a82ad086b1eac2a386c1114e18043b882e78f1e07343f1866305cd0c7e18f80770fd10c7e03b87b7006e1df42128547137a0c7a212c5470d82182445386b50daa15940a981cd113e188c1388523032e2a9c14d8223062a08dc1a780250e1201ca18fc565122604d4098870f0aca207c466879b1382106c211823d0dca11b427a831f099901de01b854107b6043c03b826906af151c3608601114e21cc3e1878910561fd44228721102e0aa43d38057839a16bc44f80b1032e015a134c2b5055a1eac3b885470d82229c13485470d82229c173c7df0dee1f943c785af113e065c540426983a6052e074827080ff0b442e8888903aa0b9a03bc135006e04ec09e814b10f215041ed810f0d260f8c2a083db021e1c3c2a386c1114e21cc3e188170e42211439186c500ee02643c9814706b601fc0b74077803a026c03b817902de0f9c2128357086a00fa0a5c0370a820f6c0878693006e04ec2a083db021e09a41cd868b0192052c00b842302f20d842cb858684d309a401b813b0a820f6c3b888ab110e1f82455c54111521eac423c5470d6e174442385270fc61fbc0ea8a4c9153119c29983991682090a443c5630ac2003c3ccc423097301fc0bc4269827600dc2a083db021e159431e869304d10b9e23d82df1472117422f89ec85bf0b442e8888913f225aa167c4f1048509a62b285470d6e22243608601114e1ad436a848d110e0b9c16f85230a52098c1328aa70f32002400e8793013601dc0bc816f07e2106c211814115e218541d2800f155609a425c82cf0e02224a167c263059e19042f98705040a010c10e4799957e1d6e027827885cf159437787ad0f661ec435580090f26026c03b817902de)) (q (ReplayFast.packedGroup 6 0x151c3f941718d821adc4448085119e0872042c487090a0b3416e83b5074a02140b842f1806e1234036810f10aa0c644bd84ad0786024c1f4827917920a8417888430d6a2de2178c2ff05e21fcc1b480490b8e151a467cb4b0ee10876300821d0ee1171e360888b14d6171a42ac037021e04fc0cd885491970b1c430c20b04f1216642186b490ab061425682ed10a9210e283884290ab141c15c8619108709e43478b5a80db043c17d84ad0126022c0cd813f04f22e2403647e38fc6160a01bc281006d20ee5bb82b8903b03c440e4831830a0ae240ec0ed00351fe6439885c8f3321cc41945ed855a18bc14d814d045608b42f687990d411ed642c842f15b227642a346b987920e9a2a1c8d70f550e763df8b7d0ec9015e35c8542806f09f402b8037050a218a068c40d0f6900de02b803701a21f043df83d107b22f02068c057006e03441ce828510a10e763fc83d110761fe41ec83d1073a208440e884290430db4437481d87a20f6428f839d8e1a20c4401882110ba10041ce89f28ff32104409871d0f0e21c41b68401119627cc414839d8d9a1b44327867b06fe059e3e785c10b46070c0e98b8517f60e4c4d440d180ae00dc068878707a20f641ce40d180ae00dc0b387f9119e21441e880d08643159419047f9880e0f441ec87f9103a10bc1c7851d0a3e1d9240ec75f0806039c175861b1339101e3b3818f0806039c1e2c8ef05d721d44448a0a82cf015c01b82eb02ce233c1e283da82cf0bac02b840707b2232c27487f311960e3c01b83d910da1c744098841023200962b2808f0f4a18f4317829b044616fc012848f003a0fbc35d4025828207343018875046e0c541388025099e032c03781670b0916fe36e86d51039123e217838f0c36196415c8929032e123c2d185ab0b9a1c1425f80b9149626da037c1cd085e180c43a8237062a227c037834f0a46098c1328179166216a41f885090b7e0cb2047c56510da165c46a808e880f0a141ed43e384aa2f22175c057006e0f441e7882910a20bac3f983d1021e15944de43c587a2233c068c849109e147c40f408f90d2023c32640959382026202bc057006e02543dd8835100e1c443c088650a8e1b0445380d10a8e1b04300888b139a0fc43c088610e2220d408c815313a21fb43cf82a903f60f144258855106a1c442a381530aae1af4332816b139a0d3440383e30b1a101c50b85ae880f17ac31143e3939a0fe42a386b50daa07fc2ab858f07c624a21e2c10f079e04ec17d89750a5e04d41e283e902e5025602b809511ea23cc3ae840710a5025602b80950f3b1f0c43987b6812b015c04a87078f1221cc3be412b94d2173405e40958256151c35a81ff012a1c3421789a4812b00dc02b812b012a054c08c8404893f127c4f945598ab2088222bc2bf0582200c21783b0880b151c35b88970d6a1b540ff884f10a6212441687ff0aae27cc2178077166210141fa83b307c7142431f85cb017902562a386b503fe198c08c8873108a090c04a412b80ae151c35b88970d82222c0958853105a1c243ff89f30fd20fc420283f502760d5c3cd82a907c50d5e26d84568257015c439872100ae21cc01b83cf0256043c1ab85470fea1adc40b8845079e20ac03f886b05f6043c0fd813b10661c1c362807d03ee05e40b789d5029a003c13c89eb12e2266221aca670a5504ae08785470d82180443987a7039a2b42085c19b02dd015e01b8057009a042c09584350f7620d440387110f02248c36088a701a2248c360860111161e0438888350232054c4e887ed0f3e1594156847703f6270400d841b0846281c007443580ae043c4dd8057021e040421a877f085e248c3be86b503fe2b6221ac057021e040421a87b9085e152c35a81ff15b21eda21ac9230d6a07fc02b812b021e013408084350f3a198c384479d8d6a07fc3ce87eb13d22b643f4479d856a04642b2847713820fc420d84230e06281c134823c886b248c35a81ff023210d4173866305f3248c3608609114e222c35a86d503fe054c2b282ad05ce0a6c11182f912c21e7202bc03700ae1eec41a88070e221e0449186c1114e03442a089ca93a3073415c8221139f02842f549cb8fda27162b282ad137b0fbc4ba420d911a25d202bc20d00ae26ee08c88d29363264c3af49a5808a01241db499d91b21d7a4c3c2ab0aca283c4ba48d38a8e1b0444588e1110e10bc2a386b503fe198c48c8ad906d2090c46948878f721d7c5be88488dff0ab4484420d80ae083408c84358a8e1ad40ff87ab084b1f944f487eb0dee1fa41218ad8841b150410683ef855a159414d822f00aa2422173c2ad05ce1eda106c057023208343b687790dce1df43bf838f085e248c35a81ff0766090e49186c1111602f42e686fe8073012c01c420d806e151c35e8665026a04ec10682ad0aca244c48880110a8218bc503814d0486133c27e800f0a22141c34f4011802205244f38098841b015c09d81350a8e159415689130a82046410686ef0f6e1ee41c4c3c904d108362a382ad041a0b9e212879a841b1594156829b044618bc0a6863d0d821824453888b0d6a1b540ff81530cc60be4173822d04190be60e682b9113e0c541388237032e148c074834f154e01ca173c67d0f322042106c56505361b04453823117a616141f882690d42002410687fc84d31afc33d8af30d6a) (ReplayFast.packedGroup 6 0x18e35b86c1004a00dc03187650e9a1d7c087808b0e9625542b282ab00de0546087813793e20fa414e406f8e3625f2031c03700c61ee4028879c80c7009401b806300de1fe4424406f8d6e225c3608037021e0e1c037870f0116042c43989f307e21e6c0da82a913821aa4466807d033605e2085c70f0e461e9c0da82a90215022e300888b0115042e362807d067a02640a3810a80df043c35b88970d82222c38c880f107a21bc037890b13e61e8c1fa834d06ad018e36080510e1a229c445884900c60ae40cb87fc80c70ab43814051855a1594489810f070e2714256870f00a202640cf813f00c61a4c1634025804a1fb40128863026e1e040a88711100e20d4246811911fa1b0444588a70c02024c3b089d1103a07ec3cf41378fda1e0409b815184fa1eea09bc711100e20d408c88fd0d821adc44588a70c02225c049876113a21e7c09680b110c904b61548713121627cc26783f1138211dc2b385690b6e02040bb8179052e05ec12540b185521c4c2b284771382106c2118a070b6d024e41d864504ca2dd2036c85b085e1fea012c02510a201b401287e880db009413e87b7004a1df4012806d091a23f436088a70c02024c08c81530ffe1f9c0fd812d0f3501b6012811900da013408780b1026d052e03b83b2826f040447e86bf0cf61b0445386b50daa07fc4d88457085e26941db83b306d214841ca83971662142403b8645031e0bf432040b18252054c2468119016104b60e6889f044209c4131826500862f0a094c565055a18bc14d814d055a159413e82e70dca113c23b406d804a01b4049c8fd0d82222c470406d804a12340368153091a00dc08c809300de02c6384840480df0aa40fd806f04f102160e682b9010a0882049c8fd0d821804445879b0117073415c80b1010b06144f7406d855a1594489827d006e0b9c0fd8911119a067c09f801100c61aa2012c06d0fe609f403687c10f0e009409480cb091a022c3b3818f08062a0c04287a481171c74409884101e203b435d81fb0f4a00d41f7887080db0094094827d00da25fc07880ed0fc21eac0d485470d7a199435b88890d82180435a868f01961f943b886f704f20804283821b0a26272424981d3070623e2036c27d004a01b43b6887316fa1e243a480f101da0fbc34a406d84fa151c35f867b0d6e22240128129019600dc08c808b012601b43a68887080622e440683a6812709f407880ed0d560fbc43987c28117151c36088a7004a04a4065848d16fa022c4738987126e1d2a045c8730a8e1b0445380250252123404580cb106607ec047c9370f4d022e24689c4810b261c438891711dd01be4ba82130a5e15a40498439077d00d62ab84010ae21b4c44581cd0572065c3e7402584fa123401a842f071e0094080812d0766197c32c81ff0cb6229c33986b50db622e41b6854710e22104409871d0f0e1f043b387f30e2e159414d829d0446050404787a5039a052c0374025806a10bc13e8119004a208c036c3af11a5009601a838f04fa123408c806d1082204c38e878709d21f043f9836d004a21c2036c03504fa0db4246806d0f5627143e1406d8a8e1ad40ff891906d210bc56c89a50232090a025c1850c4500d601a877f10b61fe4025810104fa221c3f582ad0f721c3438182f8809709f442d87eb0ff2221c15685651226151c360888b106200dc09f804b0c7a0fbc2f688370d4100d613e8037021e00d437787ad0f661db43e085470d6a1adc35f868f111219ec036874d031e100c45c83f7088e10a41df83c3071a0bb41d383a501a603941a0850280db00dc13e80350f82151c36086010eda01b40cd810f027e014c1e0406d806e09f4087806d0f8101a62168ac8806b043c13e848d006a101c2a3887316fa150c04286b50d821da43a480930d1e229c2b2827900d2080410982ed092a223429382ab113e1d2a042c10f006e01b625682ed03f901a6087803712f225ec1e1838d08520fa428e82790ece2f24150897e806b00dc178808b00da1fcc0b88151026e00d4034406d806e1234036817100ce05440498137006a0e1c087814700d209e40c1884110261c743c386bb179210a40fd82a10f4a15542df8a9a80d31234087805310e6151c360860104161adc44486b50d1e024c01b806d00d2019c13c8201042606e40428313090e28f43f74085891a01b4087897912f60f0c1c6839907d2021410e84c704321e240ea886a84330ad423f420b812609e4100821302660fbc3d38789039a08620a8c037091a01b40b88067070e043c0a84171806a00dc246806d070e043c09f819b033e12b4028809902e221844714171895a014404c81fd0f0e1fcc13c820104a2095410581710f49082e0c281cd057218742fd821a83fb21642a3417180fa0aa41234035806e12340368387021e00d4025806703fa05c416341fd821e25e41648171836209e20a8c4ad119600e201ac1bf091a01b41c3810f04fa04fc0c2819b033e12b4028809902a21e1c13c820104160b1c01a867f0c02086a01ac03d06460ddc47d803482a3014404c854710e61afc33d88cb006b00f401a832306ee1114223842907e20efc298852f073205c40fe84770fea054415a817682e32e94241408b891a01b408782ed12f223ac4bd84ad07860e341cc80930116066c1f4813f04f2014c033820104262f240d882a102e2))))) (q (q (q (ReplayFast.packedGroup 6 0x21208bc5651211042e44588a701a30ae41358271032e0ac2064c0f101da1a5205ec909059e1a02036c10d00d9003600680b180221f52037c2d50a720d3423e403f814a17aa006c011007e0f441ec8bf90516153c2a8876f0fa201bc00687d70f8a1ea43e986f30f8e1f343e5836d085e1f7403f80b0801b119c108849d001a06c43e4406f80de1f4a058c675055a15943f140a789f20c82037c7d90a3e1f2a01fc0110ede01bc2468011023200fc1d7842f07b60bfc3ed86f30f8e1f3449a87d0812307cc13a403f80220a44098813d027604d43e287db0fa61bcc3e387cd0fa20a9403683cf12461f2c36086b70c0202443eb80a70f1a02bc35981f3007d029e2e881d109b21dd416f805b178d02463e282a50dea09d404581f903d2159455f403f807e01f4172408f85ae11ea01fc07d02f205bc01f83e706a101e63d082d10f2901be008806f0522004408c87c50fb61bcc3e8808b054a15941c4854680df00443ec801100de1f2c1e787d280df04c409a82ff07b60bec008829100de01e415287c481171f6c3e888730fb901e603c854b0fb501e635b85d100f101be008806f052102160fc86b280df1f14152806e80f31f443eb82d103162392037c27503f207a4359839b175e0322036c39b0a790046140801080c7165c028c2ad0b0616045e98652807326e424b4011850a09f400888630f021eec01c886510961c4440388351246273406886c10d6e0fe42048761114e225c441879f0fda02bc40e812c8073004443185450f761e043888807106a0464360888b114e180404987610fda00e43cf80af103a02c201cc7810e2220d44e8401184fa004201bc3eb073d009644588a70125004600887870f820094436871d1026210401b8851007221c41b6840113e6216c36986cd0da2222c453864f0cf6024c01a87670f4a1fcc154806310520dfc3e785c10b46070c0e9870517f609b201cc0110f0e0094436803700a21d9c01c80f101da2e5435d405190a21f040c780e715061e943f982ab0aca0144031806c80a321443bd8828807300443f980110f0e1f0438f802510da00dc2b28051055a244c01c862f0c7a0a6c0a686bb045608bc08b80990ca601ec404403990a2216c21782ad0aca1c7c00e80390c3207fc4948101067a1e4a01cc85110b61c744098841023200e43d282b9091e065c43a85a30e0a227a01cc2ad0e3e01e2008c27d00721df401c876d004a1e140088b7d0e9203c40768b950d2900e613e8011007202442a280a712aa1e7435b88970d82229c445806f0e121ffc41688530fce242c4f980af069a0fd405e406f819621cc3cc8133011d00e62a2806f007204aa037c5450d8200e400880cb004a0464042808b0f6e01bc3ae408b8d6a07fc443842f134a115c35e86650d7e19ec35b8889152e0e3c45c83490e9a247c09489fb1391021607880ed010a022c17381b50fcd022e07880ed010a022c15686b711121594065838f0d71022e5ca882e810b0fbc34f40778d82151201cc10f002200942a2803912fe03c407687e10d261fc201cc56b00221b0401c87b700ee1d743f3813305cd00e635b8889021e00440658025006e2ad401c839d011602143a6408b8d82229c03b86e30eb204a450040398aca043c008803701e203b41568913095a0fbc163401184fa004437387730ef2022c3bf842f137e1ad436086b70daa222c44b80390f12242c18f89f280730044045877f0ee215943b689bf0d7e19ec35a81ff085e1dcc3bc80250f0a00dc08c877d107e24641c78929055a0404489870f02961ddc17980390c5a18cc09f85d3030a042a0a5c42f137e1ad40ff86bf0cf60f241c789f70a71022e00887710e0e1db401b80510e922df43be40118a8a09f4008808b02571eac08c86b503fe1092094c1970c45042e25f892c81170044045809190f21fa2045c0110fd200443d586c1002225fc01b8387021e009404587f10f1e0ad4085812911da0bdc256817d012201f424441299152211a085c52f0ac2158c1df83e90872066c5b78172802309f400840bd86ae1e6a008c9930021029e360888b11b1021635f867b031e22e4201842913e226243d8407796fa01be453888b105a1c243ff8092802300442a2406385ee25ec0a84011804a00dc08c86b50d821adc0ff86d5112e018c1d7842f134a115c008874d0eb201dc03788e7010a1da2037c74b0e9a0ebc2b282ab0eba01bc17f842a80ef229c094401180c61ad40ff86b7112e1b0436a8025006e004403b87c306da1eda03bc119014e0ebc22b842f134a01dc05e810115b2052a05ec3af08ae10bc4d280bd105a127c42940bd846a10bc4d28119123221cc49483690e46042c05e81490b9e03242e2852f013611da03bc42f114e046403b81298116227c0808a4e80ef0ebc22b842f134a1e9c3cb855710e601da053c3af08ae10bc4d2883d0f7e208443780858aae01de4858bad00ee12ec09583b280230ebc35a81ff085e269436086011116009401b81190aca0ab4008812905ce021449481010de21e4c0cf813f014e05e41f882688253009435a81ff0d82222c30083af002210bc0b88101009a2b6409441718eb60ab41d78078810b1ad40ff842f134a0464173891912520da412140118aca0ab448980370f7e213c3da8101010a1e8c0fd89110d9611dc0cf833d00221a7a042c0370109) (q (ReplayFast.packedGroup 6 0x1b7c3988737053a05040098a0503061c9434e818f0806057c2f385e51102186c0498054830715940b8814d065d004e0568565053a050400987250d3a063c0bec40300f7057c2f288ee80271ca439680ad0026015614187268027159414e814d0c7a244c0a981410536088c36f87310e6e099c0be801d01d203f43618a83002608bc115818500aa0cbc03d809882fb07340bd8a6b0c32186c555860310ea08e415d826b09aa2b520bdc1cd0b461c1444f86110c0e08dc15d807282ef299c46289fb08ba19820b8c42309fa16120a8c875134d0036003800d0e76212c0788850801b003400381510e7e20d4403871110c605be0708877120a151c29486c10d6e229c444827112ba00ac0b3c7051469054609d88a3029703c4438413b8e8a21cc3a34129838623e208bc20911650036006885110c61fcc2b2811707e2100c37f8766822f001c006874510c62144070819507890036003800d0e7e212c07085470fda185408b8a6f0c450036003800d0252001c5be80f10e4a001c3978117855a045a006c0070a8e00340948b7d13ca1852006c007001a04a639d80f1832a188a006c0070a8e1adc44480b10d8216d403586bf0cf62bcc30a800d01c203a4397814b0e4e05440948729055a03c409d4129838e16840944151800e151c30a86c10b6a01ac35b888901621afc33d8af301d2229c1358705025304a42d1414b8a8e1b0445381290b4604f65c2870504d50426294826304ca2574011859d0b32172c31382db06062464084411787e2045a09dc565140e18bc0a688bd065d03c62b581330aca108c20d8035065e1b0c27a822913c102c616082bd0ffe2574398406b808a1c2403586de811712bc245848505c211aa003c007016100f6234864a802317042d181cb02c9001e003803d0022022a05ec0d5029500f601e8007851a001a01ec0110fa2001c08380110fb61bd42b5800716fa02f43a7878d056a1f14099803d0d6607b4078807d12a21a040bc89c103360264085c25d17b1041e14387a881a3078c0f886b2817b1f6c3e687c70de62df4491874f0d82222c45387c50aca0ab405e87d703b60342003c011000e1f52071c1f30671001e00880070edd01be1c78393020d003606a8a2c800f003403780110fa2038c216813508061f1c379818f01ce259c30682b904c609940e9861b000e17942f1814502bd038e008813508061f343e386f3031e039c012867f08860e0c4b389590c1902563df87b109462902036c2b3056a1e2a01ec565055a18f201ac149178a005a006c06f00221f443a7800d007a10a4008842f0fa6277c03681350fba10042ab87cd0f8e1bcc2b886d3111602b401a878d015e1acc00e8a6b00ff155c20085710da6229c2d180e30f9d01b621787d305161ea421489df085a1f343e386f30f8a163403687d700fe02543e5406d8f8a1f343e386f300da1e345c1810b0d5e27243e58a510fb2231c28984d5135501fe03f82d106fa18d4352830f0a260c2402d850705e9025609d878d015e1acc0788565055a1bd414d862f045208940a38681012904ee0ea87cd0f8e1bcc08584e10d1a1abc326851114e21f642808459037900f60068011027a1f5c0a881350f8a0ab42b287cd0f8e1bcc0ea803d07e20ffc1f98585099e290c35786a50d5a18042e8867b13662a6431b403d83aa1f343e386f3007a042c33f40ed8aca0ab411482410d02161201ec1d50f8a1f343e386f3088200f40cb878d0b46042c2f9813b0d1a17e4033c4e1176e156a01ec565015e0ad4220803d030a1acc0768149053e05cc1148680807b01f407882b5088210fc5c0818506ee1f2c0bc80670d0213d44a88321007a1534191413d802204f40a8c1350fba10042ab87cd0f8e1bcc2b886c90d9a065c327816682970e4c4db413d8f8a046414582ad0aca1ea409e87d302960e3c23987cd0f8e1bcc0a886730cfe19d40ff888912520e9c06a80e90172172c2ce81c3021505461c78ab908822e040cb857b14ce18cc31581510cb21b6448c8a9b05e505464448ba705d504f63e282ad05161ea42b287cd0f8e1bcc036878d170616fc085867f157204f40a5c3f117d20534317413d8f9a1f1c3798441032e2e0453387cb153629443ec413b90ea0bac25b889e80db13e415a8565015e01b42c286b30d0207dc03e895082630e640a7412b87462c1c23d406f825601ba096c42f117104ae00881530fb61f445be87a916361f743e282a70aca24241f28130811f075c04740f383d207e435d406f80221f6c37987c70f9a1dbc3e8874f12461ad436086b70d7e18042e8867b025a10bc1b687dd0f8a0ab42b2813b01e609d40df863d0c5e0a6c042814103661f5c55586b300de07cc095878c825b004404580110fa61f443b787db12461afc33d86b70ba21b0430086090d6a1d3c3e687c70de61f14156856500da04ec079812d04ea18bc14d87d7037e050411181b315561acc00e81f30f1a1364110813d08fa08ec16a809d813a01ca09ec4cf09da161419688c507e215ec0518446827700443e8876f0fb6248c36087cd0f8e1bcc3d4813b0fae0754085413b8f8a159415680bc825b03cc036808504e901b6076806c801b02c40068011025a0f443a787d10fa610bc1c7851d026b0a2c3d4412d801a04b2098c4270b2e2fd2096c0110fb6264c3a7412b8ab21364462408583d2) (ReplayFast.packedGroup 6 0x13843e586670fb212a408a8a7108fa2a3c16a85f715562c1a08ac6830d0e270a019c063032e03ec00380ad0aca2e7414d83e901da054c06d81bd018209fc07c878d022a07cc01982890452071c3c680ad0aca05dc2c2854f09fa29b41f581b8838f0f944a18427151a0d7412741bd8aca09fc13a878d022a06cc0f982410d661604063854f037310f41df87d281db159414d8b9d01da030413f878d141e2c9a0cfc16904fe1d3a076c27f01da09d20c9c7490ed602bc07780f70d2903b63c680ed0e9d018e0cb8193080603c43f980630ecd025e2b2829b0b0a088c04b4193832e03ec07881930fe5018e2b28062832715945ce8141032a067c03d8192833f159406d819380c61d9a0bbc5830aca205203ac5b50bd2035c03a815c81f705dc00680fb0eda05fe14187a882ef065c00687bb026f065431187c081f7065c00687bb032a1ecc377819f01f60ae430d861d0c4217942ec867b015a0ab43a680db0806061c096897302be168c05d82e881f7067c0cb8217001a1eec0ca800702ee03ec3a680db0806069c3d480ad0aca0a741f481930f7a10f43dc83cd070e05fc25482f7026e0ef413b892a82ff159414e87bf041a199c0bf84cf1281064e3dd8195042e100c0d380db032610f43dc4193895e085c3dd83cd14b2083408089810242014c2eb85d9111219dc4024177833e065c00687bb0f661eb437781b907e20ffc1f987a9015a159407f8451099e2f4c317829b029a088c2ea8a7304f21ef40808193148605dc35241b9800e00343dd8197032a085c0cf81a705fe1ea405685650c7a18bc07f829b07d205343c5808b0f7a138433387bf164202340d8c39f17161a2c349870f046102361e682f713e202341de8277138e24c2045c6f1095e29cc2c2808b084606cc51586ab0996295a0d3c7b109862a4c4c4419f800e085c14a419b81960e9c1c688b70376254c46c8724832f001c006872b032e066613f872c832f001c3958597031f1cbc2b282a7173a16042c18bf507ce2f4c19740dd89c627ea035c4f70b09004e2b288fe801b01ac0068013000e1cec42588530fa2155c41687ff0e12063c06e81d314ea251c30d84d310ea225c5348b4f1709063e2ab882d0ffe1c2453a89470c36134c43a889716a629a203fc3f915f101ae009800d00fe01ac43287d505061c4440388350f02062e08481c303a6060c48586d31116229c0cc418381c2138c26981510c36169457f88c511020fe436689f282a321d448b826d07f22b52084c55701c2195c306888103221b344f98af501b32d7c5b3407f801a004c03580e11146205c39088450fba01fc141878880ff065453a860d0042186c30e81c310ea17645198afe80d7001c39b87310dbe1cfc3a3872d080227cc369888b05061c9c53587cf03a601fa009c013000e1cec006806b015a0aac156879b0eba2d5c3e881cd01b901ae0098007001a01ac056875d10961cec0ca85650fa20a740a08109046a037406c88af0c362d5c2f281d502be0fc4186410981b206543cd8a8301b901ae006806b01fe02b2035c013000e1cec006879b0fa202b42b28913053a0a6c0a6806b01bb0a0c3be406b8446212c53a861b0c06054c0ca882d0e1207345418315057608dc06e84cf00e6114404d8423119a08b411e4013801a001c009873f00d6042415587ec821303843cf80ad055a29bc541878105061f5203cc58317ea0542035c00700261cfc00680ad0aca0a7414d8141044601ac07f876114de1c44403883511de03842f2887505d6056c512865707e20fec20580270a46149c13182650b0a1684267807880d702b42b2829d028203843cf806b0ec229bc5ab83370572071c0ec82650c361ccc2f2807102b501ae05685650faa0a740a6879f0536088c0708711100e20d4035861b057206442d180fd0c2618442d98607021216dc21182830b0a1e0426783148213159414d8bd30996114429983f117c503f65128be10cad01ae070887505d6195c1f881db0b0a217c27884f70b6d00b627a82290491004e0068007002602b401682ab055a01ac070887511120bac51286570162100c13186e30eb21d3c3a58a7503b2187457f85d901f900b60068013015a001c016806b0aca038443a888905d6289432b80b1152e0fc420183ff0a46149c29485850dc61d6414d895d099e088c015870500f301e4320402d802600b4035c61b14e900b6009819501c2001c43a888905d600b4512865701620ffc53a81db0c3218740ff85d900d625cc084812682a30f9421341298b56290c54a898481fb28cc1418748805b0034056802d01fe1baa016c00d002602b40038889016204a404d838301fe00b203cc5050cc100b6444856501c21e34489862f0536069c0a6802d00f20fc42c28bd3102213dc14184c680f306541d38447071a19fc29985b5099625cc2ea8902805b1594317814d0c7a222443a80e104ce054413783f10a52160c2c2895d17a62e94166881109ee0d8403c81790a9e153407e802d064504a6056812901ff15940b880af140e18bc0a680fe825302b42b2888901c21e5c3c685ab0536088c0c1812905061daa094c0e1168e07540e981288307222454b887502a209bc1f883ff1496148c293858513f6133c330405587fe0dec2234013801a001c39680ad00260aac15687290e4a1a740c78a8300a9004e39680ad0aca))) (q (ReplayFast.packedGroup 6 0x1a4201cc0490086011c01c821e826f141c59b81371182141c59b85570372052c1bc817d140e0aa427184d3099e1bc40dd861b0c3e225c33285710a260fe4462809b032201641c08477131a1ec429681bf095e12120ddc50706f22cdc2ab817d0296138c269801b057216940c288c507ba0fe41c88a2b083e02041ba817883731ef438a880b026d05f63c587910dd61e5c09b40a38a0e2cdc27184d30aae1cac36f87310e6e060c30d861f112e19942b8851307f2231432080a5014605f44c6419b851609fc0cd87d8836f07ec58a89b503e61a7c0d7c149034e2ec4040829d0ad200d20d3c419083e00d601a8567002d066e2ab85070e5a0de4096819b0f19067e3a78b23164e26d20cdc74f118202b43eb81fb0c0a03bc59340698fb2141c37987cd0f8e1ea459b81370f9a1bcc3e380bb0e9e141c2ab801b0e5a0f5c0d081830c32186c30f86d5112e199454d80690ae1060e59b84e309a602ec00d843b057204ac05280a10a261abc35286a30c021904110817d83a62e1406a8155912e2d7c0a8414b8aae04b43a686e30eb21d4c59b81378212074c0e18182825b22bc44c86b0825717ac15c4129883e05e208acba9039a2f6c36940e387aa0e8c13840bb8aae009436986b0812b07cc0f286ba811705541d3407f857e0b0c248407585de141c56585130a2212441a2838108c22312034c51308520fc418b40638676159c4fe405783a2138433340298e5e0a8c394401d803a07ac0f181f10cf900763b581f303ca1a5200dc01d00361e0400680630f75006e003801d0e7e00343dd87ed00360a9c15288650ec229bc2ab80568037006c0df800d003a1eec3f687d5000e1cfc13f88630a8e1b0435b888b0b6a222444b80290f3e01a40e781c10aca09d448480cb07e22ac45f587328053001c00e800d0f761f543f6827f10c61cfc00d8075163600a44324075837e1d840578af704e9006e006801d0f761f5400d827f10c5015e2068b1e8037007400d88650fda001c39f800d0f762c6c2a387610d821adc445889700ae01a40578af70c0901a6432879f139a169426d840900fd015e003801d0036219439f85470d6e225c2e888890d8216d42ab88070e2220d442f8057156225bc16a857107f2231422e84d708f1015e003801d0036219439f85470d6e217c57e85d1100e1c4441a80cf00ae10241fc812a80af007400d805710c900ce2b2829d140a1594378814d08ee185c515401d801a052c003872b026e001c006814b01c61f0c019872b0f520074022c2830ed900763d581950f661eb400e82ad05561d343c580db080626bc0e781c100f628cc09080bb122a011200ec7ab0aca065414e829b02820fa400e81d10f7a01a43a6863d029a29cc045845107e20252034c195022900763d58565053a05040ca87b30f5a1bbc3c580ff141e1d3406d8403168e0074339867f0cea19e455585b50bd218044448665146605741d685a302520d2c02ac6291575007606d8b470f62100c3d481950f661eb43778069025a015422387b9070626ac1e685a30b8205f431485bd0d5601d400e86550d5e0eb454a82da81f703ec3b4414b800e052c0cf41698fba09ec3c4414b8066038c00381970336052c153856501e20f240df82a704ea032c5ce81410aca065403d876702d224220cdc1bf000e1d1c3a282a70aca151c13a829b0d821adc44588890792066a0cfc72f01e21fca0cbc1bf015a0a2413f87dd0ede0a9c5ce8275032e1d3c201819e832f06fc1538275173a054c0a6816901da2fa40cb419f81960504396819500f61d3a0cbc1d10fad02563d8898906fa291433c85070129038e0068197000e038c395419781c6065a0ccc275032609ec3c6874f015e2c8c59341978802001c0cc819682771e9409d8766832f27343a24033801a006c0198197033e2cea022c0451795067e0718033001a006c0cb8199800e06620cbc0070f52165414187c308021cac0ca81970f8610042ab8b1d0ce9065e5b5842f0f72069c0398a3b0f7905f61cd8111077d04ee0578a2681f703dc3624033800e006c09d803301c710045e889f280e710042ab84dd0ada22fc368858d0cf62daa019c1950b5e21c200dc0fb0066006c13f87d480d7108c035401b806603ec4b4803310c6065c49186c1111622bc00d402990c6248c36087ed0aca16d406d86b711121c4441a890907e22fac4ee80290f02018e13d87d48053062409081871795006e019819701f6018c3ea876110c6248c35b85d111121b0430086090b6a1ad4388883504f61e043f68b9d0aca052414d822300362ac411c8237099e0d3c2c2807307e200a41d6401b8f021c4440388350196037c06782750366006c0fc885f16fe08841d080590e662b4c22f81af09da10d2031c0330f3e03ec3f687610e261594057890902e22bdc20d82750b6e00d4071403381f600cc15380ad00c500ce0318197032a03ec01980ad173a0504042811581b605f2042c1b90aca0a6c5ce80850182067c13f8b2708a2160c3a781b70376133c497814d17d215343eb849b0cce1f62042cb9d0282159414d823504fe09d437987cd0f8e1d3c14481b30c7a05343b789c7010a2d1c3eb87cb09c2199c08a87d914e212a422c88b714360e7a0dccb9d0282159414d82350196037c067827f04ea1bcc3e687c70e9e0a240d9863d0ede271c04287d711b6) (q (ReplayFast.packedGroup 6 0x10409a80a10b22067c056819b014e0b4c448874a833f166c16981cd098e1ba421082b502ed04d6050801b008204d40db87b10b220b4c0cf80ac836f06dc2c88ba1015a15940cd85810b062fd4278841705a6197209ac1350f6206de13f87ca826b02840208013003501b620e84fd0b0d004e09a806d04fe017408c85910ad60b4c3a784210566004c1298ae30b0e15842b1818514da263427e81d10f1901b62c8805d023215ac169874d0842004c5718185131a07443c5806d1451069e22f8a7c826b1ef413f87d68143006c0208591014204d40d681a707ae0a1400d85910f9a1bcc3e387d90a0e02b40cd874f014e1e340e6801b004a039c35786dd0c1a14442898185031a139c1bb8a67115a11520d3c01b0b2206b40d38742835b07ec46441a78e6e1cc436f85910a0e02b40d384cf09ee13c4288832f0d5e105c01280130e49069e2b287370e621b7c24c89070afe14cc39283f1071a1a740128655074d04d60d382850f96069c2c8828508761f3437987c70fae075416881350d1a02b45b98a23099e0c843c641a78b221b7c39887370e6a1d044ff80ad034e1a34012819b0e49069e1688b731446133c1908728826b222c30080250256016c4d940a1814204d439641938f161594190817717ea13d40c9419f8e9a066e21080128327105c51540a1803601042c88285031e1caa00ec7490ed60abc09e81930142007208fc2a903c504263c680fb855e2f5c3a782a50f1a02bc0cf81f304e61acc050c1a71762020401a40698eca06dc3d1404181f60284020878900d2038442288170e42042430d861d10ea17640d68ab10b4504263908845102e29e400d80ad0fba1c8c084852505da0384246843b0b4a22bc2d185ab0be606b4338866b0c2216c408f885d03d22b3c415417d83562a8a08fc65f0caa0e3c1d883490862072a084c7dd108a205c390848d10d60754070865714f2047c30586110d1a168c2e085b10be628445a68adb0abe0e4410287050df503ee0208b4881df1da407780fa81432c64020c069014201040cd876d0ef21dcc373817d03e2242c267835f021107c623384a30da61b34453864f0cae06fc24382cd124d07a6207804f129905f6376878312161b4c44588a7144a195c131826503ba16943aa413d8ed6064c4da40418aae052c0508069003605f4246843b03ae07a42ab84a301c2119c09e83f90812010432a86d316be242c2678a5d037e195c306861303221774574404188ce128c0568557025a222c45385a5144a195c1318265037e07340e98a5d090e0d640f884f303fa09141548bd7096a003c02041fd8dc61d4c57f41f18f221bac0c541e983d21c540c541e78da61b3436786010c9e199410f81550a2906be3b187a1015e2e7c4da81f3035e1a6a0f1c0af0de2083c2298bd7140e28ac20f808109f60d94071817501821aaa0bec0a100d2123400d843b03ae05f43eb87a90946078c26784e515de29720f1c01b087612340eb87d708ce155c0f8417d803610ec24681d7015a155c09681e304fe1bc43a681fd099e139452e817d03ee079c15486ab034e052414c823f044a114c0ba41fd8036155c21d848d03ae078c23384a303e315bc369888b03e20ae20fdc20706e107c62ab856f0d9a193c3698601166e268428081551346126a0ebc4dd03ad078e13f87bc83af155c2b786d311160ae42d286cd0d0e193c3008ad3134205542d6821e82ab010c08e8ac1037102862ab814b014206f2071c0af02f205cc03e81490d55028605086df050a1bca06cc27f0e550286034848d01b21cb43e3828b0f52038c25184670141050e43a889704d62d7c56a40a18176155c00d843b028602842ab81550279038e3d487d709ba07545df80e30ae503662ab8069003610ec0eb82850e6202ec06c81438812138c46185eb014a268206cc28501b104f62b886d30d9a229c327827104da06fc2948487059a0eaa06cc731091a07c4050c0e901aa02841fc81e310ea225c5af813d0c81028600d843b01b202ec2ab85710d8e1b4c44b888b0c02078c0c182b90722163405085c30356167c0a141f1803610ec39880d90aae12340f8815587f2078c43a815503a609c20f1c01b0876036430d85f903c6060c15c8505014218fc0d58be683e315c448b86d30c36229c15c8271014a06fc4ff8921134107a615e8bbf1015078e30d85f9051e0ae206cc0bb0aae04ac30d889701b215c20ebc27f16b901a603487890e42205c422886f0fba09fc14287c3026e1d1a0e7c35b17aa15e20e5c41313ba10ca09bc0e10a0e047c2d181ad0c2219942888513068a299c09b41ad92ee289208fc1910b4a016430e85d90bf6260c08f4137803610ec28380e1026e070c0e981d5039a168c2e08625170a1c1457f83930c161844295866508c206b209bc27110ea04da034c0690dce1dcc3bc878503361db40de80218042102437c402181c2072c0c882b90c3600840aa41cb8212141c2ab85a303961b5c46241cb81c20fe42b886d30d9a229c3278a25121e071e0158704837b1c9c142876e833709fc3b740a38572183430d81d302a101a60cd8069050a028c38c883d101e1efc0c587428147066c0348285014602b20ddc2210373016402e86e0826f17e43528a310442144c02c86e08147155c0a581370145052e55388bb158504de2838039026e0af43d6807f08c6) (ReplayFast.packedGroup 6 0x202420f8081063605e2051c5570572186c44b8b5f13e62bd405183f901d203543208b85028500e600087450036204c420871d01761d9c0d085570a0e0de40c187a50c32187c1548a070daa19945eb88091536144c20f8a48800700e40018789015a03bc3e1411b8b46036c4ab810104f2080410d81c50b4223445f5834907f62312077c7f5000221c42a286bd0cca1adc2e888890d82180444586b503fe21bc4228721003610ec45785a50572168c0c285f301de1e9c0c9886b08ce05f402e8155023620ac4808513094a275c56b419389c2038a077c769054a02bc50280ef026f073c20f895e81c72b4c28a820502aa087a056c0ad0007000400187870eda2c6c2a386b7112e2ea43b581370aae00043c3893f0f05000e00185570072064c0da85450d821adc0a5888b0b6a222444b855715ea2ea409681190b5e27cc5af85a5030a0fc41fc8ae9162624e457380cb0552181407141b58002006c21d81ad8aae04b4420871d01f62ea4369888b0b4a0ae42d185f30d9a193c369860109ca2ca40f38155035608120c9c1930a8a1b0435b888b112e155c57a85a5127a27345af83108327000400d843b10d204f642081d68007000c3b6872704fa1dba001c5570072006c0c9813d0a8a1b0435b814b1116180444b800280d301a43f8400388e610ec2ab8af517521ac415c89f316be0fe40cf821f044206ac10285f10bde18fc00181de833f010c4e740298e861c94394872f005206d44a9898a832704f40b5c55710fe13743eb87bd04fa1d0209ec0010f82019e3a2804184fa1f6a01cc001003610ec020806700721e243908817108a21c447e85070d821af444586650a2614441a2813b0aba157c588413b8a0e23f435e86650a22144c1a286b711121b04300888b0d6a1b5454d81b903561694457894906d500e6000850700721e1c3b68b1b06f21dac09bc77103ea04f201cc5070aae000401c812d06f2052c07d85450d6a1b0435b86bd0d1e222c44b866500fe2bd428884d30b4a2d9c4f940fb8f821e943f9813b0c09019e03380ad8e8e1f0c13e87dc80cf019c28385570002006c3d487db06f215143c686b7112e1ac43e280fb0e9d019e033876d04fa1c9a033c5070aae000400d843b0072052c03380a18a8a1b0435b86bd1116225c33286b10a2600fc15c40678f8209f43a240418082019c000801b08761e243908817108a21c443585450a0e1ad436086b70d7a1a3c36a860111122bf43328a1d0a26144410183450142157c4c881ba81430d1454d81bb08ea26441c883df0749019e2ab8001118221a40b589cd0b5e134c27183f903222b92020c0410fba23043eb404180821d1c13e87c2808300042ab804104fa1d1449e874080831f0449e87bc800302b400080410036019c2c88283036e0bfc0d687d880cf02840338137015a0104000819309621f642338bb512161b4c4538a250cae14a40df8485090e133c166890b12362572056c01b000201040cf8591050602b44b287ca815b006c09b819f00021644141828d0e5a141c07080ad03361d3c0c483370572149c29f419f8002019c14181370fba1f3437987c7004101b624287af09f613cc00740418082064c3eb4041826e0104000819f00da0a0c0dbc01b0b221f2c1e9899b0fb101b600d80010506019c0368b4509561f62036c2d108c6186c07082670f9a1f4c4b68655114e01b20cfc041033e006c00081930b221f2c2598b58834b08543c68321055613d427e84c90b05067e00d8041026e019c0c982d108c6175c3488591015a066c070874f0a0e08544cf81890f1a049c1908305099e096a09bc001026e064e1418000826f0a243d4408f84f61caa020c0410002023c14187d6811f023c050c00105061f72047c06700020a0c26e855712161b1c36986d51116229c553806d8f521bcc3e38657144a07740b3406780020a34141872c80830a24000c0ad0002006c020806700da1db40de80e10b22066c3a48189066e0ae429389650eee06b43c285070a7d01b62c880ad0aca0a9c570858117ea105c2788a9e80cf000400d804100da023c3b68591015a066c0338749098e2d5a047c01b0082164400080ad0aca019c153858117ea067a036c0010379019e2b282ab064201b427a8583082e2a7a000c01b008216440508965015a006c02080670002164405083d31336006c2c8819b04ce023c4528b570ec9023e00d8591033615ac2838039011e04d44058839026e1f5a09ac1d50c9a2d5c26783210e95023e0e6805716ae1d8a033c041003602841e9800102320bfc05685910aca066c09a85830b022fd420b81b70326067c27a8017001e0a6c07c81a48003010400d859101422594020801b0b2202841e9899b05fe02b42c8819b0396078c03380010e961d9419084cf0c9900060ea80e704e21844332888f0b6226cc5a6860d1586010c0c68b770b7217cc02f8001011e116c102406780ce015c3b24067839a039c1388611110216c444786650c3a019a0f1c741050a1f5a033c1cd0436011c561883b0be6019a0e5c5910aca04d42c1858117ea105c0db8193033e13d4145832e836f08d40cfc4ff098a0a6a09ac2a705561ef43c580571642154a050c01b008216442b580a1026a067c40d87f70e0206dc0d68827026e1f2a0dbc19f0036010409a80a1104a07542c88b57015a066c3ab419f8036)))) (q (q (ReplayFast.packedGroup 6 0x994131852904e215942d180a10ee61d54008809303b21e0c1d580ad0ed502862b280e7004a07340ea82bd064a0ca4195879115ca02b41d5408b81160634311408b8dbe1cdc2d186df0e62039c2a286c10d6e229c444826d0126249203bc02500ed018e0458062811f0a04397408b8502023a03ac5110a260d141c2406380c61eac13e872e80bf17342dc85450d82180435a81ff00bd018e00280030a8a1b044458b7b00c609f43d986ef0b4617cc2e685b904fa1db42a286bd0cca1adc44486c10c02222c35a81ff0dde1eb42b2801b08760ae40c280750f160aac045805f071e1ecc37787ad131e0d241f883fb1566231454a87bc81170a740a0876d0a8a1adc44486c10c0217a435a86d5116a1ecc37787ad08761ee41e5810f041a12340be8053027e032c01540758b9a16e42a286bd0cca1adc44486c10c021ad40ff87b30dde1eb403a808b00bf039406981590172168429c89d703560c0c02f408b871e263c1a483fb13f6231426a851080eb151435b88890d8218042f486b50daa22d43d986ef0f5a1ee408782790402086c56681c10b42034c1c9808b0055018e031872a80df0fc41fd858513f60282031c7270a8a1af433286c10c02222c35a868f0aca0a9c14d8b9d031e1cdc36f8153003610ec41d82b90b7217cc0c6806302fa1c9c2a286bd0cca1adc44486c10c02050439886df00de0ebc1c78b8b04f2080410d8acd037e017c13a80cb13ba226c1a483fb060e27ec289406f8a8a1adc44486c10c1217a435a86d5044622d439b87310dbe1cf401580cb02ae09d40df81b316fe08dc100872904f207cc08886c280571714337802b156e163c03a89fb081601bc1d6407587220fec1f040638e6e1b7c04386470e62159400d843b091a141c2888513099e0d142c28385083a105c226844905fe01d419782fb0e7a2ecc1e1811300c5001600180010e8a1f6c00282810f0d02b61f8894a812705940e3826c800b00043a287f30fb609f43e0856510821c74409871f003610ec0028767084218bc0d082ad0292051c0a6829b0446024c04c809b0b4604ac30d887516aa032c07489c102f61e92049c22b045a0c6c35d84b9101101be1a58160800b00043a287f30fb609f43e080e70aca001430d887505d609c41f881cd123a252c3d2400580021c7442087450fb609f43e08813004a1abc32a80e7012620ec15c860b0b9a06340158005020a01bc13280bd069214ac1fd88c513f612f4288402b8a4200aa002c0010e3a21043f987db04fa1f0415c818d0b8a19bc40980930c2216c4305883b004a1b7432a80e70aca006c21d800510b62adc0878a9b0b1e09e4436850504022d3443484670a66086c566838d03861c14232852a800b0004420871d010e191c357865f0caa0e3c4eb83b306920ea42c6800512020c0428940058d5e1a6400088410e3a204c00d843b00ea2c22001c0050042000c0008871108a205c390816e8143133c2884003800a000c3e1402b8692299a001c003000a00aa01cc18901b60482015c21702d1008600180050e8e0a043ee4005800a155c01080390232038443b86f90a8e14a420486b50d821adc36a88a70b6a222444b8aa70cae298405883a916be00ac0a840398042000c05080ad12162ea401c84cf09ba1e343ec87d703de129c21b40ad90fa0082052c10d0d65028605082810e6102862ab887d1216137401c85470d6a1b5455380a30d7a1994360888b13e60fe45af8af5118a0ae405285130a020a0404fc743022e1d0201cc9f307f22d7c2ab8af5003610ec28385450d6a07fc34786d500fe2a9c54d863f0cda10cc1d786630071008600280030002204c38e8841013e1d14010886d0142242c2be84a708ce18e2050c8410e3a204c36986cd1116229c3278a250cae059c0158926813f000414087da80fb2abc5744029815e1c7c5eb829b0c7a089411486bb08a601f44044005800600143e2827b0f5500160018029000a027c3d686ef0aae151c35b889715ea1ad436a8aa7139a2d7c1fc86230322231203ec07d0251027e2ab85470d6e225c57a8ba91636085c4e683f9013e07ac1518198813f151c35b889716be2b9c0c886228053000c002809f014200a4051c2810dbd00a601485468143041c39640298d6e225c5d485570d6a1b54553803902d60a04014872a813f000c58d800580021f0413d87da8007000c0028789000221c42a286c10fea006c3908845102e0094300888b14f21da4422872108761d1c4e881a10f4e04cc50382a9106604da002c0030002164c00080050dce1dcc3bc878702de0014393877100021e1c2ab854510fe1b0435b84e51116225c3b582b90d6227cc0c2874907e20aa40578a0717ae2a7c04080c902f100e62ab801b0876141c05040058aae000400280e10072151443d89050d821adc0a584d309c61be42d285b511120fe4574403990261c74420818a800b155c00d843b0072151443d86b50d821adc35f86bd0296134c27184e503fe222c30088970c76199415c86b113e6067c1fc821f008e00fc2f585130136141c2c6817d0be217d431f85a7057e0b0400282bd0dfa1cc43e3880f0ea61e443ef8105061e11dc1dc87f70a5e237c40140398aae000400d843b10261c7442087450fe602ec3b3803910da028c2f5809f013602b43d281cd11b902b60d0871f08ee09141548a070ad2) (q (ReplayFast.packedGroup 6 0x15ac08c802b0fe600dc3a88421009602aa015c041091a006c21d827f000a085c0018565054e0a6c015802f0a8e1b0435b86bd111616d430088890ba219940238ac3006e00e402e8059010e191c03a8501009a013c23388b7071a0e6c02a80cb04ea06fc0d981f916fe0b1c10089f4809f0a9c2b2843b035e1d8c11a84210b0a26b45e984ff0a2a0cfc021404d9586168c2f98003054e159421d800500c60ae404989ad01c500e656e817d0be62b7a01bc50b000900be1538565023200bc2338045011a22dc13a839b073203e42e4838a805f1c7c153856505362e7443480370ece18f42108bd70b0a133c5e9892f101200d41aa83590f4a17540e888a110520bdc1e384a1063a11bc1658a27005e09d201bc8691082204c38e8153167220a417b83c7164a24ec0a78113030227c2015c003173a0a9c2b28041091a006c21d800502322e2c34982790402013c01b853308ce00e42a38b7f0d6a1b0435b86bd037e07fc2da86011112199413a8663043e2b3456180cb0182017402c8ab5157e021c07b864700ea141401588570ebe062408d40398082000c2b28b9d006e14cc233800502322e2c13c8201054e006c13f885b00ae00e43b34037818e00da01cc27f1082204c38e8041091a21a4026803880af2e745c58693054e159414d863d17ae289c01481b0807300140c480570b6a035c01c4057800a036c1c786550cbe1abc1a483a7152a0fec01588c50bb60164385403981b616d43008039030e086c0e28914809b0e3c002805d05a2087c2fc85ff0c02222457e863b103225b4187845f019e0e044494041800a000c02087f30dee1fc42a2805f0d820acc4458a768083006c13f8005042e000c2b282a7173a0504020820d02020134088805700da151c36085b50c0200e4023805f0eca10845eb806b1512003c00c8abe80af000c1538565042e010410681010536088c00d827f000a015c2a386c10b6a18243008039008e017c433806903a201ce270823880af0a9c2b28217041a04440898b9d10da21a402b87a5141e281404a84710d7609d445b80f70261015655883a9069201542d1405f800a151c35e866515861b0430085b50d6a1a3c00d843b000615ac283807f0a22144c09d834500be299c0df8885156101b60018565000a21b428380450ece062403680db0b0a0fc403d406d899e144459a86ae808b15942108bd700d62a24404402b871e2ac41a4807d00560ec2020c21700060a9c2b2829b07c6001408c8b9d171609e2001c003006214d402087c10f52011400185350fe6000c01880410f52001428b87c3025a1d3410b85fd0a761efc29a87c10b1201b43de84a303d21ec432187bb06f21e2c05782a9140e047c5eb8279145604441b986aa80db000c002803100821ecc3e1853b00e6075a020c0030a6a01043ed806d013f0a243b7406d80821f1400180410fba001428b812d0e9e0a9410b85350fb60194097858917ae027c3eb84a308ce29441bc878d03ea01b204fc0050a2e04b428c807304b2014c3ea4041800614d413f8041011f09ec3c3404184fe001400185170a6a21c4096853b0062010407d81ad09ca251a020c005000614d4438853b10d201cc09e4005811e001429a8031013e01043e0409f811e0014018809f050a1ea204fc28b011f001401885350e5a03643a2408d88ce183c0794077855a0aac3a5405f86ce06ea029c1090e9d00ce13d803280870d9c0214029855200a2019c2b50065010e02181b880a312a404640498aca014201fc2ad01fd00d615a8170805b0aac016402b80922402004c2a900690016001801b0876001401580090f8a1f34379874f0aca108415680528013017c047805f0056001400180a30a8a1af433286c11116006c21d82810aca1c94156863d17ae244c01f87291222283c50386c3065e00240f684fd0132097c4ad403f8e6e0ae401f85130a2a140428384e1013d017e0158005000615ac00d843b00be1cbc37b85450ee21b0435e827d1116229c30086650f5601bc03b40938842107420b874b140a1972045ca730b09018e02b84e115a607444cb405f800a006c001802b0a8a1b0430080470d7a1994453888b00be01bc2b5843b00ee1d2421087490aca0ab43bc8063057101de56182b913a200fc0cf85130a2a06ac4d9821f0442141c282820503a617c42ce8625064a13ba037c0d504ca09b202fc02b000a000c00d843b00be151c36086bd1116199413e874d057210843d9874d055a1594031c03f135a145202fc56508761cac39b8725054e1084029c5850a8a133c36086bd1116199415c803f0a2900ae002800300c61cb401582870f52151c36086b71116229c4448b7b01ce09b429487c50aca1bcc3e387cd0b46004404981650fae1c141d581d907e2252c3c6402b8a8a1b0444582b9031a1f3437985a30f8a15943e3876f00ee1ea4153829b04462e740a085450d6e222436086010c1217a444586b50daa22d4396801b08760ae40c2805f0fa60f2c01580cb01ca034c0ab82750b4206fc0d981ab046e014c3c6813f03e6029202fc5450d7a199435b8889071e017c1a4806f074d018e0028063011602843f287df0dee01dc14087708143001403180a10502022a050c0e70006151c35a86c10d6e1b5444588a70c0222241368523154e011c5bd80a0808f010c023821f0dcd028607388a704da) (ReplayFast.packedGroup 6 0xfc01c8049001a0144014801d08760f4c2c8899b00b6000451d805f04fe000c01d884f109a075410a8b570a6e05da000c00d00520f4c2c8899b0e72000400e805b109e141c3e8827f12c600ec42682270fe6066c09a400d809e003402b801d001a09fc01787d0801b007402e8029001a00ec01880010efa014c4278071109a1fcc0f48a5080a700c400087ff0e1220b421d8557003a294c28386d30dba2cdc4f98b5f1536138c1ef8052801b0154031800c80a7014c208406380aa17f401d80630002007441687ff08761f442ab87090efa00a40388a53109a1b4c36e84af12162d7c4f98ba9099e138c3cd80530eba10441ee83df1536163c42785010fe62bac47b823315522c0c0fb80090589015613f806500cd00362fe800d00a900be017800080c7214c19a800080a3012401480510b22259401483d300a216444cd806d00ea0a0c3f9859104ce018a03ac02907a601442c8899b003a01b43f982ab055a131c5ab80770ec608543b2405180da00c4000885300da00c400080510ffe20b4384801d14a61b4c4858ba909c61e6c02981390eb9014e5af88af07fa186c029864080e3155c01880010ffe20b438485df0da6294c028406d8fe601b4153803a80db01b401d82a300df000c3cd406d80da08d40a9805d056d01b601d82a500d3000c3ae406780021f42014c029007d018e2b287a90fae06943ec405780061edc018800d0f6d00a601c801d00521fcc02b805d00c600c401d406380021df43db800d0b22066c053875d01861e6a02bc05700730a2401c803a80af017401d8031001a00042c8819b109a1df43ae81d500ad017613f805e805300a401f405390ea00ca014c029009f000c4294029805201260248031001900be1b787d4805300a400e87f3009200bc01cc0310002013a017c03100021f440188001005e207a019cb53170a03345aa402f806200043be805d0ffe20b43848053022a06fc3cd802f0eba281c05782a917ae08f427d841f0102266452e895b044a0f8c13080b5016609e4044836302f202fc01c402f806200043ff882d0e1200cc5c7802e80c302bc586860480bf000c3e8405b80061df202bc003115e207c44a8a3080ab1edc2fe800080a726341108adf0bf221d45a94029809200c40008853005201463be804f85061f42014c031000200a4426404d8006213a025c27b0fa1012600187b704fe1f42023c0af161901162b2894a8083299c2c7401d803a00fe001885080730b8c198401d807200740188001050a1f42014c1d50051007600e803b80061eda01cc01d0e5600c4000873a8067009401786d307fa242c06e84cf031a016c0b68a5c805f2cdc26984e3004a1abc369851307fa0e0446240298aae2cb426e85270d12242a00ec06704fe0a2c39640138e76000e00180130f5600743f94003805200740014027841209e200ec0050a6a151c36085b501c2298408c86b7111202c445386b50daa2894013816e80070074001856500261d343d482ad0c7a00bc01c878b015e00cc0f686aa807300bc10b80290026000c29a801b003a1d342108565055a1ea45eb808b0f7a0a7437787b30f5a00142a386bd0cca1adc2e888890d8216d408c89ad129e145428085070f7e082413c8101171600e45c387b114460e040e48948805f00a400980050a8200ba015c14702e900a600e80030aca004c0028029006214ec2fe87c10e9a1ea43df82ad007e0a6c14e825307d21eec141864300a21ec2014c01d0006159400980050232006c00087c10ece0384156829b008a088c434829500521e940ed84e1090209c2014c2ad17ae159431e871f08ee02bc0148a0504be1aec3288576804f148c553401d800a2434009801d0076001406d802b0c3621d413682630a4e148c03786570bca222c01880011082204c38e81890006159402087a505560a6c14e82230282056c0af802707e2102c1fd85a915660cb4434850509a21302020c06f01b6062407e85e10b4601c40ad816307f6051201dc17f0f81007601580130006001430d861d1112176401d80010a3600c429d85fd14be1db43dd8b2b003900ee0028013005f046414a402b915e001200ecb211689004e00e801304f61f12009c01d00261dc200ec03b005e000c1538565005614d400285470d6e174444486c10c1216d400d8013173a0a6c00e827b0dea1f343a787c700a610845eb863d028e08d44d6858517d203444978bd30fae09d42ea80cb164e1a145ef8039035208ac16b87cb01322e1c04d89150fa500762b282a705361de437387490ede10845eb8585003a133c5e98235153e175419f806b06c209e43c181010072032c06f827502f206fc0c28097013a049201cc95702461a145ef819100c100be001802b0a6a151c35e86650036004c01d82a70aca00bc13d874f084200e42c2402f854e15942a08749084200ba01dc005121a00aa01cc4cf04f622c43ec402f8b0a133c1a9402b80561f6c009809e805709fc0478013800a046410b802b002615041494013800600ac009801b0faa00bc3a782b30fb600142b581190f8a065c04280ec805f001428d80db0b162002009c02b000a085c1338003005e04bc03287db168a12a425180130f9500be01580010fb500ae015853504fe14ec4368a91000600145c687f30aca00bc2cb804900f100de01e803b04e900ae00d80050006))) (q (q (ReplayFast.packedGroup 6 0xab44d640078aca009c02b805f07760314017800d073d001600380690fd2214c047801500121df42b280010a820014426830d00c6005c036807f0036020c0324005800214d4239850b0009001e3f48853011e000400a80090efa14d4038805d000e1edc2a286c1114e00640058081014e028c033803d0055002e3f48853011e008404e800a80432f5c3f4401590a61fa4000854100420ab400a87b7155a0144002803100010086000899300d1007e004804b0ef9006604780050aca06fc045808d00821a5c0348149053e01dc04b803d02e9005e050804500c600b4556806c801b013c029850d00fa095c150400b811e2fda004c8530fd215940008535001221342a286bd0cca002c15380170046003428a8513099e1404283858500da0254026400d90a61fa40008009109a001429a85450d8217a435b85d10d7a19940058017004600343008adb0ffe1c2400c81bf010a022451882210082016405b8035070a069c23d401990a61fa40008009109a001429a85450d8217a435b85d10d7a199400582a7002e008c00685b504ea032c02380690312010c093400d854e137c28a8343068e00340df82750196011c034818900b6057200bc00b002b00a45638000801b0d041a2847c80171edc000854100121c243ff85350a8a1b040128069109a075435b85d10c02229c35e800510a61fa42b2803f11e226cc56d802100b22ab429b809f0091002600088530a8214d43ff870900121edc2a286c11116229c300802500d2007c00c400990a600043f4854100520a9c556800b002a003454484f7047a2f5c42987e9054e002c004801717ba010200bc00b0fa2002413e80f88013214c3f48001054e002400b4015854e01b4506822f0d5207e401b400b90a61fa401480010a822ab4005806900021f4413e890d0025002e00a800b054e1594030806b161a052403880a48033024c00c8aad00b9007e037801e813f133c04f401f839a24dc44f82b90442007c132811d01d501be0e18263128900be19d839f005d003e04d807917ae003a02ec05d00dd0186030806e800f001c0374011802201ba023c04700dd0196032806e80cf019c03740a7932a01ba052c2350151028e085806e8037006c0374021804201ba022c04500dd0286053806e813f112c037402d805a01ba04ec6e500dd026e503806e8133256c0374097847e01ba04ac22900dd024e15a806e81030204037409189f601ba047c2ab00dd02360f6806e81170784037408983ca01ba042c1f300dd01fe12f806e80f30aa40374019803201ba03bc22500dd01d601487b680e7000443d892309c6134c35a86c10d6e1b54445889700722a6c4f983df0109006600c88d480c707bc037405d803201c42ba403d80ba00f2028c01900a201ac27585610b75014600c8582805f0144017404d80a21332008c0af00210126332888f08fa00d428a403d80e60122014c001009a1e6c29a802910a61394031402980f200f403a8028807b006403f40298052006401e84f1047a01dc03fc583054e1fa201ec03d0fd101e6026879b000201e4043885280f301e4000801901122fd411e807f0c61022600082b30c6101e6014833306760224429801909e215fc2c082b300f10226000804d0f36021e272887a80ff106c53f403d80320a9c2c0402980021f44426804d0f36138438487ff04f61df401486cd0cee1a9c36d85150a2214d4002802311d2264c499819506f616343ae803d00fe1102011c92300521b0435b86a70c02174427081d1044211f428a8b7100460c1c01a404d8fd20a8c0268853010e158c1f28582809b022438487ff00c21d7402686c10d6e222c44b80388113000400ec01d10f5013602685450001021e15188530aca214c2c08bf509ea08f203fc32707ba214c1f8800102a601343f48087000a01fc3348545082a2f3c360407f80020134384884d03a215143608601044201fc02c8004810f15941568a8900d608f2008c7e7010d001e05782a9161a2f5c00380110d51021e057817302f20524455406d80ee01d4007403980da00e2012c06d00490216036841080ff01b42e2405580da168a029c05300a900662b280030fd1005e3ae890d0e75003e00b8019001e010203ec3eb07da14ca01ecaed007901ee270854880f310ec213405d833a017203bc41700b901d620e805c80e7068c02e407188420172036c003105900c601880f080cf097c12e804880cb08a4279824c80c7155c43f403586820b6401a838480bf013c299400981ea002202ec0031095016e0a08b9c809b14d40004027804e013202bcb3f00990156459804c80a70824026405188da0132027c4670099012600188cc8083000c354403f913a076c2708a12807b27ec020403b831200c4311403996be0ff4081896a806b18a4324402f8ace14ca014c687116a0c2c2a24021856a00d42878580803b1374426401b83de00f2008c0f7012100260fc8274800f2ec40408008800b001c21d80010a6a0014001873b109a1fa43e8856504fa1edc00885370eba0ab414d822300361e6c0ed879b0a8a1b0430480728037244c4888a0f119a1f9c4e0401180061f4439d827d0f6e21343ff8709105a000429a85450d82222c4538b7b0021001e0008535000e006c39d4005800214d400e80010a6a00144298557127d0076010884c801b159415385848003) (ReplayFast.packedGroup 2 0x142b585410b2601d2003c013000a155c00085350ffe1c243f4854510fe1b0435b84e51116225c2b883f10c46061401c806900f20042002c0090efa001400982810fa10016002801f0f6e0004003807b1099001e3e8800110a60054004877d0fd2159429a80070a0e23f431186bd0312199403485370a22)) (q (ReplayFast.packedGroup 1 0x2c3be806300021fa42ab85350fa203c40398053001a00ec034400d80f2026c0078bff01220262005c00112461b0444588a70b4a00cc02a40098002) (ReplayFast.packedGroup 0 0xc0008005003a000400280870e121ffc00280070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h31 h32 h44 h52 h56 h58 h63 h89 h92 h106 h122 h123
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4086 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,Z917,Z2341,Z3515⟩,⟨Z293,(R u92 Z1428 92),Z2586,Z3769⟩,⟨Z493,Z1819,Z2806,Z3915⟩,⟨(R u71 Z746 71),(R u56 Z2030 56),(R Z3206 u122 122),Z3992⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4106,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z996 u24 24) u28 28) u52 52),Z2371,Z3618⟩,⟨(R u7 Z339 7),(R (R Z1499 u89 89) u95 95),(R Z2646 u123 123),Z3823⟩,⟨(R (R Z569 u28 28) u44 44),Z1869,(R u57 Z2924 57),Z3935⟩,⟨Z797,Z2126,Z3322,Z4011⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,Z1109,(R (R Z2458 u44 44) u64 64),Z3665⟩,⟨(R u65 Z418 65),(R u37 (R u1 Z1677 1) 37),Z2722,Z3864⟩,⟨Z599,(R u37 Z1906 37),Z3052,Z3954⟩,⟨Z865,(R Z2220 u123 123),Z3384,Z4031⟩⟩,⟨⟨⟨Z164,Z4148,Z164,Z164⟩,(R (R Z1233 u96 96) u120 120),(R u57 Z2499 57),Z3733⟩,⟨Z456,Z1754,(R u56 Z2766 56),Z3896⟩,⟨(R Z677 u30 30),(R u101 Z1941 101),(R u121 Z3136 121),Z3973⟩,⟨Z891,Z2299,Z3445,(R Z4052 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,Z952,Z2346,Z3534⟩,⟨(R u71 Z319 71),(R u92 Z1435 92),(R Z2592 u122 122),Z3780⟩,⟨(R (R Z519 u15 15) u27 27),(R (R Z1839 u44 44) u52 52),(R u63 Z2817 63),(R Z3921 u106 106)⟩,⟨(R u32 Z770 32),(R Z2060 u120 120),(R u63 (R u31 Z3229 31) 63),Z3997⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4111,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1058,Z2382,Z3635⟩,⟨(R u71 Z362 71),Z1534,Z2681,Z3829⟩,⟨(R u92 Z575 92),(R u37 Z1882 37),(R u57 Z2928 57),Z3941⟩,⟨Z811,(R (R Z2141 u44 44) u58 58),Z3327,(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4132 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1124,Z2464,Z3691⟩,⟨(R Z436 u89 89),(R u101 (R u65 Z1703 65) 101),(R u101 Z2742 101),Z3874⟩,⟨Z631,(R u37 Z1910 37),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3960⟩,⟨Z871,Z2255,Z3412,(R Z4037 u27 27)⟩⟩,⟨⟨⟨Z185,Z4155,Z185,Z185⟩,Z1296,(R u121 Z2519 121),Z3746⟩,⟨Z460,(R Z1762 u106 106),Z2770,Z3900⟩,⟨Z685,(R u37 (R u7 Z1971 7) 37),(R u121 Z3150 121),Z3978⟩,⟨Z899,(R u101 Z2317 101),Z3458,(R (R Z4056 u29 29) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,Z2351,Z3568⟩,⟨(R u71 Z327 71),(R (R u92 Z1442 92) u96 96),(R Z2615 u52 52),Z3786⟩,⟨Z535,Z1847,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3925⟩,⟨(R u32 Z775 32),(R u57 Z2070 57),Z3302,Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),(R u63 Z2394 63),Z3647⟩,⟨(R u71 Z367 71),Z1544,Z2688,Z3833⟩,⟨(R u92 Z582 92),(R u101 Z1890 101),(R u121 Z2942 121),Z3946⟩,⟨(R u65 Z840 65),(R Z2191 u44 44),Z3335,Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4137 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),Z2483,Z3712⟩,⟨Z446,Z1726,(R u56 Z2754 56),Z3878⟩,⟨(R Z651 u69 69),(R u101 Z1932 101),(R u92 Z3098 92),(R Z3964 u29 29)⟩,⟨Z877,Z2259,Z3428,(R (R Z4041 u27 27) u106 106)⟩⟩,⟨⟨⟨Z261,Z4165,Z261,Z261⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2537,Z3757⟩,⟨Z477,Z1787,Z2784,Z3904⟩,⟨Z700,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3983 u29 29)⟩,⟨Z904,Z2329,Z3500,(R Z4060 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4100,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z991 u24 24) u28 28),Z2359,Z3614⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1494 u89 89) u95 95),(R Z2641 u123 123),Z3792⟩,⟨Z546,Z1854,(R u57 Z2920 57),Z3929⟩,⟨(R Z780 u15 15),(R u121 Z2102 121),Z3317,Z4007⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1098 u24 24) u30 30),(R Z2432 u127 127),Z3656⟩,⟨(R u1 Z389 1),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),Z2700,Z3860⟩,⟨Z590,(R u101 Z1899 101),(R u57 Z3002 57),Z3950⟩,⟨(R u65 Z853 65),Z2196,Z3353,Z4026⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,(R u71 Z1174 71),Z2488,Z3718⟩,⟨Z452,Z1734,Z2760,Z3882⟩,⟨Z665,(R u101 Z1937 101),(R u57 Z3110 57),Z3969⟩,⟨Z881,Z2269,Z3434,(R Z4045 u27 27)⟩⟩,⟨⟨Z287,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R Z2563 u52 52) u58 58),Z3761⟩,⟨(R Z488 u106 106),Z1813,Z2797,(R Z3908 u29 29)⟩,⟨Z704,(R u56 Z2023 56),Z3193,Z3988⟩,⟨Z910,Z2335,Z3509,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4087,(R u1 Z7 1),(R u1 Z7 1)⟩,Z921,Z2342,Z3528⟩,⟨(R Z295 u69 69),(R u92 Z1429 92),(R Z2588 u122 122),Z3775⟩,⟨Z497,Z1822,(R u56 Z2807 56),Z3918⟩,⟨(R Z754 u95 95),(R u56 Z2031 56),(R Z3207 u122 122),Z3993⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,Z2375,Z3619⟩,⟨(R u7 Z341 7),Z1531,Z2675,Z3826⟩,⟨(R (R Z570 u28 28) u44 44),Z1870,(R u57 Z2925 57),Z3936⟩,⟨Z799,Z2135,Z3323,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4127,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,(R Z2459 u64 64),Z3666⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),Z3866⟩,⟨(R (R (R Z620 u5 5) u15 15) u29 29),(R u37 Z1907 37),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3955⟩,⟨Z866,(R Z2221 u123 123),Z3385,Z4032⟩⟩,⟨⟨⟨Z178,Z4150,Z178,Z178⟩,(R u57 Z1244 57),(R u57 Z2503 57),Z3735⟩,⟨Z457,Z1757,(R u56 Z2767 56),Z3897⟩,⟨(R Z678 u30 30),Z1957,(R u121 Z3137 121),Z3974⟩,⟨Z892,(R u101 Z2307 101),Z3446,(R Z4053 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,Z2347,Z3563⟩,⟨(R u71 Z320 71),(R u92 Z1436 92),(R Z2593 u122 122),Z3782⟩,⟨Z522,(R (R Z1842 u44 44) u52 52),(R (R Z2853 u120 120) u127 127),(R Z3922 u106 106)⟩,⟨Z771,(R Z2061 u120 120),(R u63 (R u31 Z3230 31) 63),Z3999⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1060,Z2383,Z3641⟩,⟨(R u71 Z363 71),Z1535,Z2682,Z3830⟩,⟨Z576,(R u37 Z1883 37),(R (R u57 Z2929 57) u58 58),Z3942⟩,⟨(R u1 Z814 1),(R Z2142 u58 58),Z3328,(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4133 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1126,Z2469,Z3696⟩,⟨Z440,(R u101 (R u65 Z1704 65) 101),(R u101 Z2745 101),Z3875⟩,⟨Z632,(R u37 Z1912 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3961⟩,⟨Z873,Z2256,Z3424,(R Z4038 u27 27)⟩⟩,⟨⟨⟨Z188,Z4156,Z188,Z188⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2523 121),Z3749⟩,⟨Z462,(R Z1763 u106 106),Z2771,Z3901⟩,⟨Z693,(R u37 (R u7 Z1973 7) 37),Z3158,Z3980⟩,⟨Z901,(R u101 Z2320 101),Z3469,(R Z4057 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4097,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,Z2353,Z3569⟩,⟨(R u71 Z330 71),(R (R u92 Z1445 92) u96 96),(R Z2616 u52 52),Z3787⟩,⟨Z538,Z1848,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3926⟩,⟨Z776,(R u57 Z2074 57),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4004⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4117,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1075 u69 69),(R Z2404 u15 15),Z3651⟩,⟨(R u71 Z368 71),Z1545,Z2693,Z3854⟩,⟨(R u92 Z584 92),(R u101 Z1892 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3947⟩,⟨(R u65 Z843 65),(R Z2193 u44 44),Z3337,Z4023⟩⟩,⟨⟨⟨Z141,(R Z4138 u106 106),Z141,Z141⟩,(R u71 Z1165 71),Z2485,Z3713⟩,⟨Z447,Z1727,(R u56 Z2755 56),Z3879⟩,⟨Z652,(R u101 Z1933 101),(R (R Z3099 u122 122) u123 123),Z3966⟩,⟨Z878,Z2266,Z3430,(R Z4042 u27 27)⟩⟩,⟨⟨(R Z269 u5 5),(R u92 Z1328 92),Z2541,Z3758⟩,⟨Z478,Z1788,Z2786,(R Z3905 u27 27)⟩,⟨Z701,(R u101 (R u71 Z1999 71) 101),(R (R Z3183 u30 30) u58 58),Z3985⟩,⟨Z907,Z2330,Z3501,(R Z4062 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4103,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z992 u24 24) u28 28) u52 52),Z2365,Z3615⟩,⟨Z334,(R (R Z1495 u89 89) u95 95),(R Z2642 u123 123),Z3803⟩,⟨Z551,Z1865,(R u57 Z2921 57),Z3930⟩,⟨Z785,(R u121 Z2106 121),Z3318,(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4121,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1099 u24 24),Z2435,Z3658⟩,⟨(R u1 Z398 1),Z1659,(R u37 Z2703 37),Z3861⟩,⟨(R u92 Z591 92),(R u101 Z1901 101),(R u63 (R u57 Z3010 57) 63),(R Z3951 u106 106)⟩,⟨(R u65 Z856 65),Z2211,Z3372,Z4027⟩⟩,⟨⟨⟨Z160,Z4144,Z160,Z160⟩,(R Z1177 u95 95),(R u57 Z2490 57),Z3719⟩,⟨Z453,Z1735,Z2762,Z3883⟩,⟨(R Z673 u30 30),(R u101 Z1938 101),(R u57 Z3111 57),Z3970⟩,⟨Z882,(R Z2270 u106 106),Z3436,(R Z4047 u27 27)⟩⟩,⟨⟨Z288,(R u92 Z1422 92),(R (R Z2565 u52 52) u58 58),Z3762⟩,⟨(R Z489 u106 106),Z1814,Z2798,Z3912⟩,⟨(R u71 Z733 71),(R u56 Z2025 56),Z3198,Z3989⟩,⟨Z911,Z2336,Z3510,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4088,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z943 u23 23) u27 27),Z2343,Z3530⟩,⟨(R Z296 u69 69),(R u92 Z1430 92),(R Z2589 u122 122),Z3776⟩,⟨(R (R Z514 u15 15) u27 27),Z1825,(R u63 (R u56 Z2808 56) 63),Z3919⟩,⟨Z758,Z2033,(R Z3209 u122 122),Z3994⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4108,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1051,(R Z2376 u106 106),Z3620⟩,⟨(R u7 Z343 7),Z1532,Z2676,Z3827⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 Z1874 37),(R u57 Z2926 57),Z3939⟩,⟨(R Z805 u96 96),(R (R Z2138 u44 44) u58 58),Z3324,Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4128,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1115,(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨(R u65 Z428 65),(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),Z3868⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u37 Z1908 37),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3957⟩,⟨Z868,(R Z2222 u123 123),Z3386,(R (R Z4034 u27 27) u29 29)⟩⟩,⟨⟨⟨Z180,Z4151,Z180,Z180⟩,(R u57 Z1245 57),Z2511,Z3737⟩,⟨Z458,(R Z1759 u106 106),(R u56 Z2768 56),Z3898⟩,⟨Z679,Z1958,(R u121 Z3138 121),Z3975⟩,⟨Z895,(R u101 Z2310 101),Z3452,(R Z4054 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,Z2348,Z3564⟩,⟨(R u71 Z321 71),(R u92 Z1440 92),Z2594,Z3783⟩,⟨Z523,(R (R Z1843 u44 44) u52 52),(R (R Z2856 u120 120) u127 127),Z3923⟩,⟨(R u32 Z772 32),Z2064,(R u63 (R u31 Z3231 31) 63),(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4114 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1064,(R u63 Z2385 63),Z3644⟩,⟨(R u71 Z365 71),Z1536,Z2683,Z3831⟩,⟨(R u92 Z578 92),(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),(R Z3943 u27 27)⟩,⟨(R u1 Z819 1),(R (R Z2143 u44 44) u58 58),Z3331,Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4134 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1127,Z2473,Z3708⟩,⟨Z443,Z1712,Z2748,Z3876⟩,⟨Z635,(R u37 Z1913 37),(R u92 Z3096 92),Z3962⟩,⟨Z875,Z2257,Z3425,(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z190,Z4159,Z190,Z190⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2525 121),Z3752⟩,⟨Z467,Z1765,Z2772,Z3902⟩,⟨Z694,(R u37 (R u7 Z1974 7) 37),(R (R Z3179 u58 58) u64 64),Z3981⟩,⟨Z902,(R u101 Z2322 101),Z3472,(R Z4058 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,Z968,Z2355,Z3570⟩,⟨(R u71 Z331 71),(R (R u92 Z1446 92) u96 96),(R Z2618 u52 52),Z3789⟩,⟨Z540,Z1850,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3927⟩,⟨(R u32 Z777 32),(R u57 Z2076 57),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4005⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4118,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,Z2409,Z3653⟩,⟨(R u71 Z370 71),Z1546,(R Z2695 u120 120),Z3858⟩,⟨(R u92 Z588 92),(R u101 Z1895 101),(R u63 (R u57 Z3000 57) 63),Z3948⟩,⟨(R u65 Z847 65),(R Z2194 u44 44),Z3339,Z4024⟩⟩,⟨⟨⟨Z155,Z4140,Z155,Z155⟩,(R u71 Z1167 71),Z2486,Z3715⟩,⟨Z450,Z1729,(R u56 Z2757 56),Z3880⟩,⟨Z656,(R u101 Z1934 101),Z3105,Z3967⟩,⟨Z879,Z2267,Z3432,(R Z4043 u27 27)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1339 u89 89) u122 122),Z2560,Z3759⟩,⟨Z480,Z1791,Z2788,(R Z3906 u27 27)⟩,⟨Z702,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3986⟩,⟨Z908,Z2332,Z3505,(R Z4063 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4104,Z35,Z35⟩,(R (R Z994 u28 28) u52 52),Z2369,Z3616⟩,⟨(R u7 Z335 7),(R (R Z1496 u89 89) u95 95),(R Z2644 u123 123),Z3809⟩,⟨Z557,Z1866,(R u57 Z2922 57),Z3933⟩,⟨Z788,(R u121 Z2109 121),Z3319,Z4009⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1102 u24 24) u30 30),Z2450,Z3660⟩,⟨(R u1 Z401 1),(R u37 (R u1 Z1666 1) 37),(R u37 Z2706 37),Z3862⟩,⟨(R u92 Z592 92),(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3011 57) 63),Z3952⟩,⟨(R Z859 u89 89),(R Z2217 u123 123),Z3373,Z4028⟩⟩,⟨⟨⟨Z161,Z4145,Z161,Z161⟩,Z1209,(R u57 Z2493 57),Z3722⟩,⟨Z454,Z1750,(R u56 Z2764 56),Z3886⟩,⟨Z674,(R u101 Z1939 101),(R u63 (R u57 Z3116 57) 63),(R Z3971 u106 106)⟩,⟨Z884,Z2276,Z3437,(R Z4048 u27 27)⟩⟩,⟨⟨Z290,(R u92 Z1423 92),(R (R Z2567 u52 52) u58 58),Z3763⟩,⟨(R Z490 u106 106),Z1817,Z2799,Z3913⟩,⟨(R u71 Z740 71),(R u56 Z2028 56),Z3199,(R Z3990 u106 106)⟩,⟨Z912,Z2339,Z3512,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z947,Z2345,Z3531⟩,⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R u92 Z1434 92),(R Z2591 u122 122),Z3778⟩,⟨(R Z515 u15 15),Z1831,(R u63 (R u56 Z2811 56) 63),Z3920⟩,⟨Z769,Z2048,(R Z3210 u122 122),Z3996⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4109,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1054,(R Z2377 u106 106),Z3632⟩,⟨(R u71 Z361 71),Z1533,Z2677,Z3828⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z1875 37),(R u57 Z2927 57),Z3940⟩,⟨(R Z809 u96 96),(R (R Z2140 u44 44) u58 58),Z3326,Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4129,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1123,(R (R Z2461 u44 44) u64 64),Z3689⟩,⟨(R u65 Z431 65),(R u101 (R u65 Z1698 65) 101),(R u101 Z2738 101),Z3873⟩,⟨Z628,(R u37 Z1909 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3958⟩,⟨Z869,Z2254,Z3390,(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z182,Z4153,Z182,Z182⟩,Z1288,(R u121 Z2516 121),Z3742⟩,⟨Z459,(R Z1760 u106 106),(R u56 Z2769 56),Z3899⟩,⟨Z682,(R u37 (R u7 Z1962 7) 37),(R u121 Z3149 121),Z3977⟩,⟨Z897,(R u101 Z2311 101),Z3454,(R Z4055 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4093,(R u65 Z23 65),(R u65 Z23 65)⟩,Z961,Z2349,Z3566⟩,⟨(R u71 Z322 71),(R (R u92 Z1441 92) u96 96),Z2613,Z3784⟩,⟨Z529,(R (R Z1844 u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3924⟩,⟨(R u32 Z774 32),(R u57 Z2067 57),(R (R u63 Z3232 63) u64 64),(R Z4001 u29 29)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4115 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1067,(R u63 Z2388 63),Z3645⟩,⟨(R u71 Z366 71),Z1543,Z2687,Z3832⟩,⟨(R u92 Z580 92),(R u101 Z1889 101),(R u121 Z2940 121),(R Z3944 u29 29)⟩,⟨(R u1 Z825 1),Z2170,Z3333,Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4135 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1128,Z2482,Z3710⟩,⟨Z444,Z1723,Z2753,Z3877⟩,⟨(R Z647 u69 69),(R u37 Z1915 37),(R u92 Z3097 92),(R Z3963 u27 27)⟩,⟨Z876,Z2258,Z3427,(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z247,Z4160,Z247,Z247⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2529 121),Z3754⟩,⟨Z472,Z1773,Z2778,Z3903⟩,⟨Z699,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3982 u27 27)⟩,⟨Z903,Z2325,Z3489,(R Z4059 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,Z2358,Z3613⟩,⟨(R u71 Z332 71),Z1493,(R Z2619 u52 52),Z3791⟩,⟨Z541,Z1852,(R u57 Z2919 57),Z3928⟩,⟨(R u32 Z778 32),(R u57 Z2080 57),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4006⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4119,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1097 u24 24) u30 30),Z2415,Z3654⟩,⟨Z387,(R Z1552 u96 96),(R Z2699 u120 120),Z3859⟩,⟨(R u92 Z589 92),(R u101 Z1896 101),(R u57 Z3001 57),Z3949⟩,⟨(R u65 Z849 65),(R Z2195 u44 44),Z3351,(R Z4025 u106 106)⟩⟩,⟨⟨⟨Z157,Z4141,Z157,Z157⟩,(R u71 Z1171 71),Z2487,Z3716⟩,⟨Z451,Z1732,Z2758,Z3881⟩,⟨Z663,(R u101 Z1936 101),(R u63 (R u57 Z3106 57) 63),Z3968⟩,⟨Z880,Z2268,Z3433,(R Z4044 u27 27)⟩⟩,⟨⟨Z284,(R u92 Z1375 92),(R (R Z2562 u52 52) u58 58),Z3760⟩,⟨Z483,Z1799,Z2796,(R Z3907 u29 29)⟩,⟨Z703,Z2011,Z3186,Z3987⟩,⟨Z909,Z2333,Z3508,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4105 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z995 u24 24) u28 28) u52 52),Z2370,Z3617⟩,⟨(R u7 Z336 7),(R Z1498 u89 89),(R Z2645 u123 123),Z3811⟩,⟨(R Z567 u28 28),Z1868,(R u57 Z2923 57),Z3934⟩,⟨Z795,(R Z2112 u106 106),Z3321,Z4010⟩⟩,⟨⟨⟨Z87,Z4123,Z87,Z87⟩,Z1108,(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R u65 Z415 65),(R u37 (R u1 Z1672 1) 37),(R u37 Z2712 37),Z3863⟩,⟨Z594,Z1905,(R u57 Z3013 57),Z3953⟩,⟨Z864,(R Z2219 u123 123),Z3382,Z4029⟩⟩,⟨⟨⟨Z163,Z4147,Z163,Z163⟩,Z1220,(R u57 Z2497 57),Z3724⟩,⟨Z455,Z1751,(R u56 Z2765 56),Z3895⟩,⟨(R Z675 u30 30),(R u101 Z1940 101),(R u63 (R u57 Z3117 57) 63),Z3972⟩,⟨Z889,(R u37 Z2278 37),Z3439,(R Z4051 u29 29)⟩⟩,⟨⟨Z291,(R u92 Z1424 92),Z2577,Z3764⟩,⟨(R Z492 u106 106),Z1818,(R Z2802 u120 120),Z3914⟩,⟨(R u71 Z742 71),Z2029,(R Z3205 u122 122),Z3991⟩,⟨Z916,Z2340,Z3514,(R Z4085 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
