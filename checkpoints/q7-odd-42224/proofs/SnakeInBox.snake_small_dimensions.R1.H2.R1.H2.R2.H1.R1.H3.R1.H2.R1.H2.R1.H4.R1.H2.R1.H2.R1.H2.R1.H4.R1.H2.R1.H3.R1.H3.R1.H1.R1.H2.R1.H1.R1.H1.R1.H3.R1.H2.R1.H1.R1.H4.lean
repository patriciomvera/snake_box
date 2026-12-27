import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2482209 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138548666662936) (lf 155653) (lf 155653)) (lf 125905692565637) (lf 1925315) (lf 7047028777)) (node (node (lf 647185) (lf 15436611686) (lf 647185) (lf 647185)) (lf 95119165653132) (lf 14564368581) (lf 679987)) (node (lf 2080563219) (lf 1531963) (lf 105180088500219139439820828) (lf 141304291885280)) (node (lf 14966595743) (lf 55531042086981) (lf 9445746397715736690848) (lf 3342663))) (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (lf 1035923583082487942) (lf 14832738445) (lf 16846282987)) (node (node (lf 1140957193) (lf 117661166649416) (lf 1140957193) (lf 1140957193)) (lf 11745452199) (lf 9076798001593970114710) (lf 139654554501334)) (node (lf 10805780617) (lf 68723570860077) (lf 121510330736797) (lf 3326217)) (node (lf 10625473221738958618640) (lf 8412670172895966150788) (lf 6778806341) (lf 3277151))) (node (node (node (lf 22541666164741) (lf 12886310956) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 53331750363153) (lf 630829)) (node (node (lf 14027202705) (lf 16912449615) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 6241869907) (lf 17114816699)) (node (lf 120409073868947) (lf 11732696719070832476190) (lf 105784551419033653416149022) (lf 3211553)) (node (lf 6644080675) (lf 44535120437257) (lf 61029808136231) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 13893058618) (lf 110512261243017) (lf 110512261243017)) (lf 129204361715875) (lf 14430150867) (lf 140203773485287)) (node (node (lf 10537345157) (lf 126458870415456) (lf 10537345157) (lf 10537345157)) (lf 12416606373) (lf 53332555817045) (lf 69827176546398)) (node (lf 14832345229) (lf 869299194036617376) (lf 53332690051105) (lf 3178813)) (node (lf 55528088969221) (lf 8560262138234951729288) (lf 57731273498665) (lf 16912539772)))) (node (node (node (node (lf 1106053) (lf 102265050841116) (lf 1106053) (lf 1106053)) (lf 25841275035683) (lf 5436448837) (lf 128108474212521)) (node (node (lf 1216014783430770704) (lf 1597519) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 4228259887) (lf 52232641470487) (lf 2023635)) (node (lf 118207768879251) (lf 2287666513556575436826) (lf 139103322218715) (lf 3195139)) (node (lf 12819095703) (lf 11953940565911115702276) (lf 7181475939) (lf 3260747))) (node (node (node (lf 1122437) (lf 13087604776) (lf 1122437) (lf 1122437)) (lf 26940786663433) (lf 647239) (lf 1126030764498763946)) (node (node (lf 5435957257) (lf 138551887888456) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 123709622509721) (lf 8389615675)) (node (lf 1269787) (lf 1423205656064114732) (lf 8265136760400524181660) (lf 3244303)) (node (lf 123708011454623) (lf 1468229558850879559) (lf 127558718603460) (lf 3195235))) (node (node (node (lf 40133852274697) (lf 13892943916) (lf 40133852274697) (lf 40133852274697)) (lf 58827831877675) (lf 123709085556937) (lf 13429788190295175299116)) (node (node (lf 5570256915) (lf 117661971955796) (lf 5570256915) (lf 5570256915)) (lf 797232803100295312) (lf 6107586587) (lf 8389615709)) (node (lf 981886983952621714) (lf 140200686117039) (lf 123710025195735) (lf 3178789)) (node (lf 11208532131) (lf 468418346611163144) (lf 495453140528185382) (lf 11543830572))) (node (node (node (lf 15944059559941) (lf 125356808634426) (lf 15944059559941) (lf 15944059559941)) (lf 1053944579064430763) (lf 14430134419) (lf 1144045712696787118)) (node (node (lf 1745049) (lf 138553766936676) (lf 1745049) (lf 1745049)) (lf 4228276247) (lf 51133398294557) (lf 572024230268092478)) (node (lf 2214846487) (lf 9445602264933327044768) (lf 436900847076114464) (lf 3309885)) (node (lf 125905424130211) (lf 745549) (lf 7047274569) (lf 94568200896536)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 630853) (lf 128108407095464)) (node (node (lf 1695889) (lf 15033983072) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 51682885648406) (lf 2056371)) (node (lf 1253401) (lf 4501284809600976371738) (lf 139103053766813) (lf 3260675)) (node (lf 1318945) (lf 125908377215173) (lf 13060772241828668530722) (lf 3211601))) (node (node (node (lf 1613957) (lf 116559507521576) (lf 1613957) (lf 1613957)) (lf 468400752277372936) (lf 1695943) (lf 8389484645)) (node (node (lf 2951695242168969035784) (lf 14362001487) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719405) (lf 119311307448473) (lf 8255266875)) (node (lf 50031738707987) (lf 1564735) (lf 53332690034719) (lf 3211543)) (node (lf 106113677861009) (lf 8486430125394151096454) (lf 125909249589412) (lf 3178861))) (node (node (node (lf 9740205143287027277828) (lf 125355869110316) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10994736881380318609451) (lf 1728595) (lf 7449960495)) (node (node (lf 1466515) (lf 138552693194836) (lf 1466515) (lf 1466515)) (lf 417811) (lf 16846135515) (lf 140754468946140)) (node (lf 51131384602653) (lf 1144019871287591070) (lf 140202833862815) (lf 3211559)) (node (lf 12013854883) (lf 119311039013061) (lf 8781695141208057757862) (lf 13422878792))) (node (node (node (lf 86321394720901) (lf 1597632) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 50583239802948) (lf 7449747505)) (node (node (lf 1745029) (lf 139654889193596) (lf 1745029) (lf 1745029)) (lf 4161159190) (lf 53332555767837) (lf 9445881521099733975230)) (node (lf 6375596059) (lf 1728707) (lf 123710025212065) (lf 3350935)) (node (lf 11611218085) (lf 1486246157188972620) (lf 7047258185) (lf 109961363914776)))) (node (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (lf 10847144907794660253730) (lf 14832771277) (lf 876587)) (node (node (lf 1695903) (lf 17047249022) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 8191327264458147414166) (lf 1126035161941164210)) (node (lf 17593863946248) (lf 1126004372998078618) (lf 139103322218701) (lf 3350935)) (node (lf 18143888220177) (lf 125907840311429) (lf 15772475619) (lf 3277149))) (node (node (node (lf 1368199) (lf 126455112319016) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 53331750395977) (lf 827469)) (node (node (lf 11879456905) (lf 15301640271) (lf 11879456905) (lf 11879456905)) (lf 3288702993) (lf 1008925627905540248) (lf 16980599003)) (node (lf 102815008792731) (lf 69823216705583) (lf 69825364451415) (lf 3244315)) (node (lf 8264866511433774596240) (lf 57729259987013) (lf 61029942616103) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 12886425658) (lf 110511187370117) (lf 110511187370117)) (lf 102815948431523) (lf 6107619411) (lf 69826438324327)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 1466531) (lf 14698569883) (lf 17181941980)) (node (lf 10805813403) (lf 141300197744825) (lf 8265145767599913156766) (lf 3244331)) (node (lf 24741763391523) (lf 128107668906121) (lf 1908841) (lf 14362402902))) (node (node (node (lf 774704907479523460) (lf 14228652116) (lf 774704907479523460) (lf 774704907479523460)) (lf 97318390292621) (lf 121510330785989) (lf 1007699)) (node (lf 1677910035) (lf 12953526425) (lf 68725718556749) (lf 141304359002337)) (node (lf 3468267126628559306774) (lf 55530505183301) (lf 141302345375905) (lf 3260741)) (node (lf 15369314469) (lf 1925325) (lf 57731139051561) (lf 117657945423896))))) (node (node (node (node (node (lf 286725) (lf 139648178307096) (lf 286725) (lf 286725)) (lf 15369281669) (lf 1925339) (lf 128108608659657)) (node (node (lf 385055) (lf 16913006716) (lf 385055) (lf 385055)) (lf 96768634421388) (lf 14832804037) (lf 67076786634802)) (node (lf 5838659603) (lf 34638710399019) (lf 105181121531399715726917660) (lf 141304291655872)) (node (lf 10671579287) (lf 55531042021381) (lf 9445746396616225063072) (lf 3162443))) (node (node (node (lf 4630585349) (lf 94569274638376) (lf 4630585349) (lf 4630585349)) (lf 1035923583015338118) (lf 990906280989720716) (lf 16040943787)) (node (node (lf 2214731789) (lf 123158724870216) (lf 2214731789) (lf 2214731789)) (lf 12819226795) (lf 123709622509781) (lf 2056315)) (node (lf 14563942553) (lf 68723570860061) (lf 139103053717661) (lf 3244301)) (node (lf 10625756950164884652048) (lf 1630279) (lf 55531981545509) (lf 3293535))) (node (node (node (lf 40133852209157) (lf 13087637548) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034107016) (lf 5436416017) (lf 8389435469)) (node (node (lf 7674638256168252833928) (lf 16913129596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 6241869851) (lf 16846250171)) (node (lf 837756402579759250) (lf 106115691405487) (lf 105785658228184424664121374) (lf 3244321)) (node (lf 2886000675) (lf 468418346611163204) (lf 495453140528414790) (lf 10201653272))) (node (node (node (lf 6198790635083801870468) (lf 116560715481146) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167055019) (lf 14698586323) (lf 140203773485231)) (node (node (lf 1286297) (lf 138553498501216) (lf 1286297) (lf 1286297)) (lf 1515685) (lf 68725987057755) (lf 69827176546366)) (node (lf 990879889489084556) (lf 1153027620231119024) (lf 53332555735073) (lf 3195197)) (node (lf 10773348923200854310916) (lf 8560262142083443769480) (lf 860263) (lf 17046757502)))) (node (node (node (node (lf 1204357) (lf 12886179868) (lf 1204357) (lf 1204357)) (lf 2751782947) (lf 6241787981) (lf 128108541542600)) (node (node (lf 1187975) (lf 1695939) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 47834326425623) (lf 2023603)) (node (lf 711652314142883974) (lf 4501284810151336230954) (lf 123709890977949) (lf 3219847)) (node (lf 14966579351) (lf 117111747322053) (lf 6778806307) (lf 3293515))) (node (node (node (lf 1155205) (lf 109962437656616) (lf 1155205) (lf 1155205)) (lf 26940786647049) (lf 778319) (lf 876645)) (node (node (lf 3288604689) (lf 139651399532616) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 119311441666201) (lf 8523833451)) (node (lf 32437673631771) (lf 1423205656064114716) (lf 1826911) (lf 3260687)) (node (lf 106113677893785) (lf 1468229559387799623) (lf 127558718603428) (lf 3228003))) (node (node (node (lf 40134926016521) (lf 116559775957036) (lf 40134926016521) (lf 40134926016521)) (lf 32438747488291) (lf 123709085524113) (lf 1957999)) (node (node (lf 369322658980085779) (lf 123159530176596) (lf 369322658980085779) (lf 369322658980085779)) (lf 1466419) (lf 4501428942933745877018) (lf 8389369917)) (node (lf 1286173) (lf 140200686117023) (lf 140202833862875) (lf 3227941)) (node (lf 11476967587) (lf 468418346611146760) (lf 128108608413863) (lf 12483354682))) (node (node (node (lf 42334217707533) (lf 126456320278586) (lf 42334217707533) (lf 42334217707533)) (lf 1053944579064422562) (lf 14698569875) (lf 909417)) (node (node (lf 1286277) (lf 139653278580836) (lf 1286277) (lf 1286277)) (lf 3422871575) (lf 68725718605853) (lf 140204310388959)) (node (lf 4228128799) (lf 1153027619828400288) (lf 53332622835744) (lf 3326269)) (node (lf 11611185315) (lf 745551) (lf 7047274537) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 6912548903) (lf 761933) (lf 1925227)) (node (node (lf 1302663) (lf 15302418532) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 47834259308566) (lf 1859795)) (node (lf 18143619768329) (lf 138001260044443) (lf 123709890928845) (lf 3285391)) (node (lf 18144022470681) (lf 117111478853765) (lf 15504023779) (lf 3342673))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 468400752277356552) (lf 1827023) (lf 7181475885)) (node (node (lf 9731940489) (lf 14362992726) (lf 9731940489) (lf 9731940489)) (lf 3288719401) (lf 123709622395033) (lf 8255135803)) (node (lf 10404224882845128286226) (lf 4228341807) (lf 69825498701911) (lf 3227927)) (node (lf 123708011454617) (lf 8486466157489704943750) (lf 127558718357668) (lf 3195245))) (node (node (node (lf 9740205152083120300036) (lf 126455380754476) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 10994736881380318601250) (lf 5839167571) (lf 8523735143)) (node (node (lf 1728659) (lf 139652204838996) (lf 1728659) (lf 1728659)) (lf 3959840803) (lf 14832853147) (lf 17181942010)) (node (lf 414348759850500108) (lf 1144019321196232862) (lf 140202699612375) (lf 3227943)) (node (lf 15235113123) (lf 128107132035269) (lf 9076843046387410583718) (lf 1105999))) (node (node (node (lf 95118293082253) (lf 13423345736) (lf 95118293082253) (lf 95118293082253)) (lf 4094009381) (lf 6174711890) (lf 663601)) (node (lf 954848893111255172) (lf 3355754518) (lf 68725987057741) (lf 9445881521099197104318)) (node (lf 4228112407) (lf 1859779) (lf 141302345474265) (lf 3178821)) (node (lf 95119098552453) (lf 1695949) (lf 7047258153) (lf 10201194520)))) (node (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196643) (lf 14027432077) (lf 7449960547)) (node (node (lf 1695919) (lf 13422420040) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 9076798002144061571222) (lf 17114783975)) (node (lf 2147688456) (lf 1126004372998013082) (lf 123709890863261) (lf 3178761)) (node (lf 53328528777241) (lf 125908377182341) (lf 15504007331) (lf 3162463))) (node (node (node (lf 1630343) (lf 138549740404776) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 5436448841) (lf 827437)) (node (node (lf 14026940553) (lf 15302516836) (lf 14026940553) (lf 14026940553)) (lf 3288670225) (lf 1008925627771322520) (lf 16980598971)) (node (lf 120407194837147) (lf 69823216705567) (lf 52232909938719) (lf 3277083)) (node (lf 1335331) (lf 40136939708425) (lf 61029808365639) (lf 3342703))) (node (node (node (lf 110512261111941) (lf 13087752250) (lf 110512261111941) (lf 110512261111941)) (lf 129204227498147) (lf 5839151123) (lf 69826438324271)) (node (node (lf 1253523) (lf 138552827412566) (lf 1253523) (lf 1253523)) (lf 1466515) (lf 16846119067) (lf 2089087)) (node (lf 10537361549) (lf 106115288670369) (lf 9371954918371161129118) (lf 3309867)) (node (lf 55528088969251) (lf 8560262142083443769540) (lf 7047274597) (lf 15033491552))) (node (node (node (lf 918820095555379332) (lf 14362869846) (lf 918820095555379332) (lf 918820095555379332)) (lf 792728653582860428) (lf 14295916741) (lf 1007667)) (node (lf 47830433718291) (lf 12416524441) (lf 51132995575837) (lf 141304359002305)) (node (lf 10805829787) (lf 55531042054213) (lf 9445746397716005191888) (lf 3211591)) (node (lf 125905424130181) (lf 1794255) (lf 860233) (lf 123155503644696))))) (node (node (node (node (node (lf 286739) (lf 92369446043676) (lf 286739) (lf 286739)) (lf 8412490009117514285188) (lf 1053962173398220994) (lf 128108608659625)) (node (node (lf 647199) (lf 17047224446) (lf 647199) (lf 647199)) (lf 1433647) (lf 990910679573217476) (lf 2056439)) (node (lf 5838725143) (lf 34638710399003) (lf 105181121517887267174711324) (lf 3162371)) (node (lf 12819095707) (lf 11953868503918762827780) (lf 1859683) (lf 3195211))) (node (node (node (lf 4630814725) (lf 102265856147496) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1695823) (lf 15772442795)) (node (node (lf 2214731785) (lf 125357748158536) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 119311441764553) (lf 8523849851)) (node (lf 14564139161) (lf 68723570745373) (lf 139103053652125) (lf 3162383)) (node (lf 106113677910173) (lf 56630687899719) (lf 6778560549) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 109962706092076) (lf 40134925950981) (lf 40134925950981)) (lf 1400875) (lf 6510223377) (lf 8389435437)) (node (node (lf 1204243) (lf 17046683727) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 6376087635) (lf 16846119099)) (node (lf 981871590655615122) (lf 106115691405471) (lf 105785658228184424395685918) (lf 3277089)) (node (lf 3422904355) (lf 360328107062231048) (lf 495453140528414758) (lf 10470088732))) (node (node (node (lf 7379382255801213173892) (lf 117660227125306) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167022243) (lf 14295916691) (lf 140203773452463)) (node (node (lf 14295474329) (lf 139653010145376) (lf 14295474329) (lf 14295474329)) (lf 12349489316) (lf 53332555816989) (lf 69827176415294)) (node (lf 1302559) (lf 1153027620231119008) (lf 53332622934096) (lf 3244349)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 7047274569) (lf 85772107743256)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 56627600613411) (lf 663629) (lf 128108541542568)) (node (node (lf 1302673) (lf 14228676692) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 52232641372183) (lf 2056419)) (node (lf 963853893275631750) (lf 4501284810151336230938) (lf 139103053766869) (lf 3227907)) (node (lf 14966841503) (lf 125907840344261) (lf 7181492323) (lf 3342667))) (node (node (node (lf 13221601413) (lf 11274936360) (lf 13221601413) (lf 13221601413)) (lf 468400752277372964) (lf 909391) (lf 1024107)) (node (node (lf 5436088337) (lf 14227767375) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 123709622493385) (lf 8523833435)) (node (lf 32437539397651) (lf 11658900734477227884572) (lf 53332690034775) (lf 3293455)) (node (lf 106113677893777) (lf 127008023060679) (lf 1044961022799544484) (lf 3309923))) (node (node (node (lf 40134926082057) (lf 117659287601196) (lf 40134926082057) (lf 40134926082057)) (lf 58827831861283) (lf 941365585509941392) (lf 7449960551)) (node (node (lf 1237139) (lf 125358553464916) (lf 1237139) (lf 1237139)) (lf 483379) (lf 14967087323) (lf 68727664771132)) (node (lf 33537319477275) (lf 140200551866543) (lf 140202833862871) (lf 3309861)) (node (lf 15235063971) (lf 128107668906183) (lf 9076870068535266394310) (lf 1572999))) (node (node (node (lf 24740957888517) (lf 138550948364346) (lf 24740957888517) (lf 24740957888517)) (lf 1417261) (lf 8043744303020015894674) (lf 909393)) (node (node (lf 14295474309) (lf 138553901154406) (lf 14295474309) (lf 14295474309)) (lf 4228177943) (lf 53332555767885) (lf 9445881521099734106334)) (node (lf 6375612447) (lf 1614019) (lf 53332488618016) (lf 3211583)) (node (lf 125905692565667) (lf 876623) (lf 57731273269289) (lf 12886147096)))) (node (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (lf 6912532515) (lf 630797) (lf 909419)) (node (node (lf 1433735) (lf 15436636262) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 51682885550102) (lf 1859763)) (node (lf 2147688470) (lf 855786745484361882) (lf 139103322218709) (lf 3293443)) (node (lf 53328528793629) (lf 125907571875973) (lf 15772459235) (lf 3277139))) (node (node (node (lf 1122439) (lf 123156577386536) (lf 1122439) (lf 1122439)) (lf 101716705222823) (lf 1958095) (lf 8389484589)) (node (node (lf 10805715085) (lf 15033172047) (lf 10805715085) (lf 10805715085)) (lf 26941055115281) (lf 1008925627905638552) (lf 17114833147)) (node (lf 10404368998033204142098) (lf 4228341791) (lf 53332690001951) (lf 3277079)) (node (lf 123708011454609) (lf 1646665) (lf 1892455) (lf 3211631))) (node (node (node (lf 92918464454789) (lf 138550008840236) (lf 92918464454789) (lf 92918464454789)) (lf 96218878664867) (lf 6107603027) (lf 7449927727)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 16846151899) (lf 140754468946140)) (node (lf 414364153214640154) (lf 106115691389105) (lf 140202699612319) (lf 3309863)) (node (lf 8338730055520019054755) (lf 128107668906181) (lf 9076870068535266164902) (lf 1695879))) (node (node (node (lf 95118293049477) (lf 1572943) (lf 95118293049477) (lf 95118293049477)) (lf 2213825486369090469900) (lf 5704925252) (lf 60480119504944)) (node (lf 1237015) (lf 4161060886) (lf 53332555702301) (lf 9445881518900173848766)) (node (lf 6375596055) (lf 1613893) (lf 123709890961569) (lf 3195205)) (node (lf 125905692598437) (lf 1679555) (lf 7047258185) (lf 13892780056)))) (node (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 14832738501) (lf 7449960491)) (node (node (lf 927837191354318982) (lf 13893173320) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 9076770979996205891734) (lf 17114783959)) (node (lf 10805780631) (lf 1126002723126591642) (lf 139103322218653) (lf 3211529)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 15772442787) (lf 3211615))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 6510223437) (lf 1024077)) (node (node (lf 11879587985) (lf 15435874383) (lf 11879587985) (lf 11879587985)) (lf 11215841098488869093392) (lf 1794139) (lf 17114816747)) (node (lf 102814874558611) (lf 8523341871) (lf 69825364451359) (lf 3326235)) (node (lf 2617548835) (lf 57729796874311) (lf 61029808365607) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 109963645616186) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 6107586579) (lf 69826438291503)) (node (node (lf 1286291) (lf 139652339056726) (lf 1286291) (lf 1286291)) (lf 12550824099) (lf 9224371956933029675162) (lf 69827243663423)) (node (lf 14832345243) (lf 141300197695665) (lf 9371950412022486253726) (lf 3326251)) (node (lf 24741763391493) (lf 7969930299079227113608) (lf 7047274597) (lf 15301927012))) (node (node (node (lf 253969) (lf 15033958496) (lf 253969) (lf 253969)) (lf 96768634470564) (lf 121510599237829) (lf 811091)) (node (lf 2080579607) (lf 106115288604825) (lf 68725718556701) (lf 141304358772929)) (node (lf 10805829783) (lf 46734143692805) (lf 9445746397716005191840) (lf 3227975)) (node (lf 11611185285) (lf 1925327) (lf 860201) (lf 125354526933016))))) (node (node (node (node (node (lf 141839281831940) (lf 94568469331996) (lf 141839281831940) (lf 141839281831940)) (lf 1368103) (lf 1679437) (lf 128108608430249)) (node (node (lf 647215) (lf 13423370312) (lf 647215) (lf 647215)) (lf 3288719399) (lf 1761367) (lf 2023651)) (node (lf 10256777031044749778962) (lf 34638576050203) (lf 123709890978005) (lf 3187075)) (node (lf 14966579355) (lf 11953940561512800755716) (lf 6913040483) (lf 3244363))) (node (node (node (lf 306264566675865605) (lf 12886278184) (lf 306264566675865605) (lf 306264566675865605)) (lf 26940786663461) (lf 663631) (lf 16846250155)) (node (node (lf 3288473609) (lf 126457259802696) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 123709622509769) (lf 8389615707)) (node (lf 7969822190145161576584) (lf 1423171021246398492) (lf 9298167940976811344076) (lf 3211535)) (node (lf 106113677910169) (lf 1468220762757857351) (lf 468429893160960036) (lf 3342687))) (node (node (node (lf 22541666230281) (lf 11543371820) (lf 22541666230281) (lf 22541666230281)) (lf 32438613270563) (lf 101553310987325458780586000) (lf 8389238829)) (node (node (lf 1812127763) (lf 17047347326) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 6376087579) (lf 2072701)) (node (lf 981886983818403986) (lf 140200686117051) (lf 105785658223678075989245982) (lf 3326241)) (node (lf 3615787041520735256611) (lf 468414498119122952) (lf 468430992672604198) (lf 11275395112))) (node (node (node (lf 1155085) (lf 123157785346106) (lf 1155085) (lf 1155085)) (lf 1053937981860438178) (lf 14698602707) (lf 1076488969238724782)) (node (node (lf 1253509) (lf 126459138850916) (lf 1253509) (lf 1253509)) (lf 4228276263) (lf 68725718605909) (lf 69826371108926)) (node (lf 2214846491) (lf 1153027620231053472) (lf 53332622934048) (lf 3277117)) (node (lf 11342749859) (lf 647245) (lf 7047274537) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 3154452519) (lf 6241755205) (lf 128108541313192)) (node (node (lf 1433745) (lf 14362894422) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 51682885648454) (lf 2056403)) (node (lf 963857191810515078) (lf 4501275802401721630746) (lf 121510733455517) (lf 3252619)) (node (lf 8191210140627843104918) (lf 112713432342661) (lf 6913024035) (lf 3178833))) (node (node (node (lf 1351813) (lf 13892911144) (lf 1351813) (lf 1351813)) (lf 468396903785332744) (lf 1712335) (lf 876589)) (node (node (lf 5436219409) (lf 14228774996) (lf 5436219409) (lf 5436219409)) (lf 26941189365801) (lf 123709622493337) (lf 8523833403)) (node (lf 50031738724379) (lf 1423205656064000028) (lf 69825498701915) (lf 3326223)) (node (lf 123708011454621) (lf 7896134315035445444742) (lf 1044961022799544484) (lf 3342691))) (node (node (node (lf 9740061028098951421956) (lf 123156845821996) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10994736874783114616866) (lf 1008921229322190992) (lf 8523735147)) (node (node (lf 1269907) (lf 126458065109076) (lf 1269907) (lf 1269907)) (lf 417827) (lf 14832853203) (lf 141304224768221)) (node (lf 51131384569883) (lf 140200551866527) (lf 123710025162911) (lf 3326245)) (node (lf 11476983971) (lf 128106595147913) (lf 9076870068535266394278) (lf 1597575))) (node (node (node (lf 9887797112474236461060) (lf 139650460008506) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288703019) (lf 1744981) (lf 909361)) (node (node (lf 1745053) (lf 139653412798566) (lf 1745053) (lf 1745053)) (lf 4161159206) (lf 68725987057749) (lf 9445881521099734106302)) (node (lf 2080595991) (lf 1630403) (lf 141302345490653) (lf 3277119)) (node (lf 15369281699) (lf 876635) (lf 860261) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 6912598055) (lf 14027432133) (lf 876643)) (node (node (lf 1433759) (lf 16913031292) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 9076798002144061571270) (lf 1728691)) (node (lf 1677901832) (lf 1126004372998078634) (lf 123709890928797) (lf 3326211)) (node (lf 53328528793625) (lf 125908377247941) (lf 15369789603) (lf 3178845))) (node (node (node (lf 1237127) (lf 125355600674856) (lf 1237127) (lf 1237127)) (lf 128105521225897) (lf 1712209) (lf 1024101)) (node (node (lf 14026940557) (lf 15034081376) (lf 14026940557) (lf 14026940557)) (lf 3288703017) (lf 977398781112287384) (lf 16980599019)) (node (lf 10404369013426501148690) (lf 8523341883) (lf 69825498701855) (lf 3195163)) (node (lf 7084274890716363292816) (lf 44535120453701) (lf 61029942616135) (lf 3244399))) (node (node (node (lf 110510650499205) (lf 139649520484396) (lf 110510650499205) (lf 110510650499205)) (lf 102816082665643) (lf 5704933395) (lf 8523735087)) (node (node (lf 12013723795) (lf 125358687682646) (lf 12013723795) (lf 12013723795)) (lf 1532083) (lf 14967070875) (lf 16980590812)) (node (lf 414364153214640140) (lf 106115691389089) (lf 140202699579551) (lf 3162411)) (node (lf 1351717) (lf 128107668971721) (lf 9076870067985174806694) (lf 14228185172))) (node (node (node (lf 112711552966797) (lf 1695936) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292645) (lf 6174711876) (lf 1007715)) (node (lf 17044108140563) (lf 12953526441) (lf 68725987057693) (lf 9408965512754617893054)) (node (lf 6375858207) (lf 46734412161093) (lf 141302345474257) (lf 3227973)) (node (lf 11342749829) (lf 1794253) (lf 7047258153) (lf 116558433779736)))) (node (node (node (node (lf 872488965) (lf 138548935098396) (lf 872488965) (lf 872488965)) (lf 783718705347707014) (lf 13758931085) (lf 16040943843)) (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 119307817394327) (lf 33539064438813) (lf 139103053717709) (lf 3227913)) (node (lf 53328528744465) (lf 8412634141899923931268) (lf 1876069) (lf 3244383))) (node (node (node (lf 22541129293829) (lf 102266124582956) (lf 22541129293829) (lf 22541129293829)) (lf 8560118005452542083208) (lf 6510223433) (lf 1024045)) (node (node (lf 14027071633) (lf 15436734566) (lf 14027071633) (lf 14027071633)) (lf 106114751783085) (lf 6376104027) (lf 17114816731)) (node (lf 120409073885339) (lf 8523341855) (lf 69825364418591) (lf 3178785)) (node (lf 2885984291) (lf 44535120453641) (lf 56631493189671) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 12482895930) (lf 110512261177481) (lf 110512261177481)) (lf 102816082649251) (lf 12470404365078758055954) (lf 110621361574202983892762670)) (node (node (lf 1745043) (lf 125359358771296) (lf 1745043) (lf 1745043)) (lf 12550824083) (lf 1810525) (lf 69826438225983)) (node (lf 10805813389) (lf 141300197695649) (lf 1843297) (lf 3211569)) (node (lf 55528357437477) (lf 8560226109437932765320) (lf 57731273498697) (lf 15436144742))) (node (node (node (lf 385041) (lf 15302393956) (lf 385041) (lf 385041)) (lf 96768634470540) (lf 14832836821) (lf 811059)) (node (lf 5838675991) (lf 105565532782744) (lf 68725718491165) (lf 141304224555201)) (node (lf 12819112095) (lf 55530236715013) (lf 9445746397716005126304) (lf 3260743)) (node (lf 15369347237) (lf 1794243) (lf 7047028777) (lf 126454038577176))))))
set_option maxRecDepth 524288 in
private def p2482209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb340cd84f1023604542398229014e280433e82ef038e0c0c1838154840b1ad43c388eb0bee1e143f188990d2200bc10286ff11ca0adc42b89850036037406d88211006066c210c4f10ce615b2102c6b50e1a22ac3c388eb0bee1e14156822508de226446389930d761ae435b868f0d0a0d8c1b5817f08422084102890b023a048c472855b093613c45194421918e226450a4205805e03cc00a82050db227b421081b9011e246a3c2c6b50f0e23ac44c87e3005e289c06d8784944f1ad43c388eb03ae1a8c35d886f1132231c4c98407046608b43858a2d0dfe239450c83831006011c01787e3113223141058a01022a066c41080dd0f0b006c0f58a268e17231417c8803059a083c105804700822804178833501121c9c38587090f0a001c22b80cb02621a0c2c483f0945b075c1168233007a28b435a8899118e264c51a870d11561b6426f841d07be28bc46e83ad146128d620c86d8945b075c516822c94672374517c45308e528b635a82070f0e089438688ab118e28bc5164a31842623ba517c6b70d6a1a34342860d075a175c334829f05560d8a516c6b511ba114c47ec47309be1b623c3c6b50e1a22ac44c88c713261a341c685a90b62176430181d703fe23bc42b82b713c11c3647e86b511321c3447587e3110a1bfc47285fb087e28ac41e8a2d03ae07fc42b82b70466013440182f90f0d28b6515883d0d221a342d882e506ea0be41e5804d100528ae3488a2183f225da4afc41f0b6123f635a8899118e264c38688eb0d6e1a3436c89ed11fa107447288210b6207e441e895f1426200c17c888492bf1f8c44c87871426200a3c3c69112bd1c362fa870c8e1f10fc2b6470d94420dec35a883d1132231c4c98407118a286423a81db03c2115422b80070e1a1c3c3c3862b07e1288635a8a21145307c4513c63b10ad288635a8a21144b1a441724a238f0e0fc2510c2f71109287e2298470943b158408a4a1b89e2285a50cc5a70cfa11d250bc37b08ed285647e86d89427066c5074a1186ea11da507c04d0235283630285aa932b0a040948245061d242e48581b309662652505c6ff1109272e35a8899118e264c35b868f139528261cb85b0940f077411947898f321c4e1f887130f11281642b8a0380ee0a0a500c2cd01f203f400387090e161c9c04489ff841e0ccc17749f99132231c4c9868d13f2046c02688ab022a03d43478685110a03fc46e8a0109be146428f88e513fe234a500c899118e264c34786850db21bfc47289fd11a613c44ffc4730ace19f429584a107460eb447782130b8d27f6347838b094a12124fdc2a1039e09aa4fcc5d90bee16ac47549f7809a045a4fac3950b5d27ce33a83c30c960e8c2eb49f184ba0a024e7c5930c0a273a4f7c5ff087e0f224f6c6d90da61adc48549eb8b261a7c1d686030ba527a610982ee93cf11ec1ce49e58d4a265a4f1c5e113c3084c11649df842617b411749dd819e134c0a249db85f2276616b82e48edf1cac3dc876e93af02f404e49d5872e12124e9c5930722180c2d749d183f60e6c2d749cf83d216aa4e6c5950b51016602c839307c1272e48689c9871612124e3c0bd053e02723c1c67908e51c1e383878307e1271632985330dcd270e3e0870893830eb44bf86930ba526fe0c384d70ab526f6229849093770f1c05483c293731abc18549b78cf61b924dac33705e125e60d989789367114424d49b1872216a24d7c68d0dad26b637d893e93570eb425049a98b2e16aa4d3c78507e126961a6834f0139268e2a6869d0de1268619b8884933f1a3c24d499d89de11da4cdc2590639266635d86c111e125be1a1896e932f14cc372498b82f60c6418e817f1315094e13a861904a52656224858293271adc35c840493230d241a5809c931f13bc2b6498d84b209f24c5c2a3013926262c985a8930f07fc2d5498583d60b924c1c4df0da1260620e86d08eff1ee43bf497f875a1a7c24e497d8d521b324bdc685063125e637f836a92ef0bdc1724975872216ba10dc21b047125ce00d897186da0dbc1f0496f868a02724b6c29d02fe02724b5c2c1013925a60f382e492cf0d1c18c496585b20b924b1c3e307c2105c1d049618da61b6435b890c92bf0b9406d893692bb1cc439bc7c10e6d256e16181f105ee08e24acc0e910f1255e278847692ab07c4428488d911a006a4a9c7d7115e02724a8c45308e9216e42d87cb0035253e37c887c929b0be417d882692971a542d74949830e05124a3c3370dc9251604483f112871c9c3e087849283148c36a493f8d6a1b4a49ec4610939241e17280df120d24ee35d86989273060c06a810a926f07bc101801a926b14ac370493388c2126a498c2130b8924be2308496925b13f4366492b8112014c39287bf0e3524a62e2867f05e5249e03982828e5f1e0438cc0890e321cba492c4f70acd248e0e78222924306a40da809c923f0dd423a491d88a61a0a48dc28304fe072c135491985ee0d8a48bc00b002a081248ac00701121c243e087269227001c488c70f0e19243e23384a0921b143428f84049217142428c84049213001c1f8870d0f7a1e1a483c1e703ee006a482c1cb04ce1006200801a92071c9c480c70b0e12082c00348ff81fe124a47ec5110a4a101247dc2170caa171247cc4910d020bc247bc43d09ea15b247ac4e50a5a159a479c3910909) (ReplayFast.packedGroup 6 0x5c3e2488784ae09643d2809c90e300b403d47db812625c200dc7db003520a63f088288fdf1f0c3f7480d8f9a20323e2c7d711191f063ec87c08f7f1f7c3df47bd8f8a1ef23dcc7dd0f711ece3f187b28f5b1f1c3d647ab8f921eaa3d4c7d10f51210e01889e6880b1f5420247718fa61dc21b7c03b06dd1f3e01c8922876710c41d943af88620eba1d8c43107611e963ea87a4875710a41d543a988520ea21d3c429074d10163e7840480330064202400f801e101200bc0170809006e448801a9053225c00d47ef8fde006a406c87100351f06447801a8f7f225400d47bd901a006a3dcc89300351ece44c801a8f5b20a400d47ab9086006a3d4c88700351e96445801a8ee3222400d43ff87fe006a1b7c36f00350dc61b8801a87eb0fd400d436d86da006a1b9c37300351c5e3b887168ed71dc43b5475d8ee21d723a7c7710e9d1d1e3b887468e7b1dc439e47218ee21c821f8c7a507e102263d28088800f1e9400347a38f4a1e8a388c7b90e211de63dc87788e5b1ef439647538f7a1d4a3a5c7bd0e951cce3de87328efb1ef43be47298f821ca23cdc7c1134d1c263e087088f2b1f043d947758f821dd23b1c7c10ec51c963df87248eaf1efc3ab478b8f7e1e6a2c8c7ad0b211cb63d585908e531ea42c8445f8f2a117a1f8c78b07e1022639680888e4b1c9404447158e520222003c715000d1c4638880068e2f1c5c00349718132262a4b1c97112c5270634f89c0949f181452f49e786da279a02cc4b100b126d616689b48cbf10b432f45478856151a2a0c42b0a81150e2158542888f109c2234545885615124e3c435138d261616c8984873b0db41ce4063806a018a032c03500c91136217844c889f10bc227410f806e043a085c0370215248e1508922844300e41104667886a199a10fc039043d088e01c82228ab710cc2ad446d86e211b21cfc36d073d19a621a86688abb10cc2ae4559886615621d9c36f07650ebe1b783ae87630dbc1d8410d806e04324eec2a5149d241e35a890682bb05744ee49bf886626fa49cc037127129ce4c886fd0aa21bcc539857e956f194c55ac5870b892ace3c186cc95631bf42a6857c955f1a7c1d685cc955b114c07f8490946b0eb451a4aab8c2a1b82395c72b0111270e083800713861cc2554c0ff05e516b630285ac954f128434385b0954b168c23a47098e12001a551c37b078d2a8632986e29263084c117460d8ca624c21f2c60d07c92a7e12d827c953b14ac37b4a9b8d8e1c0254cc55f0e0125b63548a96817b02f44b64995932a058a54bc4ef0d992a562cb81d49527114c5184a91826a0c3a3d7c0070b221c5c3b887ae951f096418b4a8d8d860c5a488c25b03a91ce609a800712221ce20a3c0cf028d294e4308a5295171b0c544c25d062d2a1e1a386f2950b1a542d84a838a7e14e44a24a8188aa11ca481c903011129fe2cb85b08e7f1cfc04443b78aca0edc2474a7d8fb214ac24c4a7b8b261a7c2eb4a798416071a4a1c3f111f6250a53bc08903421cfe39287bf0e7d29d633086ee94e710dc3258674893f084c32985c889331264344849e94e31a7c1d6849e94df081c10989eb10a529b630185a894d728441ee4a6985660aec3b7c3410ede0222395c7b90e550c6e22282bb0ce90c5618d86910629134626884d30631299e1988a490fc625bc43743a186da0e82532c34706cd298e0c8836694c3264404e82bf06cd267e34e854d094e267c3784a5f83ea16b62c985ac94bb133c266849694b710d4219882f117e1bcc19889e892d70b1c4b546f5874a295a379c6f50d0a1bca52cc6cd0cf211c252bc4530925295635286cc94a71f2c04e4a5181ea14ac24d4a4f8c46099a526c25903a9292e22c852d091d292635286e48e0b1efc38280068eef1ef43bb4a4781fe045a120c0610481291621f8674948703e408b471f8f7a1c7a520c49d093e119c2ad49439286022251fc6a9147b13dc366478d8f1a0fc251dc4df0dad28e622083c8946f1a4c2eb4a3580c20f82519c58d0b1e2422518c4ef08e528b607e80f9122928a60268a27887e0f2a502c47713f30dd42d849ed8a5612824e5c0ff05e1264e16282bf013924360cd856c920f081446980e9100603bc4108787120e0b8c4c988ab121a281441e490d8fc622644864993840a234c44c87e3139612b4472819b13f220f4486c9ed1109241e35a8899040a234c074880301de208446386b7121a264c48388ab13fa272c25688dd11ca28560cd8a0b81fe0452483c6b5040a234c3c380e9100622643f18691120e20f40778821140b284c50588e4926f1ad44638899040a234c4c987e30d1a0e5c2d880df126d1c9e393808893db1a4417b890692c3161c2e1478f819e05223c3c6b5118e2264102896111a51c361648366840b1ad410288848e17061c0a4430781121e3c3df8724840b1ad4102883d0d220bdc1728a2b145223aa181c4f108e5081635a878711d617dc44c88c71326101c35d886f118a1adc3518691040a0b9417c880306061c2c0ef81e110ae1c340ed88211216066c18388e49217046c08a8785808e2802386ca0306ba2852385c2330e1608b2181c6b50f0e23ac348820505ca0be44018899118e264c35d886f118a0ab438688e50606208415b8a048607066c4ab811b070608ac181470d918e2264183c6ff13d9081617182048607)) (q (ReplayFast.packedGroup 6 0x2dbc32b8b3096df1b8c35186d69663217c43086d70d461adc35c86e30dca2b1c327840715d92bce42c86ff10ce2c6c5758b7110b21bec437833d10b21bfc43386fb10de217c43087270ec62cc436b883f06521adc35c8af310122dbc5bac0dd01d6216a5b8c19716d305cc08a424b84962da2564c7f50d6e1ae45644b6996d21fb437f87fb16362dc44ab84f1165e1abc3f98411066e1b94371864f0cda2bb45b9c19d0ad92dc63f686ff0ff617f459786af0fca0cdc37286e316162c3c3278b650dae1ae435b87ff0dfe1fec3fa87f30b3600642038a2315da1df41d58b6f0fd218ec3fe81ef135e29b41ba89bb0fe12dbe4c2835d16db07ac501801896d72d1c2814b6990061bec3f64b67845a00841184b6581ba03ac3f74b638e12244c393865114452d8642781ff11bd2d7e026822e96bb1abc59a8ac296b7163c2e34aa58a62159a125caa50495253e4a786fb0dfe23924a7c94f11092d66213842d0ce92d5e1b883730d312d5615982930b4a08b2184c427085615aa125c2050dad0826276841108ed06fe2fe8b3705662c6c0df867b0cee19e423a8b4716a61e343838773070e0c2438b85a5049608240e34b378566013421f82310ac70a5433a430996362d1c38387730f1a1dac2fe82b308ea2d4c1818473070e2cdc33a85630b4a18ec08a822d065e031c146829306112cde14b829505dd06fe3ce82b30bfa2c6c16a845308ae151c2d18b5500822c6c3c687070ee606fa2d1c20f046106fe3b5873d16361c5c1048231045a01340ed838712ae04d40df42d585662c6c23a8b4705aa2d4c2d1868305a6244c3828a230ee6194433a843f0c560e1a2d1c2b3166e168a5a9c041004a08ca59bc2090c2f070411642d5800a000416a86830b47185c159870714461dcc2d18675087e16841c345a38566195414a872d0b4608b2126cb1b0e4e093433c86b116572d1c3cd424d8e561e8439387250ee61d842fe8b2b166e0b342fe8b2b0e6e2c6c5a9867d08a6151c5aa879b049a010408b811b033604d430c830f06220cbc17682b70461093639b8b1b0e1209345ab8a13070e255a5abc135037e29e25aac43d09da15925a9cb1b0d062d1c30b879a966f001400082d5166d2d1e239840f08e9140e38987990a052a965a38795808e046c05680ab022e2bac5a185fd046219d41198615059a1e523a8c7090ea11e560de86af01f22d2c3ca8aa50e1200940ee8477082619225a5c79d16952d4658d8b3508e61a0c27685610f36186c3704b47968e2d0c3578b35165e1cac3d082cd16862d2a5a7c455025e13a45a084ca969b0b345a5c6af066e272c3728b49968215025a3c6af166a2aae555811b00822b0a555cb1b16861abc59a8b2f0e4e1cdc392876103362aac3408457166204d4197833706192d1634f860316092aae58d8b3508e613b42b08aab0f352cde2fe8b1b0e4e1c5459e87090efa01344fb843f07960f2422b80fb06ee0eac59b868296871abc59d8b1902292d0622a84bf08e52cae58d8b2a8163067c0584b3f88aa138429784ca837f0b4c0ec81bf065e0c3a59cc4c716712c66357817516312cf639287270ee61c2422b847308ea103c1c34b3b82d605b4372473f8e7e068a59cc0c70e712cde2c6879a966b10b421586e08163011c15d844501612cce357853716312cc631786410f352cbe3578339165b195c3714b2b96561a0416982d508ea0e0c3844b2b954a2ca63158b2914312a960ed81e10e12115c552868296530e043cd49af935e16c2590c82f16412c9e32585ce964b07fc2d94b238c72288a590c00f0032005c3d64b1f8a562c7632986e096371154270847296330cec3724a6d871a29b258bc6b70dad01b6007806c962b2c4446c4add90ee2b72589c5d7117d2c462298302958b003c5624b0f8d5e265a586c20313e92c2e3578aa0961307fc1724b078b9a174c1548668960b0eb42c989eb0b9a0aa410f81c90b552c0e14f866696030dec2d34aff89c213b43c64afd888210e45764afb87460f0a57cc71515ef1df41d44af5842617842c385c68bf317e41bd8a18958f003c5634af395d6066c278872b022a159c0aa873b01f214bc09b4af181121cac3ad873b15df093c09a831095db14bc29b894495d7011c0cf811a95d301342ff8232946f28dc2504ae7823604540238a2c95cb01041174ae388ae03e40654acb801e2b2a570cac3008e0aec1194adf88ae11ca56ec019002e003c4064adb841e0bba56cc2d910512b5e1be83ca95ab011c08d4ad381ea26d2568c43d12892a8e2fc8aa2959f14ac1d18498959b1874003c0070eb6093a565c01700321eaa4aec0c7026a25740834ac3866e0b3456189b49593006400b87ee958f006400b885a958b006400b87bc95872b041774889809a27ba036c0191111009e036837d008a07740134ac1841e082c5164abf86fa11da55eca2d041e0abc1184abb841607641174ab988521cbc1d54a8d811a0b2252fc69b0cc217324f3c18301aa043a48ac7711229269e16182fd06c1262e12c8a8d003125ee36284dc92e3126424d869f0761259e2ca869892470b7c16e83fe91331b144458318912f1b0418b48958d82259a447c2bf058a223a449c68b12f5117e29785330f1a1c4c22f87170b161a0a448c637106d223e4b7809d02720c52446c2dd063917462e886870ba9222e0a083fe9113) (ReplayFast.packedGroup 6 0x2d3602683c88ca30b3410483351226194259bcba315d62e6c0cb8b36861318f45c58b4d0b3e0c245d286a917420c8c190862d0d9611dc239868108aa115c3c687070e8e1dcc5d58b9d808e0aec08b8563173e2d4c5ce4bab974e068c5cf816913ed2ea60b5816706212e9e159873f02d605a408b822905e92e962cf84ef032e067c31e862d166f2e8c23b8b1b166d2e8e213842b0ac92cde4a2870705662cdc3b98b9e8613167c354863d0c5a1b2c1848ba2973b244c38287090eb21d240f18ae905660aec393824f17392e8e2398b9708aa1dcc3838ba1916a2cd437e88c486131b2c316863d0b3e0c245cdcb1b17352e760b9816f06212d363548b9d0c6e18f431686cb150222e43cd879d1742237c37e88eb16762d325d0c8b90e0e1dcc0cb819f15ae0acc59b8477173f2d4c1c34b9d8c6e18f431686cb150222e45cdc7070ee62e5a5ccc33705dd2e5e507811b08ee01041c34b8f83fe2dc606e80eb101a0b645b84b8d8d9628125c5c32110820c8c40580dd01d6203416c81eb16e30bfc1724b518b26180c2d54b05908e251256bc8b912890b5609d882510760b5436c85d91076209c37d86ff106a17ec2f785e3105620dc41c883d0d5e2b5c4198337132d2b5e34f8b0485ab0b5436c883a85ab20c43f3883b104e1bec37f883d106a20ec16a8ad7033e012408d4ad7887e2ccc5978ad7066e26d407f8b0b02262ae41e44ad7965e20b421f86af0e1e15ac2768aed0c9e26ae19b86e285ab20ac16a8445033e15ac08d81150a5614cc05380f5106619d432986d710721a3c34289aa85ab20ac5998b2f0d5e20b439382d5059a0cdc4da80ff16a22c2c37280f51066114441c852b15571a7c4d542d5965e1c543a9811b1256000c166833705de2c2c10c424b8c9a170a09dc5fd05aa092c09d886c94e71e544898a078082281a3cac1d9041608b2104c2ef15820bc209dc80111a204ec357820906762c645998b3b0dca238c08c852b0a7e01342be88db094e22a2126c74903c508264608b2f0f2a1cac3d087270d5e2dc44608aaa827720045c9880111a204ec15d82b3055a220c47888c1049a0d9c4718331059a0bbc4e582f10452236c5608ab10a9a129c2bf88a9086e2b5a09dc8d1100223c409d88e31106200410488e911c6220c40088c111a22e2c42a82cd14e627fc5c64a738fc2230c04f804714e6264408b809d06ce03fc14f88db0a9a1bca5c6c6410e2a1c9c38c8777171e2e3439f8b4f0c5e1e6a5c6c641141e046c02083870c5e11d422a879a97171f8446188c1037e027c162836706620b344e589e905e20bbc46d88ed040e083c56089eb157201045a983c7115108263f088c3118218ec42a81bf013e0b141b38331059a0bc41778b95158106fe5398a6082772c6c10488f111822e345c588e9037e184c317885503fe04ea20ac54d0afd01be20a806e972b01040f08232971f19e435886b3168e1e3216ac5fd05a9158e11981bd04610b56125880111a221b416a88551726158a328c2cd0e2a280410782f28ac7230431d82b70c82158c47887010d5e2cbc3ca855f0e4a1c643b9862f0f1a11545a784750e7e2d4c50783868ac7190446088830db61bf44718b8b163618bc0df42d584962004468886d11822e4c2b188e903fe0b5447887010d5e2cbc3ca855f17290b5644188c10db61bf44718b1b17160acc104813b0c2606fa09dc6db11d2220c4608b8b166e22a410481bf0d62194409d82d5145219f41c685b10b2623b410885c4837f1e6c0df413b84122cdc36d88c10d6204ec16a881f08a6255c278819b16a60e1c2b387730f16151a09dc6bf050a1f8446188c10d620b54228845311b6154c26e813b1326249c04e4b8b95d609322b1c88310da23042b182b305762e3c47186fd11e21abc5c58b958e561c9c3d08b71866e2dc25c7c55f0e021b6c5c988c1171d2e4e07e82cd17230cd41784b8f85660aec1264563910621b45c788e30dfa23c45c586af1182158c5a788c10ac61154597881f01d603743ca847510521cfc1c181bb12152e3e4368b1b171d2e2e58c89b48ac718ac5c58562971f2e340cb80f7171e2304315822d0466010431c878d04161c5a07bc0f702292e3e03e8083118207840ed82cd066a28b41784b8d91822e34315822d0466011c31c879b041e1c9a5c6c8c1171707845c4c1db170f18e431585a50f1a1c5c22b8474860f0c1c2234b858c9618a22b1cae9045a08cc02386390f361e4439384470ac528a64618019001e005c414424b84961fdc51486d8970714ac3724b818f0e1b52514c5fd17021b5c35b86b900da101c34688d3115a218c5c2884b056e21e437f88cb170623345978b33145226bc2d481d7040607bc116823315d21f140208047113e031438a8603122608344674a2986ea0e34514889e970b1b5c35b86b900da101c348868d10c621e437f88cb170623340ff85b105ca107c1ae828297072cbc35788ad17062e1431582bb15da251a5c2c8ad046601040238ac297072bac45681e1158501b6457806c97031bec43c4ac98d721adc3fa800f1591092e12586d896ff1adc35c8adc96fb0ad41194b7b808e2de60cc811a96ef0ab41b34b71966a1b943718b410a82193c2298b2a95571e545554b6f840a1b52579c2b71081092e1258af296630cfc19e872695e71fac42c86ff10ce1bec4378af315d6))) (q (q (ReplayFast.packedGroup 6 0xc2c1868619026a1cf43c6494b83fe252c584494383fe080c0f78942932b080c3d54943900e03743d541bf903a03ac0df4927901e03ac3d447f3888a067c4c744158dfa10523ebc337161d1f2e166833713d11b262bf83d70af9185e19a83330e29020e2fe8082898311ac16d8698861322d44a241bf903a03743df408381061fac18482d50c2e06fc260465189fa2aca0dfc65110c606fc33c86c908e506fe431862d0d9a13e4273885f0e261e84277886709fa202443087cb0c6e21a40ff8789178a26445bb81be8f130b14493461781060b5430b86518c7e20fa30bc7eb10c6217c31e8617101213f45bd84730cfa115431b862d144621a43bb81ff171a2e5c2c98193128621aa30bc63d04da217c0a583270ece1b2c3168a810e251306041885881970d941b582c51321020e16a830901061fb43fb84c10fe61aa431e862d0c7e1fa416689ff02ce1b343f284ef09ce1fec1f88b6501961d6c5da44c197621fda098c16902ea159a065c7f50f860cc419b836710060ab416281be81070c2416a8083132a18fc4258637119a07fc31e862d0d5213043668323019604c402382bb022e046c11880f901fe02b41038213178e23244678b530b262d4434f89f3113d04c64658b93059a22b454881310e7e2f341078b6682630b34456811b022a010402680f501fe2b0c104889f1192234c198899e81972e4c16688ad15d62e845a580cb055a1e241b380ff02260cc409882ee81972bac5c982cd115a185c0658117046203fc09846178ac6082c08982f2898318fc425863d0c5a22b43eb88af0d96194446584c1013e011c15d8b7b037e045c118850111a60bb425f8a48898319445c982cd0d522e8427584c109862a44341830d0c2e0ccc39f46519726138c5758ba08c2f046c08a804101f21944560861695230ab4548836702360cc402082089563010408b4a9185661e2407e873e932b020c43c465b81d603743e2408385aa020c32d492d852a0a2c11641678d520c8c49640838c7a18fc31b862d0d52059c3668b3708e611dc191868108aa115c1ba89950e0e020c3b98b9c932b211c45c8bbd0e9b07fc2d8408388ee1e6c1f887070e821d6c3b98b970346020c5e58ba9070e000c12741678c7a18fc31b862d0d521b2c27e84ef09ce26541f8871302ce1d6c3a6873b00fe01f402382bb0ac608cc12781e315222d4c23a4995885622d44088b59108e22e45de8b35118a2ab415681ff0b6216ac16688b1132a280c016839d07aa2ac20b3c79b174a2f3c3a0847503461a040b5816706192f4632f8674979f1e6c3a08ba5179e01040d18169022d2f3e3cd8707174a1d043b981a317960e1a5e6c2cd010e2f324ffc2cd13fd2f361998208979727dc0b48a0e979319f42e34bc7808e0aec2b1870584660936382824c8cb7196c16a4ba58236283c5d24bbd885a10a42c285930b8622f25dbca230b16244a548c68108ae2a4232dc6a90c6e18fc43f8841176e1b34191865b10152ede31f88410c6e21fc0ff84fd16e32dc4405430986121fac43182d5176e2ef4559863d0c5a217c27786c909ce219c3cd86fd0f3a2f164378bc1165a011c08b80ff0a821b9415d8bc385da08c2596c79b16622cb44a24bc196762efe07e8114977b1b2c31686370c7e18f4434883f03fe2cdc5c688670b0a164c37e886b0c1a21ba5ddc45705a21a0a5dbc85906130b5418487f7176e1fb25dcc38303c228625dbc7f30d5218f45d886cd0c7e18b427e84ef09ce1f943fd878d0dfa1d744018b65165e0cdc1668bb58376093c1854bb186420c8c3f487e50d9618dc3fe81ff176228125d9c33715412ec62cb8b64975f0b345cd4bad808e0aec2b14bab859a27a25cdc33706212d0e22a84708cb707fc06e80eb171a165c406445d8cb61b8a184c2d5061221e422e86a90c5a18f436688ad173613ac27b878d11961bf44698b2f16f62d0c38c4b9b8d5218fc4258637119a07fc316863d0d9a22b440a82cd132a019c5cd88cb0a021bf425f88d3066e29225cdc2cd0162138c5d08b9b174f065c07e811888bb0c8c40a8321109621e435486c70c6e23340ff82cd0c7a18b4365845d11961bf446989b5066e03fc3718b0b05de232432588cf040e29ec2c98b51074628062d8889f06ea189e02683c688bb0b340ff88ad0abe2bac3808b4b032e2e8422e820b05e6044c2b1822f0ce607042b284c50d05117625e819715d60b3445680cb022e03fc50088c90d3a04c45b382ef055a19cc1988a0304fa159403686270a56188c37b41318426083c4678ab916a227bc44f40cb859a0104089865108ba04c40654ba1859a2e6c4a285a38566168a5a5c2cd115a159c2b6811b169619cc5cd820b098a08b40e086829717193c3714789822e08a417945018f1214025a5c11b008222b448543098d5218f418486370d9a18fc31684fd09de139c5a58b8b175a2e8438387730f1a1cf45d38baf175600040208b5316ce045c23a81690d0204d4176830c97571d3c3a38bab0e2d2ebe1698b9b0ac52e9e15d8ba69757001422b81e308ea2eac1c382bb15d12eb6507811b17422e9602087070ee60e1c23a868117352e7e0b7830c9737011c0208209066a0ccc4a24b8f90320374075801a971721045c7880a969721fc45c88df0f1a1e6c37e874f11d62cbc5a18ad7008e0aec2b1823303c62d4c23a86811695) (ReplayFast.packedGroup 6 0x7ac0fe87a4895f145421784330af615fc25184af032222cc44687f494b72a1c52d82cd10c133e624c88b299ef13f45624cf581be03c43d24a87886610d45434cf385a203e41794c718d3631c251bc69f146d2e661668b9899e31494288801899df1bfc0d7851d0afd33b61a38ceb8df61bca674cce510ed339e37d8c7099cb0bdc4b44ce399c60b92110c29b0441338e07182fe99c3044c1184cdf8dca2cec25f8c1a99bb114c47f4a4d8cfe0bba4cdc6c30d8219a23c8c7090f22111a1a8c25906a207ac140498b8c6e21fa1a8c013001a266c03b83511315282610e8a4c934b07b4504488d81fe32e21a8c259002600344cd807700e600644b789a50b3a2234361818506a20aac3144cdb871614842424a39809628e266cc6b90dad266e09f86c51246266a66bc60907392a2616b8a8899ab0aec1598aec99a719b432b856d0aca067c5764cd18d5a14bc370866d0ac9333e1af8082999b188c3344897868e225a665c34306292dbe28e8b6e999311442394cc784aa09ea662c3b10941330e132888c99831b9414b86e0997f011c08c42638686098c18b488d8d86223265ec6c5027e0c6265dc6f30d3a156265cc04d023132de0f581fd1051293616e859b03ca2932593c207164d32d609f897a99671a4c2d44c33808e30ca658c049147105060088140995f1b0435e86bf158d32b601c803b0ba132ae21884350ba132a62778a5488bf10ac22f4b2d966a2cb25b1c42d16c5313e22c8c4e96ab17cc5aa4afd88562bf260dc42d18352b462138ad0983b10ac60e453b885614ea541c42b15052d3e3598b4e95db10ac57642c783f60b1a5dac42b1769329e4628944994b20444a2498b85ba262a51fc323147d31063018c4095c70b4457141418d8a050259fc6ad167d29b62c98a6c8fb702343ed465b81de196a5b2c0e316c9297e2cc8a5e959721245654ac790c22b1a635c03918d5317e3618c5e985f0b5c6174871883e21c21d9c03b07650ec601d83b0994707b454f4c73918e003c639424b88aa115c38b87810f1a0e9c1254c29808e01046144b018b0e177c58040bb84ba0c72031c0bb00c5328621f83c2993f06140ae4c9d8426309a64dc5070a260062639c8c70032005c3d9489986860c740e582668283050416f80150016100c44c8c73063917962f283a517eb2fd42494c998d0e16aa163c609072a16ca02fc2c700bd325e1bd8474879b12841e6849a976b14cc2978bb4939b0e4430489cc935f0e6c2d889af0b2a143428f800e992b161433e891f0b5d0ebe01d83ae817302e4032823e992714cc6084c918a4a1b62647c697092d015616380550485318e2f2865318c530660068029183200c412185af0536164c1114c8d888215aa645c44107953226018839c990f1a943704c85903603ac63e4c83833613dc2b64bc99792124a640c6a5154125a616c896898ff03ac4064c7d8f72037440d4c7b8d76319263cc3ad07c131de19b8b0a98eb121406f836c98e70a8c1334c71886a10cc3764c6f97d212422edc5870bb6171202fc05f048531b62e783cd0bad31ae2e583b098d313f451740b9847602e411f4c678d4a28f2632c2d706312b164098ac498c70e9429985c30cee1b824ebc17b13ad175634f8607075a1752630ca310cf22e3454b4b8388a219e45c184dc98bf1aec3628a2898bb0a8c15381d498b7026404d835298b307bc4b24c57863e0c32487c3ff0f820dbc01b869d121d11ae23580cf09b93156272852f0acd2ede21f85648b1316245db4c538ca61712625c69b1895307e2758c1e92f30bf4161897898a313942978564989f14b41db4c4d8c7620fa625c66506921bba624c37b12a1310e0d68c42988f0dd44a84c458cf21242621c1a5013931062c989eb05522aba61fc0a9014a15aa61ecbc9091d30ee4f482130cfe171261cc83f0c8a21a261bc3a5092930d63ce85429867067c08c4903841e240a618c18b0215309e07f83a5184d30be16c82db10b530b62288470985713bc2b34c29973a1c9a613c2f3184b1a042494c238d1e1bc237ac0ff0de92f0e5e1811898432e741794c1f8d4e1b3260ec5350a5a25121cfc0ed073d306e32b864f12893066014802f047d305e0cd8924982b17941d283c892c3176c3298960956f176c55b4c1389be1b32608c43f0ad5303e24e849703163036066810a98172a8433b85c29813039c42d4c07874a1722602c1f105c92fee3558bfa9807114c2474b238c562c8a600c231007a049a5ffc46109092ff63298aa10dce1aac5764bfb8d5a25125fcc37907852f162d3803d17892fde07a849897eb19f42e14bf38d5a1b82568c44515a12fc607f89cb0d0212425f7c68104112fb621f85ff0ce92fae35c850d0da92fa633c8b3697cf06b45f2c2c706d52f8e1098aa897c30adc5744bdf81be03c442d4bd98da61b6435b88610a1a2f625eec41d0b652f6e07a852b12e12f6628f8ac697af1c245eac77b074d2f3e1508bce951f0b745474bd385be04f418c4bcf839e099a5e6c18902152f1e0f889d8978b0dd41ee4bb5874e1df4511472f8b8a170c108872e94a3045452885668e5f1cbc1d3417d82fa042a5d8c0d7021d2ea6020811a974b19ec3714ba188b2116c484453b944614ec38a4b9d859e0b443844b5981fe0bd25a5c6630ddd2cde29986e085530aa410f4a918cfa11c24f9c30d018e)) (q (ReplayFast.packedGroup 6 0x10d434a86970bae125c45f84ab0bc6194c522889c823f01ec1f98c5f001610c404d809907fa10cc18c83150d2e0b745d8849704ce047c4d340d780f6296c43083f318be026416389390216035c18c42c794b631c4463807b118621841f98c5f03a2002c2188435058e22fc3c78a371956175c30388b30d260e7c37f882e873f227445987f507e622dc25c843f0a6615942b58aad09be066c4578485073e204a163c1d114b6218463888c70bb6178c3298929042a0b1c4598887116e14cc637488794b601ec46188610dfe344a417c6d509be145451788ae858f1fd400584310866121c44384a1025220bc2348461076a22bc6748ae30f4a0074163871711761e041d389608bb71fd40058431086603fc07c88b3110e128451b882f08d222fc1da865319d21e9400e82c7117625842ed83a7042a2a9e38b878094b7074403d88c3086210cc21a82cd14b622343fa89cb05e222cc07a84a1146e1a3c45f86f71616231a4bbc1ab134d22364bb800a83a3081c0e8888d10c125de67280db01ce1e920e8c1d100f60fcc62f8d0483a3081c03d800b07fa0fcc3fa888d10c2317c0e888b301fe0bcc1658317179e0bdc60241d1801610c4219843503a2221c49c882f0942181c3498aae911b01ec46182cd14b60bba443c07b0862026421983f318be0c6434b82df02161282417c07b118610c41fd8099085e10cc49c8499094211a4230814519de12ea0e8c2070862026c04c8433086a088c3e7801503a2042c250868f0dee0c5c67f88c68f1f002c21884350f1d1f563ce862d0f3501ee03d8877001618fc42482c305ee28844b482db03e61e923c7c5930c0a1732365c2d7161112be336898e884b18b4596430f8662224a0adc2d712ed002e005882e8193019411c4091814a0f2a015c3a5091d002e43b800b109218fc257400b8056002c3ea809901222234064888701ce1fd4015800b111a032412c8cf5115e12bc0ad82d7112a231c352863d0faa024404c8887003a10941fd83fd07e603ac56284fd16f611cc316845517de0cfc59640c980560b5c0ad843108660c5418e83310d1e1a1458982e505ea0be407a87f5094203fc459402b895e00ac03dc637117500ae00584af10c200ac1908849111a0fcc1fd83fd06462b1404d80ef00f6003403a826b050101ee457800b111a10c404c843307e61e9462c859705f216ac2d8810b06ea0e744a883d519f100ae43082cd095e1aa40058225013602441fe8433086a1b3431b863f09be22ec4248d07005601ec00e87a518b2165c17c85b10fea342c1988337118e1bcc1ae8ccf123603bc438402b895e18fc424800b0c6e22ec683809b07fa06ec3d2826b00560a0203dc4af0d5218f4366862d084a0fec1fe83f300f62b1407788af09ce288c48984af0d5218fc31b863d0c5a27fc16684250f1a0fc43ae824f061e0324063868305e6084c2c8407b895e1aa431f863d0c5a27fc1668425183e288c3c689130eba04b4127830e801712bc21884330016033406f80d3115e18dc31f8a2f1176212423b88b303fe0dd4553400b80161b2c257400b895e056c1fd83fd07e621dc00582df112a231c52a80df01ba33dc457400b895e18fc42486371176005404d83fd04d6002c04883f303fe037403d828082b71e3c04c83fb028a036c0ad4c7187fa0fec1f98ac7086610d465783470ded1e3e071815b87f602640ad878e98b703fc4fb4a8792060bca189c4510d31056e2578a8718e20c4c66f813d18b6056c31f82811091316e62d84ae99bf0fec04c8cde98e30fec04c8c7119bf033c0a24c7185ae0c5c25787d5013202445e980eb110e18fc4244a8790ee1fd449c8347095e231c54389d9019e316e017888d0f4a21240f7864511752a1e19884af013210bc219835906ae2a1c45989e5116e05742bf4a87895e1a942fe86e30cae2a8445f8d0b0d0210c421284330d3e28dc250820708c20bd445780fd0c7a30a4118847302360aec66f44af844a0fec04d83fd08660fcc21a88c310ee12bc45b8a87158e33b435d82d7118e316c6388d050fea342c33d8aa1132e22fc4598d1b127228dc10f8d0d03920c5c1ac89d89a37341416b809b01320c746868c0d146d341616b83fb01320ff417c80db01c627640a2888d19d7226418c4c7187fa0fec1f98a87158e0b5c46186bb06620c6404c86bb02ba1b5a51bc431086610d451b4c5b91860ff41fd83f3150e2b1c587c6bb0da52a1e4618877095e22dc1668a5b13d20bbc54388bf11662c3c46386fb162631c252dc433086a0cc419b8ceb118d12be4618877044a1bfc25788af1a36296c4638d0510c20b3462d83370366342c3fa4a5b98e2296a682c8c310ee1bfc25788af1a361b5426f8a2f08e622cc682868106622a1a62dc6db118621dc37f8301059a0cdc62d8d0b06ca0be43fa4d1b91861aec5898cff040912be46188770dfe10bc21985150af612b4257889c9a33084c55b4d1789be28ba68ac19b0acd073e218843503a6073c2eb4d138d76341436a40e181c21e92688c6791639343e35d86d69a1b073c10f4d0b950e272c4594d0989ee0c9452a4d07840207b43d24d0585ae02640ae83189a07084c17a41f383e63406015828296271a143468431086a081c1098b1299ff2e644304cfd9852045a67dc48b0b8d2a1e2188433086a27a417782f1117e081c07a8a36911b) (ReplayFast.packedGroup 6 0x5bc4db82f09b0b11542654d798c0a36126b4cd6905c9092e229824a860f109c18348c388c2230a51ac607146934ae0f68a7e91671ad44594d239a56348a669c64f19a5359e3528d78999f0b5c6b34c19844a333a56dc33d15b52ad60fd8c188107089404145e18bc22ad251ac4ab14690e3e303838e9b0f1aec18c4d0d8a2233624d2c597134925e628a897894b71a7452d4a618d3629824d3c69b134d0a861508d0c9b0b164c4f34d838bfa08c26c0c675081a111a6bfcb9d05e133e61ba8cf89afb039c6bdc0db105135e635586ad16d719e45b54d77930221aa447c017001e223a6bac6b70d722b126b9c5190db135c628e8d4c930320744c088529ab7207c06e8d5a9adf03fc4264d6d809a08c2183c047009a0c1a68ecd1d0d86005a6b5c81d13030d440df43a193020e826b4c0db164d359e35d893b030a136418e4d6583ce20a26b1c4530055358627386cc9abf24ec4ec80d3005e0dc2673c80503ee1ef2264c1f919cd04de2648457026d2c9e59381f103ce07dc3d54b27904607f40f587ac93532e6459386e282c307bc4d4400b82c2002c12d82809ab7356c40f4d5d805a0e7263ec81b10a20d4463e4d5b81d620a23d1c7a30ea92dae5b587829ab326145c74d57900a3556411835101ba03ac3d64d53973a08226a8c2d7062d0f161e283cb0bd20eaa6a7c6cf02752d964b48b648f271c843c94d4d8d761b526a5cc3f023108f601e823c9a930e0423b4d4789da10f42b64d458b2a16aa6a1c5250dad350638b87a69a7f1ab429786e49a7b0bec4b48d3b81b6039c3d94bd18f6a2f4269cc04b1205302e3298c0a9a6f036c00d4d358b2a16c2048c0910ad534ce22884969a6306f410c4d2f81b6039c3e24d2d85f625a46184d2b885a10ac3734c3d8bda0e9461e4d298a662eda693c45909952f6e5ed86e4830b0c5c0c2831c99bf194c66f4d1f9a3e00545ab4d2586f60f0a691cc1b17f61b8a690c45308ae041a683c9851a0e0b9268fc6bb05ae2d5c17281cd03961a6418b831d08ce06160c281449a3b0b7c09e80bb002d346e35d86d70a22149403a820113e2003a689c62f15a13446664893a97ef084c2f585c912520e8c5fb4ab584262ad2685cba505dd26360f5898c92c7258c01983e099df0784677405196ce0142683c1fd0f7d34160f782030f7d323e3458c8e92f314344bc4b5785ae1aec5ab4cff8c06164c4c34cf989be11da553caa7075133de31e8c1a8393174c2e681c9055124ee16b893a815f02ac0574cf58c96081c2e84cf1973a0bba677c3830b4d33b6428837b108933a634186dd0b89339e10181ef0f590f3e1e783b099bf171433b8b1c99b734442484caf801e0e72655c5950c51326e2868848992709140ea4c8d82e6124263ccc3f046131c626c846c815f02bc2b54c6f8ca61b9a621c52518e5017601a805c9863036c073880c976307ac0fe801a96af036c0738b56973f06746464af988522be25b9c1db12252db603a87c493e72e7c4f94b1381be03c45ab4acf806216ba4ebc00f0032275a53acab90785299e2ab86f094c31af453a4a5b8d7e154c37b4a458736290610085b0946f06c40d3809c93cf07d42d549d7802e1fba4e2c00f002e00643dc49af8662192c29586f280bb017404e49a78cc216642eb499380220024009880c932303d456749798a3e231a06bc46f0136035a4b7c461094a336a4b5c51f0a1a31ca4a0c4690d312486007801700321f02463c017001e006400d48c388ce29b403648bf87360e5c202c4051177005c00c836c916f005c00c800f0f7d22ce37d8940915f165c34c489d872e16ca44cc5150da9223e00c87a8911b00dc01d849c910f232c28e881490ef05cc08c486186ea0f2a10fc1c9043d212628f8adc905f0b7c00d48139862125a3fac56d097e151a0e7c461039d002e0058cf086a3002c1a847a5801625aa3c7c00b1935176e00589d68a43002c4d7450f8016310a065c00b019512e60058b6c801f002c00740178016005a21ac00b132510ce005888e8033002c00c40bd801602f2218c00b14c110be00589908817002c53343fd801629021fdc00b12410fce005896e813b002c04e438f80b60e3c63c439f80621212163c62b128907461528668839f1294479411f805a257c1ce40e18ace102c2b540d791a2207c290850f1451026e291850d0a3e2b12005c00b10ed01ee05486748017035c00588c7066201ec4618435086633b443082cd0d6a339c34e88b31396038204cc44516e5002e06b86db00f6002c04d809907fa0fcc17b8ce506a6317c16b89d9178e07dc44c80cf0f49038644687f481af035c345800b05ee288460288bb0c76212206bc07b0862026c1fe843307e610d40e88a5b10c231c462f88c701ae047c0708319062a1a5434b82dd0bae128413388bf085e22ca070c07b07e6317c1fd8099039e0c5c16e82df01c205120e7c07b1186002c04d83fd058e22cc1cf8cab0c0e073c44e8267134e25e40c88c93116d0e7e005809b07fa22fc1cf842f8ca601ec461800b134e25e40c881ab116e204c4e28533166e315419f833d0ad61aac56842c7801610c41fd809b01320ff421984a108d2051467481ab134e099a08fc00b05fa01ec46183f318be0fec04d809907fa10bc219811f13ce03540a28cef035622dc4d38361055a0b1c18b839f99d2099a163c4310866)))) (q (q (q (ReplayFast.packedGroup 6 0xfec10d86ff1c69086e14288bd06c60ab416082bf1072214c2fe8ba90f2a2b9a0dcc2d7144104861378121058638ba090c1210ffe09bc1128e2d119e38c40c888bd0fbe0d8c0dc850f07f6207447084f10436214c08d8115143611dc2b680a901fa0e0c49582b10ee9086e718826f037204843ff8191023600f44ad8969044506e61b181211c62023c04b84210436214c2bc81b90dfe0a622bcc14b02be331c0df421b88420484718821b0296389a210c12104de38c40f881f703ce214c3df80dd0437025c04781b90dfe1914476412184de38c43ef8a37058204840fb81e701b61efa090c0e701b6048410d87be84df18ec429826f0ffe0f9606d89851c5109be31d88531c4638b446788390bee2ee42cf8e31032222f408d8b7b022a283c01e80ff1582229c46c826f143208b41ba82ad06c6108447084a70af20f92137c5f71772064445e81d703b6242c4ec886a838f077c2fb8a1907062dec08a8ae71582162c16781c704de1e5271bc69d0ddd1dd63ba863f11d938c67188e2d9c6e31644c28e2c9c6f037c70d4e3186c20d944678e3111ce38dc71cc8e7103a389c06e8d049c6f0ab43ba8e3591da059c31f886b0d96214a718c8cf06ca0d8415687750531341e07180828eeb1bec37f88ef11c21dd43ff80db1c66239c6838e3101c62072718c4f1163638c2683cb2f0c7621ac42982d71a0d38c6718862b0aca15b431c819d15d938ce62c8e289c6310f422288bd0c56251457681950acd1dd645e8e33087e111421e8e3109e2066c4ab8adf0f062c6c08d8115004603f460d86e316620cf417687750e1224ac5cb81db0be608b2719c90d1c63207471380dd1c612436278890c9c6334147128e2c9c5f18ec4294d4f8d8e353a716c8530c76239a715c63f10a50a6631b88ec84ef09dc14c826691331bfc44c4e1b81e21efa1d0c0e707420f7219dc47b1c3504ae19d812a9c53039c3df4e2785ca0b640df4e2583fa07ac3df4e23930a06fa665cccb02c5388635f86bd116d2af655d8abc9c3f2be424a4e1d8882159270dc6930b61191e32386cc935f17a41d289ae98ff220c63f863f108131fe0778879110618dc43f81ff01ba31842cb8c7e987b084c55c48bb8c02084c1d28c3d1b9e292c2e485350cfe163c2c68a4d05e60a5c08188ba941b164c5064e1983b20774484470b89ae1c2a70bc2b305761caa084c4690212127245dca39128a1c9c21c8709008a0f221c9c36b06c606c41f9417d85e60bbc0b98106821b0334086411d823a03340be438b87260e2c45d4b4b8d7a2d2a70ac65504221722709c04b1c230aec1184e0f866e2f6a4d5c6af135538361bd88729c1703fc2298493155a0bcc4e58213041e05dc57c8e09808e045a703c2cd17262a1a6b6c5ed1ad938165bf85251015380e36e86829c03084c68185e105e60a5c61449af81fe30945fa89af092937fe06783189b471b0c6d14dfd85760acc4a24dfb8d820c5c15286ee9bf3196c40a4df78d861a626fac69f08c21a6416c8d9a9be714cc24a4c93859a0bbc1858207192537c607787e49b4319346d04ccb8a1e095c6654def84ca0c5a6f6c1eb05050ce619c830b05221b8a6f5c66f13c537a606780d10175379e01780df101a07bc0f588410c7621fa6f2c94f0da9378e36181849bc3114c5538539144624243be81030752124a553c453137a123c0818aa69bbf1244247810515f1377632982130bce376e6ec8cdf132217226ecc6530bce084c4944dd78dc21b9c1448bfa9bab1ad436b4dd3840607bc1b84c398d9a1aa461c4dd193a607bc101836e9b9f0e942f485c690ef05ac43b4dcd8876110c6914dcb81fe236a6e4c637119907d60fa8d349b8f14ac24a4d1b93da3042686c3511a1a346c68e87b29b8b03ac06e87b29b87246c039809c9a8308dc0b0453b8a762ab22a1cd410a852dae5e3885689ab13542ae4af795ee288a1e6c4a1079a0ec2358c6b10d662daa6a4c4ed1a91370662c8c409b7f15543784dbd859e24226ddcb2705c936e62f185c49b6f11441814d858bc617f42fd85ef107220ac41b8cff10450a9631182a50ccd358640f851b11c533160eb8ae896d305ac5b448b1916225124cfc54d0d0a1a3c4cf8cc4997b300c458494989ae25225e9c0eb145e1f02236c6c1197a2f4c377831708da27740e98698979f188c5e746a78d4e139c6c24b358d4e3582169cb350d4a2302123c2d3048e26e205dc6c301752dd65ba88089b6b0df41e34db38322283a6aec41f1ab936c635b89c485f70bec06d896901c6339e4048ce713b12d0e2738b429b5f004400487ee9b5b0bbc1788217042a28b25f8c3910c1207e42d786870d1a165c58944058a662fc21cfc39f090a0e2c2024dab8d26166c6cd412b8d5e04ac29b89b718ad36a616689ca9b4f205c64e881c8c8f138c31ac6470c6a1e324b3c6c312cd369607880df0035368e36288be9b4316342e14c2581fe30926cfc3510cb52f6e3578bdb136932de65b88549b3b037c0788828984b30944e54d9b873e31d26ccc0f10f79365e1bf83c69b2b0b9416c865a99eb03fc5d28cf505e900ce019836c9b271a3c36186c5117e12126c8c6c5003134e60228d389b1f03c406f87ee9b1b036c3de4d6583ee35925d2cba51395362e52b8119009a011c57c4c7181b231c20b4c169167619ec1784d898cae083c685417182e2) (ReplayFast.packedGroup 6 0x2e6410589b501f20cdc35782cd0336067c5618af10aab0adc503442581ee23840df85370c26071c10d88ed0a5e00a417b883905f21ffc2fe83fb15a21adc1ac82d7062e097436b885309be0adc33a864119a50fee19e8d88837f071c01482f90ffe03dc470821b11da1adc1ac827f10d60b5c18b82650dae137c2b3819b037d09fe357894684371b6c0e380f71535071e01482f90ffe03dc47081c711da086c13f881d033613dc51f8c170ada21ac29582d707f6108447782e18a5e0b82210c897068e188c37943fb91c21ffc40e8a3f10d6305c45b84bd08420fec477442191c2207427b87ff033615b460b82e18a6e1034210427f838e23b40a5878f043600a417c87ff01ee23840e388ed05ee20e445e87df10d62e4c4ff85fd0c7e214c32388ef1c4209fc1708367055a10d421286130aaa236434e8a668aab03fc61987190f76197c5f6867515f2292c5684425916e2c0c2aa86f285c309fc01482f90ffe0bdc41c80f711c2071c476886b0c8e23bc10d87df0322143c17088d901fe1efa170ce210d3a2d2c3788553116d09fe10d802905f21ffc17b883901ee23840e388ed10d6191c4778e210c7e214c4ff8b93059a1f7c19883551396236421784250d3a01cc3c4827f05c2389431289408c8f18f44c0442590d61aa445e87df06aa10bc1a58349013e370c38c88530642191a10dc1c711da38ac07b83f7084a1dcc4cf83f9005201dc10d83550692246a10dc3f9084a01dc4d1877304361bca4d1c2a5160609fa10dc21b00520bdc41c82f90ffe03dc47081c711da0fdc2128773133e21ac4ff8b930fbe14ac2ab843506ce280c0c881ff0ace15ac47384e30c562b4210dc02905f21ffc212877307f2236407f87bf03220d9c58186f30a562ab410d499f85ae225c1a388951bf60a9409c8cba8ee710940a5840700520be43ff80f711c2071c47682f7107223bc3b989818d4a2e4c19b8a490dc614bc485caeb18351e3e31f8980884b101c01482f90ffe03dc47081c711da20740cd84f7147e305c2b6886b05ae0fec4778c550a6e1086352844508490fee2958897068e0a9437943e585ae225a0e3c6d301ee238401482f710720be43ff88bd0d761e1c1fd886b066e101436c8c910a3e2074467819b04460f9442989ff038d03de07b842111d9168e4ff8715122609be0968ae2843703bc46740f784de00a417c87ff043603d407f88d901ee0cc42d188ef066e1dce31f8d768b471a7437e854d133e1bc207bc26f103a00a417c87ff043603fc46c80ef05ee20e42af81af01ee18f42d18ba915aa22f41048d53059a1c9c4358d89024223ba2d1c02905f21ffc07c82f7107217f445e81130ee6168c39f4773919e00a417b88390bfa0be43ff88bd0576158c31f862d10a635ac04184df08ee2a045a98908843703dc01482f710720be43ff88bd0ee61efc3c7821b13951efe01482f9022a1ffa3c7c0f704de00a417b88390bfa157c17c87ff117a1dd63ba82f30f1e01fc15981a316ce2e743a0477585261e3a3b9c0f704de00a417b88390bfa157c17c87ff117a23643b9877505e60a4c08a878f9c121cfa3bac55f117a0b9c166886b024223bc19e8c2904620464055873e8ee722f4178821b85ea083c67e40f780520bdc41c82f90ffe22f45c980fd10d61dcc46c821b024218f4477833f1676292437182f101ee2ea429e864f1b791dce01482f90ffe15e607e811516d205b447c426f80520bdc41c82f90ffe22f4137829911b111760cc8cbe853303fc5bd819313ee045c020829909261a0422d8a8685330ea457c877b041e3082137c02905ee20e417c87ff04360a6422e886b024223bc2bc863f0c6e18b431e885311ce2dec0c98b2d1502233c23084a301be03c413787bf0d861e3c6c9457988ba21ac09088ef043600a417b883905f21ffc27f84eb16f610940c9c0fd0326045222ec02905ee20e417c87ff117a117214cc02905ee20e417c87ff117a0a64435845d86462e4c4ff862d0c7a307c5bd8944853300a41ac83570662086c17b883905f21ffc45e87df05ae04841f988ef013e2924371852b0c9e0a6446784fd0c7a2d045118b2d0c6e1ddc0c98b9685331f7c23084a30afa16042898507089618fc45b897110a624e405d426f85ae1f7c54783171b3609742898507116d04861a386c10241086e35186a504de23bc090c6fd134500a614c88e71c72086c090833100521a2c510845c80530a6471c88e704360484198802908bb20e462c88bd0bfa2dec22e82e505960b6c104801d0f7d11765bd88bd03ae34140ff80c510a60adc3ca8a07045a083c481819315cd00a614c88e718b2086c09083310fbe28840fc82cb0d2e0b6c3df8ab5005218241d889cb05e20bbc46c80f5040e128411c818d0f490a1e1438ab88533086c09083310c6e23b431d88531c460a6446783e587ca2384210c6ff1ae61b4c1fdc6b90d6e22da1f2c19b09e222f408d847708e615b401e80230d0202a41778209040e256c41c43c18cfa11ca160c6b70da50a6606f89851c3509be35486a510d60d1c477421b8ffe086c1f28e2e843709bc47341218242239c10d87ff04df036c719421b824238e44738e2d119e38c40c888bd0436238458a8487044713c408d811512ae2c6c3c18567121a0f0405480fd004610241c387730f161c943838547067a117210dc1910fbe)) (q (ReplayFast.packedGroup 6 0x6ac23784bb0f9a1f4c09984730f8e15845d483fb15cd007e00980090022006c11f87c5003e12d43ec803b006e00843f084ef185615b429582e10f661a7466484a08043004c0048011003608fc3e287cd035612ec00f84b50fb200e4010885b0c4a137c23f8b990d5e26ac13f864b0a5620e434984510d1231b434185bd005120e601b88388c4b1f343ec80370ace14ac31289ab199220e655586530051189600980090022218223fc013001200443d982050c49008600980090022006c11f87c5035612ec00f84b50f9a0ed43ec87d3006e343c4d684df0fc6159c2b685370a560084222866d026611cc3e384510cfa2aac397802885271a74250423f80260024008880d096a1f640d584a50fa2007c0098daf047e0a4c34582e505ee283c3e3429388c2004c0048011003600ec01b8d1a847f0a4c00980090022006c6d784b50fb206ac25287d108c200ec01b8d1b047e075c00886850d3e00a414384c9164e1f7432286d70fc10a4e23f81aa850f0134498423f802218042fa84c90fb9044e0268ae913be0a1c117401f802636bc0d580090022006c0cd87bd003e03bc25d405383fe34d200fc0131b5e007c08980f90012004400d87cd032e067c25a87d9035600e43e983b5094a1f1458d81330f8e014c11f82930fbe27ac3ee8bb903b6240c1048a2d051208c2149c7d313d2084c11882890e321c9c3c083a70b8e19f42c68b2a80a700e42fb85eb00a508fe01c87d3045e084c56087df177227ac3ee4133806a00e44ad87c905ee0a4c11f81f902650a4e30481338c761f72010c0390bde0082029c7dd13d61f7a010c7dd13d620e200fc0131b5e06ac17882f3003e12ec00480110026006c0cd87bd002611bc32d401f8fa6004c0048011003636bc0cf819705261cac3b3833103361f340c884b50fb206ac04a809301160ed425287c502661f844408a53065631ec0948ae3022e1f4c044875b0e4a1c6c00f80411205007e01c80350f8e014c4ad82f70006008400f87c906c20ab412948818026004400487c5136a21863d982050c6b1bec3694133833e1f4c0cb87cd007200d40098009002213bc56f813312da0c843d5895b0f8e2ac4481413389de2b7c0cb87d3033e0a4c39587670e761c640cd876f026632a459f8635064d12d60098daf03560024008801b090e12d42378a1510c121ae07f89cb05e60a4c1098af88f7f17bc33a430f833e352a0d5c30f002606ac6d780090022006c049803b006e21ac3ec84990a56159c0cd87bf0f7a1a7432d87e3137e156c23984cd11011efe01d8013001200dc008893d0f7e303a435c0130012004450a8a2f10c11efe66487c4861f004c0d58daf0012004400d830f10d61f621fec6fb0f650c3e01d8037093214ac26f80130012004400d80950126022c3df87c509de1f343f083fd061e22323dfc03b006e126429580950126022c49e830f8d3a1f8c4df827f14a60c3c3df48818126022c04a827f14a61a141878b8290d7004c0048011142a214c430c65b0f790ff6049803b006e1a24347862507f9214e55680ff143906ae0098011001203a43e2801b006a00dc4c982f9024e06440d587bd09e200ec01b8a2f14fa159a41cc5e3005120760ba803b00721f4c53d8cad0c0a180c3ec85d90f8e1f4429c8103091a34e46e683c88fff1bfc6b847bf8d3e1a740148c6f0fc51c2e067870a8f771b0437786f10f6a277418b831505be25223dac01505ba252418c4333866608623c7c0a507911dce21f8c511a5214cc27a856b173e065460d8dd70ce91c0635a86248487018417e82428c4b1bec36a42c78822334a0e3cc1102d305ac0b441bf86d60d9416283f281ef0134430406787e6027409c8d86805322040df8029038e0d6417c87ff01ee238417b8839117a019c47686fb11de0fec31282d71a1e137c2688cd1116e101c292851f103a233c0cd8b1104462bac0c982c68c4b1ffc2fe88ed0df623bc1fd88bd10d62e4c3578337136a2e6413f86e301f2082c29786150cda18942b684131752242210dcad10ad9019e71581c701ee00a4363870105f21ffc47081bf06ba0d6403384bd116e18dc47381ff04fa280c14182a5103a257c60b86870d1a2a72033c21b038e03dc01486c70e020bdc41c82f90ffe23842fe89ff10d60b5c44a81290566083c11681d706ba0a0c0338d6b033613dc0a9421b8c5a071c07b80290d8e1c0436d82f90ffe238417b88390bfa22f410d8425832e2efa10dcad10c7a1e6c6fe8bd0837f00a40e3835905f21ffc07b88e107f2184c0df88ef0df63884476821b084a18fc429878f15a22e4c3b9478f81ee23840e381bf11de1bec476821b0c7e214c21f88a70c6e239c0ff85950b620dd41c88b43119d109601481c7037e23bc37d88ed05ee20e41fc8e2106b227fc43582d7062e0974715421b8052071c0df88ef0df623b417b883907f238841ac863f10a6109410d89ff0ee72a2443544258052071c0df88ef0df623b407b88e10c7e214c1fc8e2106ba0d6427185650a5614b431b88d911ce1a740ff86f70c4609f210dc02905ee20e40e381bf11de1bec47685fd05f21ffc31f88530c260d7445e863d0c6e1e6c47387b503fe197c13e867504ba37f45c9886a837f184c01482f90ffe03dc47082f7107222f410d88ed0d6e17f40df852f0a6e0fec568842510d6189451d856c8c4b) (ReplayFast.packedGroup 6 0xff63018028877316d43e743b38b6a199a1d8c5d700510e1e2e880288527173c01441498ba600a2090c5cd005102562cc80288127164c014408b8b6a0eca01dc5b50c1500e62da83b0806f16d430740358b6a1a82010c3470d8238da00fc2d71129004e2738a8080231ae436a4009806e1f640458095012604844a9801f0026002400887cd01d236bc07f80350fc21bfc28a88991a9a00843c340358026048432d87cd0012004400987bd0126022c04a803b14a600dc3ec8013006a04844a980e91b5e00e400480110c7e1eac4ad87c702921f7407f87d30532092608b85791c01052601a803912b61f1c01b87d90026022c04a80930242254c0748daf01fe1f4c3658299022e15e412482130bd6340c33f8c29052e171201dc01301160254049812112a603a46d780370fb203fc0048011059a26d43d98149006e1f640458095012604844a98039006a1f4c0098009002218fc3d5895b00761f1a0a4c01f0dfa00dc3ec808b012a024c09089530026052412480e906ca36bc19889ca8493004c17c82f71b5e2f8c3e34149803e00dc3ec8013032206cc5058dae82471bcc34d82a4807703a414c8dae806f022c04a80930242254c00f803b006e004407784610946223424c86850d3a14ac4a487e30f9a22643f0827f14a6102c44941218f9a00240088013070e1ef400f81af02461f64049808b007600dc12487b30a9a048424c8293121e129c239814909be058c0d5841484931f34004801100260e1c3de801f02461f641248daf0abe0254049808b0fa6359c1fe8a5307721ffc19887e114922f0400f87d9007600dc2958499094e1f442af87d31ace1b8c5a4879d0f421e9c3a3841b03461cac08d8295008633c220dc79f0efa1e7400f87d9007600dc2958499094e1f443258b410fa601fc0248117023602b41e2837706fa0dec3cd8b9d0fba1964177881d0fbd0ff600f855f0fa6359c3ec803b006e0b345c989b5173209fc19b89ab169203e42958b41052a1e7c3ce87a109321df439b872b094e04d43e883110092187408d879b015a0ddc1e243b9870e007c2af87d31ace1b6c004801100261ef409187d9012a024c045803b007200dc5298c2f0ffe1f841fe83b908361f7c34f84a10d261a3c2eb8ccd062d106e5a0801f0abe1f4c550863d02ee1f545a443fd8a560ee61c3801f0abe1f4c6b386e10c96048c3ec803b0072194c3ef8a7b0c6e1f721c3c01f02461f64124800908de0044170c14b01e5092601a8037095206cc17c81268247004c0048011024620320d5c41b0899048e229848708de007c0098009002206ac3de81af01c636bc07f8aad092614ac1248d1702461f841c387b30dfa15f42bf84b707ae0ed41dc82e0870f007c0048011002606ac3de80e31b5e03fc68b81230fc226d461783870c6e1f7451089f70f8d0e1e00f80090022004c0d587bd01c636bc07f8d1702461f84124863d155a14e4229849305c20ff41c341238026002400886ff02462dba1dccaad097e14ac3e884530026002400884f9070e1ecc37e857d0afe0f440098009002218fc31b87ab164a1f721c3c0ff012a00ec01c87d30db61a941c38ba507721f7c1d485d10ef619a4309879a87fb2ab425f852b0012004400987bd035e1f4422980ff0926157c3e986c90dfe1bf43f087e309f21a9429f8387174a0cf41dc87df0c0e1f1c3ba8d8a877324a417385bf0d050e1e3e9864f0ca62bda170c013001200440d587bd090e2f4a124c013001200440d587bd01c636bc22980ff0926007c2af857908ea2d1c08a81170772029401181a30e861ddc2f78386835706ac3e1801f03660be42298095012611cc63484df0fc211fc37f86db1a9a0d4c1b241ab88a6007c0098009002203fc63484730fc2137c37f847f02473534010c9b510b5007e4c980130022002400d82e1003e1a2c34b8c2f147e1f8409180210fb1048e0098011001200ec01b84a10a5609fc4d687b280430b8400980090022006c0108b110f89007e00980090022006c4c9801f05f2158401087c505c213c408881ab0c4a216c1668a3f0fc20b940918b1b145e11cc3c187d908ae12ac3e88a1b06ee0df43ee84c903fe16f43e48249063e0c2c198833707fa0d92312c0130012004400d89930ac200843e282e109e2007c08881ab012a2c6c51784730f061f64340845709561f4450d837706fa1f744ed84c903fe1f242de861304ce0f943f18d090fc21aec18b8331171516f63e9871312121cd4105817c852700ec01b845108a60a4c3ec45618026004400480210f8a006c4ab82e0896b084c6dc42e18012004400987bd01c6007a11fc359062d04ce11680a7045d0086074801f80260024008801b012a024c045803b006e36bc25a87d9003e0b2c34082cd14a600843d9869d0266254c23084a10a560b843f08c17047d0b8600980090022203444a88b3129104ce2398a310f9a137c23f87e08043007c16882cf0d0219ec25a87d9002636bc0d580090022006c0108cc10dca0cfc174830f122a0254049808b022e010c01187d108ea12944a940218126022c04a801f096a1f640098daf03560024008801b007600dc29585370042254c23084a509421f4434f80290266066c11fc0ef0f7904ce16882cf0cf6004c0048011022a046c174804300921b8c32e89148043004c00480110036007c16786811b5e))) (q (q (ReplayFast.packedGroup 6 0x18f40b3881901c6238c3fd86cd04260b344ff8b930c5a0bbc179830501fe24641188e171bfa1e8422a8545099524660378947106a011c009830891c701bc46584e709be251c41a8167103218f42fe8301116a038c3fd808304260b344ff8b9303220bcc5d480f9146617143268ad50611236603788cb02ce2064071806f0e4621f4136863711be2d84427c0930e4601bc465816712da20641808947106a2e3c427808309be2812427c35b109d23561618918918f1afc498484f8a1e057c66347cd94e608c402387148f6b192c1d8475985ee2592391c06f0c7e213a312c3470f6a0f9415286f685370a6c10f460d81c620622dac59706e5090617e82408867024c34c441f886610d413c813911b1095637986bd0b69094e61183cc83bf037c3e6418d831a0d92037c2551196251c41a88b50bfa107c26f86250ff6183415b806f10322dec3ca8a0715be11cc5f7870916622352037c41f11c6149428888c70296251c41a860d056e18943fd82551196137c2fe88b50f2a281c56f89130e461d643b2806f03ae077c46f8a111a6901be5038795045a08cc10780471582381c195806f04a518364a388350c4a1fec12a88cb083e137c2fe88e310fa254c062897101ba206423b847306ea19f44b988df135a16c4472860d012525ce2fe8a81116a25cc5dc8b8892e3254c0628947106a18943fd82551196107c26f88b503ae2d844b8881912e717f450c838107062dec0c98a810c56240c6fe822c92e32d840eb8953109e251c41a86250ff60954465841f0bfa238c45a85250a22347446388670d6e1b4c4a78bb915c1254e4278bb1109e254c312841f04aa238c4b8801b001603ca4b8c84f01d600744a388350c4a1fec43e88e3116a20645bd88d51586219c35d86d306ba340246ac2551196238c10288d492a7251c41a86250ff6238c45a89851ab2006c00e81fd05ca2764348886716f62b0c46ac94f0da5189643e82f90c4a213c4c289528c4b21f431288d492db31645c7462585f231644a9441f883e238c66c88e3162e231a20fc947106a17f412a88e310fa26b436b8d0f0db223943488299083e237c31289850c76213a312c87d128e20d412a829905ca075c43388cb116a2e3c4a987fb14320e0c5bd8ac2883f238c43e86d70d22251c41a82551a1e1b6414c82e503ae17f42cf8c5916c2254c15b87fb15d2228c11682130bad0a6617c8c1884ab238c14c86b90d6e25c46d28255117e29fa12ac2990d22238c43e86b70d72231c4bc8947106a25c4172896d06ba1aec43386b511ca1f2c19b8da50d461a14347868d11be18ec4278ded04fa1f0c20f89fb04aa184424286690c4925b614c88e30d6e25b24b8cda505c6261462c884f11ab18ec46f429991c61b4c4b8884f128e20d447182b70bfa253c07487fb1b4a0b640778819140e2dec0dd88b507f628b46ec847f11c20a6446a4971928e20d407487fb1b4a0b64471887d130a1b4c4a78359151e219c16687cb066e11fc47089cb11a925b64bc86d882130eb40844947928e21f24afc4a50b31251e672894712a7039c69b494785ee33946d288cb171e052c3fd894711be2884345869705b603cc55a84150c12228c25d80390fa61bd446a494799ca2e3c0a582f71b4a18ec42782c3180a07cc16d80f2926310bc6df809c873f25e41cf49238236045c0cc8a2c8ea32e644da821901f21d4248dc41b075a303a48ac3f30631243e10383b0905f0b74417490588862ae2477c0ff13690e4e0048393034e10d2476c0370b55239e00a825906a20612470c461037f106c34c4009801206fa033c00900cd23660048cca919f00246e947cf80121f3a1c5c0090715230e0048e0e80670024019439380120e4a45ec00917e122de0048bda8eeb00243ba48b38012366a453c0091abd22660048d1e911b00245ab488b801228da440c00916251e9600487a48bb700242ed4861801231d2287c0090a1d032e00480ca90730024445481d8012248a21ac00908690db6004836c86e700241b943ff80120ffa409c00912e51006004840086e300241b84433801210ca1fac00907e91ffe0048970817b002405e4431801210c2217c009085d1f8e00489c687e700241f9409d801202723f0c00912091f7e1d38b5a8fbb2dec0268abd022d1f6629b8b3b0acd1f5625284968dd31a14348880d05ca0bdc17c87ad0dd21fba3e9c81309391ba600486af066e0b341b8837306de2e644da89e91396081c07a83b10f821284325852b0dd11f461a386c10de21bcc34582a5062d16d62da8b02854b16d41524029941a00a23e7cdf500511f366e88028879b16d41e647c99b8200a23e3c5b51b4d1f0e4d480288eeb36ac014474399ea00a2364cd79005116b62d68028879f16d41e741c9839200a2350ccff00511a7e46180288d3729840144667934e00a2332ca35005108862da8220871f0e3c014466194e200a232dcaab0051196650480288bab1754014462598da00a2307cc4b0051182e55780288c0f2c1c0144605931200a2301cc410051175e53680288ba72d4401445d194be00a22e7cb450051173653d80288b97293c01445bf939e00a22dec9d30051166e4e080288b3325fc01445938b9600a210ec21d00510eb61d680288ac31994014453f8cc200a223fc59b0051113634d802888371a7c01444158c0a00a2205c6070051) (ReplayFast.packedGroup 6 0x227a214c42912ae201450787e48853255c40743ed965e2ccc21f83c30796012c55c435f8dfe1b6214cc097151904961f6868d0b6210741cf86bb0d8e289436c812514560be41af82d4824b24dc09286bb0d46209c42c8bb30051049649b839f07da1a342d8838d083a0dd435d868f144a1b6414c842912a221cc42c887b024a1fb46d98d4e824b0494461442987da1a342d8841d073e289435d86d9053221e21f6c9370d721adc35d80170032003c3748ac6873f1ae435b868d117e16c4017839f07d707bc214439f8d6e1ae40eb839f07d62c840ff80e915962f84564439f8d6e1ae445f868d0b521adc35c88bf0d1a16c4017839f07da037c3d443ed8d1a1adc35c88bf110d0e7e35b86b9117e1a342d8802f03de1ae434786b7073e0ff434688bf0b6217641f6842981be0fd21f6c93707d61ae435b86bb0d462b1c590865303fe2b2c15b8b1d165e2ccc33a852f1a250fae35b86b9117e1a340fc85b085d719fc17585c687cf21341078c3d14de36d44224249810203fc124400b81ba03ac420880d03d60b640058ce287b7136426d869882c3328c25c400b81c6210406e80eb101a0d4442c81eb03761fb4237822507d6121c0b0887f0c6e220c00586d907b61b5c44286a3165e0cdc5c98b9907ce09fa1f5c87b01c61fb442080dd01d620341a88859029611bc0b0887f01020b342298a2f08ea168434188530bd905860f583eb02c229fc1fb8cd687d731641f58161046e328a1f5cc591a8212e21f3caa10b0208643d18b4887b707ac0058dd485a707e44aa41df8caa0ac433a41b78a8e021e040879f0f3a1df43cd83a71b4102162778ab28103077c45687d1085210ac0ef88ad197a1ac42ef82d311360204216882c81030fb4040808707ce0fac04281df115a0f6c2a281b715ad0b4e43a84a70ee21ac4213842d105a119c21782d2885b0f6c21684290bd6132a233c771094e1ac446088d5108e1f54462869d0de21a8c35e86bf0d8220d442f84490642304c2bd4427889606d400d43db87b6024c233889b0ba220b430086b1118210a421383c30c7e0dd43a688468ba3119c44d81b783f206da233c6b105a60fb40408087010a0f9c1f5881111620eb420d81df115a0ff435888c10ba21f0c253854d092e32cc233838d106920460ef884f11591f4635887d08ee31ac44088770836f17ec0db48118d6223040ef87c31159077e35888c103be10ac213856509ee03bc408477190ea1bf416941df8d6223040ef86371171077e0ef887d11360e4444b884703fe29fc06f80f10ee1225e358863f1181177e460854d0bbe231243ec6b1118206dc0ff863f108d06de2148427177a27e41e141438d7e118c283857d116602fc26e801505b203a4077817b028606dc04e825f112d018e1fe806287b721f445c41df83be17bc45c41df8bc6176403185fb1135018e25681df072216f41f083db03f2080c0748062912b0ff404989b085a70b4c462488783de16c243ec6b10c6e23023eac6b105a515761d687d4817f15f405f857a89ab146436c418d8aba1b5426a8181031915762848571031a1572358c6b110e9213e215842918051ac6358884f0da5219e38187238a2a1b52358c6ff0e46213c36b42238336088a236c46d0f7517b635486b086731abc19c42878bda0a1a1cfc4ad073d20662f38e148bff17fc70942fb844a0bea084c4ab02111c0e25688188abf145444344bb8abe12ea294c55f0a51149e2af85268b03157c381444f8abe113a2adc55f0ab515662af85588037160400d457f8afe006a2bec57d003515ee2bd801a8b07160c00d41b5836a006a0d4c1a9003515262a4801a8a17142c00d45098a12006a283c507003515d62ba801a836706cc00d44a38946006a254c4a90035129e253801a896712cc00d45778aee006a225c44b003515c62b8801a8a9f153c00d45518aa2006a2a5c54b003515362a6801a8adf15bc00d45138a26006a28dc51b0035146628c801a8893112400d45178a2e006a28ec51d003515ce2b9801a8a2b145400d46f98df2006a37ec6fd003506be0d7801a8dff1bfc00d44ad895a006a427c42b085a1a8c35a86e1118920d600c8017001e1dc2417c4611235206634786b70d720e7a3fdc41b075a05223e8c8c10f8713bc5d1472389be2e8a306c6011699177e215842d190d151621484270bbe3492265c2130b910c2619b87c2860b1b8c370833d150501be19b8c92803701bc00d8867128e20d418280ef01d220643fd83230c7a18b44ff8b93183e2dec184401b860a03c403784cb0c1a006c2a28d2b0e4515164a3883510fa1c8c12c83e511ca0c141fd80e90ff6151440c82d70bfa0dd43e888df0722368c451831711ce01340c98331097a37341e547d18c6e01ba306c0df06091516077830590fa0c14433860d11ca1b043918347151e1514417801b019e22522a2c7230a8a07f468045458e4610d418288670c1a23941a386c1003e061c2a287d1089a1bc22a2c06f0e460c14433835d0a891836391830510ce183440c8351171d1836306806f1196251c41a863d10fa13f431682f90ff62dec1fd819315020c22306c06f060a219c39185458c6e1b2c46f430580de232c18287fb02ce1832182c54502220c14472887d128e20d439181ff0f96213a2a2c06f099718dc46f43058db601bc35488cb128e20d445a85fd11b2)) (q (ReplayFast.packedGroup 6 0x1e943ed817b0d860c544ec896904ed094e3c2849084370d1c079412d869610bc3d281b506d503de096812f10a503ce17b836306ca06a43d2406d81ee218c07988d10db21b4c35b86b909be04943c3806d119a149428c88150c5624ac3fb819b16662cbc668821a82c30ebc09040f3898603cc07b8863059a1b1c6e489370c6e18b431e828d10621f2c10988d310f227a44ff82f306620cd407a8619097a21c440a8d950f12038c06e87f701fe232412a825306b60a0c0b08b6c84a71a7404184310a4e155c1298bdc84ab06bc46f854d04aa0d9a438c323183d186613688970e2a1c94116823116ce1d3c02381e30fee06ec697428d8c3221e4161887904fa0a0c1dc828d0166256a30cc9231b290a3643885b110f21a5451040f381ee218c43c828d06620cdc46980f3098707fc6e440f38d36113446a883101ee130c15f82c5118e37240368093023e16c41408399083a09ac4a28015130a0be407944c38506372408fc0930ba6047c2d8428d81ee218c49b82cd051a0c8c40a8dc903fe00a404985d301c620c42d8889f0fee27fc1ba89cb172601341e5844312a90a3607b8863059a0bbc354826d06160c340e1828d0c32093c3ad863d0d9a130c1f84947835206d421a842f06c50a8e2a68496816b0a0c13e80b50545251615f850f1a0d0a8e0bf82a2926f17f42f785e310621b24466492b90f20be44c28d2e92470bdc43c491981b61f122a7c3ad0c21060620d83ad14b903de07b8d9f102903de48c854f10f2248c3fb892b05ee20c446983fb0bfa1a940c0893703fe18b431e894712a60cfc07b8944860b194c5fb40f7906217f45bd8cd101ee0c14464895504262fdc2e284a70b0a23b24aac0930ba62ae450040f78cda194c04985d301ed254e2fe86a519021b8c04985d30cda03de2d880f7113d251e31e862d05ee20c42fe88d30d4a13ac4a286e316f6064c67b49458e320cfc39588970332011c5e149379b922462495c91905ae2c246e4492385f20e4a2a7c18105ae248c091c6c10de2048c18b418190f224ac29582d7003e246449b83190d8a367c40a854f0ab6060400482f9182e1fda2a7c92b123224dc18a82570a9e24c60d481b50139153e6cf8815123224dc46a88311256007c469852b00120d9c17c84350fee05942a788c9126203fc19e8b7b1bb227dc70f49379256007c198852b12632924469491991a21aec48c492b89ae061c0678d9f0289248e1a3887892331b4c46849098f0e1b4a3cbc5050e0e1e5a481c213009a0a1c6b68abb03ba0abc15a846691cb0be406d80e718b21f12471c1af06cd0a8e151809c91bf1a742a686f091b3142428c8adc91971b0c362806c918b135c2ad48c188c6141c47948bb82ce1f3e31f886f0d96215a3bfc77f0f41157620d84610ab90e161c287778eee15ea189c375062611c23bac7750f9d22e61d2843f182a124c24a804308b614d43e6c9130a890b56052873e824b04943e681ef05a91f36101812485ab0b5435b86b9126e2b743e685d710e60fd445c88270c021aec42c80c5024a075c0ff8af3045a08cc4da8b19108d22e60fc81248f9b0b5409287cd03f2209a3e6c2d50d7621643e58936810302043e648b58102248a3b9c0810ee51f7604087dc8447020411145a38102168a458c081117522b60408de09147020470b489b81022c8a44bc0811bf921f60408e0690eb02046eb485f81023862281c0810a05214e0408908909f02046d64847810234e241ac0811acd20b60408bfa8b1302042c44811810229da125c08104951f560408c288fa3020457f47c381022ff23d1c08112051e6e0408bee8f1b02044f9478581022e823b7c0810edd1cbe040872e8ee302045c346178102185a39fc0810e7d082604082088e9b020459e472b81022cc2280c0810a011c9e0408b288e4b02044a243f181020fc2383c0810e0d1c4e04087128e3302043cd471581021e32374c0810e311ac6040872a8bdb02043934089810202222efc0810e4917460408ac08af70204511454581021c5226dc08115cd13660408af08997020453444b9810228ca233c081145910b6040892a88572e644da87d70416270a214c1b30af90e7e20a8308860f17ec41542d5824a1ae435b81f9073e0c1c16a8b210992036c3f383e7087e243406e880487cf1bfc26a42d5860e04940ff81ef0406075c35d82d5107e216c06d8be10fd50b56040839f060e24dc16a85d9024a07fc0f7820303ae10a43d580c501b61fa40268ae9045e0b3419b8b9313960aec1f3890288530c1c49b82d50bb204940eb86a30d0a1a3415b8429018a02041668337045a1b94178823302ea34e2214c5d903de080c0eb836f0f9608b410383b10c9626aa183c2d5024a07e449b86bb0d460c1c412882b17660ff2183c125126e1aec0f78203060e036c42d842b0f510c1e0ff81d7060e1fac21587f0860f1764351842907fa2a8458e8177060e1f2c41f43078ca60adc11682330cea084402386410c5e2bb418344298102217442282b7140e0b3419b82f11732082c3c28232873f0b5409281f9073e24dc35d8863106210a444f842b8f960ff2214c12503f20e7c418820303de1f1406d87f703fe212c0eb8be085ab04940ff81ef03f2075c1cf86b90d6e1aec34686c70b520dd4019801701b610741c686d90dfe0b540c880dd085220c442587f717c2) (q (ReplayFast.packedGroup 6 0x1a9403e814d0ee613cc271825309161a0c13a861b07520bee3be857a84a70bcc2e083a90ef6185438c417b903e03bc46840af81c202bc0bd84f711a203a450a880082f702bc07085330ace066c0bd8c87100206f607488d082f7000c19f8533067a1dcc2b3819b00fa1ec40a6c53305d20cf419f8af9065616dc2e082fa815f14cc00182e9067a0cfc22984f1180606f423887730aca09d4204882d0d0501f60a680af00fa13c4694414d815e0384001833d067e053444182f905ee200441d80ff033632e203ec0e10db6022405780e100060cdc03e817b107603a4509880082f702bc001833d067e0536299814d190d01f606f822512d201f40bd82d717bd05ee06f82e51a122c9a057c17b18c617ec21f8b370cea02bc282417b8db6038454c80030dba34a43278533182206440708003067e0cdc198817b10b221b41b282f909c613cc3f5819f165905ee001833104a6202c220817b1009094e2998c110322137c2fd80e100060cc4187888306ce05ec1b282f9055a107c41d880110aa01342b180ff0826281c129430f89de03bc036414d8d4a14cc27b892518ce2e7c2b2814d0c2a10e46938724837b1dcc2298471076e377a070c0e1061e06f4001833d067e0cdc19885330db6177c3b9844509be15ac0ce89770e36211c68787ea8e37000c19b853301c20cfc19e81bd061e177c3b984df0e362606687882492ef160436c48479a1e20244bb883f0c7621a43ebc1250dad19ae0688dfe877b0ef44ec848f929a1fb417b87e6877b20943f5885919ca036c60440e1861e06f4001833d067e14cc3358b370cf21ab4355848f01c21dcc2fd89930751038657c882d077a03823d8ca4b0c911dce4cf85668e3717f438d476b812616aa38dc30f037a1b1c001833d067e14cc2ef89810576111417686750aca26f42488615082611643898799081d177e29985df15f2377c5258be90c93193c60d8ad101c303842b284f51021177e2998773131114162998003067a0cfc33c882d1bbe104c694440f8aca15ac0ce8504861f14cc07f8495000606f42488679166e0cf419f830f15f2116469484131835101607488e485d31a04174849085f70bec179432b8a6619f413a848e85f733ec67442758cee16ec59b41bd800614cc66d85e305da337a051c2fb16ca1f92044ca9900d901f641d8d6513b221b2001c4050a6623e44cb86e7136e041408186790d5a1aac32582ef091e081c14a83a30b820e1c56885d90aca01f42ef80891bbe20b438d8755081e0f2c423804f0006086203ec533132e1ab437386ab11f204144db82ef052a19e424785c115a215942b582070c960e8c1c385d9020627943eb807d015e30fc0ce80a30796103c38a87130e0e15ec3b587990f6214141bd837d0c92244c0de81c3065609d24cfc0ad0ac901f603e8533132e19e435686ab091e2b441d4856513271dec2098718888314cc3008441132e23e437389b70d5a1aac082810305de0a54105884715a215941e5840f105a214c012803e88831804299833f13261244340867908b611641798b370416211c4cf8441015e38741e58233081e00943278852933f211c21f8bb71836103c1e54993867a0cfc300853301fe0bb44c08989902230424c0c53318f202be29980ae92ff037c07883f492f3261448042d5822a0b5408b497381fe15e408a8117014a1cfc60d833d0dc525b61668b93066e09fc4d589cb0a82193c4a0c7130f41240606f8d988fbf0b6c4a043c581fe03f41e288ab009a17f415982bb157219cc1e443c5915601342fe82250426327401b82871ada1f440eb82b3022e03f43ef86e903c200943c088eb078a19c42e285850b551f7e4558225006e084c1598467050e163c02685fd03ae076c47585c50ce20f2c1ba85b28c8703fc07e854508ce1df43ef4631929e2422147cc591b8909465ce8d7f05de03e448041c58c62190c1f8857b10a61d6c4b681c50416094414782ee92e30e0c5488cee92db244c2c481db059e29e24b2c7a3045d255623b8375012616c24a9c1e115c9251606d80e7130a1eca49bc1250dae25ac24180529257024c14945f38be62ee4495822d03b62c6c3b8492b8c562c6c6a48425112d1f460238e108a6317f45dc862b041e082c49587a30e2e065c3e885671a8e14c4429492b88ae2d1c58d84250e490956119822f05660aec105825492471a5c16d87d291771444621435186a237123c4c60912e90f7e1ef88d3110a0bdc06f896901e21eca1efcd3d1006221417b83df11d607e43c489d9104221bc45d888502ce23c437f88c7942a088a45dc8850f12208417b88eb118e22ec47848c7898623aa1efc3df0c8b18dc47843df87be081436943df918e0dec455838106ea34f440188850c8a23c437f87890bde208450a84f1033624340c98b1b11ba046c2b38437036e0eb401e840b07bd191644282f70f1220840b3886f0c8a2daa463c923104211dc26f84fd09e2231a491c7891109231e47882051bc91e2617b89691b890f8622b885287ab0f8c20b83e0807f0aec01f823287a716c42d5803707aa0f4c2c14785809a0956233811680db095403684c311a101b6036863f1095186647288788aaf07e4014452787e60c5a261c1250da510c65e28232851b027c427401b8afa106400d4277840e0e8c1d84255919a01b431d884a82f70bdc16b836306ca) (ReplayFast.packedGroup 6 0x1e41a3883f0d520d242568c1302fd01e64fc885500f21a3c35f86bd15960e2c09184ad0287144c24241238d46043651e897280f327e442a884100f21a7423084a51c6e27cc378861f0aa62b2c1c5896f17fe137c074897f123618942cb8c3880f327e442a8841024601e40a184df0a2e043434484650de2252400f8226821b210409180790352198c498861f0c46050c28b8403095a03c406886990dd6109c04e80e901be04340c78de3028d06a6420812300f2050c26f884d13f22154379852b01d21fa407f8c450d99050e256817f1696198c34386890c5209844594079895a01e42a58142811f06a43f1836280f312b44208acb0716144c224817f0846023c07780f100f1048e4fc8855108225cc51f883f05ae007c091855989ae061c2ac49f9935a21024f9c69d08c21a644f5c0f101a1133604b83491c6e1334379417f926215f42c1855102fd211e20d884693cb194c25a49dd8dfe219a460c4ad1181270e60e8dde80a301446c149bf81fa05c429b8178935f147436a499f8bde178c031885092ef07a44bb499381c61fa2462c187118925ee403881d85a603bc42545f5832e2a9201ac46b10aa00d42e0c63710a111ae23585bf9a1e20fa235c0e90fd200d4428846f076a0b345c9846b109a11844df88570d5e2e644da89ab04fe230c07c84a3052a0dfc1bc864f08bd0a5614a85f50c2a2bf41e583c30092170455c446b81fe26d44e1403581d21fa401a846b107e0b342df8857066e272c426898901de03c406f88070f56284c16c88411442208a2dfc9bf01de11ac41f88550d5200d407487e9100e0c8c51e8989109a167c07f8a3f022e013441189bd132626ba235c03512e60e6e42080e90fd20b5c5108823142627dc4c48d6e806b03a43f488bf08d6215c4cf88550d4a2074231839b076a16fc01a8653163a26ac295883f12f632d449c88070ffe128c0cd84f70e1d16fe20d85bf1099274e0a087aa938f17ec02683fb02320f2c0b48443160916fe07f89b5107e05043d585bf13ee208a4cfc81d0d0a1b5a41cc9390ffd207640e87d710a9207607487e906ea0e6c231846b10ae2074352899f107e368c34c80930b2e20e458f897a933f03a43f482cd066e2e644da89ab04fe272c07a852b109a126c250841f133e128a40ec2cb0d22207441f83371396213435782f117321b8c37280f5083e0a5429584dd094204a41d18b9b13760f1c0e1804308cd11ae231839b06ea03a43f486bf0902271c235869901a3034416c87aa88d7118c07487e9076a024c2cb80390f56303c235884d0a56273e07f8c36938f113434e85e9109a03fc1d28c27042a085c2bc8493022e26ec22d80430f99270e42b89bf8d6a1b5437d8840805714ac015499f874632824c9c6fd10811da6289850715951cee4d7884c88db1ccc0be422792fa20fa10dc2f70dfa086c079883f085e0c8c5f38806820b1cc415d82270bda05f408282f285a70b4c3f4863710a2036c495884113b6038c4cf883e85a718b4009873b10460b4c352863d0e261e8438c8637137e320458e833d067e1cac23687f30a811cee16986a50c7a1c4c3d0857b0efa1c6431b83fb10a211b439d86e313522bac395473b909a0894329866d0756173c306884488db000c63480ff0af20b521e9c2cf0e560822169c2d3044a215c31e83f10ed2210431b88510e7620fc1a386c107a631a4111899287a720fc3608841068e007c16b846f100e0c9c075813d010a2acc3d5892b0dfa06bc26f859711be0f4c226846c8e7717f4389873b07e21d6c16686a91726059c4ff88970e4a1fcc02387d105aa158c07c82ed15dd0b4e42088230c6e0bdc16989d9107e059c40380dd12d2270607587aa937f21444dec2d3005126a637086e3067e15024d3c60116bd268e01780cd0f55267e0b38806932f0234032484788c21294423440d882210341e54161895a128c3088160932b1bfc3914993909a1bf446f498989462ffa4bbc1fb0f551be637c872292e703bc403492b83de2652492c40b088122b62cb8788908f0eb42cc871b125d1ec604a8df6893f179c24f471b8316156a36ec2cd107d1b4606f80f10f5518ce5e48a4b0b8e040c25c461b89461dd22efc0950c5116e61ed84dc8b6f0ebc1d8458b968e2d0429cc7191869141637f86d10a32142400b44cd899a1562279c6e30d5e3132151c4a308c21a741514491882210341e1445988ca0dc20bfc44b013902fe34e854d0afa02fc376817f0cc60272220c47f043a1fea20fc2070bb2192c2dc841b12550ede1db87e5083e207c00180ff136a202c352880905ae18dc31e881b1442045c4b98805008e013422c853907f637646ef441f876e1f9407f89b51012000c35d880b0dfe1b5426f8a2f0abd0ede40583b700060be40d986ff01b60dac156843901ce03a43de881505b2261462c845305ca201c40d8b4703ae278c319841e8873036c4028ce501ce1ef21dbc3b7103d107e07380db12a21ef40dd8c59103631241c188ac876f202c17c8637103631640738d8c8657082c2c58e0305dd0c3e37f880a815f116c081849080fb1dcc4088566800714cc03e8aad015e038460180030113207c071880080fb02bc07086db02f6022403e80ff000637ca044c08904eb03a440a408981de0222129c0eb03de1fba0a6cc7f101501f66f887f6800714cc643800305d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb420d84690282166438d8496806701c40198441075a106c42087ab0fa60e3c02d86930d2e0f8c4b187fb0c16113c5e7823f00bd00ce22083ad08362104332810900c20bf43d5803307aa0f8c02a844e82af0eb4423882f00b2274a087c1570bc6043a0abc5e30ca61b6c0388a990d760c0406a86c7090e0ed4003884106620cfc19e818510a2060c2e183a3074e055c3bd87810dae14ac3b186e909be0cb4222819d0ad1060e33e85850dae137c2d489b106ea11c44254157991e126418b83191272060c1dc815681ab01c424383b501aa18242058851030b25841d3877d0c5618e444d8bb50d5a2c72087c653154219ec60582f113221b9a06ac6db00e22a643638487076a001c411810f030a0fec06a827f136a074629580f50cc1035636d83fd083601c454c8841107e03541ac83f30686027c41f86c7000e0ca44ec8767122e00bc35887ab0fc205a44df81cd1326333a0c2c7cb06521d943be83a7093d043e41186db00e22a641988337107e1aec06a82d70632231418240d580e22a6435d83ad05ae0c5c18c88c501aa030e31181d080e3210437f86fd10aa215c03880c307fa170206cc0f50b31035620d8497191e1a4c34783b105420c5a061c5d90ca6030c1098dda8187208c30485c080e3210437e88570186194c2f180d501b201c41d185850b85035606188410dfe215437e8857021e035424c80f51bb203d4342868b0bc6194c420882319020cc419b883f12520c6410381831272055e3d28240821f1a1434583a3093e208c6408331066e20fc4b0831910a23264067897680e3030c42086ff10aa1bf442b80d90746258442889b100e1042e24f882281b3030c42086ff10aa0354497807081ab210437e88570dfe21543528b1e8187210437f88550dfa001c20d83ad103a201c191883f05ae030c3fd860b0c0e2f3c3108403063a061406c80d50b31030e1d6841b10821bfc42a868d0d26125c2b7877500e30b4c4254035894e153446f8427085d001e01a884b000e01a6169885480af065c19f89be800f00d414e884b00d213c427084ed00ae001c42086fb10ae1b5c68786a3107e0b3419b878d136901a602b80351096043c14e800710821bec42b8adf02ae16fa02bc069006a212c087829d000e210437d885709be2b7c0ab883f00e2201c288805680e3066c48688f718aa064c3c1844500cf18ac596405785ae1b3c26f859f10821bec42b8003109a04442928acb04c6019c046855b00ae01c42f0882305ee03746dd407188360254688405790820b5c1318067011a143c37d88570c96194c20d8095127618a43ef845104ca042c23888a70f5633b41ae805700e2182c33083d70185055e16683370d5e2cbc5c98b99061a0c2c4d5827f098e18740e18ad1121a15b40cf84d880d300d4425810f053a001c42086fb10ae000c4288223024a201c6a186d709be1444565859500d220fc16683370d5e0c2c4d58245170901a62ca812510820a74001884d10960b5c510882300d2106c3ef8313125634d2034c653078212d2003c035021e0a744258431100e13c40cd8841135a1b4c58788570d461adc35c883f15960b3419b84070dca09bc177830b0dc60ce40ab861d0386001c0348aec88631b64288852505822b2a1cdc6910da90a7642086ff07ce1b6436985090d6e2b2a119c841024f1bfc26141238bd62ee42f082270c9603fc5568d030a560cc436f86f310ad043e01a884b0fd2036c03c892b10a2038c07388070f5604360dd810d1096210406d8079164e24ac42885f705f2075c05f81b30dfe0d941b582ad053a0cc4259823313c600f409380f503120bc404e810f0cfe112c1d68430821b255c2788383163611cc22b8913113502fe06d80791256214459381d7108a18046768a1880f3210417c82e501ce034201ac079108a02fc0868855006a137c291880702460ba60cd870e806b01e4422810d10aa2c5c01a410d80f2211405f843f01d21fa46418972817f01e4422884105d2108c42a80bf09be1b3452a86a30d52215c41f83470892048a05fc84100f22114174842310aa03a43f484b90736215c37e8449021a213425180be8893210437e869b11be1cea1cdc079108a17ec17488410846215407487e90c261a9452a86370c7a2144224883f05ae03bc5108807104613ac1cd804d0e320dd43ce89c7079603fc33689a889731a8c35e86c30d9a215c41f863d089309fc25f896c88471bfc28a86b70da90ba63b4803484c3084c681852b04c10a2e5ac826185d20bca128c19b1752089e2fb82130bc22bd467983a70ef609443848b9d052e076c17981330c8506a64f580e90fd2066c23080f101be0b943d5892b164e246c0eb81bb10a217ac1098587045a12d414581479752136a03cc07910ae051c25684a5000621320a3c0e900f2051c0c7c8570006213407887e901de201c0cd8c5511ee20bc329818f1046376425a8ba901f212e20c7c84119ca055606f87aa828f21040a389dd10a9051e4cf89eb01d21fa403c88570d4a18dc316863d10a2018c45e8a5515422c74411833d067e12fc10987d10e4901e603c812381d21fa203cc079024620fa03cc84100f21bec42a86fd01de007c403812909ee066c0aa4123908201e437d88550dfa28fc4b9410d90820cc41a386dd139501e642089f910aa01e41a3883f0d5204344fc88551082) (ReplayFast.packedGroup 6 0x14dc397858d15da2ed440c402d840216c4016828285a70eac55c877b0096103438c42a78a6e0cfc098817102d205e214fc3b10a9e0a4a14ec53714721ba20a1c4ad138a0e2c0a142638a16098a14dc4a5105d0a66350800683db07b400342958032003c00b836e84cb11fc1b9426384c614646b0426394521474562426183661bf41b4425f8a6a3232128c0ad0f1d092631c862b0bfa10fc02683cb0b4a2ba43378cd505763044373816b10e9091e2718cd0848310fc38c87250ef60eac4dd83c90046029431b898f021d08fe0098941169108ce1668337137108362c7820d18a5086e5208006842b0e946588c2701fe085410b88b8836318f439241a9809a17c455189050795063e38788a0831b1c540dd871683070be40d986ff06c901961ec806482ff25a448041239036048c0aec637103d055e31f80068247206c09189ad1041048e09186ff076e205c19b82cd161626ac32582ef040e175440782f70db205740ab40bf88c202fa0aec4df0abe15d41bd8c2d1185055e37f836b0586055631d80068247089409184390fc9048e1db8817066e1abc1668aa100ae26d4177827f135603e4103864b0c9e1754407829506f60dfc1bc845e82331df444d410f8eee0e22086c049079202b408c410b894624ba07bc7f709461fe206ac0d50ad903662978bf281ab12fc2b540d189c211c2060c47108ae115442940bf8946230a046c31f0d5e315c12380f680f3049428e86d680df1abc037407183d222b202dc80300ab000c3fc403580062322019c6bb024a21a200ac6af0611001e01a8033000e14741af8840800f0054422808d022200d436380330296001c420832f0eca1df403884bb0862015437d884d10ae10fc02d885100f20bdc411860d1bba0eaa046c993006501e60198c5901ba270202dc0711096016c019407181de00ca01ac03510a901a636182dd1bdd00d640e8033900e0054422803310960b4c42a80bf0fd20a7427882e88067201c0198855006a208c07487e9002a2114420806908d6284c2114069802a211426f82e90a2900d601a8840806721040198823006b0bdc4b486d08067005442280e90fd2284c0268601022e03d407f884d08c2128c3ff852b0a9a215c35286e50dc20bb43378230802b0054426803300d2212c07487e9142a25ca019c079006601c442b4033908201a442584ad0dfa05fc0198855006a20fc1a383e5103a097c3dd8689116501e60198855006a20fc034884b002a213400388410ed20b5c07487e901fe01c442b86fd068e086c210869b04c2208a038c015109a2104034884b0066215401a883f05ae03a43f480ff0c6e21440318a211bb2208a034c03300d1017e2968aa680ab01544204033802a2134420803319ca1b4402ac84b053a000c42b8d170e0100ce02a8015109a0ed4411805f0fd201c4019885080e303fc12485790752045408b877b014a01045ce886a80bf03a403c80db01c6039c425892b100e1eac086885080ab0054426884100aa208c02f87e901d20be4071884b100e28bc26f84f10e021bfc0c684b30851017e07f85790926045408b868108b60294020805d8f460bca02ac015109a21041128ce50da2212c229805511fe1fa2019c233000627e442b40159082005425384a5109600cc02d885100ba288407580d080bb005425384a5109600cc169885508620ed4243800702960cbc3b2877d074e016c42888410df6215c411849f0b9d016e169800702960cbc3b38b1b1a9218ac3894033802a12ac3f484a51096129c24383b5100e13c40cd803310ae088c02b811502360c0c4ab85670ada03d401184510d0214ac054865b044e10b419e884e80670054252884b05a627e442a4015802a212c0198068806b001c191897a806700544258033006a1b4c36c84df0f061e1c02d8aa0806b00d4411805d10820eb420d82f712460b945938469123500d62438033002a212c01a880700ba1fa402f83b502460a740cd8303022a114406c405f90a2088c119405d80e220fc42080db00f22c9c17c803300ba0dac1b1888b036210bc15382ab10ae1f2c20d83ad011a0ec202ec071107e036c03c8b271256214411282cd00be0054019829913d2106c1d6808d05360ec4325829f09e6027402e878701820e82046c68d0da501c60198b0e80bf00cc369805b8d761e1c19b883e806b00cc218401581de27ac4038033000e005441f832310aa03a443389f9031d0056403801508c21a1435d86c50d861b0442a8acb10ae27f43b480e91236303c02d83a302150056019884101e203a400a801f122a063c0da844b0b061da46618154802b03c402f8155108200cc01a885708c203a449c8599002a2524213849907e60e8c079810a80bf118442080e9127216643f488070066121c1da81a905ee208c128885111e6057404b808d0fb60d143864033800e210401988570d3a1bec42a82d31096017c4038323107e0f9436082d713e6074c440405f908200cc42b86fb103a215202dc2d31096210417b81a880671b6c03880d50066208c02d87e9031e212c6ee85cf10a217cc10385310b3603d4619405b80f2036c411892b10a2346420d83ad03921a4c23f89a30b31015606d8b2700f100ce019883f18ee00cc41f86af01aa106c18489b50d260362019c0d50db601c454c86bb021e11040ab80550f5600cc0fd85d280ab)) (q (ReplayFast.packedGroup 6 0x8e15d8af30996185c489802303fe069e4a8887902ab0e442d841518bd630ea096c7f50ad500b62f58213005a04b4080800703fe00b408084b50b1e16142f58c3b042624a40b985c90bc202440888155020612340a8822d16ce09320a8c289057619cc2b2856b02a220420aac5eb044a055414482bb0dd21e041d383b511d905565f68675074e11143c0872100a103de17c80db01ce26140d3402d820212d433b809102aa00b444181250dae137c61881ef14fe0dd4074847710f100b608085eb18760cc425a858501220be406d8c59005a039c414402d81ee0be462c80db005a19d41008d3a805b0ab415b800703fe00b40d3c36d0b6105563638a97147a10140a641018bc2040447484b50cfa02440748a31119904062f58c3b06621784048810111d61f2c43f886900660be416b80db13b20c5c0e5802f0f7104062f58c3b06621784048887f01ef1ad437d870105f20d941b1888b034e1f8c26640918122084c2f58cf3096a24a42e487d10b1e03fc07e80f705661514233877d00820e9c11780250ce60f2a07bcd6d16ce2f5a048c7ed042617ac02d88010bc21ff425a86770b920e8c04881010fee05543f883a50ff203dc1518bf7126a200a0aac58507220da2080c5eb0cfe27a410982f302e616342c7867d02aa04043f8415588e60e942f589e904260bcc0b984e709f21c6438387310e9205f400084750776277c11881e305120ad439241018cfe0bcc1da83c109ce13e438c877b074e040c42980c3912e2d9a048c05b100212d433e85e10ffa030c3fc88b10fe202442c28391110e363a061c05b100217ac25a82130cfa17840618091020213dc6f841018cee16143fe86cd0202001c096c27304e208b2080c1ff090216c2061c5eb0426016c40085c9074612d433f82f301ea19f45fb852b190e200c34e893d012328c43fb405b80b626b4329880280b7016c4d6880280b7084c02785eb1876172425a86770b1a016c198868b01861f2c3f58893062e030c1c486d709a6275c100825d0cea0adc003405b8712101c4d688030dc20cf45da85ff15d9013e0618389025a0244027841d135a200c02d81550b0a1a540498a21020105562d887df03de080c3f7404f809e0244061838913ae16544d6805b0fbe0554230869905b21fbc101852082ab013c04889d7135a200c0aa87eb066e1abc06185950712016c3ef8aa103a61a5c16c87ef065a12ec45b41d3809e04b404889d7135a200c0aa87eb0d5e0cdc1c48aa10a52030c2ca805b0fbe1a6451082530b9e210c69a4155818602442ca8389135a016c3ef893b08a2233c2308d35123e1fda096c0c30dad013e061804f0dad04064f287e6809f030c1c4850d099e013c3f581010df604b440187fd0d5e0cdc02d8aa1012610cc26082d90fde0cb425d88c2809f134c267840301860b5c268893b003e0c741a181d31006099c08082d706b22c2402787fc81231ff40aa81010df6200c027c091009d05563fe87eb020204b637d840d1005040636980c38d0a0552053c6fd025902461da80910fda1b6c1c480a700b61f9c20d840b02aa10343f587ed0db6040416b80c282030eb420d86db06620d0c0808693012a19a41c3820705ea0bbc07a89ed136d04061d6841b0292182c103864b1a15030e1d6841b06320c5c49c88c50cb61a4c30586230c0d029e11287ed0db617bc1c4805b08360eb40aa840d0fd60a6c3fb80a705ae0c6418b8939118a0a8432d869301860ec2053c33107e6027c6a48d3f07f6348c29b817102d21b9437389b702f219dc33c86ab06560404677885281230e240708184809f17bc1c487f1087e013c68c86530b0e036433a88fb0c5618ec31c87190ebe0af405580910ad9013e1c487f1087e17bc070859f009e08941fd8611014e14dc0b4856a814f029c3158309887e0b4c1d040a787d20fbc06c83d50c9628e42ff83a3040e0e1a027c389087e17bc07086c706120cfc19e804f0a5e1594048c4df1a1d013e21f80a70c9e1b7c02780910c91013e1bc837b06fe1c64389877b0e3a1e641d5840f009e0f22053c67511361df438f83ab07860f241bf80a7009d0c261c48d3f087e17bc070830902330f0c08c83aa86131f9c1bd83090fed10361c480e10d5e0cdc20685ef08461fc4550827f0dc634fc327842116662cbc1f6837915da0b4e1698a3888470e2436d805b094a20bc3e5842186121f9a206c3370d5e0e2436d805b0fee17bc550827f165e2ccc3718d3f0a56193c568840d08422b4c32d44218fee1fc425d837b15f6125a206c3370d5e1b8c3258aa10db6016c3498451081a1abc1f1860b08161f9a206cc970fe10c266728d8e82ab04943fe815506121f9c348848f18090c2620683090fe110361c486b500b61ad440186bb0fd61a8c34683e3866e1f2c1d683d997321b8c10387b48613049435a88030d761fac351868d07b21f2c18443d9876a089430843d5887e1ac457687250e8a304462881a087432ae43748bf90e2904b609680f2871f145436c438b859a1a0a1c4c3890db20e2428c8ac90da50e2637f87ec86d318fc1a2c5b1067307fc003432d84060ff44fa4329895a23ca189c985000d014e0298006860b379c172425f8a2a1b5a100c5e70ca610fc222843d01b2080466f86e70dc2084433b86790d5620b42e1871904be2f52100c5e70ca610fc222843d0a66) (ReplayFast.packedGroup 6 0x9b40a042bf980a001a065c0cb000d0af65e38006856b252c00342af9612001a155c987000d0a8e1368af2851310d4003428392b6001a039c073000d09e613c800685030afc003425d84ba001a12dc25b000d01d603a800684b30964003427d8586001a13dc26d059109a6136826884eb0a04003407780ee001a139c27d000d09c6141800683cb079400341eb83d6001a0fec1fd000d07c60f8800684cf0b1400342618dfe26ba12bc04d148e283c129c3ab04a107fe3cd830283c71aec18b41d9808e2df20e9c21319e60bcc16781e315621c22099c2130bd633cc00081d303b208bc099892d0082190c68182f3173a078a0ecc21319e607740ec87090ef607fc52682f50b8e03fc1d341ff83b2084c67981dd0e120a5c0f182f301fa119c15a808083c70a5c3b6877b0cfe0b342e383a7155a1b7c0bb834083a7084c0268287120635b455d81dd1a060ad4157891310ee15120e5c0ff1c16295c16782d107521dec52380410e1107064c68006837b0aac1d941a78ef21e820abc59d1221039612b8006818709ec0034059883604241d680610816249402c88128157194c00040a58d562e2a03ec2cd0002084c2f589ff13d20cc419a815100b604440618155014a02ac03e80e501c612bc40f407d8222000432586b50df61bcc295898300f9039602d815501c609d2055c0c302aa05440a686b5101617ac10989ff059a27a419a805b0222029419882f30002192c0ab852b0dee1a7443d8489015603946a3887882af05540a885eb042627fc16689e9066a016c08880a5000201f42b581a709c21934568415580b604441098151059a27a419a82f3173227fc0ab80c300b605440aa86b50c6a069e4ac805a82ab28fc0de40c380b6030c10981548187084c5cc80c310420b344f4805b0222054419a82f313fe055e2788a2f163611cc69087350e661ac43cf85470ee5030e071805a8157193410982cd13d20cd417989ff0156292c0618632815719342dd848d0d0615ac3598ad080b7055c2f5821302a20b344f4833513fe00040d387ed014a02ac02d8800815737c425787f6814b204405280ab0461069e0a88213059a0bcc07f89e9066a2e644ff80010bd61f4435887a10cda19bc670812c82af054416689e9066a084c17989ff000217ac0d381570fd9069e2f58151147e0b344f4833504260bcc4ff8001034e055c40041a7834e054416689e90662000432586fb0de614ac02d819b0ace137c38041a78bd6054416689e9066a084c1798b9913fe0004401815783362ea40cd82130c9a1f4447b86430e4a10fc06a4151859a27a4198821305e62e64000864b004605440d3815711e205ce37f890882af0b341798b9902ae1bcc2a689ad02e5069e19887ed1342220c07f81570d6a237c43d41739b9620020a8c023059a27a41988213173205444d0818311e1054601182131732055c0a8893f1105054616689e90662000432582131732008c0ab86f30a9a0bcc07a81510a5617ac0d9817311b6358c17c88a904c212cc1568c0082e7084c5cc8023127e055e4a786fd110505460ab887911061ad437c4023859a084c17980010bd61aa40118151022205540b988710c6e18b431f863d0cde1c6438a822d16ce1cc43a781e3000a07040be85c709161a0a0b9c08b02af1bf4074806c82ab2e6407488d282a3008c16689e9066a084c1798b9913fe00042f581511006234c0aa882110e218b43e8863d194d055607f88dd0426145c31b88eb039e0f146b688aa82a3084c16682f313d20cd419889ff0c96084c326863f000e05443f687f70dfa041437988710c7a153444b87f916ce040c42981bb1b1d054631f800701ea03fc3e88151020a21c40d8415190f221ec23084a30d3a153424d4023859a27a419a833104260bcc5cc89ff0002192c0b380230c7a18fc0038151020a002e005880a82a3000432682130bd6200c3e88013194d041637e86f30a9a154421a88e300f71f9407f8816804701ec08281b30dfa008c0ab410582ce022e071880a80f7059c1098b9901c62082000c0010a5601ec2f08091096a19dc37088eb110a00b617c8c591a750006048802d000212a45fb407b812200b400084a90a9a2fda028c331175621b2011c2f90195000601680010bc217ac1098023046205cc159822f0122044425a89290cfe163c08181050e1200944a8815112b1008e01680910222084c2f580230b9201ec33a83bf00a21e4c6c04023807a1784000808b005a02440b9802302a2220c43f8873024a12cc36986d704be137c2bb8a6b10f10546048802d03660ab40aa815082e7236c46b812710f502a637f86d28047084c2f58c068003008c0008151042617ac2e48091022200b405482ad0366055619882f906c102a603d86750c7a0efc223879300a101ee15d807a800302442f58213022205444948173096a163c33f85e1045e08c415b82bb11460acc2a287350e9602a40be800103c502a62f582130b9208c41598151125205cc15d8545055a08bc0eb8023096a163c33b8585066217840168091180e040c24689130dc200944a881a70152055445541a791d6055617c82608153055447240238bd6084c0a885c9125205cc25a858f0cee16142f0802d10f621fc6038103091a21cc3708023045e08c40eb82bb0996185c4898025034d008e43980230cea2d9c31e80a90f21))) (q (q (ReplayFast.packedGroup 6 0x202c0dc880b100a02ac41086c1068e0b24093405f80f620840498007102a021407088e100bd038616c8126810b202c515880503d2001c40a8063101e03a43f2804d0c0201ec41080e1076e0fec08d89f7102e05a407a84a30e7e24f41d1825080f703840f48007102a202c091880900f60c8404286bf0d7a22fc0e94085901607a40708123101201ec1908007102a037c19c809301c203c42d887bd08f6055a03dc1e9000e205440580e10246018c40486a901261b3404284df0826186c20283af00f60b34316836905e614041cb8207097a199c56241238dfa0544360860f024507a611a81e9101e18fc0038815101609b4300843101be03c417c87bd0fca29fc0268375144d09b631f880b000e205440282f7086108e653f825905ba368c293826704e508d631f833883d318fc00388150722074e19c8a7f024d056e103821301c2024c1fe829282af0b644574127800e240440a40f788c6111a056c42d046a055a053c6e90f4d021600388150d1a1afc35e88bf158a16c410183ea807711844af40078076207c01080a71016001c40483b713562e6440b841f01ed001e093803b014e202c40f800702b618dc40d833906fe06e44ed8085100a0edc3f283fb102e173c407804d141e290c0b4873f057602b457485630796009412640a79042202c0e9880903d208e42fe880505ee029a11cc1d3101203de01d881f0c7a049c00386370c5a206c0498339137a174c2d880f7100a203c1ba87e5172627fc0268b430e4a07ee22183ca83d300ec40f863d024e001c31b862d1036024c19c89bd0ba616c407b876b100a203c1ba87e5172617644ff804d1686322c65241d3824e001c226803b103e0b5c1f280e5024602141578020810b00ec40f800705c6021431b881b01262e32091c3470d821bf449886f1024629920adc5ef0bfa206c0dc880482a30d1c37e826c824f00ec31f881e80c3102c03089250212204a091c55105110386226841b1042017e1db881680b7017c429403b80762c3c405830f00b6038401d80070df620841db88170836048c3f285f315d614c2091c2f91131038640d80b300b608940038821076e205c2e7880f00761aec405812714760fec3008b1b054e1c3c06582bb05a6193c5f640cb9572222440840b3935a202a02dc03b000e016c405406588361aec01481fb03d21ef416f84690865016e40286bb06020b5c0ad82f719ca0af4673866b01a6033c1a382c510421ec41db841b102d00ee404880b0076016c1f38d7480b702a401dc9ad10421abc0038337059a0edc40b841b003e17f456d82ef05e209fc58c8d3f1356029410380f50a56192c01d881b0612203c32d869307c500ee2fe8225102e208400385cf0b9a203c1d1829d07da0ddc38a401f876e205c20d86af100a048c049839e800f202c003801f05ee038200fc03b103e18fc31b881b18b20abc16d87bd005e00c454282e4800f00ec40f863f000e1f9400f803b103e18dc40d82af12861a5407b40078076207c31f805b100a00ec40f8821000e044400f84ef04fa07c43ac8a2f08e6205c228869d04e609c40f983b90f7a08e411d80cd079e02cc032849c80b700ec40f801f00fa04cc404837f004318dc40d401f9042001c01d881f09de0bdc17c88050fca016c00081331012192c3608347003e0f94094825d0fe6193432a80210d3a296c37b8ac50a56101c2b386a7032e1c92010c0010bd61f943e3807b02a1001e01d881f0dfa178c06582f705f220143f28023000204cc404864b068e008400387c702a3074c68140cb8196029c40240cb81961f9437e81510266202421a800881971bf401d881f036618fc065423d8db62a62070c0ab100900ee01d84c301c2202437d8c771041038601d80e1100a130c37d80ab104103860dc803b89021bfc37d88210ca6040440d84810df620842ee86ff156e081c40280e1030a0ed41bd8b01087e00ec0eb863b079609f411e4481890220140918b0f10111206055893f104108a66f580008423194c55b820101b208443df82bb045218ac31c87c310ee1c9223ac1750a8d089e2fb82270426254a07dc0fb022911c61a8886e88d712042d7425b8b3a096c3144457859a04c45c8442b8f5207161fa840106da0ffc1da80e901c61f1429487bd08d61f0423887b909120714414842b1642199407183f507fe03a4294880d030a1c0469d442b89e204444ab83830f0611cc22b86d71a1e081456387d9085507162788085064611d4593899d17721e0c00985a117760712244c5f70bba1994590447587ea10041ff8323101a276c563447186da0dcc1a2446b81d21f140718b110f79113e19c81f1106d11261c18a18888f1a3c07883e908b110f621e8800888303a46c7443d91b6327445444398a262b720d4c69301a62b3c1b8400b82ce002a082c37b0351001e082800681ef03dc0034435928e001a1a8c351000d10c64bc8006885f2514003442d953e001a214ca45000d108e49b8006816b02d4003440f93e2001a1c9c393000d0fa6473800687ab235400343c58b96001a1e1ca8b000d0f0632c800680130024003426d84da1eea1dfcde9000d055e0ab800683eb07d400343bb9a1a001a05dc0bb000d0e86364800686ff1b2c00343419a56001a19ac9e7000d07ce0f980068657328c00342c9951e001a162c26d19d50b0e4d280068283) (ReplayFast.packedGroup 6 0xb1635286e282e30cfc0b842358d8608d2158c2dd07d102f6049832c816b02f405a429188b22182147c6b719550046284801081ef0b5c07b4109883604220d5c0b703550a2e04980630b6d09b607f828a84c7121c1d7426185222b3212bc54b0045095637d8c770045004637f801084a3193432a8ad083ff0f6c0ff416f82de257211ac25d0bbd08ae115811a84371534011405989620162071c0e3000d081617e80e701b625a43dc41ff84b20c720fdc59703de25d20f4c2a10c51078e00188da83a71444003415582aa001a0e5c6890d261abc1ec41af8a9220e426e41a78a2627520d1c0df01e21f020bfc27d06c104be1ca821a81c30c2c186824f025e03820b5c86911de235a0b4ca2f02b50576021884e82b7142428c892082a319d431f815082ab052c1314151887e22a209ac2cd0a821e7439b8719026a18745cd40ef907603bc011889105c61f9c0a8800702aa03ac06e815c82a3167c60b8a3f1a12209c2998825044620c406f80f104721eb2077c7e71076054434e883301de285400340ef906603bc549883082ab03bc1718c611061054641d882702a205544128a3f000e056c41881690b3e22420b4c837089e03740758c6102bb165c3d6415b904e05544128a3f01ad05563f382d707ca1b0412c8d55000e0554440883082ab31a431b822282a318fc41d412987220d02093c0e3145e13c40034123800620ca070c3f10eb502ce36c851916fe1b4a048c8a918c6236a042c27d06d501ee3db85450cbe0c6a030c4ab08360182016c517000d008e442802307be20f405988f1010a00b4401807b01c2234c27e819316f62554009863d0c5a024432a872481c30f7c41e802d100617f405988f100460384042812310de2e4c4ff807d10e218f43168ca70126018c1b4804711560dd40fd4123810a02cc478807b01be18fc07882390f6501ee05988f1046a0212011c085000e008c44282f9051d008e44283df107a200c2fe80b311e2001c07080ef1b8a234c0dd8023024622ac02689f7141e290c07e8127157e137c03d855506a1049e38b87110f021d1412b81a282470f7c41e8085076a049a011c0b311e203841ef883d004604cc23840e1816623c4042812905c6048c00380ef01c23712091c12310060f7c41e8aeb0bfa02140cd8a13142a2ea408a88ab11ba17442e780910caa190a094c0b311e202141478007147e1f3a091c02d11090386469859718c102ce059888480f301e400340b3816600b60168084816702142cf83df107a200c05988850dfe0384091800709e2066c2b388f7163604545178b97034e11d2091c0e11006021409283df107a350c091813300fa0eec4374123824622ac07083df107a200c04281278b9e072c46e412381660f7c41e88030bfa221437f8085024a01345098a27000e0dd414782e31a6a22ec36b40e181660f7c41e88030bfa221437f80850b3e234c21180ef056e001c503819b11ee0384455804d0e1e2fb451384e50c2a043a070c3df107a021421182b70bfa0e44070896b112a34d40eb89e081c31f5c04240b38986021204dca2f044502161ef883d11d617dc04d88ab01662214070837b040a048c0428803009a1b4c51386fe824718ec47540e1910a23ac46980e1100618ec04240e187be20f404d88ab0166221448486ff1426035e0778006816723c431b88ea813723ac31d88850c8a0214401809b000e02cc07788d281670f7c41e85f7040a09845dc85f3041614c40cf8047088a095406a87708137221404d886f010a200c1ef883d0bee02cc4698bb913fe2e4c5bd8b4f0b4617b40ed87268167221404d886f0c8a021440183df107a27740cd8155053623745d480ff01f6117443e409b8c8a1b1c4cc809b0166234c48480f106b231ec16480cf0f6502ce04d86c713320b5c042880307be20f42fb8bb903262dec05981e318f609740948ae30f4617cc02f86ff18e6031e28486d881670cc41ac879b11f9026e363899907be20f404288030bee276418981fd0f66037c33583bf11a60cc41f9809f177207fc282408585f210ba03dc8d307be20f4437808302ce01960d7800680bf146436b40219002236c6d4886c803f0c8c4be4007803e206c0ae800701662082003c007102a007c40d880b00f610c402f82f9100a1f9468c83b7102e008440f8065053609244074021803e008203dc01f0c76206a032c80b000e1bfc2af86d880bf202c003881505ee05fa00fc05f103e001c40a801f01361f5a00fc07b000e205406b8623003e203c1c889cd112a34d440285e303ae0adc0ad822c803f035c1228007102a202c02f881f024a2654309807b010a17ec0328809135a2c5c41084df1a522ccc3578653003e09fc16689b517322e6c10582b707da14bc063873916a62572032c5fb000e205402f881f024a01ec3098085101626544d68b171042137c69486570ca61c3c5db881702da14bc032880505a6032a06bc05f103e04942ca861300f618a432580d7010a203a06bc59500be207c09286290c96001c40a89cd112a00044024085800e205440589950bf610fc33a864105720ac436986fb104203645768ca5182205ac373407b80be207c4058007102a130c03d835d086101ee02f881f000e205409286d701ae1654214832b01be1ef202fc63f00be202c003881500f6202421882f700fa201203dc63f00be)) (q (ReplayFast.packedGroup 6 0x5e443480f101be09943dc82c904b21a144cd831502c2061c2be40bb872a0e7c32580010cea0c6c21b83bb0afe144c238409d805e059c27e8a2f072a21a446b82e30931017615d887f00120bdc41b81110c7e02ec03283670512035c466805d013a0e544348083073e01f41f483eb069e271205dc87f0c7e0aec00482f7106e02ec072864710d204e4144815906cd039643f863f0576027416a8868813b0b5c1a6834b051202740d68366817702ec16a8346817718fc43f800905ee20dc001805701560fec123863d11ae02ec434833715d6348a05dc41b05ae0c5463280bb01ca0a8434683cf053d0aee36382bb047a18fc16a886905c60b2464288c7119a0cfe07880df0f710bb631684e085ab21fc00482f7106e18f44ff8b93147e035c57588cd0c5a12d215dc00910fe0d7417b883706a20fec0a988cd0c7e035c141c0f101be1ee40e0886904c30cdc26c41798d8e137c2838513003e271426883c310d1054e43f800905ee20dc02ec02f0d4a017407f815280bb0fec11d4047808e1f5402e4171867e2cec0b8817905ea029429e820b10a508ee16a8b3b0229054e31e83fb01fa004c0fe87d105da054c52441fd8d4a1ba467b87a7135105ae3e882bb04161c120afc63d11de0cdc5c9827f02a7029411f40a184c21132017c16701410026004802f0c7e07aa017c15f13b221a2004c009005e07dc64288c7119900be0048c85005e28543dc822301be2332004c15f10d20024075863f18f9002643f800906a2057c05088cd0c7e037c078813786261ee2050c6a509fa18b431e8193002611cc596871503321cf408d81370142054a0afc16b02be18fc22781f702ce23320afc87f0012057c3548351066e2a840b583010222019431f887f106e113c13e8c8501d60d8416c821d08fe3174141823b06a6102c4cb415f82d6002451f887f106e1b1c11e863f089e09f4138815f00e612041b0416b8602002443f81fd11ae05ac1a88a3f01ae2a4c46641fd801207f44ff8b9300fa1b1c2fe823d0c7a18b420d8487022201ec3be83ab111222941d684e1119a037c23084a50fa513863f984b580261c920fec00900fa106c2438301022221fc1a8863f066e13845c989b504fe029407a852b09c607f40f587b901be11a40418573093510b646b80ff13ee2292163c331092a2fd4295842c801318fc004887f058e12d4195848110d2099c51f81ad06d512d643f836306ca0a0414485db034a28fc1a3c86905ae0b8c18c42c78012000c163886913b207f40f587b901be23341118c7c858f000c46b8111136a26ac13f80f50a560d1c0fb88cd133a13bc1634347889e07f40f5807d0f72106c06f84690cb612ec24d400990fe18fc25a8331068e0dac004826704fa0a244348481106e05941668adb1396136413f80a509c607ac64244e383ee233431e823e868f0cc443f8931068e0d0c43484e1089e02d2270c87f12620a1403284d986460b343528b99041618b431e80e0896b0d8c1b28281126107de06f82e501e20b643dc41b5836a2f920f3c1f703ce1ee21a5c2e3069613621a6c2e3069a12d226cc139063112461e4804b09222a0a095c4f102562cbc04c85ed0c8218bc38c44d38d2a2c34117c2db15b1089e41d8227009a044c0f085d1046208ac0cd80d68227013407c80fd01fe08bc0898d970f45089e07f88db08c203d4454822712bd134607882d905b61ee431b8828899f086c1dd44cd809a08e2265c31b069e0c2c0f483b089730dd4300804d07460f1a25ac0e5062d12c62f185ef11d217642fe883b03f21daa16fc9691b3904f6039807507e60b2441482df027a2452257c003030912a636986d917d61adc4244059894a0164417449f895a1a3c62f8513139112762418c88877f086c17e83be8217086c17e810a89330bf41dd4017801e0a5400c801706e60ec224bc4a308361f4a245c00116411226000883a89030d241a3809c88e30c3c18589c4831700ec0c5855c88ab0f8c36c444d8d5e0c4459c86e4883f096420f813e888f34b4413424b88c2128c17e821b04961ffa222c073000d10d629580f50cb510ce26f85730ade345c43d847308360eb46994279800e09e418a40ed81da1162218c3a5078d10be31f8334827f0964158813f06390f6626f82e907c9062e0c583d882c70f8c0b1442d8c960e7a214c69918e20c62211c095069e0efc1d8821b075d083610681e4883f1a340ea440787f6051a202c0eb01ba20320dec3bf037a0eea0b1c1d315b9052e1d183ad19ba21ea0a2c14b0289001e0b1800687db147400343eb8a36001a1f4c50b000d06960d2800680e701cc003407580ea001a076c0ed000d03ae075800682b30564003415f82be001a0d6c1ad000d0f96291800681bb0374003407780ee001a1f1c525000d04fe09f8006827304e4003413d827a001a1efc6db0b010d4e36d835287b31b6c2ad43cf8db619a2011c6f700450efe376802287771bc401143b78dde008a1cfc6f300450e562a8802286a31bf4011434f8a7e008a1a6c34d00450d2e1a7802286930d2c01143478692008a196c56100450cae1a3802286431bec011431b889a008a187c6bf00450c2e35e802285fb1a7401142e38d82008a125c4a51265032e065873e83cb19f412541138c02044a056c1e5015908e62fd8a2683db07b411c40d188aa0342169c68b1245) (ReplayFast.packedGroup 6 0x69624081a506c906b61b1836b035a12020c0c0dd01d61002098c12b00b5046631f888281f713c40cd8b111a2a045443d852b01ea36dc32d405b82ca016a064c0db0f5102b618d847f0d31016e056801b0192066c02d887903ce046448382fd08c203ec43984a51476294208cca1510f502b60f3805b015a21e207dca3b0e1d02b648383e50dad016e00485ef0036079c02d80c9015a066c2788a1b142a0c0c0c98d471a2a2a04439811510f611440db852b029603d417e84a0815b241c202831305b202b40b186d681a317bc1bd843f01a20462064c05b00eb34b43f6407384e209cc03980750772032202dc827001218ec02d801b0012079c483813101ae03ec43d82fd147611840cd870f10e6129452840fb833623dc5d488f501f61b5c2c4846f0bee137c64d870f0c26214c1c281db0b4d04c602d801b001217dc43c8181033623dc5098b1109e20c0c58d811510e621ec68a845101ea04c429581b5836e196a0c0c05b02f304440b9c2ff02130c4c202405b801218ec0b987ed03ce006c00480e910f217dc2788adf12e2016c0ed89130b4a034444d405b89e217dc04c897115be1fb448386d70bee28641ba8a1710e618ac114805b10f612ac08483ad02f2060456e81b5083221641ee8457007a25920dac0e7056210aa02dc38108a6016c4e182cf04162d54177417381161fb2047c351036a1204483835106ca023c1cf85710da9006e11a8173003503ce2f78008803708d400d835104ca03ca162c2fd099d099611a848100360d4417b81b484971c2c222411d8946144c08e408f811e0d9200dc01b02cb18ec004401b858a073441d80090bee08d41a880af04960e7c325848906360aec19683bb12621a34171830f06ce21b451482ad05120b340b289ff172a006c00481cd10760b1418d810501fe2aa4103820b04ca0e8c0a48611076a12b470588d0820b236c25384a311520414468424b8bee0cc4195848110da027c16689cb11b6082417881e1089203d412588d0815f20ec1a8852b072a086c14488db01fe23e4057833105aa0d9c16e845d032221b45d4887c85bb0d441b380e512610b560328366858b002431d8235039a050c0fb42bb86360c2c1a783b6853f0c3c1858a2882870d440d982f9028505161a882e305ae0eec34c8319072a095c2328144850b0b8c6a842838946047610d824b023a15f209bc35106560b5c072893106ce04dc05d42798b162ab2132c493092a131422d854284c3037c406400b880a002c0a98858849b007c27f8724846b07340b0421f822a11cc07a89b2840b0c8c42c41f7871220020f3c883039b18dc00441bf80de10120c3c94f0e4505e604a83ad09950586441894f0165056618d830b0845054e171806e82870dac1b28349051104e609c8278826f0e5414440b787da253c5c0406f85ba04fa02ec3ed1a9900ce19583b6801321fc00488e90066004437f86d307ce36c2019c05d016e20dc2fe800901c6035c06e80eb190a1ff446681bb05b210945758143006617b40a387630aaa04dc63e832f015621a4132806e8067017405b883707f627fc01941478f0a1d320a1c1bb03ae07ac15b822d140e2ba4107874c826f21fc00488e902570c844844101899a10fc38783770aca067c60e80ca816f21fc6728c8480670024474803310fe026e19086d280bb026c05b8d85106e01743fe819b118e233419f8ba90376051c08a82b3041e03e4126822c80bb017443f40b790fe0bdc10281f104fa0afc0fb82db03e60b8204dc101016e2334095809b0ff904ae08080b7119a21fc00488e905f2036c10288370bfa0adc0738127163611cc3dc88d708a20b6417281d7045a04ac0e68213037d04ae483812b006502de05b810110fe0be417b87fd106e066c17485fd056e2ea43ca813701f2045209bc19b0ace14ac45288f70132244c384877b026e17d447a854511ae0e9c40c855c826f18bc429410190fe13c427a84e5119a04dc17c82f70ffa20dc2fe82b70f2a066c5d48a0f15d6045450a8425114a03d407c88d716c6040401d413789e2233405bc0df03ee075c0f388370bfa0adc07487fd03362ea411681d90ba2045202ec0e705f2036c09b400980121ff407380db0f7221fc17c863f0625002643f800905ee20dc2fe887f00120bdc41b805d06620d641aa83570286056435282c50dca192c295863f02a62a841fd88cd01ae098443483f3068602dc2bf85070a2608d44e240b7906e10dc22580b7114a184402683c907460e1c150821f0185056643f800900ba0cc41958869059a272c46b8481013e050c17b8837172627fc178820901ea092c46681670e7e2ea20a1c05d066221fc00482f7106e050c195848110d2027c166807d172627fc4e582f1157218f417688d701ea2224466803b1149050e43f800900ba0cc417b883700ae0b1469f863d12150276392885301f230ca02ec63f00ba0aec43f800905ee20dc04e84f7118e28fc1748c17119a21a4452852b05ae02ec00180ab0aba235a05dc2e3073e0c5c1dd82a50635027643f805d0576002404e835b126202ec466802f02ce039443440bb850a21fc00482f7106e02ec072886900fa0c6c19683b7073e1a3c187830b0436050c21640e585ae0d3205dc87f00120bdc1418836813b21fc02e82bb00120bdc41b8367055a0a04144809d119a02ec05583fb04c2)))) (q (q (q (ReplayFast.packedGroup 6 0x39c6178d6880eb004400d80090bde01742788b1b1772026456f800301860a9c1fd87cc80bb038402e8075104d017600d80110006017400480a30d5e0cdc55080e3010a1032051c0e101c61f9c17b80a281c30384008801b165e1abc0e6816500060b345cc89ab04fe0cdc4da820b0c9e14bc0b78baf061a093c19787570ec1038602e801b002203841ef8b0f10b1038602e80e30141030e2f780b303b61c9c39840b384160b3c0be40a18022006c00480031a32022e027808588361fe202ec1cd11060174400407782720a22037cdf900da21e40f5825900de232c4ec807706ba030a00ac2f70579004600a80110192021400a801101c221e2008c0850142004404540a1802202cc3f68225010a05940bc4011839a004404280e100bb05940f2401183ee021403280a100221bfc02e4011803602cc00483fb015617dc5dc81830022021400d80b307f602ac07a8104822701dc09e4105906a08ea07ac165001203d407e80ff020a236c2cc868f08d203ac08941838c5618e41bd804d1546290c1e586730886158c11489130a750286004801b016617dc0fb8bb9010a00540b2813b09be0fb456f886d136a2e6419b82cd172626ac10580a082d31abc5cc87510386056e13f8135098e2eba0a7c969080902ce0598827001218dc00d808502ca038c3f680091106056c42c8337173226ac6d48b0b029e081c325887b0baa285c439415b8d7606fa0a7c01b010a0cdc13f80a5097e104c28140b3839a02ca09ac8ef172626d413f89ab01f204d2059c085016603861f6835e816702140b28235107502160428015016601b437f80c99b922342042c1cd010a07dc00480e10192006c04281f70012038427484fb0c562dec1fd81930e490046454814f0dfe004428c82c1111d053e1af88a881c3073404280b302ca00240a78a1702d2038437f801106be0b0428c8a2f02b62c8414a84a705ee0b4c15f4169915220ac37f80b4829f02cc26f835f01c320ec0b281f1016609f417b81f3045e0b92064c47707022a043c1801b16f600240c98066810b0734059816501e6021407382f900120384064814f03ca12cc17c80e703661bfc0c1831300220d7c1c9836b01b60b041fa8371158e0a2403e81890b3205a20a7c1650166137c1af81e481c30dec5dc862b08ee13a427d85f9192e076c1f040c986260322042c0b3001218dc0b281e505f2039c0d98313010a0992059c0b3088e02cc00a8879003600242fb81cd110606641fd86390c5603844b88adf029d06660dd8c30829f2a0442940e182ca006c26f84e91a1e1b5c38a88590d461d7419b82cd1732082c070824f029e0c42059c7ed1316220c05981e1033215cc106801510f2006c00481930bde1abc5978b4f11de0cdc5cc827f154215043cf879d0ea634c43934199802a21e400d8009032602cc0d684df11b215bc5178a810f0611dc31c861310f62cb41bd871903321dec10f83a712c2106a0d6c01510f2006c00481d110e6312464b887b08a2343c0d641d180360744106cd0f10b1074635788ef066e26d413f887b154207420f0c01b002a21e4004898b110602cc2f78bb903c2137c23984770c7238341da820d0865078600a898b1106343c00d87ed10f200245bd85ef17722d7442c4015802a059418f822501e203a406f880d05fe0c4a00ac0e9039a035c0fb8015063e006c0b284ad01e22774055803b136a21b424f80df022708bc65b882905ca096416482b10a4e0c741ac84d7084d005618f82250c2207dc00d811300421bfc4ca8bd90d1a1a143e580148227002418f801b068622a41fd85f716f627dc0c9811301f215140f08b72863f0c7c413831f062a224441d431f801218dc18f429181e20a4218fc31f067e220c28a87030dad0c7e0048637063d0cfe074833e810b1bfc04243438dfe14546a6433f839a07dc00d831f11061454190cd0f05b90c7e0b281cb05ee1bfc28a839b057d04f662f813c8433064c45a804904310c5637f838e860703c413042dd85ba2162176c2c10da61ae422a8b2085bf08f4036402190da0cdc05f8020843317b42a287090ea6086467942dd91de02fc43d42939986327c03440618cca00c4030428d99ca037c07887a884671cac5244197851a065c26d422997962ae20e5c2f705bd023618f808c836b1abc1c541ad91862162046c2cd066e08cc04689aa831b30c458d818c834b0eb419b827f136a072c21a408d8c3a02320bdc7190e5504c606e80eb06261f12077c2f701dd016e0d68267034a0a2200dc0090c6e059400d8009026206d402d817b033608a446882278bee08945758227022908a60cd8ba909e22b7c114417b82f60a4c0a9c86d02a6356a149cb9313fe0a365758d49163618ac392405b82ca04c402d880103cb039c17c83131af506d6098805b0036002441d82f705be23440f28801051a03cc50d88a909e2066c08a8b111a2a03d40ba88db0a560c0c6a48b1b08a206d205ac1f104fa0bdc1ea80b506d50a36098883b02ca016c11ac2f70626356a0f2c01b02ca04c402d82f705be23440f8827d0012038c07380db09e220a40dd8a1b01e622a411a895707060e040f2847284e7039c132c0db0f59090e172868b009d08d62058242812b0c6c04a834f052508a65bd81930f4617ca0f3c331051a120201dc0f501fe00ec46d403385c600ca0dbc9691ab5) (ReplayFast.packedGroup 6 0x18e2ca800880bb07e40044047871a002201dc3910011008630480088033006401080e910010086010801901d21fb2010c019007603a431f80090636024c19c8059008e16f43f580d7147e0d44010844105b202e201dc0190c7e03a400483390b7a00ec02387e700ba1fac0f6844080bb0fec3f885fb017e26d44d5827f0c5a1fe4246866d0921016600482d701ee1a642208da30681011e00480df012610544e882f718b21fba01dc009067216f43f885fb0d4a000c12380d70c7a017427b87e70fb20fec05040218012024c2d8876b117e132c63581588033006444180090222008406b80591076011c15b803b00c622a4662808501e208ba042c00901260c6c064886d059a018c1a880b901e2037c41480c51452047446d80ff05e6081c04240c58012024c185815905762384103833116b2236a05cc30f04ae141c23185b8807700242fe831b012600941fe81fb017a134c22c803b0d320b8c43640478012044402c804700c622a441d85fd01ae2f840ee87dc808f20ec00188db0836011c45486010049011e023800880b30024049841513a207e417b85af0b7a02e41cb846b043a11ec24e88b2807700242fe8555004a02f401d88291866031443e402580120adc04988a902a20134444864b04ee08c2010c00901260ce40e580df1076008418d80f1067620a4117869905860a7a010c009067216f4454804d0bfa037c08883fb01ae284c0108301148e009200cc01900b2035c31f8009067203ec41380090b7a02b40498873009a0da4523887b0972042a07dc00906720c6c049841513a20f1444e8d4515ba0c3c23184c102ae0db2079c5570011016600480190d4a03cc07d80d7064a3424366806309be0b7416b805910e6316c43d40fb8012155c41340f38012044419c85bd01e6089417f837f01ae0b741028c6681e7002419c85bd01ae02b416e80f101be209c1e0880c815b066c27b870f10e5021614581d5065a09a2023c3fd03f6180a00cc08501ae03cc023800901260c6c064863f16f6064c00c887113fe18b40d8401980120ce4078833b17be30bc16180ad061e0c2c00c404781e617f431f80df07f62dec0c985450efa0104012833710e218f469140258012018c0c98b7b067203c419d8c2f01f60092020c0ff13ee045c1d48041008e116c24940258012064c5bd809310ca22843e08ab904b201340dd81d5116a0f1c1038025134d03ee0048111090e128c24b8ab9034e0dbc07d849d068103ee4c4805906ea189c42e40f38012066c27b870f0c7e28fc19c80df0b7a217407887a9142a06ec450840701e503d6295826c81e7002404982d705c62382070c04d111210fc5d380b3148e03461d58ab90efa067c3cf812c8167083c1598d82814318b4120408581ae0214050863f016503261958144816700241a88093067202d409b80df104a1aa419186cd09be13fc275862d06d22e4c14180f107e20db429c88330eaa06ec16c8c93066609b2050c11101de18fc0334085810a18fc02e800901be028441988ef104a03c40f687ac8143002403180930946118405f841b034e209407882d70f5a23844b38d9080bb0024049805c810b04440778d0900cf00241bf8c59147e2f7a02ec415085d016600480930946364c470401b912a0022008c59f00130044004806710f2059417c80e706262462008c0e90013004400d800900ba019c02c87f7033603cc02b88f718aa02844188ba907f60212050c01100ba019c3fb819b0036002443c88f702ca0bdc15f82bd05960b6c431811505c21abc19b827f01f20074052845e813b03c440640598036004402c80b307be12a202cc0b300b2028404e8058818735b411589a6813b004400d800900ba066c62a8ba90bee015c1fd88f7010b18ac3928bad0139016621080b30022006c02e805700b2030c042865305d226ac26f8980810b004402e819b02ca006c17b8969057e0af41658bdf02360cdc024815c80b3006c008800300ba066c62a80f311ee021402c882b053620ca02cc2f712d20a3402c81a28187002400d84af0021021602e801105d2137c00d8003001218ac36b80850d46012459640b38022002402e8067039a234440088830336072c113883a814701141e3405d80ba019c06b887880bb030c05980670036004400188c900ba002402b85f704220fec051886304fe0cdc0d2852f014a0c2444f40b381660f9402e80c31a1e1b5c35c80c9001218ac31c801b00221b1c033827f135614bc3cb8cd28193006c004801104920844001885d03162192061c06701ae20c4033816505ee04c2059c0d700ce0322051c06702ca01ba042c011087e00241e4823907560de417d40758e6602cc489406780ea006c0048011039a019c44183df0006021450d8873030a03ea042c6d91c0a1b4a033c0750036004404284f1033602643c188f70fb2004400d80091636019a042c0a300360594061808505ee339415f80eb01ba26ac5cc86950d160dbc3258653121d021600d800900220214176800304aa20cc06881a51055030e0428165002a20946728b74802b00546ab40a38022006c04281cd02ca08f405a883a810b006c00480110bde01d45dc83fb0be6082c0cb4075839a059403a808510021fb43f381f1091e090a042c01b0012004402e84f101322c6c0428b2f166617b431586390e3102160b28075129a)) (q (ReplayFast.packedGroup 6 0x1de16782d10e21015e1be80a28053057c0268a4300520c9c3b287630efa0eac134860d06fa110c1e9891280531a9431e862d166a15ec389877d0f420eac4d4866d0c19006e13383f300ed005e32789a8801f01ec007801701e6015c00c887909e2209c00d887305d21fb40138adf0c8218bc0c6401b81e6006443c824f0fda02c4093887a802f005c007807b01e604940498827003621cc21f86d709be058c3878565099605b4014401b8636038c0f5801910f20bfc3f681790296006a03dc00f01f100a61318028804b33e40f9400f802e04ac00b8187001e009403f84f100f618fc41d88a914260adc300870f032a0674013879515be054448987090e2e1e8c320862f0a8a1cc438a80c1052e313c08382f480f7024c08b81e5049e2002012c31b004a080c31f824f10020be405e81eb012607bc06d817906de0722012c019017a0c6c04988d1147e218c61782e306560c5c31f8699085209740e8400f830e005c18d807b001e05ac31f883b004a0222007c07f023a079441d88a901c22002006c23d0032024c117811f04e200341b6835d06aa031415d800e80ff0064418889f043e03843fb407b8636024c0f580bd00f6080c31f81ef019207240ed88290746236c52b80db01fe200203dc01911a2011631f8202806b0bdc098817905b605bc1b640298c02011401a802907de0eac3bf8546808f011c0504045887e01344448ba70166034201ac02907561e043be874700f601fc0d0402993de28e402280cb0342083c159874117da2e7414b82ee802f005c0458028802f00a40c38057006a0be406d8061056e039c0bc80030f8205e420083f507fe106c0ea888d0f52216c5f68b990c96081c00b4035806a00a202bc203024100d60c38003006a056402a812300ae0fec58d81ad0bfa07b426f81d307c62b7c490861302022b44450856d0406067c15b85550f4602020acc187006a106c02781250126106c3ef81870dae02c426f816b15be04840c5824f03a60f8c0ac418b824a1b5c26f847706ea02e40eb81a282b320ac44782b70aaa2c6c30987950c82214a090c1250dae024c0ac8242806b000c00c80350fee20c41fd8057003220c409286d70162137c090418783f20bdc0988ce500ba0b6c0b7836d0399056620e849c8243227c509870f033e032a014c02901f3220c31f8019023a21e2030c17904e500a60148019006a04840f14029890e006407c88d1005220040f28061115203cc41d8601087e0adc1fd8b1b0cea193c320857b0e2a1c643be83ab14720a740e385ec80c301840584029883605640c384b10052009402e883a830f07ac12a8131016105660498203047a08ec45480b910760dd4266414986da02e207cc0f9024318fc08ec093022f08f40be40f980320b7a006c019012602e420183f71aba0e741388275001a0a0413540f79aba09c2058c41b012607ac1d681c903dd026604984ca803303a400c408b87be088a021c15903d6025200dc09302920aa4090401980860064092818700360c6c02787ec8037006c095887307b206b2035c26d0485010e00c806b062a379c00c806b062a006c045838900860bfc4ec82dc8087006c1d78093044a07e40e6811d031e21cc43d80ff0e86035c130833d022e06ec021821881171454092898901162c5c0c5408b88c6128c0d7406b803203cc035808b0162026407b80c903ae049400180f903c22f8441941e183ae0494049841b0fbe068e5f081a681f3024c3d488a105b62382058c29b0192000c0d1406b803201ac045c7ed0006022a035c0f3003202640f0816b024a024c001806b016220cc20d84610fbe055c07887ac816309dc266406b812620ac45085550836118449d885d066e26d45ae8d3f014a03e40ec80b100d6217a13bc3750171063e67280df06d9026611e801b024a026428a8389132a0c8204cc093017202fc2ec823b00360dd400181ad09be0f940c782a70fce1fc421f83fb013229d20c7c4df08fa11e41f2819b031e106c528426d824a120c36b42698c02189a014c4b10006236c20d8025005220ea0b5c5fd060d00262178008802300440b542658b6a002212ac4d3001101e603c8008849f004446341478022051a097c12f001109261478008837306e4004424780221eba094c1290011055e0ab800884870d1400441a9835200220fac1f5001109061558008847b0ce4004423b8742002211cc89d001108d61bf800880a7014c004422f86d20022114c3290011089e1578008817b02f4004407180e20022087c011021d088e2618008824b0494004421f8c32002210ec8c1001108463c48008823f047c004420d99320022101c299001107ee2eb800883f31054004402980520022049c093001107ce302800883df174c00441ed8022088a0f5c3fd001107862de800883b7180c00441d58f9200220e8c69f0011073e54a8008839b16b400441c3919e00220dfca7f001106c66a28008835b1f5c00441a7899200220d2cd35001106661a08008832f0cd4004418b917e00220c4c1cf00110616161800883073254004417d98c200220bccc59001105be55a800882cb0ad4004415d971a00220a2c0110e5104f6008872c827300442c841319442002208ec9d1001103ee2d7800881ef080c00440c983de0022062c399001102fe2d58008817316c400440a18b660022042c5970011) (ReplayFast.packedGroup 6 0xb8c195864b063215640118687045d011e008819b09ee15b460b804511ea14d431f8047000a0944000404781de019a022c005106619b40004043808600a603880290d0e1a3434a8880807f200446d8a15002100f601e8801007e23441278010807f00ec07880df105203240df403d802200f4022800509ee121c01f87f70fce00041098adf08ee28c430a8b1b08221a04236857a807f001401f8c170a56011c17e832b05c60a141528022808f00fc16b8c17033613dc3528d090fb2089c077811b000a000436f865d0faa27a2022c03d008706e400884f7007e007c3f5403f947e093c431403d8022001407880df04ca00a401e87e7000201f43f5863f0ca60bf402c403d81be129423080f1007613dc0cd856d086e294408d82fd007a34241ee823d037e0dba014c05d042100460718010802702ac41d40118022035c00980291002234401ac005044a1224099864b01560d44057813700a20e7a014c63f0026006c06e823d005a04dc01483eb07d20014000807d0c962b1c18580b9025e096c1b6402d81560012009c027107618fc11e80190036004c6ab8831104a1aa4012802909be01ea014c35100ca012c03a857f07ae0f4407d402598ee0012009c03b095a00b409480ed090900460718011000a009440080290026008412a81308053001400c883b015601f40a940278042017401a81310d2a03ea012c63f002d006e06e808501d60dca00cc021006a0bdc0b2401781ba08f4075826502f9004e099883a8023035c468863f000a0044431807d106203bc010803502c90046468863f00dd003e0f88021008d00360ae8650800b003c002800701e60034008894f0132010c2c980128023253c26a801115b9004e1a7809505420922008c94f018d00360078005000e03cc00c8879024a209c00888730026216400b800d07da1b5a00bc1250126090c02f849d0359004e00c800710f2004443988270bfa1b1c04980131a1e14641f680270fba07dc073839d017203246184013824a0064049823d0486343c02f811f081e14246574011803221e441383fb0bfa07ac10181fb017a02c415b879510f6114c0088859066e26d40da80a502062c6412381450bda077401f4011803221e4229809300222b740128b16802305041ff80c9123e03ea006c0270051001e37f8222800b003c0028007001a220c008804110010046079883b0962155400987dd002222a2009c4b101e620ec2aa8351056e0c6c0498065002222a40268a431b06081c009886d17261e8c04f8443090218341b383a304f60cb41d8401386a20c6c00c809305c60b5c19582c50851004600c88d10636024c0f581ef0162072446d83a319b900360038883000e003c00280f31076006425888d106a2079409b81f710da0b345c989ff001a080c1378b7b1152283c0268c5b03222ae402b82090f460cc45bb8230801b001c007800501e620ec09b886d0032234425881e503ee27fc5c980af06a2005c0328155040615fc03a88a9086e12dc026860d090e290c1e58ab906fa0042003c63f001e0014003800d0026006443c831b0126006c0b3885880370b8c16b869901ce036c1b881ff0561004e0718006801b18fc0a1400781e6003c002800705fe003431f801910f213f40498235040a004c52c400d801e0014079800705fe05e42024007800e18fc00c835100da13f4049823d02ba2aca003c0450c7e00641a880650636024c09b8017001a0b6400d8083000d006e1f5849d0331001e0328351009615fc0d5800707b6066420b8b20801b03741a8805b026e0032002c00f01e60014441801b00830be40bc8d7c80531904046401b9076006446881f7003612c41fd8b7b03261ba43c087a70082236c1d58b49016222a402689f70c1a015c233843b0ac619c443a401b803223440fb883b003612c415b83fb0aaa1e5401481d703b2119c082402980320adc25888d10f2a15541fd81ef1152013452187170f02283c5e58a4704a6051a00dc065003223440fb823d0962080c454804d1486006c26f8155157e004408f8b5d081e21b200dc13b0226006c138400581e6001431f802909fa08f4352809300f705743664077805e1f9a014c019106200641fd821f0fee17f40498203113e01345bd8193148e2ae41e3801386ea08ba002c0f3001e001400980c90809004e00780f3000a038c5b8400580f601dc2ec81eb00fe18fc03280190126038c002808307d61274117400581c608f418082d701d6037400980050fe1004e00983fb020a03f407f802903fa1ea43e88207083d01fe31e882b0c7e1a940718d570fce209409a8b2f16860df40b4407b803220c431f801910f2087c3fb807703d6227c026806d0bfa1a9411e807b06ea35741e5827104ea10ec1ae824505ca056c0758c2e80f7024c11740778c7e024c120404980922de200bc093069e0c2c00b407580ca0d442be804b80ca0d441ca824b0512120416a401783d2010a002c6a5000a114c03a83270eca1d9c3b1804b002e01dc341862d027901d6352863d0c5a2cd438c83f10e2a005c025871702722eea025c2cf041617fc39582ee802f0df44a840058c021a9402583270eca1d843be878b0756015c03a8005177604f41f7801680971804352863d07f618b459a857b0e321c543be879d075626a402b866d0792012c39582330dd205d417882d102e1))) (q (q (ReplayFast.packedGroup 6 0x18fc441805d0326009443986f50092009c33b88fb105900963208125076a00840c1802514761e0a012c0050ca6178c2e28aa100a20b9c48e401f80021fb40098879049e0022009c001000a004431f88830bc600a44398013024a097a008c001002200b4413401580760874256812900a610e41484011800200243f6801510f200bc44181250dae00441114015800a0004023888319020cc401288590606061416480691b2100461ef84df11b211dc1ba81f480130004004863f0022220a004c00102e6000400d80151106053c01288590012101411b81c0802f02ac4134015800200460458078800f000444140038a0e1372000c0030256001c0208000800f000402280e28003000c00a8351044600140088017044a000c003801503ee00dc000864b06a200e421e810b077e01b434681330481005e001801506a2088c0028003000e005400b81f700220d4401c883b00ba06e443682cd003e042c10d82fd005600c416281bd03ce018c1fc801d073a02e2018c00500060bf400880390d1e0c2c25083b3012e3032015c00500060bf410d8351002200e41df839f0d1e0d2460684a0803f00140dc886d0022236c1d280ff1b520cc400f864b0079007e1a88dc7073d005e00888a910560bdc0474015800a001c0018015042601f40958005002222a4400886d00ae35b416b82e3056e04fc6ad4015800e005440087e7009e1a2c0984015800604ac00285e3000e005421f8215000620ec07788db037221b45c980170c5e06dc0cd80d511ee25040964017800a004401c81cb00b2089a00ac01110561fc402a828d049e227a003c005000600442f18007044a0004109807d006e192c00b8351003e00ac00a800506a2192c109804d050e35b40eb867100660f2c4328375077e1a3407d401f86a200443f8885d05ae0cac17180bb077e007a00bc0050006001c0088225006e01f401c80170c7e08f402d87eb06560b8c164866b088206a43f784bb041a00c4607804a80b708f421f84cd19060dd400d80fa802f0014008800700fa1fc442e832b05c618fc00b82c9049e19ac3d480f1113d001e002801100b60d44030805f0c7e08f405a87e7006e001c0d8883304360bf40de868d017d017e02d805f091e1f9c3f5805d13b1017e1a8806100ca017c4124065800a0d4416b81b906560b8c05d82c50a56273c4194061802220ac02fc63f016900ce156832b14c608aa00fc0f5114100563f587f905fa00ca003c0050bd20e946d480ff058d000e00286530002000c00282f900c201740888c770779000e00a8003000e019a001c0050156000c02f801f00c9019e00280ab107606e4012886c80cb0014055800300be004403281ad09be019c3f3803705d2006c1204067800a06b426f823d00220bdc098827d00e61a2c174804e80cb001400a8011007220ec0e5809100b204c202fc005002200e441588a102620a3402cc4bb05a5015e00288010336030a00ac0050156005402c81b30d4a18fc00282f900c206e402f8aa0802b005402c80050d4a004402b8077006e18fc4188aa1047a037c1988337036208e44128b2101e21b1416487ac80af18fc00282f703720c4c02b83371901015e5ef8056802b0164032863f000a0054640805f86620cdc41282f702fd0156008805510550166016805b05f20164022c63f01d201140b3821e80b718fc36380ef00b208f4113869505b6019c17080310171016606e8179034e0b9407586950291005e00880d7002e227a02ac01105ee25a406e8926807b001445485e511b500ae00285e9074a2f2417582ef1b9e0cc433e802b073d009e00286530dc22a845a4833d014d007e00285e90027001432980d9087e19d40ef86410c5e0ae40bd87c2802300440038013000a004406d80e705f205e40e285e30222049404d801f004a069c1de401f800a194c00f40138022049405480110256004c0028011004e013c34580ab02621f9a013c027049e0152009c0110052011c00286530026048c15b80050bc6194c01e401380760624078801301be06940648400808f01ac06f80f104c900f61008674804f00140088027035a074c1f180ab004a2c844128293030100d60d6801b09be2844121401f84020adc33a401989be06b2009c0050a3e14342454011803e010400f803d1002011c468803500260bdc00f81b910da00640238011007a18bc010880111a205bc5c982e101a6033402c88db08a609e202cc4a704360bf424d4047807a007c01d821d008e144c514806301e2037c41480c90171004e00f8801007a004c4688059006b00d441d4059800a007c0dc8c7710d9004e002801f0052004a028c0050bc62a8458e8b691682021c5a4401f80a2016401e835100da001400884fd007a0d4431f801f047a04dc00c882518d2000400688650c961a341df405980a200f40088057800a1a946408b1d02ee015431e862d18d208fa02ac0050ca6000401288310372218a028c03b01e2037c132822e808f12b401d8229052211940e181be807f0004002403d807a0104008803d076a00fc51e86a90c7e011617c80e7185e089a021c5e3000900fe17c832501b605e4073842a807b00f401f803d0086011c00884f7008a1fdc3fc8a1f02ce0dd402540458022066c27b856d142a0112023c043007a00ec00884f7008e007c025c0050fd60b5c3f380550002) (ReplayFast.packedGroup 4 0x11dc42c887b0d0e1a34349806306ea039410d80a107660f3401180cd1799000e0008005047a00442f187ed001211bc0078827002a00e44398037021601340d8823910f610c460a8add074a0dd420484bd061e118c12b80031b4203ec08780cf003a099200ac0010029003e0028001008e220c2f1800b00221fb4004800f007221cc085887b074a368400283a501fe309c612810d0926125410b84c502ee09343b7400f8002003c01d821d00a62b72009c0090c61002e0008011001202dc441863f0002002405b888301ae002c43c4011800200142f187ed0012004443c801303362c4447b84f10e1e2c6c08a808708ea3452009c0050002004443c87ed0026209c0a681330069004e0028001002221e43f685e30012004c31f8883002e21cc01c84bb042a21ec17e8c0f08a20064239401780020024008887900ba00842028017010a0bf407d8c4710f5005e000801110f2004c02e863f11060494202808502ae03ec228891e8027000400881f1003604240cb8243004208dc07b401180021fb400480d700220014000882705fe01f418282d710b1004600080110c7e220c0028001005221cc09285e3042a21ec17e846101e2055c13040118002011c44180df015a01c404e40098002001400b8001000a007c00885e3002621e43f680090c82)) (q (ReplayFast.packedGroup 2 0x76071800280372b7c004400580fa001200cc003000230c200bc0011a5a000a00ac2210009004e278800880231934002400f84260012006c00110b1002e0008826801300240008878801303a4001c00100060044009811880070004008800902c20004002800310f2002c11e8011001213f40b38c69001a) (q (ReplayFast.packedGroup 1 0x19040004007802e002a002c0030c7e001a001c003002e002c002800c8007005c11e82d70032070412c8015039d00060048001031a000a00fc0010545) (ReplayFast.packedGroup 0 0x1c002802d0c62001c01f8011001e000c00f801d0086004c11681dd0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482209 : (runProg 6 (evenMask 217) (s2482209,get4 s2482209 0) p2482209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h3 h26 h27 h28 h32 h33 h44 h54 h56 h58 h60 h64 h74 h90 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482209 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3958,(R u1 Z5 1),(R u1 Z5 1)⟩,Z909,(R u101 Z1899 101),(R u60 Z2667 60)⟩,⟨⟨(R u7 Z306 7),(R Z4074 u32 32),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1127 u94 94) u118 118),(R u74 Z2158 74),(R u57 Z2928 57)⟩,⟨(R u27 Z505 27),Z1447,Z2351,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u71 Z740 71),Z1729,Z2486,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3979,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z968 u91 91),(R u101 Z1940 101),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z335 7),Z4106,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1167 71),Z2222,(R (R Z3050 u91 91) u124 124)⟩,⟨(R u74 Z583 74),Z1509,Z2373,Z3359⟩,⟨(R Z779 u32 32),Z1763,(R u54 Z2547 54),Z3754⟩⟩,⟨⟨⟨Z155,(R Z4002 u32 32),Z155,Z155⟩,Z1021,Z2029,(R u56 (R u54 Z2769 54) 56)⟩,⟨⟨(R u71 Z370 71),Z4128,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1213,(R u37 Z2281 37),(R u121 Z3144 121)⟩,⟨Z644,(R Z1577 u32 32),Z2404,Z3470⟩,⟨(R u1 Z821 1),Z1831,Z2613,Z3868⟩⟩,⟨⟨⟨Z187,Z4055,Z187,Z187⟩,Z1062,(R u121 Z2093 121),Z2843⟩,⟨⟨(R u74 Z477 74),Z4148,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u90 Z1316 90),Z2330,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z696 74),(R Z1653 u94 94),Z2439,Z3598⟩,⟨Z880,Z1868,Z2651,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3964,(R u65 Z19 65),(R u65 Z19 65)⟩,Z918,(R u37 Z1906 37),Z2689⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4083,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1137 7),Z2183,(R u121 Z2937 121)⟩,⟨Z523,(R Z1468 u157 157),Z2358,Z3319⟩,⟨(R u71 Z748 71),(R Z1737 u33 33),(R u57 Z2493 57),Z3666⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3986,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z976,(R u37 (R u7 Z1971 7) 37),(R Z2748 u118 118)⟩,⟨⟨(R u7 Z341 7),Z4112,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),Z2256,(R u57 Z3112 57)⟩,⟨Z599,(R (R Z1522 u26 26) u32 32),Z2377,Z3385⟩,⟨Z794,(R (R Z1788 u3 3) u33 33),(R (R Z2588 u118 118) u122 122),Z3767⟩⟩,⟨⟨⟨Z159,Z4007,Z159,Z159⟩,Z1032,Z2048,(R u54 Z2778 54)⟩,⟨⟨(R u1 Z405 1),Z4132,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1231 u120 120),(R u37 Z2294 37),(R u54 Z3166 54)⟩,⟨(R Z651 u69 69),Z1588,Z2409,Z3488⟩,⟨(R u65 Z840 65),(R (R Z1843 u44 44) u164 164),(R (R Z2619 u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨Z258,Z4059,Z258,Z258⟩,(R Z1073 u69 69),(R u121 Z2106 121),(R Z2856 u120 120)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4156,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u27 Z1353 27),Z2336,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u7 Z710 7),Z1657,(R (R Z2459 u64 64) u176 176),Z3603⟩,⟨Z894,(R u37 Z1875 37),(R u60 Z2655 60),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R u54 (R u37 Z1911 37) 54),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 Z322 71),Z4090,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨Z546,(R Z1473 u157 157),Z2365,Z3323⟩,⟨Z758,Z1752,(R Z2511 u33 33),Z3690⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3990,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u54 Z2758 54)⟩,⟨⟨(R Z360 u136 136),Z4116,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u56 Z1186 56),Z2264,(R u57 Z3123 57)⟩,⟨Z618,Z1553,Z2386,Z3424⟩,⟨Z801,Z1814,(R (R Z2592 u118 118) u122 122),Z3810⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4011,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z1047 u5 5),Z2064,(R u56 Z2810 56)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4138,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2310 101),(R (R Z3205 u118 118) u122 122)⟩,⟨Z668,(R Z1604 u91 91),Z2418,Z3500⟩,⟨(R u65 Z851 65),Z1855,Z2643,Z3916⟩⟩,⟨⟨⟨Z284,(R Z4066 u32 32),Z284,Z284⟩,(R u54 Z1091 54),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u56 Z2869 56)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4167,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2342,Z3260⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1703 65) 101),Z2465,Z3613⟩,⟨(R u90 Z901 90),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2659 56),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3973,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z940 u3 3),(R u101 Z1933 101),(R u54 (R u37 Z2710 37) 54)⟩,⟨⟨(R u71 Z331 71),Z4102,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1158 71),Z2218,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1496 u94 94),Z2369,Z3328⟩,⟨Z769,Z1757,(R u121 Z2525 121),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3994,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1017,Z2022,(R u56 (R u54 Z2765 54) 56)⟩,⟨⟨(R u71 Z366 71),Z4120,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1198 56),(R Z2274 u124 124),(R u121 Z3137 121)⟩,⟨Z628,Z1568,Z2394,Z3445⟩,⟨Z806,Z1821,Z2601,Z3823⟩⟩,⟨⟨⟨Z182,(R Z4050 u32 32),Z182,Z182⟩,Z1054,(R u57 Z2076 57),Z2817⟩,⟨⟨(R u65 Z431 65),Z4142,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2320 101),(R (R (R Z3210 u94 94) u118 118) u122 122)⟩,⟨(R u74 Z679 74),Z1639,Z2430,Z3521⟩,⟨Z865,Z1864,Z2647,Z3924⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4070 u32 32),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1105,Z2148,(R u57 Z2924 57)⟩,⟨(R u27 Z496 27),(R u90 Z1432 90),Z2346,Z3293⟩,⟨(R Z728 u143 143),Z1724,Z2481,Z3637⟩,⟨(R u90 Z905 90),(R u101 Z1892 101),Z2663,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3959,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z910 90),(R u101 Z1901 101),Z2676⟩,⟨⟨(R u7 Z314 7),(R Z4077 u32 32),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1128 u94 94) u118 118),(R u74 Z2161 74),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u27 Z509 27),Z1449,Z2353,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u71 Z742 71),Z1732,Z2487,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z969 u91 91),(R Z1957 u118 118),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z336 7),Z4107,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1169 71),Z2250,Z3105⟩,⟨(R u74 Z585 74),Z1510,Z2374,Z3375⟩,⟨(R Z782 u32 32),Z1765,Z2551,Z3755⟩⟩,⟨⟨⟨Z156,Z4004,Z156,Z156⟩,Z1022,(R u56 Z2030 56),(R u54 Z2770 54)⟩,⟨⟨Z386,Z4129,Z386,Z386⟩,Z1219,(R u37 Z2285 37),(R u121 Z3149 121)⟩,⟨(R Z646 u69 69),Z1581,Z2406,Z3471⟩,⟨(R u1 Z823 1),(R (R Z1839 u44 44) u164 164),(R (R Z2615 u59 59) u179 179),Z3896⟩⟩,⟨⟨⟨Z188,Z4056,Z188,Z188⟩,Z1064,(R u121 Z2096 121),Z2847⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4151,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u90 (R u74 Z1328 74) 90),Z2332,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z702 u94 94),(R Z1654 u94 94),Z2450,Z3599⟩,⟨(R Z889 u26 26),Z1869,(R u60 (R u56 Z2652 56) 60),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3965 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z919 27),(R u37 Z1907 37),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u71 Z319 71),Z4084,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),Z2185,(R u121 Z2938 121)⟩,⟨(R Z540 u91 91),(R Z1469 u157 157),Z2359,Z3320⟩,⟨(R u71 Z749 71),Z1749,(R u57 Z2497 57),Z3668⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3987,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z982,(R u37 (R u7 Z1973 7) 37),(R u56 (R u54 Z2754 54) 56)⟩,⟨⟨(R u7 Z342 7),Z4113,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),Z2258,(R u57 Z3116 57)⟩,⟨Z602,(R (R Z1523 u26 26) u32 32),Z2382,Z3386⟩,⟨Z796,(R (R Z1791 u3 3) u33 33),(R (R Z2589 u118 118) u122 122),Z3769⟩⟩,⟨⟨⟨Z160,Z4008,Z160,Z160⟩,Z1034,Z2055,Z2806⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4133,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1235,(R Z2299 u173 173),(R u54 Z3178 54)⟩,⟨Z652,Z1589,Z2411,Z3491⟩,⟨(R u65 Z843 65),(R (R Z1844 u44 44) u164 164),Z2630,Z3908⟩⟩,⟨⟨⟨Z263,Z4060,Z263,Z263⟩,(R Z1075 u69 69),(R u121 Z2109 121),(R u56 (R u54 Z2860 54) 56)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4157,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u27 Z1355 27),Z2339,Z3254⟩,⟨(R u7 Z713 7),(R Z1658 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3604⟩,⟨(R u90 Z895 90),(R u37 Z1879 37),(R u60 Z2656 60),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z926 27),(R u54 (R u37 Z1913 37) 54),Z2700⟩,⟨⟨(R u71 Z327 71),Z4092,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨Z551,Z1493,Z2366,Z3324⟩,⟨Z759,Z1753,(R u121 Z2516 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u54 Z2760 54)⟩,⟨⟨(R u71 Z361 71),Z4117,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 Z1189 56),Z2267,(R u57 Z3124 57)⟩,⟨(R Z620 u5 5),(R u27 Z1564 27),Z2388,Z3425⟩,⟨Z803,Z1817,(R (R Z2593 u118 118) u122 122),Z3811⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4012,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z1049 u5 5),(R u57 Z2067 57),(R u56 Z2811 56)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4139,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u57 Z1253 57),(R u101 Z2311 101),(R (R (R Z3206 u94 94) u118 118) u122 122)⟩,⟨(R (R Z674 u10 10) u142 142),(R Z1605 u91 91),Z2420,Z3501⟩,⟨(R u65 Z856 65),Z1856,Z2644,Z3919⟩⟩,⟨⟨⟨Z287,(R Z4067 u32 32),Z287,Z287⟩,(R u54 Z1094 54),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u56 (R u54 Z2875 54) 56)⟩,⟨(R u74 Z488 74),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2343,Z3261⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1704 65) 101),Z2473,Z3632⟩,⟨Z902,(R u101 Z1889 101),(R u56 Z2660 56),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,(R u101 Z1935 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z332 71),Z4103,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1161 71),Z2219,(R u121 Z3036 121)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R Z1497 u94 94),Z2370,Z3351⟩,⟨Z771,Z1758,(R u121 Z2529 121),Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1018,(R u56 Z2023 56),(R u56 (R u54 Z2766 54) 56)⟩,⟨⟨(R u71 Z367 71),Z4121,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1201 56),(R Z2275 u124 124),(R u121 Z3138 121)⟩,⟨Z629,Z1569,Z2395,Z3446⟩,⟨Z811,Z1822,Z2606,Z3825⟩⟩,⟨⟨⟨Z183,Z4052,Z183,Z183⟩,Z1056,(R u57 Z2080 57),Z2821⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4145,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2322 101),Z3211⟩,⟨(R u74 Z683 74),Z1649,Z2432,Z3524⟩,⟨Z868,Z1865,(R u56 Z2648 56),Z3926⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4071 u32 32),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1123 u94 94),(R u74 Z2152 74),(R u57 Z2925 57)⟩,⟨Z497,(R u90 Z1434 90),Z2347,Z3294⟩,⟨(R u71 Z733 71),Z1726,Z2482,Z3644⟩,⟨Z906,(R u101 Z1895 101),(R u60 (R u56 Z2664 56) 60),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3960,(R u1 Z15 1),(R u1 Z15 1)⟩,Z913,(R u101 (R Z1904 u69 69) 101),Z2677⟩,⟨⟨(R u7 Z315 7),(R Z4078 u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1129,(R Z2164 u122 122),(R u121 Z2935 121)⟩,⟨(R u27 Z512 27),Z1450,Z2354,Z3317⟩,⟨(R u71 Z745 71),(R Z1734 u33 33),Z2488,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,Z1958,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z339 7),Z4108,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),Z2251,(R u57 Z3106 57)⟩,⟨(R u74 Z588 74),Z1520,Z2375,Z3382⟩,⟨Z787,Z1773,(R u54 Z2560 54),Z3756⟩⟩,⟨⟨⟨Z157,Z4005,Z157,Z157⟩,Z1023,(R u56 Z2031 56),(R u54 Z2771 54)⟩,⟨⟨Z387,Z4130,Z387,Z387⟩,Z1222,(R u37 Z2287 37),(R u121 Z3150 121)⟩,⟨(R Z647 u69 69),Z1582,Z2407,Z3472⟩,⟨(R u1 Z828 1),(R (R Z1840 u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3898⟩⟩,⟨⟨⟨Z189,Z4057,Z189,Z189⟩,Z1067,(R u121 Z2100 121),Z2850⟩,⟨⟨(R u74 Z479 74),Z4152,(R u74 Z479 74),(R u74 Z479 74)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2333,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z705,(R Z1655 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩,⟨Z891,Z1870,(R u56 Z2653 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,(R u54 (R u37 Z1908 37) 54),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u71 Z320 71),Z4086,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1141 7),Z2188,(R u121 Z2939 121)⟩,⟨(R Z543 u91 91),(R Z1470 u157 157),Z2361,Z3321⟩,⟨(R u71 Z751 71),Z1750,(R u57 Z2499 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u7 Z343 7),Z4114,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,Z2260,(R u57 Z3117 57)⟩,⟨Z605,(R Z1524 u32 32),Z2383,Z3388⟩,⟨Z798,Z1799,(R Z2590 u118 118),Z3773⟩⟩,⟨⟨⟨Z161,Z4009,Z161,Z161⟩,Z1041,(R Z2060 u120 120),(R u56 Z2807 56)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4134,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2304 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z655,Z1594,Z2414,Z3495⟩,⟨(R u65 Z847 65),Z1852,Z2641,(R Z3910 u32 32)⟩⟩,⟨⟨⟨Z264,Z4063,Z264,Z264⟩,Z1076,Z2112,(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R u74 Z484 74),Z4160,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u27 Z1358 27),Z2340,Z3258⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨Z897,(R u37 Z1880 37),Z2657,(R Z3945 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z932 27),(R u54 (R u37 Z1915 37) 54),(R u54 (R u37 Z2703 37) 54)⟩,⟨⟨(R u71 Z328 71),Z4094,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R Z1494 u94 94),Z2367,Z3325⟩,⟨Z762,Z1754,(R u121 Z2519 121),Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1001,(R u101 (R u71 Z2000 71) 101),(R u54 Z2762 54)⟩,⟨⟨(R u71 Z362 71),Z4118,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1194,(R Z2272 u124 124),(R u121 Z3132 121)⟩,⟨(R Z621 u5 5),(R u27 Z1565 27),Z2389,Z3427⟩,⟨Z804,Z1818,Z2594,Z3820⟩⟩,⟨⟨⟨Z179,Z4015,Z179,Z179⟩,Z1050,(R u57 Z2070 57),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z424 65),Z4140,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1254 57),(R u101 Z2316 101),(R (R Z3207 u94 94) u122 122)⟩,⟨(R (R Z675 u10 10) u142 142),Z1637,Z2424,Z3505⟩,⟨Z859,Z1858,Z2645,Z3920⟩⟩,⟨⟨⟨Z290,(R Z4068 u32 32),Z290,Z290⟩,(R Z1097 u150 150),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z493,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2344,Z3262⟩,⟨(R u7 Z723 7),Z1712,Z2474,Z3633⟩,⟨Z903,(R u101 Z1890 101),(R u60 Z2661 60),Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z3975,Z35,Z35⟩,Z947,(R u101 Z1936 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4104,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1163 71),Z2220,(R u121 Z3037 121)⟩,⟨(R u74 Z573 74),(R Z1498 u94 94),Z2371,Z3352⟩,⟨Z773,Z1760,(R u121 Z2532 121),Z3752⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,Z1019,(R u56 Z2025 56),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨(R u71 Z368 71),Z4122,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1203 u32 32),Z2276,(R u121 Z3142 121)⟩,⟨Z631,(R u27 Z1571 27),Z2398,Z3449⟩,⟨(R u1 Z814 1),Z1824,Z2607,Z3854⟩⟩,⟨⟨⟨Z185,Z4053,Z185,Z185⟩,Z1058,(R u57 Z2083 57),Z2824⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4146,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u121 Z1279 121),Z2325,Z3226⟩,⟨(R u74 Z685 74),Z1650,Z2434,Z3525⟩,⟨Z876,Z1866,(R u60 Z2649 60),Z3928⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4072 u32 32),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1124 u94 94) u118 118),Z2154,(R u57 Z2926 57)⟩,⟨(R u27 Z499 27),Z1437,Z2348,Z3300⟩,⟨(R u71 Z736 71),Z1727,Z2484,Z3645⟩,⟨(R u90 Z907 90),(R u101 Z1896 101),(R u60 (R u56 Z2665 56) 60),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3961,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z917,Z1905,Z2683⟩,⟨⟨(R u7 Z316 7),Z4080,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1135 7),Z2170,(R u121 Z2936 121)⟩,⟨(R Z515 u3 3),Z1461,Z2356,Z3318⟩,⟨(R u71 Z746 71),(R Z1735 u33 33),(R u57 Z2490 57),Z3665⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R Z3984 u32 32),(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z971,(R u37 (R u7 Z1962 7) 37),(R u101 Z2746 101)⟩,⟨⟨(R u7 Z340 7),Z4109,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),Z2254,(R u57 Z3111 57)⟩,⟨Z597,(R (R Z1521 u26 26) u32 32),Z2376,Z3384⟩,⟨Z790,(R (R Z1787 u3 3) u33 33),(R (R Z2565 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨Z158,Z4006,Z158,Z158⟩,Z1028,Z2033,(R u54 Z2773 54)⟩,⟨⟨(R u1 Z398 1),Z4131,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1225,(R u37 Z2291 37),Z3158⟩,⟨(R Z650 u69 69),Z1583,Z2408,Z3475⟩,⟨(R Z833 u145 145),(R (R Z1842 u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨Z247,Z4058,Z247,Z247⟩,(R Z1072 u69 69),(R u121 Z2102 121),(R Z2855 u120 120)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4153,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R u27 Z1352 27),Z2335,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z707 7),(R Z1656 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨(R u90 Z892 90),(R u37 Z1873 37),(R u56 Z2654 56),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z922 27),(R u37 Z1910 37),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 Z321 71),Z4088,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨(R Z545 u91 91),(R Z1472 u157 157),Z2362,Z3322⟩,⟨Z754,Z1751,(R u57 Z2503 57),Z3689⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3989,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u7 Z344 7),Z4115,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1183,Z2262,(R u57 Z3118 57)⟩,⟨Z609,(R (R Z1526 u26 26) u32 32),Z2385,Z3390⟩,⟨Z800,Z1813,(R Z2591 u122 122),Z3774⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4010,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z1046 u5 5),(R Z2061 u120 120),(R u56 Z2808 56)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4135,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u57 (R u27 Z1250 27) 57),(R u101 Z2307 101),Z3187⟩,⟨Z662,Z1595,Z2415,Z3496⟩,⟨(R u65 Z849 65),Z1854,Z2642,Z3914⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4064,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u54 Z1080 54),Z2117,(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4161,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2341,Z3259⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),Z2464,Z3610⟩,⟨(R u90 Z899 90),(R u37 Z1885 37),(R u60 (R u56 Z2658 56) 60),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z935 27),(R u101 Z1932 101),(R u54 (R u37 Z2706 37) 54)⟩,⟨⟨(R u71 Z330 71),Z4100,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),Z2217,(R u121 Z2944 121)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R Z1495 u94 94),Z2368,Z3327⟩,⟨Z765,Z1755,(R u121 Z2523 121),Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3993,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1014,Z2011,(R u56 (R u54 Z2764 54) 56)⟩,⟨⟨(R u71 Z364 71),Z4119,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u56 Z1195 56),(R Z2273 u124 124),(R u121 Z3136 121)⟩,⟨(R Z625 u5 5),(R u27 Z1566 27),Z2392,Z3443⟩,⟨Z805,Z1819,Z2600,Z3821⟩⟩,⟨⟨⟨Z180,Z4016,Z180,Z180⟩,Z1051,(R u57 Z2074 57),(R u56 Z2815 56)⟩,⟨⟨(R u65 Z427 65),Z4141,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2317 101),(R (R (R Z3209 u94 94) u118 118) u122 122)⟩,⟨(R (R Z678 u10 10) u142 142),Z1638,Z2427,Z3517⟩,⟨Z864,Z1861,Z2646,Z3922⟩⟩,⟨⟨⟨Z293,(R Z4069 u32 32),Z293,Z293⟩,Z1103,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨Z494,(R u90 Z1431 90),Z2345,Z3263⟩,⟨(R u7 Z725 7),Z1723,Z2475,Z3635⟩,⟨(R u90 Z904 90),(R u101 Z1891 101),(R u60 Z2662 60),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3978,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z964 u91 91),(R u101 Z1938 101),(R u101 Z2738 101)⟩,⟨⟨Z334,Z4105,Z334,Z334⟩,(R u71 Z1165 71),Z2221,(R u121 Z3039 121)⟩,⟨Z579,Z1508,Z2372,Z3353⟩,⟨Z776,Z1761,Z2541,Z3753⟩⟩,⟨⟨⟨Z153,Z4001,Z153,Z153⟩,Z1020,(R u56 Z2028 56),(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u71 Z369 71),Z4123,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1210,(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨Z635,(R u27 Z1572 27),Z2401,Z3469⟩,⟨(R u1 Z817 1),Z1825,Z2610,Z3866⟩⟩,⟨⟨⟨Z186,Z4054,Z186,Z186⟩,Z1060,(R Z2086 u33 33),Z2832⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4147,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u121 Z1280 121),Z2329,Z3231⟩,⟨(R u74 Z689 74),Z1651,Z2435,Z3546⟩,⟨Z877,Z1867,Z2650,Z3930⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4073 u32 32),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1126 u94 94) u118 118),(R u74 Z2156 74),(R u57 Z2927 57)⟩,⟨(R u27 Z503 27),(R (R Z1445 u91 91) u124 124),Z2349,Z3306⟩,⟨(R u71 Z739 71),Z1728,Z2485,Z3647⟩,⟨(R u90 Z908 90),(R u101 Z1898 101),(R u56 Z2666 56),Z3955⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482209 ok2482209)
