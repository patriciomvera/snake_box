import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2364523 : Store4 := (node (node (node (node (node (lf 286725) (lf 837769598262853778) (lf 1007699) (lf 286725)) (node (lf 1220629) (lf 35738289143856) (lf 141304224555201) (lf 1220629)) (node (lf 6375612447) (lf 1761367) (lf 2080894) (lf 6375612447)) (node (lf 1499303) (lf 12913153249393756520478) (lf 1499303) (lf 1499303))) (node (node (lf 7231862348606289805445) (lf 1531963) (lf 974935) (lf 7231862348606289805445)) (node (lf 10256777044239291965458) (lf 1761479) (lf 3260687) (lf 10256777044239291965458)) (node (lf 35736342749209) (lf 15101272217) (lf 35736342749209) (lf 35736342749209)) (node (lf 1053944579064422562) (lf 16376496292) (lf 1053944579064422562) (lf 1053944579064422562))) (node (node (lf 95118293049477) (lf 68723570745373) (lf 8523833435) (lf 95118293049477)) (node (lf 6789122479188201341064) (lf 15906480325) (lf 3227973) (lf 6789122479188201341064)) (node (lf 106113677910173) (lf 68725718605853) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449468967) (lf 130857723322538) (lf 7449468967) (lf 7449468967))) (node (node (lf 5436088337) (lf 106115691405487) (lf 69827243663423) (lf 5436088337)) (node (lf 51131384602653) (lf 14698586323) (lf 3285391) (lf 51131384602653)) (node (lf 12013887651) (lf 139103053766869) (lf 12013887651) (lf 12013887651)) (node (lf 11879702701) (lf 8523735087) (lf 11879702701) (lf 11879702701)))) (node (node (node (lf 1335443) (lf 531454995955236886) (lf 549504032302579762) (lf 1335443)) (node (lf 10182728842672787832836) (lf 869299194036617376) (lf 3195139) (lf 10182728842672787832836)) (node (lf 6375858207) (lf 531476438915268630) (lf 6375858207) (lf 6375858207)) (node (lf 101166211170440) (lf 140202833862871) (lf 101166211170440) (lf 101166211170440))) (node (node (lf 9731907717) (lf 104466155454634) (lf 7986667575) (lf 9731907717)) (node (lf 100615985504407) (lf 1794253) (lf 3162391) (lf 100615985504407)) (node (lf 53328528777241) (lf 8255168603) (lf 53328528777241) (lf 53328528777241)) (node (lf 97318390292645) (lf 16040648871) (lf 97318390292645) (lf 97318390292645))) (node (node (lf 385041) (lf 35738356244527) (lf 68727732019261) (lf 385041)) (node (lf 7969822190145161576584) (lf 6510223437) (lf 3195211) (lf 7969822190145161576584)) (node (lf 88521223381137) (lf 68725987057741) (lf 88521223381137) (lf 88521223381137)) (node (lf 11745452199) (lf 8389501005) (lf 11745452199) (lf 11745452199))) (node (node (lf 11879587985) (lf 106115691372703) (lf 572024230268092478) (lf 11879587985)) (node (lf 3394471141484863324172) (lf 14698569875) (lf 1245208) (lf 3394471141484863324172)) (node (lf 1351843) (lf 139103322218701) (lf 1351843) (lf 1351843)) (node (lf 11879686289) (lf 139654017663150) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 4630585349) (lf 9076653869361651925142) (lf 2023635) (lf 4630585349)) (node (lf 117108525703317) (lf 1679557) (lf 3350935) (lf 117108525703317)) (node (lf 12819095707) (lf 9076770979996205891734) (lf 12819095707) (lf 12819095707)) (node (lf 10994520702001000833058) (lf 1144037465621479582) (lf 10994520702001000833058) (lf 10994520702001000833058))) (node (node (lf 10268844169) (lf 35738222026797) (lf 2023639) (lf 10268844169)) (node (lf 963857191877664914) (lf 6241787981) (lf 3326235) (lf 963857191877664914)) (node (lf 35736342700049) (lf 14698569883) (lf 35736342700049) (lf 35736342700049)) (node (lf 130303739076749) (lf 16510402726) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 11678236816) (lf 35738356211743) (lf 68727664771132) (lf 11678236816)) (node (lf 10404369013426501148690) (lf 15101206673) (lf 3211601) (lf 10404369013426501148690)) (node (lf 123705863938193) (lf 51132995575837) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040452263) (lf 15906726061) (lf 16040452263) (lf 16040452263))) (node (node (lf 1812127763) (lf 105015911309471) (lf 1153061708850118878) (lf 1812127763)) (node (lf 720662262378037388) (lf 50583239802900) (lf 1409068) (lf 720662262378037388)) (node (lf 1351813) (lf 1826911) (lf 1351813) (lf 1351813)) (node (lf 3959873587) (lf 909361) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 11074084997) (lf 12953526455) (lf 2072821) (lf 11074084997)) (node (lf 30238247673875) (lf 14295867589) (lf 3195149) (lf 30238247673875)) (node (lf 8191210140627843104918) (lf 15101272279) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102816082649251) (lf 53332622934048) (lf 102816082649251) (lf 102816082649251))) (node (node (lf 86321394720901) (lf 68723570860061) (lf 8389615723) (lf 86321394720901)) (node (lf 17593863946260) (lf 7315628109) (lf 3277117) (lf 17593863946260)) (node (lf 87045020344130017658339344) (lf 68725987057755) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1062946280693858444) (lf 4501501009324950700074) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 5435957261) (lf 69823216705591) (lf 140754468896988) (lf 5435957261)) (node (lf 120409073868947) (lf 6107603027) (lf 3211615) (lf 120409073868947)) (node (lf 6644097059) (lf 105181121531399715726917660) (lf 6644097059) (lf 6644097059)) (node (lf 4362477615) (lf 15906480301) (lf 4362477615) (lf 4362477615))) (node (node (lf 12013723795) (lf 9371810785588483047582) (lf 1148553160883421374) (lf 12013723795)) (node (lf 990879889489035404) (lf 8117540287063797563540) (lf 1736788) (lf 990879889489035404)) (node (lf 12282290339) (lf 53332690001951) (lf 12282290339) (lf 12282290339)) (node (lf 12282388643) (lf 1007735) (lf 12282388643) (lf 12282388643))))) (node (node (node (node (lf 141839281831940) (lf 279253416822489110) (lf 1007667) (lf 141839281831940)) (node (lf 46730922074131) (lf 35738289143840) (lf 141304291655872) (lf 46730922074131)) (node (lf 2080595991) (lf 531476438915366982) (lf 2080595991) (lf 2080595991)) (node (lf 828759099600830600) (lf 12913288357932669026334) (lf 828759099600830600) (lf 828759099600830600))) (node (node (lf 1122313) (lf 4501284810151336230954) (lf 974903) (lf 1122313)) (node (lf 87421443301523) (lf 114362498449544) (lf 3293455) (lf 87421443301523)) (node (lf 53330676293663) (lf 6376104027) (lf 53330676293663) (lf 53330676293663)) (node (lf 1417261) (lf 15839297700) (lf 1417261) (lf 1417261))) (node (node (lf 112710479093893) (lf 11658900734477227884572) (lf 8523833403) (lf 112710479093893)) (node (lf 7969714099905612644488) (lf 15906611405) (lf 3211591) (lf 7969714099905612644488)) (node (lf 123705863954589) (lf 53332555767885) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449600047) (lf 1941613) (lf 7449600047) (lf 7449600047))) (node (node (lf 5436219409) (lf 106115691405471) (lf 572024230805094494) (lf 5436219409)) (node (lf 51131384569877) (lf 14295916691) (lf 3252619) (lf 51131384569877)) (node (lf 801734203301724323) (lf 121510733455517) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 106114751783085) (lf 69826438324271) (lf 106114751783085) (lf 106114751783085)))) (node (node (node (lf 10872832132) (lf 531458844581478422) (lf 2023669) (lf 10872832132)) (node (lf 86321931657363) (lf 1153027620231053472) (lf 3227907) (lf 86321931657363)) (node (lf 10805829783) (lf 122610110882003) (lf 10805829783) (lf 10805829783)) (node (lf 101166882275464) (lf 140202833862815) (lf 101166882275464) (lf 101166882275464))) (node (node (lf 10268778629) (lf 104466155454618) (lf 2089207) (lf 10268778629)) (node (lf 118209782161559) (lf 1925339) (lf 3211543) (lf 118209782161559)) (node (lf 35736342732817) (lf 6107586587) (lf 35736342732817) (lf 35736342732817)) (node (lf 130304007577771) (lf 16510730438) (lf 130304007577771) (lf 130304007577771))) (node (node (lf 148437157003280) (lf 35738356244511) (lf 68727731888189) (lf 148437157003280)) (node (lf 7969822190145161560200) (lf 6510223377) (lf 3244363) (lf 7969822190145161560200)) (node (lf 106113677893785) (lf 53332555702301) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226795) (lf 8389500973) (lf 12819226795) (lf 12819226795))) (node (node (lf 7674638256168252833928) (lf 140200686117039) (lf 572022031244836926) (lf 7674638256168252833928)) (node (lf 88521223397525) (lf 981902380739747986) (lf 94568469331996) (lf 88521223397525)) (node (lf 11611185315) (lf 123709890863261) (lf 11611185315) (lf 11611185315)) (node (lf 106114751766673) (lf 909421) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 4630618117) (lf 9076626847213796245654) (lf 2023603) (lf 4630618117)) (node (lf 117108257235077) (lf 1745093) (lf 3178761) (lf 117108257235077)) (node (lf 14966579355) (lf 9076798001593970114710) (lf 14966579355) (lf 14966579355)) (node (lf 102816082665643) (lf 1843297) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 1187977) (lf 35738222026781) (lf 2023607) (lf 1187977)) (node (lf 963870386419851410) (lf 6241755205) (lf 3178785) (lf 963870386419851410)) (node (lf 53328528744465) (lf 999920078253867162) (lf 53328528744465) (lf 53328528744465)) (node (lf 792728653582860428) (lf 135255903748262) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 1187857) (lf 69823350956087) (lf 68726725247036) (lf 1187857)) (node (lf 102815008792731) (lf 123159329734800) (lf 3178845) (lf 102815008792731)) (node (lf 123708011454621) (lf 68725718556701) (lf 123708011454621) (lf 123708011454621)) (node (lf 16040583343) (lf 139104127639725) (lf 16040583343) (lf 16040583343))) (node (node (lf 10134659219) (lf 140200551866551) (lf 1153061708850118846) (lf 10134659219)) (node (lf 990879889489084564) (lf 46734747664404) (lf 1490998) (lf 990879889489084564)) (node (lf 11611185285) (lf 53332690034775) (lf 11611185285) (lf 11611185285)) (node (lf 3691405347) (lf 7449747505) (lf 3691405347) (lf 3691405347)))) (node (node (node (lf 11074183301) (lf 12416639129) (lf 16980549845) (lf 11074183301)) (node (lf 30238650343447) (lf 14295801989) (lf 3162383) (lf 30238650343447)) (node (lf 1318945) (lf 14564384921) (lf 1318945) (lf 1318945)) (node (lf 129205167055019) (lf 53332622835744) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 95117487743109) (lf 35738221912093) (lf 8389615707) (lf 95117487743109)) (node (lf 13745371906056) (lf 6241755149) (lf 3277119) (lf 13745371906056)) (node (lf 87046200935750735069642768) (lf 53332555816989) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 3288719399) (lf 16040960235) (lf 3288719399) (lf 3288719399))) (node (node (lf 2214731785) (lf 69823216672815) (lf 140754468831452) (lf 2214731785)) (node (lf 981871590655615122) (lf 5704933395) (lf 3277151) (lf 981871590655615122)) (node (lf 11476967587) (lf 123709890978005) (lf 11476967587) (lf 11476967587)) (node (lf 35737416605713) (lf 139104127393965) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 14161207443) (lf 1581121) (lf 141304359002337) (lf 14161207443)) (node (lf 2214846491) (lf 9002984002601856041108) (lf 1753174) (lf 2214846491)) (node (lf 1368227) (lf 69825498701855) (lf 1368227) (lf 1368227)) (node (lf 12282388627) (lf 974947) (lf 12282388627) (lf 12282388627))))) (node (node (node (node (lf 1204357) (lf 531458844581576742) (lf 811091) (lf 1204357)) (node (lf 46731190542357) (lf 35738289045536) (lf 141304157438144) (lf 46731190542357)) (node (lf 4228112407) (lf 531476438915366934) (lf 4228112407) (lf 4228112407)) (node (lf 101166882275492) (lf 12913288357382577635358) (lf 101166882275492) (lf 101166882275492))) (node (node (lf 145136608681988) (lf 4501284810151336230938) (lf 8523800663) (lf 145136608681988)) (node (lf 100615582834835) (lf 118760544960648) (lf 3326223) (lf 100615582834835)) (node (lf 18143888220177) (lf 8255152219) (lf 18143888220177) (lf 18143888220177)) (node (lf 3984712917445207425036) (lf 16376168612) (lf 3984712917445207425036) (lf 3984712917445207425036))) (node (node (lf 112711552966797) (lf 1564735) (lf 2072701) (lf 112711552966797)) (node (lf 7969822190145161576596) (lf 8707854109071898083468) (lf 3227975) (lf 7969822190145161576596)) (node (lf 106113677910169) (lf 68725987057749) (lf 106113677910169) (lf 106113677910169)) (node (lf 11879702699) (lf 8389501035) (lf 11879702699) (lf 11879702699))) (node (node (lf 10805715085) (lf 140200686117051) (lf 572024230805094462) (lf 10805715085)) (node (lf 2213753419977885646860) (lf 14698602707) (lf 3187075) (lf 2213753419977885646860)) (node (lf 1351717) (lf 139103053766813) (lf 1351717) (lf 1351717)) (node (lf 12953460911) (lf 17114718443) (lf 12953460911) (lf 12953460911)))) (node (node (node (lf 1089541) (lf 7010591510958326464662) (lf 2007251) (lf 1089541)) (node (lf 117108257235091) (lf 1613893) (lf 3252619) (lf 117108257235091)) (node (lf 12819112095) (lf 122609976631447) (lf 12819112095) (lf 12819112095)) (node (lf 101166882259080) (lf 140202699612375) (lf 101166882259080) (lf 101166882259080))) (node (node (lf 10268778629) (lf 104466155389082) (lf 17114783959) (lf 10268778629)) (node (lf 118209782145171) (lf 15705260236) (lf 3227927) (lf 118209782145171)) (node (lf 53328528777233) (lf 4501428942933745877018) (lf 53328528777233) (lf 53328528777233)) (node (lf 130303739125925) (lf 16510730406) (lf 130303739125925) (lf 130303739125925))) (node (node (lf 1302673) (lf 69823350956091) (lf 68727664902236) (lf 1302673)) (node (lf 1269787) (lf 1513262256791060496) (lf 3260747) (lf 1269787)) (node (lf 123705863938201) (lf 68725987057693) (lf 123705863938201) (lf 123705863938201)) (node (lf 16040452267) (lf 68726792233005) (lf 16040452267) (lf 16040452267))) (node (node (lf 1204243) (lf 140200686117023) (lf 141304358953151) (lf 1204243)) (node (lf 121506840682651) (lf 1744981) (lf 1277980) (lf 121506840682651)) (node (lf 11611185285) (lf 139103322218653) (lf 11611185285) (lf 11611185285)) (node (lf 12953460881) (lf 7449976881) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 4630683653) (lf 9076653869361651826838) (lf 1728691) (lf 4630683653)) (node (lf 1237015) (lf 14295801989) (lf 3227913) (lf 1237015)) (node (lf 12819095703) (lf 14564384981) (lf 12819095703) (lf 12819095703)) (node (lf 102815948431523) (lf 53332690051105) (lf 102815948431523) (lf 102815948431523))) (node (node (lf 1253513) (lf 68723839311931) (lf 16577650871) (lf 1253513)) (node (lf 1253401) (lf 7315497029) (lf 3309867) (lf 1253401)) (node (lf 53330676293657) (lf 1810525) (lf 53330676293657) (lf 53330676293657)) (node (lf 1062946280693907620) (lf 135255903748262) (lf 1062946280693907620) (lf 1062946280693907620))) (node (node (lf 1140957193) (lf 69823350956079) (lf 141304224719069) (lf 1140957193)) (node (lf 102814874558611) (lf 1728595) (lf 3277149) (lf 102814874558611)) (node (lf 106113677861009) (lf 68725718491165) (lf 106113677861009) (lf 106113677861009)) (node (lf 1450033) (lf 16980484301) (lf 1450033) (lf 1450033))) (node (node (lf 12013707411) (lf 140200551866543) (lf 1153061708849987774) (lf 12013707411)) (node (lf 990879889489084556) (lf 50583239688212) (lf 1523770) (lf 990879889489084556)) (node (lf 1368103) (lf 69825498701915) (lf 1368103) (lf 1368103)) (node (lf 3691405331) (lf 7315529777) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 13221666949) (lf 12953526425) (lf 2007253) (lf 13221666949)) (node (lf 47832447000599) (lf 1630279) (lf 3211535) (lf 47832447000599)) (node (lf 18144022470681) (lf 15101272277) (lf 18144022470681) (lf 18144022470681)) (node (lf 129205167022243) (lf 53332488618016) (lf 129205167022243) (lf 129205167022243))) (node (node (lf 95118293082253) (lf 68723839311917) (lf 8389615675) (lf 95118293082253)) (node (lf 17593863946248) (lf 14832771277) (lf 3350935) (lf 17593863946248)) (node (lf 87046201075363972919820304) (lf 68725718605909) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4228259887) (lf 15906726059) (lf 4228259887) (lf 4228259887))) (node (node (lf 5435957257) (lf 69823216672799) (lf 139104597410012) (lf 5435957257)) (node (lf 1286173) (lf 6107619411) (lf 3318163) (lf 1286173)) (node (lf 12013838499) (lf 139103322218715) (lf 12013838499) (lf 12013838499)) (node (lf 4362477613) (lf 1957999) (lf 4362477613) (lf 4362477613))) (node (node (lf 14161240211) (lf 35738356260913) (lf 141304359002305) (lf 14161240211)) (node (lf 2214846487) (lf 9003002017000365523092) (lf 1835104) (lf 2214846487)) (node (lf 12282355879) (lf 69825364451415) (lf 12282355879) (lf 12282355879)) (node (lf 12550824099) (lf 974931) (lf 12550824099) (lf 12550824099))))) (node (node (node (node (lf 1335429) (lf 531458844581576726) (lf 679987) (lf 1335429)) (node (lf 46730922074117) (lf 35738154827808) (lf 3187075) (lf 46730922074117)) (node (lf 6375596055) (lf 531472590289027094) (lf 6375596055) (lf 6375596055)) (node (lf 96768164659336) (lf 140202833862875) (lf 96768164659336) (lf 96768164659336))) (node (node (lf 84122371432581) (lf 105015911211163) (lf 8523800631) (lf 84122371432581)) (node (lf 118207768879251) (lf 181426532859980) (lf 3195157) (lf 118207768879251)) (node (lf 35736342732825) (lf 6241869851) (lf 35736342732825) (lf 35736342732825)) (node (lf 3984766962290204639244) (lf 134156257886372) (lf 3984766962290204639244) (lf 3984766962290204639244))) (node (node (lf 918828891648401540) (lf 35738356244535) (lf 68727732019293) (lf 918828891648401540)) (node (lf 7969822186296669536392) (lf 1712209) (lf 3162443) (lf 7969822186296669536392)) (node (lf 123708011454623) (lf 53332555767837) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819243183) (lf 68726792478765) (lf 12819243183) (lf 12819243183))) (node (node (lf 11879456909) (lf 106115691372719) (lf 572024230804963390) (lf 11879456909)) (node (lf 3394345040695296950284) (lf 14430134419) (lf 3219847) (lf 3394345040695296950284)) (node (lf 11611185315) (lf 123709890928797) (lf 11611185315) (lf 11611185315)) (node (lf 12953460909) (lf 17114718383) (lf 12953460909) (lf 12953460909)))) (node (node (node (lf 1409359877) (lf 9076653869361651925158) (lf 2007219) (lf 1409359877)) (node (lf 86321931657349) (lf 178125984538628) (lf 3285391) (lf 86321931657349)) (node (lf 10671579287) (lf 9076798002144061571270) (lf 10671579287) (lf 10671579287)) (node (lf 1400875) (lf 1008928926708973726) (lf 1400875) (lf 1400875))) (node (node (lf 1122437) (lf 102816283967642) (lf 17114783927) (lf 1122437)) (node (lf 819742003801809042) (lf 5436448837) (lf 3277079) (lf 819742003801809042)) (node (lf 53330676293661) (lf 14967070875) (lf 53330676293661) (lf 53330676293661)) (node (lf 130303739125901) (lf 15973531814) (lf 130303739125901) (lf 130303739125901))) (node (node (lf 1433745) (lf 35738356211759) (lf 68727664902204) (lf 1433745)) (node (lf 10404368998033204142098) (lf 123709085556881) (lf 3342667) (lf 10404368998033204142098)) (node (lf 106113677893777) (lf 68725718556749) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819226791) (lf 16980484331) (lf 12819226791) (lf 12819226791))) (node (node (lf 1543675923) (lf 105015911309487) (lf 141304358887615) (lf 1543675923)) (node (lf 121506572230797) (lf 50583239802948) (lf 100066027552796) (lf 121506572230797)) (node (lf 1417381) (lf 139103053652125) (lf 1417381) (lf 1417381)) (node (lf 1466419) (lf 909393) (lf 1466419) (lf 1466419)))) (node (node (node (lf 10000343173) (lf 9076653868811560468630) (lf 135256306499762) (lf 10000343173)) (node (lf 17044108140563) (lf 1613957) (lf 3178765) (lf 17044108140563)) (node (lf 14966579351) (lf 119311441764505) (lf 14966579351) (lf 14966579351)) (node (lf 129205167038635) (lf 53332622934096) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 9887797121270329483268) (lf 68723570860077) (lf 8523849851) (lf 9887797121270329483268)) (node (lf 18143619768341) (lf 5167947789) (lf 3244349) (lf 18143619768341)) (node (lf 53330676293649) (lf 53332555817045) (lf 53330676293649) (lf 53330676293649)) (node (lf 1062944631225090188) (lf 7315742763) (lf 1062944631225090188) (lf 1062944631225090188))) (node (node (lf 2214731789) (lf 69823350956063) (lf 140754468897004) (lf 2214731789)) (node (lf 120409073885339) (lf 5839167571) (lf 3162463) (lf 120409073885339)) (node (lf 123708011454609) (lf 105180088500219139439820828) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737416622125) (lf 16980484269) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 10403111059) (lf 140200551866527) (lf 1153061708313116862) (lf 10403111059)) (node (lf 990878240020267148) (lf 9003002018649834406084) (lf 1572928) (lf 990878240020267148)) (node (lf 30239724199971) (lf 69825498701911) (lf 30239724199971) (lf 30239724199971)) (node (lf 12550856883) (lf 60480387940400) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 13221798021) (lf 105565532897432) (lf 1040503) (lf 13221798021)) (node (lf 10256777031044749778962) (lf 2670663) (lf 3244303) (lf 10256777031044749778962)) (node (lf 35736342749213) (lf 14564368537) (lf 35736342749213) (lf 35736342749213)) (node (lf 1053937981860438178) (lf 16376496324) (lf 1053937981860438178) (lf 1053937981860438178))) (node (node (lf 112710479126669) (lf 68723839311901) (lf 8523833451) (lf 112710479126669)) (node (lf 17593863929864) (lf 15906513101) (lf 3178821) (lf 17593863929864)) (node (lf 88521357631641) (lf 51133398294557) (lf 88521357631641) (lf 88521357631641)) (node (lf 7449485359) (lf 16040943787) (lf 7449485359) (lf 7449485359))) (node (node (lf 3288604689) (lf 96114251527134608856825886) (lf 2089087) (lf 3288604689)) (node (lf 51129505521691) (lf 14430150867) (lf 3342687) (lf 51129505521691)) (node (lf 11476983971) (lf 123709890977949) (lf 11476983971) (lf 11476983971)) (node (lf 4362477585) (lf 8523735147) (lf 4362477585) (lf 4362477585))) (node (node (lf 7748434236364146507923) (lf 35738356260897) (lf 141304358772929) (lf 7748434236364146507923)) (node (lf 4228128799) (lf 9003002018649834291348) (lf 2064508) (lf 4228128799)) (node (lf 1433767) (lf 69825364418591) (lf 1433767) (lf 1433767)) (node (lf 12550824083) (lf 974899) (lf 12550824083) (lf 12550824083))))))
set_option maxRecDepth 524288 in
private def p2364523 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x72c0cf410f8b4a0fcc1dc40b1821e02c217cc091063e0be2305c38708e9031606280170191157e1a9856083f707ec2af455582e208560b4800a841b085410643b3883e15520e7c43105420eca0b1c1cb039e058a2fdc48d08990cee19d837507310d061a085fa8a5f086c297410b8196042c0634609853a17aa302c3650c09181e20c84588c0b0dbc156454b883a152a301c05d00b60e6a1e3c439078e113a300c1350bff0d141cc4307880e0c1a001c083010e000a2fec3390bf710ec22845f985020a1c2f2824f026e14622fbc3c50bed16760ec859d0a3217de21c844e8beb0b8c00545f387c20f7c28c45f1802e006c0c445ef847a0a02057c311061e045c03980ae8bdb0fcc2d2843f08c90a5621f82948bd70b5c18145e984aa0764142429588821462049c2950125169616585a48bcf02740f5840706090bee18f82fa8bcb094409182828bc308d427a41c9839217822c5c1fd0b15178e0ff80d5045517860af819e898b1314265407980f202ca2efc40308c907e60fc85dd83f6002a0fac1f303ea000a2d8c42506ee118a1dbc425060616c42314223844a01c4067c223044a0edc06784b105fd176e19e84508bb30f2c2274537859604cc29b45d786a615ea2eac43d04970d14228410781fa041c1cc40fb849603ec141450d887a08e428640fb81f60892245c087091517161a2857a8b7713242e285bb0a310f8e1f184648ba704c41434103820608922e8c34f079211322e7c4310a91173602080208b9704a405c40978106025c05c45c9884211aa2e3c42309e5171612e825b0939134e08280b886b30acc1ac4337866e0e62260c4c1051d0ace17882b305e50d6624784d506b10e06191849b0942134c26d838105ae147c17882b306b1170e191838087af0f5c20c845c8903120427e45c18242041c05c432385b20c8c17845bf8726120a2dec0ff0202119a09ec4b3027916ee1f084648b730f741d645b787360fcc23445b585b20cdc17845b3879e11722aec24d0ab916c614e83dd075516be12a8257093d16b61ea83cf055916ae221824d0a75150627e85410a0101ee03d84168a77109429d45a9893e131414f45a785b60bc22d2c2c90a31168e21382048b43043c03b80b28b3f00f40d9459d83b20f1428c459b8922137a2ccc3e5078114e60f4853882f307dc0ca816702f2058a2cbc1ff097712ec15644d783fe135a17bc41d05ed16560d781ad0041163e271822a8ac707dc139822889cf00a403544e583fa08ba271c0d9001513760cb82ac89af07f400544bd8852163a258c4bd0961012e26e804a895b138c25644c589c61312264c4e70991000e2738002894f139c253449989ce126224dc4e50935128e27284d68097128c025449b8936012a24fc49f009502a610d80a88a7b07dc29e454d8476158a2a3c1f70a8d106e0f8854c85fb106c17e4579839a15e22c9c48d08a1164621882a10755163e16b856d813a0c1228bc2a10ad91286250804a89130f7423c42a7854e145c26c40038912000a2c6c0290305071e1a2844c80d301a40e3458b832a08a2270c1f70977065c114437d86fe0df428c44b38966012a09cc04b027212ce24d84e50965097e12f84bb0095128627084a08b1300f40784587812a082229ac2d705dd08460b783a28153084410780a90a69143e1ee850e84cf09a4133805083cb07b40f24585806201aa2c1c4510b031004177457f85ae0c1a2acc02f0ab115f61e584528af710dc2284579877e067a2bbc41902e20e822bac19502c50dce019818a85bb0b741b983028ae710dc2334571807a052407c44c189c613022b7c035031512562718494899f0d3422842ff899e0a9a17cc2f9081a0bfa2b6c035054915ae1a282f0891b100417840998136026424641eb813a10a410341e383d6078c028456982520e722b3c1dd050d127624e804a8ac707742b145658302083a2b1c12f050d158616b82f08abf02b4109455d84661572265c4cb054d15760938282899b04d405c448f854e123c26641a18392057c0d0455b852e0e921b0c43105420ec217ec36105f912ee25084e1097515660b8818885fb0b8417e429b883a05c414d83a48aaf05a41d0455584a6119a263c4370899024e04982fa890f121c26382a68aa708ac19784788aa310dc227446b85ae0c12234c46b07f211a22a7c3ff0806119a2a6c42704b2081a29ec5470a7a01422a3c1930a8d152e149839e8a930a8418944c989920a9a2a3c26f0451151613a827700a1150e23d8541871210b423a453f832a08ba29ec0d304e208aa131c26104c514ee1bb84668a6708ac117810d0a6514e60f080508a6f0d141ce453582fa0142299c1cb00a114c61eb83a08a5f06040c4452d8a3e13ea295c2a108620c42294c41d05260e92293c17903f2084a131c26300a108562098214838f071c086805083cb0794028452588320f5c22b4523868e0bd2290c21d09ed147e16b82f289531394254451d8226036a28dc25908cd146602582a7093a145e27384c88a2b094c1404513868e04bc1cc4511824e0a1a287c37108c514361a984508927012c012849b09ca124a252c03d0371124602584910949142e09a828285d30ba420b448d8006012c24484e70939122e001848d0915142604a82068a0f10f4227450582a2050c028415b82b6002a281c429013a0c1a17bc29305ed) (ReplayFast.packedGroup 6 0xcde1b483db08b50cae2dd85a709e2115c22c82c307a60d741564317820204ea109c3ed050103e628280f481a3044407c80f300821882062c35f06d60362058c23d016102ae219856481430cac16d80d0801f003c27e406f8416163c232400f88be09ec050806f09d213fc09a8437068a1714055800f095e0312101c36f040504be1ac848c814313f41098135066e06fc0978599001f095c12981350bd20e641ce808306ee0b2c2d784ad014202f405c800f092504be14281df025d0b261b285ca842701bc274420387aa11720edc3c703b5078630180bc83830d942d941bf86860b241ce412f8bd20a142c0837b0b6d03160df8464815711041ba862d08cd01be0378500812717941e381db0bf102462bf807f89860a7a037c4fd09ee04bc0558425015601bc097831709fe13cc1d984ff0c5213b404882df0bc2187403f81110126002a037c4f9038202ac27b80c509e6080c03784f2818b175c27f406f8c4602d427f84ed068a171403785e1080e155408882ef00160a3401580c4838304bc27b406f83c201ba097c4c50a4a0702037c253042612bc102806f025e0cec14284ab073901be102806f040d07061298483038112be1bd8558837f0a141ce81bf0bd912ae0dd85ec842704dc142806380c60e72086c111021a002a101c4fb03c3094c10941c189e21774276406f80de0bc4200820308ca12bc0e084a080df01bc04f84ab095e129c25080890382005429341b383c206ca2eec12f04760a0a2e6c0ed0559109627984ff084a13ea1d9c43704a615ec31883b28b730a5c1d145818be60a54232420385ae0b6c04f410d811607fc06a85e3045e065c0c9810d01e203cc022820281b307fc06a80d9055905560168154890710642414555811601fa1ffc12307fd149e2c08464898b02ac279442586ee109218bc4f3062e0ddc21284fe80ff07fc053807e884b10dc1d9427983fe01fa086c10d04f106a606b81a8860b0f740ba83ae8427131429d829f087e110421284c30686132203fc2e700fd02ae055850082fb129c2554155852e03160b985cc815713f40be80ab09f6031404a8304818b0604219821b02aa187c10980c50bb90c161bb8305080216e2087c5550a5d02ae0c08433043602ac08781550a4e031400544838906116422b83650b59175e11f85d68663041418242eb86620baa312c0d30c49188e27f861d0b89166619a8622866f0dd419b43a588320e92119c23309d90c5e18b84fa827f04fc2cc46338be20a02318c395050518be0cb83c08c5b09fc1cc4625827e03c2311c4190c49162606a858900a1149624185248b5713c42d3c23b09d906a61b280f282fb13dc27e850102fa13d418d862282fb086c0c084330b4e02ac27d831f0b55059e10d8181086608ec11984f109ea059c0fb85a702fa02940d4800a8c57086c0c084330b4e02942aa45ab89f20ddc2e485ab012a169c27a45b986ee060421985b908c513161bb85ea884b0ddc29d84250a6a0e5c21f8441053e0abc2624629869a08fc2bd4627849a13d2312c48308b1188e2d584fa8c430354005461f8866149a30ec4ff047a13c22f8c4f5046213c22acc1230731088e2f084fe841b022c2f841038206088a03fc0d500fd07e60c0855903f1030e04780270292030a049c41d012501a610d818100d207e4109415584360604106414582aa051402845cd811e1732298c41902de14c230ac24f03b20a022ccc14900a10fe60cb859884970fe412545f1811e002a0c1c48907ed031e0b88039004101a6015821b0302083410986150be201a406040c58056031406380690036060a2b8c5710a79143e287853c88e311ec2384615830206140fc4613853607e420b45e781ae0ab214cc3a505320ab2254c16f0749125e01b80a10952125a267c3f9099d176e16f831505ed172e172833285630e64158839a8b4f07dc10945a383ba08c412382808acf04d42b3459d83be174a2c5c1df050914fe1e4845286ab0f241aa845289cb09042bd43ff826e12421ecc16d0b39076e0ed8518841707c42d1420386ca0ab20bec61302fa01420cac34508a505ae10583ff04050446003853f032a05ac088858a87a305ec0b3416b82d606c40db416382c60a120d8c3d107b1058e09a84e882230654003853f03fa011401e82ad04c6151427281110a7a09e40b181d303620f021ecc3d905590b0e22b82c308b1168e12c85a28a7f035c26b853e8107020c2d345bb86da11622d9c0d701e9167602081b88aeb119c0e184628367064c0d944b381ae08aa09dc4b30275059e0fe81670ae9163e0ba85b88667035c199458d884e16ea21ac1df0b390fce21883f2884b109430a43b98852179a169c17105a507ee11b84f4835b10ec2ed41a983d21632087c43503f503b620c85b281b7064c11440d9832e08ba01dc09d0b95007e1fa810e80330f4c22d40058076001400f8019035206b4115806b058a03b406d400981b207fc00480050556163c1dc822e8c37018402f83f685a70a5c15182d3074518660c08433076116360b6858c841f0f3c22b417d83ee05f4137820e8c2f00741d2461586ee14ec20083028c27084c08a820e8c2302542bf460f84e611ca0c2c1850032062a306c1e9005205b40c6450f83d21292151c02f052e0a8a058c3cb0aa101de03b80b087e70a842c8850f061d0b4e15f82d28773)) (q (ReplayFast.packedGroup 6 0x39412280250026106417683010456017c21584168027003c012801704fe091427d854309fa004c024823309da13d4042834703ee13cc12782510b6a144c1ce83850596166a024c025002e034412280250026103c27d854309ea178c0fe800b05420b4c14a8297018d004e122802509f6150c27e801704fe01fc05b823309da13d411d8085068e08ac0668099009202fc0738523010606fc0098055092d02de00b8025016e03461188202816f009412284f5083202da03fc245002e009400784fb0a8613f413f824f04a203442768085068e01fa068c02508320914012824709ea02de25984fb045210b415085310b5a155c2bc83aa80ff02fc2da8513073a0e1402e859a802f009403f80b7004a005c279842f048a11ec23a8371017a13b421082d7010a0cc4093859d0a2206f405f851f0022124a05ec419019d005e05b809d013216740828017001e093c04e84bd093a124426f80d1026a133405e80870925034604e842105ae0e041c18087065207d205bc0b709f5033e23d85ba816f0094122854300ff13f42b3820280970b641784025802e13fa00fc38d0591000602584b5093e125405f801f03220004012401f8942136c2da80bf070a0e6c249801105e61004202801e802f003c280801709fa01fc2178445048a09ec242847506e21802056c1f70159012607f84d2802f01fc1228049088a08fc2f0861d0ac613b40fb85470a7a1384088803d0bc612cc28282ad00160dac16780d1003a005c16281ab00d501261c9807f001e033c0d685f70236132426884d9020a072421a83830492144414385c909ea13b405b85610092111c0864105820a04242e440cf819e01fa086c44f07860f2c278816f0a1d033e067861880ff1114122827b042609fc03f84fd0bfe0dc4215848508e901fe10984f3047e13b42f084450c3a091411e827f00fe104c21684b3045213ec0cb8193013a0ab4282810d017101fe10982450bc208fc27684f3088a187408885e300160e4c13f827d00fe100421c843b0892112c177817309f602742e4816706e20abc0c141738712122410b407f8bc208fc27684450c3a04442f1800b084600340b984fb05ae02742bf80b903ea01fa0b9c5e1047e13b4222861d0222178c0058041071211e41ee8217078605cc0db81b9032614140f4804102e606dc0c9805101a6084400e80f0842f0fdc16382a10545084e279824f04a207220fac003025f07d40978408821b0dac08641c9835a17dc08d8519086a174a0e1c4210bd506a6197851c830f0d3c0ac416b877e0722024c04903860b341fb4167801e094425e82a7070505661e68452825f0fec0ac820882370d3c29f410d810213b407cc0d109e103a606b8111082a104417484b3045e01040e580f8819f0a8427d40a9801e13e203ec3770771011602280f880cf0274033406f884e01ba033c30703d500de04e8067060a05aa018c2b9019d003e01b800f006213d4221841f08ca15741ee80a900fa02dc20d84f3086606041d6407d801e00dc20f84f5088611941f88284806f189c007c053006e107c007807d01520204276836d04060774142811b035204c2056c4330302085a03ec053083e003c01b84ed06da091412984f303ee03b201bc0530062049c01b8213050900de02980370476080a01bc25309e607dc12b82450062049c2f48085050e077c0ee849d093208ac066803700f902a6018841f0162003c1c98053088a04ba03ec257083e00c404281270bd2003c1c981df04fa02a2033c4270bbe07aa02fc07d05d5014e20f8052808f02b413c4031883e00c407480530406068c0ee8632806313a422f800f00a600c413d805f029a0db4086813102f200d40d481c1041a023c0b4817b008e019c0c3405f80be13b2086c10d011e034202fc21b0476080c02940318062014c02f80e58a6217c202fc03102ce003c1c980e90502076402f84f4806313a4072827104de0144018862b0a5d017e02f844308cd017e141828100be0c5a0edc1d703b500161548004856710741594069886601a20edc23d03b5024e11e8092800b013400242b38866184a14ac1710c2d031e01480c684ab0c6c28b424d847e133a0b3c21b02ce13a210dc0e900a60a04109c1dd040714c427841cf8b9a05e620c820282770f5c2754131883216b422e40ed8456106410180ed0bcd03a612984f3049a13d412280e583ee13a410d80aa806f0b5c28f82b301ca004c01b40a98942136c05485c308c604c42f9835101d20bd2098c2d9067e0cb2095c12b050d03a615b80e881531004054412f825e119c2e0835881530acc14a4099824e021405c405389fe10dc02980a90ae611942e883dd07be0f840588131010e0df427d81cf02ea0604279816b040a07cc04c41318b820c8c28c40b18262162a054c24d09ea094c12284f303ee0604219861906c2085c14e861109f5014e02984e90162088c21b80a908c902c600785d7086e119405883dd09da13c40a68111041a034419a835f06d6113415683c30c5d02a6109844e80a70914126825304aa095c2eb800f016213cc029822303ee13a427684f1029a12cc0bc84e1041a0d0a029c57b067a13d421b85d1086a07dc0078393050e04ec02984e9086602a2097c43f088204ba1acc46508ce0f841c0412f880204ba1a1c0d106d60ab2174c00b09ae0ba219dc35f0665) (ReplayFast.packedGroup 6 0x1544280842d021a046c2ed84f8825b08f42be411b83ba0f2c11e80170bde0a1c1e3811b035a091412884790a320f7430d4093847a17f400b809306920562094c4b30975048e2b08535002a0222030c57500c21272089c4f9000213a2078c20d01e1043e13a822881ff01a427440e3824604dc24e4097812e11da070c14301fd0366279800909f501be221806e819f05fc06c40c38226054205dc0e9025102e60838251040d02d607180e1017102660c08098814b106420b4099843209a413381e506e5022e0078500810700d409080c880d300d4034407d861a030a02cc08b0bc6151413a82770292162202bc17b06c1002600484ff00b2015c27c405980b2096c12e8377068a070c03085a880af002427f80570a960cd404c40578526002427f84230a960f0c263834d09da0be403e84e88013016412c84f5083201641298057016a059427485210a620e841ea83cf055a020c076800902f6002a02bc05904b609741bb842300ae16c42008441087e0c0c2d48061053e130c26482b10572186a02bc42306ee016405a825b04ba094c02b85a905ba02ea02bc05904b213d41bb8059016a11841f7839b025a015c1cb833507d60fc412280cf031e029411440ed82e2156a067c37700b202d412281a5027603b4052c413076e0b5c052406180c20e6205dc3df0be616941588397069604e205ac05904b609741bb8423013a02d2052c4f9019e13a202cc377084614ec234854f08020f74102830302ea0a741d7405780ae01641cd406180c20e5a02dc0b900b602ea034c069014a043a07fc0ff00a104ce1a483390125025e04b81508257051c0a6805080bf035c02f410982660424156412985c204ac17b40b788620b7c05b405b80b604f205bc2a1016d0046094801080ef0c6c03b40a7884e029a0a9c393072105461c9838e829b055c27e4143828613f20a3c14709f904d61af84fc82670d7427e412b86b613f2093c31909f9048619084fc823b0b4427e4119871613f2086c38909f904261b484fc820b0d9c27e4103829a13f207fc15109f903ee23d84fc81ef11fc27e40eb82a613f2074c31d09f903961e983f880df0964037405f80be14cc07940df87ba0ed202ec43703e208dc12c805d083615440d681870205036e0cd805081b308742b74077854201da068c3150a55033e18f8028819b098c11540c78832083a061c30b018501f61bb807d013a096c12e80b5861202d42d440c585be10c420b40bd86f616f41cc40b7862a0c3a025c33d009502d609981e0816308e4283409b887a026a056c035043a0632011c23f0045029e221851a813708dc2ec40998786131a038c09b023a02e202ec353047215ea008c3470846021405f80b90a4616d4246839900e2017404d8011055e0a3c25f84a30936121c1c2825b07c5025e216847280e30d1c2b44031887a08d412381f10846081c11280fb0506113c2288071064e037c0184083806a062203fc3c7030e06b4265407785ce029c1884065869a00ea011c61506aa0194128802280cb17dc1a083550a3210d409540458a520a6c10a4041884213ea01dc3cb0482114a014c52905ee0a6c0b485f4804b103c13080da80470d041408283023e10d200cc0850075005e12781d70bdd004e0fb827301d9000600785010002005c2f88531005100060008135003209cc01480b50046150c27e4001805200640fb801704e608ac2178221004a16ac0208013002e169c00784ed09fa02141a382850162158405c81d9020e0002020c47b066e182c23a85970351009600c827303ee009400984f103ba0a12011c1f704e608ac03b80ac80330064011812709d9008e00c82210052005c00985a700460a14020808509e6011427e404180260a140ec80b1002e169c02084ee804709ec05a821f003200a400b801308f60a140ea832b081610342768085013202fc2798095013a008c27d838908e20c4c1d4818a808b077c0ec800f0172026c04e80008033006409a84fd017a00a200cc013050a02c40ee81d909e213cc06e82210052010423d80cf06da0cdc206801900ca0ab2020c4230026111400b84fd048612dc25c84a10136025c10384cd03e6122a014c02909fe005c11f84ec8053005c1118045002e1874014840d00260104032c387067500a6014804589fa005c30e8111002609ec05a80450bc6009400581ef03ee087c2798423040a058c0ba81d50309011627f8345026a005c30e8111002609ec05a82730a8a087c2798163073a01140408065012a027427d82790c1a002a032c423040e100c1fa81c6808b0d141ce83f50bf500a600b861d002600a4020c111008a002c020816d0366141403285450a7a014401284f30716034c0f784230a120462032c16d008207a425284e70b3e0ef416782ac80bf03dc03280f2804b04442f18229096608ac0058193032e0ab4069804100a207a41ec82bf0582139c0758024808b035406285e301b209d40224029870e0d7c0748332804b00a40b68020802f003c2808025002e106427f4049810a157a012c025024e0122012c02509da033c02f40678852019a02fc4ff002f004c1418121002d009601284fc802f004c00b82808093004c14140258026142a00bc11b035a10d2009c00f0a02009400b80e50092004c209842103de0b5c0fb84f3013a140c104829d02ea0ec2024c025002e))) (q (q (ReplayFast.packedGroup 6 0x9402a402f824e0a8421880af05ce05ec017405180a20404116402f824e0a8402b83f3054a0b9c017800a803b148412a831b00ee007403640998b2202841b081d100f502561508259014e106c04c80948187030c22c406d806a032c08581e500d9011e01c82e5008e1522038c10706f211aa002c00509ed013e021804e80bf03dc03880d100bd033608d805e817f026c27a407181ee01c202fc0eb05150166081805900be0554028803d023a161205ec0410451018e03c828b00c604ca050c3bb0b21022e04980d5017a098c08f822c810b0104049815880e300e403c404b8a1a012a02ac0cd01160142025c43706a6021426383c5079201c402582f10b1a0bfc09284b1017e028402a80e680b3016406d405f80be033a06dc08b0455034603181e4819f0404114408d811a01da05bc1ff011208aa00cc019002101b60678144809f00e4036404d809e0134028407d81a201f405b40d7815614a206ac03d017902561b880950b9d034e1e183cb011f02ac1d0407d822e01f2035c089001500b6016808f019500ce019811d007a01aa061c181055902f607a84ec817303cc27640b3826a13b2056c14109d900f601e84ec811f023c276409f829e13b204bc14b09d9024e06b84ec8117034c276408981aa13b203ec45f02a501ee22f83e880f311d4280406d88e61402031c1190a0101861f2850080bf09d4280405984ee1402027c26d0a0101361358500808f0e34280404387ce1402020c2650a0100fe23e8500807310ac28040038852000a013c4190585008610c8092803f05c42dc4013816601e403d400d81c213b2003c0fb0a010016002800709ea13e400084e90b4601a42794007800e00142a684ec800b001410184fe800f13e400284ff000213a413d8007001a007c0bc813f03820ab40988335083216b422b81730b7e008414683a7004e004c23783c0804f08a42f1815a803f05e40b9827b009e007c2a281cb03a602b41b285ad07820ab200fc2290966066c1564013844e0674078400d800e05cc009800d009a034c11580a90a8a1402009c173009e02a428085450452178c0cc800a801b05cc00284ff00a200f401f800d045e035c0778130801b001427f841909f20004274800702e60034106800b00be15542d681cf09f60cd429a828d073d003600284ff09f205cc13d819d0c0a0ab40af80ad0c0e004c00f84b300be11bc23685c709f6091404081dd0ac20a141ca86090769001e27c800109d205cc00284ff011e017c003804300720ab405485010a8a08ac11480d301b5001e27c808b09f20004274808f000a13fc0b9805f026213e400084e9011e001427f86250082001c0b98605001a10bc1398563045604b40cd860f0186014422a8026801b001427f84f9000213a40478625008205cc02f8007001a08a4096809708aa03b2013c42d08f201f420b40218a6a0bbc27d82d502c5003627985c7066a13e400084e9011e003406e82450a8a009c0b88021051a0bd429a82ef080e0b6c05c8207011205f404f404189f200042748173011e02a4280810f027e03e40728604800b13e4000834500b20ff420f85c7008213a4280856b05de092c1268081051a178411e84ed008e158c0fb815704e6044409e800b007a009c0948021057a001202cc4f90002018c2f0823f047a13b4088805901c6002a02cc4e909da0d142aa805900da13ec28084a7086e02f41bb806081c7018c27c823f09da0004274823d028501b627484ed00da155409184fa80c713e41a28451087217f40ca8583056a0bfc07180ff09e6179412785f907fe018c24840ff89f2000407f40e3868a11442fe81950b06100c21c82b505060a0426480e3000203fc27940e3840a06ec071410f8202043a00ac0150981060e24080df81be181a0c0c36509d905fe1b184ec82f7007400540998822110c04c410d838a04320b9c1fd03fe05ae0b5800a82df0f0c0b6c4ff086e071c27c416b881e03b20b3c17f0759005e279801709fd003e27c800f09ed059611b85d48207040c27641158b4208bc116811500f1023614b8254808b10741498045011a0b8c17d4077886201da07ec0fd0565041608284ec81d703ac2764163885a105a068c2df01a1024608d809080ef015c03b800a82b3103c1154091812213c2094c12909e1016602c84f082af14f427840e581ca13c20aac53909e1054625484f0829b0844278414987a213c2012c02509e1051e0d1816a82870554278413d8ae213c2088c11109e104ee0d884f0800b001427841398b2a13c209bc4dd09e104ce0f184f0825b068c2bc403d807a13c208fc1af09e1046e0f384f0821b068c0cf4109836a13c2033c1b909e1017e1b2805e806f019c14e80368203064c27840c98b4202cc02680cc80e7032403980ca81ef03dc28040df818e0422061c553018611e204cc20b08ca05d406f40938132024a07ec2e3008902b62df8606812305bc0564003813a000c048407580ea0802055c16f09e1024e0fc80aa802f13dc11e857d09ee08f40498017069e0f3415d84f903ba069c0b28528812708f419285d8802f13dc11e83c7002e024c264848f09b2135408d80fd03b614541c1810c81fb040407e811f0b920d5a08dc23d05060a1c12881da821b08f41e384c90986108c1e5844f08020a7c181401789ee13ec00b812d026604b419a823d0796) (ReplayFast.packedGroup 5 0xe002800b000613ca005c00b09e5000e27a84ff001209ec2e38003008a0242001c437001213e42748003012a13ea005c00b000a00f427f809909f6171c075843704f6000c274821d024200d4041802d00e6135c064400385ae027425e80370afe0dfc12d829f00b6130c043812f0005002e0028011007a13fc00283cb01d6002c00f84d7043a048401a808d010601cc064400b803e135c21b85c709d2131c19a800b0816103400984fb013a00dc2bf8245053a08a41d581470761004e09383f28017007c2e38557073e002c146808901720204017852c8023009409d80b300a10016004800509e600a4008800909f200fc01c8043004e00541a3801909d2051410e800909f2106413d80ed011a007401a85350ac20a3404083a5018205a400980a30015005620c80c7018500462798029007a004401585c7008609ec27f801509f60d140b281fb048214d42b0807100820a3404083cb038e100c023804909d2087404b8035051203040f6811500aa0ef40b0810c809314dc0f5809d0006097c0bb8208808f007c1d1839f02d201ac0ac40438072010c0b3402b89fe13ec1a285350ac20a340408151029a103c1e1813b038e10f427a8041029202140ac82290092138c09c802b09d1005627f834500fe061c2c180150b25004600880570b2204b427f83450796019422981fb008202dc0b580bc8023171c27f8301012216441b084e900c205d4008805d078604ec0e380470806161a02ec0ab0236042401281a08053036404c80290832155c2bb800b09e6036421882e700de02940ff84f4807b002427c4029805200240024029807a0364014813b00ba00a4055811b029a04241488136805300a4004816e805300f401480d880bb13d4279843100dd00f600484ff079605b2012c0ab0236023c033803d00490146049808b013e02b41318050808b13e427f84f300ba13d2014c2ab0156046c0848591039a01ea00dc0f70082018a004c0fd001200a401c85290a960a4c2d682e105fa029400d815d09ae01d2004c0290012152c05d85ac801314a4279800902d20a6c20e800b09f610c406281ff00de13d2014c0fd00520114274402989fe00a400b80d6805300a4036807701ee00e420e84f30b8e0a6c06980b109ea010426b854100f2105c27d837105aa15b203bc41d052601940a8406d883a13cc036829b01a6154405884f5016a135c04e807709f501b606984c6805313cc014806c80bf010402f406d8072107406b809b053613d402084d70456105c11480930bea06740b48298805301b4082802880ef1074062402981d200a2036c00909f601f40bf85da803b007427d4025881e)) (q (ReplayFast.packedGroup 2 0x13da005c0f70072002427c83530a1a13d4020803b009e04ac00d4003800213fc00484f906a6139400480a909ee13e42798091009613a2000c0050006002c00484f909ee005c27984ff000213a401884f502e60162005c0050006010c00684ff00be02fc07b811b019a00cc02640038006002427c805309ed) (ReplayFast.packedGroup 1 0x201a4004811309ee0084000c0050002000c00380de80070024007800503060006000800509e613fc001800b0046))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2364523 : (runProg 5 (evenMask 217) (s2364523,get4 s2364523 0) p2364523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  intro h26 h28 h44 h52 h58 h60 h64 h90 h94 h120 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u56 := (R (R (R Z4030 u26 26) u90 90) u120 120)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u84 := (R (R (R Z3981 u20 20) u26 26) u90 90)
  have u100 := (R (R (R Z4022 u26 26) u36 36) u90 90)
  have u114 := (R (R (R Z4028 u26 26) u50 50) u90 90)
  have u115 := (R (R (R Z4029 u26 26) u51 51) u90 90)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2364523 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1282 u90 90),(R u57 Z2924 57),(R u1 Z6 1)⟩,⟨Z440,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3306,Z440⟩,⟨(R u7 Z714 7),Z2170,(R (R Z4033 u26 26) u90 90),(R u7 Z714 7)⟩,⟨(R u115 (R u84 Z952 84) 115),(R Z2404 u39 39),(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩⟩,⟨⟨Z87,Z1447,(R u60 (R u57 Z3002 57) 60),Z87⟩,⟨(R Z519 u3 3),(R u115 (R u100 Z1799 100) 115),Z3386,(R Z519 u3 3)⟩,⟨Z764,(R u100 Z2267 100),Z764,Z764⟩,⟨(R Z1075 u69 69),(R (R u114 (R Z2589 u113 113) 114) u116 116),(R Z1075 u69 69),(R Z1075 u69 69)⟩⟩,⟨⟨Z290,Z1520,(R u57 Z3117 57),Z290⟩,⟨Z593,(R u101 Z1937 101),Z3635,Z593⟩,⟨Z787,Z2339,Z787,Z787⟩,⟨(R u7 Z1148 7),(R (R Z2748 u113 113) u125 125),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1581,Z3226,(R u7 Z343 7)⟩,⟨Z668,(R u121 Z2096 121),Z3823,Z668⟩,⟨(R u65 Z854 65),Z2361,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u84 Z1209 84),(R u56 Z2815 56),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1365 u28 28) u155 155),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u65 Z31 65)⟩,⟨(R Z461 u26 26),(R Z1653 u94 94),Z3319,(R Z461 u26 26)⟩,⟨(R u7 Z725 7),(R (R Z2195 u44 44) u171 171),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2414,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1495 u94 94) u125 125),(R u57 Z3015 57),(R u84 Z179 84)⟩,⟨Z525,(R u101 Z1891 101),Z3422,Z525⟩,⟨Z771,(R u37 Z2290 37),Z771,Z771⟩,⟨Z1103,(R u115 Z2639 115),Z1103,Z1103⟩⟩,⟨⟨(R u7 Z305 7),Z1555,Z3167,(R u7 Z305 7)⟩,⟨Z597,(R u56 Z2025 56),Z3663,Z597⟩,⟨Z795,Z2343,Z795,Z795⟩,⟨(R u71 Z1167 71),(R u56 Z2767 56),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1585,(R (R Z3235 u64 64) u191 191),(R u71 Z368 71)⟩,⟨(R Z677 u142 142),(R u121 Z2109 121),(R (R Z3942 u26 26) u90 90),(R Z677 u142 142)⟩,⟨(R u114 (R u84 Z894 84) 114),Z2369,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u84 Z1220 84),(R (R Z2856 u103 103) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1390,(R u121 Z2937 121),(R u1 Z39 1)⟩,⟨Z479,(R u114 (R u100 Z1750 100) 114),Z3328,Z479⟩,⟨(R u71 Z745 71),Z2220,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1044 u5 5),(R Z2432 u103 103),(R Z1044 u5 5),(R Z1044 u5 5)⟩⟩,⟨⟨(R u84 Z184 84),Z1502,(R u121 (R u115 Z3039 115) 121),(R u84 Z184 84)⟩,⟨(R Z541 u67 67),(R u37 Z1907 37),Z3449,(R Z541 u67 67)⟩,⟨Z775,(R u101 Z2320 101),Z775,Z775⟩,⟨Z1121,(R (R u115 (R Z2644 u113 113) 115) u116 116),Z1121,Z1121⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1559,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z625 u5 5),(R u100 Z2055 100),Z3690,(R Z625 u5 5)⟩,⟨Z799,Z2347,Z799,Z799⟩,⟨(R u71 Z1174 71),(R u114 Z2786 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1591,(R Z3258 u125 125),(R u1 Z398 1)⟩,⟨(R Z699 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3999 u26 26) u90 90),(R Z699 u94 94)⟩,⟨(R u114 (R u84 Z906 84) 114),Z2382,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u57 Z1248 57),(R u56 (R u52 Z2866 52) 56),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u84 Z1425 84),(R u121 (R u114 Z2977 114) 121),(R u65 Z64 65)⟩,⟨Z496,(R u114 Z1755 114),Z3373,Z496⟩,⟨Z754,(R u100 Z2254 100),Z754,Z754⟩,⟨Z1060,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1060,Z1060⟩⟩,⟨⟨Z284,Z1510,(R u57 Z3110 57),Z284⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 Z1913 37),Z3602,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z779,Z2332,Z779,Z779⟩,⟨(R Z1128 u94 94),(R Z2722 u181 181),(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z338 7),Z1566,(R (R Z3207 u94 94) u125 125),(R u7 Z338 7)⟩,⟨Z644,(R u57 Z2070 57),Z3752,Z644⟩,⟨(R u1 Z827 1),Z2353,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u56 Z1191 56),(R u114 Z2798 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z427 65),Z1604,(R Z3263 u125 125),(R u65 Z427 65)⟩,⟨(R Z704 u94 94),Z2165,(R (R Z4025 u26 26) u90 90),(R Z704 u94 94)⟩,⟨(R u84 Z945 84),Z2389,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z1276 121),(R u57 Z2919 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1362 u28 28) u155 155),(R u57 Z2925 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z444,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z3315 u120 120) u124 124),Z444⟩,⟨(R u7 Z716 7),(R (R Z2191 u44 44) u171 171),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1017 84),(R Z2406 u39 39),(R u84 Z1017 84),(R u84 Z1017 84)⟩⟩,⟨⟨Z141,(R Z1469 u157 157),(R u60 (R u57 Z3003 57) 60),Z141⟩,⟨Z520,(R (R u100 Z1867 100) u116 116),Z3388,Z520⟩,⟨Z768,(R u37 Z2278 37),Z768,Z768⟩,⟨Z1076,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z1076,Z1076⟩⟩,⟨⟨Z291,(R Z1525 u26 26),(R u57 Z3118 57),Z291⟩,⟨Z594,(R u101 Z1939 101),Z3644,Z594⟩,⟨Z788,Z2340,Z788,Z788⟩,⟨(R u7 Z1149 7),Z2753,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1582,(R (R Z3232 u64 64) u191 191),(R u7 Z344 7)⟩,⟨Z671,(R u121 Z2100 121),Z3854,Z671⟩,⟨(R Z859 u113 113),Z2362,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1210,Z2821,Z1210,Z1210⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1366 u28 28) u155 155),(R u121 Z2930 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z467,(R Z1656 u94 94),Z3321,Z467⟩,⟨(R u71 Z736 71),Z2197,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2418,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1496 u94 94) u125 125),(R u121 (R u115 Z3036 115) 121),(R u84 Z181 84)⟩,⟨Z529,(R u101 Z1901 101),Z3424,Z529⟩,⟨Z772,(R u37 Z2294 37),Z772,Z772⟩,⟨Z1106,(R (R u115 (R Z2641 u113 113) 115) u116 116),Z1106,Z1106⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1556,Z3168,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z598,(R u56 Z2031 56),Z3665,Z598⟩,⟨Z796,Z2344,Z796,Z796⟩,⟨(R u71 Z1169 71),(R u56 Z2768 56),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z386,Z1588,(R (R Z3236 u64 64) u191 191),Z386⟩,⟨Z679,(R Z2112 u97 97),Z3961,Z679⟩,⟨(R u114 Z897 114),Z2370,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1222,(R u56 (R u52 Z2860 52) 56),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1391,(R u121 Z2938 121),(R u1 Z42 1)⟩,⟨Z481,(R u114 (R u100 Z1752 100) 114),Z3351,Z481⟩,⟨(R u71 Z746 71),Z2222,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1051,Z2435,Z1051,Z1051⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1503,(R u121 (R u115 Z3040 115) 121),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z545 u67 67),(R u37 Z1910 37),Z3469,(R Z545 u67 67)⟩,⟨Z776,(R Z2325 u125 125),Z776,Z776⟩,⟨(R Z1123 u94 94),(R (R u115 Z2645 115) u116 116),(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩,⟨⟨Z334,Z1560,(R (R (R Z3184 u58 58) u64 64) u190 190),Z334⟩,⟨Z628,(R (R Z2061 u103 103) u120 120),Z3742,Z628⟩,⟨Z800,Z2348,Z800,Z800⟩,⟨(R u71 Z1175 71),Z2788,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1592,(R Z3259 u125 125),(R u65 Z415 65)⟩,⟨(R Z701 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z4017 u26 26) u90 90),(R Z701 u94 94)⟩,⟨(R u114 Z909 114),Z2383,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u57 Z1250 57),(R u56 Z2869 56),(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u84 Z1428 84),(R u121 Z2978 121),(R u65 Z69 65)⟩,⟨Z499,(R u114 Z1758 114),Z3382,Z499⟩,⟨Z758,(R u100 Z2258 100),Z758,Z758⟩,⟨Z1064,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1064,Z1064⟩⟩,⟨⟨Z285,Z1514,(R u57 Z3111 57),Z285⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 Z1914 37),Z3610,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z780,Z2333,Z780,Z780⟩,⟨(R u7 Z1135 7),(R u101 Z2729 101),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1571,(R (R Z3208 u94 94) u125 125),(R u7 Z339 7)⟩,⟨(R Z647 u69 69),(R u57 Z2074 57),Z3754,(R Z647 u69 69)⟩,⟨(R u65 Z843 65),Z2356,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1196,Z2799,Z1196,Z1196⟩⟩,⟨⟨(R u65 Z428 65),Z1606,Z3293,(R u65 Z428 65)⟩,⟨(R u7 Z707 7),Z2167,(R (R Z4026 u26 26) u90 90),(R u7 Z707 7)⟩,⟨(R u115 (R u84 Z947 84) 115),Z2392,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨(R u121 Z1277 121),(R u57 Z2920 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1363 u28 28) u155 155),(R u57 Z2926 57),(R u65 Z21 65)⟩,⟨Z453,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z3316 u120 120) u124 124),Z453⟩,⟨(R u7 Z722 7),(R (R Z2193 u44 44) u171 171),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2408 u39 39),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z1470 u157 157),(R u57 Z3011 57),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z522,(R (R u100 Z1868 100) u116 116),Z3390,Z522⟩,⟨Z769,(R u37 Z2284 37),Z769,Z769⟩,⟨(R Z1099 u150 150),(R (R u114 (R Z2591 u113 113) 114) u116 116),(R Z1099 u150 150),(R Z1099 u150 150)⟩⟩,⟨⟨Z293,Z1553,Z3158,Z293⟩,⟨Z595,Z1957,Z3645,Z595⟩,⟨Z790,Z2341,Z790,Z790⟩,⟨(R u71 Z1158 71),(R u56 Z2755 56),(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1583,(R (R Z3233 u64 64) u191 191),(R u71 Z362 71)⟩,⟨(R Z673 u142 142),(R u121 Z2102 121),Z3866,(R Z673 u142 142)⟩,⟨Z864,Z2365,Z864,Z864⟩,⟨(R u84 Z1213 84),(R u115 Z2843 115),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨Z35,Z1388,(R u121 Z2933 121),Z35⟩,⟨Z470,Z1712,Z3322,Z470⟩,⟨(R u71 Z739 71),Z2209,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z2420,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1497 u94 94) u125 125),(R u121 Z3037 121),(R u100 Z182 100)⟩,⟨Z535,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3425,Z535⟩,⟨Z773,(R Z2299 u173 173),Z773,Z773⟩,⟨Z1109,(R (R u115 (R Z2642 u113 113) 115) u116 116),Z1109,Z1109⟩⟩,⟨⟨(R u71 Z320 71),Z1557,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u71 Z320 71)⟩,⟨Z599,(R (R Z2033 u36 36) u39 39),Z3666,Z599⟩,⟨Z797,Z2345,Z797,Z797⟩,⟨(R u71 Z1171 71),Z2773,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨Z387,Z1589,Z3244,Z387⟩,⟨Z682,Z2117,(R (R Z3962 u26 26) u90 90),Z682⟩,⟨(R u84 Z902 84),Z2371,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u84 Z1225 84),(R u56 Z2863 56),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1392,(R u121 Z2944 121),(R u1 Z44 1)⟩,⟨Z493,(R u100 Z1753 100),Z3353,Z493⟩,⟨(R u71 Z748 71),(R u100 Z2251 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1054,Z2439,Z1054,Z1054⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z1504,(R u121 Z3041 121),(R u100 (R u84 Z187 84) 100)⟩,⟨Z546,(R u37 Z1911 37),Z3524,Z546⟩,⟨Z777,Z2329,Z777,Z777⟩,⟨(R Z1124 u94 94),(R u115 (R Z2646 u113 113) 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z335 7),Z1562,Z3196,(R u7 Z335 7)⟩,⟨Z631,Z2064,Z3746,Z631⟩,⟨Z801,Z2349,Z801,Z801⟩,⟨Z1182,(R u114 Z2796 114),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z421 65),Z1594,(R Z3260 u125 125),(R u65 Z421 65)⟩,⟨(R Z702 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z4018 u26 26) u90 90),(R Z702 u94 94)⟩,⟨Z917,Z2385,Z917,Z917⟩,⟨(R u57 Z1251 57),(R u56 Z2875 56),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u84 Z1437 84),(R u121 (R u114 Z2980 114) 121),(R u65 Z70 65)⟩,⟨Z503,Z1765,Z3384,Z503⟩,⟨Z759,(R u100 Z2260 100),Z759,Z759⟩,⟨Z1067,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1067,Z1067⟩⟩,⟨⟨Z287,Z1515,(R u57 Z3112 57),Z287⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 Z1933 101),Z3613,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z782,Z2335,Z782,Z782⟩,⟨(R u7 Z1137 7),(R u101 Z2736 101),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1572,(R (R Z3209 u94 94) u125 125),(R u7 Z341 7)⟩,⟨Z652,(R u57 Z2076 57),Z3756,Z652⟩,⟨(R u65 Z845 65),Z2358,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u56 Z1197 56),Z2806,(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z431 65),Z1608,Z3294,(R u65 Z431 65)⟩,⟨(R u7 Z710 7),Z2168,(R (R Z4027 u26 26) u90 90),(R u7 Z710 7)⟩,⟨(R u84 Z948 84),Z2394,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z1279 121),(R u57 Z2921 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1364 u28 28) u155 155),(R u57 Z2928 57),(R u65 Z22 65)⟩,⟨Z455,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3318,Z455⟩,⟨(R u7 Z723 7),(R (R Z2194 u44 44) u171 171),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z2411,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩⟩,⟨⟨Z178,Z1487,(R u57 Z3012 57),Z178⟩,⟨Z523,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3413,Z523⟩,⟨Z770,(R u37 Z2285 37),Z770,Z770⟩,⟨(R Z1102 u150 150),(R u114 (R Z2592 u113 113) 114),(R Z1102 u150 150),(R Z1102 u150 150)⟩⟩,⟨⟨(R Z296 u69 69),Z1554,Z3166,(R Z296 u69 69)⟩,⟨Z596,Z2011,Z3661,Z596⟩,⟨Z794,Z2342,Z794,Z794⟩,⟨(R u71 Z1163 71),Z2762,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z363 71),Z1584,(R (R Z3234 u64 64) u191 191),(R u71 Z363 71)⟩,⟨(R Z674 u142 142),(R u121 Z2106 121),Z3868,(R Z674 u142 142)⟩,⟨(R u84 Z891 84),Z2368,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u84 Z1219 84),(R u115 Z2850 115),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1389,(R u121 Z2934 121),(R u1 Z37 1)⟩,⟨Z477,(R (R (R Z1735 u33 33) u36 36) u50 50),Z3324,Z477⟩,⟨(R u71 Z742 71),Z2217,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1023,(R Z2430 u103 103),Z1023,Z1023⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z1498 u94 94) u125 125),(R u121 Z3038 121),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z540 u67 67),(R u37 Z1906 37),Z3427,(R Z540 u67 67)⟩,⟨Z774,(R u101 Z2317 101),Z774,Z774⟩,⟨Z1112,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z1112,Z1112⟩⟩,⟨⟨(R u71 Z321 71),Z1558,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u71 Z321 71)⟩,⟨(R Z621 u5 5),Z2052,Z3670,(R Z621 u5 5)⟩,⟨Z798,Z2346,Z798,Z798⟩,⟨(R u71 Z1172 71),(R u114 Z2784 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1590,Z3246,(R u1 Z389 1)⟩,⟨Z687,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3963,Z687⟩,⟨(R u114 (R u84 Z903 84) 114),Z2375,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1235,(R u56 (R u52 Z2865 52) 56),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1393,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R u65 Z63 65)⟩,⟨Z494,(R u114 (R u100 Z1754 100) 114),Z3372,Z494⟩,⟨(R u71 Z749 71),Z2253,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1058,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1058,Z1058⟩⟩,⟨⟨(R Z270 u5 5),Z1509,(R u57 Z3106 57),(R Z270 u5 5)⟩,⟨Z547,(R u37 Z1912 37),Z3601,Z547⟩,⟨Z778,Z2330,Z778,Z778⟩,⟨(R Z1127 u94 94),(R u37 Z2710 37),(R Z1127 u94 94),(R Z1127 u94 94)⟩⟩,⟨⟨(R u7 Z336 7),Z1563,(R (R Z3206 u94 94) u125 125),(R u7 Z336 7)⟩,⟨Z635,(R u57 Z2067 57),Z3750,Z635⟩,⟨Z804,Z2351,Z804,Z804⟩,⟨Z1184,(R u114 Z2797 114),Z1184,Z1184⟩⟩,⟨⟨(R u65 Z424 65),Z1595,(R Z3261 u125 125),(R u65 Z424 65)⟩,⟨(R Z703 u94 94),Z2164,(R (R Z4019 u26 26) u90 90),(R Z703 u94 94)⟩,⟨Z928,Z2388,Z928,Z928⟩,⟨(R u121 Z1274 121),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1443 u90 90) u124 124),(R u60 (R u57 Z3000 57) 60),(R u65 Z71 65)⟩,⟨(R Z515 u3 3),(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39) u51 51),Z3385,(R Z515 u3 3)⟩,⟨Z761,(R u100 Z2264 100),Z761,Z761⟩,⟨(R Z1072 u69 69),(R (R u114 (R Z2588 u113 113) 114) u116 116),(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩,⟨⟨Z288,Z1516,(R u57 Z3116 57),Z288⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z1934 101),Z3632,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z785,Z2336,Z785,Z785⟩,⟨(R u7 Z1139 7),(R u101 Z2742 101),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1577,Z3211,(R u7 Z342 7)⟩,⟨Z656,(R u121 Z2093 121),Z3757,Z656⟩,⟨(R u65 Z849 65),Z2359,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u56 Z1202 56),(R u56 Z2808 56),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨Z436,Z1609,Z3300,Z436⟩,⟨(R u7 Z713 7),Z2169,(R (R Z4032 u26 26) u90 90),(R u7 Z713 7)⟩,⟨(R u115 (R u84 Z950 84) 115),Z2401,(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨(R u121 Z1280 121),(R u57 Z2922 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2364523 ok2364523)
