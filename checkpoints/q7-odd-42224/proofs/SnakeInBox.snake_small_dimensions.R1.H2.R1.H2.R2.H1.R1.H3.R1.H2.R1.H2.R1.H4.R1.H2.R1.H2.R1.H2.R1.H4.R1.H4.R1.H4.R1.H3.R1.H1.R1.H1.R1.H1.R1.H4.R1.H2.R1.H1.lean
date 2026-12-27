import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304359002337) (lf 155653) (lf 155653)) (lf 15235113123) (lf 468418346611163204) (lf 1053968771944571042)) (node (node (lf 11678236816) (lf 3326247) (lf 11678236816) (lf 11678236816)) (lf 130304007577771) (lf 1080987069898653840) (lf 136905372803273)) (node (node (lf 47832447049751) (lf 1277980) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 136903762026697) (lf 62129856897071)) (node (lf 4228128799) (lf 106115691372703) (lf 9298167940976811344076) (lf 135255098540210))) (node (node (node (lf 4630814725) (lf 9482770506747171569856) (lf 4630814725) (lf 4630814725)) (lf 56628540137507) (lf 181426532859980) (lf 1044961022799544484)) (node (node (lf 14027202705) (lf 3260741) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 51132995625029) (lf 15772442795)) (node (node (lf 18143619768329) (lf 1753174) (lf 18143619768329) (lf 18143619768329)) (lf 2040001) (lf 6376087635) (lf 140203773452463)) (node (lf 14966579351) (lf 4362477601) (lf 12913288357382577635358) (lf 17114783927))) (node (node (node (lf 1188989885118226436) (lf 3227913) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1908903) (lf 14027432077) (lf 9076870068535266394278)) (node (node (lf 14161240211) (lf 3342673) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 990909030104334484) (lf 68726792429613)) (node (node (lf 10404369013426501148690) (lf 117660227125306) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959791645) (lf 68725718605909) (lf 508966138500743216)) (node (lf 53328528744465) (lf 55531042021381) (lf 53332555735073) (lf 2072701))) (node (node (node (lf 95117487743109) (lf 3227927) (lf 95117487743109) (lf 95117487743109)) (lf 129204361715875) (lf 62128917192721) (lf 132506789404901)) (node (node (lf 117108525703317) (lf 3211631) (lf 117108525703317) (lf 117108525703317)) (lf 16174817457) (lf 9076798002144061571222) (lf 132507057627309)) (node (node (lf 2214830101) (lf 138552827412566) (lf 2214830101) (lf 2214830101)) (lf 35738356211743) (lf 123709890978005) (lf 974947)) (node (lf 123708011454621) (lf 1026932878649892996) (lf 9445746397716005191840) (lf 572024230805094462)))) (node (node (node (node (lf 1204357) (lf 141304358904033) (lf 1204357) (lf 1204357)) (lf 55528357404677) (lf 468418346611146760) (lf 57731139018789)) (node (node (lf 3288473609) (lf 3309873) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907620) (lf 5704933395) (lf 9150666052579048063176)) (node (node (lf 118207768879251) (lf 102266124582956) (lf 118207768879251) (lf 118207768879251)) (lf 34638307581975) (lf 136903761928345) (lf 69826438291503)) (node (lf 4228112407) (lf 105015911309487) (lf 1826911) (lf 8121147447))) (node (node (node (lf 13221568645) (lf 3162371) (lf 13221568645) (lf 13221568645)) (lf 11745419427) (lf 15705260236) (lf 61029808365639)) (node (node (lf 1812111379) (lf 3227975) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 50583239802948) (lf 68727060930667)) (node (node (lf 17593863946248) (lf 1966192) (lf 17593863946248) (lf 17593863946248)) (lf 4501284809600976371738) (lf 4501428942933745877018) (lf 1144045712696983726)) (node (lf 35736342749213) (lf 17248559295) (lf 123710025162911) (lf 9372063017957162926262))) (node (node (node (lf 110511187370117) (lf 3211535) (lf 110511187370117) (lf 110511187370117)) (lf 1908873) (lf 15906611405) (lf 9076870067985174806694)) (node (node (lf 46730922074131) (lf 3178845) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 52232641372183) (lf 110016824868412175078228012)) (node (node (lf 120407060603027) (lf 109964048269376) (lf 120407060603027) (lf 120407060603027)) (lf 8389140525) (lf 68725987057749) (lf 141303419363561)) (node (lf 87046200935750735069642768) (lf 117111747322053) (lf 53332622835744) (lf 68727664902236))) (node (node (node (lf 95118293049477) (lf 3244315) (lf 95118293049477) (lf 95118293049477)) (lf 1053937981860438178) (lf 132505178579145) (lf 136905372803303)) (node (node (lf 954848893111279762) (lf 3342703) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959873587) (lf 123709622509781) (lf 139104127393965)) (node (node (lf 88521223397525) (lf 131956697071716) (lf 88521223397525) (lf 88521223397525)) (lf 34638576148527) (lf 121510733455517) (lf 1007699)) (node (lf 1335331) (lf 56630687899719) (lf 1859683) (lf 141304358953151)))) (node (node (node (node (lf 1089541) (lf 141304224751841) (lf 1089541) (lf 1089541)) (lf 15369281699) (lf 8560262142083443769540) (lf 468429893160960036)) (node (node (lf 5436219409) (lf 3244349) (lf 5436219409) (lf 5436219409)) (lf 1062946280693858444) (lf 14430150867) (lf 7449960547)) (node (node (lf 118209782210711) (lf 126455380754476) (lf 118209782210711) (lf 118209782210711)) (lf 531454995955236886) (lf 9150562459341049888920) (lf 132507192090855)) (node (lf 10805829787) (lf 140200551866527) (lf 69825498701911) (lf 7986798679))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 15503581351) (lf 7315529805) (lf 4353900032388126785574)) (node (node (lf 5570224147) (lf 3195211) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 50583239688212) (lf 68726792478765)) (node (node (lf 10268876937) (lf 102266795671606) (lf 10268876937) (lf 10268876937)) (lf 102816351084699) (lf 14967070931) (lf 62129856913457)) (node (lf 53330676293663) (lf 1613893) (lf 140202699579551) (lf 8389615723))) (node (node (node (lf 13490069641) (lf 3326223) (lf 13490069641) (lf 13490069641)) (lf 10994520702001000833058) (lf 1712209) (lf 57731273498697)) (node (node (lf 46730922074117) (lf 3162463) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607919) (lf 531476438915268630) (lf 139104127639781)) (node (node (lf 120409073868947) (lf 138551351017536) (lf 120409073868947) (lf 120409073868947)) (lf 1423205656265441308) (lf 68725987057693) (lf 141303419314353)) (node (lf 123705863954589) (lf 117111478853765) (lf 123710025212065) (lf 17181941980))) (node (node (node (lf 918820095555379332) (lf 3178789) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288703013) (lf 132505178579089) (lf 16712016103)) (node (node (lf 17044108140563) (lf 85772107743256) (lf 17044108140563) (lf 17044108140563)) (lf 3959840787) (lf 123709622509769) (lf 9298240007368015970476)) (node (node (lf 121506572230797) (lf 138555109113976) (lf 121506572230797) (lf 121506572230797)) (lf 69823216705567) (lf 123709890928797) (lf 679987)) (node (lf 6644080675) (lf 127008023060679) (lf 7181492323) (lf 140203773386943)))) (node (node (node (node (lf 4630585349) (lf 141303956250849) (lf 4630585349) (lf 4630585349)) (lf 15369281669) (lf 8560262142083443769480) (lf 130307766132933)) (node (node (lf 11879456909) (lf 3350935) (lf 11879456909) (lf 11879456909)) (lf 7449485359) (lf 14430134419) (lf 16040960235)) (node (node (lf 963870386419851410) (lf 1523770) (lf 963870386419851410) (lf 963870386419851410)) (lf 1581239) (lf 6376104027) (lf 132507192058031)) (node (lf 10671579287) (lf 9371810785588483047582) (lf 69825364451359) (lf 16712130791))) (node (node (node (lf 1122313) (lf 3326211) (lf 1122313) (lf 1122313)) (lf 11208532105) (lf 3984911095072614285324) (lf 131407143526567)) (node (node (lf 12013707411) (lf 3342667) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 119311307415701) (lf 68727060930637)) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (lf 102816283967642) (lf 1810525) (lf 508967238281003056)) (node (lf 35736342732817) (lf 55531042054213) (lf 1144036915530088606) (lf 8523833435))) (node (node (node (lf 42334217805837) (lf 3277077) (lf 42334217805837) (lf 42334217805837)) (lf 102815948431523) (lf 53331750395921) (lf 66528037642341)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 118211661586583) (lf 132507057823949)) (node (node (lf 1286173) (lf 136353669906516) (lf 1286173) (lf 1286173)) (lf 35738356244527) (lf 68725718491165) (lf 9445818464107209818288)) (node (lf 106113677893785) (lf 125907840311429) (lf 141302345490593) (lf 69827243663455))) (node (node (node (lf 148437157003280) (lf 3326245) (lf 148437157003280) (lf 148437157003280)) (lf 7315234829) (lf 132506252353681) (lf 16175145189)) (node (node (lf 47830836387863) (lf 102264782405656) (lf 47830836387863) (lf 47830836387863)) (lf 12282388627) (lf 119311441666201) (lf 62129856929895)) (node (lf 990878240020267148) (lf 106115691405487) (lf 139103053717709) (lf 2023603)) (node (lf 6644129827) (lf 1646665) (lf 15369789603) (lf 1153061708313116862))))) (node (node (node (node (node (lf 286725) (lf 141304359002305) (lf 286725) (lf 286725)) (lf 8338730055520019054755) (lf 360328107062231048) (lf 1876069)) (node (node (lf 1187857) (lf 3309867) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 1728595) (lf 16712081641)) (node (node (lf 10256777031044749778962) (lf 123155772080156) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 34638307680295) (lf 119311307448473) (lf 69826572574767)) (node (lf 6375612447) (lf 140200686117047) (lf 8265136760400524181660) (lf 8523817079))) (node (node (node (lf 9463472261) (lf 9482770506746634698944) (lf 9463472261) (lf 9463472261)) (lf 56628540203047) (lf 1794253) (lf 1062975421309026468)) (node (node (lf 7674638256168252833928) (lf 3342661) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 51132995624981) (lf 1071986469458690218)) (node (node (lf 18143619751945) (lf 1835104) (lf 18143619751945) (lf 18143619751945)) (lf 2039961) (lf 8255168603) (lf 1080995317913796782)) (node (lf 14966841503) (lf 35738289045536) (lf 123710025195735) (lf 16577781975))) (node (node (node (lf 84122371432581) (lf 3326217) (lf 84122371432581) (lf 84122371432581)) (lf 1351817) (lf 14832738501) (lf 8781695141208057757862)) (node (node (lf 7748434236364146507923) (lf 3227987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215908654132681342992) (lf 990910679573102740) (lf 59930162339885)) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (lf 8389091373) (lf 51133398294557) (lf 141303419363565)) (node (lf 53330676293657) (lf 11953868503918762827780) (lf 53332622934096) (lf 8389615725))) (node (node (node (lf 95118293082253) (lf 3277079) (lf 95118293082253) (lf 95118293082253)) (lf 129205167055019) (lf 12396644407632368042000) (lf 136904835916005)) (node (node (lf 117108257235077) (lf 3244399) (lf 117108257235077) (lf 117108257235077)) (lf 16174686353) (lf 9076770979996205891734) (lf 139104127590605)) (node (node (lf 6241394717) (lf 139652339056726) (lf 6241394717) (lf 6241394717)) (lf 69823350956087) (lf 139103322218715) (lf 974931)) (node (lf 123705863905425) (lf 1026937276696404100) (lf 9445746397716005126304) (lf 572024230804963390)))) (node (node (node (node (lf 1335429) (lf 141304358904001) (lf 1335429) (lf 1335429)) (lf 1315075282931302404) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 5435957257) (lf 3326257) (lf 5435957257) (lf 5435957257)) (lf 8707655931444491223180) (lf 6107619411) (lf 1925227)) (node (node (lf 118208171548823) (lf 105564659515436) (lf 118208171548823) (lf 118208171548823)) (lf 279253416822489110) (lf 9150593986187843240136) (lf 13503521126143666995246)) (node (lf 6375596055) (lf 105015911309471) (lf 53332690034775) (lf 8523800679))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (lf 12282290339) (lf 1679437) (lf 61029808136231)) (node (node (lf 3422724115) (lf 3293511) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 50583239802900) (lf 62129722712109)) (node (node (lf 17593863929864) (lf 2031736) (lf 17593863929864) (lf 17593863929864)) (lf 105015911276715) (lf 14967087323) (lf 1974385)) (node (lf 53328528793629) (lf 141300197744801) (lf 140202833862815) (lf 2039929))) (node (node (node (lf 13490004101) (lf 3244303) (lf 13490004101) (lf 13490004101)) (lf 1044931881714614408) (lf 14832738445) (lf 1908841)) (node (node (lf 46731190509587) (lf 3195229) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849709) (lf 531476438915366982) (lf 132507057873125)) (node (node (lf 120409073885339) (lf 116561118134336) (lf 120409073885339) (lf 120409073885339)) (lf 8389140509) (lf 53332555767837) (lf 141303419363505)) (node (lf 87046201075363972919820304) (lf 125907840344261) (lf 53332488618016) (lf 141304224653533))) (node (node (node (lf 112710479093893) (lf 3277083) (lf 112710479093893) (lf 112710479093893)) (lf 1053944579064422562) (lf 114912724066449) (lf 132506789404873)) (node (node (lf 954846693886673028) (lf 3252619) (lf 954846693886673028) (lf 954846693886673028)) (lf 3691405347) (lf 119311441764553) (lf 9298240007368016167116)) (node (node (lf 88521223397517) (lf 138553766936676) (lf 88521223397517) (lf 88521223397517)) (lf 34638576148511) (lf 139103053766813) (lf 1007667)) (node (lf 2617548835) (lf 179226167279687) (lf 6913040483) (lf 141304358887647)))) (node (node (node (node (lf 872488965) (lf 141304224686305) (lf 872488965) (lf 872488965)) (lf 125905692565667) (lf 7969930299079227113608) (lf 486444291670442020)) (node (node (lf 2951695242168969035784) (lf 3277117) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1433647) (lf 14698586323) (lf 8255299691)) (node (node (lf 819742003801809042) (lf 131952938975276) (lf 819742003801809042) (lf 819742003801809042)) (lf 531458844581478422) (lf 9150593986187843141784) (lf 140203907735787)) (node (lf 10805829783) (lf 140200551833775) (lf 53332690001951) (lf 7986798647))) (node (node (node (lf 13221666949) (lf 3260675) (lf 13221666949) (lf 13221666949)) (lf 15503646887) (lf 6241755205) (lf 131407277777123)) (node (node (lf 3025491222364862709779) (lf 3244363) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1450033) (lf 119311307530437) (lf 68727060930661)) (node (node (lf 14563942553) (lf 105565330604086) (lf 14563942553) (lf 14563942553)) (lf 104466155454634) (lf 14967070875) (lf 62129856716849)) (node (lf 18143888220177) (lf 46734412161093) (lf 1008928926708973726) (lf 8389615707))) (node (node (node (lf 13490135177) (lf 3178773) (lf 13490135177) (lf 13490135177)) (lf 10994736874783114616866) (lf 53331750395977) (lf 66528037642343)) (node (node (lf 46731190509573) (lf 3211615) (lf 46731190509573) (lf 46731190509573)) (lf 12953460909) (lf 122610110882003) (lf 130307900350637)) (node (node (lf 837756402579759250) (lf 125357748158536) (lf 837756402579759250) (lf 837756402579759250)) (lf 1423205655862673436) (lf 68725718556749) (lf 9445818464107210014928)) (node (lf 123705863954585) (lf 125907571875973) (lf 141302345490649) (lf 16980476124))) (node (node (node (lf 918828891648401540) (lf 3227941) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315267629) (lf 132506252353737) (lf 15638257865)) (node (node (lf 30238247673875) (lf 94568200896536) (lf 30238247673875) (lf 30238247673875)) (lf 11289668611578869858322) (lf 136904298930391) (lf 9298226494919463764140)) (node (lf 720662262378037388) (lf 69823216672815) (lf 139103322218701) (lf 549504032302579762)) (node (lf 2886000675) (lf 14362935495) (lf 7181459491) (lf 1153061708850118878)))) (node (node (node (node (lf 4630618117) (lf 141303419248833) (lf 4630618117) (lf 4630618117)) (lf 125905692565637) (lf 8560262142083443753096) (lf 1062977070778040516)) (node (node (lf 14026940557) (lf 3178821) (lf 14026940557) (lf 14026940557)) (lf 4228243495) (lf 14698569875) (lf 15906726115)) (node (node (lf 1253401) (lf 1572928) (lf 1253401) (lf 1253401)) (lf 1499289) (lf 6241869907) (lf 140203907735727)) (node (lf 12819095707) (lf 1581121) (lf 69825364418591) (lf 16712130775))) (node (node (node (lf 40133852209157) (lf 3350935) (lf 40133852209157) (lf 40133852209157)) (lf 1450151) (lf 14027432133) (lf 127008828350631)) (node (node (lf 14161191059) (lf 3178833) (lf 14161191059) (lf 14161191059)) (lf 35737416605713) (lf 990910679573217476) (lf 68727060930605)) (node (node (lf 10404224882845128286226) (lf 131953610063926) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362559533) (lf 53332555817045) (lf 4169459615997977296944)) (node (lf 53328528777233) (lf 46734143692805) (lf 1843297) (lf 8523833403))) (node (node (node (lf 9887797112474236461060) (lf 3326229) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129204227498147) (lf 62128917192777) (lf 62129454227529)) (node (node (lf 117108257235091) (lf 3342687) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 122609976533143) (lf 132507057823917)) (node (node (lf 18143888236565) (lf 138552693194836) (lf 18143888236565) (lf 18143888236565)) (lf 35738356244511) (lf 105180088500219139439820828) (lf 9445818464106941382832)) (node (lf 123705863938201) (lf 125908377182341) (lf 141302345441441) (lf 69827243663423))) (node (node (node (lf 1302673) (lf 3211559) (lf 1302673) (lf 1302673)) (lf 3984712917445207425036) (lf 1080987069898653896) (lf 136904835899593)) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (lf 12550824099) (lf 123709622493385) (lf 69826572574827)) (node (lf 990879889489035404) (lf 106115691405471) (lf 121510330736797) (lf 1859795)) (node (lf 11476967587) (lf 44535120453701) (lf 15772475619) (lf 1148553160883421374))))) (node (node (node (node (node (lf 286739) (lf 141304358969585) (lf 286739) (lf 286739)) (lf 1351717) (lf 468414498119122952) (lf 59930162520133)) (node (node (lf 1140957193) (lf 3326251) (lf 1140957193) (lf 1140957193)) (lf 130303739125901) (lf 5839167571) (lf 16175145161)) (node (node (lf 10256777044239291965458) (lf 138548935098396) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 34638307680279) (lf 136904298930377) (lf 69826438324327)) (node (lf 2080595991) (lf 140200686117039) (lf 9298167940976811278492) (lf 8121147495))) (node (node (node (lf 10000343173) (lf 9482770504547611443392) (lf 10000343173) (lf 10000343173)) (lf 1324087980348203042) (lf 1925325) (lf 1062977070777794724)) (node (node (lf 1204243) (lf 3162439) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 46734814781461) (lf 1941613)) (node (node (lf 17593863946260) (lf 1867876) (lf 17593863946260) (lf 17593863946260)) (lf 136352328237208) (lf 6376087579) (lf 1144046262788374702)) (node (lf 1318945) (lf 12953575601) (lf 140202833862875) (lf 16577781943))) (node (node (node (lf 9731907717) (lf 3178765) (lf 9731907717) (lf 9731907717)) (lf 1908901) (lf 15906480325) (lf 9076843046387410583718)) (node (node (lf 1220629) (lf 3277139) (lf 1220629) (lf 1220629)) (lf 11216124826914795126800) (lf 1761367) (lf 68726792233005)) (node (node (lf 120407194837147) (lf 131953878499386) (lf 120407194837147) (lf 120407194837147)) (lf 8389091357) (lf 68725718605853) (lf 132507192107217)) (node (lf 53330676293649) (lf 11953940561512800755716) (lf 436900847076114464) (lf 8389615709))) (node (node (node (lf 112710479126669) (lf 3326231) (lf 112710479126669) (lf 112710479126669)) (lf 129205167022243) (lf 12396716465226405969936) (lf 128108608659657)) (node (node (lf 117108525670533) (lf 3285391) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607889) (lf 9076798002144061472918) (lf 139104127590573)) (node (node (lf 6241361941) (lf 131956428636256) (lf 6241361941) (lf 6241361941)) (lf 69823350956079) (lf 123709890977949) (lf 974899)) (node (lf 123708011454609) (lf 1026937276964839556) (lf 9445746397715736690848) (lf 572024230268092478)))) (node (node (node (node (lf 1335443) (lf 141304358772929) (lf 1335443) (lf 1335443)) (lf 10773348923200854310916) (lf 128107668906183) (lf 486445941139456068)) (node (node (lf 3288604689) (lf 3309875) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907596) (lf 5839151123) (lf 7449976939)) (node (node (lf 118208171532435) (lf 109962706092076) (lf 118208171532435) (lf 118208171532435)) (lf 531458844581576742) (lf 8265118743802991411352) (lf 13503584177088541573166)) (node (lf 6375858207) (lf 140200551866551) (lf 69825498701915) (lf 8523800663))) (node (node (node (lf 11074117765) (lf 3195139) (lf 11074117765) (lf 11074117765)) (lf 15503515811) (lf 5436448837) (lf 4353927054535982596166)) (node (node (lf 5570207763) (lf 3342663) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 46734747664404) (lf 68726792478821)) (node (node (lf 88520954929301) (lf 2064508) (lf 88520954929301) (lf 88520954929301)) (lf 105015911276699) (lf 14832853203) (lf 62129856946257)) (node (lf 35736342749209) (lf 17248559265) (lf 140202699612375) (lf 1153058410315186392))) (node (node (node (lf 10268844169) (lf 3260687) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 15906480269) (lf 62129454243941)) (node (node (lf 15944596496389) (lf 3244381) (lf 15944596496389) (lf 15944596496389)) (lf 12953460911) (lf 531476438915366934) (lf 139104396091627)) (node (node (lf 102815008776339) (lf 117660629778496) (lf 102815008776339) (lf 102815008776339)) (lf 8388976669) (lf 68725987057741) (lf 141303419347153)) (node (lf 88521357631641) (lf 112713432342661) (lf 123710025212113) (lf 140754468831452))) (node (node (node (lf 112711552835717) (lf 3326235) (lf 112711552835717) (lf 112711552835717)) (lf 1417261) (lf 132506252353741) (lf 16175145191)) (node (node (lf 954848893111279748) (lf 3187075) (lf 954848893111279748) (lf 954848893111279748)) (lf 3691405331) (lf 136903762043093) (lf 9298240007368016167084)) (node (node (lf 121506840682651) (lf 131956831289446) (lf 121506840682651) (lf 121506840682651)) (lf 69823216705591) (lf 123709890928845) (lf 811091)) (node (lf 2885984291) (lf 179227241021511) (lf 7181475939) (lf 141304358887615)))) (node (node (node (node (lf 1409359877) (lf 141304224686273) (lf 1409359877) (lf 1409359877)) (lf 11611185285) (lf 8560226109437932765320) (lf 486445941139210276)) (node (node (lf 9731940489) (lf 3326269) (lf 9731940489) (lf 9731940489)) (lf 3288719399) (lf 14295916691) (lf 7449960491)) (node (node (lf 963857191877664914) (lf 138550008840236) (lf 963857191877664914) (lf 963857191877664914)) (lf 4353710854812276670486) (lf 9150593986187708924056) (lf 132507192090799)) (node (lf 12819112095) (lf 140200551833759) (lf 69825498701855) (lf 7986667575))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (lf 1035927981531652258) (lf 7315628109) (lf 131407277777095)) (node (node (lf 10134659219) (lf 3260747) (lf 10134659219) (lf 10134659219)) (lf 35737416622125) (lf 121510330785989) (lf 62129722662989)) (node (node (lf 14563877001) (lf 109963377180726) (lf 14563877001) (lf 14563877001)) (lf 104466155454618) (lf 14698569883) (lf 62129722499121)) (node (lf 35736342732825) (lf 55530505183301) (lf 1144037465621479582) (lf 8389615675))) (node (node (node (lf 900803498022609028) (lf 3195157) (lf 900803498022609028) (lf 900803498022609028)) (lf 102816082665643) (lf 62127843418185) (lf 62129454243913)) (node (node (lf 10182728842672787832836) (lf 3244383) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879686289) (lf 122610110881943) (lf 139104127639725)) (node (node (lf 981871590655615122) (lf 131954818023496) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 51132995575837) (lf 9445818464107210014896)) (node (lf 123708011454623) (lf 125908377247941) (lf 141302345490641) (lf 140754468831452))) (node (node (node (lf 253969) (lf 3260709) (lf 253969) (lf 253969)) (lf 3020201997) (lf 123709085524113) (lf 136905372803301)) (node (node (lf 47830433718291) (lf 1245208) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 123709622509721) (lf 9298240007367613317292)) (node (lf 990879889489084564) (lf 69823216672799) (lf 123709890863261) (lf 2023651)) (node (lf 3422871587) (lf 15436677319) (lf 15504023779) (lf 1153061708850118846)))) (node (node (node (node (lf 2483200005) (lf 9482770506747171700960) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 745549) (lf 1062977070778040484)) (node (node (lf 14026940553) (lf 3195205) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 981902380739747986) (lf 15906726059)) (node (node (lf 18143619768341) (lf 1638472) (lf 18143619768341) (lf 18143619768341)) (lf 2039991) (lf 8255152219) (lf 140203773485287)) (node (lf 14966579355) (lf 4362592305) (lf 12913153249393756520478) (lf 17114783975))) (node (node (node (lf 40133852274697) (lf 3178761) (lf 40133852274697) (lf 40133852274697)) (lf 15637815463) (lf 14832771277) (lf 131407143297191)) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 990910679573217428) (lf 62129722466349)) (node (node (lf 10404368998033204142098) (lf 138550679928886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362559517) (lf 68725987057755) (lf 508967238280806448)) (node (lf 53330676293661) (lf 55530236715013) (lf 53332690051105) (lf 8255266875))) (node (node (node (lf 9887797121270329483268) (lf 3162391) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167038635) (lf 53331750363153) (lf 66527500738633)) (node (node (lf 117108525670547) (lf 3178861) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833297) (lf 9076798002144061571270) (lf 139104396091597)) (node (node (lf 2214830107) (lf 125358687682646) (lf 2214830107) (lf 2214830107)) (lf 69823350956091) (lf 105181121531399715726917660) (lf 9445818463007429755056)) (node (lf 106113677893777) (lf 1026937276964864197) (lf 9445746397716005191888) (lf 69826438225983))) (node (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (lf 97318390292645) (lf 1008921229187940496) (lf 16712016101)) (node (node (lf 30238650327059) (lf 136349643374616) (lf 30238650327059) (lf 30238650327059)) (lf 12550824083) (lf 136904298930389) (lf 62129856929839)) (node (lf 1302559) (lf 140200686117051) (lf 139103053717661) (lf 1859763)) (node (lf 12013838499) (lf 40136939708425) (lf 15504007331) (lf 141304359002361))))) (node (node (node (node (node (lf 141839281831940) (lf 141304358969569) (lf 141839281831940) (lf 141839281831940)) (lf 55528357404707) (lf 468418346611163144) (lf 55531981545509)) (node (node (lf 2214731785) (lf 3178801) (lf 2214731785) (lf 2214731785)) (lf 792728653582860428) (lf 6107603027) (lf 16712016073)) (node (node (lf 87421443301523) (lf 1409068) (lf 87421443301523) (lf 87421443301523)) (lf 30239992635415) (lf 123709622395033) (lf 69826438324271)) (node (lf 6375596059) (lf 140200686117023) (lf 9298154428528259072156) (lf 8121147479))) (node (node (node (lf 11074084997) (lf 9482761497348356702400) (lf 11074084997) (lf 11074084997)) (lf 1324114368627269666) (lf 1925339) (lf 1892455)) (node (node (lf 1543675923) (lf 3211591) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 51132995510293) (lf 62129722712165)) (node (node (lf 13745371906056) (lf 1884262) (lf 13745371906056) (lf 13745371906056)) (lf 1531963) (lf 6107586587) (lf 1144046262788341934)) (node (lf 18144022470681) (lf 12953575585) (lf 140202833862871) (lf 16577650871))) (node (node (node (lf 10268778629) (lf 3162383) (lf 10268778629) (lf 10268778629)) (lf 1908913) (lf 13758931085) (lf 9076870068535266164902)) (node (node (lf 15944596496403) (lf 3342675) (lf 15944596496403) (lf 15944596496403)) (lf 11879702701) (lf 47834326425623) (lf 110016824881924623630434348)) (node (node (lf 102814874558611) (lf 138550948364346) (lf 102814874558611) (lf 102814874558611)) (lf 4362444829) (lf 53332555767885) (lf 132507192107185)) (node (lf 87045020344130017658339344) (lf 11953940565911115702276) (lf 53332622934048) (lf 8389501021))) (node (node (node (lf 112711552868493) (lf 3195163) (lf 112711552868493) (lf 112711552868493)) (lf 837765199746654370) (lf 12396716473473078755344) (lf 15638257893)) (node (node (lf 702645114753925252) (lf 3309935) (lf 702645114753925252) (lf 702645114753925252)) (lf 1466419) (lf 9076798001593970114710) (lf 130307497500845)) (node (node (lf 3394345040695296950284) (lf 126459138850916) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 69823350956063) (lf 139103053766869) (lf 1007715)) (node (lf 8265006124671624741008) (lf 1630279) (lf 9445746396616225063072) (lf 572022031244836926)))) (node (node (node (node (lf 10872832132) (lf 141304224751857) (lf 10872832132) (lf 10872832132)) (lf 11611185315) (lf 119310502109321) (lf 486445941139456036)) (node (node (lf 5436088337) (lf 3195197) (lf 5436088337) (lf 5436088337)) (lf 1062944631225090188) (lf 12470404365078758055954) (lf 8255283307)) (node (node (lf 118209782145171) (lf 125355869110316) (lf 118209782145171) (lf 118209782145171)) (lf 531458844581576726) (lf 9150593986187843240088) (lf 13503584176538450182190)) (node (lf 3468267126628559306774) (lf 140200551866543) (lf 53332690034719) (lf 8523800631))) (node (node (node (lf 13221601413) (lf 3227907) (lf 13221601413) (lf 13221601413)) (lf 12282355879) (lf 6241787981) (lf 4353927054535982596134)) (node (node (lf 3422740499) (lf 3162443) (lf 3422740499) (lf 3422740499)) (lf 16040583343) (lf 414377900465750036) (lf 59930565189677)) (node (node (lf 14563877015) (lf 2080894) (lf 14563877015) (lf 14563877015)) (lf 105015911211163) (lf 14832853147) (lf 62129856946225)) (node (lf 53328528793625) (lf 1153027620231053472) (lf 140202699612319) (lf 8523849851))) (node (node (node (lf 110511187435657) (lf 3293455) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861283) (lf 8707854109071898083468) (lf 66527500755045)) (node (node (lf 46731190542357) (lf 3277149) (lf 46731190542357) (lf 46731190542357)) (lf 16174686383) (lf 531472590289027094) (lf 132507057873069)) (node (node (lf 120409073901723) (lf 136352327729216) (lf 120409073901723) (lf 120409073901723)) (lf 1423172670513840156) (lf 53332555702301) (lf 141303419314385)) (node (lf 106113677910173) (lf 125908377215173) (lf 141302345490653) (lf 17181941996))) (node (node (node (lf 112711552966797) (lf 3178785) (lf 112711552966797) (lf 112711552966797)) (lf 3020251173) (lf 123709085556881) (lf 136904835915977)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 119311441764505) (lf 8855504637150434525356)) (node (node (lf 86322065875085) (lf 138554572243056) (lf 86322065875085) (lf 86322065875085)) (lf 69823216705583) (lf 139103322218709) (lf 811059)) (node (lf 3422855203) (lf 179227241136199) (lf 6778806307) (lf 141304358756543)))) (node (node (node (node (lf 2483101701) (lf 141304224555201) (lf 2483101701) (lf 2483101701)) (lf 15369347237) (lf 8560262138234951729288) (lf 130307497681093)) (node (node (lf 10805715085) (lf 3277119) (lf 10805715085) (lf 10805715085)) (lf 4228259887) (lf 14698602707) (lf 4501501009324950700074)) (node (node (lf 963870386419859607) (lf 1490998) (lf 963870386419859607) (lf 963870386419859607)) (lf 9076653868811560468630) (lf 1794139) (lf 140203907735783)) (node (lf 14966595743) (lf 7084410014100092207262) (lf 69825364451415) (lf 17114800375))) (node (node (node (lf 7231862348606289805445) (lf 3293443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368229) (lf 7315496973) (lf 131407143526599)) (node (node (lf 10403094675) (lf 3293515) (lf 10403094675) (lf 10403094675)) (lf 62125695688749) (lf 121510599237829) (lf 62129722662957)) (node (node (lf 7969714099905612644488) (lf 116560447045686) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104466155389082) (lf 999920078253867162) (lf 508967238281003088)) (node (lf 53328528777241) (lf 42336097181701) (lf 1144037465621446814) (lf 8523833451))) (node (node (node (lf 1155085) (lf 3227925) (lf 1155085) (lf 1155085)) (lf 129204361732267) (lf 62128917192781) (lf 66527500755017)) (node (node (lf 10182981046450943836164) (lf 3277151) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16174686381) (lf 122609976631447) (lf 139104396091621)) (node (node (lf 981886983952621714) (lf 138551887888456) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356244535) (lf 68725718556701) (lf 8892402629997261095088)) (node (lf 88521223381137) (lf 117111747289221) (lf 123710025113761) (lf 2089087))) (node (node (node (lf 385055) (lf 3309861) (lf 385055) (lf 385055)) (lf 7315234853) (lf 132505178546321) (lf 132506789388489)) (node (node (lf 30238650343447) (lf 100065759117336) (lf 30238650343447) (lf 30238650343447)) (lf 12282388643) (lf 136903762043081) (lf 1957999)) (node (lf 990879889489084556) (lf 96114251527134608856825886) (lf 139103322218653) (lf 2023635)) (node (lf 6644097059) (lf 15436792007) (lf 15772459235) (lf 1153061708849987774)))) (node (node (node (node (lf 4630683653) (lf 9482770506747171700928) (lf 4630683653) (lf 4630683653)) (lf 30239724199971) (lf 876635) (lf 8707908163813707907236)) (node (node (lf 11879587985) (lf 3227973) (lf 11879587985) (lf 11879587985)) (lf 7449600047) (lf 1744981) (lf 16040943787)) (node (node (lf 13745439023113) (lf 1736788) (lf 13745439023113) (lf 13745439023113)) (lf 1581209) (lf 6241869851) (lf 140203773485231)) (node (lf 12819095703) (lf 4362592289) (lf 12913288357932669026334) (lf 17114783959))) (node (node (node (lf 1188963496839159812) (lf 3211529) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1368201) (lf 15906513101) (lf 9076870068535266394310)) (node (node (lf 12013756563) (lf 3244369) (lf 12013756563) (lf 12013756563)) (lf 62125695672337) (lf 972894631594852500) (lf 68726792429645)) (node (node (lf 10404369013426501156891) (lf 105565599039546) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389140539) (lf 53332555816989) (lf 508967238012370992)) (node (lf 35736342700049) (lf 55531042086981) (lf 53332689952801) (lf 8255135803))) (node (node (node (lf 86321394720901) (lf 3211543) (lf 86321394720901) (lf 86321394720901)) (lf 102816082649251) (lf 62127843385361) (lf 66528037642313)) (node (node (lf 86321931657349) (lf 3309933) (lf 86321931657349) (lf 86321931657349)) (lf 12953460881) (lf 8191327264458147414166) (lf 139104396091565)) (node (node (lf 6241361947) (lf 131955757547606) (lf 6241361947) (lf 6241361947)) (lf 35738356211759) (lf 105181121517887267174711324) (lf 1007735)) (node (lf 123705863938193) (lf 954875284611965060) (lf 8302034753247350751392) (lf 572024230805094494))) (node (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (lf 97318390292621) (lf 1080978823225868432) (lf 15638241481)) (node (node (lf 47832446984211) (lf 138548666662936) (lf 47832446984211) (lf 47832446984211)) (lf 837769598262853778) (lf 123709622493337) (lf 69826572574823)) (node (lf 2214846487) (lf 106115691372719) (lf 139103053652125) (lf 1728691)) (node (lf 11476983971) (lf 44535120437257) (lf 15772442787) (lf 141304359002353))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d0e1c68b42933f0a944cf4adb85522b6a5a5c7a307e218fa5a4c485168f03ec2664ab587e22ad2426c84d00f1293e0038a4f10bd2d1637b87fa96871e843fd4a058cce28125a0c7750c452cfe2fa861c967b08c415849c78842271c4694b3b91de0084416c82d000d2ce63d789f0966f096c1444b358dee18ba599c5890ff527c62a487c8813f027c4f84b318bf2080a597c2dd05960202596c25906652cae1d884a896530b5404048b188421c2c45888ef11c12c9e1978286964b162426e4b238a561fda590c44908960a3258fc77b0d452c7617a8b1b84ba0cca58cc7af0f912c5e04189c8962b1b6c3124b138d321a743fa8b118ef20cca587c06313292c362cd859713912c2e25284a890df21bc03c41c780f2071c437c84711da21ba272c6db042e189226fc4df0eee139244bc7a307e213921bbc377112e01e2426c8e510992c261f38414960f14bc19a4b0580c605ca581c6e10eb12c061aa83ae95ff19ac38b875a95fb01440514afb8072106257cc0ef062112963b684a50c212bde08484e095eb085c502461f842e17d430f4af38dee1d6a4dac52d0a5613721c0c6f713690dfe1c0837f01010b3616f82cc872b0e4c1ca808095e301340514587884a161a577c67915db1b2c575c5f70c392ba63b484a895cf12142674ae5884e1602571c45b0e812b8611887210c812b7e07784e095bb03bc2c484e095b71a7c1344ad98432187256bc20f04b20a1a56ac25904052b4e245858b09952b463d787e2959f018c0eb817a905323b44148006913f23ac44f4acd81f6049a420c8eb10812b2e1f384ca95931e742fe8780958f1b743e648b991721082562c53915871a943e94ac18eee12ea55fc57d09792af624884eb09792aee2b38536957311742034ab78d3e1d5a55ac053082d2ace2a484aa95631da42554aaf81ee03cc4184a8f87722a3a556c45b08112aae07d8795061d2aa61f48630954f0b641648080910f0b0c4438078954b06dc2e54aa38ce21eb2424c84900f12a861f48a9f8bd618b254ec19d02ad19be33787ac953701bc1474a99887e10f43ea4a97890a12aa54ac6610c392a4e22d85ca916722cc2104a91890a12a2547c5eb0c192a361dc865b0c292a2e0e1812495130ee4543c9e70c212a161dc89ea9507152c540c3b9096129fe10b861c94fb0b843ae4a7b8dd21f5245ac8cf106b108441a88b494f301bc148498f8bee263c3e64a7787a6188253ac25d051d298e2fa866714c529ce2fa87a307e219943224a6d8ace29b244bc84d11ca225a538c09f010129be1ea84ba94db124c2604a6b8bea0f3c332862094d308641ed862094cf168c24b84dc94cb124c25d4a6384221872530c2cf0101297e3658a5d8bee186a52dc0e3097d296602483d1082d295e342875c915f00ac017813709b6104a168c2e505a20202415c82b115e108252ac5eb0c1d294e187830d01fe088c528c2211061293e477882c949b0b04525c4610e8129261fb867307e5291e19a85330ff5291604480870745290e34686910c1929060ce85330b691f9e24284cc8fcb101404584008ebf1f9c3af87e4947f1d943b587e2947b1e3c1b6830e9477204c4f74a399456020451bc14307160cd2515c255145528d61e7861a94671bfc39b4a3187e2139a517c363074528b6458842094570e241994a298b561fda513c33b128d28961c783910101288e4008a218b4e1e7c3fb4a1f84b20ce250ec3550669286e070857d092212f24f9c37913e528662c887e294170cd419c81951415285e34087ac942b1dec25e4a138a9212c2508c5490b95283e4ac88f4941b1b7c3ff87ce94170a9c0404a098bea186a503c6e50c3928162fa862094071b5c30e4a01888a110c3e649ff93d624824fec3f10f46138a4fdc7750c3927e61e7862093ef08a412549f58bd6193c30849f386f602024f8c2a1032a0202166c2cd010127be36f87ce93db124c25e49dd8ef617e44ee84be93d7121425649e9867a2462433c8ef10cd279e3b684ac93cb1b943e749e3842e19fc12549e18a9612c24efc47308312566191892a8a131424281895893bb036c00749db892a030a4ecc9d511e9275e170875493ab0c7c48d49d385c21d6a4e8c7990cc61eb242ec8ed10b9273e0ce8154939b0db43f149cb8e021be44e4c079084221244e3c8ef116112ce3bd84b30c4127162b884bc938715f43e849c18ade12f24dfc49109c526f62a581bd0b8d26ee2fa86670c8126e60cc80bd022526de2c885c6936b16243ef49b3892213824d8c57d0fa526be24884dc935b036c24a84bc935712142ab84aa935300e409449a780f2010442388ed107926960a183349347018c1484851915a20ee03c883b10a126862a885c6933f07fc11a499d843a092a4cdc2db075d266633a86db0c39265e341875c932b0a4414681fb04d5264e23c85e29323126c3c04831800e01e441688ef109120be0038831105d263e2b185730851263603d807d072d262e0038421105e23ac4594587884e161a4c4c47905c61d6a41cc007107620e204ec09d0495261e16b8754930b01e41628887908e23b4443498383be07440404981877212a24bfc1fb001d25f63ca80fb099d25ee11187010c5d25e6080859306c225de2668771061d25d622b854f0b9525ce29f858b0b8d25b61e784ba92cf25b44b3865312d125b632c864f12d9) (q (ReplayFast.packedGroup 6 0x32963dc87de99470f4452d4b6d88c22db2650c0fb15561dc42664c9f8cea186c21d875d0ea60a8c3944c9d8d022dca64dc3e709a1326601a83de992f1fcc2c485c8992b1adc39c4c938ace1f42076c0cf150503a6074800901d92dce3cd8b72992314143d64c8f9022313a646c97b155d322e2b38c78991306dc0924c878dae1f3a642c4430c49320e3fe87f4990315bc40887d095471e645514c7f8bea191263ec0ef0b122d4a63dc77f097931e62bc8428940719e45014c778a0612fa49ec9310f6a24f263ac33f123131ce3cd84ed135d31be1528c6e965b0bec5964c7185fa051c19a4c6f83fe09a2530c2e314c131b61f58c6b915222ca56ec12515ba171a634c1930225319e239841a98cb12ec631c4bd00660f82630c76b0fc1317e245848d13153176132820298b70bdc17c800e98b30bac176882c98af0f0c44e883e96070b742388b0298ab0f3c310877b097d314e38f87f498a31e342c887de961f1c4c5874c4f8f3613cc3d64c4d8c1a1db42544c4b903211cc28285e6989311840e08a10988f1a443b94c458e821ce44e5c46108ae272a621c36d17390dae1b58369106d310636c86cb085130fe0bf818b0b8d23b617788ec85e30bc42448772987b17b43064c3b85d203dc6064c398e261fca61bc0d1105d30d64598c338bde20ba60dc5a718352f1e4618bf3178e2722618c2e911bd30be19f891a985b0db43f048df86da0ca2210c42111bd30ae046812a9853121c2544c278e0e1f82612c1af01ee04a2611c5890d3e1fea45ac6fb0fc1156e45a855a9843154c60fc6b90f9130760c481850651306e27885e094631e8c5184c198df218b260bc5f9001d305633b83de98271da43de87bf17b622e2608c069006d303e037844e981b0dac1874bc597722f1435a88c298170324078812498131bdc3514c078b121f8a601c6d70f9930066018c00980b1ba42144c038dc610a2600cb7912d12ffe49486d712492f8636f8be097fb1e1c3f3491392261b5c4874bfb920e2fe637486d508512fde3c4891697eb2fcc55788490b2a06bc0c74bf386ea0dcc4244bf1831204925f7c1bb0b952e363a08b8d08c221225f6cbdb0ab92fae416882f10921bf44594be985321f825f3c53b0b8d2f9640087ff12c92f8e217842d09612f86372896897bf0bbc47683c497bb115c2a385c297b712ac21984ac8abb20d4467855c91932f34423884d1192235c2ce848513d612ac219855c97b320b443d4bd7979a16725eac92f1006246a5e9c6e50fa52f463dd818306e204925e7c1ad031604925e6c4870a3212aa5e5c4870a7616342944a4f890a1224527810486e31eec0c58370830706040c187e2839721bc0e54bc98f7616541b84b8d8e821ce422b8b8c86df1eec1b78bc78e061f825e2cbb90c2a0efc4614bc38dee19025e0c6b511652efe1ae87e297330d745cc4bbd8dfe1e2c3ef40eb816e03aa5ddc5c90e661d7a5dcc6a70bda183a5dbc4870a7612aa5dac6fb17671a9c39c437186e21f8a5d8c3b1089d2ebe1e586650c352eb636887d2975712145cf4ba986ca0d9c41b4ba788ca20ac45d4ba58a0a24725d1c6e30da210a25d0c6990e45240e0e181b512052e7e067854b09552e763dd8a18973717d4331861c97331eec5c34b978c7e19141568724972b20e45c9c53b0a8e22e25c8c4510bc52e3e22e845316fd2e3637d88c2971717d43a0873f0d4a1bdc30d863f07622e261f3840094331e3450c4b878f161bfc3f04b85906e22a41f64b838bd618c25c0c6df0fa92dfe2c6859513912df60e0812a96f7122407980b296f31b742144b77891212aa5bac6b715192dbe26f84e30fd62dba5b9c4f70f592dc603c88e70e152dbe3bd863e96db115c4e44b6b8b120f9c26f466f8f3219ba5b4c3f10c7e2d9e3bd84dc90d321a409e4b65877612c2428c85107dd2d8e15e87408cd31e6440786690f592d863c7830c96bf066405e811896bb018c14341318262092a5adc83b11b52d6638e85fb0d452d5e17e8b55963610a25a9c4df09c21e8c1fa4b518bee1e02462c2fd11892d3e027847701452d36224844509812d26463833491cb0bd41c6833285b3011405142c985920b644724a2d8bda1dca477c779066923b62f7877291d70bf44ed410785fa1254083814d018523964f9808102860cda465c52f1196236617d833891a31dfc26048cb801e231c17e83388c87190c3ba8646918f054400748c585f6003a106c829105e21c445986bf041922be27c88ae91331e545a4489591322252445c8991115221644c8884910322644404879913221e2436c89910d9219644c886490b7226442d48439132210a210c8d9084101e646c8078800f236400348ab91b222aa419c8e51065228647288a090eb239443a448f91d6123a43ec8eb10f921ce475887290c323ac430485791d6215a454c8eb1151230e4778a2c905b23bc41648b791de232a44ec8ef1139223e477888e90ab23bc42a484791da211a452c8ed11a1223647688a4891f230c247484f918e123a425c8c5091d108645b842085e722341794079909e01e2423c84700f120de4258078800f20dc00348339066001a529c79114a522be01188ae94730bd451c49798f2a25e24bdc79312f52b863ce8ae08c3f199c30f4abb89262aea52cc50314b129d636a8a7494ab193c52a4a2b85ea28aa51ec2e91479) (ReplayFast.packedGroup 6 0x1e9c4d74df38fae0e626f8c2ed01e60c426f7c56b085137b639c81990e6d37ae190891a9bd320446e64de78a0a13cc1f94d3d924a34f44934de5965e1b8414643138ed60c32185c3130eca0c2a6f1c78d1241378622481769bbf1dbc3b0830c964b332c5de83e716492b561168ad485570aac5964ddd851a0a1c35288d9840a183a155c2ab054223640cd8b2896bb1ebc50c4a1f943e0e8a46cc25911b1287e0e188f4855709640058a1f05f6083c56b8b5d00de10a42ff88d90556066c0404ddb92522e1c4934dd98d6618526ebc3c90af612ea6eac3d101ca12fa6e9c7fd1ba31f3c22487d09b9f05d40bc809700e52d861b68b6095cb10945724a1f8296231450f4b7781922dda396c7b90b1a1f7c39685c286f30de419b4dcd8aee1f426e5cc6d0c5937263ad843f0ea9371e38987589b8b19746e1c3b91a3937060a581769b7f0b841d74dbd8d9a1f526ddc069052136e63f1829f0fbd36de03c88e69b6b0de46d9c26306653056311861d088630526d8c255050d36be0a583349b5b1a741994dab8ad61f426d4c7cf1a1a369e2b58d229b4b1b343e74af789322bda6d1c84d10c60412437c8431159072643781c89b430d543fb4ad585f617f41078ad49b3f354c25e4d4f892226bc66281a11a9e00240894d8d8672068c6c64bc3843a2f0a6cec6e10d9e10a26cdc25d0d9e1c443514d99829614da6cbcd870f59327e2b387cc978f1e3c5e344db80fa136a5cbc799172d317636c8c9e96f703245bd49c18922270237ac5ff18b91bb637684250de90e063d183809abb1e346ae49778f2a25da650c795194132a63c88ca89ae71dec6b94a7f8cc229fa5b7c79d16dd2a863268aa09ad30d0c48c4a798dc229e25bdc2ed16f52cde3698b36951f19445474d4b8cfe352a54ac5f515291a0640c8680999f1e646674c5d85f631725e5c7b917952ebe2fa8bae9a1f1e9c6b44d0b8cd6342a5f0c6d71a1d244e5f089129b2b20545c0410781b6041a59bc213166d364e3ba802f005a188a6c8c775054e0abc3514c678a0e319a60cc487091220e445688b907d630626c7c80f13dd363615383989b17097419c4d89879e12fa6c3c797125d36160de8a92991303ec6444587923a34a449041998e6a066226dc72307ea11d42f285dd03be161a141c6d50fa9009e0308009006a009c13e8283066a028c227816d02a9135626d84d5082535060d185310b6907ee1bc833903f609a25a4c15105fa003400484271692350419c46558caa0fa4654cca9099d360e11987a518fd36065618738881b139c20684e098db16442c68c6c9aff19fc30d4d7d8d6e0adc39c4d7b879e297633f8a5c9af3039406ec0dd001d31fe3338c7e99331b443e74b978bea18fc5cb84250d3232626bbc5390fa535d6072800e9ae712ec25e8033016a003a6b8c77f09b935be2608d6d81ba2402694c6550dfe34a25c1c651170535ae1a4891a9ad3126408784e69acf0d244834d6588ba07142e54d6388ba17226b0c14702f12aa632885eb1551357e1da83bd131535762c88a190ed2132a6adc7af0fbd35661f4862c9aaf017c0b94d558fe6068c2d948eb828e23aa6a9c57b0ad210a26a8c34b1201353e25f84bd08860f826a6c1150669352e02583d3082935264968343120d045605e811487030fc45a5838109b9351e3c583650e121f826a2c5390fa1350e22283e49a830a9c1344d3f8e361fd269ec6b31a7134ee3c78bf3109216543f14d398bd619343074d378bd61934317419996da1ccc34b41158332045269ac0e10a06130a4e0c4e9138134ce2d287f69a6300a41f24d2f923634b61a5892c9a570864108800e9a530fa43c685910c5a1d9c3ef4d278f060d8c3f14a71832229c2692c6dd1a471b3421446478f4619cc1f8864685570a9c15582029a43126c05b85369a3f2ac43e44d1d895a346e3b6860c9a331dbc307453f8a7e16342e34d1788b6170a61ac5ed1869345629f858d0b85344e414889b0785344614c82950c5d343e3308a089a1b15fc36e87d29a0b07746824d0b8e2217ec5a54d098e2217ec3204d0787ce32da67fc56b19fd29e616b8a78847308e420a4d05839e0202681c4eb135d29fe2fa86db14fd3406044808b0e8133fe2bf842899fb1c5c3ce87f303461fd267dc08b010e172267cc6850eb533de028841499eb116c4d34cf3892213b425e4cf18f2e201c3d64cef8342044a676c79301f60fa42678771062133ae2d384dd09be1264089819f0fed2dbe1f88b6e99d3070c673c5490b8d33963b884ce98e71244276879b18e626fc66281a1097a14ac2da4ce38f2603ec1f48ae699c320646274cdf824e337606480d11059336e2fa85f90469285e2c9858b139114062808a1699b333243064cd786ca0d9c4e44cd58e061bec4e44cd388b619545194cd1836e2682667c6710c8d2b7629c80c515b9333632a83e9080d332e326878b0dfe2a7a550c78d0dfe2a82664c7670f91324634987728d031a046484cc787621832662c4e309ba0684661c0b50225330622183e4997f16fc39f4cbd970e1d9c3164cbb8e662db43db87e099332e6c64c861a80b7211c422805a9973116c2e44cad8f6e32b265bc485099532d651f830c99670d9415c83a297831a9c5e04cb1892212ea657c6ff170e1d7c3db8b7e995b1ee44e44cab9092223c1a94ca98eda18b2653c5670979))) (q (q (ReplayFast.packedGroup 6 0x3c8e245852898fb31f43f14e2b85561dfc2498495001e0ccc715825d08513c061998f0106713c862148bad121d3c7e22286ee9e3b17f478dc2fb0f013c6649689210f5e16446934f178b220d8c693876b0ed21edc3dc830d12f2132c3af85c9053a18ac22ccb6d0e1622c44748459107524561878c7d15a1242648a833f12110e6603e83989e2b159c722442188621082789c3d30c493c4632d8f0f87721002786ccd51e1732b43f04f098ebe1f8c3dc8cd49e0f1d7c3f1870317ba32b2782c4850912040a781cb6d0b953c060cd81549dff0bf44c84efd924e19a44944ee7901e369e68687d11b4e1f3a6f7c0d905fa051c638833904ba0954773817302ea01bc6f74efb85fa051c6c584289df32f4c2b5857f00d2086c53a84289977203c64348898b2a0b143ecc2950532318418642c5812201e465d888905891b1e2f5864f0b1a27d41dc83bf0fb21f845c38eb30e0a1b1c6e5c1c505760e8a3ecc7b70fb2372a56fc77915bd3bce1b187e3147e1d7c3b487b70f720c34751829d0a72170c2e384a9085a37f445c4e838ed61dbc17582ed1a321f84308868d1abd2b7e173877f15be0c3a44bc3f1112e03bc77940019aca0004424830f18b21dc47414ef7853a0c3277ac85f02053bce3d1830b061e08743b58a3f0fc2162437b8b669a83225c4fe8a410efe3502706c0df1c193b3e0248ece8d8f29544fa83bf084310843634d718ef235c2778c0d91cf137f60d88dfc9ddf2ba43f04eed805e0f8276ec9f51db939e617e81091cf1384e70983ec9dd71ebc6108cd49dd30bf473c4ee7832a0e62772c83310b2035276cc42d095100066b28c3f109220dc76c88610002040a771c3bf15223b8621a86149d2f052c74b4ebf811e0722046c08d1d7d3b7e25488b3003a122442b80d49dbb0ee430a8b0b0c2210d429d87670bda17bc6ef88b30fc20a7443e82269db71bdc10e86429d233a4c50c83ed0f6e1ee474888a70a8e230a73dc0691cf52dc6693875f0f6e2dc276cc82d18b2122418780a709553b5e3b987db0c5d35de6bb85c69dab0d8c1ae89309da70ee44fa4e79893239e2768c85510bd3b3e1e98c1184363042766c053079e19fc20b4ecb95b20f7c30d4abf81c22afa764c7d10f9e15ac5d14ead8bf63ab2763c18909993b1629a849c9d8727a44804ec1895a12ac1dc85391d4624926a0cd4106693a960a18ea49d130d1c3e887d31d12241a75fc0910b912f9e2c68be69d7b161c4944ebb867a240275cc82d10f6089275bc59112413ad61f484049ccf07347334eb38fc2351c3828b7e977f1eec5df4eb1843a18c24b2cdd11b4e2592757c6db165e0a42756c25d0d453aae1cf85c69d5332b43b94ea798a218a43b94ea5839a05ca751c7d30fa21b5c4124ea18b26134274fc3350666052c1328cff08521f446868824960b051c58280809d3b0c5c0ff83329d37241c74cc34712013a5e2b581749d2b037c0074d638376358a455c8ab10fd386e2e38e1b0a76230a749c591196d3a462c88a191aba2a442e187b70f720fb42168c6a9d1f1edc4594e8d888639fa745c7d10fa63a2636f88249acf359c4964e8792320cec4834e858afe01ac0bd4b0b87722c2c5404e83877612a2740c1b10b8d214e63a892c905320a44294e7f97c21b5c1ef803515292e5e6dc88b10fbd198e3318b969cfb124c6cc4e7b82f600dc2bf83dc9bc7378c4974e79828e030a73bc57f00ca05ea73ac5390b8d39ce06f804303ae04da738c3b10eae11442004a5b87b6296a57fc47715fd39be2d687fa9cdb0f6c735c21b0c45261e33689869cd316b43f94c1181be3042503c217140d286e2778a1a9ccf075c0404e658e422922731c753014302843aa4e61968a1cf25a8cb511c89013e02780809cbf19c434383f49cbb1d542ea8756959f2b3c51c4e2d892238b272dc8010fe529263248a490c81396616a86e91345395e08d832496d703bc5b54e558da2188a729c6670bea29a462d87809c9b1ffc3e849559c9a25a432e89549ca310cc2004e4f871a0bd418b4e4d8cbe19644a94905893e322c4824e4b9c8a1882724c17502f2064c04b81e69baf12442758dd69c8f11942e14e4587aa10a2721c3d50dce1892715c57b1c5539063e88dd11c7f159c2144e3d8072104a71dc0ef025138e61e884c29c6f0bd43c04e358ffe300a719c3950fee1fd42d8885d8e36020226dc4db010121160c4812880bb0174082885d1089353e2488d4f09c512d63bd84b50c4538c646d85a099df33bc26e4e2f8b9614642d04e2d8afa1f4c71284bb0dd20f8270fc4911c3d2b2617d8ac887b31b9c1ec4e2b81ca0f5c26143d984360f643124e29960e10a2014c215049600a401284c29c4f11143e94e25897600cc25e4e23806600bc0bc4e21958618326cdc5fb1b35387e275896c99c3125c6cc46758cea3382489c913122a1b6c4b74e1d879e130a70dc5c7085e1722482c95b1aa6241270ccac50b95385e00c89a69c2b0ec420a4bef88c22fba709c8391159384635989f090ef001c43b820a9c1f0fa42654e0d80d205e2705c3bf0c19382642c80d683f707ec19a4e07892a003a702c5911379380e66e88489c0315dc3ea424184820c5a6ffc39f0fc52d9e5b386489bfb071441d4dbb842a36ea5b0c2e916c1131e26386309bf713bc4d74df987520cd26fbc3b90c2933ae3cf8cea9beb) (ReplayFast.packedGroup 6 0x248c79a81c312562f9c3638929196639545ca835506c60d741b3891712320bd4199824d020a14e43e98ea30d4a249432c8a4d1a5104161b38363038632cc2e385cb16ee2a4c2c88461175221840828129024a00544d34b9587460b045dd46c792463cd40e1872b0d8e24040678b2b8a96278409580191dc91b1e4918f35038600045ca891d0d0a1b1c1aa836306ba245c48c82f518e20ccc19a8a41156e2cac490850f0b223a4c74f85c907ce003c228804b08312cae29c8e290d9a1f4a55bc2f5146e298434285c70b96164422889211c521b3455b46c7923a1cac49589230f820e8c59585391d4624943638e9112423c2c7458e868d8f2f9c52a86c704e617243af868d08413c2e342892b1e621f443e98d0d1d16249c36687430852191c5a5814b18de1df419c4b2b92460e8c159892b17ce1f0474085c70b9616242c8845112422cac49286c7124e342c71489190f760cec1624e2999c234342144ce18ad63382595c6850dae3a8c3ab857f0ad61bdc21487e114ba1da45954b95924624ac0e18f0b06aa0d8c1ae8365122e24645ca82f51256248c2e385cb06262e3c492868b1d4634347144f0b924624ac0e183a31e162e5629c8ea3124a0ee432e8611150e17bc2f680d101922e52785c2b30e5624ac4918e810b960c4c6b2845108a624945ff86791e5a1d5c48386f7056a3c2a79ac00111e93cc65618a549e5f1b5c3e94f198d0e2dca78bccd50e6d391e41d8b7f1182391a783c29b0c5d3bce37b87569ddf1b8c3e94ee58962172c095808b17c60ffc232804110862302770c82b107938363f08e0d0fc53b7667d81289d5728e416e89a29d1b0874744c03904953a0e6018e8d17c139ee36a825d051137062b58dc09cf30efc2584e558a8e115c2e54bbb99660e8c7868595177538362ca8cd49a8308d41254d29995a272466a85ed0d2d348e2bf8cbd8dd21f4a162c2c50fc132d63dc858d0fc5329e2198ee098c71ee42c68eab0fc5305e33d86250c3a0f4c60b4001800224ba4eec0e313b92afe55f8ae69823014c1e68036957f229c1f640018002248a521c6ff197924e6107822d049524d63b48bdb195924562fb8e548003000448d43998926329a106c65d148500061918399063624d418d8001073224e448b892b125a0d8c1a5890101c21ebc248834918ea359c73c82ab001e0044023821500d2296c01b892507620f4448e865d1a4e163448a87e10ede0bac1768e8314860834306493989de24d648b8f1912550e661918001063624d449c890113d20d1c4838e890ace15e421486d504ba1f3c41282d7051a0a241078215001e01c4083839916ad24e655f857d1386124c41287d31a1a348a49ac935000213bc18d8917124206f478b892a926b240400089c3104a15f407081331d161f4c6868e870d9a3a5c21442bb927624e4694893481fb318c6584001923e0c8c000831b13aa34b448b80fd12b20aec49040fd922e359c08d892d125624042a480fd18ea1dc41768ef1055612a40078ee50762011c608892496e3196c35b8b0b88b62d8a000c32300012a7e0a5856b1c19000648f800113a9217e3278a9e8627197458540fd86c60aec740888910be0d1c5b840019e4e000408d892b0576248407e83130a723a2a189c26d06c63a04189892516e21dac1768a3f0fc23b942c681bd05892dc61b188891d020c3442f81bd0a7e0e8c73d85ca86273a0413683631e5a3bcc480858d037a0e8c16285cb0fc239ec18942bb86c616445b88cb481fb0d8c49589071b96046c15d8edd0a8e3bbc4928eb3061a0c3c6a080a7091203f425683b11e0e249c3398ab49e0f17ac1118ea89a8303bc26289071d0e350449382211e5e0f0410489f49d670d8c3b58a3f1d66162444b89269dbb13141b189071b960d1c08d8e8110be0bb47728edd1249217e186885f061d3b963b882eb095612a41e08ee49dbb3a6c483833b1d923cc44128ea3140634342b585f708513a062ca8e80858b0e8c2e58299058939ee14a82c496e30d8c2c88f171e6e25e4749875f038a0fa414e8f0716e122260e283a30122172a000c91f13aa25647938f391e4e0d8c79a826d000224040de854b137a0e8c5f388890b95000627c891d098a3c9c1b18f350636046c796892507723b7400089191cf637ba000c65d07720d8c3dd8b611792349c3f081eb053a290c0008b8f17261024522883a9bdf0aac6f7800e9e5b1b9410b87d30ad615fc79684289e6b3c9c79a8f398a160fe44908f3786c616447488e930ebe28fc315830c9e6b3c9c27c895905770aec262836302363cd4483891d124a0ee476e820704123cbc24480a709593cd61b1830f147e16343b78907123a2494741865d07723cce13b860c9d072474492865d1d050aee74d84c50236056479982bb1ddf14e475142bb86c630fc15d885f061a1dc417582ed095212ac00f8f2e857707146b283a30576243242fc85f09561da478287e110c60a74426485f814e040c42f886310aa213406a829d003e3bba799c363098a0c2c187876b05d628fc3f08595053a046c751853900022472798c21904222464778800e9e5f20e4419882d10c6040c03b8075187e34ec3db8b929e5b17dc79689e49cf7011c10a80df1cf53cb650188249cf704cc73d4f2b842a092a76ec65d1db93ca610b89fa9e4f0c6c48b4db1858e36c2792c5911a2d)) (q (ReplayFast.packedGroup 6 0xd241a5836306aa1ebc3eb85270736207c0038901120e245c1558b1d05ea36bc214857500de0e741cf898f040a085c11b82151a7a003c3d28d61016a0c5a4c7cb1d05ea36bc214806f0aea263c49382330f4a0c5c0778125018a32546d88982931f15d437f8bbd0e7e1ce42c484510d4a178c68d8a9a9193149c49548198f3223d4429800706961ebc5c387e106921bdc4808907124e076c1558a41192a14e42b285750f9210a43528eac9023256447e479986c61a0648b8671863623d2331c7b70f72198a337c7e10fc61c0c46446638ed22fb22e7c5531ddd149e00386710b9e198c39586810a4e249c77e87991bce08dc63f46638b9e19c400387d7093e1a04408866f124e0fe433146818b9e19c433e8007124e24b43cc85f50696240463a8d6715aa085c57a8b9b088a1b4c21485650296388c33ac00f118a26422e7c6270ce219f430180070fae127c533872b103219d41fb85cf17fe149c527898f15b231741ef850504861b1a2e7c00714ce19c4313867507ee173c48e85050d8e1a0412187751332359a533c007199e299a79acf3b0c4a305c1e58efa94cf189c745892d0f5e376a2e7c6270ce219f400383f907ea3a3c08d8f350f3613cc6278a67063a24b41a583491202241c10b8c751e7a1dec26e8cc50bb2173c64a4f3d8c3a3cee37386d308513cd679d8e8e8cdf204448e89270a0a19ba338cf350ce13cee18e891719c6248279ac007199f20444e84ba58d361802338c92d0ce22e94003831d124e1e6448b83631d1e1ebc3418819189e1a0449083f301f60c2c3f0821d0dee333a5d2c6711d1e1a0c0038819063a3cd43cd89171242359c79d8ce317493cd6338831d1e6a245a79dc2d70c4e127c49083f719c6247423984110d8e1d743708d309e6b001c40c8e8f0d06313c340892119c62472787c60d0192034461a4671925224944968e8f063a19c274fc60d187a17bc6ef8b69918628be43d82268ce3245c1b18e9f124e19c43cc86b30f5e001c3f08ad10dee1bec381858918421f242a088c3114e0b3c51782c10e621ccc586892107de13cc7878b6912393cb66cc806f08510b3e0d682ce9d830ee454684090c1a347401d8ea38bde032443b4e9f8f5e245c74ac363170d3a3e19188f494f715cc53d49d19b9a3a6474746638cc62742748c7cf0fa237443688e589d1f241c3e787d11ba21b5472cc563085131762128c5c9c93010c0514e29828e05da706c1df1415346e12a89829957260c0bb46639bce198a64ac2ab02f605d40348147001d2fa646d859c978715942ba8efa977728041f24b958f462da2257cd1b095d149e4098526956f0af464a4a4f902619e436b898f0c35290606c8e9493bf1a9452a46c78d0a277a304c4851c1d149e36b898f14050bce05b83348283149c2448140800f001c49142cf837e2122162cb6117861f82082c1471c923584061806f09363bea003c7d70736000436382c511ea001c0e18e9f172a033c06480d117d221dc2a384a303de07c47488772800f1f5c1cd800111ea2eec0e182c5125a1b1c102835506ba0d8c1b283671232245c17a8335066604e46558901146e32744838007024a04ac01c80171e6a14e47518925040e293c76084ad123a269c304860b010629340408929059e0a94342824a800f1f5c1cd86c7040a0b14496835506ba24641b18917000223d45dd82f5066a04e46558901193a241c52081c317ce032406881050a72151c2518ea3124a081c61a882f000e0bcc7478772820b0d541ae891906c6245c17a833306ca070c08285c70b9624a42c88ab7124224745c7868b1c51327617a8335163a3272655c1c3019e152c0b389e100363cd264ec14b147239642144bbb87361f5c00088f50d8e3a2c74f87d707360004162892d11ea3a2c5dd8929193a24643dd8f3a993b1f5c1cd800111ea0b144968e8b177624a46558327193a14ec2a381c307463a441608e0c993b070c740805b19392e565ca8e9f838609c41d14be99e5a3a7c2e54b9583862f9c1d1812b148a3cf42a585471d222e543f1859517d13cf65588f2c9e771f8c2c681c31caa2e5279ac1c3020a3b92162c7d707360004162839b0fae000447a85490f821b1c102835506ba0d8c48c89170696359c48081051e6a24a279cc02f07bd3cd617a8b1d14f23b7e6d7842898c73b7c25846c78fae0e6c24f86c718c63a2c79a4eaf84363aba79bc6db0eb93cd649680010a920d2479a42c58f5e23d42a481c30fc616341a482c49e6b24b447a81c30f5e3cb2798c499021e1382631c0010d8e20846314f2d8fc616341624f0b8d5a1f22777c6bf0f91318e47a892d1256070c3d7854913e2359c1a486a518c6172c22882c5020a24a416b875d0d0a19e448e831312490b1674082c49db315fc7774bed97da2ac2759c24d0651016e16083a28027004c02d44038806102432b83ee9d3f1da476c8e9097d33a445f489849d231eec3db87b906a632ee44a88b88d8f1b1c65d8e8b86c6381618e89169957152c0e18be7137a381474085cb1caa2a4c2c48caa9a53241c15e83a29977248c79a86c7177632ec29d85471252070c5ca4cbb9252070c5f38e810b8e172c72a8a930b121644655c461123a248427b831d122e3acc44b8f0d061a088c4934c9d83860e8c65982bd19552eee4078cbb1dce24944808e0512423274076891c8d8f) (ReplayFast.packedGroup 6 0x27043cd8c8f1cbe33120d4c2f5163a3b7a0b0cbf90fa5057e2b48efa823b195c327895281d30584074815f12321eec59f8783000e2e1c2dd892706de1f843f18991067a1bdc33181a9035a0474167883b147a337446d89170f4a08cc4dd892511da121454d41a982be13240748161167e1e0c0038919067a198c06887bb0fc21bec37b89910fc60dbc5c3892707460af439787330e623a1c5cd89251d8224740d48917121a2d84490821d0c8d06a62c487a504661a04719416181d20d7448c40e989921f040af832701d22cfc3c1800702c2198c4c880c5019203444808577121e382c4838c9517a6260c0d28925052628ac48b81a906a5243e4c882bd15860e8c0d281ad1d2e19bc4928659156e1c0c41b882f040e17bc30745298f4a08cc18b416186c60d5407484c91202245c6388161120e0aac21bcc9d042a003a0b0cb3f09921e0c00380e9120215dc1aa8363122e0bd46d7866f124a196419a836506ce057c08d82bd15862adc3a086f70dfe249c3d28233062e03bc08a89110c8e24745ba845f040e380a074c4c902be06d40678b3f0f0632cc095812501d226441d182bd149e382c4838161179e1f8c3af87690f6e1ee4558872f17b612b44158539003220f45e980411b8624920b0c90f02c22ddc6d140e986ce0d8c1aa815f167e06d40678783025600e465980070b76127c08d815901d2132448b82f5073a0d1c19983351c16241c12a825d04b204e421b8083007a020448e814d029e003c2148215079a01b401b44378f0614a421b4b3f925628be293878f1c0924d609c8eb28353224c4268185035203dc0c7466382be1e0c4c880070b7613243e08662922304940938d1d1b8606fc70b490f819e03e40b08a96921b03ec55586b506160bac62c8703145d225e35082010c011e6607d898e8d6b1e3c6308aaa8d030fc42788b668ce3030476244c98e560dc61b88818895f043c774415f82be0dc63c1878f1c0a24aa0dcc04f0825057e0dc872b1032149c21888111c161cac3cc81b91032001c2dd815f12021a04743857712320ba43dd8b61147a0dbc6ed83711736249426482c107462b0c257443184da3a1a0dcc8f50fae001c293872b103219c4408839b112e076c2bb84310c96194c32c865f167e06e4488890f121a1ad449a4b3f8aee076c1368927124a247433786b59db2014c74b8dc11482037c108822d00e6026412544318e56206444b80070aee23d434087d70f3219c40af85bb07361ad40ed84308d6b0af41d18ac30d69225e0af8900899301e441d884d10fe236c43184c91e0a089c00281eb03ee040c7718ea88d6b1ce438184af82fe3afc3a044319202241c2bb81b99bde037c64a417f82fe060c3b5830e82bf057c4f44185830e061451f830e82c3150c2aa8f0c82bf393c338879911ea057c1d181b902c1057e1a3872b1032001c15982b9112e382c59f815f0196034c48b81a9147e1f8c3af830d0ece1cbc30781eb10ed06a60c581a9061e1ad41df876f0c19057e003872b10320d1c1598b3f1c16225c1d082b9095e15540af8917035228fc3af818f061a1bdc37f872f020208744938dc30862248259fcb3f120d12be39588191c160ae4257891703522ac43f14599924e10c6323891c835316640c5830f06161dac17587e1170e1bec5b441619c9e0d1c00385bb0e561e6440c83a302c2058c0d48e0b152e394c38184309ca72a5c21886ff1ca6241c4938b9b1249394e54b84af10763c2446d8bd688631d7c3f087390e7e1edc3dc8431138e1672727c527102112be1df86b5095d382e5e68906912f1cac40c82bd05720b040038917120e2f342dd883b11b613244938b9b124a225c3f1875f1e121d9c3978e0a912f16ec72788970f721ccc3f048978b1216ec41d88db0992249c72785971242214427a88971e222472727c83b11b63c342ce8555077e2a42264c6ff09922e1a5cdc667173538ce4dd89251242292458685e91c152f3632586530cb22f3260cc4851831009e21180268cf719ec79a405b838a016a6fbc65d1bed2ad63398ab498331d8c60c402780f6009a44bc78f112d290e3c58a42802702140094e2385ee3a726f3c7a51ca535863d08e328cab1e4432a4d3d8f1a3a4a55ac4f9156918263c88608946f0bd451b4ca38a06328a554c7911551346e3d08e3695eb199c57a4ccf8ad62f4a641c7a71e6131fe3cf8e6e98bb1e7c73447978f2e320a5f6c7a11c9d244e301891297c7111c7764bcd924a249c5cdc5f5140d2cfe4928bd3042e15cc2b18e7b085124d67908ed9121d19be5d187d28a53121454b8bdb0a72150c5e989c9176a249221bc84d11ae24d45eb87df0a5233542aa8be302ce10dc3a04529890e150c29446638cc61f8c5e7866e9537121c2ce4a6798b20c3a527c991000e16ec0da80cf131e32cc07d80f7109a235c5eb87e31e121554558498f836a033c0924819903224b2264c75f14861dac3dc830f0992167240cc819125123263338b3e90331ebc40c898f0692232456887e118421bdc37d87031322266406480d11bb62c344908a4f043a08cc48b830b061a0bac5574a4f8f46191c4dd8955123a24941dc86b3151a18342f7887693332f3c5e689c8932306fc02d498f86ba2464464836306aa263c32986590cbe245c4938925123a0bd411987a51b0629cc18b83e7124203bc573498f9032)))) (q (q (q (ReplayFast.packedGroup 6 0x22c01e873f0ca60fb258bcc75069624043e08d67055631c40078a21125201a42d387fb0dee1cf435286b3124a086c147829104ba09544c1872305aa01a410d828f04aa02040a1861f006605ca39ec7390e7a194c32c865f08a2249c492891d07e2352a510c8091442248407d8bfd0b121fdc3fc8b690ef21c4c76f490f921e0d5c48b490f86aa001c48c8b791256361c48b835f06c20e7c4918549121e1ec43d98b171e0624a258bc8050fee1fd42c487130e36226449085ad0b6210a4040842b162d243e3e08d67069624045968c71001e248c2a4890f12521f2435286b3124a086c60b8a931239243e0038d87100a243a633ccdd18c731640fb8772932f29844cb4b7986aa001c49589171b0e23ec4038da11242162444c48f38aea23ca5b4c46d0aea2da25b9c4f319d52da63fc85e30e36260a593c9830aea264a42ec8090fee1fd42d5885c95fb298457e4a3b8f0e32da4e7c533139d289e413890f8fee1624674459f909a20dc42488d7105e31642cf81f70f661dca486c69f18dd1d8600383611132271c2cf41f78ec207dc18848fb900e2882479c0c510332404407cc95120d06a61148202800f0b3c3c1800701d206a41a38d2d125228ec48341a9859e1e0c00380e90352214c743826d099106a60d482cf0f06001c07488f28353203c1678783000e127c40c8d67059e1e0c49689010f5e06a435286cf0dc21f24214853907c636642c48ad11a4e0d5448b82f51b5d0f8e0a582ab144d06a615587af05ae0b3c3c188fb0dee36ec00782fd028e2f0c48681a9016a162472e8ad11a4e0d5448b88ef048106a615582d7001e243405d8d991df6243c23681a907c523ee15582d7059e1e0c3f087df06aa0d8c2c4891705ea2c746d784290aea243c53c806f006a0a340078255028e260c47d44c9899224a2513c77b0efe1ddc33a8daf067201a41538caa91f72f0c486817701763cb2407c2cf0f06001c3eb849f073623ec40c88531ace34b447c8217101e2402486c2fd028e2f0c7068c94901f0aac36d8677162a0f4c1e5800f1df60bf40a38bc31b5e126c755880e921324241a48a2691f70b3c3c1800701d224a44098e9091f3359c33c86db042e0b5c1488b15088f111c79c48f79de61f7a411c3cb10450006000891e83531a143ab4001924a03a400088f30351132640989010992241a479c92910262742407cd8d1b31149e49383f1124106a60d488f5000234b4293892c8d8f09b46b34527859e1e0c40c86c70c9e0d2429346c786921ebc167878310321f84363852790a624044838527124e15942ba8d9b08511b1e16787af0f06173c1a485eb0e0a203c48e85070d0a014c3638c6707ce0ec431889f5043a081412588f185ae241a407c3b9151e3b4c3cd87c718c51e6e2a08c288353247c1b1891706ba24640d482f501d20d54000879b1252240440985771c0236bc6de8b788f370bd4074835500020d1c1998929120e09744098a7b1cb219365c0890683530d8c48b831b000219341aa835d11f20d8c47b88ff069623c41a48575035223ca000c2cf0f061f5c1cd8001000e23ea326c8f50a4f359c1368853125a0d2c483890103b60aac5208c948a030c34187822304422aba27ec64d101d0b3e49584fd0d0e149c4868b73164e0b3c70f85790ace1f2c6bd8428859f13f42938a0f0236243418e87d7164e0b3c63983f107ce1e6c2808927124a332c4944b2789fa149c27b890d092224b41a589010692375c6ea890718ea0aac06e815f001d149e2938b271902283c70283631246303c4904b27863a2c9c4918b6912592c9e2938b271259303e2c88ca0901f1bfc55b4501901e14025edc5891ce913f627e892a8cd32344017817a89fb13f4507811b0fae2434672879b09220b3c18e8c7307ea397c33485f5173629a47438f1d181d19a6507811b09fa243467282cf09da1f5c18e8c7307ea19a43cd8e8b17b6246424889171b1f1e3c5274bdb97b6240c48e89291246363c29c8a929b1f124465887d31c4a11141f042cf89da0c741674ce589fa283c6728de3101e369c48083471b1e241a6f1c91d1252248449181c30b2232e2672c90d190213f264ec2e915562482647c69d067131f61748aaa98c32c347844c0f8f020bf400745278fae149a5edc4910afa38b406e87d319623c6c2ff8f1e979f139c59fc9b90a6d208e36c862489fb13f449547ad80de32aa233c8471176119a27ec92d09fa283c4868b3f0cfa046c3eb839b063a2f3c276879b18e61eb41fa882314fe359a5e7c31d12462da63d7891712420d8c50c4b678db2186a2f8c5f10c592cfe4868b2798ea0d2c5938d66938b03ec4e24b27813e2402162c78f0589149e48f8de30a4d037606e84bc95371b843ae4a4f8f7631f451e44fd89fa24b2517cbe3098527166728aaa89fb2434507811b0fae0e6c19f834b123213f427684910f36359c48082ab013e0c744a983f51cbe1eb44118d9b1aa603746cf44fd869624846b38901063a245c1b1809f16ba248a04fc2ab09fa15c44e284951c56003c072821500d232540bc809f164d27162b889c501bb389406e49dd81de270624584cc92a713b43cd8d4e9223146424584ca921f11b43708c0e921b28bc48f46b581f61ad476d830a8e630f3c33f89f913ba3152397c0e31c711a061ed80e30985198e01a800e89931b7c70042cf8922) (ReplayFast.packedGroup 6 0xf401d850089b723ec4038c4f09e6169c5b98391071e1fcc31a84da88df15944c9435980a2278a178c0391c29004e0098007125d0b7650086e3141108ee3ff8b80846f23945f6822f05ea1e8451b8daf046e24343fd87f5100216ca11bc33304ba0cd40a18bed046e08ec0408c05134500961cd8e568027004c0128ebb1202246416e82f50f32245a16ec02512020d1c48380cf1d7624640098485098a2da41aa811b06660cd412e8255022a263c5cf8a9701f6248c29c8917100219343d0846f0e461fd2012c01316d20e7c1aa82dd0ef2235c00d892312561cf401289191d0e0d64178402586aa0e7c5b482dd11ae248c0098779003624ac3c3802512521cf4173877d090a0e7417a8c7105f6245c007835f01f625f4188801102520f9c10e8645161e2de467a46458c96194c21bc645124d0b76009800716d20e7c1aa82dd12561cf43cb8923086e2464743835906ae245c3d082f18f0e121401289291caa2c8c5bc88491442107c178443786aa2da43cb8013098a046c199833518e236bc08a81430b6619c448b87a117da388c5a18437121919c6003835516d20b743cb8daf0026131419a81430b66248c495873d073e0e741af878701f6049406888990b16127c26283350ce236bc19984850ec224a472a87c50f3a249c3298c4516f2212450b868f18cd1f165a287fb0f021f4c34f82a904022a6c13447618ffe2c5c3b0479791ae2da226ac4610b950b766c38a268027001c5b4839f06aa127c4908a231246004c16e8ebb12022464067854b05ea245c1af836109aa1ffc4948bb7137a172c2d0846116b5135642087d085bb0d545b489211446248c1cf839d003624ac26a832706b20d6c1ab8e87122e0b7442e44d586aa2da4009801b0736046c48c805d85ea0c92012c7ff1c9a2f6c3fb401b8ffa36ac3cb401386aa2da44908a2312461e7c1cf801309aa3aec4808919068e033c2a5833502720094494898f050204ac0b389e116ee395400d808500b9009619987ff0c9a2c1c01244d580260d545b489210f3e289c495839f073a13541ac835b0f892c3e39f85c90dee2cca16ec79f0ffe358436f82dd0fea01f458747c5864e3a1c4908a2312461e7c3e2885d925239545918b7910ba145c63f8ccf13921bdc5d9892490bb001c4908a2312462de441d88db1a4610a4345885c96470cec70544d58026245c1aa8b6912421e7c513839f073a24646d78c71066624ac4908a2312461e7c3e28929179a2d143e986a51b5a1ce43a084290dee114422d8d23088a1fec48e8c6f16460c5c007804b09a92d1629c857f0b8e308c214401386aa2da400389211446248c1cf835f06c2004c48080cf0a962d12513c7fd144d00963ff87f70fea162434f85c7085214e4563401386aa00945b4800706ae24646d787971256248451189230f120564199824d06c20d7c3cf839f073a1f144948e55179a2de4424883b111e236c1a9801301a233746148c59182d004e72a812b176e2fc400989c9002e1aac13d4bcd8c96194c32f8659124e247449283f1179a2e8c2fa8a6315b618fa3cbc9ab0f2d312e2418b9e90bb2e4c42e4c29908e226c41d8739156e1cfc355845b13922e4c1e28c28982f1bdc3fd85890b8e386c25185f319212fc60958bb7134e168465c4b7988c238645264b45968a04aa5b4c02512592d165db89bd0b9616840458b5a967718043c04b238666388c10084d70f010bc63de868b1a4610a42b58ccf0fa6249435285ed11da2f1461e82f116752c5e36e857f0f992a6e34c8c0493571ff46e989aa944f1fd43e88b231ba226ae4d587ce9443285c70d49ab8d3210a2487c0fb17f923ce34f82a90e45235e4008dcc90bb2a4c2e38b770b42368c42e8bb69107121c255485d825203444d3484194461e7c6e88b230b051f163ff8d0d1c9a1fd4591871308511f0e2d68ce08ec31f3c589842884a301e4441884d11ae20dc420812b176e06642d082511972000c0204199909a235c5db812b0b42172465c89a7003212b43b4876d033100960038025125d167e23882dd15350096012831d0b3d009601289230b3e1e843e083550736289c19f859f0f820d5448c82f50696359c472833512022c7451c82ab0296051c21482dd001e11c43708027134511be17a8528850306045f840258b3e0d543e0834b18ea359c472890105ea28ac51c8b1d0556018c6388daf130610a4007857508de32540198025089e0a040514609925634cc47d87f70fea24842c487170e26249c214860912021d0e06789aa8c1324ac47d892110ba15d40ef86088e7b06240c68bfc8c13312c304891c8b3f1f041aa839b121e1eac1cf834b18ea359c4808917055631c4007859f1246152467385cb0b1211443a187f70e7a209a3a1c7ab093e046c3cf879d1242143c1fb892701f62a446718129076238f448e473d9ace1fdc3fd87430e9636ea2cfc9170696240463a87c11ace0d541a4839f0b3e1de43cf8daf0666248412e825501f610a44c188f30249167e1aa890f18ea0d2c48089170f82359c1558c71001e288449485bb06c20d7c1cf839d0b3e1da43d887b30f861f14254873d124203ec5fe87610b1210b4730473d8b4e2d1439e459f98ea0d2c48087c11ace0aac638800f144224a42dd87890022001c58b8921090a03ec5fe8ae7024a04a42c480c918ce1fec2cf88a70dee)) (q (ReplayFast.packedGroup 6 0x8dc02e801b032a004c0e1892307423a1c400857714f610fc14187d50d4a246459183930851004e11b8e87032a0c0402e801b0026066446b891912460e8c1598241124a004c59183a3057239544c88d230c8a03243e985390ad62ddc2e384290d160f8c50b80d1049e04a402089a7107e03c62c788c28193395413686a50daa10a428b80f10192034461a860d0c1e129c43b85c70b960bbc0f6873304a230fc0c38129065201043de8ee084a337b43de89c881e304940958d1d003201044d3883f108603c44168bc518260bbc0f68c1c84831e843728ccf17a6085c1448291168a018c1ca419980ba08dc21f8e87032a1e8449487ff170214e42bf856b0a09065611b805d073606640e184c9032a248a0ccc2371d0e0564003805d0036004c1cd82410746264415c84c9032a0d4c48b892303321e241748c3b061e0c3406888490a022abc49381eb17360944492435380260e8c15c89911d0e09b41a98930832b20042bb81948993004c237c919193a245a21fce8704da056426443e38d161b544cc8d7684a319645e284a50f7e23b2120c05d11ae056411b801b002611bc279878907460f8c4a2833b05d230ec555830f061a03cc14a843f130908de02e84db0f420bd41c68335048208dc481850d1d3508de12081c309b60e3402e811b046e288c491424180ba136c17a838d066a1e8419384f71d360904494850d00263a6400389011246033c2a583a313222a5c09282b9187e0942286c80114f634cc3fb8b57139d090651582f5071a0cd43d087ff0fee14cc0ce89cf01022d5c05e82410b3d13de26d838d05ea04140098d2909ed08de17a838d066a045411b44f789ee0172279cbe509e61f4226dc01b0f5600921a9c78900261f0449183531122224c42680f718160c3c26d8a8a8a0b248c21485c70b1230e227bc3e3125113ce4b287ce89b70bac61b446f92760f8e72687ff1b51017602e8d511259017602e8852849f30fc6d141999caa1e24174830d052a30ec03c887f106e21245558bb703322724127869507c510fe0e180130746001c4448a45011a151c29d812b0b42034446a88d3105e219c46181f3027a1ef419443e391521e2418780f3061a2aac66e882f044e04ac279865300320fac4f3862c87b309c4139860e86b31adc6e2405d8036359c3d5839b02360d6402e810486b3006c3d5839b02360e34192405b82f2025c0ba401b80b624ac00d83d91d861cf41ac85051246245c480892107bb033c64443598ffa0d621ecc7fd1e320d664e88923123a24041a3890713ca03b4492401b80b624ac00387fd0fa2361c6f4856b06b23c6400d89ab1aa90d6602d80071256361c3fe87d10ad637a477389231356247449481c308b6325a195c22110ed04161558c71066636bc19a800f04aa0974214814300d2020416a8dbb087e111416c81690f89016e496810512560c7448b892900260cac49080fb0f2a0d641fc85051246152402d8899152e164c068864d0616299c453884904460fb21acc929000e361c69689011ace214c48e835908de248a1acc2ab100e0d641ec83dd001e08540348db107c60b540408a2514510f8e10a80691b62260c143829104ba1bac21f857505b2178c2d5808087bb051c5e18c711df60e3c3d643d9855619f410b8f3d0bee10a42ba806f07b236c400789831c510d662d2856507c63662195c0071b0e34b4480892910a6359c24f811b09b6248c237891d09ee0cac16a82c7010228942d88143066a0cdc3fd8d7104ba0fc4391432b89ee1a1c78c82ab0a1a26e41ac832b001e044c10a80691b76064c143869d1bc21baa195cc7107ba0caa1acc4f70556085c30484970b5a14dc26e83f106b201a40258db1046a278a1acc8c5119636bc4cf83591449143627b86871e320aac5b7850d0c120cac007821500d2012c6d88d4086570bf41954609842e19ea286c4970b5a1382237c54903862a4a1eec7ef0fda2e52195c2ab028e12646c58b3a820b24b44298d2d1ace2404155810505ea0e344728a39163a36bc6388429001e11c437080271d550416495846f1246152448b8d6710a634b448082ab100a001c6c3849f02360b5c3418d97020a248428688990b121fcc3fb871b0e2e289411a83f700a211dc3b089e30496105410a8d42820b201400386831b2e359c16b8d8710a63c6408287171b3631746e48428820b359c16b88531a5a2404155811b07ea041417e800f042a01a46dd8a79050e1b3c19584290fee14ac39d4105893e23e4492891d0772359c16b892310a634b448082ab0736046c3048a2500c6167c1ee8799151603143e28105001d1f160228215006d1e666b388531a5a240415580ef096212a406284831dd21e040078ba51b7518263fb833309a6097459d446f925620140038d871a5a2404429846f0c110416082849915ca2cea237ca2503be11e41c7839110121a0c4cb89890d321fc4593846f08511e5e0408a251a7d1d8623b8a56881b139c20683f4832b06543e644f38f1213cc095473d8f420e34513468f8a8e39e20cac79f1446169c34781951cb60abc1cb468f8f3e288c2d38c1b131a396c2f187450d1d1cee24b85ad179d0e4e3d085770b4a34cc72d83930dee260c5c8873a8d1f10fc23f46719746300436689688c9b1e544e2464583862a4c22d865b16e214e45618ec08a0b14143438cf089e7) (ReplayFast.packedGroup 6 0x77e0ef89228aef15dc49145d38ba6248a40dc81b124513fe27f89228adf15bc49148139026248a400c80112452036406892283c307844914817902e248a27dc4fb1245267e2248c848dc71b8c4cf4b698f460fc421b4b67842e2322398c5030e612d96229854d0b950b161b682c494931f742e342c785aa0b1c04049df8ec2277c5244a0b8f460fc4662405b80b6282c0ba42d98102399c16c4b5b84ba1b4c147459f885a0f0c2cf846296b31d9c3074b4b8dee192253bc67f14ed19ee174867a870319cc1c04b4584c6020259ec443087a106a398c3cf0e622424108821907ee003c24880db097d13b61e78c5509661302164c5f50f0109fe1648aa704fe050c276479987e21e624e2c6d713892cee15c835f07452ca63368642964f13ac4be4b2384e6185258bc6d11af52c3e336881505c21b3438887548c4f17f43134aff96c228f411380f317b1189e3d282f70f010e5e47286271a350e5638b866d0fea1fcc3aa8e63034628941508395072d044e0898af5833e064c1d74aeb93e60cd213bc27704e21ce2269c4d31ce52b9607d8a3c957300f455c41a985f6097c0d44ae1801a09641558f008ddb09b43764ad58f4a0c5a564c4910f461e0255ac8f30f392a8e1168642953b16540c185c6953713ac26e4a958d0a11dc67b4a8b8cda1e94119843692a733bc27149278a921acc4a987690f91225e3c182ce8c4f189c44b48f38c4e23ca282c505124d0d4e1a98926919323244934a7f8c4e2e82206c62708190b7616e8926858b0b1449346b58d6a249a294c529124d29ee5ca892694f3189c5d24a739b06249a538cb9b124d28165028926927324e44934a6b9e3a249a531ce83124d293e73f8926937726ec4934a4995fe249a4c3c987124d28de6f3892694632bd44934a29956a249a513ca49124d288e56489269443366c4934a099462249a500c6271bb527f656a892687030e0449346478c8e249a4f3ca7f124d27465a58926939f342c49349cd9a12249a4e2ca95124d26ae5f08926934733f4493499f975e249a4cccb59124d265e5c5892693272cf4493498f95c2249a30fc61f124d26365318926931329ac493498394e6249a4bec9fd124d08c611889268c7b18f4493422d845a249a1f8c3f1124d1c6638c89268e431c84493471d8e3a249a388c711124d18de31b89268bfb17f449342338466249a31ac635124d1e763ce89268f471e8c493466d8cda249a333c667124d19ce33989268f4b1e9449346658cca249a335c66b124d259e313899e8e47189c39142358c4e08d2324c649124d190e32189268c831904493463f8c7e249a4b2c62712cd1c5e38b89268e4f189c393463b8c76249a319c633124d18e631c89268c03189c30045fb8bf6249a2fac5f5124d0fde31383f68e53189c39446898c4e1a221fac62707e9198633089268f53189c3d449538a922602441c2d3075d11fe2a088828883110423f494582da0cda455c3ed1156089a49fc1c11db924c652a80210c1924363158310921707042e547ad81ee06bc0924045808a3caa3a6c0b70f590a5e3a7874d0c3906ae22d8d151e4a16442a785c91ac606ac66a82970e7d24262818ecc9207335414b873891d3124427784bc9087210c47448fb8f6614f43e448ed8f762732475c70b11d216342ca8459116215342e581c11075235e3ee86fb0b8e172429e8458914b1a9458c41a781ee069c09243ff99aa35f21e2c54b0f12033c095812513c22edc55885c710ba0ffc04580f7003210b41e2889b114a211c41585a106e6309a45fc79f0fe921762a58aa489db13b40bb4845902a1f3a420c6b30cb61832403ccc90c1d201633f8f128f5b14cc54e479989320424271418986220c340c481028f0f19e4503412d825a02d4634473d879210a239dc78712411bc65fc890a8d0f0db452746838f7630b233ec2a70d4519ee3da87728c8b00f40e081288c1303445b245f18f623c2a2cfc89f117d143623b875a8a0b17d4535896d14d2084470344f78b221342279c6f90be113b6682825506f1136e13283328993108c21386ee887f12145fe84cb01fe384a1f1c4cd099604045c242978fbe1d7c14b8cac876f19e479b4393824a04a400a80d7015a02ac3b9435384623992194c07d04d50c76484895112160d0c49f42ef8f0e0fa432b863085070604422425180760edc204424f88aa117c78642418866183211bcdb70e19057e17483571555027e36c875c8027004c495809f03321ff43e78dd30fa21b5471f41058da62baa04fc92b063a214c04f80c512560664009811b125a057c6a882ab020a0e44512811705aa018c11b8287042a23ac007423784ba0cbc6a9805a82bf24b408d815f04a1027e0cc892d048231d449580130236245c0af8921046e248c04f8d50846f03ec545415f87221f5c6c384ed092208dc3f784e1022602d467984bf0886057c6a8424198ea06640098d51020b0aac6388241049e04140078c95042a01a46d88179066229c4143425189da12441a58b2d12020374127c2ab18e2354c007825d042a01a419b82871b62050c5944241855631c46ba423789da3c645518d9707ea19f44a94199800e247a0cac685042e0f3c58a41879c8a2d9a009c0131d3503266d28e4080bb1124378401b85ea0e3476c8bad1dbd004e0038d6712561ff44e1891e800f001c49782371d86))) (q (q (ReplayFast.packedGroup 6 0x1eac496891912361ebc0dd891d02ba16ec75e89290cbe3c9429c85510a7a15344808c5111ae33540d28ce5075e2e3413f86bb120d05760d5892d037624743c487af18a201d41ba837302ba11942a4854d0a7a0d8c2c881c70b9211745f989c910aa1a444ea88f501f60e4a0e3c1ab125a06ec48e87890f5e314403a837506e60574232854d0a7a16441b181c7038227620e3c6f7060a0dcc1ba8363038e272407d8705062219b41a8446580ea0dcc1ba83630b221e2458c85c7086a170c34681c708a603ec4e089c882bb1ebc2c885511342358c58c85c302ba1a342298f23139106ee0d5892d07f2199448f81bb124a1ebc03a837306ea0d8c2c8878918a2211429c85510a7a1534480846519ca131c26586b30cb22e32265c373125213dc45844c78f12164403a83050996193c26383090c56134227bc36d12321bdc182868b0e0a19ac1a8831101f623d43978d3501c21cf4462805a88cb1644423883b19aa272445d88ad0e0a11941f685c909ee03ec0e348458be22c6421a86b30d7e391a332c7af00ea0dcc1ba85910f1212142a483051a7a3a9c51d8435170906ee30183f9035624b424f81bb0bea19944228a35114b14e445241bb835624b43d780750b2213143c483f7037603ec18284d1121a3142422c1ab125a262433285f5079e29a45188211120e003c24a834d1add1c2e2fa866714d22a8c007462992522ffc422402b82ea00ac0bb42f381720bca22cc21914ed10d621a85c6835701d40d5845886a308741848c9b0c8506ae2c880fb0f1213441f38075060a0c4410e8629099a1da462886f70c86192c1b98375127e01e4473887f17e6223c5c2876d0f820db41b1822703d61c2c0d583508e17192c385868d0c1e199c33689688c5301d42c88789121203ec18284cd09a20c443b4862b18a10c163b883050999131e2638310899716443b686290995131e2638ed68c531d9c3148c50921301d422cc36313b106ee48f88f5123a24244924075981e16443c4897714321d7c51f81010ed21ee43db86f7061a132c10e829d07ce18ac32184590c96170c03a884700f20f8c656883d10fe10cc204803f0006089a03ac5910f1228643dc875f0f6e25dc0808a3f061a0a743b484cb0c5611642e185c9043a1bdc1f386430c962d74621807519f606ec0e28409086622e444a8350886b023c2e1407580ea164450c875f19ca1da43dc87b7099611641f685c3114e22a446188e3086a1d043854ce58b220232671c5391aca15ba0e5c1250396049a4ebc81b13ad338623683de99bf0bf4575814d010133361df898a99932abc66f88488c7b18f43ab4cb78e32264a655c73f04e61cda4fcc67f13f132863e98a57884a295a64ec6590d66347264bc68508e6106a41cc65d077218346e18615187a1db42f7801d019612a441c85430aaa22e24e6c5570961129633682331399034e25484b1090e122406984a5040e262a64ac56f0f99324632b8d58990b162422885dc9903077c0404c7f93e60cca639c0830a0131a610483bd0c21319e07f84ce917f22fc2d94a57884e160a16bc2d714ad317621184270dd52ad63fb8333156a1fe244bc89715a1315e597875898ab07540f28080989f14ac3e84c3990021f4261bc47308312de63428b78985b01441254c2994c21d6a613c8fb16d9308e3d78b86966308ac598405b8296016a2b9c5630ae610a260ec5330b69306e5768e4a9743124c2b0896c953712443d183f1153619ac5d04c1783ca0b941d74c0b975a301676c8428980316245c5c7a309222e2a5fec3c317f3227c4594bf198ae01025f2c0f9031d2f861f4845b199a133c268803b091a164c4184bdb8dee18fa0e5c08703952f6610b8e86979f11b42f34bcd848a186a5e1c5891a1e245a5c0c81717012ece190892a975f0c6448b40e782b2039a5d2c6a519a50c1e3b783070c6114c629887808a6b14d43c047018e020adc39f4ba188e613ec2d183f1139e1cf42084b9b8a5614c425d40fd892203f25cac6650bea28d25c8c7830fbd2e2e1f88a9a970315cc3ea4b7988e61d725b9c399097a16d42b74b6f8bfa08b45b44afd8ade1f423c9c5dd0bce065c0f2808105a21c643ad43c5836e0f1221fc795087d14063c9850087c71e541f1417f830205fa0c3c423030d06163c781848f1b1e4470745058cce141227bc78d09ed248e03d8afc8f3313e43cc46838f1e1a0a476c78f11d920762b48e7c89cb19e4272472f8a061cba2ddc5bb103920862dd88208a1716ec28545158b761452287c5bb0a1d079e2dd81e68b0b16ec2c245838b76160a2c0c5bb0b01144e2dd8512904b16ec41248278b76209a23ec5bb08f912062dd848088f716ec23d45b58b7616d22d9c5bb0b6516de2dd85b68bcb179449145df8bbe248a2f1c5e3124517862f089228bbb177449145e78bce248a0f1c1e3124507960f2892283a3074449141d383a6248a0eac1d51245168e2d189228acb159449145638ac6248a2b0c561124513a627489228bb7176c49144f589ea248a278c4f11245141e283892288f311e449145d78bae248a23ac475124511ce23989228ba3174449145cd8b9a248a2d4c5a9124517662ec89228bab175449145ab8b56248a2d2c5a51245169e2d3892288db11b4491456d8ada248a2bac575124515ce2b989229013202449145718ae2248a0edc1db1245) (ReplayFast.packedGroup 6 0x1f9420380890032021c3168a110615233e23f89c717ad233630184e909222c945de87a71582162467480fd16a610ec09685de916f28943fd48819b7210d442447db962a241a387ce6b120d1a1e1f48ab90f2233b407d822104462f82279c79107d213cc6888a1701f118b63598ae28b1f001c47a42db85b6241a2afc7af0f921cdc3ef85391909148e0f6820a8a4329040b940138f560c8448d82cf002624ba28ec70f0e71119e6bc890080271eac0098e8e883f0e3c19942a5886a36e4723426795b6099c1528640878f17ac1dc83bf18310d86248868686172fe41e34303807a101c0478128841b17ac0e285eb0cba18441f4865d0fca2aa41f4865d0f0a17ac316829d040e02bc10686b70c1908361f485eb0f0a1974316860d080208343618c5f1a52119a07cc3e90f1a134424580f913910ad627489ae83eb1abc36188c2838b197463440b18d26230a057c3470f0a1974685830301620ad42f58cfd0746070c03b83bd11ea0c6c48b822306160c340578c591de902c668583b5077217ac32e8785016218b41fd83fd038a21ec43f85cb06120d242af88cf106a1abc52a82071a6a09d41d1809306c221220e2c7850cba342c2f580b10c5a0fec18183b50772107c0fa887d1102147445c83090362071441b43098612172a28ec5eb0a3907d63c2865d0bd6342c1dc83b5060602c431683fb083e18bc1de81f50ee6146c461851d8d5e1a5c1378a54883f22dc20f88c30f621edc2af85cb0b8606c46fe8e308a37148428d85c283eb07d462c8224883f148c28e85c2846f163465240b196e21e14058841f0b1e06c40e282370b1a1ee46ff458f9a162dc42c78d350745163e3c2865d119a107c2f588e110fa163c11b87dd0fb60d8c2e385c90a360fec3b98b8303ea235a2c7c7850cba17ac2c783610b8e172428e851b07f61dcc0fa8b8291c3238c5d4870c919b359422e83098a321722058cb711a160ed41a483b91a6a02c4461883511c221fc467870d0746157c68a40b19a160ee418187850cba0ed41a48d35077a17ac357870514aa081c13a80b110f6234c43f83a306c221242d0830886c306341b085c907f6235a43fc1b1038a2122058c705116e20b42af8d6510fe0e7c0d88dfd106e236c43e85a10162170a43fc5c70746063441d8e3081630fec46b8c5914ce02c4349430988ba33ec049430386921e1432e8b710bd6342c1dc83b507d218b45698aa9053a29243578a55040e0ef469a83090b260c0c45b882d0abe12346b2869305da21fa181c29d10f621241128d65038a157c1d188cd060634cc417430987d21e143c684d1091a20b475c89790612372c4244a49918620d445c88e1119e37f4386855f1492357269ac27304e22952699c48d0d2521fe3c283e90c5a0a7446b8eb910fe123403c8d29899e062c7074d159aca335a685c5eb0cba3ccc3084d098a7612a2682c4a90912121c4c54cfd853e3c1a14dc29b044903c62f58b830c5a0a745bf870d046e03c447049a38d861abc32e83b901a522fe45f87f8872b268c3ce87170cda0e5416687548d0f13a43434c818aee2f4a0e8c1d1190133862398ce08143028423e424f849e1d02525c2bf149532be1088844946701d448b46bd9bd624aa355c6ff07d622b445486ab14661ce4048845710760dd465746ab8d561af46368ca5116533de48b8075124133d6313891699e7248403a8bae9487130452184c2858b1eec1624b6b88be1d02521c4910a25162e01e888689b70bec26d443f8b1610fa2fdc5fb0f9e3744377475f8ca61bfc3c48b870ed6290c1878b6b0ebd063e0d78375031d33c60db8a92954b15445524cef8a6633ae0ce85b299d3124427484bc974313ec5d04c478ca63112349c693188d339e1af8ef699cb06c41b083a29937121432c8a4d0f120efc1e083e316760d7c15c87390e820a742df830d05d610fa1f1ca1707c5310e4bd822306be377a61ccc3f186f0d8418744d5838a13520c7c0f7030a16540c74c1d83d22aba607c39d0e712ffe1e1801f003204aa42bc007111230fc41b885710c23c1425484ab003e029c06a4bdb800e0002282c4fb0a092e162bb8c3896df3a5c06f88c4967f205c3ea4aa38e3a1fea53bc19d1839299639b8299110d101632e878900ea2dfc1b9858d0fc222cc14e8709115237c418683ef05d620bc6af803b080928fe2f887c90d7e22e251dc87d106d276e0b28163024927066af8840907b17e478d4619892613a42d18b3f16a500fe22d87370532101c680803f107a211c0808ea08c2f1a9430c861717b61cda387c60d187a17ac387493f8e7224fc39b49bf85a22c024bbc7df0fc20dd42ce496990362de249fc091110d248e40b8afc921b17ac37f8ccb0c1a0fec39b490989d232c246bc62d0c620a7411248bb91e60cca13fc27f098522c63398b6e908b17e44fc46918ace2992247c0b101f6123a20dc41b09d60fda332c477124518ae08784e9137d13de2fd86a289db14d429b44d38d0a134a26bc8811171134e0298507186d132e23c80a2898f036c4ed4465925219e449243938a5616ca0f1c67f09d9074e0f181d301010d4626b84d2860b03646388a25071e0e440eb8b0484ff12541e8800e838f178c2f084730a2106ee40d8dbe835713fc2b789ac82bb053c19b40ff891a03fc2664075835601d41b9837506da0d8c1aa84c50fae)) (q (ReplayFast.packedGroup 6 0x253e034821519f5252e4a788268577399c131877d0e3e1a8c352842703b6076408d82bb12c6256c62080011295256e4b186a512960dc4000895b06921b4a4a5c9511672252a4b1c6d112bf000448d42bb884e07340ed87d70b6a0c8c73382630efa1c7c35181d905ea1dfc3bc8ca307ea37ec15d89c30d9a209215dc8df0576253e36788678d8e246a15dc7d7057601d44a689631d2a257a38fce6704c6076438a82af0e3e25144978867127724a448f80e9123524de499893701d224ea46fc2cf129d219e3bf82fb026603722cec2e90b3a234c43388c3027a1a5446f4d7788ba10126bac49109d63622456c411083222b46984a95952a0202378c6f10f9d35be0ed89009acf020c4f94cfd99fa063449f4d658a72154426180e181c224026b1cd01134d049e4d3812694e70704680812a946f158c65249f7842227da422ca730cce17d451b8a69108935862b889009abb2ab440b41e183c224026acc92f11da24625c4c81b18aa266a30bc3b11712185a689c60f0c1a08241038d129aab1e7c3c0491185fa0ccc19a825502a205340408aa7058e019c148442f9222156c2178e50999b18d43c04ca18f060dba593c491164d28b63d886a913e110fe21f898a808b053c46382c7008a02023dec7bd14591efe3b387bf199a184253fc7fb0fee29fc3918ca1100132ee65d834e9aa706bc4e441d3855e074a6a5c75b1b92020c23e4d4981ea031c092409f88da027a61bc4e90ac203f2252c7a5094904060808c3688e311c42c048ff91fe001c4ad425784ae02021b5c82f06d52bce23b8af29a8302b4425496392c21ebc4b1425b8bfe096c3514d3f8fa2374464c8d3d8ac610a269ac3d109f615bc25d4c0d85d230fc60640cb8912032c2554d338b821d02695c4d517722cec50b43c787820f1a543c3c101a22a1a4d7c6d5191509fe13f84bc920f111422484ba86f70dec483426d935e241a133c26d04cd34a679d8906899309b426445fb84da17ea640cc81120d348e1368d4898af315c4834305860a241a65eccbd120d0b5e16b89069a2b39b448349ef93de241a51cca39120d2d6e5ad890695c32b8448342c7858e241a5b3cb67120d28c651889068c3f187c4834045808a241a58dcb1b120d24e649c890693fb27f44834a219442241a4c3c987120d220e441890680bb09b402e47878f0e241a0b0c161120d342e1368dce876f0edc483431d84da0c723e2c7c5120d33ee6d88906941b28344834105820a241a272c4e5120d08ee11d8906832b06544834ced9b16241a675cdbb120d29c653889069997348c4834c6f9cf6241a54fca9f120d2f7e757890697973b3c4834bbb9df2241a582cb05120d2d5e77d89069693390c4834acf959e241a503ca07120d279e4f38906966f379448342ab8556241a014c029120d2cbe6ce8906965b2cdc4834b219bba241a58ecb2d120d009e013890683f709b40fd4adb84da2d2256bc26d18dd266e4cd8906954f2d5c4834a75954e241a52ccd95120d291e590890694572b5c48349e584da2b6a4f1cb2f120d26fe58e8906935b29d448349a39456241a4cac9e3120d018e031890680c30184483425784ae241a142c285120d09f613e890685970b2c483425d84ba241a12dc25b120d1b5636a89068da71b4c48346f384da1bca377c26d0ddd01a6034890684b3096448342d385a6241a039c26d00e509a6136826891bb2654483428f851e241a145c28b120d0a36146890680df01bc483406d80da241a033c067120d1b9e37389068dd31ba448342898512241a148c291120d1b3e36789068dc31b8448346df8dbe241a372c6e5120d085610a8906841f083c483421b8436241a16ac2d5120d016e2b5805a91ab19341f386b4913b0d5463989f28f730abc391441d819e2a5a130c9e5120d08a62ff822904c2080a143c4ef050d095612a8906850f12444d68e25001d056e143890682771e8c3cc83f10ce622c452c800e8153121c2c687b9083a1e0c3ef870317962a744408bb71a12345c21a85c7106e2274433801f02b602a44178bdf027522d63c186ff0fbd1b2641588dd0d911ede3db88b490c3206c2c485a9137e1f8a184ca97176e12ac782886310c2213446a85a1086902c607d88c10b960c2446a88d30a9a152424780b090cb121c78288651171230671785c8915b0f345dd488b88c620ec46046ab948e33ac3fd42c38bd61bfc3c78ccb12f608dc1f586ab115a22a44458bc10e6e1ce423082c281a719741dc80d3134630f25a5cb610fc208745a54ccf902a321a4efc68513be08146164ca58b4617825b5c2bf16d5321636688130f9d2c0e58189068b9f0efc57485ce92db13ec4b64bd397a6241a422c491092a381c1f98d2b108931a63e88f2f10491b6e36d890698bf15bc3e94c1f8e820a6439b485f8f0a217a508c47314213066187891686f719e4794415d86f6057255fc0fb19ba2afa5f0c0b905fd2ea64d58c031e2a298a5aac2e50ead2cf666789068427084c4834b259b1238742498b15889210a231ac5fd001d085e10b89068827110c59e863508252b4e35d87389583197c571498f802624ac32586590ca624942fa898e9493164c7634a1183a617924e3c9250cba24724d7cdaf16a912fe25f84bd076214e466c48e1952e2a4400f80d48e5b14f439688fa91af153460f408788b6230c4e488a707de) (ReplayFast.packedGroup 6 0x24a448e87ff1a4a29843b0426d857a1adc5ba86590e82295430a891d08a2326c3398527082902ae48f800711ea008c06f806917763a94000892f083e399c4078cff0daa1d4a013c91f000e152405587630f062fdc39d88f5125e2acc254834b018a0ec463a8349120212bc47282f514720e341558acf001e018c021826d006e10f401340ab923e001c63a834b0692240447a82ab14820b64007806904fa3a941af80ab11f61a943a9435f8a921ec42f889f1124a1aa45ef892885b323d448085491de20c144708921125e21543d78a9d0b22220213ec91f0a92173c492834b1202001c47a8c7506920aac520806917963a9448e8bdf16ca24a41d086b9158102ae1a58901123e001c47a8c7506920aac52085491172216c13e88e1001e01a475282d9052602ac733817a85b301a444480231bfa20ec2e583a31d021144159892f083e0b62055cc7506920d2c48082ab123e001c2a488b910b62384007827d1186234c47a8a410f8201dc149835f08e2239c49480ab0b85238647a8901014a3bc4470892088e3399c0348ea502e602044f1814b08e23922055c5891202001c47a80230a921f043d5839b0e5603a4413892f0b422ad454b88e1071a02ac0538c1891cf0d2c480891f000e23d463a83490556290473384510b7e225c4978305001e01a4752808105aa39221afc91f0a9231d41a4834b120222e413e8889000e23d43e085cb07460ae414a8929174e0c6c1fc891711f20c344928771130109f648f800711ea0aac520802306aa0e7c6d78b1b0b96171c2148451031a01bc75288e705260d941af8e67160a02044978917101e003c47284430086392413e803691cf20ec5b680831252020412a8b36916f259c1454847842e0bd412c8b3080f3211c03c889b11ce2ffc28e441f84aa107a27bc25d09ed22be3eb8c81167a3b644128aef08512026404892e90c30bd42944573974213ec1e7867714be10a40c3877b0ae5207627584910cd62e2c1f8897d0b1203bc2e4812908a22bea2d3c5a7125d1d4e1638cea815314ec05446c58aa61b143e443538f5e1e0c40d847903ca305c43083550bc61f8429c86f716321a941a940a181421d4a409c49309fe158425e48119b5e24023f5cb5f026d1e5e32d88770c2a2ee46af477782f624021d2c35513e60e9457987e08e3f13c42d185e48837106c20a47158da6345225cc10f092214d429880c30972320a338c671188225ba387c91700ea149a23bc47716a917f62fe8d728d5f15ac480467d8f5e31422b8c5711aa115a62b489008cd32e8c64a45b38eee1dec3dd8b4a8ae715b4537456386da363a240c25518aa220a1e9c3d30e1d0d4e23c82e50eb10cb62b089ec8647033c48f42479026091c2b187d0825b064c0968ce9022d091e4098c85085215cc56341db8e2a19f20e6c5ed0d5e183a06ecafd123d00ae009892a80470bec17e800f13aa076c363877f05f6008c06e81cd01be046c5b78e850aee2e142148bad000224ba011c1cd01be00ac011857d0cd1008e0e6802b16de037c74284290736008c19182f50efe1de4173811b065a24bc12388df00023264412891700ea0d8c4908adf061e13e40778a4f07ea139a196c323039a00ac5b780df1d0a10a401181db0ef21df4196835315461fec3ff86f7125624a415e8653156e1cfc22d892508b22472011c02313aa00ae1cd886703b5008e4ea81cd01be1df408d8b6f1d0a10a401186cd13621f3c3ff892f000219e456c40238646275406f81cd16de3a14214877f0236008c497802b02ea1f445d6814314ee174c5b98000805724bc1cd85770afa209476480008047037c0e6892916de3a14214877d065a0d4c3f58481004605ec0b987cb06621a8a011cb8501be07344ea81db05ea2dbc74284290d161624191801105ce00b4017805f122a02040be81430b62008c01585390afa142c1fc892b0b8e10d448b891f1242249454886b719360e7c529448181be07341968b6f1d0a10a41a987eb170a27540ed832312520af43be807d00fe098c24085b30d461a943e586d102f622bc495895515c62472011c0df03423a94011813681bb15c427f80dc86a72c4c3e7432d944a0cb46ab42bb86620762123c78f122d076e03480df039a05cc1988ea503b30b1c10a815a839b399c4a781d910ce076448d824719fe1f4c38f8e6701be1dfc3bc877d039a3b646868b4d06a60aea0e6c24719fe1f4c352871f03b6037c3be8429029605e4016802f039a280c22c86211252192c222cb0b123907361238cff0fa61c7c0eb81cd0f2d0d4e02380df02361a943778dd300d6111401b82051022249448f8df714aa247451483528f2f0aec37686ee8e3f2a7c66584288ddb1de43ff87968577091c0ed81cd01be1dfc08d892f0002367c27785b7103a10a41eb857b11a1091e733871f0576091c3bc877d046219b43204247848e0aec73382630efa1c7c3518779046226ec37642479cce098c3be871f0d461b4415d81d703b21de408d8231144e190450d824712be24ba123ca25048e264a15dce6704c61df438f86a30d4a1a2c213829303ae076c0e681d9034a037c17a8779057624bc51288b718a625142c485b311d2252c3ff86d51252245c48d82bd123e263c6728b6308c2386c424494b9cce098c0eb82bb125e28940ed87790e3e314c3be86a303b20c8c4a546ed8dda))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16242a580cb052601f403f838f083e268c58e82e70ef20bf43768bf7122e30e43fd800f12521bdc390801109aa294469b402d923e006c48089bd0b12009c49687ab07363a6402182550dca2f4c130807d005a0b2c15182a1104a2c443fd402d851a291c144802d00e1010e013892d123e006c48089bd0b1206f42a587ab1d321b945e9826100b6086c02185830a5e14b402f829105660e8c1aa83350efa0f4c30e891d0ea23614494405f8436162401780611b26188c31280810efa17d419a8a25033e24bc2068eb680b7180c48f801b120226f42c481bd0a96009c496800711ea1eac3728bd304c2085c0218583118a2c1c465835504b20e8c1598291063629c40388235012a2654125891d1b0a1192021cbd30dca24040de839b0886112c4cf862316820a442fa82b30ea20e8c412835514fd006e48f8027125a001c47a87ab0736010c00d805b00be3b647338dc1085217dc337853917461f3c01187ab00d6209408183b10c46026407f87ed015501ae2fb87cf1db2008c60a806b01330ccc638897e80d717dc733802301fe0ce4055819b0e921d2c0408b4f1d95017e76c800711ea008c1cd807d00be289415382af18d215ac5d180ab0851017e1998daf04c610a202dc043123e001c47a8023000224bc035805b071e017a035c2ab060a003a02dc91f000e0004497806b071a245c5fb8355004e24b447a802300b601ec00d8e671b822494021809907ca10a407f81190d9a029406a4119923e001c000892f0156266437b871312ca2adc49440ff865e099429040d58d16006c021891f000e23d40118027125a1a943668c8f0d3a1a6c4948147057a2dc432c83a3001e24743a085c103d2114422b80a304da081410482031a0a0874116823d0c0e2c243184099923e001c47a8e67000224bc4928027125a15fc73b80c5148203645db80990d4a1b746e28929123a0af432c83a319ca2adc3a085c1188a1bdc54b879d0a4e18d4116864880d7009c496891f000e23d40118001125e016c03d801b1cce37044928043066631c400782ab04ca33fc214817b018a026436e806b014b24a40278b711239026648f8007000224bc4928027125a1f543ff89290d6e2dc432c891d1a3a11ac5d8406b80d6247c013892d000e23d4733801b00460ccc0218c71001e099467f817b018a2edc6e084290556249435286dd1a8624a415e8b71123a0c6c48b8a2919ca311a035c91f004e24b400388f51cce006c0118333008600044978c71001e099467f817b018a2edc6e084290556016c4928921093a2a144f5891d076211ac051844f05661a9436e89290cb20c6c48b8ab70e8233944e58a2280b7020451289a48037010c48f800711ea008c013892d00d6006c03d814300b60cd40008a25125d01ae48f800711ea008c03e805b000224bc512805f866631c412f800e80b73b6403982ab167a2d5c007401b923e001c47a8023004e24b4040806300ca017c00d8339029605c4337401b804e24b448f800711ea010c011801b1482003c134805b1de22e8c60585f7124214e454883b1179a245200dc027125a247c00388f500461eac1cd85f904ca33fc21481ff18d238d43e8801b0fa6145c3e18daf00b624a43f687e917ee245c352892106aa031415e8979152e0e8c62385bd1a0e192202fc08101320194031891f000e23d40118027125a0004492892f00be10a43e18daf00b6052c4908355018a290419c8a97150a07fc48e806b12520af435b86591a660e8a035c7ff13bd017e48f8007000224bc021808100ca0f94492809b012a026403188f51cce015c0118027125a029449482bd0d6e196439c86f700be2394199833901562fdc48b8355028e05bc0b8869b001e07a4035405f923e001c47a82651482017a055c3390d46051c2ff800e814b109c3ff8d251b8d01ae3458427123e009c496800711ea0af45618b710cb20e8c3a0891d0b8216fc0358d5512422a4407f83c1193620b4621887e80d7127427c813709b206e202fc91f000e000449789250086009c496815911ea093434e8265001e029477881471242342c3e784850a721ffc25584a911c224a400f8859057a1adc419820704f5010e48f800711ea008c013892d01be016c021806b005a017c0178429122a00044978a25066a0ccc0a18b448087009c496891f000e23d401180df00b63a94021892f01d22f6c4948ba31db21f3c21485f70156076c6d940ab8bee002c0048e67010202ac331861b0ea21d3c72440ab8bee2bb414b87511c91010e48f800711ea037c013892d1d4a02ac011805b0016010c0bd866f03ae399c4928a250666279413188bf08521ffc4948b710cb2247402483cd006e08145dc831b04da245a021c91f000e23d406f8027125a3a94055800b004633fc02187a1071a239419a89e50d42098c355827d0101010e013892d19fe1a2c29c891f000e23d406f8ea50156008c02d800b00121eac48b80d5066627943508263117e02043ff80431252040c1d88037040a09f408c8e730a161164136892484fb1e7c3fd83510f01040e54884a91242120c6aa40d5922e2fdc013892d19fe14e448f800711ea037c75280ab0046016c008815906aa2894021827d006e0ec42588a9109521dc42448c39061e0354768810284fb247c00388f50086245c345800b0012009c49682050cc60864492826d0626) (ReplayFast.packedGroup 6 0x15fe37b83cc8afb051c676457b843a37c22bcc3830ae90146028847500c6028a2bbc06f052115d620687b907c515ae35784288acb1f4435786f08a77298467c452f8d9e315a290c35107a5142e37b83090bd6086a01fc795007d05660ac858480e30564038415582b205520a9c15902a505ce0b9890082ef05dc480417982f224020bac1751201077e0ef890089b315dc48044d58aea240225cc5651201073e0e7890080c7018c480406980d2240206fc0df12010396072890082d305a448041dd83ba24020ebc1d7120112be2be890081b30364480406580ca2402037c06f120112862bd8900893b15fc480414b829624020b6c16d120105be0b78900828b05144804143828624020b5c16b120105260a48900828f051c480449b8fae2092244c7d70b75121e3eb882088e31f5c3d4446b8fae207a227c7d70b69110e3eb85b688831f5c393443d8fae1ca220fc7d70e4910563eb85b888271fec497440d8fe624ba1f1c7f7125d0f4e3fa892e879b1fe449743b78b5624ba1cbc80d125d0e5638e892e872316bc497438f871e24ba1c6c391125d0e1e1c3892e870b0e1449743838b5a24ba1bec5b1125d0dee390892e86c30df4497435f8fd224ba1adc383125d0d5e3f7892e86a31c6c497432b8e2624ba184c717125d0c1e3f8892e860b0e3449742e3901624ba16cc7ff125d0b2e401892e85831ff449742b98f3a24ba157c79f125d0aae3d0892e854f13ac4d940f18ca203c2150ca9d11010a5e3ca8abe852b1e3c1b0427d8f1e25da136c5eb1261098e17c84b8847b0dcc3ec41c78026071a11dc5530b9d086e3c88c9082ff1e3c0bf41ff8cbe2ab2080c795020107de32d862c83b7141c50841d1890e34220dcc01917e106c63d787e0833f1d94183418586ea06120c5ce0b0055062669382ce809f013c167418785f62b820bdc2e112d105c647883b680c301843e2414f85c61d820a6c76f03ed04de2fb87148233180c33841118cee208a081c9c7005503fe36d837a81ab1e8c3cc40c184322012055cbdb123d029604d84408133091c494408d8fa201b63e78dd10daa34f2035c1d11201019e003891f1a52345202fc6f7166624ba02dc5a5125d01263d381110b521382021c579197900b62c7891e804f2004497402398ea0d2c0118900803710940c34001804e247c3d5839b125a000448c801b067a24040168043125228344978bdb17b222bc1304043800e23d418d891706ae2fdc174830d061e0cf47058043052a2cec6738cbe8087062c00388570a7214ec2a385bd17a60e8c49282c1109a27244318f050f7900b600d8027125a000448c891f000e23d418d8917067a0d5c5fb82e9061a0c3c6ac80431252382c01682b910ae14e45e9892500920e8400388f50636245c1ab8bf705d20cf418782b910ae14ec0468bdd0b9232e439a891d1d3e0ec42508a290f7a0f8c490404986ae0ba418685eb04420e842e487351a721834498820b094e128443c8c130ee5010e19e83570dbe08ec3ff83950a72088c42b402d800e23d418d891706ae0e8c5fb82e9061e0cf45ee8e0b005a37f40218856805b382c00388f50636245c1ab83a300920cf44808bf705d20c341878ce71886087c39f873914e21704016892510ca12ac254801f014e181430587bf0ee5013e3c18bbe809306c41ad83a2805b1a2c353802d1249010e2e08b930e7e1a343a0402d967a301200dc4310003006c4808347004e24b402d86d50dd210a428b86a5123e001c47a8043009201ec00d89010a9626f42c4802d000224bc50689291b0a247402781bd12ea249432c85cb08a2032c18d891717ee2cec03388c500d6231c0078a1d00be1ccc1d1406b8cb207a44fe85eb1a7224c443b4067800e00440308c350c1e183443b83b105d607ac3e28c3906220314184405f8daa1ba421486a5124a002400682fd093605446a185370f96017c3ba879d020634dc69c83c10655017e3c087f314f2017a02dc91f000e23d4021804900f6006c480854b004e24b44de802d000224bc50689291b0a247402781bd12ea249432c85cb0f9e1f4c52b806b0852019c03682b30e6a0a4418d891700b628ac102800f1a562954490879d0f3101b6480854b1b0a24740de8975124a19644de8589000e23d41d18355163a016c00782fd066a02f4060806d122e24441028d2b12421e7c27c8af680db2d0c68d8bed072e18e2035c52f00d60e8c1aa833500b62312035c91f000e0004497892508a20acc39a805b118a33044658b0704b21fa433a85e90c02183c3398205185a18ec20a405b80f60b1c030821505210126013892d123e001c0168001125e2834013892d123e001c0168001125e289458e80430102249400d89010a9606f42e58451137a162447a89290cb236144ba891d00b60ccc19a825d029a053c0078429009201b437483cd089e01ac3d0879f122e24846958a97040a0314608406b8ff629fc20984f9093a1e0402fc6370c66105202dc91f003624040de892912ea152c26a802d124a1964013892d000e00044978a25163a010c040817d137a1624065877d05ce1de417e82f514fe1fec0078bf7122e1bdc0088b3b109a20dc431882f00b60c340c48a170d4e303a02dc9010a96361448e81bd12ea19644de821d03d634ac3398b691241010e013892d123e001c0168001125e249400d8901137a)) (q (ReplayFast.packedGroup 6 0x70c16787ab073624844db80750a72245c17a8109068e1f4c3e8849b1a4a052c55d8443066904263e981090b090356167852d01aa041e49080751e4d035605580d50636041a06ac49119460f645c580d50f46231431a8530820f02ac167891706c6124465184c507361eac281850f037a0c9c1a3875f008624a41d186df05661f4c2b381870852003c63780db040a31dc1d881068a1f12bc07085b90a1e1f4a296c0ab0636245c29682cf00ea27a40708abd124114b64f484ae8a57130425e8be30bb61dda287c7d11a4a126a286c271164513e636a8c5e88931b54214431d895e0c720d0c4eb0276068220cc33d095d0c763e887d302131b7c24d4095874606941a3877702ea01cc04a87ea820f10a405582cf07360c744fa895d128604240838aa71be6113c6c882a6863b03545108940860f2f8c3bb42698bde2abc187423f845a1bd2112c1db0bca1d642958415060d0476452811c83b7047435285391632068e123892c823b091c404811d044a0d4411f852b0ac212e40ed8419101208941a8811d047e14ac0ed84b90ac211cc48d81a30e3e247c29c8921083a23d211fc2250d322c52112c225097208fc1238d2e847f0bfc08e4225823a11cc4048b15044a1d6c11f82e505a20f941db83cc847f1b3c08e824708e6202429d83b7079a0e3418e42258d0a04720d1cc55070a08fa08ec247125a047436586db089209a4214411d924a20240158225023a0c240d14225923a089427c83b9123d13e63528539189a247a264c5a7055e1032112c561165e35841238225069a25aa112c24708921bcc34c868b1ac20d34404802b0d4a091c395895703460fd42f587850896258455483e9043629540f5829d0e1a0824471887d105e08942468c668897169c15782b4847f206c2e8823f18a910661a588fe87cb0e1c1c2808085ff1a14239881b13a5068e33682b9081a0f4c2e681a3185109a61a684b8847f0d441e641f585560d6c1f14009902a002418482b9081a313c0fa411781b629b2069c00b05fd002618c80d300120fc408b415d884e01fc134815c801300243d287a3022f091c086ccf7005501ee2088d310831002608681f5102a1f44295852d0872034c643866b063208c400484e7102a1f4435785390026091c18f823f0a1e106422885cb036e23d2004c2e1001201ec57a808080f701ec18f811680130b8421189b509f20022086c1f5102a1f44295852d0f9e108c21c80d3190e19ac12380130c861c643a38745115a0c6418f850f141200260898009021a0f9454a41f581a620546d2842908d21b740fa4439902a03221eccb270b062e2a069c8150192034a02cc6c30a9e01641da8438849f091c5d486d70cc20b7438880a081a700ac1278247123a205448f80d314c6249454183d90d4a3712127c91f01a62054127839b019e27621ecc6af0fa9093e35787d081a72c3c06941f58cda29f2069c81514c600ac48f8429123a2494692842b102a1f5429c844b093a0c4c069820505b60a420bfc66b0a1902be1da89c8806b159c249851708460b3c3d5891d006a24940bf810318ca245c17a824f015e19d42f481f50636144a0fac4e909de23d40e183d906aa0d9c1b2852901de049432280c5109213040fa8cc687b3070c1ec83a282ff0b3c49285670926093c03a892102fe247405787a3068e29ac0a58adb0c16003c0728a6c82ff0b3c492824f00ea24842b384eb0d220ec40bf85eb0c9e38820bfc4eb0ace05fc2fe8b2682ff05fc2b38493059e19d448b824f0e1e01d449087a3157a2b242758cc501c62312127c2470992317a0bfc56709260b3c32d8ba11c3e17d44908675146500d632d85f508460b3c1fc817f1252091c4e289ab149e00d424988c50cea2b2467b417f8cb617d428b80e9123e124c2b38675122e0d8c167865f057a1e0c3388703074605fc561824e8ceb1e9471b4671859e197c15e8d808cb70b3c32d891d0cae19c407486ff057a247c2b38d808ce319c4167465b859e196c338c929048e00042b38f2e8cb70b3c3d5839b0e5603a448f85671742126c3e84605842e2d2408284290c0a159c5e94605842e2d24082842909260b3c496860513fa17d4422898914d2245c33a83630f4624841f9834b00ea1ad430088f48c0b24b416782171692041421484930f560e6c302892909ca1b6c07f88f1032a0f6c30e883d123a0fd400788c70bd2196c37b87570eaa121c2b085d50a6d196e1678783125a1ebc10d81b10fbe24841b18bc28c0b1ebc24982cf0f061bfc3ef834b0b1215a43024651923e0d2415e8347125a1ce4324c4af158518de16787ab073609845e9849b0add00364fe800b001a18d43d2822b05ee001c48f82cf0f0618dc1a48483092224b451389210dee18ec494824715161644565463b8cb22ada31bc00b001a3332316c49109d20abc2d382a716a5188e03181768c172f8c0bc80331c4e0f82303c58901de2822302c14b0a6d180627f80e11ac212f22ffc0e111d1066e12e842719da0ccc0cd81548b9f1a9435d82170c3916ee072800e8b7315a44f645b781c2358426145b5860a22ec18545b18d3a0a422d7c259030e052c19c430b860a104a00fc30b139200ec00f8b7c8b5b124448380fc88870e2c22141a189222c9c5c58a0b03420e6422745ab8dee162420645a5895e1f422c2c7d1135e1f3a2c1c1a1089d) (ReplayFast.packedGroup 6 0x1aae11d86c116ee313440385f10f920f0410387b313151a9e32c89288d4335bc0da469b80b60f8a323c0cf0c8d19e632c86b31e1e327233bc309130d17961dc865d189a1e6c2a985e48ceb0ee45428165152119c619584c88cd714bc58184288cc311b4214465b8dc210a2323c6b31a3d074e01385a7099217840e983e28c8724640efc15f071a020403181df0c461ddc07285dc82d305a40404627818a1dda300c02715f917f61ca86a28bcb0ee432e8dc50c2a183461e801d0bde20ac438820a8bbb15fc2e9c147001d10ae1c6815f08561dda290ccd90f9217c41df87b30f6a32ea1c7c38f0a411746171817f057516fe352817a823b04742ee45b783c20d840dd45b186c20cca0b6c305137d05a658e825502be0cdc17e816d02d605a4468866302b506d66b084ff01c206d22d6c3e3075e0edc53a45838d361a644e8457f85f616ba2a7c6e90aed0a160a5862302ee27cc1428336886f0fc43d18673086e18fc1188699083d09ae26c87d083b3002c13581d88a770d841e9453186c20f8a296c4d90fa9089611285e68a57178c08e87588a531ebc29e858d054913f61e6833307c623cc15c44f9879a0f4c1578cee8957128403787768007000c00280d68307072c0c1812488ff1ebc41d8eeb11b609f2042c345010906ce32986ff15a5059e5d583c482832bac0a18080810b1ebc2ab80cf16321aa435c81a708fe12ac5e388b9036621b40958141010a059a224c78901f60c42221c5890afd10c60ee808087271a6420683d3070e0e4a1c6c38d0861057e1c7815e8863050c19a442b80c6020220cc91d0056195c1f48ca901f62eba1c8c91711ea03ec268432983c2071c0f081ba838f00ac3c1835515a216242f085e309d213fc23c892111ea0dfc4f9891715ca246204cc91f0a7224a404c81c7125a155c0f042f780560ca45c38929125a1e1417b891d0cae0fa45ae81b10fc61bdc3828709072224942f582410fca0ec41dc891f09fe16dc1a589d4872319e418f891b0692139447886db1ce10ca650c8247140109062cd8597161a20ec35f8241147d0bde26283f71432134c50042a5953a0a9217ac4510b7e23da173c1b70b8d0aee15c83e503590166229805884070edc16641e78b4e0f8a0c8c5b102b5019e1c18512804b019c01287d10576246403380070832247a012c2bb12320cf401240bf80262474289845b098a2302012c02507360b9c15d80670f82001c48f811b095e2f4c65e87d3006a1b540138429017e003c0728069040605e40c881e70652076205fc77f017202fc0bc853702ea018c1c881e6804b0bdc01242e788620aee17a802480cf00ac003891f05ce1df449684211a5a214c36382f5122e2fdc2158929057614e42b484a11ac230e40338429038624943458b3b0b961acc61342bb925a108442986c71a5a01a4003891f01ca1ddc0bc8191057510ae49684210d8e34b4003891f10a60cc603480e50efe0854478829102b62d343678331085215a40bc4421918a31d2012c01300490c1e180811b00260c92101c0e5120a1dda0d6c30905c60f4a0b0c06901be1dda0afc2550665054617e814706690426031806913e62c7400782fd028e2baa047cd6109d20784027ca2f0eed00d649680ab011e040c492804f02121b7c69280350861042648e8247027206f429f834713d20b3c12387830f560e6c08480430a72159c67185c70b9610a4229868b14422dfc66b85eb1a220e8a09cc4af0fa5013e0558139095e1f4c16781511232013c2c48139073624a419d8b99015612bc3d586d50dd210a43e884930a6e126c2958601029206b407288f51242003c0af8cf482a302ac09c84af059e0e6c4948103123a24943d585a50fa6126c3528151035a24840b084ff01c235bc0dac3070b6d058615e8bb509fa0b3c31d87030f0623d45b1845508be058458680d513ba335a0d6c4e90b59054605584af0fa6169402181510926052c63285d31575058616787830f6e0af431d8b6307461c0c22a81ad18c10546021844882730b3c1cd89290f06040c48e892501561eac1a38585093615bc4f487d309f2010c35284290a2e124c63284ff09d2174c47a89210a6e06d46a48aa1027204540a88cb301aa1edc4c889fd001e00443cb85ef0c1a0ed44e48b0d17c903561aa836310c2245a047c0d502c20b3c1238929015615bc27d8783124a196404787d309f2010c352842909261a4469a83b1118a183430a85e90ede17ac10286751592245c4908363061a2aac10e88f50356003c12c8202811f0b3c3c1865909f60fe424f82bd0d6e13f431d87410dee114415983a3034a023c2ef85890fc61d9c306860f0042167a159c35506c6245c17a831b046614a419a86470229058621880ab059e091c494856f09f61e0c159891912420d740278b9906de1edc2c485970b36058447a8991067a057c4e48917085613e421484930b72348469a8627001d05862b784fb13d203841cc81608567091c4948919009e2e6460040d58156035447a8925056624641ae87bb009e2e7419e8589124212bc2188b8b14021b7c3e942b3859e070c1fc849f0f560e6c1598443008604242c285390ace12bc24d85cb07b210a429f872b0c9e17ac34584210c1a09b4287c42d17f9110e16781c308860d1c257444389d62af465880c5076204940778b270c9e17ac79989f48567))) (q (q (ReplayFast.packedGroup 6 0x23d4012872b008627a4155830502da2c744d18335085214cc29a830b0b6a18cc31c8044807f00dc48d804d060e2494237892b0cb23c9c01684af008623d43e987d1122e00940e186a50daa0aac214849302aa1e04307860d040a0ec453680c508ce0494115820101de05bc18b8357157500de48d804d006e0c1c492802b007e02f400040bf830e003a05ec043067a06f459d865911ea246401280bd0852159c24987d302aa1a94526860d076229b434880c50f5a322441d892111b613ac05f40bd804a1a2c36a825d19da066c3e787d3066602f429c835f06ae33c40c5891d054e248201fc33d037a2cec32c811b0002010c48c81170bd6090c71f84290fa6124c352826d0c1a0ec425d84ef0a06248448e8ae307d200fa121c1bd084e1a2c36a825d030e1f3c3e9853915262474281818b12420abc2488ca3118a003c199835715ed062e0de897312f23c0a08bc043067a062c71f8ac30cb229340de8e3f067a2cec48c842913fa145c143892112f225d44e48c3d0762045c53680e381c6003a0c5c243123100de48d804d060e249401b8007004a070c48f84af0086062c3e986a50daa29342148b3b09260554306860f0762008453680c508ce3074092428f855e01a410a828f05221a7c163837d08190b06007817985fa15f2069c069042a26b201bc307060224941c280370cb223d425787d30daa1a94021892501c205e42148493073229b41d8860d02aa140c30583e10292034a0bcc0e102f210a201bc4af0fa20b043e98043093e2fec47e849301c2130425e850917c60f8410a8036870b246c1c2804c896f0ae424b838307e2139a237c2c107af37443e787d10daa15aa0bcc14b044a05e403488c4874327bc494416f828a05bc163815a86b719641dc845b03a207fc200803d07de21444548bc1183d0d0661f85930fcd0cae1df8c4c84871b541214307925a246c1958007123e0d2c183891710a60186012857f02be0c141a0846702da0cd421485dd07ae0182198c45b197216ac39b432b925a246c026892506b60e141958a0f11ea0d2c3278929067e0cc448c84a10ad20e56510842886570e1447a834b07421a9449488f1067e246419884a10ad210a4195825d07290e8647a834b067e24a407083a10a720cc60708919044a0cc446243a199b20ec463a802302be023403180610bba05ca1c2c001141d0d6e48d804d124a283c47a872b0f56209c32c86b300020d6c1a5891d067e0e1448c435b8cb21acc1a580e1067e07dc48c83a106b510ae35988fb0cb2336440385f100422ff41018457038206bc1dbca650e8102be22d86b311f619642e58cd90be207040d780ae872b0a3435180630efa057a1c2c57f01c2140c25f877f1c0e057c1e8806086b7116c5498cb90e6e14e42c486f7044a1de42064341860a2042121c39509ed0896046842a841b052c0bc420391f6172c2f8850f19b104d647d88070c2a183c2a685ed02672fe45ff4037826604d43bb84b7006d075e0a5842882ab17a42f582b90f0102360eb815e809b02340aa804d040608941cb826a840701341cb8155041a079457e831f11ea072448f89211a8a10720e4c3970392080c0da420d809a05541cb808d063e23d418c824706aa0d841d382430faa11bc2d384c90bc61a641064243809a0d840aa808d09b208961a08918811b0554046804c81d7188c0758776811b0e5c046420d95321bba0f3c6a7124905560aa892c83cb0abc0f341d59a46251a0c8c2d30369055e285892082ab055c026819103a606441a683970902220c19981d50ef21a6c0aa4191872e06d416982cd076e07246b4415782ae01341b081d282af01341b08d69032201341f281e5070e0b341c2835b06c200ac1cb806302ae083423c86710bc6076c46e420d809a0e5c015836106b60e1c1f283850322055c15781e5059a249449486590d66083422887370dee1032106c0630bc6028c26a82430522056c34e86ea82af0b3418f806303ca0d543d5815708f2199411285e31ac214420abc063059a249449486b311ea08343e485390c461ddc05b8157084e317446e420d8ed61ed449e8aab1281064602683610322074e1a289188323013402d83e503ca0e1c16683611ad2018c0e985cd09aa028c12181910851074e03186230e9a1dda0e4c3970b6e0f8c3bc84fc82ab0e5c2408333066e0bf40aa41b583c20eba096c56d179d047627485a70c5a04b42f04101872e0d84441404d809a1804496891b020201341a4834b004a358419f8642820323d448d86c7125a246c1a5804d09fe246c6b780e11ac231ec63a84750369013648d891f000e013447a85e502020abc27a81d3068e1362080c04d124a04742f2891b123e001c47a8f27048e24a432c82bd0d6e001c47a80270e8211440808507068e35bc26c85e68203091c49480271242247432c8ab70dee0af435b87410f12001c1dc820d0cea117c30682b90ede0f4c0808ce706aa07241d1411d9236047448f45e5809a132e013808c823b001c507404d90ce2494026891a81bf11cc08e8b78809b247c02688091252163c4ac892d06961792026c02d123e2564496834b0bca24a40268d6f067e24640af8779118a0e3c06f80690102050c0b9415f871a057c040404d91e235bc031804d09951796359833f1232179448e802308eb35bc1c6815f058e0204031847515e1) (ReplayFast.packedGroup 6 0xf6456d8952808b123c459403f875e0cd40a182d0803315a42998174802b006402680670056032c01f8015073624940228929036e154454986470855011600a82e300320134033802b01962494022891d068a334448c858906c20f8c1e682af02ad011600a82e3007e0b4c02680cb00ce06dc00c85510d0a06e41a285cb123211441b08b1d05ae1d6c66886e10d9e0d442c4831908520f8c11a804511dd019e492804d002a00fc00c80cb063200ac033865905a61acc1cd80b1123203c405e845b183e02ba078c57f06c214e42a4891f02d2206417985ba817b1acc32c8521085502c648b802b17ee196435987b505d230ec3e480f1017a2b0422d8c1f0e6e02c43228886817b00ac32c86b3122e2fdc61d87b50f9203c4708891f11ae0ba447d891d017a053c0be830f024a04a41b4801d1ac5053e32c85eb12f609b4306893f0df22ff2078c1c10b820eda05ec6b30cb223ec09a82431772070460f89c880cf24a416d82e300560c645fb891702de246417480670d4a1f1c35686bf0cee02f448e80f113ea0814148806307ca065c1d7835103ed03c61de8201075e06942e585c708ba0fec07840bd85b60b8c0a782d707ca11441d781a50b95019e009811b05b60c640b7891900562fdc48b8c3b05d21ed417189f111f61f2448f85390a9a080c1fc865d04fe08140ad81a5039e07741d380bd010217ac14983510c1a1dcc0cb83cd07620a0437086cf018a10a403384c2850304ac092803d01f603cc426884a82b70b6c171888306aa0f940318623126a056a13fc65d14aa183c30a82b90cda0c242f485ed0bde357c2bd8640840700ac48e81b90bd6193c52a826d0c1a1dcc1e188a3114221e4105800504421124425416b82d60cda0cbc7590eaa11f4122857681c7036c071416986c2073c0ee816882df0d84171819711061de40ee815e8197005402cc31f11e900de61a860e80330064496803f002a0b2c2c24019925a01640b7802b123e005418c804d0a960054492801911ea0c8c0db841d01da2e7c173812512422474241860680332fdc2a582cb0bd6193c06588f5122e0c8c0db841d025603b45cf81a713c22edc49080190ee200dc1578201105a0f4c1108b3480b30164496420186aa31cc1f241f7839e02020dcc30905b61742063c35b043a166202cc015007e0b2c1eb40438ad61f4201fc03f030e00fc10080590572005402689250596002449481e70d6e0c7c47a81b712ea292c198891d0ce6010c48f80c702fa2eba063c1250252033406380411a2620fc2f7882c82fb03bc07d8b271241010e0db854b019e21745d58c4d0256114429382f0807f0134100803f125a249402c801502fa24a40f3804282ab348c48c40438d820ae41cd831f11ea0d0c47d8a4b12320d8418c891717ee010c22d81f70e6e307c37b80af082615341388589039a354c65c404380861b0452588fb0686097c13b8207041209c43a0845702aa01dc14e8df117d505563a08457155e080c61281b902a909de02186c1149623ec5ac81cd026a090c46b88c3035e307c424425f8d821cdc13b8243900e170409a4181839e10c20bec04d007e24b400a8127819235a201fc20100b200540268925059600240f385fb0596169448f800912521adc15c831f063223d448b8bf7007e081c104812707720cc41ac812303fd049e35b8a4b123a19cc03c8c1f1afa115c37b829d0dfa27446f8843f124100fe35b8a4b1a3237dc30a860f150e17bc01f8d7d053a0a7c6ef403f955e045c01f830f0302129c0c685c6817b077415d405982de005402689250402193c02c88f5125a1b040cd834d068608141038209123203244948a4b0632245c49489250c9e17ac306804d0f0a1eac00a839b12f6323405e820302fa06bc61282cd024e00e41fc83fd0d1226745c1420386ee299c4244127840604a42a681b8817b193c2f589270179032617082e306c2065c1d7877911de077419984f90282097c4f24059802a0b2c10089250c9e05bc2f5804d048623d40db80c912521adc093845b00b20cc45258741055e13cc49040c9802a0c6400a82cb0192097635287ce81932494026801502de0804121891711ea06dc1658a55040e0824064891f0646152c07683dd01962edc09581a7105a00da121c2cb0c9e17ac47a8319122e090c49486b71a72292c13682070b4a247c54780bc84870b2c115c7d10f9e1abc6924201976600520cbc2e306c20e3c1d783e3032e10c20cdc6c114a9062e064891e830f0d34496416f863e00520b6c0cf0a9606dc5d582e7024a25342c480ef18962822093c5eb0cb21adc0db8a55040e18344ba8a4b024e344c0dc80c70255049e1e38b9e806f20fc46980410b42022c2e24015923600541a38036802b005448d4079955e01e208bc9a7199102f64bd8c8d00f300fc66e883f10920104612403f8f5a049a00ac02b009a02f4492803f006e000424f81171252079c35b82bd11ea070c5b1845b08c2115c1d1863b053e01e41418281037200540aac51d1086010205ec91b0056013401f8037124a000425780e10bfe055449482bd06360cec5b88919123a140c39784c304fe0f2405e809506aa136a0aac02b007e013408bc00105b2169205ec0e10a0616e439e40438a921aaa01fc91b0d8e00de183803712520b641d0403792360c1c0268037007e00ac79389170002)) (q (ReplayFast.packedGroup 6 0x1ec00a87af0f0624943d580ab015e029c1fc83b9062614544f882050d4a1ab435f829105122a7454084a903a22a4412680ad003a120c51f88c310da21e444a88f51242082c15080ed03d2162409e834f00d22d4c618800f021e245a053c015015601ec0518121015e2ebc48e8549002a249447a8b190196063c3568b77016624942a4801516321ab411d807506021ebc3c1804112421c3c29480b1014e28fa059c9250a92005411d87af0f0601042f5864f0a520a9451f8c6d10da221444a885f0c6204f41a787090442094c61840af863e0482053c895069d028e00a80ab1252246c496808f808220544f7407b802a02ac35e40658102095419b404d855210f2020c0af01ba0054020804d00561cac0f389250d6e029c24f8b190632245c0ab88f5027e01ec49084e900c901ee00a804d124a1adc395802b03ce01040578783163204fc03d87af069a03741cd80fb0306023c051876d091a071430780d7040e20a2051c01500561e0c492804d0e56079c35b84cf099a1f7439c873707f61432047c01500821ebc026802b0f0624943db87e3155614643b782eb05da2702032c041002a1ebc0158783124a01341a680dd0d6e1cac0f380af16320c6448b80a702ae23d409f81e100f614e41fc839b00ca248407d8183018a013a032c041002a1ebc0158783124a01341a680dd0d6e1cac0f380af163202cc1a189190632245c053815711ea04fc0f0807b07f20e6c24887a3011e03146b680e50306003c31a80ef045a2d4c2c485a30b522e4456882cd0dee0d5432081b509b6092412285d5085206a40408065014504fe29e854d1496116c0c78f16814f02bc06e801500821ebc026802b0e56079c3c189250d6e2c64059891f151a3714610807b0772150418c8207041209c44208c3d122e262c3a0876f1186029c22f887b17e6089c18a40af82ae037409f849f123a05bc057839b002a01043d7804d00561cac0f38783124a13ec1a6834311ea07846b089190632245c0be807b03060314261817507620f241e8814b028e3764214800f040a08fa0b7c041009a0054015872b03ce249435b88f5163209dc12f853d04e21c0c5c68319031e245a09fc925009a00ac00a87830e56079c02087af02ae04fc06e839b0d6e0d341a188f5123e2c642a085530cf20f04253807b0632245c0b78183040e09c407b8bb5013104fe35b813e82af0c7c06e413f93e2247a090c01501fb02ac48d40dd9ad6010203dc04d002a00ac39581e700f62492059c04d002a00ac39581e7124a1adc486407b8e0635f2020c041125a005401a891b00f6205c06e881707f2013400a802b0e56079c3c189250d6e0ee462685391a3a20e430680c503c21d9c3bb8175014a178c2c4819d0fc60b34580407b975e013400a872b0056079c22d89250d6e1e0c39b86fb183e292c6698075063e23d40c78851109220dc2008407076a0ef45bf8cad139231642e485c30a36147c09181210ee602cc6194079996210ec07e4041802a00d403c804100f6247a057c01500562494026872b03ce1adc37f85eb14aa1ce40ab873680f7246c491892c8083005401a891b175e127c00a8035123624744968079009a00ac39581e70f06249435b89d511ea02bc339816f040e082403d892101f60a5c5738acd07da3404437804080f7205c026801500561cac0f389250d6e13c41f885fb13a204fc37b8b810e6e114403d416f815e00ac0268015124a247439581e70f061adc5ac8d190c2a183c1d885e90bde045c4908aab089203ec1b988ab15cd045e33984f107e222c41c084170932012c00740af8056013400a89250e56079c3c186b70dfe17ac52a826d12f61ce439b860d040e0afc2168463191a045c45e837514cd01e603c8baf02dd01e648e8015005601d41808035009a1cac0f3892500f2247c49689210586068203cc0150056013439581e7124a1adc0578a4b0152062c103820913aa23d40c783ff00f1062e0158925009a1adc39581e7002a02a452580af16b22ee45e28bc700ee34ea0b7c01502d300d448d415b8f1e2fcc56841578c1a082415f859e829f1ebc56887e10b121bdc53d413f93a2160c5b482ad083d032e06781b7165502f61f880b186da23b451e85b30c0d026641a898b10d604fc5bd404d809a02644948247030d0266026834d124a00ac00a8035123624a44968009102a026412e8a54813300544928035123624a4496804d00ce23d440a8209031606dc2a580cf1dc9019e00a811b006a2762026c04d0056005403389250d8224a40588b19068624641a4891b03c206ec494881b0a721e0c1aa81c713e62b441a98589013101360338d6b0632249403386c10056005405e88f50f060d0c48c8b190a9a14f43d789f1123e245c03a818f1242032c0a7804d123a056c103820904e209d41378157012617b434b870702d220c2049c1c1007a117404941699be203cc11386451475055e00a8783124a2e5c0ab898a82b700543c189250c1e073430a85ef172e357c0abc40501e619120a7c9250d82005458c854d0a7a1e0c1a187af13e217ac0cd826d0c1a081c13780f1106a230c5fe898b10d637c4079813f044619145fa40f18e0a1a5a065c015122e01d449089250c9e013408140bd80ce02c618f8d6a815f151c361832a80cf24a400a892d006a246c40a822a809b12443d183f109d6) (ReplayFast.packedGroup 6 0x249425883b91239035e29c807911ea033c0338925123a3714065c6a5167e24b204bc6b3163101e618f8067802a000c07e40378082005449285eb0dfe25ec49f4029812e246a006c9f31335000e0018029063e019c00689250d6600543d7804112363c9c58c834b1d2a14e40708d6f13fa02b2014c015006e00a401ec2cf123500a601b8029000600f400687ab002a1cac3e0846b124a1acc32c878309f6010458c85390abe1bdc37f867313fa246c03c834b08ce1e941198a150c8101e648d8917012e0d8c0a7403d802a05a401bc02b063200dc06b8029000600541cd88f51232245c51e803d02f900de02083190006249406b86b3002a0e6c0148b190a7223d448b803d02fa27f44ed80ca805300dc03c80670052246a03cc31f006f000c24f8041002a249401b803511ea1acc58c834b067e14e448c8079123a27f423380db122e037e05689a300d50376034800e81b7249400a80350d660b3c32c878306962c643d78363031226440d887b70a321c0c2ad8455076a0944420876f04d100de01b891b01af01044968817009f15bc6498bfb0fa900de01b86bc807b249400a87830cb21acc3d780410bd61bfc6118cfd177900de0018925002a1acc58c8539008223d448d891d00f200f4274804f12320c644fe8917006e032e0f08467015b1ddc0ba80690ba5013e49088f5002a2b945d7403d800601e448e891b124a1acc00a8b190a7201040568919063227f448b803703c2119c0274037924a1acc32c801516321ebc020816302ca15642a281250256069c079803d00761e5c01b8cd5178e30d40f68696815b247448d8925002a1acc58c8539068a078405685df0b1223b45d740ad802a1e0c492834519421acc32c8b190a721cac0208451014a1d043bb80c517a2221c01e8c2a80f3247449286b3002a2c6429c87af154223344904003800601e449484ff00a6325c1e8804111e21a1449280af0026005405688df0f06134c1f383b11236032c49c800f01b60f2419f891914420cb421440cb8bd6193c4fa82051d62092a03cc003015e00a406540499e4e24841b182f680530d2c3504003815e005400980ad11be010449488f100060fe42398685005201e448d8049012f23d4490891706c62352024c49f009101e6342847307f20104478849f1536246c024c015124a193c2f587830f5e245c0c4836303621bdc38287570d4a1f24306826d0a3210cc5fe40299252000c34284fb08e6005405688f50026237c02088f1015e091c180804901960094490809704660cfc48c857113fa00a40078d2d00f2051c50e40cb815a246a04bc0150f061ebc49285eb0c9e0fdc20883b113ea183435286ad0d7e1d5c37b81b10c5e1f7c0f5859709ae0a6a024c9251536193c2f587a70d0a13ec239801511ea1e0c02088f1048e246c0128571016634b403c8355137e01241f38631043a0c5c014810f0b5e003a03cc0150f061ebc02081b10fc61bdc2c485df00d608bc04b404989f6340c20885a30e79000e056801300060c92006cc2f1231000e00a80ad0026237c0578783008224a44788247001a000c119804907e62a2c594877d0dee06c41aa80cb1a9a2b52024c0410cda23c42748233002a1e0c3d7804112360cfc48c89fd00f1000e47a849f00922484492864f002a1e0c2f587af123624746a383e904361c14696842f16321afc06b87dd0b2e090441a81bf148a0c0c3f28859025603d40018d5e81af005449285eb04361c141f487af0f06193c6a38ad10f1a03e41cf848d091600f43f2883502560ef47044049809200543c183f509d237d42c485a315a2032c1aa8041123634b44df842900de12ac515846681970054058c91906ba246a024c9250c9e00543c185eb07ea1ebc2ed85d91bea02cc06b835507160e2449081b10fc60204384870501060902006c015015a004c46f80af0f0624a43d78049094a1e94119800d01620fcc5458b290ef61df437b81b10fbe0d542c48317022a246c2b885e30a6e1982058c4e9025a10a42b08ca4801b24a405780ad0026005446f80490466091c48d800d07e62ca438c8d2d00d5025e1c480ca801b13a40248233008219b400a88f50f0623c43d78925048e246c059800d00f315c4014800f021e320c06a8c068093005447a804111e21ebc24f83f5012e0124492864f002a1e0c2f587af048e248448d891d1a8e0fa410d86f70e0a34b42178b190d4a1afc3ac8451080e00f412080f88093005402084e909221e9c096804909ba16242d18b9108521bdc29785cd00f1025e00a8783124a193c1fa85eb008223c43d78247016202cc06b835507160e240d887e301021bdc2c48479012e315c33581db092614dc1978b2081af02cc49089250bd6010448d891d1552086c10e86f71a5a01ac065c255056102ce429891a8163010400a84e909221e9c02484dd0b12175c2d18b910dee1d64297865a815b0c7c0158929103601044788015015e1ebc05684fb05fe037c37b8589172102b6057892911ea0c6448b80150f06247405683f50162248407d83e9083213443ee864c8163005440d804109d20a5448c835313e612045888d4e815b206c02088f1002a19b4056892107e62b9435a891906aa2e242408cb6815b19b4020801509d20a540568919186e0e52057c1a3125102b640d856d08da1e4a053c9290082048416d80a30a92)))) (q (q (q (ReplayFast.packedGroup 6 0x1912002c7ab00f6007448f80030082005418e8069124a001432785eb002a007403387af000601ec48f8029002e23d402484ef1632331c6b24017800a01a4014801d00ce00543c18b19122e0d8c00b8705036101a600a801d00ce249435f86ad000a1ebc0018029122e0d8c44b8d4716fe1f1c4444029803a246a002c069000a23d400a801d00ce1ebc0018783124a01ec48f891b122e0d8c03a892109de04ec0818b190a7a15346b28189076216f40d88e9f05320e8a002c069003a019c3d580150006121c3c1811b163214f42a680050386245c1b1818f143e06c411e86f7005226447864029823601ec48f80030082005449488f10cda00a440e8d4b1309001600e8005126501a600e8067124a1a943598929003a019c3d580150006121c3c18041130e1bdc48d891706c606c2033c015006a2542022c0150f0601ec48f80030082261c37b867d1ab600862c480208077340404b401d863200ac03d891f008a007402c803b00820e6c0338015124a1964001878300822f24650893f0df61bfc48b807511da16242c68021171a162c04b4067923215fc2338068808b192400e403b8f8201040518929095e2962010c9211716247200ec319005602a44968917002a000c49280590f060e6c03d80210bd6007400b8b1901061afc1b68a3d0cf632d4022401d924a193c2f580150f5e1e0c02086ad0e0a03c452a826d0c5e1a0c0f9820b069e21d444940178006153429e89250bd6005403a87af0f0601ec41a88b31186227c45480bb016e1dcc17582ed105e005c1de803b003a27d200bc9250c9e0054001807500f60fac5ff819f13ea005c0944021873601640338015000624943d78783008202bc29c853d0a9a02ac010865d000a1a943568b970b7a029c062812502fa2472053c9191252288405384ab03ae05d205bc48f1a820492002c925004219740338003015e14f4055854d002a01d43d7807b00820d3c4488893111e225444f8873106a17b400280bb17fe02dc30940bb800600540e085bd02b5001600a8783124a01ec02083c30c26082c00281ef109e1dca010c067000602bc29e80ab0a9a1f1c01040b7802e007600e812a80430054001818f00ea1e0c020834f1122224c4478021115220d41f78ab9109a2fcc38381b081570054001818f0f5e1e0c03d82e90d0628f405586950d2603cc618848f10d1008603d89251122224c44f88350bda30f43078021078502be49285f1010602ae00a80030d062d84476829d11d5019e00a8003124a063c03a87af0f0601ec02086590d6601b439688d700ce0d3c1b6836f11da308c3db8e9f0b7a021c09940a980f6247a053c1cf03ba29d44f9808104aa05ac14640978006116c492840703fe0fbc1da8c6a810700543d780030f0601044928b190be20d3c35f8893111e029c41a407b893e025c0518015093e02ac48d83190196005403d89250006196439587ab012e127c05580410106254449b849b00ea15940768949058605b2041c0cb002a01ec3c180030106152c0db80cf17de2ac44ba8a9d122e000c00a807b0f06249432c80a919aa1f8424f80ab00822f1c1b988871769020e041801500f61e0c49280031792032c48b80750d062d8449086f70dfe031a041c04101ae032c00a807b0f0624940018659093e02ac48b891900ea063c490857f00d2031434780af040a0854544800f118a0b0c48e80bb016e02d41798aeb14120d5404185891e1102be492801500f61e0c0018659008201a4062868f05a6032c054854f18de036c21486a50d5e052c24b853714e61624481406985a602bc034821501a6153c21486af041902be2bf800f118a02ba06dc54f18de10a435787d281af025c49640af828e2bac03180ae819723d400a849f0156275203dc49f00f502be0ee8172814f16341504097802a1ebc24f8003124a3844053403389e20fc43d18cc50ef6126408b8033001d00364c58099030a2dea001c015000602ac35e8003001a247a03cc35313e500de3d58324801b005400180ab12360c6400a80970f5e00dc0f080410f0624940578929122e0b6c40d83af063e0d5447a823b03622b4437b858905fe14ac48e8479077200343cd8079123102be02c8925012e1acc00a8b190aa6150449286b30cb200543d78037000602ac020891700ce01e41a74097815e0c6418f88f5012e010401b892d09b207844968b3f050a2fea04bc015124a196401b8783008224643dd836f125a205c29681910d4a0d545c387b70fc6032c62683bf0782245c3dd8b6115fe07cc04b40cb806e249402085190aba0efc6538d1d0c1a0344751409791da01e42928c3080f31e0c5728c3b147a23b434180f30b39019e4928041002a22444498873106a17b45dc8c3d0df61a5c0108522806f00dc001891e806f019c03c8037012e24a42ab8015019616fc58c40cb8aae036a04bc55700db005404b8924806f02bc0338baf124a00dc03c88f5019e12c41e086590082019c06b892d102e2a5c1fc81a7124213c4036881700822cfc0658bfb01f228da01bc0af01ae01e447a892d00ce2ebc4928659019e00540338539167e1a9468e83c1102e0fe400180ab0082069c01b80f911060d5407a867311a903e60d28c5502560a4c6b140f5819e00542aa854300ce1e0c1aa87b71186234c5eb88ed1e12359c48c40d781ae01e406dc8f5019e) (ReplayFast.packedGroup 6 0x78e518800283b734a400141d7907a000a0e8ccaf00050736164800283932e5400141c79932000a0e2cccf000507065d08002837f27e400141b98e16000a0d3c0050c51068e60d80028343078c001419f800a11920cecb5b0005066e22c8002832f1cc4001419594be000a0c9c99f0005062e643800283131b8c0014185938a000a0bfc667000505f64dd800282e7232400141718bea000a0b7c98d000505b616e800282d700141e241699312000a0b2ce1d0005058e4c1800282b7281400141578f0e000a060c0c10005053e0b8800282872d440014105820a000a09fc4e5000504f60ca800282773b2c001413595da000a099c681000504b633780028257296c0014129896a000a092ca07000504867228002823b387c001411b9226000a08bcd7b000504565968002820727ec001410194ba000a07ecd7f000503e651a800281eb2eb400140f39806000a078cba3000503b64cb800281b71f6c00140d795b2000a06aca690005034e4ca8002819b1b2c00140cb8da6000a063c6d1000502ee3108002816f084400140af8432000a056c6d9000502ae373800281530f5400140a787b6000a052c61b0005028e30e8002812f1894001408f8bf2000a045c5f70005020e36d800280cf1b5c001405b8796000a022c3cf000500d633f8002802b24b400a803480830674227403592360d2448d833f0069005618c892d002a23d418f886700ce011400182b9123617d43338a6916ce34a42108040808b219c02d82b9000600ac4f380451251019e001891b0cce1814429405b80062e544c485030da6084c0718b24802b0054496404180b6158424984ec802b005448d833f10ce00d648c80030bea199c534860516ce27f400782b91dfe34a200ac02b006a0054020806700060e5c15c85f5122e2fdc3338a69068a24641b088c503ca0f8c3c089210b12120c5a3406780061544678891d079e0d345184041800617d448b80410cce29a41a2891913b6231407d80671241010600185f50cce173c58c4015806a245c00a8041009201ee1a1806d923201a61b081c880930e5c08d8d61023a078448b83970202220c490891906aa31f2020c003057217d402083430cce29a448c8361118a0cd43c083330296381c13282111c9501060018045079e28c200ac39b0f5e00540f080410686000c6b080490f121cac2fa89190cce29a4462806707e6248407d86b506aa0dcc0c180c502ea1ddc0a1814702960ccc0528415001e09942ef898d042210a42598b4c80cf000c2fa8ac880931414001404183c23584020800312422d9c5728d29050a2462020c0411ac233a414a846713fa2462020c003174234a45ca401580ea010435d8b191242005448e865f027d010602089210f460116001891d16ce28c432f845b0c2d010600a8920806b00ac494801d069a000c49485f50cce006c48b803505720c2417182bb0c7e0b94731817f081a0fcc3658383085100d64948035103635841944035800624a400e85f50cce01d41a18921123212443d18021800629a44628780803b279c001401580060f642b48e1e800b180c001c02b00060054002834b0069000e4ea8002802f096410782888007246c18c807b123e246c47a8003000a005400b8917031e00740108439125200ee678853900532e943e94021924a193c00a800300ea023c1618928803b0054001891700ea248400281b70a7e00240d081e71252247422d8975003a1cdc66a86fb007500760028003158a33c200bc92d00f6247c00280030aa20054492801716321ab435f891711ea249432780150f06000c002855100da1ebc0db85cb134214fc6bb8a3f10f222cc44f8003000a06dc49285eb00f6010400a8c6d174e2ffc318808b0c2207ac09580cd0415005e00280030aa200543d7892511ea06dc00b85cb1632114c3568cd11aee245a00bc0050006154400a81b719a226dc0104005802a007401e801d002a00143e08168800b00140348049003a019c00a8005005223d400181c3008a2c6429e854d124a193c13685eb0c1a020c1fc83f519a61ebc6a38017012e2e442e4870508ba335a04bc3f907ea249400a800300f6247c2c485910fba248442f84910f4e139c1fe8e3a802f005447a80670f5e01ec48f80030082286450f8897124216242ca84910f4e139c00b89848107249400a800300f62ff45ff87051136217c33e888d07d50126002804900d30c047934049808a249400e8067002a000c002802911ea070c58c854d0a7a14e419f807b123e01041198919009227f423380ad00d2020c1b3836501aa0e74077819315c6191409482c71252272401c866d0bda236412540838006005447a80671632153429e8783143e225c0d882990b2a1bdc0418929149a3c32041c00300821cac594898507ce2ae2034c01511ea2494001833f1232070c03d8041026a2474102867300d20354077819302520b1c7444069802a1ebc0018a190042225a024c1e7002a00a447a80030386007403387af00f6247c081881d124219f450c86f70565011600283011e4e007403389250d6624a402280290d5a1a9400a87af0f56000c243804111ea070c6a387c70b8e172c2288b8f05ae2472022c00506023c9c0018029002a23d44928783003a019c19f86b312521afc35686a50f56121c0208919130e011437b81b1046e335c06a801781de)) (q (ReplayFast.packedGroup 6 0xb6c041875c800f0024003800d0066019406b806b0572246c433892d123a082c19f8919003a24a432f8023071a057c163806315e211440c24065802a00cc02bc91f0b1e246a019c31f00120034003803300f624b2019c00900d20e5c06b806b002a220c00f838707ca02ac065806303b210a425c80ea801b00344338015123e00741b8891a801b0c7c006817f02e2245c47a891906da235416287a31241003618f8009000e00cc19381e102fe00545fb891f122e24b448e88f500ca24a432f86bb163214e400684c51132235428885890fba177c2288caa801b197c35d8b6b163215043d786c503c20e6c0068057012201dc07b81828123335423f83730361015e29c80c501a2129c25180bb0eee1dcc0fc85f3029a015c0f888c301ee047c13d88a701320244201400d8ee20bac05d84ad0776003462c80b88177034466e800d0173234c37d827c80cb05fc0dd835513e623541a989208067019400f4007801200cc05c8015123e05c448d8867125a001c47a833f123211d40cd88c48173002401980d700d624b40348d6900a30e5c169819100a20f92019c0090066005448f817f1236219c00388f506e2082c041805308e6134c478863d049500ce00480330172245a019c033122d02e648c892d073605fc5fb831f0f5e005448f83f911ea03d405e8920806700cc0048bf7021607840bf892d017602e44908bf702fe1ebc1cd83f900b203d624280fb121e2354573859b06e60fb40e588a701a2318c14b40bb8f5e06ec40d83a48067002405d810b125a00240bd89290d76078418f87af163214e40608bf702e205bc07e800f0762051c0ba80c5006627fa05dc1ef00cb076c25c8064810f064c2c040098056005400480da806302ec05183b10d4a152457489f08013245c00480870061010e6e88042810f005448f82cb02fe05b4021816700b1010e0e3804280bf016c04b4031922e00240858031010e2fdc1cd892d00be24842a4834307f235a41a68a970682032449486bb13e21dac02c8c49155603ec14b8377043e0c4206bc2b906f603d2043c92d1242152454883b103c500c6018808700bf0ae4496891d0a920d0c48c8361035a24a435d865f08b61cdc02f85c2810f05c4458892d069a35a41b081510336003a018cbf704160ae44968087123a0074018408782c608740f786a503b627c425b876b15f1002600a800901b5020625881231ab901ce0398081028a05da004c91719ee021c00480d701721e8c0b8817f12520b143d1808702e203c41228919092e056c77f81d7026302bc00740d782fe05bc0b880d7001e245c67b81710f46126416281cd05fa2462085c015123d021e043801501b7000448d408799ee021c3528015018d021e18f80870216036c49683270f0600543d7834d123e152436289f1153a09cc35886bb04f223d448b89290cda04c448e80930c120b8409dc0990b1a08f45f340999186272404c8bf305d6087c18641318cda0fc40b189cf0852016c23482390221042e06d81db03dd021e48b8919010e1634476401f802a082c169801f03e5021e48c892d0f5e005448f8549122e1e8c262878302e22d8406382c5017a3034341864b0cda247414e868d1252235c04340db802a036c0f7815503de33dc2118adb02fe042c00a81710275042e06088b1001d036e35280c7923e2ce4496406582960a140ee81cf13e6019205cc171086d029606d801f888e0a4200ac02b042a005400f4075895e17fa00ac01500ea031c08583f3017215bc27f8133048e06ac0b8817f026203c40b9816f0cc60292098c17f017213fc213832d001e06e411680b70261042e05c8015035613fc2b781710f46124456485ff050e0bec62f80f10b4614dc270810b02a505a648b8563123104c620f82a30261046625781e681eb08c40be40ed872e0d842d640b9842a02e2018c0311251010617c849101da043c68780410185039605380e5148503b600785691ada098c52140b9805603d400fc015003e1802018c45b0cbe061200fc2b90062007c101891d08b6197c15c817102fe03540c280b701da381c00782bd039a2f5446280b902da099c08c821914da03c208cc171193e17f4214403182d20724022803101e1007e15c8243023224a416c801e823301140e48169023200c62498a6d039a00c40fe88c517c106160bf8171047503d6015801500ea031c07a88f5122e031c0bf8184818f07240e08189018e10a207ac56f1212186407a8120830b0fcc49086b506c6248c48d4075830a245c03a80b702e205fc06a800f12421e8c56482fd058a24620c2c01502b605fc0b880a3030a24a40b48245922e247403a865f08b624843d1821884871f0400a42419c0e15a42dc800f0a2605241c18536847f051c477423d85ea170a11dc173043202ea00cc4930296006429b4233829605da001ccdb0005007e1278002800b001400f4167800a059a117c605000508ae31b800282230444001401b8036000a113c669000504de09b8002844715cc001421b908e000a08cc1190005086630b8002842f2bbc0014215908a000a109cd3f0005027e04f8002842335d4001420d93ee000a105c2170005082658b8002840f310400142058dca000a101ca71000507de130800283e7187c00140ff81fe000a0f7cb67000507b65a4800283d7001436441e992da000a0f3cbd30005) (ReplayFast.packedGroup 6 0x2f1a01dc49f0033003449482e1003100a6003878b000a127c006892d1252245c48e88f5018e1ebc2a4805d031e1824352819f05c200643628d2304e61ac413c80930275007e00387a707ea119c00f84a10ad210a404c81370082003a010c08f041e028a00fc467000e1e9c24883f501ca290c00780a918b601040878d0f013214cc061400586320c7c002801f000e003448e88f50076069a00fc005034e00140068007123e24742578028803705e405f4005800a247a00cc20b1252067c00f4005800e1e2c006839b005624b448b891d0f5e195c00c86ff08b62e1c39688d719a61cfc1ba83730d521aec4438089063e07fc00288f480330c7c003892905c2067c47a8019154a0d34228808304161d5c144821700990066003892905c2067c006804b06862464010803f01ca0064233808f016e06a400d82170346060421e80730466026c3ad403f833e24a429c84a10ad22c6421486a50116085c0ca8051014100660068a4301ca2314054801903ba060423e8c7f05521d6a00cc0070f1600fc00c817506aa10a419781b10116033460440219252067c025834312320084233808f016e0bec0d1814b1bf100860158929033e012c1a1891919ee1244010405181aa02dc33189e5118a051c19c4021833e24a41d483ad00a212842b48429032a022c10b84db004208fc3314051801a290c072801902ea02a4214814709b6003a025c00705c20034041813f04160a44053828900c6259c02a824a801b0c7c0068091005623d4032800d0096014416581b700b607d42c485c70a96247a02dc00d00960144032805b123d019647a831900ca00340258051008a245c6448209018a29b463c80a480cb00340258051036e2484248811d04220abc2758adc80a30b2c021404b86320434262831900a2019401580070dfe003447a891f122e05ac3418035123201ac025812d01e214e424e80c108522314045810101460ec405b8663095212c40a3877101a2227419a406b806a003409281e700be1abc04c4065925207140064051801a0144679802a80a30824645811c801b24b418f800c8063001c2ab87af170e22d458c818d0d521ae40678743119d0036018806500a2003448f8069872e0d1447a89190e860d840f2892080cb0144018800d006a0d3448f831900c9014601881c1001a01a42b6805080d313ec0f481650ef612540cd80e680a310a4035811680630c8418f892d001a00c4028891f11ea15441918a971241017648f88f500b7059c48b4051806a0034018831911ea001c02281b7154a248448b845101f626a420d4031925a0c6400684c5006200ac47a891f02d6245a018c00d006201441a68007055e00d4108811d001a082c02f810502b20e0c153857519860ea403f872308250146006834d0062122410884eb023a011400682d30416017c0df81590eea2e6c15380b5022500c6006834d0279005e29c80ea801b0c84015892d0632001c0188017123e00341fc891700a224a432986bb1ad201a43d78c230dfe06cc610873706e60dd415f888a80a305ec06680ad0852012c0aa40179ac202940e88466801b001c01a81e10736003418c805105a6082c494891718461bfc329835506e60db41ba8919127e1a9406080171222003a018c31f063200c40aa892b0062017449682d3000e15243c2820b006a245c47a891905d22ddc3da89f10d4a0a2404b810312ce0ec40698a91142612a4207840b1242034424184e309ba03bc2c48311061e10d4110836a806324ac18c80ab00ba00c449680af016e00d400788c5028e07ec0038db5191e050419c833513ca0d541b084770f5e2802018c04b006a127c043892d000e15240258035122e23d4018805b022202e404b8929034a06043528653149628b42e585c7052627c447d8d1f16da1dac068818d0a0100c601a8429011600c205cc05b012e1a9422686271a3d012e56d804b016e04c2025c00702962b6c21380350172057400782cd0096092c11a8ad706f102e60a58427006a023c0d482fb02820b7c6168ad7067102ae18c8109000e00d4169820b145633ec11a824b185a012c66f800e80bb017448f405f841600d4055805e8133022c214405d8632001c0e88035002a02643ba877901f201742338211014a11c4482869d0b62075202ec015005602643ba803501aa03e43bc81d101720744233800f1ad202940648147191e017204cc1d1013202ec4b884670422029467b89050726045a05dc02b013200540e880b903a2119c05284a10ad210a408b86990a7635a2052c1d1008a029205cccf708ce084204cc92d11ea005400381d1008a0e6c015891708ce084467b892105c624a435d86530686292c04c87c90a7202960d084c1015e381a04cc0070ca61e143b587670ed22aac4bd8a4906ed00560e88035041607b408284290ad2119c0d040078026001a004c0270425001e003831b002a015c18c80078056002400380a50132009c1358203068e246a052c0150012001c123893b013300240038091902e084a042c81704d501ee40b81f680d70d34065401f81060292003c01f125a001c03580778696246a035c00901ae315415c834d01da074a00fc007125a0d340bf80150696246c48f85570012019458c86a5003d019648b831f001a23d40428928806715fc40c816101b2003a00ec4b909aa10a2006c81b08e6))) (q (q (ReplayFast.packedGroup 6 0x1e0048007088e0f7c1458425009900560048007000a108c21383df087a014c1064013800a001c1058047005e22dc12540118006002406d400b923e00260088005001603840068347001215bc0f34011800a002c0708d2d0019002e0058007000a00242b7881309fe130c09082471252089c01384bd18f603c405481ab0266003c674800d016e08a418d8441163e096c13282bd1daa0252005c00d000a00244968019067e0d2c48c8d611ade2062004c02b001600341a38005000e005c005800d037a00240cb801f123900260058011000a005c494800902360c6c0cf813f02ae0084054809901c6159c4748cf70029002e003800501c2003400586530026005c25780a51586111200bc0091259004e00481191259002e0048929125a001403a84af020e0052004c00500161f0400c800d000e0014004872b032e0cfc1a589190046004c2c3815f044a023416a8063094211ec5784013800a124427788e9025616e4250801b085100260028009001703840018076801300341a4800d069600144948083033e04fc1058021014e085c051800f00761df42dc8149025e131a002c00d005a0034005834900260014004892c8027002c0068347002624b4006800b000a12bc00a892911ea0af401281c306760e8c48c8355102204b200ac2d901e5004e0068349001700140058015125a009c027400b801600544968205002e00a448e820b002500a600681bd003f2a4c29c81e6802701140094017801a23d40128205000a24a416c80f3193e082c09f80ff0252050a00ac00d0696002a009c035012d002e47a800d00560464496800b18ea00340128d61000a077a005c8f500060034009801702321cac4138005002a2474005891700c231d2005c007001a070c65c85890ca61cac002833f0d0e246449082af001615d200bc9290026020c002819f041604fc09e81350042029c09084670481002e2bf80cb051e0b02002c005001600461a3800c800b002c47a800d033200141158d2c8017000c02b8003000e00f400289290ca61bfc005849f0ca20032005c00300ae001c0018119125a1ebc0028929001635845c3800d1d2a02c448b821b08ce037a005c0070006046449687af000a24a437f867d1242003474a80b3122e08bc01a8016800b000c02b8005125a0034033872b033e002c1a381388017046411789e8800b000c01e80050f82002c00880198d8e0032008c0070e56067c111891d0cae0fd4041813f01fe082c47880210762029c051800f0bd218ac4908eb51d1a0bba002c003007a1f043d58487000a004200bc003007a1eac3d3849103ae007a008c0070e56067c041814f027e082c478813d0152085c3aa847d00fa10f2006c0031235002e0018037007900166b58003864200ac18f8003000a024449640058632001c005800d000600143c2839707ea247447a8917002201a448f844b12420fa407d864d072200a432a4011800e245c47a800d123a000c002839703c201b41a182e9032201241f28201123e018c00880170c11002e0038929000600141cb8785001a247447a86570632245c005801912420fa407d864d072232a4014c355088500661cb85a7055e14c46b4400b8006002c0144005863e001418c8007001a1e1448e88f5122e0fa432683910fba1062005c00705b6020c40d819f027e053c1058755013e0ec42288479081200e4125831912ce0ab411a828b001601c2002c0031242001400c8091007e24b200cc00300322484002831f000e000c03d892d0f5e00341fa88f5170e22d401883550b12247c27484911bea137c6b889b9066a05a200cc921000a02144968019007f001c35d87af03662e1c45a8b19056e0afc0c6851910762fa200cc085125a1ebc00386ff001a247432b839b170e22d41aa818d0632245c1b68373123224fc3528040800b24a4123892d000a0d341708247125a206c1a1891900f206d2002c0071252091c0cf800d07ea020c09f80ff13ae0ec437b8005063e24b43d788f51722162415a891f06462732002c81b029e11e40cf831f03220dfc00c400380560c64002803f0596000c006891d00860c7c00389170ca623d467881b70a721a1c3e689210d4a0abc1984041963a0b4c10582911222037201fc92d063e001c001800d123a116c48b8653000a23d4552868712420abc0208007000a0abc001872b04160b4c01f804b03b6032c2bc404b800e0a44144806311e60f941e94041800e23d4006891d08b6194c35d87011ad21cdc52588fb06c21bdc37c84130b1232e42e181af0a9a272201fc007000a0abc001800d123a116c329872b07ea00fc35281db0e6e125c1c186f70826137427383ab07ca14544dc85690c4500fe00382d304160abc14882890752018c03788f308260e0c1be82570851000e4948003000a0b2c0c5403b840e048404b40038006061c0018005125a049c494400380760c640068005123e24a417182db0106067c105814f03da1d54051847d06a2000c04e4029833e00660258018800b00ac00280290082001c3c586ff046e194c006891d08b6334c39f8059000e1a94006891d08b6194c3e0885d00861f4c29c849d0d5e345c2e5803f08521654040868b0766272415b81ea8083069c014c02b063e0c64014403f88ba242a014c0050052001c3c586ff046e24b448b88f50f5e30846248a2d031e) (ReplayFast.packedGroup 2 0x35bc48c80330afe00740ce817901b9001e0048003000e003c4944007801a1b1c004800d0002001c001800510a634bc0a381791ade036400e8174800f00240018929001e000c433800706360012007c0db048d001e00489290106067c10588f1027e0044009800f19c2053c3ab8809002a001c02f81150851)) (q (ReplayFast.packedGroup 1 0xd1c006800700020014001802704d50026001800d0002001c00284ca80030024000400581d2002a001c00900060014496800d0002219c696820b185e) (ReplayFast.packedGroup 0 0x15800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h30 h44 h58 h64 h84 h90 h92 h122 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3293,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z856 65),(R (R Z1839 u44 44) u164 164),(R Z2537 u97 97)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3506,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1106,(R Z2061 u103 103),Z2690⟩,⟨⟨Z512,(R (R Z3962 u26 26) u90 90),Z512,Z512⟩,Z1341,Z2263,Z2813⟩,⟨(R u7 Z713 7),Z1585,Z2376,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3313,(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z370 71),Z3637,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2122,(R u101 Z2745 101)⟩,⟨⟨Z551,(R (R Z4026 u26 26) u90 90),Z551,Z551⟩,(R u92 (R u84 Z1438 84) 92),(R u37 Z2287 37),Z2850⟩,⟨(R u71 Z749 71),(R u30 Z1620 30),(R Z2408 u39 39),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3353,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u92 (R u84 Z1005 84) 92),(R u101 Z1935 101),Z2642⟩,⟨⟨(R u65 Z431 65),Z3696,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1202,(R Z2168 u122 122),Z2771⟩,⟨⟨(R Z625 u5 5),Z4057,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u30 Z1508 30),Z2335,(R (R Z2885 u64 64) u184 184)⟩,⟨Z776,Z1732,Z2450,Z3158⟩⟩,⟨⟨⟨Z285,Z3425,Z285,Z285⟩,Z1062,Z2031,Z2674⟩,⟨⟨Z479,Z3820,Z479,Z479⟩,(R u84 Z1226 84),Z2219,Z2795⟩,⟨⟨(R u30 Z664 30),Z4145,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1559,Z2356,(R u57 Z2920 57)⟩,⟨Z800,(R Z1761 u97 97),Z2484,(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3298,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R (R Z1844 u44 44) u164 164),Z2557⟩,⟨⟨(R u7 Z340 7),Z3550,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1124 u94 94),(R u57 Z2074 57),Z2694⟩,⟨⟨Z523,Z4001,Z523,Z523⟩,Z1358,Z2269,Z2824⟩,⟨(R u7 Z722 7),Z1590,Z2382,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z944 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2606⟩,⟨⟨(R u1 Z392 1),Z3645,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2755⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z4030 u26 26) u90 90),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R Z1473 u157 157),(R Z2299 u173 173),(R Z2858 u103 103)⟩,⟨Z761,(R u92 Z1639 92),Z2415,Z3050⟩⟩,⟨⟨⟨Z182,Z3384,Z182,Z182⟩,(R u92 (R u84 Z1016 84) 92),(R u101 Z1939 101),Z2646⟩,⟨⟨Z444,Z3742,Z444,Z444⟩,Z1210,Z2188,Z2778⟩,⟨⟨Z632,Z4067,Z632,Z632⟩,(R u30 Z1515 30),Z2341,Z2890⟩,⟨Z780,Z1749,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z290,Z3445,Z290,Z290⟩,(R Z1072 u69 69),Z2049,Z2678⟩,⟨⟨(R Z489 u90 90),Z3825,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u57 Z1248 57),Z2250,Z2799⟩,⟨⟨Z679,Z4154,Z679,Z679⟩,Z1564,Z2362,(R u57 Z2924 57)⟩,⟨Z811,Z1773,Z2488,Z3244⟩⟩⟩,⟨⟨⟨⟨Z35,Z3302,Z35,Z35⟩,(R u84 Z894 84),Z1865,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z344 7),Z3601,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1128 u94 94),(R u121 Z2093 121),(R u37 Z2712 37)⟩,⟨⟨Z538,Z4012,Z538,Z538⟩,(R (R Z1365 u28 28) u155 155),Z2273,Z2833⟩,⟨(R u71 Z733 71),Z1595,Z2388,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3322,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z950 84),(R u37 Z1908 37),(R Z2618 u179 179)⟩,⟨⟨(R u1 Z402 1),Z3663,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1177,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2762⟩,⟨⟨(R u92 Z586 92),Z4034,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1490,(R u101 Z2313 101),Z2866⟩,⟨Z768,Z1712,Z2427,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3390,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1044 u5 5),Z2011,Z2650⟩,⟨⟨Z455,Z3750,Z455,Z455⟩,Z1217,(R (R Z2195 u44 44) u171 171),Z2784⟩,⟨⟨Z644,Z4077,Z644,Z644⟩,(R u30 (R Z1523 u26 26) 30),Z2345,Z2903⟩,⟨Z788,Z1753,Z2465,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3488,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u30 Z1087 30),Z2053,(R u84 Z2682 84)⟩,⟨⟨Z494,Z3939,Z494,Z494⟩,(R u57 Z1254 57),Z2254,Z2803⟩,⟨⟨Z687,Z4165,Z687,Z687⟩,Z1569,Z2368,(R u57 Z2928 57)⟩,⟨(R u1 Z821 1),Z1799,(R u57 Z2499 57),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3307,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z906 84),Z1869,Z2579⟩,⟨⟨(R u71 Z363 71),Z3613,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1139 7),(R u121 Z2106 121),(R u101 Z2729 101)⟩,⟨⟨(R Z545 u67 67),(R (R Z4018 u26 26) u90 90),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u92 (R u84 Z1425 84) 92),(R u37 Z2278 37),Z2839⟩,⟨(R u71 Z742 71),Z1604,Z2398,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z141,Z3327,Z141,Z141⟩,(R u84 Z999 84),(R Z1931 u166 166),Z2633⟩,⟨⟨(R u65 Z421 65),Z3670,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1191,Z2158,Z2767⟩,⟨⟨Z599,Z4042,Z599,Z599⟩,(R (R Z1498 u94 94) u125 125),Z2329,(R (R Z2881 u64 64) u184 184)⟩,⟨Z772,Z1726,(R Z2434 u103 103),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z267,Z3417,Z267,Z267⟩,Z1054,Z2026,Z2658⟩,⟨⟨Z467,Z3756,Z467,Z467⟩,Z1222,Z2211,Z2791⟩,⟨⟨Z652,Z4137,Z652,Z652⟩,Z1555,Z2349,Z2909⟩,⟨Z796,Z1757,Z2471,Z3225⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3496,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u30 Z1096 30),Z2057,(R u84 Z2686 84)⟩,⟨⟨Z500,Z3944,Z500,Z500⟩,(R u121 Z1277 121),Z2258,Z2807⟩,⟨(R Z703 u94 94),Z1581,Z2372,(R u121 Z2938 121)⟩,⟨(R u1 Z830 1),Z1818,(R u121 Z2523 121),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3294,(R u1 Z6 1),(R u1 Z6 1)⟩,Z859,(R (R Z1840 u44 44) u164 164),Z2541⟩,⟨⟨Z334,Z3524,Z334,Z334⟩,Z1109,Z2064,(R u84 Z2691 84)⟩,⟨⟨(R Z515 u3 3),Z3973,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1352,Z2264,Z2815⟩,⟨(R u7 Z714 7),Z1586,Z2377,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3314,(R u65 Z62 65),(R u65 Z62 65)⟩,Z935,(R u101 Z1891 101),(R Z2592 u122 122)⟩,⟨⟨Z386,Z3641,Z386,Z386⟩,(R u71 Z1165 71),Z2124,(R Z2748 u125 125)⟩,⟨⟨Z557,(R (R Z4027 u26 26) u90 90),Z557,Z557⟩,(R u92 (R u84 Z1440 84) 92),(R u37 Z2290 37),(R Z2855 u103 103)⟩,⟨(R u71 Z751 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2409,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z178,Z3359,Z178,Z178⟩,(R u92 (R u84 Z1010 84) 92),(R u101 Z1936 101),Z2643⟩,⟨⟨Z436,Z3701,Z436,Z436⟩,(R Z1203 u20 20),(R Z2169 u122 122),Z2772⟩,⟨⟨Z628,Z4059,Z628,Z628⟩,(R u30 Z1509 30),Z2336,Z2887⟩,⟨Z777,(R Z1734 u33 33),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u30 Z3167 30)⟩⟩,⟨⟨⟨Z287,Z3427,Z287,Z287⟩,Z1064,(R Z2033 u39 39),Z2675⟩,⟨⟨Z481,Z3821,Z481,Z481⟩,(R u84 Z1227 84),Z2220,Z2796⟩,⟨⟨(R u30 Z668 30),Z4146,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1560,Z2358,(R u57 Z2921 57)⟩,⟨Z802,(R Z1762 u97 97),Z2485,(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3299,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z885 u20 20) u26 26),Z1848,Z2560⟩,⟨⟨(R u7 Z341 7),Z3551,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1125,(R u57 Z2076 57),Z2700⟩,⟨⟨Z526,Z4002,Z526,Z526⟩,(R (R Z1362 u28 28) u155 155),Z2270,(R Z2829 u39 39)⟩,⟨(R u7 Z723 7),Z1591,Z2383,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z945 84),Z1905,Z2613⟩,⟨⟨(R u1 Z395 1),Z3649,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1172 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2757⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z4031 u26 26) u90 90),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1484,(R u101 Z2304 101),Z2859⟩,⟨Z762,Z1642,Z2418,Z3052⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3385,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1019 84),(R u101 Z1940 101),Z2647⟩,⟨⟨Z447,Z3743,Z447,Z447⟩,Z1212,(R (R Z2191 u44 44) u171 171),Z2780⟩,⟨⟨Z635,Z4070,Z635,Z635⟩,(R u30 Z1516 30),Z2342,Z2894⟩,⟨Z782,Z1750,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3198⟩⟩,⟨⟨⟨Z291,Z3446,Z291,Z291⟩,(R Z1075 u69 69),Z2050,Z2679⟩,⟨⟨(R Z490 u90 90),Z3854,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 Z1250 57),Z2251,Z2800⟩,⟨⟨Z680,Z4156,Z680,Z680⟩,Z1565,Z2365,(R u57 Z2925 57)⟩,⟨(R u1 Z814 1),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2490 57),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3304,(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,Z1866,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z360 u136 136),Z3602,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1129,(R u121 Z2096 121),(R u37 Z2714 37)⟩,⟨⟨(R Z540 u67 67),Z4013,(R Z540 u67 67),(R Z540 u67 67)⟩,(R (R Z1366 u28 28) u155 155),Z2274,Z2834⟩,⟨(R u71 Z736 71),Z1597,Z2389,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3323,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z952 84),(R u37 Z1910 37),Z2621⟩,⟨⟨(R Z410 u137 137),Z3665,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1182,Z2145,Z2764⟩,⟨⟨(R u92 Z591 92),Z4035,(R u92 Z591 92),(R u92 Z591 92)⟩,(R (R Z1495 u94 94) u125 125),(R u101 Z2317 101),Z2869⟩,⟨Z769,Z1723,(R Z2430 u103 103),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3412,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1046 u5 5),Z2022,Z2652⟩,⟨⟨Z458,Z3752,Z458,Z458⟩,(R u84 Z1219 84),Z2197,Z2786⟩,⟨⟨(R Z646 u69 69),Z4108,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u30 (R Z1525 u26 26) 30),Z2346,Z2906⟩,⟨Z791,Z1754,Z2467,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3491,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u30 Z1091 30),Z2054,(R u84 Z2683 84)⟩,⟨⟨Z496,Z3941,Z496,Z496⟩,(R Z1256 u26 26),Z2255,Z2804⟩,⟨(R Z699 u94 94),Z1571,Z2369,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u1 Z823 1),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2506 57),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3310,(R u1 Z42 1),(R u1 Z42 1)⟩,Z909,Z1870,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z364 71),Z3632,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1146 7),(R u121 Z2109 121),(R u101 Z2732 101)⟩,⟨⟨Z546,(R (R Z4019 u26 26) u90 90),Z546,Z546⟩,(R u92 (R u84 Z1428 84) 92),(R u37 Z2281 37),Z2841⟩,⟨(R u71 Z745 71),Z1606,Z2401,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z156,Z3328,Z156,Z156⟩,(R u92 (R u84 Z1001 84) 92),(R u101 Z1932 101),Z2636⟩,⟨⟨(R u65 Z422 65),Z3689,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1196,(R Z2164 u122 122),Z2768⟩,⟨⟨(R Z620 u5 5),Z4046,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1502 30),Z2330,(R Z2882 u184 184)⟩,⟨Z773,Z1727,Z2435,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3420,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1056,Z2028,Z2659⟩,⟨⟨Z470,Z3757,Z470,Z470⟩,Z1223,Z2214,Z2792⟩,⟨⟨Z653,Z4138,Z653,Z653⟩,Z1556,Z2351,Z2910⟩,⟨Z797,Z1758,Z2480,Z3226⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3500,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1099 u150 150),(R Z2058 u103 103),Z2687⟩,⟨⟨Z503,Z3951,Z503,Z503⟩,(R u121 Z1279 121),Z2260,Z2808⟩,⟨(R Z704 u94 94),Z1582,Z2373,(R u121 Z2942 121)⟩,⟨(R u65 Z843 65),Z1819,(R u121 Z2525 121),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3295,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,(R (R Z1842 u44 44) u164 164),Z2547⟩,⟨⟨(R u7 Z335 7),Z3525,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1112,(R u57 Z2067 57),(R u84 Z2692 84)⟩,⟨⟨(R Z519 u3 3),Z3978,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1353,Z2266,Z2817⟩,⟨(R u7 Z716 7),Z1588,Z2379,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3315,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1892 101),(R Z2593 u122 122)⟩,⟨⟨Z387,Z3642,Z387,Z387⟩,(R u71 Z1167 71),Z2126,Z2753⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z4028 u26 26) u90 90),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u92 (R Z1443 u90 90) 92),(R u37 Z2291 37),(R Z2856 u103 103)⟩,⟨Z758,(R u92 Z1637 92),Z2411,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3372,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u92 (R u84 Z1011 84) 92),(R u101 Z1937 101),Z2644⟩,⟨⟨Z440,Z3703,Z440,Z440⟩,(R Z1205 u20 20),Z2170,Z2773⟩,⟨⟨Z629,Z4061,Z629,Z629⟩,(R u30 Z1510 30),Z2339,Z2888⟩,⟨Z778,(R Z1735 u33 33),(R (R Z2457 u44 44) u176 176),(R u30 Z3168 30)⟩⟩,⟨⟨⟨Z288,Z3430,Z288,Z288⟩,Z1067,(R Z2034 u39 39),Z2676⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,Z1228,Z2221,Z2797⟩,⟨⟨(R u30 Z671 30),Z4149,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1562,Z2359,(R u57 Z2922 57)⟩,⟨Z804,(R Z1763 u97 97),Z2486,(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3300,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z887 u20 20),Z1852,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z342 7),Z3560,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1126 u94 94),(R u57 Z2080 57),(R u37 Z2703 37)⟩,⟨⟨Z532,Z4005,Z532,Z532⟩,(R (R Z1363 u28 28) u155 155),Z2271,(R Z2830 u39 39)⟩,⟨(R u7 Z725 7),Z1592,Z2385,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z947 84),(R u37 Z1906 37),(R Z2615 u179 179)⟩,⟨⟨(R u1 Z396 1),Z3651,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1174 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2758⟩,⟨⟨Z573,(R (R Z4032 u26 26) u90 90),Z573,Z573⟩,Z1485,(R u101 Z2307 101),Z2862⟩,⟨Z764,(R u92 Z1651 92),Z2420,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3386,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1023,(R u101 Z1941 101),Z2648⟩,⟨⟨Z451,Z3745,Z451,Z451⟩,(R u84 Z1213 84),(R (R Z2193 u44 44) u171 171),Z2781⟩,⟨⟨Z637,Z4071,Z637,Z637⟩,(R u30 Z1520 30),Z2343,Z2899⟩,⟨Z785,Z1751,Z2463,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z292,Z3449,Z292,Z292⟩,Z1076,Z2051,(R u84 Z2680 84)⟩,⟨⟨(R Z492 u90 90),Z3866,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 Z1251 57),Z2252,Z2801⟩,⟨⟨Z682,Z4158,Z682,Z682⟩,Z1566,Z2366,(R u57 Z2926 57)⟩,⟨(R u1 Z817 1),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2493 57),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3305,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z902 84),Z1867,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z361 71),Z3604,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1135 7),(R u121 Z2100 121),(R u37 Z2716 37)⟩,⟨⟨(R Z541 u67 67),Z4015,(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1367 u155 155),Z2275,Z2836⟩,⟨(R u71 Z739 71),Z1598,Z2392,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3324,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z969 u67 67),(R u37 Z1913 37),Z2626⟩,⟨⟨(R u65 Z415 65),Z3666,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1184,Z2148,Z2765⟩,⟨⟨(R u92 Z592 92),Z4038,(R u92 Z592 92),(R u92 Z592 92)⟩,(R (R Z1496 u94 94) u125 125),(R u101 Z2320 101),Z2875⟩,⟨Z770,Z1724,(R Z2432 u103 103),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3413,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1051,Z2023,Z2653⟩,⟨⟨(R Z461 u26 26),Z3753,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u84 Z1220 84),Z2203,Z2788⟩,⟨⟨(R Z647 u69 69),Z4110,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1553,Z2347,Z2907⟩,⟨Z794,Z1755,Z2469,(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3493,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u30 Z1093 30),Z2055,Z2684⟩,⟨⟨Z497,(R (R Z3942 u26 26) u90 90),Z497,Z497⟩,(R u121 Z1274 121),Z2256,Z2805⟩,⟨(R Z701 u94 94),Z1572,Z2370,(R u121 Z2936 121)⟩,⟨(R u1 Z825 1),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2516 121),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3311,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R u37 Z1875 37),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z367 71),Z3633,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),(R Z2112 u97 97),(R u101 Z2736 101)⟩,⟨⟨Z547,(R (R Z4022 u26 26) u90 90),Z547,Z547⟩,(R u92 (R u84 Z1429 84) 92),(R u37 Z2284 37),Z2843⟩,⟨(R u71 Z746 71),(R u30 Z1608 30),(R Z2404 u39 39),(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z159,Z3351,Z159,Z159⟩,(R u84 Z1003 84),(R u101 Z1933 101),Z2639⟩,⟨⟨(R u65 Z424 65),Z3690,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1197,(R Z2166 u122 122),Z2769⟩,⟨⟨(R Z621 u5 5),Z4048,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1503 30),Z2332,(R (R Z2883 u64 64) u184 184)⟩,⟨Z774,Z1728,Z2439,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3422,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1058,Z2029,Z2661⟩,⟨⟨Z473,Z3810,Z473,Z473⟩,Z1224,Z2217,Z2793⟩,⟨⟨(R u30 Z655 30),Z4141,(R u30 Z655 30),(R u30 Z655 30)⟩,Z1557,Z2353,Z2911⟩,⟨Z798,(R Z1759 u97 97),Z2482,Z3231⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3501,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1103,(R Z2059 u103 103),(R u84 Z2688 84)⟩,⟨⟨Z505,Z3957,Z505,Z505⟩,(R u121 Z1280 121),Z2261,Z2810⟩,⟨Z705,Z1583,Z2374,(R u121 Z2943 121)⟩,⟨(R u65 Z845 65),Z1822,(R u121 Z2529 121),Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3296,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z871,(R (R Z1843 u44 44) u164 164),Z2551⟩,⟨⟨(R u7 Z339 7),Z3545,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1123 u94 94),(R u57 Z2070 57),(R u84 Z2693 84)⟩,⟨⟨Z520,(R (R Z3999 u26 26) u90 90),Z520,Z520⟩,Z1355,Z2267,Z2821⟩,⟨(R u7 Z720 7),Z1589,Z2380,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3316,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1901 101),Z2594⟩,⟨⟨(R u1 Z389 1),Z3644,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),Z2135,Z2754⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z4029 u26 26) u90 90),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1447,(R u37 Z2294 37),(R Z2857 u103 103)⟩,⟨Z759,(R u92 Z1638 92),Z2414,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3382,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u92 (R u84 Z1014 84) 92),(R u101 Z1938 101),Z2645⟩,⟨⟨Z441,Z3706,Z441,Z441⟩,(R u84 Z1209 84),Z2185,Z2777⟩,⟨⟨Z631,Z4063,Z631,Z631⟩,(R u30 Z1514 30),Z2340,Z2889⟩,⟨Z779,(R Z1737 u33 33),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u30 Z3178 30)⟩⟩,⟨⟨⟨Z289,Z3443,Z289,Z289⟩,(R Z1070 u69 69),(R Z2035 u39 39),(R u84 Z2677 84)⟩,⟨⟨(R Z487 u90 90),Z3824,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1235,Z2222,Z2798⟩,⟨⟨(R Z674 u142 142),Z4153,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1563,Z2361,(R u57 Z2923 57)⟩,⟨Z809,Z1765,Z2487,(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3301,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u84 Z891 84),Z1859,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z343 7),Z3599,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1127 u94 94),(R Z2086 u33 33),(R u37 Z2708 37)⟩,⟨⟨Z535,Z4011,Z535,Z535⟩,(R (R Z1364 u28 28) u155 155),Z2272,(R Z2832 u39 39)⟩,⟨(R Z728 u143 143),Z1594,Z2386,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z948 84),(R u37 Z1907 37),(R Z2616 u179 179)⟩,⟨⟨(R u1 Z401 1),Z3661,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1175 71),(R (R Z2142 u58 58) u170 170),Z2760⟩,⟨⟨(R u92 Z582 92),(R (R Z4033 u26 26) u90 90),(R u92 Z582 92),(R u92 Z582 92)⟩,Z1487,(R u101 Z2311 101),Z2863⟩,⟨Z765,(R Z1656 u94 94),Z2424,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z185,Z3388,Z185,Z185⟩,Z1041,Z1957,Z2649⟩,⟨⟨Z453,Z3746,Z453,Z453⟩,(R u84 Z1215 84),(R (R Z2194 u44 44) u171 171),Z2783⟩,⟨⟨Z641,Z4076,Z641,Z641⟩,(R u30 (R Z1521 u26 26) 30),Z2344,Z2902⟩,⟨Z787,Z1752,Z2464,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩⟩,⟨⟨⟨Z293,Z3469,Z293,Z293⟩,(R u30 Z1081 30),Z2052,Z2681⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,(R u57 Z1253 57),Z2253,Z2802⟩,⟨⟨Z683,Z4163,Z683,Z683⟩,Z1568,Z2367,(R u57 Z2927 57)⟩,⟨(R u1 Z819 1),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2497 57),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3306,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z903 84),Z1868,Z2573⟩,⟨⟨(R u71 Z362 71),Z3610,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1137 7),(R u121 Z2102 121),(R Z2722 u181 181)⟩,⟨⟨(R Z544 u67 67),(R (R Z4017 u26 26) u90 90),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1393,Z2276,Z2837⟩,⟨(R u71 Z740 71),Z1600,Z2394,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z87,Z3325,Z87,Z87⟩,(R u92 (R u84 Z998 84) 92),(R u37 Z1915 37),Z2632⟩,⟨⟨(R u65 Z418 65),Z3668,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1186,Z2154,Z2766⟩,⟨⟨Z594,Z4041,Z594,Z594⟩,(R (R Z1497 u94 94) u125 125),(R Z2325 u125 125),(R (R Z2880 u64 64) u184 184)⟩,⟨Z771,Z1725,(R Z2433 u103 103),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z247,Z3415,Z247,Z247⟩,Z1053,Z2025,Z2655⟩,⟨⟨(R Z465 u26 26),Z3754,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u84 Z1221 84),Z2209,Z2790⟩,⟨⟨(R Z651 u69 69),Z4112,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1554,Z2348,Z2908⟩,⟨Z795,Z1756,Z2470,Z3211⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3495,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u30 Z1094 30),Z2056,Z2685⟩,⟨⟨Z499,Z3943,Z499,Z499⟩,(R u121 Z1276 121),Z2257,Z2806⟩,⟨(R Z702 u94 94),Z1577,Z2371,(R u121 Z2937 121)⟩,⟨(R u1 Z827 1),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2519 121),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3312,(R u1 Z44 1),(R u1 Z44 1)⟩,Z928,(R u37 Z1885 37),Z2590⟩,⟨⟨(R u71 Z368 71),Z3635,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1149 7),Z2117,(R u101 Z2742 101)⟩,⟨⟨Z548,(R (R Z4025 u26 26) u90 90),Z548,Z548⟩,(R u92 (R u84 Z1437 84) 92),(R u37 Z2285 37),Z2847⟩,⟨(R u71 Z748 71),(R u30 Z1609 30),(R Z2406 u39 39),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3352,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u92 (R u84 Z1004 84) 92),(R u101 Z1934 101),Z2641⟩,⟨⟨(R u65 Z430 65),Z3691,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1198,(R Z2167 u122 122),Z2770⟩,⟨⟨(R Z623 u5 5),Z4050,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1504 30),Z2333,(R (R Z2884 u64 64) u184 184)⟩,⟨Z775,Z1729,Z2444,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z284,Z3424,Z284,Z284⟩,Z1060,Z2030,Z2664⟩,⟨⟨Z477,Z3816,Z477,Z477⟩,(R u84 Z1225 84),Z2218,Z2794⟩,⟨⟨(R u30 Z662 30),Z4143,(R u30 Z662 30),(R u30 Z662 30)⟩,Z1558,Z2354,(R u57 Z2919 57)⟩,⟨Z799,(R Z1760 u97 97),Z2483,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3505,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1105,(R Z2060 u103 103),(R u84 Z2689 84)⟩,⟨⟨Z509,Z3958,Z509,Z509⟩,(R Z1282 u90 90),Z2262,Z2811⟩,⟨(R u7 Z710 7),Z1584,Z2375,(R u121 Z2944 121)⟩,⟨(R u65 Z849 65),Z1831,(R u121 Z2532 121),Z3292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
