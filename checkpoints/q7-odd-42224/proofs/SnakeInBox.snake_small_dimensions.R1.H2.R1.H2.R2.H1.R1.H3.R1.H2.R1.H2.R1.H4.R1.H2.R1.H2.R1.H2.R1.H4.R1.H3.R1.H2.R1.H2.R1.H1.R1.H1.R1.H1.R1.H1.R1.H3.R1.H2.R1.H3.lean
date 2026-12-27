import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2331741 : Store4 := (node (node (node (node (node (lf 57349) (lf 1008894837687255184) (lf 1044949476249731208) (lf 16712007864)) (node (lf 7379454313395251101828) (lf 8560118009301034123400) (lf 117112149942421) (lf 3326221)) (node (lf 46730922074117) (lf 3557187619) (lf 123709890928797) (lf 1695879)) (node (lf 102815008792731) (lf 1116994424494424216) (lf 1925227) (lf 12080144436))) (node (node (lf 872488965) (lf 24741763391493) (lf 5167947789) (lf 16846119099)) (node (lf 139271) (lf 129205167022243) (lf 66526426865737) (lf 3211559)) (node (lf 117108257235077) (lf 1482805) (lf 15101321375) (lf 13087473688)) (node (lf 103914654638235) (lf 139100906021045) (lf 68726792233005) (lf 123157516910646))) (node (node (lf 13221798021) (lf 12148121765) (lf 1827023) (lf 1153060609606910172)) (node (lf 5435957261) (lf 1433647) (lf 14832853203) (lf 3244363)) (node (lf 100615582834835) (lf 846777897163456660) (lf 1013431976714698912) (lf 10469629980)) (node (lf 12819112095) (lf 581699) (lf 7449976937) (lf 15033172035))) (node (node (lf 22541666230281) (lf 11745419427) (lf 5704933395) (lf 3162371)) (node (lf 12013707411) (lf 401455) (lf 53332555702301) (lf 3219847)) (node (lf 396334361072533512) (lf 828762948696850582) (lf 15973531814) (lf 123156577386536)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 2056403) (lf 16643981391)))) (node (node (node (lf 9518817198302440767492) (lf 2886000675) (lf 1695949) (lf 8389615723)) (node (lf 24740957888517) (lf 32438747504683) (lf 117112082825364) (lf 3260687)) (node (lf 46732801187861) (lf 3691405331) (lf 139103053717709) (lf 15033491552)) (node (lf 837756402579759250) (lf 67074169126938) (lf 7449960491) (lf 13893009460))) (node (node (lf 2483134469) (lf 99517145063587) (lf 15906513101) (lf 8389607532)) (node (lf 385055) (lf 24741897609229) (lf 53332287234073) (lf 3195179)) (node (lf 117110136348821) (lf 3557179412) (lf 53332690051153) (lf 116558433779736)) (node (lf 121508719763613) (lf 103915996946589) (lf 16980484301) (lf 13087752250))) (node (node (lf 581639) (lf 1368103) (lf 5436448841) (lf 1153060608667254972)) (node (lf 2951695242168969035784) (lf 495422350444281894) (lf 14698569883) (lf 3244381)) (node (lf 12282175639) (lf 64874877435942) (lf 1594332548849745954) (lf 136349911810076)) (node (lf 14966579355) (lf 1630403) (lf 60480388137008) (lf 16912449603))) (node (node (lf 79791760533807327459983364) (lf 1384489) (lf 1794259) (lf 3227907)) (node (lf 7748434236364146507923) (lf 401453) (lf 68725718556701) (lf 10470088732)) (node (lf 6789122479188201341064) (lf 101717107974297) (lf 7047028777) (lf 100067101294636)) (node (lf 6509830169) (lf 1646665) (lf 991351) (lf 123159530176596)))) (node (node (node (lf 1597573) (lf 11476967587) (lf 1794243) (lf 1007707)) (node (lf 86321394720901) (lf 10994736881380318601250) (lf 14899888326) (lf 3277079)) (node (lf 117108257235091) (lf 12550840499) (lf 8265136760400524181660) (lf 16912539772)) (node (lf 18143888236565) (lf 7010609527555859234970) (lf 16040943787) (lf 138550545711156))) (node (node (lf 2508919334607006007301) (lf 12148056227) (lf 15906611405) (lf 141304224768221)) (node (lf 1433745) (lf 486415151055323148) (lf 1794139) (lf 3326251)) (node (lf 7822230220957683957892) (lf 101716973740181) (lf 436900846807679008) (lf 92369446043676)) (node (lf 8117414155484147122316) (lf 851282596235411612) (lf 1135037413930401964) (lf 116560715481146))) (node (node (lf 1630343) (lf 10846892702916925472774) (lf 53331750363153) (lf 8188248174)) (node (lf 14026940553) (lf 11745452199) (lf 68725987057755) (lf 3318163)) (node (lf 1253401) (lf 101717107957927) (lf 15570862244) (lf 100066832859176)) (node (lf 1318945) (lf 11953832472922519257092) (lf 1007735) (lf 116561655005256))) (node (node (lf 110510650499205) (lf 216195324652584968) (lf 48933972369429) (lf 3293443)) (node (lf 46730922074131) (lf 401425) (lf 123709890978005) (lf 12080021511)) (node (lf 828750302635278472) (lf 136901614297241) (lf 1908905) (lf 109962706092076)) (node (lf 123705863954585) (lf 3837319124235667931144) (lf 8121139304) (lf 138553498501216)))) (node (node (node (lf 1597587) (lf 24741763391523) (lf 1679437) (lf 16980599019)) (node (lf 112710479093893) (lf 129204227498147) (lf 122059885166742) (lf 3244315)) (node (lf 86321931657349) (lf 12282388643) (lf 6510338079) (lf 98966247473176)) (node (lf 414348759850500108) (lf 9224218816401005428890) (lf 68726792478765) (lf 109963377180726))) (node (node (lf 11074117765) (lf 99517145063557) (lf 778319) (lf 141304224653533)) (node (lf 1695903) (lf 130303739076749) (lf 6107586587) (lf 3227975)) (node (lf 30238650343447) (lf 846777897163571364) (lf 141302345490641) (lf 102265050841116)) (node (lf 2080595991) (lf 105015844126878) (lf 909359) (lf 13422362691))) (node (node (lf 40133315338245) (lf 11342766243) (lf 941365585509941392) (lf 141304224751841)) (node (lf 1812127763) (lf 16040452263) (lf 68725718605853) (lf 3342691)) (node (lf 144128933447761928) (lf 105015642742935) (lf 15973810374) (lf 109962437656616)) (node (lf 6509830175) (lf 117111478853765) (lf 1007699) (lf 14227767375))) (node (node (lf 92919001391241) (lf 6789194545579406164104) (lf 414379549934632980) (lf 3178761)) (node (lf 15944596496389) (lf 97318457376912) (lf 121510733455517) (lf 12483354682)) (node (lf 32437539397651) (lf 136901614182553) (lf 16712016073) (lf 136350985551916)) (node (lf 123705863905425) (lf 1044949476249747652) (lf 141303956185273) (lf 123705863905425))))) (node (node (node (node (lf 155653) (lf 1335331) (lf 876621) (lf 140754200363192)) (node (lf 1155085) (lf 8560118009301034107016) (lf 121510330671253) (lf 3162383)) (node (lf 46732801155093) (lf 3557187603) (lf 139103322218701) (lf 14227767303)) (node (lf 102814874558611) (lf 1531963) (lf 7449976939) (lf 13087703092))) (node (node (lf 1409359877) (lf 29139809902597) (lf 7315628109) (lf 1135045110511911098)) (node (lf 253969) (lf 1053937981860438178) (lf 48933972287513) (lf 3227943)) (node (lf 117110136316053) (lf 29140480991253) (lf 1008928926708908190) (lf 109961363914776)) (node (lf 121506840682651) (lf 103916399599773) (lf 16980484331) (lf 136351656640566))) (node (node (lf 73735) (lf 11611185285) (lf 1958095) (lf 1153060609606910140)) (node (lf 2214731785) (lf 3154468903) (lf 14967070931) (lf 3260747)) (node (lf 10268893331) (lf 1499191) (lf 1153045214564941984) (lf 13892812828)) (node (lf 14966595743) (lf 680003) (lf 7449976913) (lf 15033983072))) (node (node (lf 40133852274697) (lf 12282290339) (lf 1745107) (lf 3187075)) (node (lf 14161191059) (lf 3288703017) (lf 68725987057693) (lf 10200743943)) (node (lf 101715094462613) (lf 855785096552431766) (lf 1908841) (lf 136350717116456)) (node (lf 6509830173) (lf 1630279) (lf 2056371) (lf 16644694136)))) (node (node (node (lf 1106053) (lf 6644129827) (lf 1679555) (lf 8389615707)) (node (lf 42334217805837) (lf 32438613270563) (lf 990909030104334484) (lf 3293455)) (node (lf 46732801122309) (lf 3959840803) (lf 121510330736797) (lf 16643981319)) (node (lf 981871590655615122) (lf 67074169061402) (lf 16040960235) (lf 116560312827956))) (node (node (lf 4630618117) (lf 11342749859) (lf 14832738501) (lf 8389607516)) (node (lf 9961593105864873607174) (lf 216197523944275980) (lf 66526963769369) (lf 3244331)) (node (lf 117110136283269) (lf 29140413874196) (lf 436900847076180048) (lf 123155503644696)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 16980484269) (lf 109963645616186))) (node (node (lf 1122439) (lf 30239321546787) (lf 6510223437) (lf 8255299679)) (node (lf 11879456909) (lf 11879702699) (lf 9224371956933029675162) (lf 3277149)) (node (lf 12282159251) (lf 64874877435926) (lf 15906709701) (lf 138548935098396)) (node (lf 12819095703) (lf 1728707) (lf 60480387940400) (lf 16913031292))) (node (node (lf 79791760605864921497911300) (lf 22542605918217) (lf 1728659) (lf 3252619)) (node (lf 1220629) (lf 3288670225) (lf 105180088500219139439820828) (lf 11274616839)) (node (lf 720660063086346376) (lf 136901614297269) (lf 66527500509225) (lf 102266124582956)) (node (lf 6509830161) (lf 3837319128084159971396) (lf 8121147447) (lf 136353669906516)))) (node (node (node (lf 1204359) (lf 11476983971) (lf 1925315) (lf 1007675)) (node (lf 95118293082253) (lf 96218878664867) (lf 14899888278) (lf 3293463)) (node (lf 99516339626131) (lf 12148170915) (lf 9298167940976811278492) (lf 85772107743256)) (node (lf 51129237020685) (lf 9224227824150620029098) (lf 1126030764565946538) (lf 102266795671606))) (node (node (lf 9463472261) (lf 99517413531813) (lf 15906480269) (lf 141304224768189)) (node (lf 1695889) (lf 486415151055273996) (lf 6376104027) (lf 3350935)) (node (lf 1237015) (lf 103915996995733) (lf 436899747296051232) (lf 94568469331996)) (node (lf 8117414157133615890572) (lf 1135011022429847708) (lf 1957999) (lf 123157785346106))) (node (node (lf 1122313) (lf 10846928735012479320070) (lf 5436416017) (lf 8188248158)) (node (lf 11879587985) (lf 12819226795) (lf 53332555816989) (lf 3342687)) (node (lf 13745439023113) (lf 105015777091751) (lf 15839297700) (lf 102265856147496)) (node (lf 18144022470681) (lf 117111747322053) (lf 974947) (lf 123158724870216))) (node (node (lf 92919001325701) (lf 468400752277372964) (lf 51132995624981) (lf 3318163)) (node (lf 29139004465171) (lf 97318524526761) (lf 139103322218715) (lf 12080701492)) (node (lf 828750302635262088) (lf 101716973658265) (lf 16712016073) (lf 13892943916)) (node (lf 88521223381137) (lf 3837319128084159971336) (lf 8121139288) (lf 138555109113976)))) (node (node (node (lf 1597603) (lf 29139809902627) (lf 5436448837) (lf 16980599003)) (node (lf 112711552966797) (lf 129205167038635) (lf 53332287332425) (lf 3277083)) (node (lf 99516339658901) (lf 12282388627) (lf 6376087583) (lf 100065759117336)) (node (lf 414347110381682700) (lf 9224227823600260169882) (lf 8389501005) (lf 12214460470))) (node (node (lf 13221601413) (lf 12148088997) (lf 909391) (lf 141304224653501)) (node (lf 927837191354318982) (lf 8707709976289488486564) (lf 8255135771) (lf 3342663)) (node (lf 30238650327059) (lf 846777897163571348) (lf 141302345490593) (lf 10469531676)) (node (lf 6375596059) (lf 105015575691422) (lf 7449960495) (lf 13423370312))) (node (node (lf 22541666164741) (lf 100617059377319) (lf 1008921229322190992) (lf 17249042680)) (node (lf 3025491222364862709779) (lf 16040583343) (lf 53332555767885) (lf 3285391)) (node (lf 396334361072549908) (lf 7010591510958326464662) (lf 15973810342) (lf 11274936360)) (node (lf 2214830105) (lf 13490495621) (lf 1007667) (lf 14228774996))) (node (node (lf 110512261243017) (lf 8560118009301034123428) (lf 396363501956268052) (lf 3326217)) (node (lf 29139004497941) (lf 1466419) (lf 139103053766813) (lf 1105987)) (node (lf 50031738724379) (lf 833265998702641304) (lf 16712016041) (lf 138550008840236)) (node (lf 1008894837821505688) (lf 936859236700815496) (lf 17181909224) (lf 1008894837821505688))))) (node (node (node (node (lf 286725) (lf 2617548835) (lf 876635) (lf 2056315)) (node (lf 24740152582149) (lf 1400875) (lf 120960574963908) (lf 3211535)) (node (lf 29139004465157) (lf 3959873587) (lf 123709890863261) (lf 14228185172)) (node (lf 120409073885339) (lf 32438948806682) (lf 7315742763) (lf 109963242962996))) (node (node (lf 2483101701) (lf 29140078338053) (lf 7315496973) (lf 2072701)) (node (lf 385041) (lf 1053944579064422562) (lf 66526426865689) (lf 3260711)) (node (lf 99516339626117) (lf 29140413874196) (lf 1843297) (lf 10201194520)) (node (lf 121506572230805) (lf 139100906021037) (lf 15906726061) (lf 138550679928886))) (node (node (lf 188423) (lf 12148056197) (lf 1712209) (lf 1153060609606779068)) (node (lf 3288473609) (lf 7449468971) (lf 16846151899) (lf 3342667)) (node (lf 100615985504407) (lf 30239992635415) (lf 1153045214564843680) (lf 116558702215196)) (node (lf 10671579287) (lf 811075) (lf 7449976881) (lf 16643981379))) (node (node (lf 40134926016521) (lf 12282355879) (lf 14698586323) (lf 3195139)) (node (lf 10403111059) (lf 26941055115281) (lf 68725718556749) (lf 10201653272)) (node (lf 88520954929289) (lf 855784546461073558) (lf 8121032777) (lf 138549740404776)) (node (lf 2214797329) (lf 1468216364241534982) (lf 1728691) (lf 16912449615)))) (node (node (node (lf 1204357) (lf 3615787041520735256611) (lf 1925325) (lf 8389615675)) (node (lf 9887797112474236461060) (lf 58827831877675) (lf 120960574849172) (lf 3326223)) (node (lf 86321931657363) (lf 3959840787) (lf 139103053717661) (lf 16644104312)) (node (lf 981886983952621714) (lf 549471593488007194) (lf 16846266603) (lf 123157382692916))) (node (node (lf 2483200005) (lf 99517413499043) (lf 15906480325) (lf 8389492828)) (node (lf 1187975) (lf 486415151055323172) (lf 66526426767385) (lf 3260715)) (node (lf 6641530511650192507012) (lf 3557064724) (lf 436900847076180000) (lf 136349643374616)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 15906480301) (lf 12482895930))) (node (node (lf 1237127) (lf 30239724216359) (lf 53331750395921) (lf 7986864223)) (node (lf 10805715081) (lf 11879702695) (lf 1810525) (lf 3211615)) (node (lf 12282224791) (lf 531454995955236886) (lf 15839592644) (lf 94569274638376)) (node (lf 14966579351) (lf 1613893) (lf 60480119504944) (lf 13422420040))) (node (node (lf 84122371432581) (lf 57727112241189) (lf 14698569875) (lf 3260675)) (node (lf 15944596496403) (lf 401449) (lf 105181121531399715726917660) (lf 11275395112)) (node (lf 828750302635278484) (lf 101717107875993) (lf 2040041) (lf 11543273516)) (node (lf 88521357631641) (lf 3246987285079943315464) (lf 974903) (lf 138552693194836)))) (node (node (node (lf 1335431) (lf 801734203301724323) (lf 1925339) (lf 8255266875)) (node (lf 112710479126669) (lf 102816082665643) (lf 14094483606) (lf 3326231)) (node (lf 117108525670547) (lf 12148170899) (lf 1826911) (lf 92369177608216)) (node (lf 144131132739452940) (lf 9224227824150620029082) (lf 1941613) (lf 12214362166))) (node (node (lf 10000343173) (lf 95119098552453) (lf 663631) (lf 139105067180253)) (node (lf 1302663) (lf 95119232770189) (lf 6241869851) (lf 3178821)) (node (lf 17044108140563) (lf 101716973625493) (lf 123710025212113) (lf 98966515908636)) (node (lf 1302559) (lf 105015911309487) (lf 909419) (lf 136351925076026))) (node (node (lf 13745036271621) (lf 96218610196643) (lf 6510223377) (lf 8188182622)) (node (lf 14027071633) (lf 16040452267) (lf 68725718605909) (lf 3228003)) (node (lf 48929945346069) (lf 101717107859607) (lf 129757942939812) (lf 11274838056)) (node (lf 2214846493) (lf 13758963909) (lf 974931) (lf 136352864600136))) (node (node (lf 110511187370117) (lf 468400752277372936) (lf 51132995510293) (lf 3326211)) (node (lf 46731190509587) (lf 97318390276241) (lf 123709890977949) (lf 12214255623)) (node (lf 1269787) (lf 136901614280873) (lf 16712016041) (lf 116559775957036)) (node (lf 123705863938201) (lf 3837319128084159954952) (lf 66528373178456) (lf 123705863938201)))) (node (node (node (lf 873787397950718084) (lf 29140078338083) (lf 6241787981) (lf 16980598971)) (node (lf 918820095555379332) (lf 102816082649251) (lf 66526963769429) (lf 3293467)) (node (lf 117108525703317) (lf 12550824099) (lf 12913153249393756454942) (lf 102264782405656)) (node (lf 414348759850450956) (lf 103916399665325) (lf 8389500973) (lf 13893025846))) (node (node (lf 11074183301) (lf 11342749829) (lf 1712335) (lf 141304224522429)) (node (lf 1187857) (lf 8707709974640019669132) (lf 4501428942933745877018) (lf 3162443)) (node (lf 10256524826167014998022) (lf 828761849185206420) (lf 141302345474257) (lf 13087506460)) (node (lf 6375596055) (lf 1597507) (lf 16040943791) (lf 14227767363))) (node (node (lf 40133852209157) (lf 11745435815) (lf 1728595) (lf 17249042656)) (node (lf 10134659219) (lf 3288719401) (lf 68725987057749) (lf 3252619)) (node (lf 396330512580509704) (lf 855785096552530086) (lf 15570878630) (lf 13892911144)) (node (lf 53328528777241) (lf 14295867589) (lf 679987) (lf 15033172047))) (node (node (lf 6198790635083801870468) (lf 8560081976655523119240) (lf 414377900465750036) (lf 3178765)) (node (lf 46731190542357) (lf 3691421747) (lf 123709890928845) (lf 1597575)) (node (lf 10404368998033204142098) (lf 1116994424628740264) (lf 15638012073) (lf 100067638165556)) (node (lf 1008894837821505680) (lf 1044945627757707400) (lf 140754200363192) (lf 1008894837821505680))))) (node (node (node (node (lf 548869) (lf 2885984291) (lf 12175328519692063703106) (lf 1024123)) (node (lf 24740957921293) (lf 25841543503907) (lf 120960574963860) (lf 3244303)) (node (lf 46731190509573) (lf 3691405347) (lf 139103322218653) (lf 15033171975)) (node (lf 120409073868947) (lf 67074169126954) (lf 7449960547) (lf 12080242740))) (node (node (lf 4630585349) (lf 95119098552483) (lf 14027432133) (lf 68727664902236)) (node (lf 647185) (lf 1417261) (lf 66526963769417) (lf 3309863)) (node (lf 117108525670533) (lf 3557179428) (lf 53332690051161) (lf 13892780056)) (node (lf 103914654638229) (lf 139100906021021) (lf 139104127639725) (lf 12482797626))) (node (node (lf 319495) (lf 6641602578041397330052) (lf 53331750395977) (lf 1139548160517701820)) (node (lf 5435957257) (lf 7449468967) (lf 14967070875) (lf 3227993)) (node (lf 10671562903) (lf 30239925518358) (lf 1153045214430625952) (lf 123155772080156)) (node (lf 12819095707) (lf 1614019) (lf 7449944145) (lf 16644595832))) (node (node (lf 40134926082057) (lf 6715398561535624495238) (lf 14295916691) (lf 3219847)) (node (lf 14161240211) (lf 3288702993) (lf 51132995575837) (lf 10469212167)) (node (lf 101715631349909) (lf 101717107974313) (lf 8121032745) (lf 98967589650476)) (node (lf 53328528744465) (lf 1646791) (lf 16778936498) (lf 16913129596)))) (node (node (node (lf 1335429) (lf 11208532131) (lf 1794255) (lf 1007723)) (node (lf 9887797121271134789636) (lf 10994736874783114616866) (lf 14161600663) (lf 3211543)) (node (lf 99516071190675) (lf 12282405043) (lf 139103053652125) (lf 16912449543)) (node (lf 1286173) (lf 105016045559979) (lf 15906726059) (lf 136351522422836))) (node (node (lf 4630814725) (lf 11611185315) (lf 13758931085) (lf 141304224768237)) (node (lf 1302673) (lf 3984712917445207425036) (lf 12691900407449987383320) (lf 3309867)) (node (lf 7822122132367603810436) (lf 101716973740197) (lf 436900847076114464) (lf 138548666662936)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 139104127393965) (lf 13893058618))) (node (node (lf 1368199) (lf 30239724199971) (lf 6510223433) (lf 67078129041502)) (node (lf 11879456905) (lf 12819243183) (lf 53332555817045) (lf 3293535)) (node (lf 6715326495144419672198) (lf 64874877337622) (lf 15839592612) (lf 98967321215016)) (node (lf 14966841503) (lf 46734143692805) (lf 59380607877168) (lf 13893173320))) (node (node (lf 92918464454789) (lf 57727112224777) (lf 1744981) (lf 3285391)) (node (lf 29138736029715) (lf 3288670225) (lf 105181121517887267174711324) (lf 11543830572)) (node (lf 828746454143238280) (lf 136901614297257) (lf 1908937) (lf 13087637548)) (node (lf 123705863954589) (lf 3837283095438648967176) (lf 2039929) (lf 136354475212896)))) (node (node (node (lf 1335443) (lf 1351717) (lf 1053962173398220994) (lf 8255135803)) (node (lf 95118293049477) (lf 102815948431523) (lf 14899789974) (lf 3195163)) (node (lf 117110136283283) (lf 12550856883) (lf 6510338139) (lf 94568200896536)) (node (lf 414348759850500116) (lf 9224227824150619963546) (lf 8389501035) (lf 13087719478))) (node (node (lf 13221568645) (lf 11611218085) (lf 647239) (lf 139105067180221)) (node (lf 1433735) (lf 130303739125925) (lf 6376087579) (lf 3211591)) (node (lf 30238247673875) (lf 103915996881045) (lf 141302345490653) (lf 100066027552796)) (node (lf 2214846487) (lf 105015911309471) (lf 7449960495) (lf 138550948364346))) (node (node (lf 22541129293829) (lf 100616656707747) (lf 123709085524113) (lf 7919747166)) (node (lf 1543675923) (lf 12819226791) (lf 51133398294557) (lf 3309923)) (node (lf 48929945346057) (lf 105015642841255) (lf 15637995687) (lf 13087604776)) (node (lf 2214846489) (lf 14295834821) (lf 974899) (lf 138551887888456))) (node (node (lf 110512261111941) (lf 468400752277356552) (lf 414379549934633028) (lf 3350935)) (node (lf 46732801122323) (lf 97318457409680) (lf 139103053766869) (lf 12214919222)) (node (lf 32437673631771) (lf 136901614280857) (lf 15638012073) (lf 123156845821996)) (node (lf 123705863938193) (lf 110514274869385) (lf 8121024600) (lf 123705863938193)))) (node (node (node (lf 1089541) (lf 29140078370853) (lf 6241755205) (lf 16846250171)) (node (lf 918828891648401540) (lf 129205167055019) (lf 53332287332377) (lf 3326235)) (node (lf 99516071190661) (lf 12550824083) (lf 15101321435) (lf 10201096216)) (node (lf 88521223397525) (lf 103916399665309) (lf 7315497005) (lf 116560447045686))) (node (node (lf 13221666949) (lf 99517413499013) (lf 1695943) (lf 139104127525053)) (node (lf 1140957193) (lf 8707709976289488437388) (lf 14967087323) (lf 3195211)) (node (lf 10256632915856606773254) (lf 846776247694688404) (lf 1153045214564942032) (lf 109961632350236)) (node (lf 10805829783) (lf 565315) (lf 131407344681134) (lf 14228676692))) (node (node (lf 40134925950981) (lf 12282306727) (lf 6107603027) (lf 17249009888)) (node (lf 10403094675) (lf 3288719401) (lf 53332555767837) (lf 3187075)) (node (lf 396334361072549896) (lf 855785096552530070) (lf 130857454583974) (lf 116559507521576)) (node (lf 2214830097) (lf 14295801989) (lf 549504032302579762) (lf 15034081376))) (node (node (lf 7379382255801213173892) (lf 8560118005452542083208) (lf 414379549934518292) (lf 3244301)) (node (lf 29138736029701) (lf 3959857203) (lf 139103322218709) (lf 13422878792)) (node (lf 10404369013426501148690) (lf 1116994424628641944) (lf 136904835670185) (lf 102266661453876)) (node (lf 1008894837821472912) (lf 1044949476249747592) (lf 17181909176) (lf 1008894837821472912))))))
set_option maxRecDepth 524288 in
private def p2331741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc141c441ed902621bc00f80530046009405e8133065a1bcc3c4878300ae015405280a30d4a1df41b681ec9147197c32246a58bd61a9244cc2970731225608e88918a1a2226231848690cb15f4432486f8262030c0128023004221ba33bc6770d8921be0ca832d0e6920fe1ca839903822222409c1310266030c02c80230042014c409883f031e226241fc1951129204e02c80250046204c25cc32d0f0907b60b8816f03da043405d801d04b621ba179c3a70c8904c602980570266224402a871505e61d3c09887310236228c05280a309721d7c41d83690ea217ac41f839f0ea61a9618286a5069120fe3ab801f0dda04cc0ba87310e2a046c0e2883f003a08c419f48a3907205ba450c11d02d5226e15582b30b0a0a42448c0551136007c09981751122016439181310e26224c39688a106ce1c6c2f586e50e42071425c8729025220fc3fe801d067e0eb41cf872f0e3a18341828349070e092414282149143015444d801f026605d444881310e261b9439081c5066e12e4394489d8e421b940e2889d113f044c19d489d8dca1c840e287fd0671206e19d833902261ff219bc81b02520cda44dc8910266014c1b9889700a604cc098889106e620ec25c874491330dcc44a8897823605ba44ac73f0e92224e2bf885491230bcc02c8785026612e4447c78b111b118c43a46978bd617ca25cc13100aa028c01180270006000409e868f0cce1a5c0be84b9096a11f2409c577004a008c409484383ea05c2409c813065a210a445c31f063a0072444c2d30175204e300832d0f1d04c602b813100b21d64409885f110f17a4442c5630be1220e179874e906717ac2f84813803e0084011802500ae03140998175026201643ac80550e2a1bb43ab832d0e9e0714419875f024620fc00e88130e9a08b4425485d875608b419f48338042008c0128057018604c4196874f10ba20cc3b2874d1103090443fc5ab0a9d204e376875705661654409854e90b308b442d413180b2015409887230aee015409880590e460314012802105e61c6443f88810e2e0acc2ca823b10b12206119884a90ff04c402a87290262015401180c305e61c6402c8723026600844198717033a1334274872f10ea0eac2d585e10c8d21f6216842b0c8121ee12f827e90d708cc42dc3ab067121561ba8600909b19642fd483d8b561c5a098c13105e70094011832c859b21941fe83ff07aa116a098c05902620b342bb8784859b04c402c82cd0aee1bfa166c2cd02ea04cc02c80bd0046009c029801f05e61eec3e781c5107a1f44423c8550fa607141b9817102de07c408780bb003a1ff412a827905960852179c57702630164029884d059a04cc02c80bd0046009c029801f02620bcc3c2483d86e6048c40d8337866e0cf2179c3730f9e1eec0b8816f021e048c00e87fd0fa209fc42a8255107a1f4a098c2cd026602f4011802700a6007c435885b0f121e0c0c7887b0f1621543c6884705e604c2423c78310f61e24423825d026302ec0f8816b0262038c43ac3e70929216e1b9885a90d721d41b9886a90f70f5c425822b003a21e6088887788ce122243ac01f00a604cc42d886b8ece20ce06280c300aa028c01280230042000c000883290b705bc087886b0ffa21d413f483d83e202ea419c83d10660aaa166c059059a15dc42d48738c1a18aa166c13300b2014c00f884d059a210c439878f046609fc3e3816f021e21d612c801c90e7210c300484d809e1bcc41b86fe859b014c0998843059a18043e3884d0f1d0b3602980bd10e6210c13f82cd05ed21ce4218283047618043c743378ffa0cdc41f4227844e0bcc12a827c90e3095c437c31906c121b600e886b878e0f241fe435b84ae0c641ad4869859e219e0e080ba90cb10f421f83fe90970f5c2a84833909620ca3fac3730fe9218e114833890c30c4c19c485f8ae61d8a349c465090d19ce339869290bb13a40ce485b8aea1f52352c0050006000412886a50cde1a4409e485987ae155242bc3e70ab9215626f849d08fd214e34788518dc21a5a427c315021e0cea426c7fd021e05ba425c6670d1e04f2424c5ab0c85211e11b857d04f9211634788358dc21aa2419c0a5000a1aa441a88328f7f1efc00e484386f20dcc3c748418e0a1f6c05d483f88ce03a23d4c7a90df20072356c69b0db61ab241ec19d08460aca41dc12302dd20e61bb83730ec520de2be8373047609fa41ac40502f60a42419c6bf0d2e029c0518007000605fc146840690631b6c352482f86d617fa416c56d0bf5180e1ba857b0c0520ae05584070d0a1b8435f48298a02121a413c50d0c892096231849490470c5408b833a904315ec2a7481f89be078c296481d82ea0e2240dc3390676045c3fe4819861e0d7a40bc61d0bcd20562b8855a838b0c54189801c81cb0714072814e902708c4122801c90231454327480f88ca179a406c4630921202e0888467090d19e6274862a83f307e405d406b815601ac34186df0cf12026094833e8d771aec346c0ab0cee1a32403c21f064d201617f83288bfb0dac2fe446d88da179a401c0090156199437086848cd70024334c66b0cd1200617e83288fff002420386690dba1b020fbc60d0c5107be0fb81ef01751ff6114823900391fee10882a30827104c00e47f98896138429947f787ae12123fac3390676043c08f82290039) (ReplayFast.packedGroup 6 0xe5e36d868887230e5c2f1839091fb1274252872a91f7050c24948f98292124a47bc32905fa1c6a47ac5b30ca123ce26084bf092120461f38559092e16cc40848f1879a0fe2477c14902e123b6075832891d7175423c46a58ace17c203bc0770d4923a612f881a91cf175c19448e58c0e18aa471c1330925238609985150925237e11e854e91bb060c0d648db8c0e194a46cc09303e606ca330c6df0cc2002246bc495092e11a429148d586ea0d02469c46309151b16362840691a30c441ce833e919f19742ff481986d62062466c4f70995219e1b0835f05ae219a465c4891193179419f48c7867a179424448c580f60ff2461c5d908f1230617e8326917f04e409b8802917b177423c41dd89520772342c685015522ee04d82bc9173090419f48b7889e0fd245ac44f0a6522ce0a583608d831b0420348b185da019c13b48af82921252456c49f03d2056a0eec1dd113922ae11b854e91530f3423f48a58af217ea450c4a3113b019c0b0489b82920db41af4897820611ea447c25706b922361ee85529117088413b46c38d9619be203866f0d852216126834891070f6c2a8486f86c204cc0ad48658b9a0fac2d983e30ac1217e1d2829b057907e629a823d04fe153c2a8842d006e0f820f8c1f103f1211e25385f6908715a422783f2907f05241b0483b895a17da40dc3e70ade1572409c57310ad07de2ce81f68ffb129c2fa434d808a011c1a647f589020f823e7c5db0bae194235fc56d0ab51af617e83488cc713dc33146a982060cb2352c23d04fd199e1ee84848cc71194245465787ae15bc2a8445d86b611742b2873e8a6b08f41ef855088bb0d6c22e80230a6a1d1a32ac51f08d2124229ac3e70ac61d0c39e86e90ace1cc42ae825904ba14d43a284a50e2601ec1ff83fd08ae0f6c05d801d0a4211ac248453588c620341eb84850a6a0fe2263c465090911761ad85630ace1594398873f08ba17cc2f5873707ce097c2ae445d8aca1cfc24e84ab0e8a117438944b98242122222ec4630ac61cf437483e710ea050c22e801d0aba083c425445d80ea0f641fe435b8bd217c216ac6630d7a101a100c2ff064d07ee370866483930bc422a85ce838b162c2df82db05aa0e4a0d0c1fb015e0802098c1c9098e148a061c10309460ca42ee847a80b3195c2e8865480af184c1c340558bae176c32940238bd217ca010c56b0bed00162f6834a8003030c02b805900aa008c013802100a604cc09880010eb21c5400281a1038a1d940ca8731023605ac0fa8761114a22343af41c5803e015c00086ed0eae06840e2800500aa1c54099805306b6046c1d6833b06d21d442f585f302d607d43b0849d11221d7a1adc0210046015c061813100020654398433788ba124a12ac5db0c5506860008057110505a600380bb02cf06041db8394800f0a540d0400580ae0154000871500b21d6401280230ec60cb43a7883910be1802001c3d70a99000602a816700b21c8c2bb805502ce008401180250186031409880590e460654389832d0e3200141d487170566165411d80010aaa0f5c394400180aa059c0108023004a030c098832d0e320654389800507521c5c0b4872f073e1c7430680c500aa029c05180250042001c0018001027a1a3c15582b30c56199c14685a109aa089e35f8406800b01540b3801f0042008c01280c3018a04c40b4872f032a1c4c1968719014a028c0028003000222741b3871b027a1a3c33386a9044e1c5c44d860d0d49089e11981ed8a9e16540cfc6070c5105a60b380550046008409880c3032a1c4c00f86e50e42009402c872302d21cb41968719038a07b41b3871b0bd622140b380550046008409880c3032a1c4c00f8025065a1c641d686e50e4207140cf872902521434243833f08ce1ff20cfc0c5018601540b387210dca007c0108023004a04c402c8723004e0cb438c81c5032a1c4c0f683670e36029c05280a3000e00140018001027a1a3c33386a90d7e089c38b82ab0566226c2c28305033e0e22113c7210dca07141d68233067e044c00e825910ad07b61d6881a83430ed41c9416991260cb438c416782ce204c0998059017a008c0138053003e07b437f87bb038a0dcc12a811b02d207d43e982270fa20cdc0d087f4844f046c45287d7075a089a12ac3730e7e095441d87d084ab1bfc3e787bb108d07b60b3813300a607b41b98896844f0dcc19d41ed80a6059c0f6804f106d07b6029813302ce0dcc41d81310186008c01081ed032a1d120f6c01f00a604cc0b38865102604c406180bd004600841b9816f021e05c40ca873d0ffa00740f680bb03e207043a3835b093a1a5c39b41ed86e609542bb827e82cf0164012802302ce12e20cfc5d90c2e11f4211840682cf204c437801f00a6009c0118025017a04cc19681ed0efe089c3c681670f22229444741678f061bcc4458789033e059c1b6877c82cf1e2437987831116067c2f5816711421e2c0d1c49d0be5059e1d3861d0f061bcc445878902ce20fc0d185f3093a22243c5419f874e18740b8816f033e20fa113c01f00a600840118025017a0314099881310de0cb43c186f303da1dfc445878900aa02940518005000600040fa884302d60db4086877d003a17ac2f8813d0ac61a3c33386a911361d9c1d18227052e02ec0c085210732229e2f08492914b127426e847e8d4b)) (q (ReplayFast.packedGroup 6 0x23ac1a449498f821f7435d891e866f076c07e87d3093e137c456852d08f204cc28a8336928f17fc2fd837b128a15cc3eb49458756191432485e10c32186c2d7800500360064099894387821252382c7b10f161ca43f687eb060a0eac38286590fd217b430980050692194c09982490a2a204c24b87d107c6250603384a910851c1632286490c32186c2d7805f80361c12018c10701120f3c02f822100611aee12686ba927f0c142f6861300ae0e24329828b127b12dc33b49398d3205f2494c01b00321b7235dc24b117d10de21b86bb009101ae492806b0f461e943a8871b0e6e24a4251849f0f3224ec3d0492983b603f40ad816100b6019c3cc81330dea1e5445286590f42137c29681970a2a146406c8493027e11ac1e5868f04061992035c06b1237246c397871d0e5a0c14493872b09362484391491b8946127c1c287b50f6e1eac49d87b2870b127c251838507ce1eb448cc929092d1eb628a85ed0977184c32943858faa1f5c49387d280d712ec03587390e920986182892080d70fa4130874d0ea61d6c37587550e2a1d943b1830501fa076c0ad8161027224643d6838500d60a2c127891a8f5b02243d64919810e1eb60ce84df12761d82130c2610e2e1cbc38e871f0dc61c943968305123a249c39584df03c61fe4299852d0bda184c02b85190a2e194422a85891055098607e81db0f5a1de40ad81330ae621d41f3881308d60f2c10782610ab224642a747ad83b603f40b0815b0086016c0308133041a1f143f087b5070a080c43a87a788d61b72106c1db01fa0584030805b0086056c3d387c90fca1edc1c2830504191e9e07e81db02b60584030805b00861fd43d383070496247a3d3c7ad0f4e04dc07e83e9117e198412686b5123e177423c847b09ce0f423fac1db01fa0584030805b02b60c1448e820d027204dc49c87f512771964452493981fa137c299847f086a0efc45f44bb89761ccc3a487130e621cfc17180670ad209dc10b89378ada24d62a8854f085a0f8225dc9350e9a1d4c3ad86eb0eaa1d6438a830501fa076c0ad816100ba018c1c2828b00ad0e1609b80fd060a19d445f8289070a0e1c25d85d90c2a11e427386c4926b1f3439789330e591f3607e81db0ba7056c0b0805b00ce01843dc87cd0ee21eac48e8305117e0836125821905160d242e9820c92671c8c493872b1263137c0f188b4924b1ec43f687eb124a1e7a495c08708a20322492c729124a248e182892b124524be1a4892d8492204a495c4a90fd2249e32c882c924b1dd43a2875f0e5224940ed82e3123a11ac49387d110ea24a60998004924f019c42f824b043209c2492c7450e520c1437e820303b60b8c48e885f12471f44490c57307ce1574124891f8bda0d2242fc7d90f7a019c0b0815f10be03e445f491d860a0934144891b869217441c3485f810e114c064485d8bc2121a3fac7c10fba1c1c40147cb862e0d7a358c2970d62006a3e3c01d09561b7a3e1c62109951efe3cc84ad0e351eee31081870a3e132a3cbc7970e5612b43e947978956129c3914783863e0c74208476f86020c0c3354431886210b424547218c421c841ca4757863a0e6239ec2fd06951c860c384108e0b006437e409d807602720b4c3a302d11c06253885e803b1c2400e46e18e221b8236fc6e50dbd1b7638686dc8db71bdc36d46d78de61b5a37ec7050f7d1b5637486d48da31bb436846cf8dde1b3a359c6ff0d651bee30d885c882f00fc3fa43c98e02105a1e0c05107910ef637d83bc809310dc1e08048882f1bf420b401b8036105a008c011082d006600c8416803b1f0c00e46e18f96007236fc72100391b763e3801c8db71e5c00e46d78f06007236ac73d00391b463ab801c8d9f1dbc00e46b38f760072208c41100390f261e4801c877b0ef400e43cb87960072205c40b00390f1e1e3801c8ceb1acc33a469f8d661a7a34ac6b30d291a0635986808cf71acc33d40ab8da202aa004c6d100111a76368869c8d8f1b44367466d8db619b2343c6dd0d0d1ae636e86c68d471b74351468b8dba1ae2113c6e1044d199637086648d071b7c341451d8dae1472343c6d50a3902ae34580aa8d071a0c05546718d0e02aa004c671001119b633680088ceb19d400449198b1616fa408c56f102122fe02288be916315a445841f9802207e2466c5ed0d7905a618b816890bf15942fb41c588860712035c04300d5217623288cc8feb0f1c3fa48598b4e217a003c317000d20de189885c800b0c14002454980f620da129c04704a5094602382508a3b0f142a443d1877e0f421f2c4390a3901a60218068809301241f2413f808a04fa09ec04502791166189885887c30f1c1f040818096020203ec04b00f901fe025807e887b10f422c445b887a116a0a7c04d029d099e02782668a47110429145bf888616fa098c4410261039602680e4922f0f9c2ac48c587ce231248ac691072f0e5c0554913827a07ee00481fb0d1d24461818301044619aa332c6650011243e0378278921b03ac0d6486981a621a2485c14b06bd17d62b585f48db300242a486750d661b62358c61f07250a6614c82148cef05f4334c0090cd21a62203c28f080e19dc3584909829a0d7a45ec8bd0651241e2b3835a920b128424e87d2920716cc2b0490182120ca247fc1470a42125a2a2c441087a1512344c3e7092d) (q (ReplayFast.packedGroup 6 0x4440e45d388c211e22a2c01b0032004436b43fb8b6a1ffa1c2c5ed110900ce01987eb0e5a1ed419280330f6a1cb43f587f30f1e0fec3bc85450e92076c07e83850ba6056c1f381330f5a125a2a2c3ad10a10fee01987f30f1e0d0c1bf87e3075615141fd823f10b6178c356c5ab0c8d151622c83ab00d60cec1a081b30bc60ae4323406b824a044c36e4033806601ac3f6872f066f1edc192c103100901ae17e806b0f6202e438e40a58f5e0cda035c2fd00d6029405c87030f7a1f643ba821f064a03ec07f8544814b201c38b406b85fa0a9c03586ad01721d1407d832504460292356c06b054e0bf40c785ed0c26001435e80570712194c3288137027209341258589096e05f4356828e83bb0bf405cc103065101ae17e872900d62404389406b85fa0ebc3098389065205d4486403380661fb439787b70f2207743bd806b0e96076c07e8385017101ae0c7872f00d620b22a2c005026e1512035c30500d617b430980050712194c09b8139096e05f41f2869f0da5151649f80a31089110645287d683bb07743f6440980ce15a445b41dd860a1cbc0ee874b03b603f44508920841b0c4c37041dd87521cbc18287e50f921c3c2f68613000a0d240998249049a204c3eb806705da15a40ee8653114209dc28a80eb042e232424941dd8946019c09c840880d7149432e4033806601ac1d781dd0f5e1ec438e820d066f02444a5420d8cb224ba0eec3af03ba1c641068097024a06ca106c3af0e4e0cdc30985ed060a00141a481330492194432985b30a2a125c249846b0ab608341e043378122251a0eec3af03ba196419b801f012e06cc07581250f021e1c3c5878d03d2127c422806102c110de00e840f862a227a19bc3af066e110421f8918866f17b4309800502660cda204c1e5108a10dc1e783f0866f194c28a8337114e191a19bc5a70b5e0cda1a6c44b10550cde24b849300a211a4235801b079508362fc845883bb19142f0820d01220772106c441087e0014099849883bb0d0c2ff837b128a110421f849080d700cc1a1806b0e721ebc3d8871d0efe076c07e83fb07560774048406b80660d0c182806b0e3e1b8c39383fb003e17b4309800506920e2432981bd01670364125891280d700cc0358659060a0a9c1a180b307f6007c05283371085029618287030f7a1f642f68613000a21141a480570ca204dc052824b0b12002600486af051d02ce3ed83370e8501ae019834300d60fec04883ab0df1024632286490c32186c2d7801080d71f6c3a185450fbe127c382403380d602cc019871d0efe0eb409281b300720cfc2f186450cb2254a019c959041a1dd43b383ad024a06cc0488099007200cc01d833f0682178c32286590bf21ddc22d840103d21bfa106c01f060a063c2f68851000a0d341d6813702721e0449f40b381661ce43b587b10e3a076c07e891b017308342e940b380d6007c18280b90cb202cc38b87290e3e1b8c39287130e56246c0f185ed0c260e240bc817b0692015c3fc824b051a1ffa059c65901661ccc3ba891b0e0902ce18286590bda015c002834d06920a2c09b81390492102440980b2817301ac00f80b90e521c4c48d88a5126502e605c87330eea076c07e891b114a174a05cc3050bda184c02b8005069a194c14581370272145420485430bf615cc059c1db123a02cc05c849f0f99102639d893e81730b8c3a287d11246217a059c7e90e8e0e143e6406b80d61bbc20480b30172103c3c4809f075a06cc0d781130319256e0f483f490a3247418285ed0c2600141a686510ca604dc09c8850903b006400d86ce8dff0fd43b846ef92b22074026804f00a21bbc37982e3075a204c24a86ff0bca178403385690aba191413b85f9042e0ce24acc18f0e3a0c14493872b0bda184c00289578ca60e240de851701b205f4429813c903b20b432c8953060a20743c5878d03d217b41a483f504922556409878492a71ec4497c7b303d217b41fa87ab0ae624bc2ed865112a316cc48b43f5893e019c2b4844f11420fd423ac4750a65214621d8613031e0b8c1c48175096e06bc0be80830d3621441cb86cd00c20794064845507c920762f68305000a04cc309881d0bc2253e249894d8a2a194a40ec3ad0c8e25342d1881c929b124c24a8131035a044c1e089258626179a40ec46908d60f2c00d8433103a06ba3fac81d03591be61bd85fe8dd304c4249406b8686249403586ef0df21ba437283850fea1f32475c6450c92186430d85af125121162f68305000a1aec1a44705860a076c4754407849605ec20343fb8e0a0fec3f9872d0e921e3c1bf80fd03b60eac22c86dd062a0cec45080e301ba21d43ea43fb854e0fec38e8713060a17b4309800506920e241c38651049a092c0bc81770b120a3c422813c928f191432486190c3616bc00d80190dbd0fee4a387390f6e1dfc07e81db0756252c0eec6590f66127c26f847f03ba058429983cd0f56014c22283e707f5252e32286490c32186c2d787a9803600643d44947860a251c39a874b0756252c32c88438e8e127c2f68613000a0d2432981330492145440984970e7e0f8c03388429297191432486190c3616bc4a4c01b00321b524a3c30501fa076c4508947066e248649087d6866f03f40ed88a1060a1964490833691d703f40b0815b00b601844a484df0a6611fc21a83bf0d76) (ReplayFast.packedGroup 6 0x19424ddc149104926e61508214936f0c6418d83c6936b0c1c184866493670c3c1b5815f02c204cc07583611342092410b8270936315742ac82d985b2099a4d7c38901b226b61c383890b0a05f434f86c492a703f44a949ab8482091411889a69353091436749a78e66103c36749a58e6e049436d49a3829611ac43a49a186d60c3c19e499f862a0c4c36e499d8b0e177a0e9c17703a6065a4cdc5730f0912f60bd84bc89d313a4472499989ba18aa4cbc3e70fa5265640d87aa9327145446d498d81d626320dbc1b7037a14b2382c5890e092216182888493230c142dbc13906950b7e16f85b6931f0c5436f498d8482259a4c5c4ad0fa11b0e2da865089d71b0c275498983720e221c6c7470226049400e420b8bbe082c1c6462789ca166c313498787860efc23b498585f60c1419f82410ed1260e2b7854e928f251c4af882a806725cc01987150ebe26062528022911725fc335805b111525fe10c824b04e51aee1a486bb069525f613b820504e913b6276855a92f7094c13a45b78b6e17223f3c0f10ffd1f6e3f3801b00220064370405f8fb6017a4bcc3cd0aa525de2f5877c92eb1dbc3604973920e00ca276c249042e09ca1eac5cf07aa1154342441f929611e420f84ec92e3044c09286de92df16dc360496d84821dda4b5c7a7060a1e524b4c4cf0a59010e022804302bd259e19f8341061e0dfa20ec41d083611fa4b2c3ab075a1cca4b1c5670bed1b2e1e585e68cdf10d421c853088f7112c26d852a883f11e420f847a89db19bc36584ec92c3252c1f2495f87860efc23d495d8ade217a4acc06103ca05824a5c45f096611e2421c5250cbd0bbe0f382ee897b117c2678517097907ee0fd813e907b184c0de865290631a0c34286b50cca118423c847b083e0f42327c43b0872193a3d3c3c3078a177a177c06105de115406446ff8c2618de28c865287ab173c2e4844b1085030630980a58b721942019c0330ea61d7c3b28763014a1d441ea87150eaa1bac3ad85ed0c260afc32985150a8603043b040838eba020a1eac7150eaa1bac3ad86590ec2030415f43378b66156a165c2491205030630985ed03d2127c18280fd09be0d2402b86530ca206743fc8533058e162406086fe857f184c2f68305000a0d2402b83890ca6194409b8139058e082425b817d04a220c434d42a58b2a1902052c753014a1f343a740a58ebe0c9438a40838022006c00c86d0806700cc04187f30f4a1fb405282ed06d61cbc0c6c7df0fae019c2518569127d029639787ed066e1e42041c033014a1ed4041878f0e5a0c943f5408381061f8c39687eb031a186430d8727054a0eb431b874903b603f4450815d0fa90a96041818d0c321f8c30d87270b5219220c6c7a3061e19043f182be82bb0f542b7854c81071e8c396830f0fd606343bc82cb042e020c0ae83ad0e92076c07e88a10ade1f520aec5630e5a0bb418787e30fd60cfc0758633054a191c30d85530e4e0f341ea87d500ce128c1f8827502ba0f8c124813306ca158416d85be854b1f8c31785a9054918ce30c85a30c8d020e39682cb042e020c0d7c63b0a9d020e39682cb042e0bb4187833f0e1a1f8c2a8854f085a00fc2ca862f0b46179c39380e309920f1c09781af04c6020c10a83f5850a0ac2165c2ed0dde1f542b7830f059618cc31d854f05f3179c12282310f4d0b2e17686ef0faa1f8c16586470c32186c2a683d50e4d0b2e3f1862f057f16a42d182a58e4e11a42f3418d8fc60eac12085ab067e191c30c861b0aa61c9c01f842f057a0afc16582a505f2005c057818d035e04ba052c033014a1ec43cf83f5107a1e2a02fc01100bd252607d8804907b080410b821f114e1dd2417c3ad0c890fd6394882f06d619643f482ed0fbe1f440338569095224fa052c033107a02941fa47a980222522052c7a9014a252a4a3c04500860572052c1030af20c943d58947014a1ce44a9c1db1141252e3d485fa928f1dac10f86a8814b0ebc052414d829a1252454c5b30ab11ea632c8103100a1ecc2b68103128e127c3d485ab075e0cb439c821709be22a42aa49478ed61ebe10f832c8f531ebc2d586470c32186c2a6854f0f52085c1ea88b10f550fd61fa882c928b20bc3bf47898b52168c2a2c7890a8924fe187827704ea085c124833d06c203ac099815c926707a40ed8746925f16a43cec79d0036004400c86da87eb00cc1fa414d829a148c248491d893e03f426f847887eb20f448e83f4925315b42a749238bc215741aa8494923b19642b68921123a128c45882170aa2153c1e6863b123210243c649218ada1f7c1f3881b0ab2013c1aa826504c621d42df846b0826162c1ed854c923b15b43c2891b86d6180248cc36b061e0ce21fac6590f4207a41fa87990ae6217a489c5590aba0b642df485f87ce206c2ac82d90b7e099c2c5820f0a9d20f638e885f0ada080410b821f107a153a486c67511d7133c26d86c49193165445bc5b30b91229e2b6887e90bf217c38c489f88a2111c37f485f8f9a1c6a428c5b90ce1210e2da822687d7173c2e685950b6615342ac83cd07c60faa40ec1e30a651f7e2b986008f9b0dac3d6c56d0c011ea600887a88e4f004449440918fc60244475470582fa0e3237fc5170a3220aa37cc06103ce0582377c0670ad209da369c5630ad215641f387d485cb0b9404382b28bc7)))) (q (q (ReplayFast.packedGroup 6 0x4fc0f34a078482281a0f3c1e700c2057a3abc61f0ead29963108185072923ee23588fa91bb043c1cf81f511b9298e2558022942b0e5c348813e93730c5c231814d0c42203a4b9c1cb06ba085416983b88c471b2c20984110c4524ae111821b0cd50fb62da83ec8f87092419b441f830a1f0a1f6c95f083d004e25183ec801b004c006455f809e01442af489f887e110c2af483192be20c220fc439083d227621c889e886b10ec50a434d886a0d32401c047100511ee24d847a90cf003c44e474384d225ca0f0c1e112551ac618e86b083f32914433407780ee07e230bc36f0c0112f62b8874285eb185c25e400d8c42003211ac2f5046925c61b78a208f770c744dc477388d61eea393c11b12e1178e3b985e2885f1f8c393409d885e02723dac4090f69298608f82390679297e14d839894bb034403e4a5b87ae122252cc5a70c851c8627884fd00350a8e0b6848902de03341eb8080839f118c3f54187839e130c291400d830e0c7c00b800d082a1c841518398921f0c6c36e4127824e1b7211ac235121d01de2be807694af0f5c52ac57d0a99294e2b8855c8d07168c321440d8ab2244c206858b0d0501fe067807f04fd096e18b825b076a0d72528c5e50921293e2ca859d125208dc3b44a4d84b2156a525c3cd0aa129260e383b8893311ac0a5849888a311440f58532948f0e8c0c181b083970d840e5835c947f0e7c51f8628948b0134027836085ef0c54089833c84f709ec06782f680df0bd403782350505223e18c888e9487119c06e848a9483097c1b04a118b3a067a22dc25f0ab628441ae44298852116a4c7c8d5067608a411c898e947f183420448638626218a51dc125147528f630e831107420e5251dc23911a928e626684df105e1cda415c487090a045c1e342a385a60a8a31bc58f054518562f686370d0903fe1cb869b105605f430a838880bb03fc02e8160946f0c64131836082e305b401a8170946b0c641e040cf84f6033c13f4a1186c2072c50848b3821203ec39447a9863622ca3a1c23d04560f042ae439b8e861ea2073c3170ada1574489855904c6187c2c585910bce24a42a6839b01ce01041e54a338fc6168c2d487269463019c2548160945f0b4c16b821490c308c44304a2d8ed2087c3a84a0787522022269c4d30a2e14b2334c44f0a55182e334817e89b31364305487b86da21ea0dfc173037e05ba4f7c5d7140d265627f8888928b03cc19448a988121ed42b388a904be1d4a454c4090f6a15944ca460987ce26ea2ccc6090b3218a23c9c4dd11c9102620489ef128a1e4c45481dd0efd22a64548753143f0dd451044098f621eb423188a90ea60dd43bf89450f260bf420487b70c0e282a401c24d0496200a505c329143e18aa454c8a914160f9c3d54a2b829e14dc24348a988121edc30389450ada1e4c2f688a89453118c4068825029e073424384bf0a45282e50589ee944f09044944a2581e2040433249f58bda27d24f7c71d13de1d4c511c379144315d4300460b8c1618aa268c62b0c52108c26886c093df1c743d683770efe20b42fc82ed128a1e4c17e84090f6e0c9c10b8a0513de174450cca010c51281610b824904da232649488c90ab527be4a286bd0f2525164f78945140a1d4c1b78a18943f03ac2668486943b0cb419380ff0edd286e26e8255017128664f785fe942f085c4ed45978b2e18243144a158b7216d44154a13806a00f413f4a1185b60ee2507c57f0c0124461948911065927be4f7860106de1d4c48d877f140b10243db860714121c7450282170c5622c435484cd0f561ec4506c4630fed27be2fc87df0f5627bc504871d1417281410b88b094130dc43d648a991521942503c32901d6121a502c4090f6e280e0cf8a018b2a24a24ffc4e311c927ee18c826306c922762a8885f8a9e16a41f04739889e14c2204c9270f661eb442f87390efe0dd41bb87530e3a256c20484a90f620f3444e846301d6122239cc9fb0f2617b439c873d82661cf239cc85f105a1eb44fd879305fa17b449385f90f661ce424d87b108c6124c28a80590b66156c4fec24906911ce642f882d0f5a1ce438e83790ea6249c2fc856905da1ecc22783ea8e7327ec3c982fd0e720ca20a7c4950922073406e814e93f7249c3d6885f0f660dbc1b583710ea61dfc38e84a9113a1ce6075810301f61ec4448873893f3206c12488cc90bf1eac41687ad0bf227e43bf837506d6217a4fcc82d0f561eb42fc89210f561e4c4fbc5ed07ce27d635e82490ab927ce17e88069213125c24a88d70bca073c48449e9881a168c341c92913d2153223ac6830cfa02321f6c1e9089e018c0b0847507d927c62dc805893db183c4f649ef8aea1d4a4f6c611105527ae0908489006e05ba1a6c455069927a602083e093cf113c2b485cc93cb113c4f049e38c3613dc32249e1893614ca4efc4630909277607d832c93b703ac19649d98cb217fa4ebc10906592756254889c903b137c227849b103922760f4889c835f08ec2bd8603035e23524e9c3770bfd274631e85fe881312a420449cd8cba20b2463c33d118e0c5418989cc939f18642f349cd87be0f1a4e5c59d0c5127061ba89c0939303fc196802502c1270e16889c2938f0c7c0c18394938b17b439e49c384260a8a4e0c23306220e7419c49bf82b6238429640f980b603e40b049bd8bb6) (q (ReplayFast.packedGroup 6 0xf4601a848c80e3175c05c85e900e20f442eb87eb039e0ca407580fb10521d221e8c5e900e21fbc03885e907a21fcc56184cd1436073c4f787ea91cf0f742f3861f0c4210ba164c571059116ee2348a3287a30f442f480710bda1e8c3f581cf11ce16ea491c8050f69209e1d3882691db121401f848691cf03ac07d88910e9122de27b8509085d0b2625e807700fd01c62f682c900e20f443cf43818c66244a038c071059225c41e8875e859317b42eb8381059222dc2808ab30e6d22de16485ed00e21d442ba85fb07021334231846f02a21e84514865d03d20f9c3128799158212a407d89be85930e0403885d712e20b242808ab30e610b261c084630ada17ec32e84f70c6218e40a689290a9a179c02882c890a70e9455248318aea15cc3ac47db87ce198235ac6190c3610ba330c82506aa15722e6c51f09ea107e234841e8a73085c49445218122140c279842f0a17186452c432b81b205f4429813e80e317a4038832b07a21faa195c32b07370e6c1c0c5d707010e6e2e88353899a18aa038c07100ce0cac176856904ee04d610b8a0280e317b409a835304d2054419085d706be01c4562873f07a21f44280838191da22221afc37b0f5901c62b985fb0ae618044098573087e0f9c49189a3009e098c1a8826506aa1b2c34485210a7202ec03883fe86a71e8449087d2865704d42f685e90bae0e6c1af87f10f4a0e04285832a81cf0f9c3d6881b06a6039a285c0eb02062ac21c0c7f305da085c10f877b0f5a15b449485950b4a16b43ed89130a3e11a41f384930fae0d542b488b70ab50d7e1cd835f026a0e044ef89270fd2040c2b68551042e175c195440d8ada10321c0c13504d217b40a8832107021e841bd89d887030f3409a8381124e24842ea87d30946225a20ac3250f690e0609a8381124e1fa4231888901d600fc00e83190bce187440287b2870304d449387e911122b1408a874686bf0e6c09a82690bda17a40a883210fde0e043d183d10fd6073c4ca8485082a0c6c0a587a909260d7c1328521102e0ee220ac03f0dba0c642f386190c360f74217439b8bae0e6c20a8ac50e96140405c87ec882b141c2f48927158a1d221e8c10311cd0e6e09a85d70fe22b143a3850d01721fa2164c041136d04d62f685e90a4a04d4254849f07362af41648135093e12a429285ed07a22b1420a84630b99105620a84f70a15173656086610a1a17343eb466195821cfc2e6c3e702990f462f485ed0a4a04d425482c902a2118c24383d101d61e643eb85bb900a1ed4216c317102d0f462f4848701d620143da83e7137228a21cdc7a3039e1fac3ea887507ce0134406814d098a12fc16fc5e7090a121c01f89b6859304d424f84a90bd20b240e787eb0faa239426687f68593189429289cc826b174455f8217026a2864164413585da04d455f82170bd21fac32b87d5154615a4227864d0b990b2609a839b157e17b410f821704d215b44948551085a0b242d585a30eea28b42f1891307be186c4078051136d0b265588ab904df03ac4ea413585da07a40818abf0436088c2ea8a6d09b6133c4af8897008627540ad81610df219bc1e8826f04d61ad416a8661026a20c42dd82c90b0a0b7a536c5d514d90e6e2ea84cd158a29b41cd4ac58bae2ace07d832887372afc10d822303d213342f48ac3156a17b42eb832901d603bc55980430cde14cc2968675089e112c28b8ab9157a1b142c0839a958717443154ac18f4a1e7c2868736957f175c1934abd8fa224843cf4abb90361f5255cc7a512421f5a55bc6ad0ee92ad63f587490a1a1fca559c73b0f7a22443e4450b8fda1d2c28584f90fb50e6e28684f70a120e6a558c8890fd92a9e18b83609077159441d489b875a2a9a3f1c65f0c851d76084880488870c5c44d443f8eba10fc22185710ab11d763f1875c955f092448f4aad824a2a3e04b81b08fc72a3c48387e295570ea455346958d2a23aa554c595055d29c6538832c954f046c54a4aa58c3a191a551c1e90e712a8626688e4953f08c41228a9d88ce0f2a54dc11f0681084e109826695331f3c4034a8d8b3e2a32129c6650b72094a547c56d151d2a5e1878369067905060a08360952b0c3c1b4833a95270e8419d4a918482234215ac2b50355247e182891e86b30d642b04a8f887e110c2ac4a8d85c6087c156489f8a1e13ec00d46458cb2141c322475788c6179a2dec2590aea227c2ad8a2106ea0dbc15087910f4a0c744608217042a1eec14e85be85430c7430e85e7074e187418e81c5054113060e5825b01750a8618e85e10c8e1304287801b05421d5c2c985bd072606041dd434f86ea218a1a3c34f0bae0d1a545c6070ca12a264e28a2f91c2194a44cc371107d1ac61d18015001e226414b8a89002a003c44c83a3013628bc35848278c3a209a544c22f14fe0af2543c2ed0e9d2a1632e85fa911b08bc2d6888c95070bb43b04a818e321e14377874e94ff169453f4a2f852e0054007889907460c7404d809300361d5c30f81c702d20eec51782db0572164a53fc5ad003529f630f85e694f70f4c285848494f3000c3e94a778ba218a253ac255065129ce188833a94e304143b74a6f875e16ac30d864691330e8c0c286210f062262536c10308f1174e07885d2925f1874319892f0c8d29ae2b3883a84a71a841294a6986820ce418989a494cf) (ReplayFast.packedGroup 6 0x1b42505c2450db524262358a0a911f048c11d833c871f095c4478973071e085243dc25f0ae212f443d4015802a0db4573825f06da052448487a906c621c40b883c095cf013402780b5016e29b455383b894e30e943b349fb80aa0c9a42ec11d10b926ee1b889ba802b00541b8860106e205244fd855706c22a9c2f284090926184c4a649fb86e224260a48908802b00544a2c7ef0d4a1d82304c10f023e0f0200ac609002a23e61b4830f0292033451b8af6802b182400a846f128a1d244ff87f313f61ed43098653039e145447c49fb862e11bc0e78816928b11bc0c78b110fe6052423188d79326124a00ac6090fd600541cac7930fe5005630487630f1e0e543a4801501d6046408686dd0f5e1de43588922872b1fac3c781090f5e20143bc87b5074a187442440158c121d8c3c780150f6a2bb43bc8149075e0e5457446098d4a07cc2f9875f094e18243ac43958bc218144a741f3893a008a0c3c187072901b62668888802b0e9c18b861d02ce052437488d715ce014405d81f302d601b41e0801513f507e65388303128905be1d08338819b05240b7816d019a07e242ec50d075e21743234b118fd622543a449698a2e25a251ac5e5146a22ba587c6130ca12c3611482390df9126618d849896170914118801c8a8f18742a34b0993fe1fb257dc3a71145025630988f4802b0e9c30e8167002a0ed405d83a70c3a179c2348afb036618cc04a801a95f70e9c30e8afb087d2c1e27d81ac960b043c08f86ca960707540ef867094e324ac5384b01874a1ab257fc7930e9529c6538832695fb197c3244099813206ca552c5610cbe2a9257dc5a30fc52be60ec852c95ef043c08f86dc926324c43f74af58b6a23aa579c055100d2bbe57787490212137c40287b511ca1fcc1d28af18f5e1de2577c7930fe60ebc1d387790f6a2bb610f820095d7085c1934ae98f1e080410f88490ef12b9e13283b506c9212632f884895cb08043da449988d6052c0748131093126be11482390db926264c489ae95c70dac4674adf8ba22662374c31b08d6052c37480e893d7218c19d89eb06712afe0948890954b18740e2864294a701c44ad874e9417060c074407784be01dc52948698022006c43449ef807e154a038c5e900e1211e2b5884686c70db412f836289730f7c25c49eb807a1b72497c3df0486154a486c5ed0f4921fe11b887e913f28cc4c1486980321b7a330c3db0c9b11ac1e54547874a190a0c8c2ed0ad209cc3e1819089eb16cc0c844c78232043436e439b86da1c341cd439189fa10ba168c5530b5a169421784f1098d099e131855c83230bb44f34071832201c42f687a280e301c421e8a230ada17b4133884d13d61e92133c56d04ce17b43a885ed05da1e8440d855b0f3216cc4f342678ada17b43d0895d0f32113c3a885690bf619742eb889f0812187427a85e7063e0c7413386db05a20b5c56f879f13d2240439b83a715b60e440c2892e89eb118c234879f13d21e7448085a90e6e0e9c56d8aa4887b17b438d419180e20644213c9710e1a1cb41b6825f02920e6e1b0836302e2243a03bc57100ed05c6039817102de21a401e8278832319843b181910c9a1fcc32d8abf043e1de410b80710e5a05242eb839b0fd624043a481f5121a0ca4075816b084e151c28284f5085e16942a9803707c1109e2e880d10c5210f42ca84270aa524362b7888315c51936038872d0e1a175c32687eb157e087c3bc832901d604243a481f50a0e0ebc53786330366026c217464d89fe0b7c166c9df0c32186c1ee41918cc2064416687f289c713342718487023a1d22166c7ef11ca13743f581cf14150646330876305da1fbc038872d0e161f143f085d7059a1f5422781910fd6126c4f3864d0b6a0c9c194852b0446086c07b890c83231f54227862500e21cb40a485d10bae11bc231842d09261ed428a838913de0ca42668ab5032214ba44fc2ed0402227c2e742cd82920f9c2b78ae311ae01d405782cc95c7206c4d182630db92b8644c8557115d198633087ac937705244dd86008cc3198403883710e5e27ae09a8abe8cc3249c330882c9377118c4dd89eb0aae28d444c46618f5a197403883710e2a17e4330872905da1cac49087230ad2113c24d83ea8cc317e4231866115be28d42f386190c3618bc1ee854c95bf23b41ef86390a992b762878aa49217243c48586dc931712944c5472189e21c82093c115024d2b6e27d850f0f392b660dc832a95af13ec287842e95ab168c2a94ad389f210ba568c5950b3a153c11b8778959f15c429a8a530bcd2b362848ac494a7097c51a8a5295970e9c1ca4a7b88c629ea564c46b0bcd28d618d8a348e4313f4390801100320f044064ac788d2132a16fc4ff08c60b7a562c0190022006c00e42478022091a1eec3df07ba2b0e1e4801900360f1a560c3d9078d2af627f8a0c9573006c359490f8632243a559c1b50a4529fe0268051092929b6026804f06c5296627d805e945b08dc2a8489f842e227a505c5d10bae282a50cc1e90a61152e2a58640913f16542a7443f887e227a150c43f0541130621f84c0937f10fc53f4721887e1c82358c43f0d61242621f8908802310fc0084019887e006200dc43f003521a621f886883f310fc0fc48d7887e235a0f8c43f03e105a621f8168817710fc05d41ef887e07ba4dcc1031159))) (q (ReplayFast.packedGroup 6 0x1d443af810d03b207ac0d5807484ef01643298611086906ae37587550eb6016432985b908f627b2086c00f072a1d7c00a8751021a126c03a410d8ea21ce403ac759004f24b4466400f872a003c03a80271612137c49888e508d9009e0138515021a06ac4e288cd02660924344856d0fa213d42ad410d804e14540f184df12621a3459b89e50f09009e0138055021a06ae346878a821b201c4fd877500d3085c45340279262137c0f1815105da2c9c02a80590ca614b42978349087616d42e385d90c26184424d84550896092420481ab06ee0c441d08a93067203ac10b847d04ee0efc01386c50cf601a203ac00f072a00543cf80750a2a145c28c88fb021a27fc3d2410d89be1bdc0f1818f021a1df41bb86690812184c3ca86f50ca203042da87df069a27843cc46698c3a0c441d08b05067208442f384bb87260e64234817f838e062a086c4df0f2a1bd40f18109100a240419683010606088c336869b02fe065a03ac01500ea1df41bb84df0c0215cc086879880eb0154480400f872a01d4007874509762bfc33487350d1b0ddc3d646698a2a23ec17e88070e6616ac4948243045e1b5225dc00f0e8a01d41ca801509761cd41bb873b0e821b9c3ef868d0e7d12ee17e8745100e1ccc25d84090f261d2c1d2861d0a5715b42d586ad12ba153c2a6842b162d003e00789cd072911b6295879087d70c7c236410d893619a2007c075072a043400784090c26194c328851507d626f43c543eb875a238c47a400f821a0e5400a83eb0f162c6c2b6895d001e1f443ce8775043e0642086c39500ea043435f48f582360ddc19d46bf8812184c47a86be821b2554086839500ea00541f58515074e1874471856d12ba179c4f484690a8a1e2456e4955821a01d41ca89550812184c4de86508d7f247c12486be937b184c17e880704020e142da821b04461e9c593800507120e1c06c800892ab0e5400a8b1b0a2a25741508b208f3b1ac432683c0854315b430e83a70d7a238c124855b054207141e0854d008224a2086c395021a04623c1c3ad075e1d9a0d5c1ab1026126c3c241ab8f021e1c0d58954821b0e5400a810d07d61e1c3c086f112ba1e14346c49b03571ce402c81d903d627c42da81aa87d7046c58941ab8d1a23ac334410d872a00541f5409b8c3a0e9c086831f0306271c1cc829b052a07040d581ad013613ec00c45a7863e060c52f801887d72c6c57983eb0936169c358864d0f050fae1d3861d07d61ac435684cd0c9a19a43c1c95d0d65193630e83a70d5a13ec28780970486216400843eb95e60fac2d3c95d0ee10fae1768569089e15b41f54075872a00543cf873700ea005458889bd0efa145c2d3840915da1da429cc5ab0a7208022d3c79b0f2a1bd41c185470c9a1da22a3c7af100e2a6408583010ede16e42da82d38d561b041488a8c80eb005403a82d3141514ae1bb88ce85a7126c3cc852b05a61df2295c3770fbd0b4e57984bb0ed219342044075802a01d215bc61d074e0a6c15b8adb0c8d01d650580750efa046c1bb83ad06760c4408cc4bb081101d637b8af309761da420483af0d62187403a84cd0c8e16bc2d3879d030a2a3c36d8783021a271c1cc81ad05a6070203ac61d0d620ebc296807503a21b6c086831f03060e640d6829b15b501d604b8119075e14b4295866903a211143cc81b300ea2b6c0b985a710b2151c02085f9080129ce08d837714e5282e46d87a4937b046c1bb83ad0682103c505464d8b560ebc30e86b11636191c36d8adb0486025c42c4395872a19324ccc9bd0691200e087811f0da10e564cc8395154a2bbc3f584df11ca1fcc401849b0faa2cc459cc515166d2cc632980550c0a184c1a587b502660e8409848038fd6207c28a8b3710052bbe3f589310f1d266600a899916712a9600a87a30f3e266624e8962872b0e543a481f30e8919363af81a30ec50e5659887eb072a2ca45988aef0fd62664386811b154a145459e87b5000a238c099833f092608c4122864c967b046c58d8311067e2cee11882450db92a9655284bb0f692cc600a81f31662008a59cc95d108e1f42471c2fb0bca238c1a54b3787ce1a2459ac133030d2a961d6811b16360c4458a833f046209141e083cb009e2a92165c6bd05960162577caef166a0e543f54b35965217cc24e84a70f1627e43e84aef95de1d7c0f98762966704c43ac4aef802a2bbc59987eb09361f5400a895c96671274598c4a7165f25743e84b2d8f1e27cc3bc49038a2a015402c82cb0691061e1a3834b0492176c481865082631a2443a81310bca061a547c119151d2bbe2f98aef0fd52cae0638532965300543cf81f30f452c6e0868b1a959b13dc5664b05862218745828a92910315bc4404b1386ee2c7a498c1091001200e49887d481eb041c07a880316252c9e0228047068d282e1188a0a964b228c31985e10c360f742454b238c3a228a590c56d001d2c6e18f8b1a963f0c445494a73873e29ca58dc14312112bbe3c7801515de2c6a58ec4cd036e04f258dc7a305fa201c3bc88490c322b5c32f809096330c7c48441c183820eea577caef0f1d2c5e12183e0960f061458342d98aba156410782d8962b0c4440b400f93621574007820f126d10ce3c98764813f06cc3238433013d26661cf83ad0f6a1fcc3098998962726d41a44b118f261e92574c2450462) (q (ReplayFast.packedGroup 6 0x144c25f88fb01e60c441898a5109260ecc1e0814703fa08d42ab806e81a7118c24483411046218c11c8a7f078d0206040800f005a2382040c02d01021e442aa878e810300042318015005a003c04082fd01a618043f940d388c6034c03d810513fe1f2438781b4820b117408e873c81a7034c4ff85f3094e1f5a069c45d023a17cc25382a10fad02063d28463054500b60078a23005a000400783730246118c44a8489090e13dc025808111f603cc1898a51092629fc1e381650472034c13c8557050503ce1b9888e8103070c291404b86e6048c0b9816d009601cc4478143010100b600a8001005a1df43c784630e02171c3c2402d801e288c226800102a2225401687c50e161d2435e8047938a04cc23188c11002081407580f3020a121c33284f70a4d00b6000889508c600b422684a708ba1af402388c11002081407580f3020a121c27b852f0b8e1ee2297c9c50266000423181510cca149e3478493156604f2016c44d0002054423188950be61f1438587490d7a27144608801040a00b407580f30cca121c3478b1c889b005400087a3001e225439b844d094e1e6403d84a70f3217c42b1873d01d60ca4297852700a914be19483030602078c402832d0f2a1bd429785170a3206740cb80290c151cf62318a5a8a5f14bc22283e707fd11362f987a280031134000800f0e7a1fac470c379119d1cf63f685558c0e008c315852711b5113622685548d23197430141bf8d3e23aa069c173037e034c0fe455580021552334c0eb068115563c9849d83e61fca226ca23001d0b9e507878484fb283c39f4001801e288c00041b78af616ac11b864d10be1552000c669001e00043f581b7094e1f4413e883107421ec43098b390ca509f600780010fd606dc25387d100f619a43de870302a21e2c0da874505ce0e9c22641b582a2063c35e8249138a230440088330266035c10b802d040a03ac2b1816b0cca09f434780d3027a06d40fe42e780021e2c334815105ce113642987b085cf00043f5878b036e129c3e886690e7a187409841b7800217cc3f540a98b46153a000c6690152003c0a881b7075a0e841d581f30fc21f1438587490f6a1de40f18613060a0bd4002838900ae1bfc0bc828905160a3409e868f0d22089c33283970116113400082e7019106de1b981f30f3902a642381b70cd20544054849d15de23845778748815302a426f80230e9223861d388e0815317cc05441b7836e211e0f9878e836f07cc3348847036d23863da88538c260bf44ab89c4908f126c4668249157506de0f9866902a206da127c51915f106de05484cd1146186c5198afc81530bf412789c5119a22f408582490e161f143f081b70152114455d424f81ee0ca2054c0a9027a093c48a483186e6218c42786fd161a2a6a3cec86315ee0d0419d8315135d1cce1d6811b081e26bc1a046d586e61afe11d8338815319d433686650d2204f405480a3036e185430788ea887310ec21c80588cf70e9c5834669801e288c59446118e6e10941d6840f045208e436d44258e6e0eb42078a68801f003c212878d0d1a1842212c42508de003c3b087070f821f7433487f10c0e13ae46d819f11ca19442c1842309661b040fc84ea8cd31844212800f002a1e843b089f30eee16ac4948217045e090c100801d08c61ecc18f88168c23003c4a24425884a2734212800f002a1844346878c8c231d843d082fd100e1ddc2d5856d12ba24a42a6821704860f84100842b10a61eca271c7e90fe2236c0118515166e2412212c00f0fd21fbc00a895d07ef24142f94119863e179a032c8a507ae15e400186390919003e00789cd023100de3e486070f4d003e00a80650ea2003c08c83f7006e1d3a0bfc39302fe0e62032c119001e01941fbc46314fe048c1bb89d31112122431e834110460cec020808186260f1a032c00f112a0464231801500ca1df439a81e30b8e1e142278081111223b408886d708f61024057c613145e0012040c463099a13dc284852f0a8a145447189ce80cb0054007811900ca00de23189c5100204cc07584950926222424484bf0a4602bc0e1816b006e0fdc04043d58af2000a032c6f50f36225439b879503c607e417684e30a2a145c28c880d07ce1e644f38569089e16d42dc83d50d8219c421280650191138e57989fb00d21da223dc31d102d046608c800f08c611ec27187650e9e048c15044e388f6138c00746018696238446d44e388c61a943f984e311c9171e43a84f587ce2cd223dc00f023211ec3b1874f08c6048c24384f70a12020c24489cf062a0c4c36883d90e021d6223dc00f0232005435284630f461e3c0918487116e273c58a87b50c262534471446d81620eea219c4a70eb10e560758800854727fc39b811d05432a842434119801e118c00a81190ea21d8c2f984a70eb2271409988748233003c23184b9002a046417e832106fa2714194813301d60a8a0d5c45d0e9104663d18847012b25743cc40758ada0b6448985a31251003e1ca8015001e1d443af807512621d3c1bb875f09be078c30089e5106101d6007875f0866003c3988015072a01d428a88fb012a1d3c08d8377075a2ba41a040958a2a23ec28a8094821b10d44f68650812b1d444e28133092e233412487510ada0a842ad8095081101d61ca800f0e6201d43a78a73023101d61ca800f002a) (ReplayFast.packedGroup 6 0x59e430872681e7000439580070e3203cc0c884df0e2606dc0b38714844b07ac39141b7875a08940db41678002001c38c872b01e6064426f8713075a059c03ac727024a09a4430823106d601d41f3893682cf000400387190e5603cc0c884df0e260eb40b34191800e03cc000872b0e32064424d8723112607ae3ef836b12b9064600380f300021cac38c819103d61c541ba82250e26078c50788b50e4508961d6834f0e4d07ae0c881eb01e507ee1b587de83d709a400080070e3218940f581fb075a0e840d08033043b18fc49441fb84d224642b68551007e257442f41eb80021cac19a82310e4e1c4c0f188b5037f1f7c39141b786ea263a0dac3e7136106be187836b0675064600380f300021c640c881af0e29064600380f300021cac38c862504d2059c1d683a103421c4c01981e30c7a22d4452872282cf059c19f831506261b7c2b6855107b60644391416784d2091411886df062a0cec1b5856d0322257439140f3800202f639581a30e5902a62cd843480ef01dc22d40938b52191a037c17d0b1206fa025c61d05e5009e32881b50ca5001e013804b000e000439487e90fda181c3ec87bd0e06236c28b8651033e23942c1842300d31b0450e8217140100be02d8160805329d419484d512e9009e003804b0002009c0178001004e1fc409a86a8804f05cc395400780520004394804b000e009c204806901521d12034c729031e0ebc05e8774804f0e9c01340078052000402580070e52009e3a280fb065a01a43a280fb0eea1ebc3af897110021e7a003c06f0096001c29c8408800f001c014804b00de009c0db81eb0f3d001e014804b00de18740e1852b062e001c0b38841012607ec19680eb01e5009e01381b787d206da0fdc61d054e085c42c8a59156d03ce35886e90c9a1bf2037c00100521ca43ba818f009601bc20480bd81e61e7c05e8269057d03ce4b88aed0ebd01be00080290e521dd43f4804b00de1e7c4e2880102aa1ca44e281e9139204dc3de87031182087433586c901e6009e01387d081e718740c786250e7222d428a8517099a13bc319841900be061456340bd8e521d7c10f88b1165d01be30e8383000200a439487e900960c5c0b3806f0ebe0dbc12d8841017a03cc25481eb80761f42079c36f03d22724079825f10dd03ce3ec87bd0e0603cc19180550a3208d2079c327042e07aa037c7750fd21f643de8703043e2a642da85b9100e2bcc50e83010a2e0b4a014c04b000200a4395806f064a10241d380f280df0004014872b009603cc03783250f6503ce3a389310f421aa410b89710ec2087c453877680df040c07984a30fa607ec3bb861d03861aa410b806f09f629ba0fdc7af0ec200ec40087a081e7063c31281030172177402a83ed0f9d01be30e86b10e122b142d38859012e104a014c029000200be24f81030652176c2ee82fd06020c0c32988970d5203cc03788ad0a3200bc0fd41fd89b6112c29941d9886a04340ec827683d70dbc2ba825f04f5076617085290b9506d628c843480770dbc50740298076000401483af074a1c4c054871c805300ec0258001005214e438e40a991662012014c0010dc61c7c39280a90e2622cc0f184df033a0cb419480290bb61774180830300aa194423e86750a2e16d421086c4815300040da803b8096000438b80a90e2600ec1d381d8807700040258717015200ec0ecc71d15da1c5442989710e3500ee000804b0e2e00ec38980a9916624c426f87af0e361c541b788bd141e126c391403b87061c5c31280a909361c8c0ec8217043e1c542de857f0076185c07588f683b31b8c38f8725064e230402a871b0a2e151c0d8c9710e2902a638b86e30e3e1c9405488bd06520cb418083030f9e089433a8af481531c5c31280eb03b2085c10f87150af616f401dc03b0a1e13ec05488688077187432386330b5221a40c2800d03621b7c01d855083b3042c371871f0e4a07f40ec81eb046b0c9c3b788510f9d07f630e83830dc61c7c4fd8517064e176c2ee83010ede194435581fd0c8e165417485b50b720a4415641fd8e3e1c94266850f09f614cc23b88690836160436041c38a1e16bc32341b58c3a1ac4356864d0a1e13ec2d386de8097000402587290fd2298c3f5404b809600040da811182221fba0dac173143606a624f85f30fe505ce3c9872e82cb097c40a404b8096000439687eb0fde0c943da861d02ca133426f8afb0e910596000804b0e5a1fbc3f5849f020622f2025c00100961fa4088c8fd0be5012e000804b0be504162668b2281e70f0c1df87bd112e1c7a037c0450e0626e4371404b895623f4394400f87ae003c32b401587ae232c007ca9f09110006007800100de03cc00a804b0f190056079800100de1fc400a87a105fa118c30040f3801e000400a87a100de138c47087ee81ab13a43a3406f801e288c00a80010f4201bc00787ef01e620cc2b1807b07ae100432b854d047a08ac21485a3003a03545668111148605aa079c0010fde00543d087d30aca20ca037c00f144600043f480150f42003c3f780f30f1a01bc3d983f7060a27f42a4406f86e601ba079c0010fde005407989f90f4103ce00083f70fd1034e18a810f067902062d188de80df0e841888863109e298400e402d8ae21542000c001001e00b4040804b86e6048c2318489090e012c21580d30352))))) (q (q (q (ReplayFast.packedGroup 6 0xad40e1401383d2127c00984090c2610e437f896900960d0c187836b035e2464075815b02660cac1b083890716083c2ee830d051a0adc23c8695027d012e0f4849f12d2184c32886ff087203040fe85b500960c9437c82bf0ea20dd4308404b893e07a40fe82e90086040410582870a6611d42e182b28027004c075804b06860c4430e81e9093e0ba40b0815b00a604cc05382870df2018c05f84cd011a191c2ca81c9055e158c1428399038e0eec16b82cf16660dd414040a783d2127c07580a68097004c07583110c3a0a9c0f4849f05d205840ad8133021a0a1c37c80bf099a191c2ca82af050a0e6406f804b069e0dd44d2825f154d012e0258750821b07a424f80eb02b604cc18881c3021a0dd45208610821b187426686470266012c3a8895b02621e62025c3110c3a0dac48c836115ce00f410786cb0b4616a4006801880270c440d78b1f067e004c025849f03d22c7c1ba861d02c2056c09980c50df2031e0318b32818b07a424f80a782b604e40fe89690872010c30e81c1099a191c2ca895f03b1012e1ba85ef0dea1e6c02540a388721aec04885db0c29004e0788101163e0dd430e81e9093e0ba421c804312d207f405180c5099a11cc3238595014e11542e585310b6a145432580c70eaa089c59b86b70eb2012400940c780c2079c138834504961e9c36c85de814f031424f81e903fa25a40218439014e1d5401381d90bb616da053c49f03d207f44b48043087204044ad832300aa145428c80a6818b127c0f481fd12d2010c143824f0a5a279428a82ef014f10e40a9810d166e1ee2051c49f03d2010c21c8b1f06ea0c4419f81af0bde012e3ca87370ea2012c4ad85f90f320f9c16c40a1810a03cc0408001018a031c15686130146029c05084df03d2127c32886530b6a1454105816102b61be4031813304fa1a243ac420b899e136c26f80eb020203c423981af12d623ac360866b0d3e0c2c0be820a855b1334204861d0622191c0e284cd0c3a191c2ca84df03d2127c17884550b96173c29885630a2a192c15683bf02c2056c37c8063026609f43a882ef966e1d62156c4cd0c3a191c18884db09be127c075810101e206bc0d1833f055a0bbc398874d0abe1ac411f82b9148e1b2a177c0a100c20bbc0f38271011e0d14125867f0f4e19aa063c00101e6020404280c5099e136c1d980c70c26127c21c86ff0ca20304192c5b5128d0ade39d8113024a0ef2063c4cd0812187432385950622137c0f4849f077e010c0ad8325018e04cc21c84cf09b6137c4ad83e902720adc0ec43e986221da439b86f70d62044c09286ca864b07a424f80430649031e1f4834f06ea2704063833887d31cc43a686b10226049436843bf86d626ac48c43b3800203cc0408085018a133c26d81e9093e03ac0d78043064a184c4b58026864b10e40d784cf09b6137c26684090c3a0c44323833f0b2a0ab41d9834b02720c940ec43b38bb6009c192ca910ed90c8e1a586bb02660ade09887b8855b1da439b8837057208fc52386da818b0ab406242b596560582156c49f03d20a1e22a853284fb0dd41a7827d1476103c1e08496818f00f44d340c583d20314204849f0086031a0d1c34f06ea235419d823904660c5436740c78c26194c28b81fd130e009a062c1e9093e031c0d18287018a0582143c0c70346070e0f481c1893e14cc4b481c083470c44075833b06ea0cfc07e861d03d2127c296851505da1d343988837047e070c12d85a70da1031e0f4849f049e14cc22a849f0a6625a40218439062218740e080eb01fa04040d181af06760cfc4c38a3d07260dd40728211018e0a1c04881530d090a1e188874d0e6208fc48486d0850710e408641c1893e010c23f88c3083a0efc01341a3893e25a421c831101d603f40d7833b067e0dd44c381a303fa04320d1c0eb0c3a0b041dd81c1038e0e6406381530e9a0ad43984153849a09c40a98346818f1da415b8736812326d435d408d8c3a0c441c98647050a2aa2042c1a3010a1d2426f80f301fa1c2c3e281e9093e230c0b08969049e14cc0fe8651018e10d2042c08101e6197c0f987e10f8a1c2c048877900970ba40c781e9093e25a40fe808d099a20bc02586490c0a1ed42ca8085004d023624f81e903fa25a4174824f0a66115408680270c0a176430785d30c8611e4362859502021a0433a808d050e0aba048c0910a162b5a042c2b3055a021405f828d05161f9c0b04191893e010a040c0f3000e1e340c8828301020b9e3a782e70e9e063c1d38409057e0bce4b8877c8103001c3c680f303221d3c141808105cf1cd4169c4df03d2127c169881e8103001c0c8874f050602043c282a10c3a283c1b7877d09ea04c2170c74f0afe09ea040c0070f1a03cc0c8828303d2127c39c80778a2a063c3a7857b0102102415f877d06de01da040c57b0c4a16f412d808085a722d4151c5150f0a0b9c1b78b370ef9020630e87890c8e143c2a280810dae0c7c5644283800e1e340798a630f1d096e27d841e832303cc003878d0322096c4ad82a1074e0a0a150c7850812184c328899b12a10a0e39a84df046b001c11a878c84b7064407980070f1a096c266895b0f0a266c13dc3e70701096e003878d01e6064411ac1e9093e1e04378895b0f0a25a4299844508961154013899b0bb20f9c47884768323001c3c681a30f1d) (q (ReplayFast.packedGroup 6 0x405e802f8f2601bc1ba8075005e1d9402183ad011a1cc2021c02f00de0dd403a8043081202341b582bf0ea1010e037807506d60dd401787510f261d9424f81e900b6085c188861d067e03ac0ad8133018a031c0b0402f80ea127c0f4806f06d61e4c02d800108de014c021802f12d20244204808d014502461d0817280a701d424f81e900de0dac1ba805b042e014c2048613011a024419f82fb062602cc0218991000a221448f864f0ca200bc4b48137049609ac0b0896b01be14cc239899d0415037e336834d0d361c12059c95b0f3215cc0da409180ea01bc02984090c26127c0f4836b00b603ac048891f04d60582048c49f0df21bd43ca81c3099e136c0134053812201d424f805b042e0c4419f80eb0df2031403a806f093e016c10b8311067e03ac37c80910c3a07a41b586f70386137c51c8a3102c21cdc08685f90f32014c08981250d6221b2048c075093e01bc1b5879300b6085c38787c90fca1e9405984090c260c144c8809101d60cfc06f84730416177c2c3865081bf07a4296851511c502460f4849f12d20242059c79300de01d41b587a503d2127c3e4870f12d21f9402d821706220cfc07580918df2020426d80f280eb01bc1ba879300b6085c000846f0e5e1c5403a83a1075a068410e874280eb0004037836b0e360dd438a805b00ea10243098305070a1c7c371891f0dfe1944329824904da09ac2d985b50a2e204c2b0834d0e460f8c24d83f280eb000403783750e2a1e4c39780910e26016c10b846f062201d419f409189be078c000806f06ea2794112406f80021e4c0c28409016604c4046805b042e01bc0488919057e1092048c05b042e1e4c0c2840901660004098806f011a11bc06f406f811a184c3e487e50eca02443d283051322283c3eb80ff099e001402b83890ca204dc03740918e960bdc4d080eb012221c409988ac82631cbc38a81b70e26078c26f813081670614204879300b6000423780b303d2127c04681870346010c01789690147028c06fc3ad0342037a051c6ff0c261f243a587a501460ea41828005123e1dec1c4813704da222c49c41a3830a02cc0c38409011a016c10b83390682179418a831314d20adc0028133034604944a141a383d2127c33780eb0df20004237812f003e2112048c0910e95061e24f879300b6085c000846f1232268407586f9038613343a181a7034102ce0c284090f26016c10b800108de1cbc0c3871b01660eb40d089d10e8502ce182871f0dc6184c19c831506261b7c00f8349000a0e2437f80b2830f000438f87930e5e1b8c0c284090c26016c10b830f1232268442d83ad01d61c5c38981e309be0bd40ce80870116009a0c2c79300b6085c000831102ae0ce43978173873e05ca0b7c1850105055e188816e817f299c34240938ef2024c3a44081893e040202dc46f000e004c040805b0f26055c1ba80be81ff184c32881e9093e25a437f808d0fca1f24387853308a2111c0e180f112e21e94182891f058e03fa0b9c08d0e95055e2378013119e02020a9c3a906720cec207803d045a188a050c30f148a0cf412282310c46052c3d4846b0142206209cc39d04820ce2022c045142904c650789e50e45040637c81c2817f020400980bf0eca04044ad84408203004c32e40f3893e00bc07940a385d60b74051402f820200ba079c6bb0146176c18483070ca219ac4b740bf802600040b9405b80021e4438c849f09ba07a43c086f103fa016a058c46b0296124a049c6b100d5020600080130101024609286e0810305cc3c981a880b7181c3298517050e009a009c00101e6020400980bf00b6063c0d08091012625c43d0837504d202c41d08130816309a405881318f66184c182891f1322015c06083890ca60a2c074c17b04a20f9436386a681630c4435f409392e21e841ba818f0eee0eac435823303460bec18a812f006a0d24124857504fd02463b080b10f4203a43bb82e303b603f445087070f821f74049895901f2056c04886bb02721b344b0805481d303a43b040b18ec203f40ed80b111421f4c019c18f02620e843d9861303b61c1c3e0862500661944266819703a606740bd8087011610d2098c30f0c4a06bc48c803d025e038c2bc85fd162a179c318803281630dac187877712da216a02dc0bf002602043a383ad00b602961a78375147610da02dc013010202fc0798001026202c402d40938fa6054c0ab892d04e1016e3b082e300b61e82030c50f0125016e3e087dd034a018402d86bb030e176c05241a584e2092440986ef0fa5061e3e087dd0d760c1c45f86ef02a7265c0c340b18e8e0eb4187836b035e24641c68211041e0d840e5835d0c4a054c1dc80b105b607fc01985ff087e18c431c859282a70eb430e8399162a06942478647038a1582098c7610eee03a654186ef11021f4a05fc01300021fbc47e802280270204079800100260eb40d080bf011a037e1d686e70e761d044b283a10812184c0f4849f0dfe19444b480df0e6e0c14002891f026e015c1c482c704120a340be86990d361a7c335839711d6040415a40df92e20dac1d0862513a200ca05fc0810026021407940a7861e0cf411c8229135e242c0a5846b0f52028607482d7149102161d68085011b137c07e804b83d2127c025408583e61d22009c08501e6020405081e9093e004c07e84df0097) (ReplayFast.packedGroup 6 0xa6c36e81ef085e025c059407786e601da09bc44300b712844748722805300a43b280690d4a1fca014c05b00d200a43b186070227067c32885c10be100a60348a8b08761a943e2870b005102fe0a488108053181c2cb88e50c4e00a426a810b01ee1b0449580be80b701a402d87f30d4a1d9202dc06900b6044c3b18131894a17ca089c05b0d4a181c33c82ed02a201a43c787490ca228443bc82410752259c0cf806b0b2a170c2e088611306154c1bf87d5079a098c251886480b701a402d87630e9e1c542f9808d89421d644ae83690119016e35280690e5a01a43c787e10f8a181c33c8a110c4e067c47287490ef2044c02d84d502360ea44c287a313120d2a092c1b3012e1b72089c78f0ef21ed40498a9080d301a42bd8013109a04c4034811312e21e940ee81248263044c092810300d204c44008a4f033d04c64b88068824b01a43d683750f22280c11b8a110ecd044e034811314461cba089c0690af61eb41bc8a11033e1c5c2ca88aa822316b42d28544821b153c49a85ad0b4a0042082c5751099040611386a104a1014e0eb805280d3004c493806881d3264448f805707120304329820901d103ce10f89d681bf16a42f140c38032004455c40a585da24fa018c6130ca216d42b480a50062167c3ff40b985fa177a034c06901be03cc2b686a9042e154405c83cd0f9e030c2d989170fad03fe4be897a81e701a43b280df0f2203cc237856d12ba1f5c20684a30ad2019c45883e3042e292c1f840f385da0dac0c640df80d21d9439780df05da1eb42b683710f4a230450286bc81bf01a4346879080d3181c06f80d50dd61d543ad80f30e9e18ac27284d50b2e01a40cf40e781ce013c40d40f3833e16542ce892904821d32078c38704120942071c5950189037e06a871501be067c2ca89290f5a085c1b888c10ea1037e346874e81ab0bb4063c6070ca2067c2d985950b8203162b684ed125102fe193859712e900a61968223005102f61888138816714140d94035861e0d741b081cb01ba26bc4f58157075a0ee409782cf006a09e203fca1300fd029630986510712194c2e7817b0376114c22484348147187425d8b14812308fc11686dc811b0c3c0a480cd146e200a042c8f900eb0c3c573891b11320334570826300e902061d08157109e009203bc30f0292033403b88710c1101de1878149019a22bc573887100eb047c08783ca80df0eac22c8af70675016e3bc8aab0e91012e10b866880672c540ab8b1f01c600f41e5402584762ba200fc4570175004e00f803308de001c3c6805b0fe20e843d9861300021cac1d689330e8e004c012876100961ddc3e087dd0ca601bc3d08971022101be07e8613060a26441c4805702f60f9414682a90d9a0674273822680b7007c000806f0f42016c088406f803e11bc003878d0066000439580d5073e1ecc0c786070f821f74182800513220e243158629026e12d427289ac80b7007c012876108de001c3c68375006603540c7830f04760e3c1c689a08067007c012876108de001c3c6800100661fc4009821702220dd4052891911aa055c19c87a108120c540978575155e284a019c01f004a1d8423780070f1a000406a80a50221009600f80010222007c000872b08de001c3c6802500961ddc134805b0fe20e841d684090e8e068407e89530fa600cc13087a080b711bc003801f0f1a0094025877701aa167451f405383ca1a12025c3ab075203543f84025803e0094017c9070fdd009600f802508de001c3c6821712321e841348a030fe224a42b685a30b522b1401784090c26010e48f87c30ca100be30d8311162a0714264855b147a0e6416b8212804b11bc00f80130fe2181c4e5801f08de004c3f88025081203540c78607000e1e343e087dd00860e340d7802e8087007c3bb846f00261fc4012840901aa063c30380070f1a1f043ee822d123200be3d0830511ca18a427284d513120012012c01f08de004c3f8860713960092013c2310a9d009600f8777003e11bc00987f101aa1ac4003878d031e0e34548401f88de001c00f884708de001c00f805b042e00943a780270b2a2082013c00108de001c00f871903d2127c3c98791004a0b9c0138735005e115403b8530805f00042378007003e1c640f4849f0f261e44012874f05ce00bc26681fd12d21e1c3c086f103b2146439c82e10f0900be29689e50545009e169874e804b0004237800700b6007c3c987910e32127c0f487870f021bc40128735004e1e0c1d382210432102430986510dfe25a40178a31054100be24f80f1144a19dc347838907160c1416280be804f007c23780070f261e44000871912b61e144cd8235099a09ea012c49f01fa137c080401f8f2600bc021849d010a07cc02d8217004a00bc0218001067e0c4417d896706820d9c0f48191093e1f144cf87a30f6a007c309808d13220d2c1a4838912d2081409b8676804b1e4c0178043093a009c0428024804f127c2f9402580a603ac02d802f0086009c0f48191093e1f143f087630e9201ac101886306ce1e8c02584cf09b6056c0b08137004a19ac360860f0d85014e0468042804f010c0178793093a021402d802f008600040f4819104d2127c10b896701d61be404084cf09b6014c0f987c50f6a184c013405380b600bc0218001042e1e4c24e826912ce03ac08280808087))) (q (ReplayFast.packedGroup 6 0x1e600980690052016c0188039003e01be3d1872d0e9207d428383a700de0bf41d3861d065203ac33d81868073241c03c8039006200a403480130f6a1cb43a483050c2607d42838651013a0eb408d87f4807300c402d8013005201a403c89070e5a1d240fa8507074e00e4596809b0d62131c0924039874e141c0fa861d0622237408d80390726191c33d833f012e0264108863680f3016c034801f0f4500e61d3861d0622046c32381b3067e06b401c82b9030211b404f403180f200c404480bf0be6013e25080050f56013c0db83e70efe14541654005860a184c00280c1019620f435386730712036409e404f8e3a1d4c3d585490b8e070c027808a81970c1430980f1123d02fe48380308113007c018c07900b601a43d187b50e161f143f083050c2600c448f8005070e0e240608651041203642c4817b04a21a8435188350cca089c581828f0112139c083819c806301a402d87a300f21ed430982ed0ca20274182838902f60e1c142800501b2247c0188028813b01a44de878e8063063c0188779075609042d58553057a0aec065809c8063092c12483050fc21f143858031157501e6014806900f217cc2f884a10ace007c0438931011b1c6437987850e9e206c2e381c30117096433040878ace158c250861d06220e8404381a30e4608ec4c181c5122d021e36a808c803f17c42b3805b003d01e602d80690f4624c403480290f1e0e84396818f0026021c03c8778810f01a402d87a300521e3c1d0806f01560bb418884390c3a004c043808b03aa03cc05f80eb05f20cfa05fc7c50e16187405f80db032e063404484cd09ae191c2ca81c50da625fc1fd85c881b70c24230813b01b503ce0dd81b900aa0d2a043c3a1062218740ef8087017e03ac19f821705ca0aac2ca82850c8e0e642668175033102fe30e819d032a13340ba8647073216541fa408b8f8a1c2c3d184390d0a03d41d0872d030a1e8c045856912ba1f52045c97f011502ae2dc824d1331022e3e2870b08720e0c29280ab0d5e02fc04580f304ed022e201859f01160a4415840f3887219c435c868513da0a0c202845f12961a1c23e84af0bbe0f3c4da40bf89ae139c141401f8e36007c3a840a38872146c0de834b068e176c18386510b6a040203cc3110c3a22e4356810f15ee13cc14b817e80df1d8c39681850f1d016e02d806f00f2028c07b80bb031617cc30982ff0402201423886530ca20e1c1c485df0b6a081c0dd84b702fa1a7428e40bb81ee01a43da870b0f8a184c17f88050402194c1c383890216081c05d40a3805201a4051845d031617cc44d86130942194c28a819081471d2444d878e810315c443f407980b6028c037802900d2004c0408749113607d428383a70f1e047c07581ad03060db412f81a700f221ea051c0a3017e062c2f9835b0c2612842b185670ca225443ac40bf814601bc02d802900d21ed43b1870b0f8a1d24309889b0f1e080417f821b04460e2432980f7017706ec49e40a380de016c014806900260c5c30e80a3017e159c2b2816f0e621bb43ac83b7076a07d428383a7017618cc03085e708ae020c2618540817f18741c187630e161f143f087491136141c1d3878f0c6603cc0308779085e12c42a3406f80b601a403780bf03921ed403b875d0f1d07261ad818b0aca184c329851500ee1d740c8c78502921a2205fc05b00de06442f985f1031612842b38613017e1d620c8c06f0f6a1d7402d80690f1e0da4042405b80d2064402d81a2836b08ac0da41c780e22a2a0d3c317034d070e2bb88c4838301c454441b78bda2cda04bc3a3012d06d618c838e83530c644b9417180e217ca005c00b02e1069e52284c0834b0dcc399418586e61e720b4c571145905161d48aac826f01c4352410989fe2b32051c06f0052004c03481910be218741a187c50e161d8c3a4850711360e9c3c780f301461de2079c70d0d6205a426388d881470bb407b821f0f5e201c54c827302160c04129406f81e600a4034806f00b60514040c36d062e004c2f98137076e0ed452280bb03e201e4477405b80d21cb402d85f280df01a40d1806f0ace15943ac80810e9e042419481490bb62042040c369010101be0c787630ad21f540378109030a0cb2037c3170f1e01bc1d080a283471cb40d0c5670e2903ce014819101e601a42f8814482e70e84538414586da05cc3ce814482e70e840a2c78f0212047e19481730f9d01be3bc806f0f1d03ce01481a100d203cc2f883170c3a1de4037878f02120cb419482170bba1ab42d584cd12f211f2037c36900dd03ce0d0818f00d203cc2f880a3952a047c0a283b506d2213c0ab82a7062e1c343fd80a2834301a41d083a501e61de40cdc6a50e9903ce03485f10ec603cc3c7419180d217c4396416f8c3a159c398850715960e9c030863302dd03de07b83030651007e37b80130be2158c2b2801f0f31062e45485f0828b0c5c30e83a1147a0da454a8393109e29b40ab811f042210440c581450f950636273808b0335061e519864681330a7414f84c70dba02642174185842e087c4c185ab0ef100a603481130fe604c408980290e5e01a43f980130e2217c42b185650fae007e03d881b07ce0ffc12e88ff003d044e303811300d200a4059c0b3033d05ce2d98164827315c42a740b38ae22b4204bc6b10e1a29941c989c7052a) (q (ReplayFast.packedGroup 6 0x12e00f878a808f00a4039872f00961c5438c807100d21ca44b885750bf6196438d871f0dc601942868713008e2332039c719009601c4034872903621c6c037c60708c60702032c3951111012e38c826900961cbc1af807100d21ca417689270e561eb4416806f0ad21c8c32b8a1700c901be2b6806f0b6603142ad862f0b52168c1a8807280df279c03785c880e7203c434406f8e4616541ea404b8e3201c406a4029803e00a402587eb0e5a0da441c87a30bda0004091806f132a1fca037c70d0246003c3ea85690bda0004312865b00de1d240fa85011326150a037c6250cb6181c17685ed0fc21f1405588db0ca214542da806f0b3616743bc8a910f6a0c1448f8387080e0e22037c62d0b9e1334222853e80970ddc394837700961cbc2b6882d00de118c44486310c72179c197892880df018419a8331004e212c2a885a90c5e105c2f3404b86d60ddc1ba8715087a0352014c01f009600a43d687eb0f46048c2f6800100de1fcc27f880b090e179459d833c80df00a400f87ad0fd6048c02587a30bda1c344638b3b08ce202c26682550c01018609581170dbd012e04280288063048c06640298f5a1cb2012c4231359007e01880250096105400f4025803e2604012878f00d217b43be8971004a1e3c03485ed0efa007c01480610f1900a6012878f124e00a2025c01f1302012a02dc25f06c9012e012805b00e217b43c7877d12e2007c02d8071004a00a430e804b0e6a1e3c1d386450f1a17b43be806194a624843c2405b804a007c034878f0206018403480290026012c3a48507074e187400f80250f1e040c3b187af0d5a1de2025c01f1302012c00f80fd004a016c038806900c3200408f87a280b71e3c03485ed05e5012e00f8025009612940b889630e9d012e0128029003e012c00f802501fa00a43c7876300661aa44a982170faa16ac4c1404b80d21754038891d0e9e1e344a9899b109900ce3c78af10ec5009600f8981004900c62f48131003d009600f8029004a00cc01887630f46016c02582bf0f69016e01280330f4617b40098525003e00c402d87b5060a184c074405b804a00cc0188763009600a2027c1b70a2a254402c404b8ae208ec58a85bb0a9d00ce01880690bda287c3a84025803e009401480310ec60d9c0a8846f04be00d458f80a6804b00c4014801f00d20dac2ea89d900660eb42078025123100ce4b88761123a1cc2018c9070062007c1348033002617b43d0895b012900ce0188029006617b449387a2806700c400f82ed04d200a4312815108de01a43d1837f00661d241d68507009e1ed43a1861303a2247c32882490b6601843ea88a100961bba027c3110c3a0be40ab403380d2007c4a987d507ce240c0db40318052007c018804f0baa17a401987ef12b61f541f3891d0e920eb455d856f04c60e0403584fb093201ba019c031009e17a43e2870d0e16175c1a1801f05da00a4312815108de00cc3da80730a0e1d0c0e881ef0582099403a877900ae2aec145856900ce016c45040758e1a07bc13283ad061e148429d80b101220cfc0358293042901ce02785e9003e00a4018874912a61f541f389a30caa01be59d889e80670c3c019404f803e04c40098031003e0bb413480290c4a0544237870d009e1ed4309806f0e920eb4283874303a207bc13286510b6601843ea88a10dde03ac10b896680df00c402787b50c26007c4a987d50ca216cc2b7891680b7289435080fe809f00c4009830f0052007c019c61d074200cc02d87490a0e013c323406187ce158202dc61d031e254c3ea83e7134619540bf805b0c86191c2818537085e1a242c8835880b718740e2858f085e16bc4e18560809f28cc28f825a80670e8430e830f02a211bc01982f9162a0cfc2358469025e28cc4f740338c3a141c53280610c6610ba018c343003e00a42f7806906d6175c2e885d500661ed44ec87df00621f4c0f4849f123a25a439f83ad035e0e240758ad902b500ce1b58ae7074221840194029805201c42f685e9009e1e3c3be805b12e21d3a02dc029009e01c42f6877d0bd21e3c3c8801f02a209a41768a110ece29dc2ca8929042e090c1178a8113461b5a027c04f005217b42f487a30f4a28443b48a770b2a289a027c0290bd21f343f985d10bae11bc33c8749009e1ed4508877907520e2402b8a770c5605d41428595099a09040a289830aa622ec1f0404f8f9a00a42f485d10fe619e43a48a110ef2024c01c809111a100e60a58b188063007c1b584a30ad2019c052401f803e01c42f685e9006200e43c78a090ef900e6018801f0bd217b401c868d0f4500e6018801f0bd223e4018837700e900c600f85ed0e3601c438c85e90e5a0dac02789d90e5600e4018404f809e007c03887190bda1c6c2f4872d06d61cbc1878a450ba2016c50881530e2d013e00f80710e3217b438d85e90e5a0dac39785d1009e016a01cc81d0e260eb401c405b8cf21c4a027c39f0073059c0d74031837e1cb200fc029006200e402d806f0be6013c00f406f80d21cb43a48763034a02ec3c7405b807200c402d802900d2004c237806f00f2022422e85f30be207d428384a1010e02344e2813305fa158c1d388c10652085c07581ad02da05ac0c1837d00e601ec43386b28113004c034802900b600c401c806f0e26141c1d385f30be212842b1827b0e45) (ReplayFast.packedGroup 6 0x16403c835f00921ed404f878505fe2524194873f01d62242047c659109a13fc4ef82cd0a9501e60158059000a01d43da86130f9a15b4021809f0f3101d62318b1480df007c0374059800a00ac4938059003e1fa44a083e3081901be3c58071000d01ae2f680ae80b3007c3e84007800e1e2a029c817063e0f02024c463085900e60258071000e01a44ec836f0f3d00ae03787f300721e8c015878f003e073c17e806a805701bc01c87a30fe6181c2f6800500f202fc03a87eb0ca2236c13487d50fc21c2c3e2819f11ca160c21184b305aa1b0411385b90146171405485c10b8619f4345805300c60324024805907de00ac047407980de00e43d180a5039e02ec3c782fd00f102ee03780390f4602fc3bc80a5039e00140a8837f017a1ed4182807980de00e43d187f300d717b4300403980de1fcc3f0800500d61e3c01c80250f6900e603787f3017e1de400f87eb00f21d24358812700721b741ef8aa111a501e603787f300d61e3c002894913fe1ed43f7831700e501ae03787f300f208ec1b3830f06720cf40da806b0e9213a43f5812b022e1b7203cc06f0fe61f84002876300f21ed405d80bf0ef203043a48097004a1e3a060c06f0fe61f5400280670fc200943c78059800a076c231806f0fe61f54386819f11ca165426689df0112121c1e6802701d6158c0ac8133104a124c1f1851507de170c02c40bf80de026e50887f2812f0c3c5034079800a01bc3b187f30c0e1f8438587c5062e02ec03c878f00e201cc3f786510136025c0cf4079862e001403787d500e61fbc03c877904de2a4203cc00500de1f5418b80730fde12a44ea807901d61d2401c839f1676202203cc00503b601bc3f982e30faa019c3f0870b0f8a03e40af816101ae02fa039c46300f229f403940bf833e23942cc84d90b42064c3628675043209c410482aa817701bc03240b3904627aa052c5ed00eb044c3f9406f939a01bc0028151003e1fb4052857b0c2e24343d284630bf6028429a8075015702bc3da40a580de1d9403787d7013e001204bc58309a102560958117003901be03789cc804b252417f80710c0e1e9c01240938c420f72037c093000a054404a80970af6185c05287b5129201bc3cd8795004902962bd8535105a185c050807580ea0c7c18e83c08143118c4068a2b0bf5025e04a80970f6a027609a8200804b0bfc03886070712236c402819f10e606ec25b80ef0049025e049800502a20254190835f062e20b403ac4630bce187c03a85370e4102560498607012a15ec30b80970f6a287c021877c812f287c2bd86170efa17b404b86070a6a19442d98a4d0dae119c08c4095800a02743da80a10c0e02543a8856d008717b4021409585da027c04a8798813f0bb42b680670ad2027c45840a1800a05443e687850e9e2a1c03385690ada2a0404fc275042e0924464409d8126001404e815106be15b404f80a114221d32050c56d013e0bb450880950ed1027e188824115221544240848300ea179a04ec093062e1f343ab80978c3e188403a84fd0a89024e049809700e2001a04bc093012e007c348878a81332b7c3d040978126001404c801f0fa21e2c3f4875f13aa03ac04b836b0141026600f87d10f161fa43af806703d212a404c836b017a1dd417189b28127001404f87b5012601c417f80690fa202743af857b12e21e7c0fb8775046e04342348600813f024c0388069013e15ec4b8879f01161d145088775046e1734086409f80e201a43af807100d21f4404ec2ed038e15a42d980e3033d026e50e892b01de2442049c0930af6007c42a878a8127024c0468099803e025e3cf82ed012b17b40634093803e1f343c54091803e1e7a046c01f0ebd022e07d8800810b0214243408991da20aa043c5011052021624288ed022a0f1a039c4f1072100a62be884a800b011c01480730f1e021c04687630e5a01c400084ff0112021404887a3000a1ed2042c047011a1d8c396807300521e3c0388001010e13fc0448085042e0c7404587a3119a09243dd8215053a16fc2b88a4c811b011c396807300521e3c0388001010e13fc0448203010a1c2c3e2821f0ef216ac046885d0f6a1d2430982ff00ae0e2406086510b120a3c0bc892b0d55021e043804701661fca048c047010a085c396836d04ae06a2044c08910161b72046c61d1601021601480470f1e024402380290f1e2b94023872d00e600a43c780710002023427f808481130f7c044408d808e00a43c7808d012323043d1408d884e021a045c14904be0e6a044c1210919021e02387f300521e3c3968071000201cc23787e10e161f143b180870e9204740e78828810f181c038819f0c56136432884230b0607e43604085862e01e623188e713bd010602083c680e7011c032c01f0fd5011e0238a2300ca00a4023807300e2000450480790ea220b432c806f0ec901e603980710002249c0398071000201e455087a5105a14dc4e2813308c6124a03cc071000201e43d68711101611bc558846313be03ac0908163078e1ebc249877b0a3e08bc4df892880f301c423188890f5a058c46b40758bc2187c31083dd090901ce039874f000220b432c8a87018e1e42039c5ed13761df2032c04700ca01c4000806900e6249c3f6407380e201a4000807314461d7a039c60700e201a43de87d90e06149427540658052)))) (q (q (ReplayFast.packedGroup 6 0x118c5674065800a0194033800500aa0194035c1a10ac61b94034406586b6001202ec46300b9018600285e90be2019438c80550dca01ac007865704620182035c0670009019600285e900ca17c2034c6570fee14d41158a9c80cb001403283e700cf1594391406580aa1c6c41281331389016600285e900ca1c6403380590e3617c42b189f480b3019c02c8055101a118c0a684bf1419019e1f3805880cb016402a86e500c7118c1f38875101a073429184c5097e0176492808880b31cac39187010009015600f8728809f12841668728805717bc0154045870e0b14328403b89fe121201ac657046209141e04033938a0554400402d894a127c3f7402590fa16a42a64007800a17a400080130e5100160168007005600143d1846f0bda073c2e34005805a00940158007157a00cc3bc8005006a142435a8848800b00ac0168025000e0f5c019877900761e3c00283af0e92277410b8a0d15aa22da01dc5ab0482154a019c02b000a001c012802d08de1894153803b0f1e00d427b8ab5146603ec52b8032807700ac012802d08de0c3c01a85090d6a073c2f34035800e283401640258056001c3f9802500b21e8a012c02b0fe6001401a87ef005a1f84003803b0f1e27fc01287490f6a0c5c23781cf141a29ec53e8ad2807700b400383d700561fcc23781cf141a122426681170c5a2cec2ca8552806b00b4015800707ae00d43c7803b0ef20904168403b805600d43c78007005a00ec3f94035800e00ac01683d70e1a001401a877905a2090c11782170dba277423380870e9100ee2ce862d099a1fdc2338b3b0cad00e61eb857d0476154201ac02b013500b6032802b800e00140a8802d005600ec01a8105008900d6003802d006a15fc5424035800e00b42bf802b007600140a883e7014100ae0168007112615fc025807100d200aa016c007000a05440168039008a00e400380350fbd00e6016804f007201ba027c007003e1e7c2b9804e805b00b449d8006809323b424283d3158500b60168007009201543c8807100d21fb4467800502a2017202ac005005a001c0a8804915c6243403480450fd901260168007000a054400f80490fd900b6003800502a20154016806f119e017601a837a805b001c002815100aa2b8c022800700aa2b8c016879f00b317b446d8515036d0156003800502a20154024c46314fe15cc45283e710ea0124050826702962b0202ac055000e012c04e87b501ce257202ac1eb000d01261fe83f901a201f429e83d0808b0f9c514403983f6001a01ac5730fb500b603485ed013100ae01d89f70f3d002600f8774800f001400387c50e161f843ea80350f1e01c400487b50c260bfc01587ef03d212a41c480570dfe1944329805d009216241628517113a14cc0168207040100b633b866b09c21b02015c007005600b44ca80eb006a1e3c4918009800e00140a8802b006a002401680390c3a228c27b8a330fc500e630e846309fe265432388ed1466147c3b9825b025900260028007006a1e3c03887d50e161f1401580390f6a184c17f80450fde07a4254838900ae1bfc328865300ba16241628517009201543bc8009075e081c4ee874880ab0a9c14583b1031e19da024c0ef01b2056a022c0390f6a184c01684630056001400380350f1e01c40a884ff132a23b40228779075e04b406e894e808b001c015802d09fe0b344ca80eb00721ed423180350f1e01c43d78763015e2b3c3d14039800e1f54002802b074e1d240ed80350f1e03ec01c87ef0952058403184d30c3a01c43f0870b0f8a012445a87f90cbe146426682a503b100e6002800700560e9c0168463006a054427f899511da04b418f8072806b001c015806b00aa011401a846300721e8c2f6823b0156187418888a3067e22dc2418ad4806b011402a806b0056001c00281510fd6004c2f680350f460c4412f83670f5227aa022c00700aa01ac3f7800503d21f543f0870b0f8a00ac0a88763005a019c3da8059008a1de44c68a3080b311bc3128749156a0162033c4630c3a0c444518a7d116d015600280070faa01ac3f784a903d200ac3f0870b0f8a0e841d583ad0f6a1de43a4861300f201143b180750f4617b448f8651049216cc40a404580aa184c25481e900ce0b8c51880f903c2057c07688450089015630981770a3201541c44045808a04fc144868f070e0c2c3324079800e00ac1d68749074201ac3ea800502a21fac009803512a61d8a03ac367014e03ac095811702b61b74099887080d700ac003870d000a0544035801f0fd6073c27f84850c660b341ee82df0a3e1bec0728492806b17b43d1825f06ce00d4053406b800e00ac00f87eb039e13fc4ca82cd0666179a02cc1291649012655187ee80730c3c1b380b2805b0194003c02b000a05440248007005a118c0828a2106de28a42ba853500a61ed4309803900e201640f481c10ca2194c3cc85b30a2a12a445a8a4d092613341e080dd111101660e087a080a711ec029403980d61df2016ca1f0091001e024802b005a00e42f68069020a001a016c04900560dd4301823b005a24a449b863b007e0d02024c02b000a054402c8759003e1d7c231808f0ec212a422780750e9e0d7c03880490f6a184c50c856d0f5a1454249865106aa0cda03ac02b00b2007c3af846300ea1f343da806b0ea10166015800502a2) (q (ReplayFast.packedGroup 6 0x2ba00bc6190d05005602a85e6801b01b400b400987b204ac244400380f2007c3ba8a0d07ae001400487690bd6000c52a819a80071334001877b0b2a18b2001c01f0eea01143b5861d000a17bc00480030ece05cc00a803d0c8e027403b800d0ee202dc0ab802906fd00f60018767000a13dc03085090bc61c043b883d715aa01d405b4015808a1dac0018767062205cc0028123067e08c40208701002a1dc2001c03d000a01ac2b185650ace1dc43a680030c72011a01ec0450ed6187402b808d00121da400288270c821c043b884f70bd6295c01e85f080af015c03cc0770ee1015e04e84f708ca1fda022c00500121da418285eb0692022c02280570b6a082414786ab0d461a94065405b863a179a01cc0110bcd005e23180aa8013001400b80710d4a007c3ba846300120c5c53e80090e9a00e41da85bf02c900e600f877500120c5c3a680390c4201542f1857104be016c2a685510862037425e4039803e1dd4567874c800f0db42b8825f000e069c25e80ce801300243a680bd0072005c002807100f217cc00284ad0ee2118c01880b480f3005c03c80048073005c3bd80390ee21dac50684cd10e500e600280710175005e01c8771003e1dd43b380050bd2005c05d80bd80161c5a05dc4ad0be5005e002874d002e29ac38b40b7846226a201cc01f0eea1d9c01c801d0e9902d605180b500c2142427b85e3139e0c6c36780b707be122205bc0050242298c38b40b5890e1214059c03f0bcd02b6286808481570f9c43a880d00df0734037409d8b46037a020c0a700c20104246400b86da002c12f883e801702740a4836d06ae002c51a409d82920d8a01fc03f01390286050832c811f119c04740a9854e0ec2053c0611015021e08b812b010d02561b98094811b01843204077814a0012036c3e711e5017e232806d0fed012e18785e6807b158c2b3854d0eb201241eb80768023029c008803d0096017c002404b809608ec04640a7807a004430e82170402029a039c43900e5029e00f87b080bf09a402f409f84be1ea203ec5650eb100f6002803d0022017e00f89070ebd00f6008861b0c32007c02f85a90271004603e86190c360f742a98011013e029c00d40118c3618642f0803d00221424245409f813e029e28482cc813f186c30c809e80fb18d416640198032006c008807c813f006403e40978036091a04ac23b01a500d62b7803507ae195c00783fd07f208ec122812314b9024e2b78002808b184c022408b8bda2c3a03bc5250a2101be29285228003147c000406d89e20002032c4fd0001018e280800080c313fc000404d8b46000a024c5a902b9011e2bb804c8063178430c861b009100be11b8138805b1564489858b0a9900764838004802f0c3c009c369006100060158001005e1d82000c001002617bc02340138fde0004395801300e217ac3c680770f41004e000809e800f0c6c0a04001800e007c3f4802b0fde000400b87d3002615943c6809710661e8200bc001046e00a2009c7ef00de1f4a003c747000e1e34009808b0f41004e003878d00561fbc12f815102e20d6c3cb856310ad001e00f87e900561fbc0a88062800301943c6800704761d84032878d00561fbc000872b000e29ac3e98013003e1fa404a8b0b07ae21da003c02b0fde005c3d080070ace15943b088e90fa5001e01587ef00021cac00387e9005a17da003c777000e004c032878d0b3a0254036862c802f00ac3f785eb0be200ac3f785670aca1d843e98657003a1a5a009c02b0fde0004395801310761f4a009c0650f1a005c585802b0fde004c2bb884b00c1000601587ef0bd20002032c065000a05c447e87e90f2e118c1eb848901d60cb410b865680f70f5c03d8029045608f443c8092803b1fa4250801d11fa1fa2052c56506b500d601a8075822e003a003c005000e004e4838760800f004c3c6823b00261e34052815106e601d419e8123000d01d6009878d014a0c3c03a87a0814b007c3f480130f1a018e01180630f2d0126084804881470c642f340a181d6198a009c02b00261fbc09b87608027004c01587f10fde01c42b885f10142159453c40a18be2158c2b285a30fa60424026409f80021caa030c01f0fd100763e989970386206c03083db04b20072009c0130fd101a60918888809b01340344063809a018a02ec04d00b901060268040810b01340424089809a0222007c04d001d00560268014813b01344db409b809a0f1a04cc04d0821024e026886c811f01341e54087809a102a03ec04d00761b7c205841108260144000808f00f900ee026840b0822104c0a880870dc200ac217803b0045021e026801f0dfa021c36b83cb154220aa043c08702e20012043c0050642007c37e8151010e1f1a047c52502120162043c04d078e0f2c043812d091100ee02686df078e0f2c25287c700761bf2028c5e90009013605b80b5015a0144026801f104a210203ec01f0df9004e038801280f312ac0b840758bd60002039c60d0bd618a43158423060a0d241c48387096a0b0c1048585044e1a84352825080df01c42b285f080d701c42f8406580e20002030c46b02861252027c005009e008a02cc3c90036004400c83c70796121202ac61f0125013e00285e90be2015402c806509fe018400281a100d61c8c027806680d713fc03540658e5e181c1a9806480cf) (ReplayFast.packedGroup 5 0x743a8403b8bd217c42f98567086500be03b81230ae214d41b980bf012a00b601d833c800700c40688719019a033c00180890f0a0294068400393fe00b4065874f007e000c017402d81a200b43c2856b0ff900c60028031006b008c01a80268113017c0498035000501be037849080770c4c04d401f88ca1512004c3150419001e044815106260c5401d8245003e001c1ef85510ac6179400285f70012009a044c043006300c402b407b8aca1f5c2b38765011201ec01940898aca1f5c2b387650e5e031c021865704761e42043c0cb111100fe01f869280df01bc24a4085831e02a203fc18f0311019628680c8805317b4014403d801600f2031c62107d5009e256802680bb021c2184043800a05c400f805d000d00ce00f8007800a17a42f880070c0e00142f4819f0b821942003c00500861ec400e875f00c61e2c019804f000e1e7c466806b0492158c2b288570fa100ce031878b000a007401180331315018e3f6801d0ebe010c3d883a11062013c11d815706ce1e7c00285e90be2008c2b1808b1315010e00289070ebe001430985e90ca216cc2b881650086024202ec4ad004e00b61eb802c806700cc3af88e90f3d0156118884a808f119430d804a807f13e40644027808e1f5c55080470fae05444c58463007e1efc2f5860700aa023404486290be216542b1802680ab0544032803f9316054402a808d007e08c44448151120e0d6c3ac856306ce095c03f4055807e262c23184ab014612140318055100a1eaa01fc15100ba262c23184ab111223b42428089010a00fc359808d019202c400080c314fa25243d540478956262c056801100c2054402340ad8022262c0a88463015a2afc04680a300cb00cc3df405d8956262c23180650ccd011e02e8463111223b4023875680c703ac07d8063111100b62b783e700590346015878e80e301c42f6877c819f28443c840cd80e225da065c11d0191018e03180c9805606aa05bc315022e02da063c01f0fd9031603b80ab0aa500ee01d86de8007044400140c1925e000a04bc2a7012d00be0178002817f05a400140bd8532000a040c081000502ee5488002816f22e400140b5911a000a059c837000502be15385b0815716ac001409f8486000a04ec46313be202c476809a80f715f403d408d80621c62045c3e70aba245c12485b3133101e61d5800280ef09040014075848a15bc441406d80c2191a02bc02b00461e3a023c0e1025901161178002808308dc001403182a200ac3c784ab094a12b43c5878500820f9c03089df111200c423180b3029d0106015878f095a1e14252878b141a2a843c8403d813e097c164402988c6))) (q (ReplayFast.packedGroup 4 0x5200ec7b9004e17d200ac0210e3e001c3c087c5003a005401389630ea90086002804f008600c40278021007e009c0114021800e00c402784ab0042258c2d185a90022019c3a7804701050086003804f09560044033809300921d3c010878480930044231804a806b010c00fc03d002200d405a831904c6011405e801f014500d605580c1007a023c36b831b0071001e01a800680830c841eb856f0cae012402682170142025a01ec0ab018200f4062403f80c2024c02f80490b460162003c031009e00440038756807b02ac0088079016e191c04d8483016500d638f87c50f2a00f410b803511821e0201ec7950bd6195c01385f28053000c002802900f601aa014c003142200f40028029007a001432b80a50f3100f601e82fd15d607b201ec887000900c60018043009d00be03d835a801b00345064029808204dc3a840138c42016a004c56700f9000e0018013001100561b3803c80270c3c0098015009d007604986570ade015403a8077011e012c02e858d015d005601a80048013000c004800b003a1d3a004c08d00ad000e01880030f4a1e44397812308c600a425c84890f6e002400a400f8246003a001ca11000500b609185710a6a0dcc11d8095005a1542001c0050bd2000c018804f024602ec017803f0d4a00140398752807f) (q (ReplayFast.packedGroup 3 0x2600180ab0182004c004890f002a00e2004c0130006007c04080ab012600240354013800600f404080ab012601c400e8004801f014c037400b88ca018c00984b90131000e0028003142200ba001c005000e003c00d80510006002c00ec0090be1000e0018657042e011404f808f13b6296a001c7810005006e0918077152d003e01483c3078a1f143ca87c90bd2181c00d8755001e02e43c0400f800e003c3dc856b06b5006e003802d0f020bf401b40078056001a00ac465011e02d41318045017a006a003c00700421f1438f85e9002a004401a80670eaa008c3c080410039008e00a8049000d0056010871f0086) (ReplayFast.packedGroup 2 0xcc01580050016001c00180a700c2002400884630eae01a4043809d063a0214036800d0002132c249814700fd00362d485a30031002e005800d0075002e001800b000e0024008802d0ae2210c012800f0032168c00b8641010a0192007c4f713c60214043400b800e118c00584b9001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331741 : (runProg 6 (evenMask 217) (s2331741,get4 s2331741 0) p2331741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h51 h56 h58 h63 h107 h108 h114 h115 h122 h160
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u130 := (R Z3330 u207 207)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2331741 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z810 u96 96),(R Z1870 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z190,Z1021,Z2152,Z3380⟩,⟨Z455,(R u57 Z1244 57),Z2368,Z3920⟩,⟨Z628,(R Z1446 u96 96),Z2700,Z4020⟩⟩,⟨⟨(R u1 Z36 1),Z876,(R u37 Z1912 37),(R u121 Z3150 121)⟩,⟨(R u7 Z303 7),Z1067,Z2237,Z3500⟩,⟨Z481,Z1288,(R u107 Z2415 107),Z3947⟩,⟨Z681,Z1533,Z2773,Z4043⟩⟩,⟨⟨(R u65 Z71 65),(R u114 Z908 114),(R u101 (R u71 Z1999 71) 101),(R Z3205 u122 122)⟩,⟨(R u7 Z338 7),Z1129,(R u101 Z2307 101),Z3665⟩,⟨Z522,(R Z1340 u122 122),(R Z2483 u108 108),Z3969⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),(R u56 Z2860 56),Z4089⟩⟩,⟨⟨Z158,(R u115 Z956 115),(R u57 Z2074 57),Z3317⟩,⟨(R u65 Z421 65),(R u56 (R u32 Z1191 32) 56),Z2344,Z3868⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1391 u123 123),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3992⟩,⟨Z773,Z1760,(R u121 Z2940 121),Z4126⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u1 Z823 1),(R u101 Z1889 101),(R u57 Z3110 57)⟩,⟨Z264,Z1025,(R (R Z2167 u108 108) u122 122),Z3386⟩,⟨Z459,(R u57 Z1251 57),Z2372,Z3926⟩,⟨(R Z646 u69 69),(R (R (R Z1470 u30 30) u31 31) u157 157),(R u37 Z2716 37),Z4024⟩⟩,⟨⟨(R u1 Z41 1),Z892,(R u101 Z1934 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z314 7),Z1082,Z2241,Z3519⟩,⟨Z485,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2437,Z3951⟩,⟨Z694,Z1543,(R u114 Z2796 114),Z4052⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z917,(R u56 Z2023 56),(R Z3210 u122 122)⟩,⟨(R Z360 u136 136),(R (R Z1151 u31 31) u151 151),(R u101 Z2320 101),Z3745⟩,⟨(R u107 Z529 107),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R Z2511 u50 50) u51 51),Z3977⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1698 65) 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4099⟩⟩,⟨⟨Z163,Z970,(R u121 (R u107 Z2102 107) 121),Z3321⟩,⟨Z436,(R u56 (R u32 Z1197 32) 56),Z2348,Z3898⟩,⟨Z593,Z1423,(R u56 Z2666 56),Z4000⟩,⟨(R u32 Z777 32),Z1818,(R u63 (R u57 Z3000 57) 63),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u65 Z843 65),(R u101 Z1898 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z284,(R Z1049 u5 5),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3427⟩,⟨Z470,(R u121 Z1268 121),Z2377,Z3936⟩,⟨Z653,Z1494,(R u101 Z2742 101),Z4032⟩⟩,⟨⟨(R Z61 u130 130),(R u114 Z899 114),(R u101 Z1939 101),Z3187⟩,⟨(R u71 Z321 71),(R (R Z1100 u30 30) u150 150),Z2276,Z3525⟩,⟨Z491,Z1317,(R (R Z2460 u64 64) u176 176),Z3960⟩,⟨Z703,(R Z1547 u96 96),(R Z2803 u120 120),Z4056⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z940 u51 51),Z2029,(R (R (R u63 (R Z3233 u31 31) 63) u64 64) u191 191)⟩,⟨(R u71 Z367 71),(R u71 Z1167 71),Z2332,Z3756⟩,⟨Z546,Z1369,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3982⟩,⟨Z758,(R Z1735 u50 50),(R u57 Z2919 57),Z4105⟩⟩,⟨⟨Z180,(R (R Z991 u28 28) u148 148),Z2121,Z3325⟩,⟨Z444,(R u56 (R u32 Z1202 32) 56),Z2356,Z3903⟩,⟨(R Z597 u108 108),Z1430,(R u115 (R u114 Z2677 114) 115),Z4005⟩,⟨Z791,(R Z1842 u164 164),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z865,Z1905,(R u121 Z3136 121)⟩,⟨Z291,Z1056,(R (R u107 Z2222 107) u123 123),Z3445⟩,⟨Z477,(R u121 Z1276 121),(R u63 Z2392 63),Z3942⟩,⟨(R (R Z676 u30 30) u142 142),Z1498,Z2762,Z4038⟩⟩,⟨⟨(R u65 Z67 65),Z904,(R u37 (R u7 Z1973 7) 37),Z3198⟩,⟨(R u71 Z331 71),Z1121,(R u37 Z2294 37),Z3645⟩,⟨Z499,(R Z1336 u122 122),Z2469,Z3964⟩,⟨(R u7 Z716 7),(R (R Z1603 u96 96) u127 127),(R u63 (R u56 Z2815 56) 63),Z4079⟩⟩,⟨⟨Z154,(R u115 Z947 115),(R Z2060 u120 120),Z3302⟩,⟨(R u1 Z398 1),(R u71 Z1174 71),Z2339,Z3774⟩,⟨(R (R Z567 u28 28) u140 140),Z1384,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3987⟩,⟨(R u32 Z768 32),Z1753,(R u57 Z2924 57),Z4114⟩⟩,⟨⟨Z184,Z1017,(R (R Z2140 u58 58) u170 170),Z3351⟩,⟨Z451,(R (R Z1233 u96 96) u120 120),Z2362,Z3908⟩,⟨Z605,Z1440,(R u114 Z2687 114),Z4014⟩,⟨Z802,(R Z1865 u108 108),Z3096,Z802⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z811,(R u37 Z1876 37),(R (R Z3104 u108 108) u122 122)⟩,⟨Z247,Z1022,Z2161,Z3382⟩,⟨Z456,(R u57 Z1245 57),Z2369,Z3921⟩,⟨Z631,Z1447,(R u37 Z2703 37),Z4021⟩⟩,⟨⟨(R u1 Z37 1),Z878,(R u37 Z1913 37),(R Z3155 u127 127)⟩,⟨(R u7 Z304 7),(R Z1072 u69 69),Z2238,Z3501⟩,⟨Z482,Z1296,(R Z2432 u127 127),Z3948⟩,⟨Z682,Z1534,(R u114 Z2784 114),Z4047⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u114 Z909 114),(R u101 (R u71 Z2000 71) 101),(R Z3206 u122 122)⟩,⟨(R u7 Z339 7),(R u7 Z1141 7),(R u101 Z2313 101),Z3666⟩,⟨(R u107 Z523 107),Z1341,(R Z2484 u108 108),Z3970⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1677 1) 37),(R u56 Z2862 56),Z4090⟩⟩,⟨⟨Z159,(R u115 Z958 115),(R u121 (R u107 Z2093 107) 121),Z3318⟩,⟨(R u65 Z422 65),(R u32 Z1193 32),Z2345,Z3895⟩,⟨Z575,(R Z1392 u123 123),Z2647,Z3996⟩,⟨(R u32 Z774 32),Z1765,(R u121 Z2941 121),Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u1 Z830 1),(R u101 Z1890 101),(R u57 Z3111 57)⟩,⟨Z267,Z1028,(R Z2168 u122 122),Z3388⟩,⟨Z460,(R u57 Z1253 57),Z2373,Z3933⟩,⟨(R Z647 u69 69),(R (R (R Z1471 u30 30) u31 31) u157 157),(R u101 Z2729 101),Z4025⟩⟩,⟨⟨(R u1 Z42 1),(R u114 Z894 114),(R u101 Z1936 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R Z1097 u30 30) u150 150),Z2242,Z3521⟩,⟨Z486,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2456 u64 64) u176 176),Z3953⟩,⟨Z699,Z1544,(R u114 Z2797 114),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z919,(R u56 Z2025 56),(R u63 Z3225 63)⟩,⟨(R u71 Z363 71),(R u71 Z1158 71),Z2325,Z3746⟩,⟨(R u107 Z535 107),(R (R (R Z1364 u28 28) u31 31) u155 155),(R u114 Z2579 114),Z3978⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1703 65) 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4100⟩⟩,⟨⟨Z164,Z973,(R u121 (R u107 Z2106 107) 121),Z3322⟩,⟨Z440,(R u32 Z1199 32),Z2351,Z3899⟩,⟨(R Z594 u108 108),Z1424,Z2667,Z4001⟩,⟨(R u32 Z778 32),(R Z1839 u164 164),(R u57 Z3003 57),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u65 Z849 65),(R u101 Z1899 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z287,Z1050,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3428⟩,⟨Z472,(R u121 Z1270 121),Z2379,Z3939⟩,⟨Z670,Z1495,(R Z2748 u113 113),Z4034⟩⟩,⟨⟨(R u65 Z62 65),Z901,(R u101 Z1941 101),Z3188⟩,⟨(R u71 Z322 71),(R (R Z1102 u30 30) u150 150),(R u37 Z2278 37),Z3613⟩,⟨Z493,Z1320,(R (R Z2461 u64 64) u176 176),Z3961⟩,⟨Z704,(R Z1550 u96 96),Z2806,Z4058⟩⟩,⟨⟨Z141,(R Z943 u51 51),(R u56 Z2030 56),(R (R (R u63 (R Z3234 u31 31) 63) u64 64) u191 191)⟩,⟨(R u71 Z368 71),(R u71 Z1169 71),Z2333,Z3757⟩,⟨Z548,Z1372,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3983⟩,⟨Z759,Z1749,(R u57 Z2920 57),Z4107⟩⟩,⟨⟨Z181,(R (R Z992 u28 28) u148 148),Z2124,Z3326⟩,⟨Z446,Z1209,Z2358,Z3904⟩,⟨(R Z598 u108 108),Z1434,(R u115 Z2681 115),Z4007⟩,⟨Z795,(R Z1843 u164 164),(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z866,(R u37 Z1906 37),(R u121 Z3137 121)⟩,⟨Z293,Z1058,Z2234,Z3446⟩,⟨Z478,(R u121 Z1277 121),(R u63 Z2398 63),Z3943⟩,⟨(R (R Z677 u30 30) u142 142),Z1499,(R u56 Z2767 56),Z4039⟩⟩,⟨⟨(R u65 Z68 65),(R u114 Z905 114),(R u37 (R u7 Z1974 7) 37),Z3199⟩,⟨(R u71 (R Z333 u69 69) 71),Z1124,(R u37 Z2296 37),Z3651⟩,⟨Z505,(R Z1337 u122 122),Z2471,Z3966⟩,⟨(R u7 Z720 7),(R (R Z1604 u96 96) u127 127),(R u63 Z2821 63),Z4080⟩⟩,⟨⟨Z155,Z948,(R Z2061 u120 120),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R Z410 u137 137),(R u71 Z1175 71),Z2340,Z3823⟩,⟨(R (R Z569 u28 28) u140 140),Z1388,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3988⟩,⟨(R u32 Z770 32),(R u114 Z1754 114),(R u57 Z2925 57),Z4115⟩⟩,⟨⟨Z187,Z1018,(R (R Z2141 u58 58) u170 170),Z3359⟩,⟨Z452,Z1235,Z2365,Z3913⟩,⟨Z609,(R Z1441 u96 96),(R u114 Z2688 114),Z4015⟩,⟨(R Z807 u96 96),(R Z1866 u108 108),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z807 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u1 Z814 1),(R u37 Z1885 37),Z3105⟩,⟨Z259,Z1023,(R (R Z2164 u108 108) u122 122),Z3384⟩,⟨Z457,(R u57 Z1248 57),Z2370,Z3922⟩,⟨Z635,(R (R (R Z1468 u30 30) u31 31) u157 157),(R u37 Z2710 37),Z4022⟩⟩,⟨⟨(R u1 Z38 1),Z881,(R u37 Z1915 37),Z3158⟩,⟨(R u7 Z305 7),(R Z1075 u69 69),Z2239,Z3503⟩,⟨Z483,(R (R (R Z1309 u28 28) u30 30) u154 154),Z2435,Z3949⟩,⟨Z685,Z1535,(R u114 Z2786 114),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u114 Z910 114),Z2011,(R Z3207 u122 122)⟩,⟨(R u7 Z340 7),(R u7 Z1145 7),(R u101 Z2316 101),Z3670⟩,⟨Z525,Z1355,(R Z2486 u108 108),Z3971⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1678 1) 37),(R u56 Z2863 56),Z4097⟩⟩,⟨⟨Z160,(R u115 Z961 115),(R u121 Z2096 121),Z3319⟩,⟨(R u65 Z424 65),Z1194,Z2346,Z3896⟩,⟨Z577,(R Z1393 u123 123),(R u56 Z2664 56),Z3997⟩,⟨(R u32 Z775 32),(R (R Z1791 u43 43) u51 51),(R u121 Z2944 121),Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z833 u145 145),(R u101 Z1892 101),(R u57 Z3112 57)⟩,⟨(R Z269 u5 5),Z1032,(R (R Z2169 u108 108) u122 122),Z3390⟩,⟨Z467,(R u57 Z1254 57),Z2374,Z3934⟩,⟨(R Z651 u69 69),(R (R Z1473 u31 31) u157 157),(R u101 Z2734 101),Z4027⟩⟩,⟨⟨(R u1 Z43 1),Z895,(R u101 Z1937 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z319 71),(R (R Z1098 u30 30) u150 150),Z2243,Z3522⟩,⟨Z487,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2458 u64 64) u176 176),Z3957⟩,⟨Z701,Z1545,(R u114 Z2798 114),Z4054⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z922,Z2026,(R u63 Z3228 63)⟩,⟨(R u71 Z365 71),(R u71 Z1161 71),Z2329,Z3752⟩,⟨(R u107 Z538 107),(R (R Z1365 u28 28) u155 155),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3980⟩,⟨(R u71 Z749 71),Z1712,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4103⟩⟩,⟨⟨Z178,Z974,(R u121 Z2109 121),Z3323⟩,⟨Z441,(R u56 (R u32 Z1200 32) 56),Z2353,Z3900⟩,⟨(R Z595 u108 108),Z1428,(R u115 (R u114 Z2675 114) 115),Z4003⟩,⟨Z785,(R Z1840 u164 164),(R u63 (R u57 Z3012 57) 63),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z859 u113 113),(R u101 Z1901 101),(R u57 Z3123 57)⟩,⟨Z288,Z1051,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3430⟩,⟨Z473,(R u121 Z1271 121),Z2382,Z3940⟩,⟨(R (R Z673 u30 30) u142 142),Z1496,Z2753,Z4036⟩⟩,⟨⟨(R u65 Z63 65),Z902,(R u37 (R u7 Z1962 7) 37),Z3192⟩,⟨(R u71 Z327 71),Z1108,(R u37 Z2285 37),Z3632⟩,⟨Z494,Z1328,Z2463,Z3962⟩,⟨Z705,Z1590,(R u63 (R u56 Z2808 56) 63),Z4062⟩⟩,⟨⟨Z152,Z944,(R u56 Z2031 56),(R (R (R u63 (R Z3235 u31 31) 63) u64 64) u191 191)⟩,⟨(R u71 Z369 71),(R u71 Z1171 71),Z2335,Z3769⟩,⟨Z550,Z1375,(R (R u114 Z2593 114) u122 122),Z3985⟩,⟨(R u32 Z761 32),(R u114 Z1750 114),(R u57 Z2921 57),Z4111⟩⟩,⟨⟨Z182,(R (R Z995 u28 28) u148 148),Z2135,Z3327⟩,⟨Z447,Z1220,Z2359,Z3905⟩,⟨Z599,Z1435,(R u115 Z2682 115),Z4008⟩,⟨Z797,(R Z1844 u164 164),(R (R (R Z3076 u28 28) u58 58) u188 188),Z797⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z869,(R u37 Z1907 37),(R u121 Z3138 121)⟩,⟨(R Z295 u69 69),Z1060,Z2235,Z3447⟩,⟨Z479,(R u121 Z1279 121),(R Z2404 u43 43),Z3944⟩,⟨(R (R Z678 u30 30) u142 142),Z1531,(R u56 Z2768 56),Z4040⟩⟩,⟨⟨(R u65 Z69 65),(R u114 Z906 114),(R u101 (R u71 Z1988 71) 101),Z3200⟩,⟨Z334,Z1127,(R Z2299 u173 173),Z3661⟩,⟨(R Z515 u43 43),(R Z1338 u122 122),Z2475,Z3967⟩,⟨(R u7 Z723 7),Z1659,(R u115 Z2845 115),Z4085⟩⟩,⟨⟨Z156,(R u115 Z950 115),Z2064,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨(R u65 Z415 65),(R u32 Z1187 32),Z2341,Z3854⟩,⟨(R (R Z570 u28 28) u140 140),(R Z1389 u123 123),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3989⟩,⟨Z771,(R u114 Z1755 114),(R u57 Z2928 57),Z4118⟩⟩,⟨⟨Z188,Z1019,(R (R Z2142 u58 58) u170 170),Z3372⟩,⟨Z453,(R u57 Z1239 57),Z2366,Z3914⟩,⟨(R Z621 u5 5),(R Z1442 u96 96),(R u114 Z2689 114),Z4017⟩,⟨(R Z808 u96 96),(R Z1868 u108 108),(R (R Z3100 u122 122) u123 123),(R Z808 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u1 Z817 1),(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z261,Z1024,(R (R Z2166 u108 108) u122 122),Z3385⟩,⟨Z458,(R u57 Z1250 57),Z2371,Z3925⟩,⟨Z644,(R (R (R Z1469 u30 30) u31 31) u157 157),(R u37 Z2712 37),Z4023⟩⟩,⟨⟨(R u1 Z39 1),Z891,(R u101 Z1932 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z306 7),Z1076,Z2240,Z3505⟩,⟨Z484,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2436,Z3950⟩,⟨Z690,Z1536,Z2788,Z4051⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z911,Z2022,(R Z3209 u122 122)⟩,⟨(R u7 Z341 7),(R u7 Z1148 7),(R u101 Z2317 101),Z3727⟩,⟨(R u107 Z526 107),(R (R (R Z1362 u28 28) u31 31) u155 155),(R Z2487 u108 108),Z3973⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1692 65) 101),(R u56 Z2865 56),Z4098⟩⟩,⟨⟨Z161,Z964,(R u121 Z2100 121),Z3320⟩,⟨(R u65 Z431 65),(R u32 Z1196 32),Z2347,Z3897⟩,⟨Z584,Z1422,(R u56 Z2665 56),Z3999⟩,⟨Z776,(R u115 (R u107 Z1799 107) 115),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u65 Z840 65),(R u101 Z1895 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R Z272 u5 5),(R Z1046 u5 5),(R u107 Z2211 107),Z3424⟩,⟨Z469,(R u121 Z1265 121),Z2375,Z3935⟩,⟨Z652,Z1475,(R u101 Z2736 101),Z4031⟩⟩,⟨⟨(R u1 Z45 1),(R u114 Z897 114),(R u101 Z1938 101),Z3186⟩,⟨(R u71 Z320 71),(R Z1099 u150 150),(R Z2248 u43 43),Z3524⟩,⟨Z488,Z1316,(R (R Z2459 u64 64) u176 176),Z3958⟩,⟨Z702,Z1546,Z2799,Z4055⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z928,(R u56 Z2028 56),(R (R (R u63 Z3232 63) u64 64) u191 191)⟩,⟨(R u71 Z366 71),(R u71 Z1163 71),Z2330,Z3755⟩,⟨Z540,(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3981⟩,⟨(R u71 Z751 71),Z1727,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4104⟩⟩,⟨⟨Z179,Z986,Z2117,Z3324⟩,⟨Z443,(R u56 Z1201 56),Z2354,Z3902⟩,⟨(R Z596 u108 108),Z1429,(R u115 (R u114 Z2676 114) 115),Z4004⟩,⟨Z788,(R Z1841 u164 164),Z3052,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z864,(R u101 (R Z1904 u69 69) 101),(R u57 Z3124 57)⟩,⟨Z290,Z1054,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3443⟩,⟨Z476,(R u121 Z1274 121),(R u63 Z2385 63),Z3941⟩,⟨(R (R Z675 u30 30) u142 142),Z1497,(R u56 Z2755 56),Z4037⟩⟩,⟨⟨(R u65 Z65 65),(R u114 Z903 114),(R u37 (R u7 Z1971 7) 37),Z3193⟩,⟨(R u71 Z328 71),Z1109,(R u37 Z2291 37),Z3644⟩,⟨Z496,Z1331,Z2464,Z3963⟩,⟨(R u7 Z710 7),Z1591,(R u56 Z2810 56),Z4063⟩⟩,⟨⟨Z153,Z945,Z2055,(R (R (R u63 (R Z3236 u31 31) 63) u64 64) u191 191)⟩,⟨(R u1 Z389 1),(R u71 Z1172 71),Z2336,Z3773⟩,⟨Z555,Z1378,(R u115 Z2630 115),Z3986⟩,⟨(R u32 Z764 32),(R u114 Z1752 114),(R u57 Z2922 57),Z4112⟩⟩,⟨⟨Z183,(R (R Z996 u28 28) u148 148),(R (R Z2138 u58 58) u170 170),Z3328⟩,⟨Z450,(R (R Z1232 u96 96) u120 120),Z2361,Z3906⟩,⟨Z602,Z1436,(R u115 Z2683 115),Z4010⟩,⟨Z799,Z1848,(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),Z799⟩⟩⟩,⟨⟨⟨Z35,Z875,(R u37 Z1910 37),(R u121 Z3149 121)⟩,⟨(R Z296 u69 69),Z1064,Z2236,Z3449⟩,⟨Z480,(R u121 Z1280 121),(R u107 Z2409 107),Z3946⟩,⟨Z679,Z1532,(R u56 Z2769 56),Z4041⟩⟩,⟨⟨(R u65 Z70 65),Z907,(R u101 (R u71 Z1997 71) 101),Z3204⟩,⟨(R u7 Z335 7),Z1128,(R u101 Z2304 101),Z3663⟩,⟨(R Z519 u43 43),(R Z1339 u122 122),(R Z2482 u108 108),Z3968⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),(R (R Z2856 u120 120) u127 127),Z4086⟩⟩,⟨⟨Z157,(R u115 Z952 115),(R u57 Z2070 57),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨(R u65 Z418 65),(R u56 Z1189 56),Z2342,Z3866⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1390 u123 123),(R (R u115 Z2645 115) u123 123),Z3990⟩,⟨(R u32 Z772 32),(R u114 Z1758 114),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4119⟩⟩,⟨⟨Z189,Z1020,(R (R Z2143 u58 58) u170 170),Z3375⟩,⟨Z454,(R u57 Z1242 57),Z2367,Z3916⟩,⟨(R Z625 u5 5),(R Z1445 u96 96),Z2693,Z4018⟩,⟨(R Z809 u96 96),(R Z1869 u108 108),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z809 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331741 ok2331741)
