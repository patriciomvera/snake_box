import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109961363914776) (lf 286725) (lf 286725)) (lf 127554490237064) (lf 53331750395977) (lf 13577312605488242360368)) (node (node (lf 385041) (lf 12214362166) (lf 385041) (lf 385041)) (lf 11879686289) (lf 8265118743802991411352) (lf 16980582593)) (node (node (lf 100615985488019) (lf 125357748158536) (lf 100615985488019) (lf 100615985488019)) (lf 35738356244535) (lf 15772475619) (lf 3359031)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 16712081641) (lf 3539313))) (node (node (node (lf 872488965) (lf 10469531676) (lf 872488965) (lf 872488965)) (lf 129205167022243) (lf 14295916691) (lf 712759)) (node (node (lf 2214731785) (lf 109963645616186) (lf 2214731785) (lf 2214731785)) (lf 4228309015) (lf 68725987057755) (lf 3522821)) (node (node (lf 972865490711134344) (lf 16107823216) (lf 972865490711134344) (lf 972865490711134344)) (lf 12819325111) (lf 1062977070778040484) (lf 3227973)) (node (lf 2885984291) (lf 128106595147973) (lf 68727060930667) (lf 3473789))) (node (node (node (lf 188423) (lf 105564659515436) (lf 188423) (lf 188423)) (lf 130304812916909) (lf 990910679573217476) (lf 2072701)) (node (node (lf 1728659) (lf 117660629778496) (lf 1728659) (lf 1728659)) (lf 66524816023605) (lf 121510733455517) (lf 3358995)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 1441187618644951072) (lf 127008828350631) (lf 3473749)) (node (lf 10773348923200854310916) (lf 1695949) (lf 130307900350637) (lf 12886007872))) (node (node (node (lf 110511187435657) (lf 105565196386356) (lf 110511187435657) (lf 110511187435657)) (lf 11745452199) (lf 136903762043093) (lf 16846282975)) (node (node (lf 14295670941) (lf 15033983072) (lf 14295670941) (lf 14295670941)) (lf 103916399665309) (lf 123710025195735) (lf 3359011)) (node (node (lf 12819112095) (lf 138555109113976) (lf 12819112095) (lf 12819112095)) (lf 55531042021381) (lf 66527500738633) (lf 3539297)) (node (lf 8412526040113556504708) (lf 7315496973) (lf 62129856897071) (lf 15435874311)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747504683) (lf 62128917192721) (lf 16175177961)) (node (node (lf 9961593105864873607174) (lf 13893025846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686353) (lf 6376104027) (lf 1135043461647171776)) (node (node (lf 7895918115861830975622) (lf 138551887888456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356211743) (lf 1876069) (lf 3277119)) (node (lf 106113677910173) (lf 127008023060679) (lf 1925227) (lf 3408249))) (node (node (node (lf 4630618117) (lf 13892812828) (lf 4630618117) (lf 4630618117)) (lf 1417261) (lf 8043744303020015894674) (lf 206716307046456)) (node (node (lf 9731940489) (lf 117660227125306) (lf 9731940489) (lf 9731940489)) (lf 12752183462) (lf 53332555767885) (lf 3227913)) (node (node (lf 50031738724379) (lf 16913129596) (lf 50031738724379) (lf 50031738724379)) (lf 12819292319) (lf 1062977070777794724) (lf 3424585)) (node (lf 11476967587) (lf 119310502109321) (lf 68726792478765) (lf 10200743943))) (node (node (node (lf 1368199) (lf 11543371820) (lf 1368199) (lf 1368199)) (lf 8707709974640019669132) (lf 122610110881991) (lf 208915598770268)) (node (node (lf 14295441555) (lf 131954281152576) (lf 14295441555) (lf 14295441555)) (lf 172627486793770) (lf 123709890928797) (lf 3408153)) (node (node (lf 10537361549) (lf 131956428636256) (lf 10537361549) (lf 10537361549)) (lf 581699) (lf 1044962122311188646) (lf 3539291)) (node (lf 99517413499043) (lf 1794255) (lf 132507057823917) (lf 13422362631))) (node (node (node (lf 1155085) (lf 12080242740) (lf 1155085) (lf 1155085)) (lf 8781505959783715651750) (lf 123709622509721) (lf 2072825)) (node (node (lf 954862087250788484) (lf 15436636262) (lf 954862087250788484) (lf 954862087250788484)) (lf 139100906021021) (lf 14967070935) (lf 3391789)) (node (lf 14966579351) (lf 117111747322053) (lf 128108608659657) (lf 3506533)) (node (lf 15503515811) (lf 15906513101) (lf 16175194347) (lf 16643981319)))) (node (node (node (node (lf 1597573) (lf 131951596797976) (lf 1597573) (lf 1597573)) (lf 32438747488291) (lf 123709085556881) (lf 2056403)) (node (node (lf 1695889) (lf 125356540198966) (lf 1695889) (lf 1695889)) (lf 20669988917) (lf 14832853203) (lf 3252619)) (node (node (lf 1261038684137005078) (lf 14362992726) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 106115691405471) (lf 1603340847951945764) (lf 3408193)) (node (lf 123705863938201) (lf 1646665) (lf 15906726115) (lf 3506553))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 59926672416781) (lf 22817710148) (lf 16980599019)) (node (node (lf 14027071633) (lf 131953878499386) (lf 14027071633) (lf 14027071633)) (lf 104465886920854) (lf 53332555702301) (lf 3244301)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 35738356228129) (lf 13208364209916567142438) (lf 3244363)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 68727060930637) (lf 11543085063))) (node (node (node (lf 40133852274697) (lf 123156845821996) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 122609976533143) (lf 16980353213)) (node (node (lf 10537345157) (lf 13423370312) (lf 10537345157) (lf 10537345157)) (lf 138001528627387) (lf 139103053717661) (lf 3195163)) (node (node (lf 2214846491) (lf 131956697071716) (lf 2214846491) (lf 2214846491)) (lf 1859779) (lf 62129454243941) (lf 3277151)) (node (lf 11611185285) (lf 1925339) (lf 139104127393965) (lf 14227767303))) (node (node (node (lf 9887797112474236461060) (lf 123157382692916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416605713) (lf 136904298930389) (lf 2040049)) (node (node (lf 30238650343447) (lf 16644595832) (lf 30238650343447) (lf 30238650343447)) (lf 106115557073053) (lf 1585320401457348640) (lf 3178801)) (node (lf 35736342749213) (lf 117111478853765) (lf 136904835915977) (lf 3285391)) (node (lf 127005875298467) (lf 647239) (lf 8855513644349823500462) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 8855446076609906966728) (lf 991319)) (node (node (lf 1695919) (lf 138550679928886) (lf 1695919) (lf 1695919)) (lf 12685058213) (lf 16846119067) (lf 3416479)) (node (node (lf 14563877015) (lf 15302516836) (lf 14563877015) (lf 14563877015)) (lf 12953575599) (lf 130307497681093) (lf 3522881)) (node (lf 123705863905425) (lf 12101532530700077023300) (lf 15772442795) (lf 3375485))) (node (node (node (lf 1613957) (lf 138548935098396) (lf 1613957) (lf 1613957)) (lf 11068532857727317475340) (lf 14295916741) (lf 2056411)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (lf 35737953558553) (lf 68725718491165) (lf 3244303)) (node (node (lf 120409073868947) (lf 123159664394326) (lf 120409073868947) (lf 120409073868947)) (lf 1441187619047669808) (lf 131407277777095) (lf 3178833)) (node (lf 55528894275619) (lf 876621) (lf 59930162339885) (lf 12214255623))) (node (node (node (lf 10268778629) (lf 136350985551916) (lf 10268778629) (lf 10268778629)) (lf 91277957943850287122169894) (lf 999917878962077846) (lf 2056383)) (node (node (lf 14295441541) (lf 14228676692) (lf 14295441541) (lf 14295441541)) (lf 1126004373065261210) (lf 53332690034775) (lf 3440925)) (node (node (lf 6375596059) (lf 136354877866086) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 62129454243913) (lf 3408225)) (node (lf 15369281669) (lf 5436448781) (lf 9298226494919463764140) (lf 15033171975))) (node (node (node (lf 95118293082253) (lf 136351522422836) (lf 95118293082253) (lf 95118293082253)) (lf 11879702701) (lf 136904298930377) (lf 1974465)) (node (node (lf 118207768879251) (lf 13893173320) (lf 118207768879251) (lf 118207768879251)) (lf 139100905906333) (lf 8302034753247350751392) (lf 3424565)) (node (lf 35736342732825) (lf 125908377182341) (lf 16175145189) (lf 3441009)) (node (lf 15637733541) (lf 1695943) (lf 62129454063665) (lf 102264782405656))))) (node (node (node (node (node (lf 548869) (lf 10201194520) (lf 548869) (lf 548869)) (lf 127555161342088) (lf 62128917192781) (lf 13577312604388730732592)) (node (node (lf 647185) (lf 13087719478) (lf 647185) (lf 647185)) (lf 16174686381) (lf 9150593986187843240088) (lf 16712081633)) (node (node (lf 118209782145171) (lf 126457259802696) (lf 118209782145171) (lf 118209782145171)) (lf 35738356244527) (lf 15504007331) (lf 3359035)) (node (lf 53328528744465) (lf 1630279) (lf 16175145161) (lf 3228023))) (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (lf 1053937981860438178) (lf 14698602707) (lf 1684412238180040758)) (node (node (lf 3288473609) (lf 12482895930) (lf 3288473609) (lf 3288473609)) (lf 11437260579666835849238) (lf 53332555816989) (lf 3547567)) (node (node (lf 1269787) (lf 16643981391) (lf 1269787) (lf 1269787)) (lf 12819325103) (lf 8707908163813707907236) (lf 3227975)) (node (lf 2886000675) (lf 128107132035271) (lf 62129722712109) (lf 3506557))) (node (node (node (lf 581639) (lf 11543273516) (lf 581639) (lf 581639)) (lf 6936768500368374268044) (lf 1761367) (lf 208915598770268)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 66524279119897) (lf 139103053766813) (lf 3211543)) (node (node (lf 1279072873855819802) (lf 138552827412566) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 12953559201) (lf 131407143297191) (lf 3490133)) (node (lf 11611185315) (lf 1679555) (lf 139104127639725) (lf 1597447))) (node (node (node (lf 13490069641) (lf 12080144436) (lf 13490069641) (lf 13490069641)) (lf 16040452267) (lf 119311441764505) (lf 16846282943)) (node (node (lf 14295670917) (lf 15301640259) (lf 14295670917) (lf 14295670917)) (lf 139100906021045) (lf 15101321435) (lf 3178789)) (node (lf 10671579287) (lf 97926090784102505085681668) (lf 66528037642313) (lf 3391845)) (node (lf 1368103) (lf 100344827939109294114897932) (lf 13503521126143398363182) (lf 15436144742)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 32438613270563) (lf 101553310987325458780586000) (lf 16175177937)) (node (node (lf 1187975) (lf 116560447045686) (lf 1187975) (lf 1187975)) (lf 8855301943827497320592) (lf 6241869851) (lf 3162371)) (node (node (lf 1253401) (lf 14227767375) (lf 1253401) (lf 1253401)) (lf 11732412989545260630046) (lf 59930430971973) (lf 3326271)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 7315742763) (lf 3424633))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (lf 26941055131661) (lf 1744981) (lf 16712016089)) (node (node (lf 11879456905) (lf 123157785346106) (lf 11879456905) (lf 11879456905)) (lf 12752183446) (lf 68725987057749) (lf 3326217)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7084410014100092207262) (lf 1892455) (lf 3457353)) (node (lf 15235063971) (lf 8560262142083443769540) (lf 68727060930661) (lf 10201653272))) (node (node (node (lf 1630343) (lf 13892943916) (lf 1630343) (lf 1630343)) (lf 8707709976289488437388) (lf 122610110881943) (lf 208915598770268)) (node (node (lf 12147990675) (lf 136352327729216) (lf 12147990675) (lf 12147990675)) (lf 172627486793754) (lf 123709890863261) (lf 3424537)) (node (node (lf 14832345243) (lf 136354475212896) (lf 14832345243) (lf 14832345243)) (lf 1614019) (lf 1071984270166769830) (lf 3277149)) (node (lf 125905692565667) (lf 1925327) (lf 139104127590605) (lf 13422878792))) (node (node (node (lf 24740957921293) (lf 13893009460) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 136903762043081) (lf 2072817)) (node (node (lf 954862087519223940) (lf 16107044931) (lf 954862087519223940) (lf 954862087519223940)) (lf 106115557138605) (lf 14967038111) (lf 3457325)) (node (lf 14966841503) (lf 125907840344261) (lf 15638257893) (lf 3539301)) (node (lf 12282355879) (lf 15906480325) (lf 16175194343) (lf 16644104312)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 132505178579089) (lf 1859795)) (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (lf 169328549208100) (lf 14832853147) (lf 3285391)) (node (node (lf 10330428900450345598984) (lf 15033172047) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115691372719) (lf 1603338648727093284) (lf 3440961)) (node (lf 106113677893777) (lf 57729796874309) (lf 16846266603) (lf 3539321))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 59926403915789) (lf 186923151433796) (lf 16980599003)) (node (node (lf 14027202705) (lf 136351925076026) (lf 14027202705) (lf 14027202705)) (lf 35737953558581) (lf 68725987057693) (lf 3326221)) (node (node (lf 102814874558611) (lf 131955623329876) (lf 102814874558611) (lf 102814874558611)) (lf 35738356162593) (lf 131407277777123) (lf 3260747)) (node (lf 1017906985415508131) (lf 8560262142083443769480) (lf 68727060930605) (lf 11543830572))) (node (node (node (lf 9739988966106397196292) (lf 125355869110316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3154468903) (lf 999917878962176198) (lf 1139548160517701820)) (node (node (lf 12147990681) (lf 1597519) (lf 12147990681) (lf 12147990681)) (lf 105015911211163) (lf 139103053652125) (lf 3244315)) (node (node (lf 4228128799) (lf 136354743648356) (lf 4228128799) (lf 4228128799)) (lf 1613893) (lf 66527500755045) (lf 3318163)) (node (lf 15369347237) (lf 1053962173398220994) (lf 9298240007368016167116) (lf 14228185172))) (node (node (node (lf 9887797121270329483268) (lf 125356405981236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446957) (lf 136903762026697) (lf 2040033)) (node (node (lf 47832447000599) (lf 16912449603) (lf 47832447000599) (lf 47832447000599)) (lf 103915996946589) (lf 12986944728738600452128) (lf 3326257)) (node (lf 35736342749209) (lf 125907571875973) (lf 16712016103) (lf 3309935)) (node (lf 8486322024707295297670) (lf 778319) (lf 1974385) (lf 94568200896536)))) (node (node (node (node (lf 1597603) (lf 100066027552796) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 8855446076609906966672) (lf 991287)) (node (node (lf 927837191354318982) (lf 105565599039546) (lf 927837191354318982) (lf 927837191354318982)) (lf 12617949348) (lf 9224371956933029675162) (lf 3449251)) (node (node (lf 119307280507017) (lf 15435874383) (lf 119307280507017) (lf 119307280507017)) (lf 12953575583) (lf 125909316706469) (lf 3547567)) (node (lf 8265006124671624773784) (lf 12101532526851584983048) (lf 9224444023324234498218) (lf 3391869))) (node (node (node (lf 13221798021) (lf 98967589650476) (lf 13221798021) (lf 13221798021)) (lf 11068532859376786243596) (lf 121510599237829) (lf 2056379)) (node (node (lf 150634838016019) (lf 12885549120) (lf 150634838016019) (lf 150634838016019)) (lf 66524816023607) (lf 105181121517887267174711324) (lf 3260687)) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (lf 1441187619047669792) (lf 128108608413863) (lf 3211601)) (node (lf 55528894341157) (lf 745551) (lf 68726792233005) (lf 12214919222))) (node (node (node (lf 110511187370117) (lf 138550008840236) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 999917328870719638) (lf 1958111)) (node (node (lf 14295670937) (lf 14362001475) (lf 14295670937) (lf 14295670937)) (lf 1126003273486385306) (lf 53332690001951) (lf 3473693)) (node (node (lf 4228112407) (lf 138553901154406) (lf 4228112407) (lf 4228112407)) (lf 55530236715013) (lf 66527500755017) (lf 3440993)) (node (lf 99517413499013) (lf 6241755205) (lf 1957999) (lf 15033491552))) (node (node (node (lf 112711552868493) (lf 138550545711156) (lf 112711552868493) (lf 112711552868493)) (lf 12953460911) (lf 123709622395033) (lf 1843393)) (node (node (lf 100615985504407) (lf 116561655005256) (lf 100615985504407) (lf 100615985504407)) (lf 9298023808194401697948) (lf 15504023779) (lf 3473717)) (node (lf 53328528777241) (lf 7822338331541218279556) (lf 136904835899593) (lf 3457393)) (node (lf 96768164659336) (lf 1827023) (lf 13577312605488510992464) (lf 105563317338136))))) (node (node (node (node (node (lf 286739) (lf 13892780056) (lf 286739) (lf 286739)) (lf 127555161325704) (lf 62128917192777) (lf 16175194349)) (node (node (lf 647199) (lf 109963377180726) (lf 647199) (lf 647199)) (lf 12953460881) (lf 9150593986187843141784) (lf 16712081601)) (node (node (lf 118209782210711) (lf 131954818023496) (lf 118209782210711) (lf 118209782210711)) (lf 35738356244511) (lf 15772442787) (lf 3391803)) (node (lf 53330676293657) (lf 56630687899719) (lf 16712016073) (lf 3252619))) (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430763) (lf 14430134419) (lf 2039929)) (node (node (lf 5435957257) (lf 13893058618) (lf 5435957257) (lf 5435957257)) (lf 105015642742935) (lf 68725718605909) (lf 3178761)) (node (node (lf 32437673631771) (lf 16644694136) (lf 32437673631771) (lf 32437673631771)) (lf 12819325087) (lf 1044961022799544484) (lf 3342663)) (node (lf 1306066984232058915) (lf 119310502125705) (lf 68726792478821) (lf 3539325))) (node (node (node (lf 1122439) (lf 13087637548) (lf 1122439) (lf 1122439)) (lf 8707655931444491223180) (lf 6376054807) (lf 25502392428)) (node (node (lf 10537345171) (lf 125357211287616) (lf 10537345171) (lf 10537345171)) (lf 66524816023577) (lf 123709890928845) (lf 3227927)) (node (node (lf 10478164982626875817996) (lf 125359358771296) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 869299194305052832) (lf 1071984270166999238) (lf 3539285)) (node (lf 12148056227) (lf 1794253) (lf 139104396091621) (lf 1105987))) (node (node (node (lf 13490135177) (lf 13087703092) (lf 13490135177) (lf 13490135177)) (lf 12819226791) (lf 123709622509769) (lf 16846151871)) (node (node (lf 810733705035399300) (lf 15302418532) (lf 810733705035399300) (lf 810733705035399300)) (lf 103916399599773) (lf 15101321431) (lf 3309867)) (node (lf 12819095707) (lf 97926681079912863791333380) (lf 132506789404901) (lf 3424613)) (node (lf 30239724199971) (lf 14027432133) (lf 13503516619794991923246) (lf 16107044871)))) (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 58826892337187) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (node (lf 1302673) (lf 117659958689846) (lf 1302673) (lf 1302673)) (lf 1482805) (lf 6376087579) (lf 3195139)) (node (node (lf 10330428900450345598984) (lf 14228774996) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115691405495) (lf 59930162274341) (lf 3350935)) (node (lf 106113677910169) (lf 8486430125394151096454) (lf 1630363545496281130) (lf 3449251))) (node (node (node (lf 9592613182895642705925) (lf 117658213859356) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 24741897609229) (lf 186923151433796) (lf 16712007896)) (node (node (lf 14026940553) (lf 125356808634426) (lf 14026940553) (lf 14026940553)) (lf 12282282134) (lf 53332555767837) (lf 3178765)) (node (node (lf 10404369013426501148690) (lf 123159530176596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1581121) (lf 7449944167) (lf 3490121)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 62129722662989) (lf 10469212167))) (node (node (node (lf 1122313) (lf 116559775957036) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 119311441649815) (lf 208915598770268)) (node (node (lf 14295474323) (lf 138551351017536) (lf 14295474323) (lf 14295474323)) (lf 172627285327898) (lf 139103053717709) (lf 3490073)) (node (node (lf 14832607389) (lf 138553498501216) (lf 14832607389) (lf 14832607389)) (lf 1630403) (lf 1071983720075411622) (lf 3211615)) (node (lf 125906229436579) (lf 1794243) (lf 139104127590573) (lf 1105999))) (node (node (node (lf 24740957888517) (lf 116560312827956) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622125) (lf 119311441666201) (lf 2072801)) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (lf 106115557138589) (lf 1843297) (lf 3522861)) (node (lf 1318945) (lf 112713432342661) (lf 132506789404873) (lf 3359079)) (node (lf 15503581351) (lf 15906611405) (lf 16040943847) (lf 16912449543)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 123709085524113) (lf 16779067602)) (node (node (lf 1433759) (lf 131953610063926) (lf 1433759) (lf 1433759)) (lf 20669964324) (lf 14967070875) (lf 3293443)) (node (node (lf 1261038684137005064) (lf 15034081376) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 106115691372703) (lf 1603340847750348836) (lf 3473729)) (node (lf 123705863938193) (lf 44535120437257) (lf 16040943843) (lf 3187075))) (node (node (node (lf 1155205) (lf 131951865233436) (lf 1155205) (lf 1155205)) (lf 11068532859376786292772) (lf 186923151433796) (lf 16980598971)) (node (node (lf 7674638256168252833928) (lf 138550948364346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772813337) (lf 68725718556749) (lf 3162383)) (node (node (lf 120409073885339) (lf 136353669906516) (lf 120409073885339) (lf 120409073885339)) (lf 35737953509409) (lf 128108608643271) (lf 3342667)) (node (lf 1351717) (lf 8560262142083443753096) (lf 62129722466349) (lf 12080021511))) (node (node (node (lf 9740205138888510980100) (lf 126455380754476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243499) (lf 999917878962176150) (lf 2056431)) (node (node (lf 14295474329) (lf 1695939) (lf 14295474329) (lf 14295474329)) (lf 855787295844155546) (lf 9298167940976811278492) (lf 3375389)) (node (node (lf 2080595991) (lf 138553766936676) (lf 2080595991) (lf 2080595991)) (lf 46734412161093) (lf 57731273498697) (lf 3342687)) (node (lf 12148056197) (lf 1679437) (lf 8855504637150434525356) (lf 14362001415))) (node (node (node (lf 95117487743109) (lf 126455917625396) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446929) (lf 119311307448473) (lf 2040001)) (node (node (lf 84023517546408279781031942) (lf 16913031292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139100905971885) (lf 1585320401457250336) (lf 3375413)) (node (lf 53328528793625) (lf 125908377247941) (lf 15638257865) (lf 3342703)) (node (lf 11879637157) (lf 909391) (lf 62129722695729) (lf 98966247473176)))) (node (node (node (node (lf 873787397950718084) (lf 102265050841116) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 14430150867) (lf 843863)) (node (node (lf 1187857) (lf 12482797626) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 1810525) (lf 3482023)) (node (node (lf 10805780617) (lf 15436734566) (lf 10805780617) (lf 10805780617)) (lf 105015911309487) (lf 130307766132933) (lf 3178821)) (node (lf 8265006124671490523280) (lf 12101532530700077023240) (lf 1941613) (lf 3416479))) (node (node (node (lf 1105927) (lf 100067101294636) (lf 1105927) (lf 1105927)) (lf 103915728511147) (lf 14564368581) (lf 16846250171)) (node (node (lf 1237139) (lf 13893107776) (lf 1237139) (lf 1237139)) (lf 66524279136281) (lf 123709890978005) (lf 3293455)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 1441187619047604256) (lf 131407143526599) (lf 3391829)) (node (lf 55528357404677) (lf 876623) (lf 132507057873125) (lf 12482723847))) (node (node (node (lf 13490004101) (lf 100067638165556) (lf 13490004101) (lf 13490004101)) (lf 12819243183) (lf 123709622509781) (lf 1958079)) (node (node (lf 12147990661) (lf 14362894422) (lf 12147990661) (lf 12147990661)) (lf 1126004372998013082) (lf 12913153249393488019486) (lf 3490077)) (node (node (lf 6375596055) (lf 136355548954736) (lf 6375596055) (lf 6375596055)) (lf 55531042086981) (lf 66528037642341) (lf 3490145)) (node (lf 125906229502117) (lf 5167947789) (lf 62129856929895) (lf 15301640199))) (node (node (node (lf 112711552966797) (lf 102266795671606) (lf 112711552966797) (lf 112711552966797)) (lf 16174686383) (lf 136904298930329) (lf 16980582641)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 9298023808194401632412) (lf 15772459235) (lf 3506485)) (node (lf 35736342732817) (lf 8412634141899923931268) (lf 16712016101) (lf 3482023)) (node (lf 127555161342116) (lf 1958095) (lf 13577312605488510992432) (lf 10201096216))))) (node (node (node (node (node (lf 548883) (lf 116558433779736) (lf 548883) (lf 548883)) (lf 1400875) (lf 53331750363153) (lf 132507192107185)) (node (node (lf 647215) (lf 12214460470) (lf 647215) (lf 647215)) (lf 16174817457) (lf 9150593986187708924056) (lf 16711950529)) (node (node (lf 6715326495144419672198) (lf 136352864600136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738356211759) (lf 8634112179769926238370) (lf 3522875)) (node (lf 53330676293649) (lf 98531217821735768159698950) (lf 9150666052579048063176) (lf 3375481))) (node (node (node (lf 2483134469) (lf 10469629980) (lf 2483134469) (lf 2483134469)) (lf 1053944579064422562) (lf 14698569875) (lf 8121032761)) (node (node (lf 5436219409) (lf 116560715481146) (lf 5436219409) (lf 5436219409)) (lf 104465886920854) (lf 68725718605853) (lf 3211529)) (node (node (lf 32437539397651) (lf 16912449615) (lf 32437539397651) (lf 32437539397651)) (lf 12819292335) (lf 1062975421309026468) (lf 3408201)) (node (lf 11208532131) (lf 128106595147913) (lf 59930565189677) (lf 3383707))) (node (node (node (lf 1237127) (lf 109962706092076) (lf 1237127) (lf 1237127)) (lf 8707709976289488486540) (lf 119311441748119) (lf 25502392412)) (node (node (lf 12147957907) (lf 126456722931776) (lf 12147957907) (lf 12147957907)) (lf 1531963) (lf 139103322218709) (lf 3277079)) (node (node (lf 1279072873855819788) (lf 126458870415456) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 565315) (lf 1071984270166999206) (lf 3490139)) (node (lf 15369281699) (lf 1925325) (lf 132507057823949) (lf 1597575))) (node (node (node (lf 7379382255801213173892) (lf 109963242962996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 136904298930391) (lf 137454927200446)) (node (node (lf 954848893111255172) (lf 15435874371) (lf 954848893111255172) (lf 954848893111255172)) (lf 139100906021037) (lf 123710025162911) (lf 3326251)) (node (lf 12819095703) (lf 97926681115943859833552900) (lf 136904835916005) (lf 3457381)) (node (lf 12282290339) (lf 14832771277) (lf 132507192090855) (lf 16107233392)))) (node (node (node (node (lf 1335429) (lf 126454038577176) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 123709085556937) (lf 2056419)) (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (lf 169328549208100) (lf 1558297154291458074) (lf 3227907)) (node (node (lf 1261025489527685128) (lf 14362001487) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115691405487) (lf 1603340847951945796) (lf 3375425)) (node (lf 88521223381137) (lf 8486466157489704943750) (lf 16040960235) (lf 3473785))) (node (node (node (lf 1122437) (lf 123155772080156) (lf 1122437) (lf 1122437)) (lf 26941055082509) (lf 22817767509) (lf 2072827)) (node (node (lf 11879587985) (lf 126456320278586) (lf 11879587985) (lf 11879587985)) (lf 104465886920854) (lf 68725987057741) (lf 3195149)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 35738356228145) (lf 7449927751) (lf 3195211)) (node (lf 15235080355) (lf 8560226109437932765320) (lf 62129722662957) (lf 10470088732))) (node (node (node (lf 40133852209157) (lf 117659287601196) (lf 40133852209157) (lf 40133852209157)) (lf 3288719403) (lf 118211661586583) (lf 16980484317)) (node (node (lf 14295670931) (lf 13422362691) (lf 14295670931) (lf 14295670931)) (lf 105016045559979) (lf 121510330736797) (lf 3522841)) (node (node (lf 8117414157133615939724) (lf 126459138850916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1728707) (lf 1908841) (lf 3244383)) (node (lf 12148121765) (lf 1925315) (lf 130307497500845) (lf 1695879))) (node (node (node (lf 42334217805837) (lf 117659824472116) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446959) (lf 136903762043033) (lf 2072769)) (node (node (lf 30238247673875) (lf 16643981379) (lf 30238247673875) (lf 30238247673875)) (lf 139101174472885) (lf 1585320401457348688) (lf 3457327)) (node (lf 18144022470681) (lf 125908377215173) (lf 16175145191) (lf 3457387)) (node (lf 15503646887) (lf 663631) (lf 16040911023) (lf 16912539772)))) (node (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 132505178546321) (lf 991335)) (node (node (lf 1695903) (lf 136351656640566) (lf 1695903) (lf 1695903)) (lf 169328549208100) (lf 14698569883) (lf 3350935)) (node (node (lf 10268893321) (lf 15301640271) (lf 10268893321) (lf 10268893321)) (lf 12953575607) (lf 13134568226422339960868) (lf 3506497)) (node (lf 106113677861009) (lf 57729259970569) (lf 16040943787) (lf 3219847))) (node (node (node (lf 1351813) (lf 136349911810076) (lf 1351813) (lf 1351813)) (lf 11068532859376786292748) (lf 119311307530437) (lf 2056427)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 66524279136309) (lf 68725718556701) (lf 3211535)) (node (node (lf 120409073901723) (lf 138552693194836) (lf 120409073901723) (lf 120409073901723)) (lf 11806208975238511067168) (lf 128108608643239) (lf 3457357)) (node (lf 55528357404707) (lf 647245) (lf 68726792429613) (lf 12080701492))) (node (node (node (lf 9731907717) (lf 131952938975276) (lf 9731907717) (lf 9731907717)) (lf 7449600047) (lf 972895731106496662) (lf 2056415)) (node (node (lf 12147957893) (lf 14227767363) (lf 12147957893) (lf 12147957893)) (lf 1126004373065261226) (lf 1826911) (lf 3391773)) (node (node (lf 4228112411) (lf 131956831289446) (lf 4228112411) (lf 4228112411)) (lf 55530505183301) (lf 66528037642343) (lf 3375457)) (node (lf 15369412773) (lf 5436448837) (lf 9298240007368015970476) (lf 14362402902))) (node (node (node (lf 112709673787525) (lf 131953475846196) (lf 112709673787525) (lf 112709673787525)) (lf 11216124826914795126800) (lf 136903762026649) (lf 1974497)) (node (node (lf 100615582834835) (lf 13422420040) (lf 100615582834835) (lf 100615582834835)) (lf 139100905971869) (lf 1585320401323032608) (lf 3391797)) (node (lf 53330676293663) (lf 125907840311429) (lf 132506789388489) (lf 3408241)) (node (lf 11208532105) (lf 1712335) (lf 62129722499121) (lf 100065759117336)))) (node (node (node (node (lf 1089541) (lf 105563585773596) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 14698586323) (lf 843831)) (node (node (lf 1140957193) (lf 13087752250) (lf 1140957193) (lf 1140957193)) (lf 4228325431) (lf 53332555817045) (lf 3514795)) (node (node (lf 14563877001) (lf 16107044943) (lf 14563877001) (lf 14563877001)) (lf 105015911309471) (lf 1062977070778040516) (lf 3195205)) (node (lf 1335331) (lf 12101532530700077006856) (lf 62129722712165) (lf 3441021))) (node (node (node (lf 73735) (lf 102266124582956) (lf 73735) (lf 73735)) (lf 103915460059301) (lf 14832804037) (lf 16846119099)) (node (node (lf 1269907) (lf 116561118134336) (lf 1269907) (lf 1269907)) (lf 35737953542169) (lf 139103053766869) (lf 3326223)) (node (node (lf 981886983952621714) (lf 131955757547606) (lf 981886983952621714) (lf 981886983952621714)) (lf 11806208975238511067168) (lf 131407143526567) (lf 3424597)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 139104127639781) (lf 12483354682))) (node (node (node (lf 10268844169) (lf 102266661453876) (lf 10268844169) (lf 10268844169)) (lf 16040468655) (lf 119311441764553) (lf 1827007)) (node (node (lf 14295474309) (lf 15033172035) (lf 14295474309) (lf 14295474309)) (lf 103916399665325) (lf 12913148743045081579550) (lf 3522845)) (node (node (lf 6375858207) (lf 138554572243056) (lf 6375858207) (lf 6375858207)) (lf 46734412128261) (lf 62129454227529) (lf 3514795)) (node (lf 125906229436549) (lf 7315628109) (lf 62129856929839) (lf 15301927012))) (node (node (node (lf 253969) (lf 105565330604086) (lf 253969) (lf 253969)) (lf 12953460909) (lf 136903761928345) (lf 16980582625)) (node (node (lf 118209782161559) (lf 123158724870216) (lf 118209782161559) (lf 118209782161559)) (lf 1564735) (lf 15369789603) (lf 3522869)) (node (lf 53330676293661) (lf 8412670170696942895236) (lf 15638241481) (lf 3506545)) (node (lf 1044931881714614408) (lf 1712209) (lf 13577312605488510795824) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4e3b3850e9497190c3b3ca4b0ecd2c463ad8afa8d9f16ac32246cb8f1a1b2a351c6a30d9d2c3e13982c514a91ade35b808893c3278408a4b0d858a2c2e1398b029613103404487390f2a1ad2583c71906791a6e365869b0e262bd2582c1ef05512c0e0bf8a5594aa18a2580c2f513012bfe0eb829a95fb15942904afb880a13da57cca3f08612bde2a786288e631cc41df4af582f20cea514c2070591277e51489788e7b277c39e4af381fe115a578c58515d92bbe1ac855f0a2d2bb623f862c95d706140884ae988de18b2573c4ad085d2b961ac843095c712b44bc4ae1830a0cea56fc1d30a412b7607682aa95b7157434cc1bb0d311bde08182ac8d330a3c37b86990f1218a256cc0ff05552b5e0f78ac295ab079c1544ad3932e18a2399c3750a4d1a4e1df86930e652b4613081ad044d2b3e31481110f222b363af86cc95970dcc2924337855a0aa407682ff02220cdc4d2c9a50d952b2637c8ac78d361e7c3254aa589f615ac5524ac59556076410085210a4a0fac019837a958703fc1564ac189f60e242b48548833b15c40ce4abf84e616cc55d4abd8ad607f255dc3010c8a2ae64d98338956f061455aca090c89124e05f849302792ace044830b0d761dc4384498993121912558c57d155f07641004aad89f60dbc2b48524955707641bc852489c31384554c42308a52a9e20f8440954b071c290427d84fa026a551c5bd09fa147a54fcaa3153e20d2551c6290a9e15742ab8563106220cc41284fb0c32186c416881b07122a860f78548953f18a454f8aa110490dc628181e90a91016e02d837107612a862a786170c32186c419882d103617ac1c481ef0a952a7e314854f0ac2156c418883309f6186c40d8a9d8bd607bc2a34a9b84ea10243014a99871e15d41c54a97852a270c3224a958f1a1e7a0cec38914ae184c2a4419b833602340ce4a938602191c4d9833c95231e7c39fc78d0e7d1a7e37e869f0e8610ca547c27f14fd0c7e543809b025e0c7c16c4a8784322a1a546c36f0a3d2a2e27f85208e5f1cbc1df4a8985be0b62543c31d05ad1b7634f86dc950b186c4454a8386821c4434c873d08612a061918325013529fe0e181fa8623086c16d430f861e0c4253ec2790135122e19082aa8637123424584f286330c6418d809a94f7080c0d3820494f312ac27b4a778b0a18b253ac1eb013529ce4ed843094e3074c1024a6f89f6147a536c5cd0a4129ae0e48a5a94d326e40a346d78f3a1b5a533c4fb0a4929962e2852094c7073c530c2830409297e19482aa94bb07bc1004a5b85ea0a6a52cc29713fb27f437b4a578712115a52ac78b0d361c4c1a049fd8d3227f2529c5b70c89294617f82dc949f1cfc3c686d8949b0bac14d4a4b8efa1e82524c36f0a49291e0f382ac8d3b1a743b34a45803a290e1a5834d0761266e149899b0a25290618b834486230c4404d4a3f8ece1df43a04a3d83d60c4c1574a3b84ba05860b0809a8d3b0a5434e86fa8dbf1a8c36f4a398e7a1e743bb46eb8efa1baa51bc27b01351d8e3ce8762946b071414d4a338d321d6427b4a3187660ec41f28380945f13dc34d875a945b12cc0a34a2b89ca1152361c6c30da31e5c36846e98f3a1ba2514c4f713ff27fc39e4a27944e09fc14188c8944f21041438856944b074c2bf81fe9447261c38849b993721b5a46cc8d90039282e5058866944311fc23a8934943f1f4c486809a943b1e343b2489f913e1efc00e4a1b8d361cfc21a4a19925a19cc49a4a178afe075c1004a1589fe1492509c5e10bba284604483bf0d6e1e5c3974a0f87a21352506c2a9055a059c08444378c2610dc2924a0b83ae2402504c9b30681281e38b875d8ebe1d72502c4770c59280e2788a018f3627fe3ce875893fb1c441a049fb883a115a4fcc9b10eed27de2be852093eb12b40bf84f093e71e343c549f1884218524f7c4fb0ad6151a4f6c1630186041a4f5c41d08a927a620f861493cf0a444f2c6a30dfd278e20e845293c31bdc4efc79d0d9127762ce864493b7270437e49d9896e191a4ebc4b7085d275602681128d7f022402a86b50f2a1a92125c07904951a5e04486970d7d274e25984f093a306d414749cf80f202d24e6c1bb051d272e0d681f293930a0c0fe49c78b9207742904993932610ba4e2c28900be080a4e1c98b0f3d270634f8742937f092c12381a9044d26f60c289b6937726cc19d49b98f3a1c424dbc33b136b191c4d9c71113631e743cd49af8c3a23f2213c4270c2926b60da81fc8edb1e9c3b649ab8c3e2212380c7a70e0106ae0d5850693530cec4d3c78b134b1e3438949a3828e050c0368127024a268600480890d1a1e5c35b499f828e050c03981270d621a46004868f8d221a3a4cec51113371bec4ccc77d0ecd265e3c489958d321bdc14847198d461c624c9c71113231e7439e498f811a023c195498d80120efc34787850e61262e34d86f893131e6c3ce8788930f1e7437b4985811209dc35a87950de1260e0e7824a9303073c14d497f85ca0b4c123418b832a062c04d497d8ade07bc101497b914222b4453897986b210b24bbc3cf003925d620184b109ed25ce25184d909e125c64498557112925be1b7844092db25b44a7855712a125b62ae855312ad25ae448855d112925a6459885912ba0c044b3c2730671259615982bb10f1258e15982b90fe9) (q (ReplayFast.packedGroup 6 0x1d4e432801c8e93237400e474791d2007239bc82300391cbe472801c8e5b211400e472b91a20072394c8d500391c8e469801c8e1b1f0c00e43cd879a00721a6c34d00390d3e1a7801c87870f0c00e434b869600721a8c35100391c2e386870a8de71c3437946e78e1a1b9a359c70d0d651aae38686aa81131d4c04440098ea60022311c7850c451b163c286c48e3f1e14391471b8f2e1cba09fc797027d1c163cb871e8d5f1e5c35746a18f2a1a82016c71b00591bb638d86ec8ddf1e3439446e18f3a1c1235ac75f0d691b063af872c8b1b1df42c643e38efa0f8a12cc77d04b11af63be877a8d731df439541a58f4e069205dc7a70175188e3c186228b1b1dbc2c6448f8e92123a35ac747091d0f8e39b83e284b31bbc12c41a58dc2069205dc6c10175022635e80888d431ad404446958d720222016c6a10059002634a8008953301045954a4380222b12517c563145d28c65218a308d7f00fc35f4a178b062d82291c56b0a45099620f8264833b11ac0ce405b88ea016a4f6c34d1531272e160828e8bcb019450b45e387ea178a206c3ef08190d961a3836489bf0fd42f2438787e6137a1b3c34706cd0d8e1a3836280ab00fc02a4053807e014a021c043070d102e1f7840a89bb0fcc26e40f5808203d220dc3f708350c56190831486f70d2c1bd4067808a019a084c0470211041e02381068df309844e545f187fa17c20f9c04903e510a61a7842886fb0d2c1be437f86960dfa0d5c3510355141e1a88506871f0d341c7438b869a0e2a1c6c34d0719124e1318b688297052c24946bb808e27b2047c6f9011e1aec533c4b716491aee35d82b71036290618b8617160a20ca383c05f17351aee5eb8b6f095619ec417431387121512187c389165d03a635d8088811f1be45c0842b051a0bc4047831305862ecc1a28805061e03a2189c6f90e0e0c4c1fe83fb07f22b4c30b854f062e199c48e860f0a890c5631d866686271c1c04786f905e22e04215828d14820d14074c2f106260c540748b9a94831c1c37c82f1061a0d124bfc56b14cd1a3627d852084d307b4134468b81e622a209fc68d001103a603c814f017e04fc07483d1001e074434547078e0e19ec37c47078c36223c381c4ab16951a2e11382428c17015c0fd430f85e21a2c187408f8df20bc4047861b148222222e9c05f151d023e37c808f05e22902047c6f905e2023c1a243cf89ae199a047c6f91702023a169c71b0e0d023e18c82d305e2023c0468079029e0314068813f078a0f441e689bf079e007220cc7a70e050f3e0478b8f00be2ed4305867b08310b4e1788641061e01e4169814f018a03444bf8b8f16ca074c30583e9003a0f3c2e94a3b815e28ea53ec28114f91d0e27f81b28df32e543fd82c305222b4c37c86fd0a9e185c3c6875f118e1e7c3a18645086216741a9850b0a462312371c10305551a2e03c82d3029e00dc09980e8838300240e0868b0f2a1b8a5cacb9517112f6630c88c097af12dc5b74bd584360b5a4e7c63d05ad018603089ce8da70a0404d468f8256002434786d297a7105427c4bd1958222e2169c2e5029e0b4c1214bcf80b204825e6c10505552f2e0e881fa979303fc22c4bc7854e026a5e2c61912212f0e31e821f05ad2f062f5854a854f011c02482a693b7276c1494bbf8b9214a25dec6290ac62eee33c88949773074c2944bb793ce1e923b8c49d16dd1aee3b886ba88370f9c20d4bb5838629ec54782430aea272a4e7c417139d2ece15b82c30fed2ec60e8820487030d2c1c04baf8c3620f25d6c04d07652eae1c4845297530d4c2944ac781f211523c5cac70f152e9e0e98a668a47074c27d8522974b0ff41fc854a94eb0aac15480fb14e92e8e0f582a89743155c2b18902973f0bfc5cec0ed055d2e6e18a831301352e66024804b0a9528de1428a36972f0c9c194809a972b186430b88c115ae231a5c9c6190c3622325c8c61b11112e3e02f80b4971b16f45c5c4fd0a412e2630d887e96db186c3fb47658c362242313cb6d0c9a1e7c3c687650c4e14425c3c32905512e162ae85109707203c5b98800970312745924a95952a1e2a5bfc5b70b66254237fc6470f4a1c6c37f829496fb193450dca1b0f3d2dee0f685ef0a8d2db65b6828e96f31e7c3234b7789f615125bac61b111d2abe02e8aae96e707bc5604b7183de0ab25b7c29116db1be454aca950c8d2dae07684d708a92da62cb822296cf07642904b658386086c1214b63843606ca5b0c28916bf018c10147218f0a1c825aec2b710fd2d6e0f7854716b319741544b5783de01941014b558f161e343bc46a98f0a1aa25a9c47f0b0a01941da4b518bd615125a7c5030c292d3615f8b44946710143cdca330f352d2e14889db93b610ba39ac4b30c8d0efe39a83be9693044c4d28340968f16743294b45822a1b36366875f16871bf41484b4188e618b259fc47314ed099625f849a82c30ab4155826502c12cf62ae8b3b8b5626243144b2389562c8c5964b398c261532517c4050c5228bc3c54b378ece144259aca3f0a1d2cce170829a966311fc2c28b2f80ca0ec2596c4ab085d2cae07880ef13410a5e15f829696530d642874b2785e60a6a592c42f16471d0c3af87a30c8d2c8607684d708b52a463258a91085d2c7e2358a76963b101458dc645163327e43014b178afa149258ac1e71419) (ReplayFast.packedGroup 6 0x29e43ae8768992326c432247678c8a1d9c59446018ce61804550c6751135180633488b51156325c23b88a708de22a43df847f071618ac33888b11142101425586470f3e1e84377873f0d7a32442168aa1072e18042ed861d16ee22ba550c405198222bc27d8aa0998315641c2839c994719c44584c978c5a325c2b987bf194632fe07f84590cbe0aaa64bcc970c5928063218a0109dd32f62d588ac982f15f4316489f819e036c07180e10ff2227c40e819f182e05e433488b5113a228c3388673116222ac259802b1412193413a826f0f4a2a6465dc6a30221305e0da83530b3a143460b88ac997312ac326416988ae114c0b480bd020d32de50384f4996b0e3c235838c8d5b1a843568070996715cc3164cb1880a13d2657c275068127fe4ff842c8c030d4c1ac88ad0c0217ec139859d177220fa656c41d088132ae1c18ca9809a0e72653c04d04d607ea652c5010c29328e2c2838c8dcb102437246cd8d9a0442583cb070ec132860bf89fc9447288c1484c9f8b5e17f264ec991085d326e20289df82f612b44ef4c998c4222a251fc50f147e10b264bc8a9192b15cc649c61d115d1cf60bc842f0e7a0442648c42b12f52cbe256840502fe2cba647c2ef15fd323620e8614991706bc31681fd040211cc0558066991305ec0884c878a5210f43164b2f89ee2cbc3014c8589f61522532c57914c927e632489f90bfd320e1848177067503ae090818f01d52d360c28b4c99030cf463fc60318fb1af438a4c7b84e616cc19e89b30c8931de23089e284c3098463b429398f20454364898713220a4c015843098f3008c0128a72826704cc16c4c77835a088a13ec28904f92fa63398be898eb073c16f829a94e729cc1494c738286051c0ab807318e31abc35b4c6f8e3e1cc2636cacd0eba04445b584f097d325340bd84ad0b0216142be895f12122fa44aa4c6b81fe27ea634c3630e0a1a9a504ca090c99319e32289f90bf93196179829b0392310a631c9990f421912630c64513f217ea4e1c64513860a3a62fc4b7143627625dfc1dd177d317614d81c91855316e40b80cb0e55311e41980dd188d316640d80dd0edd315e41280dd0c653156081842514ad314e2558b7c98a327645008c4e82df04940b78142989f10140bd8a78989b180c2fe84090806284a625c1b50a2126f625589bc9873244c61c4c4991fe0e2449c4c479066032c39b4c45915a2b044504151860a054419d4c4381ba032c3a4415182a20b2a620c0cb01ba1c8a61fc7ad1042284261ec50303e2151a526c1dd149930ee3f288eb142130e63ec88df142130de0c08340986b20d41798856986720bc17988509863254433b8944985f09ac2fe4c2d862e0aaa615c82f019603743c24c29896a16c43214c2787de0fcc2774c2587de0fd42fd4c2389f615a42904c2190921ec44218a10983f245c47187dd142130762118614983705e45874c1983021a5260bc4ff0a4d30560b9833a8a2f2f9c28b85ad0e35304e18b82a8982324a400d801100321e0a3cac90d0f29303e0c28a54981b186c42e4c0b8196037444f4c0982fe0cea603c0cb01ba1df2602c041007e044a601c2ef05ee207a600c66d0cd625225ffc3ef07ea18025fec2f505ee205a5fdc34f06a218525fcc3ef07e613d25fbc66f11750f6e21783db08612fd61a3843097e705cc182833a97e319bc4304bef8b9a194a5f6c17302ba044228bcbe70a2e0d7438d4beb8bb6151a5f4c40513bd23d623c88f497cf167c2884be5893e10ba5f1c36b0ad2147a3cac0110f292f8622682ac8d631c8435848e1917a23825efca2306712196008886493fb27f41484bdd8bb615125edc7630e4d144e3b58512976b172c2df88e590d623925c7c2a9055a059c5c0c0bd02112da60c28179105d2d86444801b002200643b74b3993222b9a597c75d0efd2cae27d85670a412b1624f84a9077d27b627d86b90d7a180c300859d0bb6147c2a2835313d70e0c1cc49cf88d623d62b8862c91e303b415148838022220a476c3ff0c05208e008882291d32ce422d41a58416069205dc0ef0175239600d801900221d4a470c01b003200443af48dd81ba032c3bd48d98b5e2bba469c45908ae196c46948d583920a6a469c6130a891b962018a1080130024372821691a3188443748b78c26114a370c6e10e21220e00d8019113d219600d80190e5d1e5600d8794908b127c1c34823803600643bd47ff84e6180a3efc56709f61f4e292852107d60dea3e7c5ed0a891f2e259817f02851f1e4f58b928f8709bc2d08a1084970b9412547b38d2e1d522cdc5ed0a02166a1a2c27f06891ebe10d89cf00351e9e31f849a8f3b13f430a479780ae02d209cc13907991e5600c87488f1b0b044cd431f85ca0c7a00ec7e700391e163ed87848f071fbc3c1477d8f561df23bdc7eb0ef51dbe3dd876e8ebf1f043af47538f6e1d4a3a4c7d311b11d1e3eb87488e6f1f8c3a3472f8f5e1cda396c7df0e5d1cae3d9872c8c671f2c39542658c660992394c3f913d90f4e3e783d28e471f34391470d807a1c321a6c04b06991be602486f8871f0fe41c7438b87f20e2a1c6c3f907190fc63e7872880870fc41a4804287a71f1c1e9401b80360f4a008c01107a5006600c83d2803b23b400e478591c200723c1c8f500391df63ff801c8ef723c400e476f910600723afc8b70039))) (q (q (ReplayFast.packedGroup 6 0x2e641c5847f1419059e5f08ce10ae618b40f78ba5001a004c00b82ad0552059c6788ccf0a8e307427d82010406078412e86d299eb05fc2598a0299e70afc19d4be18ae618b45f08cf183de2d625f0c1ef17c2333a673c4fb03b2071c1a6854899c315cc31681ef055a0aa46708ce7089a19746674ce783de0ab402385730c5a2834576811b071629742a481d5038a0d42670c1ef017a0ab260ec3a507152a86334832105f92196414886493ff27fc27745cb924a16fc2e58822932f15d41c4854a914f18e460e489b839a0a6a2d2c0190022039215bc5a50c890a5e15b88b5052e19bc44d48a1850a09ec5cd809b0e0f03ec157462781fe118c4fd42b7914e22ac14b889b02ea22cc25982b7050e09fc458883f0b5606ec31342b782ea22cc45388ab132e12cc14b889b0e0e22c42d5864d0f3e27cc63582b710fa185c45787bf862e2c12383c297113605d445988a71156265c45084b302ea22cc45287bf0c8e1e7c4f98c6b0c320adc16188a910fa1fe407f81ef12fa1c1c157499782ea22cc14b889b0aba19e445848a7852e19ec44d44a7894e191a14bc17511660a5c450c617115d0a5e14b88a7114205d445982c10aea05d445986190c362d2c454887d095a0e240f788ab0a92119427288b6852f22844cb88af052e2a843fc4297852e265c45788a10aea06d40ba88b3058205e4511834104d605d4459861b168a21f402681ef03fd0a5e0ba88b30582339c6708ce713161c4c37e8acd114205d445982c10f7a228c67887f902f20cec1a08111052e094430d815b01462aca678c1751166154c55088ae99df03ec0904aa188ea05d445986190c3622a4550887c99cf05d44e588b299c3261c3c48c6a933711041a9899a932f05d430b88b2914305d445988a10ac2265a66bc61b10f9265e0ba88b30582265c6354b9f973e0cea65ec065040931162b28a6e95bf07bc0ba88b30ac6157462245c989f6172456f4c6b82ea18a44594aa1871231aa050c0a5014213d2300c063075d05d6300887d19c205d415c8aa095f31e6c326497b805e019a26cc35915f105d65508cd7114622743de8669116a180443e897b02ea028c670818504d6013426c830706121bc435b87a50f461abc4f286df0eba0a4442f8671116209cc41f81cf164e081440e8585096622840a3804f12ea01ca26cc669116a33840c284ed0c0221f419d86210e2222a460584d9114d326619d86f1860e0c2434b86a10de2191c25084af19260efc13b8c978b5219124bdc669116a25ec38889b10ce622ac64b8cdf114d325e300887d192e118464c4c978ce622ac3168669116a153c2c08cbd0b0a22c458d8405114125ee6708cd708cf06141a041758ce619d444d817519c2180443e88ab030a0d0438986cb08ce19a445a8675113622ac670818502ea1a2c4538461192e19a445a8ce102ea19d444d88ab0d16229c44fc4610c591a2e0c2834118161c42233c68b022505d666b817508ce217c33487031169119e670817519ce22a44bd889b08ce1b2408a818519ad119e58f88a10cd222d43b18c0b1156119c3168cbd113d25ee670817519ce22a458f88a10cd222d434388ab12f604543648c0b93222cb24bdcce10cd222d40bd881d181622b4342897b116105d64538cd7154213b46708185167e22840ba88a909b31184677417599c219a445a818502ea180443e87bd113a228c07981130d921b2c4d8875b0ce222c413a8cb10c8a13643e14ca384ea1f0e2d887c282eb19cc4558cf119ce22a423588a108c2229c300887d19c203c40ba81130d961d6c33488b5095613dc2028ca299e3338433988ab02ea339c4548cef915618b464bc5730b02325c4584ced836a1492605c2ed0536073460548d38712234a675c18519d312ac2784ce78c02188443e4ce58ec6143a5edc50f17b60e6244fc60110fa153c2be88ad1652143c288889f114d32f633488b50b0215f465e88b099c713ec27f81f299c31fe4300887d0c42187c45488af08de32ca66fc4ab0c8d3376323864507be12843984cdb86720d046418307030e284266cc4db09b228424f0c4b316310a5e15f817913c20a5a611c5b316352c6658c864c966b16cc326497b86b2157c1c885ab0a1210ac2558b3512f529ce27d8c230a3e06d41a98a728c03180466bc673115533062d0864499271f0c32246019982324c3004a039406191a668c7190d460cec5cf8112992b00bc01b820091eb00cc01d82008c032a8464a862d0c0233042218669116a1efc47a885f0e06229c239838b19a133564f3874499a701341014c95992a3302300c6011541274e0bd89d28c0318043fc82bf10be330447a8c9383de324a47ac6010ff2330422188f519a30aa432e8c93199f15cc2a548f58cd222d445287bf071e0e2c39481ef11ea29dc1d282a9055a080c10088ab08e60bfc0b3826b039e075c0c288a704fa0cf441f8b7f09561c44666c9b10c9933066608ca2999716ac1ac8c52993b32743ac4cc1915233045504cc38b56157c58d4cc19982332c66188aa9997330430087f90c5a061433488b508d6118445088a7080a33262558a79198f1d64662c9b10c8d330e233862c998318043fc862b0ce622ac0c28573192f153c33488b50f7e16142be88a1071a22b42d58c97114e278c20e84d719621d643b189b10a1e19341a9849d0881325e2d584051652) (ReplayFast.packedGroup 6 0x2c72225c75f0c661e143c1872d0e5610141398cc2888f18b46bf8167088e1184071844b03ce1cdc30e8746889728340228200888f18b433984811afe0a6c41486710cea19a4223844b02820bcc06e8a1f03ce1d7c39b8c2b18ae1cac3c18559080a308e1398c22943f07f4055828a905307ac19382a8889718b433984811afe0a6c0738c9503d620a2223c321088e112c1554829801619cc33a866905fa35ec6c08105143e20a404d4d818ce619a41558a5f172e287c414c8f91252245462888289aff19cc00980cf018202f424082ab02ce197c65a845a99d7165431686730ce20e946a38d3712921f9c49082b9112a35fc4a881d71b0212044998c0b0eb233ac26b8d851b0e0074081842508b6059c65a4d8783ae0a6c31686710cea19a406e802f0072059c1028529088e090417e4d8583ce2b540558b969b031f9c23080cf01c62c5400e4d7f8ce21f9c3168d7f126611841c5893f1afa18744ab4d7f8ce2241433989491a8e2de62558b791a331cfc4bc4ce199c234da683c5ab0aa2346459447c191720afc43345958cea33ec1d28d810f8216541c58d7f1a0d360e0fe80310405165633a862d0ce6358c2308d230cea2c8c6a044478c760c8418a82a9055607ac22385f10b2a1852321c4ab132226c44bc84350c8623141a9859d0b6614a40e988409b0318b433a86731ac619c433483a5057e0614433887b10ee10146c084611992348a6c0c675074a0afc3db8cfb071621bc6bfc61d1ade35f60f781e09af70a0402b8bb09ac721c415f88c2874b19a46b18d7b057e0e94685c6730cea230a1d2cd631af60afc59f83a50cea342c6914d7b874a21ec3398871074a2cfc591886c9af30a041254d7780ba0dcc1d74d758b3a147a6b9c5b30c8935761a983ff009a0eba084c0c30211348e691886c9a7335744a14d259a4a34e26b8c063173535be43a82bf118d35b643982bf118935ae02e8d6983b208126b3c61d101d2ee62ce85b30b561fcc5dc880c9a5f12ac6974c9d82fe12b464e4d6583ae29221d2c3a51ac72cfc40386730cd2343c40543a58b0a0e943168b3f08f219d46a088bf1646230a694c6750dff34a446043a5963e0ae41d286ff167e222c59f81670fb7187449847d78bb617fa37fcb3f12550e961d287db0dfe059c58f8a7708f224e42c281850cd2250c3eb838f18161c443648759067a29e417f83ff05560aa407680bd03ce043c3a3804d00720eba6b0cb0512b5357e1458204954302f455082aa8fb719a43ed82b91132059c6aec61d12b51f6e59187da9a9712ac2d98d2e8fb719a433982b9163e223c4a687db14ce352c4174d5b96721c426acc63505c60b626abc81b05ee355640d8d538196354614d81c518b1353e3cf8a1d0a29353625987f09a9730ac0658b149a4f013410246ff85722c7c44643a59a4e2c7c37f83a50ce224fa6a4c67112a10e9613586710c3a0e926a3c6710f8719a44af43a5874a255a37fc6ff1a4e2c7c3e181cf04d60e9433a8d330c3a35164608273109d350e69f82731a8319a44664d3f8cd2216a69ec8bf04e62132699c8c704e62152688c8c504e6214a37fcb3f1a221f0c0da8d33057e34f433a88bf0ce6230c25586fe9a7b0afc3348d3b8cea23321d2c5850c5a07bc10183a503c134e6101806317360aa233ec67d0d0a1a044af467d919219f44664d378cea1a1e33888c88d071a0c34388c89a6734cc33888769a6734cc69ac66910f534ce59f886d036a19cc33a887110c212ac19a82731076074c43985ab0c9a1e7c3d18a1d0eba29e42fc85109a630e241d84d279a22349c33a8cfa9a5f190c3cf873f165934b622080cf069534ae3cf8a529a4f161431687c31a2211ac69381cf0cea19c467c8d298c4221fa67cc2b919f1349e44682b90cea2302690cd2115cd2a4625b8a909a4b011402482029a470afc45f4d218e7e1e7c66f4d1f9286347631088989a23344433488149a3716ac4064d119a22345e33888109a2320143d587c304d6161468b880f0cea1fec68887f703de080c0318b97055134662558a4a9a2f1f0c68b86750ff5345e0da82730fe6074c4068c638b56318c68ac5ab1a2715442884d1192c609cc0e787f2993b32742784a5b92c61fda3e1c6750f8629dc23c880b08e6201c2c2826b163e2024338881103fa1fec13987f30c3a203c0f787f712c6296c687cb2310290406080877c99c30afc43b47c38f861614135820500ba07f467086750ce201244648921057222540f381eb172e0aac00e8101013534361ee8a109a130afc4664d0791820afc43747c38b0a09ac102805d03fa338433986690cea1f0c59f8d071a1222fc4618d0b96462332684c2b904e63424445888f16462262684c04903ce07ac5cb829b01360aac08080e705e61caa683c90d1252341659189148f871f0c67ec86b057e22f23e1ccfb03d601243e1809a99f733ec67e887e99f70afc67d4d038ea60afc3af47c383ce1f0c52f81010ebd1f0e02482bf19f6079c0f58b970ea61f0c04d4d01895610b267fc2ed053533f643082b50ff51f0e08082aa8c9309d40a1864902521f0a67dc96310b933e641e8273112933de4d889d899e3161465e4ce18b0a058e03182048213058c0844be1809e0452369c73104261a5212ec1f1055907865ac854a815707f4055820082cf2f840b385730c5a33c40f78573199e)) (q (ReplayFast.packedGroup 6 0x15ac6424cdd8b56318247ac17b096623d21c5c04b071533265cd8bcd013532d6055806704010c760f5831d0551322e06f87529903110401c80bd06a131c63408908856b31c415a82c3112d31c643c82bd10b9163e120858f0bad315e007802f192a00e4102852504b613ec0f94c518a0607a42a34c4f85c628d2612cd190f3d2c5600b8b1486ab0d5421a497b815625ea203c407030e13da611c2b719b92fae45e8805057222224bdc97b04012ee667e880494b733ec52d87fa96f700e41bd4b1d86b2285257cc9570c3e225254dc95714f3187449f47db8fb624aa506c61d1221282e416861d106526ae445861f1261263e4d5890292c7223c30f89468f83187446347ab885218523cdc185080a320234ec5af03761a7468944ef92b6187c44c444983760a520b7c3a50cd219d4338867302de1eac40088150ff62044405840509de1e6c40681d70afa2bfc60b89630fe2032c17982e10f82156440784fb165614945bd83eb02ce287c2eb81e90c6e1f3c2f68977071611243338033131e357a4b1c405096605fc47accc709ed1f063fd881518461fca3cdc3a5100210142af85ab0b2a201c32180e10fe1190e259817f15f11656202864289df0e940b788010ce6202c3388811080a19d43fd8669102a165440384ef0a9e15f468d864289df19cc0b7880b0cd220542ca880709560e9440086750ff6258c3fb86711022101427781ef0f362ee432687a30f821d7419a8a788f8319343d086bd1632157c40684fb17d617fa3cdc1ef11ea0dfc28dc4fb16b513be339816f101619a440a8595100e12ac1d288010cea1fec4b187f70ce2204420287ab101e0e342ac86430b3a16cc2d587f3101a074c60b85210902183c30984fd0a3620a42f88cc50eb213bc26b82a58cce0a9422d464389562c6432683350f461d7453c459582de19d43fd89630fee19cc4058671102219a440a83a510021eac321862d08c210f41c58bb91afa203c2ac859509661fc406680df162a1df2321c3a502de19d43fd89630fee19cc4058671102219a440a88010f56153c315857d0ae620341c685ab0b2a12cc3f880cd01be190c3be4595880a2c6432683350f35146e2be8671102219d43fd8669102a20143d582a90cb22e5c30a80ab0a36074c5dc87f304e62c6a223cd67101105be33986710cea19a41d284470afa15cc0b78d630f8235b46b78a0b19c2101468385ab1a46165406f8a0c942b292c2874a0d942a35fc40c459582de19d43398d63074a1f04223857d0cd2282c6b685731ade19c46708d071a4616ac2028595071a153c50680cd142a21840c28a9a942b0afc6bf881e941b19a433a816f1416111c2b983a50b2a0e343398d6319f6340c0f38ad5141a197c63b8b231a45282e684887a8b2b004c00580151a0505be22383a50b2a05bc225c04700920ab20b7ca1514160a6c2b9857d0c56153c33986750cd20e340b7844b126e2fa441c80cb05e603743c18cb515430bfc56a444b819e038c321878282df0e3414d86730cea05bc6128c4f163a19d4339829b189e16ac550866905c203740ba844b03ce2b5458a864505fe197c3cc84530832184c514ca290365313e462894510a610142d98cc91afe24bc0708830984b19cc1798b1d128a20c4628892f019e038c321872c963b19cc2d58b1d128e20cc59bc4051afd2c762d586450f3e2874339867516522c742028d7f103e2da454d4b1d925a033c07186430f092a6e2d586450f3e28742878357068e2ca43d086bd184a1e8c3ae8405153631846bf8cb10bba178441587ad09ae336463b882c82df0a6c339867511ee22e43e488cf11fe240c48081850b562c741148c7505e605d4412873509661e943cf87a10dbe287435e87cb028e05bc2878a9b02520f740148c4d00e609bc6384b1d8cea22e433988ff030a211c5508b1d15aa0bfc63d4b1d8b5618cc62b80e3152223ea550c29b0cea032c5504a0b851a15cc2be86730cea19a40da81f9039e0aa417f8a0a942b15cc33887e7120a0e346a3857d0ce2254433989490c5628545bc8932942b1f9c06780e3003a190e56a8b150cbe278a2cac4470afa19cc33886750cd2165469b82b9112916566a183a5163a165415c888f19f222422cac3a5163a230c46284050b5635fc40f8ccb01c222fa223c6730ce219d433483a50b2a18b46758447163a350c59b8d85118618b42028c8b117e190c3ac8c4f103e032c06e875f146a0bcc42085b31996314c46283531429322e07180cf01c210f43af881f191635fc29285ab1189361615c888f080a33e44488cc91116038c067843d142a1dba664c18519913546605875899f316ac20282b91afe206c0658d5105e633e46614b37874a2c740da81d7039e2cdc15c8cf9111e22446c0c40519852cde46285ab0abe2cdc3224d7f82f612cc57c4d4391320ae44664b1d91720ae444244478c5a0a3433986750cd2111c0da81c503aa075c0e78b1d055a0aa402382ff0896040c1c58d7d1417282c65acd43119a24244a6895b12aa34fc0c2833d080a15642d78c7e963b073c0eb81d5038a19cc33a8669009207bc65a844b163a120408184250556197c22d4b1d8cd207bc2308b1d1a71344630e8942963b07bc0e781d7036a0a34339867514172c745058c6312052c7658e894510a6253c68884050b66156458d4b1d8b56318c2af89471a66) (ReplayFast.packedGroup 6 0xd2a1fbc9591282241c560895287e324d441b84d112c10f2e49b8839099e130460843c989a212fc266886487530d4c676409992b216044ab406780ce0ea4492406780ce24a46d180990a9e20143378daf0cda22f417f8915058a06144d48628878315cc50243a980ce19a4494432b804a1afa11ec2bb06020ce20f9c185161d047e1c28d088123061c65740678122249403388bd07f60ff46cd86170c3624744448a7d1b6102666cd86170c32186c48e8911111203fc474409788de305a048c0670cea22f2033c921012e212c139832d013217cc048828b07e2249411e888900ce24642d586450f4a1e7c38c8a1d023e24742a88d15163606d43398d97122a2fac2028cf111f1047e4908097109609cc43583f1124a08f4444832d07f20ff466781e91b2e312c5f5409790d60fc4492823d065a0fe404c809707f60ff463a832b023e24742b985450c1e199a08fc23d1ae1019e19686410132025c04883fb07fa0f242be823d10d6075c62b862d079631d419581f30402047c03383a90cce183c29241f38afa18b40eb8c571b3202641e081f3035e0a6c3d78525048210f410283a906f50f2e6cc857d124217cc04c83cb0782175c50f87af03e50f261e4823d11110fc611e8b908793186c492423d87fa0fec1e583c9078208f418a8882847b21ac2ca891903ae0a6c19689210be60264305854f047a0bcc50681e7143d08f643585951232075c30583f70c820cb416389f705360f241e583c110ca0bf45a083f103ce08f21fbc54f12420fe41fb8c45192a23e40f785591239182e320886b058e165448c83c907960f0430581e7141a21945a083f101c624325a0c86b019e2436533890c941b032c5a0460b865a27dc0eb829b01320f2c15680ed017a182c17980dd044a1d0c1f8460b900a075c14d832d07920f2c1e0886505fa05e411e8c950afa24941628ace847b075c14d809107e2039c27f81b30c1608f403381fa93ef075c14d80d701a6031c17e83f103ce13fc0d982ad047a045c0fd459590d627dc2ca8925058a201406b80c707e2079c15680ff178916564fb89210b5619143cf8a1d10d60fdc5d2891d0aa2143c1a9816f141a19cc5a9890d122a165447c49f790d627dc48e8617124a283448686731a0928361fc83fb18ee036c06780e3162a0fc24fbc921174a2cf4492486b924221ac4fb891d141a24646d28889174a24941608b3c9b4b21ac4908a0d123216ac32287a513ca2ee61598290941b27dc48e8d990ad636924fbc86b141a27dc1fc83fb0c3a244463b8dad12192836435832d05820acc5dc8925111236ac5064db38942328a5d2c1ef0ae62e926cbcd970671085e10b82cc9b630c5c33344b98b6212e432648e987f20fec1fe88e89b5f0fec1fe862f0ccd36b6334867312521c0c48a4dab87f20fec2378bc89b530d642d58b7c9b33159c6cc4a6583ae29926cbc3fb07820ff46cb4da781ee0ab26d2c9251b47185c6cd8ba5123936861808c089b3f12ac54a4a7d87f20ff4307854c9497292c6a14921924229f4338892494fb248453e8d9b8c2e186c6cd4d9d84e228426cdc91d03de22226ccc3f907fa2dda6cbc2ff0602324c3334a7d94fa185c48e4d958e3609b413886b69b270b8c14d4d718c3e2222625c0c701ae0fc25a0c0dd07e129f62b78ba493ef185c49247af89fe071c4fb431185660a3a16ac89f16820e2a124c4ab1411086e49988770e0625220a7c31105ca005410d87af05aa2d9451d81c314fa0924097814e85ab0b9410d87af18960b52188c2e50622086c3d7801b189635c26c8c1f105512a060768ace829f0fb40a747af86220b9403e8a810f5d2d8e0f48b62989704bc53ec01514fa2d92123c247048616746254d8f92a625742d589608e67072c2e787329b1b17046c64a81802a01e45404d8d8b9e006a6c5c17914b13626237847f0715361e33987d89b0b19cc4614d838ce6223a6bfc673101535f64a58a0f8cee257231fc3c7141d0c4617281350c7e0c426bbc47312dd1e2e3c586289aab05046aa4d2b931634aa58ec5b7163935c631e82da9adf18fc09a82d8958f109456346c781d21b1c07a4d6d894228426b5c1a70f05359e0658a351acb03743c14d638392076c3c14b638a06070c5b14d5f883a05a23d3c1350f4d351e309851e99b30b0c1484c938c7618dc31c8882990309d46494a738ad229ca626cbff18991b961f786e4987f0fcc66c45c98c2632022b2c5650b9130ee48f8c3a955f209c61f416188960582521caaf1485339e2b58ce6962b005458a460b8afe3592303c2810c15163e303858e9a8715545944c458afe35da621c57f1ad53076085816e95fb13ec57e4be389f62f8a2e2c5c51889301e0708c42914b034c603459b8c6e166a3e7c5010f9d220e45288829047249441148b380963072394c04b0e510e3e025838e871b012c1c6417582ea22ca39ec4b70e792ac602c8ab1040a096c0f94d25830a09cc5044d2382fe2bea644c0f31911346e259864c9a1310142ac83989a0f12f4262801a9a0716cc6664cfd926a10744a04cfb8aaa1442675c1ef19090a1649287eb0afe33241428162861b0c34154460b83a2182a13dcceb050a09ec6644bcb84fe24943f586f719f61dec02e8bca99f72b546b88a8e99f3360c0fe81c30ef52abe2bf8aae99d707bc2ba8d2499c3037c0668752990b)))) (q (q (ReplayFast.packedGroup 6 0x7bc27d8aad13e2339a6d5c56315a526b64d6828e93a3261c4e881fe9b4b339c6d1c4250c29366e262845d13ee004400c834d13c5365e00c801c97c711746c68cac8f2b13ec64643e98032004400d878486e72b0402483890ad213ec2118425069e1e541b98be307d2149401883ae9b1b0de41ba8d8587a6006400d834a9aef1c0c4b04d7589fe18526a4c3750b9e14a2694c66d0cee257a693c93512b20e3430e894119fa139422e84529a0f10ac4e189590c3a250467e8cd58ee2133a4e1c56909f62ab454681b50b3a270a361c18508be1074267849d0d85334e20e84cf099a12fc3ce882299a3107c4114cbb808e012c22b4b91925618844454b41919a1c0c45f4915837624523d3ccd5125a2b944a2460b857e23ec47b8cc91209111614886fd159a1d7408884451961146e28d87a70c161f7633a88f88c17146c3d385730fba182c320867516811f7644f8d288f4f146c3d38d830c3e2e443ee867112ad1f765c8860b057e18943d3851b0fba2864148898b0f3e19142ce86fd138215cc3168d0708620d4c5378d4915ca2ea633889049723182c15f86250f4e146c3ee8a190522262c3cf86450b3a1bf44e08d830c3e16cc2d588e30afa10c41a98a6f0a52074c42a48e38ce625123eecd830c3e2e6c339862d0ae6251a3d3c60b057e146c14684ed0e061e9c48588d70fa2222c338821b11c62e423d3c51b0c4a19c43d38bc7112a227c30f857301311e9e30582bf0a361e9c3ee4a7582b6044a3d3c51b0c160afc2be8a750521146e30586410cea146c69b8d85168219d459f87a7071a22e43e0840508c2107463b8c1713f6135c32f88c502062b542d5875f13cf280424e88648a3719cc338810b02de182c312828d1976086c28d8a1905221bf44c589c10f3e19142ce85b30b5621444a281d30afa279a28dc10b02de19c43058673051a32ec10d87030a3634ec497451b9976042c0b7860b0e0619c4339828d0436146c3ed8b1f11f624c433a857d19a216cc42681d3175133462ac84050c8a2adc630879f04d634f429786ef03a6349c1ce451b830a042c0b7857303de146c49785ab0c8a2adc3d2826b19a6334265dc6730ce2042c0b78b3f0f4e0e3465d8949153606142308d8c9977042c3d3860b0ce605bc65d8c5708c2305c69d8944997732ec2be862b030a2cfc08587a7071a182c0b78d971aea35da6ccc15f1961365e1c689af1b1b27ec4ca80ed0d92044265dc10b0f4e182c0b7889f197635de6258d3b8b56326265dc89f030a19d4085816f1976187469d81b503a6351452c4cbb82161e9c59f889f135e182c0b787e111ce24f465d828f036a34ee085816f175132ee20281850dfa262c3ae87130f3e13dc658846701223304257826f187d2ea60c28291168a262c0268713040a09ac23349e7975210c2305cd470c163454085816f0ce219a433a87c30fda233449389e712b618744a18b1f121206145a682911696014437e898b093e2b343ae8713111232c4233815d070e09bc3d949e78c16345433a8669119a042c0b786710f86351c0c280b31a7e249c2b989e70e8a10c41a98ba712aa2b94664460b997619a468f860b09dd32ee3348d3b0cd219c43d3895b0c3a250c2308b3f071a31dc4fd80ed09ae24243e18d47057e06146588cbb0ec11e9e2b981ef0f4d29f60da8a7c9aeb31dc26b89950eb232c26b8c5db0b3a31826a3c6691a6319cc4a64d158cd224da311c9dd0a3d0a860c2846701222fe419d826f0542056c31186949a0f11ac23c8b969a0b09cc2334ced8bd6151a664c29113161c4c37e8acd030a2d345758293067602441a08cb782b6094435f4caf929e187c4484beb899a23825d2cba517d51f063e088c0935f26bc4814c99976e191264ac8850c4223f2636c8910c4224ea62bc9470c3a24e2625c93b0c3a253a622c185196e0cea5d2c61f17492fae449862112792f1e44a8621127d2f16427861d10a92e9630e888c973711842388b97927218844474b91830a1c4c3cf80911932119a3eec7dd11c7262c14847dd8e261e7c23386450c8e16ac2d884a11122245c3ee88e31906320253ac1850dfa262c566875d0e261e7c0488467067619143238cc104de16742d8849d094229d45c88c0517f232c40af869714221d544408621070d2e4644288f70f92233c3784b4389ee12241c34b419b0a233459188be94fb16742904a7586de351c6bb4a3b830a1bf44c58acd0e261e7c233833b05421bc40288112899313240a7c41d099d019e033814e84f7019c13d4a3780ce28da506c0671b1927de0338d069143019c45045a580ce16924cec067199109f6033827c8023019c008401980ce006200dc067003524a60338b9a924b019c51d492180ce2e5a18cc067063124760338a749233019c5e3416180ce058218fc067063d026e033809a8317019c0c54915933a0a3a488c83d0c42213a486c26f06710db602e836d1a6123e643f861f118d23a631d8b4e917b339c55e4889857e2baa441c56b10090fee0f7857508ca31541c484e10a921404281882307f61dea435c11116d632c2432c0390881212e25f84cd1045201627d8ce7148632d23d3c2d503c102ce13989fc815b02b405982028d8731b45a1460b8ae6227a2cacc17129d133e22f896e8983108c3d3412b817204ac36180f487fb0d4c6ba43fb86da103c1d543f986e6) (q (ReplayFast.packedGroup 6 0x2f44462429385221bf44e0843113161c4c3ae8acd030a2d344448ad306820a4c5fc833b072e028c65b45c583de19ac0598005117e2b4c4998619125615742b1892f1582182a125c15f156504ae2a78ace81eb0a0407a40b3800a146c4a589350b8a146c05989590c3e225c5908443000a24d44a5829116961bd437e84ad093e1064566888904960bfc190817505960554095424b8a36252c05989590c3e225c14886fd159a2b7444440f58ba2092a059c51b000a24d44a580f50165198617f88f08167146c4a58005126a02cc46544c38986134c41140b38a361c0c4b080b312a6248c14886fd13822b9466484448167146c05985c5919603d63378d76816715ac28d81850e06258414886fd138210c41a985c5174e25740598858800b001407a899b0c2e19844a7866f12b62cf46544cd39a562732330c99b01ea185c0028661195319e44ab466181ea266c30b80050cde256c28d8b210cc22e845694c998b7e149a611c95912a6241c2aa896112ba363c2c3840518c619146618c61036a1e7c135852f040a1bbc654499b800a19e428d894b000a03d4590866f12c2256430f8897062e2ef441b817b13352ef656a80df019a1dea590c795145f185c30c893c8f2b250430e895881eb1e5430d80f5000a042c59087bf145e224459e8bba945f186c2b584fb145e22145de8a7d8f261e244f289b1051e29f43224b21800a1e5430d87bf147719bc44c4a2f86da33ca3cac0f5000a1e5433786791387146c4b08d8f19311e5628d866f12c215ac27d87950c6e18e46c68a6f0a4a16740da8a9693430bfc33346998b3a16cc29081d310b103d600280f50f7e2e4a0abcb3d128503d628d89410c421efc44b400581ea185c30c861b000a231c460887f06da22e40ab88c505431584569415783de15ac27d85470bd636ac464400582ae03d430d86190c2e0a843f0894711ce246c0028217120500160c286990c32185c49e891b11ce186c3308005129d1a6630c8617127a246c47387e1167a253c330890317422682330c41d19a90a860ab80f50c3618640858a3b0542223c3dc8881110e33cc10b8884873718dc3ce42a18cc217ac2b78a3b02ae03d40f7836d0a8e152c27d8383054223fc4a285610c521a643c987890f2221444f289b10d820a0c1478645036a14340ff804d073519860ab80f50c36198444787b91102221c44a8185167a22444e188850ac626863148a2f14aa1e4c3c48791095e128438c89b10eba32046cc833a8dcf2cf44a2466181ea28ec1b689a10dce25221b6c1ef083a117c62a83890aea265c65d84530a921f3c27486610a062fec1b680109477055c07a861b0c322e4c48788db127207bc512893b167a0012512c9c3071632120abc157119a289433588c8944b055c07a8617118e1864460841d119a18bc4e888c50e17157456946c58c0617ec288826b0bb606d42a58cab03fd055e07a861702ae1b14379c66b12b51b1630d86c50dcb19ac44c46c583de19ac4a682a1830a0a82361c6190b1719ac4a1415781ea185c0ab841d0b16251c4ab81850d860e3437289028d871b0c4b68ad28b17186c2c5888f129a25240f786c50dcf36ac47f46c5883a117c1c485751976295c22985490f9e13a428185c907d313341f4458b8c36042c4d0889519e636ac44243df95a60f2e1e489510ac224121e4c5630aba240213bc42b07920f2a0abc0f50c3224e449f81571b5623f20abc1850c32185c49e8b9303de2b4c5118b450aba3414233804d1276213c1358a2481eb146c49188ef0fd2232c4a581571642110c51d89590c3e334c07a8907042f06141488b450dea1bf44c5805108322b34389879f0222119c19d86450c8e1cd40ad825107be12845598a110256162c16640f58be6146c590844311de248c6838953000b061414886f50dfa262c20c8acd0e261e7c233833b0c8a191c39a8c23056e09441ef85b709421b141df86e70de61c2c13b807f01460c2c08680f50256001410b4db18c6e18e44114daf8c723634292499b8a36257420e86410522262c3cf86451b1e341c4cd4a3b8a36232c4a581571642268451d8290973b229c6c64a3b912e10743f488ef1246042c51d8b9d120d26860c289a099a7146c0ab86410d112e7e08182b09643061428d89410c3a18844ac8897134307bc150c2910dfa262c5668713173e04420abc51b1196258415084450a3610ac4b089590c3a250467e862f129606140ab899b920e0e34372c2910dfa2b343ae811107e32c8465841578856146c30e8cfd1282187c4b081850fd223bc491810b051a334c22f89530aa236b414888590dea1bf437d898b08321b743ae89990e260d04048833b04de055c220886513360d4c0dc81bf0a1e167432982f905ce03940ba80b702a226820abc9610fd223bc491842b093a0fc426684bf0286208c0ab858915661a5c0948755070e1b9427942a18a36258415084458cd62572150c52b0a36232c2228443054133ce20e8b9d88be0e240b442a18a36252c0c287e905221bf44c58acd0eba1c4c150811093a313ec30a44458a36252c465818512822744222890693a3146c46589610c5e2504310889703de252c0c287eb0aea27c44a98dad10b22e7417f892119e6018c14089d10e212e7628d88cb1282188444b8b9d129536b60dd827314b12e760c282910dfa2b345ce811093e3) (ReplayFast.packedGroup 6 0x133c23b8b230fb5146e225850b92422472267c4c90f8219a469c86711536315c0028447182e312c36785ab0f3e2874267854f0b0a143c4d7840506b21f6c06a86431415133e60b8c4b1536315c1c78a050fb6332c4d78065166200e451844c9899207860f78573196636240f044c9800a103c40685730cd220540b781ef0ce2204436787a513ca0a3c0da820103c222cc659440f83de2d644f743fd88de32fa1efca0706810ea63d2879f13ca1cfc14783a3875210b210bc5ab042d0db631683438ae616141c642478966035441b421786b2157c03acb130d9d001628d800505860afc465867b00e905462db8ac880eb146c00282c3129605444ac82bf119619e4337895d12c2085c4a98d8f0aa219143cc87a50f3e1db436f873f143a2cb42878c230a3605445908443000a0b0c67e8935057e232c146866f12c20ad433c895d12b2318c0dd885904fe06d42a8831715aa0a4c00f87eb072201745e5820503c607ac03a84eb0136027406f883702f628b41ee80730d620d8a03ac45f04fe0c5c4f1845507060e8c08285310136176c03a83150cce1e5c31b8343044e091a10bc51b051a001416182bf11960ad433789611296054410b8285964624d210bc94b0cde258418b8b21050a241c33c821712b90a1656a829303b20aa40f5828485271b8c3bd4217880a23d45de883682a30014161851b051a0ad415f87bf11950016002867b000a19dc10b800502a2185c336895b0526253c69d89568527085c0a886170c36224c002851b16421394085828d0526256c1b6893105222b4c37e898b0a9e27043cf84310c8a0d4c2ce852903a621542d9867712ad0db622e841d13c611541c68103099215fc26784c5097a03942d284fd155505461498151000a19dc4e141518a3600142768d7d0a36001410b88cb052625841b689350522262c3cf87130dea10644ac861f112e1fac3f488ef124630a45eb86450c8e20dc2ce85b3094a21640a881d302ea18ec1d5cd79063d05460a886451982328c4fe833903020c0c508436d8856341c6934217800a085c1b683df0c362e4c44582910dfa2704218835307fa2244572888508ca15d41c484e10f9e0eac2078b6087fb0f7c10b836d0c36222c14886fd138210c41a9898b0f3e15ac27d82930c4622621efc36d0a36001449a829113161e7c1fe83df12a50ff628d84ed1afa19b4367896087bf0a444c5879f0dfa2704002851b09da10c41a9866d12c235f4322859d0b66148c42c436d842e042c002836d0c362e4c272866d08ba1f1c44c89e307120ff41ef8891167a19dc44a43df8ad613ec402801707bd0ff630d8b9309ca11744f18389110a1f1c0f4853b0a820f7c150889087bf2aac05e876e86db10ac28d82170216001446588970c42250467e84e50cda117422989610712241c1ef85db0bd6150c29e853912ba0db44a98d8f0abe1b3c3d287a113ca1af418885fd036a09ac0fe436d92821174272842b19fa114c1c48805002e0db21efc51b000a19b44b083df13de19dc478895287bf10ac28d8217112e188467e80051282139422e866d12c2114c27681e90a7615041b68953176e1b3c6be436d885633f44a084e508ba115455580bd0ef5085e149821706da07bc002850b09ca17142e485eb0c160f7c2b584fb116e24cc14886fd131627043cf843107fa191245bcdab11f60a4437e898b13821e7c218864506a616742d98523108d182e4848dab12bd1726002850b09ca17144f78ad30cee0f2a285c619128624ac1488ad30dfa262c4e0879f086219141a9859d0a1624ec4f785230bd6213c2d9893e87f71534394854686db085c14981ef000a0fec272845d06da107422a89e3132a1e242e485ed0bd614e429e860b083a117427284550206278c55589d113360d322e4c005132a1e240f78af708ba107465d8547187a14042e484bd1b350fee30c83fb1285222659e893f0f4f15bc5e043fb8c32289449d8d3b0cee24fa10bc2930a362584444893505221bf44e081ef000a146c10b83fb120e2b94218895306a615ac27d87a70a4a151c3318b9f19cd085e148898b0f3e1bf44e080050a36085c4fb89dd14e5222628d8961116e001428d829113161e7c4f8856f0ad622244ae49f193e227de4a986cf141d27c620e845d09ca115408189e309f62aac4e8834d0c6e266e31c89f717c522de28d81ef12c222dc1c58c8512a6266c2b788f09337146c642895312c2152c2f588f19a76257245bc1ef000a146c2ba829113161e7c45b860f0caa151a45bca0f13e2222636789528f4f07bc2b584fb1b4a1492305c3cb0c5117162328575071222dc2a442938cda001210bc51b120e0e2c5728c8512a502ce2f685010a99001600280b30c2e085c1498931128e2d2c255866f12b50a4e10b80b30c361864002810b052624e444781ef062e0abc37b804704f623fc44187a68527085c059861b000a0a4c4458b4b095628ea149c7bf042f02cc30d86190c2e001410b89471272223c0f782930ade17ac4cb854711fe13ec3d3429392922b4c2ae8563128a2b0447f42178166185c002821712620a4c46342178c1602cc30d8619000a07bc2e28b41052624dc495890b11ae1f44444821711f522265608997125e17ac59e89328b8b1714305c0b30c36001443f82931115171633580b30c3207bc2e2829311822324569855d0ac6))) (q (q (ReplayFast.packedGroup 6 0x2504174895311960acc00288130fd2248c114837d074620dc17c8653093a087407c842514ae115448384d7080a0d644ff43a382fe3284256827504de0a4437e898b0dba2704389814708660cec1ee8383805231ca10ec62f0fd60be432984c30b360874068897686fb16742e885c3104613a4211845307060e24483855f080a0d645ed41bf816219ac4ae80af112e187c4ac862112820ba44a988cb05660014409893519fa035441b817f1b5a21641d1837d037e05d418084c194460cea0dfc62f05ce06fc425865286fb193c2e885c310ca208c1be84e917550e8e22080d90192193c425877b043a166a174c0b111960ba44b080af112e187c4ac856b09f618844a08005102613042318469126a252c2558cdf0f4a1e7c4f2873f07460c42260c0b111960ba44b080af112e187c4ac8621128215ac27d82b30982252c6be84e50d3219143d2871913ca0c440da85210a4a0fac453842f1046216431b85ed1342259a260c0b111960ba44b08005102602bc44b861f12b218844a082b309da111c34486470bd61e643d289ef0e0227940f18311036a2bf42e385bd104618e427484230cce198422a42e9816219ac4ae88cb015e225c30f895909f615ac247885904e619b44a5862112820acc650883705d21c444c38311036a148445385ca85d313ec2b5848f10b219ac4ae862f05661fac4b4896705d20bfc09984c1154a29bc5b3834a8983193c2e584e90981123e0e98a6c87f315ac236838900ca2b0446983b103d203e41fc442f8b9e170441143a9860205d219ac36b0a4902c605780b111f200141d48ba508de305c65786710ce619a457c896309de16ac36787a50f3e1e8c4f28a1d0eba10bc1c6898f16f210142af89ab1986143c20e8c7706a6135c2208291093a0cd4279442f963e2e921f0c1b50a1e33c41a9826b11da2d4a1d4c7f70c3e203a058c0af000a15cc05887fb15d21bfa058c0af016106e666f84ab075102c605885730ce219a40dc8ae9000a0a3452d8815101a34ec40841b9816215cc04b84fb0cd219cc3388005051a200c3fe87a90fee296c40a880b102206e40da8b2b0a4a16741a986450f3e1cfc1f08d01100d0f8627d841d114e133c30a436d860e2432058c573000a0db45028b9107c20e2c64a86691a3e19c43398bc701622de463684fb17ba101466f84ab0f3e1cfc216835314de2e9c2ce891104e627e21f0c573000a2bb41b6c7f70c42202210ac6710ce625220dcc28f0372262c389879f190619146d986468423004400c801b0e5906fe10f859a83730a3c52c898b02ee061c389879f067219143238cc1060e16c46b640b19b06188449c40af800a0db440988cb0a4603fc15680051026148c56b80ff03ce06e428d80b100be258409080b7033220dc4a584b3037e02bc1c68627164a24d20dfc6110556199422a41b983ce0014409852315ae256407f848b02ea118c2368469126a241c4a5851b000a204c3f587e911de0274046805f016e20dc0bf84ad085e27043a2873f0dfa1da436f875b052a051c57d81b5004e257413e82050af2254c6a181bb03720f844cf40b781a203143bd40b1800a204c29180ff0a36017c09080b10332252a058c0051026148c28d80ff00be04840c788370c5e2b5c057838d0c4e116449a84d7193902be00288130a4603fc032812102da079c0f18ad712b2122c0ba87e911de248c04e80b1015e063c41b80b7036a08142a7857f0b06254c4ae81bf037606e4286877b0526032421282ff126a2bcc256838304220a4424785ad133e085420c86d48a1b06e40dd81bf000a204c3f488ef1246036401c8935075a12b41c182110522123c2d6850d133e293c219448f895a28fc1ae899f0daa1b6c36f84190eda1af429885db042a0bfc19783050cce313426b8129091d085616582c9024e04a409286910da5084637a86fd0eda1b744e085310286051c21985e10bba04a40928d0c816f001440980ff00ca04840c78837015e02c404e816d03ce078c3f488ef12460a5437a86fd0df610643b686dd1382266428b877b052602dc06482ff126a0b2c16484ad02520494219814707ba00a4369869104220854508451780ca1fa4477892301b200dc01c8c43126a08141d68953095a153c2c18383028625742988129024a178428b86b68a47001440987eb164207bc311852312c2172407d80f70a36017c29e860b10b225742d98a968a47148c2a1c66d1295148e00288131642188c0f787eb0b92150c07d80f712c2146c02f853d10b2182c4ae85230d622c8c51046b183de017c29e88590aea285c52e80ad12ba339c1da85b312a60d4c6a786448c4707bc15681b503de03dc28d805f0a7a02ac42c856b0376254a305c27d12f917265b88b208a8700144098b2103de19ac4ae8b7101ee146c02f853d10b2148c08c85428b4b0f7401486ac8a472c84483838b080a32144a9855f0b5e148a2a1c05f03de15d452e80ad076a00ec3bd850316b514f6303828114fe1dea291cb210a2228743bc85fb0c06176c135827307f607ec42c850303a21dea20ac191082a1dc427c4061831e0182267c6371b19111e2558247126907c60f8854886db111c267846f06da0ff2267c6690ce2111c002816f102a35fc40884cf0afa34ec40644cf800a05bc44f8703100d132604d89211799111e33984c918ae001422386691a72) (ReplayFast.packedGroup 6 0x187446042e785ce20ea20ac4bf17d50fe616f885a875f0d4c68441c3838607ec13c828101350e7e256815782ae2b8a1bec1c503aa1e1218cc1c503aa1d7a174c1c503aa1d22150c1c503aa1d1a147c2b1035a0b5a134c0c701ae1d7a0f8c75d15f506e606380d70ef5055e39f8b1081a30314068874681d707140ea877a815f28d4057829a814318c465240538a0607c2018c03100760eba025c0cf01c62fea002c0530c2e028407589470cf60284029861701d6251c002880f0c4a2c84234861b112603fc272845900960e34336895b08aa107449888c705822f5c41984150a1503ae029862501422c8430b861b1126001440780ff185a014c31280a11642185c30d8893000a203c0ab89310372253c134895701d611b44818b790de503ae05080530c2e06e44a7862516420014407861b1126055c49888c701fe0b041468b4b15a612b42b0883312060314068806501d6146a134c0530c2e02840dc894f118e157418c41b980a6185c050862516420014407861b1126055c49888c70372255c33583f912b506e60298617014218945908005101e231c0dc846d04d106e60298617014218945908005101e186c44980ff118e0b040dc826997420c620dcc8c700ca15fc090816d13fa09ac5388d3282af03fc06480d9022f291c39b40a180a6186c05081170cee225433d811700a6186c0ab889110fe0b04050866d167a22620abc0530c36045c43f8b93000a1fdc1be88850ac60b0405084fb0ad619b444c8a7d0c51045e0f781171586028433d8677000a204402980050ff607bc050811709ca1714400856305d1045e05080530c3219dc49f867b00a6186446082c1000a20240f78b0505fe0e7c1c58c851276055c33680a180a6186c14781b91776014c30d828f172600143fb837d110a0a8444885610372223c1348899014216ac2028463083a19146308b1b0f3e1e842ed826b0dde287435e8b85036a06ec41e844708a214dc29a81fb022e115a228c451099e153465581fa899f1074231853b08ae03e406c876e88a307a45478cab0a99111e362820503d2016422842a18372014c30d828f1776014c30d828f04d2226444782a11646222a150c0530c360a3c5c980050fee0df44428563111e1014134889901b203243b781e9154a35c44f741b980a6186c147888f172600143fb837d110a09a444c887f05820a8444884fb0ad6111c3148563112a06e430d84ce8543014c30d828f10fe0b045c980050fee0df41508884837306e444544cf8bd627bc0f480d908a303243b7444780a60b0453e428f83de304c0f7828f158607bc147826900a6001440a87fb0582111c4068b3d102217ac2b789970a962e642a388010c1e1584314879308a224844f282891359114633384510561111e02982c1000a2b044f788010bd636ac40843f980a60b04381428f83de304c029861903de09a44a18005101223041608b0505fe0e7c1c58c85111224ea134c0530c360a3c134866f10fd09a614780530c3609a444743a38cd62252134c0530582186c5c980050fee19ac134896b05d10df6236838900ca15d418787cf07660f945b084e9155109a6335889509f615ac247883d04e60df44428563080a09a21bec7bb07f10a3e337828f15ae0a3c32080530c32230416086c3127e2c14193837d0e1624ea1cfc1ef058201942ba8a5d040606d41358bdf13950df60f784fb0ad6123c50f8ce701ee2dc2147c005051e19bc3fd431980a60ba61608ad2851f014c160800503de202c30c88090cd62044147870b10190a3e27d856b1582123c40087f30ac6101413982698c5227b43c7424789562a54314423b8c6e18e400d41bf8bde0c9c33340af806e1dea029c005015e204c02981bf1642256430f823b112d06fe05780530cf619bc4b081bf015e07b6591894a837f02bc029866f12c219e449a81bf1b1e07b40578053000a204c231823b112e10744a987eb0c8a1e643d2841913ca0364064829108921dec14f885903d22d8c547827f19f2174c0ba811706320b244fd8455040e14e42758269013507b605789410c42225c49a80051026014c18b82ab01ee03640f641bf815e24d40df80af000a204c029866f12c219ec4a5844709f619e44ae87eb0ad60fe434c8aab120e1014064877b03d2151c45e85db04d627e211dc31715b106fe05781bf128107b66c8877a837f02bc310840f112d063631d813281fb017c09040b1832e063404d40af8cea014a050c891110a332c44540618b8e16f44114053816202bc44b86211282232c159861f000a204c174895300c2118c2368469126a241c4a5835916f22584335895d0abe10144ca80050e4e1d641cc839f008631e4392871f0d561d3c029807f080e2114050406181620ba44a980af112e232c1598061129635f43368d3b12c101860df80b1015e225c174895311960acc4b0806119a62162030c0b1015e225c30f895909da1a242b785eb12c20ba44a986211282232c159800510261fac141823b17ae2de441b890711a601844cb80fd03da026a11dc0b1015e225c4b088cb056600144098935048e2dba10ec637194906fe05880af112e0ba44a988cb0fd2248c335895d043a06fc42c421d856606ec2d78dad04e60a3c0bb818702fe1bec4c586eb13321c4c11d851506da16920dfc1bf016219ac4ae862f015e225c30f89590c42)) (q (ReplayFast.packedGroup 6 0x35cc3ce4b2791de19cc46f4b1b85c22c6a3cec02306821c443ce8c0b04712c6e4178673106d008e3ce8709058e09cc13882510046092c11cc4a5146a08e2125ccdf0f4a1e8c351875d180a092c6744239842a1c2a011c70904a209c4139879d061208e42dd86210f461d743cf873f0f4a1a8c0118c0519d21a5c3aa877597ca0e1a2ddc7c1168216362dd864c894b0b8441a8671106d0d7e593893e80471e8c17f863b15f226d458d869705b21d5409184dd0d6a16a417f863b136a0b5c58d879f0e7e1e94011835f0f320bfc31d89b505b2048c05d8af90d6e2c6c5a5813e87bb0f7421640238dda1a8c011423986121c24128827104e61e7425284b516821e84255863b15f21a5c3ba84b5094a12ac17f89b516360b5c1df85a9040e1632011c2070222045401f823900462a645a5c19f0bc730ac339870a8b1b163430f85e2968309c41398c9718762ccc35586710fd12cce33888ee964f19c44a0479d8e122c9c128879c964f1c24593879d86821c444d886450c8e16cc3ce4b278e120b1c13982710c362c9c3d286a3180a2acc0ad8110964f191c3cec4ab0c8a16dc5928677105e1e744a24b2596fe1e7441a4b1b91be19dc47549b585c220d433b882e8e130b1c0858b070e1226d463a8b1182de21624dacb0719ee1c444da8251068126d658380418a261cf402084b713b21e943cf86a30dbe1cfc08a8147086a028c01083dd18e51c26162870904a2144e28983408e130b1439e815b096e186c18589b506810c2e25b830b0e1233143648c05022a028c07446b5894a1ad21edca6b07b62842583ca9718ea28d462d80dd102d2be66c387e89337266c41e44e189c22d82531c58314c52bde43a838910dd2ba6582893094c701945314adf960a22ba2f7c5ef10951b1613986c48c6b18d4171865295af0dbc2bf81d70a4a183c564c4ff00952ae60f3877a849f093c1644ab1800a21c21b4c86508820da46c24aa98c26140c5164aa58c4224aa54dca9710320b9441d4a9785c20b7c40b4a8f8d8e08241644a8b89fe323253fcb1514c129f66278a2094e710146224a7184e606ec4e14a6f8d76126a536c0e3019e1dea3cec1d7166516a62dd85a9077d18f631e879c94d7129459240af819e02ba530c57d0c5a075c21e80e3019e0d44292451f8b8e147a52cc0e3019e1e12527cb05128d28ee06680df0f0928c66b1885a945b21946964a2588822194066834a9443038c067801c9417073c5934a07800a21e2228c0c908a127fe2c1827d14f500ee01d834a93fb00143fa49f981c6033c3be455b8ab6154c48047fd83aa1ff207ac0f503a21d4a0aac15501721b1a4fbc2ab053628d41538103006e2fea4f8c5990362141a4eec63505c60b5c6ac89dd053628d41538037017e25da4eecb0104c20aba354c74f0d5201524edc2f71397032c05749b38022006c5fd453b895a05fc29d435f86be10d2311c62310751b4e40985a510f1123e2b5848e8c47153c2ab855d136503d658080f486e710741b9403f807e1b4a0ecc1d90c45270e15f8d8a861f0b0c4ed41838aea0c3a016c35b005903d617c80f4814b060c05246d3813e1b4a0e1c01503850c3e236830e89a70be4269451785be145a4dcc56b174d1cce1768d548e070afc38144c789fe1cca1f4c4c707d126de2a7896d16ae0f2a4d9c87310ea123e27d848e935f017c0fd42e785c60b9a4d6cadf115d011e0238105013526ae13a817d82fa0d024d4c179022126864aa8b731211267e13c809a8d1b15ac346464f901e193c406499b960a21524ccc273157235ca4cbc83f131f075c593497b80aa044a4b4c8f510a9259e2be81d712f5258e1ac855f0a1d1dc60b98770921b05cc60c47259072032c39248f9868e143a47ac83305e6226c623451393662762016c06d037a013c016851291e3160c13e816303d607f20b1c58304fa058c04d48ed83ce07f246ecad5052522de44282bb120d22261398c9e908b076c0e4877a900b183c28180d717f51ffe0eb8d928ffb07143c147db94d606e23e3c4b50e351f0625286468f7f02fc16e43f985c60fe23bcc1cf038a075439546ab84da1aaa3b8c1810d6d04d60e68a8a81eb18d416c8bc30c6a1edc09a831f01ea23923b6cd05134a2baa368c185095a1b42393c839019628d4392cd6510711c7e40a82c512c11c2e46e88368dfb0b846b346fb85e60a6c0658d628deb00dc6b546c780821b1a379c42502061152375c6d70d911b6e51a8c2a8dab032c06e801c814b1c4c38b86cb0eba029408a46d380421ab2368c3411372050a362cb0110b10cae57d832a86c30d8435f81148d8707140ea877c8d631b4435b46ab992e367234cc4b7136d12a6254840309ed19960f78a1e8cc326543ac44d389a617462e886528c9f07bc4f74631822a329c19f46279906365466d415182a227321b8c57306e1188e007857d156117be27e8c988ba726a454f45c993160c422e2c55f0b5e10143ff45bd90de2c7c43345b1814e13da2d6ca3504d1169651a81b88b3709cc29dcb0715f514e60e881fe827b0b5c09e82da82cb05fc25989b6827b059409e45378b5621ca298c57115d9148e17b82f91075029605284f687d312fc1f4451783ba0a6a1d3c3a7071914362c08a60873f05fc1cf44598b021162285c54f0409133e0f7856b19ce297222cc27d0405114606c877a888f) (ReplayFast.packedGroup 6 0x1fe03b800105fe02d403f88b112920c0c18283011b3e05b444a407f816a01dc17f823500fe0c0c182824a80ff02d411a829d00ee00043de88a300fd08d603b82c50006183c0008cd70602223c0c284ab1b3e185c66f862911261e7c3d1854f0bd61cfc3ae842d09ee0e4c5c98313110902d603b800305fe02d433b823b046a186449f423b8c6e18e4008823b1b2d08d615382c515aa0aac07681030e7a0f0c06e8834816b000433b88b10602225203bc00305fe08d40858b0515aa0aac076836b00ee0a3c3ca4077855603b44148ad50c6e18e4085804700ee17cc05a828f82de1cf46158c0b0d922baa05ac641065a1a2203bc2a7065a042c03b86710daa0a3a03bcbcd1046257446e827d082601dc02b80b501ba066a1b5c2ff046a2b543398a670e1509563398a0e846b00040ba830104aa225a001c2350c4a190417f832d06d61294181830500061a24125c5f302da1e244d886470956276456a8c2a82db0b14314830b19be061425584e10f4a1e7c3d18a030d461cfc3ae83f3180a10b427b83d70726029c5844003858a19dc00181790302092c59e84dd0f1226c43e08645198230a460f85b302d9137630b82c50c522c1426f88e712361f84038424b8c2e092a001c677058a000c1a08a550e22185c4d88a670c8a092c2d984de8007000c003416d955e263c61040078c4a0932001c677058a139433385db09f21e4c3c486a3136227643e086470c8a12d4602800307de020c1de891f104e05b426e8c2080071e4436087930d46110c14e82c50a2609d420585f50bee1a841a48003000e0d1c35286c7073225ea289c83515aa1b5227cc2c50c52185c533824b04e6137e14e8b05133623d44b6424b960a255a03fc8ab030a0b14270825109be01fc12544e1858a1a2a26fc4ab030a0b145598cc50e221d642d8846689bb0bcc4fb44cb8aae26b2252c00106d60bfc11a861715bd0dae11a86250c820bfc196836b094a0c0444781850956185c501889309ae199c2f58688894b0f6c11a436b846a2e4c11a82c505fe139433b866707b60c0c1828301110e22043dc8895167a2244038883d08160dac314440b858a1e4c3c4871913620f763e08cc1185228446408c3686d722544b885630bda26e4442836b08ca0e242704071858a09cc2d986450f4a1c641a0817900e10f6e0008cd6877319c444a4235800205d418082ff046a095411a82ab01da19cc130810b02de1cf4591882e851f042c41a816f0e790986065802382822b54011425586060c043398c1d110e223c0c284ab0c8e1e9438c867106822254139883d0082206c1798d52846b08d45338836846b225c0858235028208e2126cb05164101c6322879f0e7e1e9437681810ee21abc107823700e20222107c20f07b508e658a870a846b037446e400180020bfc11a8913030a35445fc42358c760ef41dd83b7010e021404183f507de19dc48f816d184208d45448827024605e425b81430dba1e8c4ec423585c22f54620416d84e616cc2ff8c910eed008e06e8c59054e2fea000c2ff004605e4000863b152e0b640c08173058e042c11a816d1566093411c844302120954245881a84ab18ec54b813304aa2f542458c5884ab04cc41e828f01ba1caa11cc179030a18ec54b82d704722da440b881b105a087c12a42398c762a5c16b823917aa30ac31d8a9702662f5416b821f18b20ee412ac4e5062a19dc58285f084732144427883d09ca199c13082a882db2a5c3d887ad17aa04cc06e870c800318ec00086190002008c1988333030a06040b98179058e08d40b682e1136a20843d68a9f0b662acc3c9878904aa1bb44d887c1192e02041ee416d85fe0b5c10382350002008c1988333030a06040bc816d04722da44108a9f0f261e2433b86ed136220d43e08c97010216cc1eec3bf0d66022211cc2ff05b2042c0998239111a042414783b981ba1d1a11cc2ff0472223c185c617149d08e616c812f1ade0b5c103822908561394333867704c6165c249800f002a06a40d8801b01360f54265841109f2119411c86290f261e24376899113622fd43e08c97077e1acc04485b3164908e62a787d3079508d630d8000833f236c3ea8a10810312d42c64001804605e40008b0680e312d41ee400180460ccc0c2818102e605e416382ff000208e42d9819f1566191412a82570b661e943cf87a10dda1cfc35e8237046a17fc01383d900e21abc39d80810861067e31d803d0f5a1ee4170813315aa02ee06e8bfa811308dc11a802700e10006011833305fe0c1c31081790c7606140c0817315f224343b88af90d2e03a43a884dd033e16cc58d8b2705b20b5c0918207017600043e08c9718521c6a000c0010b6602243b987a50f421bb435e82370d5a0ee425a83d9163217fc29684de833f2be4252863b035a0b6416b85e30246081c0cf80bb0b521f0435a87a2817702ec3e08c970f8e193205dc7990f4a02ec3768691046e009c11a41ad966623aa011c10b05fe1c241148023058a08c453381ac84c3165c13041ad854e18ec18582d905ae0aa405f81ad04c225dc01b829a86170b840b7883684630b1415c8c1d112d020604082570bfe17f41c9840a8047008c2898023058e0944118861b0e7a056c18542318e12094401184b7046216ec0ad873c846312dc3d286df028e08c454840238e12008c1a087111362))))) (q (q (q (ReplayFast.packedGroup 6 0x3d441c89a9095a1b2436586d713221c4c0a384351a0a02441c140f585fe0aac07680010df603d2084c0011a61008e085800112c20bfc155810901da249c3f6867112be351c0c2815b116a0c0c01182ff053a09820adc00105fe2a2407ac76d10b501e60008d1c804720e44d484ad0d921b2c36b89910e261d6c0a384351a0a02444ba8382800f03d418082ff004601e44468669000e250203cc0230c5e03d41808305060619b40ad88690f6a218c438885d030a067c163887900f21e4c3c487910e321a8c4c887630eba024468286971076188c3aa82751032148c185849d093e2b145f7838710e632c42cf83610a1d0c2e3ba84f0858f19a4011419f8cd621da0b6c61710f1056e17f862f0cda0c04181815b033e0b1c0b68b6905ee27da0b6c2ff02da0b1e2f9866d111e221c0c2823510360b1c41e827512e2123c4b54275830a2c0c3148acf04ea1e4c0aa86df051d0b1e2f98273161e2a0c4b8896b06a6075c4bf42358282355a0cfc19f030a30020cfc2ff0602056c0b683a2831b00644d9416d8c5e19b415589f701da0bdc08886c9159a26443c88a9f15ce0c2a0adc66d025a04bc33486c51296119c38986cb055603b44ed89a9106d04be3348896825b19a4222402381ea000443d8943004600041808899025e04b44b0412f8c1e000417f8673129a19c44af82ab02062c7c56a87fd12121e0c20287250072277c5f4852512a9008e07a80230602000444c812d85fe0c7a011c00110f603d41808943058e0bfc196889912c20aa41558103025a1fbc56a882900461e0c264883905fa2fa46bd412d8dea0a6a07ac16d0002028c17f812d10f621a43da885f0cda21c40978879033e217403c87930e321a8c0488d0508ce0b9c41d825117aa2acc0ad89a91032063407a419f825a086c097c0011a6904b60b68001025a22d445481750cda22ac0c2823510fa132c5808b0f107d04b60b6800105fe042c096812f1286356408489dc825f067c00080a305fe0c7400082ff129a061409783f91a0a1c4c3658add022104be16b82ab0536040c01b81a90f0504b60b6819f025a19a40978185111e052e30d894a825f05b409682ff0002028c3348d590246067c097814b16ea0a3c36c873f15cd052e30d8d56825f0bfc6ac81231296225c4918307061204bc256828f0db21b5c365873f0e221d6408a843501220caa097c92305c60b5c1038d59106e2c1c6b7812f1a0a09cc385814b0e221c4c110801b168e1ba436583d5046e00fc08a412d833e000405187ed124e22644a683070612061419983f905c2341413988390e261c5c25686d10d961d7457580a509e202e424686b102590cce000894d05fe0b6409186fd18ea20e442d82730da1067e00082ff0ce6067c3368961063f185c6b0419f800219b444c8673032905b617f80011a52028c0cf816d12be21dc49f88b1063b0b8c4fb428f895a050a0b6c0010b160a3c338816c851f19ac45a416d800205b4335887a82db00040b6866b030a0bfc153800112c20c741558ad5179a246407681030f0609f456787fd00ae142a0cfc001033e1f0c12ac8950497186c4ae419f8ce2067a11ac61b02e9067e000819f0dc9086e30d8878833f000430d866b12c1065630d896082db19ac4a640a38c5e18ec45a407d81462d12020c61910f10006002800100822c8c4384041800a0102038ca390bf90106000810b00820b140b788788083000443187b510d201c403e80410c76217c18183050cee05b443b404180fa1864000867710ee01f443187b510d201c402080790f261e2438c89b106821f046608c290e361dc400080790f261c641a0817910320c0c42f80790f1226c43db8b3d0c8a21cc2ce85b31076074c1d540798c52185c2ae856310ea21cc4338af719d50106000887710d21edc17f826b06660944139883b008220640cf830510be2a6c18f8bc300ce35bc099819500f223943a984110f2d067e00088630f6a21a40b6c40b016b18a430b855d10ea103c439407f8c3221ba03ec0010ce621e2038c00100ee186c0008071060202d4339889680e3000403880b506120c1c196810b14b601f403f87030522244c46f87d913161c4c3cf8cc118521f046408c37187101fe03e800100e202d4183807f02ea18ec196810b14b60bfc4348871030a12ac32387a50f461c643ae84671a0a2bec135883b0082219c40c8a9b0b0a019c099875300ba2ec205ac85d0e06223a03ec00100e201f203fc8790e06252a03ec10b065a296c215821b00fa1c0c10a894a80fb19c443c407184aa0004196810b14b601c403bc00510b901c60008307061219cc47787e9124621e4148898b0e261e7c1ee4003921e067a000c07f00ee000c31b86390c1e0bfc038800106060c141628b3d054e17cc5828ad5055620a4076873d09ba1e244d88cc118521f04322859d0b6628bc081807d0ef20044108834b0a4d01f62648103013a0f0c06e8aae800301c40008077058a0bfc03f80b518d61e244d889d9103a2cf4456807d04ae094463385b3132d02d62ab8ade80fb000c6498001113a228c3de807f00ee0b1463587930f12102c38c89b102a60d044ec8645161e09ac40e859d107e0bcc03e898280e301fc03b82c5000618dc31c860f016a0c0c1828301167a2d8444388810f722244038840b107a18a40ee85cf0a9e148205ac3db00ed) (q (ReplayFast.packedGroup 6 0xa60218179000210ac08587eb1246055414e8051057e21e405c894b095a02943358b0112ba2c44362859b067a241c38787110e261c5c20c86d713221b2c3ae803f028e10d44fa84f702460564246806b00520d4c26b83ff025e0c84490817500c6049c087844309060ed439483ac821f2a3c1c386a9021d04be0bc8001067a1c54317887902823564154866702ea078c2ed812f04120962052c0510216029205cc10b0086014433680a594ce056a028c15502f2000419d87110e261c5c36b899100a21b2c3ae895d02ba252c0b989a9022a25d425680a5051e03b405c899515f610d443c833b0e221b5c0a380210e1e23bc3f4805516021a9c24582ad10b21c1409f817503c60d940db81a482bb00040bc833b0e2219b467b896082ab05e40008231112e0cec38887130e2e1b5c4c886cb0eba01444ae81550cda252c4d4811513ea12b464480a5051e05740a38afb086a12341c380290d510146335867700a105ce4a5800100a21c44604415582f200040aa817900021a644b041558c361a6444c414d8c42250205dc17900021a62021c10b008605bc02182c5057e042c05d815b03da042c02182bf058a08c405d815b10f220dc4e582f3162200042768d7d033e31ec2d981730302055448382390fd620a40c589cb09ca13240a6823482ab19143cf873f14d6055425a8354846b11945e941558c8a1e7c50e88ef12461fa44b18953081e25642ac8a1318cd02ee43c89db106d010e0028042816b0a9c4a040438086000405d86690cda19ac43c887110ee061419d861b0e2621744f980b510f102ee021800102aa02ec5b485d30cd220da0c6c671106902ee021862f05ee063411a844b019628d405d42358086186c11a420f8c3622520c6c18d00850556336804380860554105c00510f50556021820b008605543398677000a21a43da886310f221dc05a80010f261e2438c89b10525055602181550ce6082e1198ab082ab281c078c61b00ed028e0028818813b00144374043841e20e4021809d0df6216c085867112be05544a68d050e2a1af40788b1f014503c648485c512aa259c0f387248087083c04e8673129a061444c88f3124e0004215867112be0cec38787110e261c5c38084190ec61bbc3ae86210952250c58f8909080a2bec24f84ef0a5603c44aa855f06b22ca41cc859f18de010a078c8390dfa22d43108943163e23cc3f6810b03ae259c3ef872703c6007c17982a310b603c407782c90596082c347424d86420aa2107c09d0002083c4de8673186619c44cc8948841f000433989bd0db50556339809d858e093410780011072258417088b505e6216c30c8943013a257c13983390e2627cc30b862912b6158c2ae89a0813b1fbc41489430992023404e827d0cee25340c28927053a0cec387871308321b2c30b82c90596256c104815513aa25f2107c28d00020c2c10788210f5a209c54f87870f261e2420c871913620cec19c8173030206bc0408a9b103a093c4c2420f8616186417982e106160004195831f04ea2664107893e84eb0cb461a884310921ec413a8b3d0c2e18a4429882910aa153c0eb8664841f000418f844b085626643f2891f11d620a4264809d041e19142ce8b7f03ae037436a81e7026a13fc2bf852703660dec1e382248657112c119832b0cee24e441484c9013a30cc11987d91226237c10786450b3a16dc4a28579026a30aa107c0010f321e943cf84190e321cfc19c8bf3041d0cc630a81d703550cae17082330cee22aa185c001106e26f44a582f306162162107c26d041e0b22185c67713322572126c24d06160cac197c61b10350cae19782f30cee0caa197c23316e90cae000861b107a266444a431f907e2664458431d93761912185c83705c20bcc42c800102ea26f444b8abf1af90b1e39382c704661b6c000830b10421eb44138a9f0f261e2438c89b106760ce40b980811302205a185c67700020c0c4cc80cb0ef20a6a181ca350da90b1e4e58836854f188444b429386760ce40b981ae84eb00043c987890e3226c419c8bf3035d098e30f895884c31b84164424d92c208de30d8898846700044de42218c3620da0d7cc290f8232020cfc85904e635f2040c0810f821aaa028c9611816252a01fc1790285001e6588051007d00060028007058a000460e88788003042c000800702b608c41978331058a0bfc155818d033e0b8c17a817516220c0c1828669025f20dc58289590a86187425682a903ce20a43f488ef1246078c15580ed054e250414984c9003e027434b87550cd6257409787570ec21d6435186df1322043c0a389a3086a1afc1cb81a504662cba097c4ad13ea2bec1c386bf091a04bc087419f853619a405e80ea831b0bdc33489ca82b705bc38f403f8f660e1a011c3011131001e0038023007e01043348022807f186401f40f58b2e098c2f8403f807e0bfc2218669049900fe096862f05fe03d4334866d112e252c1808307061205d46ac82e305ae048c103815b106e35bc01f82210e1500fe41b81851246130c411863507aa134c2ce88591a0a09cc3888b490dd200fc11b415b830a26a4097c6eb051d04261e9818c81eb03cc0974023800e186401140a3962a1c9203cc1af002e1eaa011c00110f6249c3f6800708860bfc4b08079055603b401186390c6e028c608830307aa19c44af8109030a) (ReplayFast.packedGroup 6 0xcb44b0815d0be609cc2d986890682117438889871362193424e81e5052221e20f2c7eb015e28b417e819f86422b520aec961106e000449a832d1afa12cc0ae87eb015e0bf431d832115aa012a0aecb6f10f1056e0888b6b13a503be0ad866902b602e400087e9124623bc49a8859112e20dc22282730cda252c68287130d96057443c89c314e232240da8953128203bc0cf890681df341438986cb19121c5c3ae871502f203ba0aec897029a225c336894b02ba254c0f28d050e261b2c4d441e5800224d468287150d7a1714483845f083a03b452b826282bb000449a81d702ba067e0a7818b86de17ba0aec4431296341438b875d0e261b2c38a8179112e23bc49187e9120e03be57d8975094632c4139811502222fb4003804f01de0e1c183874f0e9a1a4438d81e5041a177c12c415b817205740ad819f03da062c42d8d050e2a1af40008937167e24242e289550afa227c68f418b896607c441e84b303e2212442187b1000221340c28b3f108e2bec3b087590e3226c40c58c0883e316cc69241ed800220ac41c88170b6609cc68287150d7a2cfc41284050b8a180c2ff88310a9e15642ed82d516ee20ca0cfc19f1a6207b4339885083db16cc0f6419f8ce620ba0adc15d02b619c44af415b82ba056c0c6c67110ad056e0ae8215031a067c1dc84b30002056c3388b7f126619343d286a30c5a1184644893e82b702e4000832d0ce224cc3f288eb123e07c40ad887683e3075c316843703e20bf411cca35144107c631d861509fe28820cfc5810b0a15f42b9889511d6247c4a8890503e202620c6c0b90319057605c8859106e25840ae8953033e16dc0f6c17903d9067e4b0815d12a621642db80b9106e225c4ae8d7d096619343d287a30e321d7460482ff060205d431d819f12b217ac33384d713a5067e44b80b910b225840ae89531afa20dc2db84b30c9a1e9438c8c09060205d40bc8a0904da09c43f4892319061a8439c82ff0f461d743cf8a1d0dbe1a8c13588ef0002042c295819f03e23224483863b12ba24d44a08cfd08be185411c866708aa17a435d850703620b7211cc4d70cb613cc1ff840d0c1a0f542c885d883e316dc259864d0f3e28743d286a302f2282413682710aaa33ec01686430a1e06dc1ca8a990225067e2a78511045e051a0aec0b9033e281a0adc29113161c4c0ae815b1811067e42c883712c2225c0eb819f0b3a16cc4ae8afd04c5067e42c8179033e07b61398ab4833f075c0bc8897000224d44ae85791afa12cc32687a50f461c643ae8c0905fe0c040ba84f109ae2e340f687eb033e199c249860505ba14a41bc81391b1907b63078dae833f04d427f85c719a2185205cc0a50cd202e4000884d01c2055205cc0a50172067c3388b7f12be16bc4aa41a5926e16dc497419f8b3a1ebc3388673034a2cfc06f8141147607b42d98d050b4616d449388f312121c5c3ae819e83db033400e41a5800207b449b40b9814a02e40f88b3f0ce2069413a80e1047109d6339894d128a19143d289e5139a093e070887084730014433887710e608d66828c7d0b8906963388673167e0004196810b0afa069416a889f19d62c5451d8209800a08220b9c90902e6256a119c349068e233c68488e68413219c43b8875080a09cc682855918fd07c60528001126e19c40528001065a24cc69e8673156e24b20f6c0010ce228640ac8932834b19c42be81d71052287c0f38c06833f06140008cb115f61224349874b097505ce20285590c0502e605c8669014904be0dd8310817302e4052812f107a22641dc81598b6605ca097c1590172029409781548317119c04886f082b302e4052812f041606140ac833b0316067c00287111362294c439419f830a0cec38889b1033e118420e8cbb0c8a191c2ce849d0f5e28920cfc00511a1062e0008181800a21b20acc18102b219c40cf8b7f02e709cc55b4159860205d40ac8621121e236c43787d502e505660858461083a32ec3388159093a062c0cf8d030e2105660a78158833f21dc475891f0fca05ca0c5cd0508ce21dc475891f0fca056a0c0c00112161f4446b886d02e7056c0ae412f800204bc070884c825f000409780e1126d04be000812f030a0cec38889b101c219c46b98932825f0c04097817482bb288c233415b84e22edc3784159883a28940b488e907190556002883a827f06ec67d40b9817202940ba82150ce625344478abf10a102e60528001017204be17080cb0536038417440b9800a19cc43840a5800224d4028c0e1140d010e49a80ed01e6250467e845d145500fe50685268053108c27484548003042c014816f007e00a40b380a5005202e40288043071e19a4256800102f21a64215810b17d20cec31687110e261c5c24089910d961d7421a81151aba13da052c0290002010c0bc80510d3219a44a6403f80a200fc014804302f2000434c8b970cd2043a01fc12f005200fc4e780a4825f02e45d2410f82f222644a18c890177269419d40b9807e00a458f80a580a200a40218179000219a419d8699014a253438b87c3095a07c2052c8ff04662422035ccf70d9101463398028807f19c4014c04302f2000401482c501760cec30b86190c361c443898d5b13221b2c4f984311352045431480ed0a9e0e5c01f805116e2251a028c66d12b6250c484846511a500fe44c866d111d))) (q (q (ReplayFast.packedGroup 6 0x32020e0c17f068106961548a171241068e2bd8aec834315bc676419d82e6033c18c4173800a21820a2c1e7038503a62b78a9c814f12cc54a80e904520b140ce846704a212cc0c286290e6a33d43d287a307e6057c351875d180a13dc05385f9130903a6162819d08ce0944259818502e609c430c861b0e6a33d43cc87a507e6057c20c86a30dbe30140748ab30ea20e1c24682cd0456051203ec07d0f1105ce17f86170c36266a028c0510535059e46288cd14a621020a9c54f043a0064084801100360844307834d0aba2d4411d410f83ae15e4102410782a629d2079c309182902ee183826d067102e66b98292814b00243128001065a213449b80bb111602944968689000a21b40048001126e02e439a8645105616740d28579026a301a052c0010176222c33b80010012213449985b3065a34f432287a50e32029419c40bb8c36002205cc0010f4a1c6457080a585fe185c57440958c3224aa004c0090cd2001a028c0cf0ef100a62e08b8a800f001400480070172042c0148673167e19c404a8b15014a21ec437887110ce21dc0c28ce102ce206443a84b300a22cdc1c28afb0b3a16ac3ad88730dde074c1d78528814b2cfc2258a0b14c2038c0678a210f061e14397863304c61cb204ac6710ce6110c230841d113e305c65d834318ee27ec26b86570cbe040c56a804b10f616f4438887710e61d4c20285ab13cd01462c2857d00a100a600480070172043c01482ff012a19cc0528671039e282c59f8b69020e0cec31587130e2e2e6c365875d017604440798172833b01f4388410f8fde226443d8671141619cc59f895f03e220e44a68909021e29cc44f84d703370d0c63b40298012001c05c802902ea025433980a50ce2073c5058b3f16d2041c3158b9b01760c0419d87170eba18840b9c82d127e23f4099c4b315f502ee40d8895110a02ec59b859d190d041e6598ba48177206c44a888504c62242052c8d110b90256085806788c2227c1a18d5e8053002400380b918ea2174468832d00510146439803584c6219a014cc7508c219c443b810b0f6e19cc438841d0c7605a41a180511032066c05280e510ca00bc01c863f0052025404684eb0836199c1da85f110ce26e429b8b368053039401a841d10ca019c083809b00520a043cb83e709a9029631d8051103210742308017017a02fc3df861500520b6411f821f0212352443985070b5615040ce8b3710cd019e20e863b04f208643df80e5020e07444328035005213541f6824480a3019c17281331915001e0008937001202e4002800111ae1f44485886d0ce231d44998175000e222c632882b143212cc028816480fb26c439a405182f20bfc18282ab01da044436486cb0dae26c438986490681001e0008aa50602000446b87d11216110c58f88fb143206142028a7306761c3c389871708321b2c3ae82cb059204545f684f706360e1c25780070e9a084c38d404f83420702004ca0701722c04004404389d20992004c0b90176258400089350172225c02180090c7605d418084c1067621e438881cf01c226c40b9883712a61b3c0778d7c8087000449a817900a220da004c0b900fa281c4b0833b0e2226c4004894b000224d40708735106d0026000893506761c4c365871113621c3c20c8701112e13b40218d7d014a053444b87eb0452042c221841d09ca117422a86bb009e05d4004810c809f0b7c30a82db0362012a004c2a303c623bc3f486cf05960b2409381a304a6187c66083f7009e002203ec89712c208344a580b9000224d4104887911de248c3f4829113161c4c3cf834100fa1bc2106c0b9000224d444b820910f2010c36640bb940e000449a80af05e620dc07180cf02f21dec0f38a4715aa2e1c07682ff0386013405d810c84130bfc180817505be2f5453641f185fe0c040ba863b05be2f5402540a5814a20da0f6c0ab133e07f20b9c60f0c7218dc217815d9b1a149a077c30102c902e605c815d0ce62da43388669041a03bc0b38b3f058e05cc15381ed0412096428481f08413216c4288847107612cc3308afa83e3000413983410e221c4c38b89b10d961bbc3ae827503e208241198bf912ea250c4ad89090b4625cc1c28be10e623424390836684eb35cc6a3417382ba03bc08580b9041a0b1c58a8b3f02ce19cc334844b14fe0b540f682750ce619a40b98c5685ab19c451042c782ce2cfc1c686730cd2118420e8c77182e32ec32b865f15aa012c15381ed04ea09660b9825911c50a9e3388293800a21da13ac85b10a6214442382638b562cda12cca7110e105ce1398d050e2a1af40f889550b5e05ca0f6c1ed105d08360ae866901720004415884d02ba24dc3388a19126607c625981f082bb03bc0ae820d0c5e281c00089350fd6042c58a804a841b057405c8001126a03bc196810b140e1fac0578b1505fa18ec02541e59b1a147a0c5c1ef0f4d057605c883702f22164000893501de10740ae862f0cda19ac4a5895d1a0a09cc38987150e2e1b2c35e875d03ca21e453889c312a606d44e8818b08be0444483838d07e10796335895d0cda252c00089350c5e107442c87eb065a02bc328861503ca117c48385c51592254a0f2c829015e257420e87eb195a2194516829911ba079c435865f143e241c1d089e2831710744358907031625ba0aec001126a107441b817910b2) (ReplayFast.packedGroup 6 0xf6e2958b2087af27bc04043d5960a02021e9c52b17890f06305808086e70dcc04041bf837e0202059c0b301010ee64e88080876b26e4040405380a602020c1c18301010ebe5b88080875b0fec04043ab878202021d1c8bd01010e8665980808733220c040427b84f602021cbcb5b01010e4e6738080871f1f7c040438d8aca0202189c31301010e266678080870f2974040438598aa02021c1cc4901010dee595808086d71f3c040436993da02021b3cb4f01010d96556808086c32af40404355958202021a4ca57010107a60f48080866f0e2404043338bda0202198c5e701010cae281808083df07bc04043238ace020218fc56f01010c6e2b58080862315cc040430b8aea0202183c57101010ba62b4808085cb15b404042db8a561be216ac54d01010b3e2a58080859b151c04042c78a920202153c54501010a8e2f58080852314d4040428b8a820202144c5330101096629f808084a7140404040bf89f60202049c52b071d022e2958586809314ac1c6404592fa020201ec13d0fd60054009800b0ebe1f9c09980930116012402287c50f9a00f45028203040219a43a4828b036a073c3f787b70566172405f422b827a07c43f54227827a19d43f541d58b6632420d7c13d0ce61faa0b1c13d0ce21faa09ec61b0267112c3dd41258036089a08cc0570a7102fe389879f190606bc05f411787be2bea087c17f0265026602c8d68810302040028874810302644498081021d02fe6608c290f82336a040c163118e04644988001101e19cc4a387e3022e04944ad80d3106618ec48d88e70fc202fc14d82df10aa04f40408c9d059e135c333867101e904f642a87e302c6231c08b811912620004407812512b619cc4a380d3106624f423786710c5a255c2a78d330b662cbc5788902810305fc2568b2d193a33143a2873f09b61c4436f879f051e02040918a51067902fe06b8299017e04f2092c2e31b2604f406b80be8233058c46380db04a5045e08c80db02c6231c08b825312b1046608b8959023219a44ad41199262045c4ac8163118e00044078673128e04644988163118e049412c8832824b04944578163118e045c4ac8001101e19cc4a386450f461d74115895709560264449817f15262bec135890303ae33c2092c11712b2058c4638673128e026444988af0602246c47387e103aa256c25586470f321064165822b12ae16cc2d5894f12d205fc094812519462a4a115c67112b1075608b866912b1066e0cd889e834f12dc58e419789b223620b1c11712b20cb404c87dc822f026430d8892821f186c4ac409981322c840878117188e065c14d82ef12b6058c5338930832f045c08780370e6e0c5c3714117822e058c0878017001e039c1768a3482c7038c0678737021e0c5c56a4117822e036c4984117822e11a44a3810f01a620cc690895b05de0a4208bc10f0fc62b64494819701fe0ab45e780d3018e1cdc41981a705360bbc533895a821f043c4a3866d118e058c4988001101e034c463809902c624c4000880f022e0c8456c8b20822f045c0ea82fc822f231c0b1811712610756463816312620004407851b01ae023402f80c7028a1cda0b1c8c7013225643f180e1106608ac41481d50536038c06d80cf0e6e203c58a81e702f213241268b8702c6018c0a282fc8457043c336894682c7203c1628cb50a9e2b3c31480ed0f260abc38c86a305fe18c201fc41f087200fa087c10f1262038441988c7013225640b1895b01b6203c0b2c2c5014f029c0b241d5838a0754067873682c7231c087893101c220cc0bf8b010cd618bc4ab8d33013225643f180db0096203c0f382c5066d043e4638001101e0a9c087895b05ea034c33580d710aa20cc4ab84ad02fe031c39b8ad505fe08aa087c8c70002203c28d805f011a20a4153809909da190425586890512043c4a782c710aa16dc326879f0e7e058c15180d301ee122c17e41638fc6058c4bc8902858f043c4a784ab05e6298c4198903184a2762153c8c7022f0004148880e813302643398946813302644988675022d0266334862501c220cc3f1895b167e240c06d880f0132118453f894f04c6255c342816f0012231a04cc0db101e2cfc48186250c5a165404c826301c220ca08bc8c70002203c334895b022e04664a784ab15e219c44818da912ad045e000880f01ae305c0638119022d0a8e06b81c50e6d0a4614d80c7006e28d439b427583ce26bc28d425981c2034c4988001101d094e31281e3101d00fe3098421007e0d3a11fc0650aea080211dc5610abe1a1c46540f9884a03e422b423389662cd2115c27313260cf20beccc1094e12e45088c8102f901fe002807e844709cc3148b550c05087e309850506d108666728788842712dc5be406b80d63222106cd21103d06760ce829a835711dc60b41a98352036c45f41a99a8206a404b81a90afa06ac1c586410352111c46384fb0a8a06a427d842b0b5a075c3ef85250a420164104c3770b1e08120d5c1a303532bc446281a9035619fc46641ab918a22e40d4847d0d0616ac367879f143a350c65988c6835322e41ac88c30cd22334255842d0e7e1e7c32285ab0d0d02fe31d81a917f602fc06082d90c2a0c8c2cc82230a2e06aa09ec29b018e034c31d82db027a0f4424b833083e3042c0f1c16f0011074611281b28387129c19c833b02e2)) (q (ReplayFast.packedGroup 6 0x2b0c26244db877a020c0438085076e0eec26088f7000a21a426782f7155e0bbc45d82f5109205e426d866b123e158c58744db800a21a426782ef117607c449144cf8c5e001443483bd07760edc0438085010619a449186190c36000c5fb84cf1216135620e84d386ce012a267c8870536000440180ff006e031c12e8014899322ec000880289831304002886889830c2c26088bb0992242c00088030986031c06b8723098a0b1e19581e9058d132e335891e8993130c31783bd07760edc04380850106186430d8003110e0cdc029804a898b186448744c38cd2248a260c32d17ed056e0bd815a83cb0f140f240f3857203ca222c46d0889121e2768486890b13b4242419989da1a22095c199025512f625e812a88bb1174095446988d204aa232c465025511ee23d812a8977139c09544b589c604aa254c4e50255129e262812a894b19dc0954191832204aa23ec47d0255127e336812a892719ec095447188e204aa241c67f02551206339812a88f3006c00c80110e450b1e19b82c687d3074c20543898956309a1c1c479025509e669e893283b30b0c16087fa82972d641c4412b8256052a0a7c28104f2026a095c3e90296202c1c1812b029707644a5412b829e120c4a486e70926053c2418949090220bc0a5812b1186074c24f887117ae24b4569855706c9127e526814a8927053c2418949090220bc09588c3029623fc2b183e9101618a459e87930f1225144f289b119b22764438892d05d6226c52c448f8c2e0c7a241c12b0cf2230a0b4c33702d112060a5812b11860bc40a0800518ba21c222cc0f7091504ae09581d983b22ac2127c05f0a3504ae4a5812b07d2202a0f1cad1048904ae1278ab116d2078c4a5861703c6252c5ba814b039e07bc1d78b8701da04ac0f6414b800a21c422c880b029612044618001125a120c52c81a1865607a40d044818cf2052e002887103b2252c22c880b02960e0e15e82c5111e230c1bec61704130c5c1ea414b92921164002887103b2252c0a5888f0412155c2b1855d11fe25140f783af170e0d545c0420986fa053c002887103b2252c4a488510b66082449684b70f150826104800514b221c20a5c00510e207640a5437d8412001461588708413053c002887103b2252c4a488510b66005c1c188ff0ac60df4240882f091e18a43c489b104111206002887103b2252c2b1814f10a216cc22c880b0282120446186450f3e27cc3148617057a07a4609888e8707001443881d912960e4430b830b0705123e002887108b2202c0ec894b058a33fc46143838c2e186419581e907060b1a22cc00510e207644a583e996ea001443881d9129611641f482ac88b30014438845903dd120e002887108b3076430b894a8897062c1e0806507150c1e183862c842b13fc1a841d98896202c0ec80db12590766225880b08b210340ec800f085608544a281cd071d08560a78459042a112c405840d11fe16ac1ac855f1626082222cc2150896202c0ec801706fa036c496814f01a620bc25b800f08b213fc2be8aed0fa51166496844b1016053c4a28af10b56292c47f42098c8a053a0ecc44b1016031c06b878480b3025c0ec857d00b22c5c1c5840b04120a9a22bc5ab1521112e68581e3821618940f1414f829e351c4a54445866e03e221bc617075d053e0028871029e031c06b878516ea291c1f4c0ff0895053e0028871129a053c5808850829f11140a789450aba10dc461880b090210dc461880b049f00044968005049d053e22284371186202c000892d000a21c44a6844b08ae0fa40a788ff0ac6116442880e109032da4587445985ea18bc5f74457800a21c40eb894d0b7e185c205444b8c3224e2222cc01129910de337894c874707bc1dc8421074504ce02f81af026510d61608ada82e30c140b8833a886307bc11f406788c20e84149804918ee195c32f842f01b6019a217cad5009500fe063801c8017002c01f41a58016069201dc00b007507b600581ec8847002c56b43fb80160fea20dc00b13fd105e0058a2c8827002c47843f780160fda208c00b08b102c600580b08783002c1e0404b8016012a13dc00b04f5103e00588a0879b002c4ce427d801609f209cc00b02710d2e005834a86a3002c1a843c380160f321a7c00b148908ae005834e844f002c1e1408f8016023a0d7c00b1251058e0058924827b002c49041338016247204dc00b013503960058a36810302fc1918524807b117c229401580162fea003c00b000e00f43c14007821600543bd816f000e0056005834f07860f341a682c501020b1400287530002042c3c987190d46301c39781790676044417f80ed002a0c04155876e810318a430d86170ede0fc404040078c82001a01ec62f17f50056005877d00021d241e18c93002a012c07240158efa00043a480e1081d004e2c184170c01002e005861f0265002e0b180150016004c0d78785027a0c44113875f007a08ac3be440f800a1d4a09ec13d0fd5054e29589f081eb14ac07a408182a60202206c5310101102e3468080847f08fc04040e981d202020d0c1a10101087610e80808317062c04043fb955202021fccc51010107860f0808087ef201404043f199d602021f6c48f01010f9e4bf808086e30dc404043df881e02020ecc52b03b10e9e29583a687bb133c040425d84ba0202050c0a10101) (ReplayFast.packedGroup 6 0x3fc523834d018e2b0c0f7804914ee281a03ac00d158607bc03a811d0076058c06b8037040a024c03d8bc8812701d40068ac303de03fc0b0818f008a004c26b809315e60ff430b8cfd193a20da049c03b00ea058c006811d006e081406b8ac303de01ee1a1816c80eb00ec00680ff0242019402f8ac303d607bc03a809a808b00ec00680ff08d22b0c0f581ef008a058404d80fd00eb05ac0248bc8808b017c095812080772b640064039800a21ca009c00d016205cc07f8a47016209a2006c10f0072004c00681e7049e2e1c09983531276104449f80750cd2250a01cc00d03ce2b54195865d075900360068da7002600e41a5400d8026003408d834a801b07bc01d82290026043c00680f714be0114064837f082624fc06380fa808b07bc0fc809315da0f6a01dc01306a6043c49d80b11182213c01d80f708b2369c068851b10520aac140809d078e0fac03d83e5008a26fc0da81f9039e0bec33484c510de25044db878c813b00340648380808b0f1c1f5807b03c500ee4278013049e00ec1a5804503f6181c0a7813d0e0d0116427824f008a24fc0f7801306a6043c49d8075013a250a03ac5510b5601d204ecb010139011628682831282185c0224013802604fc49f848f01b104fe06c8617016204fc6a2884f11820364087893b00261ca42a781ef0166369c41483d5049a08940d583f700fd06ae17f83ad0bb6198c44487810e320ce4160886f01ae0a840d98014827f04fc0f78da7049e146c5c38607028a1d1a09fc61701b3146c00989410b0224fc3948b3111fa0c44087893b0162036442785af035620b409f876b13ca034c224886e827f04fc6a1886f01b624aa0d5c93f1276213c46084810b8a1ddc4d886690466250a06cc05f011a25043948b31028a25042c0893f11fa24ec05888c101a220b40d580d9125506ae1cf84808027004c049c09311fa043c49d861712820d7c3348a05128624ac66584808127146c02f808d021e24ec05888c103de112c1c38da7040624fc0f082a10355004e28d8013127e0194087893b0162230404981ef047e369c056820305422d4c0d5c28110de250421a884e8127024c59883da8027146c0d28013012607ba087c10f00ca0f740d18132821f0e2c1f8810f03ce071c28d80ab0afa0f6a087c38b07e223f405888c10c2e25040d5847d0ce224ac334893f1286337c3d1875d021e034441641338c2e250208dc0d7013903ee437893b0d3a213a058c2090c2e046c07f8a3d01f6291c058812108de06e4503411b8266082207dc0fb03ee017c0d782ae81b3032406c874681fb019423d812081f7082407d811b03d602c407e813386fa187433a894081fb03fc07e83cc8237103c09981fa81f70c5c1048ad9055603ec08d80e5040a18ac1ed44ed926624bc41589370b56346a228c451126905b6002816c832f241c4a98935032e2162275c6170c3207bc561893e84cf0fc41ee82ef075e0f541c5805f04ce011a273c4210455139605f8520844f033c071822689c72174399881a89c316dc48a430d83de0c321d1c57f1491097e0f783b905de0c6c1d18b870842097c13e814f0726287a1e6c1af17460f321e0c1ef170e0f0226fc56116510cc618f833088fb11f460b43b187660f941d843dd875e03dc1ee44dd85de2a12198c253066207bc166449783e224d2094c1270252125a26dc61707a9133e0e781ef063e2722265c61703dd132605f81d70636179452187d2898b197430644c189ae00f620e803c80ab31a402a449987f63232039c5b31311008601083d900e505f62ed82a68007000c0be41c38006070a24bc003131911c600186268883000c37843f5800628421f9c0030e350efe00183be87df000c34b43d780061ada1dec0030d410eee0018694876f000c54c438987e207bc37b838a85df07bc1eb425d85de0a6a10ec49709321852043ca350ebd021606980870106032c06e80850ebd021e069808301a6000406e80cb0efa021617988d481071fcc00088408007097447b84c1124e087448583f50882248c30b83bd0106021c04283b70776186400183370c36221c10e890b08ca132c2498bc9099109762208923043a242c1de83bb076e021c0428083000a21a41c486170c32186c2658003110e124c45d8001100611a407f8ac704ba035c39143898882248c10e890b0982249c1c48759132212ac0028869077a0eec1db8087010a020c1f983ef0c2e25e45008c1f0b3a02fc0eb831b0a41110631284c1124e087448584cf07eb12ac6638c26843b0fd4491800510d208742608927077a0eec1db8087010a020c1f980e10cea2abc67a88ba87eb08741de83bb076e021c0428083000a185c30d8869110e038455784c1124e0fcc67a8209117508762608927099e0ef41dd83b7010e021404183f507de129448f8471098a185c30c8003083a110410e8cdd122d087620e821d017e2e72262c4cf077a0eec1db8087010a020c2ae8c1f000a21a426785570ac61312267c4811245132e1de83bb076e021c04280830c32132a262c4c311ed11c6238845d0989130e0eb836488f30ba405f8a8c8883110425384bd043a11e201ec3370079130626186170981132e25480028983130426544c5898a248a260c4db1006130447b800510d2133c17188a305de22ec17a8849098609cc2b18bff0f021c6411e888703de)))) (q (q (q (ReplayFast.packedGroup 6 0x841ec848d026500be04c88790c3600bc42e886d000203ea017c1af0a9e026443c86170c32186c03f885d0396219c01e8af708be13a41b58053070a23943a9802f0761072e04c88790ac2158c4398877038f02fc07441af8356026431488788357026443c82c50fea026443c82bb032f009c42e418f8396004a0c6c0011019061e4e3801282fb0cac1a8417790120004495416d83a6004a0b5c0050131058e59f8155102a1fc4400817f0c8e19c4519881082ab06a43fd413f8132086a092c38903de0e6204cc1550fea02644368477027d0266338887702aa1fd40928481080a19a443d83910cea218466584ab10e6026400982730b662c6432685590f421af404b85ff0716047e2ed8160813319a443d867110ee12040aa87f5024a332c4398099012e21ba04cc09906a61874334887b0ce221dc24081550fea049466583b510e50266334887b0ce221dc24081550fea04946658873095610ac2028391085a1d0435c86bd012e15f40e9886f0716047c0b0837b071e176c2ce809904d617fa092c86708fe04920aac67502a9058605f8323054d055631281f110c104fe013885d0c3e0e8209dcce1103104ce35983be824f12cc093412b827a0aa2093c17f1411049653b88668243048433a8836823b28d408e412194820cba08ec0cf01c61cba08dc45d13c5043e403845d101103f62d385b907e503ee01387f481f313dc24484f481d705dc0c383d681cb039415a87f481cb0a3415a8bb310250366004889681a30d8c0128114816f0014173404180ca0102021c59d0a3a14640be85fa8027004c0218bae810718bc1dc40438026136c18b8005016e010c426883b01c2020c17e83210c7610ba041c043109a020c41d40c98c22031205bc62f016d031620e80db162a012a05bc83b0086213400986170c32135442740b386160b1a054c4ff0745020e51a80a88087004c01d8082802721640218675002502a606780e30e55004e0098840813b1774633404380861fca045c4bf154d010e42c80430b0216142be8857108e214c2408d3f1996213406d815480872164334885b013a010c42c808b0ce2281442b884d199616ac2a884ab108e19343cf87a1143a1af41f08d12813b21640218853012e0f4a021c8590086214c0f080971221010e42c8043081a211a021c85907562134045804310b6332c0c6408b89022162021c66910b1004e0f888588013281c00981e7001219bc249896114da0a12020c57f0409004e609800980860104009881311960004004893510f203840578829016609345c382a9013a026c05b81fd171e29b420e80c505fa022c1cd84ff0e86131c4538124811707ec05481fd0116032432c86148193054c3048244818b1074317861509fe19ac04540b79196004c409800910f2000449a8299015d02ce00988131196002443c8001016624d204ec0131026232c00488791052000449a80af00862e1c04d8063053207ea021c0131026027448380b711960004004893510f202cc07080af170e09340a782fd0c5e09345c380e1019e2e3c025813b08be107402186150a0a212c10f40b780820394616810507b50276503809d050e2574072827f10b22e1c0f381f50166097449a89610b662a44385409d8026204c4658001001224d443c80b3170e027413e895c8167079c536409d8026204c4658001126a002443c80af01c209ac5c3824d029e0bf4317809d171e2a2c025409d9196004c409800910f20934000893501c202bc17e885905520bfc020855912a616bc04e40418026204c0f780410be608244658001001224d443c80e107aa02bc5c38829049a0bfc05b826b029e216417e862f04be254c2d780c50166241a062c30b0532287a05bc3d5027a07bc05b890706162d7a05bc8131196000449a80af07aa04f40f7824d01c202dc17e8607019e2e3c3bd841d0cb20d9a05bc8131196000449a83d505fe2c04362862f10b2097c4a985af0167157c04ec79b093d024e22e849880f7087424d404192ba0c7c0f78a07170e09f40fe80eb0dee062c0d2838a80130afc00440138026257404e81ef063e271428d4013801a02dc00980eb0081004e009800d088601ec41480b3013a07bc11f8da70716024c3bd40b388b22ae41264093865602cc0e8407b801e114404e800d0886004c049838b10b20fc44a9842b01ae009c0dd8196802701ec009877b01ae0102009c00d0026369a05bc4431b4e0f6c0f7407b849e01ea04ec00d08860f6a049c00d08860f6c218407b802e079c29e851a80eb2ff441c404f987e27d2020c005004f009c006861d03c100ee30c800c804f0104006401f9436337a009c61d03dd003600680ff00ea11b40098049075d004e049800d00ea118c236846f008a00ec17f801301fe116c26b801f018a031c03d8907126a20dc43c848b02fe12b40ba89f50ec21d644f286df13220a540a38027009d007e00680ff00ea11bc523801f00f61dea00fc00d01fe024c22d807b003e00ec26b800d00ea118c236846f008a0bfc00980ff148e241c49a848b02ea02dc41b817f13ea1d644c8876101ae013e49a87e911de21e457184ad13ca0b4c36f8295028e0a3c09382c9045a013a049c00d00ea11bc07f8a470c22109400a80d7140e01ee00684cb158501d600680ff148e01d403d8af301f208aa03dc00d158607bc30b800d00ea) (ReplayFast.packedGroup 6 0x5fc0d18af102ae24220d1c0c70f0609a4518829d12aa13fc0d1418d9a1e201a0b7c06b0016120406e80d70fe2201c334881513b21e9438c816f0cea05520b7c16f1b41056e000820c80d701ac152818d02b506fe58f8900831b00040df848102c6006414d415b801619d40ad406b801601ac142815b8c4a07c445f406b80d600040858481050a063400c8057053501ae24080010196030415782b3095634dc2d58ccd0d921d6414280010502207c03588c108d6056a159c001050a08e446642af8002032c24082af0cfa0acc20289df103e1a0441c42b398e222e2157c481000234dc665828511710a96085800b01ce00fc1348c070cea021214cc17f14650a460c6892e834700fc09e8481034620c44aa8af1095a05fc4ec8a331201068e09e800b00b3068c2be80590fa5021e14887f0803304f401f820d1199002e043801f02ba002c45c847302ba021c00f800b14ee22e2005c15d010e007c07180cf0ebe0a6401f881f02aa1a1c09e88cd0902098c59b88c50b3a13fc005839b054a0062043c0cf01c6057433a808682c7007c14d415d81b61204312866901c20cb40f881631a9a205200cc05702b9004600c801105290a9631c89e8854305fc2598a6918110a56003877c852305bc077428b81b627e2143c0010d0e22e4466875f0b562bbc0658769103e27044eb418d831a2312142c01f04c10a0e4ec8085103d0a0660e8154802717440094229899e004a052c229014909e61148278829f053c009427f87d2004a13ec3b50025046608c80128017002c009426991aa004a0a2c1450025059e114816684c3260400941ed83da004a014c029002509765318012849f2114009424d87da004a125c7db002509166a4801284870e34009424197aa004a11fc607002508e65808012845b08a450f422b977e004a112c3450025023e047801284372d94009420f9786004a101ca87002507e611485d683ef090400941f58b86004a0f5c5c10025078e11485d483bb0be400941db84fe004a0e9c5cf0025074611482fc839f173400941cb85be004a0e4c1c9002506fe0ed801283670a0400941af8506004a053c1cf0025019e1788012807f0bcc009401f85d6004a00ec01d12ba007c0d981bf003a2574053895f00ce20440d9801f035e20d4196800500020b140bc8877126600fc44a83d518ea08e417f82d10026097c5bf831c814f00744ae801f0366029c0dfc8c9061a083a053c067014e20420d9c01d0c2e2572053c01f000a000443b8a7d1265007e00e895d003e186c1be8894803f232400f801d12ba06fc107801d12ba06bc41a81cb10220b14053895f003a257400288770c5e031430a80e3019e074200fc8c9000a21dc0d9801f1022000411c8932803f035c00f41b3836606fe49988c90002019c40841b3803a2574464800510ee06bc41a88b1039620440df81cf0c36225407180cf1442079c0e881b3040e2a84162826115e9074630b817c8397001406d8876837f06bc60082fc835f0a4c0df81af119106fe0338811000203844994067803a257401f84eb112900fe00e824a803f28d401f401d837e232431281f110220074499806714f20eaa00ec625037e23240f8881115e224143e186410902007c1d081e11b120dc40e580bf03a221dc06381d7003a016414d41d1803e18940df88c903e2204424081e1112a1f0c25582b316dd072e3e18b7912a106960d28174803f18940df8481119207c44088af1120a1f0c2558a79012e25441ac801e837f0cb469b414b83de052a033cb1f00cd06be1768302834b31d4009418b8486004a02dc445066e019418580b300b60d3a0a1cb4309e904ce0998b6c827b0bd40094133806204ae3348812821f186c07dc0310fed02ae0eb833480e307bc18580aa806300c440880710cd62052038c617006220440748031102200143fa8617065619e43fd84a500e2135c67a88a50fe101c603888070c2e186440480311022129425580bf101a04cc00f8359034a2002038c617000a1fd4038832b13f102b6172831280e3185c01880e91021015e0ee80128063015c01880050fea186440480fb0c2e136c18b87fb021e205431780ad191a1854403880103de0ebc5808399089e004c40682d504e616bc57285db00e1043e26d8617000a1fd430c880900ae043c4038c8d0cc60c843fc82ff03de0bbc37b880d0d861b3c3cc89f9083228a2087c13d0062200430c8809000a1fd430b81ef0dee062c18d82171019015e30b83d50c2e0ebc09e80050fea185c30c880900ae04cc081810f0522062a087c6170c32202402b8133025602fc309803108a6050c087418b8d8602aa0a1c80d1002127c10b88148267184c307828b04b20a92095c6191012185c3078057037e10dc02380050fea04cc01886250656184c30786c30156012c148848708a5015e30b832b0c1e00c440080050fea186440484a90996304c3fd81330efa0aa409582ff0d86015c0fd88a5009609ac3f8853b100d04ce30c88090c2e040c1d7411583be0ba456540ad8c5e368a018c6170c32202419b81ef01660c2c09580ad0dee02ac018877c81f71864404861701f620442ae85631706203207dc6191012185c15180a9066e20042b0864e8153185c0c5409f883a1084273838b072602a2029c4050b56190a010c17b159a1b743ae8115028e050c27884f7013e)) (q (ReplayFast.packedGroup 6 0x23342d984ab19722c643cf826b0dde0814630804d0a5e0e720a0c8b900161a1c46285af09b2350a073c14103a100fe0a080e6802b00fc00a41dd83ba00520c4c1890029037e06f801481bb037400a419383260052125c4d1002908fe17b8014847b0bb400a40cd819a0052065c0cb0029034e06980148293052400a41318262005204ec5a101390566162815880ab12b46914025804a015208ac0bf022901060eb804080c319c403041ff846207fa0e4c00b0391088601988be815715fc05541f181b61fec0f881ff90fe307415e88ca83e3033c071875f0cb22b52001c4b71772262c34f8347000507ae5d4890683cb1fa433887e483ab176c1e74105820a12ec22a41d383a607ac00841819a2e204a009c4cd002505b6019800101d2204a08fc3c703c903a6002803300021fd4052c02701e1025616081aa8067029449a86170065017e17080148067029449a809500be00cc174811f017e0cdc1b580b306e61852019c0a5126a2a1402f81d5030223ec05f80a5126a03a417781ef003a176c2b186290f1e1af4019849f047900ce18d80bf02da09f420587d30066167461781fe83ab017c05f80a5126a0aec445831b072d0606052893511f6017c18d8181003a10142b186290f1e0da4139816d04fa010c2054181814a24d402f80bf01d22a1208fc0a5126a195426e805e814b1204052800b0301029668a8671126616cc19682790c4a017c0f88807182e11fc6c488fb080a02943bb86030bfe156408f40a58ce20754499405f865a24bc02f80a5126a19c449982791a2a12041108d8111f50886052893503e22bc440340a5814a2a12056c44507ee02b2052c221003a017c30c800d100e0b1433580a48443017c110823d0576222c162803b100d08f605288070c32186c006888a81a30ef438e80d10431088602f8273125e157430d8221100e0b14607849e844300ec445405f847a185c02f408d970e053a02fc23d0442201c54281ef0a36369c046805f047e05143a4423d82de24d2110c497044224dc002823910d90886162892f04422cf400e4221800a21b430d888b043f185c11441f788be1074172803d066e0d2426b80ed09ea044c1ff8bac80b711d402d41e3928202cc0dc41c981b624d41258961039200fc53380148393031c127829a838713fc0e68a48836714941a98d00834b031446641a3800a06420d0c5a70a21064604c887882c3187c44b413f827e2172070c0e10029056e0c1888c8273064400a41258ce2007206ac0d50029000e389879f06da12e400183090385019e0338014824311b409c411d87e20e2c221800d0249027e1f8831b03de02fc1dc8aab013d028e677814e80870d4c3c786bd0f221b044f58042812f117437940158242005203acb150089012e22f821f082d005604b88370c2e0054051404581b6033c071800713f1005600a882b008a20d403a863b0342012a03ac015105604740228075106a0c7c0e886410346206c0f783af06620f041518277059a0b3c1fd844d116501d641a8097106e08a41974045802a20ac40f8097106e011441880750b5619143cf89f301b62a7c16287f080eb025c41b88390c36206c00a882b0c5e0212022c81f012e20dc00a882b023a075c022883900ea364c3178273103a097c40d82bb047a269c54f404583ae0054415831b09ca047404b88370c8201140fb83610c3607bc40d404583ae0c6c05f80151056149427283eb0be604740e881f9087218f200ac015107201140b087f10242056a0b0c1a31036025c01d8836808b025c41b832f008a1fc40008493103d011604b88370c32011209cc30b00ca02cc222834e823304dc09c814f0232026a00ac097106e0cbc04b8837002a001440c8c03000200ec3f84015802a19bc40f401582c2025c41b80010c5e1fc433588350366194c30d881b002a07240f7851b07be20642488da710620b040d241b3812e20dc317866b106a06cc30d81c982c210ac00087f1012e20dc40d801503de146c00683df1032369c2218831058210a40d2cadb06ce06920d9c097106e058433580010fe20cbc1e883c503de146c1ef8da7011a017c0f18145034b08fc397401580021fc4063829b01ae071400a41a3812e08820b0c0970c2e20da04bc121103e18940f887f1012e001406d8098812f025c4188121103e120431281f10fe220ac0b08af1104905863388835199619a441c40978cea15f433888350c4a207c0f887f1012e11f45788a050cd220941c5882b10721014255816f04e616cc3268b190f42156435e87d702c1063621e852482df002c0b5416381a607420abc00d1119031640a8001126d021e40a8c53100d006e400800111f5004600d8010810b031426940598aa61574114801c8033015c0e785268017016433a8669001612043128261031a07c400c88be80d721fc44580010fed016602c800b0902042c06980d7018e029c11c816302aa2bc4338801d00d6222c44c881b110a12ac14c8cde80d7146c0d982750f062c8c3a440598c4a0694035800b090219d40aa866900b2201c40a8085010d0166035867502aa19a4005867102de120406980c702ae1d240e4826915e220ac49b84b302fe007414e81a30eb226c427684ff00b1068e57d88fa82af01ac33a81550cd219c400e816f0346055a106caf11201068e591848082af034c2408839095a) (ReplayFast.packedGroup 6 0xe414e8005032212044098961049e16dc0aa84a901421aec2528d7d157e09cc0ba863b01c205e418e8a0905fe127433382dd01ea024a0aac48102990416082814b800a064400580d8820b02d40388047053a12044098961049e00140c880e1094a05e46c7831d05360ea205ac071000a036c0c84071893e011c110800100e2052c018800116d901c6038822102aa0afc01c8177016a058c221800d055e185c08241778b6e15843b34163888600340784155844201c405a8443001a120401c889712c200140c88155120e187c0f1415582aa034c25b8c25166904e631d81630b4902d605a803b172502d609c8481016901c60238221000201c40bb8031044200045b681778442052e00080978902204a038c039008e01c415f8097088600340388221094a00742d5814b096e19343cf8a1d0c36137c4428617020a03c20a5c0d301e1025e11080010902025c0bb86191025025e0a58096827312040044097972601c60e481a2808f00e4023813900e2127c46685b7152208840e084a9012e05cc071819d0ebe067c0734071808e03dc01c8071093e1294466801d0aba030427080e110c101c624f80a30ff603dc1108139008e00e446684a5003a157405e88b9038212a423286f302fa0b0c430831902ce20a404d861700e105f60a280f682cf0ca45e641458c521e244d8816682732e2407b41218aba0072082c0d70241011e023849f1199011e007804702e604e406d824f01c6032410680cf03e2046c22e81050c2a1d7c0a7817d050e0e9c0a24139807204e425288c8841b038c58a80cf0ebd07065ec80f682732cf407b4047801e04e40b980471192028c1278229037f185c07b40478072088422b804681530e2c0544139800a218409c820d119104e61108047096e03dc01c855d0219028e5ca80f6811f06fc11040478442003c01c81c1011e034c0e8824f03ce0aa41568b8f170e0a0c1938047028a1e7c031873f15ca22e2047c1c1044203dc430825f03b204e40518a27011d028e07b80bd1172023c23d8065014507060e088c902e6083607b861703f7186c114887e8383088407b80390aba06fe0b986290f1226c414140118c7218dc0084155890235f2088c329013504362d5878a81ff037414a40f7801e232a026c07f009a03c2046c7130f3e070460482710881013607f80a080970c8410740398072012c462804d12a6186c4488317009a136c4a9404d809619d4462404b809a012c4a9867112a209cc04680f7022220340bc823106821c444d88671021a2542088c04d0096254c04684810cd205fc338895112aa12cc11987a30eba2bec10640f78096023402680f7127600344a9867112a22034334848112aa2dfc59b81be81ef012c4a9867112a2023402680f70e2226c4086c481046619a44aa40f78096254c026867112a209cc04680f7101a05e419e82ff0c3a0f5207bc04b12a60134338895104e60234240817f067a0bfc15580f701ae2b54396404b8eca0a4413c80db101a0434046804d083a044425484e902ca25543178615009605541e48c1a82ab19ac4a84111883a023406d880d02f2055402680450222117422f816512aa18bc30a832b0092156c540845a822310740bc845501da04443658713068209cc4a88c3102ca19ac4aa4155865a036c10b410d821a12f4253821102aa09e420e86150c2e094a086c08d01b620340b28955097e133410887650c5e032430a85050089023619682c8809b0cb416480a70596002c4a9832d0eca036c022880d042e079c0bc808d03f601341568ad501da0bfc34d810c83db029c02281e7170e07b214dc2ff05350b2e00589530eca002c4a98291865a00ec14842c981a6038414842c78546199a160c61703210afe30c861b001a226214dc63b03960a6a025c41d00950ace2bb836f045505062008140825304a41654023804622d2157c61b1109095632285ab04a90a961e5801d12a6157c48341438132219c24284050886050a14dc24100890a6651a8044850f07144764281887e2dea019c001006509e630c893a84ef24244aa89370ac20d6451f411b8952046a0b0c00902c109d6000803084c719c42f981810002232a12fc09516b9093e0ff87fb0fee0aec4094217901a0b1446241fd8e3e23320e6c31f03de07f20d4c01111c1055631c86370421052e01d8008828316e4258806f06ae0f8a07ec3d701fa143a081c55d1111030600788cb0c32185c002861b1182218443f841d075e038c081875f03e20d9a050c41d08ba12a422a400f801e05ca00bc321062a03d416b400f802e19a4466800f04421a1c0aa8a77182e22e446280e104c6342a00bc017001e088423084730716052c37f403f8142105200bc00f04421184223400f82e61a1c00581410182003c19180bf0902005c60188cd0b6632e43cf873f03ae06ca00bc25f0901003e4628141001e074400b88b9060e097c1c14017849e0552007c0c1028206a42158017001e00fc60188cd039a22e41838b230705073634380bd842e231201bc29b146a00dc3af80bd075d03060a0829b006e09d446281cd03a21d7c24080c11a42020c4664275853600dc0da815502820e8451a81d104be0e0c241828684bf34846a0424f8d0e0d6464d8c5f090623320e8c0dd01961d7a0a0c141163e111a0a0c1410d0e22e42ac800b0afa075c6858669080a))) (q (q (ReplayFast.packedGroup 6 0x250422f800119fa187c0b44031805603340188013025a09cc01c85af0042011c33485f3054a2cbc4834031802604b4023802b0042033401c8af101b223bc3f485a505c605d401880378c42078a018c27302fe0c0419e87150d7a1c443b1870f083216bc68985510a1e06dc0de888906ba1774094402b8042004c0238039034600dc00e8017005600c41054037812a00962ae8b0a80430084012800510c208fc02d86170c3600dc43f402580be016c0108025047e0a6411080010265009602d804700be00e40108013012a03a4215866b003a02d42d7843504e61fd43da8185005e088c3c9878f080a102420187190d461af419f810304ae01dc0838025043101de3c986a301a1017e05180d300b60354074405b804203dc0d180d3047e28d40644021808e008402d801d00be021c03b80c5000a038443d40778062186c070807080c7093c1e083d51052018a038c22104ea01aa031c06302210176162808e806301c403b861700ba00c2043c0d3005501f644280a908860032034c0ad07822e4a015c0050055017e02d801d0042004c0238039000a218407088cd0b6e0884255864d0f3e1cfc50e861b10fe20a402f855304760f040f788b900c62e1c04d405f8442186c43f84ab0c3214444bc88c1036a22e40b3841280b700e40108013008e157402d805f00d207cc40a40698c36056407d405f804200e42ae8013119a0014430805f0182051202fc221017a22e430c8617118202cc0e8405b8042004c01c80a3086a034c015404b86a6060c442402b804e04fa010c013008e00e407b8021003a04940d681e512c20364015804b04c60384110405986020c72025c039008e004c07b8021024a06b40f2896101b2034c015c19112ca04bc4c581510e261e7c25784a1056e11c2010c0f7008e00e40d1802b01b20084070822100d60694665801b163e2c54064402b834603840d180f7002609cc01c85af008e08840008021102a204c3d48cb919961e9400d87190dda0e941b6809106720d0455d808701d60bfc0ba835d0d5e017c10380888043034c0d14015864a0b72009c0150026005e335801c8027016400a8047007201a402d8239029601f42ae817f0c5e0254074842b000a27f43da886310ba00bc3c987890f221e3c38c87630eba1af44ba8013016e29544d5833b014209bc17f830507760fbc39080210b3e143c5f3802b06c6101465881d50bf5004e31780e9000a05fc01787910eba25d43c487630f261c644fe88630f6a10ac04a855d0be6004c00b80a1181205c452a89ab04a20eec1f787210eaa00842c4859f0a1e2f9c0d4835300560d8c0458391028500861df84a30041005e190804b0482080c16c81a9092a087418a80170512096408c407d847201f202dc06900b2011c00a803902de03642ae80a5047203640ee862f02da02541258013000a27f4329885d030a16740fa862902121e2420f87630c2a14440da80c3159e079c0d880ed00b60ac432f8264814b034c03ec005032d01c630d81a280d3186c00a80050472064202dc1310292053c0c54059802a001411c8860802b001402d887b0016258400a801d00d2087c44c401580b2011c02d8015000a21ec005896102161c7c0008221030a00e42ae86290f261c640388899008a2a8419d407180b601a6002887b0016065202dc01500b2011c02d801d024a06bc003861700bb05940008221063e0a8c1fc80c2800f000411080050322036407082b901de05d414d81cb01c6033c003821b00d20a8202dc015008e00e402c8001044200142d5805b02ca0384082405b8be600140c8800b0331016602c8815057e01644b0804d02d5016600a80470072016c02c805d00e2153c03e85610a9e0074002861b032e07b412e888480bb0164038812500ba025406d808e80fb186c00287f703da1fd202ec07100fa017400280e10fe9017603e80d3000a029202cc071003a049411080e900ba091c2b0805901bd017605381af01ea03fc12788010826160c1948287040a0aac02e810081ff097410f88b681eb0aec05384ab035e185c4bc81cd0e7e1fdc3cf873501a501f603e862881bf2db412e82ae80b70054023803900b601c2047c031049d016e087800500b606ac069808f019b036c110408f857616ac30c8157001a189466586430c2e22dc1ff833700ca0c2c23683b280b715742d5808f019a185c30c861b001a055c02d8884819b157431285f30c52014c3c480d31362009c12a408f844212ac3c54015808e00e407b88cd019a0054047801d02e6037c2a981fa81bf007407b80df01ee18a43c489b10e6a0382047c8cd0072033400a80f70aba030459d40158072088400a80f7000a218404780591711023e07b800510c2007404780df843e07fa047c08f01ed005601c800508ae218400a8260819b028c3fd40c9819603fa061c0cd01be001a02fc63b00be0b5a023c493008d02d6090803881430a5c42f407583d229b2038c1a3009b002c0e48812808f127c05a8071008e013400280f502aa21ec44c80e301920a64070817900ea039c31d8321091618541ea8ad502a60d4406182dc80eb0b1408581ed00ea153c54080a082ab011c05a804d007205541628b3c82ab129400e4105931200ba026c0b5009a03ec07ac61b0169013605a8071009a036c03840b5893e02d424080d8816b041405a8071008e) (ReplayFast.packedGroup 6 0x3402b80bf06362aac13e8245005206a431c841f084e35d41a54021801a02fc18d81d708161494153837505460ccc0fc40118022323200dc00d021602fc00d819106362aac0eb836500ea32d200dc01b006e124c0068c0d050a16cc59b861b0986221200fc00d10ce09fc13e8563080a010a00dc6790039004e070813a801b0084006801b0046007c0098047007200940188679016a014433c801d08ae00f415e837d111500c6023800d0026008c00d80390cf200742d58d2f01c2007c06580dd04d21d22012c00d0036008c00f800b0026190402380af126a19e46c78d2e8043004c023801b0046013401c800d0cf2007408780250c360082012cccb0c2e186c0ed80a7016200c4442402181b60082011c013008e00ec0028191004a02640068039004602d443b803d056a00d430b827b00fd00f6259810c8077003400d800500ce04fc18b82250312064c5d1809a804b068c01289fc8027006c0098285001900c61858cbc8057094c19982cc8027004c105401b8072004c011801d0b5e00c401d800d00360824023802b007a08cc3d1875d152200fc30d87f7166e221201fc6190c361fdc446888b0982274a01ec209046d00ae01d800d003600ac10480390062004c0238023003a02d42d782bf096600f406d8a84807b332c50a861b00962e4a01dc00d003600ac1048031051a00de30d84e28063004c00d800d008e00e4011801d0b5e00c401b867501b225844098233166e1e8c483875d152224d44e984d7007a053201bc023003a00ac00680130cea03644b0803701b624d201bc047007200ac00d8ccb006e241a018c02300560034009801b008e00e411e8675015e24d44b0801d1996241c06c814d01661c2a012c025001900ae0d18005002621ec312801b001a008c43b80b50056009410480e4805701cc3144025816203c2011c67900190086058888a8037185c006867502c1004e337800d808e00e40098021001a009445c801b037e028c3fd8c9b044200ac3c489b1004608cc466402b81ee15840608628804718bc07b80a3006221843fd8c9b044202145c4401b808e003407b8025117200e42b080210026007400d800510c2008c18f8017119a16dc259864d034e1e7c110861b143a21fc28881ef01c606d465a4025801a03dc0108013008e00e4012855d00562334119879f13e6348431480c1044100ae0df80f70c5e028c0158221006221845ec841d08be00fc24c403183b22b6a015c0f701461fec0df830b0aba17cc00784ad00562184018824f03de20a411683190dee2f62018c0f70c522ce43c4402b83760c3a012c039001a03dc00780210026011c00e801b0ff605ec0118063002e23342db84b30c9a34843d287a304421a8c3ae861903ee2302011c00d037d006e051800d8042004c02380390056006c00680230aba2c3401288010266014c40a402584e615742d78025057600ec4428b2f0199008e006804700361894010801302fe00e400e8031002e01142b08617063e0a8c011859d0b7216dc2d387ed11e607f43148b030f261e44135826d04e21c643ae860d18120ffc27a80f902be0fd2011c62500ba185c2b0817f160618a413682710f261e243c8878f0e321a8c3b189b10eba050460488f91a360bfc3f6881507aa008c44c863b0612199c26b84f109ea128c23880fd03420d6c0374045921205944004031803600e4009866b009e00ac0668021008e12b421580390026006c006866b04ee05dc30d807c801b011c00d80390c4a008400980310be61574586800d02660662006c02b0062006c0108013008e00e430b80cd0aba16bc256861b0c3228fc1a9800d02b500c600d802b003a00c42c180590442185c15183f900890166215861b00e100c601580310035013e2db82be8063019400e8617054601a2016c61b00d5006e01580210026011c0bf80390062016c01685af04e60164027801b0442017c68d81270f4a1e8438c86bd067a171417f880104622b54022405f84e616bc00d822102fe2054484855f0b8a10143cd87810efe0bfc38c875d08ce13d411884d707aa066c688404f819a09cc2d7804f07420784237805f1929013e25682730b5e154459789090f92233c68d809d16321e843d1840908061af43ae88890bc2187c442804f001901662f982a5120e258420289e0805b05fc00e8125035a07ac06c800912c216dc68d84b30f4a1e7c3d187190d4628743ae806d0302093c57a864313a6101c02c80bb05fe135c0ba863b058e155467d850f005a01be0db8395076e044a036c12512c207ac06685b71a361e7c2598d1880b700c4010804702fe004c01c805b00da16bc139806f04422cfc06c881312c20ae4093406f885600040d28813074a0922036c39102fe007409281ad03ca060413180d9001225840ff85b71a3612cc093808d0f4a09b41388a1d0e321b7c07983bb0e42051c036806f045e0d8c28a405b8026016c1398047007216bc018802102fe2bc406c89611a36049c3d28719053e0cf202dc02b019a011c01c8013006204944b085b70042346c3d286df0e3200742c1806500562584259800901b205fc0dc828f038a29ec0918139040209ac0f482db15260cf452881748063004c0238039006204b402d866901b2204c48382b90469006e215801b00bf157c597405b806219a440980010442036400488130c42)) (q (ReplayFast.packedGroup 6 0x5fc02f896104661e943d187190dbe1d7419e87cb00160bfc091890705ba000c0114013801e0024002800f006e257400080130072005c0154013801e001431d895d00660094009802f0052028402e800700c2008c00c841b000604dc00a40018002001201bc005001e00da00dc01b112d00e6019802f0142014a00bc01701cd00060698000806f0724000400b80aa002a01ac041000100ce063800080632bc4000402f81ae0002001c2db000500b629d800a805716940004007800e016a014c1b90001008e01f8000803b12b4005401980ca0002008c4330017001c00b8220800300840078001001600cc04b400b80021204001800b00020072005c0630009000600b8007001600040d2400b8042003c00380330255000600b80070442003c01080330302352c0004007800e00140ae8020800f000c007816080030004001800f000a0134005802100660364031804902360532000c017001e0014005804d001207fc010803301c205e400c8961004612cc4838001022e09ac003400180060014005800f0092013400480d9004200cc00080a712ba004c3108051005e02244a08cfd0c1e004427489e308b610ec5374023802e001400c809f0331008600b81bf00050076024811b07b5005e33a8017001e006c33a88968037187c00140198032033c07180a0802f003c00440118c1e00c4084400f8c2e000a002c0050582000e001866900061204001801700160c44338800f00de006c206862d1b12009400882a700ce016c199803703f1006e0018671001e005c00e801b04420694001800b0b6612ac326879f0e7e0c4403780250129006e33a8002802f05ac001c003002e000c0f7808500d62e3a00bc09300ca01ea001c01b093e005c01489610036129401188cb001e24d4010895d0002225c001802b102500a6014801712c2006c25280231196003c49a802112ba225c001806f010d00a600b800f126a008c4658001112e006c252895d12c200840018813005200ae007806f00e6009406b805a8053005c0148823066636c400d84a512ba008c465800f126a000444b89610042000c409806f0616020c189802b054e01e4063834c8043005c00789350046232c000881301a60082001c7e903222594001402987a20f1400b800f126a008c465800100361294010804d03f20042011c01b092500860d1801781e2003c0378073004a00ec00b800f0036124c016401b806a0084011862f0036225c007893500de022c029804f002200a44ae88cb00ae0b8c0008273084e05d4409830100ee14ec0f4890701061dea01ac021004608fc014c021051a008c00d800f009e1b4c01988ca8047003c00d893512c212ac037807300420094008803b0b3a0d4c325879f0e7e3402010c1a3003703c4010802300e6006a00bc077018e07a400b4023801e00b2010c0f1009e03c4007806f00e60094008803b0b3a0d4c022823d0c36222c10988988037003c0378077018e00940f4803b002f035c1a54011804a01c2007c01101b6003a008c1a300422e4c008806f0c5e3232007c017001e006c0b5400f802e003c0b54017802e0086008862f011d005e0028021002e258400d8190802f004424f8005002e006e317806f00e6010c012807100d200f402c841f084e006a00bc023002e022c0728867080a158c314878f00e6011c1398bf0804701b4012807d0096107c03f401980320234317813d087e194a010c6410021004e014801c802300140098099001f0c44502800b0cea0044007401b81020d2a009c01b00260084011808500fa01b418580910106029c273809d044e164c0fc402381b60214037831f006a026c011809100ea06a406783c2806b00d401c803a801b338c00640a1842a003204fc2b3001902761dc800c8137047c006409583660032049c267001902460e1800c811f027c006401980320032030c061001902360e7800c811709340064089848a0032043c0ab0019021608e800c8107045400640819aea0032020c041001901fe041800c80fb11e4006407b87ba003203bc4c9001901d6551800c80e70c6c006407188160032037c0bf001901b61b2800c80d70d54006406987ce0032033c0810019018e211800c80bf1ffc006405d826a003202dc7d3001901666c6800c80af172c006405394ca0032028c22b0019013e647800c80972ed4006404786d20032022caff0019010e555800c807f1794006403d8b7e003201dc525001900e60ef800c806f0ddc006403586f20032018c4fd001900be0c3800c805315e400640278afa0032012c1d70019008e1b7800c803f15fc0064013803621ec010802710c200bc3c489b1002602e40e3800c8027003443080bf002600940e9827e8027064443087f502ca004c00f40218412006a009c00d06ca063c009401b827e006c06d800d0986003405f831b1556075c65a81e90515007e0068861032200bc121801f0525006e00d80228023003405f831b03ae0084292836507160dd4008402390f6042c01140258c7212d425e841f00f5008e00680bf06362aac0eb852506ca32d41ba818d03d210e414084168037042c00d80250322008c00680bf0636075c010852506ca0e2c1ba8db11919009600d813f01c20094014800d098602fc18d8aab03ae0084292838b06ea033c140834b012619541fc402982ca2e22012c10b0047) (ReplayFast.packedGroup 2 0x6003c00080088007003c00d8001890200140178001006200cc01280270142001a000c00f001200840078037000a004c1398001003a05fc44b800302ea0c04016833d120e1c44012801f004600d44c8825b001a00ec1a98010800700dc010800f000a18ec00982730002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h30 h44 h58 h59 h64 h74 h84 h89 h92 h122 h127 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3948,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u84 Z1020 84) u92 92),Z2022,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z305 7),Z4036,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1220 84),Z2271,(R u128 Z3303 128)⟩,⟨⟨Z531,Z4108,Z531,Z531⟩,Z1554,(R u121 Z2525 121),Z3572⟩,⟨Z775,Z1763,(R u84 Z2691 84),Z3832⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3966,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1067,(R u121 Z2100 121),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u7 Z339 7),Z4053,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u59 Z1360 59),Z2332,Z3338⟩,⟨⟨(R Z597 u92 92),Z4125,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u127 Z1592 127),(R Z2589 u122 122),Z3635⟩,⟨(R u1 Z817 1),Z1847,Z2755,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4002,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1117,(R Z2164 u122 122),Z3158⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4071,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1407,Z2362,Z3401⟩,⟨⟨Z652,Z4144,Z652,Z652⟩,(R (R Z1632 u30 30) u64 64),Z2636,Z3712⟩,⟨(R Z887 u20 20),(R u101 Z1889 101),Z2786,Z3910⟩⟩,⟨⟨⟨Z185,Z4019,Z185,Z185⟩,(R u71 Z1167 71),Z2252,(R u127 Z3251 127)⟩,⟨⟨(R u74 Z485 74),Z4090,(R u74 Z485 74),(R u74 Z485 74)⟩,Z1532,Z2409,Z3477⟩,⟨⟨(R u71 Z739 71),Z4165,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1732,Z2661,Z3764⟩,⟨Z915,(R u37 Z1915 37),Z2813,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1025,Z2031,(R u128 Z2896 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4040,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1227 84),(R u37 Z2278 37),(R u128 Z3316 128)⟩,⟨⟨Z541,Z4112,Z541,Z541⟩,Z1559,Z2541,Z3610⟩,⟨Z787,Z1799,Z2700,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3970,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1076,Z2112,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4057,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2340,Z3353⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,(R u127 Z1598 127),(R Z2593 u122 122),Z3654⟩,⟨(R u65 Z843 65),Z1859,Z2762,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1127,Z2201,(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨(R u74 Z470 74),Z4075,(R u74 Z470 74),(R u74 Z470 74)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2368,Z3433⟩,⟨⟨(R u74 Z683 74),Z4149,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2644 u123 123),Z3741⟩,⟨Z895,(R u101 Z1895 101),Z2792,Z3915⟩⟩,⟨⟨⟨Z247,Z4023,Z247,Z247⟩,Z1177,Z2256,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u74 Z490 74),Z4094,(R u74 Z490 74),(R u74 Z490 74)⟩,Z1536,(R u127 Z2420 127),Z3528⟩,⟨(R u71 Z749 71),Z1749,Z2676,Z3782⟩,⟨(R u84 Z947 84),(R u101 Z1934 101),(R u127 Z2834 127),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3956,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,Z2052,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z322 71),Z4044,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R (R Z1311 u10 10) u25 25) u30 30) u58 58),(R u101 Z2307 101),Z3322⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z4117,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,Z1582,(R (R Z2563 u49 49) u58 58),Z3615⟩,⟨Z797,Z1818,(R u101 Z2732 101),Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3974,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1092,(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z369 71),Z4061,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1393 u89 89) u123 123),Z2344,Z3375⟩,⟨⟨Z629,Z4135,Z629,Z629⟩,Z1612,(R Z2617 u49 49),Z3665⟩,⟨(R u65 Z856 65),Z1868,Z2767,Z3901⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,(R u7 Z1137 7),Z2214,(R u128 Z3200 128)⟩,⟨⟨(R u74 Z477 74),Z4080,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1477,Z2374,Z3443⟩,⟨⟨(R u7 Z707 7),Z4154,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2648,Z3754⟩,⟨(R u84 Z902 84),(R u101 Z1901 101),Z2799,Z3921⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4027,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1196,Z2261,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z499,Z4098,Z499,Z499⟩,Z1540,(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨Z761,Z1753,Z2681,Z3823⟩,⟨Z958,(R u37 (R u7 Z1971 7) 37),Z2855,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1051,Z2058,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u71 Z332 71),Z4048,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u74 Z1331 74),(R u101 Z2322 101),Z3331⟩,⟨⟨(R u74 Z576 74),Z4121,(R u74 Z576 74),(R u74 Z576 74)⟩,(R u127 Z1588 127),Z2573,Z3619⟩,⟨Z802,(R Z1839 u44 44),(R u101 Z2745 101),Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3978,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z1101 u30 30),(R u74 Z2152 74),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u1 Z398 1),Z4067,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1400,Z2349,Z3385⟩,⟨⟨Z644,Z4140,Z644,Z644⟩,(R (R Z1628 u30 30) u64 64),Z2626,Z3689⟩,⟨Z873,(R u37 Z1876 37),Z2772,Z3905⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4014,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1151,(R Z2221 u123 123),(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R u74 Z481 74),Z4086,(R u74 Z481 74),(R u74 Z481 74)⟩,(R Z1496 u89 89),Z2383,Z3454⟩,⟨⟨(R u7 Z720 7),Z4159,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1726,Z2653,Z3759⟩,⟨(R u84 Z906 84),(R u37 Z1909 37),Z2804,Z3925⟩⟩,⟨⟨⟨Z287,Z4031,Z287,Z287⟩,(R u84 Z1209 84),Z2266,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z523,Z4104,Z523,Z523⟩,Z1546,Z2483,Z3566⟩,⟨Z770,Z1758,(R u84 Z2686 84),Z3828⟩,⟨(R u84 Z1000 84),(R u101 (R u71 Z1997 71) 101),Z2878,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3949,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R u84 Z1021 84) u92 92),Z2025,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z306 7),Z4037,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1221 84),Z2272,(R u128 Z3307 128)⟩,⟨⟨Z535,Z4109,Z535,Z535⟩,Z1555,(R u121 Z2529 121),Z3589⟩,⟨Z776,Z1765,(R u84 Z2692 84),Z3853⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3967,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1072 u69 69),(R u121 Z2102 121),(R (R u59 Z3024 59) u63 63)⟩,⟨⟨(R u7 Z340 7),Z4054,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1362 u25 25),Z2333,Z3339⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,(R u127 Z1594 127),Z2590,Z3645⟩,⟨(R u1 Z823 1),Z1850,Z2757,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4003,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1123,Z2170,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4072,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1410,Z2365,Z3424⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4145,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,(R u128 Z1648 128),Z2639,Z3713⟩,⟨(R u84 Z891 84),(R u101 Z1890 101),Z2788,Z3912⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4020,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1171 71),Z2253,(R u127 Z3252 127)⟩,⟨⟨(R u74 Z486 74),Z4091,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1533,(R u127 Z2411 127),Z3488⟩,⟨(R u71 Z742 71),Z1734,Z2664,Z3776⟩,⟨Z917,Z1931,(R Z2831 u63 63),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1028,Z2033,(R u128 Z2899 128)⟩,⟨⟨(R u71 Z319 71),Z4041,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1232,(R u37 Z2285 37),Z3317⟩,⟨⟨Z546,Z4114,Z546,Z546⟩,(R Z1579 u63 63),Z2553,Z3612⟩,⟨Z788,Z1813,(R u37 Z2710 37),Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3971,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1079,Z2117,(R u128 Z3095 128)⟩,⟨⟨(R u71 Z366 71),Z4058,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2341,Z3359⟩,⟨⟨(R Z621 u5 5),Z4132,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1600,Z2594,Z3656⟩,⟨(R u65 Z847 65),Z1865,Z2764,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1128,Z2203,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨(R u74 Z472 74),Z4076,(R u74 Z472 74),(R u74 Z472 74)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2370,Z3434⟩,⟨⟨(R u74 Z685 74),Z4150,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3746⟩,⟨Z897,(R u101 Z1896 101),Z2796,Z3916⟩⟩,⟨⟨⟨Z261,Z4024,Z261,Z261⟩,Z1182,Z2257,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u74 Z491 74),Z4095,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1537,(R u127 Z2427 127),Z3531⟩,⟨(R u71 Z751 71),Z1750,(R u84 Z2677 84),Z3783⟩,⟨(R u84 Z948 84),(R u101 Z1937 101),(R u127 Z2837 127),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z2053,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z328 71),Z4045,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1312 u10 10) u25 25) u58 58),(R u101 Z2311 101),Z3324⟩,⟨⟨(R Z571 u44 44),Z4118,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1584,(R (R Z2565 u49 49) u58 58),Z3616⟩,⟨Z798,Z1830,(R u101 Z2734 101),Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3975,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1095,(R (R (R Z2142 u10 10) u41 41) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z370 71),Z4062,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1395,Z2345,Z3380⟩,⟨⟨Z631,Z4136,Z631,Z631⟩,Z1614,Z2621,Z3666⟩,⟨(R Z859 u89 89),Z1869,Z2768,Z3902⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4011,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1141 7),(R Z2217 u123 123),(R Z3209 u122 122)⟩,⟨⟨(R u74 Z478 74),Z4083,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1487,Z2375,Z3445⟩,⟨⟨(R u7 Z713 7),Z4155,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1712,Z2649,Z3756⟩,⟨(R u84 Z903 84),(R u101 (R Z1904 u69 69) 101),Z2800,Z3922⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4028,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1197,Z2263,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z503,Z4099,Z503,Z503⟩,Z1543,(R Z2459 u64 64),Z3551⟩,⟨Z764,Z1754,(R u84 Z2682 84),Z3824⟩,⟨Z969,(R u37 (R u7 Z1973 7) 37),Z2859,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3963,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1054,Z2061,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4050,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2325,Z3333⟩,⟨⟨Z581,Z4122,Z581,Z581⟩,(R u127 Z1589 127),Z2577,Z3620⟩,⟨Z807,(R Z1842 u44 44),Z2748,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3999,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1102 u30 30),Z2154,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z4068,(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R Z410 u10 10) u25 25) u41 41)⟩,Z1401,Z2354,Z3386⟩,⟨⟨(R Z646 u69 69),Z4141,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1629 u30 30) u64 64),Z2630,Z3690⟩,⟨Z882,(R u37 Z1879 37),Z2773,Z3906⟩⟩,⟨⟨⟨Z182,Z4015,Z182,Z182⟩,(R u71 Z1161 71),(R Z2222 u123 123),(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u74 Z482 74),Z4087,(R u74 Z482 74),(R u74 Z482 74)⟩,(R Z1498 u89 89),Z2389,Z3455⟩,⟨⟨(R u7 Z722 7),Z4160,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1728,Z2655,Z3760⟩,⟨Z907,(R u37 Z1910 37),Z2806,Z3926⟩⟩,⟨⟨⟨Z289,Z4032,Z289,Z289⟩,(R u84 Z1213 84),Z2267,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z525,Z4105,Z525,Z525⟩,Z1549,(R u121 Z2516 121),Z3568⟩,⟨Z771,Z1760,Z2687,Z3829⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1999 71) 101),(R Z2880 u64 64),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3950,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u84 Z1022 84) u92 92),Z2028,(R u128 Z2887 128)⟩,⟨⟨(R u7 Z315 7),Z4038,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1225 84),Z2274,(R u128 Z3308 128)⟩,⟨⟨Z538,Z4110,Z538,Z538⟩,Z1556,(R u121 Z2532 121),Z3591⟩,⟨Z777,Z1773,(R u84 Z2693 84),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3968,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1073 u69 69),(R u121 Z2106 121),Z3052⟩,⟨⟨(R u7 Z341 7),Z4055,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1384,Z2335,Z3351⟩,⟨⟨Z602,Z4127,Z602,Z602⟩,(R u127 Z1595 127),(R Z2591 u122 122),Z3651⟩,⟨(R (R Z833 u25 25) u49 49),Z1853,Z2758,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4004,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1125,(R u59 Z2189 59),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨(R u74 Z467 74),Z4073,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1413,Z2366,Z3425⟩,⟨⟨(R Z676 u30 30),Z4147,(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1653 u92 92),(R Z2641 u123 123),Z3715⟩,⟨(R u84 Z892 84),(R u101 Z1891 101),Z2790,Z3913⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4021,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1172 71),Z2254,(R u127 Z3253 127)⟩,⟨⟨(R u74 Z487 74),Z4092,(R u74 Z487 74),(R u74 Z487 74)⟩,Z1534,(R u127 Z2414 127),Z3524⟩,⟨(R u71 Z745 71),Z1735,Z2674,Z3778⟩,⟨Z928,(R u101 Z1932 101),(R Z2832 u63 63),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1030,Z2034,Z2908⟩,⟨⟨(R u71 Z320 71),Z4042,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1288,(R u37 Z2291 37),Z3319⟩,⟨⟨(R Z567 u10 10),Z4115,(R Z567 u10 10),(R Z567 u10 10)⟩,Z1580,Z2560,Z3613⟩,⟨Z790,Z1814,(R (R Z2722 u49 49) u61 61),Z3861⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3972,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1082,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z367 71),Z4059,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2342,Z3372⟩,⟨⟨(R Z625 u5 5),Z4133,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1606,(R u59 Z2599 59),Z3658⟩,⟨(R u65 Z849 65),Z1866,Z2765,Z3897⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,Z1129,Z2205,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u74 Z473 74),Z4077,(R u74 Z473 74),(R u74 Z473 74)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2372,Z3437⟩,⟨⟨(R u74 Z697 74),Z4151,(R u74 Z697 74),(R u74 Z697 74)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2646 u123 123),Z3752⟩,⟨Z899,(R u101 Z1898 101),Z2797,Z3919⟩⟩,⟨⟨⟨Z264,Z4025,Z264,Z264⟩,Z1184,Z2258,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z493,Z4096,Z493,Z493⟩,Z1538,Z2435,Z3534⟩,⟨Z758,Z1751,Z2679,Z3784⟩,⟨(R u84 Z950 84),(R u101 Z1939 101),(R u127 Z2843 127),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z2055,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z330 71),Z4046,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R (R Z1313 u10 10) u25 25) u30 30) u58 58),(R u101 Z2317 101),Z3325⟩,⟨⟨(R (R Z572 u10 10) u44 44),Z4119,(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,Z1585,(R (R Z2566 u49 49) u58 58),Z3617⟩,⟨Z799,Z1831,(R u101 Z2738 101),Z3866⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3976,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1098 u30 30),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z386,Z4063,Z386,Z386⟩,Z1397,Z2346,Z3382⟩,⟨⟨Z635,Z4137,Z635,Z635⟩,Z1623,Z2623,Z3670⟩,⟨Z864,Z1870,Z2769,Z3903⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4012,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1143 7),(R Z2219 u123 123),(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u74 Z479 74),Z4084,(R u74 Z479 74),(R u74 Z479 74)⟩,(R Z1494 u89 89),Z2379,Z3451⟩,⟨⟨(R u7 Z716 7),Z4156,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1723,Z2650,Z3757⟩,⟨(R u84 Z904 84),Z1905,Z2802,Z3923⟩⟩,⟨⟨⟨Z285,Z4029,Z285,Z285⟩,Z1202,Z2264,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,Z1544,(R (R Z2460 u44 44) u64 64),Z3563⟩,⟨Z765,Z1755,(R u84 Z2683 84),Z3825⟩,⟨(R u84 Z997 84),(R u37 (R u7 Z1974 7) 37),Z2872,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3964,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1056,(R u121 Z2093 121),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,Z1341,Z2329,Z3335⟩,⟨⟨(R u74 Z583 74),Z4123,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1590,Z2579,Z3632⟩,⟨Z810,(R Z1843 u44 44),Z2753,Z3875⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,Z1104,(R u74 Z2158 74),(R u121 Z3149 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4069,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1404,Z2356,Z3388⟩,⟨⟨(R Z647 u69 69),Z4142,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1630 u30 30) u64 64),Z2632,Z3708⟩,⟨Z883,(R u37 Z1880 37),Z2780,Z3907⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4017,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1163 71),Z2250,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u74 Z483 74),Z4088,(R u74 Z483 74),(R u74 Z483 74)⟩,(R Z1499 u89 89),(R Z2407 u63 63),Z3456⟩,⟨⟨(R u7 Z723 7),Z4162,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1729,Z2658,Z3762⟩,⟨Z908,(R u37 Z1912 37),Z2807,Z3927⟩⟩,⟨⟨⟨Z293,Z4034,Z293,Z293⟩,(R u84 Z1215 84),Z2268,(R u128 Z3301 128)⟩,⟨⟨Z526,Z4106,Z526,Z526⟩,Z1550,(R u121 Z2519 121),Z3569⟩,⟨Z772,Z1761,(R u84 Z2688 84),Z3830⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z2000 71) 101),(R Z2881 u64 64),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3951,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1023,Z2029,Z2889⟩,⟨⟨(R u7 Z316 7),Z4039,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1226 84),Z2275,(R u128 Z3309 128)⟩,⟨⟨Z540,Z4111,Z540,Z540⟩,Z1558,Z2537,Z3596⟩,⟨Z778,Z1791,Z2694,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3969,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1075 u69 69),(R u121 Z2109 121),(R u59 Z3061 59)⟩,⟨⟨(R u7 Z344 7),Z4056,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1388 u89 89) u92 92),Z2339,Z3352⟩,⟨⟨Z605,Z4128,Z605,Z605⟩,(R u127 Z1597 127),(R Z2592 u122 122),Z3653⟩,⟨(R u65 Z840 65),Z1854,Z2760,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4005,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1126,Z2200,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨(R u74 Z469 74),Z4074,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1447,Z2367,Z3427⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4148,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2642 u123 123),Z3739⟩,⟨(R u84 Z894 84),(R u101 Z1892 101),Z2791,Z3914⟩⟩,⟨⟨⟨Z189,Z4022,Z189,Z189⟩,(R u71 Z1175 71),Z2255,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R u74 Z488 74),Z4093,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1535,Z2415,Z3525⟩,⟨(R u71 Z748 71),Z1737,Z2675,Z3780⟩,⟨(R u84 Z945 84),(R u101 Z1933 101),Z2833,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3955,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,Z2048,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z321 71),Z4043,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1310 u25 25) u30 30) u58 58),(R (R Z2299 u41 41) u61 61),Z3321⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4116,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,Z1581,(R (R Z2562 u49 49) u58 58),Z3614⟩,⟨Z795,Z1817,(R u101 Z2729 101),Z3862⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3973,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1088,(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u71 Z368 71),Z4060,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1392 u92 92) u123 123),Z2343,Z3373⟩,⟨⟨Z628,Z4134,Z628,Z628⟩,Z1611,(R u59 Z2611 59),Z3663⟩,⟨(R u65 Z853 65),Z1867,Z2766,Z3898⟩⟩,⟨⟨⟨Z156,Z4009,Z156,Z156⟩,(R u7 Z1132 7),Z2211,(R u128 Z3198 128)⟩,⟨⟨(R u74 Z476 74),Z4079,(R u74 Z476 74),(R u74 Z476 74)⟩,Z1475,Z2373,Z3439⟩,⟨⟨Z702,Z4153,Z702,Z702⟩,(R u101 (R u65 Z1703 65) 101),Z2647,Z3753⟩,⟨(R u84 Z901 84),(R u101 Z1899 101),Z2798,Z3920⟩⟩,⟨⟨⟨Z267,Z4026,Z267,Z267⟩,Z1191,Z2259,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z496,Z4097,Z496,Z496⟩,Z1539,(R (R Z2456 u44 44) u64 64),Z3540⟩,⟨Z759,Z1752,(R u84 Z2680 84),Z3806⟩,⟨(R u84 Z952 84),(R u37 (R u7 Z1962 7) 37),(R u127 Z2850 127),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u5 5),Z2056,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u71 Z331 71),Z4047,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1314 u10 10) u30 30) u58 58),(R u101 Z2320 101),Z3328⟩,⟨⟨(R u74 Z574 74),Z4120,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u127 Z1586 127),(R Z2567 u58 58),Z3618⟩,⟨Z801,Z1834,(R u101 Z2742 101),Z3868⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3977,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z1100 u30 30),Z2145,(R u127 (R u121 Z3142 121) 127)⟩,⟨⟨Z387,Z4066,Z387,Z387⟩,Z1398,Z2348,Z3384⟩,⟨⟨Z641,Z4138,Z641,Z641⟩,(R Z1627 u30 30),Z2624,Z3675⟩,⟨Z871,(R u37 Z1873 37),Z2771,Z3904⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4013,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1149 7),(R Z2220 u123 123),(R u128 (R u127 Z3240 127) 128)⟩,⟨⟨(R u74 Z480 74),Z4085,(R u74 Z480 74),(R u74 Z480 74)⟩,(R Z1495 u89 89),Z2382,Z3452⟩,⟨⟨(R u7 Z719 7),Z4158,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1724,Z2652,Z3758⟩,⟨(R u84 Z905 84),(R u37 Z1906 37),Z2803,Z3924⟩⟩,⟨⟨⟨Z286,Z4030,Z286,Z286⟩,(R Z1205 u20 20),Z2265,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,Z1545,(R (R Z2461 u44 44) u64 64),Z3564⟩,⟨Z768,Z1757,Z2685,Z3827⟩,⟨(R u84 Z999 84),(R u101 (R u71 Z1988 71) 101),Z2875,Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3965,Z35,Z35⟩,Z1058,(R u121 Z2096 121),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u7 Z335 7),Z4052,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u59 Z1348 59),Z2330,Z3337⟩,⟨⟨(R u74 Z587 74),Z4124,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1591,(R Z2588 u122 122),Z3633⟩,⟨Z811,(R Z1844 u44 44),Z2754,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4001,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1107,(R u74 Z2161 74),(R u121 Z3150 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4070,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1406,Z2361,Z3390⟩,⟨⟨(R Z651 u69 69),Z4143,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1631 u64 64),Z2633,Z3710⟩,⟨Z884,(R u37 (R Z1888 u5 5) 37),Z2784,Z3908⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4018,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1165 71),Z2251,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u74 Z484 74),Z4089,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1531,(R Z2408 u63 63),Z3458⟩,⟨⟨(R u7 Z725 7),Z4163,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1730,Z2659,Z3763⟩,⟨Z910,(R u37 Z1913 37),Z2810,Z3928⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4035,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1219 84),Z2269,(R u128 Z3302 128)⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,Z1553,(R u121 Z2523 121),Z3570⟩,⟨Z774,Z1762,(R u84 Z2689 84),Z3831⟩,⟨(R u84 Z1019 84),Z2011,(R Z2883 u64 64),Z3947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
