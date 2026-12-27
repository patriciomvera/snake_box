import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2295018 : Store4 := (node (node (node (node (node (lf 155653) (lf 8855301943827497320592) (lf 8302034753247350751392) (lf 3211631)) (node (lf 46731190509587) (lf 175926222913568) (lf 13577312605488510795824) (lf 116561655005256)) (node (lf 6375596059) (lf 62127843418185) (lf 3178761) (lf 6375596059)) (node (lf 127555161366664) (lf 104576584825608357357961242) (lf 3473729) (lf 127555161366664))) (node (node (lf 40133852274697) (lf 12953526441) (lf 132506789159081) (lf 3187075)) (node (lf 5838725143) (lf 5704818693) (lf 8389615723) (lf 5838725143)) (node (lf 53328528793625) (lf 5839167571) (lf 3408153) (lf 53328528793625)) (node (lf 90673421184014633310388236) (lf 68725718556749) (lf 3440973) (lf 90673421184014633310388236))) (node (node (lf 112711552966797) (lf 104466222637210) (lf 68727060930637) (lf 92369177608216)) (node (lf 7969822190145161576596) (lf 114912455598217) (lf 16980476092) (lf 7969822190145161576596)) (node (lf 123705863954585) (lf 990910679573102740) (lf 3375401) (lf 123705863954585)) (node (lf 16040468655) (lf 139103322218653) (lf 3424599) (lf 16040468655))) (node (node (lf 9731940489) (lf 16980091037) (lf 62129856929839) (lf 116559507521576)) (node (lf 1286173) (lf 7315497029) (lf 3219847) (lf 1286173)) (node (lf 2751766533) (lf 123709622509781) (lf 3244337) (lf 2751766533)) (node (lf 62125695639569) (lf 140202833862875) (lf 3539297) (lf 62125695639569)))) (node (node (node (lf 2483101701) (lf 12617973908) (lf 1013430876934635680) (lf 3375473)) (node (lf 46731190509573) (lf 869299194305118384) (lf 132507192107185) (lf 138551887888456)) (node (lf 12819112095) (lf 53331750363153) (lf 3162383) (lf 12819112095)) (node (lf 32438747504683) (lf 122060556427418) (lf 3211591) (lf 32438747504683))) (node (node (lf 92919001391241) (lf 105565532782744) (lf 7315742763) (lf 3416479)) (node (lf 14362591383) (lf 1630279) (lf 8523833435) (lf 14362591383)) (node (lf 53328528777241) (lf 5839151123) (lf 3195163) (lf 53328528777241)) (node (lf 1062952877965025420) (lf 105180088500219139439820828) (lf 3211601) (lf 1062952877965025420))) (node (node (lf 385041) (lf 106115557187741) (lf 7315497005) (lf 109961363914776)) (node (lf 1269787) (lf 7969930299079227113608) (lf 139104060407996) (lf 1269787)) (node (lf 123705863938201) (lf 990910679573102740) (lf 3506473) (lf 123705863938201)) (node (lf 35737416622125) (lf 9298154428528259072156) (lf 3359067) (lf 35737416622125))) (node (node (lf 11879456905) (lf 140200686117039) (lf 8523735147) (lf 109962706092076)) (node (lf 10477894764999764770828) (lf 14027432133) (lf 3285391) (lf 10477894764999764770828)) (node (lf 335911) (lf 123709622509721) (lf 3424567) (lf 335911)) (node (lf 97318524526761) (lf 140202699612375) (lf 3457381) (lf 97318524526761)))) (node (node (node (lf 78582687194285503361908741) (lf 1540244) (lf 23891312676) (lf 3482023)) (node (lf 14295441557) (lf 869298094524989600) (lf 1085498367919390896) (lf 1753174)) (node (lf 14966579355) (lf 12396716465226405969936) (lf 3293455) (lf 14966579355)) (node (lf 1342130966965370923) (lf 53332555816989) (lf 3408201) (lf 1342130966965370923))) (node (node (lf 109962438246537) (lf 1414197357163462682) (lf 7584194667) (lf 3539325)) (node (lf 1261025489527685140) (lf 1753287) (lf 2072701) (lf 1261025489527685140)) (node (lf 53328528744465) (lf 1531274456545771588) (lf 3391773) (lf 53328528744465)) (node (lf 3288719403) (lf 123709890977949) (lf 3375445) (lf 3288719403))) (node (node (lf 1433759) (lf 103916399599773) (lf 132507057627309) (lf 94568469331996)) (node (lf 50031738707987) (lf 181426532859980) (lf 210015244730462) (lf 50031738707987)) (node (lf 106113677861009) (lf 1540282755446358038) (lf 3309867) (lf 106113677861009)) (node (lf 35737416605737) (lf 53332690001951) (lf 3244383) (lf 35737416605737))) (node (node (lf 7674638256168252833928) (lf 864796144299262110) (lf 140203907735727) (lf 105565599039546)) (node (lf 121508719763613) (lf 15906480325) (lf 3416479) (lf 121508719763613)) (node (lf 1333091880732508196) (lf 119311307448473) (lf 3359035) (lf 1333091880732508196)) (node (lf 106114751766697) (lf 1585320401457348640) (lf 3408231) (lf 106114751766697)))) (node (node (node (lf 40133315338245) (lf 20804157462) (lf 24025874502) (lf 3506547)) (node (lf 47830433718291) (lf 5704851525) (lf 1007667) (lf 1966192)) (node (lf 1318945) (lf 123709085524113) (lf 3211543) (lf 1318945)) (node (lf 24741897609229) (lf 53332555767837) (lf 3195211) (lf 24741897609229))) (node (node (lf 24740957888517) (lf 105016045559963) (lf 68726792478765) (lf 3441023)) (node (lf 88520954912905) (lf 1477224663142154308) (lf 1711436586065690716) (lf 88520954912905)) (node (lf 88521357631641) (lf 1531274456545656852) (lf 3490079) (lf 88521357631641)) (node (lf 7449468971) (lf 139103322218709) (lf 3490133) (lf 7449468971))) (node (node (lf 3288473609) (lf 139101174472877) (lf 138554371571884) (lf 1277980)) (node (lf 120409073885339) (lf 5436448837) (lf 17114710206) (lf 120409073885339)) (node (lf 7084274890716363292816) (lf 999917878962077846) (lf 3457325) (lf 7084274890716363292816)) (node (lf 62126769446957) (lf 12913153249393756520478) (lf 3375457) (lf 62126769446957))) (node (node (lf 1812127763) (lf 21475369008) (lf 62129856946257) (lf 123158187999296)) (node (lf 1302559) (lf 15906480269) (lf 3514795) (lf 1302559)) (node (lf 1333091880732491784) (lf 1794139) (lf 3350935) (lf 1333091880732491784)) (node (lf 132504104607917) (lf 123710025179297) (lf 3539303) (lf 132504104607917))))) (node (node (node (node (lf 17314234372) (lf 483379) (lf 1013431976714764448) (lf 3285391)) (node (lf 15944596496389) (lf 106115691389089) (lf 1657386792527724592) (lf 123158724870216)) (node (lf 6375596055) (lf 62128917192781) (lf 3227913) (lf 6375596055)) (node (lf 127555698237576) (lf 14967087323) (lf 3506497) (lf 127555698237576))) (node (node (lf 40134926082057) (lf 12953526425) (lf 16108036296) (lf 3219847)) (node (lf 10256777031044749778962) (lf 117111747322053) (lf 8389615707) (lf 10256777031044749778962)) (node (lf 53330676293663) (lf 6107603027) (lf 3424537) (lf 53330676293663)) (node (lf 11068532859376786243596) (lf 51132995575837) (lf 3457357) (lf 11068532859376786243596))) (node (node (lf 112160656195725) (lf 12617998490) (lf 68727060930605) (lf 94568200896536)) (node (lf 7969822186296669536392) (lf 128106595131529) (lf 16980345020) (lf 7969822186296669536392)) (node (lf 123708011454623) (lf 120960776315028) (lf 3408169) (lf 123708011454623)) (node (lf 16040583343) (lf 139103053717709) (lf 3473751) (lf 16040583343))) (node (node (lf 10805715085) (lf 106115691405487) (lf 8523751535) (lf 123156577386536)) (node (lf 51129237069845) (lf 7315628109) (lf 3227907) (lf 51129237069845)) (node (lf 3020201989) (lf 119311441764553) (lf 3309873) (lf 3020201989)) (node (lf 62126769446929) (lf 140202833862871) (lf 3375461) (lf 62126769446929)))) (node (node (node (lf 4630585349) (lf 1540280) (lf 7315431461) (lf 3408241)) (node (lf 10182728842672787832836) (lf 869299194305118368) (lf 1085498367919587536) (lf 123159530176596)) (node (lf 14966595743) (lf 62127843385361) (lf 3211535) (lf 14966595743)) (node (lf 58827831877675) (lf 1810525) (lf 3227975) (lf 58827831877675))) (node (node (lf 110512261177481) (lf 1531963) (lf 7449960491) (lf 3441021)) (node (lf 1253401) (lf 5839069255) (lf 8523833403) (lf 1253401)) (node (lf 35736342732817) (lf 12470404365078758055954) (lf 3244315) (lf 35736342732817)) (node (lf 129754989961356) (lf 105181121531399715726917660) (lf 3244369) (lf 129754989961356))) (node (node (lf 148437157003280) (lf 12685107373) (lf 68726792233005) (lf 131951596797976)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 2089087) (lf 32437673631771)) (node (lf 106113677893777) (lf 1761367) (lf 3522857) (lf 106113677893777)) (node (lf 35737416622121) (lf 1826911) (lf 3195229) (lf 35737416622121))) (node (node (lf 14026940553) (lf 140200686117023) (lf 69826438324271) (lf 116559775957036)) (node (lf 10478164982626875818004) (lf 14832771277) (lf 3293443) (lf 10478164982626875818004)) (node (lf 385063) (lf 119311441666201) (lf 3473719) (lf 385063)) (node (lf 106114751783085) (lf 1008928926708973726) (lf 3506533) (lf 106114751783085)))) (node (node (node (lf 1122313) (lf 3422871575) (lf 195720318058532) (lf 3359091)) (node (lf 14295474325) (lf 1613893) (lf 1085498367650955440) (lf 131956428636256)) (node (lf 12819095703) (lf 123709085556937) (lf 3326223) (lf 12819095703)) (node (lf 1417261) (lf 68725718605909) (lf 3424585) (lf 1417261))) (node (node (lf 109962438312073) (lf 1414197357163397146) (lf 68727060930667) (lf 3359103)) (node (lf 1261021641035644936) (lf 1646665) (lf 1711436586065690716) (lf 1261021641035644936)) (node (lf 53330676293657) (lf 1531274456545771540) (lf 3440925) (lf 53330676293657)) (node (lf 3288719399) (lf 139103053766869) (lf 3391829) (lf 3288719399))) (node (node (lf 11678236816) (lf 12953559213) (lf 139104127393965) (lf 102265050841116)) (node (lf 10404368998033204142098) (lf 1794253) (lf 210015244632158) (lf 10404368998033204142098)) (node (lf 123705863905425) (lf 1540278906820018198) (lf 3326251) (lf 123705863905425)) (node (lf 26941055115281) (lf 69825498701855) (lf 3277151) (lf 26941055115281))) (node (node (lf 1543675923) (lf 1144019321196232862) (lf 16108085422) (lf 1523770)) (node (lf 8117414157133615939732) (lf 13758931085) (lf 3449251) (lf 8117414157133615939732)) (node (lf 10920688686960707141640) (lf 123709622395033) (lf 3391803) (lf 10920688686960707141640)) (node (lf 97318390276241) (lf 1585320401323032608) (lf 3424615) (lf 97318390276241)))) (node (node (node (lf 22541666164741) (lf 170427658059798) (lf 24025874470) (lf 3539315)) (node (lf 2080579607) (lf 4899512325) (lf 679987) (lf 138554572243056)) (node (lf 18144022470681) (lf 132505178546321) (lf 3227927) (lf 18144022470681)) (node (lf 59926403964965) (lf 68725987057741) (lf 3244363) (lf 59926403964965))) (node (node (lf 42334217805837) (lf 104466222637210) (lf 8389533805) (lf 3473791)) (node (lf 119309428007061) (lf 1477220814650114056) (lf 208915598770268) (lf 119309428007061)) (node (lf 106113677910173) (lf 121510599237781) (lf 3522847) (lf 106113677910173)) (node (lf 7449468967) (lf 123709890928797) (lf 3539285) (lf 7449468967))) (node (node (lf 5435957257) (lf 139101174472861) (lf 1957999) (lf 94569274638376)) (node (lf 102265185861787) (lf 6241787981) (lf 17114579134) (lf 102265185861787)) (node (lf 8264866511433774596240) (lf 122060287959190) (lf 3522861) (lf 8264866511433774596240)) (node (lf 62125695672337) (lf 12913288357932669026334) (lf 3408225) (lf 62125695672337))) (node (node (lf 1220629) (lf 21475368992) (lf 1657386792662171728) (lf 131954281152576)) (node (lf 2214846487) (lf 8707854109071898083468) (lf 3522821) (lf 2214846487)) (node (lf 101716705222793) (lf 6376104027) (lf 3375425) (lf 101716705222793)) (node (lf 106114751733905) (lf 123710025113761) (lf 3359083) (lf 106114751733905))))) (node (node (node (node (lf 872488965) (lf 417811) (lf 1013431976714698912) (lf 3309935)) (node (lf 46731190542357) (lf 106115557171361) (lf 132507192107241) (lf 131954818023496)) (node (lf 10551960966121102983190) (lf 53331750395921) (lf 3326217) (lf 10551960966121102983190)) (node (lf 1044936280432255112) (lf 14832853147) (lf 3522881) (lf 1044936280432255112))) (node (node (lf 9740205143287027277828) (lf 12416524441) (lf 15638003880) (lf 3375485)) (node (lf 118208171548823) (lf 13691846853) (lf 8389615675) (lf 118208171548823)) (node (lf 18143888220177) (lf 5704933395) (lf 3490073) (lf 18143888220177)) (node (lf 103365905588364) (lf 68725718556701) (lf 3490125) (lf 103365905588364))) (node (node (lf 112161729937549) (lf 12953559227) (lf 8389501005) (lf 102264782405656)) (node (lf 7969822190145161576584) (lf 119311039013001) (lf 139104060407996) (lf 7969822190145161576584)) (node (lf 88521223381137) (lf 118761551593620) (lf 3424553) (lf 88521223381137)) (node (lf 1450033) (lf 139103053717661) (lf 3490135) (lf 1450033))) (node (node (lf 11879456909) (lf 106115691405471) (lf 7584210991) (lf 1376296)) (node (lf 51129505521685) (lf 7315496973) (lf 3252619) (lf 51129505521685)) (node (lf 1315075283132653572) (lf 119311441764505) (lf 3359031) (lf 1315075283132653572)) (node (lf 91882494582086001678942224) (lf 123710025162911) (lf 3391845) (lf 91882494582086001678942224)))) (node (node (node (lf 4630683653) (lf 12617973908) (lf 23891640388) (lf 3441009)) (node (lf 10537345173) (lf 869299194305052832) (lf 1085498367919587504) (lf 131955623329876)) (node (lf 10671579287) (lf 62128917192721) (lf 3244303) (lf 10671579287)) (node (lf 1342104577880981547) (lf 53332555817045) (lf 3260743) (lf 1342104577880981547))) (node (node (lf 110512261243017) (lf 67623924883483) (lf 13355992209000642732074) (lf 3473789)) (node (lf 18143619768341) (lf 179226167279687) (lf 8255266875) (lf 18143619768341)) (node (lf 53330676293661) (lf 1744981) (lf 3277083) (lf 53330676293661)) (node (lf 1062952877965025420) (lf 123709890978005) (lf 3342673) (lf 1062952877965025420))) (node (node (lf 1302673) (lf 12685107357) (lf 139104396091597) (lf 1245208)) (node (lf 32437539397651) (lf 8560262142083443753096) (lf 1720444884832075870) (lf 32437539397651)) (node (lf 123705863938193) (lf 52232641372183) (lf 3195179) (lf 123705863938193)) (node (lf 62125695688745) (lf 69825498701915) (lf 3277149) (lf 62125695688745))) (node (node (lf 11879587985) (lf 140200551866543) (lf 8523735087) (lf 123156845821996)) (node (lf 10478164980977407000588) (lf 15906513101) (lf 3326211) (lf 10478164980977407000588)) (node (lf 1384489) (lf 123709622493385) (lf 3506487) (lf 1384489)) (node (lf 106114751783081) (lf 1144036915530088606) (lf 3539301) (lf 106114751783081)))) (node (node (node (lf 13745036271621) (lf 170427658059798) (lf 195720318058532) (lf 3391859)) (node (lf 1237015) (lf 46734412161093) (lf 1085497268139327664) (lf 1835104)) (node (lf 14966579351) (lf 132506252353741) (lf 3457297) (lf 14966579351)) (node (lf 26941055131685) (lf 53332555767885) (lf 3457353) (lf 26941055131685))) (node (node (lf 1155085) (lf 11585104749883086422042) (lf 8389501035) (lf 3383707)) (node (lf 1261025489527685128) (lf 44535120453641) (lf 208915598884972) (lf 1261025489527685128)) (node (lf 53330676293649) (lf 1531270608053633044) (lf 3473693) (lf 53330676293649)) (node (lf 7449485359) (lf 139103053766813) (lf 3424597) (lf 7449485359))) (node (node (lf 1187857) (lf 12953559197) (lf 138554573168844) (lf 105563585773596)) (node (lf 10404369013426501148690) (lf 1786060) (lf 1720444884832075870) (lf 10404369013426501148690)) (node (lf 123708011454617) (lf 1540282755446259734) (lf 3391789) (lf 123708011454617)) (node (lf 62125695672361) (lf 69825364451415) (lf 3318163) (lf 62125695672361))) (node (node (lf 1812111379) (lf 1581121) (lf 17047609518) (lf 109964048269376)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 3482023) (lf 8117414157133615939724)) (node (lf 1333088032240467976) (lf 977398781112287384) (lf 3440955) (lf 1333088032240467976)) (node (lf 132503030833321) (lf 123710025212121) (lf 3457383) (lf 132503030833321)))) (node (node (node (lf 40133852209157) (lf 20804059158) (lf 24025546790) (lf 3252619)) (node (lf 5838675991) (lf 5704884293) (lf 203417839091762) (lf 2064508)) (node (lf 35736342749213) (lf 132506252353681) (lf 3277079) (lf 35736342749213)) (node (lf 59926672416805) (lf 53332555702301) (lf 3260747) (lf 59926672416805))) (node (node (lf 9887797121270329483268) (lf 12752224443) (lf 7584194637) (lf 3506559)) (node (lf 119309428072601) (lf 1477224663142137864) (lf 139104127525053) (lf 119309428072601)) (node (lf 123705863954589) (lf 121510330671253) (lf 3178785) (lf 123705863954589)) (node (lf 11142328842871013457958) (lf 139103322218701) (lf 3359063) (lf 11142328842871013457958))) (node (node (lf 5436219409) (lf 12684992669) (lf 7584211051) (lf 105564391079976)) (node (lf 119857371906203) (lf 5436448781) (lf 140203706269886) (lf 119857371906203)) (node (lf 24741763391493) (lf 118761685827734) (lf 3359023) (lf 24741763391493)) (node (lf 35737416572945) (lf 12913288357382577635358) (lf 3490145) (lf 35737416572945))) (node (node (lf 15944596496403) (lf 175926222913568) (lf 1657386792662171696) (lf 1572928)) (node (lf 6375612447) (lf 1712209) (lf 3547567) (lf 6375612447)) (node (lf 101166882300040) (lf 6241869851) (lf 3408193) (lf 101166882300040)) (node (lf 132504104607913) (lf 123709890961617) (lf 3506539) (lf 132504104607913))))) (node (node (node (node (lf 1409359877) (lf 3959840787) (lf 1013431976446263456) (lf 3342703)) (node (lf 46730922074117) (lf 106115557105825) (lf 132507192107217) (lf 1638472)) (node (lf 10805829787) (lf 62128917192777) (lf 3244301) (lf 10805829787)) (node (lf 1044936280432255112) (lf 14967070875) (lf 3547567) (lf 1044936280432255112))) (node (node (lf 9740205152083120300036) (lf 106115288604825) (lf 7449976939) (lf 3391869)) (node (lf 10604445847) (lf 14228750533) (lf 8523833451) (lf 10604445847)) (node (lf 35736342732825) (lf 6107619411) (lf 3522841) (lf 35736342732825)) (node (lf 129754989985965) (lf 68725718491165) (lf 3178833) (lf 129754989985965))) (node (node (lf 253969) (lf 106115557187757) (lf 8389500973) (lf 105563317338136)) (node (lf 7969822190145161560200) (lf 8560262142083443769540) (lf 139104060407996) (lf 7969822190145161560200)) (node (lf 106113677893785) (lf 120960574849172) (lf 3457321) (lf 106113677893785)) (node (lf 26941189365801) (lf 139103053652125) (lf 3539287) (lf 26941189365801))) (node (node (lf 10805715081) (lf 140200686117051) (lf 69826572574767) (lf 105564659515436)) (node (lf 51129237020685) (lf 100344827939109294114897932) (lf 3260675) (lf 51129237020685)) (node (lf 3154452519) (lf 123709622509769) (lf 3408183) (lf 3154452519)) (node (lf 91882494649641645491191824) (lf 140202833862815) (lf 3424613) (lf 91882494649641645491191824)))) (node (node (node (lf 4630814725) (lf 1507476) (lf 23891640356) (lf 3457393)) (node (lf 117108525703317) (lf 869299194036617376) (lf 8892402629997261095088) (lf 1736788)) (node (lf 12819095707) (lf 12396644407632368042000) (lf 3260687) (lf 12819095707)) (node (lf 1342130966160048171) (lf 68725987057755) (lf 3342663) (lf 1342130966160048171))) (node (node (lf 109961364504713) (lf 1414197357163462698) (lf 1941613) (lf 3506557)) (node (lf 10330320810210796666888) (lf 1638599) (lf 8255135803) (lf 10330320810210796666888)) (node (lf 35736342700049) (lf 46734814781461) (lf 3326235) (lf 35736342700049)) (node (lf 1433647) (lf 139103322218715) (lf 3277139) (lf 1433647))) (node (node (lf 1433745) (lf 16980091067) (lf 139104396091565) (lf 138548666662936)) (node (lf 50031738724379) (lf 876635) (lf 210015244730478) (lf 50031738724379)) (node (lf 123708011454621) (lf 1540282755446358086) (lf 3244331) (lf 123708011454621)) (node (lf 62126769446959) (lf 69825498701911) (lf 3211615) (lf 62126769446959))) (node (node (lf 14027071633) (lf 140200551866527) (lf 13503584177088541573166) (lf 1409068)) (node (lf 10478164982626875768844) (lf 14832738501) (lf 3350935) (lf 10478164982626875768844)) (node (lf 26940786647049) (lf 123709622493337) (lf 3522871) (lf 26940786647049)) (node (lf 132504104607919) (lf 1843297) (lf 3359079) (lf 132504104607919)))) (node (node (node (lf 22541129293829) (lf 20804157478) (lf 7449665575) (lf 3424627)) (node (lf 1677910035) (lf 5167980613) (lf 1007699) (lf 138553498501216)) (node (lf 14966841503) (lf 132506252353737) (lf 3195157) (lf 14966841503)) (node (lf 59926672416811) (lf 68725987057749) (lf 3539273) (lf 59926672416811))) (node (node (lf 24740957921293) (lf 11585104749883086422042) (lf 7315742765) (lf 3408255)) (node (lf 1261025489527668744) (lf 44535120437257) (lf 208915598884956) (lf 1261025489527668744)) (node (lf 87046200935750735069642768) (lf 12544200348022960848916) (lf 3522845) (lf 87046200935750735069642768)) (node (lf 3154468903) (lf 123709890928845) (lf 3473749) (lf 3154468903))) (node (node (lf 2214731785) (lf 16980123837) (lf 131957301805228) (lf 123155772080156)) (node (lf 102815008792731) (lf 1679437) (lf 17114710238) (lf 102815008792731)) (node (lf 123708011454609) (lf 122060287959238) (lf 3440941) (lf 123708011454609)) (node (lf 35737416605713) (lf 69825364418591) (lf 3342687) (lf 35737416605713))) (node (node (lf 5570207763) (lf 175926222913568) (lf 1974385) (lf 116561118134336)) (node (lf 8117414157133615890572) (lf 14832738445) (lf 3490053) (lf 8117414157133615890572)) (node (lf 1333091880732508168) (lf 1008925627905540248) (lf 3522875) (lf 1333091880732508168)) (node (lf 106114751766673) (lf 123710025212065) (lf 3506535) (lf 106114751766673)))) (node (node (node (lf 22541666230281) (lf 170427658059798) (lf 196819963920422) (lf 3449251)) (node (lf 5838659603) (lf 46734412128261) (lf 8523849851) (lf 2080894)) (node (lf 35736342749209) (lf 1080978823225868432) (lf 3375385) (lf 35736342749209)) (node (lf 11068262641749675245580) (lf 68725987057693) (lf 3342667) (lf 11068262641749675245580))) (node (node (lf 95118293082253) (lf 104466222637210) (lf 7584194605) (lf 3539327)) (node (lf 6789122479188201341064) (lf 128107668906183) (lf 16980476124) (lf 6789122479188201341064)) (node (lf 106113677910169) (lf 120960776315076) (lf 3309861) (lf 106113677910169)) (node (lf 12819243183) (lf 123709890863261) (lf 3408215) (lf 12819243183))) (node (node (lf 82209907429036952849055752) (lf 16980091053) (lf 69826572574827) (lf 109962437656616)) (node (lf 119859250970779) (lf 6241755205) (lf 3195139) (lf 119859250970779)) (node (lf 3020234789) (lf 122060220711062) (lf 3178801) (lf 3020234789)) (node (lf 62126769446953) (lf 123710025195735) (lf 3514795) (lf 62126769446953))) (node (node (lf 46730922074131) (lf 175926222913568) (lf 13577312605488510795824) (lf 138551351017536)) (node (lf 2080595991) (lf 53331750395977) (lf 3383707) (lf 2080595991)) (node (lf 127555698294953) (lf 6376087579) (lf 3440961) (lf 127555698294953)) (node (lf 132504104607889) (lf 1013431976714764496) (lf 3539307) (lf 132504104607889))))))
set_option maxRecDepth 524288 in
private def p2295018 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x191e22384b48c8b0e94321c4a5096d13ce330871a89c3125c25b400180b2006400a80090016001400980010c8e192411084e1084213cc1d1864289e71ca432544e1844213cc110820b04ae09143278645094a061c0fe864b0886068c27084b48cb7184431644f38cb6190a000c0130016001c02a8057012a000433480190cea016c341867709e619e41b980c50282014c0f4817c8cd31cbc0004667834a069c17c804284cb0994029465f8bd218442db465b83e2061a2acc5df0c5d14de0df810900a514d627e853689c318b430885588003016400c8009001600140008675050f19a402485350d11012612b85648003025402b8019000e002c00280130002012433341ed83da014a024c22709c219b4024866a8003000404a805900ae0024003800b000a004c14346418c1613fe31485e4850f0a1c210856509fe1ca433d4565844a082a27fc2570a6a1ca434d4287844a1c9c14384ff0ced14d6223872089ff08940c381fd0e521a32143c225030e082c14387210822111c2f1867f09fe093c2b286710a67080c10b4287844a01240fe8287018a0dcc39486928a0f111c1d2853503450126299839900910686278819f8bb60fca000c05900ae002400580010342141c0cf44f38a660e6432d419f802e005432080190cbe025402c80570012001c0028013033e13ca330c3210669197622784c0833f1c9439387230cc20e640cf853581de1564308853483431b540d0455787c60d6a0d0c013000a002c00480150032015c02c80010342155a294c6230a51155e32e86430e5a191a0d0c1a104ee067c2be85558c5215520d0c5570c92191c34284210342192a342c2210305155e34185570cea068434245578d06060c2108699034310fc20885570341196e1f986fd0b650006000871f0cb61b56004800b0da9196e00b80150c8213ce279865a8e3f000400a805900ae0024005871f0e62141c3234731802a190c397c0130e5b07c4110817c8a0f141c208466b8cd619a233bc7270ced19ae393866a8e3f0004004800b0026197436ac41100b2015c283c5070bc91976341866f02fa07c433e454d87160cfa299c399067113ce32e87250747094c105437d84be082a116c6d50a6101262da84f30a6603ba023c7270d1d000604a8047002a005c10980010092028c1d1805900ae0064004800700160014009854d04ee15ec2be84ff09e2184c298855501de068c1be842905a21674274852d01aa08b439486d90c9a1a1c38b871f044a060c21086988e570c5c165471f8e3e198238bc3710d1d1a0e113867c8a9b025400a801700b20064004800b000a004c2a687290d061c9438b865f0cea1a1634281fd02f91ca621f87208a9b005c04a8047002a084c000804901460e8c00980050016001c004801900ae01642a6837d06421c8421482d10b3a13a429680d5045a127430984ff0b620cd22abc5570bcf187c2f347238cc61cac1b980c48a9b03bc299853509e613d42da855903461534223843f0d061c9438b86750d12095c10547178e4a1c9c33086770d021a322a6c321066d0e8e02c8057002e006400a8009000e0014009854d09e215f413b83a28a9b14c42aa80ef05c6068a1d1c2d70892068c2ac84f50a6a03bc1c5839d07460e9c2a6864f0c8e1a2e12b84c28d07192432386410c960884340c4210e511536392854d0d061a04152836f069302441a4454d8e4e1a2c33b84e186e60554062419189e616d419c404980921464270854d03221c5c02c80570012001c002872301de14d427a85590892068a395c65d02aa198a394c1fd03091c9e048837101851c9611182250cb91c8e02c80090016001417187218346155c209c4f30bce104a38fc71d0122030a38ec2250cc91c6e1b586908e330f8c26b42cf83fa124a0c8c2cf019e064238bc5990a52011c00080d503160b42376c6ed04f11c5637a85d88e27044406e471185de0a92387c5650c6a147a386c46508ba1c2e02582d10a161c2631185988e0f09ec35f82188e0b0eec1a1470387720d0a380c6d1050117762ef85dc8dff0fc431386fd8c52176a37dc6cf0c15182637a86088ddb133c319c6ed0c6517ce30f85f28adf13f42b746f9873204b41f846f7819208c237ac6350c651bce2f9861f0c711bc62f7841a814f043405346ef8c7215a630f85688b8318e430f85c08ddb18d42bd46eb8c521482374c49d096e184c373c6350c491b961d284b68dc7184c24e46e184060862280c04b004e142431085008dbf024c10846dd849a084236dc38b0965144e02584ef0a25065e11784b5032e09e236cc321093916e6099827a89f313e42dc46d78da209ea36ac6290af91b4e099827b096e1b462be86cf8c52189a366c31d08091b2e11082888d93057c0b4840f08361b1e2f186c58c6a17ba361c1d10d8305a413b82170d7f15ec35ec6350ac91aee30f857e8d7303bc0758039019a032c35bc0030096137c311850a8a0f13c42be8276807b03bc075803d019a141c272c00309c7139427146b58c2217a22c2c4fd0b091ace31485b28d63013402782708d5f01ec10846ad80060b44271861d0b351aae112820e8d53095c260455f894a12d2276c00309de13b20a6c04b03ca1424310855e827b053409e80528d4f11c426c46a582d2106a351c16b08ca106a050c0a107a20d4424d82188d4319bc34c81d904f1) (q (ReplayFast.packedGroup 6 0x1012092c01f024a02da37bc4ff0ded1f260e2828c8b9b04b413d4207840e0c9429d446185be1732004c171001205da1c6c4df09ca142c230859a85b70e341f842d985b60b6419c47c78e7e160c13d47c5850e0b7e19982df0669173627485cd07551ef63de83d88f87047c13d47c1839609e23dfc1dd025e09fa3dec32306f60cca1c0c323071a0f341c047bb8956040c26847b981fa13423dbc4ab0f6b0f4c26847b38956119c26747af8f521ebc20847b1864a138a3d7c29d050d1eb613d87ab8af61bd431a47a98862103a3d3c323071a0cca3d2c45f086211f2304c60908f91e8e27f85908f4317b420846f7885e17ea320c64108f91b0e25580568c6b12ac2a8462985fa1012311c30905fe188a2a8c463099d14b614c8410846f012c28785510a5a063c06982368c470f341e9870a8c43007c09880b68c3f02dc058801f0ec9187600d81748c37116c364461983a600dc0d14617864a0cca30ac16708ce085c37784ce8c2310fc20a460f85520d62079c6f701e5180e0e882788bff059c3b245fd83121ada2fdc15f081d17d60af87728bbf076424145d58406059c10b45cb8a26175a2e4c3e1071108ee17a82f1068d07ae12381eb03ee030c11d80528b8b0e14121457984061b0a297c5790a5d14162bc85048097175402540038baa000a273c60309cd146e30e851a8b1718742c542878c460a1a26fc62309bd161e31185ca8a2f188c28b44fb8c4213ea082c587020900462c380108a97161c2a5455b8b0e156a2aec61f0ab9164e30f85928a7718a429d45738c5215ca286c5df0a1914262ef850889d7177c27545af8bbe1712288c6110a21017e308805e8b4b184430745a38c2217d22cac6110b2914e631a8538870318d41c041bd8c6a06f224ec6190939168630d849c8abb185c24e453b8c2a1272216c5fd085914e62fd842c8a2b17fc21643818b920e02195c5af06550b9e2d082e68a23168c173450d8b4a0b9a0dec55d0379041629d81048a1314e4082405f8a2a017a025c511009513ee284804a89ef1434025401189f60042275c4f70021000e275800289cf139c0014709864202741a8450f8a1e012a371c397096d15de1ec82d185a21c242e744df89be000a2b8c5870aed115616984548aa718d42b8453780da14da295c3e3062e0d9c1ff44e38c6a1b8a17bc0d30006138c29540e9831e0b44074855283530bd417b81a88ebf1d7c25b45ef8c6a17bc20c479f805a031a175c2eb05ea12423cec3d707aa1c2a197c32f066114f602585090c4214f23cdc49f096d143e301850e8f330e1411f46f18c6a1bc21e4c0e107911e5e11382908f2b125c259432f865e10423c9c32106651e4624a878f85ea0b523c6c45b099d1e2e089805283db07ec0f64789896e1e1e24b83308f0b0c841a94783860e120a3c0c44709711dfe04a835a8efb0254313c3cb06b5140e24f84d08343025c05940b98c3a140a033c1a10c4d00be03380b9005d1dee2c2827a8ef312943bbc39f096d167e2cf82d08eeb092c10847738e621dc636c840e8edf0ecc1c4476d86420a6419a865f08191dae1cb83328ed3080c13b86bf8d7e1d5a3b3c49706651d9604d80970d6d1d8e14c840c8ec312e43afc59906651d762f3840c8eb712d43acc6fb09051d5e04e82188477035c11d475583ee07ac02947538ab2103232dc12907e517a625985598cb617a2292c5590a49149e21d84b48a47187c29144fd89fa149a285c50b00951d4615584188e9f024c10645478afe15a439d44f589ea151a2f2c04b0b4e188428444f189e217922a2c61f0a891d3618383f28b37166c16846eb824e09ea2d9c6eb0b651b6627f85428c270c8419a86d90b6218d43094415853210523a5c3990e8d1d2614c86608e8f0a6419c474582521d0e01180b68b3b1734274c2d109d216723a0c16908391cfe2ef85248e7b02c413b86bb8d76148a39dc169042d1ce60ec84430e691cde25286858d0a12d239ac4a5096a1cce36882788bcb1794207473182d205c2376c4990dd91cbe0b481748e531c0425a45bd8c6a16f2393c24504151c961ef83fe8dcf1b9c2b847238d7a1892390c1ff03de014a38fc44d05a91bf610c8217013e05ac35b46d583c61a6e18684828d27127c25a40db821e036a346c4630d4919ee255822e8ceb126426845b5894a1c0425b45998c56141e30f85b4802f126425b4001802e000433244ef86460e4c19b42878b320b4200ac2030461000600080150c990996049867a84c7092c11f41e984da09bc029410787c6136a074c4ef0b3d030e131826480af0f3c2684047820e090a003c1e900a50006000809500b6016402b80190012001c00580050026011c07080c2809302341064047812a03a402386750e5a0a1a023c659044a011c33e872d009219bc283869c81d303a432c422d84da08f2074c22d01d1000600b80010cc91a2622384ba89e709842614001802a1934009800b000e006402b805b012a0004061419f85de0a9a061c2250cb2023405f80c302921a1c38b86950aca13cc13085b30d3a13c41cb819e8d0b1344341c6f50c4919fe134826b00a519ee1e283428cef097c1084001802e000433245318c5214c2264c25f089e1322335c42f091d19a61ff840902160562325c1f5030d0bbe17882ef097d08b611682808b1b1474301858c80031b540004649893e) (ReplayFast.packedGroup 6 0x19bc00386588c8b10ec322486590ca19ba3d1c3e909ad029614c87a28053030406380a50052014a0a2c14500a523261db82d4918f0e2c1cf8343011e19621a0c07b06810f1e1da83c705a9231615182d49187041c34843b38986185c1d982d4916f1a441f188b691830abc1ab47d383b21f4a45fc1cf04f10ea622283a887870ecc1e182d4902f205c19f48bd8d1e19641e2869c90570f3c41548bb8016140229fc091018e00b43884165887621443494003800614fc0b240b9817200922ccc3310b3212ca45cc261009122de1b083568dbb024c36e48b582d20872459c15f02e122b60eb870a915706542074641824e1da2246c2790da21a4a10ac205042907ae110820a81b309e4368864880831234207400784a2010400381eb0349001e06c8251008219040d28537115a001c0d580d7115522c6114820a915f023407b48ad84a21dd4105808d0451036606c82d4842b025c10a48ab85ea03d2454c77d09a107ce04e83d8800f06940f98006914f1a6421d869c88030eec2004057893e015a020c0d90081209e22982d48083010416a464184a208f230bc8270981036612880d90485124e03f8616891b118c320407189260bb42464033806601c2446c39706711816025860490f7111c3a9478b8d661b3c43d41bf85220a2c0df80690f150e3e24f85630d2612dc222838f0e1514f6046888c826f14f409b470f8e1e0862452c6750e75219622882d48b6702142d9482d872e127c25b86250dea015a3f5c3cf10590e8e11083a28fb3128c3f54381895e0e022e4c3ad0b910b361b982cc89db0c8c19284ed0b1e167c15687d88037007c00d886491471d5c2d0c56f0b4116ce1d285b29143152c0b84819813a206244fc24f0985227602680290152031215fc35f057e0d6a2cac5950661226e36784ba8a73062c29c4899854a0d1a184c309026a0fca44bc29705361ab23a9c2990ea512762d7849c907b0c841d280850ec11066155809d107a10623a9c753097122561d8838880cf0e7c09680668f131acc36787888e231c441a243538bee0d4a449c43b0c8a222a448c4430d25223e23684ce904704b41cc8822911b09341064413882618aa153c2f1054d222e21d840e8f6b1ed4285482390460fc2378c43b093e1bc4259488984ba0822378c4630de21892443c7f10d25221601681869107179c2074793874a1e4a37fc39f0dfd1dde24f877691030d841dc880c90ff05a42e1487d8422083c129822890f71d9c259487984ba1b7a2b1c4a10ac521de1c883cd07e121d60da81b3083521ce27f87f48f2b1b3c3598795066121c608c80b680cf019c25d46838d06133a437c4a1087212d2270c6cf0d660e5c270876a90db049c35d484b8a0618cc2dc46b782ce1ada2e1c09d0556170c1a9849b0436203c20e45c39096170a435c43b081921a60998867872e0fc2432c8010a15218e24d83528e2b134438a83f090c310d4356485f899e1bbc10e485d8c6e13fc206485b80fe021c26f485987261c2a42bc43b0ec51c16049870490ab1544231860890a70e3c25d48518d0615423d1c40d0f460ae2427c43b109b0a641cb875309751b8e2be86cf0dc5110622084ba8ddb206c23181df0dd9212e2d1841c8eb31d6425d4849888612ea219c433094212d2423c46708be1c2a37fc6ff096d1aee13d86bb016916562ca82bc9047208c2ed454d852615322acc5590ec51d462318750908b1b5c34948438122083a420c2c9107f0a4c206483d8bee0d5241dc07b068920e62318418905715b42b485af0c7220aa41bc091068520d60f182809067073c13f4831812a0d621a8c09d0eae126c1a8444f889e20be12f84c08383125424581c108e920b62dc857b0b7a1bd4415c351092e015a414c43f08f9209e17a84c2904b13fc3b148238d660cca410c7930716130a40fc1fb052102ce10d870f01652076206865f066116ce09383330b6602c240dc1df0a8e09e240cc12901611ffe15587fe8bef16bc2fb47118e220d0a40bc2ef054920562ae862a8e53076422187288fdf1d5c3f787089027007435b48118496082a166c3170599203e2d1856a901b0a9419f480b876e0c5420448098036020c05b48078932133a402c32706521ab2401c15f03aa10fc3b94801840a137a3ffc169083a17e42fb856f0b5e1cec24d834e8e031c0425d465384aa194a3fec6b50c5a12ea37dc7f5088e191635a862d096911ee25a86fb08f5064604283a5032219123fdc02302d21cbc10d817702ba1fe60e987648fef07e412982908feb111c2fd47f3846201e43f8c22f046210a4069852f8a5e167a3a1c085024e1d0a3f5c32307261fac25b47ef8b5e15b2386c191096516562ca85b6861b120c23e830d06061c32369c3970da51fb6101873b0dde18d21c0c0cf070106460c8862a8fd718ac283833081f703ec08183f08fb70f8c3ed47e983a21f4a3f3c4ff0fcb0a840b084108fc7080c39d4563886a12d20f3c56303cd19b6191833088d711ac26746578cae0974336459d8242026c05a43a98b3a0ea23f0c25504a619423efc0ff04611f761d0844109651f6e1b384028fb3117420c45ff842e17fc10c47d7855a10723eac42b031d1f4e09982808863026c370440b887a10c4205859f09da0c9403f83348bcb11f424181bb0bca0c3a3e8c1df04f11f3e2f6840e8f9b074c0bc47cb862a))) (q (q (ReplayFast.packedGroup 6 0x2362004c57b0afe1af436288a50a8a22d43a0834d0011149629280b08c7b049c05d45f78da21b92008c03902c6007400887a08bbf0a642b984ff0bbe08ba166c71f05aa0ef425f40e781ce0cc2153c149011a031a0e0c02d08420c5c16682a70381060e210802d0305177e3b1819b0821176e32484470ab1172e0ec882888271924223815f08250f1609583c48b8312ac339824f0b5b130c26083af0e3d169e210872a8a3309740dd44fb872612da230c2ab0f0a17dc20f43038392177a005c00b0d290b6e097850a85b315ec35e85530fbe1b8211bc42b06fe08da143c2030ce5002e2658275001506d60d981b510bd040e2e086748117127c2bd857d0dea1b3c26784b308b619aa005c00100161934045869c817b0a6420984b28117127c369400b80161a5202dc5cb07b1009e23087668017002c2d682610cb20e6404281330b9a022c2c185dd0266016c013408b8afe160c29185dd020602da02dc3d3017a1c542ed86b30ecd009e1f982db0af615f42bf86f50d66148c05b83390ece0b6415b8519050d002e2d48659073216b4042813300161a64013863f0c6e18f42c284fd0d66177413f8833016e0ce405e808b0e9a077c45d402780161a642d48659073216b404281330d5e15f42bf85830d66148c2ee8767016e0b6c05e83f30606133c02d8846801716a432c83990b5a021409984770cf218fc31b863d0b0a13f435985dd04fe02dc19c80bd07e6022c00582d9056e0c4401385a7039613ea33cc4770b5219641cc85ad010a04cc363857d0afe160c35985230bba0ce405b82db017a0fcc02d82d90cf11b1e2d485ad0d5f1bac32c4679856e0a1a2d4c3c7098511ae35780b6850f0c442d485a7050e13ec253846a8c6715f413c45ad80021932013c33907e602dc02d82d9056e0c4401385058a0a16b228cc4cf0a3213422efc86f115902ee1d280ba81a70c8c19280d28a3b0a7419c4303872a0c0c1f9451987a6211a216c73f0859145e25483cd09a10006000869e8703080c2ae4337811a2222182c44710890a7e14f8089066d01ce40086fc80031a540008057001b089442140018d1e000433e869d0d2e20b405583970f3618bc2ee80bd0c56141c24f86250dea133c31885850d7a09e404581b500e6142c24d88010ed6003419841bb844a0126024865880bf10fc18385de80031a3c33e805701561594130824f04be1964339866f025a12ac10186330b9a15ec2c086bd0aa61bd41c086e1046219ec3db80cd0312062c05185190a3a0a1c26f850f00760c1400081d700bd01ce10b8073043102f61e988cc811704d413f805d07e501ce0398333092e183c267851d0376143a039c0730146146428e85170a1e022c0dd800d017903760e281808143077c21d848c80af015c34a4017802e1cea02bc0570cf9023e11e80dd0485015e050808f0cf2199434e869100ae18fc2c286c70b9a1962363c60310f219ba047c6650cf2028404786c68dc71af437a82190efa140a363c69d118e0d2c055879b0c4a18c42a580088d2f04b43bb46798142023c04883c30685198e12786728caf0ab441c460f86420c9405140dd821e03722f0c2050145176625585330dde1342050c0a10cf916be15488308b1705a445a80950c1e1072050c0a10cc90dae0d981b506b3201c10b40a186d61a3c05083cf0b5d02861b5808f01561a4434780a10af6160c35e85dd0df20f2c1e9835881431a44347812d014216bc1e583d3119e162c0b483590ace15ac46885a30fad16be37c88a50bb10dae32c836b0cc90f160eb827e871f189c339435982d20d2c39d88b5040a025405183590a320aa4400841d0d8e1f921b5c68f0dc602341084365895606f645486e08207016c1f9408f8d2a1994047836506e21a1c34883cf0ffd023e047869481430774095827e811f19f4332808f01421a3c34e8659073204b405dc6d70f350286047868f0cb20e6409680bb0d220f3c19086f90e2a17642f084990d7a16f42c28823014209fc04481dd11d102ee047865906d61a1c096868f073202ec2bd857d0b0613fc2ee88770df20fcc18483d305fe23443b184f70b36109c21481cb02ce06f205dc12d04fe0744337867701760df205ec787099d023e34a867d0206023c33280bd0d3a015c31f86370c7a16142b786cf0b5e180c050866f071e001c339438f8baa09e40ee838e817b0d94348408f8206023c130874e811f0f140478371017a098426380f705f22262081c0e10206239c331867911721a5c046820d0cae23ae0e880d891cf199433e8103011a1a3c371820c8207239c34a40098d8a1af40b4873b114a22d43528205020611b405185190a3a002426f48e78cfa239c33248e9842e086404f86b691cf02ec34782110dc70934130825d0ce61a7433784ab0dc6180a452c6bd0dea229238dc71b0d0d002628781dd001123962c882ba8637108418d48e381221c42470c4f90c790c6e18d82ca91bf116c26948dd8f82234c13d47778dae1dda46dc24f0415189e003866e8bdf189c34842db879a0b6a0a2c4630bdd04e609c814491b309e413d81dd026d235e157835e91ab129427148d3823a04ac27b48d18d661d2c040808909c9233e27b81cb04fd0cbe14c84ff0d660cbc3a348cd82460fc23f9c04d021200c405f46c389821a72319c5cd0c661b0a37fc49f0dfd1f7e3ef87f29197) (ReplayFast.packedGroup 6 0x47c09781c1091a09e422284350af61c2c37a888e839f080c24f884504f6111416c41c1803a127c2ed814d111e1bcc43a4087893e15ec2be85530dea1acc3678503099e198432483d700fe021c1194099826e19cc34e80010cca080c056868f01320d84371819d8e0a15ec35740998d0e1a743328001015a1a3c475866f03820004348827b0af615f437a86cf0a06158c3cd837b013104de343813700021a740ce866f03e61a3c0e78845085e15dc0fa88a683e700042a2869c833b000418281270cb209342ed86df0d1d04de332869d000223ac33781f30d0e04dc3478361039e092c13d857d0d9e1a4c3cd842f07160cfc15281aa826f000414c8137033907ce34380010cca008c34e8691013a0004475886d1195078e15283468133008c13d86bb0b0a026444b82ba839f19bc0e0c1270011067620988ca8257049c3bd40f3813a1af42de80f281fb1bd435e836481e7218c3ab4057813a1faa012c0950bdd002643c865880030024012868f0c9a09d411280570996000441b80bb875a2322050c5a10e75002601284cb04ea1934347809100020dbc00487030d39002632680250d1e002404886ab0cc9002613a864d004a1a3c04884cb00020dbc24f80090f8209e413d81dd0232030404a88b50ace15a436786390ac612d425b85030f7211141bd870a80af0dbc02b4073893e1bea02dc53101dd0096012869d0016007434c85ad049e19cc101825f0cde098432c85c10c9a132c196805b0cca070434385df053215f42b3863704f609e4370888f0f72234c28d860f09c6178c3b1819d0821016e10185470c050096326800b07de009433980730e3a016c05d4073804a19cc326800b07de01cc32c80bb0cca13b411b80a08177080c0b4873b0bb21af433540258c9a009438e805b0cb223ac313405b893e02ec1d286e5023a04ac31286310c561af437a88a50b0a141c39d88b5099e223c46e820508d2146c02d80a2804b19340128073893e193400e869901760e94372811d02561894318862b0d7a1bd42c28507099e1344447827908d2234c28d805b00e619940a681830143176c34340738e76178445a405b8a160c84039829f0f39009e222840c804b14f432c401d8142007400583ef004a12c40138673040612ac31a863f0c6e16142b786b303e61b84218853302d61d9428580870b0e0a8429d80fd06720c8c21e83aa804f0284005801d0cb20f04130846307de131c21788cb03b21824217865904c21544231847d0c161acc0798210803b009c1a58025010a049c13f81e3039e016c31f863b09fa168c15380b70136025c28585130b1e195c00e84de80b7118c00583ef004a1544269849909520b4404d805a85a31c3c153427f804a0214093846300160fbc241827f013615ec2be86f50d6615442698497094e12a43de82df05a1009e0128691013a009c1a68672804f0284012809d08c6063c28f82a70cb2098410880a10016009404e8463031e147c153865907820984263842f0b620fbc03d88cb004e076442a418f8d7a1bd4403875681e701ec01340a188ee0282074c6450819009623b80a1004a03a432686590b5e1992074c467004a11dc050800b0ce6193432c8203095605241e087d10af6154c130808d01e501e624c8218804b119c33987ab004a11dc05086a104be18a2012c4670ce612ac0ef82790af61bd426782030aa608bc21582310d7a1b8403c857d0c2a002c1f780e9004a063c2a787e709c9119e23b80a1049e1bb431443598dea1af4233816706b103fe37a86bd020203fc33a82188c53199428cc5650c9913b628c866e85370c84276401181060042013c49f004d004614d80108bab044c3f945af844a22e218dc02b063515de12581a685e7095c0f542a585e60a92153c127010a02c2050c0a10d3908de1b982a68143028434c41f3825e20d2050c0a10c7a15542bb86730f5a047c09782370af618940f942378406127c35e85530dea1b84118867b0a06133c3d98097046d15de2aa80a10a8b18f446540fd90ba1542050c0a100160fbc2a280fc8aab0764399889081fb193407e8519112219ba28cc5190cb1151624f88510dc90a9e01682a6804f129c2548497004d028634e869901421992292c38b0c5114161d0844509650d361a686348907049c042873c882b1d742bf41b5893e09e413d81b50829051635e81450b5e086216dc11f05b510ce101830f8642228a16ec5510de61d42012c15f03a210fc301857d0afe16042aa85450b4a18640d18179090600e416e80250a0a0c3a20ac12f02990e3610188a2869b1bbc370423389ca0bdc2a7823303721f5215dc5970c7e0aec1a685028617049c04285250dc90c06412857c81d3080c25581df04f215ec2be85810d7a154c37a84ff0b4a1e942ea86e1045e08c426784d10f760dfc03c8301087a10fc0744301882a120c0b0830b06020e3209bc1270f8e1d0a07ec49f0c4a18c437a8585099e140c13c827b08ce03f40f18136884f008c0bb41f3893e1f7413c88bf04f612dc21981e3023e2162056c49f00160fbc2bb87c104f61efc08f85130bae02b40f986250d2612dc1d0870b084e133c31d85a30d4907ce35e88a503e622d2056c393064612dc31286bd116a02b43af4577893e15ec2be86bd0dea229436788b5099e12dc04e809b08d20e841c985768cd715ec3e0827b01fa)) (q (ReplayFast.packedGroup 6 0x21c02b88c281a71c640e18271027a043c0e0889505a9015e11582750d220f8c26b81c304e203e40898659027a0f8c26b8203094a0ae4097805705ba10bc25a86250c561af42a98507046208bc0d8850b0a52034c06c847308ee1cec0a640578406129413c87350af615f435e85530d9e08bc02b84b708520e8438587df036e087216ec3e3094a0b7425b838b0fb6235a16ec1c5094a189431585530a0e08c411781b10a1614a406980d9034f069c33742b9894a09ec2bd857d0afe154c367852300ae12d425b82e30fe21f7c03f80b0810f19cc04382b883830efc3e5408784da1a740f4800103821a5409983970da609ec24c84a30af615f42c186bd010e177410c85d310d2026c1ee41c18d2219641f1813d09ae116c0e086991196076422182790afa160436785a50976149424041c1827a1b341d881c105a90ae615c813305770aec348419d833a015c18142bb820e1a5215cc27b0b06177434e8691020e136c34a83cb10cd09fe34e84e10d290996093808501d5016602c81d10a01026604c86948453185c16a4207878e13ca0f9c39901d5073e3fa815f114217b20e0c13d077e1b3206cc4a50316216c06c41bd870e1c4a0cec3a10339051604e8144833b112c25d418f8d9e191a0a2c30b092e16ca06cc13705be1c2a043c6cf00ae12dc25d878909420b84274406d8742110202bc4a309f5009601288610819002e1128421001500961c9866c801700b43254001810e002c1e18000803b085c10c816b0ec90006043800b003a01b400080250d2a040c3488363067e131c217829304ca196420a85cc804b021c00e800b00da16b434c84c706da0004012866f08a60b543828659024e09ec2bd86f500ae1a441ef85510932051202bc463031d0096043801d0b5a1a640ec82790b02169413f401d810e093c33984ab0002002c036801d0d2a015c2dc86910af60d8c0de401d80da002c1b68087049e19cc10184ab04c2196400086eb0af61af437a86e10eae0094268400b8d1e007434c80870016036432c82610b5903660008127003a1a64036800b062e021c2e085ad049e097c339866f040606d406c87ef0d2207040ce82770af61bd426a845b091610842bc866483831c7c25e8724836b0d9c168809d0d21036618b80d8833b07140e884950842199206cc3cb07fe022e1de83af05a9021e34e800101161a540998087060a1a5c056c0090cdd022e34e806d010e0db424f8001011619bc05686650e0a1964093884504f610bc453857b062e10840fa86f50f1a123a056c08b0cde021c1f7832d0d3a0004055827502da08a440886730406070439d408b8d3a01b4043836d0002192431286f5060a15542818119024e1a641e58659062e1002043c68f00161a3c00e869900da0c5c34e8087069602b406c81f30ce6080c332801d0d3219bc0fa806d0842000431e849f033a15ec2be808b0d7a154c367820707260e842188886833b080c000849f04f209ec3e1812f033a053431f81b10ae208ba06cc001093e0c1432480d903920b6c318862b0b0a141c0e7839306461ba4400885b036902b60568000836b0a8427740878d3a000431e8691013a0074043816d0572232c33982030dc21fbc35e83d70af606d215cc001013a192431286bd031e03cc20b821c810f000431e86590cca23ac1c780010c7a1a4424f82b90af615f437a86cf0a0614142b183d50b36021c150820709c90ae634883210002127c3df87c104f61f0c16d82b907260e84385856308d21a0a15cc85b0ebd040e04e83cf02050a7e315815f110509fe23185ca837b1af437a81bc846f0c5c18d866883af09341258650813316b434c406d84fe08dc16c823704fe000403686950266075c2e6857f0b06148c2ee809907160fc41e5821100f60cec3bf80b08133026411b84c284ff01b4005868e846f02641308659049e19cc000868700da1a5409985cd0af615fc2c185930bba21dc25586f5099e134435e85330dc2223c20b8469012e09fa036c06d013216b434c801d0d1e075c1b083b9067e08dc440406d8132098432c825f0cde093c33981d7000202ac13a86eb0af61bd414f83b906c2220419f82e905e20ae434c880b0cd20ffc03683cb11be124215cc09904c21964127867300021eac375429f80021bac2be86b309561a1c3478299010a0cd424d85de83af1a440eb8695079e000404e810390561d5c081835083af026434380010d220a7c33984ab05720ee415d85ad099209843378659024e080c04e87690eae07240eb85690ada15d439f8231016a02c4065807510250aee15c829f0ce61a4400086990576080c3ab86bd0af61bac16cc6df0cb10aee34880990002097c130866f0cb2076432042b981321a1c00086910d1e007434c85ad04c219640428749025616ea14fc0990d0e0004348824f0b5a1a6404e82dd092e0aac1a9875084ff188c44b82b8846f0bc4262423386be029c1c441cf893e1b4c13d8279023e04bc0e4850f0a26174c0c883d90d0906762a8888f0299064622584390b3d04de1c983230ebd026634e800101321a5409983050d2e232c33981cf079a212a04cc69d00020fbc09b867301320644347820303821d5c348836101fa06720e0c49f0ace1af42b485730d9e15ec31c82310ac61a4c3cd86eb0a060dfc1d4419182da1a7424f868700020a640c887d9039e) (ReplayFast.packedGroup 6 0x1b9c25a405d8262007c1f9805d02f105360ae86ac823f0e7c424411185220a240a880c281f712ac118867b019603342fe40f982a20a42079c7f5088e17a2071c2c3068903761948327100a225c01340db918a0cfa004c0090d3d03560f08176817b07a407d84db022208fa05dc24d0ca9029e09486fe8117128421a84b280f3111c05e406385a61162030c65f0e91016e0ea88b280b318142374021839209e2004c05900120014347825f0765002602c80610012001434e86990d220274031812701aa09ea004c69d00b21994002868f03ea0184348809d0012049c0108695073e0264339824b0eea01ec05881a50a4200d402d402180b21994002868f0012038413a80ab00420db405d82b1046d0086348868700b200143478009024e11dc04e81930b860aac0b580f30a3e02c405a807b010601f4010877509ca19cc2b081e50c81018633280590d3a001434780ab00c2229c004812700f203e434a4079800a067403c406380121a3a030c68f03ea018c34a800901c20264339824b0cce06941218061014e06f40458180813303743bc406386961a3c0cb80e3055d01663328063029a19bc32c805901321a543e9857f0a46076409380db0d2220643b4807b0ce6093c10840db81321a543e985810b4a15f427f80050d1e10fc02f868706c6036c03d883f0689036e06d87d30afe148c08f40db800a1a3c3e985810b4a017c3438363087e15f4298857b0d8a1af40ec8127012a026c1ae82a9061a107436a839101b5047e09380b081b7084c0d980ee81330764002868f0772130c12780050d1e0ee413a8673023e19043484059800a1a3c34c83b30cb202641f780ab049e036c3398691031e0acc04e81270c82080c0e482190ada1cfc40c80b5010601641e880cb0a11063e1e1818e82f70f0c25f40db8786036a04cc0050d2a02640ce8663024e080c3834063829a19bc32c869d00c6111c093800503b20a04380839f0d2a067406a4063829a19bc34e80630cb2111c07cc39f0976037631885850b99018e32c80630d2a1a64002868f04ea02ac06e8687062e0db407182b1046e169c16383ad067a1e440bd820e81c702ec29540dd800a1a540ce812705660abc0cb82ab01e6147c2bd80b504ee004c06e4063800a1a540ce8699024e06d421086730d0e0abc0cb85c302d60aac00880050d2a067426586990d1e111c09380f30a3e178c31280b1016a103403d807d00420a4c10884df0c02142c07c80e3079603ec18e81b10472172426b80bb05aa1214366806305f5038e15583550832171c23781050942038c25c41b189b206c426d4197916e1a3a03cc27b0af615f435e86cf00f212d20c7c377102d05360a6800501c212c445e84f2829b0534337869d000a1a3c09986dd0ce6129413d818f0af9053634a869d0cde05343398203000a067410c84a50ace1af42b986cf0af6065a0dac4a50406111c10c85670d7a15cc27f857b045e103c0ca827683630f2c22d8418833b1a3c04a809d0d220d842ab414d800a1b743474145901e1a92097c45b0d49001600080050d3d03ee02981e90d4d03562bd857d0d7a1b3c10c84990a4d025e042879280db0c0413b40578ec61a1a002c05700da04bc34a8399010a049c00080d5069609ec2be857f0b0614c429185dd03e603bc15380b707e203ec002809706fe0f7427285d0803b19cc101801c81b7130c25f871f07d20e2426d823901b504be34a808504fe15f42e6410781de0b9425c408b86be0afc157406d80ae04bc036808b01ab0214348809d05a20a9c10185210ce61acc12788208117015c097806d020e0f8c13a80d50116047a06ac145049e08a2036c1270d3a0e9413d819d0af615f424c84a10946129435e85310d9e0864132806d0136025c29780d4823f047c25f4145875e0e2411c84c2825f0fbc02b80ab0d32051404c812f0d22093c04e867304060b42097c2cd075e14ac157812e828b015c34e8145029a199402b869d074a1c6422d808503620ccc2d886c50d49053634e8057024e053433984a50339053602b814d028b0514348414d82da0e940428127020e1c640f4845b00aa06c42d98333013616c42dd86c50b0a14d413b80ef036a05340b5841a836b0e9404283330b621af402a84470ec212640d9c039003906c61f1849b03620b441578095036a0d6a0d8c49b06be0254168419d8bee09ea09ec3950a39047e08383e3023e042426b81c304e1047e08383e30fb61ac426b8405090e047a09bc3cb0fdd04be1f48232823f0bb418f405780ae1962087c10904e1015e1038056820321cc2be40d98e76203c3a040878ce61294219405780ae021c34e40d38dae12d2043c0010cb2093412e86730cde129410186d301a60c843f787570ace15cc359822f0462062c1bf8101010d034e33984a50da61a5439c86990cb209d434880d907c6034a06cc4a50da60aea02bc0570d39021e1ed85cf10b61f1202bc0570642021c252838c810f036434a80870ce5036609986d304f6126435f40878cb2021c38483cb09b609b40f4813d1196036424c87570ace1af4367857b04f609e408f819c81b301541e583ef01b212d425b844307161b3434c40d9813a000431286310d7a161410e827b04f2047c0d982db0a26216c2eb813707b5021e2e385bf0b0a1b3c13d8279023e067446540578d3a021c25286d30d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x30a1bfc30b08010df6111824505150c36185834282f70df4186868b02f50d9e212849486a30c541bf40a58d221a1c15580a48337062c356417b82f6105434f402982820c040144019853212ac0cd844907a608e4044801909d50cf60aa8796850307f41a24239845e08c40c483c68383062c1e9417b872611341b3823902f607041a884da84730e4c226833c82f708e41c8817a847311340bdc17b05aa0b4c18683e082f705ec169871f02f60a0425f417b82f60bb426b8487097d05ee26d867d077e05ec002864d02a60d3418e417b847205ec3474239877e113416a86b10d1e0cec11c876e877f0d341df831c882b000433e4093812619620c8c4a50aea18ac11782310972062406780cb0321104e1cb84ba837f01ec046874b0cb105260a48658818306fc06042b985721962204c1d508861e0a0a7c14f0cb1101e18580068187030c1ea41b9888e094a04cc1c3028101fe04c869c804b13fc35987e700fe00920cec317063a0c541ba41918a260642061c0c302ae06720cbc16b0ce5044612281b9032e04420dcc28b027e044202cc1b900b101de03b832a880b0c94040833285370a8414d4403813219ca200c2c705a90f6e36784ff087620fc1ed406980d2086a09cc1390cdd0ffe417866e87470e8c337423790fa19ba003c0070cdd064e11b866e80c7064c03143fd904e19ba1fdc65d0cdd002e005866e866f0cdc337426384c619ba1fcc7550cdd06a60d4866e87ef19dc33743f58e5a19ba01fc03f0cdd0fce0c9845887e3064c22b41f183e219ba022c193008908060c98200835706ac33741ad835a19ba1f7c4510cdd092e125866e83eb07d433741f783ee19ba12ec25d0cdd094e129866e8343111c1ee401f803e1f320aec15d116901fe03f81a0845309141128229008e07ec061431f863e0c9a1f5c8110cdd0fa62bb866e87cf070c23943e582fa05fc0168422834b06943374235871e08d20f3c7f70cdd012e02581e6869f12741a7425f84be19ba1f1c44f0cdd0f8618d806f077d0e4e1a684be86fb0e4c16a433586fa19ba00bc39f002d083617083e0817702ec10641cd85c20cd206ac49f0f0101a60b483ad01aa10ec3b281cd08ca11f2018c06900610f860a0832687bf080c33d4331872e12ca132c2990d6613fc3f38264804f008c14c8595057a164435984ff0fce009a132c027066107e60fc866e848f091c337425186420a641328330802f17342bd857d0d7a1b3c00b413984a204e401f88ae820304043f443dd873e04b438043db894a1b6c19f425984b219ba14dc299053a0a6a1ecc24f067503f618180fc87a712ac1c7823083b7076c34d41218f4e1ab204dc121013504161788155018d03fe404861e8137026c07f83d302090f5e0488225076d009e19280270049081610287b087ab0a2c14481430e4107060e0837706390f46181833e879f1c9c33940fb807200dc10180fa83d707ac33243cd88d2062c28a85710cf50d5e18183568713111c41e410d821a0e22165c421005a0bc416543c7819e032c38540e98876129407443c382aa09fc06340c5805a0bc406243c1873e12ea194c383065105060a9814100a50efe26b84db03d2070c08743bd82a60b8c19343bb84f20b8418b43b985e21e7a05dc3b9048a02ea1dcc6530ce10ede0168371018d0ec60af87f50db206ca1d7c15f0bf607542f6854b0e610eb60b0861c81ab007c06a43ab89fe1b3c206854d09710ea617e84791081084e1d2844704250e5626683cb06310b760a182dd064d0e4e2268391857e12fa023c22105120a2c02381ec871f033406786ac871b168c097c12f09210e1e101881a828b1cec22d814486ff0bec18c437b861a130a1bbc14302ae014a165c2e105950dce174832682bb05a40d9842702ba071c3fc434588420d121b7c091044603021b6c0cd00fa03aa0ffc15703fe0a321b4c09104210d9e16982d486cb0b3418b436185a20c041ab435d85c6055c193435586160b521a9c2cd058e0c621a8c2e90cfd01be18d806f06310d3615f833c868b0b8424a433d861a0b5219dc27b09850cd61788155062d04c6252813082b70fbc0ad432d87de0dda194c3ef07d50c9e2038694863b101434a431b88061a5218cc3ff0d290c5e204869482a7054c34a415782ae1a520a0c1410d29050e0a18694862b0f7c34a431387621a52186c3af0d290c2e1d6869482ab055434a430587f21a52181c3610d290c061b4869485f70d9c34a42f186e61a52176c3fd0d290ba618e869485cb0fec34a42e386321a52170c3170d290b7e1fb869485bb0f9434a42db87ce1a52169c3e10d290b461f18694859b0c5434a42c7876e1a5215fc3bd0d290aee189869485730eec34a414982921a52153c3c10d290a061fa869484ff0dbc34a427b87721a520a7c14f0d2909e61b6869484cb197c435423783e2094c365423388422212115c20311a908a6122811084330a6430942138ffa1d8a103c3a501e507ce0af8610827f04fc390408f818608fa003c007011d029e1e780a683cb095c0f0c221052107261e584d4838311c413484dc837b126424d8760836f080c36041b585e20bd419f41b380461cba0d8c3970c8506761458291032f07fc061411b8136046c058418f874a21ea030c0610c2101e61cb80788303032c11841778732196a0b5c39f02a3129407941318462) (ReplayFast.packedGroup 6 0xa2c14882430e4107a618e800b0921075e36286bd06c6162a025c36b0095023e0a781ff051a07bc04741cf812607a415c834704f2073a06bc25501d2075c1fc805302960a32047c08f01ae014a16dc14b00a50b4e17c8042852b055c40f428583f60f9a11fc61707e1075e12681d701ae08fa131c0430359090617f837a843b1ab41c784af046107a6049834883cf024c15c8347039f0a9407b41bd853220720b8c0bd06ad053605e826e80170bd416a800b082a027c0a6400b8706002c137409f82f61a7417a800b022a05c4167866502d2027c43283c9039e053c12a87c8813f10bc1c58383070a018c1348263013d06be16f83cd06ed05c61c5842f00160b3c0b88665018605ec0d781e7045a1a7404fc49f013d06be061800b059e05ec0d74171850605c400582f507ee0b520d7c38b073905c6111811500160b3c170842f02f60ef433283bf0d3a193443281690d9217d43fa846d03a6178c2f686bd0a9608741d68764822b0c2c3c740e385c205ec111815505e20f1c193811507061c841e487910122038c1e1414d85ea05341aa868e829b10bc1c5817b0d3a1a1c24f875281671a7432686650d0e099414c802311c9002e17a835505ea002c16a409f876a19ca005c2db0d1e002c04f82230c9a02141108665070a0e0c0a68487091210bc1c580b3077a0b4c0d781c302e20a1412086730fc61e2c2b34171877e0a3434382530f1606f42b385430ff502ce0b4864d010a08341bb832701660efc348809d012e16c435e81bd043502ce0b48687055e0dd4011826d06be086404a8673040602ca0a6c17b0d39027e17a817b06aa1a7400583d5090e116c17a842f07161a3c38e82d50006105433e81d106f20e0c106814103d205a4193868706021a4423082ab013e107c2fc85f10a961b3c3ca817109720a54250814c87ab0bd41fe400b85ea05ec1f9800b05ea0f540f383fd85aa0c2c34783fb8c9a001433e43d58386083420a825307a9079e1bb81e687ef0e0c13743ed829e095414843e7848608b402942cf88420b8416740bf818e02fc18080a8879b0834134411582aa0c9c1c1811506de0f221e3c15504aa0f5414881ef0e42045c0f4808d0ba90ef6347822302f60ef42178392877b0bd416d82d4873b1a7433981510cc90136027804d04e607fa1c9c69d0d22193424f883c870f1a1c33280270c99043608a810c86f711241ce803b052e14421b4c2570c510d861f186f70d510d6e18180bd06b503d601f80f486930ae41a141b5836a203219bc35901fd0cd630b83f109810ca613783e704d90c4e22d826e861b0834135415b841a014a070c0e102b5056607081588087038402140f581ea1962153c2a70cb10b6e1898658827704ec32c403f807e1962078c0f10cb1052e0a58658828f051c32c424984921962130c2610cb1095612a8658811b023432c40d781ae1962139c4cb04e50b4e265847485a3132c1f6426f89ae1a7a136c4db0d3d09ae26c869e84d3137434f426785b61a7a12ec26d0d3d0936137869e848709ac34f422d84d21a7a10cc2670d3d0836238869e841712b41e640ed873203b20fac4ad078d07a6178820c801300040044047848a011a0e0c2f1077906de29b81a6836309fc1a44107874e041a0b7c0eb01de00e41c740d5840618ac2ba825304aa03541ef8659074e070209cc42f088e1b0a076c085025203ba074c22d0d3d03661268658819b05bc23540c9902a12d205ec2d10d3d02860fe833c80cb094c0f881a4802f125c24d80ef045e00dc0c48764801f074443986328007000c111867d001e1a3c0488065002e105c13f840106850196007868f0122005400182230cfa105c00bc00f06d21a3a00ac27f0619003e00a800f04be0ff41bd800f04be000c111867d07f61a6400b86730e3a077c1fb808d036e04b432c4017801e097c00a83fd0b8a227a007c0150006088c20a869f001e19cc12580a10d32219400b806503d208f2032c2d302a60ba42e2831c802f0054050869910ca003c339824b0d3a10bc0018223082a1a7c33e871d00ca02f400b845b0d4a226c2f84017809a013c3d184d70652005c09c86588143003c339824b002a11dc003c455000d003e34e80030446105434f800f0e3900560018223082a1a7c38e80150496097c339800f0d3901fe34c82e906cd00d635b8170802b000c11184150d3e00d400a4065874a232a01ac23d07d206ac03281e8802b000c11184150d3e1c74339800f07fe1a72007c7e30ace1b3c10184a503620282001c00b0d320cd434e820b04ba1964129867d049619cc1018387094a10ec07488930262003c06680028017002c1c9867c80170cd434e83370cb2083c048868f074a01ec000869f00fe199400581f50d0e0abc01a86730406129400a821906c100d612583e9034a090c217803501921d8c07685350bd901fe19b8659066a083c048868f07d6000434f869d0ce6080c252807f0143028406c832105520d8220bc25d0496097c32c807f0ce500562528299074a04b40d8884d0fb216d4312862f086a11142a986c50bba167c00a88750612032c289436186c21a4207bc0f70cb10e0633984a50e2e0c841c04111844604421f0c38b01a9096e1cc83970cb2096c34e43c7886e14e212dc25b0b510efe17d8315064d0ed625c87230fc50e4e129820a87230ed432c40c3848a)) (q (ReplayFast.packedGroup 6 0xc8414c8045074a06e42cc4045808a0052014c015006200bc1f381c10d0e089c10c8673094a08b41808029021e01bc34c88a7071612e431585e710ae02443474045848607b41f6402f814a011413380bd006200540f68691013a02fc06084a5018a0e24347802f04f20884147811906ee0b7c054869907b614840be817f00260b0c1a080ae805f00540188045014a02f413381ed017e03042528691018a0e243478221051e0c140be802f0e21031600a803104ce07b40a78255051903060238672817f005401880a5032502a610682ce814b005410c8673014a111c25283e700aa0114018826703da02a404382030ace15cc367822f0972062c11083ed074e08e2054c0bd0d21029600a83a30061025612981ea808b099c0188015012a01140aa864c812b005401880bd04ce0f9c10c8673094a014c3268157088e07b4113833d018a014413f868f0d221a1c19082990b320e9412a4051844e2272022c1ed051e089c3264033858e0d92018c0310d3a00cc022866500a21fd40b485e30d7a086c24c86fa811f091411e408784320a1c3ab404580661a74018864d04fe00540aa866502be088c1b78091018e004c4398543008a05a40b9404582aa07140ea828f0d32090c1f380a9017a043a019c0530d3a19940188015008a19cc1018051010e10bc45381f902d200cc10d82e1071a15aa043c051002a011433984a5040619940b48033043609e41d5856680a3025404e835b0d2100ce34382af10fe05c4348403180620054332869d0d1e00cc043844702be1a3c0288673043209b41e580bd09e21a442df8708810f00c4332869d0d1e00cc05583a5002a0114339820300a210bc45381f9010e0b840a28490810f00540fc838700af0bf41b34051894a1a3c1d2883d09721a4431580bd0bce014434c805705f60b841ae832706320f9c0d7405780ae1a3a028c691017a215c0288686808b094c10c80e906ee0bd2019c3a5002a014c326815500660544339403384320df2018c015029e00cc01882b904aa024c07b81e304f20c5c17182bb008900c601980150d1e199434e80310c9a0294064869110061a6404382550432023a052c69d07621a1a018c255029e023411183ed01820a2c2ea8031017d00ce019801500ff053c3f081ce8067014c00a87e1029e1a3c34e80990ce6080c25280a5017a0324019869903f20a341f382e900fe002c18e40c9817a0142019c6650d3a014c00a868f013219cc10184a5014a02f40a78687019209b423b801501321f840a7824307ce0fe401f803301ea037c22a81ac806702ac176803281930c9c18d82fd0716009a052c30f0d21026610c80d680a30bec082401580a219f400a806d82da016e004864c80a3014413f809106fe0d0a028c01500a219f434780050c9a05b403682250c52093c02d809880db0054028867d0d1e0014326822500da067c05280c90cfa1a3c00280510c9a0704073801502f608041f240c984de070c13640a5805a0bc413380c505ca0a9a036c0510cfa1a3c0bd869901ce076421f868700da01440bd868f0d0e1a64073869109620d2421f829906422074072876c80a7000c32640518cfa1a3c1aa868f01ce014418080bd002a19f434e8225014a1a1c01680c902261a64087805282270e9422381d910921d6431286310c5618b436285850bce169420685cb053a0ea4154841d04fa0f1408e85e48193052404683b8814b02f418082b31181014634e801500a21a6411280a5074a032434382b1059503260ac8690814b1a441908447029202341dc8687019205641c5831d05fa0292064c3cb022619cc10184a505560d3a028c67d002a0764112869101920e9434482510c621a1c2c28051023209f2028c02d05e211dc062889d00a208040be40c581520312064c321088e0234089867304060322089c0d90411039e073867c821f054c1b9410d85c20be41a240e780060d54347409982f602f41808099029a09b415f81c3021e1ac418f405380b602f40a6805304d9016e05e814d04da070c08782710226031200ac6650cfa016c00a824d01ce193408681270d3a0f640a0c5790ce50436458825f0d39039e126867d002a016c073864d024e05040e88699021a1a4413b809d0af61af445a41418cfa0054126805b01ce193405c86990ce6043425282030d221d5c32085670ad6072c0ee85730b4608bc0c085130c0e1a94215846e81cf10ec0ef87350ce6003c05cc24b1161018634e817b0d31005602d81bd01221a7400a827b03620bbc16a405b8cfa1a3c002864d037a1a3c33e824d0d3a000c0e8817b0d32018421f815f0ee210fc0e8815f000a016c0bc81670f9e07442c2855b04ee18640d188d3007202e2030c43f02be07cc2f685eb0bce156c27c860d0346018434880bd06020534136845b038611fc0a082fd064d018614c832101ce01820dec67d001e000a0acc321088e06f2086c0bd06b60c0c1a982d50616043418d806f02b10a9e15882c8813302f40a6831b013209b2126c665054e1a7433e800f049a0fec056c0ad0d1d0d56002864c849b09341a4c69d054f0a9c186c26109850936001867d001e1992029c1c3049a014a12ec25d06190be60058318820b0d7408240c9894a032217ac26d051a099c1fc41ff85f60b42082c3e704d903e639080f88183055417880c1020907be1118255028e) (ReplayFast.packedGroup 6 0x140fc8253005a003c146402d87ce00fc0fc82530349007e002800d012900760068052802f1a74002800d04a6185c34583e305aa0e0c194400f8276052c007401384460954024400d802a00140068067002600ec34c8665002e00743268129087e1a7408f839f094a080c31286310c5a224c36285350b4a058c351836d03b6137c09880cb0a1500763328255044201ac0fd81ed07ce04ec145401380ce003400280150c9a1a7422380130fea178c2f6854b003a05ac33982190c3609aa00ec6bd02be05a43b9801f075a0714016801c802700143328013002f19cc10c804680270054006864d00ce1a740028665044207f4035839f088e129425c862504561af400b868f025218c429a836d0c56179c27e862d00261a1c0088241081a0a4c273806d00e2116c17582d506f20e0c195808704d101c62a9820303ea0872036c33f068e0cb403d834b01d6033c1954013802a001411081fd00d604a4033842100260fcc16b80710476116c03d81f502dd004e2108495030a004c16282c1107602da00bc39f088e129425c862b0a0e18c429a84fd0c4a154c0948085111a02c4150801680d70954144829102960f9a033c0050d5210bc033806b075e1a62035c00500ce1aa4217868b0e3e0e0c18986c880cf001402dc2f30cc901161cc8085080a0482016c21904920974146826d02160b6a010c4c109860e4438f400d800a00540068021005a1a1c34e87f50bce1834204869903de04440cb402d8cca0054002800d004200b434c8687060e10fc11486730406011434e84a5023e224c3ad847b0c4a18b40b1819508ba154c1208234808b088c0a3825505160a14148402d844607bc08886870d3a0e7c3398447094a12e431585e70ec6017a010c0050446095c010802d0077200c34c402d800a02ac1b4402180420a2409f828a801f056c135400d801e10fc0028223001a09d400a866502be00b434e888b0bce18ac08f855f011a02ea016c005001e11dc3548257047d00a62238028801f00340078005002a199434c81110ce605ac34e8005001a199411186a90d16095c217871f0d920e0c22d82690043090c07c83e6801f00140f78698801b05b40108699087e0054002800f044e02ac1b4869d023e189431586c50bce1034006868f053608ac1e74021800a00b41138680801f09540dd400985320e643b1881d0bc617ac2f3849706460c942a984f90e960224004819b045d002601d82ff05cd001633e800500120054007804500b604b4343869d088e0f041cf86310c5618bc2c284fd0bce1774035864d00ce0c24010840d00220adc3b280b480d71a74343822500be111c2ac83c080b7011400280150012016c326869d088e0f04095863080b7002402d81d9002a10fc022800507ba1a7202dc009000a005400780450d3a111c1e08631005a1a642108585044a04b40c281c504f90116007806d0012011400a800f044a001402d805f90861a3a02dc565049e19cc0ec812d04fa16042d2857d09fe14c42bd86c50aa6080c1cc843f081e1a8c20681630b96076c14e845d0d72020410e4045808a1a3c048805a808b01143438015001e15941278673044a0014004812d041e0e6403d81bf0b7616dc29a86b504821d8c21b816e80b71aac00740458d32003c1128182800b0114007867d04c2016c00282d90d1d016e1308518808b002400a867d0d3a111c02283fb0c9a1a3c099809300b619cc06c821080b712940694045802a002400780450d3a023402d856500be0f5c1b880f10685017e004867d001e00542b280d90ce6080c25284470abe18942a9822f0c56179c34388ab0aca03643398203094a111c2af86250aa608bc0c581890c56179c3188585026218bc13e8135024613dc207816303321394068870b07360bfc14b850c80b719f434e816d011a1c7434c868f072e1a24315856501b219cc02d8687005a108402f85b5038a061a02fc71d023201aa02dc3970d1218942a98203094a08bc22381310c56141c14c874700f21f6403a8163032a0bdc09185b4808b19f4007816d00b601140498009087e19f400a800f02da1c742b280d90ce61a742af84a50c5a1ca42d2811900be0edc34340458cfa00240ec843f002a1a3c00280450c9e1ccc20940458d1e19f400481d9087e0054007816d0e3a023402280d90ce61a742af8397109e18ac2da8687023200b4035c0c707021c6a022c1bb001d002633e8053001e05b4004400f8cca011400780150cfa0014099868f00d6097c1d9406f80860692035c3b3049e0502022c00f0cfa014c0228015025a057c0e885790ee619cc1278138808b003c022826100a30c3426083910e3e1a62022c00f00a611dc1308334801f199434e800f002a19f4022805103a20682028c015015602e42014045801e19f400a8101000a02b2014c39f053e1a22007c6650cfa1a740078052802b00a400a834d0d1500c609b8690805300a434e402f810a0e9414c870c805300a4017826c805300c400a802f0432090c1f3867303da055c2528029008a1a44110829507da094c1c4868f06fe0c74035817c808b01543398221052a0fb412980450d1e0c0c0b8835d055d01162238203094a02141d281910972141c3128553045e062c28e82388053005410c8673094a0f9c0ab8031048607b4017864d044e0cf40e0868700521a44028827f0d1e))) (q (q (ReplayFast.packedGroup 6 0x2c00e801f000a001c000867d001a053c0ce82fd0049006e339801d000a000433e800903f2009c00d85f90ade1f8a013c01d02da007c01282fd004d0096326868700460a640b68387057a0e842cb859109fa0092013c005000219f400481f906cd008634c80050fda00763328005000219f4006814f00121f840f881e0801b1934042801d003e00340048027004200ac0058865005a0b841a88691012e02742d885bb0b7a13f438480b10796046418e402d80420024006801f003a1934013802b10ca002c003808502da0e9425883870d0e02cc17e82b504ca067429088708043003400f801d0c9a009c00280010cfa00241238021005700141d2849f0d3212cc31280298d8a1a32013c005074a127c25880010cfa002421788a703f2030c013868705c2006c24885f10be6116c3598639012e1a4417d802900560724193402b83f2091c141879903520b52014c005093e0e52013c005000219f400484b1114e07e4217816d0566015c013401d801a0014000867d00120074332400d8ce6007c1d2800d000a12ac1da801f096210bc4538009000a000433e8253004307e40d3401f800a000433e800904a61a741a684c2801b004400284ab000219f400480530cca094c0f8800d005e1a1c1fa8065034e00ac169400d800a000433e8009085e003200ec22107d5006e170812e803304941ac811b0e1500360f8822104a6064c0db8290800f001420a801d001a002400280070036094c34c81f900320134163800b04c5006e003800d00121a640fc801900160fa2003c00d0036005c00480050876014c00386730406157c39b862507961af40eb8028800f002400d8477001a09e42588247080e0024123833f0546001c1f481ab03ee010a003c009000d00361bf80090036094c00f86990d0e014c00b816d001a008200fc00508760024029801f0ce6080c2af86250d7a03f4014c7570d21007e00480530052101c00f4029802e1a1c181802190fe1a4200dc0090035007e004833f036a0a940d5401d801201fa00dc69d04b20cea00cc253003607e41dd8157034a069c1f78042802f199400280010cfa00241d140158006002600a8005093e05940044015800a00440af8009087e075402040118d3a0014000805b0cf9003e37a85168013002434c400d860606d44068365059a050c3908366801300340078687002a00241d8866480130064006800f0d0e00540088005002e1a3c009849f088e00240b6822103d6030c339820301aa082c2f3855d081a0a4c14b80dd07a61a442a983d10c4a0f8200cc0170d1e003c0048013029e09540f3401780120034002849f002a004c0078687088e1d8c0c785e30bda005c35e854b02ba1992007c00d0012004c00c868f001e199413c82e1000a127c22384b101e60e2c1dd831902861c8400e82d100c6186c248401d85c209e418c831501b5006e0a782b90775006600482e1002600540558005001a127c22384b100320e941c984b905f60b7431280f30e421bd4332810d059e0f2c22d84d480330024009814f04aa005c332815f00120b84009800d088e12c400286c90ee6116c0e28491051a07a40058063022e07fc18b4017844207f41f640158012004c3268155002a005c347827f0066238c07181cc802f00241118015078e00343328005093e081a00ac2230012055400a868f04fe14fa00ac009002a1a1c05082550426003200ac1cd013e0a02009c4150009003e004817b000a0b84140811504f2018c1dd8319118a050c1e882d0801b0184004c699001a003c0148005001a003c32486310a6a189437a855300121934053839f0252000433e801303d60914339836d0a2e03ec077808309ce01dc1154013800a003400786490c5e177431585070c6214d41cf80090c9a127c2238085005e03b40bb8493027a00e401b831109ca16aa007c00d00121934007815f000a127c22387f50d921dcc2f185ed0bce11b423481d3013618ac28984b310a60e6c2cf400f800a000433e825503d50036004864d000a000433e869d04ae00340108129001e095c010808502d204e41b085f50ace14840e38217016e046c00d400f8d3a000433e82570042199411081fd03ca0a2446d810904e6013c07040098d32002434e800f000a000433e866500121a740fe84470446017c42682330d0d002600980ab000a000433e825706d200340af811104b619cc10180150a5a0cbc2f185eb0be2154c352800907be03ec2348018802b02ac1b48169000a080c25580150bc61af42a986c5040a138c10f82310e820c8406582ad0b1a028a00ac0ab06d2095c09c85fa8027001400080130cf9003e0398004801b0ecc3474005802a001400b801d003e003c006802d040600ec3bc402d8ce60864047400d801e003400f8005002e005404c86730406129421d802c807705a431286310c5a1af42a585a500d100b639d856709fe1b3c206833109660a4c347838b01260d1a007c005001a1a6412981f9002a005c00e801f001e00ec1468211005a08f4339402d80f605a4094839f015600f4352845b04d2042c01680e0807b12942fc85f10a6a152c36780eb020e0eb425c8435071d00ee10c83e70ce6015425282030e76159c2b585730b4608bc11886a50856032c02c402d80aa01ec10184a502d21cec2b3856b0a621b3c27a8107075a00f2007c00d0d32) (ReplayFast.packedGroup 4 0x2540b486f10d3207e424f80070c4a12cc21783e8800f0acc002841500120034001839f012a05a4378869903f2014c08186bd0d8a08543a082ad0b120fa426f842f02c21dc41d640018dea008c001800d073e001409480010e7e17743a288090b3a21dc03e800709fe1b3c208808b112d0036009800d00121f8416c400d8d1e002e005869d001200341f18698801b002c00880050fda000c0058011001a00541cc8129010a001400c800f002e00743b3801a803b16c42dd84fd066d006e0b08085000604a41cc8009000a101409e8333008a102c272849b08be153c30a818d085a03fa00cc0050052178a00bc0190036238400b40198f5202140018399000a1d9c20785b10b7610f427e80188037021400180050f5e005c2d885bb06b213f431087b4802f1ea404280030fca04f4022400f800600143d3800f0b6100560048005000219f4005869d04b20144004800b0022232c33987ed000900360048052801700543268003072e001424f84b70c62189400b862b0a0e13f435e800b0ebe188419c849b054217fa005c01702da002403d8236800f150c2b380050006002402e804b0069000e003868f0012000c00680091196193400280010cfa00340a780090ce6080c010801b0016219400e82e1063a0efc018401d8ce60084004801b10ca)) (q (ReplayFast.packedGroup 2 0x1c8c3bc40018012001420a809502d2014c001800d0252094c00386870002147c2a081b3019a109a000c009000e1a1c0028415001a000c1cf809502d21bc434c81f9093e014c12986bd0d8a1bd410a86a508da00040b084df0f6a0fa402a83ef00dd000601180010a9205d2003c005082a00240068003073e) (ReplayFast.packedGroup 1 0x5868f000a1054004825300020ecc34e40018012001420a8095001a000c00086730fc6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295018 : (runProg 6 (evenMask 217) (s2295018,get4 s2295018 0) p2295018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h60 h64 h66 h73 h90 h113 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have good : Claims4 f s2295018 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1232,Z2483,Z3820⟩,⟨Z447,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2883 u64 64),Z4105⟩,⟨(R u7 Z720 7),Z2023,Z3351,(R u7 Z720 7)⟩,⟨(R (R Z1019 u82 82) u83 83),Z2299,Z3617,(R (R Z1019 u82 82) u83 83)⟩⟩,⟨⟨Z159,(R u90 Z1431 90),Z2692,Z3866⟩,⟨(R u27 Z512 27),(R u50 Z1732 50),(R u57 Z3110 57),(R u27 Z512 27)⟩,⟨Z765,(R u57 Z2067 57),Z3433,Z765⟩,⟨Z1099,Z2346,Z3674,Z1099⟩⟩,⟨⟨Z293,(R (R Z1497 u85 85) u125 125),Z2767,Z3940⟩,⟨Z595,Z1857,(R (R (R Z3206 u122 122) u125 125) u128 128),Z595⟩,⟨Z791,(R Z2165 u105 105),Z3508,Z791⟩,⟨(R u71 Z1165 71),Z2371,Z3719,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z361 71),(R u90 Z1545 90),Z2810,Z3990⟩,⟨Z652,(R u37 Z1911 37),Z3320,Z652⟩,⟨(R u50 Z880 50),Z2250,Z3547,(R u50 Z880 50)⟩,⟨Z1201,Z2411,Z3764,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u90 (R (R Z1335 u82 82) u89 89) 90),(R Z2487 u128 128),Z3826⟩,⟨Z458,(R Z1654 u128 128),Z2889,Z4112⟩,⟨(R u71 Z739 71),Z2029,Z3382,(R u71 Z739 71)⟩,⟨Z1025,(R (R Z2325 u105 105) u125 125),Z3644,Z1025⟩⟩,⟨⟨Z184,(R (R Z1445 u91 91) u124 124),(R u37 Z2710 37),Z3875⟩,⟨(R (R (R Z545 u67 67) u73 73) u91 91),Z1765,(R u57 Z3117 57),(R (R (R Z545 u67 67) u73 73) u91 91)⟩,⟨Z771,(R u57 Z2080 57),Z3443,Z771⟩,⟨(R Z1126 u85 85),Z2351,Z3690,(R Z1126 u85 85)⟩⟩,⟨⟨(R u7 Z305 7),Z1529,(R u50 Z2772 50),Z3948⟩,⟨Z599,Z1866,(R (R Z3210 u122 122) u128 128),Z599⟩,⟨Z797,(R Z2169 u122 122),Z3514,Z797⟩,⟨Z1184,Z2380,Z3733,Z1184⟩⟩,⟨⟨(R u71 Z366 71),Z1588,(R u51 Z2817 51),Z4005⟩,⟨(R Z673 u30 30),(R u101 Z1932 101),Z3324,(R Z673 u30 30)⟩,⟨(R u51 (R u27 Z926 27) 51),Z2256,Z3575,(R u51 (R u27 Z926 27) 51)⟩,⟨Z1209,Z2420,Z3780,Z1209⟩⟩⟩,⟨⟨⟨Z61,(R (R u90 (R (R Z1339 u82 82) u89 89) 90) u122 122),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3830⟩,⟨(R u90 Z482 90),(R Z1658 u128 128),(R Z2909 u128 128),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u71 Z746 71),(R Z2034 u39 39),Z3388,(R u71 Z746 71)⟩,⟨(R (R Z1049 u5 5) u17 17),Z2333,Z3653,(R (R Z1049 u5 5) u17 17)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1470 u30 30) u31 31),(R u50 Z2754 50),Z3879⟩,⟨(R (R Z569 u28 28) u44 44),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3158,(R (R Z569 u28 28) u44 44)⟩,⟨Z776,(R (R Z2138 u44 44) u58 58),Z3452,Z776⟩,⟨(R u7 Z1132 7),Z2359,Z3707,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1534,Z2795,Z3961⟩,⟨Z618,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z3234 u31 31) u59 59) u64 64),Z618⟩,⟨Z801,(R (R Z2193 u44 44) u59 59),Z3524,Z801⟩,⟨Z1193,Z2389,Z3753,Z1193⟩⟩,⟨⟨Z386,(R Z1600 u91 91),Z2841,Z4050⟩,⟨Z694,(R u101 Z1937 101),Z3331,Z694⟩,⟨(R (R Z992 u28 28) u52 52),Z2264,Z3589,(R (R Z992 u28 28) u52 52)⟩,⟨Z1219,(R (R Z2458 u44 44) u64 64),Z3786,Z1219⟩⟩⟩,⟨⟨⟨Z154,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3840⟩,⟨Z497,(R u50 Z1726 50),(R u57 Z2925 57),(R (R Z4162 u60 60) u124 124)⟩,⟨Z758,Z2055,Z3424,Z758⟩,⟨Z1082,Z2342,Z3663,Z1082⟩⟩,⟨⟨Z264,Z1476,Z2762,Z3883⟩,⟨Z583,(R (R Z1839 u44 44) u52 52),(R (R Z3183 u30 30) u58 58),Z583⟩,⟨Z785,(R (R Z2143 u44 44) u58 58),Z3465,Z785⟩,⟨(R u7 Z1145 7),Z2367,Z3713,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1541,(R (R Z2804 u114 114) u117 117),(R (R Z3977 u60 60) u124 124)⟩,⟨Z635,(R u37 Z1906 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z635⟩,⟨Z805,(R Z2218 u105 105),Z3531,Z805⟩,⟨Z1197,(R Z2404 u39 39),Z3758,Z1197⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2862,Z4072⟩,⟨Z705,(R u101 Z1941 101),Z3337,Z705⟩,⟨(R (R Z996 u28 28) u52 52),Z2276,Z3613,(R (R Z996 u28 28) u52 52)⟩,⟨Z1223,Z2468,Z3792,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R u57 (R u27 Z1248 27) 57),(R Z2484 u128 128),Z3823⟩,⟨Z451,Z1638,(R (R Z2885 u52 52) u64 64),Z4107⟩,⟨(R u7 Z723 7),Z2025,Z3353,(R u7 Z723 7)⟩,⟨(R (R Z1020 u82 82) u83 83),(R u101 Z2304 101),Z3618,(R (R Z1020 u82 82) u83 83)⟩⟩,⟨⟨Z161,(R u90 Z1432 90),(R (R (R Z2694 u114 114) u115 115) u124 124),Z3868⟩,⟨(R Z515 u3 3),Z1749,(R u57 Z3111 57),(R Z515 u3 3)⟩,⟨Z768,(R u57 Z2070 57),Z3434,Z768⟩,⟨(R Z1102 u30 30),Z2347,Z3675,(R Z1102 u30 30)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z1498 u85 85) u89 89) u125 125),Z2768,Z3941⟩,⟨Z596,Z1860,(R (R (R Z3207 u122 122) u125 125) u128 128),Z596⟩,⟨Z794,(R (R Z2166 u105 105) u122 122),Z3509,Z794⟩,⟨(R u71 Z1175 71),Z2372,Z3721,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1581,(R u51 Z2811 51),Z3992⟩,⟨Z659,(R u37 Z1913 37),Z3321,Z659⟩,⟨(R u50 Z883 50),Z2251,Z3550,(R u50 Z883 50)⟩,⟨Z1202,Z2414,Z3775,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u90 (R (R Z1336 u82 82) u89 89) 90) u122 122),(R u50 Z2560 50),Z3827⟩,⟨(R Z461 u26 26),(R Z1655 u128 128),(R Z2906 u128 128),Z4133⟩,⟨(R u71 Z740 71),Z2030,Z3384,(R u71 Z740 71)⟩,⟨Z1032,Z2329,Z3645,Z1032⟩⟩,⟨⟨Z186,Z1447,(R u37 Z2716 37),Z3876⟩,⟨Z546,(R u51 Z1773 51),(R u57 Z3118 57),Z546⟩,⟨Z772,(R Z2086 u33 33),Z3445,Z772⟩,⟨(R (R Z1127 u82 82) u85 85),Z2353,Z3691,(R (R Z1127 u82 82) u85 85)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u90 Z1531 90),Z2773,Z3956⟩,⟨Z602,Z1869,Z3211,Z602⟩,⟨Z798,Z2170,Z3515,Z798⟩,⟨Z1187,Z2382,Z3743,Z1187⟩⟩,⟨⟨(R u71 Z367 71),Z1589,Z2821,Z4008⟩,⟨(R Z675 u30 30),(R u101 Z1933 101),Z3325,(R Z675 u30 30)⟩,⟨(R u51 (R u27 Z935 27) 51),Z2258,Z3577,(R u51 (R u27 Z935 27) 51)⟩,⟨Z1210,(R Z2430 u103 103),Z3782,Z1210⟩⟩⟩,⟨⟨⟨Z141,(R u27 Z1355 27),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3833⟩,⟨(R u90 Z485 90),Z1712,(R Z2910 u128 128),Z4149⟩,⟨(R u71 Z748 71),Z2048,Z3390,(R u71 Z748 71)⟩,⟨Z1076,Z2335,Z3654,Z1076⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1471 u30 30) u31 31),Z2755,Z3880⟩,⟨(R (R Z570 u28 28) u44 44),Z1818,(R (R Z3179 u58 58) u64 64),(R (R Z570 u28 28) u44 44)⟩,⟨Z777,(R (R Z2140 u44 44) u58 58),Z3454,Z777⟩,⟨(R u7 Z1135 7),Z2361,Z3708,(R u7 Z1135 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u90 Z1537 90),Z2799,Z3964⟩,⟨(R Z621 u5 5),(R u101 Z1891 101),(R (R (R Z3236 u31 31) u59 59) u64 64),(R Z621 u5 5)⟩,⟨Z802,(R (R Z2194 u44 44) u59 59),Z3525,Z802⟩,⟨Z1194,Z2392,Z3754,Z1194⟩⟩,⟨⟨(R u1 Z389 1),(R Z1605 u91 91),(R (R (R Z2855 u103 103) u115 115) u117 117),(R (R Z4062 u60 60) u124 124)⟩,⟨Z701,(R u101 Z1938 101),Z3333,Z701⟩,⟨(R Z993 u52 52),Z2267,Z3591,(R Z993 u52 52)⟩,⟨Z1220,(R (R Z2461 u44 44) u64 64),Z3787,Z1220⟩⟩⟩,⟨⟨⟨Z155,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3841⟩,⟨(R u27 Z499 27),(R u50 Z1728 50),(R u57 Z2928 57),Z4163⟩,⟨Z759,Z2056,Z3425,Z759⟩,⟨Z1083,Z2343,Z3665,Z1083⟩⟩,⟨⟨Z267,(R (R Z1494 u85 85) u89 89),(R u50 Z2764 50),Z3884⟩,⟨Z588,(R (R Z1842 u44 44) u52 52),(R (R (R Z3184 u30 30) u58 58) u64 64),Z588⟩,⟨Z787,Z2156,Z3467,Z787⟩,⟨(R u7 Z1148 7),Z2368,Z3715,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1542,Z2806,Z3980⟩,⟨(R (R Z646 u69 69) u73 73),(R u37 Z1907 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z646 u69 69) u73 73)⟩,⟨Z806,(R (R Z2219 u105 105) u123 123),Z3534,Z806⟩,⟨Z1198,(R Z2406 u39 39),Z3759,Z1198⟩⟩,⟨⟨Z440,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z2880 u52 52) u64 64),Z4075⟩,⟨(R u7 Z710 7),Z1957,Z3338,(R u7 Z710 7)⟩,⟨Z1013,(R u37 Z2278 37),Z3614,Z1013⟩,⟨Z1225,Z2470,Z3801,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u57 (R u27 Z1251 27) 57),(R Z2485 u128 128),Z3824⟩,⟨Z453,Z1644,Z2886,Z4110⟩,⟨(R Z728 u31 31),Z2026,Z3359,(R Z728 u31 31)⟩,⟨(R Z1021 u83 83),(R u101 Z2311 101),Z3619,(R Z1021 u83 83)⟩⟩,⟨⟨(R Z163 u3 3),(R u90 Z1434 90),(R (R (R Z2697 u114 114) u115 115) u124 124),Z3873⟩,⟨Z526,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z3112 57),Z526⟩,⟨Z769,(R u57 Z2074 57),Z3437,Z769⟩,⟨(R (R Z1123 u82 82) u85 85),Z2348,Z3677,(R (R Z1123 u82 82) u85 85)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u90 Z1527 90),(R u50 Z2770 50),Z3944⟩,⟨Z597,Z1862,(R (R Z3208 u125 125) u128 128),Z597⟩,⟨Z795,(R (R Z2167 u105 105) u122 122),Z3510,Z795⟩,⟨Z1182,Z2374,Z3722,Z1182⟩⟩,⟨⟨(R u71 Z363 71),Z1582,(R u51 Z2813 51),(R (R Z3996 u60 60) u124 124)⟩,⟨Z665,(R u37 Z1915 37),Z3322,Z665⟩,⟨(R (R Z885 u17 17) u26 26),Z2253,Z3572,(R (R Z885 u17 17) u26 26)⟩,⟨Z1205,Z2415,Z3776,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3828⟩,⟨(R u90 Z478 90),(R Z1656 u128 128),(R Z2907 u128 128),Z4136⟩,⟨(R u71 Z742 71),Z2031,Z3385,(R u71 Z742 71)⟩,⟨(R (R Z1044 u5 5) u17 17),Z2330,Z3647,(R (R Z1044 u5 5) u17 17)⟩⟩,⟨⟨Z187,Z1467,(R Z2722 u49 49),Z3877⟩,⟨Z547,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z3123 57),Z547⟩,⟨Z774,Z2117,Z3446,Z774⟩,⟨(R Z1128 u82 82),Z2356,Z3696,(R Z1128 u82 82)⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1532 90),Z2793,(R (R Z3957 u60 60) u124 124)⟩,⟨Z605,Z1870,(R (R Z3232 u59 59) u64 64),Z605⟩,⟨Z799,Z2188,Z3519,Z799⟩,⟨Z1189,Z2385,Z3746,Z1189⟩⟩,⟨⟨(R u71 Z368 71),Z1594,(R u51 Z2824 51),Z4010⟩,⟨(R Z677 u30 30),(R u101 Z1934 101),Z3327,(R Z677 u30 30)⟩,⟨Z970,Z2260,Z3578,Z970⟩,⟨Z1213,(R Z2434 u103 103),Z3783,Z1213⟩⟩⟩,⟨⟨⟨Z152,(R (R (R u27 Z1362 27) u28 28) u31 31),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3835⟩,⟨Z493,Z1723,(R Z2911 u128 128),(R (R Z4150 u60 60) u124 124)⟩,⟨(R u71 Z749 71),Z2051,Z3395,(R u71 Z749 71)⟩,⟨Z1077,Z2340,Z3656,Z1077⟩⟩,⟨⟨Z247,(R Z1472 u30 30),(R u50 Z2758 50),Z3881⟩,⟨(R (R Z571 u28 28) u44 44),Z1825,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z571 u28 28) u44 44)⟩,⟨Z778,(R (R Z2141 u44 44) u58 58),Z3455,Z778⟩,⟨(R u7 Z1139 7),Z2365,Z3710,(R u7 Z1139 7)⟩⟩,⟨⟨Z334,(R u90 Z1538 90),(R (R Z2800 u114 114) u117 117),Z3965⟩,⟨(R Z625 u5 5),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R Z3237 u31 31) u59 59),(R Z625 u5 5)⟩,⟨Z803,(R (R Z2195 u44 44) u59 59),Z3528,Z803⟩,⟨Z1195,Z2394,Z3756,Z1195⟩⟩,⟨⟨(R u1 Z392 1),Z1606,(R (R (R Z2858 u103 103) u115 115) u117 117),Z4067⟩,⟨Z702,(R u101 Z1939 101),Z3335,Z702⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2273 u124 124),Z3593,(R (R Z994 u28 28) u52 52)⟩,⟨Z1221,Z2462,Z3789,Z1221⟩⟩⟩,⟨⟨⟨Z156,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3854⟩,⟨(R u27 Z503 27),(R u50 Z1729 50),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R (R Z4165 u60 60) u124 124)⟩,⟨Z761,Z2057,Z3427,Z761⟩,⟨Z1089,Z2344,Z3666,Z1089⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1495 u85 85) u89 89) u125 125),(R u50 Z2765 50),Z3885⟩,⟨Z591,(R (R Z1844 u44 44) u52 52),Z3204,Z591⟩,⟨Z788,Z2161,Z3469,Z788⟩,⟨(R Z1151 u31 31),Z2369,Z3716,(R Z1151 u31 31)⟩⟩,⟨⟨(R u7 Z344 7),(R u90 Z1543 90),(R u51 Z2807 51),Z3984⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1909 37),(R (R Z3262 u123 123) u128 128),(R (R Z647 u69 69) u73 73)⟩,⟨Z876,(R (R Z2220 u105 105) u123 123),Z3536,Z876⟩,⟨Z1199,(R Z2408 u39 39),Z3762,Z1199⟩⟩,⟨⟨Z441,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u7 Z714 7),Z2011,Z3339,(R u7 Z714 7)⟩,⟨(R (R Z1017 u82 82) u83 83),(R u37 Z2285 37),Z3615,(R (R Z1017 u82 82) u83 83)⟩,⟨Z1226,Z2472,Z3808,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u57 Z1254 57),(R Z2486 u128 128),Z3825⟩,⟨Z455,Z1646,Z2888,(R (R Z4111 u60 60) u124 124)⟩,⟨(R u71 Z733 71),Z2028,Z3375,(R u71 Z733 71)⟩,⟨(R Z1022 u82 82),(R u101 Z2317 101),Z3620,(R Z1022 u82 82)⟩⟩,⟨⟨(R Z164 u3 3),Z1437,(R u37 Z2703 37),Z3874⟩,⟨(R (R (R Z540 u67 67) u73 73) u91 91),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3116 57),(R (R (R Z540 u67 67) u73 73) u91 91)⟩,⟨Z770,(R u57 Z2076 57),Z3439,Z770⟩,⟨(R (R Z1124 u82 82) u85 85),Z2349,Z3689,(R (R Z1124 u82 82) u85 85)⟩⟩,⟨⟨(R u7 Z304 7),Z1528,(R u50 Z2771 50),Z3945⟩,⟨Z598,Z1865,(R (R Z3209 u122 122) u125 125),Z598⟩,⟨Z796,(R (R Z2168 u105 105) u122 122),Z3512,Z796⟩,⟨Z1183,Z2375,Z3724,Z1183⟩⟩,⟨⟨(R u71 Z365 71),Z1583,Z2815,Z4002⟩,⟨Z670,Z1931,Z3323,Z670⟩,⟨(R u27 Z922 27),Z2254,Z3574,(R u27 Z922 27)⟩,⟨Z1206,Z2418,Z3778,Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u90 (R (R Z1338 u82 82) u89 89) 90) u122 122),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3829⟩,⟨Z479,(R Z1657 u128 128),Z2908,(R (R Z4137 u60 60) u124 124)⟩,⟨(R u71 Z745 71),(R Z2033 u39 39),Z3386,(R u71 Z745 71)⟩,⟨(R (R Z1046 u5 5) u17 17),Z2332,Z3651,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1469 u30 30) u31 31),Z2753,Z3878⟩,⟨(R Z567 u28 28),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R u57 Z3124 57),(R Z567 u28 28)⟩,⟨Z775,Z2126,Z3449,Z775⟩,⟨Z1129,Z2358,Z3703,Z1129⟩⟩,⟨⟨(R u71 Z321 71),(R u90 Z1533 90),Z2794,Z3958⟩,⟨Z609,(R u37 Z1885 37),(R (R (R Z3233 u31 31) u59 59) u64 64),Z609⟩,⟨Z800,(R (R Z2191 u44 44) u59 59),Z3521,Z800⟩,⟨Z1191,Z2388,Z3752,Z1191⟩⟩,⟨⟨(R u71 Z369 71),Z1595,(R Z2830 u39 39),(R (R Z4014 u60 60) u124 124)⟩,⟨(R Z678 u30 30),(R u101 Z1936 101),Z3328,(R Z678 u30 30)⟩,⟨Z982,Z2262,Z3579,Z982⟩,⟨Z1217,Z2435,Z3784,Z1217⟩⟩⟩,⟨⟨⟨Z153,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u51 Z2613 51),Z3837⟩,⟨(R u27 Z496 27),(R u50 Z1724 50),(R u57 Z2924 57),Z4151⟩,⟨(R u71 Z751 71),Z2054,Z3413,(R u71 Z751 71)⟩,⟨Z1080,Z2341,Z3660,Z1080⟩⟩,⟨⟨Z261,(R Z1473 u31 31),(R u50 Z2760 50),Z3882⟩,⟨(R (R Z572 u28 28) u44 44),Z1831,(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R Z572 u28 28) u44 44)⟩,⟨Z780,(R Z2142 u58 58),Z3458,Z780⟩,⟨(R u7 Z1141 7),Z2366,Z3712,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u90 Z1539 90),(R (R Z2802 u114 114) u117 117),Z3973⟩,⟨Z628,Z1905,(R (R (R Z3258 u123 123) u125 125) u128 128),Z628⟩,⟨Z804,(R (R Z2217 u105 105) u123 123),Z3530,Z804⟩,⟨Z1196,Z2401,Z3757,Z1196⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z1627 u28 28) u30 30) u31 31),Z2859,Z4070⟩,⟨Z704,(R u101 Z1940 101),Z3336,Z704⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2274 u124 124),Z3596,(R (R Z995 u28 28) u52 52)⟩,⟨Z1222,Z2465,Z3791,Z1222⟩⟩⟩,⟨⟨⟨Z158,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3861⟩,⟨(R u27 Z509 27),Z1730,(R u57 Z3106 57),(R (R Z4166 u60 60) u124 124)⟩,⟨Z764,(R Z2060 u103 103),Z3432,Z764⟩,⟨(R Z1097 u30 30),Z2345,Z3670,(R Z1097 u30 30)⟩⟩,⟨⟨Z287,(R (R Z1496 u89 89) u125 125),(R u50 Z2766 50),Z3886⟩,⟨Z593,Z1852,(R (R (R Z3205 u122 122) u125 125) u128 128),Z593⟩,⟨Z790,(R (R Z2164 u105 105) u122 122),Z3495,Z790⟩,⟨(R u71 Z1163 71),Z2370,Z3718,(R u71 Z1163 71)⟩⟩,⟨⟨Z360,(R u90 Z1544 90),Z2808,Z3987⟩,⟨(R (R Z651 u69 69) u73 73),(R u37 Z1910 37),Z3319,(R (R Z651 u69 69) u73 73)⟩,⟨(R u50 Z877 50),(R (R Z2222 u105 105) u123 123),Z3545,(R u50 Z877 50)⟩,⟨Z1200,Z2409,Z3763,Z1200⟩⟩,⟨⟨Z444,(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z2882 u52 52),Z4077⟩,⟨(R u7 Z716 7),Z2022,Z3341,(R u7 Z716 7)⟩,⟨(R (R Z1018 u82 82) u83 83),(R u37 Z2291 37),Z3616,(R (R Z1018 u82 82) u83 83)⟩,⟨Z1228,(R Z2482 u128 128),Z3809,Z1228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295018 ok2295018)
