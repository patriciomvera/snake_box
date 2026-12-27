import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2251000 : Store4 := (node (node (node (node (node (lf 155653) (lf 1477224663142154308) (lf 140754468946156) (lf 15033172008)) (node (lf 84022336846697872777953286) (lf 1744981) (lf 3277089) (lf 13422420040)) (node (lf 106113677893777) (lf 139103322218715) (lf 3391829) (lf 106113677893777)) (node (lf 1564735) (lf 68726792478821) (lf 3408255) (lf 1564735))) (node (node (lf 40134926082057) (lf 1925339) (lf 141303889002688) (lf 1884204)) (node (lf 14563877015) (lf 9076798002144061571270) (lf 3391789) (lf 1884239)) (node (lf 1342104577880981547) (lf 53332690001951) (lf 3211615) (lf 1342104577880981547)) (node (lf 4228309023) (lf 7449960495) (lf 15033171975) (lf 4228309023))) (node (node (lf 1695889) (lf 15906480269) (lf 3227913) (lf 105565599039546)) (node (lf 2214846491) (lf 123709622493385) (lf 3375425) (lf 138552827412566)) (node (lf 3691405331) (lf 141302345490641) (lf 3506533) (lf 3691405331)) (node (lf 175926223011872) (lf 16779231442) (lf 117657945423896) (lf 175926223011872))) (node (node (lf 3422740499) (lf 6510223433) (lf 3211543) (lf 116561118134336)) (node (lf 14966579351) (lf 14832853147) (lf 3424585) (lf 14966579351)) (node (lf 34638710399003) (lf 135255501365446) (lf 3424633) (lf 34638710399003)) (node (lf 46734412128261) (lf 140754200477912) (lf 14362574934) (lf 46734412128261)))) (node (node (node (lf 1170973287317045253) (lf 128107668906183) (lf 7449862207) (lf 16912449576)) (node (lf 118209782210711) (lf 186922681647172) (lf 3260711) (lf 123158724870216)) (node (lf 123708011454609) (lf 139103322218709) (lf 3539285) (lf 123708011454609)) (node (lf 4362592315) (lf 7315693645) (lf 3539327) (lf 4362592315))) (node (node (lf 1155085) (lf 6241787981) (lf 3227907) (lf 105565330604086)) (node (lf 50031738707987) (lf 9076798002144061472918) (lf 3408183) (lf 16912449615)) (node (lf 1351139264859291660) (lf 105784551419033653416149022) (lf 3375457) (lf 1351139264859291660)) (node (lf 106115691372719) (lf 7449976913) (lf 16912449543) (lf 106115691372719))) (node (node (lf 113261375897744) (lf 647239) (lf 3326221) (lf 13893058618)) (node (lf 2080595991) (lf 136904298930377) (lf 3506497) (lf 138553498501216)) (node (lf 34638307581975) (lf 9445746397716005126304) (lf 3375473) (lf 34638307581975)) (node (lf 565315) (lf 16577781975) (lf 136349643374616) (lf 565315))) (node (node (lf 1745049) (lf 101553310987325458780586000) (lf 3375385) (lf 15436611648)) (node (lf 53328528793625) (lf 1810525) (lf 3162443) (lf 53328528793625)) (node (lf 138001528610971) (lf 15638249672) (lf 3539321) (lf 138001528610971)) (node (lf 117111747322053) (lf 16980599003) (lf 16644276344) (lf 117111747322053)))) (node (node (node (lf 581639) (lf 876611) (lf 210014103650366) (lf 548908)) (node (lf 18143619768329) (lf 1761367) (lf 3408169) (lf 138551887888456)) (node (lf 1324087980348203014) (lf 139103053717709) (lf 3473751) (lf 1324087980348203014)) (node (lf 4362592303) (lf 7315497005) (lf 360455) (lf 4362592303))) (node (node (lf 1207006482650996740) (lf 7315497029) (lf 3350935) (lf 13893025846)) (node (lf 120409073885339) (lf 136903762043093) (lf 3522871) (lf 14227898452)) (node (lf 7449468967) (lf 53332690051153) (lf 3490145) (lf 7449468967)) (node (lf 860289795624386718) (lf 24696946768) (lf 100065759117336) (lf 860289795624386718))) (node (node (lf 5435957261) (lf 1695943) (lf 3260687) (lf 12483067962)) (node (lf 6375596055) (lf 8265118743802991411352) (lf 3195205) (lf 16644882552)) (node (lf 1396149973036613654) (lf 1594332548917125186) (lf 3482023) (lf 1396149973036613654)) (node (lf 1613893) (lf 3080313) (lf 12215091254) (lf 1613893))) (node (node (lf 17044108140563) (lf 5839167571) (lf 3490073) (lf 1695811)) (node (lf 53330676293657) (lf 53332555767885) (lf 3293515) (lf 53330676293657)) (node (lf 16778748058) (lf 7449960547) (lf 3391869) (lf 16778748058)) (node (lf 12027664488512300269574) (lf 1135045110511911098) (lf 12482723880) (lf 12027664488512300269574)))) (node (node (node (lf 40134925950981) (lf 1794253) (lf 141303956119745) (lf 14227767340)) (node (lf 153933305790472) (lf 1540282755446259734) (lf 3522857) (lf 15033172047)) (node (lf 162730472685576) (lf 1826911) (lf 3490139) (lf 162730472685576)) (node (lf 4228341815) (lf 15906717900) (lf 13422362631) (lf 4228341815))) (node (node (lf 385055) (lf 14832771277) (lf 3482023) (lf 12214632502)) (node (lf 10537361549) (lf 123709622509721) (lf 3195197) (lf 123159664394326)) (node (lf 16040583343) (lf 1585320401457348688) (lf 3375461) (lf 16040583343)) (node (lf 175926223028284) (lf 203416228479026) (lf 109961363914776) (lf 175926223028284))) (node (node (lf 10035389081661512712200) (lf 53331750395977) (lf 3358995) (lf 12885450816)) (node (lf 10671579287) (lf 6241869851) (lf 3227975) (lf 10671579287)) (node (lf 16510279830) (lf 195720318328900) (lf 3391859) (lf 16510279830)) (node (lf 55531042054213) (lf 3080313) (lf 13423050824) (lf 55531042054213))) (node (node (lf 47830836387863) (lf 5839151123) (lf 3326235) (lf 819267)) (node (lf 10625756967207516225552) (lf 12839366271999406669900) (lf 3211601) (lf 10625756967207516225552)) (node (lf 68723839311917) (lf 1941613) (lf 3506557) (lf 68723839311917)) (node (lf 126458200178887) (lf 208915598770236) (lf 647208) (lf 126458200178887))))) (node (node (node (node (lf 1161964988953313284) (lf 1477220814650114056) (lf 140754468946140) (lf 819240)) (node (lf 84023517438318590189256710) (lf 51132995625029) (lf 3326241) (lf 13893173320)) (node (lf 123708011454621) (lf 123709890977949) (lf 3424597) (lf 123708011454621)) (node (lf 35738356244535) (lf 59930565189677) (lf 3441023) (lf 35738356244535))) (node (node (lf 79791760533807327459983364) (lf 128657491869900) (lf 3162371) (lf 16643981356)) (node (lf 14563942553) (lf 8191327264458147414166) (lf 3457325) (lf 1884367)) (node (lf 1342130966160048171) (lf 6510338079) (lf 3277151) (lf 1342130966160048171)) (node (lf 106115691405495) (lf 909359) (lf 819207) (lf 106115691405495))) (node (node (lf 1433759) (lf 8707854109071898083468) (lf 3326217) (lf 12482797626)) (node (lf 2214846487) (lf 136904298930389) (lf 3408193) (lf 15033204832)) (node (lf 3959840787) (lf 9445746397716005191888) (lf 3539301) (lf 3959840787)) (node (lf 140750441922736) (lf 16712130791) (lf 123155503644696) (lf 140750441922736))) (node (node (lf 10109185075051814371347) (lf 53331750363153) (lf 3227927) (lf 117660629778496)) (node (lf 14966841503) (lf 14967070931) (lf 3457353) (lf 14966841503)) (node (lf 11584834534455804051498) (lf 1108016365787996358) (lf 3449251) (lf 11584834534455804051498)) (node (lf 55531042021381) (lf 136905708339416) (lf 15033663584) (lf 55531042021381)))) (node (node (node (lf 73735) (lf 7969930299079227113608) (lf 25636487262) (lf 12214255660)) (node (lf 100066162573463) (lf 186923151433796) (lf 3309863) (lf 13422592072)) (node (lf 8264866511433774596240) (lf 139103322218701) (lf 3359063) (lf 8264866511433774596240)) (node (lf 35738356211759) (lf 7315693613) (lf 10200743943) (lf 35738356211759))) (node (node (lf 24740152582149) (lf 7315529805) (lf 3252619) (lf 12214362166)) (node (lf 1270046982769172498) (lf 9076798001593970114710) (lf 3424567) (lf 16913129596)) (node (lf 1351139265865949196) (lf 1008928926708908190) (lf 3408225) (lf 1351139265865949196)) (node (lf 106115691372703) (lf 202317522370640) (lf 10470227992) (lf 106115691372703))) (node (node (lf 1187857) (lf 778319) (lf 3162383) (lf 116560715481146)) (node (lf 4228112411) (lf 123709622395033) (lf 3522881) (lf 1884260)) (node (lf 1396149973036711974) (lf 9445746397715736690848) (lf 3408241) (lf 1396149973036711974)) (node (lf 581699) (lf 16577781943) (lf 138548666662936) (lf 581699))) (node (node (lf 1745053) (lf 123709085556937) (lf 3408153) (lf 136352327729216)) (node (lf 53330676293663) (lf 53332555817045) (lf 3195211) (lf 53330676293663)) (node (lf 12752216218) (lf 16644907208) (lf 3187075) (lf 12752216218)) (node (lf 13691846853) (lf 16980598971) (lf 16912711804) (lf 13691846853)))) (node (node (node (lf 1122313) (lf 876635) (lf 141304224751841) (lf 13422362668)) (node (lf 1261025489527685128) (lf 1540282755446358086) (lf 3424553) (lf 14227767375)) (node (lf 162730472685576) (lf 139103053717661) (lf 3490135) (lf 162730472685576)) (node (lf 4362592287) (lf 68726792429613) (lf 12214255623) (lf 4362592287))) (node (node (lf 112710479126669) (lf 5167947789) (lf 3416479) (lf 116560447045686)) (node (lf 119857371906203) (lf 119311441764505) (lf 3359035) (lf 15436775508)) (node (lf 7449600047) (lf 53332690051105) (lf 3514795) (lf 7449600047)) (node (lf 1581121) (lf 811091) (lf 102264782405656) (lf 1581121))) (node (node (lf 2214731785) (lf 1827023) (lf 3293455) (lf 15436562490)) (node (lf 6375858207) (lf 9150593986187708924056) (lf 3227973) (lf 16913318012)) (node (lf 12752183446) (lf 1603340847750594628) (lf 3506545) (lf 12752183446)) (node (lf 46734412161093) (lf 3080313) (lf 12483526714) (lf 46734412161093))) (node (node (lf 30238247673875) (lf 6107603027) (lf 3522841) (lf 14227767363)) (node (lf 53330676293649) (lf 68725987057749) (lf 3342667) (lf 53330676293649)) (node (lf 35738222026797) (lf 7449960491) (lf 3416479) (lf 35738222026797)) (node (lf 127008023060679) (lf 2072701) (lf 12885426216) (lf 127008023060679)))) (node (node (node (lf 22541666230281) (lf 1925325) (lf 141304157634784) (lf 14362001452)) (node (lf 1261025489527685128) (lf 119311441748119) (lf 3195179) (lf 15034081376)) (node (lf 19864559624) (lf 53332690034775) (lf 3178845) (lf 19864559624)) (node (lf 4228341807) (lf 16913375436) (lf 1695751) (lf 4228341807))) (node (node (lf 9961593105864873607174) (lf 15906513101) (lf 3514795) (lf 15436529718)) (node (lf 14832345243) (lf 136903762043081) (lf 3277117) (lf 14362116182)) (node (lf 130854635831471) (lf 1585320401457348640) (lf 3391845) (lf 130854635831471)) (node (lf 1441187619047702560) (lf 2056439) (lf 10201194520) (lf 1441187619047702560))) (node (node (lf 11879587985) (lf 5436448841) (lf 3391763) (lf 109964048269376)) (node (lf 12819095707) (lf 6376087579) (lf 3342663) (lf 12819095707)) (node (lf 135252682399894) (lf 1108016365787996358) (lf 3252619) (lf 135252682399894)) (node (lf 46734143692805) (lf 141303956185305) (lf 1278031) (lf 46734143692805))) (node (node (lf 47832447000599) (lf 14430150867) (lf 3522847) (lf 1884227)) (node (lf 106113677910173) (lf 12839492374438441861196) (lf 3244369) (lf 106113677910173)) (node (lf 1423172670715281452) (lf 7315742821) (lf 3539325) (lf 1423172670715281452)) (node (lf 1646665) (lf 208915598639164) (lf 1695784) (lf 1646665))))) (node (node (node (node (lf 4630585349) (lf 1477224663142154248) (lf 139105000063196) (lf 1884200)) (node (lf 84023517546408279781031942) (lf 1531274456545771588) (lf 3211559) (lf 116561655005256)) (node (lf 123705863905425) (lf 139103053766869) (lf 3473749) (lf 123705863905425)) (node (lf 35738356244527) (lf 68726792478765) (lf 3473791) (lf 35738356244527))) (node (node (lf 110511187435657) (lf 1679437) (lf 3187075) (lf 16912449580)) (node (lf 972865490711134344) (lf 9076798002144061571222) (lf 3522861) (lf 16643981391)) (node (lf 1342130966965370923) (lf 6376087639) (lf 3318163) (lf 1342130966965370923)) (node (lf 106115691405487) (lf 131407344877774) (lf 1884167) (lf 106115691405487))) (node (node (lf 1695903) (lf 1695823) (lf 3178765) (lf 109963645616186)) (node (lf 4228128799) (lf 136903762026697) (lf 3440961) (lf 15436873824)) (node (lf 1499191) (lf 8302034753247350751392) (lf 3359083) (lf 1499191)) (node (lf 140750441922720) (lf 16712130775) (lf 10201366552) (lf 140750441922720))) (node (node (lf 1286297) (lf 5436416017) (lf 3277079) (lf 123158187999296)) (node (lf 1318945) (lf 14967070875) (lf 3490121) (lf 1318945)) (node (lf 11584834534455804051482) (lf 135255904018630) (lf 3473785) (lf 11584834534455804051482)) (node (lf 97926090784102505085681668) (lf 140754200363224) (lf 1278052) (lf 97926090784102505085681668)))) (node (node (node (lf 188423) (lf 8560262138234951729288) (lf 25636487230) (lf 12482723884)) (node (lf 117658348617879) (lf 14832836821) (lf 3326247) (lf 15436677192)) (node (lf 30239724216359) (lf 123709890863261) (lf 3408215) (lf 30239724216359)) (node (lf 35738356211743) (lf 8389501005) (lf 1277959) (lf 35738356211743))) (node (node (lf 42334217707533) (lf 5436448781) (lf 3285391) (lf 109963377180726)) (node (lf 1270064574955216914) (lf 123709622509781) (lf 3473719) (lf 117661971955796)) (node (lf 1433647) (lf 1004422578034032798) (lf 3440993) (lf 1433647)) (node (lf 864796144299262110) (lf 24696963180) (lf 10200875032) (lf 864796144299262110))) (node (node (lf 1140957193) (lf 909391) (lf 3211535) (lf 117660227125306)) (node (lf 6375596059) (lf 136904298930329) (lf 3547567) (lf 16643981412)) (node (lf 1396149973036711958) (lf 9445746396616225063072) (lf 3441009) (lf 1396149973036711958)) (node (lf 680003) (lf 16577650871) (lf 1277992) (lf 680003))) (node (node (lf 14228357272) (lf 123709085524113) (lf 3424537) (lf 138551351017536)) (node (lf 35736342700049) (lf 68725987057755) (lf 3244363) (lf 35736342700049)) (node (lf 16778772667) (lf 7449976939) (lf 3219847) (lf 16778772667)) (node (lf 1630279) (lf 16846250171) (lf 360488) (lf 1630279)))) (node (node (node (lf 22541666164741) (lf 12175328519692063703106) (lf 141304224751809) (lf 647212)) (node (lf 1261025489527685128) (lf 1540282755446358038) (lf 3457321) (lf 14228774996)) (node (lf 19864559654) (lf 139103053652125) (lf 3539287) (lf 19864559654)) (node (lf 34638576148527) (lf 59930162339885) (lf 12482723847) (lf 34638576148527))) (node (node (lf 13691388045) (lf 7315628109) (lf 3424517) (lf 117659958689846)) (node (lf 119859250970779) (lf 123709622509769) (lf 3391803) (lf 136353669906516)) (node (lf 12819243183) (lf 53332689952801) (lf 3539297) (lf 12819243183)) (node (lf 35738356260897) (lf 811059) (lf 105563317338136) (lf 35738356260897))) (node (node (lf 5435957257) (lf 1958095) (lf 3326223) (lf 136351925076026)) (node (lf 86441664369572614550798358) (lf 6376104027) (lf 3293509) (lf 138555109113976)) (node (lf 16510337207) (lf 195720318328930) (lf 3539313) (lf 16510337207)) (node (lf 55530505183301) (lf 3080313) (lf 12886179904) (lf 55530505183301))) (node (node (lf 47830433718291) (lf 5704933395) (lf 3195163) (lf 14362001475)) (node (lf 10625612834976808763408) (lf 68725987057741) (lf 3440973) (lf 10625612834976808763408)) (node (lf 68723839311931) (lf 13355938164705535475754) (lf 3441021) (lf 68723839311931)) (node (lf 117661570236615) (lf 68726792364093) (lf 548904) (lf 117661570236615)))) (node (node (node (lf 40133852274697) (lf 1794255) (lf 141304157634752) (lf 15033172012)) (node (lf 153933775577096) (lf 119311441649815) (lf 3309867) (lf 819279)) (node (lf 32438747504683) (lf 6510338139) (lf 3195229) (lf 32438747504683)) (node (lf 4228341791) (lf 1957999) (lf 14227767303) (lf 4228341791))) (node (node (lf 1302673) (lf 15906480325) (lf 3547567) (lf 136351656640566)) (node (lf 14832378013) (lf 119311441666201) (lf 3309885) (lf 15436791894)) (node (lf 11879694480) (lf 1585320401457250336) (lf 3424613) (lf 11879694480)) (node (lf 1441187619047702560) (lf 2023635) (lf 13892780056) (lf 1441187619047702560))) (node (node (lf 14027202705) (lf 6510223437) (lf 3490067) (lf 12885549120)) (node (lf 14966579355) (lf 12765570287955625000986) (lf 3375433) (lf 14966579355)) (node (lf 1531963) (lf 135255904026855) (lf 3375481) (lf 1531963)) (node (lf 55530236715013) (lf 1153058410315186392) (lf 1695900) (lf 55530236715013))) (node (node (lf 47832446984211) (lf 14698602707) (lf 3178785) (lf 16643981379)) (node (lf 123708011454623) (lf 12839492372788973043788) (lf 3342673) (lf 123708011454623)) (node (lf 1423205656064114732) (lf 8389501035) (lf 3359103) (lf 1423205656064114732)) (node (lf 44535120453701) (lf 1711436585126035516) (lf 14227767336) (lf 44535120453701))))) (node (node (node (node (lf 4630618117) (lf 1477224663142137864) (lf 140754468831452) (lf 16643981352)) (node (lf 118209782161559) (lf 186923151433810) (lf 3227943) (lf 117661166649416)) (node (lf 123708011454617) (lf 139103053766813) (lf 3490133) (lf 123708011454617)) (node (lf 35738356244511) (lf 8389501029) (lf 3506559) (lf 35738356244511))) (node (node (lf 10201727113) (lf 5436448837) (lf 3195139) (lf 102266795671606)) (node (lf 1269787) (lf 9076770979996205891734) (lf 3359031) (lf 16644694136)) (node (lf 1351139265865949226) (lf 6376054815) (lf 3342687) (lf 1351139265865949226)) (node (lf 106115691405471) (lf 131407344681134) (lf 16643981319) (lf 106115691405471))) (node (node (lf 1695919) (lf 663631) (lf 3195149) (lf 12482895930)) (node (lf 6375612447) (lf 136903762026649) (lf 3473729) (lf 136354475212896)) (node (lf 30239992635415) (lf 9445746397716005191840) (lf 3285391) (lf 30239992635415)) (node (lf 140750441808032) (lf 16712130743) (lf 15436283928) (lf 140750441808032))) (node (node (lf 14295474329) (lf 6510223377) (lf 3326231) (lf 12885721152)) (node (lf 35736342749209) (lf 14698569883) (lf 3539273) (lf 35736342749209)) (node (lf 11584834533905444192282) (lf 136904835915977) (lf 3506553) (lf 11584834533905444192282)) (node (lf 97926681079912863791333380) (lf 16980599019) (lf 1884316) (lf 97926681079912863791333380)))) (node (node (node (lf 319495) (lf 745549) (lf 25636356158) (lf 12885426220)) (node (lf 1253401) (lf 990910679573217476) (lf 3375401) (lf 136352864600136)) (node (lf 1324083581899038726) (lf 139103322218653) (lf 3424599) (lf 1324083581899038726)) (node (lf 4362592311) (lf 8389500973) (lf 327687) (lf 4362592311))) (node (node (lf 42334217674757) (lf 6241755205) (lf 3326211) (lf 12214460470)) (node (lf 1270064576834289691) (lf 119311441764553) (lf 3506487) (lf 123159530176596)) (node (lf 4228243495) (lf 1843297) (lf 3473761) (lf 4228243495)) (node (lf 864796144030826654) (lf 24696963152) (lf 10200907800) (lf 864796144030826654))) (node (node (lf 2214731789) (lf 1712335) (lf 3244303) (lf 123157785346106)) (node (lf 4228112407) (lf 136903761928345) (lf 3178821) (lf 16912449636)) (node (lf 1396146124410372118) (lf 7181475939) (lf 3457393) (lf 1396146124410372118)) (node (lf 811075) (lf 2039929) (lf 1277996) (lf 811075))) (node (node (lf 1237015) (lf 1728595) (lf 3473689) (lf 13422362691)) (node (lf 53328528744465) (lf 68725718605909) (lf 3260747) (lf 53328528744465)) (node (lf 137451705688218) (lf 7315742763) (lf 3375485) (lf 137451705688218)) (node (lf 12027628456416746422278) (lf 16846119099) (lf 12214255656) (lf 12027628456416746422278)))) (node (node (node (lf 40133852209157) (lf 1695949) (lf 141304224555201) (lf 1695788)) (node (lf 153933775577110) (lf 1540278906820018198) (lf 3506473) (lf 14362992726)) (node (lf 162730472685576) (lf 8265136760400524181660) (lf 3359067) (lf 162730472685576)) (node (lf 34638576148511) (lf 16913375466) (lf 12885426183) (lf 34638576148511))) (node (node (lf 253969) (lf 100344827939109294114897932) (lf 3449251) (lf 123157516910646)) (node (lf 10805813403) (lf 136904298930391) (lf 3178813) (lf 138552693194836)) (node (lf 16040468655) (lf 53332555735073) (lf 3228003) (lf 16040468655)) (node (lf 1441187619047702560) (lf 679987) (lf 10201096216) (lf 1441187619047702560))) (node (node (lf 5436088337) (lf 1712209) (lf 3457297) (lf 138550948364346)) (node (lf 10805829783) (lf 6241869907) (lf 3211591) (lf 10805829783)) (node (lf 135252682399894) (lf 195719848542276) (lf 3359091) (lf 135252682399894)) (node (lf 42336097181701) (lf 3080313) (lf 1278019) (lf 42336097181701))) (node (node (lf 30238650343447) (lf 6107619411) (lf 3277083) (lf 15033172035)) (node (lf 10625756950164884619280) (lf 68725718556749) (lf 3178833) (lf 10625756950164884619280)) (node (lf 68723570860077) (lf 16040960235) (lf 3473789) (lf 68723570860077)) (node (lf 126457663258823) (lf 208915598770268) (lf 13422362664) (lf 126457663258823)))) (node (node (node (lf 40134926016521) (lf 1925327) (lf 141304157438144) (lf 819244)) (node (lf 10805780631) (lf 118211661586583) (lf 3326251) (lf 1695844)) (node (lf 58827831877675) (lf 6510338135) (lf 3277149) (lf 58827831877675)) (node (lf 4228309039) (lf 909419) (lf 14362001415) (lf 4228309039))) (node (node (lf 1433745) (lf 15906611405) (lf 3383707) (lf 138550679928886)) (node (lf 990879889489084556) (lf 136903762043033) (lf 3350935) (lf 136353804124246)) (node (lf 3959873587) (lf 1585320401323032608) (lf 3457381) (lf 3959873587)) (node (lf 175926223028256) (lf 2056403) (lf 116558433779736) (lf 175926223028256))) (node (node (lf 1812127763) (lf 5436448785) (lf 3522835) (lf 13893107776)) (node (lf 12819095703) (lf 14967087323) (lf 3408201) (lf 12819095703)) (node (lf 34638710399027) (lf 130857454854342) (lf 3408249) (lf 34638710399027)) (node (lf 55531042086981) (lf 140754200477928) (lf 14228357204) (lf 55531042086981))) (node (node (lf 47832447049751) (lf 119861130461395) (lf 3211553) (lf 16912449603)) (node (lf 106113677893785) (lf 12839492374438441812044) (lf 3375445) (lf 106113677893785)) (node (lf 1423205656265465900) (lf 7315742765) (lf 3383707) (lf 1423205656265465900)) (node (lf 44535120437257) (lf 141304224768221) (lf 14362001448) (lf 44535120437257))))))
set_option maxRecDepth 524288 in
private def p2251000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156c24344638ab6118a26cc55b09b1138e2b684ea800715b400144d18ada1472266c56d09a112e62b684b8888f15b4223444b8ad6112a06ac4cd01a9018e26680628933133424c44a5899a1292004c563001113862b184e0877315cc1dc444f8ae6113a25ac57309691166299845888a714cc229447b8a66144a22fc53309c901662a8805888bb15442a7445b8aa2138a1bac57f06e90b762bf82dc88af15fc22b43b98ab20ee21bac54506e90d4629b835085bb145c16e44598a320b7211bc4f5046d0856278821481ab11ec06a406388be018a22bc45900c5114e22e8062889f116c031405988ae016201dc4530075112e225803a886b113c01d4009886a0022402c377074d1f3e00687ce89d3091c274477184aa1dc23eec3c50fb91d8e09f87628223003c0884081801a0202087c00f021d0d460e7835083cf07240f3432984960ca20f2c1c903c9008e005802283e300440f841ef802207ba134c24704d10216006808481070034041477584aa1dd2195c25306550e9612a83a4874f09541d3432d84a60cb23bec0bb0ef91dae129876a900707cc1ad480184e201ec14a47ff86da102a228c4510075109e0f9864c8007109c00147fd83b2080a3fdc2f30dbd1fe62b286ef06b112ce2bf84b28aaf15fc2ab47f787da05b23fac71d0ab910c609182150862127a36fc3d30dbe0fda29dc5730a760d623f9c327064a1ca223ec47d00751fc619c81fd05251fbe01d80f508fb112c2b5847c855300fc01e81b085470a8c1de82a88a8f0f240f982a888a3151c2284363873a0d8a3f6c64f063e193239bc2710e6e0f523f5c271050d1fa60d581a900911f9e285855c8fcb09c414b47e384c20ec23f0c6e107f51f7e037831905490c6e13b831b0525108e2b584230005134e2ad84d28ac315842b1854c8883156c22047378e6e0a1239ec33b0a1f1cf428747dd856e0a92279c4f304291f6e20f83e08fb3026c3c481c08faf0de420247d584c608123e9c27103b20a243a383528fa30bcc14341b7830604fc0db86f70f891f3e03b807308551d96037831905550ff61fe8765050d1f3620c87cb856e0f823e4c3f90f8f1c841d847c580f60532236c56308d911ce04e843d887a11ca226c44d00751f0e06e80b4892b0d9c1ee44398872125227bc03b09ee15ac22541bd8a121bb40de47c187761efe20a83de847308ec11c84068ea304543a884948de31bc408d44938ac6124a3dec725067d1eee08d81bf0de31bc424947b984c203c410381bf0de213823dbc74705111b9e174828a89db13b410a45018dce140429d87a28f6b03c43d9c021023602743d8c4950aa211ba384c7090a011ebe39f84908f5b0ba420347ab87760d823d4c2cf07c51e9e0ec83588f4b03c404b47a386ae1e861d982888f3f076439d479d83b20a2a0abc08702ad1e6e0c081548f330afc1f04797804202723cac2cd07c11e4e01980be8f230c641a4478f82e606e2277c51f085b085421684ee81b3036405a478b80420f643c580988f1b0f6404b878b8ace11c629984708f131bc42364787875e08041ce81ed06c91e1613082048f07021c0ac478187861dbe1b3876e8eff0034007814e89d309741338215006213a42b584448a1715fc285477d85c202ca3bdc3870dc51de603485de8eef063c0dc477580b604dc0244425884a13a410a477384ce0ec23b8c377074e04e40b6476f83e60d823b6c053037d0dc61b6837106a51dae06e82e506551da613882948ecf080c02a82008ecb15d4281c5630a051d8e0cc814c8ec307cc155475f8b7e1d7603585aa89d713ac10a475b8d9205e430e475988ce0854218c43109e51d260d287488afb0c7c207443f887e15f420747578b9a01942d6475584d60d323a9c3c707c510de21b856107a10f9616683e48a7f14fc3a8c3d3087215923a7c1f307920a9a3a6c39307f11d2e26581c0894704ac25183f88e93069c02447478a7e154428247458352054a251c5770aa2128a36ec6dd0a751d0e1d883590e83152c39fc5730a751cf621b852c8e7709c4144470387a61bce37981be8997132c38183d28e73118423ac56d08e912862b984a08e471c8c280449b8ada126a39bc6eb0abd0f9620983e48a7b158c29e44898a8e122239ac70b03711cce1e383e08e631c74294472f8dea123a396c3c505620f82395c199081d129e253857f08d11ca601d8215089a15b4275408d82aa056406f808c8e4f1bfc0e04725899214c629985308ae315c4391c5730a551c8637e854a8e3f1c742a4470b881a1c2c2be471589961c5420744b1887a12c238ec57f0af91c6e1f583c08e33158c2b0471781b2022a38ac43d0b111c4e2c184ab8ac612aa388c5830e1f158c287470d81e206fa385c57f09811c262b9846a8aaf155c1dc470785d20fda382c4db08ab00ec21884548e0710f42b4450783a20a2221dc43b0a0d1c0607881bb07f61bfe26186fd8ae615c237dc2c707c11be603585d88def130437ac57f094d1bce2b086f18ac61312215c0030076109c2b6844c8853000c21584288ddf154429f46ed887a132a375c5730a011ba600182150852156c276443384e20f5c2af84330a020a1a373c4330dcb157c1ea442f800610c421746e387f21b861e986df8ae21b762b9855e8db71914328864b03b20a1236cc07b052d01fe03f8321031a1b5e14a83b70299) (ReplayFast.packedGroup 6 0x2b40b341e18d6a172433584170d8e188c016838b0d99016618e83230e5100be00d80ef013900b609f820d0d4a169c33e835b0dea1c74207840d063a0e7c004c76300e60024015c01b01de099c04e846f00b200b401586e880131d8c03b880b08aa0054279825d05e200bc0f08009046d0d6e352835b0d991f3e04e809700361f3a1adc5490a7213fc24787d306aa12ac1d98583050e103c19883b08053009c1ad802888af09d403984568fa70d640e481e310161d5600d811a8a6709d4143435b8332051428e835b0cca1f4c09f85330f8a198c15b834d068e15fc12b831907621c7c2074533895a12ac22e8583081e0c641a482570eaa101a1adc60f0a6604fc1ad47d3827e1054378860f0a660d6e1ad87c50cc619a43c087b30cb50d6e25784ab08e2160c3cb840f081a196c18f839d0cc6156433481f306ce0d6a299c13f041a19742cb80e901de115429987c50ec6198c2b5866901221e0432d87850236126427345338cba196425684ab08ba160c207840d063a0cd41cf84f307220ec2106c10d0746052c389840c8053051428e85b4804f009c32a85c90c4600a42f44027804e195c31285cb030604fc3c784c10dea1f1436084c508da083415d82b70d2213c4364420d841a172a25ac38b0f4d08360c1813f0f1e130437a87c50e3a08343b184b5081e01cc03b82db015a0ca423c8526841b060c3c784c10dea131423684c30dd603c4299813f0f8a1b4c360820d0d6d1c2e1b382bb07b915162a281be8a671e5c34844eb80de1d8a0dbc25d0e5100a60c1878f09821c7437a8029098d01061e18494806b095c1d84027836e009c10b8041008a087401a80b5017d009e01384eb0b66063c38584130a651c2e201840707ce0fa4111823b048202fc05a80dd069214ce32780f10f6a06fc32284c105761c743f6840e89d704fc0c185330b5e1e3c26086f50e3a1c2c20984ea8e17060c09f840706f21f4a299c027030614cc20985370982131426386f50e3a11b438580290c261874278c0f10f2d00a60c184f1027e1f143b1877f081a103c0398077005114ce0c18403080e0f9c1f485330dea12ac2608583081e0c64111823b069214da299c183027e1f143b1877f029601cc03b810d0a66186c15b861d01e20aec29b8613098a11b43cb45338f1e1304263871d081a00a42074027804e14ca39cc021023514ce2d785b302e604fc0c181b90982131c37a871d08ba14cc275c5c30ec6103c25a80d1063e0c7402f80ad0e72020a013c027082613ac32780f1031e06fc26084c50e3a11b432983c30f2e19141b3840f081a1fb41ce880289d7060c29b84c1098e1bd438e870b09d508361b3820c8e17060c09f87c50ec61dfc0a5840d081e01cc03b810d0052186c3c086208053093425a80a705b602fc056802908ee11d42288521003603b402c8267065113ae0c1853709821bd4275870a8eab0de41d845378f1e1c3430e44eb830604fc3b187c500de13ac30d85370d7113ae40683bf09d60c6420785890dda1e3c3aa480d880a0de43e987df8c26187c3d7c0210f4e1ebc08d47d382e612d40dc80a7098602fc250802902551d5630987b50c3912d60b981b902ca12d4261470b8c321abc29bc1730a6d009e3ef81450806101c1df83bb07ce0fa41ee818f004e1c2c32280210eaa193403d87d3095e11c404c47d3880e0de43e283b50fa619423aac80d101e0386070808a804f0d9c1cc823d04761d5412080bf01b202d43b582a5007a07e4013820a8e17063c0a2870b0dea12ac2608583081e0c641a3880f10220c7c3c7861c90231c3435c480f880e0a9438b80bf04820e62385c13f031e1f143b1806f101a186c0fa86bd02e60d940dc839d0e15203620382a5073208ec120834d0ed602fa3efc64b0c3204fc0b98183080606e41df83bb09821bd438e87c50ec6103c3ef86ac836f05140db480b833204fc3b18809029508360f9809d012e004c037820d0e9e074413782888d030d9c348455180421e120dbc5cd0ba215442d581b70d0217a2404c10d0f9d158e34782d300420d242b1811b09321622403c52306511a062f586810a321752402c6410a3a195a2b9c19509e106de2f4855b0ae60b2415d85d30bc6178407881b68ae7156c2e9813f030606e426086f50f8a178415b85e30a6f03c429b45518aa215ca378c41508261992340c4150ba915fe1bc84068ae717a42ea85eb082a13d22b6c3b10926153226ec021091e13741028207039609240ed87cf021a04622b5c2490e0a07c22a8c5d10ab615422b1c319081d156e2e781730ba515462a885d30bd216ac09f81830372130437a87c50bc21e042f3455987860f1435e45518b9e174c2d585cd0bb205cc0c1854f80421bc40dc45378a6e060c3228021038215163c4809c8a6f06ec26084c50dea11b404b809d002a008400d866f0d02191427887ce8a67104c1a682570b8a14961c583b08a3b105428cc1c50a2f071c09a81b10a2700f409e44f588060eec1f044f1827e04340a544eb85460a941e481f689cb0e1c30144bf827220120fcc25103f107d612881f483ef09440fb41f1849207c20f7c24903dd07c60e581f083df072c0f7449f897e127a246c4bf0919120e25f848288f312fc23c4467897e119a224c4bf0891110e25f8442842b149410a403b8a4a00ea26ac52509a90d462ad8350890f)) (q (ReplayFast.packedGroup 6 0x1e2c130820500ea07c2429c0030a420ca2428c629082e18da427c841023a025a426c0ed037d212e07380d1012d21262718523065210cc117873a908f09cc16a8286908b12fc11d42dd84e60bac18e82dc823b034408e484388961134267800304ea0a1c144822f03cd210606280c7081d20fe23e80f8907b0934125840a8aaf07340e78556907712fc226800304ea0a1c178833309c60e7c20541bd812e027425f802f002a113422884cd047611940de808490730c8c08e481980560dfc1c884e280570ec41d6825d005520560cd87cb874610322b1c28903c6000a11dc83104761e8a1abc83106b208ee0ef84e2837b09d4143828901130bc40f34009801217c4304860701120d5c2f7823b0b5a06f407886010b9a101c20183e707d213fc11c8241069a0d2405f82b701ba0cb227fc5fb044512261e287ca86af022428e85f2847716b420a84130be6180407881bd8ede043a0c1c07b063e2052087c183027e06ec26086f509661c743b1814b02ca103c206807300ee04c416d80ad021e122423b40898bfa16b42b185f1082a104c2f98601011213fc2fb84150be61dbc209860101e202240de860303b20ecc0c485f50bf20d5c11d85408edf05cc2f641bd882a17cc301818903b206f414444ff8bfe0f1c3b7860481130f1c138881b063e161c23d84dd0529002600480890daa18fc32b86b71032172c1e383e107be13fc36746f18de20eba27fc3c710721b2416482b70d221b0401081d904e20a2427f85050e3a116c37782070f4e0ea40aa8181081920e641c883c90330f1c2e5883b0cda107c0c4883f03721314369846d004e206434840278592009a41fc1730c4920ee36785cb08321b2441d883d8d2200840ec880f84c2203a41dc3c7011a0f1c15d83e310730d9c36940d9890e0442044c0090112036241bc68f106b07cc1b2483186f61e4e1a78354897f09cc1758286824f0e7c1bd83ac823b067420740d98c7a1a9c08e866b024e0eec1f383e9044617a4353815502b21fa406c8792824f1014418808d078205540ac84bf053e0d94368411d8caa1ad4366862302e620bc1c584c3098a131c250873f09261174095812706b204541d8822d00a204740f18111090a111c01848338e3e0eb2418c3cb0da120be0c4878e8113002404486330c9616fc2b183c7082a104c33086af01e206240df84c1098a1c74236881b0d5a1acc3b786851033008440c482d86ce194a415c06f02b520a61e383de904f196c1b38668904b0d943514823801a002c04c482183da0d8a40fc191032610d229bc73f09bd0d6e375879c81130224004835b0ac614da40ec43d1031158e1e3840708060f9c1f48399048201b40ac80d9017d14de28e862886b70d6c29b862710260f1c1f082b70576193c322879b09e114de1ad85370ac5206e0c4857c8a6f14dc409481982b201bc04c4813878e02323c8c0f10bc514de0c483c707c20adc15d8537098a11b4249811b0042204c34445638ac618d420183e707d2205c0c482390c161e3c260871d0afa103c3c886368ac7101c1bc81890c1618e43c784c30c761cfc2b187a70c59205e318822289e303c427881be8ac70f14385408988261054004835b0112189c320864f0ac619343f683c709ba205613887a5052a204628584688ac7105420986530c82193c07883c70ede1914278879b037d022620a800906b6022431485630cd11bc629885528ac71bc41e384151022198c2b1879b0af9158e378831f078e158a408c3c7082a1dbc40880210cb520463788415078e1dbc32d82610cce0764407c20709be2036375873f0f45022604483c3078e18ea044c35b101a023404481890826203c262846d02b201bc3d286c489e3131423684f08113104c20a881101120d9c34480f1031206fc262846d1027056403787a49023008408d8439098e0624407c4130a6d02261f1815902aa022414e81ad02720d7a406c4130c6e03c40c481bf0982131438e846d0f2e18ec316876f0afa18d2402c40b0fa71c441494743871609843a1474185d60bc4279457f873a0eb21adc5b106b61d041e383e10fa6170c16485b90b8209c42bf85c490070c643dbc257069115fe0ec857f0f6e1e9a3e9c3df07c20cbc16883670b8d0966131825900b11d061e383e1057616e415b85c304c217142bf83b10e821e9a1adc5b1078e16cc20a84130b6a170c0c4835b0b820c7c20785638b0e11ec3b484dd80de05621adc4130b860f1c2e3876f0b72098414885bb0b1616dc2e281d90476154c2a0858707620ebc3d1836d07120e8c282845b081e081c00f805884770764130845f087608043ce87a303e20bac178853909ae1c74206802b873e138a014c1ed0401009e1b383e28013009c01486b70b96195c004802a846f10d426c81ee83c313842a6416783b21e8a015c66d028a1462004c6d50cda04fc0cc820d08321b24354867f0b5218940b387c50ec61b0436980730f021a4413081e10e3a103c206831d073e0024015839100b10786234802f09b9059e354867f0b5212b425784ab08ba11c42c1802f081e10341cf8059072209741d84029804e051401488050ca900b61b3835c8053009c014819903c21ad42e4802d0d8e1a9c09f8403080e0f9c1f4822304760d241a683190ac6103c15a85830d7e12ac3e2402d8c4615fc01641238076114424e84770246) (q (ReplayFast.packedGroup 6 0x163c2fc83cf102a06244278421081e0cbc28d876d10f9057e3eb877281130e4400480890cae057c1a044f790ba10a21a3c14b101205321a0c5cb0d6e0f642b4843d0aba1c741a0819d023a20e4420840f0d92026c18c832700420d1c36082b50d210d0635485a907b2157438e881510761144291844d0cda157c375834110b610ce0c081c486830f642ae871d102a1aa441d855f0e7e1bac2b4843d0cfe10ca11dc0ed08690616415809a82bf002404486b70b96195c0c383d90abe1bac2b4843d0aba1c74354867f0b5221fc40a818911020f642b4843d10fe061c2af873f0dd61bb40788341030a12fc381809d02be113400a823b0aad0616078818488cb006c20dc11102310e4600480890b961adc32b862509ee221c2d4867f0d520f642ae85690932157c375873f0aca1174422843d0e3a0f3c1c8841b102a20ec197844b08aa1194267837f09e609cc144883f10ba1e5c0f3486b87420eb2422c38b075a1ce408a811b06b204c400d81df089a21141124391872221aa443c3d9109f15a421e855d0e3a213a43dc197029921e641883570712138a43bc11102291a4e197841a80e301c43c644f7879e06cc20e4225875a0ec4098812f89ee09a2044c0090112192c2df88770b7e101c1bc86930b3a100c1dd83e707d204bc11282390d62221c1e986af0aba15a42af83490e3a126439f8319102a046c39c8359081e005400d81e5033a21e243bc64b10ee10141f383e9025e08941dd864b0c3221ec33084170d5e1ac4443c3d90aba1c742b2845d0ad2126437a88150d2619cc2ce81270236005400d880b00b218cc3cd840e90ef21dc3584885907200aa43dc4cb105d21de1bc86930b3a0f4c2ae85690abe159438e86ed09321cfc22e8619105e198443b8359082e1abc41c83b10e72217412e826703ca21e62698434825f1a541114089801204bc04485b307a615742b485650e3a126422e840310f608942e2812710ee100c1f383bb080e0de42dd858b0b6e0e641d8811b10f208e402a840f063201641a485c2811304bc00480890c92100c1dd83e707d2088c1ea856508ba157c39f856909321574285840704720de432883ad0e720d54329839d0c8a0ecc1ae836503da07cc104864d069a1fb41494877833621842064803806204a2293c3b11006103a044c3d90aba1c7441e8569087a213c411881510761154293844d0abe1bac2b2845d0112216c0c4840706f2119242dc1bd107a103c206884706520e7c138885a88cb208c22a84fd076221a4134883f0f2d02261ec855d0e3a20542b4843d109e20f441d855f0dd606f439f808901e211921a0c0f10e9504be0048341025d20660d0819f089904be2d988770c82105c327812f07aa157c37584bf0ad210f4017856508ba157438e840d07462064441c323081d206632386430b2a19240158379080a0f9c1f4840d081e088c1cf822500b104be32084170c9e0f542af86eb097e15a421e802f0aca117424c8883103204bc08a48198c82105c32786470c86165422688190c19220e07480cf0f1921de2d983d50ad210f443f855f0dd6157438e81b30c8e16541e78421065e21dc38180e7081e10341d1851a9103146c207487787aa15a421e887f0aca11742af86eb0932191c2ca88770c1a0e2c328487783220ec4434887690ff006c43ec0ed013921de0c9845509fa21d639c8268868300241a0887510ed21ee2de83e707d2088a43bc5b5082e170c1e8855f0dd612fc43b4879830206640aa85b090ef16d420b85c307a2157438e8839102a159422e85bb0b1616dc01585af07161712015c3b10056099c2264875836616ec2c583cf08420f4c197855d0e3a20540c483d30ad21bb42ae871d037e2104207855f0dd6126428d876d0235215e423828710b2215a439c3a109d921c6175833a90df0034005809a86830d04004486788e2219a436c247049a0eba0c3c18701ce1c0a435c3b110d308a4113828a90cf159c1e94865886e14b2431c3af10c304c408a4185830a06fa42fc24704960cf242ec0150235216e42c84e290930974178833886830f542ae85690abe1c74376843d0dd6208c42781bd068206cc0c4840f081a2134423884890b30a1c117828890af10b428f82fa8a37211c22584510a36148c19482710e760a1c11782fa909320f41e78815073e10842268451065e21221a0c34110770f542b4801b0fff126408d434187aa157c37581bd0aba1c742b4843d109e208c41e86f5102a1ffc41d878d0f2e027400980151016214422681bd079e215c21080030cb601bc13a80750512198c0e882b50cd207cc10583410545215e0de841700de000c0ac8075079a1ae241dc3d50aba1c742b4843d109e20f44118815107d1ffe1ea855d0e3a20542af86eb037a15a421e884f107a1cfc219c465011106f60e681c90511022604e80150f2e208c22584cf089a1bd4422880b037a10cc044873a88cb0f542af86eb097e15a421e88230aba1c74427883d102a113423a844b096e159422e84b30ffe0edc0e68275103202b40bf816503320f542b4843d1046157438e884f107a20542b2845d0abe1bac22687ff039a09d4138845108ca021404c801510751ffe25f883d050e0a241788337066607241d887ff09c521560c281b88aaf0f542af86eb0aba155c2b4843d1046159c22f844d086a210c00184d90042) (ReplayFast.packedGroup 6 0x147439d864c8f331054459451d882a0f1428e87990b65147628e85f08a7719242038401060e0c54454451d882a1474313873305760ac4322864b1132193c32881d90e86183228ec3c5082a05141f0872d0576192c32285d3082a22e428e840701ca0de43cb865108d6076429d48b9882a19241748307062a088c1f3840106f2227432848b5882a22d245bc6eb0a1922d645783de91670f84457c3c30ca522ae2a0843b0e75226644c865308260f0c1ef48999156192c32984130ca21224326827107860d9c1f086450be20b340ec85b30042204c44c48ab9156104c1618309115d22c63d3888a915f100c32483bf07d20f9c147823d044522ae20988aa915b09c414086da91571924200840707d20f9c185822291530f9c11148a785860f82444c401080e0f9c44448a580d2192a408c2951022025a444c649060a2222451c64b114301ac2e946f78dee06fa44fc3090826100a3d8c11b0f62026a297c45b0a5d2226188822282eb05d4444489d83b21e743a383588f9b1f143e6880081af035c04547938fd205521c1c3830f25226e03c8075085522360a080028e7b1cf440043f58b66192c446864106ae20b432288930ca218540ec864f08ce15342c183f49133189c44bc07b0e112256205871f0755224e20c864f105a224632286150ca12236446864a911f0fe439083ac911b222432884cf111720b4322488982f21832443c88107261bbc2bb83f8910b0c7c20548218a161c741498821081522061c9835490f715d428187128e130a24384809890ab07641b7c35307660a12056c16500be058c0b2836f015a11e4279482b871e1f223e6c47b095d1f1e38f83ae8f431b143e686bc86a30bcc1a883f68f17091c124886d03c2081230ac3870042076430a471384e21f42380c199027e15f438987c48d3b098432ec7c707ed17e617983f70aea140c29e85f88c2b0bcc13083f7040e13842ba45f986aa149e1d987d0899f0e1c23fc1d907f215d4233c5030a7a10ce3d08352884b0bcc38043f5838a0604293438d8dfa0fea1a8c5750a060a2a0f3c7f507a9066e34c8854832b1a240f986b8830f1bf40a1c38f07f103061a88009018217e207cc7f5081d030e06180d10675030600484670012050c0c3838d071e0e1c1be83d90abe1bac2b48499037a0304143828b04e6185421284cf0d3903061ec855f0dd60e341c3837d036615a421e84990aba1c7425986f507ea0bcc177883d0eaa06f441184e3032a066c23f828901f20edc06280c102c9066e0de84e308fe208c0ca819b002a03e40618098833706f441184e3084a065423f84cf01f2066c0f343a1869e0d4a108c13f00ee21ea0cdc78b01861e5a0c3c1b3030e0f642b2845d0742157c3758569087a208c0de819a830f08441ec855f0dfa0fdc17b82ef05e606cc4158432828700240c38142832b027404b87970329061e0c383870ccd050e00483d90abe1bf41fc817507ee0bdc17782f30b2e196432e814308650d462d9864b06a2002243ec2f30fc11d8627188190f961ca21a8c35106af0e1c328435187b2157c37e83f707b20d5c2b2845d0ad212642af86470c860bbc17b83ad073e0e8c27984ed091a190c2ca83510ec2189c27b827502820ee23b0c14510ed0d5e2af86fd07ee157c39f85690932191c32182f305de0bdc1ab811b09f2006c3b0487581e2070242dc3cb06b917e62fc83d8909f1cfc37581e30f4517e62af86fd0bf20fe41c385c48bf305dc2d7419b87b2157c37e83f705de0bcc41d856508ba066c2fc843289070664206419b89c61484279848307b2213c2af86eb0ad210f42ae871d072203e40cd878d013a103c00a832900ea1ba242ac5a10cee1ca2277c0ed0381119e23383d90abe1bf41fc838f0c31119e0bb861885f30e7c206419789de0be20cac015037a13cc2128467099e079c144873b076e09d40ca8085019e03260648164832b006c00a8347032e0654394484580360262219c3d90abe1bf42b2845d074210cc41dc2f7071a0fda34ec77f0d3920ae1ec856508ba0e842b4843d1046050a3bfc56909321ce23b6c1cd03920a123b0c56508ba15a424c887507611a7642e81e68bf3015c1d844ff8efe164a227c273050d10ce1ec855d0e3a20542b4843d10de159422e8797013a213c00d812f07610e86123824d0755050e1ec856508ba15a421e855f07620eb402b83a1018603043c5809904d2005427d8429028609d422743a181f220fc23f83a109c5061e0ba83d9030e1d2c2b4855f0aca03b4376843d0dd61bf422e885507f20fec1c6837d05de21b41c8c823037a1ca21a0c69d0cf2168c3944009801202242f883d9068218241c885f30aba1c7440a856508ba17d42c785f90806101c1f383e906f213fc11c8433081e0c641a48601063a22121c8c3d90ad21bb40c4878f0bd90d062fe85ad0c120d042f984170c0218241ec855f0dd612fc2b4843d0ec20e44077801d01390e461ec855d0e3a20e440a858f0bf211342af873f07211d861ec855f0dd612fc2ae871d107220542b2845d0ace14c42b4843d0bea163c2fc85f70eda099c077833d012e0c6418f806f0bfe00ac1bc84050c0a0efc1dd87608edb0f642af86eb097e157438e8839102a1cfc2c785f9072211322abc3c90ec10e462fa85f910f2180a1a0c5ad03660f642af86eb0ad210f4376855d0e3a)))) (q (q (ReplayFast.packedGroup 6 0xfc600983570cad056e0ad83f10522204a273c26f050d0fc632683c707e2192c2738645057620b41f144e789ce190420c864f0026195c2b8865087e3193427386410832193c1e382b107c620b400986450c9a09ec32b8651070e1a74174828f03d6086410d83f1078115c61c381d906a1153e20c864f0026195c326889307c60aec44844e7802606cc20f84e70c8a14bc0c085f10026195c0ba815b0a9e16ca297c3c702a9056e1e3852f0ca615c420c864109ce1914009865702ea165432186470ca20e1c1fc888f0f9215bc1d1839f04ca096c285871d0fe6103c0c081930e5209dc14a806f02b515c600986570c9e15c416782bf058e1914326864b05e61fb413083390a561bac45647058a061f42378c5310fe20a122b8c571010e14122b8c3c707c6193c00986570ca60d9c322865104c20e1c3f6855307ee15c419c455385e62292297c7830c9914161e3815889cf0f1c013865288eb09c41c3844b85e61f44222c5030aea0fda1eec6eb0fa10b5e0bc81b882b70f2c0ad42a783b201ac32540e1854e038415042d188221c7c29d4205895607e62c1857c83ef07e415d81f680c3112c222803080bf098419e401387ba004c1ed889905a21904457864f0b2a190c3238061040a03ac07880f30b660b3c15f82c70c8a1934325826104e2074c239844d08ea0b5c02f84e288e706441d187c70821074e17881d3109202ae391828480bf0bac19c85290a160b743b4805f01550b5e130839f0f8e2212102c5950c86191c239826104ce097432282bb058a193432582710a0a130429482d706760bac102870f0b06139c0c981be89cf139c39481ef073e2012102c64505761934162864b059e16cc2ca8647040a1da40f780790e091416130864505761934162864b059e16cc13385950c8e142c38e82050ed201e40f784e789b6136422a881f07461042239c6f1073a0d74329420585760b14326864b010309c41494061802622643f682bb0562191432580611132193c00987ed05761914158864b05a2190415f85b301e2020432386430b2a08141308323063e208426382d70ad60804270854d075d0b5e0c881be840b0984191831f07460e7c2b5805905e2074c19f852f0401020613080f1003a11cc1d784090f7201860ec8650802722bc1f1888b040a226416886410c9e098432885f11112004c079801f067a1ffc29a40139132193c1688641040a19442f888890f0a0e7c1308191032616543218647002614ac2a5833d06720ec41c4872905d6141432540139132193c3288261002622cc1d8401385a219042ca82050c8e207c243846309b2226432786510be2139c4448785073e09840c881930a9215542a685530a1612642708531067a0ce407280f10b66174c45e81f100c20ecc14a811100de046400980a480c31cfc2ca86430c8e0d541c4872905ae0ee414a806101011e1613085950c8e14ec3e387850a9a154c40f84e10a62136419e80f10b66174c45e888503e122260c881930b2a190c32384090a7615242aa854b0a9a126439f84e11112007c08d488984c2113445d849b069e0e0c1bd812182420dd23c2c0f30de31bc419e4205840a17c22c2c27b051d081632882d10c82139c3138899115e0f8c32783f30b2a190c3238585040a0e8c1cf865306ce19141308889037e131426384c909c2117429883b1067e0cf41c482d5063e0c8c3c288ba9113226432782d10c8222bc1f184e70c4e0fcc2c282050ca60d9c32282610746165432380eb01e203cc2d985d3086a136444481b9117e1312444c64705a2190444c864f01d622bc1f184e70c4e0fcc2c2820507461654079844d0972194c1b3864504c2222416886411132193c07585950c8e03cc21a84d90ba603c42d982610a9a22fe27088bd0afa07c245ec20103b2019c32548bb863e01642b588b983aa0802102c64f08220c643f6882d0c8a098429d85550a9a1bb4270870d037e16cc0728087054602940f68013040922d607981be8b0b16242c286ed08ba06fc0dc80eb01e622d445983ac916b165432383a30ca611341b384b90c8a0984444c3b1071605f2273c89905a2190445783e30c9e063c32983670be2139c45a858889cf193c322865111120e7c0c785950c86191c207857d06460c7445a826109ce15541d883890ec21e16276801f09b207c43c248b58dda1c34458c5b3115301942e94889831e1032410c45d075d06de13381b68f6301ec3ccc7c5076e0a521eec3dd0be11c9639281be8a7709841d7451d87160eb2282c0f10b66019c2e943dd9132193c1ee864b11120de432983c3092a191413083b10aaa1264282449587860b1424a43dd8a76191416886410a3a189c44c864f0ca60f0c1b3870b07ba19340c7831f059e09c42d9882109821c32016c3c3005914ee29d83791132193c13083b10a961cfc3d386508a3b14741bc853b8a76174a28ec51d105111ce23985548a3b2264327882d0c8a09841d885550a96126439f8651078e1e9c32585058e721bec2d942d1882a22d428e864d0a0a16cc168888906f2194432983c306ce17c432280210dde023431346ef80f61ec408d80e5091e12440e286f50e7e06041aa83b50f890b4645a8899082a1474282888b03f60da416883c307c114163288799058e192c45a88a90a0a1bbc45888b387161832454c799058e192c167864503b2) (ReplayFast.packedGroup 6 0x16612580588f4315643d044578282115a013c3c3004d15ae008856a90c7185c11148338c92088a3f6c6a704451956009865483c3006c0f0432d813221fc0f0c01503c10b7e16f832c8f9b0eec0b647898f12025a171c4c5037d038e07182e306550dd618f87cc823f0e2c1cf834f1062047c1ba85388f5b076414447ab834605523c9c1d90865098e13180f3067d037e0ac80df02a91cf603585e48e430e1c17983ad0e420fda382c2710e0a0bcc18f85750a5a160c1fb833907522212385c387111d1c261f5816e8e0f05e43a6469d8cc2105435b46579032220c22646458c8a0e3c305464d8cc201ac2ea46458c6a18dc31f863305e621ec1fb464380d61742104c35d04120d92320c1d9075e20342a545dd8bba088a1edc407080a0f6c3d540ab81560ce230ac3d5031e03e22a9c3e908060c14183806c86c70ed41b183d688d3098419c4445869e1ba2213c3790f590e861e5879286c71b741aa4343890e10d2158c10101f60122153c055076107f602a80530679004e00985f083bb0e141fc41758832040c0e3415b854e1452009c553088a194c1b183670c8a00840ad862700f60a9c329836306ce1914158826504b6004c32b86510aa611140ad862700f6165432186470a2a150c2bd858903ba05d41c3835307420ecc1fb829505aa1d820eec5430a2a004c32b8651070e154c222815b0c4e01ec0ba835307660c9c14a41758ca60d8c32880130cae0e1c2bd851506ce1914158825702ea19040ee864f0832154c222815b0c4e01ec0fe81d90532192c18c82c30e0e0d0a158c1750c82077432784190ca60d8c32883670c8a154c222802102b6189c03d83c30562116c10381d9114e192a158c46f0131077600986570ca60d8c32883870aa611141b386450042056c313807b05621654321864704c20fc421380e903ba12b42bb814f021a113418f889507ee0e7c17682f509c507762a986470b2a056c31382b1088a0d8c32983670c8a19440098657070e109c074807b004209841f886430872116c22e820703ba218c226800304f2185423480988c2b01ec2a7c50b0a6f0c7c14a442780f60084130809b08d211bc23686f508ba14b43e283ab0812017a1f8c0ef01360ec422e846e86c7056c3138553088a0a4432983c302ea1904009865707c60f7c20c87ed0c9e0fc41b18645084e0b14077864b05e61cf21b1c1fb04c207d41b18894884f056c313855302ea190432983c307be106422288330342067c2ca8647086a136432783e30026195c32282c50c960bcc213442b821a10aa222c5530ca619343c0864502ea1904445864f0026195c328861511450ac60ad81750c82194c384864d1116193c1f883b50aa6023c0098657088a192c13d82b106ae07b40f986510c8a1a7413082e90a6e0744147444582ea190432983b70e121934445864f088a0f0c2a78552888b0f0c00986570e161cb43288645088a192a445c41909111c260ba864102b6189c1db86530786154c03d888b0832009c1f086450ca20b0c010864b03b21c22445c15b0c4e154c03d8291076e165432186470fda0a544198515087a026400a801b111a206236cc4990231109e03d81ef0fca22dc3f5417582b6189c0c78174831709c436c41759142192c0ba81ed031619142a9815b0c4e004c32b85950c86191c213865303e6193403d87e502a21454286870f021a1bb437e8583109a20ec206840f073e1fca213c0130cae22843258175031619142a985950c86191c25486f509561bf4260858310762134206840f073e0e8c32987f3084d21560788854911309ec070485585e60cea0f0c88d089905d60ba81e09067056c313855300f60a4432787ed0f3315f42c48587096211ec3cc482d876e0a5a404c40f0e620cea1abc27b05620f1407042a7887a02620c5c17503160a9c32683c50026195c329835707ea1cbe1ce835c87eb20cc20642a783f60a440fa81e18ca60f0c1b0418d82321cbc0a8418b82b6063c31341758aa6056c31380130cae165432186470ca60d9c322865100420e1c0ba818b031a174c035864b03b2078412d8265054e10f424c811902920262153c1d90a12150c42a83a105de1ca20f0c3b103c2081a0bac6530026195c32883870aa60d9c322802102b6189c321864702ea046442e82a70986131426386eb0e7e11b422e83b104ca202445180130cae0e1c2a98021011e0a0442a809b05d203941fa42a78aa6194c1b386450042056c313817502320434328885d0b2a190c323884d037e202407385d3089a0a9c001806b0c9609d438441758026195c24984c502ea06e2049c01b01251ea61b387a88cbb1bf424845538aa6191441685b30aa6191445787a88a6f0d4c29b82008aa716cc444864f0026195c2a986510026195c13083870cb9222644588890ca1222e445864d11230afc1e283e09117194c1e186511122222c44483e091171944452864f0026222c32b48918ca2004c32b82cd058e193c325888b84e21112444c4190c82056c31380130cae0e1c0ba882187f21bfc3bb415b82b620a4445865107e222a41e3815b07c2222432581d90f4e1d1c410488982b621261e386db8e5a0232222c1fb070e0a0417984450db5208600986570e760a2c32682f3056e193a402c19103261ca23e8c37d07f11f1e16283e28f730e8c1cf87288f0b06ec391c7890135)) (q (ReplayFast.packedGroup 6 0x114111459b808a1fa226dc0450e910126022804889970d9c2fb442f87ce0fa43f6425587d61012114c33b04520cf2128c2bb0a8d09162098488843f1054200421d88260f82023c42f09b501162fd8617008a197c02382510d4e085e1e9855f0dfa093a022c045042e09540b84217808e094435383d30abe1bf410e821f042e177434f838707ee0ba403586950ff6091434d425f84be0ec2122c103016b01940604045843e087410b85dd00ca087402280b5048a09540b6424f871e05e41fc424584a21a9c0c082450cbe132c02382d70c2d09162de82510d4e06040d18631008e0f4c2ae86f5115a0ed42af873f0c2e220434f404784a21a9c023869b07b2157438e824f043e087410b824510661aac129c3eb030205b2122c2510d4e091431880470d360f642ae871d0332093e44c857d0d2d011e023865f0d56087410f824f04a6085c4524245843a087c10b8895043a087c10b85dd0d56011c32f82510d4e1a8c32483d90aba1c7440a855f0e7e1bac2b4843d0ce2166c122824f04a621fc035869b0d2a20e4017844d097e21e434f46a3808e197c1cd86aa8d070c7c3b4439b834622ea023c6ab043a087c10b80470302062445d8832808f1aac023839b04a21a9c10e821f049e094c10b86a307d6222c2de83d90e0615742b480e501ce03b438e84990bba0c3c1a287d70d2a1c6434b82b50d06008408c840d0b3609143be47d784a21a9c1ec856508ba15a424c859b048a0b04202868306f200841d681190efb0e8c1a1c34302211c6634f82510d4e1aac1cd8217043a087c351888b0b7a1c0c2ee830f01da039c1f587d704a21a9c1ec855f109e159422e86eb0aba142c355839b065e19c42cd8245075a0e8c43d851b0ed11a8e355839b04a21a9c10e821f042e1c0c07285dd061e019403580888737094435383d90ad21bb41cd81bf114e1a6a1cdc2510366087410f8217030210840c4883307d61df4201404783661aac0238045028a06bc1cd869b031e094435383d30e3207e444c86968737063c1278253114215a437681bf0d46039444d869506120d14160839a9137063c45085690dda06fc07286a3049e094c140889b068a22f4165839b84a20dac1cd48bd81ca094435380c111770fac0b6489b843a087c10b889a914309444504821870e2082128c25107861a8a45bc70d09821bd428587b091670aec1b448af81ca0022456c8990f8a1a5a0abc3cd02ad1df6022877d02dd229e07888a691530e4c371482581e6115212ac3bb04a3094412a8824816304fc058489984a2095444c86a2914f16f4445c21d043e085c44548a590fe17723fcc1d90ff20f5a451c77d02e122861ea86a691370c3c2ee489987920d9244ac5bd111701942ee4883862a0c1c111487f882e040c187834890a3104c18784028dff05e416b86ff0e99205e06780968feb0f4c36847e781ca06fa3eac2f306191c8e39181be8f9b078c0b4477f87461142322c3ed06ee0f041b281f304fd18be1e5815487fb0f1c3d5430387da0e9a09bc137074d036606c881e834b1b341c386d482d30e1c1ac4161857e0b3c0fa414b880208fc201411f803e1f52058c1990295022e18e840b07520ce201ac77f07b100ce43f86310c1618e41c5808b023e058431b80b107d60fb41f7821b0606205c01a816b017e00cc3a4403587de0fb440b830302d202e40e284190c7a0f44280856503a2117401a8242816318dc318816d02e206043a480b100960a040d283c107fa09fc316888b03b2140431e41a58b2618ac1fa863b073e0e8c1e183c90c7a18d428083d103be15743f9843e82c318e4305838b05021d0c31681a5030205840b880b10c760ff41e183c90c7a18d42a9c3d10fea15f21fec3c104fe18ec0f9836504130e741fa4161865e18e4305838b05020eec0b041a5865e18e4305838b050205b43e6816187d618fc32282f311060fda08fc2b1016e06940b5408b8c72182c03286310c4e047c1fe80fb02060ac405e808b0c6e058431f84030aa61d0c1df83bb065618b431781c30eea18ec2ab820906ca18d41f081ed04e20c7c31e82930fa71f9c1e8462f830204e431d855706ca18d40f6851984e20c7c3e9857c87fb182c31c811f0a3108b627383c082c305dc1c5822c823f189c1c58161023e18f420a863f02ee08b6179888707660ff208fc11f03c614020b0c627036618dc42884190c7e18f40bb877a823f0e2c31385930c5608b408f83d10aba159438e845d102a20e41d881b7063a0b740b0840e845b0e2c313862f0b260f442ae85690aca1c74252845d102a20e409583b100a208b403044e989d204a23a1c1d90e85224e179828a89470e4c2514133881e04cc205409381de024a186c6fd07ed0c0e181830d102d223e1f68170910718e42ba85770a7a11743d3863b075a18b41ce883490ff01ac319485780aa027223ec18f0c7103de23e80f6894f026c2538150844b003c11243f180360fc23f8c1bd10ad0e6e128825506bd0e5e17983fb0ade1c74442850b04e20c7c14985750a060a142bc85310fe215f40998769019e0934006833b0672015c11b421b872e086c1cd46458c8a18fa421c1bd10851d8641e8760844b21b4112451b8496146a1f8c26707e1215e125885683c3002c0f04259849609623dcc24d0f7106de12381b68857003c215487b801a226a3f9c24b0fe5) (q (ReplayFast.packedGroup 6 0x21bc04b85ed00de0bac17884f10c16060c03b80c30cf619d433780e38576038a253c3c7037e131423684a189ba025a167c0f108c222d426284c908da14c4167809c88c7099c3de81be88c303c40df84c90a620cfc3eb84c10986131438e86eb08da1082006c00d0016003c253442190de0a2c43481c9049909264468346809b01340c48181016603c41ad8461084209241ea8569087a06240c08463005e22ec2f8446381e20f542b3853110be157c39f86eb0ad210f417582f10322064c0c48181072222ec2f8809d10be0e0c3cb801510851086059804d0312060423182498caa0fac2f484210491118e078835b07aa15a42b3843d0a620cfc42b846288c301340c4846105d21084234c40307d61832230c0b301e20d6c02683f30c4603c41ea85670a620cec18f833f0abe1bac2998569087a064c0c4818f08c6015404d874b010a05f425c846088c703c41ea85670a620cec18f885f0abe1bac2998569087a064c0c783ff903e118c1ff404d81661084234867d0b4e188c07881bf0982130c26284c90e3a128423685310fae09f425582e90822101c32a8379049a05cc02644ab81e21324298827d0fae130438e833f04ce0932234c3d501e21bca1ffc0850f490136095804d01390d6e2d3886710dd03ce1ff8088816700042e1846903f203cc2c585b70b76171405985b90b8e0f0c1b384ab06c102ce17582f104c2076432083a3073e1d0427687ed09b20f6c18f805903e202ca0fcc181031e07ae29785b081e711a400085c30b1616dc2e281eb0b8203cc2dc80010f02171a079c89d071203ca0f5c27103f2140c14340f386b6130c295854b0b0222d40dc80f303d61ee429d44ab83da07cc28c85c088d300042e1858b0b6e10842e483d50aba15a438e86ed08e611a417882eb116a0932239c181031216cc1f582e18e12100c0a582e10fee088a234c5c907aa157c37585690dda157438e858b0b6e22d425f828b049a077c2e244438e72196a21fc44309f910461f58402849b1034126840e83fb07f404d419b85de066a168c01501390af60ef828a84fb0bc412e833e849b0c8c3dc424b863a103a117c22f0bb907ae18e869e83b7007c21541d383d616120b7c0650b9d05860bc887c81e70c8c32f40eb849a092c208400180021c62064c31f08d101fe0b6807f02e1000603480010e91030e3dc840c816706fc26284e10ecd02ae1f583c102da05c413e807f81b602ca000c00100ca177c03f831f0bc2179c3c085e50bb21d0c2e7407f80ca177c0b780010186175c2c6818f0192178413885e707860f8c2f2836703f21764255870f00fe02aa064c5d70bb616342f3878101921762055c18f07b609840ec82d103a603cc05582eb0f7103260c783db04c20b4407580f308e60e7c22a874108d210fc29440018e9205bc0c780650bd216342eb85df07aa15742af85670e3a1bf429880010bd60bcc2be840f081a178418e83230bce076c15e400180ca17a40b7816102de01942e685df0bd20f542af86eb0aba1bd40c7808f0522179c2f285470646076c2ec81d9000202c406485d28a8f18542f443338e2a1e3a0edc71d066500062af86eb0ad21bb40ed876d00010cce0f983108003092c2b486ed021a00040edc333037d00062ae86f50b0e159c298855f0dd6098c000844d029a22341db81da86230f24206839d06c9038e2a3874f0ed6038a0b7c16f060b01942e842cf80aa0cfa061c0650186178a159c3050621030e03285d501860acc140806502de0b3a1edc72500bd0b3e2e882c702c317840c785528187019406185e281930fac3738694818701942ea806502de030c1e782bf059e05842e882c70bd617842ec818f019105860b082cf057e0f3c2e882c70bc217640c7831f04e2179c2f281d904c207e405583db08cd1fb60758824857b17641318082818701942f480650186063c2a98065057a17822c3c00d001e054215ec2bd0bb2173c2ef87430bc9030e0b785d0808f011c0f740018ace14c4000408390761ee2000c2630186113421a858708c60004041462783be1cdc2eec23506b103de02b80f681930c7c17980c90af9161e2af86eb0eda14cc001441f8c3e076430942e7831e0624313424988061fdc2ee416f8e3209241e3858707c2107c03280690baa09242c380650ea605bc1b385e682df09241738013031201942f3816f0fda15f42c086eb00ca177c2f2879f0bb10b9e1e383eb0f060b9a3f6c6ad0d761a1c3a1861a8493092438c40cf819e0a523f4c1fd02310926124864885cf0f040b882e704fd092603280690bce05bc1ea855d0a160924037867082df021c33840e381c605ba3c1c3cd0f051f5e18e88708efb1f4c3b440f981f20f523a4c0650ba91c6603285e28de301942ef46ab80ca1de2353c0650bd5161e2c386a380ca179a163c5e9058e177a34fc40f036a0cea34dc1fd023507360e581cd0cea0c7c149469780a603da341c00d00220a62124c5df0d06178211bc249046d1a5621084028ce30f2c0ac41db83b60a1232fc0eb0675192603285e88b0f0f2c050c0a102b10e5e2ff83970bf9032613885810b0e1bac23d86f0815b0324056463187ce0f0230bc5c50e8616ba1a1c00f068517ee01280488bbb0c1c18a87ec86230c4411145bd8d5e0c3c2ef43db86f20ba41ed4045808a220a158c04505610e8602283a08447) (ReplayFast.packedGroup 6 0xd1e1aa8359076a078c1a3407990ba01e2188c1d90e7220342484305809a07743048187045a1b3c0dc82d785ae0e2c31242fb83721314270802103b2081c1d4873485af0b5c31242e389861cfc26086f503b209941a983b5068d0b5e1e182d70f5e1a0216bc4c708ba1cbc28e42cf8786009c36786910042076440e85090a861e8a116c3c30302063c0aa863e830f01342e5804d0d4d026e09f81b90982130c26386f509661c7439f845d024e15cc0b18165081e0b6c3d38389071610c2026c1dd009a000404d8027030d01360f5804c81070fd40df83a301ce03b4116808305de0fda13ec4c708ba0ec4262849307ea0e8c11683f705de20ec1cf8001065e1ebc27984e309da123427c827d08ca09a2116c001065e15ec2ba85770dda1264281853d08ba06fc1d880e701da038c08c800f0076122c088822d053f07240e7835284fb130426186f50e7e1f34214807302820532116c56f0af61bd43768499037e217407380ed04921132026c1dd009a08b413e817904c609f40bc8001004e1f7a13ec1b909861bf412783f904c70e1c30f422d809a07740c7826302f208b43054263831e000419780d9045a18e206cc38701b108b60c0822c81b30fe42bd86ed09de15d42818499032606440c787c901c6046400780d881c7002c434812e809b0134071826302f205ba131c1b909861bf41fc8387022504860c88193089a126c0c488050f72049c1a781210a9101360c78263009a16c2131c18103ba08b61e1815483f30bec3f58328825f006c010812e83d720f438f886c83bb1b4c0ee863b0d96063c37f862083c303b400e87d883bb1b4c0cdc3c70d9618840aa81810dfd061e2fb860309ca11fa0c1c6490b91044e03285e4809b063c182404581da1132006c0450176223a000c1b3009a0004140800d0d92044c0b0c2d702f2061c2614113809a1872000c04d031e18dc0c080010a5e1b1a000c04d03660a0400680010b860f542b4855f0dda1bf4364819303221d6c30e87e109de077417b819a81671cc402f408582f2188a026c1b305020034042860903660a04006804d010a00042e580b301e21aa433f85a902260bac17882cf0e1a030c0c1806f0a0a18fa089c1b30502003402680850002172c05980f10e4a06cc140800d009a021400085cb016603c43eb833f02c21c32059c181031e14bc31f409b82f217b2042c1b30502013400080b30302063c0f581b3050201340598193031e0bcc006808510aa0c7c0f082630136186c089861283c3215418f82f301e2217c0c9818f03c205e41fd857b0aea10f4281886f0a660ffa0f0c855063e063c0c0861b0c160f140aa4113878a0aec3ed408585e614a429a852b0e3a10f437586fd107a1db429983fb07ee05e425f87eb0f4a0a2c30f808504620e043ac40b383660a0408982f3016617b41678460832b1c442074183898213140c1846d05a1060e38e86f5068e0b8c0a0840d085221ca0b0c4c508da130c37584c10e3a03c416784208227013400081f9001a00042e580e38b5e1bfc2e2409b82f20fec2bd86ed10e90136000800d0136013407181130c120584303411381e2044c17981790e4e0fea089c0f106b606440c9867f0d521b541ea85690ace159424c853108ba1f5c015827d02360dfc00d872881c703c41ad86250c460bcc078819103260f543fd855f0ace1bac298876d0fae0cfc1be81b681370004006809b009902ce0bc8424813703c41ad87030cfa1b5438682f30982130c40484630e3a1bf418e883b049901362e585c910fa05e42d7400d809a0944006804d0166000430e80e30c0218dc04d80ed01ce060c08683a3081a1624258849902a2024408941838c6e18042d086770d3210d422686c30716057c39c885d022a13dc1248275095212b4375845d10b208920afc48f09221bd4427824882b7056c3f2409b837e1304262871d08da124c04d801b002a1f2c0af409b813601ec35c86c50f021ce4344415f898a124c260871d0dea168433b86990492103c22683270d721ce436281950621038e2f183c702b2023403780e30c9e1e3c26186eb07e6030c072800905d201141f3822c81c70fac0b8871b01760a7c20286c50ee20d92061c789037d01e608a811b068e04340f0404d801a02cc03c86c707aa15a4376804d105e060445d864e809b1b1c1ea855f0dd615a424c86ed0aba1c742d083f30c0206fc07680e7081e01342064079801a1872026c8610a35003602680b303060944078800d002605cc0dd84c508da01e41e384a080f303c40b981bb099214c43eb84c508da130438e840d107203ac26186eb102a09f41c882cf021e17ba006c07907d603c40df84c708ba003423182e902bd01e607881bf098a11b404b806f00f20b3c28285ee80f303c4262846d012e1324298827d0fae21bc260871d07d601bc282862b0bde030c278863b00f218b40718634801b03c4262846d012e01dc264853104fa1f5c260871d09861bac00681bd01850b8e07582490cad060e026818304a306040c488bb0025060e02680b304a2060a167c0f1005e11b4171425181e206fc26084c50e3a11b42be840f0632027404b802f003a01bc2fb860504a217fa0c1c0b3009a0b3c17582f103061c3426084c3098a1c74375846d01d620e4206881507230e7c1c8418380260fac07884a7037e1304262871d08da))))) (q (q (q (ReplayFast.packedGroup 6 0x82203cc1c10ebd000606c80c300f217c40c4800081b3030c0d2800181d60f542b4843d104603ac1ea85690dda21342ae871d0abe1bac21e8001065e01541f980e2818701e4026860681231c74206407980aa0fcc07580f700f20f54000855d0ad2157c197871d0dda12643758119012206fc42680e701b102460c088bb05cd01e600080f701d601541f9808f0502013431e818f0da201e435f83c90bd20c3c0c883c907d610141bc87710d9a1ebc41b407981ee013431e818f065e03ac02a83f3011e0a0403d85e9061e01e432a80890ec6039437b407980aa013407580f70c7a063c03d81b304e21a9433e85a707e60fac20283790d9a030c3d780e701da05b40b880a701b606bc09680450122114400884d102be13dc291814100c601e207bc0eb00aa0fcc000832f01ee04841ea87030aba15a42af80e701da1c7424c86eb02320362090c0f700020134075805507e6023c14081210796060c0c285e9061e064604480e5037e1304262871d08da10341ce88350f2e1a3a0c2c001065e03ac02a83f3011e0a0435f82710bd20c3c04480e5037e1304261871d081e10341cf86eb0fe1060e090804d0002015407583eb030617a4187840506f21dc40c2868f0f5e1b320c2c3cb1069060e02a8121009a000407585e9061e0fac202837907960a0436687af0d1e07e438d8399043209fa090c04d0da103de07581810322062407b83cb034a19542ca864707aa15a421e84990306006c0904183828a061420d8487012103de0c481a50ca503ae07585cd00ca03da075c001036a01340c183d30aba15a438e82370dda126407581bf065e046c42081ca846f1c743e5421f8e3a0336066840e843b09cc22c40f7800206d402a804d0502172407b85ab061e0f541f985690dda1f9c00440f780aa06d407b412f848e04ba106c3cb011907e61108644825f002c09741dd833e08320e7c1cf08890046008823683770fac10f40f787d60134000832f0b9216ac18783d30aba15a42b2871d0dda11740df85bb0b1610141bc83ad07620e8c42080f6836b062445881a584a60152090c191031e207c24388768233002c00781190b1d038e207884b01b10216446814c810701bc3f24055809a015430486d507a6157438e8083010a1f2c30485a9009a1b5404283d30ad21bb40df80ed01ce000419783d30abe1bac2ae871d0a36103a06cc40d081e0e8c28d4085809a1b5436986a90b52063c31f83cb010a06441e98569087a06040da81850036207c243818f02221d42042c18f0326064402686d507a6159422e855f0dd615a424c86ed0d5216a4000832f09de207c24386250d9e0e2c1d8811101c60462041c11300ab013402a860707aa157c37e824f0bd901560dd804d0366107404183d30ad2157c2b281eb09321cfc37e845d00aa0f4c2af86fd1076159422e86eb0aba1c740008703081a103c07280e701da0e7c1d1831902420e1c423834080ab20ec127805481070134000832f0cfa169c35286cd034a021413e8082810b1a9404280d8837706ec3ab41cb80161a5a0e0c04d0b92013432441bb83760f4c2af86fd1076093c2b2845d0e7e15a424c86ed0aba1c740f5804d036610740008055081e06fc18c80e504c6048636f83b105d21eda02ac121024e0152090c6cb08fa0f2c3cd40558322063c1c386df053e0ec417784f3091a044408c800b00aa04820ddc04d00020cbc36681a5010a1a942d3870b07f21f241d1857b0dda06e40e0819301ed044e35385ca821f1a8c2e3404581ce011204dc1130b89013604d8001009a104c0ee80130ede000402684130136077400981cb050206ec0c385ef011e0fcc2e6810f061e22ba0ddc41303ba004c0c4808f0c060fcc14082c90bee07642e6830f0012101c07283790376119c26241dd87d608b4201830100fd072e04d85ad013600040268413059a0f841e18604830f0f1c10e409b809a000404d8413059201042f382c910a20eec10e4173804610fc134409b8002013420981cb0136077400981730c25026e2cc866f013600040268413065e061c316818f0eee130426286f509661c74249885d03ba004c09f82110ec6103c3e2816500e60b6c42941dd845a17620c3c09b011e00040268413030d072e04d804d00020774000804d0826072c0fc823b002605cc30f423b845a17920fcc18f0002104c3bb85e509820c3c20888510dea1c7400983bf0ec6103c037807b06321f7435d41cb8396000402684130476156c18781f9080d08ee1f5840103f30de43d741cb83b2063c01081b90f16130c262884f09c2081c10181cb05f60b8a0eec08f08260c4431c8187878e077204dc18700020134209809b03f20f0c3ca422d861e10420fcc36907c9026e00084130b6e16ec2dc85b10b8a11cc0fc85b3013605cc2d741f987d621442d541878002013420983c7030e0776244808c830f0f1c3ca417d84e2225a048c0e7047501e628a850904e20a4c42c832503f1013602686cf009a07743048187045a01e416b81be80f301343048305000207740c3822d059e18fc354867f0b52039c0768079095212b425786eb0e7e10e442e847101da039c08d811501220434215832d089a09d4299845305b221e203cc6a90cfe16a403c80130ae6202c226815f10b901e6354867f0b52057403c848f09221c7439f8347071605f4206877f0975) (ReplayFast.packedGroup 6 0xe2c1aa83ad07660e8c32b856310f20bac29940b78d961494310409f816e027c0e28653014218ec350867b0b4a179c03580650d66171c31086cb0c0a02e43698393049215bc2bd85750dea10f4281816b0ae6074436280ef01d20d4417984350a66078c21440b987e603ca04fc0a10c7602dc329813f07760efc350867b01ca027c05c813b0da60fa40cc86a30b8e179c03580fb0562040c3598605065604b436286cb06ea1af415582a503ee1b443fa85010ad2078c21e87ce8277043c02d860503d2188409d81f98206179a09dc177009204b404780e50d8a042c03586b305e604ec1c6846a83d303ec2f340b981ca02dc32986cb0c42181405c86d302ee0e4c1fc856f0af61bd421e81d1814218ec2b9813b021d05ae20c84370da104ee050863b0d4219ec16887ce81730f9c1d2813b0562179a05bc3eb0da607a43658621072605ac2f3806b016e02e405d86b3038a086c0fc81d103b2090c346825704d60ec436287d50a9507e61ac83510e7e1b142af84190fe902860fc80a10ca6068c11d83bb02a908ee0fc80a10ca6068c0b640a1830a028436886b30d46171c11d815d048e1af430283d50ad2157c21e86eb0fd60ba404480e5012e01bc0fc806d0e8a0ac2124c6210d9605dc3a6423b847605dc310423b814208ec368424781421b4435185c7030a1acc1e681f90cf616940aa86cb0302166c0ac804b00de14041eb81df0aba15a42af871d087a1bac04b840f081a210442387b8848b0614359423b8c4222a436540a183f2061435980a1043a08ec36240a1878e0f8405083df1166023211dc1850d66105436986cb04670e1c2fc421d8832000433441f983f219a210cc37906b102861e380a083f307e42f342058cd207e6000806b0d6507a61f783ed0445078637e874c808f0a541498075008d035e17287c2813f027c06b41db87b215841d8412b872a04ac119835883af04440f284d50915034e03d82710aba142c14b88010ad210f437a814f0f8a043406988450021072e18f827110020f7428641c187861ea20dfc4d309f506e618f8298833b1d7400085be819b06740668164836b1bac39f828707660d520d7c7490b69066e10c8221073106563a3879e80fb09c40ca832509da1ba426c807d03de0a5a0cac2710ed20a4c03e8046802f005c0eb8206831b0ba41864183839e13b403a84d903de1f920b0c2f1057904861eb86dd0f2503ae164826d0699039e03d877c818b031440b40818fa6020206cc2ef043901e6000804d8de216fa013c0270381011618f80d8804f009c0228781030a0132013c045009a048403c808f1026039c01383c306ce1f1a073c6010bfe039c2f74027809a01ac03c808f10260484013879102c203ac31d870d0d421af433d85a503961b2a0b0c6b90b4219dc34c82510d8618dc0e581be81d7063c2e8404d808a01343c080ea809b01e40908247030e013435680e70c65048601380450592104c02080eb05920c2444f83bf07ce0fa407bc28f03d2088a013c1af008a009c03c808f03660aec090818301ee0d5c0f985e700d603da090c045004e01e4047816102f206340ca862103e604820cac781033506360b0800102f218620b0c045004e0aec03c808f01ee05841b381f30ea604820b0c19b036903de0268045004e0aec35983670ea60582013c045036606541628027030603da073c31f01cd03de03c80f70c86063c03d818d0231009e02280270371072e26084c5098e1bd438e8091046e124c22e87c5073e2174207814108520c94193843509da0e2412f41b980f2023c40981b90da605e431041b98da606d631d88210d9506560da8195009a0586319804d031e058430c419580f2061e047881281d7013435940e7831e036610281950f61011606c80450395036602281b881670a342014045816601e40ed804501ce01ac06c85d881cf039c01080010d5e03c43dd4045808a091407540e780021a12059c04d030e17f2022c1db01d601e40f0865501ce1be402281f90bfe180418f881b01e202ca0fcc04501ce036603580210f221512022c0e700d607842e680d900421e2c2f0858d0bae156c2e8807b0089039e0fc80e70475091e02686ae8477013411d86ac83f3013434240e7865e07841f9808f009a17f435885bd011203940df80e70c3107861f581e1113e023c40981f9048e1a1c344831f116d091e1f581e1113e023c40981f9048e180435c802100f61c8c0358790848f03c43da85ff063e08143d8850f00bd07e6316863503f218da0f0c04d0d5a1a140f0823b8d5e07e6078831f07b507861f588510bbd076e12880ea8397000435a40eb81d6070600086b5037301ac2f441b5809a1ada0d7c04d034b06bc35b418d863e1e62090c2c30241057e03d86f50a160692022c021031a04340dc878503c2130426280450dea124c42e824881d7057c07581af80d617aa0afc15f0e7a03aa0d2c82d0f89057e0af80eb02f2064603585ce82bf057c075818780d617320afc0eb02be1be20c2c06b0bcd057e0af807883070f1c3ed415f870e1ce432e83f882430f14444411980d6178a07bc06b0bc103b62b6873881d701e402686850d6e1ac42fe873909221bf43838618803300640ed40e78716130c26284c70e7e124c22e8359023607fc1d8407980f201a40e086f100f1038e03486b681b30b0c0c340c38302)) (q (ReplayFast.packedGroup 6 0x14e02983008623096c1f041eb83d60d0a03ec1eb00f90c3e0f586e8803307ac00c41cf83d6073a185c1eb0fdd0c260f58740860b07ac32b406183d60182056c1eb015900ae0f5802a860307ac41f42fb83d6210a173c1eb103d0b8e0f58818832f07ac0cb42d983d621e210ac1eb04290b5e0f5842c85a707ac27142d183d613ca167c1eb08a90b360f58450859707ac226403b83d600ea164c1eb09d90b0e0f587ce858307ac405412383d6048a13ac1bf04e906f60de827110b21fca15fc815107209841008207003e15aa021c0430a25082e136820a857b187c20f86130042203a119c2bb0c3e10541198624831b0a041ec80c1031a157a15dc0010c1d00ce01985d0857309b40848022856f07a40c283e2856b0f1412783e084eb09d420341e783ce102a07bc0f70307097c201410f870e043a07bc18301ed0ace12f85bc85630cbc16942ad865e0c5a155c32f0655008e1a5802285530d1401142a58692008a14bc34d0045041608280228213042401140fd81fa008a144c3010045041e0838022850b0ab401142838572008a13fc2b5004509f6165802284db09b401142758616008a135c26b004509ce187802284bf0c24011425b859a008a129c4190045093e15b802284930b0c01141038206008a121c413004506fe20b802283070b0401140f7877e0f9c1f480f6825f04b40f9819482330b2401140d3825a07cc07040cb82761eaa04ac7f901a501d611381e5037e09a2023c39d03a1008e02380230d8d018e37080a0808f0924361824f02321abc1c386010b4219dc34c82430d12087435c827104a6078c0ef80470a2a1434288870f08f610f439f845d0b06043c1aa883105de0ed4374807500c6025419380cb081d025634c867709e611e42d080af075a0ec440a87b9025e015c04a404782321abc127838704861a2410e86b904a6077c0f182710b4219dc34c825b0a7a0d5402383250305096e08c86af049e0e1c1218689030a07a42a6857f034d060e1a7818284a70464357824f115605a2127c24f0cca008c013424f849e178a128c4150db601b2127c0230d8e1b2420a8601049e100c20387c100ca0de403585c30d5e1b0c0c287af0d11093e36483130d5e0c54183822300461b1c20a83e708021b0c1bc860105d207a41ef83e1030a1a240ec87a70a86150424c843b050a09c435c82bf0e72170a011c61d0c02046435786c307a6157c39f838b06b2077c21b854d0762160c2d0867707a61fe42b4855f09321cfc08a811b06b20a9c0f1822504d2210427d8441085201c401142498e32170a07bc2b301ed091e09d83c0848b01ec3b1424384860e1c2a0845f0c0200843fe81ed03d214f42a6857f03a1090e1c387a6814f029c0c08708802f096c00b41c183d20f82018c1c1006101060208030847719c4018420d841a00c211bc4cb006108b63178030805b00b4018421d8f0200c210dc495006108161d0803083fb216c01841f98f0e00c20fbc74f006107ce0f9803083d30f0c01841d186ca00c20d3c35d006106561b08030830b0d9c018417586be00c20b5c2ef089d051e13781438aae00c209ec0ef03f904ee1e58030825b0f24018410f8af20fda085c211005e15cc2b5855081ff1ee420540fb87d6105420140318bce00c410240f385da0fda06dc0e900ee1e32063c38f076102e60cf8236814305dc0a1409f80f614da018c6cb013e1b4405c80c70d8a00c41ef83e105920da2018c09f0da2031c3d086c50172043c01880a10776061406d40eb832a12d206dc6210716023c31d860500da1bbc0ba8103004204d4346813d007a03ac45182a881b30f1415d83e0818f02e404f86d1021e00c40c080a10c76011435e855907be22cc1f040b98062188404f86d10716105436984190d8a06042f380b907ea0e7c1d1867b0b4a01ac359835105e606d40ef858100b2103a05cc04b04ce136c3e481770ca5027e310810f013e028431d803103021a8433d85a507aa15742b2838b06c61bd438e845d029a02e403b840f063a00aa05bc7b90a3902d60d388a2813f027c36285e70da6105c01880a1020608b418781c70806101c09a83e907ce06c411180db048202fa04fc245021e028431d803107ae157c375873f00b6027c14180a9870e10ca04fc2ef05ee0f5c2af86eb0aba1bd40c086a10cf6169404f83b9029a0d3c03986e903c60a2204fc3d70aba1bd438e855f0dd60bcc177809f03021a8433d85a50282051c09f85630ca6136c025840d081e04c422680c70f19027e0c0867b0b4a054403b807300f6158c2908329081d016e1c386de80631b2c310803100b607e4362405b865e181405485c7030a1acc01880e5013e1a842d2838b016e070c02d813d0086042c05a86d3017a100a05bc1850d6600c407286a10b4a02dc36980b585e60fdc2bd85750af210f4281853d08ce14c4168853306aa077c3eb81ce815300c407f85e68063061436586b3038a02dc369809f014218ec350867b0b4a02d4368821d0d8a0e1c179862107ee15bc2bd85750aee15e438e84a50a7a11741c187cd02d21c841d881df0746099c32b8059088e126c00184e301b200c40548125025102d630283870bce1b7c174816d016902de20a84170da202dc36240b98746147431040b787aa15742af85650e3a1bac39f845d016e099c050863b0d4219ec2d286cb0c42) (q (ReplayFast.packedGroup 6 0x1ce42d7405d8122016c30980a50f06186c1e880d90abd016e02e815300de020c30d805b014a09c404883d30a9e1572041c0c100bb016c06481a30c1a02442cd804b0302029430885910bda0f542ae85690abe1c7424c873f081a103c41c831d0c3e218416c82ca80b70244064816f01fa020c0df862500ba0ba402d861e8107032407e859b010609fc15c83190122060407c40fd810603061e68154810705bc106405d8122029414080c90352068c07e80c10bd90096138827d007e141c0414023820e09f401281c5038e06ac2cd805d00460b7c14b410183fa04240e840e7846208ac10340d98dd61e7c30f40d1858a0ada048c0910c46064430c823301a1024604881010c26036431140918202184c311809104361862048c61b01ce024430540e781ce188a048c0910c4a03440e58094820317b408081fb083e0292080c0950042034413080910c4a081c26f86eb11260292048c0910b9e034404a85ed020201ac15e86188203188c0f48623030a1efa073c1870129034606886230192094c0e040d18bda188c08c86130492186420f824f0c360254047802102fa083430540c9857602960c88618812b05bc2d74091804e183a020c119008102160f687e502761372041c0490bf6041410580a503da020a040c41507c1008e082826d0045005e2f285cf010216ac03d83d50aba005c2f5855f0e7e142c2eb801907261b7c2e6888107060d8c11783b3052a0c9404a8196802f02042d5807b07aa157437a87630ba6157c375801907d6005c2ea81bf08060ba43f582b2802f02042d5807b07aa157437a856708be15a4376850b0b1a175c0c7815f0122054436b8131064e0c9442682cb0f72004400b808481030f542ae855f0a161bac39f80690bbe09c42e785e510b20e0c2c685d70e7617943cf807d83c601f2027c1d90ff2109c39b4019863e013c07380cd01020064089404f819a0694355875f00f60f5400c855d0a1606e200cc31f07aa157438e840b0aa6142c14881cd0ace14c42af86fd0ad2129400c8199031e0324080804f05ea0bb40f784d709720b4c1b9836d07f204a40bd40c9833e06840084019819a0f3c34980c907a2159c29880d100321732068c31f00be03940668553031e060406881c50cd90346179806b007503362a9818f03320c7c1e885670a6206840cf812b01a2040417482670aca11741d88379019a09542f8410182020cea066c29107aa157428581cd0aca11742b385310ad2126409583f30aa6067c0d0818f063e0344066826702920ebc19c83b10efa0a541b6823504ee0b5c28f813681a30c7c2ae850b0d060a440e685670a621c740688011063622143dc830b0451034618f855d0a161a0c2b3853101a104de17e833882570c7c03d83d50aba142c14c85530e3a0a54442819f03421a0c2b385310ad210f409e801104ee0a440e6856508ba03243dc82350055032643280c880a301a42d6404f809e014419e410180ae0ce200cc3d50aba1c742be83d50aba1bd428585d7063e15a424c81a102020a541db8279029e006408d4101831e067c0d083d50b1a159c18f85310ad2126403d8149019a0346185805e819b0c7c3f44053812e014c04c40a9881e10340a6839f01a20b5c40340a38e7e1bac05440618dd61cfc1b7403b80761ad4078866100c21adc2fe80cd0c96028c0c0812b07c20f7c0c985bf00da061434281bb0c66083411d859b053a0a6c08081d10c6204dc0e341bb827e1ce424784970dea11c422f87c50d5a042c15a412b87760f1c0958516832700ec35a8891014606043588619071607a4018818983ea055e10481d08147018435b803b0d6a03c433081c3008607143ba80e50bfa04ac1dd83e102aa028c31985bf00da055c08181d1005a11bc0f6868508b61542095c4030802052c05e839900da08841568106819b03c433080610d6e00ec35a81bb07d606240a587f70731018635886190b3a064c3258007814215bc2bd8575094a14f438e84b302ee0e2c4158887094604ac1ac83b500a2205400380cd00c1064e01d86b503d21864358803b0d6a03c433083df030a1a141f0838b0bfa032c319819304c2096c15a85bf0d5a00843774193818e15542ef849900ca1ce42df40f1804e00ee358803b0c6603c42fe41898d6e04ce1f580b5080503c630c859d00f30e2c03a83d3086e15742b4855f0a9a160c05c84990e7e0ec408d835904c20974133800503ca1334182403b8076192c06586b10c320e2c2ce86730cc217f421b84c50aea14b42a6858307620eb403c80750e0e1c343b980f104ba10240c980ff02660cea01dc5fd0d6200ec30c807587a610dc2b4855f0a9a126439f838b02360d641d882a7000a07fc03a403b8de21ac42df861907a215a424c843d0aba1c742ce86731072205410c8189091617f4017803a84330f442ae871d102a20e42b2845d07161cac18e802a831321dc2fe4157812e027403d80210d5a0364342410983e60daa07ec0fd02120122099c2d5041e1adc17480270b3a055c32586b100f204cc28f83d305fe15742b4855f0ace1c7424c873f0a621a6c207885d0e720b9c269825503ca08620abc189066504ce013859d07a615742b4871d0932103c099811b03260b3400d8078810f046412781f4804b021c08380a5004a166c0ab42ab85ca0aaa0b8c3eb02e10c060f284d30591) (ReplayFast.packedGroup 6 0x12fa014c05f0052016a02fc05f00b7016c2e2405f860e16aa02dc0dd00b6017c20140298b8a0374014808300bf105402f408380b6052c11180b50fed017e2e4808300bd00a62e285b3019a00a42e48081051a023a014c5c5005216ca066c41500521722047c08f0b72013c30b85be811f06141ef405b8776016a041c07d033a16d4027858b0b6e16c404183d7025a15742af805b00521bac2d980d30b7e05b40c084db0096058438e824b0499017e02785b10b720f442b2845d0ace14c422f855d0e3a0f3c13080cd0366162c2db85ad01720dac02f832310820cf202fc26100be007c1bd83b0803f098406c8261003d017e1078213011e017c1ce811f03da05d2014c04f01ba16c4066858b0b6e066401480ef0b720f442ae85670aca1c7422f845d0e561034125839f0b5a20e440a8261057e075402c801f8762007c08f40ef809e03742d880d3010500a606e85b10332013c04183cf0b1616dc2df83d10aba159c37a871d08be1cac40a8839081a092c18c839f036e03bc01484eb028500a62df85b90562076401482a081df0f442af86eb010609bc07687ad0b71016e2d581b300b6171400180dd0b620fac2d98199009e162c2db838b01de17243a185b907ea06141ce81a681df0e2c1e8855d0aca1c7422e88151072092c01540ed83320f5c0f9855d01d31c74073c0470819037603e85c901ce03a441481850b7217140d980dd009e1d0c00140e7882a03a203ec3cf00f9017e1668059090203d402f40dd80b616aa06cc56b059e22e4168404f81ce013c03ec5c500060e2c106813b02aa06041fa839d0201013e02785b080a314fc25a404f8b8a039c2e4804f0b7e000c03a8050809f039c2e480ed0b8a0f4c2af873f0aba1c7402785c101ba100c2088407077616cc1bc84830f4e0e7406c85b8809f039c2e480ed0b8a0f4c2af873f0aba142c2c585b71062189c02780ef080e0de403e835881df03b42e280e70b92013c1e9855f0e7e189c418855d0a16162c2db82e900fa1cda076c1bf01d306742da40e78b8a000c07382490b7e093c2e0811901d616e2073c24309ea037613985aa803f07c42b584d7003e039c16940d3855e034a009c41503d20f7c1f081850d0e008406e83eb0026046c2478491092e1bd4375873f08e2117c085816704921ab206ec68708060ba4146803b03b20a2c3ff8508803b098400e40cf8d0a0bcc34840c9871e0eb2062c321019d02c606280528117159c298855f0dfa157438e82ed011603ca056c2f307ed02961c387e2813b041c0df81c481330f141278080812b177c049c24907c102460348632811f0c7420540838032170202dc06b00b6000c01d86610d62105435a81bf07a2159422e855f0e7e15a424c838b0b3a17f403c8115075a0ec408d83590746097400281d680ff09841c581da80b701ac0018661007610540df86b504c20f642b286b108ba149200ec38b01d9000e05280c90b9e0074058860f037e02541408002803b187c0c8861901220f542b2845d0abe1bac0588083003a05fc25d8611097e058409382d6803b032404881910c32016c30586110b22025403f83d50aba15a42b2871d087a117400e82f105d6024c04780770f7203fc19883aa80ef03a40d080768127064404a807f0c32007417582f10126016c305809107aa157425986f50c220de412a860d027e06640568762811f03bc153809c803b024c30f81910c32016c3058091012a01fc1ea85670a62157c375855d0e3a12cc37a808f0c221644299801d0c1a09540b883790e2e0264048805b0c16006430d83d50abe1bac0908287028e184a049c1910c32016c3058091012a01fc1ea85670a62157c375855d0e3a12cc37a86110b220ba4299801d0c1a0ba4048805b0c16006430d83d50abe1bac09684e70e35007609f8199102a08440b2816309061cac16d8373036e0cfc0778122800701fc04886190c3e00741748307062a218c1e8855f0dd614cc001879d0c25000e048805b0c16187c1e8855f0ad210f42ae86f507ce10041bb83790c22164407c85ed109e024c06e800305c503e602d860b00f6186c07bc12d01b307cc0e8401d8c3e01fc048805b0c16100c23483d5077e0eec00e855d0032184c37a871d0c3603dc39581f30ec901fe04886190c3e03641bc807f0ff2184a060c6eb024101fe058860f01b206fc02d860b01220f5c2ae871d018201bc03d861b04fe07cc15181f703360c641df840304e61cac03f860c818302c4307809107ae157437a81bf018203de02d860b0ec611a206ec36302990366058860f037e09d4203840105120f9c43140d384f6034a06ac1bf01ed03263128083014901de03b821f06460352058c0b10b9d030613985ce816301ac0d982bb0c31026606e82aa803b18640ec809100b6182c308859107ae15742af85670dea1c7439f845f0422026403d872b01620074241409980b61d8c305401d82620dc412c8207040200742b540838122016c30585ed04c618442c883d30aba15a42af85650dea10f437e830d08ba0bcc2e7816f0b5e0aec0008103031a057404187d110d605ec25d84b7018201dc0628099029a00540a0842281830b341d882a700ae0272041c26301220f4c2af830d05ee1bac0b58611042a12f40ae8001012205ec371405d881610340d0832880b701742f6809100b6184c1e885690932)))) (q (q (ReplayFast.packedGroup 6 0x10bc13580178482005a015c05d005600dc023c0b5007500de0138021005601240068045030a07a410e87bf0b5219fc3608037041a00ca01bc271063e007c1c58036808b172c0f480288057007c013802107161b5435a8607009217240158033027608340aa81f3011900ae2d3867d003e0e2c01586bf063e09c401bc045013e01ec0cf81a10a1a14441f882cf08ba09c41c58811016206d2015c01f03e604b40158549008d00ae00f81f3071602e4043865500d600dc2a1853d00ee153401540378172007c1c583590706078c0ef803680d71c7416e80a7049500de38e801f05b201ac01b8304810f1c7437a81990e561d8c04c80cc80d70b5c1878477015e115a02bc2f1072a015a031c36306aa13fc0e74061871615542a584990e7e1bf4049885d10620d6407982f50181015e0ef8060802f01b400b404f8802052c1bb8398801b00343034043809e172a010c0210cd500be0368406803f007c367806b0cce00bc0df80430806104420383e7073208e406b4043803e1b3c017806c801301b40328008805f010c366806b0cce180c02b8639009217141ec855d0ad21c7421e8499005e04540658651102a20e40f5405780861b3430185a3010e15a42af843d09321bac024805d0b8a1ac406d802f022a217401a810d05f5007e00f809a80a7014c420878c803f000c00f8639045a010c366806b0cce068c031401f80861b3433c85a3003e0f542b4855f0932000c301805d0d621bf437582f3112605ac29983f704620e1442e830e803f010c366805d0d62187c30183d50abe1bf41c783f70aca11743758569093210f42ae86790b4602e405480c710ba007c161807b0efa015c0de406380c61942043c04307a61b32021c06b0cce022412980430d9e000c1c781e907c2021c03281c5011b06040ab408980ba1ac402186cf00060e3c05685750aee140c22e80950d16087438986ba808701ac33384150092022405080c9017602f411181c5038e0f9c4478043026a06c439983c7011a056414d8246811301ac3338603082a017402485c507e6100c20887c1011203940c287b30d15035e1208065002f0a9406b8016811f0a1404740df81261b92000c00100ba03c206ec0210cd619642cb807187ae15a424c87550aca11742af884f0e7e157438e838b096a045429280ab04d2089427d884100e210a2068c8390716205402d802a819b0c640378142811f09ec04781d28043008432640bf833e068421e8052804307a40d780030e9202fc3338155041a17cc06f821d0cb6008425a81d90a82117c21d82030f5a07b413781d1048e04e418181ac817f199c0d785f300060e2c3d7865b030a07a40ca81af00060e2c3d7865b0c520344066851d0a220e7405f40d18c5215242aa850b0932110c066c1ed03e6062c33140bf83d210e439c8827034d005e05f8016817702ec00b40bd817a005a064c315002d014e41180528183072418040b581e21a72058c33706120ebc1b683b08157089c115835880d706cc00b80cd00d502a61cf80c880d701ac35840a580421722020c25300810286183801681330ef4074406d84e6005a006c3cf013201742fe8003079e003432a8603014218240bb806c814301742fe8603000607a43df8237096a076407585410a7a17fc22f854d00aa09840fc406d899e17dc10e82b7072e0462006c04900ba17f4036860307fa17bc05080a50c12003420840a580ba17f430183fd0bde028400181e907be08dc2b880eb00aa17fa050c0490b5a105412986090ae2072c11b85f7025e17fa04cc0270be5019e0338016812b0e3c3f140658206005a02ec06b002d015612982b48093019400b4031822e0a9c13440178b9e179401885e9002e177c1ea856508ba16342e6807900ea147429285d100920e7413081d10bb201a40f9808c809304ec02485d0802f005c001401f85de1bf441d82c900021c7437a84f7028201cc05880a8802f007c2f580310bd20f542af86fd0142174c1c787fb07ee0bbc2f280c10bb2175c01885e907aa157c39f82d90a42007c02a85d50aba1c7406585d1002e01742f0839d01ed024e37e839307ed007e04985d1003e00041cd85d4809300c402485e8808f011c28e4093806217a400f80170bc204b40554049802e04b42f0401f800217542e9801f006217a42f28281000601442ec80490ba2005c2f0812d01d901260df802300d9007e00f85e5006217a41e8855d0e3a20e440a855f0e7e175c02d82d90ba204ec2c682cb0096166c0aa401f806217a42eb858d033204fc00b85e1025a17341ea81dd0aba159c2b286f50e3a117c22e814d023a092c17c85e5003e03b42ec40258abe1bac2ae850b004a0122018c0950bca024c2ef80310bd607a41ef81850bb217341e780270baa000c1c5874301320c442f085ab04a2008437785d0812707a404a86fb0b56000c04980d10bb2179400e85cc812b00c42f583cf082a02d2018c5e5079e02d405285ab0062176404a82530ae21de2052c0a50bb2034415b821d0bbe046423a85e0814b02542e680030e72124424981e10a9a05e405282530ba902560f485cd07be06142ec80dd0b56008408d80030922124c39f854d096a029404a40dd87c20f3c1888571058d036632d84150d2103360008666816b009c2ea408f847a08fc14740838eaa0b0202fc36b03f9016e1e8855f0dd6) (q (ReplayFast.packedGroup 5 0x7c003800d00f100463b983b305260314008400d800e007c1c583d10abe1cfc14f805b0aca11743b980570aba1c7441882d90ec200e41824007804e0084015800d04a6007c0f4800700aa0e2c03281c503020622006c05d003e003400980170ae200740264017803e004c1f9800707161a1406780ad021e15d421d853d0a4e2202009c027004200ac0098253001a007c003838b009207040218249008e1ebc00b4013803e003401580270042004c0148049005a098429285490a9a1c74270802f0b9618fc2a883c702aa1eac0c0859b0caa15f40258839102a15aa017c01f04c214942a4871d0056009c0108007082a1cb40fa81e903a20e7400d8155110a18d2016c02b004e00a40248013000e0364424862c805300ac01380210026007c00380470e8607a434880d90c5a02040aa801b0476074414e81f48027003401580270042012400981e9003a00a42e5401d803a007a009c02b004e00840168049001a007c003869101b216e40e0872d00261c0432a83eb016500b601380210056003400f8007008e1d0c34885990cde03640248045005a19541f5813305c100b600f838b027e06640ee83f5073e00b4292877304ba016439585890b0212c442782c0805b007c2a485550a961bd424c884f0105005e348802b004e0084129806500da00bc07d840307ce005c1cc402b80ba00aa00bc239002d00ae003868f0b4e19f40138021003e0e2c35a802b0ae2181c25a836b0a72150429e871d08be15d42a6806510760fdc063851d024e0ba4177825704ca0e743dc82c905a61364016803303fa18f2019c2e3081d00b600f8319064e0aa435f81f1050602943fe402b8d6a001c34780270042007c36a86070e860dac0df802b0c7a04ec0aa801b03f900ae00f80070d1e1d0c01380210716051400a87af0b9100560df80150266027200dc04f02720f9c1d34015837e041c28b809c800f009c010802d008201742d38027004200ac00f80070caa00540658032802b009c01686b50c0e00ac2d3801f000e01242e481fb071600dc35f801b07460e7c03d85a70cfa005201bc02b0b4e007c003802d071609fc0f98049025a051432a80e1077e0744061816c803701ec01b4015802a15bc2bd85750a16126428188010eaa06f200ac83b07ee0bbc16982d109ae112424f81ef024a1f940ad8515003600542528802806f007c1c5851d07ea02fc2aa402d80ba00dc01581fb003e0034024821d00d60224016839d00c21472044c01f071617e2035c5bf0e0a170201bc05d0056007c1c586b5015a15d429e88810766112a015c027004200ac0208027004200ac03286d5037e01b401784030822) (ReplayFast.packedGroup 4 0x1b0401f803d01c600941e84013800e0f3c0df809d002a008c00d805e802300240068001000e007c008804301ba01d2008c0010c9a0004006801f000e00242cb8659002e18a43c1866302760f442ae85650a16117428e839d010a0742004c00d004e00442fb86090bde03540df80cb00460022008c609004e00340df8145000e17dc00a804307a2157437a80130bfe09140084013837e07cc04380118be201b4208400d8032007c003800d002204ec03e83d1086e15a411d81550a9a160c21e806f030214942078335012d004600580110c5a164c31586350026034c319400d8022003403487830b3e1ab433a8012801b002c2c9862b00260242005c00707a200342b4800b001e1b6200cc019000e17dc2f7804907a2157409d820d0e3a05540f9818101cd009e00085f28033001c00c8145003e0e2c02485f70bea163c2ff85ad07a615742b4855f0aca01dc22e877301a617f402d8057016d00861d1851c803b001c028801e802f007c003838b00f20f4403884370ad2157c2a684990e7e149408d835901560a9c00281728023007c003838b063e0f442ae855f0aca079c285871d0e7e11741d1857d00220d52009c01f000e0e2c02d83d10aba15a42af85650e3a129439f805708ba03441c18359042a0eb429281e3093a0e8c09284e8801b))) (q (ReplayFast.packedGroup 3 0x32c0048049003e0e2c0038001002217f42d686df05ee0f442af82ef0146078c2b2845d001a1cfc2b4843d0aba1c7437a81b30bde014c039806280230fcc1e787fb0d2600ea004c001000e085c2f94001800e007c0048011006a0144000807f0086004c07140118012004400e81a48023000400481fb000e007c1e7838b002206fc1e8855f0dd61cfc1b587930bfa097c0c184070776023c0fa81948023002400f838b04c2076c003400d8042007a000c001001200743264009800e007c1c5800d00120044021800f87a201d42af873f0ea20a7c0078070802300440038009001a004c2d4867f0d22005c31f8783040a) (q (ReplayFast.packedGroup 2 0x1264005807f011603041698005090a106a008c01f0002001c1c580110092003c2df87f90025003e00f838b000e003c00440138092007c1c580070002004400483d10aca117400680c701be157c39f822f053e15a424c85bf0b160bbc00b82d9090a13e408880308013017400f8007000200243bd81770be2) (ReplayFast.packedGroup 1 0x180110502000400780670ebd00060088281000e007c00483d10aca1174006800101be157c39f822f02d20e0c1c5829f0ad2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2251000 : (runProg 6 (evenMask 217) (s2251000,get4 s2251000 0) p2251000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h14 h24 h28 h44 h51 h52 h56 h58 h59 h61 h63 h64 h74 h81 h90 h92 h94 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u17 := (R u81 Z811 81)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u81 Z1270 81) 90) 121)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u83 := (R u82 (R u81 (R u65 Z840 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z843 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z847 65) 81) 82)
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u82 (R u81 Z892 81) 82) 90)
  have u86 := (R u90 (R u82 (R u81 Z895 81) 82) 90)
  have u114 := (R u90 (R u82 (R u81 Z899 81) 82) 90)
  have good : Claims4 f s2251000 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1839 u44 44) u52 52),(R (R Z3206 u94 94) u122 122),(R Z3992 u84 84)⟩,⟨Z514,Z2117,Z3472,Z4103⟩,⟨Z798,Z2358,Z3708,Z798⟩,⟨Z1553,Z2758,Z3882,Z1553⟩⟩,⟨⟨Z161,(R u101 Z1901 101),(R (R Z3315 u120 120) u127 127),(R (R Z4012 u51 51) u86 86)⟩,⟨(R u74 Z576 74),Z2217,Z3528,(R Z4122 u51 51)⟩,⟨(R (R Z1044 u5 5) u17 17),Z2389,Z3752,(R (R Z1044 u5 5) u17 17)⟩,⟨(R u63 Z1572 63),(R u56 Z2810 56),Z3925,(R u63 Z1572 63)⟩⟩,⟨⟨(R u71 Z322 71),(R u101 Z1941 101),Z3353,Z4050⟩,⟨(R u7 Z707 7),Z2260,Z3614,Z4145⟩,⟨(R u57 Z1251 57),Z2469,Z3782,(R u57 Z1251 57)⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z3952,(R (R (R Z1632 u24 24) u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R u56 Z2028 56),Z3424,Z4070⟩,⟨(R u71 Z749 71),(R u101 Z2311 101),Z3654,(R u71 Z749 71)⟩,⟨Z1450,(R (R Z2644 u83 83) u113 113),Z3860,Z1450⟩,⟨Z1730,(R (R Z3101 u92 92) u122 122),(R Z3972 u14 14),Z1730⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),Z1852,(R u63 Z3231 63),(R Z3997 u84 84)⟩,⟨Z538,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3503,Z4107⟩,⟨Z804,Z2367,Z3715,Z804⟩,⟨(R u63 Z1557 63),(R u56 Z2765 56),Z3886,(R u63 Z1557 63)⟩⟩,⟨⟨Z247,(R u37 Z1907 37),Z3321,Z4035⟩,⟨Z618,Z2221,Z3574,Z4128⟩,⟨(R (R Z1099 u18 18) u24 24),Z2404,Z3758,(R (R Z1099 u18 18) u24 24)⟩,⟨Z1584,(R u56 Z2862 56),Z3935,Z1584⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 (R u7 Z1971 7) 37),Z3380,Z4055⟩,⟨(R u7 Z716 7),Z2266,Z3618,Z4151⟩,⟨Z1358,Z2485,Z3826,Z1358⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z3039 121),Z3957,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z2033,Z3432,(R Z4074 u51 51)⟩,⟨Z765,Z2329,Z3661,Z765⟩,⟨Z1489,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3864,Z1489⟩,⟨Z1749,(R u121 Z3137 121),(R Z3977 u14 14),Z1749⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 Z1883 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4003 u86 86)⟩,⟨Z551,Z2170,Z3509,Z4112⟩,⟨(R (R Z943 u17 17) u51 51),Z2372,Z3721,(R (R Z943 u17 17) u51 51)⟩,⟨(R u63 Z1562 63),(R u56 Z2769 56),(R Z3901 u86 86),(R u63 Z1562 63)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u37 Z1911 37),Z3328,Z4040⟩,⟨Z635,Z2252,Z3579,(R Z4134 u114 114)⟩,⟨(R u7 Z1148 7),Z2437,Z3762,(R u7 Z1148 7)⟩,⟨(R Z1605 u127 127),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3943,(R Z1605 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R u101 (R u71 Z1997 71) 101),Z3386,(R Z4059 u114 114)⟩,⟨(R u7 Z723 7),Z2271,Z3633,(R Z4159 u51 51)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2511 u17 17) u51 51),Z3830,(R (R Z1366 u28 28) u59 59)⟩,⟨Z1712,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3963 u14 14),Z1712⟩⟩,⟨⟨Z494,(R u57 Z2067 57),Z3437,Z4082⟩,⟨Z777,Z2340,Z3668,Z777⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),(R u37 Z2712 37),Z3874,(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨(R Z1791 u51 51),(R Z3155 u127 127),(R Z3983 u84 84),(R Z1791 u51 51)⟩⟩⟩,⟨⟨⟨Z157,(R u101 Z1891 101),Z3309,(R Z4008 u86 86)⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R Z2195 u44 44) u59 59),Z3515,Z4118⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z2382,Z3739,(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u63 Z1566 63),(R (R (R Z2802 u86 86) u114 114) u120 120),Z3915,(R u63 Z1566 63)⟩⟩,⟨⟨(R u7 Z314 7),(R u101 Z1933 101),Z3335,(R Z4044 u114 114)⟩,⟨(R u74 Z683 74),Z2256,Z3599,Z4140⟩,⟨(R u71 Z1175 71),(R (R Z2456 u44 44) u64 64),Z3775,(R u71 Z1175 71)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3948,(R (R (R Z1628 u24 24) u28 28) u64 64)⟩⟩,⟨⟨(R Z360 u24 24),Z2022,Z3401,Z4065⟩,⟨(R u71 Z742 71),(R u37 Z2285 37),Z3645,(R u71 Z742 71)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z2567 u18 18) u52 52) u58 58),Z3835,(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨Z1726,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3968 u14 14),Z1726⟩⟩,⟨⟨Z500,(R u57 Z2080 57),Z3449,(R Z4091 u114 114)⟩,⟨(R Z782 u14 14),(R Z2351 u14 14),Z3690,(R Z782 u14 14)⟩,⟨Z1515,Z2753,Z3878,Z1515⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z3988 u84 84),(R (R Z1817 u67 67) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z1842 u44 44) u52 52),(R (R Z3207 u94 94) u122 122),(R (R Z3993 u84 84) u114 114)⟩,⟨Z515,Z2122,Z3475,Z4104⟩,⟨Z800,Z2359,Z3710,Z800⟩,⟨Z1554,Z2760,Z3883,Z1554⟩⟩,⟨⟨Z163,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3317,(R Z4014 u86 86)⟩,⟨(R u74 Z585 74),Z2218,Z3531,(R Z4123 u51 51)⟩,⟨(R (R Z1046 u5 5) u17 17),(R u63 Z2392 63),Z3754,(R (R Z1046 u5 5) u17 17)⟩,⟨Z1580,(R u63 (R u56 Z2815 56) 63),(R Z3927 u114 114),Z1580⟩⟩,⟨⟨(R u71 Z330 71),Z1957,Z3359,Z4051⟩,⟨(R u7 Z710 7),Z2261,Z3615,(R Z4147 u114 114)⟩,⟨(R u57 Z1254 57),Z2482,Z3783,(R u57 Z1254 57)⟩,⟨(R (R Z1654 u92 92) u94 94),(R u121 Z3027 121),Z3953,(R (R Z1654 u92 92) u94 94)⟩⟩,⟨⟨(R Z410 u10 10),Z2029,Z3425,Z4071⟩,⟨(R u71 Z751 71),(R u101 Z2313 101),Z3656,(R u71 Z751 71)⟩,⟨(R Z1469 u61 61),(R Z2645 u83 83),Z3861,(R Z1469 u61 61)⟩,⟨Z1732,(R (R Z3102 u92 92) u122 122),(R Z3973 u14 14),Z1732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1866,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z4000 u86 86)⟩,⟨(R (R Z540 u67 67) u73 73),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3505,(R Z4108 u114 114)⟩,⟨Z806,Z2369,Z3716,Z806⟩,⟨Z1558,(R u56 Z2766 56),Z3895,Z1558⟩⟩,⟨⟨Z259,(R u37 Z1908 37),Z3322,Z4036⟩,⟨(R (R Z620 u5 5) u14 14),Z2222,Z3575,Z4129⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z2432 u127 127),Z3759,(R (R Z1102 u18 18) u24 24)⟩,⟨Z1585,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3939 u14 14),Z1585⟩⟩,⟨⟨Z334,(R u37 (R u7 Z1973 7) 37),Z3382,Z4056⟩,⟨(R u7 Z719 7),Z2267,Z3619,(R (R Z4153 u51 51) u114 114)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2486,Z3827,(R (R Z1363 u28 28) u59 59)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z3040 121),Z3958,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z2048,Z3433,Z4076⟩,⟨Z768,Z2330,Z3663,Z768⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3866,(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R u121 Z3138 121),(R Z3978 u14 14),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z1885 37),Z3302,(R Z4005 u86 86)⟩,⟨(R (R Z567 u10 10) u28 28),(R (R Z2191 u44 44) u59 59),Z3510,Z4114⟩,⟨(R (R (R Z991 u18 18) u24 24) u28 28),Z2374,Z3722,(R (R (R Z991 u18 18) u24 24) u28 28)⟩,⟨(R u63 Z1563 63),Z2771,Z3905,(R u63 Z1563 63)⟩⟩,⟨⟨Z288,(R u37 Z1912 37),Z3331,Z4041⟩,⟨(R (R Z647 u69 69) u73 73),Z2253,Z3589,(R Z4135 u51 51)⟩,⟨(R u7 Z1149 7),Z2439,Z3763,(R u7 Z1149 7)⟩,⟨Z1606,(R u57 Z2926 57),Z3944,Z1606⟩⟩,⟨⟨(R u7 Z339 7),(R u101 (R u71 Z1999 71) 101),Z3388,(R Z4060 u51 51)⟩,⟨(R u7 Z725 7),Z2275,Z3635,(R Z4160 u51 51)⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R Z2562 u52 52) u58 58),Z3831,(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨Z1723,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3964 u14 14),Z1723⟩⟩,⟨⟨Z496,(R u57 Z2070 57),Z3439,Z4085⟩,⟨Z778,Z2341,Z3670,Z778⟩,⟨Z1502,(R u37 Z2716 37),Z3875,Z1502⟩,⟨Z1799,Z3158,(R Z3984 u84 84),Z1799⟩⟩⟩,⟨⟨⟨Z158,(R u101 Z1892 101),(R (R Z3311 u120 120) u127 127),(R Z4009 u86 86)⟩,⟨(R (R Z571 u28 28) u44 44),Z2200,Z3519,Z4119⟩,⟨(R (R (R (R Z996 u18 18) u24 24) u28 28) u52 52),Z2383,Z3742,(R (R (R (R Z996 u18 18) u24 24) u28 28) u52 52)⟩,⟨(R u63 Z1568 63),(R (R (R Z2805 u86 86) u114 114) u120 120),Z3918,(R u63 Z1568 63)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1934 101),Z3337,(R Z4045 u51 51)⟩,⟨(R u74 Z685 74),Z2257,Z3602,(R Z4141 u114 114)⟩,⟨(R (R Z1177 u83 83) u85 85),(R (R Z2458 u44 44) u64 64),Z3776,(R (R Z1177 u83 83) u85 85)⟩,⟨(R (R Z1629 u28 28) u64 64),(R u121 Z2935 121),Z3949,(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R u56 Z2023 56),Z3403,Z4067⟩,⟨(R u71 Z745 71),(R u37 Z2291 37),Z3651,(R u71 Z745 71)⟩,⟨(R (R Z1393 u83 83) u89 89),(R Z2641 u113 113),Z3854,(R (R Z1393 u83 83) u89 89)⟩,⟨Z1727,Z3095,(R Z3969 u14 14),Z1727⟩⟩,⟨⟨Z503,(R u121 Z2093 121),Z3467,(R Z4093 u51 51)⟩,⟨Z787,(R Z2353 u14 14),Z3691,Z787⟩,⟨(R (R Z1521 u14 14) u26 26),(R u56 Z2754 56),Z3879,(R (R Z1521 u14 14) u26 26)⟩,⟨Z1818,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z3989 u84 84),Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z1843 u44 44) u52 52),(R (R Z3209 u94 94) u122 122),(R (R Z3994 u51 51) u84 84)⟩,⟨Z519,(R (R Z2138 u44 44) u58 58),Z3500,Z4105⟩,⟨Z802,Z2361,Z3712,Z802⟩,⟨Z1555,Z2762,Z3884,Z1555⟩⟩,⟨⟨Z185,Z1905,Z3318,(R Z4015 u86 86)⟩,⟨(R Z597 u92 92),Z2219,Z3534,Z4126⟩,⟨(R (R Z1049 u5 5) u17 17),(R u63 Z2394 63),Z3756,(R (R Z1049 u5 5) u17 17)⟩,⟨Z1581,(R (R Z2853 u120 120) u127 127),(R Z3929 u51 51),Z1581⟩⟩,⟨⟨(R u71 Z331 71),Z1958,Z3372,Z4053⟩,⟨(R u7 Z713 7),Z2263,Z3616,(R Z4148 u51 51)⟩,⟨Z1341,Z2483,Z3801,Z1341⟩,⟨(R (R Z1655 u92 92) u94 94),(R u121 Z3028 121),(R Z3954 u114 114),(R (R Z1655 u92 92) u94 94)⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R u56 Z2030 56),Z3427,Z4072⟩,⟨Z758,(R u101 Z2317 101),Z3658,Z758⟩,⟨(R Z1470 u61 61),(R (R Z2646 u83 83) u113 113),Z3862,(R Z1470 u61 61)⟩,⟨Z1734,(R (R Z3104 u92 92) u122 122),(R (R Z3974 u14 14) u114 114),Z1734⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1868,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4001 u86 86)⟩,⟨(R (R Z541 u67 67) u73 73),(R u74 Z2156 74),Z3506,(R Z4109 u51 51)⟩,⟨Z922,Z2370,Z3718,Z922⟩,⟨Z1559,(R u56 Z2767 56),(R Z3897 u14 14),Z1559⟩⟩,⟨⟨Z263,(R u37 Z1909 37),Z3324,Z4038⟩,⟨(R (R Z621 u5 5) u14 14),Z2250,Z3577,Z4132⟩,⟨Z1129,(R Z2434 u127 127),Z3760,Z1129⟩,⟨(R Z1603 u127 127),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),(R Z3940 u84 84),(R Z1603 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R u37 (R u7 Z1974 7) 37),Z3384,Z4057⟩,⟨(R u7 Z720 7),Z2268,Z3620,(R Z4155 u114 114)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2487,Z3828,(R (R Z1364 u28 28) u59 59)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u121 Z3041 121),(R (R Z3960 u14 14) u84 84),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u74 (R (R Z488 u66 66) u73 73) 74),Z2055,Z3434,Z4077⟩,⟨Z775,Z2332,Z3665,Z775⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),(R u37 Z2703 37),Z3868,(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨Z1765,(R u121 Z3149 121),(R (R Z3980 u84 84) u86 86),Z1765⟩⟩⟩,⟨⟨⟨Z155,(R u37 (R Z1888 u5 5) 37),Z3303,(R Z4006 u86 86)⟩,⟨(R (R Z568 u10 10) u44 44),(R (R Z2193 u44 44) u59 59),Z3512,Z4115⟩,⟨(R (R (R (R Z992 u18 18) u24 24) u28 28) u52 52),Z2375,Z3724,(R (R (R (R Z992 u18 18) u24 24) u28 28) u52 52)⟩,⟨Z1564,Z2772,Z3907,Z1564⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u37 Z1913 37),Z3332,Z4042⟩,⟨(R (R Z651 u69 69) u73 73),Z2254,Z3591,Z4137⟩,⟨(R u71 Z1163 71),Z2444,Z3764,(R u71 Z1163 71)⟩,⟨Z1609,(R u57 Z2927 57),Z3945,Z1609⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R u71 Z2000 71) 101),Z3390,Z4062⟩,⟨Z728,(R u37 Z2278 37),Z3639,Z4165⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z2563 u18 18) u52 52) u58 58),Z3832,(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨Z1724,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3965 u14 14),Z1724⟩⟩,⟨⟨Z497,(R u57 Z2074 57),Z3443,Z4087⟩,⟨(R Z779 u14 14),Z2343,Z3674,(R Z779 u14 14)⟩,⟨Z1504,(R Z2722 u61 61),Z3876,Z1504⟩,⟨(R (R Z1813 u67 67) u97 97),Z3178,(R Z3985 u84 84),(R (R Z1813 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z159,(R u101 Z1895 101),(R (R Z3312 u120 120) u127 127),(R Z4010 u86 86)⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z2205,Z3524,(R Z4120 u114 114)⟩,⟨Z1025,(R u63 Z2385 63),Z3743,Z1025⟩,⟨(R u63 Z1569 63),Z2806,Z3921,(R u63 Z1569 63)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1937 101),Z3339,Z4047⟩,⟨(R u74 Z691 74),Z2258,Z3603,(R Z4142 u51 51)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z2460 u44 44) u64 64),Z3778,(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R (R Z1630 u24 24) u64 64),(R u121 Z2937 121),Z3950,(R (R Z1630 u24 24) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R u56 Z2025 56),Z3408,Z4068⟩,⟨(R u71 Z746 71),(R Z2299 u61 61),Z3652,(R u71 Z746 71)⟩,⟨Z1447,(R (R Z2642 u83 83) u113 113),Z3858,Z1447⟩,⟨Z1728,(R Z3099 u122 122),(R Z3970 u14 14),Z1728⟩⟩,⟨⟨Z509,(R u121 Z2102 121),Z3469,Z4097⟩,⟨Z794,(R Z2354 u14 14),Z3696,Z794⟩,⟨(R (R Z1525 u14 14) u26 26),(R u56 Z2755 56),Z3880,(R (R Z1525 u14 14) u26 26)⟩,⟨Z1819,(R (R Z3183 u58 58) u61 61),(R Z3990 u84 84),Z1819⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z1844 u44 44) u52 52),(R (R Z3210 u94 94) u122 122),(R Z3996 u84 84)⟩,⟨Z529,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3501,Z4106⟩,⟨Z803,Z2365,Z3713,Z803⟩,⟨Z1556,(R u56 Z2764 56),Z3885,Z1556⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R u37 Z1906 37),Z3319,Z4034⟩,⟨Z599,Z2220,Z3572,Z4127⟩,⟨(R (R Z1098 u18 18) u24 24),(R u63 Z2401 63),Z3757,(R (R Z1098 u18 18) u24 24)⟩,⟨Z1582,(R (R Z2856 u120 120) u127 127),Z3933,Z1582⟩⟩,⟨⟨(R u71 Z332 71),(R u37 (R u7 Z1962 7) 37),Z3373,Z4054⟩,⟨(R u7 Z714 7),Z2265,Z3617,Z4150⟩,⟨Z1355,Z2484,Z3823,Z1355⟩,⟨(R (R Z1658 u92 92) u94 94),(R u121 Z3029 121),(R Z3955 u51 51),(R (R Z1658 u92 92) u94 94)⟩⟩,⟨⟨(R u74 Z479 74),(R u56 Z2031 56),Z3430,(R Z4073 u114 114)⟩,⟨Z764,(R u101 Z2320 101),Z3660,Z764⟩,⟨(R Z1473 u61 61),Z2681,Z3863,(R Z1473 u61 61)⟩,⟨Z1735,(R u121 Z3136 121),(R (R Z3975 u14 14) u51 51),Z1735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 Z1875 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z4002 u86 86)⟩,⟨Z546,(R Z2164 u122 122),Z3508,Z4111⟩,⟨(R (R Z940 u17 17) u51 51),Z2371,Z3719,(R (R Z940 u17 17) u51 51)⟩,⟨(R u63 Z1560 63),(R u56 Z2768 56),(R Z3899 u84 84),(R u63 Z1560 63)⟩⟩,⟨⟨Z266,(R u37 Z1910 37),Z3327,Z4039⟩,⟨(R (R Z623 u5 5) u14 14),Z2251,Z3578,Z4133⟩,⟨(R u7 Z1146 7),Z2435,Z3761,(R u7 Z1146 7)⟩,⟨(R Z1604 u127 127),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),(R Z3941 u86 86),(R Z1604 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R u101 (R u71 Z1988 71) 101),Z3385,Z4058⟩,⟨(R u7 Z722 7),Z2269,Z3632,(R Z4156 u114 114)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u57 Z2493 57),Z3829,(R (R Z1365 u28 28) u59 59)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3052,(R (R Z3961 u14 14) u86 86),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z493,Z2064,Z3436,Z4079⟩,⟨Z776,Z2335,Z3666,Z776⟩,⟨(R (R Z1496 u89 89) u94 94),(R u37 Z2710 37),Z3873,(R (R Z1496 u89 89) u94 94)⟩,⟨(R Z1788 u51 51),(R u121 Z3150 121),(R Z3982 u84 84),(R Z1788 u51 51)⟩⟩⟩,⟨⟨⟨Z156,(R u101 Z1889 101),Z3306,(R Z4007 u86 86)⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z2194 u44 44) u59 59),Z3514,Z4117⟩,⟨(R (R (R Z993 u18 18) u24 24) u52 52),Z2377,Z3733,(R (R (R Z993 u18 18) u24 24) u52 52)⟩,⟨Z1565,(R (R (R Z2801 u86 86) u114 114) u120 120),Z3909,Z1565⟩⟩,⟨⟨(R u7 Z304 7),Z1931,Z3333,Z4043⟩,⟨(R u74 Z679 74),Z2255,Z3598,Z4138⟩,⟨(R u71 Z1165 71),Z2450,Z3769,(R u71 Z1165 71)⟩,⟨(R (R Z1627 u24 24) u28 28),(R u57 Z2928 57),Z3946,(R (R Z1627 u24 24) u28 28)⟩⟩,⟨⟨(R u7 Z343 7),Z2011,Z3395,Z4063⟩,⟨(R u71 Z736 71),(R u37 Z2281 37),Z3644,(R u71 Z736 71)⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R (R Z2565 u18 18) u52 52) u58 58),Z3833,(R (R Z1390 u89 89) u92 92)⟩,⟨Z1725,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3966 u14 14),Z1725⟩⟩,⟨⟨Z499,(R u57 Z2076 57),Z3446,Z4089⟩,⟨(R Z780 u14 14),Z2346,Z3689,(R Z780 u14 14)⟩,⟨Z1509,(R u101 Z2729 101),Z3877,Z1509⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z3987 u84 84),(R (R Z1814 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z160,(R u101 Z1896 101),(R (R Z3314 u120 120) u127 127),(R (R Z4011 u86 86) u114 114)⟩,⟨(R u74 Z573 74),Z2211,Z3525,(R Z4121 u114 114)⟩,⟨Z1032,(R u63 Z2388 63),Z3746,Z1032⟩,⟨(R u63 Z1571 63),(R u63 (R u56 Z2808 56) 63),Z3923,(R u63 Z1571 63)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1939 101),Z3341,Z4048⟩,⟨(R Z702 u94 94),Z2259,Z3613,Z4144⟩,⟨(R u57 Z1248 57),(R (R Z2461 u44 44) u64 64),Z3780,(R u57 Z1248 57)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R u121 Z2940 121),Z3951,(R (R (R Z1631 u24 24) u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R u56 Z2027 56),Z3410,Z4069⟩,⟨(R u71 Z748 71),(R u101 Z2304 101),Z3653,(R u71 Z748 71)⟩,⟨Z1448,(R (R Z2643 u83 83) u113 113),Z3859,Z1448⟩,⟨Z1729,(R (R Z3100 u92 92) u122 122),(R Z3971 u14 14),Z1729⟩⟩,⟨⟨Z512,(R (R Z2112 u73 73) u97 97),Z3470,Z4099⟩,⟨Z796,(R Z2355 u14 14),Z3707,Z796⟩,⟨(R (R Z1526 u14 14) u26 26),(R u56 Z2757 56),Z3881,(R (R Z1526 u14 14) u26 26)⟩,⟨Z1831,Z3187,(R Z3991 u84 84),Z1831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2251000 ok2251000)
