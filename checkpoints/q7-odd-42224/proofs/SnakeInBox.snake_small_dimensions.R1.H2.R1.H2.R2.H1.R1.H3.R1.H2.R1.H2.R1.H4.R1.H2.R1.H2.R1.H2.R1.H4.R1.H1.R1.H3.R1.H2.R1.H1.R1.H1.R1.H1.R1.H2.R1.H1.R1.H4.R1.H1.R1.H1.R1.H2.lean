import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2287748 : Store4 := (node (node (node (node (node (lf 155653) (lf 12819226791) (lf 132507192058031) (lf 155653)) (node (lf 3422724115) (lf 106115557073053) (lf 3309873) (lf 3422724115)) (node (lf 846764701413228692) (lf 43985364615176) (lf 139648178307096) (lf 846764701413228692)) (node (lf 3557105701) (lf 118761685827734) (lf 17047142526) (lf 3557105701))) (node (node (lf 1630343) (lf 106114751766673) (lf 140203706269886) (lf 1630343)) (node (lf 46732801122309) (lf 106115691405487) (lf 3211601) (lf 46732801122309)) (node (lf 14966841503) (lf 114362968211596) (lf 11544100904) (lf 14966841503)) (node (lf 100617059360931) (lf 14967070875) (lf 116561118134336) (lf 100617059360931))) (node (node (lf 95118293082253) (lf 3557179428) (lf 3350935) (lf 95118293082253)) (node (lf 118209782210711) (lf 35738289045536) (lf 10201653272) (lf 118209782210711)) (node (lf 87046201075363972919820304) (lf 123709085556881) (lf 12886310976) (lf 87046201075363972919820304)) (node (lf 1044928033423917192) (lf 105785658223678075989245982) (lf 117661166649416) (lf 1044928033423917192))) (node (node (lf 2214731785) (lf 104465886920854) (lf 3227927) (lf 2214731785)) (node (lf 972865490711134356) (lf 13691846853) (lf 17046757502) (lf 972865490711134356)) (node (lf 1335331) (lf 14497259716) (lf 12080242740) (lf 1335331)) (node (lf 846773498580123788) (lf 1892455) (lf 17047347326) (lf 846773498580123788)))) (node (node (node (lf 548899) (lf 35737416572945) (lf 16175194289) (lf 548899)) (node (lf 1220629) (lf 864795044384964764) (lf 3350935) (lf 1220629)) (node (lf 2214846487) (lf 7969930299079227113608) (lf 12215091228) (lf 2214846487)) (node (lf 99517145063587) (lf 119311441764505) (lf 12482895930) (lf 99517145063587))) (node (node (lf 22541666230281) (lf 132504104607913) (lf 16175079617) (lf 22541666230281)) (node (lf 117108525703317) (lf 105015911309487) (lf 3211615) (lf 117108525703317)) (node (lf 53328528793625) (lf 778319) (lf 105564391079976) (lf 53328528793625)) (node (lf 1384489) (lf 794709) (lf 16107700288) (lf 1384489))) (node (node (lf 253969) (lf 103915996881045) (lf 3162383) (lf 253969)) (node (lf 18143619768341) (lf 12953559217) (lf 12080701492) (lf 18143619768341)) (node (lf 106113677910169) (lf 132506252353681) (lf 1695916) (lf 106113677910169)) (node (lf 163830319898658) (lf 1843297) (lf 139651399532616) (lf 163830319898658))) (node (node (lf 5436088337) (lf 32438948806682) (lf 3178785) (lf 5436088337)) (node (lf 1269787) (lf 56630687899719) (lf 98966247473176) (lf 1269787)) (node (lf 2886000675) (lf 14295793812) (lf 123157382692916) (lf 2886000675)) (node (lf 3288719403) (lf 1071984270166769830) (lf 16107864148) (lf 3288719403)))) (node (node (node (lf 1409359877) (lf 106114751783085) (lf 671794) (lf 1409359877)) (node (lf 29139004465171) (lf 69823350956091) (lf 3227975) (lf 29139004465171)) (node (lf 6375596055) (lf 181425459019842) (lf 109961632350236) (lf 6375596055)) (node (lf 1368103) (lf 123709622493337) (lf 123157785346106) (lf 1368103))) (node (node (lf 9740205152083120300036) (lf 3959857203) (lf 3162371) (lf 9740205152083120300036)) (node (lf 1237015) (lf 140200551866527) (lf 3211631) (lf 1237015)) (node (lf 53328528777241) (lf 1827023) (lf 116559507521576) (lf 53328528777241)) (node (lf 22542538801160) (lf 1826911) (lf 14227767363) (lf 22542538801160))) (node (node (lf 1433745) (lf 12148048020) (lf 3293455) (lf 1433745)) (node (lf 17593863946260) (lf 581699) (lf 1105987) (lf 17593863946260)) (node (lf 123705863938201) (lf 6107619411) (lf 15436447846) (lf 123705863938201)) (node (lf 129205167038635) (lf 15101321377) (lf 14362992726) (lf 129205167038635))) (node (node (lf 10805715081) (lf 855787295844155546) (lf 3211559) (lf 10805715081)) (node (lf 120409073885339) (lf 127008023060679) (lf 10201096216) (lf 120409073885339)) (node (lf 1351843) (lf 51682885648406) (lf 12483739706) (lf 1351843)) (node (lf 4228243499) (lf 132506789159081) (lf 16107880534) (lf 4228243499)))) (node (node (node (lf 4630814725) (lf 132504104607919) (lf 8523726910) (lf 4630814725)) (node (lf 46730922074117) (lf 69823216705567) (lf 3260747) (lf 46730922074117)) (node (lf 10671579287) (lf 1925339) (lf 123155772080156) (lf 10671579287)) (node (lf 100616656707747) (lf 1794139) (lf 12885450816) (lf 100616656707747))) (node (node (lf 110512261243017) (lf 3959840787) (lf 3252619) (lf 110512261243017)) (node (lf 1252047977422446610) (lf 1581121) (lf 3342703) (lf 1252047977422446610)) (node (lf 53328528744465) (lf 1513254010252492816) (lf 139649252048936) (lf 53328528744465)) (node (lf 128104447385737) (lf 69825498701855) (lf 1966147) (lf 128104447385737))) (node (node (lf 1695919) (lf 12752183462) (lf 3227925) (lf 1695919)) (node (lf 84122774184073) (lf 4899512325) (lf 14362402902) (lf 84122774184073)) (node (lf 106113677861009) (lf 5704933397) (lf 102266661453876) (lf 106113677861009)) (node (lf 97318390243469) (lf 1892515) (lf 15436734566) (lf 97318390243469))) (node (node (lf 14027202705) (lf 103916399665309) (lf 3309867) (lf 14027202705)) (node (lf 1286173) (lf 1646665) (lf 116558433779736) (lf 1286173)) (node (lf 29139809902627) (lf 122609976533143) (lf 14228570196) (lf 29139809902627)) (node (lf 7449600047) (lf 69826438291503) (lf 139653010145376) (lf 7449600047))))) (node (node (node (node (lf 286725) (lf 8781505959783715651750) (lf 8855513644349823500462) (lf 286725)) (node (lf 5570207763) (lf 103915996946589) (lf 3195187) (lf 5570207763)) (node (lf 846764701413228684) (lf 114912455614601) (lf 92369446043676) (lf 846764701413228684)) (node (lf 2751766533) (lf 122060220711062) (lf 105565599039546) (lf 2751766533))) (node (node (lf 1122313) (lf 132504104607917) (lf 17114734817) (lf 1122313)) (node (lf 83418980732527781374738436) (lf 106115691405471) (lf 3244381) (lf 83418980732527781374738436)) (node (lf 1318945) (lf 1695823) (lf 98967321215016) (lf 1318945)) (node (lf 127005875298467) (lf 794715) (lf 117660629778496) (lf 127005875298467))) (node (node (lf 112711552966797) (lf 3557179412) (lf 3211529) (lf 112711552966797)) (node (lf 819742003801809030) (lf 35738289045536) (lf 10470088732) (lf 819742003801809030)) (node (lf 88521357631641) (lf 132506252353737) (lf 1409091) (lf 88521357631641)) (node (lf 1044931881915957384) (lf 123710025195735) (lf 123158724870216) (lf 1044931881915957384))) (node (node (lf 3288473609) (lf 1531963) (lf 3277079) (lf 3288473609)) (node (lf 972861642219094152) (lf 14228717765) (lf 85772107743256) (lf 972861642219094152)) (node (lf 2617548835) (lf 118761551593620) (lf 13893009460) (lf 2617548835)) (node (lf 846771849111306380) (lf 7382818886) (lf 117661971955796) (lf 846771849111306380)))) (node (node (node (lf 1161964990027153412) (lf 1369121227842846736) (lf 16175145137) (lf 1161964990027153412)) (node (lf 15944596496403) (lf 1564735) (lf 3178821) (lf 15944596496403)) (node (lf 4228128799) (lf 8560262138234951729288) (lf 102265050841116) (lf 4228128799)) (node (lf 99517413499043) (lf 123709622509721) (lf 13893058618) (lf 99517413499043))) (node (node (lf 40133852274697) (lf 132503030800529) (lf 17047617760) (lf 40133852274697)) (node (lf 117110136316053) (lf 105015911309471) (lf 3244383) (lf 117110136316053)) (node (lf 53330676293663) (lf 909391) (lf 11274838056) (lf 53330676293663)) (node (lf 22542605918217) (lf 794653) (lf 139650862661696) (lf 22542605918217))) (node (node (lf 385055) (lf 103366241058964) (lf 3211535) (lf 385055)) (node (lf 13745439023113) (lf 12953460897) (lf 1491079) (lf 13745439023113)) (node (lf 123705863954585) (lf 5839167571) (lf 14228488276) (lf 123705863954585)) (node (lf 96218878664867) (lf 6510338129) (lf 14227767375) (lf 96218878664867))) (node (node (lf 5436219409) (lf 105015911211163) (lf 3244321) (lf 5436219409)) (node (lf 10404368998033204142098) (lf 12027664488512367419458) (lf 12215058456) (lf 10404368998033204142098)) (node (lf 3422871587) (lf 1761367) (lf 126455917625396) (lf 3422871587)) (node (lf 3288719399) (lf 132506789404873) (lf 139652204838996) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 132503030849709) (lf 2089087) (lf 2483101701)) (node (lf 46732801122323) (lf 69823350956079) (lf 3162443) (lf 46732801122323)) (node (lf 6375858207) (lf 1695949) (lf 13892812828) (lf 6375858207)) (node (lf 56627600613411) (lf 119311307448473) (lf 126456320278586) (lf 56627600613411))) (node (node (lf 92919001391241) (lf 3557187619) (lf 3187075) (lf 92919001391241)) (node (lf 47830433718291) (lf 140200551833775) (lf 3244399) (lf 47830433718291)) (node (lf 35736342732817) (lf 1958095) (lf 123156577386536) (lf 35736342732817)) (node (lf 26391030841352) (lf 69825498701915) (lf 14362001475) (lf 26391030841352))) (node (node (lf 1695889) (lf 103366241058964) (lf 3326223) (lf 1695889)) (node (lf 13745371906056) (lf 680003) (lf 13422878792) (lf 13745371906056)) (node (lf 106113677893777) (lf 5839151123) (lf 1966252) (lf 106113677893777)) (node (lf 102816082649251) (lf 15101272225) (lf 15033172047) (lf 102816082649251))) (node (node (lf 11879456905) (lf 103366643761306) (lf 3227943) (lf 11879456905)) (node (lf 120409073901723) (lf 963883583378350214) (lf 109961363914776) (lf 120409073901723)) (node (lf 11476983971) (lf 47834259308566) (lf 12886392896) (lf 11476983971)) (node (lf 7449468971) (lf 131957033582792) (lf 139652339056726) (lf 7449468971)))) (node (node (node (lf 1122439) (lf 106114751766697) (lf 8523595838) (lf 1122439)) (node (lf 46732801155093) (lf 11732417495893935505438) (lf 3293515) (lf 46732801155093)) (node (lf 14966579355) (lf 128657491869900) (lf 126454307012636) (lf 14966579355)) (node (lf 127004935774371) (lf 778331) (lf 109964048269376) (lf 127004935774371))) (node (node (lf 900803498022609030) (lf 11289668610479358230546) (lf 3285391) (lf 900803498022609030)) (node (lf 100615985504407) (lf 35738356162593) (lf 3252619) (lf 100615985504407)) (node (lf 53330676293657) (lf 1513262256791076880) (lf 12081004596) (lf 53330676293657)) (node (lf 792726454291169416) (lf 69825364451415) (lf 17046683715) (lf 792726454291169416))) (node (node (lf 927837191354318982) (lf 12752183446) (lf 3277077) (lf 927837191354318982)) (node (lf 119307280507029) (lf 5704818693) (lf 15033491552) (lf 119307280507029)) (node (lf 123705863905425) (lf 46734814781461) (lf 105565196386356) (lf 123705863905425)) (node (lf 6936768500368374268044) (lf 1925283) (lf 1966159) (lf 6936768500368374268044))) (node (node (lf 7674638256168252833928) (lf 103916399599773) (lf 3178801) (lf 7674638256168252833928)) (node (lf 18143888236565) (lf 43985364631620) (lf 123155503644696) (lf 18143888236565)) (node (lf 2751766563) (lf 122060287959238) (lf 15033876576) (lf 2751766563)) (node (lf 16040468655) (lf 1648378493358686254) (lf 16108011622) (lf 16040468655))))) (node (node (node (node (lf 548869) (lf 1450033) (lf 9372026984762365821102) (lf 548869)) (node (lf 3422740499) (lf 864795044787683500) (lf 3244351) (lf 3422740499)) (node (lf 846764701413179532) (lf 128107668906181) (lf 11544002588) (lf 846764701413179532)) (node (lf 3557072901) (lf 123709622509781) (lf 12482797626) (lf 3557072901))) (node (node (lf 22541666164741) (lf 132503030833297) (lf 17114734785) (lf 22541666164741)) (node (lf 83418980840616371454885892) (lf 106115691372719) (lf 3277149) (lf 83418980840616371454885892)) (node (lf 35736342749213) (lf 663631) (lf 12215189544) (lf 35736342749213)) (node (lf 127005875364007) (lf 745557) (lf 123158187999296) (lf 127005875364007))) (node (node (lf 112160656195725) (lf 29140413874196) (lf 3293449) (lf 112160656195725)) (node (lf 963857191877664902) (lf 4362469408) (lf 11275395112) (lf 963857191877664902)) (node (lf 106113677910173) (lf 123709085524113) (lf 13423181896) (lf 106113677910173)) (node (lf 1044931881915941000) (lf 140202833862871) (lf 126457259802696) (lf 1044931881915941000))) (node (node (lf 5435957257) (lf 34088820293674) (lf 3244315) (lf 5435957257)) (node (lf 972865490711134344) (lf 14228750533) (lf 92369177608216) (lf 972865490711134344)) (node (lf 2885984291) (lf 14497259668) (lf 116560312827956) (lf 2885984291)) (node (lf 846773498580074636) (lf 7382818854) (lf 123159530176596) (lf 846773498580074636)))) (node (node (node (lf 1335431) (lf 1369129474381430800) (lf 1085498367650955440) (lf 1335431)) (node (lf 29138736029715) (lf 35738356244527) (lf 3227973) (lf 29138736029715)) (node (lf 6375612447) (lf 8560262142083443769480) (lf 105563585773596) (lf 6375612447)) (node (lf 99517413531813) (lf 119311441666201) (lf 116560715481146) (lf 99517413531813))) (node (node (lf 40134926082057) (lf 132504104607889) (lf 17047617728) (lf 40134926082057)) (node (lf 117110136348821) (lf 140200551866551) (lf 3318163) (lf 117110136348821)) (node (lf 18143888220177) (lf 1712335) (lf 11274936360) (lf 18143888220177)) (node (lf 26940786647049) (lf 696349) (lf 13422362691) (lf 26940786647049))) (node (node (lf 1216014783430770704) (lf 12617949348) (lf 3244303) (lf 1216014783430770704)) (node (lf 18143619751945) (lf 869299194305052832) (lf 12483354682) (lf 18143619751945)) (node (lf 88521223381137) (lf 6107603027) (lf 14362706006) (lf 88521223381137)) (node (lf 102816082665643) (lf 6510338081) (lf 14228774996) (lf 102816082665643))) (node (node (lf 2951695242168969035784) (lf 104466222637226) (lf 3277089) (lf 2951695242168969035784)) (node (lf 10404369013426501148690) (lf 12027736546106405347394) (lf 102264782405656) (lf 10404369013426501148690)) (node (lf 11208532131) (lf 52232641470487) (lf 16107601972) (lf 11208532131)) (node (lf 4228259887) (lf 132506789404841) (lf 123159664394326) (lf 4228259887)))) (node (node (node (lf 2483200005) (lf 106114751783081) (lf 69826438225983) (lf 2483200005)) (node (lf 29139004497941) (lf 69823350956063) (lf 3195211) (lf 29139004497941)) (node (lf 10805829783) (lf 1794255) (lf 116558702215196) (lf 10805829783)) (node (lf 56628003282983) (lf 123709622395033) (lf 16107651130) (lf 56628003282983))) (node (node (lf 110511187435657) (lf 3557187603) (lf 3195139) (lf 110511187435657)) (node (lf 47830836387863) (lf 140200551833759) (lf 3285391) (lf 47830836387863)) (node (lf 53330676293661) (lf 1712209) (lf 126455112319016) (lf 53330676293661)) (node (lf 26391030824968) (lf 69825498701911) (lf 15033172035) (lf 26391030824968))) (node (node (lf 1433759) (lf 105015642742935) (lf 3178773) (lf 1433759)) (node (lf 17593863946248) (lf 1613893) (lf 1695879) (lf 17593863946248)) (node (lf 123705863938193) (lf 1744981) (lf 17047060606) (lf 123705863938193)) (node (lf 1053937981860438178) (lf 1013431976446263456) (lf 15034081376) (lf 1053937981860438178))) (node (node (lf 14026940553) (lf 106115557187757) (lf 3309863) (lf 14026940553)) (node (lf 119857371906203) (lf 1035941177416278150) (lf 10201194520) (lf 119857371906203)) (node (lf 1368227) (lf 51682885550102) (lf 1491011) (lf 1368227)) (node (lf 4228243495) (lf 16040943787) (lf 126458870415456) (lf 4228243495)))) (node (node (node (lf 1237127) (lf 97318390276241) (lf 69826371108926) (lf 1237127)) (node (lf 29139004465157) (lf 11732696719070832476190) (lf 3342667) (lf 29139004465157)) (node (lf 12819095703) (lf 14027432133) (lf 16107405340) (lf 12819095703)) (node (lf 100617059377319) (lf 745555) (lf 12885549120) (lf 100617059377319))) (node (node (lf 900812294115631238) (lf 1482805) (lf 3293443) (lf 900812294115631238)) (node (lf 118208171548823) (lf 4362584112) (lf 3187075) (lf 118208171548823)) (node (lf 53330676293649) (lf 114912724066449) (lf 1491116) (lf 53330676293649)) (node (lf 1044931881915957412) (lf 69825364418591) (lf 13893173320) (lf 1044931881915957412))) (node (node (lf 1187857) (lf 12282282134) (lf 3326229) (lf 1187857)) (node (lf 88520954912905) (lf 11953868501719538221060) (lf 15436144742) (lf 88520954912905)) (node (lf 123708011454617) (lf 5704818709) (lf 12080144436) (lf 123708011454617)) (node (lf 846773498580123812) (lf 565285) (lf 1966287) (lf 846773498580123812))) (node (node (lf 1543675923) (lf 106115557138605) (lf 3244337) (lf 1543675923)) (node (lf 2214830101) (lf 40136872591368) (lf 126454038577176) (lf 2214830101)) (node (lf 3557072931) (lf 999917878962077846) (lf 15436529766) (lf 3557072931)) (node (lf 11745452199) (lf 1648386740299874350) (lf 139653412798566) (lf 11745452199))))) (node (node (node (node (lf 286739) (lf 35737416622121) (lf 9372022478413690945710) (lf 286739)) (node (lf 5570256915) (lf 864795044787617948) (lf 3277119) (lf 5570256915)) (node (lf 2214846491) (lf 8560262142083443769540) (lf 98966515908636) (lf 2214846491)) (node (lf 95119098552483) (lf 119311441764553) (lf 109963645616186) (lf 95119098552483))) (node (node (lf 40133852209157) (lf 106114751733905) (lf 17114603713) (lf 40133852209157)) (node (lf 99516339658901) (lf 106115691372703) (lf 3342685) (lf 99516339658901)) (node (lf 35736342749209) (lf 647239) (lf 102265856147496) (lf 35736342749209)) (node (lf 8486285992611741450374) (lf 745501) (lf 126456722931776) (lf 8486285992611741450374))) (node (node (lf 112161729937549) (lf 3557064724) (lf 3178765) (lf 112161729937549)) (node (lf 1253401) (lf 12953575585) (lf 1409159) (lf 1253401)) (node (lf 123705863954589) (lf 132505178546321) (lf 1409103) (lf 123705863954589)) (node (lf 1400875) (lf 123710025162911) (lf 16107765832) (lf 1400875))) (node (node (lf 3288604689) (lf 34088820293658) (lf 3326235) (lf 3288604689)) (node (lf 972865490711117960) (lf 1630279) (lf 11543969816) (lf 972865490711117960)) (node (lf 3422855203) (lf 118761551593620) (lf 117659824472116) (lf 3422855203)) (node (lf 1433647) (lf 6912786470) (lf 126458065109076) (lf 1433647)))) (node (node (node (lf 1327238) (lf 97318524526761) (lf 679987) (lf 1327238)) (node (lf 46730922074131) (lf 35738356244511) (lf 3211591) (lf 46730922074131)) (node (lf 4228112407) (lf 8560262142083443753096) (lf 10469531676) (lf 4228112407)) (node (lf 98967322140834) (lf 123709622493385) (lf 117660227125306) (lf 98967322140834))) (node (node (lf 9740061028098951421956) (lf 7084346957107568115856) (lf 17047486656) (lf 9740061028098951421956)) (node (lf 98966516727957) (lf 140200551866543) (lf 3342687) (lf 98966516727957)) (node (lf 35736342732825) (lf 1695943) (lf 13892911144) (lf 35736342732825)) (node (lf 26391030841380) (lf 1567305452923551772) (lf 1695811) (lf 26391030841380))) (node (node (lf 1302673) (lf 12617949332) (lf 3260687) (lf 1302673)) (node (lf 144128933447761928) (lf 565315) (lf 12886007872) (lf 144128933447761928)) (node (lf 106113677893785) (lf 5704933395) (lf 15033794656) (lf 106113677893785)) (node (lf 102815948431523) (lf 53332622835744) (lf 14362001487) (lf 102815948431523))) (node (node (lf 10805715085) (lf 104466222637210) (lf 3326241) (lf 10805715085)) (node (lf 102815008792731) (lf 12027736550504854511682) (lf 105563317338136) (lf 102815008792731)) (node (lf 11476967587) (lf 51682885648454) (lf 139650057355316) (lf 11476967587)) (node (lf 7449485359) (lf 128108608430249) (lf 126458199326806) (lf 7449485359)))) (node (node (node (lf 4630683653) (lf 132503030849705) (lf 8523726942) (lf 4630683653)) (node (lf 29138736029701) (lf 69823216705583) (lf 3244363) (lf 29138736029701)) (node (lf 12819112095) (lf 1925327) (lf 117658213859356) (lf 12819112095)) (node (lf 1324083581899038754) (lf 1008925627905638600) (lf 139650460008506) (lf 1324083581899038754))) (node (node (lf 110512261177481) (lf 3959840803) (lf 3227907) (lf 110512261177481)) (node (lf 1252017190694215698) (lf 9371810785588751483038) (lf 3309935) (lf 1252017190694215698)) (node (lf 35736342700049) (lf 53331750363153) (lf 16107503656) (lf 35736342700049)) (node (lf 128104447402149) (lf 53332690001951) (lf 15435874371) (lf 128104447402149))) (node (node (lf 1695903) (lf 104465886920854) (lf 3195157) (lf 1695903)) (node (lf 17593863929864) (lf 5704851525) (lf 14228185172) (lf 17593863929864)) (node (lf 123708011454621) (lf 5704933445) (lf 12215287860) (lf 123708011454621)) (node (lf 1053944579064422562) (lf 1925351) (lf 15435874383) (lf 1053944579064422562))) (node (node (lf 14027071633) (lf 103916399665325) (lf 3326247) (lf 14027071633)) (node (lf 119859250970779) (lf 1035945575865442438) (lf 13892780056) (lf 119859250970779)) (node (lf 1351717) (lf 122610110881943) (lf 1695926) (lf 1351717)) (node (lf 7449468967) (lf 1957999) (lf 16107962464) (lf 7449468967)))) (node (node (node (lf 1368199) (lf 132503030833321) (lf 17114587327) (lf 1368199)) (node (lf 46732801187861) (lf 106115691405495) (lf 3178833) (lf 46732801187861)) (node (lf 14966579351) (lf 13758931085) (lf 139648446742556) (lf 14966579351)) (node (lf 127005875314855) (lf 745499) (lf 13893107776) (lf 127005875314855))) (node (node (lf 147336437276676) (lf 29140480991253) (lf 3326211) (lf 147336437276676)) (node (lf 118209782161559) (lf 4362584096) (lf 3219847) (lf 118209782161559)) (node (lf 87046200935750735069642768) (lf 132506252353741) (lf 12483657786) (lf 87046200935750735069642768)) (node (lf 8560081976655523119240) (lf 105784551419033653416149022) (lf 116561655005256) (lf 8560081976655523119240))) (node (node (lf 3288473613) (lf 104465886920854) (lf 3211543) (lf 3288473613)) (node (lf 720660063086346376) (lf 117111747322053) (lf 1966215) (lf 720660063086346376)) (node (lf 8264866511433774596240) (lf 46734747664404) (lf 109963242962996) (lf 8264866511433774596240)) (node (lf 792728653582860428) (lf 557092) (lf 17046683727) (lf 792728653582860428))) (node (node (lf 1812111379) (lf 106115557138589) (lf 3260721) (lf 1812111379)) (node (lf 144131132739452940) (lf 43985364631560) (lf 16107372568) (lf 144131132739452940)) (node (lf 29139809902597) (lf 122060287959190) (lf 1966262) (lf 29139809902597)) (node (lf 16040452267) (lf 140203907735783) (lf 17047617662) (lf 16040452267))))))
set_option maxRecDepth 524288 in
private def p2287748 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa6236dc10b021a106a36cc37d02811b5e1958329082d1b56169841086b708dc1ad46d387720a621adc17b06b610421a7c34f08211b46297831a8d9f0a4420d46cd830a0f7a14cc29908350b06210813b05811b2e14886708d930a4c14a843c8d8f0a4432346c58ac60c6a361c25904ba047406246c1827604bc28c46bf85aa0f7a35ec19103611aee16b83de8d7309fc12746b787660ee430f46b5805204e406b46b3805a06d2357c09504851ab60c5824c8d5713f41ec84c08d4f002c23c81c888a709ec22944af88360afc15e810d07360efc0338441095d1a2e20f83d48d13087410786a68cab061c0cc825d04b202ec154805b006608740dd4211853e09d4166868b0421192610d82cc89b308cc11a843689a7060428144d1839a073c23b805a8987136c00744c18982003a25fc4cb001d12f626b800e8977136400744ad8986003a24dc4e1001d1256262800e8923134c00744898042003a241c4d1001d0bde19782f685e70cbc17942f5865e0bd223bc4d5001d0bbe19382ee85db0c9c17642eb864e0baa177c2d105dd0bb616882ec85d70b441754473891211da237c48908dd119e244846688bb122422e4311895a0c42026c4ad0099002e256800a888b12b42224461897611ca22cc4bb08c1115e25d845888a312ec248423b897e08ea227c4bf0c91040e25f8102889b12fc22b4449897a1122188c49b062108ee241823a809b114402644498892013221ec44d0099002e21e800a880f0cac24a440587e21a221fec32b07f90ce6192833887f70cac1fd43c186520f021dfc329077d0b7616782dc86770c9419d4403855a108201ec01b007900ee00d803a818b007406240c3803a030a0d3c01f034d0c661998402854f0ccc20241e18666101a06ec01b01b903de07b81e1075a1ac428541e18632078413a82a6868f0d1c02644358016195422f431981ee0eb428442a7853e0b32152c235046605fc21b42a1889e0a6a0b7c09b03ad040e21a800a81ef078414080f70aee0b3414f86b10b1503de0f082a105020b3415a8041054a0a7c08182a701ee0c640b742a185421aac3588570899f0ea42bd42a183c20a0414584cf054215c2267c23103ae0224357810085430a04135c2a1008209ac08141e18d5a1acc26786ab0d6607842b984cf0b3e0ab41558213085907860f086b38b061ac6118824306b208c420846af81d2099a0f0c6ad099e1aac2b984cf0b3e0aa415581e100b51ab61d6850c84270894109805a8d5709ec30a41e184f601040f044b5899e05c4007449586220fec24a84bf096111fe1ca834307a911b623f84b508d91aa61d8837a8d4f016c352c01d003e095a31ec039017e18f2351c09b048519661ff83e88c9709ec3254469877a0eec30f437d86fa01320f0c00f039e07821bec449097a11a205ec0bd078e0df2227c65900990d1e25a844e80f7088c0a9834700f51a86011830c8d3f09ec34ec1d104d90d6e1ad83de8d370ccc19783e88d33137400746978162097a15ac2a7054a016a159c2b3056a016a34ac0bf01c91a4e15a868a8d230d2c1b9468f84b60074007468d84b2067402d868b8176096a0edc187039e076a344c22b006e070a343c041029a0412218c4bd0862002a246c4bb0919037603880dd0075127624e83108d0b09dc1294683830206d2318c25d04b60804318468189c2180a33fc28b04c119f613f824a8cf702c4068422185d20f9a108c2210422016a225c44b009919e6055824e8cef02b4127411b823603da33ac19f04b119ce09a82c4892f125c1884671825e0afa337c0bf070119b616b862c8cd700b406b4669817e096a333c0f70201199604d835e894b066412c4499894a10ee188843b0931198e0c883e68cc300b4069461b8296186a32fc0bf04b9197604d82468cb7013414e8659889e12d424344558016028c21884bd08a9195e09182be842f085c02d4493898608b61ec800e843308b410c805a886710cc24983108cab12fc21a41ab8356058c0cb465386960dc217dc2fd00ca0bea328c243081e0d7a327c14f02a21692326c1cf04d9192e157805b01de0aac13742af839a0aba324c49506210abe154826c85470abc158805a84e7073c13941d383a609b2150c2a10545191e1da841a8c2b18541364645855e09b2160c28b0581190e14f825a8c83073c0ee463f855a096a1edc3db063518f61ca815101c918ee0c6821f038918e60cf81c087e70f641f946038c06094231bc2f1070105b60e181c5003e05b231ac199001d0a8e151805a8c67066412b4631822e016a317c19904b90c760c4824c85cb0c34185831d05c918b61a5835e89bf137c007462b899e180a314c6290436087c2d446298a8208a42a944c98992003a263c4c7001d189e1a1830c8c4b133c007462389a6180a310c4cd001d03d608d80f482db05b4007461f809a0c4422584bf0929187616a83668c37056c02d4619815a094a30bc27904a518560e7800e88a701040f24441809a1104229407b808201ea309c2310c230604120460f82760afa0ebc231048505be0f281e102de075a306c18b001d10e6005804d086a12fc2254437801610e421b460b84620902304c00b062210dc25d8496887f002c220843e8c0f019c23dc04d0416112425e847a8c0b0634126426b84f609ac0f042e385c60c82301c189001d18061f6819f0385) (q (ReplayFast.packedGroup 6 0xbca3bcc29f04b11dde0ce82a904b110260cf83e9081206f23bac2830ced1dce16c86088ee3097408e8258803f18d412e401d803a007c12e476f894a13220e2c1c504b91db612c8635803e18d2062c115018905a60b481968ed70a4c3b4c3f908311d9e0c484c08c5718ac1264765863a130a3b1c18909751d86126875f8312131a3adc279049d1a260c4849a8c73062426f4621833212ea21cc283049507160cc84c8806f00dc0e241e9827a0aec132816503d210e208cc1190189009e04b802701ad18660d1825c8a2700f40724073837a01cc0e044cd8a260c6a240c2e907c5110e1418618873f060411a808d0489097e0b981ba844f022439c4215844e085415a805b0176097a076c0bf07120e02018c03107561642067c2470482024404e8233013f10dc1d3849680bf10c424582dc806300c42c184290b2900c601883ad0b1900c604f80ed02ee060429380310b260fbc02f84ed007218e42b8405f81da060429380310b2604bc15f82c5040a0a2c04a809f07de05dc2b8819f04c206fc0588023019d00c6076853f0302149c0c2817d02ee027c17c85850b1212042c884cd073e13b404a812f04860b1411a84d90eba040c232844300be00c43a1810f019d13363af82bc873f00e41c7858b099a0a2c2b886210376083c344861b073d120607681810a4e06140be8177013e16142c48135057e0b1424084ed007204d416282050b2a0fc40e2448183da04d404a86f501ae018c3a1439f8176039207fc0e7022a038a076c09f05f216141208247046608d404e843109160d5416e83de813f03b412383df0112027c16a83690b1903b62c384cd030205f43ad83e105ea1d842c680ed0ce616442c482c5057a0494097813309da0e442b8866f0b1e0ba41f183e703f2065c230843c81db1d842c6818502fa161407680890122025400584ed090203fc035806306020bfc16a82e90b1e0e241b340ff8eba1d5a076c75d030a090c11a84d908ca11f43ab805f809204cc02f80ff073e03b23b0c09f05ae19423afc2bf024a04cc3ae843d086e13643ac475d83de07ac1f2475b8302149c0bb85930eb608142ca83ed0ae2067c0de475b8302149c15e828b0cea15c23acc09104851d5e0c0820a8eab05f421b475382a6051402d4751870e0dea032c06500c20f3a3a7c17d04811d360bd86088e970e8c24b4749879a106a393c2090e4d1d1e12382410e8b025c26c4743889610f408184d9011a090a3a0c11504b51cfe0fa82bc8e7b06040d7473b85260a5430f473985aa0da239bc247054a090a39ac08904a11cce03e80b68e63005c22a472f876a0edc32d472d8156094208fc27d0499030e1c0837b023e030a310c1990c411cae05583648e530b6426c4727827a0b12392c023040a06ea391c18107bd1c8601683008e3f04ac15f41d583fa05cc0ea42178456085a38ec18d04ee093238dc2eb08a2125a38cc0a906c91c5e1a883530c111c56126818b09791c4e12687118316130a233c26701d6119c24e470f8a0e0a0429d4707849a1bf60c584de808f011c08246eb8ba61c3a26bc70d09ad041e1478107057d1ba61ce84108dc700541ef4107820e099a2b0c1ef080d01ee03d858d0ac21654214859d875216422b0c07b0b0613b42c685950e1a16242c283a9074a1644211859709af07c4254c61f024e0a5415f41f1840e0a4c15e416f8316188203dc07b09f207c40b743bf85b6060c1ef41f189fe10a41d484fa82df13bc27a84f10dbe0ea41d284fb09fe108c2808291057e0af436d82090c3d01ee03d816f0b62172c2b2823103ae0904046809702f2002c21b8479092e0e7c134826703e207220b7c16f0ada15742b083a9074a15a4214855b0dbe1b84386861e83b3112c02681030902083437e40c98172035203dc0c90b62172c2f483bf085210942f285eb07560e8c28a849d0a9609fc26b85cd00f6022408281d90af101ee11186d30b96135c2e686b508820a5c20d83cd01ae008c01685bf0af201ec15a82cc877f172c2d885a10dbe1b843868441093a0e8c1cd85e508461b3c2f540c981920eb41d483a5077e023c04c859d0852174c2da84a88b3b16e42ed84a9893a0d6c21f446f890208321dfc2b90dc60efc21484270bb611bc2ff43bf8dc60ae42e985f7092e10941df85f8819303242d4859d0b320eb41d483a50b4a108c2d5849d08de023c04c83590dd111be24b83bf877e00a406b80670dfa1bfc1a78436877f113c254849d08de0a643828141052e034406b841b004a0efc1a580b30dd5032636f83a9074a1b84383870d0e0a0d64387871108461c4c14882bf0192187c25782d106e51c4e2dd861e8e2316e430f470f8b6a187a386c209026e0b12383c32b0ba6176c38384230bbd1c2e28e82830aa51c2628c82830a9d1c1e148841883b3010415a81d8893312641d7467d84fe09f428241d98cfa076416647058dc6187a2a3c5470a86187a381c291057d1c0609b843c8dff00940c181b48dfb06d40b181b28df704ec162412d805204b406b46f98bba0c6a37bc0b104b51bd609486f3821e0342378c23104cd1bbe09a82be8ddb00b40d846eb893a1ba621f86e7846e1042192c32506520f3a372c019020611c2371c2d3059e0d7a370c127051e0afa36fc207051a0af214cc6db0532034236ec1d70aad0d3e11c834e886b10d405c42998222) (ReplayFast.packedGroup 6 0x103410f852f08461784214859f005213dc10285af0646011416281f10e1a04bc36d84410896129c25c8047074a113a029c2a50cb9011e1e485cd075e0a841c7839d073617442de841706de0ba41fd402986660cb42ee800b081a00a4214804707220e2c1ca85cd0ba216f40298333065a1774214859f081a108c2f08205062a0c5c18982bd075a0a4426682f70eb6158c02c85d902521a6a02cc34b05d20dbc15e8057882a0f8a029c333065a1774250840c808f167c1028045865a0cc4162812307a900a6199832d0bba002c20685770baa031c10285af065e0c8c1988333008e0b242cf842f0806162c0148563050a08c410f83a9058a090c29785cd025603b43be82410ba211643bf83cd0e66020c1b840298592167c02c8053008a08bc14380a7005101161028315062e0c4c1418044808f0a9c25085d5040a0c5402b831706620c4c19983ab099a011c111859f085e0b1420181230ccd011e02c8053062608bc1658046854f175418a831706260eac1d484cd01521732094c52f03221cf2022c673099900a61ed82508017152401480450ac616bc1918129079212142f0800b054e061412380a1013a1262153c323062a0c5c196833106260e741d3839b074a133420d8789082e173414a82a10ba20a9c1ea8391071e0dbc27b85bd05d2009c1fd8137096d0a9e091815109ee025c06b8013048d0a861978331070a0dea005c5dd081616bc26a831500ae014c18b83130016075c121824705ee13640bb82a1074e133413d8338854316bc1918496801716bc191800b0b9a024c1d2849709b21d3c21b400b890a17841e482a1073a0e9c1cd841b0f12105c005823f0821002e1aa8089090a17842d78323048208cc11a84d90862002c22a84b30d92122c23a83fb0e1a0f7c0cb82d505ba0f9c1b182e9070a1742150c5af06460a8412084d9092d0a861aa85af06461264048825f82fa1822094c0450ac617742ea825f0a5e0fc42de86cd02520a9a12fc0450ac617542d783230e960604120824707be005c26c4045854200a42ee831500a60c5c18983050a5e0fc42508549031a094412f84cd075a1734055803b008a11dc0dd817303bd097e0c68053014e0a0c01d847704be0772250c21f0a910c162ea8315062e0c4c24285e1060a17341d683a5099a15242ea84850bc216bc191828309ae13dc053878c860b07c42ea85af06460c5418b8313094208242688295060a13341d3861e89a316bc191841b08d212ba250c315062e0cb41988313057a0b14148812305ee0f541c8838f09ee16f40168753036a13340bb8464890b108c2ee42a180520c5418b833106260ccc1e482a10bc2108414583a90dba1734055824f0dde152414184cc88cb02b430b4305815a0c4c1b48365060a0b8219cc4d103b90a861e4802905370ae40ecc413085d00a62ee859f005214bc1f882290b7a10a42ea852f0b3e0c5418b831303b20a6c2b181d70a920bdc13a82a0854f16bc191874b09b2090a150c4d500ae014c23b84d1030e077214dc46504fa15220ecc52f0b3e0c5418b831307561334094856304fe1192094c3a30b5e0c8c366874b09b20904208817d0106182205ac18d049500a62bb859f0bba16bc19182a709ee1e0c2ea81d90ba210942f083b50f16158c32387890d6a0234014823104821dfc3a54029876a16bc05a8049005204e414d83cf090a01ac3bf81b4816b0ed42d78323054204a405a83cf01aa0e8c0168339089e1282150c32305411ad619186b503ae1bd4150478b862a0c5c18983ab099a1e2c35cc0ad0d7107662cf82a709ee1e0c2ea81d90f151e36125818b08ed1e2e1d485cc83b3167c2ee85af065e0c8c18a831706620c4c1bd8383070e02c42de802d0cc202243c380d5026204a426686b90ac6023404b84250bc207641e687888f0710a42ee42a78bba10a42ee85d5062a0c5c189840b084a17843c185d1054e0eac26682810a910a9e323828b054e0b323c1c32f066202fc1c14753825e0b1236ec5d50c1e13da232c31d08ed0f6e0c48476854f0c5418b831302ba053c2ea83ab099909ce3b8877700b509ae2f483a90bed07ee0c0856a83c707ec15341c784f6071c0e7817103c5071e0e3804307b508660c5844283a7027426c41c784f603c413940eb84d60b1c0e9857101f209ac0a784cb0aee051410c81570af610942c080eb0aae09ac0ab86dd049d03ae27582310486025c04683a30da609040bb80eb03ba14f2075c2310aea071c13480eb0eaa11920e9c4cb0aee09ac0e9875284d714f411182cd0f0614f411184cb0aee09aa3c1c78b020203a429e85710f06155c118822304d209040e3817703b91e0e29e878304991e2e2b884290dbb15ec04483a90af202b436e41d383a612fa3c4c41b03f2105a3c3c1390052035225bc04d096d1e16078826e8f07062c25f4781868e118c05c4745848e09043a2874a8eb7029c3ad477f82fe05e421b437d86fa04fa3b9c27b04dd0ece16883b28cab003432a472f859e1dca38bc3290e5d11a619484688d6f0ca435b43b386520eca02fc2cf00bd1c3e16987168c63007431846af84621aba33ec67d0e1d0bde2c5831a8043008417b42f580420bd23bec2bd058a0a3409e843c834f05cc0d3477b8316126a366c2d90d991c6e18e849a86ef0de41bb830887670ed41d9871a8d531aa41e742f38042))) (q (q (ReplayFast.packedGroup 6 0xb9613187b30a06029c3ca41b5872a0fc4172416f875a0a6c1e481b502dd1a96148864a82df1b5c32582910a1614fc0b78438836b0eb436b829b0792192c32a83a503e20a54126817707be0b3c227844b04120b1403081b48cab09dc13c850489eb13d43b384e489eb0eb427184f505360f2432583a5052213b414586a509e213d432a84e68f2f11cc25c47958f56092a086c2bf057a019c086469b8f52138a172c03905c9194e13d879485cb1cac172411d803a1e9a01ec11d0079002e00e800a88130fb4204400d801a1a6a18fc2770f2d02f61c580bc85c30c7c1704607806606ea049c093095f08d412144a982660b12042c415010a194a029c5db00a606a425483bd88320a6c1e483bd057a07bc25743bd8836106415e82bf077a07bc30347cd841e016a372c34b0486091c119823507ca065c372835e8f9706a43d847af81621a42203c7af09d10bde35282f680a7101c29b85db0b7212a402984a90bb614dc1d6829b0f930f2432544a9852212162ca83ad0f39101e25485370b7215b4242870d03e20e943e4840708311f262dc85db0e75121629b84ff0bb60a6c1e483ad0a3a154c242864b8c96106a242c0a705221654242857e86270c4c28144a98f9214dc2ed85b90ed612a23cdc79b0b2912a638683a5095112b612684ad0a091f262b687c789fe0eb42a980450a390c7618e84de85c70cfc1714053857e07c4029870082d71c340f8844b0476059c0b581b085c7010c171437d8e66146a086c10d06f91c060938700890b09ec24247998f3214ea0d9c02d0365014e02986a28cab195439d47c58f560932325c1f1057e043432547c386ba091a3e0c6fd0aa500de1f88217006e06740de403787e2085c01b805a8c4f008431347bf85360c6c2e28021072a00e4337c6270bf50c6e05f831b071619ba288c5110f721512313c3f10c4d1ef616b83df02ee10e42a647bb8a1e145c16b82e907760ef417d861e8f73063421c47b785a20f8a3dac34b02511d9e1d684e30ece093414184e68f67149c13c85028f631eac12847af89da09dc27347ab8f561d7e0c6875e8f571eac290460d8506183412647ad894a131a3d5c18b09291e763ce851c8f53071c26047998f32141a3d3c771042e06ea3d2c53d062b0c5428441ff83fe0782392c1f507c9019603280d488a71e14180422585820894229459f8b3e1462332c09b0486103c12383dd0cc90b0e06b8725058510e605384388f431e842aa47a3810610423d0c64d09351b0e16280470d85066e0c3819b037d107610282bc86530cac194841c8f3f05c424a44ad831612b23cec5530f37071c26f4799838e13223cbc18b0c811e5632684be8f27082409982c28dbb019c36e479187be0b5c2a2478f852215c23c6c18100bf090412383df046608d400b805e8f17090412386cd046608d422a4731846608d43984783814e199a3bdc25d01b20d921bcc0bf0c5e0de2014c2e900511d661f8856c8ea70ba41da8028863718bc244402980520c6a3a7c10f06e11cf62e585b101c51cce2a886f5838e1a622ecc5d90ad5175613b824e81c7038c023c5cd008d038e0f885d480e302fc07180e100e20b2a36ec06b079d1b0e104843c8d0302ac34046b586a601f41b9469b830e06ec107821d00b51a360ce81ba8d0f0c14261467f820611c40cb46678ec6094218dc41b06360f9a0f4c2310486090400a82310522099c38181e90579196617482fc86731a9419c8256803f02fc00f45e18bd617842b14273832208820fec2730aa9069e136825903fa069a32ac05d0581192e15e82bf04120df2318c2d105a616cc1da836e810b113c22f80848c3716bc2c84617836a01841be403585d2144200dc01b006905ce130817304d9178633b85dd850615522ecc3d9099117562e882c5057e082436445d1824a04cc21e40478efe011a2e6c2350eb116f62cf85908b5f153c2cfc1c70985021639980b7010a090a270c4e10b2e0a9c2aa458b8b1a15de2a4854a8ac70eac28f4047808e09022a4c1c70979037e0508246807b013c08b803d01bd078e1f483d703c514be3c48407082d13de0e384ba89af1dec2aa44d5817e18bc34c402f85fa0bec0174379891203b20f4c07f03d105661bc8420829305640a4805a89a3085c30044a184f61282266c01d05660bda0f4c12b03d100d601a805a894f169c1ec862489431a1c16044858d0e00741604477884615fa220c3ed0cb109a613485f488630ab4130440b860e0f6e16f83008673067402d41a383461b0a199c0b101a90cc615f832f821e0352152c2a50a810cb614582be864707b43a1431b832219fa18bc1810a410c560e384be8627071c24a4273838e126a005c00b04e5071e00581c6842b002c10a42178016085a182c00b0ca90c06005831a8423002c10842b580160ad2159c00b05650a8e00582a285ef002c34642138016084a165c00b0c610b26005861a8583002c325405b8016016a153c00b038e003a152c00b038e1892150c3a104dd01e6005851f038e126a03ac07500f2070a142c227060109a61ec84c2845f053c32441d3811a025c21f412985d20dba043c269010e1042022c283008901660a782cc808f074c1234045814e093a014c0b106e9002e0148333065a1774005840d008a15242ea84f7040a0cc419982230b3e0b0421740458a92177419683330016) (ReplayFast.packedGroup 6 0x8c42b8416f835a05bc13683a904d615a2136c1ad084619942b641d5855a09620d6c1ad0e160ea42118708835b032c06383a9057e048c0d6851909b607542a782a704d906b606582bf0246031c0d6826d08461e72136c35500f506b621181ac81fb0afc15e870d024e03f20eac7650a6503f610380fc835b0c7429b40cb810a06b4065809b8ade021404d85bb0bbe1a8c1d28233046a197432880190c1106b60d681d502de09ae1d484db01360d541218231075a164428c865d02ee153c112826a83ab032c0d683a90ad106b633281ac836b042c37941ad8196108c2b64173874a18220b5c69d0631059e2e781668197032c145808502d6165c146828f0b0202140638355035a0b14091807b02e614e20d6c5bb0bbe05cc0d6853882e7129424d416b81960a2c0b78173051a0a3c0b58355018e0ea40da82c5024601ec35241b58b6a174c33b81ad0a6505ae0da81230846031c1aa807b02d506d616284230bb616e42888537035b082407e41738196167406584230b2905be23b84ce82d7144429b40cb819605ac2e9813b064905ae04285df0846176a07ac3a101e904fe32684c281970a2c04280cb025e19543d0828b019604bc32a826f018e04fc1b581190caa05a429e8173098d04fe097813b0caa09b409f865502d3193434784be827f153c2a6853d078a108409f825882cf16cc30f413f87ea0752065c3ad019607b416240fd874a187a065c0cb0de6032c1318085053a121c1a380cd858a018c06b40cb8112195412740998aaa153c2118552810b021415f812702460af403380cb0dae0d54063841903de01ec23d408581960a441d2858505260a5436b8099010a04dc30f409981960a441d285850dae023c04c835d06b21274208843f02ce0f7a065c0fd01960afc093812f057a019c36b8419074a07bc06640fd81960afc09382bd00ce081436b8419074a07bc382808f01320d7407e8547063e1254241805681fb06a423d40cb875a0e940658293052a1b5c07e8137019b033438240fd81961b5c04280cd81361e62065c0cb05260a540668137074a1c742a340cd847a0eb42b080cb035203f4044879481971b5c13183ad0516032c091823d0ac205a4044808f019a0d6409f85030a421e1434f810500861b420b4c3ad074a05a414982950e09032e1d681690dae032a0b4c05d0e1a1314281852505821482065c2c501fa0d641ae808f05260a5423d80cb01aa06b41ef40cb847a098c065813f852a05aa07ec6d7010b0b1406b806305260a541d2870480af0e943a683de80a7015c07e805305360f24042405780ae0a6c07e85cb00a61f2207ec05709f2014c14d813f0b62172c0b48565057e033c07e865282d3152c2f4853102de15e418d816882df0fc40da41698bd216c42e583a7093a11cc2f18531031a15e42df82f30812179c0b4871d0b1905a63b58169044208dc0cb413f80ae16c42e580530f260afc0f883a7024a187a05ec79d0b29015e1d6805305360f241948056810b106415e82bf03de019c36d820b08da04fa02bc64b0779014e14d816f00ae0b8c14580530b6215e42b285e90c1a14c40c0873d0e46091c398824080a70a2c05e8053052a0a4417285590062142c0a8847f076200c428585850b12105c1d28315010a149c31e858e85cb0b941d6828b0c1a0f2436b83a505da0c4c18ac1810f861c8a176c54305260a542a38521062e082430b42e5875a1e620b7c05705c60a4438a82f902de0c520dac0390c7505be148828b02de06d417287a90f550b8e27c829109da139c1d6869a80af0a2c02b8579017b1e3c29e83ad0a91015e3d9828b017a13e42e585b10b7e159417185310cd219d42f185e705d2015c01442e38302038c3c540bd8f660a4c14a829105160b8c17685890b0a161c2ac82d7074a187c336872300ba0bec2c7852705ce02fc05e833885db0a2c1498295075a1b5c1d2879901260df41a585c10cda16b4227848f08be0bb405b83728cdb0d2c16b866d0822175611f83de8b830d2c04986d70baa10442d68233093a021421f80a1077e1b921bec6d706fa19a42e0437d8d761b340be86090cd216ca171c05305220a2c27684e7075a138c171837c8f671ecc2bc83158f1e14f41d683148f670a443d987158b1a152c13b87148f670a44145816f036a1ea42c987ab8cea149a3d4c7c5075a19523d3c2770c99086610c84c28ecf0864007475b8a060a0c29045618caa141c13d853a893f00ac17f4449873615821a4c34907a90cee224849f067505ae0b584108e6f1c04355c7470efe023439b465382fa061432946a58a6619de25284c28ca7090c1d382350c1109e613c867686a30e6c1a8836e83bf0b840ef44a9841212a2313c3910e31185e149829501c6185c162460d872a00e433486750c4d175617480570f69152632985088a5b022430e416984ca08843b581688a23129426f44f58a96152428a44938522114e3d484ec86fb09ec34f845285cb1efc29a41b58d560eb414d83c9036a0074172860d0dae1a9428542e58dae1a9429f41b5875a0df40da875b0baa14120dac0a7092505be27a82e502de0a6c02983ad07c214b418d8021036a14b414d83c90dae1dac28887670f7a1ed41748057021914b6296852705220ef2172c4f502de014c1d6829b07c21dac36b82e5063600840da85110eb61d9e28b87bb0f69)) (q (ReplayFast.packedGroup 6 0xdb42a7835d0b4a0a0411787130ad108be11784fb01f2174c2da8266845f153c1ae85a5050203e432787b9045e15a42cf8591077a02240eb43bd8a9e0a040828041056a15ea1aec3bd09f60d742a786870af50d762c883bd09f6153c2e985b506ba03e43dc856904cb1ac4132435d8b220ef427d835d0a320eb42f283c504620f5a1e2c519075a17941de84fb074e0d742e985b5092e0f141ebc72d0ad10f1628c85b504860904048809a86bb0d742a743bd8a9e0d7404285e5077a0f142b480f90ba616d42d782670b210f16221854e877b14642bd84c3094a0a2c33843a180260b2401c82f2871b07e41fe43898176144a1bec27d0e250dc6055837104a10de61c4807086e305c4007436d8b7a14621aec18709850d660c583da86930a3c1a0c125057d0cbe05d805a84db02cc069401d803a09b20f9c01d03e501ce00e8072806f007401b4225803a0892153c01d054d08b600e822c829300740a442c9803a0b2210ac01d0429085e00e82168423007410840f7803a03da15ac01d0569084e00e821280b7007402d43238f8209320ffc57301d71424075857e801f007400740cb87c207fa009c0cb0025066e0cd801283c7078c00941a787c2069a116c22d00250bd630c80128347068c00942f18cea004a164c4d100250a8e31b8012834b069400942a185e2004a144c4010025089e1ec8012833f067c00941fb87da004a0f0c3ef002507661f5801283a30fa400941af87fe004a0c5c3d7002500861f0802083130f840f0416b87c20bd20b2c601002503d60fc83e481e706bc03181b080cb04e4032401d803a132a049c1770d7d004e00985f5012607642d3407f80fe075a049c18901e6089c07a85c50126164c0c4856b046207ec2eb857d09aa17bc305817d02c903d60fd80130bea03cc1c880f5007215f41bc80210cdd03d60798189044d03ce0498593031215ac35885e68127024c00985f503f6031c07985fd0c4e014a079c5fb0026108c2fa40938afa0ae40c48093051207ec1be83228127154428d81fb002617d42db84dd0126062c14583a107220cbc151815b06821a2a049c51b057207ec00985f509ba03d404983a1072205ac216857d055e1a7413782c9060203cc1a4805a82d7004c2fa8093084615f4157816b0805024e14580930bfa16dc18940f58b6e03d4145841f065d03d6150830103a203d2197c3130bf90c8e29a83050d3101fe03f860a844f089c29a41fb83f6164c0c4856b09fa175c2db85510dea146c04fc095054a090c1238233030a027a0fdc1890ad607ec009823106aa13f42eb85b70486025413241fb8bce13f404285a7002617d40ecc4290bf504ae1c3837e814302843288019048d03f604d849680b30e3434a40138bf606242b585d70b6e004c29a8181019e154428d860b06b9004e2be81890ad6175c2db801306b213f2009c4050026169c11484250bfa0164145864709aa17ba02cc05905021542049c2ad0af9004e15c83c903b206242b585d70b6e17f404984fd02760a9400982bf058a02540f6851b0e66164c11886e102561b7403180d501fa0db4208412b88f61aac21e4093864615f4202809309ba12842a84093880a03e406381890ad6175c2c9823103ae182c00a81fb058a04ac3be845701261e8c0514093831215ac30585b70126026a0fdc1890ad6164c30581770afa08140fd83c50a690c8e2be81890ad6175c2db80890486075c123840f0b2605dc00984fd064617bc399851b0ce604d4377820503da1a641e085350e4e1b0c38b874e864716dc2eb81890ad6022400984fd03ae0cbc2c94013848608cc123813b01a2035c15f82c5021e018c0098322831306242be411382260dc20c5c4dd0c2906260c58189023e15420bac17504b106260c484090bea108c2fd41898bfa169c0c485e70587021402941898b4e10fc04483bd01561a6428d84fd025e0fd40c4819909fa0344058825705160b0a1fac5a7087e0ef41fa443f83160942204c3a90bce0b04202c3ab0a350df61be851a8317062c2a843f58a360df429a43c58d320f060cc860709990ef605680a70bce021427e418b83161a621bec55106fa0e861d685e686fb0df41d585f486fb17ec11383a109520e9c1be859304ee1ab434c437d8bae16dc36f861f051e0df21d0c4dd0ece146a113c56b03f6091c113872286fb16dc18984230bf90d7637a859286b30a941a3c74b01361d12192c09b0e8d09c613883a90b4109c6138855b058215ca152c08d095d05ce049817284e30604152832484cf08c4351826584621ba424c411b8742046a0b2c4110d9a1c3a03fc081002a0994133816500fe1a9a07ac0f504e10cbe05f863e865300ac09c80d4864b182c2c1431b854a143218cc2910627106c20c844905790bb61da837485cb139c22984e2856708c41d4860b03ae0eac0c2817d0f4611520f9c259080a0aca040c29704ca07cc20c400d83320032008c0d101aa0044052808301021042171c4a9074e1cea160c01d001e02b40b88250853b0c3c18483eb00410a6e056801d0c0509b60ad8149085d042e085832e82df0cac25b83fc81fb02e436e8459073612ac1e0407380e61f340de40cb833e110204dc1850ea90216042816f013614e4042816f0b76177c06580fc813705bc042809b02de02141d6851f0bba1c6a135c1eb057905be1d6816e835b) (ReplayFast.packedGroup 6 0xc142a640fb8e06107c07d81d6885f07dc33f441f85221bc2107c20f0d1906f62e381b98372157c0de841f09210f061e0822b0999107e0b8859b0b5a151410f83050782161c2e4821584620a4403f41bd8922061c2a241b98c4606f40dc8491033204720dcc1710b36031c01981b9099a17243968052837b08542a284910332061c0de4215843e15120b8c00f02e208520b7c3e702de0f8a17bc2e90d21085631a8215037600cc15a82f6881716e420f8405081610b61ea842b891a10ac04183de8857006416e4405880a10a604183d4884f044c38c442382b6052c02d441f8b72154c067851d04ca1e6a205c6b1090910261d6851c84e302ac029422984e21432069c22905990186068806101a5101612083df0e520f5205cc19f0ef101f603e80b908be113405244038b76033e06783a70b9a0232187c6890b020c3c2018501010a17ac128800f015a147c044812f0ce20a2c33d8632861f16ac18785ab0a3e0eac09f85fe861f09fc38d40bf875a147a02cc3f1031e0c3a00ec059017e007416544038d0217ac1d6851f0f7215520b7c1f702dd10061b283ab0225006600c8017048d0ffe0a0805a831b06340cf81fb043e06f21fac28f0e3d0fbe171867087db063c1864083813608d4208808304850fae144840c8713013c1c443c785ea126a0c5c2a10ea207640c540fd85ba12341c1406180c20f1a046c08d01f90df6046837c841b02341064265811a09921a3c08d068d05ce046817284cf023413342e3811a0b8a02bc08d00ad0cee046833a87d3023439d43e1811a1c02086c08d02190f66046847a81c7023407141e9811a07a21ebc08d0e5d033e04680ce87ab02343a543d3811a1d0a1e8c08d0e1d0f260468466878f023436c43c5811a1b221e1c08d0c3d0ef60468498872f02343824311811a0c421cac08d08650e46046843a871f0234227438b811a12721c2c08d08950136046804c8707023424b435d811a1822184c08d0cb506ce0d9830886af0214275434989ce02142a0418b831e03b413482a10316102a1a2c2a10ea10236046822c8687045c3a0401d80a2007219fc3c908550cae1e4842e864f0f241cb415f8792057a023c3d5008d056e0ad8046828f051c023414b8296011a134c3c3008d05760ae804684bf0e14023425787a6011a10dc38b008d08661ca804683670d14023418f8686011a0bfc3c7008d05e61e8804682af0cfc02341558846011a0a8c151008d05060aa8046827f10a402341138722011a084c427008d03d60ab804681db0e3c023409f805a0bfa046c32706560f8a03cc0f10ee5012e03c8554808f09a4023856906ae153c02582190a31012e02385690a9e012c38880470ad2153c04f808d0b21027e02385690bee153c34284c3077a0c7c11185a4811b0d2408f85a48097086c29985f7032a1d741f281f907f20af40c74047843614cc2e985b5011a1694025809f0a32011c2e88207032a03d415e409f827e186a046c21b0a6606042a7860b0b2209d42d78519048e02542bd84fb055e0524108404b843614cc2d2842f058a0afc10482070302104c02585ed0ba6182c120865b081e043c089404b843614cc1ab85b506d6027c2e1816b0af603b427d802d009606440c9808d0ad2042401380d501ae02c403e8383086a0ec4085841b0bf2107c12b4109811a15a410d8533009606541ab809f02d615ec07684fb0ba616d408487370b4904262da85d3043614cc04f85c306ae05ac2bd80ed09f600b40258195011a15a41e285f7057210942fc86db0db2019c341408d86ae027c0b5857b01da13ec046835d06ae169416086c0811b15ec0258191013e170c10d853306ae05ac07684fb005a153c06a80d7016202241c18261045e107c217404b813e170c10d853306ae05ac2bd80ed09f600b41b5854f0ba606cc0d88177009615a408f84430b4a146436084a9040e0afc06a80d7021601f43c0404b843614cc04f85c306ae05ac2bd80ed09f600b40d881b306d6174c2da817f02f2012c33080d702120a9421a404b82f205fc04a808d0efe11ac23e804900ce0834025820702810836033847d0e020832024c0d5086a012c024810b057e08320c7c25f0b49027e1ab809f031e0b9c076857a831f027c1f381910cbe15ea04fc357070e15ec10d85330a9e063c16a83df02ee06042b4811f013d063e2a783d907ae1c4410d854f0ba616d42b4860b019e164428c81c7031d0f5e1ec85f70a9e174c2da83d70ad2182c0678591044a14621ebc35707ae153a1ecc357043614cc2a78177030215a41ebc11f06ce0ef42d243c5812a011c09680d701a6042421e43bd843614cc1ab854f015a02ac261851909f604bc16282bf040e0a2c1a487a70b2102be07c80ae827f086c3098532813f13ec2e985b50b4a0ef42c885af0a32027c09f43bd843614cc309813f8ad2086c29983570a9e0b0428c86c1058a0afc103828b0692164413b813e8693086c29983a709520d24375437d8302033a1aec37d0a9d0d5e1ae85190bca086c29985d30b6a16bc2c883a5069e0efc304817b0dce0d5c1ef435d875a179212fc4250bf108be13e824e843b0874107805a84370d742d281a90a9e0db42b4821b0b2208bc28c85d30b6a097a1b6c27d0f89097e1188243013a024430583a704bd086e2a7835d0b4a09d4261818704361902117c54f01f2)))) (q (q (ReplayFast.packedGroup 6 0xec4023400b80160ea4009400b801604fc2a940138aa6002c2a580130a761ae428283ab004d004e009803d0aaa002c145829f0a7e08c42a1807e807b1db42a9831700be150c2028027827e002a009c553084a002e01e800b0302004c02f803d062a002a009c013007a002c0c082f90f2206042a187230482091c00c8233046a0df422a4013807a002c2a081810a860214391870d00be090400c802d0d6608cc26c8207041a0cc41e9400b808a150401e800b09ce0d240388545004e15541568543054a0c9425985210aa6012405d843101fe036c00981af02b20bca06dc3e50eba1cfa05dc19107ca067a024c0db07f9009e2a182a5064a12cc251847d019e0d1c1d7839b073a105c3c4841b07f60f841e28129058a009c031841104660122038c00b0692139c2908541007a150c2a983f1054a0c9405d819f01fe048415e86fb052601c2090c54303da183c189807081ff11f400584e70a820f8416282bf04160a2c031815a81770a9419282f900be06140be810308e202ec1f283f701b60f841628347040a063c20640db83f207bc15e40bb832e07d4135409385d600561f183e703ee065a005c5210a82002c2a28039002a067c0f082f103860a2c20e40158a42002c2a28039003e0dac0638541004200542aa8053072602ec04983f10aa5024e0e08093061502ee0cc84c6802b148402282ad0f59002e01e8521003e01142a18015046608d43668099033e002c3b880330592154a04cc221085e120200ac03d0a42007c2a18243048200540bb817d0132088417484810d6a10ba04cc521008a15040cf82f100160a2c019841d03750116290853f008a152c1a4801f007a08c41a58410808b148402284e7007a02ec04c8544817714fc2a18405019e099204cc53f007a08c401c83930486022407f85530c1605dc01b4045807a14fc1188543008a14fc2a186af04cd0116120817d0486074c1d1838a807b15042a1853b007a152c02285450176139c06d8099024214fc0b7c2910d96106c307816187360ef2090c5210ec2048432a8295052604bc16283d9005601ac14280d6813301142a280bb09ce150406d8413007a152c29d809902420a2c29d854b024200b42a182e30a0a11940bb81b10d66064415d815b8d2e0352090c67104f2141206dc0450a8a02ec2738541007a152c29d85550582141409780db050e098c156876d0a420b1433880e583da00b4104810b0611036e05d84e70a8200f42a5853b0582141409780450a8a1d84290802d0ce219ac06a828b011202c4129826102ee1af205dc5410a7600f42a580bb0aaa0b042828553017f0eac0aa40bb8a9614ec05583790a9a093c2a180bb0ac214fc14886c708360eec1de40bb81561002022c03d0a9614ec0228761017615841d580bf0492003c0cc8771006e154a05fc0ed04a205dc35f8366817714ec01e854b008a1d8414d8286813315542a085430a7e0a4436f86e10e1a106c1c2839b071d011601e854b0a7601141608504808b14842a0803d0a96011427383ab0a86154c1f7807182aa1552022c3710a7500f61d4854106aa0b0c04c401d87e205ba00dc01b06e217aa00dc4d7017600f426b804500e2172400e85f301b60b5400d80bf04b2068424d40bf803a02fc072825d01b20942072c5ff031e0a7200dc05b0036056c0d980e505ce1eba05fc2550402016c00d83c0803b19a432f801d0402006a038c2d701b617cc03880a7017d036e39a862c808b036c090821b008a17ca090c0db05f20d5419386690516155421c86ef0a3d036e2e482190177155421c856280eb1c9c1e1404584a2126c06d825d04e60bd201ec0bb04b601140638271022e011405d80c7007a03841c98052808b1a4c05d80750bd602ac12d828b022e00f402280e080eb02ec12d83a90176097434980bb078e0644090811700ea17241c4821b044217ca03ac2190bfe063c023404584321bbc2aa80450a3d0156063805500a615bc03a81550ad9015602a84c902c202ec0dc416180aa01d408984330596039202ac055099205842ae801f035200e401980d90abe133417a856f05d200a41dd83e707c60fe40cb814b88e60e2a02ac07502260714019805500b602ec0a580e080ab071401c8075022614ec2648055043a061c0e581df06cd071603a811301fe13240dcc00d0a7505be01c821907d901d600f81c5017602c40b7856f0372016c01981d500ea067c16481c303c60b9c17641d5803e05bc2b783b508360a2c0ea41b9803e05bc2b781c5017606e436385590552075617887530eb2157a0dcc01f037200e42af84c90ea6089a0dcc19d0386085c2b6416f899a05bc00f81c501760dac03a83a10ad901d6019801f03720dac01080750abe08840c881c3045615b203ac03307260c34264819900e905be3ac801f0826071405d80b106d6157c2b683a105d20dd41db84cd00ba05ba0dcc1c50ede095426480c7038a159400f80530ade02c42b681f3044e0bdc0dc401f803e0752219c0330783056c07241e98cd207562f88621097607a41e081d502ee1d8c219858e887b00840cf44338c16159a0f4c4330a2e05c42d185f3018e10f42b385b30102163c27b854c810308c414881e908360204086443d88661e0c28b443382e2168c2f980c70866159c02980ab0ccd10ce0b884330b4510ee319800e886717cc25d80fb0b1e) (q (ReplayFast.packedGroup 6 0x55400c40a98336003a050c1510021012e0548010806b072c008401b838e004200cc0190a72160401a8501003615bc02585bb05660282025c01b0ade034c2cb84030095034e00d856f0b76100c13240b98846039c0708033065d02862cb81ef093501be04a8010803301bc05080c7003615bc2dd818107be091c1208019046608d40b98454816f109c00840a18036100c2b7401b8036047c2d5407981ea004203bc1110021006e00d806f8a0200d603c85fe8017002c008401b861e006c2c040318c2600c2008c51d002203fc01a80db016e142c050850301ca142409f80b902e207840698779068606740af818900de01dc0ea81b70819039605b850b01ca0042050c5090352004406d80b70a1606bc08785070302004405b850b053e03fc06d80a10ef20b340c881a5029206c4271802d00bd043e25680db816e142c06d8010816f143c0818507016e0042081c231008902de33e84ac813710a43054035884a004628680a10a1e00d4008809b02ea142c28e83bd07361b3c0aa851e813712b401a407f82b2003a008c0350142145400884e3015601fc0bb873907bd01fe01a80a10e5a1452008c50f0a1a00d41ea8457014208f4116813b0c1e1bec008807f021e01d41ec850300c61d7c39a80d680cf02ac3e540358a0e00d428783d50142101421540358a0e019c01a80a10a1e0ef201ac035045a028428a839b073a104411f83df00be0b54094836304be145a033c089006b1434116850f0486091c284840f046608d42698181030a026c081851d043a11f41ea845f08e2019c00a828b052a0b9c09284e3016e07a400e8034824b08b4286850f048e090c10e8235013611f403383c501f603361f080cc806b00d41b9410786a20ef2050c0a10a160e941a78107081e08dc09282db0dc60d7a092c3a50a1e0d72083c1310a1a0214271850f020e10441e4834b0516145c3348508814304c428683550586147c28481250262143405083550586147c156808509c6143c3348517069610440bec23302e504961568561024904c628e83a9027d039614f8508809b1b74026407980f20394098851f0b7605f429c830f0ade0a941ea81fd0136182c2cb417d81ca01e4098851f045e15bc00583a90bd5039603c817d010a04bc2f5851f01ca002c2b740e58a3e16ec115408b811609b203cc0e5075201e42b785e101c9074e059808b01a1039603c856f01ca047e26b811e81cb16ac03c856f0492147c16281d3061e14e4103870d074e19c42dd83c3061e14e437081b501ca02242e480ed06c9092603c856f0016074a03cc0790b760892117c3ab0a3e184c270407980f2074e2f5808502f901e603c817d827e16aa03cc0790b920b1415f85bb01260254115851e812707b433580d7036a00ac1ec407986aa16ec17c81d300f20dac0c582a500be06040be81850206123c238809283a70be41f8878d0a7101e60e980ed031e16ec11780950a3e04fc2d58267057e01e42cb422f8b02091c06b81770302008c29c81cd061a10f40df41d3845e03b40c785bb00420c34183802305aa0f7c0c0817d030a0a9406b81d3086e040c25c847d08e204fc10d80670b5508be1ac80ed06c108ae13384e0844b0a941a340c382d6030a03cc28b00f1088e09a8536843f15cc2b880db03fd08760c0817d030a08d426c810308fa12cc238821b00cf0af415f875d00ce1d5a10dc38d00e20f9210bc2d700ad084e0ba81b90b0508462b983570af10806100800e80171dd400541218242002a107c20f001506360c6800a841708bc005407980f2002a100c6ad0015066e0cd800a801b003400540b5816a002a0fcc605001501ce039800a83eb089400541c7838e002a0f9c649001507be182800a83cb084400540f781ee002a0edc1db0015078e109800a83c31a7400541df855e002a020c0410015073e0e7800a8087010c00541dd83ba002a0eac1e50015073610f800a83970a0400541c584f6002a0e1c283001506e613e800a834317a40d087c68367002c13e87068343002c37e81a0835f0a7c0d341a18bd202142d4811f823e002a0c3c71d001504d60b48135063a05d613b800a82b30c7c00541358afe04d40ac856d0352056e1b6800a82b3165409a817109fe0564357851c826b16a40ad857f02b2147409a817482b7056c2f481590811056e2d481590a3a056c27f812f0afe05d626f832d02e9056e205856d02261caa0acc16902b605642d4415b82b613fc04285e9058215fa0adc15b014e05a6205856c82b7102c2b6863904a1056613f831c827b073400540a388ba028a099c2d107cd01d61d18074809b013423740e381c613ba092c1690015048613b816881c7038c27883ab0746138c0058121024a124c15f412585761d22090c2bd058a04f41f440e3801613c407d80e309c6124c086841a81f71dac149831281c713c407d82c5057e081414884ed01c61394067800b09d2101c30240e3801613c4071812081f70e9c278812502660f0a040c0fb01010486274831f0981015602a855682230a9c00540138246004a07fc2230015036e13a800a81771abc018406980560bfc03480d481070ba41f181f7002a19fc23a8353009a0dcc088812880ff07e4392407183ea065a017c015005e111423a4049828e0ffa022c24101061ba41c1403d8dd20ef2013c1af0841002e005853c8027) (ReplayFast.packedGroup 6 0x4ec013801703520eac005855d045a008c2ac86fb057e0e8c1ea86e10eba115c230838f078612c4031821b0006035a011c0270f31001602780170032052409a8005004613c427983f1005e033c275807309d100be1aa802f09e210b2011c135000a0eac1aa81cd01a60154216809b0b5900161d58005004600be274875f0145008e2788404800b0eac0698135039a06a402a840505a2001400482cf0aea0bf4017802302c9028e0568250809f006405580a30ab6013c1d5831a813700e41f8816c809f166404d8582802f006400b804f0a520494013852301ca093c1d580ac809f013c04ec3ab0031013e00b8111010a024400c800b0276021404880270aba03c402785590e1a0e8c370815e809f009c0638561009e0404065809d023602c413780d5019a0464011802d0602157c19e82df06ee0d12078c07702c1005e055801709ca03d400c801709ca14ac0558523019e148c292815301e2149a0a9c52b013503c604e805301e2033413740f180a6012c04e81e101e2001c36840178156006400b80a38756002a019c1270cf1005e08880ab06aa00640a98033002e13a2019c01906aa005c2ae83ab014600cc2ac40a3809602742b080f1023609bc00380cd0d89005e0c08611048e0f7c1d18235002e0b3c1c583ab0145054e0a981618aae184c2b8415382aa1e92088c019075604420a7c599019e156a0a4c3a9012102ae04883a9003300640554147827e15b2090c0cf05a2001400482cf005e16b207ec0530131013e029804e81a71d7c0938146807b16642c18231007902ce093862a8157053c07e80ab0166052406984ff025e16e416282bf040e08241458153024216520a9c2bf051e0e9c1e140ab82a6052405580d30f8209420afc6df078505662c283c282ab155c2ba837c82a702cc0a8c3ad0121053e06982228167034c059414d8302009c278878b00bd02ce05980fd029a02440058168829b021406984fe816702cc0488113023a052606981688167034c1aa811e809f013c059805a81fb034c2d440f181e203f402d8053009d046e04e81e0815f033418040a58236011a04cc113009602ba003c0430131000e0018007014904ce056811d01da04ca030c0610db6034203ac0f900b500de03a80368197027412d40738ebe003c0cc877100e502ce05980ca8083014c155809d0552016c006804100960262065c053019609ba0a3c0a70495051617583e28287168c0138566815f02bc09841418ab21e34293413386d20d941708257013104760568364815f0b8404c40518b5212d406c81cd0076156c057811d0036160a01dc199030e06ec12c87710076014405a411d8b32040a06cc625033212d406c859b007207041f885a881b30be43128199096a18bc06c811d07e60702084c1db001d041602080988107042408280828263012c1b1410180a602740d3401182020042093c1c3002104260a38010820b050400840fd8286004207dc14500210106020801081f3054c00840f1829a0042077c14f0021029e05380108087010c00840cd81e20042065c0ef00210306209833e817f104c19540b588260ada00cc109003102ce1588018813b0ab400c4097859e03f2049c1b90cf10036161800c812300342d040498092004203ac0c102fe0dfa037c09d01220d72027c04f0031014e0e28010809f04f4322400d823e014c00c800d017e0042006c00d0a62014c00c85b102aa15dc2c680338dbe0fd403a400d80de13e402980190af213340278033001a12f2037c11f00a600640aa83ab0022162c029801902aa04ec15f80270aca014c00c8155075600440e1813b0b620a3c14686fb07460f0c38680630a62035c04480b480a7014c01382b908260cac0378092812b0f340b040938b1a0a4402980c70126195c03d409380a6163414885b1057e03ec09b812707b20af2037c11f02aa0064029811f0aca15dc008812f02ea055400c85b10ce20b142bc806f0b7e024c04480b507de14c2037c11f02aa00642b2818f00a605d400c85b10aee004409783ef0ce20b14298828b040a0fc43af818d03c2103406581dc80d308c436a4027810a01bc16785b10b7201a4307813b058a08140f68027012a16b404983df047e1b52013c28b0b720b4c16885b30c620dbc00c83b1004e0b3c00487b702661c8c1c68797032d02561678387012a0f7c3db81330e4605dc1fb81910a560fc420681bf066a0c0c3544095870e07641a282a105460ec405883cf01aa0cd4350406f844a01a603485b900de08c42ba8585012a091c0bb8181012e04bc33882c501ae06d40f6806307b1025e0fa8010812b0b3c2ea406f8daa01a6034824301f201ba034c23d010a08cc0b480b3048e02541de839b01a6091c04b80fb0836105c14a80690e1a0f4a034c0fb048e025c1528085064a0f4c25983e107f60b14031805f01aa01a421a40b384660a940c2823f064a0d741cd80b3003203ec20d80cd078902ce11e80b281f303e4042803c816705540b44099820a0042041c1e307d6016a034c2e90442026404180b300d1049629480850a61047e0d08168822308a429440ad815a0042087c0e50f3e0932072c0e5037214a2073c4250031039607281750a4d03963ad80e50a62039c33884e501eb02ac3d840e78522006407381550445039e1d5875a81cb0eb43ad40e18a52036e09f822281a7))) (q (q (ReplayFast.packedGroup 6 0x29200ec18307ba0d3c02b401b8016006c00280190012003418d401b802e002403d8019000a002400680170b32038c1df81230036166c005804903ce047c2c1801d069e015c1ee801f074a0d7200fc00503261b9c1ad80f3069a0a641cb401d831e0764041401b842e023c3354019801204fc08f4017800a005c004800d01b6156c2948599001618a407b80a10092040c2c1805303be084200bc0050012003406d800b016614a2005c3ad0012002c009c13f0bd1003e14f82c700f5002e0a880098032002c1aa80050012003c089813100660b5400980530e46009c04e8085012a106a009c0190012003c019816900960284089800b000a00740d483550036004403b82f9031e03a40a0841f0025003e0058005003a002400c835501c6053400b825f01da003c2ae803b06321564029801e802f002c004801d06aa0534002801901c604742ae802900a6005c2ac40298012047400fc00b001200741aa814d0aba00640b4800501c607c438683bd002e0e641cd855908360a2c14a81e106760c04021815706420b541ed87210abd0076004801900160074089813100660b54391855a803b00642cc8009001e156c081858300a607fc0058019001e156c00280e3003a03b42cd825f0b460e7c00f81a30c49007600c800b001e156c0c087230a5a091a007c009024e04ca004c00500160064007825f0226038c00e8029000a1b2c09786710e1a07c41d3829502ce0fa41c281d3001208ec36a40298016001400c800f0226038c12f85a301da166c016808b094e007e0168005044219640c982d907ae0f441dd8128801f002c00c800f000a1cac0a781f109520e9c00f8027859e1c8c2ae401f800a0f0c1718340801f002c00c800501c6007400f802902ea003c36586710b0a0b8a007c00f044e0d940058019000a038c00e801f0052084c01083a70b32022401340298016006400280e3003a080400f4027825a0a641e14021852e1da200fc005029e15741f74019803e02dc00c401f803e0064049815d001607940188146803f002c00c809302a9006600c8147037204fc191401980160d540c0801905f2017a00cc00b003a0604305801f003204fc27f4019803204fc2ca401980f200d4005829f03c204fc2e380190112001c00880cd0df1007e15c806c803b0604391824704820e9c167823300dd00660c0824503020f7c16786b30dda19ac36681eb09b20832005c01901ea007400585230032031c00f80ed05f200142958355019e0114040805f0262028411a85250a4e023416f805300820e640f086d0803f002c00c8113003e1cac291401f8016001400e80190a560854067801f0a4d007600580e08033002c27280db0a52009c0878522802f05bc002400b844607340058113002e0fc401c801d00b20b9c16a80a907be05dc33181be802f005c005811300321cac02a8575019e011400d80530359007e05080fc8037028404c401981b615cc00bc00b0446073404d800b00ce044c06d8223039a005c02a801902ca067c3bd4019803e031c00281bd00520484110848103ee10540864017803e0dac17981130b36036405c81e7033a005c0fd828903a1005e002859902260ba401484690c3a0bea005c00501b6088c0e680e3001603b400b8573000a006408e812f00fe1e3c15f40178446002c1f880ed031e001406d80e3039a005c010802700e6159c2ae801b0459008611180db0016005c1f880ed031e07342cc85a3094e006e0028021060e0b541ef840d07ee10641f2841702c60eec0a58070802f03b400b875f006d005e0c5836b07e203b40c782f9000a038c0e6801b004e15740098017074e0e0c206845107ee0512009c559010a004c367401b87e203b40c781cd0b32156c06781030b06005e029802b0516078400b801b091100ae002841908360fdc1d8804700920674035401781da1d44183826907b5002e06d8223039a005c01e822d000a038c1aa8573004e00ec005807f005500ee01d8142807b018c116402b8ae61e3c338401781b6088c0e68017031a001407185d9004e129a00bc00501c60d5400b802b030e050c01d80270b32166c06782e9020d00ee2ad855d0abe0ba40288106802f01d400280e302d60d5412f838106f602c41d8826908361e24145803b007a005c0138599019e014c03081e10112001c180401785160014071855b0aba157c14a801700a6078418080430211005e09780d5074e005a01ec005007a027201dc0050ebe00ec007409d8ab20a442ad4075800a038c0b5812304ae05e41bd809d00ea061c14582ab0552050c20c841b00b60fe402e82bf0b3211a2035c2a901450146097806a805700140718355007a02ac3af800b04a202241d380510ed604bc3658671052a056406b802b0b0d01463af8251000a014431240ab800a050c2ac80850ab6157409b876b08d21b3a051c13d040501ae00282bf074e0b141f4806b093d0276091800506aa00f4042875f00ea094408b80dd041e02d201ec00501c6009c05d803c810b156c381855880eb031421d406d8aea040c067821e80c7097c061404f8eee190c0f9811500e900be09c802b066e01b2011c0ad04150016011800501ce06ca011c023005e0012011c09d000a008c0c0860b01ce02f2017c0e70ad9008e0738222803313ac0138556802f00ac1e14005809e001404280910032) (ReplayFast.packedGroup 4 0x42c1e186dd005d007600483a3062211e41ef817702f60d740e481dd0992073c2ac8239010d006e00480250dfe042c026400180120f34002800907720ed40058391072a0c44231848b08ea000400d802d0cd601f406a401b800a00241da85670762002c1d9855f05ba0f9c09583df032a06ac199401980120e8c002838308a214bc002800907620ed41e582ef013e159c1a2855e8003000401280c88007000c00ac0090746002c202842b0705000e009815b0bb200140048523002e156401086d3074600140038009006a002c1e183910622017409c845b08ea0ad40f980fb067202c4068832900ca000c1d98014802f00d414f804e8023002c27a40078026002c008800709f1004600980350012001407780170096004200bc01301de0794002822d006a002c004858d018203fc166828b056a017401086b70835004e01a80ea800f001c04480ad05ca075c2744007806a082c274810309da0a7c0f0800701f603e40ef805a8023030407f82cd020a0ad2003c007015e0042005c3a90013002c00480130121003608185648017001400b8009001a00642cc800b0302037c0be8610801700640028009001a006c005831a803700640028009001a160c2ad80170b32007400280190012003400d800b014e049c08f80a100221aec2cd8219031e)) (q (ReplayFast.packedGroup 2 0x16c400980230aba005c03485848003000400580030a62004c0058005000e002406383a3002201ec007858d01f603e4369805b03ce0f0c37b87868007002c0008013002e1634006803503f1000600180150046001c0048005057200642b680ff006a002c1d18395088e000420d8789003600fc00e8097005a) (ReplayFast.packedGroup 1 0x83ab001100060048005017e002c00085b1059e008c2ae80030e4614aa001c0010016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287748 : (runProg 5 (evenMask 217) (s2287748,get4 s2287748 0) p2287748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h27 h28 h30 h44 h50 h52 h56 h58 h59 h60 h61 h62 h64 h66 h73 h92 h113 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have u53 := (R u62 (R u54 (R u50 Z2758 50) 54) 62)
  have u22 := (R u62 (R u54 (R u50 Z2771 50) 54) 62)
  have good : Claims4 f s2287748 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z1172 71),Z2839,(R u1 Z5 1)⟩,⟨(R u1 Z395 1),Z1540,Z3550,(R u1 Z395 1)⟩,⟨(R Z701 u110 110),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3959,(R Z701 u110 110)⟩,⟨(R u50 Z879 50),(R (R Z2220 u105 105) u123 123),(R Z4049 u27 27),(R u50 Z879 50)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1222,(R (R Z3263 u123 123) u125 125),(R u71 (R u65 Z127 65) 71)⟩,⟨Z460,Z1581,Z3690,Z460⟩,⟨(R u71 Z751 71),(R (R Z1957 u110 110) u118 118),(R Z3980 u22 22),(R u71 Z751 71)⟩,⟨Z954,(R u101 Z2317 101),Z4070,Z954⟩⟩,⟨⟨Z287,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3328,Z287⟩,⟨Z538,(R (R (R Z1630 u30 30) u64 64) u160 160),Z3896,Z538⟩,⟨Z782,Z2052,(R Z4002 u22 22),Z782⟩,⟨(R Z1020 u92 92),Z2408,Z4106,(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1393 u89 89) u123 123),Z3425,(R u7 Z339 7)⟩,⟨(R Z595 u92 92),(R (R (R Z1761 u66 66) u97 97) u114 114),Z3938,(R Z595 u92 92)⟩,⟨Z811,(R (R (R Z2164 u105 105) u110 110) u122 122),Z4023,Z811⟩,⟨(R Z1126 u118 118),Z2594,Z4131,(R Z1126 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1199,(R u128 Z2894 128),(R u1 Z17 1)⟩,⟨Z440,(R Z1552 u126 126),Z3613,Z440⟩,⟨(R u7 Z710 7),Z1866,(R Z3963 u27 27),(R u7 Z710 7)⟩,⟨Z892,Z2253,Z4054,Z892⟩⟩,⟨⟨Z158,Z1226,(R u128 Z3310 128),Z158⟩,⟨Z479,Z1590,Z3752,Z479⟩,⟨Z765,(R u37 (R u7 Z1973 7) 37),Z3984,Z765⟩,⟨Z970,(R u62 (R u46 Z2341 46) 62),(R Z4075 u56 56),Z970⟩⟩,⟨⟨(R u7 Z304 7),Z1331,Z3382,(R u7 Z304 7)⟩,⟨Z547,(R u128 Z1647 128),Z3904,Z547⟩,⟨Z790,Z2057,(R Z4007 u22 22),Z790⟩,⟨(R (R (R Z1046 u5 5) u22 22) u53 53),Z2435,Z4113,(R (R (R Z1046 u5 5) u22 22) u53 53)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1472 u30 30) u61 61) u157 157),Z3469,(R u7 Z343 7)⟩,⟨Z599,Z1773,Z3942,Z599⟩,⟨(R u1 Z823 1),(R (R (R Z2168 u105 105) u110 110) u122 122),Z4027,(R u1 Z823 1)⟩,⟨(R u7 Z1132 7),(R Z2645 u123 123),(R Z4136 u56 56),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1210,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z37 1)⟩,⟨Z446,Z1557,Z3645,Z446⟩,⟨(R u7 Z723 7),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z3968,(R u7 Z723 7)⟩,⟨Z917,Z2262,Z4058,Z917⟩⟩,⟨⟨(R Z164 u3 3),(R u57 Z1242 57),Z3317,(R Z164 u3 3)⟩,⟨Z493,Z1595,Z3820,Z493⟩,⟨Z771,(R u101 (R u71 Z1999 71) 101),Z3990,Z771⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2382,Z4085,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1338 u89 89) u92 92) u122 122),Z3388,(R u71 Z321 71)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z3913,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z797,(R u57 Z2076 57),(R Z4012 u22 22),Z797⟩,⟨Z1058,(R u128 Z2471 128),Z4117,Z1058⟩⟩,⟨⟨(R u71 Z365 71),(R Z1497 u125 125),Z3500,(R u71 Z365 71)⟩,⟨Z635,Z1799,Z3946,Z635⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z4034 u27 27),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u7 Z1143 7),Z2692,(R Z4143 u56 56),(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1217,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z45 1)⟩,⟨Z455,Z1569,Z3666,Z455⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),Z3973,(R u71 Z742 71)⟩,⟨Z945,Z2276,Z4065,Z945⟩⟩,⟨⟨Z187,(R u57 Z1254 57),Z3322,Z187⟩,⟨(R (R Z519 u3 3) u27 27),Z1606,Z3825,(R (R Z519 u3 3) u27 27)⟩,⟨Z776,(R (R Z2034 u38 38) u56 56),Z3998,Z776⟩,⟨Z1012,Z2392,(R Z4095 u56 56),Z1012⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z3415,(R u71 Z332 71)⟩,⟨Z574,(R u50 Z1728 50),Z3924,Z574⟩,⟨Z801,(R u46 Z2124 46),Z4018,Z801⟩,⟨Z1114,(R u121 (R u113 Z2529 113) 121),Z4123,Z1114⟩⟩,⟨⟨(R u71 Z370 71),Z1532,Z3524,(R u71 Z370 71)⟩,⟨Z652,Z1818,Z3951,Z652⟩,⟨Z866,Z2214,(R Z4041 u27 27),Z866⟩,⟨(R u7 Z1149 7),Z2824,Z4152,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1177,Z2855,(R u1 Z6 1)⟩,⟨(R u1 Z396 1),Z1543,Z3555,(R u1 Z396 1)⟩,⟨(R Z702 u110 110),Z1851,Z3960,(R Z702 u110 110)⟩,⟨(R u50 Z880 50),(R (R Z2222 u105 105) u123 123),Z4050,(R u50 Z880 50)⟩⟩,⟨⟨Z141,Z1223,(R u128 Z3298 128),Z141⟩,⟨Z462,Z1582,Z3745,Z462⟩,⟨Z758,Z1958,Z3981,Z758⟩,⟨Z958,(R u62 (R u46 Z2332 46) 62),Z4071,Z958⟩⟩,⟨⟨Z293,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3352,Z293⟩,⟨(R Z540 u73 73),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3898,(R Z540 u73 73)⟩,⟨Z785,Z2054,(R Z4003 u22 22),Z785⟩,⟨(R Z1021 u92 92),Z2409,Z4107,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 Z340 7),Z1447,Z3427,(R u7 Z340 7)⟩,⟨(R Z596 u92 92),(R (R (R Z1762 u66 66) u97 97) u114 114),Z3939,(R Z596 u92 92)⟩,⟨(R u1 Z814 1),(R (R Z2165 u105 105) u110 110),Z4024,(R u1 Z814 1)⟩,⟨(R Z1127 u118 118),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4132,(R Z1127 u118 118)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z1205 u22 22) u56 56),(R u128 Z2903 128),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z441,Z1553,Z3632,Z441⟩,⟨(R u7 Z713 7),Z1868,Z3964,(R u7 Z713 7)⟩,⟨Z895,Z2256,Z4055,Z895⟩⟩,⟨⟨Z159,Z1227,(R u128 (R (R Z3311 u124 124) u126 126) 128),Z159⟩,⟨Z482,Z1591,Z3753,Z482⟩,⟨Z768,(R u37 (R u7 Z1974 7) 37),Z3985,Z768⟩,⟨Z973,(R u62 (R u46 Z2345 46) 62),Z4078,Z973⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1335 u89 89) u92 92),Z3384,(R u7 Z314 7)⟩,⟨Z548,(R u128 Z1652 128),(R Z3906 u27 27),Z548⟩,⟨Z791,(R u57 Z2067 57),(R Z4008 u22 22),Z791⟩,⟨Z1050,(R u46 Z2437 46),Z4114,Z1050⟩⟩,⟨⟨(R u7 Z344 7),Z1487,Z3471,(R u7 Z344 7)⟩,⟨(R Z621 u5 5),(R Z1787 u3 3),(R Z3943 u27 27),(R Z621 u5 5)⟩,⟨(R u1 Z825 1),Z2170,Z4029,(R u1 Z825 1)⟩,⟨(R u7 Z1135 7),Z2679,Z4139,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1212,Z3211,(R u1 Z38 1)⟩,⟨Z450,Z1562,Z3661,Z450⟩,⟨(R u7 Z725 7),(R u101 Z1889 101),Z3970,(R u7 Z725 7)⟩,⟨Z921,Z2264,Z4060,Z921⟩⟩,⟨⟨Z184,(R u57 Z1244 57),Z3318,Z184⟩,⟨Z497,Z1597,Z3821,Z497⟩,⟨Z772,(R u101 (R u71 Z2000 71) 101),Z3992,Z772⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2385,Z4087,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1339 u89 89) u122 122),Z3390,(R u71 Z322 71)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z3916,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z798,(R u57 Z2080 57),(R (R Z4013 u22 22) u56 56),Z798⟩,⟨Z1060,(R u128 Z2480 128),Z4118,Z1060⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1498 u89 89) u125 125),Z3501,(R u71 Z366 71)⟩,⟨Z641,(R Z1813 u97 97),Z3948,Z641⟩,⟨(R u65 Z849 65),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z4035 u27 27),(R u65 Z849 65)⟩,⟨(R u7 Z1145 7),(R (R Z2694 u114 114) u124 124),Z4146,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1219,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 (R u65 Z115 65) 71)⟩,⟨Z456,(R Z1574 u27 27),Z3668,Z456⟩,⟨(R u71 Z746 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3975,(R u71 Z746 71)⟩,⟨Z947,(R u46 (R u37 Z2278 37) 46),Z4067,Z947⟩⟩,⟨⟨(R Z189 u66 66),(R Z1256 u27 27),Z3324,(R Z189 u66 66)⟩,⟨Z525,Z1614,Z3854,Z525⟩,⟨Z777,(R (R Z2035 u38 38) u56 56),(R Z3999 u22 22),Z777⟩,⟨(R Z1017 u92 92),Z2394,Z4101,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1390 u89 89) u92 92) u123 123),Z3417,(R u71 (R Z333 u69 69) 71)⟩,⟨Z576,(R u50 Z1732 50),Z3926,Z576⟩,⟨Z802,Z2126,Z4019,Z802⟩,⟨Z1123,(R u121 (R u113 Z2532 113) 121),(R Z4124 u56 56),Z1123⟩⟩,⟨⟨Z386,Z1534,Z3545,Z386⟩,⟨Z653,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3953,Z653⟩,⟨(R u50 Z868 50),(R (R Z2217 u105 105) u123 123),(R Z4043 u27 27),(R u50 Z868 50)⟩,⟨(R u71 Z1165 71),(R (R Z2829 u53 53) u56 56),(R Z4158 u56 56),(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1182,Z2856,(R u1 Z7 1)⟩,⟨(R u1 Z401 1),(R Z1548 u126 126),Z3609,(R u1 Z401 1)⟩,⟨(R Z704 u110 110),Z1858,(R Z3961 u22 22),(R Z704 u110 110)⟩,⟨(R u50 Z884 50),Z2250,Z4051,(R u50 Z884 50)⟩⟩,⟨⟨Z155,Z1224,(R u128 Z3299 128),Z155⟩,⟨Z465,Z1584,Z3746,Z465⟩,⟨Z761,(R u37 (R u7 Z1962 7) 37),(R Z3982 u27 27),Z761⟩,⟨Z961,(R u62 (R u46 Z2335 46) 62),Z4072,Z961⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),Z3357,(R (R Z295 u66 66) u69 69)⟩,⟨(R Z541 u73 73),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3900,(R Z541 u73 73)⟩,⟨Z787,Z2055,(R Z4005 u22 22),Z787⟩,⟨(R Z1022 u92 92),Z2414,Z4109,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1469 u30 30) u61 61) u157 157),Z3445,(R u7 Z341 7)⟩,⟨(R Z597 u92 92),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3940,(R Z597 u92 92)⟩,⟨(R u1 Z817 1),(R (R (R Z2166 u105 105) u110 110) u122 122),Z4025,(R u1 Z817 1)⟩,⟨(R Z1128 u118 118),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4133,(R Z1128 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1206 u22 22) u56 56),(R Z2908 u118 118),(R u65 Z26 65)⟩,⟨Z443,Z1555,Z3635,Z443⟩,⟨(R u7 Z714 7),Z1869,Z3965,(R u7 Z714 7)⟩,⟨Z901,Z2258,Z4056,Z901⟩⟩,⟨⟨Z161,Z1228,(R u128 (R (R Z3312 u124 124) u126 126) 128),Z161⟩,⟨Z485,Z1592,Z3756,Z485⟩,⟨Z769,(R u101 (R u71 Z1988 71) 101),Z3988,Z769⟩,⟨Z982,(R u62 (R u46 Z2348 46) 62),Z4079,Z982⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R Z1336 u89 89) u92 92) u122 122),Z3385,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z557,(R Z1653 u92 92),Z3908,Z557⟩,⟨Z795,(R u57 Z2070 57),(R Z4009 u22 22),Z795⟩,⟨Z1051,(R u46 Z2439 46),Z4115,Z1051⟩⟩,⟨⟨(R Z360 u136 136),(R (R Z1495 u89 89) u125 125),Z3472,(R Z360 u136 136)⟩,⟨(R Z625 u5 5),(R Z1788 u3 3),Z3944,(R Z625 u5 5)⟩,⟨(R u65 Z840 65),Z2183,(R Z4030 u56 56),(R u65 Z840 65)⟩,⟨(R u7 Z1137 7),Z2680,Z4140,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1213,Z3231,(R u1 Z43 1)⟩,⟨Z452,Z1563,Z3663,Z452⟩,⟨(R u71 Z736 71),(R u101 Z1895 101),Z3971,(R u71 Z736 71)⟩,⟨Z924,Z2267,(R Z4061 u56 56),Z924⟩⟩,⟨⟨Z185,(R u57 Z1245 57),Z3319,Z185⟩,⟨Z500,Z1598,Z3823,Z500⟩,⟨Z774,Z2011,Z3994,Z774⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2388,Z4089,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),Z1384,Z3412,(R u71 Z330 71)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1712,Z3920,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z799,Z2117,(R Z4016 u22 22),Z799⟩,⟨(R Z1072 u69 69),(R Z2483 u110 110),Z4119,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),Z1528,Z3505,(R u71 Z367 71)⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1814 u97 97),Z3949,(R (R Z647 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4036 u27 27),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u7 Z1146 7),(R u101 Z2742 101),Z4148,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1220,(R (R (R Z3235 u61 61) u64 64) u191 191),(R u71 (R u65 Z125 65) 71)⟩,⟨Z457,(R Z1579 u27 27),Z3670,Z457⟩,⟨(R u71 Z748 71),(R u101 Z1932 101),(R Z3976 u56 56),(R u71 Z748 71)⟩,⟨Z948,(R u46 (R u37 Z2281 37) 46),Z4068,Z948⟩⟩,⟨⟨(R Z190 u66 66),Z1288,Z3325,(R Z190 u66 66)⟩,⟨Z526,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3866,Z526⟩,⟨Z778,Z2050,(R (R Z4000 u22 22) u27 27),Z778⟩,⟨(R Z1018 u92 92),Z2401,Z4104,(R Z1018 u92 92)⟩⟩,⟨⟨Z334,(R (R (R Z1391 u89 89) u92 92) u123 123),Z3420,Z334⟩,⟨Z583,(R Z1734 u38 38),Z3930,Z583⟩,⟨Z803,(R u46 Z2135 46),Z4020,Z803⟩,⟨(R Z1124 u118 118),(R u54 (R u50 Z2560 50) 54),(R Z4125 u56 56),(R Z1124 u118 118)⟩⟩,⟨⟨(R u1 Z389 1),Z1537,Z3547,(R u1 Z389 1)⟩,⟨(R u46 Z665 46),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3955,(R u46 Z665 46)⟩,⟨(R u50 Z873 50),(R Z2218 u105 105),(R Z4045 u27 27),(R u50 Z873 50)⟩,⟨(R u71 Z1167 71),(R (R Z2830 u53 53) u56 56),Z4161,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1187,Z2858,(R u1 Z15 1)⟩,⟨(R u1 Z405 1),(R Z1550 u126 126),Z3610,(R u1 Z405 1)⟩,⟨(R u7 Z707 7),Z1865,Z3962,(R u7 Z707 7)⟩,⟨Z891,Z2251,Z4053,Z891⟩⟩,⟨⟨Z156,Z1225,(R u128 Z3300 128),Z156⟩,⟨Z478,Z1585,Z3749,Z478⟩,⟨Z764,(R u37 (R u7 Z1971 7) 37),Z3983,Z764⟩,⟨Z966,(R u62 (R u46 Z2339 46) 62),Z4074,Z966⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3372,(R (R Z296 u66 66) u69 69)⟩,⟨Z546,(R u128 Z1642 128),(R Z3902 u22 22),Z546⟩,⟨Z788,Z2056,(R Z4006 u22 22),Z788⟩,⟨Z1023,Z2415,(R Z4110 u56 56),Z1023⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1470 u30 30) u61 61) u157 157),Z3449,(R u7 Z342 7)⟩,⟨(R Z598 u92 92),Z1765,(R Z3941 u22 22),(R Z598 u92 92)⟩,⟨(R u1 Z819 1),(R (R Z2167 u105 105) u122 122),Z4026,(R u1 Z819 1)⟩,⟨Z1129,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4135,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1209,(R u57 Z2928 57),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z444,Z1556,Z3644,Z444⟩,⟨(R u7 Z722 7),Z1870,Z3966,(R u7 Z722 7)⟩,⟨(R (R Z914 u66 66) u114 114),Z2260,Z4057,(R (R Z914 u66 66) u114 114)⟩⟩,⟨⟨(R Z162 u3 3),Z1229,(R u128 (R (R Z3313 u124 124) u126 126) 128),(R Z162 u3 3)⟩,⟨(R (R Z487 u66 66) u73 73),Z1594,Z3757,(R (R Z487 u66 66) u73 73)⟩,⟨Z770,(R u101 (R u71 Z1997 71) 101),Z3989,Z770⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u46 (R Z2351 u38 38) 46),Z4082,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1337 u89 89) u92 92) u122 122),Z3386,(R u71 Z320 71)⟩,⟨(R (R Z567 u28 28) u140 140),(R u37 (R u1 Z1666 1) 37),Z3910,(R (R Z567 u28 28) u140 140)⟩,⟨Z796,(R u57 Z2074 57),(R Z4010 u22 22),Z796⟩,⟨Z1054,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4116,Z1054⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1496 u89 89) u125 125),Z3475,(R u71 Z362 71)⟩,⟨Z628,(R Z1791 u3 3),Z3945,Z628⟩,⟨(R u65 Z843 65),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4033,(R u65 Z843 65)⟩,⟨(R u7 Z1139 7),Z2683,Z4142,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1215,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z44 1)⟩,⟨Z454,Z1568,Z3665,Z454⟩,⟨(R u71 Z739 71),(R u101 Z1896 101),Z3972,(R u71 Z739 71)⟩,⟨(R (R Z938 u3 3) u27 27),(R Z2270 u124 124),Z4064,(R (R Z938 u3 3) u27 27)⟩⟩,⟨⟨Z186,(R u57 Z1253 57),Z3321,Z186⟩,⟨(R (R Z514 u3 3) u27 27),Z1603,Z3824,(R (R Z514 u3 3) u27 27)⟩,⟨Z775,Z2029,(R Z3995 u56 56),Z775⟩,⟨Z1000,Z2389,Z4093,Z1000⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1388 u89 89) u92 92),Z3413,(R u71 Z331 71)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u50 Z1726 50),Z3922,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z800,(R u46 Z2122 46),(R Z4017 u27 27),Z800⟩,⟨(R Z1075 u69 69),(R u121 (R u113 Z2525 113) 121),Z4122,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z369 71),Z1531,Z3506,(R u71 Z369 71)⟩,⟨(R (R Z651 u69 69) u73 73),(R Z1817 u97 97),Z3950,(R (R Z651 u69 69) u73 73)⟩,⟨Z864,Z2203,(R Z4040 u27 27),Z864⟩,⟨(R u7 Z1148 7),Z2806,(R Z4149 u56 56),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1221,(R u128 Z3247 128),(R u71 (R u65 Z126 65) 71)⟩,⟨Z459,Z1580,Z3689,Z459⟩,⟨(R u71 Z749 71),(R u101 Z1938 101),Z3979,(R u71 Z749 71)⟩,⟨Z952,(R u46 (R u37 Z2285 37) 46),Z4069,Z952⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z1296,Z3327,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z529,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3868,Z529⟩,⟨Z780,Z2051,(R Z4001 u22 22),Z780⟩,⟨Z1019,Z2404,Z4105,Z1019⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1392 u92 92) u123 123),Z3424,(R u7 Z337 7)⟩,⟨(R Z593 u92 92),Z1749,(R Z3932 u56 56),(R Z593 u92 92)⟩,⟨Z806,(R (R (R Z2141 u44 44) u58 58) u170 170),Z4022,Z806⟩,⟨(R Z1125 u118 118),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4130,(R Z1125 u118 118)⟩⟩,⟨⟨(R u1 Z392 1),Z1538,Z3548,(R u1 Z392 1)⟩,⟨(R (R Z673 u30 30) u142 142),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z3956 u56 56),(R (R Z673 u30 30) u142 142)⟩,⟨Z878,(R (R Z2219 u105 105) u123 123),(R (R Z4046 u27 27) u56 56),Z878⟩,⟨(R u71 Z1171 71),Z2837,(R Z4164 u56 56),(R u71 Z1171 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2287748 ok2287748)
