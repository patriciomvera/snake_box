import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2294978 : Store4 := (node (node (node (node (node (lf 155653) (lf 95119098552483) (lf 1827023) (lf 3211535)) (node (lf 927837191354318982) (lf 3288719403) (lf 123709622395033) (lf 3277149)) (node (lf 86871620378758) (lf 136901614280857) (lf 53332690051105) (lf 94568469331996)) (node (lf 12819112095) (lf 1630279) (lf 7449927727) (lf 12885450816))) (node (node (lf 73735) (lf 88859811084653856798556166) (lf 6107619411) (lf 3178785)) (node (lf 14026940553) (lf 4362477615) (lf 14832853147) (lf 3309947)) (node (lf 101715094446217) (lf 4362559533) (lf 15705358498) (lf 102265856147496)) (node (lf 35736342732825) (lf 43985364615176) (lf 1007667) (lf 16643981379))) (node (node (lf 79790579942186610048679940) (lf 8560118009301034123428) (lf 118761551593620) (lf 3178801)) (node (lf 46732801122323) (lf 106114751766673) (lf 14832853205) (lf 13422878792)) (node (lf 10404369013426501148690) (lf 140200551866543) (lf 136904835915945) (lf 109962706092076)) (node (lf 123705863938201) (lf 1794253) (lf 2089087) (lf 15435874383))) (node (node (lf 112161729937549) (lf 129205167022243) (lf 123709622509781) (lf 3342663)) (node (lf 98966516727957) (lf 101716973625493) (lf 53332690034719) (lf 92369177608216)) (node (lf 121506572230805) (lf 869299194036617376) (lf 1941613) (lf 117659824472116)) (node (lf 24741763391523) (lf 14832771277) (lf 3187075) (lf 139653010145376)))) (node (node (node (lf 548883) (lf 94569275629730) (lf 5436448841) (lf 3326223)) (node (lf 2214731785) (lf 7449468967) (lf 9150593986187843141784) (lf 3293535)) (node (lf 13745439023113) (lf 136901614182553) (lf 53332622934048) (lf 10469531676)) (node (lf 14966579355) (lf 98531217821735768159698950) (lf 110621361574202983892762670) (lf 116561118134336))) (node (node (lf 1122439) (lf 1384489) (lf 51132995625029) (lf 3178789)) (node (lf 7674638256168252833928) (lf 4362477613) (lf 53332555817045) (lf 10470088732)) (node (lf 119309428072601) (lf 4362510381) (lf 7248314404) (lf 11274936360)) (node (lf 53330676293661) (lf 8560262142083443769540) (lf 16712016089) (lf 116561655005256))) (node (node (lf 110511187435657) (lf 8560118009301034107016) (lf 52232641470487) (lf 3195197)) (node (lf 29138736029701) (lf 3557187619) (lf 15101305045) (lf 14227767303)) (node (lf 102265185861787) (lf 1144019871287689374) (lf 136355080093864) (lf 117659287601196)) (node (lf 8265006124671624741008) (lf 1925339) (lf 8523825246) (lf 17047347326))) (node (node (lf 385055) (lf 7315234859) (lf 123709622509769) (lf 3260747)) (node (lf 1237015) (lf 101167217803412) (lf 69825364451415) (lf 105563317338136)) (node (lf 121506572181645) (lf 1613893) (lf 893005) (lf 139650057355316)) (node (lf 3020202019) (lf 13758931085) (lf 3252619) (lf 3020202019)))) (node (node (node (lf 1327238) (lf 2751782947) (lf 5436416017) (lf 3211543)) (node (lf 5436088337) (lf 16040452267) (lf 6241869907) (lf 3244399)) (node (lf 17593863946260) (lf 8254873643) (lf 15101321433) (lf 116558702215196)) (node (lf 1318945) (lf 1035945575865442438) (lf 7449976881) (lf 136352327729216))) (node (node (lf 1122313) (lf 26391030841380) (lf 50583239802948) (lf 3227943)) (node (lf 3422740499) (lf 3288670225) (lf 53332555767837) (lf 11543830572)) (node (lf 7969822186296669536392) (lf 11658630516849915559964) (lf 61029808136231) (lf 123156577386536)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 8523833451) (lf 136352864600136))) (node (node (lf 900803498022609030) (lf 10994520702001000833058) (lf 47834259308566) (lf 3326269)) (node (lf 46731190509573) (lf 417811) (lf 14832804045) (lf 15033491552)) (node (lf 6241361947) (lf 4362477601) (lf 8255283307) (lf 139649520484396)) (node (lf 225203073663139875) (lf 6241787981) (lf 2089209) (lf 136353669906516))) (node (node (lf 1302673) (lf 59926403915789) (lf 119311441666201) (lf 3211601)) (node (lf 2080579607) (lf 3355754518) (lf 105785658223678075989245982) (lf 13892780056)) (node (lf 990879889489035404) (lf 46734143692805) (lf 15906726061) (lf 12482895930)) (node (lf 3020234789) (lf 8707854109071898083468) (lf 3326211) (lf 3020234789)))) (node (node (node (lf 4630585349) (lf 6912548903) (lf 1008921229322190992) (lf 3195163)) (node (lf 10805715085) (lf 1450033) (lf 8255168603) (lf 3252619)) (node (lf 101715094462613) (lf 12752216218) (lf 8302034753247350751392) (lf 136349911810076)) (node (lf 35736342749209) (lf 44535120437257) (lf 7382859824) (lf 14227767363))) (node (node (lf 22541666230281) (lf 97318121808009) (lf 50583239688212) (lf 3195179)) (node (lf 29138736029715) (lf 106114751783085) (lf 12839366271999406604316) (lf 12483354682)) (node (lf 32437539397651) (lf 1423169371576303644) (lf 15638257863) (lf 98967589650476)) (node (lf 88521357631641) (lf 745539) (lf 8255135803) (lf 14362001487))) (node (node (lf 112710479126669) (lf 102815948431523) (lf 122060287959190) (lf 3227973)) (node (lf 99516339658901) (lf 3557187621) (lf 8265136760400524181660) (lf 16644104312)) (node (lf 6241361941) (lf 12953575585) (lf 16040960235) (lf 109963242962996)) (node (lf 11476983971) (lf 7315497029) (lf 2040001) (lf 136353804124246))) (node (node (lf 1433735) (lf 792728653582860428) (lf 123709622493337) (lf 3342675)) (node (lf 5838659603) (lf 106115288703129) (lf 122610245099679) (lf 126454038577176)) (node (lf 2080595991) (lf 97926090784102505085681668) (lf 7449960551) (lf 123157785346106)) (node (lf 3557138469) (lf 778319) (lf 3227913) (lf 3557138469))))) (node (node (node (node (lf 286725) (lf 99517145063587) (lf 1958095) (lf 3244303)) (node (lf 1187857) (lf 3288719399) (lf 136903761928345) (lf 3211615)) (node (lf 117658348609670) (lf 106115288604825) (lf 53332689952801) (lf 98966515908636)) (node (lf 14966595743) (lf 56630687899719) (lf 8523735087) (lf 109964048269376))) (node (node (lf 188423) (lf 127004935774371) (lf 5839151123) (lf 3211553)) (node (lf 11879587985) (lf 35737416605737) (lf 14967070875) (lf 10200743943)) (node (lf 119307280490633) (lf 4362559517) (lf 7315431461) (lf 105564391079976)) (node (lf 53328528777241) (lf 128107668906183) (lf 679987) (lf 17046683715))) (node (node (lf 79791760533807327459983364) (lf 8560081976655523119240) (lf 120960574849172) (lf 3211569)) (node (lf 15944596496389) (lf 106114751733905) (lf 121510733455517) (lf 1695751)) (node (lf 102815008792731) (lf 140200551866527) (lf 128108608430249) (lf 11543371820)) (node (lf 106113677893777) (lf 1925325) (lf 69827243663455) (lf 15436734566))) (node (node (lf 253969) (lf 1053937981860438178) (lf 119311441764553) (lf 3162443)) (node (lf 116558702772373) (lf 101167217803412) (lf 69825498701911) (lf 94568200896536)) (node (lf 121506572230797) (lf 565315) (lf 893035) (lf 123157382692916)) (node (lf 29139809902627) (lf 15906513101) (lf 3195139) (lf 136354877866086)))) (node (node (node (lf 548899) (lf 98967322140834) (lf 6510223437) (lf 3195157)) (node (lf 3288473609) (lf 12819243183) (lf 9150593986187708924056) (lf 3318163)) (node (lf 18143619768329) (lf 1116998273120764072) (lf 53332622835744) (lf 109961632350236)) (node (lf 12819095703) (lf 127008023060679) (lf 1076488969238724782) (lf 117660629778496))) (node (node (lf 1237127) (lf 26940786663461) (lf 51132995624981) (lf 3309861)) (node (lf 1543675923) (lf 3288702993) (lf 53332555816989) (lf 11274616839)) (node (lf 6789122479188201341064) (lf 4362510365) (lf 557092) (lf 13892911144)) (node (lf 35736342700049) (lf 7969930299079227113608) (lf 16712016057) (lf 117661166649416))) (node (node (lf 110512261177481) (lf 32438613270563) (lf 52232641372183) (lf 3244349)) (node (lf 46730922074117) (lf 3557187603) (lf 123709890928797) (lf 14228185172)) (node (lf 119857371906203) (lf 1144019871287591070) (lf 136355079848104) (lf 123156845821996)) (node (lf 1335331) (lf 128657491869900) (lf 8523726942) (lf 117661971955796))) (node (node (lf 647199) (lf 3288703013) (lf 136904298930391) (lf 3293515)) (node (lf 17044108140563) (lf 12148048020) (lf 69825364451359) (lf 10201096216)) (node (lf 990879889489084564) (lf 5167980613) (lf 892973) (lf 105565599039546)) (node (lf 3557072931) (lf 15906611405) (lf 3260675) (lf 3557072931)))) (node (node (node (lf 872488965) (lf 56627600613411) (lf 6510223377) (lf 3227927)) (node (lf 5436219409) (lf 12819226791) (lf 8255152219) (lf 3285391)) (node (lf 13745371906056) (lf 8254873627) (lf 15101305049) (lf 117658213859356)) (node (lf 18144022470681) (lf 1646665) (lf 7449747505) (lf 139650862661696))) (node (node (lf 22541666164741) (lf 22542538801160) (lf 50583239802900) (lf 3309863)) (node (lf 3025491222364862709779) (lf 4362477585) (lf 53332555702301) (lf 12080021511)) (node (lf 7969822190145161576584) (lf 1423172670513905708) (lf 7382818886) (lf 126455112319016)) (node (lf 87045020344130017658339344) (lf 8560262142083443753096) (lf 8523833435) (lf 139651399532616))) (node (node (lf 1155085) (lf 10994736874783114616866) (lf 51682885550102) (lf 3350935)) (node (lf 46732801187861) (lf 3959840803) (lf 121510330736797) (lf 15435874311)) (node (lf 18143888187405) (lf 4362469408) (lf 8255299691) (lf 102266661453876)) (node (lf 11208532131) (lf 7315529805) (lf 2089185) (lf 139652204838996))) (node (node (lf 1433745) (lf 130304007577771) (lf 136903762043033) (lf 3244369)) (node (lf 47830836387863) (lf 311318) (lf 123710025195735) (lf 116558433779736)) (node (lf 1302559) (lf 4899512325) (lf 15906480301) (lf 13893058618)) (node (lf 29139809902597) (lf 1695823) (lf 3350935) (lf 29139809902597)))) (node (node (node (lf 4630683653) (lf 3154436131) (lf 5839167571) (lf 3244315)) (node (lf 11879456909) (lf 26941189365801) (lf 6376087579) (lf 3187075)) (node (lf 88520954929289) (lf 104466155389082) (lf 1925351) (lf 139648446742556)) (node (lf 53328528793625) (lf 43985364631620) (lf 7382630448) (lf 14362001475))) (node (node (lf 40133852274697) (lf 128105521160357) (lf 120960776315076) (lf 3244331)) (node (lf 46730922074131) (lf 106114751783081) (lf 12839352759550854397980) (lf 12885426183)) (node (lf 50031738724379) (lf 1423172670111186972) (lf 15503777959) (lf 102266124582956)) (node (lf 106113677910169) (lf 876635) (lf 13946306040904549089338) (lf 14362992726))) (node (node (lf 112711552868493) (lf 129204227498147) (lf 118761685827734) (lf 3293509)) (node (lf 117108525703317) (lf 3557187605) (lf 1826911) (lf 17046683655)) (node (lf 3394345040695296950284) (lf 12953526449) (lf 1941739) (lf 12080242740)) (node (lf 1368227) (lf 7315628109) (lf 1843393) (lf 139652339056726))) (node (node (lf 1433759) (lf 1062946280693907620) (lf 136903762026697) (lf 3178845)) (node (lf 5838725143) (lf 136902151184565) (lf 9371954918371161129118) (lf 136349643374616)) (node (lf 6375596059) (lf 117111747322053) (lf 8523735147) (lf 126456320278586)) (node (lf 3020201989) (lf 909391) (lf 3326217) (lf 3020201989))))) (node (node (node (node (lf 286727) (lf 99517413499043) (lf 1712209) (lf 3260687)) (node (lf 1140957193) (lf 7449485359) (lf 9150593986187843240136) (lf 3244383)) (node (lf 1253401) (lf 136902151184553) (lf 53332555735073) (lf 102265050841116)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 69826438324327) (lf 12885549120))) (node (node (lf 319495) (lf 783718705347707014) (lf 102157552558725185994768402) (lf 3277089)) (node (lf 14027071633) (lf 26941055115281) (lf 122060556427418) (lf 10201653272)) (node (lf 119309428007061) (lf 3959857197) (lf 884804) (lf 11274838056)) (node (lf 35736342732817) (lf 119310502125705) (lf 8187953202) (lf 13422420040))) (node (node (lf 79791760605864921497911300) (lf 8560118005452542083208) (lf 990910679573102740) (lf 3326257)) (node (lf 29139004497941) (lf 434227) (lf 14832853149) (lf 1105999)) (node (lf 120409073885339) (lf 864796144299262110) (lf 136904835670185) (lf 13892943916)) (node (lf 106113677861009) (lf 1794255) (lf 69827176546398) (lf 16644694136))) (node (node (lf 385041) (lf 1417261) (lf 136903762043093) (lf 3195211)) (node (lf 116560313385109) (lf 12349513892) (lf 53332690001951) (lf 98966247473176)) (node (lf 88521223348365) (lf 581699) (lf 7315742765) (lf 126455917625396)) (node (lf 2751766563) (lf 14832738501) (lf 3219847) (lf 139653412798566)))) (node (node (node (lf 9518817198302440767492) (lf 1368103) (lf 6510223433) (lf 3227925)) (node (lf 5435957257) (lf 11745452199) (lf 1794139) (lf 3342687)) (node (lf 18143619751945) (lf 1116998273120665752) (lf 53332488618016) (lf 10469629980)) (node (lf 14966579351) (lf 963883583378350214) (lf 1144045712696787118) (lf 123158187999296))) (node (node (lf 1368199) (lf 22542605918217) (lf 46734814781461) (lf 3326245)) (node (lf 1812111379) (lf 35737416572945) (lf 51133398294557) (lf 11275395112)) (node (lf 7969714099905612644488) (lf 4362444829) (lf 7248314404) (lf 116559507521576)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 16711884985) (lf 123158724870216))) (node (node (lf 110512261243017) (lf 58827831877675) (lf 51682885648454) (lf 3277117)) (node (lf 46732801155093) (lf 483379) (lf 15101305037) (lf 14362402902)) (node (lf 119859250970779) (lf 1144019321196232862) (lf 1925227) (lf 126455380754476)) (node (lf 2617548835) (lf 1679437) (lf 17114587327) (lf 123159530176596))) (node (node (lf 9961593105864873607174) (lf 7315267629) (lf 123709622509721) (lf 3342667)) (node (lf 1677910035) (lf 409638) (lf 69825364418591) (lf 109961363914776)) (node (lf 990879889489084556) (lf 42336097181701) (lf 7315497005) (lf 12482797626)) (node (lf 29140078370853) (lf 14832738445) (lf 3285391) (lf 29140078370853)))) (node (node (node (lf 1409359877) (lf 3154452519) (lf 101553310987325458780586000) (lf 3277079)) (node (lf 2951695242168969035784) (lf 16040452263) (lf 6241869851) (lf 3309935)) (node (lf 17593863946248) (lf 549471593488007194) (lf 15101272225) (lf 123155772080156)) (node (lf 35736342749213) (lf 44535120453701) (lf 7315529777) (lf 13422362691))) (node (node (lf 40133852209157) (lf 26391030841352) (lf 46734747664404) (lf 3326247)) (node (lf 1220629) (lf 91880723694654925561987088) (lf 51132995575837) (lf 12080701492)) (node (lf 7969822190145161560200) (lf 1423172670513905692) (lf 7382818854) (lf 136350717116456)) (node (lf 87046200935750735069642768) (lf 745549) (lf 8523833403) (lf 14227767375))) (node (node (lf 9887797121270329483268) (lf 10994736881380318609451) (lf 122060287959238) (lf 3178821)) (node (lf 46732801122309) (lf 3959840787) (lf 14832803997) (lf 15436144742)) (node (lf 2214830101) (lf 12953575609) (lf 7449960491) (lf 105565196386356)) (node (lf 11476967587) (lf 5436448781) (lf 2089153) (lf 123159664394326))) (node (node (lf 1695889) (lf 130303739125901) (lf 123709622493385) (lf 3342673)) (node (lf 5838675991) (lf 3355754518) (lf 123710025195679) (lf 117657945423896)) (node (lf 2214846487) (lf 5704884293) (lf 130307833036972) (lf 116560715481146)) (node (lf 3557105701) (lf 663631) (lf 3178761) (lf 3557105701)))) (node (node (node (lf 4630814725) (lf 6912532515) (lf 6107603027) (lf 3277083)) (node (lf 10805715081) (lf 3288719405) (lf 4501428942933745877018) (lf 3219847)) (node (lf 101715094462601) (lf 12550750362) (lf 1892515) (lf 94569274638376)) (node (lf 53330676293663) (lf 40136872591368) (lf 7248412720) (lf 15033172035))) (node (node (lf 40134926016521) (lf 128105521225897) (lf 990910679573102740) (lf 3260715)) (node (lf 29139004465171) (lf 106114751766697) (lf 123709890978005) (lf 12886007872)) (node (lf 10404368998033204142098) (lf 106115691405487) (lf 1071984270166769830) (lf 105564659515436)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 1941725) (lf 15033172047))) (node (node (lf 112711552966797) (lf 129205167038635) (lf 999917878962077846) (lf 3211591)) (node (lf 117110136316053) (lf 3557072917) (lf 53332690034775) (lf 17046757502)) (node (lf 88521223397525) (lf 12953526433) (lf 15906726059) (lf 13893009460)) (node (lf 1400995) (lf 3984911095072614285324) (lf 139654621561024) (lf 126458870415456))) (node (node (lf 1695903) (lf 1062944631225090188) (lf 119311307448473) (lf 3195229)) (node (lf 84023517438318590189256710) (lf 101716973658265) (lf 1843297) (lf 139648178307096)) (node (lf 6375596055) (lf 13691846853) (lf 7449960495) (lf 136351925076026)) (node (lf 3557072901) (lf 1712335) (lf 3178765) (lf 3557072901))))) (node (node (node (node (lf 286739) (lf 99517413531813) (lf 53331750395977) (lf 3293455)) (node (lf 5435957261) (lf 7449468971) (lf 9150593986187843240088) (lf 3277151)) (node (lf 18143619768341) (lf 136902151184537) (lf 53332622934096) (lf 105563585773596)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 69826438324271) (lf 13893107776))) (node (node (lf 581639) (lf 1035923583015338118) (lf 1744981) (lf 3326241)) (node (lf 14027202705) (lf 3288703017) (lf 1810525) (lf 10469212167)) (node (lf 119307817394313) (lf 3959857181) (lf 884772) (lf 109962437656616)) (node (lf 53328528777233) (lf 128107668971721) (lf 2039929) (lf 13893173320))) (node (node (lf 92919001391241) (lf 8560118009301034123400) (lf 1761367) (lf 3178813)) (node (lf 46731190542357) (lf 3959857203) (lf 123709890928845) (lf 1695879)) (node (lf 120409073901723) (lf 1144019871287689390) (lf 136355080093896) (lf 116559775957036)) (node (lf 8265006124671624773776) (lf 1925327) (lf 8523825262) (lf 17046683727))) (node (node (lf 253959) (lf 3288703019) (lf 119311441764505) (lf 3244363)) (node (lf 116560313417877) (lf 12349513876) (lf 69825498701855) (lf 102264782405656)) (node (lf 121506840682645) (lf 680003) (lf 7315742765) (lf 136351522422836)) (node (lf 29140078338083) (lf 15906480325) (lf 3227907) (lf 139654620758136)))) (node (node (node (lf 1335431) (lf 25841275035683) (lf 53331750363153) (lf 3277077)) (node (lf 3288604689) (lf 12819226795) (lf 6376104027) (lf 3211631)) (node (lf 144128933447761928) (lf 1531963) (lf 15101321437) (lf 13892812828)) (node (lf 14966841503) (lf 1035941177416278150) (lf 7449976913) (lf 126456722931776))) (node (node (lf 1630343) (lf 26940786647049) (lf 51132995510293) (lf 3211559)) (node (lf 1812127763) (lf 4362477609) (lf 53332555767885) (lf 11543085063)) (node (lf 7969822190145161576596) (lf 3557138461) (lf 1892455) (lf 117659019165736)) (node (lf 53330676293657) (lf 8560262138234951729288) (lf 136904768684216) (lf 126457259802696))) (node (node (lf 756688309946753158) (lf 58827831861283) (lf 51682885648406) (lf 3309885)) (node (lf 29139004465157) (lf 417827) (lf 15101304989) (lf 15033171975)) (node (lf 1286173) (lf 1581121) (lf 7449976939) (lf 136350985551916)) (node (lf 2886000675) (lf 5436448837) (lf 140203706269886) (lf 126458065109076))) (node (node (lf 1187975) (lf 7315234853) (lf 136903762043081) (lf 3178833)) (node (lf 47830433718291) (lf 409622) (lf 105784551419033653416149022) (lf 10201194520)) (node (lf 990878240020267148) (lf 5704851525) (lf 7315497005) (lf 109963645616186)) (node (lf 24741763391493) (lf 15906480269) (lf 3293443) (lf 24741763391493)))) (node (node (node (lf 2483101701) (lf 56628003282983) (lf 114912724066449) (lf 3326231)) (node (lf 9731940489) (lf 16040583343) (lf 6376087635) (lf 3342703)) (node (lf 17593863929864) (lf 12752216234) (lf 15101206689) (lf 126454307012636)) (node (lf 53328528793629) (lf 40136939708425) (lf 7382859856) (lf 1695811))) (node (node (lf 40134925950981) (lf 26391030824968) (lf 414377900465750036) (lf 3162411)) (node (lf 15944596496403) (lf 97318524526761) (lf 105180088500219139439820828) (lf 12482723847)) (node (lf 1269787) (lf 1423172670513840156) (lf 6912786470) (lf 139649252048936)) (node (lf 87046201075363972919820304) (lf 876621) (lf 8255266875) (lf 14228774996))) (node (node (lf 95118293082253) (lf 102816082665643) (lf 999917878962077846) (lf 3195205)) (node (lf 83417800140907063963435012) (lf 1482805) (lf 14832738461) (lf 16643981319)) (node (lf 6241394717) (lf 12953575601) (lf 549499634927362090) (lf 12080144436)) (node (lf 1351843) (lf 6241755205) (lf 2040033) (lf 126458199326806))) (node (node (lf 1302663) (lf 130303739076749) (lf 136904298930389) (lf 3277139)) (node (lf 2080563219) (lf 106115288703145) (lf 140202699612375) (lf 123155503644696)) (node (lf 6375612447) (lf 5704818693) (lf 1957999) (lf 117660227125306)) (node (lf 2751766533) (lf 647239) (lf 3211529) (lf 2751766533)))) (node (node (node (lf 1105927) (lf 6912598055) (lf 5704933395) (lf 3326235)) (node (lf 11879456905) (lf 3288719401) (lf 14967087323) (lf 3277179)) (node (lf 101715631349909) (lf 4362559541) (lf 1925283) (lf 98967321215016)) (node (lf 18143888220177) (lf 43985364631560) (lf 1007699) (lf 15435874371))) (node (node (lf 40134926082057) (lf 6789194545579406164104) (lf 120960776315028) (lf 3309867)) (node (lf 46731190509587) (lf 97318390276241) (lf 15101305051) (lf 1105987)) (node (lf 10404369013426501156891) (lf 106115691405471) (lf 136904835915977) (lf 11543273516)) (node (lf 106113677893785) (lf 1695949) (lf 1933532) (lf 15034081376))) (node (node (lf 112160656195725) (lf 102816082649251) (lf 122060220711062) (lf 3227975)) (node (lf 117110136348821) (lf 29140413874196) (lf 69825498701915) (lf 85772107743256)) (node (lf 86322065875085) (lf 12953460897) (lf 1925291) (lf 116560312827956)) (node (lf 1351717) (lf 14027432133) (lf 3162371) (lf 136354475212896))) (node (node (lf 1695919) (lf 1062946280693858444) (lf 136903762026649) (lf 3244381)) (node (lf 118208171548823) (lf 136901614280873) (lf 53332690051153) (lf 92369446043676)) (node (lf 423355959239458838) (lf 14228750533) (lf 8523735143) (lf 139650460008506)) (node (lf 88253503491431971867082756) (lf 1695943) (lf 3162383) (lf 88253503491431971867082756))))))
set_option maxRecDepth 524288 in
private def p2294978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16261fd858889e30fe427844ef87f213ba1bcc36306f101160108044808700840214041804201021c4c02707110e1e0138386870b009c1c2441587ea105207ec02301f910661fe897a809f00a4027405180520142146c3fd0831040e0158102820300ac08041d9851a07622c5c4030b1508960168224844f00b411344fb880213ea2c6c4030b1926ae0b088d4917b100445e481d805620724d4c40107fe117c3dd49a788362512496c38b12591816302806c8ff308543fc49a5883e1692417c3bd105e1a0a2f1c5e30019268e1b7839c934303a422d499f8b2e16742bd82b110612676106886b858a0bb22f3c0a310d50d2609e800d0bce186a1a3c34900f60d1a4cdc4db08a9240605a82dd120204d24aac77312a926660668922932f10742d2499582960c624c9c0e908bd26462b0898f83be149a4c6c4ed09d220c23fcc7f900d9262e21684309313136c283498789b615dc2e745f3877a17cc313497f92fe01b24c2c507072a11324c1c6cd09b6115a4c0c06d036625fe2ff869b0c4125f62bf853488bb0e2c22e46058d2618124bdc3e1083125e620982b10b3525de10689758aee14f24b9c0b5124d25c616288de92df128418c496d8ef21dfc271877692d707d416f442d885a14aa4b4c40307fe14f24b3c6d50021259624f845487cb0f941f083a892c7098418e496181a62452054c0470151257e0fc852692bb106c228495b881a16724acc0e908b1255e015802f08bd255635c808092a703a426d845892a30dbc295494f8402096413c494d88421374226494b80ae06f40b845df8d36177c00646598d3219624a4c2830b3117e634c85f8928f120c2a2804d0765251607a844e92870bdc171466d8cda0ef24a0c1f5046d24fe16282f0927b0ca43a8493b88c610fa49cc4c1094924de207839e874b11641d2845e926b02d408b4933819a045a498c1df047d24be2418545125b01341d7492b8b3e10ca494c0f101da2022493c1f510dd24961b7852492470b7c2d184329243136c22f491f81ea0bba160c3830a6d0ae616082b90101190615a864100d924760d1850c8c031804036491b870614ca48cc0df05cd245e036866f0d3617fa475c57311d5245620d8432922702d4219491185ee0b92487c0c711e524362eb87e0921710341d04909881a1432333c6670779241e20d8430920b0fb413f490386de14b2480c031046d23fe0d7811091fb034c47dc4b111e923e62b5852691ef0dbc43048f586de10e2479c1a311e300fc08b48ef80ba05c2476c0cd086907be0f782368cd31a042f6c3bd0bda19a2475c05d04fd23a610a82ec91cf086429b48e5807e044a471c25d04f92386206839e91bf086417648dd8046009417848db843208c246cc2190465235e260844291ab12840a548d38d52234628e8010919f1c2c331c38b08a917862f08663077923362d284290a49232e2bf84e30b95232617782ed01f2087c10e8808918f0acc462c4130b390a5e2ac858d052e0a4418b48c38afe1fda460c08b01120d4a45fc54f0a4922f60c484a309f522ee20d844e917316842e448b783ea1d9a45ac1bf03821e3244ec2bd1139225e24088969167096418b48b1894e110a457c293048d22b62bf8596915715842df48a98716117a453c4cf0dbd229610380e305d5199633283bc9147037c442484f8d7a213a450c5430f1d227e1a0834301012276100823e9137096418e489981b6221244bc1c1025922561a583188be717cc336433f867a0cfa440c4e30b91203e407831683030c6418e81811101224e17e889181b20b9a447c341062d2236365884e8ff715143fd488b86520c7c39d41d3848e074c124488988b21bd2443c25904f5221626a843e9107147c1e54881851e020243fc3e506fd21f610282ea90f708141724879829e039a43bc01710eb006429548738716116a438c2f710431a94410486f858a0b7a436c27904f60fbc02f433f867e0202435c28b03020202434c20305c9213e3fe884e90cf15142d74865890616ba431c3b1075e0f7c1bf4861883610d242fc6110c331a7430c485d8d7a1ff242dc6d90021216615e820705ee08fa42bc6b5002118e612986390c5d2156358801090a712c421c46398d3a18e227ac4f50949214618182bd047d213e17e82e4909b0bf4181875490970be417248498d961edc04048478d7a0042422c6b90021210e2e9878c8c7b1a4c31e444581ba1112420c2f905fa1c8a41fc7550bb21d9a41ec30105fa1cd241dc48308e21f6241cc3e506f920de008883583ae0b92419c5810af220c603683bd0c0220be34e8664905b0da4220482b899210fa414c47f0b5d209e06e82e6904b11e421f4823896206a428448218ffa0b9240fc1dd002120760c2810090370514252481989c6142240bc4d50b7d205603680450bfe1a6c2fa481382860c62408c0df05d5203e12c8010901b1984304c06d0be618220ecc1d9044d202e0f885269013003403685e30d3a18022f4c00d0bcf17a42f3480788be201607482ee900702d41754801801a0ef42f386990ccd17c600685f30be119062ff869b0c811ffe10382e48ffb080c00847fb85fe16ba3fcc6010bcb17942f1821100191fde10c85348feb03d422847f3898a135c1e547f1843e160429a47ef81f613943f6c44f0b460bba259c40b096614323f5c4ab09ba14223f4c3210e9d) (q (ReplayFast.packedGroup 6 0x2a3c54c87550bb61d8a54cc2c705be2a040f181f3123e178c54bc68309dd27ae53b8a4d0b6a2a0c4f58323064217242e382cd12f60bb454780ed042a08442bd8a2a94ef16d41a48a85022127ae52685b5150625ac3ab8755059a25ec4fd85db0b92171c17680ed00061d8c547857b042a27ac5158a770c012a5615681ab06a52a4e0cc817d02212a46332868709de24541eb8860951f10742478432951b0b544d24a8b94b229c2544c1ad01292a1e20e84a909be1272057c49b015d2a162da817d0b910d260bb85c8815f02bc1a44a8387f60fe42e24a8186ce169204ac0390562025253dc2d314f529fe2da8a7d89ce172253dc1e514f310b42d24a77854e28d42b2856d0cc928d62ce8599081628d253ac5b514e7160c2e34a7194e2168c16982d5086a0ddc2f14a7194de299e52d8a670a5529be0f281f7134a178a536ca5b0a5a299e1ba866484e309c4533873494d31cac1e54a678e421cb42ec85d70ba21c8c3988737063e1c7c53383210b5a1c7453580b514d129ae43e869a94d31b84534897b0e5e03a45358727081a0dbc519845a94d721cc51f873294d303d447f4a678642299638e887b0d35298e2b4866694c307f42954a5f8afe171252ec50b0b26172a52dc5630a4d296620e84a90865295e2cd85030b9529562bd8a538ac616621f8c36907e1294628e885a949f1e1c1e54a4d8046008408949e793ce0442525c75d079515662ac858a949306bc0d08714948f10342cd4a45818e12c42194a438b6a2202520c8ab0a4d28fe2da8a2e947b0da42954a3b8ad614b251cc4a9095e19b2203c40f080e28a251bc8ab0b3128d62bd866494670e041cd4a3188de14fc2d74a2f8afe171a516c5ef0cbe0e1a4eac1f512a125ae166896a8fd30dbc48542718fd209c44ea877c84e309c450b418f830e063c2524a2b80da181431f861d04a604f418a4a2989be139c418409588260252513c039035a045a512c03f046d288e26d88a8942f0b3442d88df0a3a1f8a4f1c87d10b526b608b8111007224a2138c7e913c626b41384a15806608ca500c41f01da02ca4f5c4fd034627aa4d6c5d9135a1e224f9c41f086526b616680cd12d522262ec85d10f2509c644482cd0bb2277c3c487810f0a1cf41538a01123e237c4bd878b0f1e03a44d68783007e10344f98095046e09c42ce4a01859a23a435d819b035a247c46f897b0f16274c3c780e9021626b44708782911309942ec88890f1127ce01f8a0091130b342ec88e913be1e143c086bb111227cc19d80c7022e00cc01c89fa93e70b343c086bb0c9625ec17680ed042217a40198a169113068c0cd81ad0676192430047e991121df418f88890efa1fa44448767069e27ca444c889063e2852510c03f1215280650b89fa911328044448a158dce175c4fcc9ef0ef1222650a86e513f2222250fc6f90a3a1b2a444c5d10dfa16d44bd80e90ba21bf42eb86f70b92136c2718888943b21ec4d74a1b90f61aa250cc0e912f528562eb8a1113de285250bc0cb022d285616682ed042a25ec07880e911ba237c48f879d0f7a1f543ee89ad055e1eb41a9803f035627ec4e983710739284e2058830942327bc3e64a0f89b60e0422b4a0d801a18fc1294a0b8ba21dfa502c3210dc528065008a049413077c1724a058dc60c84373485f815e04f442f80fc9403175c5008a04940f0c8439c4a058e761de41518a03835e0d4a4e5c91f05de272c3bb4a01864227bc3a549ff871e147433e49fd83be200a4fdc2cd13d225ea4fcc5ad13ef21ec36549f590f61a7a4f9c30d13e321ec42d49ef835e27b6157835293d7031c08b8111006600e44f584b10a1a10e41fa836313d127ae3ce87bd13d3276c17649e792a614224f2c03f11c1278e2ec86e893b708544ed49458836138c4a249e189360d224efc5d90bae1e324eec5d90e79276e108892893b315ac40549d783e2236a4eac5d90ed5274e1fb880d07112746154859c939f072c34d49cd8ad616724e5c0e9135927263948725101106160c28102938f19e43458808938b0af4181836093870b2416585e893830fa422149bf87d60f9c22144f5828e12f427a49bd89be138c2f686030b4926ee250831c937307d437f49b7858a0bba4dac2590d5126ce12b82590ca602024d8c259108d26be36880108d971a9400846a98d960042350c6cd00211a7e35480108d3b1b74008469b8d5a004234cc6c100211a4e36383ca8d171b140084689803e004233ec02f002119e635f801083b300b40ec439187fe0e421c6c3ff07190e3e1ff838e8ca71b1c008438987ee0e221c3c3f7070d0e161fb838487130d941c4438786ca0e1a1c2c3650709194632986508c8b194c32246358ca618d2316c6530c59189e32986268c3f194c30f46178ca6185a2fdc6530bf50ef634583bc80db1a2c036400d8d16003232dc68b0cb519de34586888bd71a4c2f546318d3218c2309c6990c25183634c860c8cbf1a6432f46658d3a19922f1c69d0bc519ae34e867c8caf1a7432b46498d3a1922305c69d0c1517fe34d85fe8c6f1a6c31b45bb8d4216ea303c69f0b75109633c84248c0719dc21243bd8cd60ef2036c60700d917fe2ff806c8bdf180c036400d8bde00322f5c5eb001924a60118928852f100c14b4815804220524d6c46f10e5238e2b888e292f70b341774221804a0882212c3670849) (ReplayFast.packedGroup 6 0x2afe078897a954b15a433240eb817603ac0884287850e0c5248bc5690ac6148c33685f1083e02ec21a466f8b32167414481b7922e1052035c27100d61bcc3ba85bf0ac22afc3e987b50d9219bc3a3832103e21e240db852d0bb61f3453f82a70b3a2894552840b08260de432c85ee8cdf2afc3e985610f6a1e6436485730ae229d433787890bb61f3453f8a95091a218415885270f6a1e645604a958f6e0f2a337ca750b4e0d3c15785dd06a62a542ce84fd033217fc3378ac1144a14b41e78414958307dc4fd4abf8baa174c508878893f300e40cf8116836f16d414d85c7051208c204ac2a7055e1cf2035c27100d61adc3b687710dce02543b585d50bb61dfc3bc81b7016a031c05d80cb0e0a05c40b58053026e2a244fc85e3157e160c14f8a36957f24a430084e7033605fa0dbc6e7012a06da55ac5bf151f1584536c1f50a4d06de3b585db0ef217543bf8a59144e1dc435b81b7053e16fc536860109ce066c52e41b794b21dc43b686b7146e15ec2c181b709ce066c285896b0222045c2c7866d01d600cc2f88a8b83ca149a536c29f0ee21db42b08a6d03ca07dc1178929022506de3b8876d0d6e2a3a04ac6e7012a2a2c3a980cd036d2a2e3738095036e02d417581df055e2ad24fcc1cb108906de0db85c1069e1dc43b686b70b4e0abc2ee84fd13da06640d088ab0b3a166416a857b0b06180453886650b6617220dbc03904990256373877f0ba627e2035c27100d606dc04a4621829e038a04ac09515161ba42ed86f714fe16d435186eb059a25ec17682110b92290c05584df01fa188430880d10bc52a2e04a86e90bb61bdc52c8a7f14ea16d437786a30dd62afc1588a8b0c012afe53f8a750dde1a8c3758a8f9156218251ac1a70a19188637485db0dee29fc53a85b50dde1a8c37585c90b8e15ec45588610562164c2ff8a290c4212bc0d9850c90c3167451a84130c0106de04a834f0b6a170437786eb0b4e0abc2ee84fd0b8e15ec18f83230dca1b7c43080b5036d218619185b506a60d242e48a8f10c22ae4277841f0d0a184c07e897a95732a3c2198a0595222a0a04ac6fd0baa174c37486f706461b7c04a80b5036e0c7c37241b78dd216fc175817104ee281204ac6e9055e0c8c0db86ef0d461bac52c80950b7e158455c88c70b3a16642058ab715760a2430086190cca04f42db8555157b0b3418a4abb8462005c11a4ab983961b2a55bc5e30bd218042be8666812b22ac04a41b7833a27b204ac2af0b3a107c219850513d901ae04a81b700d52ad611b810d06a52ace16685a4956300fc1194aaf859a2a02556c4a90a112aae01180210229294e13b817093d3138428448e583be0baa0dbc0b50b7e2644175406b812a09c40db806b0072289c4218495049b06ac08b406b80d6210c1268494908717542ed87e0892b210c3c9424d855e1254126861f87ea0fec2cd4495833227b2126c2af049a16fc2b0859d05ab0f441e78438849b29341578a9913da068416a85a30b3e107420f8a53087209342df85610b3215f4143866d062a187c09e424d855e2a9452685ff049a27a447242d583420abc54c8433086a2a9452985b9092a16fc2b0859915560a1c1448315046a0b4c16a803f0bbe0932555c5ff06de0932551c8ab0b39294e1578a3709721a04302857d0bd909362df866f0ac210542ce424b835e2a6a035ca5905ae2934529806b0336044408b817d01d605e40198509096212bc4f68a99049616dc33686510be20794555852684972a6455185a3062a092c336824d049e0cec554c00d0c9d092e32885f104960cea551ca99154e169416985e90c962a8c52d4aa78cda17c454fc2d30b49294e4f78a5295370fd41fc850a93d3168c4f44a5394b22a6416b8a9f15360a7c5548a530cca102c257859d07b210e2529ca530b3e296454c8a910cda194414f8a45154e1664555c56b06752a9e52c8a9915220a7c3368651148a0a241188aa383e20cea529c683053e293452c8a530836107c2788aa712d600cc5514aa98afa28da551ca5915322a8c3364aa7842a08d2551ca990be2083c0f2823094a70a7c5268a59153210d45488aa3154a169416985e90cce15f45294aa58066007411b4aa385aa169254fc7c70baa1e1254dca4d14b22a643008a9b0b3e16dc5488664953729343008a4d15322a2a4b5c40b095e141a0dbc5b5149a29dc54c81b7069e17242e38a95151e25aa548c43307ae10d2430ca990836218421983d7150717b434084b894e32a3c2ff86050cf61a1c277841b10c210cc1eb84b892d716d454185c10b4e29d42bd85dd0c02181427e8a90836f06dc01c8117011e289c53b8a4d046e0b344b54a6f8bc618ba4b5ca990b6a29bc3418a9e836f2a6453b8a4d0b6a2a0c53a860112d606dc08b803314e20b4c16a85e294e32a6c30041b794ee16d45418a4d14ea17fc3108601153206dc09d8a709543055c219413b883a04ec2568a8f09392a7e2da891f0b922a7654784ee95372a644cb8a7092d729d454c8a770b6a2a0c4b54a9986ce0d8c21a496b949a18042da8a8a812b02544b580cd0ed22a644f5496b92d60c7c3b48a998ba627bc3b1496b92d627ae3b485d50ea902562da8a8313d602d406680c701961d5c381897b13f62a5408387550bb61d8c0b88053012927ae2da8a4d14ee27ac01c8a270226045c0d580ed0b92))) (q (q (ReplayFast.packedGroup 6 0x2e360cd8114971706b408a4b89845a044a5c3c0f505e12e1617d82e4970703d41c184510b460bc24aec0f512b92e062d1845096ff11945ae4b7d82262dee05d80cb0bc52de605d811296ef15042d74397843223641cb853696eb10342834b7389ca13744184b7183ea08c25b7c36908852db62c1857b10612dae20688ac96d3150429e486788de219a5b3c0b513cd2d960ef8b1e96c30e0c1cf4b5f8afe246a432c30110c9295e2a985a493970da42924771881a142a35cc5d70ef217643b586b90ee2295a4b6c0e9136d1dc62e885d90ed6175c35c89cb0ee216b44b6877516be26864d089b696bf272c2eb877907020dbc59d4b5d88b62d7422a4b3b881a0e6a4b6c5d90ed61ae444589cb072616b44b6843b06fa2bd62b985be92db17643b584d516751dc63bc877f081a1ddc4b68af50e420abc35b876d0ee22d5a57ac3090dce06bc28549cb8d7217643b585d70ef2272c52bc75305fe0c0439089ef0dcd272e2ec876b0ede2bd44e586b90b5617442eb8779055e1dbc3bf86b70ee20b144f6819d03622d7c5b0877b14ae15dc29e820d05d92d8e281859a96c3111c2bf880c96bf0e2c46f877a93971ae42ec876b0bae1de439083090dce06bc1a98b550566272a5aec18d02012d6e2bf853296b3164c50985b10b8d272e162876d0ee221ac4db89cb0ef6087449480c905be005c08b4af58ba21dfc3bb85d712da1ae42ec876b0ef21adc3b6877115ea0c2439082af16af0d4c2e58881033a06c42c1857b0b6620c44308a1307b6141a57ac6e715ea0abc39082ff0ea62d4e162891e95eb1de450186e6941706bc3f4c2b306a51ae635c85d70bb21dac2e8877f0ef21adc3b687710fd2282c0ce81af03621b9c241847308fe1dbc3bb8775081a25ac5a8860115ea1994254850695eb16c42bd8af49417142c206876f08de1ddc23d877509061b9c20986b70ee2282c45d80f316a6232c1c34b4b8b622d2a5a9c6610c122d462c185ca941711bc23d87770eea272620d844c8fd31ae42eb85d112da11bc232876f0eea0dbc3b8876d0d6e175c3bc85d10efe1ae44b6846f0ede11943ba85d90ed611cc37381af0b521fa45a8840d09be139c5a98a0b0e420e842cd803105320a8412489c90c012d4e3b8876d0d6e2d4420684e709c62d4a5aac2a106a52d4e1cd859b0542274a5a8c40d0b0615ec51484af0a191fa601d87e894c7158c5314b4f8b3a129c4554b4d8afe28bc2e585b114512d2e2d9883096930dac1cd4b4593860b7a35cc5d70bb21dac2d786b90a821c843bc82af168a280c1a980e90dce06a44db870511221d4a5a2ca0306a61b9c0c881a9025e1c1405a80d9124e1d4a5a1c95905dd1ae62e8877f0b5e1dec2bf86b90a8a1fdc39046b98ba21dfc3bd85d70d720e3c5a28b42968f03a422b4b458afe28bc2e585a109b6201422b4b438efe1de446587769683130421f4b3f8b66171259ec3810a65284e2098a1296770cac3824b398ad6166259bc0c711f52cd62c8852695532aa419b4b338546275a598c57107952cbe2ad8574965b12c4595c40d03521432594c1af11e12c9e10c82f0813f1fc4494405183b616bc120824508f6027c0284b2583460442591c38311cd282e1578a470afe282a590c20310892c7e1578a24907320e421f4b1d88fa110258dc46508a92c6617f87fe962f106c20f85370bc619741c24b1583fa0b7a589c01705bd2c4607a8110961f0e14586c65f0ccd2c2e0fa852a901b14d4299821710192c262b48b078ac62002406c80d07092c161be843a806700cc0618116960716842e345678ace202a580c4210846200257fc0f301de202257ec1f1054e236a57dc2cf05a2178a57cc3790cae17da57bc0dd05d52bd627185c4906716742cc8413081620ca579c205108d2bc62cc822b0a692bbe20f843495db0814575c30d05c92ba60ba817d0a112b9e144828504612b960ba811295c70b344744ae1819617a256fc6a70e1220c256ec8e50a552b6e0ef852c95b30ddc0fb852a95af0b3446f4ad5839626ba568c41d08612b0e0cd80f102292a1e43e86a88cd319a425b4a2385e20424119427186ce0d8c218426987ea0fec2cb4267931e0baa126ca4d153220c209bc27100d61c8439686e10e4a1aac394824d0e4617542ed87370e6216d453a8a7f144602d406680c70e3e1bfc535816b0e3a04dc54382cd062a09a413388609447288c5618acd835a00ec08b4ac3881a29fc53a86ab158625ec07a8a3f0216274c1cf4ac394ea1aac394840d0b6a1c94484850b095e28a453bc57b0b8d288e39385b512f603d451f85c901d21cbc51187329393077c533424d8dc20c7c38f824d016a29ac190871c849b0d3c35587290b4e27242e085b514ea29dc19185dd0b9213f453888c10499272618f871f0d5a1cdc2e98731035e2b444e48ac3159a0c8c14c82a90e5e1bfc38e85bf14d615cc2b88a69002213dc252820502be2b3e0ee827893932b3c0d7811711fe296439286ab0e5218143048687158a2b5401a840d0a1613c420d80ef153e272256ac5ef0c62197c3008a59102a000c00c82cd01ea10e41768385095e08843328ad38af214ca568c8ab118d2b3e1508a02959b03cc08841ef806607ba0f0c1e1042208c2565c2ed13b60bba564c1ab0bdd2b1e01981f7046d2b162cf85b70b722a443364ac383320d4a560c9fd046d) (ReplayFast.packedGroup 6 0x77c118820d0a9625a2634c191044a0d3c114830d026e0c5c17281d50ca52d96112834f045231a423486f1061a1e9c5b282e498e70f141e383bf094e133c5e081550342245463986f090eb31dc2e987bf10ea0d3c3cb86c307e601fc03e840108060bbc1768807042a1eec07d80f913da173c0d481b1068a18143fc830f0c9a07dc293856b067121d6157879707e60b4463f81df046208dc1a988c1033a21d43fc4c7f98ee1d741e383c5077e0d3c112822905d60b9418680d9178231f60d489ec98ef31dc3df8c7d0ba61f2263ec34f078a01fc03e83c7077e170418f834b065231f46094c77924e0abc4a0801516e21e5c1f989b706a62304055819d0ff10896363807f00fa01d42d382250eba17642e8878706960c7c1948c770ef931f6636874498f706bc3b849d78802100c2e745ab8bf2010a112c5d70f7e16ac3a285d90f0e0abc114856b13ae1f0c112853f12b61e9a633c4e3104516ae2e887c90b56230c3e145ab845208942d58c6698f3075c1044c77862e26cc3a24c7581b20baa639cc690f7531c648f8c6f900e1eea636c8b30ca531ae217852a98d30ffc200846d08a9319e43d865298cb06c43044c6384320bca630c3ff0802317e233845498bb0ffc03e84010202117a62dc361037e2652403c3ff0802201a62cc2050ca5089603f89690a3a089262ac3e30ca531462e0834a97170774131494785a203b4178493d81d20ffc1fe84010a32115c0e087bb01ea1bc22f3c2cd05d916a625384d5185e1eda1f1c2f710d1014602883e30bb21e1a1f1c5d9189a1d544418bad0e79014628e805112790396262881a80a30144626875d00fe01f42e0834f069622cc194874480a3014428f8c5080a3220c62684d70bae16fc2b083ef07ce0f8c0ed81d703ba0c5c18e814301ca10ec2d685a908fe0142072c34f18aa003c2a2894701ca05c40e485e7171531561a78c550afe16641548bd518af24943a04c558e9a1d943e787af18a707e44814c51879605140ee831c927b3144441893c98a317443e44c4f86521d9249ecc4d0ba224f43b44c4d85fe21a2625c0d905c531260fa8764988f05d4418495392a61722622c2710182178a621c0cd0df525b64b6812a986311c40c2488383ae30c412c8883166209f2620c2af0e3d30fe1578730910730c44414c3d8f061e4c5af878e966315cc5984c3b855e236a441c05d110530e61028810986f0dec269843a986b11cc241838c986700f449b4c31828a226a140c0cd162a0a0416f4c2f819a10ca616c0bb13e530ae158829f145130a62c785830a1a141c0d68a288b8b16cc26f85c50b1e141a613c35d026d28ee1b78a3a984b2c3c2994c23828a05b2610c2f905cd307e01c8114983b051418c455d8aba0c5a60dc0df088530660f981e30bd117ee271844d172e0e1c02185fb0cc125fe4bf81b4872f0e5c2954b8b813a090a540c303008e04aa4deca8113792d661fa8b588cdf00943374b5780722e2a55cca9915712c5e1b38b16947707c451d4b0f86ca2c3a500c0bb140126f61fc89bc954f138c5ab499f86c62a9a134c269133d2f2e1fa8bca8cdf187c3374a7187f229c2419c61f10652ae61fc8ab8956f0fec55b405183ae01425f7c36317dd101e1fc840696db0fec5b64a1387ea284a5b9c3f916e51fe601287f895ff008c57f4b1381aa2c4a4c6c3f9131904ee2dc813a938f1a244e34a2987f228a2587c3f9161d2e9e1b18ba696030d9c5804adf8e1a2b7a035c22900d528061688a00979b0c245e649d3804e274a60bc0df0d51210e06c86ca892b210c24a4c158e8a0f2a609c77307951f163e283ca872300bc1c8438f805e0e3a3bec6b90ef9304620e841f0be219843368c0f870a2b4a606c25d0639302e07a8b249813081434e410380e2011c081813294c30dcc5304c078f920f2a602c75916be1d825e5c5951795300e17f8c0190d21a72528c33d063a075413147e394a21f8a5ffc56113952ff622f83a308b12fee120820110b52c3e27184df161d0a762b5829d0b312fd65fa850c97f315842cb4bf7805600bc22d4bf5894e16fa140c1eb05010e36017838c97e70df42214bf1881e06c42864bef86d60dcc4004bed89c622042cf844c97d721a44b34839907211025f4c03107592f9e05a82e890bb21741724be590d226ba5f1c2e504061a825f0c2e517bf080c42a4bdd84061a725edc203135d2f661f3837e97af17443a84bd58f120aa43a34bd38bb21e225e8ca7d0c012f3e0e9822685eb0b3417a43a986fe0ea25e6c545009a09225e5ca130b26155a5e4c0db08fa10f25e3c0c9006a045a5e2c0d3018a1bca5e1c02b11a12f0638783ca977f11842648b04977b150c1c5853c97770ffc200845e97730044350867d0056117a5c4cb8905e12aa60fa82cb01720b7a31ec41f15510a062918917083a10d212ac2c510de0cdc06080d50c9619342f4863d14b608440e88231050209525dbc4ab09be1422301c6670c0616c42d24bb5841a08fa5d9c43b06d22ec62df85610a492ebe4e5843a975b15ac4af4bab82aa05642864ba98956137c2834a3d947a10ea416c0b5105a14aa5d3c5df174b19541bc4ba383d617a25d0c0d311ed2e7e0fa852c97230bdc5c84b9d88c611525cdc14102b52e66045808d0b392e5e04680890a152e562d0891e9727031c48a4b9196420b925c7c9250edd)) (q (ReplayFast.packedGroup 6 0x47608e88628be717cc0da404980920202523c2af148d320e2a08545071d25d6106838112e932063c78c7f8a3a211a63bc32b06520c7c639c6df0dc61b9c638c7bb0d9531be2b984d70b7d31b62b887c4986f30dc195831f0e090ff61fe87dc98d315cc1314c618f1e0cac194831f0e2e31763a6877b18b71eec4b34c59863e211262ac789063e1dd261bc76b064e1c1a618c32b06520c7c38c874f013a1df2507c0e9141d2fee26284d70f892eee26883ca96e3129c4844b3b8ae615c459ac52516630f2c1b488d69613118c61b4a5188d2198a51ac7330a3a1a6a4d5c4d5148125a61c78454927b1f342678710921b1f84267871a8f0f1e1c39e489f816a044244dc36907411d163a2877c912b1744486488389a2293a414c68d09e11fce286848f09e11f263dd869a8f871eec34e407580ea1fca3dfc07516611eee03a8882857301d415c43cb80ea0f2a3dbc075113d060603a8180867f01d419f408180ea02023d3c075110600423cbc4c50e9a146c60a478780ea220c42347738ae2301a3aec7e50a3a1a723a2c0750e36220c34e470f97f61d3a378c4c109a21f12361c31f0ef9194e05080a7048d18ae18f87208b530cac37f440386fa10061f385be87ff0e2c5ae409d80ea220c42d404f813a013a1d7c369075d0ff628e89ae878f0cac38c43c586561c4a1dfc32b0e2d0d7e195871485b714241e8850a830b135426084d1178101fe2a08309105101f6239845480eb01fc03e862b05b61d7403a8185068a1dcc3e482cd05de03a42da85c917760d7c3dd4185830a01fc03e85bf078a0bf41df820705d602d41e3834b18d90f1e37887870ba61efc0d7811101d216a21dfc3bf078e15d21e2c185078e0efc3ff857480eb0b6c3ae862b0f0e01d43b983c506421d121e2c2db0eba0614103862b00ea1dcc1fe87b7094e0bac05a8915059a31ba03ac3fd0f0e0f143a285bd00e90f1615483fe80eb0efc0c283c500fe01f4103807505d613644d585d311290ffe0c28353065a1c3c26787bf035e224c37843fd89aa1c3c3c383fd06461dca1fec4d50e1e1e1c1fe832d0e890ff60c2807d040e0bac32989ab11350fce1c18b3a85b70b6c213862b0f0e0cac38784d50b7e158416282ef01d22eec3dd80f501f61bc41fe87a707e61efc23c893c87fb13544e58bc887e7231c36183f3081a16741a882a112121dc430084dd089619ac1cd836b09750b6e16d87b70f2e1b0c1f983fd07fe10d42d1841d083e0b7c58a852503d62c221ffc7b705b60ff43dd862b0f0e0dbc1bb87a710de0b640f5852308061f0c3cb83ff07e6100417780e908ae11c423486f10f7e231c04f4403830a100c4ce8bbc87fb1eec0c283ff07fa033416e86f10a560da41b787a708e201341d542db8f6e25a416d889785ba14aa16dc96901a61c3c06686f101aa02d416d862b0f0e0bbc07d80e906d206143cb86c307fe0fcc1fe836f0f4e01341d688970a861efc3e188c913af06c43f44969883618ac3c381850f2e1b0c1ff83f307fa10cc548843506d20cac1b783770f4e0b1443782ef123e07ac29180fb01f21bc42d285eb009a124c34083ad0972150c46388c90f851f264eb87c88c5718ac63446c7882628d2315c9690f7618ac3ae86c7136d25a62ed81850f2e1b0c3df888109c6232c2cf85b10b66172c3e1844f0b0603ec07c8a130a0e129c315875d10d608344b485430f4e22ac36183f30a4e14940f58bee9367194419b49a98be21982480c1bf138921d640e845e8e5702e406485f08d8f03a45dd462b98aa06120afc00d0c5607fa03ac185040e1b1c03e807505d626cc18e815f04f906160c2872a900f0e0c22641db83b6089a2fdc3750a4911261b4852c86bf11242d2435b8ff20bc20c2c3c5078e0efc43a8787030a1d741ad87bf06be304c2ea87c90bf61bc463885a111021eec62e85fb878a01f41e382f911220b940a58c5914a20c622d4c0f513510d7e43a878706b61efc16688070f76290c634435b90ea176c3c3422585f2209a0c2c1f5030a23e43a24185878e0f141df8c73124e061437880c5019216a45e0418584ca08943db88750f0e17543e481f50bb61efc0c28c610f76138c59a85ca84ab05640aa8508844b21d4639892703ea1e5c36180d304a90616082835b044a21d43c383c7078a0efc6398c130baa1f2449380b503ea176c3df822916e2250446d820d006200543e189690a960e4c1af835506ba0c640c2812d08e211f43dd87b7083617ea0c2c1f510ea0f1463987970d8601f40c28c6102961edc0a7825486bf02d41af835912d90d7e1e2807d18b50d6e11288750f0e0f1c1e283bf18e6304c49380b503ea08a414c835706be0d6c5b8894111b6083401887c312d2152c18c8c770de22404618812a98ef0b146384c73858a21d43c38c730f9216d440385c90f76138c2ed87be98e721d42ea878698d317543e4463d8aea16fa2d4c14f04ca21d43cb86c3156a129c26a85a90f6e26640f1863c988f133c4554b65829e052a550c155154121d6112834f00fe01f463b875d10ea1f241a585dd044a0abc1a7822907fa100446183530f8606445b287b70992146423c8475061a31fc1724b65855e0d4c0c883fd0802109c639851916ca1eec63484810f4e22ac15787970d860fcc2ce8599012210242c1857b131a172445d85b3188d31fe11282af0452) (ReplayFast.packedGroup 6 0x47422083691615234e4a989b68b53234c08e85dd0f2a226468685a882970c5c0a5831c91a7177408e88d31a1b037468d48d3823a1e5444c88d30e0606a43dc48d38f2a04744b8832b1132234c38b49e38e9e03744f14ca780e60d2a60cc44117f30da456e411d823a1c8c518c6bd118628c25e1cbf90b7d20de18086bd106d28c6468878e823b177408e8a3106561c7c1808837001e1a6a5ddc36f07352d1e5b68b4b0b8d28c62ee811d0dfe28c40ad871e9463047451886fe954f172c2e485b316d928c608e8bba93e7106c20f80fc92b303044f9411d98fa0472467c87b12cd1ee662083528297061c0a5411d8bba1e5408e87110f72138c38988cf0e060c04461871714621c2c51d89f4919f136c271871312e21c5c4ea88ce8f73047438885dd0f2a25643dc870293eb27d438047b98e121c343538d0d06021c2438686a7169e1c5c51887b90e152566384870d0d4e34343888b4f0e2e27545a3870a823b177408e89590d720c7c0ad875e92b304742ee815b0ebe0ca45f6411d823a17740ad88c31985047608e85dd19520ca42718ca70f2a136c4ac89b6823b177408e8ce50d71219629f8864823b177408e815b154d2dd639c8b518f76215a553cb4f19851ee63b885cb033a06c45a8857b0c1228e45ba411d8bba1e5408e82c5178623743dc8aa692eb21ac65c89750b951ee61fb8cb90f712a9e649879b154d2f0e194873f0d5e1d0c5538748823b2f0c4b889d50f76344c33e8967146214fc08e887297870ca44ea874112e21d345a3cbc310e5056e06c8d1a82830e045a340878962034c60c84330c3617bc20f81a702821434043815a9a3f198c3c74a79858a07d453c892699bf2c0c1764887840a221a612c52b06de0dd451785b10b8630924cdc2351576010a22ec38b08ba03a44cd4cab85120bb25ddc31f19561c824cdc2ef133622e25a7c57f0b952c362608bba8f2b2d3c3ca8b0d0f1a1c542ee832b0ec60c0466f4d1790f60042156c2ad034a0d4a586c795161a345c3914d1b86020b9a60cc0d3124610cc20f8c189a2f1e2438384b10f021e1468d84710f16138c20d89070a1222e4219801b034e065c68b4d1b8f121c1c25887831a362dd4281836f131610c41d085a3045a0bb268dc7890f06347c25887810f0a142428684e7081e0dbc47d8431017e346a68fc0d106e2214a68dc5a30ff20bb2586c7951a361bfc39684b106562c3438f872711f627f44c54d1b8f2a177463e84730d4e1c343848d0d954e1c4a632c19d18c932fe011802505e51e563ca8b4f88fe1772481c44911ad1e563ca8d1f11221d8c3c6831f065232fa3cac5dd090611cc3ca87270e5a1cbc1b7840d09c61e9628384a717611e562ee84831a3e1e542398d2912061e2a3cac48308e622446928d1b09c62d3c16288dd13aa1e543d28aa68f931f2438e4b0d8e5a0e4c238872f1a1a2c32655c7c9195534a644887549a4f31ac4934cdd8a1233742834d258d921e643da8aa70f9526a64d483869a471d7c1948bed18a934861e784309a3f16b42ee4d1d86ea241c296c3db0a59331e0a28cc692ff02444bf4d1b8ec227543d54ced811e33b2579c73d15e60baa68cc1710b7e0fbc0304d1785da0bbc07c87f8961b111c3cd8cb911020fdc1c385b10b662c3432e84af0cc93456102885a9a271eec34c4d118a56343e1b787409a1b138c39685c90b420bb465c85310b95342e49088b89a1310742784d07865233ee195871b0ffb1d4418f87c30efd04c6098804d19f504c606e813105d200ac3fe4d05990616ba681c4c1079534060148130980b30143b24cff86461de267eca1d0e9533ee06e883899f31c5c5af870a99ef1d1c65a8cb0910713044414cf586521d32679c41b130a241a664c14f199133c618f877a99b7316c3a64cc399861d92152c2a519b5235646a843e99df0f645d34ced8126142a675c661070933a626f8aac932f16cc4cb4ce79242208a657cb5f195d32160dc8c8499cb16d42e44ce386461df2670c8910e29337e4d7887b065a1d2a66ec0911301336e5cb823699b32d2c2d24cd78b6a0b1c2d24cd589ca114a044c08912fd16a62d4871e99a70e0c3854cd18046009c22943c5878a1d82667c32106521d4a024c029009133361948748954f0abc5534ccb86521d1a664c323186e1d4a656ccad0e720cb43814cc7898a05aa662c3231089258625889609987147442b4cc1832a06942f74cbf8e9632643bc4cbd863e1de4195871519770ca464c874a85b7142416d84a90cc932e627189c8945b0fdc5164cb78eea2fb665a87468f370d945f6879a961b138c4408bed120e141c2d885b3070e0f3c5864c978982325a65ac7bb0d51281e0a289389117222c503875298b3316442b498b86de262c47a4cb3833a1422315c62b0e3d209e41387d09437286c3a34cb186561c42657c7ab18ce1c2a656c32b06521c025a7c759188210345a7850692071e242718783081a07d428384a70b7e15844814cab86521c72654c31f0d71329e6498748994b131426b8c949947077c11b82a318121d42650c20310b5327e434885a993b07e43a54c9b89ae01640b84c998f7626ba64bc4d1192b146c1e54c938f761a82647cc8f0e9d324627b85ce991f027438c4c8d838a06ec0404c8b8a9e1622644cbfb0e31321e37885be81ff04bc09a80ff008e0202642c1bd0101)))) (q (q (ReplayFast.packedGroup 6 0x348639886cf0f3a1ef43008ac71a41329639888c30fba30fc3ce87bd06a606440d5819914e21c54367879d0f7a35042e385830c0a193419c830f194a04da6a0c59f15223332538c0cb0176041c3fc82f288e711cc2c3c5c70b9229c4144858705da168c55c44738b42167c4ba82ed152211cc2e54a05940a24aa4b4c48b12d1282e5a78c35141534de1fc8acb1a4216845e84c35835e2d66154835294172d3c5058b4f199617745ac84a9095e34dc2da81af06a60abc6a08c4d155619e461a4d418b6a350269bc1af06a61ae425882af1a6e34fa6a0c6ab0e4a30d269fc7c90dfd2d665018cb316b21abc58c82af0d552d665018b591a6f313458c885496b306bc674850d055e1c941508b589a4b29ac38e4d2195f62b2a136c26d0a4d347e138859f1a423332682c64b0bd20b3c2d24cf9808a2b0a666c5b50b6216cc19c86510cd9332e3c28763169e06bc674875b0eae1acc612cc3d14bb0d4c1598a5c908721a44214b4f80fa1bdc50f8c25169d32e64218cb19186147437c4caf826e324e0c8835287ff1b8446183ff0df1320e649872296ef15cc5274795858e0b7a3c2c5dd0f2a1e3403e8b770f121ba464181f50e4632bc3b585b503d607f435d87810f0a171c2bd8a39136e03b42f84caf8f1a320c2588c930e0d320e03e86e9019a10e46418ca986de1e0a5bbc79500fa1ba45bb87889927014442349c386ee270a61ac5c7186a1722641c433122a167c3c585c9145e11bc26d8d1e97cb12bc5f24c7f88162ada638c03104851e563ca8cb10f2a31546388795196931c63ca8cca9847107420f813c979f15c412e827a8f2b17745e783290e960cac18f87950d712f9e2628c2297cb0dd421c4bcf97ca06bc3f48c4b17ce2f3a625c023136d2f9e0668a98979f26dc07880cd14b20fe40d78b5517ce2f3a40dc4db103530f6257840b0a1929765aa8353168e139c52e4c3589ce2db2604ca5910012f965f285dc97cf12bc5a34be580fa0c7c35c832b0dbe0ca44a94bcf819a29640d78c2f1966167c4d04b77819a21ba58dc5e30bee01124d0cd370b8d25d62cf85b11571254e63886e2925f0d9c1b1879911da1baa296c3d70a59232e2d984df0b91219e60482e488ff219c3a8415b8f861d4203ec07d0f2611fc3b485dd0602056c38d869d10f60cb43a848a185fa3002433c8b30d39217601e87f888ff01f43c9832b0e361e4c19487fc88b708041118242876301444d7407f989a26ba03ec07d023a01fc184c76305fa2f92098c3230e2901fe4a9807d826201f408e845b0f16177423f830900fe34141d88c3c88e70a245a5445b80fa047423385dd0612116a15fc57104ba238c13d82bf00bd04c603e811d08e6177423f830900fe341422d83b1026230123d2c2fd026111ce03e811d0bba11fc184807f1a0a116c1d884728cfb11fc44c447388fe0b5c195889919f20f121d8c30908fe01342a2892f07620dec239445b9a0a219c58d845b031a13ec1e084c1160915065f3843287bf0bf41038c4a80fb01f408e85dd0f1222343af8cb10f1222343af8ca900a21aa203ec07d0bba0474184885d0eaa0f7c03e88a088e70a3403980a7179e194a1efc07d0bba11cc241878b18fe30f2081c56b081a274203ec5dd023a040c626867d11261a7c41184db09c601f435041038bba04741848103035212c419583df16ee1d943d2886712121d621efc47318ce1d82081c11d0bba0c242a08b7702061d9438183df0f4b232c3b043df861215fc4338759081a165c2b587390f4a28fc35c4103823a17741848b7712ea0f7c0818ca887bf0e4418487130e2e26dc65780e9009a15144978133076202941ef828c820704742ee830916ee0e444d0804d0a8a24bc1d883df02060a324d0c329071a21ac10689a1199a1eec34c84e31972172c1c185771a49268602886a092eb04742ee83090b5e320c4d047a5861216bc641845b00561e9a2a0c473090615043b084e30eb210341b787a48a8332a424184731926138c1948c35195e1c5c2a08974986b30d42418ccd0f76138c61a886b1972172c10685770a6234965b48966999b1d044ce84e31972172c1c1857716d21d32649c4730e26324c6664cdd870a14cc11048a18d761e043c2811d0452041443589b71a4a138c4b08cb9110203ec2e588a10a6216c4144878319ba28e431a89511a7707341104d25936e03a443586bb0f021e14082878b1a7634fc6a084b101a625644378853003a34926a0c2c50d761e043c28d331a4a107c4ac85a50b6a16c419b8651147134fe0e6821d12a234f63c788730f0534ee3c589b701d221ac16286bb0f021e140828cfd0f0607e4699886f0182349410e88730f1d34e617e886911261a7a659c4e7196534de1a9850d050a2d6269ac1b106a6024c2864d3381aa2c52698c8690d5134be426885d0ea934b619687189a571a7c19688549a5332d43884aef81822bba692c5f10bd6178c30a80fd00d2018c5748bd10b6228e268dc2dd15310fe61fd83f90b95344e1b1852a9143138c43585cb1a2614c44504d1389c621ac2e589750a621e3a67ec1f912a118f61e083c9098a18f2081c1bd0205338617e87fe96170cb438a4953997a1e3208ec5dd023a1e3465e8763060233f4180832d19c11e5664c87148b5321f44d7411d823a17742d487951a1a1d523cac5a90e4625cc2d487230f2a) (q (ReplayFast.packedGroup 6 0x16cc55248a780121b7c03f84cf0d4613f4417c2a906a616fc2b085990b060ee60ab827392fe16720d2c00900fe13f4213834f055e069446185fb197e0fe41a9819102ae25fc044859d046e15840ef82730772311c22ecc370e050ee663a871704ef16fc26684bf0a362f02139c8a700d50696157800900fe13f42fd8cbf06a6055c4bf859d0ac216fc26784cd097e2f040a582610d3d055e0ba83490b420bba033c0d90b7e05c4175816b04ee050c6538d188013019c0048323065a30a4373872119c21cea004c07f09fa0abc2fd8cbf07f20ab41a9815502ae06546608613001105ee46187e2828f05ec0bc88b905dd019e195814700ce0d4c0d2827280cf0cb415082af08ba019c1dc80b5017e0344417875709d622e42e582ed0b22149c4fbc1cd02bd13ae6aa84ea905f20bc175856906ea2b6a1dcc32d055e11741a882a1029e0ee425a8151105e1c7c3ab84eb1172172c0bf82ed0aee15fc2c880fb041a1d9449289f707890ee615782a11aaa20bc3ab84eb077128d63b289f7977a1d62417cd5b0e4a13ac2e5857f146913ae1fc84eb02fa0bbc17985a1059e171c51784378af63412139c147065a01fc27e835302aa055c0ca882f122a09cc2c1843684e724541fc8d5513ee356c65f875704e527de6aa83f90d561c94139c6010c122a9c3468272905f065403f84fd122a10dc2c189f6886f0fe42e585c70b32166c2cf85b10b660f4c21b84ef06c620ba4fbc229199624540ca83f900fe13f4304868d153a0ee649585c880130fe4304868d0c0224546aa827311722a9c177800901f909ce27783b9083a16cc21b837715f616920a3c32d029e01fc37286e3028e0a842c189f70dc2081c15f8a93146d051e372832d0dc601fc0a3829905660abc3708a5d040e05cc5e78a930b7e15842b983cb124a1bb413986f509da03ec45d427389e611a4080887308ae1be41c08b5a828f1b9419686e3029e01fc2e0834f06a606540d289f70dc2297410382b7057e2a4c2df857304e60f2c18e8317028e0d2a4fbcd21069e08a418689f68bf708542c18cde88bb0aa415082b300fe35646ad8757197e11742e58aa70b2217ea22eccbf0eae13f46ae845d0b66164c2e3445d89b613f41fc8cbf0c121a346a387650eae3574274876113a611b422e8bbb0eb135761fc86090d1a2d1c27784b506ea241a6adc2fd169d35661fc82af05420acc03f84fd0d5618243468a351a8f15fc6a38a2e94bb01fc35186eb0dca1b843718207179e2a4c2df85610ae60f2c24685fb168d17ce3ab86b30ec217ec4c6417787f215fc517859b0b3229742e585b10b660f4c04881770be533262bf8b3890d321a434f4c458e9a147442a4c11883630421fac0d5188906de1fa81b6925b150c4964c29869e33225a3c3f9168d309e2bd8c28919332fc46442db95360b6a0dbc021036d2d461148b50971b08a461340f381e62e324bfc3f512fd0afe1e182be925b11c44964a2d804e28b2540c1c51501355e06c885687d30fa41be484390860b9a6aac5690bf5354e12e814a9aa3097c42b4ccb8042009435582af04692a4e2668cca8b0f35142e48a930b0d353e20e84ee9a9b2bec1774d4b8fd201fc27e81a1018e35245aa80f501e218143438a9d0b922a9c25a892a9a9306840638110828311b40a04d478b962d6c2d085b305de112c27747e983561fa23ffc2fd11221ffc3804d458b6216cc502c59f1409350e5058752811300840444d41926a0baa690c5d700fd347e1b78d15850214920a0cb5b02820bba682c6650c5e08824bac19912e919de33b8220999712fc1e54ac983322b2265cc1cf044132ce1b18524994b008408682d5036d282e5058738992700fc11a41b7807200fc0db4c2598b61c5a5f0c10501c52f7e023813496730aa459c4b5183be23e44d04a5d86ca14ca50ec3850a6526561e4899483ab1a6c0ea831685d30ba44d0c9a11413081c5ef49a196a21c72098cd150e9d01fe2e0834f0bba17041a784270f0a0ffc3b1813100fe1cc24bac1ab0c0104c61a785c102621772215c30d143904c64ba81f107fe17041a784270f0a1d8c4ba81df05d610ac1ff874b0b820d3c213897503be01f411486b9026226bc61f8075192601aa215c3ff0e9608a461f8c9907fe17041a7807d0dee29241a943ff8b820d3c213878500fa25d41ff86e50d661d5c3ad81af08551ca639c88b310ad10ae1a9826b0e52031c05d80cb134212bc2158ccd1a0a2acc19c49a19342347c2864729835e33a439484af14b91ca649589a087ff0d3c2e085dd17c2282417f83ff194a1ae42da87290e4a1aac6124ca594120ffc17f8be1035e25d40ef82eb016a32945ac8d3e994b1ca439286ab096224ac612c5c909be06bc6124be187fe2f844ba4c67803a10e21ffc34f0b8201f450482ff0dc225d40ef83ff0dbe32e4175407582d2131403a87bf04b609f21ffca0905fe25d40ef82eb016a12c41a785c100fa23d463386ed0dea11bc1ff4be1835e077c17580b5022e08bc5014a09941225d62e0834f084e25d25a8c2050d352d3e3ff8be094172d4438149a18b92137c1388cb3134125d65a78ccb141617744ba8ca5065a348233bc6770c65348617f87ff0e9532960d08a71987e0d4a4bac5dd1416332c03f8a0b169e1e1403e8ca50f7a1e7439882a306a606ac0cc8a711a42160c2e389750b95) (ReplayFast.packedGroup 6 0x11ec3fd811d06be14dc1e280510ec10d7e3b1835f063e0ec2028c6a100a21b0a1d8c3b10ef916b6690811d0f96175c29b85ac8d330e3408e810510361a645bf8381071620845ad8732904304742eb881b071a1a640828b7f071627bc41041d783ae259a34cc81b023a209c2eb8699105627bc08e482b8ec629b42b0832b102e1c52413c11d0bae209c34cc6990e61209e1c6881b08f6228c08e85d7149227bc538482191861f7240dc11d1042175c4f785ac8f9330e44d7462b8b820d3c2ee438d869e17041c685dd071a01a43e8862b08c2132421d8401177d1eae38c8207102118ae1c687b10fb22d7c3f1455f99422042275c443137e0df21c6c11d020a1f242af88270f9213ac08e85d7071a1df418f876114861d8a1c6c38d10361eac28e882b0c5626ba415c5c10ec20cac38984d50b7e0a5c4ce8b688f571d645a987aa9037206c5a98c0490371d843eb83290afe0cac3a4871318de13542df85710b96206c1e5482789d61f2417f8b19189a246469547c98f92189e1a785c10c4d1f2627582ff163231341738d210e8e305c196871089d71f2408e84eb020a34842af872c9043348439647c9823a13ac2eb81050f92157e2328bf70abd1f260348a1089d713ac08e46ef863e1d8a335c2cd123d16b669087cc89d713ac2eb85ad0cd61cbc31587308cd70abc01f89410cd519e64c68aa68cd71d84315876289d7175c27585ad8e4e27bc3d644eb8cd6175c33c87310faa00fc07a81150322292426a80df123205c42d684ea8cf319e434cc5370e5d19e601f82af15822ca2313cd210c4d19ae69087cb0f52175c3e6862b835e138c3b846278ebe175c3c2462388be187e40e84a48893110c0ef84488be70fa422144b981ea12e22c3c0510021157e4ff8b7e8a6f2e5444044eb87d210f225ccb81123d11de07a814112ee0bca13bc7bb182d047613b811d0ece1b0c13b811d0ece0ca41958c8e88bb079c4004037806e217213bc27708b911ce694874688bb04740d2cc770dc9047603481a508ba1bec17e87d1069e04742e0834f00fa0374415445d86020bfc3708cb10d950b8e3df85be834b0b8c0d28069104d0b8e0d282778b820d3c2eb807c834b01a437986fb034a208437041a5855e06942eb86f711461b7c0eac1a906a5069623b846508f61bdc37a86ed09c61dc40d481a4823b170423c811c834b246436f4027804e009429b4069801201a4066832b03a901a60d2806900121d5c3ad86b30ea616d403f84fd14ea17243f4832303aa09dc0cc89750c122dec3468a9f0836353a13bc00900d2069403f87530b6a171c2bd87e90b9229d4517876506a61644492875909b629442f941a580d200240d2807f03aa0fe406680bb01961c0c2678b750d661d5c3f482a911560d4c0cc8b390b0617bc2f481dd83d2149a034ccbf001209dc03481a503aa0ee406587e903ba0a8415482e287731db42da8aae85c702d41fc82eb0196077c103873b0b6a25ec2168a9f125107761a9810712f60fe43b681dc80d3069413b800900fe01a408284270dfe133c09b81d5032202d41a982eb0552268213bc1a503aa02d417581df1a2632fc0d281d50012032c3f483f9061e01a416b827716aa0d4c15483390c9a18140a384eb01e205fa13bc3f9020e07761778afb0b4229cc4ba41d58012293454c80090fd20fe403f84fd0b0d06d62af81dd0a41069600481a1018e2aac54c83f91a9505ee10382ea82832c0c48f4069801204141a78229055e01a42d3830d00fe13f4665861f06a61fa40d0819905ce02d454c847280d334840bd406792c60042004c07f09fa002403383f90282019403482a114ea2d542c181b50eda171c2cc862314aa25fa0a0c07f00ce117427e81a507720b144db814105c621ac10683f9197e0c7c3b6877b03aa0acc4a9817d01f6172c3bb85770b222ef45c741d580fe019c27e8009034a32fc0ea84cf04ed05062bf8a3f16b6172c22584db02821dda1dcc067034a01fc27e800903aa1174171889307f232fc26787530eae0b342f3897b14ea2a141dc895285c700240d2806703aa1174171871d0c560364535445d80ce1b9c16681a500fe13f400481d50d46133c2f3897b14ea2a1437783b9856609de13b835285c70994190888b0dce1c8406c82fd16420b8a0eac34f0dbe1bfc0bbc86908b9019e0bb807f099e229c2e08009034a13f41a78cbf07f207541dc82b30542019c16289b710d608343e484b90f7619e44a9817d01f6172c35085770afe1644292896706de2ef434c44b9841a26dc25c817d01f6172c3a485770afe16443a68bbd18ad12e639f89b7058a0fe465f895280cf282c4498066877301fc27e800902ee0fe41a98157077201942c181b50b8e16642cd86230c4e16c42d983d30cd619b425c8270877301fc27e8009197e133c13bc8ab0771075665f882e80cf133c0e0871f01b2019c0ea82ea82ef01fc00481a50dfe229c52e8d5b0e0621ac4db82c509fa05dc15982a1041a1bfc38486a70e1a254c0be80fb0b961c4c2bb857f0b221c5c2928bbd06de1c2a0bbc07f00121c2438684fd06a6055c52a8a3709fa05dc38b86a70772158413b4a5d86521c0c434c2fd10d11bbe37586ef0d46254e03686090c0a18cc34686151a8e27cc1108007039a03f468e8cd8914f002436f88a712a528de0328583036a171c2cc862312ff))) (q (q (ReplayFast.packedGroup 6 0x19c3e1806700d21d441278c350fc1093e03380690ea2076c2d3814f0f8e0d3c08284fd1042158415483530fd206641278737061a0b942ce859903be328c5738ca4849f093c5ee82ea849f053c41085610f461b6c05a816083b701a403387e71806175c03480670fc206bc4f6873680cf019c0ed85d3149201a412783230e121a9c386871513da0e8a127c7790e0a092e063824b06a5076e033829503b606bc2e9856e83b7019c14a814f00d227b41a987e915560a842e98339063e1d6c3ab8763049e0b3455f82ef05da032c30081db12510ce61a982a10fd2222c13283388adf1bbc3bc429580ce174c14a8199035606bc1a887790f3a1ef43678321059a1d2c63782ef05da041c07685b7094e13142198439079610742a68d5506ee20c410d8800852b0a5403385d30b5a15bc54d835315561fa403489ed0b4e0d3c082835f016a2a64127824b96b2092a2d6c0670ba62d644f6814f0ef21e743de86cf059a0bb41a987e905062b541d2456f96b227b4034874b0d5e1cfc3a1873b07470b3455f82ed06a61fa4141824f0c022dec0edc1cd14ce10b42dc8a9e80cf019c0ed85d31491076e033830f03b60a442e983530746031c195824b0ec50e8e1a982a10fd20ce4148c32d06521c0a0edc353020a0d3c14a85a7061e019c2e9863d06be02d45ac829903b6092e15982a113da01a42b7824b022203c407a85ac83b704141a782950b4e0c3c03385d30c7a0d7c05a89ed084e1c543988207179e352408b80e901ea00c43ea866f079613dc4bb829108be122c1c583a303b6090a337c573120a16fa31ecb5913da01a4357874b0e021d0c06389d706a60a846a48c0b01e216b22c3c0e306bd019e2c38199035606bc1a880670ba632ec3b140678ba632643a58067016a1a62033c74b0c7a16dc25384d708660f2c2d182ed00ce146c10f87dc8b6f1b3c3ce88ab02c1019e36886cf0f7a1e7425384d708660f2c20e854d00ce20c4175856d131d161e2db83530fd20aa4150814f061e174c19ccaab084e04141258339019a26dc499886b10de24bc07880ed039a005c404433984962aac3ab87630672192c326860501e203ac177858711fd16de2e982d7029e0c3c14a85a7069e04142db82650f760ce4326835f016a1a2c64c86890fd20d4c47f82a101e218122dbc5d305ae053c187835305520a84159874b0d5e1cfc3a183390c96193430280f105de23fc1688587859e2b8216ac1cd14cd093e61e82cd05da0a0c55f806d0c6617bc300891f14b2161c418824f0aaa0b521d2cabf00da18cc2f78601059a0bbc07682ed16f6088416a85b70af2169420e8a2a85ab197c176891f16f608844138a1c82c31674492852505aa0582136c45f0d9905be135826c82c319bc1bb841505da2bec338409982de02640b5406782c2019a1a2c2d102bd0ade409808085230d0418b82910b9d0a562e882950e6a174c4f787de852b17446188767052a1c64196874f084e04144524295829e174c3ef81af052a1f645ac8c8f0cd61df214ac767029e1ed41a7810511ee1d3c647820718de0a542e6882f0b7a15c43e284a5103a061c1d28bfd068a0a4c15b482f8ece081c417429598de1d9c103896917f61f142df84f70c463244252838b103a15641d28bfd052a0ade15b824292d31d9c1038571105f16fc417876691ef174c4bf47b598621ec421381050ece1ed43be832106461d3c38c82070ba60bac4b480b511ee1f624b4c6d905d6004403a85bf0f7e13dc28e89688f6b1ec44c38719166e1ed24c3c14f0ba6323c4bfcc350fbd25de27b845892a7219c3a8490d86ee2002413c827022d16de2db85b91409229e0078bb890bb1d2c62987ac8c4713dc311482f905e0baa415c59915161604415482f80ea216a415c5e9100213842f74827807600d41c64821921a16fa40dc5b70b491fee06384b112291ed62e987de8d43166c4c3850a8d330bac33ac1df11f10d7e175835f05cd18fe3fc82308c5707ec2934627883a10ca072c4f701c916b6036863f0c0a1a1c2f785f9022e29642c384f104a21dc400180448b0f18143438a59022e2a64278850b0ee2205400c84350b3e2f2a125c24b0f7915be36781af155513d6045893288df072c42a43f9828a05bc0b580570301022628f83ca80ff0d3c03486f307f21c4403f872d111a348a03fc06907f21c441a7807f0e8e02243af8cb518a90226034807f0e8e0fe438886f301b22a1a03fc3f900fe13f404443f980d21bcc1fc872d06560cb46ad875e87f3053c03486c90f6a01fc27e832d055a1d1c1578353064606543ba85fb0c1219d4237856107f2167420a83cf0a4911be2df84bf136a052a1fcc7990d9215842b985710b32167454a8409091a2db2003c00704410ec61ba856f0a4902261fc81f1054608c41a98237042a055c044407f8b820d3c03e807f0de5047602883b10b820d3c08e84c90bb90e3617682ef043e0874494411d80a218ac028811d18621d9a08ec3b1071a01442df8475023a04142e0834f11461c6419683230e9e1df42b8857313e21f1442d830d09ea081412c88b3069601cc15b886c878b03845a043b180a201a43e8435f840e0c32028c38d00a20474082869908de0d7c5bf838b07021fec1d8831f06561df45fb8b5b0b0e1c5a1d8cb5b0ec90d7e34c8051071a11bc3fd862680a30e342d685d70d32) (ReplayFast.packedGroup 6 0x19414586350b062db443084af04d518d62cb859909fe09ae1358922851725ac22e406580ca0a2a22ecb6d0b95109652c819b09ce30f408b80eb0b9222e42d882df16261172170c1570ee10a2e1558860812f014c3b280970ef60b8437c80db05150b860298765012e1dec1638427016a0c7c3c782df0baa259c3f2896300a61d9453a85b503960b1c11485e712f63394521822101da137c31a8424812f025c15bc74d016a014c3b2829583f221ba04bc96704b2014c62d80e1016a1d9436a88b30f7e0d541ab833f10de077c624886b04f21ccc106809711390a2e193871683df0cfc15b41d788ce10fa029c1ef00a61e3c17081d70982134426a83cb0e2e0cb46a9874c83af0a2c38b805303ae261a145c1ef0b7e0b8414587dd00a61e3c33d81a9065a1d342ee85730ae20f2c40780b501ba1be44b38111181622cc07487d70b9a0a544bb480f86be10fc46b847d06f90b86029878f0f9e0b843a6832d0e2e014c3c780670df2224c63c898685c307bc1328cdb00a61e3c14587cf05ae019c37c898d0e660abc3ee81d50e2d0a2e029878f12de1c5c196874d05161f3c03485d30fc90a2e407896f03de19ec029878f0df20d7c03387cf119e132417085bf12ce174c2b98921116609640c3834b00e60a2c436496f80a6133c4c389910b7d203e4bf8af68cf7014c3c785a7023a17443f241ef80a61e3c3bd832300a61e3c3bd8717130e25fc190874c80a728044d4835505f21be42ed87dd05ee1ccc3e085d50fca17ec029856103de16fc253896f0b8a0f2c1e684d709a21c5c3e780c7144e275c2b1824c83df1be42ea87e50bf61f043cf86d30ef62afc2da897b0bce33942e380ed0422137c2a7858f1422143425383db171a20042f08427006619ec25d405393520bdc39982f90df2176c3ee85d50fca17ec3e0879f0da6014c0f7877b157e16d467285c709be15ec5088a130a1907be0f78a1d0e9907be4d482f70e660be437c85db0fba17543f285fb0f3e1b4c15381ef0b3a104c69b40538baa1f944d482f70e66014c2da877b143a27fa029c4a713520bdc39982f90df2176c3ee85d50fca17ec16b8355069e1f043cf86d313f61d3402981a3096612ac51b880f0ef528de55f8ce509fe09a2029c74d13520bdc39982f90df2176c3ee85d50fca17ec1ae87c10da61c5c50e877b171a0b3455f897b0bce339436185c701da084426f80530af62a245154a1d93520d5440749fb854e07bc2ce85990826102c282857b13f62f443248665176e0cd2500ca01140b17543f24a018a9a26a417c86f90bb61f7417b87330f821e7c3698a0109be139c2fd8a13140a1dec508850d094e16fc2b0857104d21d340f8852c9423179c108897b01da16d416681a3035a27ec51582a703dd28162ed87dd1402139c2a6879f09be1b4c4d482f70e660be437c85fb14260d543e083170aba09742df874d094e0a9c430859b0ada309a500c9a906aa33943bd831704c2259a4e0c9c10d8527fe405874c82732b8c2f785e9027228024eec19f183d275e07881930221203e36a880e936b065c284491d896224724d4c1d705c9263e62d8cf0931b1d9417e8bea930f261c63a86f8930f1e3c03388110f9d25fe102896692d30f2c28f896692c7312439949218b7e0c744b182590ae91efe3c785bf12d21ebc23e878f12422d043df8cf4924324843c749698ac210344e8874d0ae62414490c0db077d23de2ec85d711ed24161c98bf291ff036c0b848f78ba201f2452c44f089a03bc4d44203840620421a2c5270a4a00741a2838c8b5716ac348488b835a00e42868093046d109621285a4905f01342a18244904f03344cc81fd03d634541ba89591811208605a89270d35207e525851f10ad20263ad873c811310ec1bd80888f8f08b469d44658b8211943c585370dd11f0e01e87b5856208d23d5c5b50b8d11ae0f6823088cb1194235870c8f0f0314605475b8ae22dda178c0f503ea249c05c80c905e208442938cef0a550d6e1668abf06b51d0e3c387068e33062418c470d8f0a1e4a377cc4d108d1b46158829f106119ce32c86728d87037c0b8429385260d5411f468b823a1f4c03386fc8d13164446d466f87820f242ba463d883622ec22680f91351188e227844d01f628b22d6c0b7022d161e08e89dd0e9d15be23e843e8abf00ac68043c783e21c8a1d1c17d136d0db601a836d07410ce62048411168d0b564e58442849f0f5c29241db97b6204204ec5d103b6093c3b386c3013a0f1a14ac2d508bd093e0ed834f020a093c05a835e849f174c3ef81af049e2c443ec424f83b6019c3e88105052a1df4191824e852b1b644688295074620742508338874b15cc63643a390b61efc28f8c86849f093c39a433992ee188c16ac463071d0a5640f831c849f1eac3e8424b92421dc20edc5d103b634b43a741db8ba2019c39a87d10e9e0ca42af876682c307f45d1406780ce01a40b08d070ed105860ed85a700ce0d3c2ee816113da093a0b0c06900ce092c3bf82cd09fa0c8c1778abf0fd220842b087a30db60d440838160849f01a4033824b0efe0b3427e83210ea20c8c38d82ed157e1fa463788210ae2301c24687a30f8e1b6c1a982a10c020b541d2424b80ce01a4187824f0e360a5403480670fc20684125429580ce01a4127871b065a1d442eb8427069e04142c3424f80d2)) (q (ReplayFast.packedGroup 6 0x1ab43c78243057a175435886dd04de01923c7c6bf0d8a150c029877b9a660e323a6c2b90d9a039c23186c1001e1b2c177810710de042c07689af035a1d323b2c6b1081a09bc2ce474d90d6073435f86c5003e2c541c685f10cc20e2447047338d7e1b140f989da8e2f003c2138c1707f30bdc17342b9801e26bc36585370d3a03d415c83f902290ae600789af0d9603d42d380e7088e12242438717089e137427287f50a6e1a74213891f05e60b3c168873310ee271c46082b88e670e4c144821f070e197432f865707261afc3628a6310ee14942cb83cf06f11c5e2d1891e87f306bc15c423d8a4e007429240e781ce2fdc36640e7847a003c07386cb135e1afc362801f01ea0fe40d787ef022204542868015011a0bcc6a683530506180237cc0c916290fe61fc86bc8da7284c2afc1ad0a190fe600780e70d9626bc2ea85370db90cc63258330847b003c4d780e70d962fdc366823d016a129c21f86a900ce269c35e84e305b3175434e406187de1a4c2b88060847b03d408885010fd9047e078819b0221039e00789af005200ac16c86a907f21ad408f812d026602d40738a590aba0c0c11e88468abb003c410411f801e0b6435489af005e00a40158191023e142428684db080a115c366890706d20eac1b786c0823f047c2af83f90d6a003c16c86a9135e169c25884a90d3e06fc423830b047a10bc44b445d86521ac211ec00f05b21aa41fc86b500de00bc014886f0652077c42a83ff0d82218c11e88eb06fe0a341d543ff8d7e1b1400f836f124a2bbc0b08a62823f064400782d907f21ad40168029016a039c08f886f037e077c4238821047e0a641a943f9801e0b6435489af005200ac1fc82f90266157c0c881bf016a1a7c258802f005624544c1850887f30b5c00782d90d5226bc01780290056211c1fc812d016a355c34f88230962136c48a84570d990fe603b806f0322071c00782d71aae157c17e83ed8d5a27b442342d980ee01bc014802b05b203742af812d05f222140e342d9801e00a401586b505b201f41f6869f01b606fc09643ed805200ac1df80b50abe0d7409643bf805a00a4007886f065e077c42a892710a21ab216cc6b5001e226434f832b0573175435e4097801e01a4354408780f2003c40b8317183a1574634869280a7021c3ee80530bb61e3a029c2b911261d3402980970ec90ae61fc877a812f316c1df4087812e129c02987650f821e7c36a86d307fe0b6426b84d107da0fac38b87cf065e0c9c069874d124617540ef87e514b209fc15e82b90e6605cc2fd808685b30ffc16c86f9012e129c02987650daa11740a7832f064e1d343bd87d7079613043e780d31246077c40c8303057a16f413d825703b2323411f89c5008e0cfa40cc05312c51f5e12e87af8792052a22ec0970e2e13144b443ff80a631843b242d9812e129c02987650f821e7c36987af0f9e266416c83ff0e2e131426b83cb0a9a209a1ffc09708ba129c1ff87af0f9e24ac2ea87e50da624742098a59034612cc3cf811115d210da3d7c09708ba17543f283ff094e135438b81a31212044428488190f5e03a426d87d70f0b118c22c445d80a61d9422e878e8c6b104c27ac2b10b390ffe0298765018a03341ff445d80ce0cac1ffc7cf09aa1c5a1fcc053063e1d9204bc09707fe1f3a04bcd5500a61d9443688cf0c6a07ac0fe8a590f821e7c36980970a4a2bbc583409788ba1c5c21380530eca13f42e0878503be07e43a68c490e660af447580970f821e7c36a86d306de148c3d785bf0ae20f2c1fc877b19ae13d420d86f9121a1f5a27ac5b514ea29fc546867b10c206b427a490d837e0c0c0268471026918d652c852b06ea18d2467ca4100a60b743b2489380a6313a436c7e50baa014c3b2845d0e2e1e3c18f832918b91176029876507fe1f3c195878f08ba281233dc5ef0cf620c222ec0530eca034c2588d5514b224ac3cf86d308ba065c0d3843688bb1e7c369850d0a12104c273843796da171a1ffc09700a61d9445585270b7e07e459d874c856f272c46b4097812e1f940298765056e1c5c19583fe856f025c3f282b700a61d944c783ff8baa1e3a04bc0970f9e014c05a876514b20adc3e0879f07fe30f422e850d09621c5c31a8c4903d6316c3bd85b514ea179c21b85c68f7f045c140859d0b2e022c5b6463580a61d943e0879f0da6296c295866706ee2d1222ec0970f9e18d41ff8c3d08ba02d452c879f0da6104c27f8b6d1256171a33dc16114b50ffe04b87cf00a61d9422e85010cf626640d1895909fa0ffc15b82650f3e1b4c3df830f101f0cdc0b0864a8f7f19ec0d68105012e1f3c05a845d0a0210e428181910c6a13f41ff8a59056e09943e0879f0da61dec0358a750c8221842cd83d9184d19ee04b87cf00a61d9405a845d0a0210e44ac85030c6a13f41ff8a59056e1f043cf86d30cf61c5c62d877b12ce29d40e58981011e21842cd854f07b2243233dc0970f9e02d4029876508ba140421985a3087224ac31a8a59056e069c33d8c4905bd19ee27e83ff04ca1f043cf86d30b8e160c5b6864107b2218222ec635012e1f3c05a8a59056e1e7c369896b0cf611743df81a70e2d1efe62d8ce50ef519ee04b87cf0c6a02d452c879f0da6142c209828a8c6b025c3e782b714fe139c3bd8c25084b12c44da426b844221aa032ca59084a) (ReplayFast.packedGroup 6 0x1b3407a866b12aa04141a7807900ee003c2e9834b010e265418b869f04c6068444f835e80cb01bc03c807700c2212400f846117ed00be01786bc80c3109c007802f108e025c007801f0ba61a72017c5db003d00b62f48330803f003c03086a9135e007c03280e7005a1ad44b086cd08e223f4360402d801e26bc03086a9003e12c403280e7005a02d448a86cd08e223ec360402d805a3084032402d8d8a00b400780610d5226bc00f84b10b4e211c032882309b600bc219801b01ce0cac35a80b500ee053c03781c7005200ac09582fd0d5a255c36684dd017e12141c981050d7e0bac0ef829514c6149a017c02f0056106c136402d801e018435489af003e12c4017802b005a211c4838ce70d9900b600780610d5226bc00f806510a602d40698c210d69007e007869f00ca039c0f3801f016a04946ab855d001e211c4d7806510de077c094819d03620b1403086a914b2039c01686bf0d8a34cc1ff86c108e220bc36688c900a504a6016802906a627b414c823f0d59007e0f3800f108e1a7c03280e702c604a400f86b105ce0ca435a401f81ce01940b181290322003c423802d0052082c1ef86b510d60d4c1418299047e077c00780610d5226bc61e806501ce1afc00f886f14b6254463586c10a1a1424238841316e61b32105c1630322003c1f641638b4e0194014802b0256082c0b182eb0615058e0328029005604ac007884705fa1ad422e8065005200ac09582fd0d6a082c03c807700de058c0b8805d0476255466386930ae216fa0b1c07900ee01bc26284d70d2608ec4aa88e302c6303211dc00f063e211a105c065005200ac095800f108e018435481df04160bf411d86b510de0ca442a89510d82019407384710d9a003c03086a900de00bc0148c6b120e0da41d6828d083223ba105c00f108e1ab410481df18de30ec36a851b0d26131452985be83cf003c34f80610d520194073820b03ce1b3423886c105160c0c4ea86ac8517019407384710d82082c0df800f135e00b4014802b025602d443781df052e08fc14582990ec90a5e032855d041706fc014800f00561ad46ab82f90255079e032800f0d3e06fc014802b05ae079c0ef886f016a04ac181820a83cf079c13282c500c2039c2d38447090a0e4c007834f0d52019408289af1a660a2c356892703ea030414a864b066e290c16c42958d7e007c2fc85e9042208c4119808b00850a2e016802910a1079e35881e704df02d414a41e78d620184007869f00ca06fc1a786a9020a26bc01486bf0d8a007c015812b06061ab419281ed10de035406085671a3a31ac0f388bb0a120a9407d89810ff20a6c11841e78d7e1b1427184dd0bda181c53c406184de079c35a80e700ca119c366847d0d82003c4d780610d3e0efc2068baa80c301e403b806f01b606fc2ea84d511fe1b745218955102e331c030426f80ca003c42381e70d6a039c23386cd08fa1b0413786ad16461b5428d832b030a2ad2137c065001e211c0f386b501ce11f436089af005a00a413785bf0ac210342ce89d1053221542b885730d260df446b80b5024a24c4437426f801e1354125c32b0d3d079e032807700de00a401580dd03ce092c17e812b1122071a125c06501ba039c23386cd08fa1b043568b230daa0bac0ef852b06d2325c22141e7844a0196073800f135e01e403b806f005e00ac36582b90d9a019434e828b1092118c22f86c109b6003c2ea8c7b108d019603285a10b920ae414b406585721b3400786cb01ce26bc2d3806504961aa4245839304de1ad40668933022221bc07680170516079c31f84db0d7e1b14015850d011a22a41c680528c7f0e4c49980cd10de044407681e701e2296435f86c5003e12bc27f87be83cf005c03386bf003e14246728b97096218fc35881ed03ce2c6a31fc6bf003e0994407428b80ce0a2c35e426f801e1b2c12586a900ce1af415c86cd04de21141458ce509b6255a14bc4db114d0a2e00782d884df003c4d786cb04961aa403386bd0b4e039c245806505721b3435f801f0c7e09bc25384af095216fc2ea86dd052e19d42858413051603c41774675805a1afc00f84ff0b2e1674456857b18561b545de86ac84df003c4d786cb04961aa403386bd0b4e039c24580650572142428685d50dba104c61e84db185a019c35e86bf0d8a007c26f84e716da09bc05a80cb05d60b9c0ef82f70d5a1fe4511426f87261b34362801f005609ba31fc0670d7a0e4c36686c5003e00ac2b085bf0baa129c36e85090a1a30b427384db082616542c7863f04df09bc35688a9101a014a31fc0670d7a1afc36280b501960bac17381df05ee18fc356424b801e019415c86cd01ce118c36089af005e00ac12544d381be2fca085c6751221019600786cb01ce26bc2d3819103461a7c177810b00ca1ad4399848b01be134c26185f30d85134e2d38191001e1b2c4d781af0d7a068c34f80e70916134c38b86ad0d2620440ef88d90a361b52269c0df09a62702399c0650d6a003c36582ef020e26bc0d786bd033606b415c86cd01ce1afc36284630d5209bc3568ad9159509be016802905ee09bc5a8823e84df00a401688590d620bdc52c829904de19d4122426f8d7e007c2a180530ad620ca032c00f0d960bbc08389af035e1af40d680e70b4e00b401486bf0d8a007c43781df0e9a1aa4245886b0e66))))) (q (q (q (ReplayFast.packedGroup 6 0x11de28a800e88db11b4007446988d2003a23ac481001d11ae28b800e88cb143c007445d899a003a22dc4cb001d07060e0800e88af133c007444b8a22003a215c513001d106623c800e87ff132400743fd8ba6003a1fdc5db001d0fde23a800e878b0cfc18b407d8ba217642eb807c873b0fdc1fd853286131434284809316e50ab640b8c6f0ee501f6156807d023a1f9c194831f06561d145eb407d855a1e4403e8325065e1df438389d9190501f60078793055a1e44386807d0612135440b84650ac22eba184c73d0e1a0ab43c8879300fa0b5c0078c3706121d6c23283c486131c342df84c106110d1628f8010861326c40a542ad8b4e177214dc56112bd092643e801081c3053c0704181858a07d451282b11595026604c818102d508e61e783790ce61052105c2a703e22892103c1c517bd076e23e87a482c7058c2d7400f801e116c3ef400f83b61cc40078495135e065646181d8801f003c3b182070e960d3c0ed85a70856003c3b18195040e1d2c06e85a8832b003c3b182070e9616a4103874b0f9a019c37b81db001e1d8c61f8731016a036438a89af06461de412c83eb13760d4c15681950b6d081e58581db0e6207c415188db001e1d8c1a785a703b6081c03e856b0b82041439881f10546167459c82370462159c294808d07320a242c480190b55081e1a786f7061a019c48c87cc83b7076c007830883b7082c3c6800f0ec61bdc03387cd03b61d2c3e4820b0f1a1c5467f820b0f1a003c3b181db0e96081c37b80670f9a08a4367879d0f7a26bc15f81cb03b22c342df87e90ac20d120edc20b0f1a2c2c105878d0dee019c3e6800f03b61d8a105c00f0ec60f8c4d7400f801e2eb43a541e388c610ea08dc1e716b9003e65e800f08ba0a6c3c682390e62046c58685bf0ae60f2c0f185bf0ac208e43988303057a272c46b843b024611f4124823f135e00ac105429b801e32f408d86f7092a0a6c38a86f7018a2c343ce87bd058a0ff42bf886f0b7e15840fe85990b2e024c1c642c38b060aee4a4886a833f045c089819f12510a6e0078cbd0f1a08e4367879d102e158429381fd03d626bc3dd877914ea28fc0f7c5e712f608840768a6e82371e3411c8731057a07bc2b8881702361c5211cca8f0baa1f8411c88c300c908e658685be83df2f3c0f1c201135d046e1938778801f1f3465e8495001e046c1928a750b6a1b3c3ce85e70f563394108857b0746249c093c2c701aa034c0608a0d13c20c5208dccbd092a003c3e6812703ea21bc06980c101aa1b3c3ce82c502360cdc32585e903c30844176411b8d9e1e743de82a7023608dc0f085e30bee078c3fc8043136e05f42e485b10b6620042b684090b39078e153808d1399049e3bc8cbd092a003c3e6879d0f7a033416285fb10de07b40f181f317121d2c4948c9913f21c5208dc2a708d5003e398800f0dee1f340668cbd092a0b14437811b0062044c49980f101ea049c51785c70b920bb42c18a9d039a19da093c79d0f7a167c5508d4482371cc40078cbd133a1f3437b80cd10de077c16287310f1a1254367879d0f7a046c1218127038e347c3d641278f9a1bdc16286cf0f3a1ef4140857f058a1e743de85990b2e024c3bd411b857a3272007ccbd0f1a175424a87cd023615fc3d58779133a003c3c68303024e011c19f8361062e06fc1a5871504ae0ffa007c57f0f561de415e82c305761d2c0078418824f1e34181823f03be21bc05a80d30e2a22d44b6411b933a1e3418187cd04720a6c3d6836f08961de41ce82bd047e049c023811b03dd0e763a5856b10b9049e1b78303047e00c4023839d067e0e041b08319037e049c45e871508ae2e843ea444b94ea0c94672897b0e960e8c15e823f00620e741d0844b0822274a11cc78d0606077c43780b501a61c5445a89b701d204ac5408031009a08e43d6836106de249419f83a10ef2163c3d5445d8b4e116e44a811d13bd1066197871487ff0cbc3a543ed807624da054c2c301510fae12c87bb02950efe459801083df0cfc4e2400f801e07ba1c8c00f19090e3e00787a68717003c68b4263801e098a1a5c00f191903fe00780fe8693003c3db4181801e060219fc00f067d020600780808663082c043430b89ce0d2428442d9818a2c9215cc40906d900460078010836b14bc0da4053992a014a152c86500a50a6e4178052852f14bc2ac429588ee014a145c66300a509b622d805284c72344029424b925a014a11dc8a900a5089e5de8052844721cc029420b8446014a0f3c38b00a5076628e8052838f150c02941638a7e014a094c52f03b1039e297858a812f14bc11340878a7a014a03cc53900a501de29d805280df14bc29040658a36014a030c52f072100be2978548805714bc2a340298a5e0e3a00fc3e707d610ea007c00f003e00ac423811d00521a72015c01f0bb21b62014c01f0ba21b6200fc01f005600bc01485d3069e01e403b86dd0696021c04b4029805e00a435a800f049500ae017800f18b200a600f807900ee01bc014800f00560184424802f00ca1a9423c80dd025a070434f8cc500de01e403b80611092007c03286a508f20374014802b025a0704073800f005e1a7c1968855181a04a425e84c70d2504a6037807900ee018442480650d4a0374412801e81cf01dc46a40658b4e007c037807900ee0184424802f00ca) (q (ReplayFast.packedGroup 6 0x1cd417b8c9e8d9b33b42f046cb8a9a18fa362c1df17690f7e06d8cac86430c7c19183210ec21c4c1ef87488d2712a44f444b987fe16fa15cc9b30a410026001869300121b7c07a86a70e1212e40a082f30fda14c414484ed09d21fa428c8b6d145a0ae46a646c388322d02360c6ff0d7f0f8c34f40098006002438884c708322eca004c10500060024349c3fb0e0d194621180f9089d180632f85128a6f1bfc48c872c889b024420d8431130a188a172c2e510821ba417b86e081230244284425584aa21ba1edc5070a16069c25d43719a72210c36f4335809a11f409a420387c60042031c031113500de1018010800714dc2718447197e1e6c3f688810b9622e407d80f90b3e16cc2d882ed089a0a242988a130a0e018c28b806d0c4618042fa863307ae0e8401b804100060882031c4e3110216cc65f84470f36172c2d887ed01f622e417682890b3e11342988a130a0e142c07c8a4300c62e5c0d381b107420f5c29085390a26194434084bb085e0dc42f481cd10de0cd2048c0910a0d018e03184e3088e1e6c44086930b3e16cc2d8844d14260e1c283865d0a5e0f6c2ce469389c633b20f9c4a717e20ffa0f6c89503da1cdc00a807d0ed107b644485a703da1da4081875103e61a4c34541f38ed234344f786fc83db07cc44481ed11ee1bf20f6cc7b06560c7c0f684db0e361dfc3a88a07055907ce44485a711ee1a2a064c1f3019221ba2f2cafb1a9a0bb407685e48d7b17a40f282cf0422074235ac3750c7d1ac62db82328d5b07dc50a46658b4e1a4c37e868b0342199438d46938602219a332cc390021042656c8665046207944a38693045a1ab40848a588d5b15642ce8c7f0b311996349822f14b6042452c8be5023e1992084c10905e51a4e1168ad9158619f411a81e5053e14562798b7d0a3108b601c87b48457084456c85150d260eec1db8a5b0ac608ac11685991586044c05d8ab68d27085410886930b6e17c40cd85d70a1230f4270863e8d27107c05d8a9114b2047c126467d958608dc119829f056208442798b790b6d0e662df834787860d1a00ac6930fa6228437e867d0f2600540d086ac802b1a4c3e986b107fe228437e867d0f261ad43ed85bf0ac203d408880b5022a05ec1758b99002a1d440ef82a913a214a41cc849a8d6b1a4c3e986b107fe11845d946b18cfa300417f84bc8d5b1c6c5ee88108d4b118421f469984c2052a349c8a10dfa019c3c9867d85ee300230dc38306de14cc492858f0735126e29482390b3904f62da82cd141a17a418a861b09360c9c09e467b911a1bca32dcafd054e07c42b584bf0b3a166411b8ae70ace14a4206840b003216241bc865b0d2919de17b8d30897f15ac0f882a7046e14a42ce8b9900320e6411c4347879212fa147c1e712c906d60da831c84870ca43af4075828a307403a874706421dd4194875f063a090c1308c170d31090e03a874706421dd418e828f171501d665a834f18aa1d7c5438c17040a01d41a783470b9a1294171404b8096090a04cc145013119d625184848113022400841ed83da0a9c51246738f6619cc196871a8ce719f460187d314761cda028c30d0e46169c028466d86f21964289445395f201121eac0dd10f9015612d857104f5004e00983d500a911461c1840d16c211442298035084613941cec5e90a2106061ce8180833f0e740cf4139873a04e2334c39d0cf5199e1ce8a628ccb0e74368435b873a0d6a331c39d150519061ce882a8c7f0e74400438d873a0e3201bc39d006d18261ce89748c0f0e745644605873a3512301c39d199918061ce8b4a8bff0e7463245ef873a26022f6c39d18210a061ce82808bc30e7432045dd873a180a2edc39d17dd175e1ce8a388ba70e745a645b7873a1fe22d7c39d160116a61ce8afe813f0e7404f458b873a20322aec39d158915661ce89168a930e744304547873a20c22a1c39d133d14fe1ce86688a7b0e74533424d873a09321dec39d077914ee1ce85e08a730e742f6452f873a1992290c39d0cd914761ce86088a370e743024519873a1802036c39d00d9145e1ce85fe8a2b0e744ed4513873a199a288c39d0bdd143e1ce89ac89fb0e7451544f3873a24a20e4c39d1191060e1ce881482cf310c3e8416594ea29fc206839b074200f44e941378ac22daa051c0d909b213ec2798847040a036421381370146059c17140a3908e081406c84fd0f16143c0b3815d0146120425240a382ba05940b384a5030607240518ace8a1f211c10280d9084e04de3dd8075026d13f642387bb0ed61c8c06c86e9059a03d459381d889e713ec06c84d9108e081427e856109e513f606c84fb09b2211c05a82d70f761dac166822903961e0435d892503b20e74292837506ee143a27dc39d01b2136405a842705ae019c37586a30d96072c3dd86e709f61584292892506ee0dd427e8229059a0764287c527182216940ff862d158913f603f86fd0ba22bb227dc06701b21b2c10284f380ea16fa26cc6e300ce1cf2267c4f1099b0e7434286830cbe303c33244cb83ce2e721cec39d04c5014e22e847900a513260df88fe840f0c0c10340a9838a02a2263c3ff1279122e27e848a890f13f424341c989fa072225fc4fd09b1122627e8488897b13f42ee428d89fa0a32242c4fd09f5003e28c800e890313cc0074479897e003a230c461001d) (ReplayFast.packedGroup 6 0x1d1c371833709d200b6087873d0baa1d440a7833b0c9a192c39f86af0c0602ec06585e9005a0bbc1768107039a33a461e8a5b0a71180e52c8be50a72180c53b44e98bca11c437184630e8e11a439f87010962031c0d18111022e291442985090a1a03a400c85a309b602341c6823a866f1794231874708e21b8c234810f0e7a1cfc35783370e0213a40d184b1019a0b144cc80f10df207ac52c8c2d0a1a15642f484130586144219bc5e508c61d1c23886e308d204f6087873d0e7e1abc0a785d50ea2033416282ef0df20b7c5f28a5901da07ac0b0863f0c9616c419b85c9027a171a2f2c10f0e7a179427446698d9a20ca2f2cc450ab715fc51785a116b60bbc50785ca81e3066c07845559a1e214a2a9c10f07f61cf226cc4d903be344226cc10f10961cf21f1c1a312110f362ad85be8613239c1c285e50cb90b6e019850e83ef043c1f1873c834f2d040c64197834e065c2f0410f821e07dc2b089250cde0f3438681f70ac2231c087834f09b21cfc35782db077614941bb83090b320fd42a9857d0aaa144436c86bd0cd21c746ad87388613043c0fb856105b614941bb8a5b0e821c34463834f09b21cfc35782af05421c746ad8739058a07ac18485e305de03e407b86a10a3a33ac5694309855e1c7415082db0e8207dc33783e70e1a1584463810f069e1364357865d0a321fbc3a4838515a6092a16dc74103ee19bc1f383cd0e1a1584463810f069e136439f86af06120abc150871d1ab61ce41628d3306a20b6c28c87ef088a1d2417682ef0bae092c07b821d0be10b6e162852f05b6107424c85a4861319bc1e6870d03ee1584463810f00d21cfc35785990d1e1ce416283f519561464184886a87eb06741a9430985120b142978a59095211141fa851d06111a3e0fb85610b3219bc1e6870d118e043c034834f09b2019c39f86af1ab61c7439982190512162434786970a5e14742ff86928e6708c44cd81df0bee0bac29780b514b119be0fb866f0e65188e5b986228e67156c60a470d821e01a41fe875083ef043c034875107fa07dc2df46a195de03e41b4824b0e9111be04182b30362104c1a486a083ef07dc1958701098a135c60a806503ee0b1408784a7088a34d439f86af0fe21464237861f92b2178c1fa8c6710dd111657482ee83ef07dc1c9810f00d21d441a784d90d5e1ce46ad85bf0e3a129c1fe84451876086456c81df03ca0bac58b8912888b0d3c08784d91ab61c7463e870109ae1e5a0fbc1f70e810c2634b821d0b1107de0878925021e0dbc03487510e7e1abc2b483090e3a16fc25383fd0862262c5f88909148e107c20e81f703ca067455b43098ad2158c087836f00d21d441a784d90e7e1abc6ad8739058a34cc57783fd12a207ac2f8863f0bae2b42078c0f1028e139c0bf410f8e8e0c242de870d0aea05041f38741021e1ce4162832b0e022c245e48749123e1b8a087c747061216f4386857507ce187c3a383090b7a1c340a087410aea0f9c1e685610e7e11145aa89ed0e3a356c37187e90a4e14940ef801d08a60bac05a8011021e1cc60e584f28caf146432b87178a4a1c561bc801b0032045a222c1a903420fdc22286e28e1b156c184c73f0d5e205c38085bf094e13041ff84d1035230545aa89090a9a1d041a9850d096614242c9830909b61d242318065167a115237bc0dd05fa0cd2306c0671a6a2ba4288860d0c2627cc2188433003602ac18f80d68dbb129c4c446758b3a322c2cd444d93e61414281844d086602ac07e41818cea1b8c064873f030119d629889d50e8d14c62988898825f2c8c032412b8cea04ac6108738825719d40958747037e0d544db80e9025e14c623e874109aa0f7a095c675037e0fec1aa89b701d214c409586dd0e8119d633a830301b21ce416280db0e8e02d41fd89b705da21bc298820d03be1d0411f86dd881a00c468783a08ceb036439c80b50b0f249c38e4189831219d2298c0e90a621c740df85d50ea2000c3a48471025e02d406c89270e7114c60df8303009a04cc238874909db000c274c5d50ea1101e2cb82850bc10bde17b8b4e806b00d401d84f282830f7c2df84070e7215d41f384e907fa088c3a881410e9113a61ef86e3058a1be42b0873f0d5e10342cb859d050a26fc05a892710de047c0f58481159a1782240c1af118e13cc08844078b0e0f7c37185bf0726169c203874901ea05043a885d507fa1cf42ba8489035e0f9c44f843c82831b8c07a873f0d5e000c1fd873d0aea1fa41e687ed02820bcc27484ed05122d1a203c3df0b7e0e4c27584070902088c1f38c14880f0b5c1ef86e30b7e158439f86af016a037c3808855034623cc0e58527022208f4076815e83df0a2445f840707420e6c01d853113a504f62f3828912f603b416686f9157e249c43781cd027a16140f7461f98361c02240c4610902187c22c4401881a165c142839f173208bc02085f50a2e03ec66a43df88021d442df85d50ac21cf41ef82d4880310043a4800308320fec39e843f07bf03741ef44018726119c21d8401160900b639f86af059a0b3c01644858b3212142cb46d985a2269236ac51717490636231818c87a70f641e983a0890b024c2f043958afe2d6c29283950b2d088e230843a831b079c1118455031a1212130c26118290f8e1f188548da3130421d45878e9e17442c387508d9f))) (q (q (ReplayFast.packedGroup 6 0x10744f986170a4105063f9850a811f334c38940878c3e1462003c5d50bb21bf437d800707261594374808f0aca1ba42e0840f028e050437081c702361b9c2b286e90b82054c0f385c1067a01942c68087041a0bcc17680e91a15051e2b286e90b82103c35186eb0282046c373838f0de6051c0a9c319103a062411d41478bf60cfc0418147081615a4127837517ca30f426983dd02a617ba0a3c8cb0bf62d1c273814702ae172445c817f0b62078407b8ad90c7d023e461840f00060d3c35186eb011715fc5ad87f107ce0e140c086610cbe191433385970b32104c15a4007881e0d3c37586ed081a001c461857f16d60f9c2cd87f10ac2158c2b585690a5e190c15a808f17e9001e20786ed0b4e1034001834f0d461bac00382290bf6152c04584e702ae142a045c40d011600f41db856304d100f62068575081a30cc158803d0b39022e1da83bb07ce06cc2bb8c330f860e041068086800f103c20680030dd6232c00385b10116170c0b2839b0a4a0f6e255838882cb0dac1b783730a5e14e432e85f70d020e241ed8041073d022e2cb859b0cce197c2fc838907360e7c1b9808b0081001e20788cb081a000c37585c90b8e139c2bd8583000e0e6c1d0838913a612ac5cc4007881e172446586e10dd60dac1b7852f0c5e21c437282c510d6001c4de411b881e17040a080030d461bac2da82cd08aa109c08d86ed081a28bc6728a750b8e232c26d857b02ca1b8443886e5136e21ac074845f07020e6c1b5852f137a18bc003416594fe29d4206816506d628a4134803d1865046e20785c1028216d423188d302361b9456b848b90e21b8222ac5b5081e17040a085a70d461bac5178ce514ea29fc2e388cb09b615ec5098455143208ea22ac6f30dda122c1b78a3308a917762e885d90dfa161e2b286e8826f04dc2df41b3881a146c51485470c4a1dc45d481b28aeb274c28e8b490a410efe1df802c881f0ff41fd86fd081e1ba22b6c60d05dd0d7e1af802c8acb103c2aac11d0b4e17042a9c34f0979103e50f807f084e15fc59c802d09da0fdc2078b5f0dd914c643d802c89db0ffc25c8af50ac215c41e584d98a4a0da436842858b3a0a142cb43d38afe172c2bf840d0826138c273858a807b0e244e9865d007a0f4c29744d389ce2ba40a3815702fd0e3e231811a83a70e3c016409783a6025a04ec09d0dc111462b48563081a00fc1d08523144a164461585ca8427084c4be43ed87060fb45c180f5043a087c2284325864a1d542d3811d0ba21da2192c34f0b4e20fa0f7c36f06ea17b20e7c1cf0baa1c6a0e7c3fb001216d4166822903de1b043818a3f12f621ac6728a7f14ea1eac19284df0af6217c18a81cf0c7232e20f7c0090e2616d416687090d4e28bc078897b05da33943d580ed041a15dc2bd82270e1607bc1b7836b137912ae32f86668847033416e89ab0fa5108621085a50932201a207c6f308c21bd21f7c6f30dca09bc36f43cd879a14321f3c4df167d0f7e5f8840f079b123c28543c3833a06c428c437d8a3a20a214dc42305a2295a09ec4a9086104ae218841f083a18fa031cb99008100de0958063005a04f45d68759006e2764393413d827a0a6c09542a78556231214dcb2f102d050637e80030de904f6095802d06f604f40a0826f89aa306a09ec02d07f60dec58484d50886037c09e82618ec2000c4f5420b8bb21e0a095c02d0f1204ac4ec872c830315fc1c2865f030222b42cc80930816174a0c0c5650ada2c3c59f851280c7018c01681810f121cb41fd82a7081a27320c0c78902572eb433b875e80c704ac031839301b613542f984c880c704ac0c08063005a1754130820b0cb61cda105c4d50416037c13789d90dc109be00180f10ad610345b585970b3a160c15589d316de0e6a105c6e504161c7a130c5d5006e1da42b581f796d6330a0c0c181102e26fc26a8904830309bc016412b805a04ac0a0c755027b07e44d5412b89aa037c2218393102e0f9c1be406389aa0e4c01683fb102e018c1e1829b09a61d52031c8170ac200b4031895f0ea9043e208859c80c7205c26a80df0aea0f9c1f7843d08ee05c2016c553005a018a065c2811249018e095806301961d04087873d0dc614c40df874709b21ce409e829906c20c0c0c0871c827b1b8c087873d0baa1d44065874100c614c43a383fb081a166c2bd859d09b21ce4162873f0d5e343c4a88d330ad22bbc16e81eb14b218fa095c063021e1cf409e86e306ae04aa09ec10f0e7a0fec016c1410e8e018c01681410e8e04f4031414180c6032c3a084d5079a05020a5c3ed0bc104d601d85e080c71c0406580630e8e052c39c84d90dc6031c09a414b80c61d1c38080cb01a604d62aa855280c71c04031871d026a1b8c0658741021e1cf41fd81a307c60564478413581961d04087873d07be129c1ff890902aa161c112873880c71c040658741021e1cf40fb8739058a0fec206814b17560b7c25586e307be0c0c2538909032217543a880030e92119c22080630269052e06587410e020c9c39d80b510de12ac37183df10aa13042688261029512ae0658741021e1cf41fd873f0d5e068c1f182d909662f1c25384ab01da05040f586ca89d31a140d182c509660f8c3b884ab0bba13c219bc2291342250a083c4dd0c79032e0658749021e1cf4276855281971794234846308e2) (ReplayFast.packedGroup 6 0x2d44dc83d30e121a9c38d80090e2607441c7870b01922ac20d3c0ff0dfe26e41e98927016a020c388808d0e3600243898467034e074207fc089039e1c1411480830e2217541fd871b01fe16fc008856103b202241a787090d4e00245b5808a830b060415d41638bc2145c2ce8655081607220a9c2c30bc21672058c1e50c7d023e35f8088811b1754044c70701121c6c0478cc904c50226047856b01061c44383808f01120ff4081870b0e12257c40585270a4a1c0c37f81fb06d202340c2854d02c6054c38984630161058e0418711032206bc37b86de82a7143428483cf09ba19b2058c0830e22110405a80dd0dbe06bc4f3408d8e0e0ff4292836901061c4404781030e16078c1fe8707011e040c385852703f61494405808901061c44058847d0dbe054c0d781150a1a0f3c046845281631c1c04783fd12be1c0c29283690a4e07a40fd80830e221c2421e80b501ba07bc36f4089811202c40d584a7011e098c04187110e121a9c2938525047a07a41b483d702c6088c29f84b70e2619fc48d829b0bd106ae04787070106040c293852503f6058e1eb83790cb219fc25d40b18ad6023a044c0830e221c1c047848d094e02c41fe81030e16118c04440b18922124c13185a5091e0ed404780830d4e1c4c403844f016215ac091c5270a4a07ec0f48ba6811f023c04187110022147c0c285bf0246020c388816301ba1b7c3838011039602d43848561047a07ba0b1c1ab02c60d7c09141ab8246020c388826310d21bfc1758add03be0e5c1b48b1d0e15023e1fe808e82471c0c091808f07fa091c36f81f30726098c38387f10e121a9c11a8153048a06ac49f81110826231c1e6821d0e5615a42b18520848f048c041871104c61c1c18f8705011e0ff40f98b1d08fa25c41b4837b16821bfc2958bc103be0afa122c707058a1c4c12380830d4e1b7c0a982f1035e1be40c18114846b07cc04187111276061428f869e83e7098c3838709063e1c1416280830e221c2c0148a61081a07cc389846f071a1b7c0eb86dd18bd07ce38582630e0e1fc40418711048e334c21083f315a60da41b5844303e62b7a091c1630e0e098c04187110e1202d418f8705011e0ff443781df137207ac0fe82bf030a16fc2b0852506d210ec0f786df024611f4092802b133a0912047c0830e22058c131871b097a09945ad846107ee023a0f7c1af16aa12020d3c1a71071074626386a483930de42924177842221aa083c1070c7d03ee1508b6316a9039e2dc86b50a55021e53d821106220742041c26309061c1c03386df046a05dc11a84830e0e019c36f87090d4e0dc438180690e36039c04187f110d608740438561124a03ec2934087858a16fc1fe84a7088a021a073c1c903de120c38380690e360d2421385cf052e039c1cc83fc8393120c38380670dbe08d41b8829100d21c6c1a481c883df120c38380670dbe08d41b8829100d21c6c1a487190102072611f831681f71fc41628d330e121a9c16e81eb0c720dd40f785a50866124c4db81c901f603dc2f1863f0cba303a0e4c7090d4e144456f81c90cbe303a31cc525086a15a42f6423589061c1c37f87090d4e0abc10c8abb046a237c57d86110bee0b44631806706a623040ba8043164603f22e9c4dd15590dc617e83708907175438d857f0fee175438d816307f625f4106834f0e121a9c37f800301160e4c1b78951124a103401581df0ad60e8413c8c7087a71fdc3448526842f15fc4be83d3042e166c45682b10ad2174a0b1c5a70bb2174438d811d0e0d03ce24181628193032455482110be2198401f894111c20ac41c480f30b6d18965b989c9089e2ba451643b7876e1a7230bc17d09e10c2618482190d5903be5d3852a816f03bc05b811087170c341c54603865a028a123c0fb05dd025e04b82468aeb0b3422240bf883e02fc21941958a0a16720abc27d1842211a051c5d1032a0e2c18082fb0b1a169c051815685ff0ddc0f74195802215d42ec838b1112343417f819500a117be1e482e28bcb0fac34e45758ba2169c08e80150e6e0abc2ba83528b8709ec1e5458d84fa0042071c3eb0021028e05180e289db00fc49a4205840a00420abc68b0f1100b60ab802c84cb13b4016403784ca00da0bdc17b005915d6332802c84ef09dc016457395ea00b202ac05500590f561ea802c87d70fac01642ad855a00b22b8c26517a909b6136802c8a9723ac016438b871600b2171c2e3005912ae480802c874b0e940164469981a00b222acc6f00590f765e7802c857f0afc01643c593e200b21ddc7bb00590ede61c802c869722cc016409584ca025219ec9b100590bce4e2802c857b253c01642b5929600b213fc89d005909f643e802c80af015c016427584ea00b212ec25d0059096e12d802c84f715c4016425984b200b213cc2bd00590826132820884d309f4016405d80ba00b202dc05b0059097e2b9802c84af09fc0164201840200b2102c205005902662628098849f11a45ae4249910e00b20ddc3770c7d03fe26a84c109a2004434c83ca80f70c0c03d81bb01fd08fe12b802c838b0d2c0e2823f002109062738a12847f097c1e241b38b4e0cbc01681b303be20b443741b386060624094827b0ac216f45d74189847e0904026802a83030a24435417f84f200b20b2c5b114ed055e06e824882a71b7c07a8712828f)) (q (ReplayFast.packedGroup 6 0x170419581f500fe0d3c1578b1f12822b1c01c84bd098e22ac24d40df80fe04741a7830f0b4e16d42e086c901be12f45178abf0cd6179c2e48a750fd21474036868d0c6613bc1108497153d037e11481050eea17042d3834f0646002415784bd08ae32ba010c021004a08ca04dc09b13c61f4204dc3c501361df450b883c81370f1417c80df001e1e4404d83a5084e0bf42c6885b023204840928c8f04b20c7425181d908b20ff40178061165a218c3d8413187d6216a04dc131078a0be406f800f03e6216c12c834b049209a404d834883e70f1417c87910efa0c8c63a800882e305c400441f185f214c20f6c4c50011078e261800883a3115c00484a71726103a0e7c37506ee150a0e2c327029b0c943b340c986ee0dbc064814c81bf04743c8409d81be0022028c09d0602014204ec09d0e46169c08e81c18ba2003a04ec835170a082405140518b4e0bec0288723013a003a0d9c031074103ce18380f282ef0e8c1704163840200420adc1c1001103fe26a8883067a1eba044cb5f04c500de06d8008801f003c01b8792801f003c2ec87e6808f275c0c2819f1732060a007c00f092a00de0d98010801f003c3b482c5006e0b7c0fc800f0ed2011c37e803701fe1e8c36d80890012055616282df0346045c00b82d901da1e1c08f81eb019605842f185eb0d0a13a42fb814108260112044c089001e1da402386fd006e03fc3d186db02aa032e08f82c505be1be4065828103d606140ad84f30227060c089415b835a2e644994155801e1da416280470dfa00dc07f811f0db61f4c40b85610df206140aa8159835a2e6408b415582c617844ad4037801e1da416e800f0ed2011c37e80cd0fa6031400480b5006e205c1568561120503fe02386fd001e1da407f80c50846002207fc00f124e1da2023c00f0ed2056407f87d3008e1cdc0aa82c50f461b6c0fa8d33124e0f4c52d80d301820024635815b0efe2b8c04385750bd21a44288858912f10566007876902aa33ec24a4155801e1da402387370ad629b207fc00f0ed2109c01b800f0ed233ec0078769008e1cdc0fa886f016a1e4c24a80ff00121354264805d0bde301c46b8b4108fa0fa207fc00f0ed207d452d83d310de1e8c36d815902aa033c05e8177121217c43d9866101fe0e1c3ed894d096618fa01bc329006d011e00787691a0e011c24a41b3801e1da418f877f06560ca40bac3bb0011011e2d38047097905360f582c502c217c42f185110cc218bc22287ef10d6175c1c28ad3044104ee1628d3315de14ac0f585f10a4a158c2b485d7025504e61b7895112162bbc0f581610bc617dc02081b107be199c4634047801e1da402387d302761ecc1b78cfd121600c409c413b801e1da40268bad02730c0c007876910d6083413f869c808f109c2d3800f0ed212f41a78047006f0cbc01b8008808f169c25e8303008e002426a80db037e12ac0ad84c902d60cd40c383e911ae0532023c5a7097a09e4181800f0ed20c9c3bf81390f660714206836117560cfc437886b008e1b1209cc00f0ed2169c25e827908fa06cc3ae40c98a460612047c32b0011023622d80088113003c3fe8768802b034c52c400f802a1cdc00787b301121e4c047836f011a032437e803f12160fea047c0890f261f4c09d80150e6e003c3d9803f01121e4c1fd890b06d2023c1378008811f23cc0d180b511622422044c00f0f66005439b80890dfa019c3e98b1f03be0bac05a80df11e206840044089802a1cdc044800f0f66169c04781391476154c4928561039e16fa09cc77f002a022439b82cd069e0bbc57181050b4e1b6c15789ed064605d400481e30b7e12f42b08272811f023c3e9400f801e023409c413b844a1bf209cc79301921bf409c800902b61dfc09d83b70fa504ee00a87370f461b6c1fd8ad9157e0424108822b035a00e415884130cfa16741e6855882731e4c0e8877f01921bf400a87370f461b6c0f687d3018e2b645718abf13f204ec09c851903ca14f20f6c79303a21dfc06486fd002a1cdc3d183fb03462b5c1c787db006603d405b89dd06b507464a9835508fd06361fb8bae81930be44a9400f802a1cdc1a780c90fa6019c37e818d055e074400484fb0112169c22a81e30b7e158413d84bd0b3a301c23a81c1080a05ac251800e83c702242d384bd08ad0746044834f0b4e12f40c680c90fa6019c37e80150e6e02242d382af0646254c3bf847503920dfc0e785bf0ac21674202858d02420ecc1d5802f00f1073e23c85e4839311742b941ab83a600220d3c2591375063600a8737054607c406487d3072608c446d8237042a159c0f880670ad62ce42948b990b120ddc2d540c9802a1cdc4ec8089069e169c25e83f707fe16fc2b9856104f61364603408f81ba1634046c01513b21cda044c0150e6e1f9c051808d0dfa022441b808f16660a92047c7e70146023437e80890ce620da046c1050fce02343c9868b011e00240f687b308f6228a047c08d0f26180c3f3408d8fce0bec41a869c81130d3c4444083869e0c0c420871e80130024046871a8013020c38880c90e06022438486a7034e27d404782f90dfe1b7c46180090bf61c4c0c680f1071e1c2c4f2840d08a213d44e941a78ad60324381808f10161bfa0c6c3fb011103fe23184cb031a127c51e40c9834e02242ea80830e221b7c07f86ff124e) (ReplayFast.packedGroup 6 0x142074053820a0cac004831f06520b5c1a780530d72016c036800f00fe036c25e86c3102e097c609406d863e0cac004805305ae0ca402d83fd000a036c40b84550ac20adc609405b84f6205c01c800500d2023a029c32b00120ca40e9401b819e02f431f400b8baa28fc0074005801600e400d800500a6016c284819d058a237403382dd086621ac4db89f3039a187c308405b8036001400580530072019c25484af058a07ac0fa81fd11ba04e409d85230852231c0c280c90ca221ac4db80f70a3a01b42a386610c66295c66e40539a3600e2005c0390036002c002832b0012019c18f8329058a21bc46e80b500b609c43b684a700a61baa02dc03901820354162806700b614240488507088a21ac4db80710c3e18441e180fd043e33cc31e40718436087428886130899016e01c842f0275012652c82df0a56270c28940058072006c005831f06560024033800506520b1446e80490dd62a64138876d016a129c029c125056a01d2024c0390016170416283a3065604ec699804900a634d4463842f0a4621ba029c2c50a22146428d85e90c32187c343841f018212a4278813f01f202ca024c18101f5002e034800e800b0b2401c886b039a0b7c1d1821b0592002c002813b14b631ac21683751a6a169424c8546803700e4024875300360b3417682ef0646014c1418b5519562d8a029c17d0d661d5c033860d095212bc28083530566146c2a3861513e6206a00dc05300921d4c01c805b06460b3417782290d661d5c00d82a10c1a01c41a886b300ce1b94166875706460bbc150860d19da25ac28587710b2a1d6429283690852092c40d8623064101c616682ed043a0d4428585950a4e149411e81ff085e10a4316855d0b49006e1a982cd05de0c8c359875712d6006c2ff80770c19006e033835307ea0b3417682ef0d661d5c655821b0b3616642828563028e10cc218801b0156148c07385a480b701243a9803900b6310438f832301ae141c206809112d61acc3ab8067015a166404c857d051203944cd851300e217da056c507081a0244284896b07ea1acc3ab80670ac602b41e1854700e3182c03840ad8d661d5c05680e50ccd02b620e85b914b201c4218849d0036183c29180ad0bd6083c11840e58bf208544cd40d78e3e129c4f685051545016e38f805b0a0227b202dcc4100921d4c191871f00720fd4359875700ce01a469a89ed0a06166c2ce854f00b6039428d85470d0e183c2dc8a5901ea006c54680d681cb153c3ab8ae701ca1a1c29180f5920e342421840e58a721074291843080b734d4034805b07b21a0c34384310c32146c2d1859f18460a1a04cc2cd0ad901de28285d70b36153c2ce4071883a16e452c8431093a006c05680d680b712bc1da82af12d6102c278859d07b2241a029cccf0093014c004832d00a600240d487b90092158401c8053001212c405f86b30eae215c025c2290396149c11e815e809300e403386e5013203940388053001212c45958759009206a428685bf068e012c525805b00ee0a6462082bd10ad01de0ea800880df2b642db899a80970d4c20282991882165443f89bb04b201bc29381c703be012c03b83ac81cb00e4033807f001e0d2439440998072019c03f8059824a003a029c03900ce01fc0078b7500a60d0402c40538072019c03f800f0dca01d4029839117ce207c01c80670dca0e44359875709ae326c05a8a590132158415483f51066098a04cc56b02061d64292841707e101d604083491025014e01c806700ea014c0388143063201fc1a4800e80eb00e4033807300fe003c1a480599aa20c5a029c08100b2015c01c806700fe003c1a28a4b01ca02643b080b5122a0aa42b5819506a500e60298bad0ebe01d4396867b00a615ac1548039001e1b241fe81af13a21034209840b07ea2d5432b407593b2014e029807501ea00245f68120824b08fc44741218e5a0abc3798039001e1e64364877507fa0c7c3af80d915ae0b341fa835303622b8c177806d0d2a19d4206840b145a239428d86150a2e17d411b8a5b0086151c000894d01f903d603a872d0072037e00782af03aa0ff203ac0530de6037c17e807481bf286c03ac75f063e0cac03a409382f2217a029c0530072023e1fe800e80a7014c67b875f0072003c23781af0d9227b41a9872d054205ec05a8277023e045c08880090a2e147407a84b30caa1a340a0840d0b2a060c38a80170a5101d665b800880a7014c2b08039001e0ff40d785bf094e14342ca835280a700e400783fd035e1dd436488c70cd62d5455f85170a3a195434681410816103438b403980a6090c01c872d111a15941a780530ae21e64364856b06a6166466485830c12181c318807503ba088203ac2ed0c562bea029c55500a600e439680df0eea1b2403a80090242023c3af888d1412159415f81a1152a0d4c24680930b2616542e381650b420bb417785270a4a03b40e6801d0bb608e2047c075011d04862aa81c880eb037c65b4053869e014c2b8807f01be1dd403a875f00721cb40bd827717c101d6029811d0b4e17041a784bd011e037c3ba80390e5a04840b182990bde152c03a8a9482430cac2634053824216742cd85610afe014c2df40398072049425f8205023a01fc2d38039020a08a41a78aea824b0abc090ca0300fd04660ef822f1a8100e63af811d0b4e)))) (q (q (ReplayFast.packedGroup 6 0x96c1344087833606b43c086bb0a5625442938375017a16442c082370a8e043452c406f82e616fc2b088090a4e036c0ef84a5027a0baa032cc3d0d761e04018875515b2129c0b189090a1a30b4284854d0f06104c03281e502320324291864080cb1014295852706d2163c2ca8533046e0e045f44043801a00b4047806d020a169c243878b008600bc30d80610f06019425381210392241c14680a1075d019604781730ae60ea4052828c80871aec3c0806d00621d540828043032205cc25385bd122a27f40b540438d761e04018875515b230f42e980430b7e158454580650232149a032c41b0b3216742068413019e13fc2728c2d156d010e3c086bb094e058c2de8c2d0a9a02c40b5403183ea26640668a5b095e0122016c00d00b200b4196805900ce01b400b814d020a027417381c1061900b60068059002e07740a6400d93b200c4036800d005a02b2006c03100da003406f81a5011e049402985bf0ac209ec157803712b6010c0fa8a4b0eb211f40ca4043966214a2018c00d011e31f401880a3071600c406c858c8063109c006800f800a023a006c9d9001e1ba4047808700620034036403181ba014c5fc88d7163a11045278467025d003616b87810d7612c405f8ad90062079400685e30bd2193c2fb80430a460214333404389621b1c05f89250086144414f806e808712c42ba8332806312c43638ad9017e1ba43c086bb008615842df87810d7614ac1b4898b0f06296c1e981070f1611c40f38065051e293c07183e10ed60eac2ba80310d61041e1ba810702db0b3c0f0404389622b6405f852b06ea296c4c586c71516178c31f85f7008608cc2db84e10849021e047875503ea05b403680870ac207d42df888307a601920b6c0d30962248a007c9d90dd2003c09cc0d915e5003e3748755001e01b409280370b7e158440488d706d22e7a007c7550dd205b4007808794da1d52007cad90d7607d449380c1085a02d416287810b4a15440328163001e1dac04380e6801f04e400741dd820a02b20ebc1eb05fd07560fa80c510dd074e06989268387028c03886fa8157027405541bf8ec20bf45f14143828601b20ccc27b14d104be3c5812f0f0505ce3a1806a8287019c37d80a3038501f603881c280b301f43c8400f82e201640078172827304e40a18059010106360ca88d708fa100a02ec25f00b9002607e81bf00120cfc13a831a82ff0be406c82e681f7151c31f80ed16ad003e00780fb063105ce02b808082b7068c2844149864a1d64244840d088e0502046c78b002e1d8202fc05f031a005c04681490ea502360348173024a04741a780170eb2169c2df80f50ac205fc0d087610332106401b815b039a02320ccc6b30eae15944e8841103310686230801e82ff01a409285bf00a605fc07e8b05089624e20ccc16505522ce44e883530b0610240cc867882ff014c2e14173823a0d3c00b875900d2169c19680f507fe014c58284610ec22d7c6614149947e330a039c5a701e9017e0c681d3031a017c196811d0b4e0d3c07a806900e6052402983ca829309ec25c407380d20ffc1e0848d160a112c20c8461094a15940a481a102e605941918b550fd22aac28c876f0eda1ddc297833906da2bec48f405f80d204742d3834f03aa0cb402983bf01ea0ffc25c802d04f6159400889a10796068412c818f06a60a640bf805f00e631420eac32d00d200441ea8565034227b20e9c069013a049427585be831b155403484b90ac20ffc0c641d1813a112417541cd87d205c201ac0b50022045c08881cb006907261f283a88387005c0a640af8b6a0c5405785c8837f015c004416b8d7625443c18a5b15b21e042df84a7185a222c295837502d61e2c20d89150c4a0a7c1188237041e04342e9863e82d716fc253816b0346031c2848111037b136c074823a82d705ac2df41b9820a10ac23281d105161e2a0d8c1450b7d05ae0f6812102d5067601b81d6830f09741e48469062e061c5b2419583c610fa046c037011a10f204ac019022d01f604a807d0ea9007e00f8b0483030494455417d864e1daa0b1c12102c505e601f8ae511e105b64b8875482d701945274169842617b202ec05d04ad025664080950dde1c8a04ac0a30452025410c83c70461058e0f68a4e82bb15ac492414f8702079c4ae878a808f0314023405f829e017a0a4c14f029100260b68008828f05ac004414588ae00220a1c1b90011015e02b8008827f05a4004413d82ba002209dc1c3001104e60de8008825706fc004412589aa002206cc0d90011017602e80088243135c00440fd828a002207dc143001103d62e084bc81cb17041a6400f8686003a06dc4f7001d035e2e6800e81ab1754007408785a6021a067ccd111490326138812a817b009c2c540ad81460e2a055c0a306bd026e65f8d4c81330d8c336409186ce051a042c41d0279006600c845280ff0d5c149407781460f1203ac0a3191d004e0428012807300e45e940718146026a034c069007101b601c878880a713442b9401786520cac00481d30652005c007811d05ae014c2d3805b069e0c7c25e801104ca11841fb87770ede2d7c0ec401786520b5c195800900a601b413d825f0796131402d856105aa0cac004832905ae014c18f806d07fa31cc0e9876d035e158405a81170a4e005c0f581ee80db205c02dc03900ce) (q (ReplayFast.packedGroup 6 0xd617f8a4480632eb43aa87810d762134018856b0962149c0ef81e90a4a0bfc2a0403183b601b2013c8af012d0076002832d001d0016007801d004e1d542b58005006201b2002c01d000a1ba4007800d011e012c47c81e903f605742b582a70f021aec1148783029e019c279803480cf071c14e85770662211a02dc1830a29012e2b586e90f021aec1148527124a07a40fd82a70fe2027c01ac03516f617dc67c8518806b047c0894027975a003a00ec005001e023c00e856b004e00c609281d080531b542924027855215ac03680670dd61a8c1fa82630a4e20cc0ef880314b100760478005001e2eb41548a030dc900160068005109e003c0028bad0ea900160068d39011e003c0028125006e2eb4081856f0eb1005e0ac80190a49003e018808f001e06a40068229003a2d54191801700b601bc213805300fa28241a283cb098216fc2b08cb3118e009c37382eb096602d401a80950a49009e04788c7196613042d38263077e009c014823d031e035c008810100961e14168838d05de03e437a407d80a6005c19181a916aa1b943598753030e0f2c26085bf0ac2231c292836911ae1b4405a811f18161474046868d08c60522037c06d000a019c2588a0910461b1c35182eb016a245431384330b4611141be405b802e0c8c082805b00a600bc359875304c601bc68185bf0ac2149c11e852506d210ec233847d037e1d644ad8383080101be1e480e280b7356c002401d8062003c006801d0286014c008851f0796338c00b814d03862824175801103b2014c051851f0de200a405a808f077e06d406b881d0f0a302c3ec4029811e00a404380db10ea24e200ec07d0061003e018808f001e041400b8067035e01b4055812500a61d5c2df856104f6231c1e58b550a4a149c1b4801d11ae02d400887310221003e018800d011e098c007805b084e049400b85bf17fe0fba02dc7f10d461bac114806d00b60b5c0d586e7059a179c177821d0c1a129c25484af0b7e15842938925047a07fc2f68629103614ea007c06f001a1ffc007803080df04942df827b0ac2014c01b8b3480c709b442d40318132023c0318c81034612cc018806d0f021aec0068229010a1d54050876b059a01bc3c583ed170e302c05b821d0186057c077406f941208a4037878308c60bac05a811113ce03a425382e301b61e12050c75514121e0435d82eb108e061c05a8883022216fc0768561009502660478063190200c403687810d76003411481250b7e15844048525091a0da446b80b502b21fc408f85e11065021e2448b0480df1aec4848771094e136c2df8561101201bc49c4085818a0552037c40d020a207422f8381157e1674142814a80c700c4006808f0dd2018c0378263109e1d54036817d109e1d5422380610f021aec1878053010a1e0c23e804d010e158407f85be810f149c29281df06d20eac368828d014e0f745274085858a10841f9891b058229841b58579043a0ef42d785bb0b4901be3748063001a213c3aa878b02fa0034018806d109e1d541628467108e0fac06d8b4280c700c40368125006e16fc2b082b7101100c60478781001a00c403181a309622cdc0638c0b13ae30f40ad86270f0604443c584cf09b6053c4c940638e861dac166891f00c61d0c3b58abf0f021aec1148c810fe201bc04280b5108e29645f284cf0a3e058c2df85610cd102160bd875480df0dbc49280851216158c2b4803b0a8d01961b7840d010a242c1cd803b0712274c32f86670509018e3c086bb0452010e06680ca8063023c00686e9109e1d543c086bb04c600c425880d3086610e40eb886e806308a413187f10d761e041628d330062010c05a884710de29645f281cb02ea17b43b5881b0b4a10d429c863f0a5e0c4c2918687016603dc41980f90c2e33b428c404384c61ba411486bb0f020b1469980310f0601343a1876b058a34cc3c086bb00c6010c20d881b0b4a16e417780f90c7e039c16e8be480871e0c37487810d761e2c2388043032220140964063858a08741764043987a1fc42f6881b0b4a16e4266863f05de03dc509814080630dbc4a88aef010a242c0f581610bbe199c2fa8062805f282457b402d880e1672006c00d005a00bc39180170e3e01440338105065a0c3429b402f801a1c8c016801703ba1c7a016c00d0e4600b43708bad0e3e15ac19680d904cd00b60068723011e1b84017802d0352005c38f80dd15ee077c293852b0ac20da42df8b1d094e2424393402d8dc2049401b85bf031a00b2017c00d0e46023c0368005005e12c419180bf0e4200c42df869b034e038a018c2d70d561c942b0852506ee149c4e7815e805f0034391808f0dc2001406c8d24805b097c0cc400d93b2003404789ef001a023c016802f034600c4021878b00ca129c2df85611012149c29281df06d20bac36880b508c623c43c14065834624243c1846316ce3062021c1a3096600cc21386bb0fd602dc02185bf0ac22a2c293852503be2e9c27682ea80871aec2138781094e220c484854d0c7e02640f2852a806307543aa402f824a16fc2b08a6d03a21d52016c781001a023c036802d034612cc063890f0ff612c452c81110f061e2c0ad80e915d2136c267823a805b023c006802d020a1aec3c0806d00621d542d38043088e3204017806f02c616f4032854d010e077c1758847027e) (ReplayFast.packedGroup 6 0x1e600280270b6a29f416688e900b6179c4bd8165119608440768a130abe13f202ec027084e0024027810502ce249a027c05b0386053401384270012074c02d81c3029a109c0138009116e349c02d81c3029a0b140138427001222dc3d0800500d2248c295842d06ea16942d9800e808f051c07e8130807f2b5c0424027804e00fc1fd806c807f011c01f83fb00f600140138069028a016c3a1876b02721d5416381f5000a1aec3c08a7511562a2c52d8d3305be0304506807c807f011c02d803f000a0fec01380690e8500fe1fd8005004e01a43b5807b0b0e08a456c86bb0f02011c53a814500d6064423b846b009e02042b08bd91516018401f8783075601e41d9403f807e01744d181150b52023a040c047036101f64bd8a85015d01ee002802700d20fec023805b00f61d0c3b5897b01020014013806907f605945428ce514ea16d403e87550d761e04023805b0a4a0dd40488a9f024e2ae2040c5630ad200144bd8a850122023203dc00500fa009c03483fb0eaa0b1469986bb0f020334140852501020dd4313807a8103011c00280cd058a1814466407d800a0fec01380690e460014023805b0ffe161c504802700d21d0c3b585e70f5619ac51f807d041a15dc3c582270f06200c47a407d800a009c0348781008e179c67287ab0cd62afc51f8a7502ca083424785770f1613bc33182270d0a0dd429683d10f0618c43e383a080f730b40388998808f0fec0238005004e01a435d878100da01ec04f875501a60b144378b1500fa3554040895900e102064cb800480fb0014013806900da011c03d809f0eaa034c19382c5162a21bc35d8781094e12b425a815100fa01c420f80b301d203e43c5846d1156249469e407183d601c4002407d858a001401380690d761e04036857f0fe201f420f86d9016616c407b80f90a5e2a5c2e5407d83d6016c00281610c7e18ec33385b104a201f203dc027000a01a45188004808f001401380690d761e04036858700f61d540408089124a149c0fe81eb008d02262b485630502168c16482cb185e23b425681ba81032b6453681f5155215a42b1828113320b24256863e80f7009c002806900b601ec391862102f501fe02d80050afe1fc4242407b800a161c013806d00d2031c56c807b094e10cc21c8d5519521aec3c0839302d206e203dc0050b0e009c0368069018e27e456c86bb0f02016c2df856110122a2c292848d06ea01ec5b685970bf606dc0cf407b832603ac038c1650c7d00460f8801080c7016c0d54061800a15fc578852680bb0ac4087401f80b610ec00f83e904d1014608e8058804f00141fd802707ee016c02f83ff0b7e158426c8808804f001402f83fb07fe1e0c00285bf034202243c5400f80b600142d885b505710026002806900b201840048005001b01a42ec805880131f8c002805b00d2016400786fb0fa21b5c3d082790012009c006814c804f031c43781eb00a1002600286fb00b61b3c0a680cd128a21bc3ec81df00ba009c3be83dd19121f1407e84a50b7e13e4004813b06b2020411f831a80a312c452282ff0871003e002806900b20184131800f007300e43e8400f800a01a402c85d9001d009e51f8004801f01441b7800500d2016402d839300e20534007802b081a23f413c812b06c206cc0134051800a01a402c805100c3176439a4051800a01a404a805b00c20144002806900b209e402681c701e6018a030c8f70fa101460028069012a0014034805900b609e4038814d001e0134030883b09c6258452f812b0b6a0d843be8027067e0e9c0284061809a0014034805900b609e403f8545179a218c0ef807b00c101fe002806900b2003c03f805b00e2053413c89610fb201ec0ef8189041a25f203dc00500d20164007807f00b601c40a685270ac20c9c3be887900f6081c040833f047e0c6c2df84a116c901fe02c805b04f2001409582f3012a013409980270316151442d820100fe05d4072409584161ec202dc05b012a098a04cc5190a22178c3188221128d0256002856b0729016e4ec809500b60fea04ac05b013202541314099800a026402d840f00be1c8c3c187810136071c0a7824f052a1e2a04cc00500be026404fc84f0e45016e4ec80050006017c2b580a1013e1c9c39286ab0e5e1b8404580f1054e0e3c39688f911960ec40f481fb16da0a7402d409f813e042c04c40a181320414002805f11f2077c172409f800a000c02f87810d76025a04cc099175a001402f875507f615ac0fb8004812b00142b5857f0a4e166404a859681332eb4002805f0eaa02641fd409b800a15ac2bf8527047a16642cb852503d20aac1e78415013e026c338409993b20014001805f175a1acc3ab80978116098a04ac52503f60aac11c4035806a066c287408f8712274c32e8b7b02f102362da8ab2810f036404e86f2810b33940de897a80fb16142ab406f813a0ba2033c09d066d00b60cd81ad0a0a00b2028c0570151012e00786e1060a1bea01aca2717ca296412684f31712296a006c2f7001900c608880ed09e617a40ac8413079a199a00ec065041a28d200ccc4b0085003e18183070e6900360288734800b0354047800f003a00143c1840d0ad605bc2ce4005803a0014007800d011e098c1c987810d7608a400c80310dd100662b581a30a4e07a429284b3054e00d409180190b59))) (q (q (ReplayFast.packedGroup 6 0x17e425383890d8e0e6c1b98040801b009c20680050006016c2cb800d02a50006003800b018a249c00580270346031408b8111064e312c00484b30026000400b4013804e002c0d1800509662edc2068771121200ec27384a716da2f0a000c027000a002c2598bb700b615842b186670b7e14e429d85f9094e18742fe86c70a1a2ba4022801300022e6a008c4b300e1001e01380050016002400386c90de61d7c0d180f109662edc008872d006617ec00c857b0ac6165c31a840d00510046004820300d9001e003800500e6009a003c007004e004400581a3155600541318219003a324c08c8ab0803b009c0028003061100662a380fb042208b200ac027000a002c0d18bb71556000c07887610bf6085c1c7875908a200f4206857b0b2d0046008848b0dc90046013800b03460014555826300220f8c2538136802300140138003011500362bd800c8017001400580510b4e002c01380f50009002e004800b0f320d8c0928bb0801b2e64007400b802200540048005004e000c3e5800b01e21b2410b85fb001a1dd4672808509be059401e87a8802b00440928181002a25cc5b78b9e802b001400880270032005453f818100b60d3c53a86350a32192419d4019830200445368181004e00140058011024a18d403080190ea6000c2fd80f1013a10fc3bb89d308c627943b7401980b60d3c09281810016009c00885bf00a605d413d801908860da4510852903be0bac525875904c2118c5a04019813a215a00ac02312f50046002800b004e0024008872d04061d7c00a8185069e03c4364807f058a1be4293801903d606b404c401580160024101875f000a009c16285690ac6018c3ba85b519ca25ec07689bc802300440c0800b004e312c1a78527003207ac0fe81ad0336061403f809880230084002800b004e016c008801d002a29d453f85690ac6171436985468043002c013834f00b6060400a8c4b005a0066002800b004e312c1a7852701e201fc0fe81eb004e061401880b90bc618bc1354015824a0014005802700b60d3c008801d14ea29fc242857f003202740378337088633941ae801503990066002802700b629fc53a84850af615fc0018ce509b6137c00c8549026a003a00ec01d0e421d4c04e83f8803b008450540198ec2132c3ac4015804e001426d84e309961cba008c6ab00ce1aca006c00900b611ca005c26300b600140058a3f18e5002e131800b004e00142d3805b069e002409580110d920034001875f12e21cb44be830305e628fc045820d0eea0e4c19f802b00ae194c0544011824a04ac01b81710be600dc092856e801f009c206839f12160e241b58600801b002402d808704fa1aa2005c00b0bba1bea005c00b024a016c0138005025600dc47b8047033a1df452187d8801700e4004c0050012009c2d380f5001e0034013805b0022002c011802505ea006435b8a4d0d66031c0104011801e00340828005004e109c02d8367077224bc52280210ead002e0068005004e002c25881a3018e1b1c49584b30616009c00288cb086d002e008805b002a007417b8005004e29fc007800d0006002c3978065010a1c9a00ec005004e29fc007800d0e3e000c3d585e70ec215dc2bf801c802b003c02d801500422e44390402185ee34fa00ac01100b6350a008c00f001a010c013400f801e00340088a4d0d6627f40104011802a004468989fd153100460028027001a2b640084015801e0014013800d15b21d5c008c8cb01e217ec0848211002202ec16880348023084401385b70bd2199c31a400f83a600fa006c011001e0014213806900b6003435586b314120b92006c011000a009c00684b104e2000c0278027000a003425882711196003c05f805b081a23ec02c898b01a215fc4fb8534802300540088006802b0014013800d15b212c43638271017e109c03486bb00290046007805b009200443594049804e001400684b104e22b6436380bf002b05b426985fb0739003e0068027000a12c4069892b06162f9400a86c704e2312c21b400d800a109c034800d0092003c3918d2f0b0d003e02480050012009c006800f0b6a29d453f8aaf0f563394517857b09be046c00280270006016c041805d0d66013c509805880bb1ffc532405986de24941ed839a809f00140138003084e01a404b4049801a0124013800514ea16d4213806900b6000c2f387ab19ca25ec108857b09be024c55e8253067618dc32340498012169c002802701ea003e006805b000e003c42281f10ea5003e0ba817f10ad0036625800d0092003c625800d0f2a01260138005119616d406082dd14b610b40e7852a801b312c0068049001f07f4013800514b22f9454c842700d201c400786d88093009c0028a5917ca2a64213806900b6296c15c400d85ba003201fc005004e07d456c8c4b1a26296c465803f0a5600341ba85b5009229ec31f403f8596030416f400d804e001468988cb14b6109c034805b0a560dd415c400980120014213800c801301640278027084e002448787b1000a031c25889150fb2017401f8027084e00240278059018e1e84035807503ca031c01381a3096210cc2d188e905b501d652d80c7004e0014213806900b62f9429c864d066501ae52c802680b3013c082805b000a109c03480590dae1e84013800900ba053403a877d00f2129c035835d0789) (ReplayFast.packedGroup 4 0x4a4378801e800f000400186fb000a0144025826300b61cd4026897d041a09fc42d40038002000c0a68b530fb2002c3be800d000e1ec2005c00b00020712006c00100b60014028873504f2002c000814d018a041402d886f03be0f7437880e11275001e01380010016068c36b8909094e16fc2b08027081a002c06281a3000a000408e805b022e275c01d815280070014000805100b6028c367826315ae1df403b8355077d0006001800106ca00145ad82628007017c00240018012001c364806d0002009c00285a70016016c001800d04c625c4396897d0afe022c13c8303041a08741f38b6b0312158c2b481df003621ba006c00900da016c3af82f91435001e003800d12e2098a006c007004e0014005805b0006098c625800e800f0004003875501ba016c0ab4007800e098c4618004800f016c0008027000a001c38f8003037e119c2ad8cc2800f07c4017869a8003002c004800700021bcc5e280270016068c0028bb705b2002436482c510de03b458a80108003009c003800500021a8c005800d03ea249c2fd825514b62eac26f8240801b009c002800100b6000c351800b001a003e2bf808b0fe210345b5859b0ac2065c5b885be801b009c00380050002000c37a86a300160e3c376840d02ee2ea400685610ac6199c2df800f0cbe)) (q (ReplayFast.packedGroup 1 0x401c40038006001400085d900a1000e13180051186098c000800500a2016c39a82790006012c37d80070f6200ac5af87d908ce216c100870f00aa) (ReplayFast.packedGroup 0 0x90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294978 : (runProg 6 (evenMask 217) (s2294978,get4 s2294978 0) p2294978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h31 h44 h50 h52 h56 h58 h59 h62 h64 h66 h73 h113 h126 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2294978 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z891,(R u101 (R u71 Z1999 71) 101),Z3384⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1132 7),Z2267,Z3746⟩,⟨(R (R Z540 u73 73) u91 91),Z1436,Z2439,Z3961⟩,⟨(R u71 Z739 71),Z1765,(R u56 Z2813 56),Z4065⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z940,(R u57 Z2076 57),Z3469⟩,⟨(R u71 Z367 71),(R u56 Z1191 56),(R u101 Z2311 101),Z3871⟩,⟨Z586,(R u30 Z1502 30),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3983⟩,⟨Z770,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2925 57),Z4097⟩⟩,⟨⟨Z162,Z1018,(R (R Z2167 u105 105) u122 122),Z3545⟩,⟨Z450,Z1222,(R u126 Z2361 126),Z3916⟩,⟨(R Z625 u5 5),Z1594,Z2682,Z4005⟩,⟨Z797,(R u101 Z1891 101),Z3211,Z4122⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1067,Z2250,Z3651⟩,⟨(R (R Z487 u66 66) u73 73),Z1328,Z2386,Z3940⟩,⟨Z685,(R Z1653 u94 94),Z2753,Z4026⟩,⟨Z865,(R u101 Z1933 101),Z3318,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z913 u66 66) u114 114),(R u56 Z2023 56),Z3390⟩,⟨(R u7 Z339 7),(R u7 Z1148 7),Z2274,Z3755⟩,⟨Z548,Z1440,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3966⟩,⟨(R u71 Z746 71),Z1791,Z2832,Z4070⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z970,Z2122,Z3488⟩,⟨Z386,(R u56 Z1197 56),Z2330,Z3898⟩,⟨Z591,(R u30 Z1511 30),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3988⟩,⟨Z774,Z1865,(R u128 Z3095 128),Z4105⟩⟩,⟨⟨Z185,Z1022,Z2183,Z3599⟩,⟨Z454,(R u57 Z1244 57),(R u126 Z2367 126),Z3921⟩,⟨(R (R Z646 u69 69) u73 73),(R Z1602 u91 91),(R (R Z2695 u114 114) u120 120),Z4009⟩,⟨Z809,(R u101 Z1901 101),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),Z4131⟩⟩,⟨⟨(R u7 Z314 7),(R u30 Z1085 30),Z2254,Z3666⟩,⟨Z493,(R (R Z1338 u89 89) u122 122),Z2394,Z3945⟩,⟨Z696,Z1712,(R u56 (R u50 Z2765 50) 56),Z4033⟩,⟨(R u50 Z871 50),(R u101 Z1938 101),Z3322,(R u50 Z871 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u27 Z919 27),(R u56 Z2030 56),Z3424⟩,⟨(R u7 Z343 7),(R u71 Z1171 71),(R u37 Z2281 37),Z3821⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 Z1456 30),(R u128 Z2467 128),Z3971⟩,⟨Z758,(R Z1817 u97 97),(R u56 Z2863 56),Z4076⟩⟩,⟨⟨Z141,(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3501⟩,⟨(R u1 Z401 1),(R u56 Z1201 56),Z2342,Z3902⟩,⟨Z596,(R u30 Z1521 30),Z2613,Z3992⟩,⟨Z778,Z1869,(R u57 Z3116 57),Z4111⟩⟩,⟨⟨(R Z189 u66 66),(R Z1044 u5 5),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3604⟩,⟨Z458,(R u57 (R u27 Z1251 27) 57),(R u126 Z2372 126),Z3926⟩,⟨(R u30 Z662 30),(R u30 Z1620 30),(R u37 Z2708 37),Z4016⟩,⟨(R (R Z833 u49 49) u145 145),(R u37 Z1907 37),(R u128 (R u126 Z3291 126) 128),Z4137⟩⟩,⟨⟨(R u71 Z320 71),Z1095,Z2258,Z3690⟩,⟨(R u27 Z499 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2408,Z3950⟩,⟨(R Z704 u94 94),Z1727,(R u126 Z2788 126),Z4054⟩,⟨(R u50 Z877 50),Z1957,Z3327,(R u50 Z877 50)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u27 Z926 27),(R Z2061 u120 120),Z3443⟩,⟨(R u71 Z362 71),Z1182,(R u37 Z2290 37),Z3854⟩,⟨Z575,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2483,Z3977⟩,⟨Z764,Z1831,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4085⟩⟩,⟨⟨Z158,Z1008,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3519⟩,⟨Z443,Z1210,(R Z2353 u62 62),Z3908⟩,⟨Z605,(R (R u30 Z1525 30) u62 62),(R u113 Z2623 113),Z3999⟩,⟨Z785,(R u37 Z1882 37),(R u57 Z3124 57),Z4116⟩⟩,⟨⟨Z288,Z1054,(R (R Z2219 u105 105) u123 123),Z3635⟩,⟨Z478,(R u30 Z1293 30),Z2377,Z3934⟩,⟨(R u30 Z671 30),(R u128 Z1642 128),(R u101 Z2729 101),Z4022⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),(R u128 (R u126 Z3303 126) 128),Z4144⟩⟩,⟨⟨(R u71 Z328 71),(R Z1123 u94 94),Z2262,Z3706⟩,⟨(R u27 Z509 27),Z1432,Z2421,Z3955⟩,⟨(R u7 Z716 7),Z1734,(R u56 Z2807 56),Z4058⟩,⟨(R u50 Z882 50),(R u37 (R u7 Z1973 7) 37),Z3353,(R u50 Z882 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z892,(R u101 (R u71 Z2000 71) 101),Z3385⟩,⟨Z334,(R u7 Z1135 7),Z2269,Z3752⟩,⟨(R (R Z545 u73 73) u91 91),Z1437,Z2444,Z3962⟩,⟨(R u71 Z740 71),Z1773,(R u56 Z2815 56),Z4067⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z947,(R u57 Z2080 57),Z3470⟩,⟨(R u71 Z368 71),Z1193,(R u101 Z2317 101),Z3895⟩,⟨Z587,(R u30 Z1503 30),(R u50 Z2560 50),Z3984⟩,⟨Z771,Z1852,(R u57 Z2928 57),Z4101⟩⟩,⟨⟨Z163,Z1019,(R (R Z2168 u105 105) u122 122),Z3546⟩,⟨Z451,Z1225,Z2362,Z3918⟩,⟨Z628,Z1595,Z2683,Z4006⟩,⟨Z798,(R u101 Z1892 101),Z3225,Z4123⟩⟩,⟨⟨(R u7 Z304 7),(R Z1072 u69 69),Z2251,Z3661⟩,⟨(R (R Z488 u66 66) u73 73),(R (R Z1335 u89 89) u94 94),Z2388,Z3941⟩,⟨Z687,(R u37 (R u1 Z1666 1) 37),(R u56 (R u50 Z2754 50) 56),Z4027⟩,⟨Z866,(R u101 Z1934 101),Z3319,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R Z914 u66 66) u114 114),(R u56 Z2025 56),Z3413⟩,⟨(R u7 Z340 7),(R u71 Z1163 71),Z2275,Z3756⟩,⟨Z551,(R Z1442 u91 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3968⟩,⟨(R u71 Z748 71),Z1799,(R Z2855 u120 120),Z4071⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z971,Z2124,Z3495⟩,⟨(R u1 Z389 1),(R u56 Z1198 56),Z2333,Z3899⟩,⟨Z593,(R u30 Z1512 30),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3989⟩,⟨Z775,Z1866,(R u128 Z3096 128),Z4106⟩⟩,⟨⟨Z186,Z1028,Z2188,Z3601⟩,⟨Z455,(R u57 Z1245 57),Z2368,Z3922⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1604 u91 91),(R (R Z2699 u114 114) u120 120),Z4010⟩,⟨Z811,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z4132⟩⟩,⟨⟨(R u7 Z315 7),(R u30 Z1087 30),Z2255,Z3668⟩,⟨Z494,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2398,Z3946⟩,⟨(R Z701 u94 94),(R u50 Z1724 50),(R u56 (R u50 Z2766 50) 56),Z4050⟩,⟨(R u50 Z873 50),(R u101 Z1939 101),Z3323,(R u50 Z873 50)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z921,(R u56 Z2031 56),Z3425⟩,⟨(R u7 Z344 7),(R u71 Z1172 71),(R u37 Z2284 37),Z3823⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 Z1457 30),(R u128 Z2473 128),Z3972⟩,⟨Z759,Z1818,(R u56 Z2869 56),Z4078⟩⟩,⟨⟨Z155,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3505⟩,⟨(R Z410 u137 137),(R u56 Z1202 56),Z2344,Z3903⟩,⟨Z597,(R (R u30 Z1522 30) u62 62),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3994⟩,⟨Z779,Z1870,(R u57 Z3117 57),Z4113⟩⟩,⟨⟨Z247,(R Z1046 u5 5),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3613⟩,⟨Z459,(R u57 Z1253 57),Z2373,Z3929⟩,⟨Z663,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u37 Z2714 37),Z4018⟩,⟨(R u65 Z840 65),(R u37 Z1908 37),(R u128 (R u126 Z3293 126) 128),Z4139⟩⟩,⟨⟨(R u71 Z321 71),Z1106,Z2259,Z3691⟩,⟨Z500,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2409,Z3951⟩,⟨Z705,(R u50 Z1728 50),(R u126 Z2799 126),Z4055⟩,⟨Z878,Z1958,Z3328,Z878⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u27 Z928 27),(R u57 Z2067 57),Z3445⟩,⟨(R u71 Z363 71),Z1183,(R u37 Z2291 37),Z3866⟩,⟨Z577,(R (R Z1497 u94 94) u125 125),(R u121 (R u113 Z2525 113) 121),Z3979⟩,⟨Z765,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4087⟩⟩,⟨⟨Z159,Z1011,(R (R Z2164 u105 105) u122 122),Z3521⟩,⟨Z444,Z1213,(R Z2354 u62 62),Z3909⟩,⟨Z609,(R (R u30 Z1526 30) u62 62),(R u113 Z2636 113),Z4001⟩,⟨Z790,(R u37 Z1885 37),(R Z3129 u62 62),Z4117⟩⟩,⟨⟨Z289,Z1056,(R (R Z2220 u105 105) u123 123),Z3639⟩,⟨Z479,(R u30 Z1294 30),Z2382,Z3937⟩,⟨(R Z674 u142 142),(R u128 Z1650 128),(R u113 (R u101 Z2732 101) 113),Z4023⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1913 37),(R u128 (R u126 Z3306 126) 128),Z4146⟩⟩,⟨⟨(R u71 Z330 71),(R Z1124 u94 94),Z2263,Z3742⟩,⟨(R u27 Z512 27),Z1433,Z2432,Z3957⟩,⟨(R u7 Z720 7),Z1749,(R u56 Z2808 56),Z4060⟩,⟨(R u50 Z883 50),(R u37 (R u7 Z1974 7) 37),Z3359,(R u50 Z883 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z895,Z2011,Z3386⟩,⟨(R u7 Z335 7),(R u7 Z1139 7),Z2270,Z3753⟩,⟨Z546,Z1438,Z2450,Z3964⟩,⟨(R u71 Z742 71),Z1787,Z2817,Z4068⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z964 u91 91),Z2086,Z3472⟩,⟨(R u71 Z369 71),Z1194,(R (R Z2325 u105 105) u125 125),Z3896⟩,⟨Z588,(R u30 Z1505 30),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3985⟩,⟨Z772,Z1853,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4103⟩⟩,⟨⟨Z164,Z1020,(R Z2169 u122 122),Z3551⟩,⟨Z452,(R u57 (R u27 Z1239 27) 57),(R u126 Z2365 126),Z3919⟩,⟨Z635,(R Z1600 u91 91),Z2693,Z4007⟩,⟨Z801,(R u101 Z1895 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4127⟩⟩,⟨⟨(R u7 Z305 7),Z1076,Z2252,Z3663⟩,⟨(R (R Z490 u66 66) u73 73),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2389,Z3942⟩,⟨Z689,(R u37 (R u1 Z1672 1) 37),(R u56 Z2757 56),Z4029⟩,⟨(R u50 Z868 50),(R u101 Z1936 101),Z3320,Z4161⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z917,(R u56 Z2028 56),Z3415⟩,⟨(R u7 Z341 7),(R u71 Z1167 71),Z2276,Z3757⟩,⟨Z557,(R Z1445 u91 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3969⟩,⟨(R u71 Z749 71),(R Z1813 u97 97),(R Z2856 u120 120),Z4072⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z973,Z2126,Z3496⟩,⟨(R u1 Z392 1),Z1199,Z2336,Z3900⟩,⟨Z594,(R u30 Z1514 30),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3990⟩,⟨Z776,Z1867,(R u128 Z3097 128),Z4107⟩⟩,⟨⟨Z187,Z1032,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3602⟩,⟨Z456,(R u57 (R u27 Z1248 27) 57),(R u126 Z2369 126),Z3924⟩,⟨(R (R Z651 u69 69) u73 73),(R Z1605 u91 91),Z2700,Z4012⟩,⟨(R u1 Z814 1),Z1905,(R u128 Z3247 128),Z4133⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1091 30),Z2256,Z3670⟩,⟨(R u27 Z496 27),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2401,Z3948⟩,⟨(R Z702 u94 94),Z1725,(R u56 Z2769 56),Z4051⟩,⟨Z875,(R u101 Z1940 101),Z3324,Z875⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u27 Z922 27),Z2033,Z3427⟩,⟨(R Z360 u136 136),(R u71 Z1174 71),(R u37 Z2285 37),Z3824⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1473 u31 31) u157 157),(R u128 Z2480 128),Z3973⟩,⟨Z761,Z1819,(R u56 Z2875 56),Z4079⟩⟩,⟨⟨Z156,(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3506⟩,⟨Z440,Z1203,Z2347,Z3904⟩,⟨Z598,(R (R u30 Z1523 30) u62 62),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3996⟩,⟨Z780,(R u37 Z1875 37),(R u57 Z3118 57),Z4114⟩⟩,⟨⟨(R Z270 u5 5),(R Z1047 u5 5),(R (R Z2217 u105 105) u123 123),Z3632⟩,⟨Z460,(R u57 Z1254 57),(R u126 Z2374 126),Z3930⟩,⟨(R u30 Z664 30),(R u128 Z1639 128),(R u37 Z2716 37),Z4019⟩,⟨(R u65 Z843 65),(R u37 Z1909 37),(R u128 (R u126 Z3294 126) 128),Z4140⟩⟩,⟨⟨(R u71 Z322 71),Z1112,Z2260,Z3696⟩,⟨(R u27 Z503 27),(R (R (R (R u27 Z1367 27) u31 31) u59 59) u155 155),Z2412,Z3952⟩,⟨(R u7 Z710 7),(R u50 Z1729 50),(R (R Z2802 u114 114) u120 120),Z4056⟩,⟨(R u50 Z879 50),(R u37 (R u7 Z1962 7) 37),Z3351,(R u50 Z879 50)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u27 Z932 27),(R u57 Z2070 57),Z3446⟩,⟨(R u71 Z365 71),(R u56 Z1186 56),(R Z2299 u173 173),Z3868⟩,⟨Z580,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u121 (R u113 Z2529 113) 121),Z3980⟩,⟨Z768,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4089⟩⟩,⟨⟨Z160,Z1014,(R Z2165 u105 105),Z3522⟩,⟨Z446,Z1219,Z2356,Z3910⟩,⟨(R Z621 u5 5),Z1581,(R Z2645 u123 123),Z4002⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),(R u128 (R u126 Z3198 126) 128),Z4118⟩⟩,⟨⟨Z293,Z1058,(R Z2221 u123 123),Z3644⟩,⟨Z482,(R u30 Z1305 30),Z2383,Z3938⟩,⟨Z679,(R u128 Z1651 128),(R u101 Z2736 101),Z4024⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z1931 u166 166),(R u128 (R Z3315 u120 120) 128),Z4148⟩⟩,⟨⟨(R u71 Z331 71),(R Z1127 u94 94),Z2264,Z3743⟩,⟨Z515,Z1434,Z2435,Z3959⟩,⟨(R u7 Z723 7),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u56 Z2810 56),Z4062⟩,⟨(R u50 Z884 50),(R u101 (R u71 Z1988 71) 101),Z3372,(R u50 Z884 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z901,Z2022,Z3388⟩,⟨(R u7 Z338 7),(R u7 Z1145 7),Z2272,Z3754⟩,⟨Z547,Z1439,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3965⟩,⟨(R u71 Z745 71),Z1788,Z2821,Z4069⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z969 u91 91),Z2117,Z3475⟩,⟨(R u71 Z370 71),(R u56 Z1195 56),Z2329,Z3897⟩,⟨Z590,(R u30 Z1506 30),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3987⟩,⟨Z773,Z1861,Z3052,Z4104⟩⟩,⟨⟨Z184,Z1021,Z2170,Z3598⟩,⟨Z453,(R u57 Z1242 57),Z2366,Z3920⟩,⟨Z641,(R Z1601 u91 91),(R (R Z2694 u114 114) u120 120),Z4008⟩,⟨Z808,(R u101 Z1896 101),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z4130⟩⟩,⟨⟨(R u7 Z311 7),(R u30 Z1078 30),Z2253,Z3665⟩,⟨(R (R Z491 u66 66) u73 73),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2392,Z3944⟩,⟨Z691,(R u37 (R u1 Z1677 1) 37),(R u50 Z2760 50),Z4031⟩,⟨Z869,(R u101 Z1937 101),Z3321,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z918,Z2029,Z3417⟩,⟨(R u7 Z342 7),(R u71 Z1169 71),(R u37 Z2278 37),Z3820⟩,⟨(R (R Z567 u28 28) u140 140),Z1447,(R u128 Z2464 128),Z3970⟩,⟨(R u71 Z751 71),(R Z1814 u97 97),(R u56 Z2862 56),Z4074⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z982,Z2135,Z3500⟩,⟨(R u1 Z398 1),(R u56 Z1200 56),Z2340,Z3901⟩,⟨Z595,(R u30 Z1517 30),Z2594,Z3991⟩,⟨Z777,Z1868,(R (R Z3102 u122 122) u123 123),Z4109⟩⟩,⟨⟨(R Z188 u66 66),Z1041,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3603⟩,⟨Z457,(R u57 (R u27 Z1250 27) 57),(R u126 Z2371 126),Z3925⟩,⟨Z652,Z1606,(R u37 Z2703 37),Z4014⟩,⟨(R u1 Z823 1),(R u37 Z1906 37),(R (R Z3263 u123 123) u125 125),Z4135⟩⟩,⟨⟨(R u71 Z319 71),(R u30 Z1094 30),Z2257,Z3689⟩,⟨Z497,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2404,Z3949⟩,⟨(R Z703 u94 94),(R u50 Z1726 50),(R u50 Z2772 50),Z4053⟩,⟨Z876,(R u101 Z1941 101),Z3325,Z876⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z924,Z2050,Z3430⟩,⟨(R u71 Z361 71),(R u71 Z1175 71),(R u37 Z2287 37),Z3825⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u128 Z2481 128),Z3975⟩,⟨Z762,Z1822,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4082⟩⟩,⟨⟨Z157,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R Z2142 u58 58) u170 170),Z3517⟩,⟨Z441,Z1209,Z2351,Z3907⟩,⟨Z599,(R (R u30 Z1524 30) u62 62),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3998⟩,⟨Z782,(R u37 Z1876 37),(R u57 Z3123 57),Z4115⟩⟩,⟨⟨Z287,Z1051,(R Z2218 u105 105),Z3633⟩,⟨Z461,Z1288,(R u126 Z2375 126),Z3933⟩,⟨(R u30 Z668 30),(R u128 Z1641 128),(R (R Z2722 u49 49) u181 181),Z4020⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1910 37),(R u128 (R u126 Z3302 126) 128),Z4142⟩⟩,⟨⟨(R u71 Z327 71),Z1121,Z2261,Z3703⟩,⟨(R u27 Z505 27),Z1431,Z2420,Z3953⟩,⟨(R u7 Z714 7),(R u50 Z1732 50),Z2806,Z4057⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1971 7) 37),Z3352,(R u50 Z880 50)⟩⟩⟩,⟨⟨⟨Z88,(R u27 Z935 27),(R u57 Z2074 57),Z3449⟩,⟨(R u71 Z366 71),(R u56 Z1189 56),(R u101 Z2304 101),Z3870⟩,⟨Z584,(R u30 Z1501 30),(R u121 (R u113 Z2532 113) 121),Z3981⟩,⟨Z769,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2924 57),Z4093⟩⟩,⟨⟨Z161,Z1017,(R (R Z2166 u105 105) u122 122),Z3524⟩,⟨Z447,Z1220,(R u126 Z2358 126),Z3913⟩,⟨(R Z623 u5 5),Z1582,Z2681,Z4003⟩,⟨Z796,(R u101 Z1889 101),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),Z4119⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1060,(R (R Z2222 u105 105) u123 123),Z3645⟩,⟨Z485,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2385,Z3939⟩,⟨Z683,(R u128 Z1652 128),(R u113 (R u101 Z2745 101) 113),Z4025⟩,⟨Z864,(R u101 Z1932 101),Z3317,Z4150⟩⟩,⟨⟨(R u71 Z332 71),(R Z1128 u94 94),Z2265,Z3745⟩,⟨Z526,Z1435,Z2437,Z3960⟩,⟨(R (R Z728 u31 31) u143 143),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u56 Z2811 56),Z4064⟩,⟨Z885,(R u101 (R u71 Z1997 71) 101),Z3382,Z885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294978 ok2294978)
