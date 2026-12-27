import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s2288038 : Store4 := (node (node (node (node (node (lf 286725) (lf 101716168335525) (lf 1761367) (lf 3227943)) (node (lf 1216014783430770704) (lf 106114751783081) (lf 15101321425) (lf 92369177608216)) (node (lf 100615582834835) (lf 69823216672799) (lf 7584194667) (lf 15436513382)) (node (lf 12953297041) (lf 7969930299079227113608) (lf 8523800663) (lf 12953297041))) (node (node (lf 2483200005) (lf 11745468587) (lf 119311441764553) (lf 3350935)) (node (lf 1187977) (lf 1378131176212152338) (lf 61029808365639) (lf 11544002588)) (node (lf 10268893321) (lf 140200551833759) (lf 69826438324327) (lf 117660629778496)) (node (lf 11476967587) (lf 1679437) (lf 69827243663423) (lf 11476967587))) (node (node (lf 13745036271621) (lf 1062946280693907596) (lf 745557) (lf 3260753)) (node (lf 1220629) (lf 105015642742935) (lf 7047274537) (lf 100066832859176)) (node (lf 4093878293) (lf 4899512325) (lf 62129856946257) (lf 116561655005256)) (node (lf 1368103) (lf 1695943) (lf 141303419248833) (lf 1368103))) (node (node (lf 7379382255801213173892) (lf 8781505959783715651750) (lf 69825364451415) (lf 11275395112)) (node (lf 117110136316053) (lf 864792845495894168) (lf 132506789404841) (lf 1695916)) (node (lf 1564831) (lf 1468229559387799623) (lf 974931) (lf 123159530176596)) (node (lf 127005875298467) (lf 123709085524113) (lf 3211529) (lf 127005875298467)))) (node (node (node (lf 1204357) (lf 101716168335497) (lf 531476438915366934) (lf 3326251)) (node (lf 1695889) (lf 97318390276241) (lf 843875) (lf 105563317338136)) (node (lf 118209782145171) (lf 12953575583) (lf 7584194637) (lf 13087719478)) (node (lf 15100747921) (lf 8560262142083443753096) (lf 7986667575) (lf 15100747921))) (node (node (lf 10000343173) (lf 15772016811) (lf 119311441666201) (lf 3162439)) (node (lf 14027202705) (lf 101167217803412) (lf 4353900032388126785574) (lf 13087506460)) (node (lf 12416393353) (lf 35738289143856) (lf 110621361578709332567638062) (lf 139650862661696)) (node (lf 2751766563) (lf 14027432133) (lf 572024230804963390) (lf 2751766563))) (node (node (lf 40133852274697) (lf 3288719399) (lf 6510256157) (lf 3277149)) (node (lf 10182981046450943836164) (lf 101167352037526) (lf 7047274537) (lf 13892911144)) (node (lf 86322065875085) (lf 117111747322053) (lf 508967238281003056) (lf 14227767375)) (node (lf 56628003282983) (lf 53331750395977) (lf 141303352131776) (lf 56628003282983))) (node (node (lf 95118293082253) (lf 62126769446959) (lf 105785658228184424664121374) (lf 12886007872)) (node (lf 117110136283269) (lf 1556634) (lf 131957033582760) (lf 15436447846)) (node (lf 14966579355) (lf 8486466157489704943750) (lf 1007667) (lf 123159664394326)) (node (lf 8486322024707362447494) (lf 8855446076609906966672) (lf 3244303) (lf 8486322024707362447494)))) (node (node (node (lf 1335443) (lf 8560081976655523119240) (lf 122609976533143) (lf 3277107)) (node (lf 1695919) (lf 132503030833297) (lf 7181459491) (lf 13892780056)) (node (lf 7896026205551489900678) (lf 140200686117039) (lf 131957302051020) (lf 117659958689846)) (node (lf 1008911880251703440) (lf 1486246157188972620) (lf 8523833451) (lf 1008911880251703440))) (node (node (lf 13221666949) (lf 130304007577771) (lf 123709622395033) (lf 3162443)) (node (lf 5570207763) (lf 34638307581975) (lf 1071984270166769830) (lf 116558702215196)) (node (lf 10671595675) (lf 17248559289) (lf 140203907735783) (lf 14228676692)) (node (lf 99517145063587) (lf 15906480269) (lf 140203773386943) (lf 99517145063587))) (node (node (lf 92918464454789) (lf 7449468967) (lf 696349) (lf 3211631)) (node (lf 99516339626131) (lf 101717107974297) (lf 7584161833) (lf 131952670539816)) (node (lf 2080595991) (lf 954875284611965122) (lf 9445818464107210014928) (lf 15033172047)) (node (lf 10846928735012546469922) (lf 53331750363153) (lf 3227907) (lf 10846928735012546469922))) (node (node (lf 112711552835717) (lf 62126769446929) (lf 140202833862871) (lf 1695879)) (node (lf 47830433718291) (lf 173727132655644) (lf 7449976939) (lf 12886376512)) (node (lf 12953313437) (lf 44535120437257) (lf 549504032302579762) (lf 126458870415456)) (node (lf 22542605918217) (lf 5839151123) (lf 3277077) (lf 22542605918217)))) (node (node (node (lf 1089541) (lf 1400875) (lf 118761685827734) (lf 3277117)) (node (lf 5435957257) (lf 132504104607889) (lf 57181181870116) (lf 126454038577176)) (node (lf 13745371906056) (lf 17114325175) (lf 69826572574827) (lf 109964048269376)) (node (lf 3422855203) (lf 1925327) (lf 892989) (lf 3422855203))) (node (node (lf 1237127) (lf 130303739076749) (lf 14967070875) (lf 3293515)) (node (lf 10134659219) (lf 531454995955236886) (lf 1908841) (lf 131951865233436)) (node (lf 14698143899) (lf 1613893) (lf 9372026984762366017742) (lf 16107724912)) (node (lf 99517145063557) (lf 647239) (lf 1153061708313116862) (lf 99517145063557))) (node (node (lf 92919001391241) (lf 12819226795) (lf 69825498701915) (lf 3187075)) (node (lf 99516339658901) (lf 106115288703129) (lf 7584161865) (lf 12886310976)) (node (lf 6375858207) (lf 1630279) (lf 9445818464106941382832) (lf 16107823216)) (node (lf 127004935774371) (lf 114912724066449) (lf 3293443) (lf 127004935774371))) (node (node (lf 647185) (lf 11216124835161333678096) (lf 6510338129) (lf 15436144742)) (node (lf 47832446984211) (lf 69823350956087) (lf 15906726059) (lf 1695924)) (node (lf 15101075615) (lf 468418346611163144) (lf 974951) (lf 15101075615)) (node (lf 468400752277372964) (lf 5704933397) (lf 3227941) (lf 468400752277372964))))) (node (node (node (node (lf 286739) (lf 92919941079177) (lf 47834326425623) (lf 3326247)) (node (lf 1187975) (lf 132503030849705) (lf 17248821471) (lf 11543969816)) (node (lf 118207768879251) (lf 11732696719070564040734) (lf 7584194667) (lf 16107602032)) (node (lf 15100780689) (lf 8560226109437932765320) (lf 8523800631) (lf 15100780689))) (node (node (lf 4630683653) (lf 11611234467) (lf 119311441764505) (lf 3178821)) (node (lf 14026940553) (lf 101716973625493) (lf 61029808136231) (lf 12080873500)) (node (lf 12416393367) (lf 9371810785588483047582) (lf 69826438324271) (lf 123158187999296)) (node (lf 11476983971) (lf 663629) (lf 69826438225983) (lf 11476983971))) (node (node (lf 22541666164741) (lf 1062944631225090188) (lf 745501) (lf 3227987)) (node (lf 15944596496403) (lf 855785096552431766) (lf 7584161895) (lf 105564391079976)) (node (lf 270231922305826828) (lf 5704884293) (lf 62129856946225) (lf 123158724870216)) (node (lf 30239321546787) (lf 1827023) (lf 141304291786976) (lf 30239321546787))) (node (node (lf 7379454317793767399558) (lf 1450033) (lf 69825364451359) (lf 1409159)) (node (lf 99516339626117) (lf 864792845361676440) (lf 128108608430249) (lf 14228488276)) (node (lf 1826975) (lf 127008023060679) (lf 974899) (lf 126458065109076)) (node (lf 127005875364007) (lf 132505178546321) (lf 3326217) (lf 127005875364007)))) (node (node (node (lf 1597573) (lf 128105521225897) (lf 531472590289027094) (lf 3178801)) (node (lf 1302663) (lf 132503030833321) (lf 876643) (lf 13087473688)) (node (lf 118209782210711) (lf 17114341567) (lf 893005) (lf 12214460470)) (node (lf 15101075609) (lf 647245) (lf 1040507) (lf 15101075609))) (node (node (lf 13221568645) (lf 15771984035) (lf 123709622493385) (lf 3211591)) (node (lf 1204243) (lf 1499191) (lf 4353927053985891008550) (lf 109961632350236)) (node (lf 14564139161) (lf 4362584124) (lf 110621361574202983892762670) (lf 13423370312)) (node (lf 2751766533) (lf 15906513101) (lf 572024230268092478) (lf 2751766533))) (node (node (lf 40134926016521) (lf 4228259887) (lf 794701) (lf 3211615)) (node (lf 86321931657363) (lf 104465886920854) (lf 57731273269289) (lf 116559507521576)) (node (lf 10537312397) (lf 112713432342661) (lf 508967238012370992) (lf 14228774996)) (node (lf 56628540153895) (lf 62127843418185) (lf 3162371) (lf 56628540153895))) (node (node (lf 112710479126669) (lf 35737416572945) (lf 123710025195735) (lf 1597575)) (node (lf 7822122132367603810436) (lf 12752076954) (lf 128108541313192) (lf 16107536496)) (node (lf 12819095703) (lf 1646665) (lf 811091) (lf 126458199326806)) (node (lf 8486322024707295297670) (lf 5839167571) (lf 3260687) (lf 8486322024707295297670)))) (node (node (node (lf 1597587) (lf 8560118005452542083208) (lf 122060287959238) (lf 3309875)) (node (lf 927837191354318982) (lf 106114751733905) (lf 7315431461) (lf 116558433779736)) (node (lf 1253401) (lf 140200686117023) (lf 130307833036972) (lf 123157516910646)) (node (lf 1335331) (lf 1695949) (lf 8523833435) (lf 1335331))) (node (node (lf 13221798021) (lf 95119232770189) (lf 1008925627905638600) (lf 3195211)) (node (lf 3422740499) (lf 279253416822489110) (lf 127558852591782) (lf 117658213859356)) (node (lf 10537361555) (lf 1153027620231119024) (lf 132507192058031) (lf 14362894422)) (node (lf 99517413499043) (lf 1062963875027648652) (lf 140754603065566) (lf 99517413499043))) (node (node (lf 110510650499205) (lf 7449600047) (lf 630813) (lf 3285391)) (node (lf 117108525670547) (lf 106115288719529) (lf 860233) (lf 139649252048936)) (node (lf 6375596059) (lf 918844288368394372) (lf 9445818464107210014896) (lf 15034081376)) (node (lf 10847144907794660253730) (lf 62128917192721) (lf 3252619) (lf 10847144907794660253730))) (node (node (lf 112711552966797) (lf 11215908654132681310224) (lf 123710025162911) (lf 14228185172)) (node (lf 30238650343447) (lf 1564735) (lf 7449960547) (lf 1597620)) (node (lf 15100797085) (lf 468418346611163204) (lf 1745077) (lf 131956428636256)) (node (lf 26940786663433) (lf 12470404365078758055954) (lf 3211543) (lf 26940786663433)))) (node (node (node (lf 2483101701) (lf 163830319898658) (lf 999917878962077846) (lf 3326269)) (node (lf 5436219409) (lf 8855301943827497287824) (lf 59380205125668) (lf 131951596797976)) (node (lf 1677901832) (lf 17114325167) (lf 62129856929839) (lf 12885549120)) (node (lf 6644097059) (lf 1794243) (lf 8188166204) (lf 6644097059))) (node (node (lf 1368199) (lf 792728653582860428) (lf 14899962010) (lf 3342667)) (node (lf 10403094675) (lf 531458844581478422) (lf 7584161895) (lf 139648446742556)) (node (lf 14698111123) (lf 5167980613) (lf 8855513644349823500462) (lf 17047249022)) (node (lf 99517413499013) (lf 778319) (lf 140203706269886) (lf 99517413499013))) (node (node (lf 110512261177481) (lf 16040452267) (lf 69825498701911) (lf 3219847)) (node (lf 117108525703317) (lf 101716973658265) (lf 7584161833) (lf 1597612)) (node (lf 423372451913875478) (lf 56630687899719) (lf 9445818463007429755056) (lf 17046683727)) (node (lf 100617059377319) (lf 132506252353741) (lf 3326211) (lf 100617059377319))) (node (node (lf 385055) (lf 97318524526761) (lf 6510329936) (lf 16107233392)) (node (lf 47832447049751) (lf 69823350956079) (lf 16040943787) (lf 14228553812)) (node (lf 10537345169) (lf 468418346611146760) (lf 974935) (lf 10537345169)) (node (lf 468396903785332744) (lf 5704818709) (lf 3309861) (lf 468396903785332744))))) (node (node (node (node (lf 141839281831940) (lf 128104447402149) (lf 52232641372183) (lf 3260715)) (node (lf 1302673) (lf 132504104607919) (lf 17248821465) (lf 12080840728)) (node (lf 100615985504407) (lf 12953575607) (lf 893035) (lf 17047126142)) (node (lf 15101075613) (lf 8560262138234951729288) (lf 7986798679) (lf 15101075613))) (node (node (lf 4630814725) (lf 15772000427) (lf 123709622509769) (lf 3195205)) (node (lf 1450129) (lf 12416622757) (lf 4353927054535982596166) (lf 100066027552796)) (node (lf 14563877015) (lf 1581121) (lf 69826438291503) (lf 126456722931776)) (node (lf 93469629776035) (lf 630853) (lf 572024230805094494) (lf 93469629776035))) (node (node (lf 40133852209157) (lf 1062946280693858444) (lf 6510256205) (lf 3277139)) (node (lf 46730922074131) (lf 104465954168998) (lf 62129454243913) (lf 13087604776)) (node (lf 10537361557) (lf 5704818693) (lf 62129722499121) (lf 126457259802696)) (node (lf 56627600613411) (lf 1958095) (lf 141304291786944) (lf 56627600613411))) (node (node (lf 1155085) (lf 35737416622121) (lf 69825364418591) (lf 1474695)) (node (lf 117108525670533) (lf 12819194011) (lf 132506789159081) (lf 14362706006)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 1007715) (lf 131955623329876)) (node (lf 6715398561535624495238) (lf 132506252353681) (lf 3162383) (lf 6715398561535624495238)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 531476438915268630) (lf 3211569)) (node (lf 1433735) (lf 106114751766673) (lf 811043) (lf 109961363914776)) (node (lf 6715326495144419672198) (lf 106115691372719) (lf 132507057873069) (lf 13893025846)) (node (lf 15101075601) (lf 745551) (lf 1007723) (lf 15101075601))) (node (node (lf 10000375941) (lf 1053937981860438178) (lf 123709622493337) (lf 3227975)) (node (lf 1543675923) (lf 34638307680279) (lf 130857454854342) (lf 10469629980)) (node (lf 7969822186296669536392) (lf 4362584112) (lf 132507192090855) (lf 1597519)) (node (lf 1315073083908046852) (lf 15906480325) (lf 572022031244836926) (lf 1315073083908046852))) (node (node (lf 40134926082057) (lf 7449485359) (lf 794653) (lf 3277151)) (node (lf 99516071190675) (lf 106115288719541) (lf 925801) (lf 123156577386536)) (node (lf 86321998758028) (lf 117111478853765) (lf 508966138500743216) (lf 14362001487)) (node (lf 56628540137507) (lf 62128917192781) (lf 3187075) (lf 56628540137507))) (node (node (lf 112711552868493) (lf 62126769446953) (lf 140202833862875) (lf 13422878792)) (node (lf 1237015) (lf 1392794) (lf 131957033337000) (lf 17047060606)) (node (lf 14966579351) (lf 40136939708425) (lf 811059) (lf 131955757547606)) (node (lf 1384489) (lf 5704933395) (lf 3293455) (lf 1384489)))) (node (node (node (lf 1597603) (lf 8560118009301034123400) (lf 999917878962077846) (lf 3195197)) (node (lf 1187857) (lf 132504104607913) (lf 59380608024644) (lf 117657945423896)) (node (lf 13745439023113) (lf 12819292335) (lf 1957999) (lf 131953610063926)) (node (lf 2617548835) (lf 1679555) (lf 1007725) (lf 2617548835))) (node (node (lf 7231862348606289805445) (lf 130303739125925) (lf 977398781112287384) (lf 3244363)) (node (lf 5570224147) (lf 531458844581576742) (lf 1071984270166769830) (lf 123155772080156)) (node (lf 14698127515) (lf 1614019) (lf 140203907735727) (lf 15033983072)) (node (lf 99517413531813) (lf 1695823) (lf 140754603065534) (lf 99517413531813))) (node (node (lf 92919001325701) (lf 12819243183) (lf 12839366270349736509468) (lf 3309935)) (node (lf 117110136283283) (lf 101717107875993) (lf 860201) (lf 1474732)) (node (lf 4228112407) (lf 954873085387358340) (lf 8892402629997261095088) (lf 15436734566)) (node (lf 10847144912193109418018) (lf 101553310987325458780586000) (lf 3260675) (lf 10847144912193109418018))) (node (node (lf 918820095555379332) (lf 11216124835161333678120) (lf 9371954918371161129118) (lf 14362402902)) (node (lf 47830836387863) (lf 35738356211759) (lf 4501501009324950700074) (lf 13423247432)) (node (lf 12953313433) (lf 360328107062231048) (lf 1736884) (lf 139653010145376)) (node (lf 26940786647049) (lf 1744981) (lf 3227927) (lf 26940786647049)))) (node (node (node (lf 4630585349) (lf 163834346455083) (lf 122060220711062) (lf 3211583)) (node (lf 360314359609655304) (lf 3691405347) (lf 59380607778852) (lf 139648178307096)) (node (lf 1677885448) (lf 17114325151) (lf 69826572574823) (lf 13893107776)) (node (lf 3615787041520735256611) (lf 1925315) (lf 2089087) (lf 3615787041520735256611))) (node (node (lf 1630343) (lf 1062946280693907620) (lf 6510305365) (lf 3178833)) (node (lf 10403111059) (lf 105015777091751) (lf 860263) (lf 11544100904)) (node (lf 981871590655615122) (lf 42336097181701) (lf 9372022478413690945710) (lf 13422420040)) (node (lf 774711505958748292) (lf 909391) (lf 141304358904033) (lf 774711505958748292))) (node (node (lf 110512261243017) (lf 12819226791) (lf 53332690001951) (lf 10201653272)) (node (lf 99516071190661) (lf 106115288604825) (lf 7047028777) (lf 13423181896)) (node (lf 1302683) (lf 1468220762757857351) (lf 1007735) (lf 17047347326)) (node (lf 127005338443943) (lf 132505178579089) (lf 3350935) (lf 127005338443943))) (node (node (lf 647199) (lf 106114751783085) (lf 141302345490649) (lf 17046757502)) (node (lf 10256777031044749778962) (lf 69823350956063) (lf 130857723322538) (lf 14362771542)) (node (lf 12953297049) (lf 128107668906183) (lf 974903) (lf 12953297049)) (node (lf 468400752277372936) (lf 46734747664404) (lf 3326245) (lf 468400752277372936))))) (node (node (node (node (lf 1106053) (lf 101716705222823) (lf 531476438915366982) (lf 3309867)) (node (lf 1433745) (lf 106114751766697) (lf 1153045214564909264) (lf 100065759117336)) (node (lf 118209782161559) (lf 12953575599) (lf 925805) (lf 105565330604086)) (node (lf 12953264273) (lf 8560262142083443769480) (lf 7986798647) (lf 12953264273))) (node (node (lf 9463472261) (lf 11745452195) (lf 123709622509721) (lf 3227973)) (node (lf 1712273) (lf 12416622741) (lf 4353927054535982596134) (lf 105563585773596)) (node (lf 10268876937) (lf 35738356260913) (lf 110620845065368920025317422) (lf 131954281152576)) (node (lf 1351717) (lf 893005) (lf 572024230805094462) (lf 1351717))) (node (node (lf 22541666230281) (lf 1433647) (lf 794709) (lf 3342675)) (node (lf 46730922074117) (lf 104465954168982) (lf 7047274569) (lf 11274936360)) (node (lf 10537361549) (lf 11953868503918762827780) (lf 508967238281003088) (lf 131954818023496)) (node (lf 30239724216359) (lf 1712209) (lf 141304291655872) (lf 30239724216359))) (node (node (lf 95117487743109) (lf 62125695688745) (lf 105784551419033653416149022) (lf 12214919222)) (node (lf 117110136348821) (lf 1556650) (lf 131957033582792) (lf 15033794656)) (node (lf 12819095707) (lf 8486430125394151096454) (lf 1007699) (lf 139652204838996)) (node (lf 8486285992611741450374) (lf 8265082710607389065360) (lf 3211535) (lf 8486285992611741450374)))) (node (node (node (lf 1335431) (lf 8560118009301034123428) (lf 122610110881943) (lf 3326257)) (node (lf 1695903) (lf 132504104607917) (lf 6913024035) (lf 10201194520)) (node (lf 7895918115861830975622) (lf 106115691372703) (lf 132507057627309) (lf 116560447045686)) (node (lf 864778000343957648) (lf 876623) (lf 1007707) (lf 864778000343957648))) (node (node (lf 13221601413) (lf 97318390292621) (lf 119311307448473) (lf 3342663)) (node (lf 3422724115) (lf 30239992635415) (lf 130857454854310) (lf 13892812828)) (node (lf 1269787) (lf 4362567728) (lf 140203907735787) (lf 1695939)) (node (lf 95119098552483) (lf 13758931085) (lf 141304358887647) (lf 95119098552483))) (node (node (lf 9740205152083120300036) (lf 4228243495) (lf 696397) (lf 3318163)) (node (lf 117108257235091) (lf 101717107974313) (lf 7584161865) (lf 126455112319016)) (node (lf 1302559) (lf 117111747289221) (lf 141303419347177) (lf 14362992726)) (node (lf 56628540203047) (lf 62128917192777) (lf 3195139) (lf 56628540203047))) (node (node (lf 95118293049477) (lf 62125695639569) (lf 123710025195679) (lf 1105999)) (node (lf 30238247673875) (lf 4362575901) (lf 1925227) (lf 12215287862)) (node (lf 10671595673) (lf 57729259986953) (lf 679987) (lf 139652339056726)) (node (lf 26940786663461) (lf 6107619411) (lf 3326223) (lf 26940786663461)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034107016) (lf 122060287959190) (lf 3244349)) (node (lf 3288473609) (lf 132503030800529) (lf 59380608024612) (lf 123155503644696)) (node (lf 1677901844) (lf 12819292319) (lf 62129856929895) (lf 13087801408)) (node (lf 2885984291) (lf 1794255) (lf 1007677) (lf 2885984291))) (node (node (lf 1122439) (lf 130303739125901) (lf 778331) (lf 3260747)) (node (lf 3025491222364862709779) (lf 531458844581576726) (lf 130857387475110) (lf 126454307012636)) (node (lf 10671579283) (lf 1630403) (lf 140203773485287) (lf 15436636262)) (node (lf 95119098552453) (lf 663631) (lf 140754602934462) (lf 95119098552453))) (node (node (lf 110511187370117) (lf 11745452199) (lf 1826911) (lf 3252619)) (node (lf 86321931657349) (lf 106115288703145) (lf 7047028777) (lf 12215222326)) (node (lf 6375596055) (lf 954875284410613892) (lf 9445818464107209818288) (lf 16107044943)) (node (lf 100616656707747) (lf 101553901283135817486237712) (lf 3285391) (lf 100616656707747))) (node (node (lf 253969) (lf 11216124826914795094032) (lf 1843297) (lf 15033491552)) (node (lf 47832447000599) (lf 35738356211743) (lf 16040960235) (lf 1474639)) (node (lf 15100797081) (lf 468414498119122952) (lf 1040503) (lf 131956831289446)) (node (lf 57727649128457) (lf 5704933445) (lf 3277079) (lf 57727649128457)))) (node (node (node (lf 1409392645) (lf 96218878664867) (lf 123709622509781) (lf 3277119)) (node (lf 1187981) (lf 3691405331) (lf 1892455) (lf 92369446043676)) (node (lf 84122774184073) (lf 140200551833775) (lf 69826572574767) (lf 116561118134336)) (node (lf 11208532131) (lf 1053962173398220994) (lf 69827243663455) (lf 11208532131))) (node (node (lf 1122313) (lf 8707655931444491223180) (lf 794715) (lf 3244369)) (node (lf 84672462880915) (lf 105015777091735) (lf 7047274569) (lf 12080971816)) (node (lf 1286173) (lf 5704851525) (lf 1974385) (lf 13893173320)) (node (lf 810740302977712260) (lf 1712335) (lf 141304358772929) (lf 810740302977712260))) (node (node (lf 6198790635083801870468) (lf 16040583343) (lf 69825498701855) (lf 10470088732)) (node (lf 117108257235077) (lf 864792845495992472) (lf 132506789404873) (lf 1409103)) (node (lf 1302679) (lf 1468229558850879559) (lf 974947) (lf 117661971955796)) (node (lf 127005875314855) (lf 132506252353737) (lf 3178761) (lf 127005875314855))) (node (node (lf 647215) (lf 132503030849709) (lf 141302345490641) (lf 85772107743256)) (node (lf 10256777044239291965458) (lf 69823216672815) (lf 1941613) (lf 15033860192)) (node (lf 15100780697) (lf 8560262142083443769540) (lf 8523800679) (lf 15100780697)) (node (lf 468400752277356552) (lf 118761551593620) (lf 3211559) (lf 468400752277356552))))))
set_option maxRecDepth 524288 in
private def p2288038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c1cf401380260e7a00bc739002d1b6e39a80168d171a2c00b46c58e12005a354c717002d196e37980168cb31ccc00b46578e6e005a329c6a9002d193e39d80168c8f1b1400b46458db6005a321c72b002d190639780168c431cb400b439b8736005a19bc337002d0e561ca8016866b0cd400b45db8c42176a30dc6210c35183e310860e8c13188430446038c42180a2fec6210bf9178e31085e28723193c1c840818c9e0202002c64f0009175632985d48c73194c32043f38cae0fca300c6570c0117e632b85f88beb195c2fa462d8cae18b2314c65b0fc5173e32d85ce8c4b196c31246158cb618522f2c6590bc9184e32c862887e7190c1f946118c8e0fca2f6c64507e50e4631c83908543184c15045e98c220a82040c5ed010117962f280808bb317a404040058bb200122eac5d50009176e2ed80048f770b543e84633877a18ca1d4c7bb07510a662178298900312f440047fd866e1ff23d8c2d30f6114a61de852887af0edc1eb4527877a149a295c3bd0a55119e1dd846688d30eec23443d5876e0f52428c4e110a1229e18c85ba8c630f0c318405f806e017a030c03700c1018e01b806287cf0efc1f343e9877e0fa2087c039021d043601c810c822300e4088478f84ae1e3a0f4c03b03d1079e01d81e68a770f1429d41e5807607920f5c03b03d511d61e1847486a30cd41a84353866a0d4a1aac33506a914e61e2853886d30cdc1b44365866e0d9229ec3c50a790d9e19b836690ab096c42a4127806e049a3cdc0390f35229628e88a38912129a450c3eb01ee10222f5c5eb0101227e1f68570913b144412245cf8b9e001244dc0510419226619f8376912f14742d348958a8e153428c826f0f39224e28a84a691230cfc1b9488f867e127212ac0a504a922362b68496911704cc1744889852209fc049488784420b9a442c22305cd220e22b85a88c670e4429386330cb61942440c1050fb121fe22b841290fb00e401d82ca90f7041c20a4879812621de01c803b058521d618585b890e70c2c173487188ca11843ce486f896e1d52436c5a70a2a12da20dc363083517ae32985ea880b1014254486b89fe0912434c50f0aad0d5e19a835690cf197c0bf865c90cb00fc1c34863844a0b9a430c16b017d217e08184168fa30b1c16281050fa10c3e28a85a6861b0c3c186809290930f0442447ad807600f425a429385261eb2190c31f0642024a42ec3c5077e156242dc3eb081521661e7854c90af03b422b841690ab13ec116485384460692428c1dd0a6612ba427c58b0b5121360bd87ee8b9719642e5800490970d1c313c6570c4d212629884ac8f670b4c3d94127814200a40938060908f1f34195484585ae0aa231dc63b0721210e2b98766908303dc08d483f87a20de23dac2c9058e09743da483d8ae61c1241dc363095920e607980ef0ba5209e19f8826906f03dc2c482b68c1706043db428d86b612a213ec28d04fa024a139c2730c16020241ac0f7022d179e2f3808090670d6c418c489094920be040863d0cb21792416c1df058920ae0e08359096520a608482c88c6b18d41c8482789121252412c1070831208e19f84cf0939208624c856b07f9207e19f87a8903b041c163481b85e60b1240cc04d0239205e16a82c6902b0484106464983ae0b1231bc6490baf0e442eb863690270704254481180e609123c8c1770f21203e08382c88f1b161c3c6480d8b02162c3eb480b892e15942cd44cb8396132c0fd4809860a0ba230fc081060617ac329861e900f141c2cd463182c60e16052809285070a0c049429980ae0d341c2428585320a1404945cd8b9a18c41c8480587ea15d2401c51d08b616aa400c489092d1ffe13883d30a991ff61b484e306c91fee17484390b751fe62c5859a8fef025c19644f389e213cc24a47f587d610222d6c37701320dca2d5c5ad0aba16aa3f9c5630ad216a23f8c0690fdf1f8404987ed82621fae18b82e88fc308843f047e98a3a151a3f3c36308391f9609980be8fc718cc1c847e1862a0b9a3c1c31b0f051f7e23885b68fbb01cc11d47db84460bb23ecc317058d1ede18387b68faf116c2d447cb85d20bb40b087ca8fab0c6416347d386360b9a189c1db062a0b0a188c3110626024a0cfc215033e085a3e8c1db01251f3e111823c8f9b0bcc17447cb84b2024a3e4c2f90b4d1f1e0da828b042d1f1619082c68f870d8c20c47c183ae0b223dfc489097a12623dec0170f770cd419b83848f7308ec11e83b100e91ede18480928f67076c3d9425584aa1ed60b080928f670c3416147b18502076c10a47af877e0f041c347ad8502024a3d5c30b05d10ea61c3838507520d5a3d4c3eb07f91e9e14381b505ae08323d2c42f019e04b2237c46f08751cc639880168f470f7c1c347a18ce61d2c04946058ca618123cfc16902791e7604083910bce196c319479b82ca02f4086479984da1e5e28e85488f2b077c2594793834e085a3c8c1890125177e040804f0bca19642ef45ef8c5e177604085dd0bdd1e3e0d181ea8f1b072c15a478b86720ff23bdc5870ef51e2603482448f0f0b5c19945d3800a02042e7865b0bcd174600285d30ba11e1600283910ba2195c31a4783863a024a3c0c08104ee182e2f286590c151dfe0c1817301251df627081df04290e761ce80168ef7072c253856d05691de626684bd0eed) (ReplayFast.packedGroup 6 0x22be1dd88ae928b16144a24933877624ca3dac9b30f6920ce25d883292f3143c4bc48a1853e228244dc2891135209e25f88268f5f26643d7491389be25f2073c0e71225237e06c88de8fa31b843e846f3807a1bca1b4c03d06d10d9e01e836693a310c449849cf8346079a4e6c259064522e624484bf1171272e060812c93930894176441180ce00cc11a83b2881f10442078380928b251420549c7860a0b1244dc1b7113524ce22d84591265271607280d30cb50d9601e83649387076c18a82c4916312fc45849c1821210724dfc133029926f625f828d89120a324ddc33b06821e124dcc45b0fae159c20349b7859205ac16249b58b1616924d9c03900760b2218fc1db063e0b124d8c28900a206dc10b451b8a36102a4cac0bd132926be2bf82fb0a4a169a4d6c58b112d26ae28387f8935321542dd49a785e616a21abc3ad06ad253622d89a70a3a07044a649a78a3a16044cd49a5860a0cca4d1c5350b69268628384890976125a4cfc57f114926761e283c30b65266e24484bb094d26661c983bf0782263c1bf499780b6085a4cac165021d0df6257837d096d264e06d842f07fd26460f082c8931f00ac1ab473b8d5e1cea1c2c26d065105760ae8384896b138c1b184b4931b096412e81a49317004c00a83370cb211c420e8413084e04324b5c96b057126262c685050b35261e1fe856b092926160d1820c920f122c483498382021e924c0c107084610622e5c5cb0c460d1a4bfc15f025925de0c0897692fb14b441d497b852a0b5c1074979851620424bbc17101251f262c587c892eb1084209495d92ba166a4b9c4710b7a16ca4b8c09908f51f1608287c492df0d6c20345098516154a281c2710a12140a4b6c64b08d1174e0e381c30ba525ae0f8811892d315bc20549678a0a06a43c249658b0e03dc1ad885a92c7141c2a44961818a031c2e7495f92520ae24aec5650929256e283854c92b3057c163495785f60bf43ce495584d2140c3ce858d0b351fa628f85190f3913161e784c50fd1254e25d857f0a3a20c2452c4bb114920ce2c0851d1065254619c8494929f0f3c23d494d858a0bcc2d549498b2225224a5c3eb080d25262c9879c928f00fc131820c928b15ac25249438b2616924a0c1f5023924fe1ac840c8ac315bc2b08736927b0d6c252493b85f2225a49cc2f7065524de12b81a304590a0e14b8282926b070440d493386ba18b431a493187be0e22497c5690b4d24b616882c892570fbc1f8878481eb03d407885d292530a7414f85ce924f03dc15d486985220f744344925839607f2491c58b12430be42c185a8923f160422d85a4923b1a940718668923709b41974919888218ea481c8f91205245e17082a8922b1134358491381c6034432f491184a209340fc490f849a18ca486c48b0929146e2b584a884cf099c28d490b81a2038c310490986e61cf2483c635091a1742467c62911ca233c3ce49058916230c28c8267043613d2481c8ff0f3a240617e832a91ff099417d832891fb18d4316879d08ca0d7247dc3450356208247cc26b065d18de28c85a688ab18dc22a48f78d6a0344071867291eb01341bc48f3876e0ef42a348e3891a238a39bc2b50e6e0ada45fc8bf023523c602181ab03fd23be0ff819503f923b60ea81fc91d701cc1d9451b8a36152245fc8bf03f920be41783d48d171d2c34548e98af61fd2473c0ed058d239618082ff0bcd238e0d4849687a7055408b43cd8a9a0f341e985e691c307e400d81fc91bf0344071866c91bb123c25448db8086047246cc267049e094c0fc84930a91235e1db83bb08f523561d283fc88cf192c23348d384d60cb2468c157022d22d61de83bb0b490f362a68549079a22d2467c51f0b4d23361fe83450b9d232e19c8034919306ec15446018c020752463c1c11145231628e857f0b491406280848b092d230e28c85010a91230621284128d17002c34548bf838203b416547fd8e3a1ff239dc00b0e7522f617d82fd0bb117361eb85cd0c7921e637c887891771c3400a800b002619a245cc33f093122de28a854887930f441e488ae916b146431447d78b021f5a44bc57f112d22ce2c381cb098222c624484a8915f116422f879c915b011c08e48ab823a045c02388389153010c0fd48a187da03bc05b47d180161f4243cc0150026002c32d47fd802a004c00586628fc70d6420a47d180260054322478f84da0cb239dc0150026194a345c0150d151cde0e387368e73115c2db4737838620e22f7c3b90bde0d8239ac4d50d991cce034823a8e631d442e9450384d2140c3ce472f851209ec43c472d844606bc0eb81a48e5708dc11a80348e2f116422d863b0bae17b42ed848d0ae11c2628386d08db7166c22184530b1a18d2362c13b07351aa63a58223044a002c345c0130cbd19ee11082230c82024a33cc5d10a1618d20dfc2410476143400a800b037d19d62c488a0802f19ec00b46738cee1b6a336c65d0d1519a633386c48cc719a4354465b8cca196a32fc6730e61196633a86588caf19e432b46538cbe194a327c67d0c9d191e33086468c8b198c32246438cda190a379c3c10ff90e7e338839e8c4319bc3104337807a0cda335c03b0f1d0da61e0836886cb0f041b2436787820d9a320c6710c810d861dc836086bf0ee41af435d87720d721cfc66b073d005600a839e8017)) (q (ReplayFast.packedGroup 6 0xbcc33d806f048a098c19642bf8266222c15f80be8f4f002407082a901d306ec0d989f10c810386338808f01120344071867b0c8206cc06ac7a7048501863ac8009072e02241cc839312061b2427282cf12f61b840da82a9130a1cec228874b01c203a406a806100ea190410681a3047d26160da808901b2034407180610c82261411e47af8aee1ebc2de875c920721d42cd85730e9611043a985b90eba0e9c1da8505120516e60048759077e0f0c1e285bd0aae16e41318a0493e304cc4df89db84660bb24cec1cb056525ee14586e091cf06dc4f848498b322232422c1b510891ee60fe84df009a1cfa2e5c3c107861072201c4030951153e211841280c71c740318434846b06cc0dd86408463239c08b412793b61cfa031c759077e00241e285c1046a155a004c009024e1c743ac80630a9e07b427f85cb035206ac3dc8755046225ec3ae47b989720ed41cb83990726137c39f899d0eba1fe4177873b14361d2c50f833f089e11043a9890d130e18d42e8817f018a1a423d7c5771431172e25c88010eaa137c39f888f143908262238208824f0e5c1cc8393086a286c3a58451024d018e3ac80630b960efc1e28559046b0a3c37040638eb2018c3ae8231943e1d4c2de899c80c7002438e84d509fe0f041da83bf0b161be44718063091220044d7849503560ce450f85730ea61d2c41383fb0e7e1ebc212838308621d3c01f8691023222b407a406390921d52004c7590d921b8400482310eaa13fc40080630eb20a2c1e283bf046a1562031c0630d921d64370828b034e08ec00480890a9e084401387b905da04cc510c1a50c8121d61e183c50b16229c3ae4357834e2002004c7590dc21b2427f80090df20a2c1e283bf0ab2139439f84e10eaa209c104c5730e95002636487590dc2018c37c854f051606d41cb808f011208ec10487b9001204f41764209836a13fc1e083bf0ae601bc3a5835705da04cc0a4864105520764104875507062176413873e8f4f0524176466b85e62032118c4e112a9018e03186e0824f061439d406380c61d6409382308b97170421aca1f0ea508c6118885d14361d2c27f88270e7e1ebc242874b0663111c3a941278eb2018c27f854f024e1c7411a897b143108d61988758824f13fc11a82310a9e127c21a870d0cd6172c09386f88b971b240e587a70eba161c25c8489093e13ac1b584a71002125447181ab0b951e9e1e183c510e9172e0e585870a4a0e943d3869113fe172c50ac29f01de0ae24ffc3b507f622aa21ac3c3078a229c3ae8435066225ee364858b0972122424f83b5072e0e641df83c3072613ac2cd82ef14361cec3a589af100212544718a1f03560fec3a98487084a05fc3a78691115a27fa198c4e50e7e209c50e406387320e4c3ac87550a2608c419888490972137c2a784e100c610d638e830506660b3437c4063878a0f0c453875d09fe1fe439f822307820e5c0448399077e0e4c1778a1f14361cec3a9874b06a2121c19f817f086a261c03189c101821cac3204849878a0f0425643318e1a1d543ac84ff07320e4c28982350462285436484e1078a0efc2ac88490eba25540e083c10786288417c871d06621e9c10b8691007e25ea510c7f9072e0e641c98a1f0ea6170438e82ef0e76121415980ed07820f0c20a817f0e9e03dc3484a1f888e28763a58a1b8ae61be250ac3990726144c3ac82230e1a1d5427f809103da07944aa854f142a28664ce875c942b1d543ac895509be1cfc26a857d0b16285438e82f90b4e213c37c84370ae61d2c19f844f121a12543198a1784a2254a50ac3c107861e9c348804d12f7046c07680f7083a1d3a3d3c39707320e4c0c5817d0ea6113439d412792f621143d384e5024d284e4db89c30125097e3058575001e088c12f4a1189aa1b42369c4d50d7d1b3e36986cf0f2e1b42507c8890a1e090212fc1b3110a097c12a823a941b03641544a018ece13462238774857713440d5834514010ace15d85630565282e26a86ca9413160437e49538ada157c15a48bd92a623141ac887e8c03180445e425f84be2212429c1d910a5281e2b986be940b0bcc194460b8c1622124fec241047613fc3bbc1a7092d182e00789fd0446097c2b982550eee06fc30582f30d7e1c0c3c786f094071b34136877284bf088c00789fd00e601a400a87b70f060bb40b387ef0646263412f823909f91dde111800f035e1ccc176898d02ce024a0dfc2410a1e06fa25dc4bb098213443bb44bb8da212ec3674a018a0e12724ffc0f5022d20fe025883e93fb04d43ed48fb818e23ea4fdc61905e102de07880b693f303040d382a88aa70c1c17543ab8ab20eac2a949f7888e1c3a4fac4d313e70cfc4c349f180de09124f7c5a904a616924f6c1bb0dad27ae2b986ee93d3020432a49e7844208ea4f2c13505d1278e27c82e693c302b408d40ff8236047405680fe93bf17ac2fb80fe93bb26243fc850b087e1e724edc04d023527663f9878c90a706bc42949d78396161c026878d0576132c0fe829d035609ac132883893ab0894286852d09f9274e09a843a919f160c46749b9809220fa450c0c5114125561e083c509611c5e1dd871691e709c44aa48cf916a233a44ac8f3112923f61dd88fc91b3134446c43c987760f224ccc58113711fa61de87e8924f16244934871877621c24bec5810b49) (ReplayFast.packedGroup 6 0xcb4048847b04d61732444c2cb03460b9a426c2cb05ce095c0f34755819a03743314125824a213435a875510eb1144437c5730ec1213609287550ae6213242ec45b11d12136223891490370bbc19548098d6a1fc622887608fdf111c36547cb888e1ac2092c75505a204923ddc58b0b4d1ee644d865a8f6f077c40d87d68f6b113435347558eaa1bfa3d7c4470ecd1e9e22d894a8eab1d543c8c44d0d451e0e0d485d08eab111c38286fb084619ae36a80db0eaa0e6411a8039000e00ec32c866b05951dfe487832c8ebb27bc31985a48e9f26cc08c4125824a1d3a3acc0cb01ae19623aac1010fc91d4e0f1831505951d3e0bd82668e972824382471d8016005438e473f8262024a397c18702ea024a284c4e10a111c76009866c8e1b05ec049439780160e5a37cc2830ef90a6e16a829a83c30784259429b93660c8414d46e189e2243a364c4b70de612ba357c4e10a6212c2348c1350be119c61d283728c830c64165462f83b6024a305c14d02be027c0c845fb8016004c00a86588be3004c00580150ce514de29b84b68bd3004c00a83348bab14c44b945cb8a62137c2a84231863208c22dcc0ed023510d61a683fe878b055408d43c383820bcc16143c1932a0ba21dfc55d100d00260048a1284bf002412f43b58012283a149c009052506fe00481be87330024305415d801205721cbc00913150e4e004897685070024141400b8012002a009c009002509f6004827c870b0024397401580120052186c00906190956004825486430024190433180121e0a188c00906210a6e00487ba850b0024444426780121ed211ac009109908b60048284841300243f8420780121e42093c0090f95046600487ee822300243db40938012024a070c0090efd00ae35285890d6500a60db8211005600a41ff40a984c6085a051c0a301520852048c3a308f50226138832c80c7176c3174009943a0cc4004871d030a0822002c0050bf606b2004c06301121c340048507076a13342cd85650b1e125419583a505ee023e479832e80c70024283853f07320e4c288832500c60f0404783c505de1be437086af036a286c266874b01c20aa416782db0e1a1a4408c8091021a0efc2e5826304161d3c256875500120f0c1e2890305ca16ec2a486750eba167c49d4091801214fc1e08091011e0f0c1e28133111602fc19181110b66104c24285c88233018c0da80e105520bb411e82430266081c0378a2080c7018c364408990ea201c00440638df21b8404481ed001214fc048811905361c740318127072e0e641c98235045a0bbc39d83bf05d9046604881ed04ce0e1405781270f561d74004870d0afa0f041e2811910dd0e1609382ec8543038c037814c84cf1be443a800903da14fc04880890a0e099c38e829b0b36018c093839707320e4c177873b0dc20bb411a83be84cf049c40440638df208b400480630156136c1da839707320e4c2cb8599086a1cec47185730e96111c220844f05761d4c00285d102fe18d43488267121a122c4ff83f7054215c2116c0090a0e002409387f90eba0ba43d582f3070a1c72031c3c1078615f4386857b00c5049e09382098df20e5c1c983990b71049e37c8127041205f4099800903da14fc048808905361b8411a83bf05cd08261cc839305ca002409381330a7e14440be800903da14fc048808905360822064c5d50be20322093c1270df107ce0f9811a824f049c1cb8399072608b42dcc73b086b15cc228874a845b10d41738671011e0224445822d0b72038c33d86e08b7307b400483c101220f0c1e282a9059a1c3405785bb096e15f43ae81190ea908b60488399045910d61738009072e02441cc83930e3a13ac39d888b086a08b60d08235045913ae177891a886b002404481ed0a7e024414d8397011e04f437083bf801214fc338808f01120e641c9867b00de2272093c2f3024e1c743c7800884131b8411a823c824f0bcc348800907820f14182830b0e1a1e6c3ae858b112e1d542e584b70e9e0704493411983962292074c48d033902be0d181e480c303b42064009886a1b840048759077e0f1403085550aa2170438e8263065e00243ac83bf078a01842aa828b0aa2170438e80e90d220e5c1cc839305de1be439d87a705c228741e283bf00121d642a8855505161b241e083c3015e1d3c2e580ed0826109409340af85561ebc14586c90b7a1d742c5826307820f141f584eb0e7e08241e083bf099223c42448571023207e40fe81a9007e16e41c180af0f1504660e285b9015e02cc08c859903e220022dcc5d50bd113ae02684dd03fa07044aa875505470d6c44c40e9878a0efc004875900c215442aa84350b8203a2104c4ad0ea903a638e8263072e0e641c9832f05de05fc39d40d582020b22030c0610df1018e4e0874e80c31b841cc83970726018c104875300c21c3406a80e90e761664192875914361d2c15184e109ca21743aa42a38f4e05fc17040e985de03562dc875d05f20caa030c2090ea6018c0048671072e023c04483990726018417786e10e761e9c07482a301a2038c33d80d481d31e9c1688691059e1b2425c80090eb219c4048808f011203a415f89030c820b9c442867b00de091413184eb03821ee40f344eb87820f0c1e284b7059613ac46089948c830af417281a5048601bc32049038ce2023c04482e905da))) (q (q (ReplayFast.packedGroup 6 0x7c415940fd85f2132409280fc8197032c38681228da70b9c3da82ec8753276442b899c8197048c00480cb13d615cc1ccc3a90df9032e0918a070246024400480ca833f0adc42b884e819727ac22685730226067c17c86a30dee1c0436986d5109e032c1cc845708be196c11a8413082e006437a835901da20fc15982b7053e174a0cfc2f9024a067a3dbc7e91292169a3dac16702791ea606e88c88f4f04cc4e480128247048c49347a58396228a3c8c3fb0ef7241c24c476b849209343a2c92f056904ae0d987ce8247048c09582f9103504ae00484510e1d048e3e5812302560be4223880d0ebd048e09187ee862706ac18941238802240c06c812b05f2024408984470e921dac505884f08ae08d43a08745034e0aa409184168e8b116422b82f90ef61d1415b477b8ad215b414e829f111a169c24c84f113751dae0cf87628e8b03b420b423586c6106c0768234880b094415a423585660adc0e0856910d904ae00489f68197032c2f94091846a1c4409587b5001204ac11a8423089a1a9434f86b305f2116c3c78091133108d611a812b101108d60958a23025600243e58235103504ae09584050e2315cc37f440582561014386c5730de1101609580090ae60d4e37783a908461bf2133c02f06a504ae133872300121c4c36682f90ec204ac2c585a70a2a1bfc06c82a9034e1c3439a84290ed20494202877103820df2386c7610e86137444785f78b320caa219c1bb0cbd099e3f789270256002413382f305f21bbc06c82a911160b9c0d089ed0cd1099e09580090aea10cc21482670e1e1d7c1d4c45b1245099e219842906d6036408982670e220ea4154443381b210cc22386e3055206ec0d9865f0be7040c3f2406380c60d7a222c1610645099e13384448b430e9c24e440585f20ad43f982f9056a254c0fc8569111a126413582650b4e13c41a18870824b072c26489d9133a254c20240fd85f2072c3c689d9133a1dec14e829f02ae149407e85f30bee04942e743c987920dca224c515038212c2222c7a70fae0ee41af85910b2618ac2228628875313543a681a7065a09ac13286e5109e06ec0d9845f0cb217642f380ab0bea03f415b856d12520c4e1a2849885470cfc36e428d8ae216842534267914a26620cfc4c905f2067a11ac2f913ed067e0e5878d133a1dec14f87f3077a149422f80fd0be617dc49481258bd609ac470406185aa041c4c08a1f0f821e92004c0610ae60024382406180121d9c2688009862608d416a8061006e01642b9812503be0022092c23500c2016416a81250202099a092c125046a018402e8367104a00fc189819f0ee21d843a18769097a0a8a0cfc05d00b2015401b828d08b60b540cf876307861d020cfc2d5033e195c0eb8008833f116c16a83c30c86067c42e87c0851b015416a86590f82047c4f84061862608d416a81250ae601844d982d503be0b143a283a9140a0a321d4c2d503be289449680ed058a1d143db89ef051b0954106406180c2049411a82d506261d144d9828d06d20ea422487730ee2281428e899b0382083400482890dcd1126386866b05aa111c401876487530b542728449075206e410b470d8ebe1e443ec428d85aa041c50f88250f821c320cfc0d9131501861b38125046a0b541898745104a01843b887610e861da41ad885b01da28240964061824a08d416a8367104a26cc189819f138219ac030894d0e8d067e16a8745051a112410b819f037227bc32b80610c851d1606681010259112616a8283052e0414133428d85aa0a343b587630e8a116c19f88e90f5203b44e5428d8972270449a828d0d5611243a0428d85aa2884066828d020a26f414189fe851b24b40e0828c94430b544bf812d050604044de89ff838208340d388b913fd24d616a80d9126a04b442ec0ed10b92706510879185aa036449a89f086271bfc3c8823505aa26cc189810505aa05ec4e047a58f4a037c19b47b788b610242b387b6944f13943814061897a0d6c22d8060926b0404065812c8787131c1ad806180c20f0a401c51d133624d44014899862a024a11ac125046a289c2b98761113228a622886b491330b4406c86e7055206ec0d9867302022262513c2350dfd28961688107143e10644c888f1819a1c3606e83368cd7111c3b142358cd61134223857305a21ac44d982350dc519ae22686a30e1a1004223866b0df51c3635181250dfa1fb408388f108321d4c01e870c94471a9c224871e944311343594899825a00dc0b7812d113202840494a1f820e04b40508266943b001c08c4a1b813611ea478c41911e200f418b83150e1928660ca84a8942706bc106827b141f0a24049462f83b60832189c2d502f60c4c31783171366024a504c0dd0f8219ca502c1b1037219ca06bc0d7019619ca42ec2d513e2217415489ff836206e432f49f1855227be0d881b90cb11f6622486b28787101c2b3856b0b520f0c254462f85aa05ec3ec862e939f05bc38649c19386024a396c72d0dc918be43b862f0585167e2b2859f094d262e22486aa930b15cc365497b90ee08d24bbc2850489255617382c51277095c4e74927888e1c7a481c4470df523c6444884c91830d6c35548a588b6200c048c7d70b5616442c980908b9b1acc224875e81230ee419680910b9a09941ad8632913b001c3234899862a0b0c12b82e68b9b) (ReplayFast.packedGroup 6 0x77646884370f3902e601c80a908a20be417980bf03ba1a8c36a86ef04be218c4f2887900e60e1429c8201036e196c4df80b9059514e643189e510f201cc33284bb812203821c2c8630cca1674416853902e603841c281db044209820eec45105f20bcc05f816b0dae1a9433381d5914a0b9a0b5c1ed059e0b1c17480ed017a045c42b8768815300e425d81dd099a02fc22886c90b1602fc22885a70a3e113c44b88b503da0b6c283844102d6075449a833f10ee01740bf86a10d6e0cb40da84e3015105ae16d816a83bb00e425d84cd08a219fc34780bf0b1607b444b85a7089e1a6428a851f08c61a1c2838441126a0cfc34684e310ce12bc0ee80e0897700e417982f908a202fc0ea81ed08c60b5425d86c982fe1a8a25dc1a30e62215a231c6850cfe1a0c16781b50fdd075634386ef05b61b2201cc03903aa1b4425d84510d721d5c2c580bf09aa113c37585e30b4e16a4196826504d61b1c28286330a4e118c4f446c7889e1104487848b121a125c1fd89408bc70bcc17c871504be222c3f083a9002d12ee34d830f817e11444b841d5861e07542c5844f08a21b1c38484cd100e11044a384bb0b4e16a428c851f0c76178c19682710bba23440ab80c7009e046a25dc69f0d7a097c36382f305f20c9c36088c312ae0254445889d02310ea600380e0861f02fc0ea86810b161c242cd82ef03cf05fc34f41d58072162c227826d09aa22d4196826d11860bec17c826d0a0e238c2a684410c76180c0ea81fd0132228a01cc49f017e12ec18780390f2e1b443ab871505f2275c09287470eda10941d44039893e12ec05f858b0d9e1b4438186eb08a21ae44d7825f0f9e1f840f3844f0f3200e417985a70b521484196826304d6213427f8829054a0afc46d824490530aa4414892c909b113c2448801104e07bc22088fd095100e63f0825f109a00e40704799935e1b44089849f0eda0f0417985a70b521484469887087830f0442646cf893e12ec4d5858b093e16742838799129a1b3a3ccc5070f310c3e187849f09761e5c368875701fa1c523cbc58b0a3a26ac3cb83270b4d1e5e2838796861f25bc187497182fe1ae24b7c49f097602fc4b787030d361bac16889b3040f1f84103496f8b1614744b1894d864e225a187c3f50aea26ac34d84510dd60b4418786b8929313fc2a84947867e133c4c38495018a031c483482b87d603dc159882b081524d624a890d091a254c31485ff03a524b60dd801692070d540b9800700660a1440848f18e9a0ef41dd897c91df06ac2e848ed8306049a3d3c9bf00e61e9a470c8ef11d9236e037801691930bac452c22101c1228e13688c312ad20be023804d105d223e0348126904b1394141874f03b6083a3a7c4e50506265c04946c98dae06d450684510d490c3e0bd874e82d702fc412858b02d6077c18786c882d7114435b816b0dd120962138107143e20943e088f0904b109c41248778d5605ac36e47a389ca1e8a436c3eb12dd215e42b885d836a06c40dc864490af1af40dd81b30c8d068e39888770552036406e82c7058a0ba4173810503460e6c09e473182020b1a305c24d0f0102fe223859d064a1bfc30586cd0dce0024398884f08ae114451481b504be23dc196826313a602fc339806f0542091411d813105ca278c0c885f100a220fe1d680348e6306d417982f90e260b3c15484510c9223da305c4470dce0c942ce8009088e1cc437f858b145211442d385150b3a0c942e381ed04be23dc12f8325017e19cc0dd806f054204c409a8191065a0294501824510d214342f840bf8266182c05f47e581da1f923c8c1f305651cc622386e7064a167400484470dfe0bcc17c87130f220bf417d8451034e07b434b86770ea21ad412f88f70e6a082447d81a91116046433980950bce1cc44b083ed07fa0ce405080348f230c942ce8009088e1a5c17e82fb03da1d4439a8791115a20841a184410f3a122c28284968f230c942ce8009088e1a5c0f6873511f61d44062844f08821e4241ec0c711b520c611081be9007042420b47ef8552097c46f47d9809a13740ff47cf81a2038c00b47b58d3e1af412f80d101c6191a388c9290e6d0dd61ba837b098e0d8233cc0b30ae114f612d853c8be7093c25345a192e2046a2c9c03f04210e6624584f486a704744a3832c833f164c22c85a880af0e942d04009801220f4500800980121c4400480570ec2114435a86ff05b6036425686e680131ed42b986f10f6a15cc004839900121ed41a980570dde0be422686a301b6162c37b86d50be6097c32d801900aa06dc037803506720d3437a84d3124211640cf85a70ada0a7414f84f30cf212521ccc3990ddd1f2e4f188ba8f6b015c223844d0d621bec0f886e28647088c44282ed131a059c191476981820aa2256c1b5055107c616d816b836a2832091c4bd1061032e1de83bb0b55024613d89e680af015c065871080af032c3b087230d9a002438982f90ea2024408980fd0b161bfc39a884f0b4e048c3b4846108a21ad406c87230d9a1b9c39a876104be07c402b86730266222c05f82ed02d6273202bc0d9037601bc02b8035067213cc3c7832d089e243a0f8c5150e6a1dc43a18365067e12b425b84f309da0794227853f048e18ca091c2f9109e115c089875101fa1dc411a8743067e067c20984170ada0d64076849906ee)) (q (ReplayFast.packedGroup 6 0x31405b446389fe162c2bb80bf0e2a13541c282f30b4e0e740a680c107db0cb40ee86c6873b08dc176438593ca0bac1cf88a483ab097c2bb8039100a07541c28135026204cc11a88570c8e25e4145823d0f1208941cf867a870b097c2bb80bf05421f34427845706aa215c323828b13a60e121aac00d01a2223c4df423389a608be2cc89f283cb223c0a641d584be20142bb80bf03ca0bcc17c82fd05f627941aa80c1045e04c409982350cd221f40ea422f85d60534119822f07090d562bb883d0b1622d40f6825f100a02fc4568117023a2064076803f11160d540988235066e190c1ef80f50cb2277c21283ed0f160e0207ac4d501ea166447143559116097c15082eb066e19a432182cb07be00ec49d833509be0e0a0f2c58b100a15dc05f8113109e169c22b851508c607741ce89d303ca03443d341e58542097c1fa865713aa0d5415081ed08ca0bb4034825f066e088408c81e5096d11960c181730cf60a14120439d8aee162c2d3851504be02fc1fa8135026204cc11a865713aa0e741aac39f0f5a1fcc26f8354873b04d41ce44638aee162c22784d5018e03142d388b507f610ce22084f3120e18d43c18498873b097c0998131046a0cdc2bb858b0b4e14544278457050a0e541ce88a505ce090403480930232097445d810d096e107432b81250bf508d6003806f037625da109c665029a05cc0708135050a20c20eec5770b16169c42789af0a4207720f3c66509ad07762bb858b116a22b422781dc819701ec1038693019605fc35841a385b6139436440fd87be13942aa40cb8346206a03dc1a30866032c340820708a20cac2bb803900f6134c0f3407b865615dc01c847701fa01ec0f3c69503ce17fc02e84e505b605fc3e386a081fb15dc24480fd03ce08d421884e500ba1e8c4e88359067212a43df81c1034e084c10882db05161b5211ac6f505b621da07ec599104d032e340820708a2118c23b857709aa032c07e807b0d2a10c442784570f6e08d4232817f0d6511962bb84d5019603f4427858b0b4e113c1f584650d1a122c29183130ae224a446985e68d2b05fc355407b8aee162c2d3844f109e0cfc27984410aee169c38a807b0d1b1c54230877e81fb15dc07e4681840e1a1c34a857708a219fc2c586810e2a1a6c23b868506561e9442785a70d06115c28a828b0f9e1a341ef84e50aaa14344e9871c8f9f162c22785770b4e213c34784d3067e13cc3e78599104e110403dc46700f618ca3e7c33f09a611842cc8827092a285c49a47a58d0606d44bc4695864a07b4170820708a21a14341867f04be237c34a82a9037619b426bc13311d910ce21981a3040e135c2ff832a89af135c219c68508a219fc2bb8039040e1a0c12f8433062a038434ac00d000e19b2219c67f0d06097c46f87cf00e61fcc4df86950696219c1ca41a38346081e2bb859d064a002405f86928347068c10384330f4a1bea0d1c20708660be4179881d03461c3a40ec2f909ae118a364c05d0f8d10ce2bb869300720bcc34184510cfe1f3c12f87f3069619b400681331191081e10384330d0a17fe17786c888670be42ff82070df6081c21987a588a21b22233c8b50c52119c3ae44338aee00e4179868f0d06162c228859b088219fc28585050f9e255c3f98095143a0d52103c2f9040e0bbc3d284330d0d1e9617782f30f4a1a4c37186b105a225ea3d2c2f30aee00e426b86958d0619fc3e787f30a1e240a103c2f9040e17fe343870f08c71144219c17f0d49081e17982070d26068e37186cf034606cc2194207840e118c26bc2d10f49118e2bb82fb05f21a3c34684511312134c22784630882255c314868104d6012c2ff84d711c1081e1798695039e081a34ac68f0b16166c22884410a161414231895711f21a02103c69505a2081a0e7c2d11039073615a82b7039e073441c47cb89460aca249c49312211b8617982f90f950de6024837889f313e417643a78ff20e9c21b86e089af0d6c24484d70a8a12940e285a30a42101c1f783f113760dda436c1c10565213607b8969106d20be2858956905310dc1f784068fe70f6c28788ea8e8b0d041bb444981ee1d1422482b2886b037c21a47ef80660cd2300c2fb0c011f3e43189e50e391e963d2820788a215dc4d980bf02fe15dc05f82070d411ede0bf86b68f4b15dc05f84510cfe1a0c4d987998fc203823cbc50b09291da60ef82ca8e8f0b3c416441b884a106a3a2c583125e20da398c42506cd1c5629f81c78aee00e20a9c51f038e1d120a8c15302a21fcc15b4587876e20ba260c5870981167e06587b6846b160c11a41258b0204920d1c2d1034515762ae859e898313043d24709801e284a367c2d10e61178e2c2886c8a8b16144de4267875e099a057c257015d14e602c820c8753123419f84950a8a0dea100c8630e7502e649482b68153215c154403981521c0c05487570b1600e405f84770172080434d84510d72213c2d384570dd606d412f89d30f9e113c15482cf065a1c54131838509fe1104187890f09de14441d889bf0476005c11083a8861f148425e8489092a0c3c1fd8834870b08f44088221044a0e7c070430f889e125422083fb0c522344233420181520c3a05cc0a9017e114435c85e30dd502a605c80a9099a162c45a884f089e169c28c851f0112077406380c50a0e11041fd89070929) (ReplayFast.packedGroup 6 0x162c45a405f804e113c197811d012e0bec17e844100a726243ce402785de009c35080270aee00e4029814500bd01d6167882480bf15dc2c588b5026604d440280bf08ee1c54192814700be1f441ed80750c8a001c07080f505e60c5442785a7065a1b5c092885101fa1ba2092c1130d7a0b8409282a881eb15dc05f83db0b1622d4402847701ea06e41548851059e1ba436b82f91242169c07ec599061d03d62bb858b089e22d44028715064a044c35e84d501ea169c196812505520b9c170893701f9049626a81a700660ecc27f88010d8d03f600c82cb01da045c08d80c5007e232c0ee40f589aa0be419386d701ea069c01981f903fe0ecc02384ff11c6200430040f5917e00fc026803506961b7203ac12f100a15dc05f800f03260384123822705ce0c5412e86d7114201d436b85770b16113c45a86bd09aa23ec45583fb03b9017e2bb858b02661c5405f80f50c8a03f417985a70a2a213c172800709de22d40978477022603841968247062a097436b879b1142017c42884fd0dd213fc187405f8aee162c2d38515109e115c22786bd09aa09ac02f8871082e1b9207ec0070aee02fc173822901c103d627785770b16113c45a800f04560b9c17985a70a2a13f427f84410c5203843288247131a0d5c29340758362069202fc6d70aee162c22788b5017e1af447d81dd05460df421286e9024a1b92029c027100a014c27c85130762017c071814c80bf15dc05f8183100a05340688645001e049a029c027100a167419280530d7a01d407181b900bd01d601385770072014c35e858b100a02fc07a814d0182034409d8645001e01d417985a70a2a095407e40f5804e15dc0298805017e0c940a580f4827708cc36e40f58d7a167402f8857001a23b202fc2a9059e0ba417682590889014e2bb80bf00a6001c4764053900a15dc05f805301a21914007805f00ea26340704075801e0bac11380e080a715dc0f68805017e044c1928053037a017e0d082ec80a70aa417082e9057e0c543228031801e0382013c5770072201438a859d07ea0c9408981490d5a162c018850d0a1e1cec02f813b027201d400381bb050a014c01380c1005a08ec11082e50126025407a884f0b4e0cb4468860a81eb1a7c17c816b0d49009e029869f0a1a143c39d805f0272044c19283f50b3a201409d8075000e0a140dd843909fe162c3568577017e11dc15482cf0d4a1e6c17c89210b4e009c11d8221012601443958351061e139435b882b0fce1aca013c50d0a1e1cec09c8007050a13fc11b802700e20b9c12e885104221adc27280b7904e1aaa029c50d0a1e1cec02f813902260c941fa859d100a04ec03a8007050a06ec09784ff0882162c35685770e2a07b426a816704760884172809300a603044c383f7022e02dc1f685a6816f15dc26a88fb0b16113c05f84770e2a0bf407a80b70cf1014e04a857709aa23ec0f68805037613fc220858b089e1ab4192811305520b840ea85a703fa0ce419f803500a61aaa0fec433018a261a0eac4d509fe0c9c4ab88bf121a00fc19c872a80eb194c0758223036622141548323057a069202fc50d0a1e0e12018c1490aee00e4402859d064a00c434f81b50516091411e8221044a017c038839d001a04dc09d809300da1cea038c00700ce01c404981390e75017e34f828b100a06d411e8225044209142bb858b017e017c0ea800d04720f6c036809300ea030417482f30b4e145407e85550d5612e4117407590c20ba202fc69f051606d411e822504420914003806700e2082404940318aee052422786ad0072201405f859d064a044c26a88fb00be00c41ce800d015604dc09d81dd050a0ce419f86ab07be01d4120822507661cea03ac32500ea01b40c74075813e01d2018c05f09aa07b42bb8805017e0c9408980070376059c1218245044a0b94131828502ca04e439d83db006206ec0f6811305520b8416581c103fa00fc026803506961aaa0b3c1bb000e00b4033807105520b843f0809302ce04e4100439d8ca6003c0d9812b050a0c8c0b281671111017e2bb84d511f6113c35680bf073a0f6c23281d50156017c0ee83390765077622089070932259c24a405f82262014356839d08ca07540558577017e0f6c26a88fb03da162c22783af00da017c23180c101ea169c0ee851508661adc19f86ab09be24c4242855081eb22b426a88fb05f20bf417d811701ea277a231c00d064a0ba44ed82a908c6226417044658aee02fc1ed81ed100a0c940898007037601c4122828508c600c601883b288c70aa43f582e0873b27241c2c57704731cec17482f3109e115c21d420988de1cea0eac7db0ca505262bb8039100a02fc0ea850d0a1e162c0a48385026a04c4099839f050a215c10488a504750826099825f026a002c1cf81310aee08dc034820911761b8449085a705ce115c11c43858aee162c45a80bf0e2a0e14179884f0b4e0e740a680c1065a0474468824d012e1e0211cc39f0a2a0bcc19b81130126043412e841d096e17ec32b884d01ee1f2a0a4c1ed0a1e14344028577017e1c5419281130b1611042278463026a04c41cf84d511f60a1423285a7029222944fe848b09121dfa0a4c2390292082448b4465826214342878135073e0a140978577017e11dc38a82fd0dc2082405b88a513f902de45a856d0ad6122c244890708ce)))) (q (q (q (ReplayFast.packedGroup 6 0xa7407485e1022e046c06387f7009d03f6238816a80e70894172814d00e60e7c23689d2802f043c0da813704be07b423b801902260ba417389e5025e1e6c110822500720384003839f12f2005c07e8507099a228407b8837022e0a7444680c7000905160da81370032030415380e3028a0c6c18e81d500760d4a0eac25f0736024c0ea82890e6505160a282e883ab0894110825f072a19ec1cb8289103e1e24321874f0a21043e089819b059e1f5418c87ed11161924087847103cd066e0cd86d703aa06c407041f585ca06f20f3c9a905cd075622b84710cea1b920dec09f029906e622386e680630aac18c803083630c6c173825b0b750676141828b03370034003800f0c89014612f888b05ce0ba41ca82210262283c473403580a206dc01a419181260cc44d1416b883a1cc420b41678b1221320aac05b070504de099835481d32584466409980320caa035c2e3058d00ae27d825b0a750066013801900561c12029c06b07ba19dc12f8291076a143c4458811082219ca00cc02b02ce006401586650daa11443cc86a2803300ac0b3813700560bcc37782f705ea0c9c2cb82ef0d461b5412f888b0cb6055438184770afa006437b802702d61bf41f580f711d2216c08b811b08ae031402985bb01d218ac28a80990092152c261835e82d7055438184710b76145428384cd0a9104de015813702cf111c37f413780561bbc01582f305ee1bdc09b870302ab16f43ef86fd01ee1ce4474414b8956129c1b7835c8293111c389405392c224a4029857082771d343ce41398772252c3a64137889e1104047402b80560bcc09b88d70ea104de013875b07720eec092874d08e216ec09b84510d5904de33782e704b60382092c57b129502fe21c879e8057111c01540a9818224741538230806f143c11a402b806e0bbc179802705ce00ac33e87750dda229435d402b85e600dc17382e905de0c9c01381130056049435086a50d6a0894110887d01521acc4ca87d50c820b3c49d869f107a02fc45385b50ff6020422b81690b7a1cec05588e901261ae41d08155012a136c30f88d903b902fe28a80be815311c43ef88a70b7a145429d86b90e8e02a434f412585ce0ba417789e5111604c409286e70cee1c4c44282250442024c47b86730be201a40dd82a9059e1b3439a88bf007e013401a834b0e85049617381130062088401c807190fa038201cc66701c100c617382e90dae21f40188401132a190412b80e0806300c4173402b85e600dc17382e905de0c9c013811305560bd417b879b00721a8435a82250442049435980f70056003409b8093012a17ac32688e9088211a2015c03705de00e4179832702260ba4155879b0d421ad417382250442049435980f707d600ac44282f705ea04bc0138653000e00640dd807111d22284074811702360254060803f0092024c01a86ab02720d2c39d412588e21f7c2dd85bd0a2a14ec35c841b0d5613644b1403982260bcc17482ab0f360b9c19289e5111604c40a2814701fa03dc09d8885044a0884092803705e60ba40a28113004e0aac3cd80fd01ee162409d82e70442089444283eb1116279417b82f5025e0bbc1938325030603844748007073e228408b811b018e03a402380990072215c4bc8017099a256a09dc2e90f3603f409882e70dce060c47484571352003c113809281fb0ba40a381450262222c4f282e7064a00c44428225044203f4092c6770ce617c40c8815d0376028441f878881fb0384003803d0cb211c43ef8485082900c637386e508e216ec12d803110a903a62f585d90bce19342e8892908d2014c2c78570817f14c435c80a989b6258a040c8a70ff61e7a029c55f03360ae201bc451006e092c1974037806e0f4c01b802700a622b430f8053006e0cbc1358117023a20f404082b1055a07d441c8607131208740744053806e0cbc08e8441012e014a01bc2f3006e01dc0aa80c7018a044c197811b088e113c054844101820c941fd81250d3e00e40c186cc8153113c22080a907f6241c28384cd092902a60f682770c1a26243144037806e03041798027064a044c197861f0556110405481ed05c20aa41738219034e113c2f380c7018a1e744b089290ba612440ce40a98882014e3c0844f11e500de06082f3064a044c04a803711f200e634f86bd0cc2222c08c8857122d00de04a80c105e600dc2bc857d007206d415482cf05d204ec17340398dae1d1c3744037804e0cbc1318271012e026c08d84411312113c06380c505e618a431d861d0ca218242ed83030a52087415880f7053a111c31d85db032618a4315809507f60fe41ba835d0072166c2b282e905ce067425581a7092a12e4029822100be04c404980370076084202fc6bb0d6a1ae435b85d50d65014e37686e70dd61b9442a8972807316544838570804f009c195845100a602a4179857701ea00e405f805f01821a8c36a89e5042601cc43188788153009c2bb87f909fe014c05f832f04c61a8c36a825f11ce079c32d405388a215dc07a805303da0bec17e82f905e6009c38a832f01fa098c3c080c1012a1fe427f81490d421b5c44582cf015105260da82a9047a0b3c174813b84421a94333873e80a715dc2c588b508a20be4013844f088204ec17d82fd00a504ee04a88f90cc21a7c36081190d7904960fa81f70ef503f62bb805f01eb) (ReplayFast.packedGroup 6 0x4141614277812a024a0f2c2d504ed035e12f80d702f60794176813102eb0b9c110809281d303a40ba827c80230044111825f0da50d2e107820d00b6020a0f3c5730e05001e00381e683ab001c0ea4145800e0512004c00700110266003809880c7001c03140d1800e034219ec007139d0cd600387ee81d3001c07441e5800e079203ac00700e90cc6003874e8657001c3974249800e0922149c00705250576003815c8653001c1c94323800e1b1213ec00704f90c8600383348623001c3de430f800e0e52186c0070619095600382548607001c19042ed800e0cc2170c00706210a160038284845b001c11642bf800e18c2093c007024d044600381108127001c04942bd86ba2372159c5070ec90a9e00b865f0ae6196a0aac4e507c60552117c219045d046624f853c8057127c015401980320462151c44902310a463b4811885071d1c08c4277905a0462138c49f12a909a63a9811884b7264408c42578a120462124c6f90231091e2e5811883c3078408c424393aa046211cc853023108de25a8118846b20ec08c423392260462118c851023108be3ca811884571f0c08c41e383c604620ecc1d9023108a61b18118844f14cc08c421d8a5a04620efc1df0231086627081188427138c08c420b89be04620f4c49f03d1082624f853a83d7127c0f54201896204620ffc4af023107d6259811883e7127c3bc408d8a620462045c49f06d1020e24f84e6801f127c1b3400d8efa0462003c6650106023404581f5001e001c00681ff0cc6005c32e84510ca605fc0f941ff83e6003c003800d08a2061432941fd83f2025c0fd4191809a1f64265819103f507de4008025092907d62b987a083e7003c003800d0ce607cc223865e83e715cc33241e7820e1ecc39741d58fc21cba0e6c4770b9106e602c829a82d706dc048411982321c020a5c187053505161c980630442051c120411982961dc408c86b702fe0512070c2ef01c105160b581450e49054e17f81528233114408c419b81e6045a0c8c2490bdd05ae08c84510d6e111c0c28770829715cc33541498ae6032a03dc01700f5051634c8017023104de06682a8823315cc3b1411585aa075c29c829a821f141c2678494821b1c3449340c7818e2082081c44f067e0772030c05d0846018207ec103083103a619981870221038e1f883ef125626ec3cb401f803e02b42e840e19272023e2218453011d03461a683490bd102be2bd86fc8153012408d4099866206442db816905d102062c58577109e169c19487f90a860e9a039c45b081901c6183888680c70e4c110855280bf0fac474840701f2018a029c1d70e1101462c582ef11f2110c417859a801306243978008809f011419e837a807b0e9424a4031877a27a429440278ae61b5200cc1df0d5d005e01380170e0a005c04c802700320bbc35d4019804e005c37680190062134201dc2cf095900e607180d10c9d00c633e87988033009c00b8113064a1bb4268825f0cfa04dc32781bb00de038c25d8916802f005c04c82ef0d4600c401d801901320bbc350831905d200e434f8113007a1e3c35c403d863222142de87df0b6a14c41e0403986320b3c3a387d5058a1adc05e81c10af212f42448893010100c604c82ef006200e401dc4470d6900c6352857d0d5a006434f84d511f600c414e88d3065a099441c87908073026417786a501320bbc0f6857d0d5a0064196803b018a031c01e827104d2141c2668039106e0adc0e686b301da045441c86b708e20ea4027403d865a1ae401e82b3023602e412487f70c1a09da01ec0ed01ee1acc2ea80fc807702641778019065a07b423b857d0d5a009c08e81170fee03b407980f70d6611c401e82690882140c028804500761aaa028c6ad03da27d42ef404f88361aaa01ec6ad00be1e04126824912a60ad40a5856f0c560ff400e89288077109420b4039853a001444640318032234c39b401787ea15d400b8031063221f44f281b90072046443187ed088e0c9439a85f100a6172450187730b6a141c45b40398632222c155813f059e217432480a9055100c600b80310072052412f813f00320c94089803b122e06ec223825f0d9a19cc3f282b303e60cb201cc031002e00e40da825f027e00ec223831d063619dc049828903ea1cca01dc44711ed00e622382e7044a0884174813113ca222c12f813f0cee23dc33985f1012601bc01a83ad00a100c60dc8017802e00c401c87e1063201c201cc099026e097c00c8325022600e418e810d0076245c0d381bb10ae19a4310857d09aa23ec46988490e6d00ee23b813f0032009c06080e3123a1ed448583370afa135447d88d30e22192c220803b0cea1964238841c807723442344039826e097c00c832502260ba4173812f044202bc01c857d0076245c0d381bb10ae188426a88a111f6234c39b829d111a113c2ed8505123100ee2be809905ce086409f80190182038c3da890b066e135445088fb11a6158439b83fd11aa15a42b6829d0882166419c833f0f0a190c27a85150b6a16ec25b85bd08fe11f4274837e806311dc08980310335005e08781b5002e0b3c3ea82a901da030408b4017821e06d409b825f03da044c0a282a9002e0c6c18e810d01c2001c01d803d0cce01cc176812f026a2284027853709660e7c10587dc809f006432b80fd0cb20fac07b883712ca)) (q (ReplayFast.packedGroup 6 0xa96050891480ff01b403f82e882d305e40c6809280ff01b43d58767060a1c3c2c182f308ae213c3b3406d80da115c3b3807f0b1615dc4d3407f82d210e41fc807f08ae221c049818d0e3e1d9c2c582a50076248438742a58aee1b2c4278433017b0284358407f817601fa036c3ad0b620ba40b488850b5e0ca438f806d0376197c05080bd0d620bbc152406d85d210e40b4806d00ff028409e406d85d210e40b482e7044a1a2c110809300da01fc3b283290e3e02ec09986b105de0384387803b04ab246c365407f84aa01fa152c515034e06d43658a0b054a1c3c40582b309820da2152c2a5058d0ca643982210652024c358844d03190eb62da82a185e60c2c38f80a110361ac2137c0a10dc509661da838684ab143c286868a84770964049415d80b60842073c333031a0442050c25f01ce06f43d3865f03760a84037813104de0574122823b075a088439580a10125057612a888702b909be34586a910c6095411d40778b16160c2d38519109e054c26d853f0566201c21b8445086a01dc04a826f072204441c582ef0e3d11161d283a300ae12542a681ef12a510d6471838d040e055c15b856d053e23bc24b443385de262402841bd826a06f2218c2270aa90f0e1ce818d02f20f0a119c22912ea082c119442d868e10ae3138206820718941a3407980f2040a124c0790491038603c80e081c701e4071408f80f2023a028c07900a1077603c81dc885301e43c2442780f21dea20dc07912ad106603c8934879b01e43c043bd80f2277a1ddc079120d09ce03c8272877301e44ee43b780f226ea1cac07911e50e4e03c85d2872301e41e6438f80f223921c6c0790f390e2e03c8454870701e41c8437d80f2175a1a8c0790c510c1e03c863a857f01e42ee42af80f217aa123c0790bcd087603c85e4840f01e431a413b80f2176209cc0790db5049603c883881eb15b415784a880ff0a14122407d8d06005c36c4079840e0e4c213874907720edc03c83070e7901e603c842700fa1d2203cc07f00f2106c09c873c80f3049407a84270e92157c2bb80790eb61cf404684d3067e252424a4125884e1d241dc83b70972082c448873c80ff0ee41db833911ae01fc25c820b121101fe07a84270e9201fc1a8898f043a04ec2ac812507be1a3c00b871b051e1b7a092c4270e920eec1dc83870452049209dc08d09ee04ea10ec0f50aa2091c10e813b8eb60e542c588f107de08a41f0841280ff03d42138749075a15442ad808d044e1d6c2c588f107061cf41f082bf006d01f622383b480f3082c1c7838d071601fc03e80790aee15ec3ad837d027504e646b83b50416109c3a483bb027208a41f0837e81eb0ef446b80f507250ef620d873d084e1d242238579071e01e403f807d07160e342bd813b045215f438585770eb6109c3a483e1077a0e6443d84188837109c1c1874881eb0e7c07a4233876a0e5c1f78229046603441bf43bd871e0e341c5807f00fa01e42bb857b08361d6a103c4bd091215e410343a1874200da1c9c757077a0edc2838392884f15cc37b40f581ea1d6a212c22912e9107e053803688370e9c09d44198e36005c34744158aee16921e1c093045a089c2ac417d8b0605f202fc58900bd0926283824885bb15fc1e141538b06054a0a8c58302a10a1e16e828680e71604039441182c2256207ec42901f90026043800887fb10bc21a43fb88ee171a1f3c47707cd0fa623b83e887f311dc23a4037890e00da0c4c189006d06360c6803682e705cc01b417782ee00da0bcc179006d0fbe23580368317062c01b43ed883e00da1f2c485006d0f8e213803687c3109401b43df886200da1eec3e5006d0f6e240803687830f8401b43b587be00da1d8c473006d0ebe2418036875311b401b43a788e200da1d0c3db006d0e7e2de803682ff05fc01b4183830600da1cec5c1006d0e6e2168036873316fc01b4185830a00da1cbc42b006d0e5600a8013001618821c9c4cd0a8d0e1611481f4824b04943a6438387720edc183c4d31121086e26e88f4840f0ee41de84a482fb169c2d282ff10e1051617685ba81af145426040378dfe15cc01b406380e20ca201bc76100c61c8c00b8697006e1dd4373845101ae1ad2031c76114521b9c01b877506162214445867300de018c0b8832904fa279a031c0370eea1b9c1858885111619cc0dd86fe806f1bfc3f881450b1600dc3b9876100c61b34227857709b61c543918751059a1c4c0a98507100e238c17884410c3218142eb821b0a320e620a2c761006e1dcc2ce85c30dce1c543918a2902e20ca413e8307066500de0a287f10d6a05f43918113040e1dd437f803706360cf20bec1450fe205f435a40378dce097c44582e913ca218c3398131006e17c2081c83d1032031408141458ec21a5c00b86e70fe21c8c14781450d690df6046823486c70a2413d8092850f0cac0ed88150f6505ae143878680c7018c35a88750dfd018e1b187230dce097c19480630266051c0b58672828b1b9c0a280630a1e143434841bd837a049a1b1c3630d2e1b9c37f857303e220221bdc2d506eb04043ea436386c61bfa124c4cd0b36159424a849708a61b6c01284511095006616a8019049201741b2436f84a614a21b4c08d0b6903f611480fc86cf02342d94363802e21ba1afc21904010d56210822a80c30184007898086a7) (ReplayFast.packedGroup 6 0x2408280ed08020b5437a80330e0600640ce854506b607044a2840d08ba0a6c04a8059031a083427883568067002429f80830daa077c14d8031820a040416a80591136014c32d402f8012040416a802f00620b0436a80610f7100c6017811300121bec00380cb0e0a15ec076810105aa192432d80310e061fd422b85bb0a2a1b5444d81c11336077a018c02f010e044c00486fb000e032c382857b020a100416a8019011612f401886f502aa00cc1984061805e0164004810505aa00e602986d4805f0024082809305aa044c065831f0e09002640b82d50faa001c00481df0b0a076c0ec400980120b540ea800d81aa196a004c2d5001a001c200874b02c2002418a8092801b0c0c44d86d4800f003416a81070f82001c01780390eaa00ec36c4039805e001c378402f820e0b54089802f0ae6032c3ea8038805f0b5408381130faa0b240ef806101961c12006c72d04060b541ba86e5010a080c16a81b9066a0c84006820d11360d8c1818352801b1b9410181b905aa0684006833d0d6500363728203037200340ef813f00570c6417382e9017e00aa006c085005e0ce416a828b001a12f4244886b09290216042876d0dca080c09082d50dfa0a6c06e83750cb1037606e823a824306bc09040858dca02140ef820305aa03540dc829b136e226c0298658810b14fc102808300ba080c16a821705360214029820106f6196411dc0670069080610087590b99085e29f820501060174379820307be0e041e0829a840b080c16a829b00b21b941448217036a1bf2101c0070e421dbc08981490df9076618b823a83ab0b543e041a184f618ba015c02b114d048608a82970535001e00381210405001e0038187888e062a0a5c1b70da9001e00387b10655001e14981d905aa08140a5800709ca022c14381d5085e260c0d08381055a061c18683e90c920c3a156c293000e022c217838105aa0f0418682c483430b544c181d9066a06840c3830d05cd07560ea86e2850f06dc1fe86e282970a4c16a82ad05620a1c0a581070ece1d7c073818a85630ac415982bd0586052c32742c383b206bc0a586ec857b0acc1588293001e260415681d9057a19640d786e4857b062c14982d501cd0ace156818b03b2052c0db82b30dd9063628d818d12890ace14981d9036e003c4c082d501ce1b92158c101050d0ab60ec820505aa03541568643035e1b72156c1d9036e1b72143c7b30655080e0ec82d50406016418682c28403033c06f865883b30804143417d8312053e0bb809281431a6c228817f0d71015e0ec8384808f1a8c140867f01ee06f42be858b0ae61ac400b80a10d3e135447d86a1008e166c47182f10c2e18642e88057053e03144b540a1850219fc2b986b1002e1a843538845018220d202bc49700ae15ac245837d08c21022023c0f70d4e162c27f85070d720e740a7828f01421a7c08d8047009a1aac1da850b0a0a155c28a817c85031a8c14086a7051b044c0a44281837a062a10ec2f9010103e61f880f9081106f60de844d043a111c2b986b0843b15cc223826e837b06f437a858b123e203418082ff089a112c21f82f908b611ec1e8838f071a185427882f10b350806140832a837b0dac22386fb0b16203417f830108b615f448f844d087e112c351821d054a08040de8507099a0e420dec2ff0e0606f431942018afa116c40682ad056612f414682b1094610320dec515055a13bc290820b04020ae407b86851326036c0de80d0843b116c10e87e90c7a0f5c23d420183820ac449f8200855b15bc1568408851b0a3415c42b388b615ac1598406851b100c14642b38aca128448f42a588b6286a150c26b12490a4e16981df138d070e37680630d7504ee07b80f30276049431682bc817324a405c82b501de070c2e7420f835622a201cc8430dda083c34e80170e52114435d884504be00e2018c35b09120cfc2f1885b0a8a129441385ad06e6055c12884f30a8200c213ec4e5076a0e2211dc0090125083e37685730ece07c422886ba831b094401840d78616035c2da4175898e24f20b5c457078e00da0a1c183012503a61ee855881cf116c16e406580ca1b8a050c2d7066605e4149407f836a0b3c0ef82190516083a03bc179031a09f4170833280db091411e809f02c208ea032c06d00fe019438f81430e1e03a43498077051e0284358816b02ea1b2c16b844d01cd05d63b387f9089a050440c81170e8203dc1da875f07c200da0b5c0a10d62019438f807700fe1d9c0a1870f0b0613fc0ba82a502f205aa0bac58b089a053a0b5c18d02e9053e17983090222169c1ee8515065101de05e876500ca1c7c0748693056601da074c2d901d1050e182814280ef133403f876700ca1c7c3fc8453089a110c0a0807705e605ac36581430e1e0c040a988950b0e04720a1c2cd0666104413e407780fe1d9c2bb84cd0ff20504221844d08a6162c032871f109e169c28f851900ee05ac36588ad0fd210d40a7870f04fa0b344d2407780ca1c7c03f876706120c1413e870f01ce01dc16b86ca80cb01fc3b3806505661fe417780bc80cb01fc3b380650d9602f4097c433103501960da828b01421ac417782a11036091417982f900ca0ba4387812f007603040a142a189fe0bbc3fc407f80da0a842db406d80fe1c7c05086b105de01b442343ad8aee213a194c2850aad))) (q (q (ReplayFast.packedGroup 6 0x7b40d2831b03d100c635180130d4e005c33f828d005a1aea006c0130d4e0fd403d80270af21aac46085e310b6166c2208157089e16340184009804e02dc00986a7002e19fc1f186a3004e15e400486a500da01f4006869f05b6068c42f81f3042e122440081f70ca602140c9800480fb115c1d389230d7500362608515099215e4006807785e60be42dd86ba80db162c35d83a7008f06c40be402780261a9c1fa807b0d76005c33f80270d4a00b618c86a305a20ba436781f1042e1f1409e402789fe004c35380170cfe009c34f86a3035e0b6c1548507042e033435c8653036a04aa013c3f500f615e426484c1089e110427883510ca2141c04384930a51004e2bc86a300ee004c16b82cd05b21a7c352867f0992011c0db80b88027061c00980770b1619fc01386a5008e15e425e84891002209c24a808503ee02e41fb8005053a15c2013c30500ee271c0e0844700e6267c35c40138026141c35c4013804e19fc29f84ff00ee1a8c1928579097a1224282850b020e004c07182a90d3e069c0aa81b311f622e432986ab015606e401682f3087a01ca016c58b0b4e067c28a839d00f9004e33f84bd091214fc351832507ea110401681a7035e0554009869f01d602ac0dc402d820e0fd40e7802d01d602ec03682e880ef1aec22386a3073201dc16b82cd0d3e035c3524077873201da09dc071012503c62ac83ab012a0f9a021c4c9039615f448881fb03fa07e402182790276257c30640b989aa02e40e5820e818703c40618116838711440e140fb8496206408e83d300920f32053c0fb014d05e60c481c902f2075a058c0b10bd9005603186d080170054005412d89aa0cfc0ee40c78e0e1c3c00b868680270d14063400b8026002c153866c804f04b4013407780ee009a03fc07f004d01b60368026842f1ea401340118022009a10ac363004d083611c8026840b090c013420384ae009a038c071004d00ee01d8026806b00d401340918122009a0d1c1a3004d080612f8026805300a401341bf837e009a0fac9fd004d07c6442802683df226c01341e79362009a0f2c7e1004d019e033802683c309fc013406f80de009a0ecc223004d075e11f802683ab090401341d1847a009a0e7c245004d07262868026836706cc01341b58516009a050c765036a0282006c78d133a03b43f180f480130b440e7880f00120032050c447014106ee0318a10837315e42648351085218340e284a703fa07e44888278836f0cfc04341b58eca005c39381b50d720614223876482cf059c1ac82a280c71c0c03186b90ae606d62288764825704ac01341af836a009a031c1af0d36079c3b2801700c61c9a034c069004d06be38181f1004d018e03180268343098407ec221004d015e07e822900ba084c02b8299062106760db8026831b164431b40bd817a009a0c4c285004d019603286fa827b0c8c09e4179844a009a0bbc14f0d1105760d3815c82d70ed410583c282cb0d6c09141618a1e009a0adc869004d05560dd802682a315cc34240818b1626bc17d8080829f052434241238af2048a0a5c329004d050e00386ee81d3023407482ec825b01c4195412189a61bd208fc3ed117904564318026820f0a3c01341058b16151c0b585a48203065c0d640e7938a1a8a071c845004d037e07685a081bb11644a140b38166102a06ac2530be5033e12781d0819705cc0a140238602008a05cc4d50afa072c26088b3142a0d7431580b90b9e24a412981a9057207f409d40bf8ad6038a05ac507099a2572053c2f7056d008e079815108be056a00ec3470046007408e407d876a155a013c07d004d0296269857d037a22bc17f84590b4e081c12885250c5a285415a8361053a17441db804506ed028e0a08116810f113c24484950626165404281dc80c31524030854680fb111c22886a102fe01f2042c29f113d01f603e8447010901ce1ce80730665021622881850d41020e0af809280e705e41164061813609ca013c0270dc5016629281c905f626bc2ae85aa80af084c02b4055873e0da2029c1ef0a9100e605a80f707e500be0b2843a8033139400c400d84ba0624049400985a22202003c00700120622003c113000e032c0174007800e003406f80cf0cb6002416a81770071001e00680df019e196c0c9800708020b5415581ed007e017402c811f0dea0a6c12d874b0e0a122425f835b05ba118445884a506ee1494290833b03a200ce3018306801b00240198059029e00cc02a82d503b61b5400681db035e087c0d2403380120e6c16a812d12fe0404029814b05aa00241cd897f0312024c0d086d480630d444b6402f85361c1200cc05d07be0962004c0070012041407680190e0a00c40498033005e077c0fa835900e500ce00380190e0a116c2bd800901da0b542048567123e16a417980328063001c00c870508b615ec0048105020203b416a80310812159c48f831500670794073851d144e1bd2018c00708020b54018805d00aa0d9437a865b01ce0782018c1db05aa08541b186d480330a6c00c8009005e077c018402f800e00bc00481010802022c01986f50a8a0704018c0310da900ce02c82d5085e0a641c3865b03ae028a00cc007005e002408084010de6006410980330535014e01c865a806710bc02e80a5014e0e0419c834d0f7e196c0d381148033001c2bd84b90b3a) (ReplayFast.packedGroup 6 0x4d40a8813b008e04dc0a1813b008e009c17780b901aa015403140b98276009c02380e10172018a057c1af05b60362023c047017e1144046ca070195011e09d8135017a02fc2b98046805f0e5c1da802f006d011e26a82e3008e13ac38180d5002602bc37780eb02920b1428a88c70119011e177804708a623e42218989071a0bd440d40bd826a15cc09d80bf09d61c0c06a80b981f205f2017c3b502c604fc05e809f02b603d40ac80d102c20eca009c0b902ae0fb41d0801302b200bc20f813e802703d4009415b8296056c0ac414782c2056209dc6f1026f15cc09ac0bf02631144065407780ee1afa05fc147028a02fa088c0310256196a085c03b0166024a07cc10b01f1041e16989c302d103ee099813d017d03ce09a81370275030e09a8137017f00ec04940858a92145421f81110046021203ac0bb00e902ce07d813105d1017e059857901e61bd4263835b101a1eec2d485210a4a122401e85ad06720cfc37d839b00be206c0c586f0816712243eb84c90af2225c38187bb0b5214842928461007a030c37a835b0a8a16b40e28341076e02fc0598570818715e43dd85210a2a122426483b511a61bc41ce81070aae13fc4718801092a062c0d583a50d0a00b40618428807b21c4285803c81e7100404586bf0fae006444b806281b3036415440e9809a03bc07980f703f603a43a2839282db0d74091406b864a0bcc17c806b0ddd05ae17982f90dde001c0ef829105d208dc4ca416589e60afc18383c90bde12843cb4125891a049415b40138172004a0acc00b0ff900be0b6802e80fb01f42d3415787da02e420b40a7828e0514053415581d604520a4c0eb022101e628a8457002501be075827080230524098812b01220044331806f00f2051404941538e1a032a0a5c1c9029503e607c8110829b14540b2808c82930514093413f827e063a004c14d0011051e0b98008828b060c004413d82de002209bc171001101a6034800880df01bc00440e581ca002209ac181001104ce0bd800881a7034c00440d981b20022098c131001104be0a38008825704cc00441298b3a0fea08cc59d0b89004e2d98012822316d4009410b8636004a07dc31d002503e629a801281eb14bc009408d811a004a075c3190025023e177808e81d313740c840e3891207da06dc2ff0ed501ee2c2817480cf158c07a403580ce00d2015c07b0055032e015871e8097012c15040c181960022055c989127202aa05ec3a9002502ee08583b1082d02ae225843f015500ee01d801280cb111c015403b81fa1f4a015c06501421bec05e826f01421bec060801300120bbc070870f04aa0ba401d8283017600aa05ec6fb0182004c18c870f01c202f2032c0650df60304009839f089a02f2060c3250b3a01942e2853f07f6030206bc04d1032046c05683bc81830284032839f0026162c37d80c109fe166c17780bc81831bec0508065073e004c0a480a10df609bc00482ef00ca0e7c009881b065e0be438780d70e8203ec060803b025e1b2a06bc0a100ca0e7c009858b0df60ed4137800905de166c009859904de0024097881b065e1b2c179826309ca06bc03f81150aaa04640e840d5873e004a066c42104161094114822b08ae03b423d811b078e219205cc3a70025015e2178056816f27940044005899e001424e8501076d02ae19782650719029e0c48431012502662c5891e812304d40044087891e2862035c29100d5020e16282c703c6020a042c153072101f62c186ee80f3067404840778d86005c4c240738faa004a030c0d502b20182036c44d00bf0ffc06d800880ab023c023c2f7103500c61008008804f05fc00440138e0a004c0138728805b061400440278386210a009c5730ece009c009801702fe1a72013c5730f5d004e228800980121ac42b986a2801b20a41c583a30ce10026006853f0012071c018844f0a0e26ac22382f10882186431c837d121a1464461833f0a8e026c1ea4009888e1aec02a86a7001a005c33f86a300120b6c34f826d09b600b4352857d0a0e152428a8013004e115c03e80f90d65009e03b832c8027003413684db0a0e152428a854d0576238c2e8844f0c7e04b41ea805f012a0512004c0550d4e005c33f802d0d46002410b80130d3e06bc10680268027005c33f800d0d46141c00984cd0d4a238c15d804700bf002422b807d00be1aca02ac87301fa111c0b44031899a0032009c4cd104627e44f9400d80120fd435c800d0d3e086400986a700f6111c35d839f036a03a402a4027826e194a009c447001a1a7c00982d70d45004e35c800d0d3e0a5400482190026089c0b44013873a15641ee811100e5003626a800d0d720024223818b02d619fc03c86aa801b1ae4353800907ea01ec35d8447040a02341cf836701320ea40ad873a8013111c01380130d4e005c33f857900121acc04580310d4a0a04036800d0b36110422785690b1a029c1a880850d3e006435c8395065d021632884c10f1a246c1b7406d80261a9c00b867f001200c435286a3011601b416d869f098213240138489104e12540fb88e30d560ce41a1859700261a9c00b867f07be15e404284410852145c35c83b502520e02036c0130d4e005c33f80090d6600c435282810d76009c35183eb0af2085c25e8489100207dc0d38597055215c404280cd053a194c00281d903e2)) (q (ReplayFast.packedGroup 6 0x64023803b80760302023c573006f018c378403580660154005853f0232141c2c5800509aa07b42b986f104da00642a683c7006e009c0a28457065a0b8c49082f301061bba019c507001601543fc802985de1c3200cc4d5001614744008053133d001e01880e6800b281c00c8005031615cc378814301c2009a002c007000a0064005853f0232141c2668577072e041428a851d042615cc03b86f10dde018c17c8046800f041c00c850700160c9400287f90ae61a143778033006a028c016400580320014024857300161bc400386ef005201a410e40498316001600c83f5001600140a785070ff20bbc2b986f500921bbc0f280c08093002c28384cd0aee1fe4177858b05f2248404487bb031a10dc28f838b07960cec027810f0ada0492002c573000900ee07e8269062a26541754033801615dc26685070b16122428e89ad00c22312002c0190d0a1bc437a81070dde00b428384cd0016162c403814108a6110c08b811d033603bc0248045000a00ec3f488cf0776065c27a40298dea002c2c58833023e1bf200cca07002a002c0da857700520e6c01984e500ba006413e83590672016c118817c80b7122425e87bf034e204c1084033806600a401e857300d2016c037800b0b16017e0a186fd05f2017a02dc06900b601be005821d028501a6177802680b7002c2bb800f0a9e115c42782f90ddd00f602a870c806700a42b982ab00aa050c38640298016015400a81b5007a0dac1da84e50052016c38680330ae6018e0bb86fd0dde0be40b3403387ea00ca02dc4e5076a0dac0da83f504661c34019c573001612f424485770b161bbc49082f90f761454290855509fe12540718437074a10b2014c015007a13941cb83b5001601540bb81b50556016c03485730dfa00cc0ef820d00520a9c037806302561f32037c00b05de206c197808100d60bf41e680ed012e046a034c01500aa00f402d82ab09ca0e5c1da81b50e4200cc03f86f08067002c2bb858b091212f4045837f06721efc24a84ff0a0a142c2aa85150f76129c2d2819508c200cc067405b872e016c0d7807480b708cc25e8489080213941cb83b506d6002c2bb81b50de2016c00582ef0ff2110c4c4845309fe081c2aa862d0a2a05b202dc06305e6045402d8359095207041658029021200c419b4063801615dc3dd85150182076c038405b872e25d41bf83ef01a100f602a8015007a018c034857300b501a6005817707ea15cc00640638ae6018c10c83ed001615dc2c586f10dde248417c84570f76105c28a80ed10da07fa031c5730016003c1f6858b0de21bbc43f892080b708641b2800b02ee1bf437886ef05f20a8a01ec055002a06d402d803d00de01fc10c81b507da077c00585770b161bc4106802900c6196a01ec4bd001615dc244800f0b160f941d7841300d215cc1798317062a1bf43dd85a9012614942908095007901be1b2822e80b7005402a800b00de077c03f85770de2016c1b2835f0a2a089c3dd80c105f601ac17e82ef065e057c13b83cc80e30c540d0405b87da01bc0ef807f0432002c2bb81b50b161bc402d820d00520cdc031c109100601ac441400d897a002c2bb84890dfa1bc437a835b00f61484031800c80df002c2bb84bd001e12240da858b00b601a41798317062a1eec2d480930a2a115c1ee809f02b610ec17281f480d3002c0bb85730dfa002c24486f10dea0d6c2a2807b03821454290806303420302031c00b097a0bbc40d845308860cbc20d809b06f1016e00583ed0176104c22b83db07de105428a85570296051a02ac07102d1011e2c585a70a2a08d2009c38d048e040c486400b8016004c22680c280770eec24b403581da03dc1aa86fc802f04cc09e80928017015402380170196004c005805b089a15cc01d86ef0062042c075806f011e0554174887902220d3c01a403b802e032c089857300c60aac16f80310216023c01d8069010a07ac0f78078810b01a410c81e700f30444004405b80aa004c02380170196002c29f8507089a13340e68573006202cc085803b042a016c0a4815500f2082437a808703be084c0ae405b8a7e044c005801305be016c4d081eb034e0d2a02dc4cd0a0e01e437a80870426016c3c94079879e253c03c854680ef077c0ff40738ae6050a037c0eb016d002e023807700161134009400b808e015400b80cb002615cc00b80cb02260b8c0428113021601bc03980eb02aa03b4174811b0122265401f804d00161bd41ec8349081e1092042c01701961bbc01880b30216025403480ab011e166426a80170226238c04280650e06021c0c481a7039e05e40b0800b01220022047c0d301ca0a9a042c53f04da1e3c0e682f30109021e21f849d092e112c245842b0039019626a8017009a206408d80ef01d206ac0644047808e15cc0098685089a03ea02ac10d0025011e0098065021900be26681ba8027004c01d8168802702e409d8055026a011c05f8573022607b4377808700c60354009802f0dfa018c05e86f4810f0bbc197881b0496110c4c48507099a114c05a83bf011e04e44058383004a09241e285f90caa0dc41b681ad0a8e021c29540bd829a052205cc13b00aa04d4023811301720dac05f82ef0492018c06a802e817302fc177881b12720cbc17a8573017e044c0f686f501c2018c1e680d50026012442086fc80ab) (q (ReplayFast.packedGroup 6 0x13440c81a9023602b40644003801203cc0058019029e0014008843f089612f40718489092a004c1b5800f098a162c4d78007019615cc0018015082a11ec29083d1083500561b5800f0016001422b845b0b461bf4091841d06da16e2001c00b029e162c00287d7065a0eb437e845708be107400183cc8027002c0028007085a0074290862302460264309835c80130024000800d83ca005a004c0010032004407982ab000e032c00a85730016053c002858b0012013408d80ed00d61f5c19688d3075a099422f80d68013002c0a7800509aa238c225843f000e021c00481ab05fa0bec035800d01be004a00ac01101e6002c00280010032053c3fc844b087e001c065801b0ae6077c00f802100460bf417d806b064e03b40af88590152046c10a8015071a00fc10c848b0eee0842011c0050016053c225843f0aee0cb41d687bb049a117c28a80230e061ffc2cf4023800a14fc1af83cd06b226e2010c00b029e001400380870dea069c109800900d603b40af811b042a164a004c00b0b1600143eb83ad08ae002200fc02f001600640a7800501e6162c00380cb0ae6048406686fd01321f5c28a816a80230064010801901e6000415580070196007c00880190016162c00082ab029e26bc002800b0a16141421f8599040e0cbc48083b90bea025c15280fe8023006400880218b32002c00288ff11f224041dc4011803203cc00082ab000e032c008801f80e6006a008c0f3000e032c2b980050032002c0a7857701e6141c00a850b0a0a13fc09486bf0406004428a87bb01ba106c035800381da02a2000c0050016001c07980cb000212f4001810d089615cc37784c10a420082001c01f000212f4244800b01e6162c0028007019600640018177003602bc02f842312a201b2001c001003203cc0058577000e032c2b986ef05f2000c29087ba803f000425e80f3000a001c06585050a16007c08689eb0043002c02c800505f222cc4ec88af009624ca00fc00b01e6007c0bb801b003202bc37782f90bed007e07985050002001c065857300061bba00cc0f3000e054a000c00b01e6162c0028577000e032c00084d5021a0064471843f003e05dc2b986ef05f206f43dd83ad0dfa115c22f842300120cb4036826504d60ce40b2401f81e6002c0028007019615cc37782f9037a2484469845700ca002200cc0f30a161414283800b0aee0014086858b000e032c2b986ef05f20cb403e819f121d0006079800b003200040bb800b01e600142bb80070196006c05786f10dde0be40de86fd0846015c090843f089601b419c87bb083209341964001803203cc0058005025215dc00380cb087e112c0008573140e1bbc17c8023065a1eec06d8515003e02242cf401f8226001c0658005001600540da8219006e033407883cc800303cc0008706803303cc0058005025213fc2838015003205dc079800b000a04a42bb801b040602bc28a86f10f921bba00dc00701e6023200cc4ff000e03cc06585050a16006450384d30016162c0028577040614543dd8099082a0374103862d06c226e4052841b0e0d006607984ff000e032c5038011801615dc00380f3019600141018515013226d422b857300110036005800508ae116c00680090c56013440c89e10b9d0036005800508ae116c23c83610436002637e84250de9000e002844b087e122400581bd0b1615dc003837d040e189c31680030ae20a7414f85d100120d0402280190f7d002625e800b000a06f4003835d003a019c3df801b0235000e01c80b1022d000600084d3000a10fc225800b037a162c00387f905e2185c30c861b0c4e17e41be848b0006007400f849a8007002c2bb8007068e126c0d68003033218442b840018012001421f844b001606f42c58577000e003428285990eba081c23c86270c5a0d84000801d13720292000c3070c1e180c2fe8207001615dc2c5875d002200042b68499003f006c00cc02102390006005857700020bfc20287ba800300040058005004615dc1dc81d304ea010415c809d003e0472008c00b000a162c2bb8007002206b400181990e2d004600585770932109c2b6848d01de28540e982ff056d00360058005004606f42bb87f905e2185c30c8615001a18b41be836113720abc1c785230f75003600386170c32189c1be848b121a125c01283468013002c002858b099a141c403843f08960022003c447000b00140068007005a032a006c00d000e009a006c00500aa002c0158007001a00440508145003205840e481590122049a00cc0070182001402a800b005600340bb84d50aee004405081e111f6113c00c871901fa074401481d5034e04bc17582f3062a1eec02180c68023002c227858b09aa0042014c3b50416029a00cc12d018a2062008c507100e238c22089fb00161814482837c801b01540028007001600ac00886c280130bc400586170c3217e41be848b0a02243428c84f5004a0402003c055026200160148027000a002c014805507ea05dc00383ed072e15cc37e800d0dea013401d88410ddd001e00c8055005215cc3818005007a07b400581770062001c1ff8267018200240f080fd012206fa018c5730062039c1ff8145069a049c09582a68053001402a800b005215cc37887f90a0a002c028881a8033002c002805503da14fc2838033006a0fb41cd839709da) (ReplayFast.packedGroup 1 0x1089a0012000c001001a002425e848900320044002800b000e053c400843f0896038c24a80130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2288038 : (runProg 6 (evenMask 217) (s2288038,get4 s2288038 0) p2288038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h3 h22 h26 h28 h33 h44 h46 h50 h58 h60 h62 h64 h80 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2288038 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z998,Z2170,Z3501⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1213,(R u80 Z2470 80),Z3940⟩,⟨Z522,Z1572,(R u50 Z2754 50),(R Z4029 u26 26)⟩,⟨(R u80 Z798 80),Z1866,(R u57 Z3011 57),(R u80 Z798 80)⟩⟩,⟨⟨(R u1 Z43 1),(R u93 Z1051 93),Z2251,Z3613⟩,⟨(R u80 (R u71 Z365 71) 80),(R (R Z1256 u26 26) u29 29),Z2606,(R Z3961 u22 22)⟩,⟨(R u80 Z577 80),Z1598,Z2817,Z4071⟩,⟨(R u65 Z843 65),Z1905,Z3226,(R u65 Z843 65)⟩⟩,⟨⟨Z152,(R Z1126 u94 94),(R u62 (R u46 Z2335 46) 62),Z3692⟩,⟨Z440,Z1384,(R u50 Z2651 50),Z3982⟩,⟨(R u46 Z671 46),(R u50 Z1728 50),Z2862,Z4105⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),Z3310,Z917⟩⟩,⟨⟨Z189,Z1177,Z2394,Z3900⟩,⟨Z482,(R Z1445 u124 124),Z2680,(R Z4007 u22 22)⟩,⟨(R u80 (R u71 Z739 71) 80),(R (R Z1791 u3 3) u33 33),(R u57 Z2921 57),Z4133⟩,⟨Z958,Z2055,Z3352,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1004,(R (R Z2193 u44 44) u171 171),Z3525⟩,⟨(R u71 Z322 71),Z1220,(R u57 (R u50 Z2490 50) 57),Z3945⟩,⟨Z535,(R u93 Z1582 93),(R u62 Z2767 62),Z4037⟩,⟨(R u80 Z802 80),Z1870,(R u57 Z3015 57),(R u80 Z802 80)⟩⟩,⟨⟨(R u65 Z63 65),(R u93 Z1064 93),Z2258,Z3642⟩,⟨(R u71 Z370 71),(R (R Z1335 u89 89) u94 94),(R Z2618 u179 179),Z3967⟩,⟨(R u80 Z589 80),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2830,Z4078⟩,⟨(R u50 Z868 50),(R u101 Z1932 101),(R (R Z3234 u64 64) u191 191),(R u50 Z868 50)⟩⟩,⟨⟨Z159,(R u7 Z1135 7),(R u46 Z2342 46),Z3746⟩,⟨(R Z465 u26 26),(R (R Z1391 u89 89) u123 123),(R u60 Z2656 60),Z3989⟩,⟨Z683,Z1749,(R (R Z2881 u64 64) u184 184),Z4114⟩,⟨Z924,Z2022,(R (R Z3316 u124 124) u126 126),Z924⟩⟩,⟨⟨Z287,Z1191,Z2406,Z3910⟩,⟨Z486,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z2695 u114 114) u124 124),(R Z4012 u22 22)⟩,⟨(R u71 Z746 71),Z1817,(R u57 Z2925 57),Z4140⟩,⟨Z968,Z2061,Z3385,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1019,Z2214,Z3559⟩,⟨(R u71 Z332 71),Z1224,(R u57 Z2506 57),Z3950⟩,⟨Z544,Z1588,(R (R Z2800 u114 114) u126 126),Z4042⟩,⟨(R u80 Z809 80),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3116 57),(R u80 Z809 80)⟩⟩,⟨⟨(R u65 Z70 65),Z1106,Z2267,Z3661⟩,⟨(R u1 Z396 1),Z1358,(R Z2643 u113 113),Z3971⟩,⟨(R u93 Z628 93),(R u80 Z1651 80),Z2837,Z4086⟩,⟨Z892,(R u101 Z1941 101),Z3257,Z892⟩⟩,⟨⟨Z179,(R u7 Z1148 7),(R u62 (R u46 Z2348 46) 62),Z3820⟩,⟨Z472,Z1423,(R u50 Z2660 50),Z3995⟩,⟨(R u7 Z716 7),(R Z1759 u114 114),Z2906,Z4118⟩,⟨(R Z938 u3 3),Z2029,Z3321,(R Z938 u3 3)⟩⟩,⟨⟨Z292,Z1202,Z2414,Z3920⟩,⟨Z497,(R (R (R Z1521 u22 22) u26 26) u29 29),(R u37 Z2703 37),(R Z4019 u26 26)⟩,⟨(R u80 Z787 80),Z1831,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4148⟩,⟨Z973,(R u57 Z2080 57),Z3417,Z973⟩⟩⟩,⟨⟨⟨Z35,Z1023,(R (R Z2220 u105 105) u123 123),Z3602⟩,⟨(R u7 Z341 7),Z1228,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3955⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u93 Z1592 93),Z2808,Z4067⟩,⟨(R u1 Z819 1),(R u101 Z1896 101),(R u62 (R u46 Z3178 46) 62),(R u1 Z819 1)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1121,(R u101 Z2317 101),Z3668⟩,⟨(R u65 Z415 65),(R (R Z1365 u28 28) u155 155),Z2647,Z3976⟩,⟨(R u93 Z641 93),Z1712,Z2853,Z4096⟩,⟨Z904,(R u37 (R u7 Z1971 7) 37),(R Z3262 u123 123),Z904⟩⟩,⟨⟨Z184,(R u71 Z1169 71),Z2385,Z3866⟩,⟨Z478,Z1432,(R u60 Z2664 60),(R Z4002 u22 22)⟩,⟨(R u7 Z725 7),Z1765,Z2910,Z4125⟩,⟨Z947,Z2050,Z3325,Z947⟩⟩,⟨⟨(R u7 Z306 7),(R Z1206 u22 22),(R u46 Z2437 46),Z3930⟩,⟨Z509,Z1560,(R u101 Z2736 101),(R Z4024 u26 26)⟩,⟨(R u80 Z794 80),(R (R Z1843 u44 44) u164 164),(R u60 (R u57 Z3001 57) 60),(R u80 Z794 80)⟩,⟨(R (R Z992 u28 28) u148 148),(R u46 Z2124 46),Z3491,(R (R Z992 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z999,Z2185,Z3506⟩,⟨(R u71 Z319 71),Z1215,(R u80 Z2471 80),(R Z3941 u22 22)⟩,⟨Z523,(R Z1579 u29 29),(R u62 Z2755 62),(R Z4030 u26 26)⟩,⟨(R u80 Z799 80),Z1867,(R u57 Z3012 57),(R u80 Z799 80)⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1054 93),Z2253,Z3632⟩,⟨(R u71 Z367 71),Z1328,Z2613,(R Z3962 u26 26)⟩,⟨(R u80 Z578 80),Z1604,Z2821,Z4072⟩,⟨(R u65 Z849 65),(R u46 (R u37 Z1907 37) 46),Z3231,(R u65 Z849 65)⟩⟩,⟨⟨Z155,(R Z1127 u94 94),(R u62 (R u46 Z2339 46) 62),Z3701⟩,⟨Z441,(R Z1388 u89 89),(R u60 Z2652 60),Z3984⟩,⟨(R (R Z673 u16 16) u142 142),(R u50 Z1729 50),Z2863,Z4107⟩,⟨Z919,(R u101 (R u71 Z1999 71) 101),(R (R Z3311 u124 124) u126 126),Z919⟩⟩,⟨⟨Z192,Z1182,Z2398,(R Z3902 u22 22)⟩,⟨Z483,(R Z1446 u124 124),Z2683,(R Z4008 u22 22)⟩,⟨(R u80 (R u71 Z740 71) 80),Z1799,(R u57 Z2922 57),Z4135⟩,⟨Z961,Z2056,Z3359,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1014,(R (R Z2194 u44 44) u171 171),Z3545⟩,⟨(R u71 Z327 71),Z1221,(R u57 (R u50 Z2493 50) 57),Z3947⟩,⟨Z538,(R u93 Z1583 93),(R u62 (R u50 Z2770 50) 62),Z4039⟩,⟨(R u80 Z803 80),(R u37 Z1873 37),(R u62 (R u57 Z3106 57) 62),(R u80 Z803 80)⟩⟩,⟨⟨(R u65 Z65 65),(R u93 Z1067 93),Z2260,Z3644⟩,⟨Z387,Z1341,(R Z2620 u179 179),Z3968⟩,⟨(R u80 Z591 80),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2832,Z4080⟩,⟨(R u50 Z880 50),(R u101 Z1934 101),(R (R Z3235 u64 64) u191 191),(R u50 Z880 50)⟩⟩,⟨⟨Z160,(R u7 Z1137 7),(R u62 (R u46 Z2343 46) 62),Z3752⟩,⟨Z467,(R (R Z1393 u89 89) u123 123),Z2657,Z3990⟩,⟨(R u80 Z689 80),Z1751,(R (R Z2884 u64 64) u184 184),Z4115⟩,⟨Z926,Z2023,Z3317,Z926⟩⟩,⟨⟨Z288,Z1199,Z2409,Z3914⟩,⟨Z488,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z2697 u114 114) u124 124),(R Z4013 u22 22)⟩,⟨(R u71 Z748 71),Z1818,(R u57 Z2926 57),Z4142⟩,⟨Z969,(R u57 Z2067 57),Z3386,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1020,(R (R Z2217 u105 105) u123 123),Z3560⟩,⟨(R u71 (R Z333 u69 69) 71),Z1225,(R u50 Z2560 50),Z3951⟩,⟨Z546,Z1589,(R (R Z2804 u114 114) u126 126),Z4043⟩,⟨Z811,(R u101 Z1889 101),(R u57 Z3117 57),Z811⟩⟩,⟨⟨(R u65 Z71 65),Z1108,(R Z2270 u124 124),Z3663⟩,⟨(R u1 Z401 1),(R (R Z1362 u28 28) u155 155),(R (R Z2644 u113 113) u123 123),Z3972⟩,⟨(R u93 Z631 93),(R Z1654 u94 94),Z2839,Z4088⟩,⟨Z895,(R Z1957 u110 110),(R (R Z3258 u123 123) u125 125),Z895⟩⟩,⟨⟨Z180,(R u7 Z1149 7),(R u62 (R u46 Z2349 46) 62),Z3823⟩,⟨Z473,Z1425,(R u60 (R u50 Z2661 50) 60),Z3998⟩,⟨(R u7 Z720 7),(R Z1761 u114 114),Z2907,Z4119⟩,⟨(R Z940 u3 3),Z2031,Z3322,(R Z940 u3 3)⟩⟩,⟨⟨Z293,(R Z1203 u22 22),Z2415,Z3922⟩,⟨Z499,Z1553,(R u37 Z2712 37),(R Z4021 u26 26)⟩,⟨(R u80 Z788 80),(R (R Z1839 u44 44) u164 164),(R u122 (R u121 Z2982 121) 122),Z4149⟩,⟨Z976,(R Z2086 u33 33),Z3424,Z976⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1044 u5 5) u22 22) u29 29),(R Z2221 u123 123),Z3604⟩,⟨(R u7 Z344 7),Z1233,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3956⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R u93 Z1594 93),Z2810,Z4068⟩,⟨(R u1 Z827 1),(R u101 Z1898 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u1 Z827 1)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1123 u94 94),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3670⟩,⟨(R u65 Z418 65),(R (R Z1366 u28 28) u155 155),(R u50 Z2648 50),Z3979⟩,⟨(R u93 Z644 93),(R u50 Z1724 50),Z2855,Z4102⟩,⟨Z907,(R u37 (R u7 Z1973 7) 37),(R (R Z3263 u123 123) u125 125),Z907⟩⟩,⟨⟨Z186,(R u71 Z1171 71),Z2388,Z3868⟩,⟨Z479,Z1434,(R u60 Z2665 60),(R Z4004 u22 22)⟩,⟨(R (R Z728 u16 16) u143 143),Z1773,Z2911,Z4130⟩,⟨Z948,Z2051,Z3327,Z948⟩⟩,⟨⟨(R u7 Z314 7),Z1209,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3932⟩,⟨Z512,Z1562,(R u101 Z2742 101),(R Z4025 u26 26)⟩,⟨(R u80 Z795 80),(R (R Z1844 u44 44) u164 164),(R u60 (R u57 Z3002 57) 60),(R u80 Z795 80)⟩,⟨(R (R Z994 u28 28) u148 148),(R u46 Z2135 46),Z3495,(R (R Z994 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1000,Z2188,Z3522⟩,⟨(R u71 Z320 71),Z1217,(R u80 Z2480 80),(R Z3942 u26 26)⟩,⟨Z525,(R u93 Z1580 93),(R u62 (R u50 Z2758 50) 62),(R Z4033 u26 26)⟩,⟨(R u80 Z800 80),Z1868,(R u57 Z3013 57),(R u80 Z800 80)⟩⟩,⟨⟨(R u1 Z45 1),(R u93 Z1058 93),Z2254,Z3633⟩,⟨(R u80 (R u71 Z368 71) 80),(R u122 Z1329 122),(R Z2615 u179 179),Z3963⟩,⟨(R u80 Z579 80),Z1606,Z2824,Z4074⟩,⟨(R (R Z859 u89 89) u113 113),(R u46 (R u37 Z1910 37) 46),(R (R Z3232 u64 64) u191 191),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z156,(R Z1128 u94 94),(R u46 Z2340 46),Z3703⟩,⟨Z444,(R (R Z1389 u89 89) u123 123),Z2653,Z3986⟩,⟨(R u80 Z679 80),(R u50 Z1732 50),Z2875,Z4109⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),(R (R Z3312 u124 124) u126 126),Z921⟩⟩,⟨⟨Z247,Z1187,Z2401,(R Z3904 u26 26)⟩,⟨Z484,(R u93 Z1487 93),Z2692,(R Z4009 u22 22)⟩,⟨(R u71 Z742 71),Z1813,(R u57 Z2923 57),Z4136⟩,⟨Z964,Z2057,Z3382,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1017,(R (R Z2195 u44 44) u171 171),Z3546⟩,⟨(R u71 Z328 71),Z1222,(R u57 (R u50 Z2497 50) 57),Z3948⟩,⟨Z540,Z1584,Z2783,Z4040⟩,⟨(R u80 Z804 80),(R u37 Z1879 37),(R u62 (R u57 Z3110 57) 62),(R u80 Z804 80)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1072 u69 69),Z2262,Z3645⟩,⟨(R u1 Z389 1),Z1353,(R (R Z2641 u113 113) u123 123),Z3969⟩,⟨Z596,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2833,Z4083⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1937 101),(R (R Z3236 u64 64) u191 191),(R (R Z885 u22 22) u26 26)⟩⟩,⟨⟨Z161,(R u7 Z1139 7),(R u62 (R u46 Z2345 46) 62),Z3754⟩,⟨Z469,Z1421,(R u60 (R u50 Z2658 50) 60),Z3992⟩,⟨(R (R Z703 u94 94) u110 110),Z1753,(R (R Z2885 u64 64) u184 184),Z4116⟩,⟨Z932,Z2025,Z3318,Z932⟩⟩,⟨⟨Z289,Z1200,Z2411,Z3916⟩,⟨Z493,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z2699 u114 114) u124 124),(R Z4016 u22 22)⟩,⟨(R u71 Z749 71),Z1822,(R u57 Z2927 57),Z4143⟩,⟨Z970,(R u57 Z2074 57),Z3388,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1021,(R Z2218 u105 105),Z3599⟩,⟨Z334,Z1226,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3952⟩,⟨Z548,(R u93 Z1590 93),Z2806,Z4046⟩,⟨(R u1 Z814 1),(R u101 Z1890 101),(R u62 (R u46 Z3166 46) 62),(R u1 Z814 1)⟩⟩,⟨⟨Z87,Z1109,(R Z2273 u124 124),Z3665⟩,⟨(R u1 Z402 1),(R (R Z1363 u28 28) u155 155),(R Z2645 u123 123),Z3973⟩,⟨(R u93 Z635 93),(R u101 (R u65 Z1692 65) 101),Z2841,Z4090⟩,⟨Z901,Z1958,(R (R Z3259 u123 123) u125 125),Z901⟩⟩,⟨⟨Z181,(R u71 Z1163 71),(R u46 Z2351 46),Z3824⟩,⟨Z476,Z1428,(R u60 (R u50 Z2662 50) 60),(R (R Z3999 u22 22) u26 26)⟩,⟨(R u7 Z722 7),(R Z1762 u114 114),Z2908,Z4123⟩,⟨(R Z943 u3 3),Z2033,Z3323,(R Z943 u3 3)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1204 u22 22),Z2432,Z3924⟩,⟨Z500,Z1558,(R Z2722 u181 181),(R Z4022 u26 26)⟩,⟨(R u80 Z790 80),(R (R Z1840 u44 44) u164 164),(R (R (R u122 (R Z2998 u114 114) 122) u124 124) u126 126),Z4152⟩,⟨Z982,Z2117,Z3425,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R Z2222 u105 105) u123 123),Z3608⟩,⟨(R (R Z360 u16 16) u136 136),(R u57 Z1250 57),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3959⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R u93 Z1595 93),Z2811,Z4069⟩,⟨(R Z833 u145 145),(R u101 Z1899 101),Z3211,(R Z833 u145 145)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1124 u94 94),(R u46 Z2330 46),Z3689⟩,⟨(R u65 Z424 65),Z1372,(R u60 (R u50 Z2649 50) 60),(R Z3980 u22 22)⟩,⟨(R Z647 u69 69),Z1725,Z2858,Z4103⟩,⟨(R Z913 u114 114),(R u37 (R u7 Z1974 7) 37),Z3298,(R Z913 u114 114)⟩⟩,⟨⟨Z187,(R u71 Z1172 71),Z2389,Z3896⟩,⟨Z480,Z1437,(R u60 Z2667 60),(R Z4005 u22 22)⟩,⟨(R u80 (R u71 Z733 71) 80),(R (R Z1787 u3 3) u33 33),(R u57 Z2919 57),Z4131⟩,⟨Z950,Z2053,Z3328,Z950⟩⟩,⟨⟨(R u7 Z315 7),Z1210,Z2467,Z3938⟩,⟨(R Z515 u3 3),Z1563,(R (R Z2748 u113 113) u125 125),(R Z4026 u26 26)⟩,⟨(R u80 Z796 80),Z1852,(R u60 (R u57 Z3003 57) 60),(R u80 Z796 80)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3496,(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1001,(R (R Z2191 u44 44) u171 171),Z3524⟩,⟨(R u71 Z321 71),Z1219,(R Z2482 u110 110),Z3943⟩,⟨Z529,(R u93 Z1581 93),(R u62 (R u50 Z2764 50) 62),Z4035⟩,⟨(R u80 Z801 80),Z1869,(R u57 Z3014 57),(R u80 Z801 80)⟩⟩,⟨⟨(R u65 Z62 65),(R u93 Z1060 93),Z2256,Z3635⟩,⟨(R u80 (R u71 Z369 71) 80),(R u122 Z1330 122),(R Z2616 u179 179),Z3965⟩,⟨(R u80 Z583 80),Z1608,Z2829,Z4075⟩,⟨Z864,(R u46 (R u37 Z1913 37) 46),(R (R Z3233 u64 64) u191 191),Z864⟩⟩,⟨⟨Z158,Z1129,(R u62 (R u46 Z2341 46) 62),Z3706⟩,⟨Z455,(R (R Z1390 u89 89) u123 123),(R u60 Z2655 60),Z3988⟩,⟨(R u80 Z680 80),(R Z1734 u33 33),(R (R Z2880 u64 64) u184 184),Z4110⟩,⟨Z922,Z2011,(R (R Z3313 u124 124) u126 126),Z922⟩⟩,⟨⟨Z285,Z1189,Z2404,Z3906⟩,⟨Z485,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z2694 u114 114) u124 124),(R Z4010 u22 22)⟩,⟨(R u71 Z745 71),Z1814,(R u57 Z2924 57),Z4139⟩,⟨Z966,Z2059,Z3384,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1018,Z2203,Z3551⟩,⟨(R u71 Z331 71),Z1223,(R u57 Z2503 57),Z3949⟩,⟨Z541,Z1585,Z2795,Z4041⟩,⟨(R u80 Z805 80),(R u37 Z1880 37),(R u62 (R u57 Z3111 57) 62),(R u80 Z805 80)⟩⟩,⟨⟨(R u65 Z68 65),Z1105,Z2264,Z3651⟩,⟨(R u1 Z395 1),Z1355,(R (R Z2642 u113 113) u123 123),Z3970⟩,⟨Z599,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2834,Z4084⟩,⟨Z891,(R u101 Z1938 101),Z3245,Z891⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1146 7),(R u62 (R u46 Z2346 46) 62),Z3756⟩,⟨Z470,Z1422,(R u50 Z2659 50),Z3994⟩,⟨Z705,Z1756,Z2896,Z4117⟩,⟨Z935,Z2028,Z3319,Z935⟩⟩,⟨⟨Z290,Z1201,Z2412,Z3919⟩,⟨Z496,(R u62 Z1516 62),Z2700,(R Z4017 u26 26)⟩,⟨(R u80 Z785 80),Z1828,(R u57 Z2928 57),Z4146⟩,⟨Z971,(R u57 Z2076 57),Z3390,Z971⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1022,(R (R Z2219 u105 105) u123 123),Z3601⟩,⟨(R u7 Z340 7),Z1227,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3953⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R u93 Z1591 93),Z2807,Z4066⟩,⟨(R u1 Z817 1),(R u101 Z1895 101),(R u62 (R u46 Z3168 46) 62),(R u1 Z817 1)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1112,(R u46 (R u37 Z2278 37) 46),Z3666⟩,⟨(R Z410 u137 137),(R (R Z1364 u28 28) u155 155),(R (R Z2646 u113 113) u123 123),Z3975⟩,⟨(R u93 Z637 93),(R u101 (R u65 Z1698 65) 101),Z2843,Z4094⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),(R (R Z3260 u123 123) u125 125),Z902⟩⟩,⟨⟨Z182,(R u71 Z1167 71),Z2382,Z3854⟩,⟨Z477,Z1431,(R u50 Z2663 50),(R Z4000 u22 22)⟩,⟨(R u7 Z723 7),(R Z1763 u114 114),Z2909,Z4124⟩,⟨Z945,Z2034,Z3324,Z945⟩⟩,⟨⟨(R u7 Z304 7),(R Z1205 u22 22),Z2435,Z3926⟩,⟨Z503,Z1559,(R u101 Z2729 101),(R Z4023 u26 26)⟩,⟨(R u80 Z791 80),(R (R Z1842 u44 44) u164 164),(R u60 (R u57 Z3000 57) 60),Z4158⟩,⟨Z989,(R u46 Z2122 46),Z3427,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1050,Z2250,Z3610⟩,⟨(R u80 (R u71 Z362 71) 80),(R u57 Z1251 57),Z2594,Z3960⟩,⟨Z574,Z1597,Z2815,Z4070⟩,⟨(R u65 Z840 65),(R u101 (R Z1904 u69 69) 101),Z3225,(R u65 Z840 65)⟩⟩,⟨⟨Z141,Z1125,(R u62 (R u46 Z2332 46) 62),Z3691⟩,⟨(R (R Z436 u89 89) u105 105),Z1373,(R u50 Z2650 50),(R Z3981 u26 26)⟩,⟨Z652,(R u50 Z1726 50),Z2859,Z4104⟩,⟨(R Z914 u114 114),(R u101 (R u71 Z1988 71) 101),Z3300,(R Z914 u114 114)⟩⟩,⟨⟨Z188,(R u71 Z1175 71),Z2392,Z3898⟩,⟨Z481,(R Z1443 u124 124),Z2679,(R Z4006 u22 22)⟩,⟨(R u80 (R u71 Z736 71) 80),(R (R Z1788 u3 3) u33 33),(R u57 Z2920 57),Z4132⟩,⟨Z952,Z2054,Z3351,Z952⟩⟩,⟨⟨(R u7 Z316 7),Z1212,Z2469,Z3939⟩,⟨(R Z519 u3 3),Z1571,Z2753,(R Z4027 u26 26)⟩,⟨(R u80 Z797 80),Z1865,(R u57 Z3010 57),(R u80 Z797 80)⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2165 u105 105) u110 110),Z3500,(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2288038 ok2288038)
