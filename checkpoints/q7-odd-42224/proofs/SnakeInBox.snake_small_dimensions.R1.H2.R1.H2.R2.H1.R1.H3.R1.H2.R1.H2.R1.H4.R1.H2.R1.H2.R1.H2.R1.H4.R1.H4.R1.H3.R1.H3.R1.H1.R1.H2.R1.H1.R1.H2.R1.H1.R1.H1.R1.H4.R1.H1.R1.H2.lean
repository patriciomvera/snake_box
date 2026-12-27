import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2480165 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15435874383) (lf 286725) (lf 286725)) (lf 7449485359) (lf 119311441666201) (lf 16980599003)) (node (lf 1695919) (lf 12953510069) (lf 15504007331) (lf 3244301)) (node (lf 17593863946248) (lf 1613893) (lf 132506789388457) (lf 1695879)) (node (lf 11476983971) (lf 13758931085) (lf 9372022478413690945710) (lf 123157382692916))) (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 62125695688745) (lf 139103322218701) (lf 140754468946140)) (node (lf 1204243) (lf 137451705548954) (lf 1892455) (lf 3309867)) (node (lf 17593931038732) (lf 56630687899719) (lf 62129722712165) (lf 10201194520)) (node (lf 99517413531813) (lf 62128917192781) (lf 9445818464107210014896) (lf 16107618416))) (node (node (lf 1630343) (lf 106114751766673) (lf 140202833862815) (lf 9445881521099733975230)) (node (lf 1677893637) (lf 140200686117047) (lf 9076870068535266394278) (lf 3195211)) (node (lf 14966841503) (lf 128106595147973) (lf 139104396091621) (lf 11274936360)) (node (lf 127005875314855) (lf 8265082710607389065360) (lf 2056439) (lf 13423370312))) (node (node (lf 110512261243017) (lf 12282388643) (lf 141302345474265) (lf 1157563658807279808)) (node (lf 47830433718291) (lf 35738289143840) (lf 7584161893) (lf 3285391)) (node (lf 53330676293657) (lf 1925327) (lf 69826572574767) (lf 1695916)) (node (lf 8560081976655523119240) (lf 1761367) (lf 8523800663) (lf 17046683715)))) (node (node (node (node (lf 1204357) (lf 16912449615) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 6107586587) (lf 2089211)) (node (lf 5435957261) (lf 12953510041) (lf 55531981545509) (lf 3260687)) (node (lf 14563877013) (lf 55530236715013) (lf 1080992018976014504) (lf 15436144742)) (node (lf 1351717) (lf 8707854109071898083468) (lf 62129856716849) (lf 138550545711156))) (node (node (node (lf 4630814725) (lf 131956697071716) (lf 4630814725) (lf 4630814725)) (lf 62125695639569) (lf 69825498701915) (lf 69827243663455)) (node (lf 3025491222364862709779) (lf 68723839311925) (lf 4353900032388126785574) (lf 3277107)) (node (lf 2214846487) (lf 127008023060679) (lf 62129722662989) (lf 125354526933016)) (node (lf 99517413499013) (lf 62127843385361) (lf 9445818463007429755056) (lf 13087801408))) (node (node (lf 40133852274697) (lf 132503030800529) (lf 9371954918371161129118) (lf 141304359002353)) (node (lf 3556974613) (lf 12819292319) (lf 9076870067985174806694) (lf 3342667)) (node (lf 6509830175) (lf 8560226109437932765320) (lf 139104396091565) (lf 125355600674856)) (node (lf 8486285992611741450374) (lf 745555) (lf 2056419) (lf 14362001475))) (node (node (lf 112711552868493) (lf 1482805) (lf 9445746397715736690848) (lf 3227907)) (node (lf 118207768879251) (lf 17248559295) (lf 57731139051561) (lf 3187075)) (node (lf 123708011454623) (lf 1053962173398220994) (lf 110620845065368920025317422) (lf 15436447846)) (node (lf 11611234467) (lf 531472590289027094) (lf 17114783927) (lf 123158724870216)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 11745452199) (lf 16846135515) (lf 8389607532)) (node (lf 3288604689) (lf 12148088985) (lf 468429893160960036) (lf 3211543)) (node (lf 1269787) (lf 125907840344261) (lf 7449960547) (lf 92369177608216)) (node (lf 29139809902597) (lf 778319) (lf 508967238012370992) (lf 1597622))) (node (node (node (lf 11074117765) (lf 138553901154406) (lf 11074117765) (lf 11074117765)) (lf 97318524526761) (lf 69825364451415) (lf 572024230805094462)) (node (lf 14161240211) (lf 69823350956079) (lf 128108608643239) (lf 3178821)) (node (lf 4228112407) (lf 1646665) (lf 13429788193594314408012) (lf 139648178307096)) (node (lf 8412490009117514285188) (lf 132505178579145) (lf 974899) (lf 117660629778496))) (node (node (lf 9740205143287027277828) (lf 3557187619) (lf 6510329888) (lf 141304358904001)) (node (lf 3556941829) (lf 140200551833775) (lf 57731273498697) (lf 3211615)) (node (lf 2214797329) (lf 647245) (lf 130307497500845) (lf 139649252048936)) (node (lf 22542605918217) (lf 14698569875) (lf 1859763) (lf 15301640259))) (node (node (lf 647199) (lf 29140413874196) (lf 7181475939) (lf 3326211)) (node (lf 118209782145171) (lf 565315) (lf 7047028777) (lf 1409159)) (node (lf 123708011454609) (lf 7315497029) (lf 140203907735783) (lf 12215287860)) (node (lf 130303739125901) (lf 9076798002144061571270) (lf 2056315) (lf 138551887888456)))) (node (node (node (node (lf 873787397950718084) (lf 138552827412566) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 14967070875) (lf 141304224768221)) (node (lf 11879456905) (lf 105565197238424) (lf 8707908163813707907236) (lf 3277083)) (node (lf 14698111123) (lf 1026932878649893058) (lf 16040943787) (lf 105563317338136)) (node (lf 10773348921001831055364) (lf 1827023) (lf 132507192107185) (lf 14362787926))) (node (node (node (lf 7231862348606289805445) (lf 139654889193596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132504104607919) (lf 123710025195735) (lf 140204578824415)) (node (lf 1677893651) (lf 12953575607) (lf 131407143526599) (lf 3227975)) (node (lf 10671579287) (lf 468414498119122952) (lf 132507057873069) (lf 105564391079976)) (node (lf 56628003282983) (lf 132506252353737) (lf 811091) (lf 131954281152576))) (node (node (lf 110511187370117) (lf 1482931) (lf 141302345490653) (lf 141304224555201)) (node (lf 98966248267922) (lf 35738356260913) (lf 62129454243881) (lf 3342687)) (node (lf 6509830161) (lf 1695949) (lf 69826572574827) (lf 1409091)) (node (lf 468396903785332744) (lf 671764) (lf 1040503) (lf 16107044931))) (node (node (lf 1433745) (lf 12819292311) (lf 15504023779) (lf 3227913)) (node (lf 1253401) (lf 1614019) (lf 132506789404873) (lf 1105987)) (node (lf 3422871587) (lf 14832771277) (lf 140203773452463) (lf 109963242962996)) (node (lf 1062946280693858444) (lf 9076798002144061472918) (lf 8523833451) (lf 15033172047))))) (node (node (node (node (node (lf 286739) (lf 15436734566) (lf 286739) (lf 286739)) (lf 4228243499) (lf 123709622395033) (lf 2072827)) (node (lf 927837191354318982) (lf 12282405033) (lf 8634112179769926238370) (lf 3162383)) (node (lf 17593863929864) (lf 5167980613) (lf 128108474212521) (lf 14362402902)) (node (lf 12013854883) (lf 15906611405) (lf 1974385) (lf 125356405981236))) (node (node (node (lf 4630618117) (lf 138553498501216) (lf 4630618117) (lf 4630618117)) (lf 62126769446959) (lf 123160135155916) (lf 139105000063196)) (node (lf 1543675923) (lf 137450900242586) (lf 61029808365639) (lf 3178801)) (node (lf 32987496529940) (lf 12027664488512367419458) (lf 68727060930667) (lf 13892780056)) (node (lf 95119098552453) (lf 53331750395921) (lf 8892402629997261095088) (lf 16912924796))) (node (node (lf 1122313) (lf 132504104607917) (lf 140202699612375) (lf 9445881521099197104318)) (node (lf 3556974613) (lf 140200686117039) (lf 8781695141208057757862) (lf 3244363)) (node (lf 1318945) (lf 128107668906183) (lf 132507057823949) (lf 13892911144)) (node (lf 127005875298467) (lf 8855378520966094717072) (lf 2023651) (lf 647235))) (node (node (lf 1155085) (lf 12282388627) (lf 9445746397716005191888) (lf 3162371)) (node (lf 1252017190694215698) (lf 35738289045536) (lf 62129454227497) (lf 3309935)) (node (lf 53330676293649) (lf 1794243) (lf 69826438324327) (lf 14362706006)) (node (lf 1400875) (lf 52232641372183) (lf 7986798679) (lf 17047249022)))) (node (node (node (node (lf 1335429) (lf 16913129596) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 549490837693284378) (lf 2056427)) (node (lf 2214731785) (lf 12282306713) (lf 59930162274341) (lf 3293455)) (node (lf 10805780617) (lf 6778626117) (lf 1925227) (lf 16107233392)) (node (lf 29139809902627) (lf 1695823) (lf 62129722499121) (lf 139650057355316))) (node (node (node (lf 11074084997) (lf 138553766936676) (lf 11074084997) (lf 11074084997)) (lf 62126769446929) (lf 69825498701911) (lf 69827243663423)) (node (lf 10134659219) (lf 8389140541) (lf 4353927054535982366758) (lf 3211583)) (node (lf 4228128799) (lf 7896134315035445444742) (lf 68727060930637) (lf 126454038577176)) (node (lf 125906229502117) (lf 62128917192721) (lf 1007735) (lf 109964048269376))) (node (node (lf 40134926016521) (lf 132504104607889) (lf 1843297) (lf 141304359002337)) (node (lf 3556941829) (lf 17114325175) (lf 1908841) (lf 3178833)) (node (lf 35736342749209) (lf 8560262138234951729288) (lf 132507057627309) (lf 126455112319016)) (node (lf 8486322024707362447494) (lf 679955) (lf 2056403) (lf 14362894422))) (node (node (lf 112711552835717) (lf 33538661720085) (lf 9445746396616225063072) (lf 3252619)) (node (lf 100615985504407) (lf 12953460897) (lf 7584161865) (lf 3219847)) (node (lf 106113677861009) (lf 1679437) (lf 110621361578709332567638062) (lf 16107536496)) (node (lf 15772000427) (lf 531476438915268630) (lf 16577781975) (lf 125357748158536)))) (node (node (node (node (lf 1335443) (lf 125358687682646) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 14832853147) (lf 68727664902204)) (node (lf 5436088337) (lf 12953395353) (lf 486445941139210276) (lf 3227927)) (node (lf 1270064574955216914) (lf 112713432342661) (lf 4501501009324950700074) (lf 11543969816)) (node (lf 55528894308389) (lf 909391) (lf 508966138500743216) (lf 13423263816))) (node (node (node (lf 13221601413) (lf 139653412798566) (lf 13221601413) (lf 13221601413)) (lf 106114751783085) (lf 69825364418591) (lf 572024230804963390)) (node (lf 7748434236364146507923) (lf 69823350956063) (lf 131407277777095) (lf 3227973)) (node (lf 6375596055) (lf 40136939708425) (lf 13429788191944845590604) (lf 11544100904)) (node (lf 8412526037914533249156) (lf 114912724066449) (lf 1007715) (lf 123158187999296))) (node (node (lf 9740205152083120300036) (lf 3557187603) (lf 53332622835744) (lf 141304358772929)) (node (lf 99516071190675) (lf 140200551833759) (lf 57731273498665) (lf 3244383)) (node (lf 4362346521) (lf 745551) (lf 139104127393965) (lf 12081004596)) (node (lf 26940786663433) (lf 981902380672499858) (lf 1728691) (lf 15302418532))) (node (node (lf 647215) (lf 32988905898004) (lf 6778806307) (lf 3350935)) (node (lf 118209782210711) (lf 581699) (lf 132506789404901) (lf 12080701492)) (node (lf 1335331) (lf 5167947789) (lf 132507192058031) (lf 105565196386356)) (node (lf 1062946280693907620) (lf 8191327264458147414166) (lf 8523849851) (lf 139651399532616)))) (node (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 16040583343) (lf 14698569883) (lf 141304224653533)) (node (lf 11879587985) (lf 104465551409306) (lf 1044961022799544484) (lf 3178789)) (node (lf 119857371898002) (lf 918844288368394372) (lf 15772442795) (lf 10201096216)) (node (lf 99517413499043) (lf 1958095) (lf 141303419347153) (lf 15033876576))) (node (node (lf 1122439) (lf 106114751766697) (lf 140202833862875) (lf 140203773386943)) (node (lf 3556941843) (lf 12953575599) (lf 131407143526567) (lf 3260743)) (node (lf 12819095707) (lf 468418346611163144) (lf 139104127639781) (lf 11274838056)) (node (lf 1324114368627269666) (lf 123709085524113) (lf 811059) (lf 138551351017536))) (node (node (lf 110512261111941) (lf 12148170915) (lf 123710025212065) (lf 141303419248833)) (node (lf 98966248267908) (lf 35738356260897) (lf 7047274569) (lf 3178861)) (node (lf 6510092321) (lf 1794253) (lf 62129856929839) (lf 1597612)) (node (lf 468400752277372936) (lf 5503483924) (lf 974951) (lf 16107724912))) (node (node (lf 1302663) (lf 16577454263) (lf 15772459235) (lf 3326217)) (node (lf 18143619768341) (lf 1630403) (lf 132506789404841) (lf 1597575)) (node (lf 3615787041520735256611) (lf 15906513101) (lf 8855513644349823500462) (lf 12080242740)) (node (lf 1433647) (lf 9076798001593970114710) (lf 8523833435) (lf 15034081376))))) (node (node (node (node (node (lf 1161964990027153412) (lf 16107044943) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 4228243495) (lf 123159866572952) (lf 17114816747)) (node (lf 1187857) (lf 12282405017) (lf 1876069) (lf 3211535)) (node (lf 10268893333) (lf 6778593349) (lf 132506789159081) (lf 15033491552)) (node (lf 15235113123) (lf 14832738445) (lf 62129856946257) (lf 126455917625396))) (node (node (node (lf 2483200005) (lf 139653010145376) (lf 2483200005) (lf 2483200005)) (lf 35737416572945) (lf 138553297944780) (lf 140754468831452)) (node (lf 3422740499) (lf 1126004372394033306) (lf 4353927054535982596166) (lf 3244337)) (node (lf 32987496529932) (lf 12027736546106405347394) (lf 68726792478821) (lf 117657945423896)) (node (lf 125905692598437) (lf 62128917192777) (lf 9445818464107209818288) (lf 17047142526))) (node (node (lf 22541666164741) (lf 132503030833297) (lf 140202699579551) (lf 9445881518900173848766)) (node (lf 204821) (lf 140200686117023) (lf 9076843046387410583718) (lf 3260747)) (node (lf 2214846489) (lf 8560262142083443769540) (lf 132507057823917) (lf 117659019165736)) (node (lf 127005875364007) (lf 1728595) (lf 2023635) (lf 1695811))) (node (node (lf 1207006482650996740) (lf 1466531) (lf 8302034753247350751392) (lf 3187075)) (node (lf 1252047977422446610) (lf 35738154827808) (lf 7047258185) (lf 3342703)) (node (lf 106113677910169) (lf 1925315) (lf 69826438324271) (lf 15033794656)) (node (lf 163830319898658) (lf 531476438915366982) (lf 17114783975) (lf 13422420040)))) (node (node (node (node (lf 1597573) (lf 17046683727) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 14967087323) (lf 2056411)) (node (lf 3288473609) (lf 12953493673) (lf 486445941139456068) (lf 3326223)) (node (lf 14563877001) (lf 6778560517) (lf 7449976939) (lf 16912539772)) (node (lf 55528088969251) (lf 663631) (lf 508967238281003088) (lf 12886392896))) (node (node (node (lf 13221568645) (lf 139653278580836) (lf 13221568645) (lf 13221568645)) (lf 11215908654132681310224) (lf 53332690001951) (lf 69826438225983)) (node (lf 10403094675) (lf 8389107765) (lf 4353927053985891008550) (lf 3277119)) (node (lf 6375612447) (lf 8486430125394151096454) (lf 68726792429645) (lf 131951596797976)) (node (lf 125905692565637) (lf 101553310987325458780586000) (lf 974947) (lf 12885549120))) (node (node (lf 40134926082057) (lf 8855301943827497287824) (lf 53332689952801) (lf 141304359002305)) (node (lf 172037) (lf 17114325167) (lf 62129454243941) (lf 3211601)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 139104127590605) (lf 131952670539816)) (node (lf 8486322024707295297670) (lf 14698602707) (lf 2056371) (lf 15033172035))) (node (node (lf 112159850864772) (lf 32988906012708) (lf 1859683) (lf 3260675)) (node (lf 118208171548823) (lf 17248559281) (lf 7584161833) (lf 10201653272)) (node (lf 123705863905425) (lf 5436448837) (lf 132507192090855) (lf 16912842876)) (node (lf 1053937981860438178) (lf 122610110882003) (lf 16577781943) (lf 126457259802696)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 14967070931) (lf 8389607484)) (node (lf 5436219409) (lf 100067639099544) (lf 1062977070778040516) (lf 3277079)) (node (lf 10671579283) (lf 125907571875973) (lf 16040960235) (lf 98966247473176)) (node (lf 55528088969221) (lf 1712335) (lf 141303419363565) (lf 1491023))) (node (node (node (lf 13221666949) (lf 138554572243056) (lf 13221666949) (lf 13221666949)) (lf 132503030849709) (lf 105784551419033653416149022) (lf 572024230268092478)) (node (lf 1220629) (lf 1432179870104141854) (lf 131407277777063) (lf 3342661)) (node (lf 6375858207) (lf 44535120437257) (lf 132507057873125) (lf 98967321215016)) (node (lf 1368103) (lf 132506252353741) (lf 1007699) (lf 125357211287616))) (node (node (lf 92918464454789) (lf 1378130076700524562) (lf 6510215200) (lf 141304224686305)) (node (lf 99516071190661) (lf 9371810785588483047582) (lf 7584161895) (lf 3277151)) (node (lf 6509830169) (lf 876623) (lf 1957999) (lf 1491116)) (node (lf 26940786647049) (lf 5570600981) (lf 1126035161941164210) (lf 15435874371))) (node (node (lf 1216014783430770704) (lf 99517749035156) (lf 7181492323) (lf 3178761)) (node (lf 6715326495144419672198) (lf 680003) (lf 128108608659657) (lf 1491079)) (node (lf 2617548835) (lf 7315496973) (lf 140203907735727) (lf 12080144436)) (node (lf 1062946280693907596) (lf 9076798002144061571222) (lf 8389615723) (lf 14362001487)))) (node (node (node (node (lf 1409359877) (lf 125359358771296) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 16846119067) (lf 1153060609606910172)) (node (lf 14027202705) (lf 137451705614506) (lf 1062975421309026468) (lf 3211559)) (node (lf 2214813717) (lf 1026932878448541828) (lf 9224444023324234498218) (lf 13087473688)) (node (lf 125905692565667) (lf 1712209) (lf 141303419314353) (lf 15302312036))) (node (node (lf 1237127) (lf 97318390276241) (lf 140202833862871) (lf 9445881521099734106334)) (node (lf 172051) (lf 12953575583) (lf 131407143297191) (lf 3342663)) (node (lf 14966579355) (lf 468418346611146760) (lf 130307900350637) (lf 13087604776)) (node (lf 127004935774371) (lf 132505178546321) (lf 679987) (lf 139650862661696))) (node (node (lf 110511187435657) (lf 12148170899) (lf 141302345490641) (lf 1157564759124345024)) (node (lf 1237015) (lf 35738356162593) (lf 7047274537) (lf 3309933)) (node (lf 35736342700049) (lf 1925325) (lf 69826572574823) (lf 13423181896)) (node (lf 468400752277356552) (lf 5503483924) (lf 974935) (lf 16912449603))) (node (node (lf 1433759) (lf 105015642742935) (lf 15369789603) (lf 3178765)) (node (lf 17593863946260) (lf 1728707) (lf 128108608430249) (lf 13422878792)) (node (lf 11208532131) (lf 14832738501) (lf 9372026984762365821102) (lf 13893009460)) (node (lf 3288719399) (lf 123709622509769) (lf 17114833147) (lf 15301640271))))) (node (node (node (node (node (lf 1106053) (lf 16107823216) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 1794139) (lf 17114816731)) (node (lf 1140957193) (lf 12953510057) (lf 59930162520133) (lf 3244303)) (node (lf 10268893321) (lf 4899512325) (lf 1080992019110232232) (lf 15301927012)) (node (lf 8338730055520019054755) (lf 15906480269) (lf 62129856946225) (lf 131953475846196))) (node (node (node (lf 4630683653) (lf 126459138850916) (lf 4630683653) (lf 4630683653)) (lf 62126769446953) (lf 1826911) (lf 2089087)) (node (lf 5570224147) (lf 4362575925) (lf 4353927054535982596134) (lf 3309873)) (node (lf 32987093827596) (lf 12027736550504854511682) (lf 68727060930661) (lf 123155503644696)) (node (lf 125906229469349) (lf 53331750363153) (lf 9445818464106941382832) (lf 12885450816))) (node (node (lf 22541666230281) (lf 132504104607913) (lf 8265145767599913156766) (lf 9408965512754617893054)) (node (lf 1677893637) (lf 12819292335) (lf 9076870068535266164902) (lf 3293515)) (node (lf 4362346527) (lf 7969930299079227113608) (lf 139104396091597) (lf 123156577386536)) (node (lf 6715398561535624495238) (lf 712787) (lf 2023603) (lf 1597519))) (node (node (lf 95117487743109) (lf 1466515) (lf 9445746397716005191840) (lf 3195139)) (node (lf 100615582834835) (lf 12953575585) (lf 7047258153) (lf 3252619)) (node (lf 123705863954585) (lf 1925339) (lf 69826438291503) (lf 15302230116)) (node (lf 11745468587) (lf 531476438915366934) (lf 17114783959) (lf 117661166649416)))) (node (node (node (node (lf 1204359) (lf 17047347326) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 14832853203) (lf 2072701)) (node (lf 5435957257) (lf 12953493657) (lf 486445941139456036) (lf 3162391)) (node (lf 7969714099905612644488) (lf 97926681079912863791333380) (lf 7315742819) (lf 17046757502)) (node (lf 55528894275619) (lf 647239) (lf 508967238281003056) (lf 1491011))) (node (node (node (lf 10000375941) (lf 131956831289446) (lf 10000375941) (lf 10000375941)) (lf 11216124826914795094032) (lf 69825498701855) (lf 572024230805094494)) (node (lf 10403111059) (lf 1564735) (lf 131407277777123) (lf 3350935)) (node (lf 4228112411) (lf 8486466157489704943750) (lf 13429734148749317144652) (lf 138548666662936)) (node (lf 125906229436549) (lf 101553901283135817486237712) (lf 974931) (lf 13893107776))) (node (node (lf 9740061028098951421956) (lf 1466419) (lf 6510329936) (lf 141304358904033)) (node (lf 434197) (lf 17114325151) (lf 7047274597) (lf 3342673)) (node (lf 53330676293663) (lf 8560262142083443753096) (lf 139104127590573) (lf 138549740404776)) (node (lf 1384489) (lf 14430134419) (lf 1859795) (lf 15033983072))) (node (node (lf 647185) (lf 32988906012692) (lf 6913040483) (lf 3285391)) (node (lf 118209782161559) (lf 1153027620231053472) (lf 62129453998121) (lf 11275395112)) (node (lf 123708011454617) (lf 7315529805) (lf 140203907735787) (lf 17047060606)) (node (lf 130303739125925) (lf 119311441748119) (lf 16577650871) (lf 131954818023496)))) (node (node (node (node (lf 1597603) (lf 131955757547606) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 16846151899) (lf 8389492796)) (node (lf 9731940489) (lf 105565331456152) (lf 1062977070778040484) (lf 3326231)) (node (lf 14698143899) (lf 125907840311429) (lf 15906726059) (lf 12215058456)) (node (lf 55528894275589) (lf 1695943) (lf 132507192107217) (lf 1695926))) (node (node (node (lf 13221798021) (lf 139654083887216) (lf 13221798021) (lf 13221798021)) (lf 132503030849705) (lf 105785658223678075989245982) (lf 572022031244836926)) (node (lf 29138736029715) (lf 1432213954964602910) (lf 128108608413863) (lf 3211591)) (node (lf 14966595743) (lf 468418346611163204) (lf 139104396091627) (lf 12215189544)) (node (lf 56627600613411) (lf 132505178579089) (lf 1007667) (lf 126456722931776))) (node (node (lf 110510650499205) (lf 12282405043) (lf 123710025212113) (lf 141304224686273)) (node (lf 83572884127876) (lf 1581121) (lf 62129454243913) (lf 3318163)) (node (lf 4362346513) (lf 12175328519692063703106) (lf 62129856929895) (lf 12886310976)) (node (lf 468400752277372964) (lf 671812) (lf 2023543) (lf 15436636262))) (node (node (lf 1302673) (lf 12819292339) (lf 6913024035) (lf 3211529)) (node (lf 7895918115861830975622) (lf 811075) (lf 128108608659625) (lf 12886007872)) (node (lf 3422855203) (lf 14027432133) (lf 140203773485287) (lf 13087703092)) (node (lf 1062944631225090188) (lf 9076770979996205891734) (lf 8389615707) (lf 14362992726)))) (node (node (node (node (lf 2483101701) (lf 126458870415456) (lf 2483101701) (lf 2483101701)) (lf 35737416622121) (lf 139103322218715) (lf 140754468946156)) (node (lf 7674638256168252833928) (lf 137451705614490) (lf 1062977070777794724) (lf 3227943)) (node (lf 4093911061) (lf 1630279) (lf 1941613) (lf 109961363914776)) (node (lf 125906229436579) (lf 62127843418185) (lf 9445818464107210014928) (lf 15436529766))) (node (node (lf 1368199) (lf 132503030833321) (lf 123710025162911) (lf 9445881521099734106302)) (node (lf 3556941843) (lf 17114341567) (lf 9076870068535266394310) (lf 3162443)) (node (lf 12819095703) (lf 114912455614661) (lf 139104127639725) (lf 109962437656616)) (node (lf 127005338443943) (lf 132506252353681) (lf 549504032302579762) (lf 13422362691))) (node (node (lf 110512261177481) (lf 1499315) (lf 123710025113761) (lf 1157564758318907584)) (node (lf 17044108140563) (lf 35738289143856) (lf 57731273269289) (lf 3211631)) (node (lf 53328528744465) (lf 1794255) (lf 62129856897071) (lf 1409103)) (node (lf 15637749927) (lf 557076) (lf 8523800679) (lf 16913031292))) (node (node (lf 1695903) (lf 9076653868811560468630) (lf 15772475619) (lf 3195149)) (node (lf 13745371906056) (lf 1859779) (lf 132506789388489) (lf 1105999)) (node (lf 11476967587) (lf 15906480325) (lf 9372026984762097385646) (lf 117659824472116)) (node (lf 4228259887) (lf 123709622509721) (lf 16980599019) (lf 15302516836))))))
set_option maxRecDepth 524288 in
private def p2480165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb617d832c91cb0e6447249eb8aba27a623784a693cf251c30a49e5855a259a4f1c5eb065212fa4a5c329129517362e6807491db0014476869093c317a430486468d1318c42c782210c5e163c09a8229056b1a2415a49df8b86127243dc35710f61b42333c667000927762ae863093b717b42ea49d989ce13b441449d7884e191a4eac305066d274e23e818693a3172426049cf819225861568960897b12f413f49cd891e16ec13849cb887a0ee41fe84629393091411a8082938f07a414e49c58c160a7236fc4270c651b061ab85690d821bac36f49c385121d5a4e0c42707e124fe064893e937f10442068640937b0e0c1c281f4937700f401f870f0bd209fa4dcc0ef07e526de12f89b58c1626ce0f5829c936317cc30849af8e22064c39449ad819225024d5c545093d26a630585150a2e18fc2e3829c934f046c14f48f591ea07724d2c9910ba212724d1c433086221f24d0c3d507ad267e18f8906933b11e427984949337191c2aa858c933315140d2849e8b8b16c442e43f9860224921f9c3f30b8a0fe24cbc5eb06520fe247ac043021d1ab627a84948d131ab403a45cd8dc21a22150c57111ea256214dc2a10b9a0a6a4cac5d90f49264e0c9876693231044209829e931f17743cc498d8a96169218ec2f90639262e15689549313050c177485988b605c442c88bf0aea190a4c3c0c907b1261606489309307064c1384981855a18524bfc2ad04dd25f62da861087ab16e41ea849092f703a41fa4499834a11e424c497981de0fd24bbc2af0aaa18c2488c5d9122125d61be83790689219643284f109b61d2a432c8650e7d25ce067893085a70b4416980828c8b0eec23446438c8a170432149698e5625a438f49718c2a25be2da83d687d30f1c1f4496d91ae09b24b5c4ff092925a60e088c292cf17cc30a496588f225624b1c47908f616024b0c8d704dd198e374866300091ace37386b292bf0ab430b495d874a16424adc30107ad19e6373867892b317942b884be92af179424085d492ab033c49fc93f04dd1b2636483568d57030c13742b7800a199c37586ab056d254e12c827492a302d4081494f8192040a4a6c30507b5252e030834a929311d423b884c928f16d41ec4923860a248a4a2c3a50679250e180851f09392506138893f8b7a0f6249ec1b709511a8e19084a8846709041198082845b08b435180749277055422a49398aaa1692342c68500e924de23784a4926b01d436586e90d0524ce0ad82e492630f1c1ec492f835609d2496c381093924ae27984969253031448b4927874a1152361c6c306ad1afe0a982e08a630d5c29886be924b0f1c1eb492388de1232490c0ef07ed247e0b080fc923b033c48c491b892216e41ed4919860a0f7a48bc1551225245618083de9227013408149118bb620ca487c0c907b51b1628285a88cdf0d5c33786c4921b013407f48518b9211ec428861c92170c5424d490981ba03f20fbc1eb03ed219e0b38866920f13bc1d2833a918711e42f5832909ea1312460c8c10c3e0df44614905819209ca481c25f05720a7a480c0ad11ff104c08d48fd80ea0adc356c6890dc21ab209bc5270c25026e09b809b010523ee07683f491f310e447bc3cd07e108de11b808291eb172431f48a98602225a125c5fd115108e612582390105199633286bf06ad23ce077832907ed23c62ae842b0c6923be237848e91db1bac33348eb853e106432348e98be6184a460c6250c4214dc2a388c091cf1434288848c91cb04f420c844891c70f1c1f348e18672023c19b48df84de18de2de83da8c6b18dc2d5863491bb15d411b85a691b7195444c48d9878a0fd246bc5b70c2923360f388cc91ab15742c648d38c9a21e2468c32907f5233e3608356919b0b1c14e4849859a2122465c7b50a821ee2464c64b118f10f42f386409137180c304883885770aec44d48c5885618ca461c5ff118318041b448bf85860b1404148bd85521cba45dc1e903e522e623c8494916f0a9c13948b5833609d2459c1ab1163153c24b48af847e15242d448ad86fe0df430e48ab8bfa1872454c5710c7d229e2f783f48d771b8435d48a5865217ac1fb44bd897a191a451c5c1053d228616085e90c7d227e23784cf0921227600c82f905f60d2a44dc2bd010522662a4861e912f0f1c1ed48958772196c2d448938556185a448c5e707e9223e447823b047e1ee2447c757048e1daa446c3c507b5222e2a7861e9113069428181e0910f0a441498772910b192c3d94883851e0a4439c4881848e169a347c6e90d1d21fe09e811a90fb01d41ab868510f71bac36048798bfa187a43bc15b08a121d630185d490e711e427b84c090e315742c7486f88561142436c15305c921ae28f861e90d3147c30b486782da020a432c4dd0fd9218e03a80530d061ba433a486185561852346c6bd0ce701d4339868c90bf06040e6485d855a211a42dc24305dd21660b481710105215e2a281ab092d14c633286db0a6121560ad82e08cd7001403a86670dd61a12334c0050cd619a2429c3cd07f5214620f842106d1213e05a8274909b00141ab86690dce1b0a425c3bf0492169a424c2cf0105211e067826e908b01d411786a38d061ba43514843860a0f5a1b2c365003121061d08454907f1e7c26a87a0907b20f441384d5105120f627084cf105d20ee3ce84e10f41) (q (ReplayFast.packedGroup 6 0x2b3e1b8852e959b087c15882de95970c340ca891a9593062c333452f8a5e0d5c36e4ac787920f5a2b2c5650c612b160ae82e48673013419c4ac38ab218c2560c04d06752afe2958610957b0e3455dc391089d2ae617a82f107ad2ade1c683930b1929ee2398a7a956b147c48a849c956711e427a84969563293c43e4aaf8ffa1f4443e4aad879a1752555c6030c4123462f588d09553155c2524aa782ba19b2552ca9902012a8e19184a8954311f424e4a9f89fe0c6a0bac1dd02ea076a54ec15501f92a6e0dd81da9533288c0ed4a978bb61292249ca2d092614a434340df8172037c07e4a958a52148424586c90ce20f2c05c83da952724d41d64a919016005c00680150e0d241e30085ff0e4600344834a8f8a821872546c5ff0c0227ba4feca8b13f905460238151020527fe4ff8a858a92154c5424a8b8a821534542c807002e003400a801893fb20a43ff8547002e00344fe4a6194c22a12544c7870a821e0a530c54914c12a1e2ee88e2950b1dac2a087668a13142425f47098e121d5a541c16105c92a063a985530a7e27da53fc2270ead29f60c989cc94f70634247414d829a29e609880fc94db011c53649078e4617fc300890694ef056422a4a0b8b26282c1d5868494eb075c00f81da94e7199c33486850ab61b0a538c04d03b129be13a8257052d29b60ae810294d7193432c8824910b22143de4a6994ce20dc32a882494cf192c324882094cb0e341c9859094c70db41ef4a618a9e20a252fc6b3061d297617e82ff0ba9296e11082050412075c245858e94b30e341c8845294af0dc41ef4a558742113a529c6590cae2082528ca2b0869293e17a8a4d85e20f6a506c5eb09ea2832525c7f90caa2012524ca490f7a19243dc4a498c9a195c41b4a478a9e188a522c6d10869290e0a58a41826603f251fc3c90852102a51ec3c7079623b647680e494771a144fd8666947304ac0968632946f0e4c1c8862e9417164c2c783a11415124e516849306161a1a519c743146528d629486c29467003400b80150d8d28c62ae85df0c5d28be22985890c6928b62908471091d28ae1e483d894530ba413f4a278b22113431a4a258ab214842c7496b862225aa356c3110d59093603e80770499288e0da8a2181ba09fa4f7c7af13dd287e1e38a10943b0ed42d44a1b863e155425f4a1985620acc3364a17875e199436549f78efa27da50ac5150af5284e3cb8017001a005437b4a11818a0f62507c1af121528361948479118612fc10c857d038e14540be84969417156434348c58bc22312504c15b08a927762ef89dc940f0c1448d4a058a921892501c429085e21f2500c04702be040a4ffc7610ed6151c4f6c00d13d927f600a86e093f70f2c1ec49f98efa189431085370a8e18044fbc017002a003437549ef802e005400686f08e13188430086250aa614fc3d789ef002e1c224fac25b0e0d27ce1d0887c93e30fcc1fa8041079a0f3c00b82fc93df188431285ff0c02154c00649ed802a005c35c49b5844e0b8a483c017002a1bf2467c04d120d228e213845090bf0c1c1ef47e3871e1a3419347df8bca15dc25f466b8f9a1fe433547db8446148c43e47d78ce61b623e9c57708fe14723e7c267136a00523e5c3f307ea17ac196436384ce09941b147c780ba0ef404f47c184a2094c33447a98c1a045c481479184be0b2c304829c8eef171c451475b882618343ad826505451d6e30683630e7a099c15144c38986170c263473d82320d8a38ec6630cd21a6c361852d03311c2600a86f080331c2c00c47058e0a1e42383c70d0eed1bf6376871c8def1bd43ad46f18dee1cf2375c6f30dd51ba638186e88dcf1c2437346e18e0e1b8236bc70f0dad1b1e37786c68d731bc435c46af8dfa1aba380c03506350da638083688d531bfc35442fb80820bea37dc03f10bd0cbe1cb832e86570e5c195432d872e0cb2193c38f064d0c961c7832486470e3c191432785e60c9a192c2f306490c8e179832286d31bec1b44017802e0da2006c00d06d1005600a836880331f6c00c47918f9e00623bbc7df00311c7638e80188eb71e4400c473d8f520062375c77700311ba63e580188dcf1f5c00c46e18fa6006236bc7e300311b1e39e80188d731d6c00c46af8f820062354c7c700310d8e1b1801885f70bec00c42fd85fa006217cc2f900310bfe17f80188ce31abc33846978d5e1a5a33dc6af0cf50d5e36b835680eb1b5c03a40058dc2001234fc6e70d3d1a4e37386928d171b9c35c46878dd6233a333c6eb0ccd19fe375867e8d071ba434143578d8e0d5a12ac6a904a901d634580748d071a0c03a466d8d0e01d2002c66d000919c6338800493b711e44ed48598cb62162360c3930d81252617b894891830be446048eb8c1a23aa428c2ff10a1126627b849883ef14fc0fb48ef899e23ba466c25f119922d612d88b48ad70e4c2b543af871a0eba187c2f1061d15a61c98568886f0e4421b4435872210d21d6c38d0759258e1cd896293c30b2c4f0409b8732026a18dc2f906350f0e1ca83c287830e541e040f7807a03da07ac03d01e9217e108885e839700fc0e541c9807e07222bdc39b0af5071e01f81c6839b00fc0e64449873211221e9c2fd07a50c6617c83188afb0e6c2be457f873615fa241c2ff0905111e1cc8446865f0bec197432b85f60caa2c0c39b0b01) (ReplayFast.packedGroup 6 0x16d45084be59016147c1cc839b0f2e27844d8880e97c70afc326864293b327643a6420b8f06139c39a41cb8416072a5f0c82703261e125efc43d06552f765928a31063e2702513c6630ce91b7651382e286af0d5c36e853297b70aa43c64bd98f0e089c39a44d38aa614fc00b44cd899a134c41384d91051134e26984e3105d13363a4874d099a1d2a5ebc61f070618825b9c2a705ca0b84139826d044a2864065c0cb0f812bd60648af516e609c24d9c25913652f560638aca97a716142b08455089e057c5014bd18bf610a43178585089d038629f8754815303840544bcf8cce1a7634e81ba979b2bc4252437b8b4e0dec2d04bcb89ca2f261828b74978f18cc104862e8dc701d43714a9f893a125c1be8a9e978b17fc50949c58a2e27125e1c53714252f0629b861e92f70f3c4bd4bbf8b9a1a540724b678322062c33441c78bca130c25f85c9090222845b381c6977b19ec35e4bbb887a0ffc2334bb98aea16825dbc54b0a722a42224c14108912ed60f585390ada14725d9c5cf09292ec6270859096370e3458d4af985ea2be2578c2f315e128f617a8a3c91e717bc4794b1988562c62344ca370d112cd61158b349477293c51d4139871a04e2574ca4f15d12be62dc8af894e70e4c5394b6194b22d825cbc2a71265296e2718a5a972b17845ca4b3187262cc24f9c38d13e5268e1c889a2966f17843174a038722280a578c39115e12c9e2fd8b3691e71004479492384422c9a150c5e50541134626889229697179c5a5492b88f224aa51fc5fb147d1ab623c86ac92d7150c4b54b4f8bde2e5a545c4f9169d26762a0899c950b14fc5424a6b8a762a2a442ca6b11091f4e30287d28fbf11fc3ef49ed8ec227b2109c60b04250cbe020832e865b01041964baf8b8600cc018849c9747203c0068ba28d930f241e586710d912aa60c081c88d931af4364832315512eb626c822703ad2eae0f582a2975314fc30f4ba7874a135c19b412586ea04925d2c26f04da032c56443098612065c2484ba3901e005c00a86d68273162c09c4ba1828210542244b9f8b86125a5cec54f03f10d0e1fd834307e92bc6215842915e12e6e180833696e7063c5b9432b80820caa55ac4d70aba2ad25ccc0c512312e5e1e780f107f50e9e1d3816308a91a8e268846f0d452e5621588c50b6a0f925c9c5f30c5d2e361ae8b8c81ef02bc07b4b918bbe0ac42b38630971f17cc4ee4b8d86ce108a474c52711d12e2e3018b7c97130ca41a54b878bbe27aa5c2c5270c21162623784cd094d04e64f985890a2503de09c80f6970710ec3038640805b00b418e41b38012004c0d94b81855a0a9c3dd4b7f905a1fcc48e878a96fb096414f4b7b844e0b7a55ac3210bc210ac25285b30c5d131e2f584fd0652131a556cab516f1084e301860d1521061e1098217030d234e2a788d2925b181c2f38aac870f0e1c4964b79928e18425bbc5f50a4a184a5bac3db0b7212325b9c48b152a0f241ed4b71885211425b7c3a5089d2b462388ad096db15742534b6b8a4e185a5b3c5e516cd2da6156896c96cf15e4161863e96cb0a9c4aa4b63811a23f25b0c1ff08aa114404a81350cd92d7e34f866c96bb0c1446f4b5b8f822d5a125c6490bca092a5acc2a7108d22be32a88ae96a7063c0cb87c116a52d5e05d826e96ab063c3344b5384de02ec3334b518bfa19243104ad989e62b625a7c56d08fe278a5a6c0c513f525962798964969710f4327863c969315c42f2863d028218fa5a3c32107c92d1611f85a08fb708ac29587da968710f41f883f30b960f3c07a813f0c812d06292818d10992cfe2fb8614967b08940b182e496771a1433686670f8202dc1374b39956606241394b37886217842ae862e964f13645934b338a462cca59ac2230fb621f4599c5f50c252cc62b0855910f92cbe1d284d711a92cb60aa845096570f141ec404b80960ea419d4b2985622772593c55f0b21028e05180e28677135c190833a964b13342ef855d126d27ae26689ea9243173c2e18920964709842f681c304fd2c861d28452963f0a9c1704b1d93ba16cc2524b1b8b1227cc2fc863096330b8c31a88c5029e15842ac85fb13e6113a583cb0709292c462fc8b10962f0f1c1f24b158562088c1714a358a4228d2589c55d13ba18d42fc8a02962317ec43e4b0f88fe1752586c5fb0c5d27ce1d589f29617030c48b4b0983aa040a583c03706352c1619084a496070e942778590960310ac2274aff82c20b8a06dc5cb0c3d036606c800901b523062a0861f1182172424a4afd86fa127a1b2c19d035a0d9257dc14f05c12be62d783c7079612a43338af78d6e0c8a124c21104912bd60cb8270938f09944e34249830207b211bc249046d2bce09f80f48cff019433f868495e30c8c577c68b0d851a3625384a503721a3419141838b8e174425f84c909fa060c0e340c1808a03040814aed84c2098c17c498d848a0edc4c64aeb8bc210ac3174a1b8bc20f9450d862e95d30f7c515830310f92b9e10c81c695cb06ac4d54ae3860a13a4570c48d0b720f5a56fc0c502a6244a56ec0f1079e2292436c22710d92b6e1d5815f08a903ee1e385e108560f641f380fb08a12b6623c8856825304a4099845095af1a5c36c4ad5840e08040eb4a97921a04a4489446d87260e3c2368479152e2002569c3370fc92b4636184730cd1))) (q (ReplayFast.packedGroup 6 0x177462688170c920cfa626c5dd0fea12142ec85b110b2053c0b18b7b04da23f40c4808104122acc61787e698970a9c3d8409d8a820272624c1cf04d20a62623c609117a1c4c622c64b11152e5e1138b969883098c60e4995988217645af873105122652621c0cf06bd31062ec87bd187f16c45ac4c298c0e30a20b5c1ad093905960b58165010530f60c98c2a968b1d0c3c948ad89f62d121e0c607088618f204ec47909e626744f1859f0b4222b404e83c0916306944584c3b802a1bf2135c5af0b5a0f6c13584909873003400a80170dc11f4e0f587d2986f1e5c3224c358b3e02742d0433f92ca15044ce832b067e2e22619c5b104d930c60e184c4959316c4137826d004a02fc564405d80ba020a617c227160530ae2d68c2a985b10841cc4c2b860a13a424848bd917a1c62614c4430c812d0e1fe8b42984f17f4325863c93a315c427d89d0969713ec2b884c293a327445a54c258aee11fc2644c23854e1eda0fdc1fb10c5308629d849c90cf176c2ee88148c2716ac2d8826d10ce184a60fc2cb04be09fa60ec3cf0ba930663298c1898370c9c19b4c198c12231a607c605181d25fe061897e982f0ff42344b4386522d0a455c42111551ba60068015002e1ba260ac015001a005c3824c1392521fc2608c4f109ce1faa373c015002e003437348ab8a9a22aa607c5771141071e32883290ae213e40e34c018ae22d2a5fdc5fd0c962fea5ffc5fd0a82187a5fdc2cb118d2f6e0218346976b192c32788348377076c10281ba971315c427c859e96bf16bc4c34b1989f225624f8c60913e12b1600b86ae93e3097c2ea49c989e213b43f7499389e621424c1c2d30c8218fc222857501052306098810090cf062443348bf8886214a09bc5ab026d1a3e03280e50d1e19f2435c9930e65219e28f849690b3089c17244d38b56185203fc07f09a5214603f88c0846f01fc11b400d80fe003200ac07f00291f3e03f87ce846701fc119484980fe27c200bc07f002d0b4e03f82d2901f01fc424480380fe22fa3ffc07f10b11fde03f89c8847301fc11c47af80fe21423cbc07f10cd0aee03f82ba810701fc041477d90620aa43db47438b5e210a355c05b06262e222c3cbdb0f45105e47283f4862f154418b439b80ae0c4c1d9834e862f06b418b849e873301fc4c88015001a0da452e43978a4221f21c5c4170ba90e1e23f860b17690d7e2d8898286b300cc1c3831a83db29843b6854510690206409854f0ec501fe435807f0efa1e5c141808080ff1d0c1cb835f00fe0e641ac821312e61fdc0f682af0f2e2d3c12f89a682ef1aac48285bd02ee0f6c0148b3b04562b120f6c9730fee0e641cd8bfb0f2e278440187ff019e07b4270839b07321e5c4f0880f16be1ebc16f826f071616dc2dd86310b0e1232401c80f03da2c6440189dd108f16dc4234bfb96be0a9c3d747c584560b8a1c5cb5f0f5e07b43e2838b07320e6c137827305be0b843cb85b702ee094c014822b04462784334866d1472203a289c5590a252fd60b18bed84560b9253bc3ab14ed2fae05a893096bf2d7c3cb4be585360a74133811a96bf0a1c0404b1981020e5c1cd8b188e871d0c3d7808113162fd258cc5eb08f213dc25f49818a4e26c23a1c2ab13010206040874293032fec60040818f2e02045f68b1913021df258ccb1905021eba58ccb1917fe020258cc2ab0101282e295861690d70e641cd85d917d5202e15689048ec3054c171472384ea02d41ec408181021e5a050c15908a5020604087af10160ae4301825f053e0d7c03f811b01021ebc1cc82810efa0e5c5a787f705122614391408190161e5c04082af06be028412f8603053e0e5c03f8399143e1fdc5a7811a81431c8c05082a7050a1df2050c2af181e203c301825f053e07b411382e502ae1c8c1af82b305621f141c5807f14321a1408d80a1050a1df45b38ba50197032c139408190161e5c0f680810e4614260a989b483772d7c0dd4081810207b411389b505be14241ff87608ff7047c1ec45098a121d865f287f68a130e5c1cc89b8810307b411384ed10d602043fd82d7039e160c3e2839707160e641cd860313c21d84407865f0dba2c642ae87f7100603bc2f783f307f6187c20085cf0a9e1422435c2af181e203c12f8603053e044415982b105ae07b42c1865f09da1fec11387c5071628fc4358a0a981f0e641cd8c0e810307b43fd822707320e6c3918aff055e0204607c5fd0bd2191a040c1ed044e1fec3918aff055e0b5c0e785830cbe180c12f829f053a0a64301807f0c42187c040890103de254a606c15b1369302e17182df17cb047c49848078b6a28c2239c42b10ed05ee239817a872b16cc25341ed872a202c0f68be5100e302632a8c078c06187a0f6c39503da202a1b0c6490c3d07b65f286030c460d7c1ac842281030964040807f06c20a7414f81ed120205fc13a4c058312254a601c1ab12a530064b3880e97ff2fb430a439587320e6c1ca8beb97d6203a5fdcbfb0f2d2ff6182897097f70e641cd89e0872b0e545fcc5f310c12fde0d1802f03f12fd6146877c872b0e543cb4bf3812a11525f8c19316d10e563d7839505021df21cac7610f5e2f9440383950736090c2d286571316202a5a1c5e716852fbe28f89b097db0e641cd85f313c2203a5f2c35f06c227fc5f24beb93c21e5a5f4c61117cf) (q (ReplayFast.packedGroup 6 0x2316238850d091d22f61598afa915710ac58b489185e62e543e44867885623145ca8925089e17e42fd832506da2bba33ac3c7029e028c1ec45b18b6219d442ec78b0d3b2fe43c44675970219d440687510fe6056c228893305c204d41d3821f11f919d633a89670e9d19d64f2815b0fba202442c8b73106a06240c9882b03da24aa065c0cb04d916c63018b650e6a1d4c3bc84f102b61e2c3bd8775074e1144493842f0f0e171430987830b62291a309c919082e02f4066818d0cd117163368a19043e0b8a2d8c35f0b0f0df413b45778c42188c2a4865e882f0c144d0891886bf267432f888a8613053c2284277933a150418d8037125509ae239874484972f1c360862e842f17b40e282c704fd04de1e780f1016623945a7409d84c60f3c07884170165013e2408c30805700ac01b83488083013c2ed809d103e24442eb8b5f0e56219c1ff879f01de10f41f9832d008217144184041887a03bc1ff83f50b960fcc020864b184e231c10d8c3705a5027602785db0f3e2d7c3958289009e176c3cf8b5f0e560a2c2ed804f0e9602746218826813b013c2ed87b7013a20bc2d5813710621df430a4137809e24443248bfe813b013c2ed8b970e95013e5af809d009e1c5c39b8293026d06ee1ff843d0ae213ec3278c0113a2212c32185cb042e23ec0414137809e30fc3c6404f84960a2c2eb8995009e092c0dd8287038227445af872d16be09ac39482770e5e22f409b4277809e06ec5fd899484d72d7c2eb824b009e06ec4ca85ab188e1a740e088730aee11e421e85fd0c961904455858b04ee24b2125c04f013a26542ee8b5f0bae1c443a280ef087a0ffc448404f84962d7c38b809d0e6e0a4c125826b009e1e72135c24b0bae26544c78b5f0e2e027439b85b11689013e125804f0b0e027439b87a308f213dc309424b84960a1c125828b009e2d7c45e804f16be134c397424b809e02745af87110e9e0d7c144873883772d7c2ee86750e49013e0278b5f0e2e027439b81bb05261e320ddc04f0bae26544c7809d0e6e09ac3d08b5f0e2e16c43c9879b0376092c3ce426b8dea17f42b884fb0c922d2411b837b07822f0c2d041bb89ca16b41848b5f0bba176c1d2830504d62fd40dd45b188020ca403084fd12961f7c1a683771426110c47b424b88f213dc4588754809f013c14489950596013c42e809d132a17742ed8b5f0b5a0a2c12587390e9a1d1c2d8874909c2248439f83a506120a9c5fa8305037524860778401132e23d621388768b6302744ca824b05161d342fe85dd0bb62d7c2d885d708f20a9c1cd873f09d60e9413780d117ea09b40dd818906021274227851f084e266a1cdc4010735217602786758bba02741458744809f02745af8711009e016e1438718809f26541658b5f013a1c4439385dd0e4a1c6c4ca85d90b62175c125872d054e217439484e104de034405f8bf504da06240c787130cc619d4027805b0e3e0c144a2405b83820ca426384fd0af213142e88481137609fc07880f30dfa020c02d823d03c1217623c84f7064f22c438941bb866e0cf41938bbd009d02760dd809d0b8a1e8a04ec85d0512027242ecb5f0376171439741bb932a027432685fd03760a2442e8c430f3921764458754837706ec4ca809d0c9a17f45af85d70e2e0b046078c2917ae162e0068017187506ee04e85dd16be263c1448724813b26545af85ab013a06ec2c583ff0e2e2fec45e869d8c2a1cba2c5c5b1187e162c42e87ba8b1730fc0dd809d16be1c6420087ab0b1630f43da458b987e06ec04e8b5f0e3210043d584f10f661e9c2ee85db0bb216c423c858b04da2b2434e81890eae1adc1d2854f064e2e6c24e458b8bb216bc34e83d9023e249a0ddc5dd0b622d643d8409d932a17742eb8c49013a06ec3d888f50f190cfe21e8c270aee0cfa0ddcc49037602742d8858b10ba1e8a2c5c5d7132a162c47ac43d01de224644883f30ba6172c16584bc8b17177440c835f8b560aa430a41bb813a31244ca85d70bfa192c0dd843d0c7a15dc2bc833f007a03bc3cb8bbb083e1084509433f887a192c44883f3079a01043cb8bbb0842003442441bb813a0a9c2ee833f0376204a19fc9950c9617f42ee888b0ec5027604e8c3f0f6a064c19f8c2b0f550cfe61f87b3013a1ed40c984e7189217743d8878d01de26542d68329132e24842138b190f720d7c05a848f08a2113c0a1858b11e906ee0c98c32813b16ac19f809d0f66256c0dd86150f7506ee19f809d0f662654624878d073606ec3d5495b932a31243c6839b0f562e040ddc78d01de17640dd869d8f7229244c941bb8b5e0e941ec8927089e02d40a18427021e0fcc021899e813b027415381bb09a61e8a0ddc4790b5e16c413681890eaa153c4ad409d867e11e462480ef054e02740dd87cd10461a7441084f30c2506ee04e80ef0bb616c40dd84850b6209b4269818903da24ac41a439b81de0ca44798add09ea230c4cb87df079a00fc0e281c3088a0bf4041839b0019027607789950bfa312c3e6869d1042299c2b8809c8d3b176c2d8822709da21641378143016a043c0218b7b159205d40ed82050d39312e30780ef08f212142ed85af0b6206ec136818903da256e4ad849c8377089c276885904de050c0a78163016a043c0218b7b14ca05d40dd433f8bba1ec44088c4b067e134c40c433f932a) (ReplayFast.packedGroup 6 0x2f0e29f81eb03e52e5e00f80c907b20f7c2da83c90c6215845988b970606218a124c24914412ef618583de945f2c5417188bb085e28ba5ddc42f16612e96515884c974311ec24b4b9b8aa6188a5cbc01f0192011c0c58a3a84c7098c3184b95969a2d9c4d6490f85ea0bc4487871a87d717ec21483eb0c6503ae0c58a3c80bb03ac02e87a496e702d46024187828e061a58ec55d16392d7e23d8c2096a714fc0f581f703e608f403641878d0a19b45a980ca8277271c151818702760b525adc3c507e124de267893696af139420b4309885e0c22131c2e308aa08041314b4582c62fcc1714acd8a9e033c1ef8301180e2b3424f4b1b87260e4431a4afb83460782566c5010cbd03ae02e80eb159a2b9e1488770959b01745b2878c81d703ac56649ff860a24924fdc42b16dd1b9614e8613054515a615582e0874727cc2b486c10dca0e8c33948538aba214a45dcb31162218c23e6c6350c6617ec59840bf817e27ea309c13b02350e9e29b89fe81d701743c6805d01d61cda131c09500ea2c6c131419b833622ea075c3a700ba2d943b88bf90f4621dc213842b0f32184c157862d0c0609643aa89c701d61e7427387cd155309d406980d50ded1f360c481a9082e1bdc3c980e907e61f3418f89370f3d03ae12c860301d62644211854d06fa2f5c32f8aa90b3a2b92309c877085e056c22a8bf90f461e543c78ac9136a0b8c3aa85c50f42087410f85490ce61b3c554879d09ce184c1d7830b06de2b82554c259125e06ac06980d503e607a437b462988de133c214889f060a0c2c314863113ba158c57346298bf218a45e64195832a2aa2577ca7500a11f364cb88a511ca174c3e64a0d865217ac27a8479141a22ac4ca4ae791de227c185853086db18cc31a85b50ace11440a7836c874f0e9c566c05d0f352b26112815705c522ce27a847911650e9e1d3805d0f192a86067894107b20f2c5b343a780ba0e9c39b49218f460aac55041098212300a1d3c05d0f1e1e540ad8b650ee221dc217842b0f3210043c984f1074e1714309879d02120174490436d82c62c44227836d07ad22ae26284bf02fa2b9a43ac25910e91abe29f8015001a1aba448c54f180d219e1f0889111560e3c4334aa9861a1242550c9670f452486601875480bb017449082850f15248602e88bc90a7129c2d98a30900f0e9450443e7900e0f9a34ec7bb12421dca2d8cb650d390176145805c8a3b147c603435f88f6147202ec28500ba1e0455087b280bb0a1402e427b82620f9a02ec05d0ee616c402e87730e7209ec1af87b68dbf106c1e9405d850a214c142827b02b6017436f886f15511b7e34e82a70dbd2aa65b287850efe17b4077815b10ee109c1fa8997078a1de41eb892706020c143c3899d0f051f365d0829e84f709ec3d987470f9a268614287808f9b1f343fc891091ef1a5c47b495b832614ba490cb8112cd1b7e0ad82e105ca08944b388090fba2dcc50c819116b623da33ac8d907b109ee490827b01ba03bc33a87b084f724841428773094209ec4b989e50f621eec2f7894884f70a143b9805d055e09ec067897307b21ec41e285b50dbe0fd24a4c603021b097c086492188e60a144d0828500ba17bc0778b650eea1dec39a84dd02b621dc5b88455084e0fd41f983c5063e0f641eb80bd019a0db44a484a9094a06dc2b1884c917b2d943de46a7854e1dfa02ec28b00b9098e353822e826f098c09b485d8c622e442b18a02889316cc31484a680bb0a1402e421184222aa202ec05d08921dcc3de85b193ca1eea224c05d16ca21721f5c2db08a1060617982f50f9210ac1f2405d80ba1dcc0c0826b92e61ec2071c69501c506062d885ef01de100419687ab019e24741ef83d912821ed412f86030eae0c041e28189148e21941fd840d0892263a075c6230c42150432f405d9592060402e80ef04d6017407780dd159a0174077895b01d600f406e80f90c0623340418085134210ac1f582f3071e0a9c45e8920959b19d43bf405d80ba2b263c0882515431fe43e6874712230a9c34b88f7159a244202ec05d03032d943c5410d8302263a02ec10d0b6203e44d088ab00ba27465b2878480bb10ac543899f071e0f1c21586350ace017422849a196ca1dfa02ec14f02c617341ec8695014500ee01d805c933f2af4159842b12622a1c22880a302c6266e3498a18932b150427f8496821b097c086485396ca1cd2086c1090b6210041968137021a180c429495b96ca1d4a429c5ef03020abc164899503d2214c15148658a9e2a820c0c27f03020a72086c1090b6210041968137021a21944cd85ef12b5214e47288530235256e301898f055e0b24163895a93372d94375495b932a001c0418067133600e44ad83190aa60df4311495b8a9e222c4ad81f8933726540c481ad02b62c7c3bc84170f05265642a8993854e1d4a4c7c27f053a08440e4495b8fee197a2d8c2850b6124ce06980d50de119d62158a868b630a2c2d887730cea2552490c69711ee24845e3866c92431a5c2db85b504de2e941f38691014519d62d887390ee62e041afc6030eae033c1ef89410602064c1af87b48b6316c433a491191f60b941708225143123ee0a381570cd923de5b380ca8d2f094c5ab46758f02255415387808b63128407c85b1066210045b2878b0efe10ac4558a87064a1af434b867508a1)))) (q (q (ReplayFast.packedGroup 6 0x187c3108bd70a76107c4f6495d883e27da48fc7f507260e4459b485d82962a9a367c1751535191601487c089af13641138bad03ba06e4219c047009a2a4a1cfc39f134510262f9863087d7100c32243a987fe26e209bc22704c610cc594813686db0bcc17b84a484c70f1c5a341378642157426b8b270b22163c252836f075211d443e409d86ce182c4d3408988120f2c089402b82ba1a1200ec2d70c4e017400e815f0f0204dc393401d8c4e0b5c0af805d00561c5404482630056189c16b815f0112017438a877b17f21e2415787710c06097c14f811102c2031409083df00460072044c2d70c4e01740af802b06da1c52015c089013a00ac13142d585062fdc0fc81f301ae0e1403681e7015a01dc16a8b8a84c703140b0894704c500ae0158089013a0b5c313805d0312073c53780b502c22c2457f409d813a0b5c313805d02be0faa04ec2d70c4e01745fc872f011200ac0c481cf14de02d4390871b07be056c5648029136a0c241ec872d0b8a0f2c04e8669031a1ca2044c62700562fe415982b1055e062412c808902c2217413a80b5123e0a0c3ca86ce923f058401587410d9f040c00f801d82c2007436748758f46219e141874e90bb189c0158bf9055e0ac4159808904b2062413a80b502c229640b080c105660ac448f8a0114321a4c5e6408984b2062416b805d0e5e1c5c5c5860304ea0444056808905391f5e019831a8057189c16b802a8d9b151442b85a303e6079c4b145658a8a16a21d7c3cf01e20fd2131c63308520e4455c82628057017401583af0aca0e8a360c5250c2119fe296861088e709fc2f685ef10290ebe02e802b075e0e8e5fc872e84c70c24131402b88e600ac1d18137818a1fe45a683d9128e24c41e481370e8e0a0c3cd413782a603f40a8867f056604dc50c467f85c618cc10f8a430fae10d2314c5ef04fd166e12c829c814b02942df4473805611cc2b2c2b302c22d3452c845108aa10ac06280fd02060394047899a88e700ac1d7c16116e22c6c55c8455075e0e842cd43af82c22dc458d8ab9061211545a280c507be298c0818335075e1b3436586870d0617e42b243a382be1e04015816116e20e8c3bd877508e61e1c420859b003b0acc0b08b1508a211545a6892708560eac50c869301ca040407e801d10c5166e171822b145d11ce0af878100560e8c0b08583082f03141ef810300421b3a1d1c02b02be1e041b6c1610ef603140a8847301fa2d3418485c5026f1a4c072402b82be00ac02e83ea80570174393815f0e2a00ac09b82af05660ac438b82570c060a745c58111015a022605a872107be0f641e283c70e4a17bc43a81850dfa006c0ad812108aa0dcc044867e826f00ac02e8727074602d4515872d0e361c843078b4507be0f642da85b90c62027439484e706da0c2c2478ad50a1a1b0204ec0b507b216d431983df06021c6c4ce872b10ba298c504402b80ba0e8c396815f0e2a105c39382af0c061c5c12b8275053a05fc36e809d133e1c942f7862909f20ca4545813700560ec42cd83990c4518a62f7860304ae0a740bf81cf131e03c42c4c6290df9027638b8727080a1c7c5ab8729133e06bc39286fd0bde027220bc05d0b121ca427381cf0e4e29bc38d87210c1e105c38f836d0e56219c27c8725065218a414b81378bd6013c09b86fc8c5306a4389436d8c520db22c4c05d0b110e8e0af858300ba1c9c38a865f0dba0e8a465c9070aa61c4a36ec2af0e2e097c3018b8b0c3e18845eb8413138a162a1d1c71b168a1b7451583d907be16d41e3863113ba2eec39285550e560c2c1b883030e520e8c38f84790e2213f44f146dd968a0c2438d80b50dba1ca427083d5145a0f5c18587cd0852280c5988a8e8dbb1c541f58589839e29bc0d5871287d71c4438a82830e2d0e8e18484ed044e075c36e82df0b26081c2ac83eb13e5057e02e8b6507461eec5f9815f0f72062438c85f301921e9c3d686110a3e261451583d907be1ec41e2830109160dc43da852f093e277c28684f309fe2e4c202832d1381057e5b2805d0e321ecc1d18bf302be1eec06481890be61e9c3d686110a3e148c295852717a61ed45e883df15b616243618301005221f4359849f03fe0c3c265895c82bf1eec064815f0be61e9c3d686110c6228ac1ef850d09162b3a2c4c42f025611421d1cb6500ba16245fd871907461ecc06483df00522e5a1d1c05d16ca1c643d980c90b121ee45fd818907461e9c3d6819314021ed4465892b0f6e13741ec83df169a05342dc830116ce2ba43368acd840a129a2c4cb650b062fec1d1865f17fe1622316c55313dd162639c805d0e321ecc06481890f5a0f641ef8931078a00a43d8815501fa040c22a892708a21d5c06e813107561eac213862d159a234443187b50f6e08142c44bff83261ed4448875687472d945fd83a300ba1c643d980c90f720f641ef8b4d0b6a0c0401486310c6610bc5748b9782aa1b3e1ef84550206023c5318335075e014c33d86ce95d31e9c3d6819314022d9c3da866d133a159c3db43a396ca1ecc02e871917f6057e0648a2b0f4e1eb41ec8931078a16d43d886330c622774213842f0ac215643db83a308aa057c5748b970f5603fc06e88d097f72d945f9c05d135a1c625ddc631177618ca5e6ca3b000621bc0724bc7876e168a547c2230db9161e54785871339) (q (ReplayFast.packedGroup 6 0x2192364c5af0d9122ee58d88ba952b2ae455040cb85e2032a19fc3ff067d12f62f484bc92c722444b1499f8caa267a429c5df10a529361ae8b529477177c58e4a2385ee2b424c1c5e9130506ee2f381ba889316ac224494b8802252a355c4fd0d550fae0b683ea84c7178c13146a38bc61a8a50cc2ab09a527c62f489f0842f097c10b43c18bce0f024cdc5e9183d0ebe2f28c24809f17b402741ed890a07b2199c549176d0c9e1d78327054e0ccc23284ed0d3f0a1439a4327875e000c34f828b064d1bde3c187850dbb11e4458432789961354270872b0e5211e4193469f88ca13b426a84e109d61d2c3a4873f050a1cd406787330a9e2ce2232c4ed0e210ebe001809d075e0a2c232463786162dd2232c25f0006180c00e8637054e1a7c466828517b21bcc1718797023e24c43bf83ff01de1194210841f13ee14fc0f589b705460b244808083021e026404b81f488cb188c28f85530a7e164c4fb839d0872119234fc2a7050a1d4a31bcb1b05be0b8411382230e7623ec142863717b10ebe1d787110d3e0a9c051469f8e221c8416f82e10456088c0a3866d0d3e028a1d7c25f0c0600741138ac905be0b8c389811f028e24c439285ef0dba107c205853f03d6301c372846108b20eba36ec7210e36188c28f85530a7e163c2c9858b0ac2101c53188ba8d97094c137409d8006027438b86cb05221dc41538645054e033c13785bd0f1e1e5436e8a188d971e3c3ca8717055e007439b89110ee21d543018259053a2e2c4e38aa903d6180c37a81a903de1bdc39e86230842005204ec09d13360a2c365499b819e0a9c13785b7146e1914367476189da076a367c2a7019e09bc2de8a190d9e1cec36ec0cb07b91b3e0678a4d12211b2e15386450e420a9c50c869f8e3618de067826f019618da04ec09d06670a2c051417f80460192051c2830e2902761578003003a180c12f809d050a1bcc5ec80a3010a1d4c4db88cd138e0a7c0418115022e1bac00684211735028e157809d050a1cd427686f30ef61dd430182b30562007450c86790d261a7c0bf82db0ea623343cb80a304be0a7c088873509da1dec3ba844b0efe0ffc07785ef021a12843678043021e02d409b417f8d3e1a4c33c82850e6a13b43ba8603003a0b940a1817f0147028c498417f84be0a7c088873509da1dec3ba844b0efe0ffc07785ef021a12843678043021e02d409340a3819a02f40518669124a0fa40ba833300a1027612f8603055e007416b87110e2a2e2c14e817f05b61c4c4db88cd013a021420586230aa607bc2c58a6f0232045c06b80070105102e210899a86eb00f40798082813b0abc2768b8b02221b74113872104be0acc158801d0896286404e869f0d9e13b4390871b06ea0f26498813686eb19e405a80cd04ea300c02881890e520f5442141378b9a1b544a38a510c5e04dc5988a6302420dd42c9417f8e2213b4157860304be0a745c586dd044e0acc158801d08960b5c1728157013a1cac2f6871109da04440bf83e101ee09fc0da81d703122fac537417f89da1c8438d8725024e02d413a818902fe075c0da871308e606a407886fc824f173436a894714a218bc09b8b31024e0f7a09bc3c90815027639082b305621a0c36582270e36097c30182af003a112c250855d0b1e164428f836f0c462c441d68421083e118422c8331026e162c1968725169e0fcc079809c8c8b08ac1b9c15705c9032e065864504dd049e1b9812680072fe441a87c500061d840a98b1e8ec320243ee82b105661d820bbc0c902ed1d860648153054e253c1378905003e1d82001cbf900061e224f5c5cd0daa29444a8c9470c65000e0018bf910e923a650f88189153054c06280fc90eb073c43a47c597f21f1400148478aba211c318485d81aa034c38347c58e5e0a2c3d1476184a2217236dca4314562ac20aec15d0f89000e0018bf90e9e00ae40487dd1221000e0158bf90e9e20d411388e90ec213b41138789106220243ee82af05620acc3d182590bda21b416d80c1154a011c02687f10db620ac23c84f5105620240628a3b01fa1db400181ab177e22a424d46db844e13b415782db154a011c060835794320abc06280fd01ba09fc0da81d7031a2d34334410194460402015c01d089600ac24288e917f21d3c3ee8809106a1e2426c82270aba16442c7836f086617e42fd83568a671b6c29944338aba1364113858f0b220dbc07c82d713ba2e44159843309ae062443682db12a229ba474cbf90e5e1e24266c2850f4500ae4748bf90942133400e844b0e9e1f74404882b106a089c2ae8bd513d628942c8858f037206dc1b78a9b0bf61b0c3438a950cd200ac06f84d695370dbc4ee82b309ae122c5638a94931f095c4c780f716f923a654d87a3094213343ce87a10be615744748aa705b218c2553c52710e12a6e5fc872f050a1e22549c549180d052e28f859e8057052c015485d8f822cec42e8bec830f0b7c170822b0446061a547c603180e270429f8621145f107c5194a098a9a27b24b1c60312c51abe00a800d158906c6301825911b6188430f8bd7083e14dc00a800d002e06c406b827480ff1d7403f86ae938310842a98624934f154c50940e18c06188430f8bd7083e038450949a3855e180c12c8b8b053a188430f8bd70826145c509499f8c06187c3108bd70a6e266e20f858a92c7) (ReplayFast.packedGroup 6 0xf1445347d787021f5a3e8c673009220fc3e887d9100a2444423878690e32874427cb07092d211e14287a0907f19cc02487d10e9a255436c483b8a82301a3e8c02b026e15843e2c541181104de3e28bf910121f743a7813712221e223e2c5d90f8a19cc0158bf90eda1f4414887888fa314040d289ab06021f3606788de8197033c06588de8dbf0aac39746d985221e1a31bc78506521dfa26bc2a70f1100ae0158561124201243d087550caa2704502841f178a236a015c02b0ac218dc26b46c7819e22da31bc6551556180c210841f0c3e236c29b89ec89af135c024863716360a143c386d900921b1a36cc7d9122118de0158561009218da33ac00f000e1bf226bc4d70ac2012433a879d0f4219544d1877100921e8406782a716ba1e4c1dc878f0f2a244439b8505115e1d5233ac673050a19d43e887fd0f06244414587488ceb158426b867300920abc33a80cf054e1b6414582730caa064c4358549136e270451786248db31f6440289110d8f0a2c3a64675855e0a1402487870caa1d4c4fc89c1136e2572339c04909ae158431bc99f0e5915862ec801c89af135c015851b8ee20e8e4f287a28057135c1d18bf90f1200ac145874e8a1328dc3438a45049504de09b87a289af04dc490447383420a5a21ac32312790f8e2b1863085930b243fb43c9953203fa1b9c4750949057e020815e864f152c2d442f78c06188a16ac603148d08961128372842311e4279892b092a013c0bbc03705f1038e00280e2826f0a141d1412789b6133c3f5409d8a5a1232024c09d02a603142ec8b1501fa01240ae812714862542093ca1f16362d345df4049813a03142ec8a4f02a62c541598049054e05dc13785b7146d012615982af013a054c06285d90206010c58a801d089604dc02380f901b20c9c30186f30ee2097c09382d9053a0a7c363875303ce07ac0f481110422021402480830ef2045408b86eb13ee068c189806b007108463bd85d9149e0f22093c0470ee2097c3bd82af013a054c06283270c060b9414f81111262049a09bc09d008e03e416b8298811f0bc417b87d109c21242023c08f064e180c12c85d9013a007402380f90b06189c16b8153018a22a406e813705c6087450f821105061d543cc86dd03421e7441d827517860f8c16a862287c7147c2a98bc914261e4c21c84828423180c39b87330bda2a3c3a282110c4614fc1f14137813a176445480dd018a293c0a98103162a023c193860304b200742258583055e0acc5c5829d022210d414186f50f2a11cc3cc81270eaa1b740f3883b026e021402480830f2604f4241c3fd132d11ce50f809c886b0c9c157860304b202742ec88a901ba0314047801d008e1cdc59185ed06ae1ccc4db8c2d07c7188c523851f0aa61d2451984e116ea0c1421c83cd11a21cfa1abc0c506ad061628d81850905023e04e80c508e6023c14184350f3d023e23983e307c202742ec80c5149e054c0818b15003a112c1938583055e0acc5c5811105061e5441f879f0aba049c2c8808f026d049e15985d9013a03145278153162a0074225822b05b2049a239c3e3013a22a406e80c5064e180c02387370e9617bc08682af086b251c4ee43e3813a22a423984350506160c41f879f0f3228ec2ae83e30c6911ce04e8153018a0c9c1578b8b022211cc16c812288e710d4193860304b20abc14e809d0bb2031400e84730c46108420f89310dd207ac3b144738b06147c141883f10e21e7a21ac09d018a011c1abc9310e89084622c84610ce9011e04e80f905ae073c14b85d9008e142404e40a7806a09d2023c04707c213b4113809d14ca0ac415980c5115205441ec80a7177d011e15783271716180c10885ed04ae027411380f901ee09fc0da84330baa11e427681d7031209d40ed8a7514ca02d40238a4f1262204c0a98356886702c436f440b801a005c52e4211864e180c0e782af042217bc08680dd11520272108c1cf055e0c9c12b8603053a08445c5809d01f203dc20584ed044e027453282b1056600742258257039e15741b6858f0b2210cc1b784d7162206244278a6c8817287c23943278b0609362ec8002813b176404e413b80760d1a08fc1f9049a240204ec583013a047c1538b7b0b06027458d82a7064e160c04e8003108e1d543c787370f3e061c36e879c823f0c9c2c1809d117618dc17181571176102c193801d0896160c04e80030c4e0b5c171811f028e21ec09d89310ce6158421a413b89aa138409d86c70e6919ce3138931086a1574339813b0e6a1d4c3c286dd0f0504ee30182910e661d2c3a481ab027519ce4988b1b0dee1b6414887750ce51b6637b8b1b0e7619ce33987cd0db2294243dc1470b06027458d801d089613b449884350ac227aa21acb1b0c6a18c42c785910b6a17e42fd836f07ba10d4178887a83ef07dc0178a4c91770c9c38b46f7861614a45ba440b864e160c04e82df05c208741158223044e051c31b840a8d8f1bdc3a9463795ce089c39b413b84b2254c06980d50d8e07a4240813a8817160c0018603013a007438d87150e221c4c12c81a104ea2f0c05a840b148e188c394851f0aa613842c584070c6e22ea36ec4f70db91bde26584d509c21bda423c583013a211a193c583064d1b261e386c8830f0a9c0c344d7871a135a19fc5eb067d252e27e894a9537195c4284865833a))) (q (ReplayFast.packedGroup 6 0xa9c0438021019605361c7839103a904e613f81df0531021e09c82db010d04e6010826902721a9c09c87f5029904e601082a70272008452c80ca8273008415382af0272180c46487f9029b0084065c0c90006032a09cc02105ae2e0404340cb85ca07fc1178b63129d021e49f8021943e032c010802384be1dc2010c0cb055e04e4301877f11921e042f3802105b6031414f8111029a1e1c454822f020604841ef8b4d1082008c043868e876f164422981618aaa275a0a6c6490a61032e12c82af014a04e40b0860301f205342f483b7102221dc3b1842717160a0c4e3864701ee10cc4c780cb04fd0ede0a682af004204e430182830bd20b6c02983b7018a21dc07e842701ba191c13f810d09760e9c2ea43b78bd2000c15780a502c2180c16d82d90ff21d1c06284ed0eca03f411780c114da244c06e88fd0fd2043410288b303ae20740c68a5b147a0f6a029c6030bd202243248053018a21dc3b58427136e233432380fd0af6037425e83fb074f0f14508414d855e04e400180a502c21e6c06288a910ee05345158b4d01ca2b5c21b41e5875611520b0c60311920e9a09cca1f0c120084052881902721db4157878904b20a740f381eb018a179c16d82d905ae0b24141874f03ca19840b086470ae20da6484810c83cb1e2412c88190bce0edc21e84ed01fa03740f283c8859302943d141e59032179c32385550f1209641db864f0af6120c3f884eb0b220cd41ed83c50baa12e41fd4161884e10f443b88228273179c05282af118e190447a8822811318fc31089bf17ae187c28a805e80eb146410a857a80bf0da402f4021943e008202fc0150815014e46485e714ce111c41040218112029430482af0006017c3c4877b0efe23243c08bf5150607fc47e81311151000603a86a10b9a1b543368679020628ac010843703ca2c84000805280bf022402f82c902a604e4052882302c22164433405f8f32054c044805f02730abc5c58111024500862e686d51456040c527843708a62c84431802107b616d42dc813880bf0b2430480a51046058412c82af053a160c411870d0bce0b5c33088590c8218fc172874f084e110c2228519042a087454880830af61db403481a11642114c0fc87f1073a0dfc27e805f06520d22164c0a50c120abc1d388c70592192c141886d0e9d0e9e12c88190c962f5c30f8621053a145c1d342c9855e029430488c70c961e8a044c2af014a0edc2b78089106a1e1c5c5811110420584091c0c50245022605282af0b8a0314157800304be26ec052860901121e243bd87810c9205844c1808505ca07fc16440898bd2029430482af08e2135c00180a510ce20240b08a6d029a022447e456f8f420abc052856f0b8b182440c877f0c9209645a88bd70c3e264429b86e88adf0abc05283b70c12029415785e70f46135e324864116a22f5c26b45319146190226bc443084511c62f388230c92111e320863f17ae110c2b78c14876f18245da88c71032205c5eb861f16a214dc1d3c41f0dd10c9e09e8419088d0b2611788fc848b0edc122832685670e440fb422f825629e2054c7f5015107de1c78b170fe907562ee8b168363106443f411f88e609d2065c4bb13e102b62f489e111d621fa054c7c910f902965f38860811307fc172402f946e17cc40440038006054c06282e1056600bc5fc880905620b94081808d0b9a1a641ec8089024500be01780a5039e000c0248153018a0b84172810305660ac4046822f108a1a94065877a814b0294017800302a6031417082e50206023405487350e821b3a054c0c502a6040c00182e503aa24143a940a5805e180c00185d9003a054c06282e105ca040c04688db009220143678786805f000c0a980c505c20abc5c581110245000e2ec801d009207dc1648603000600bc3b586550c42187c20f83a6805f236c14187a0800707dc16480030bb2007402480f904b2180c0528829100a1dac3a689d901520abc0178b8b053a271c0d481ef0032188c08c84210f9d02a60628a4f02a6040c15580a8805f03e416481f704b209d402485d9003a000c052876b0c060abc159802f1715029632a81b0805f03e405680d7005e006c08882c90bb203140a988a900060074225804905ae236c41488050e9a276453685c5128e029408f8622814b293c28f80a515090b2616482ab10ea07da164c2ab10120314454874f14da0b2415982b1169a24c45df40a596ea29ec203830b0cd228f405242c980060aac41584e7101203145278153020602a602482e303aa087c48d830b015216cc2fc85fb0a62123a054c5d909ce246c1858a6d0c6218cc46286da814b02a40524213958e288c2488b41091902e63058baa815328dc2dd85b908e211bc5118509017202a20fbc5d9003a012415381a70f0e1d4c30188da800707dc00181a78556135a001c5d903ee000c024821302a60aac062810303da1d3c3b680430a02069c11f8ad903c207cc14186fa842717640fb8003003a012431382d701f2073c15588a915be1c340f6876d01ba1fc456c81ab077213fc10986cd173e0b2414b42138b9225ac10942c9859204320fbc4850bb2007402480f90f8a0a9c3c387d90e9a069c530876b12a60bdc0fb8421083e003400a80d68fb3073c2ec801d0f8a121402482d701f203144548a6101ba258c17b846108b20a5c49883d9102e) (q (ReplayFast.packedGroup 6 0x113414086f313161c3432c862111fe1dda226c44d0022001c00780010de1113601e803f13361c3c37c86ff0022001c00786ed05120a1414586f1072f1bcc48886ee82931bd42eb803d007e266c0a486ed051201720a4c6f50bde1c0c01e803f13361c3c0088007001e03ec382405580aa2bea00fc5770f6e007c0a441fb846a2ee200fc769003e14c2088c5410f5e225443840638bd217f4160864d0c81007e2f0801f0e56018c144879e80cb112c5c6406389ae308c3c2401f872e007c226814909ae1e144d6851907be00a40c4861b0c5a20bc0aa893b10821da41d581fb02220484031806503f21a0411d8a950e9507ee00f8397089a052430c89030f3d052626b81490f09007e26b8785003e05241cb844d09ae1e144d681890c160e143b481f9112208ec35c401f889a135c3c2801f0293262c418401f872e0e0c23886e7081a104426b87850c5a20bc400851902aa24ec4d6894f0ed2249c07e83ab003e222c0a4812917c207ea238c4710abe145c2b7455f89ae1e142af877c85330a6414a85598572097c14e451989ae03243c2447189ae24fc3c2444d80021eda0a4c62d112220f441386030c3e28545f1814910650e5e31686db107a209c26b87850df620c45b287b7029220cc326851882b319b4367887c8293135c3c280cf008218b441783d9078a24743f68931102a1bdc515894710021f54238872b080215640a481590d9a2cc422685910c6216340ff83968ab31144213879f0bde25e2238c0cf00820f642de8947017e05544d6847100a628942ac8b610c611bee316882f09ae1e14371c52712bd1b6e3b484d70f0a255415682d510611b3e0298a2c8d9b2cc44a3862e8d97014c36145578412164228cc6210c4a155c28c46c184422c0a35ccbe10e951a3e32688a08c5b135c3c2868f0c5a1d2c352c1930d43033c4a0462d8aee1edc26b87850c5a0a4c39589cf10622a4c3b4462d8aee1edc32b8651106220cc4b385770f6e195c31688308d1f209c2f085770f6e18b441886698a82195c603462d89ae0ab43c2460b8a32187a2f0c4d712aa1e122e2c30116bd15de26b89d08adf157c41840d581aa09d22b5c52716f115962fb86108a2f147c30889b10a2e26a4419455f8a7e1da22abc5530ed114d615f8c1887930eb43ff83c88a63207c32c89c10a32188430f841f0a7e1b9a28cc6010bfe1b9a28bc5f3057e20ca26bc79f05021edc14280010e5512f629a8543001912ae32b861e88e7143c2df40b7816e1b2a238c4e1019226b40cb818f08e20c2c05f8ba4870301041e683f111f2110c02e431d80660e0418e4447844208a42e643f7879e03a41fb42c985921d5a1f3c5e107cd10662af81b909550ef618287aa86e7154429e89ee86d30f141fb42c98a7e18b2122c31f17b5026604c8348818f031c42f415f82be1ef2111c5f50d8106c61de85a682bb155c1b94153967e0b7c1708147166904f628f82f6827314042b240e18c0a2c3a065c12b118102b61c986e30ad5029629e8ba0811306945af408783822d2a010c2f305e21efc5d387d480072cfc3614001800600040658021054e1e2a029c19716a9008600080210006054c0628087104a0b8c02982830ea22b2410f8931000600044068b4d097a22a2043c0030002032c15588390ede226c0a9802111b620dc4da87510506014e043800182a6014c00180a50c0602b412f80cb05960a7c4dd85e905ae03e44c9808901c204e41538021136a000c3bd8781018a000209cc64b13822e0c32087cf03610226466825f05960a7c2f486490c82106409e81b101061f3c05781390489014e0a980a50006180c05682cb0506097c2f480890c96008402989b5018a1d1c3a08001926203f4171815d0252088c0004053814a180c056825f059617a40448649143e014c40b40ad82a6032c05682a70ee103861538786815b008417180f905ae0b243aa80ad016a088c11580e10f2a03f44988b4d09790386070879a85930294301875509061e82070c0a50c960382056c47312a5029630480cb05ae2e0401080f9014a1e240a980c50eda0b242f482cb119a2df428b874f136a20d426b882305c608741b482cb0bd209643868571088e278405688eb0fe204f43e7833309f22f1c041451785061e2226bc2cb138e17a432788c70c7e15c44c744bd82522efa11bc237047e003c00380110d71120e324889888e3032457a8b74888f24a43a7407f8eba154c03f4433911a17521a1c3fb06860cb2065c15301950f6e53589fd0a6e20a21e4c64f13950eb632783b9087a305a16dc5b30c290b660c6866683bf03c44cd41238c121902065c2e10043031449880210006032c3c582a7127d032e09182db05b2000c05280211072077c065861b0a3e180c387880d055e0b5c062876f1716096414e89c5148e15dc2a4855303ce20b422588371746138408b80fd010604c40428b751792164c2c7830b075a082449a40cb8042000c065878b054e008400180cb127e1e2a065c003055e008405288390c06048c1e4844b05b6206c06585ef05061d440628b8b11ca24a43f980fd01ba04341ec83c511a10f263118825083e10845d189b30edd048e0108003014a20e41578b8b0222054c09141df8042000c40d80cb0bde029441c8603055e18845eb861f0ede271c29f825f0731032e010808780061e92010c1530042) (ReplayFast.packedGroup 6 0x3112012c7c304da09bc01281990d3602ec33144ad80ba2034003846f0ffa16ec1d687210ebe234c4bf8808875b0a243ca405d800e16cc1c88393008218ba003c041000e1ff42678560800f0104003880509aa1582003c7470e8214041c9838f0082158425684db036a1f940038627005e1c2c1d6829300b91c2e3908a9b08a700043d640078082203422983ad0e42000415980070f59114e3858721003a0e441c6815508a51c2e385823f0ebd1c2e03088890ebd0eb6280840300c20ee41a6832f075a203438582930f591c2e153800e875b0ee432788dd0e160eb23a3c04109ba1582008c4dd0082158400881fb80021c82008c747100a1d7c02083930f2a16cc1c8862f101a16e455e801d03f60cb43f28b4700221fd20fdc64f0a8a0ee420184ff0b5207ec386870b088211a23a3c4dd0e4f0e4c1c682270b2115861c783930949057e020805d02be1c9c2b087308e4f00040af46cb8d9614ba0d4c193101500760d487b300021c9c3cd801d134106a600e81a8847b06dc35b8aa2846308f41188082803b262c00e437986fa0de41a7447d88fa0bfa373c3a90ba919ae0a48a9a81af035c45a41a983521e0200ec01d0f0219ac3d981a985021e6a06ac1a901a90fde19483f68cd70004393879b003a26822a0c5410bd50386258863c80f71e4407089f0803b01ec00e87470f6600043c28726864f135c022c4b1064d0076411801d008a01ec36387b2864f18fc61a872a80f701ec0648941064e1d1c00e804510450c9e3cd82d7064d01160c9881d11221d9200ec01d0f66011403dc72705121e6a022c01d0f66208c30188850dce294c3cd82b912060bb4022807b0312064c40e87650a9e26dc16a81f9070a104c60a407b8aba032427680410ff209c42db85bb13ba129c117820502a20ad2022c25f0f660ae40648045036a0f2406e80ff03a226b2022c4f504be1ecc15c80c90c061d944db8797008a271c3cf404589da01040eb827100f6076411085b704a2094c022866b045e04cc319479f8c0606240c9881d0a9e0b540fc838507311e5e3b280c9121a1fa44d68189032620742a785788dcf00743a3879b064f0a1c3d9401d8082208c00e8a69064e1e5c40e87650f3e010436e87470a9e0ea400e88250a0e180c15386c716f60624157849d05aa1b9c4e3837d07311e7e1278b588f2f000439386c703261e5a193c823008200744128649064e17a43cd43278eca000439383270f2f1d1c3c2c28b0f350c9e3cd81cf0082007441280010e4e0c9c07782cb0df10c9e020801d0c06209416588cd04be26dc264829f064e2782372c01303d21b921e4c4f504fd001e00383c882ef001c0bb440b800e102a108c0070421059600381648377001c0dd477d800e2bb21b2c00706c91da60038a5c8e7b001c39e4363800e0d8a119c00704650be600382f885ff001c17f475d800e227217ec00705f91d6e003875a8e97001c3e542d3800e0b4a395c007101d1c3e00388028e1b001c3fb4239800e08e204dc00701351c2e00387968577001c15d4083800e020a382c42f14721142381c0c31539006616b80010dfa1764313805d005601243e280188dff000437e44a18a4e25f4421418580ea0a72070c4a1030901d62508074803f038400f46fb894228521a1c4a1068500862508020810f021c00f42118422007a36ec6dd003d161e2c3801e8df312844a4410d8942043237ac8ab003d1bce459801e8de3283400f427784ee007a10bc217003d0e6e1cd801e8ddf21cc00f46ed9686007a373c7d3003d0cfe19f801e8db722b400f46cf9712007a1d7c3af003d1b3658c801e837706ec00f41c7838e007a35fcc01003d013e027801e8d73252c00f41cb8942072a355c6ab003d1ab64cb801e870f0e1c00f468191a2007a33ac8f3003d131e263801e8c5b2b6400f461993c6007a150c2a1003d182e45c801e8bdb2a2c00f45eb9256007a2f2c99d003d17865a4801e8b83259400f45819436007a0c1c183003d15fe56e801e8af71ab400f45799566007a2bbc7df003d15ce4ed801e8933126400f457192ae007a2b7c959003d15b6461801e8abf229400f41c5838a007a0dfc1bf003d12de25b801e837b06f400f41c38386007a194c329003d14c62b9801e896b12d400f45198af2007a28bc56d003d12e625c801e8903120400f41c18382007a259c4b3003d141e2f2801e89fb17ac00f44fb89f6007a27bc4f7003d13e627e801e89eb17b400f44f389ea007a26bc4f9003d072625081c8899312842bd41cd89420732262c4c9003d130e261801e8983130400f44bf898a007a25dc4bf003d12c62b8801e895f12842bf447f895e007a23cc4bb003d11c6258801e889b11fc00f43a988f2007a197c4a1065d0e5e2508580865b1284196414989e6007a09bc4a10a0d0236177823b052901ee0eb808d03b100fe2138b2c807b170432b8898802310f41d440078dea01ec003400f80021f42003c03d007e266c3878011001e001c12f827f05721bc437c86ff026e0a141458396826f00f401f8011001e001c12f827f05721bc4000867480f71bd401e803f13361c3c0088007001e01ec15782b90de2052438682ab089a03e409b444d80221afc33a41498e1e004400780070de2175c0a4870f0022003c003801d0de10526000804900561f14385407b8dea170403d800f0292))))) (q (q (q (ReplayFast.packedGroup 6 0x17b41e082a102220b4c1d8809906f502ee55e83b909ae0e440fb805d86520ff41a24025804a1e543f2805d008f096c3bd4025808e1d04012872100021eb41438794808f007c023835500de01cc038835106a60094390814d01520ca427e81cf00021eb42798393071a071c2bb880509da2af42c683fd087a147c1f88bb3079a0c44088402587220e3c0df84f3065215b41d486190432009455e802f880210fc041803b07760d32012c40106520e441c686ad01da020c01d834d089e0eea008c01f00222af401284db005d009600887ad003e00943f28abd0816201432e879500021c841c881f706aa01bc039835106a601c405d8aaf0736001c142877a802300943f28abd0bb60d54037807300e20d441a985dd01520ca43ca85d9101a0ff415984db13720042012c05d0ef62af419385d9101a1e5426d8024864f2af402e877b06aa0d4c1a8807300e201bc0fd8aaf081620141a583268817007c2b7802e864f13ac19343ad900a02ee00f880907260e3405d434b83561d7a193c393071e0e34236833712861632159c35506a60d44039807100de17642ee83271019011e023880c8177149c159402f805e2032023c80907220e4c2f98106803f2af400f8805149602ec02385ff178102ee55e801f14962014502875e808f2af42108536803f007c55e834b0b06011c40685fd0bce14d421e86410c7a086c37d861e808f007c05d87ad000e011c3bd4381884218921a5c7f5003e178c1c8838f162d0cfe1dc85a8864f10f4054425b850200961428010803f009400f87e503f713941c7838d13a900961aa806f00e60d441a98071004a2aba083c5d90c5d009600f87e500ba1dec01287ad0cd62014146874109de007c3f2805d0ef60a343a0838f071a0a3c5608720804b007c3f28025100a13ac5328227067e1d02012c01f0fca01743bd862d0ebd007e1aa835306a201cc038806f01761eb400f877b004a00040a68721015213f4194840107ee0e0408386270056012424286f1100a0f6c1084107803e1dec05d87ad00021c841aa806f00e601c41a88353029a02a420084fd06520e044068107155e13cc1f585770221041e05d87ad003e1dec012874100021c841aa806f00e601c41a88353029a02a44068603080213f4194838107260e343af8453150a20140af8326803f02ec3d68393071a07ec00f84d709f213cc0838804803f007c05d87ad06aa0d4c1a8807300e201bc0238001005620140a68721075226542f280a9033e0fdc0bb401f81761eb40008721003e10040a687f4820f1d041138bb10ff9007e05d87ad00021c84406835506a60d44039807100de0eb400f825d04b61aa402c814d01520ca41f885770696110c1898110803f20341d680bb0f5a000439085fd06aa0d4c1a8807300e201bc00f85d50ae2053405483290abe0fdc1f8810705fe110c1a6834b06ee00321d6c0bb0f5a0004390835506a60d44039807100de173c0a680a906520f342bb86cd022220141f587fd07260e3422982910e8102ee1c880bb08160eb4301862117ae14de20f8110875b102c2ff861f0a3e14dc4028ab7075a1dec276828d0e810eb61d6840b957a12b211cc083047214c42d343ad804a1d04020840b0ebe222c3fe8193135a0eb439041538556054a325c5e3168d106626c841887ef10041fb444b8a0226620afc65702bd101622584048847112c21145e18896197a234c44b0cc10076234801c88cf119c00e446388c60072235c46b003905b60b6801c82e305c400e416782ce00720b4c169003910e621c801c883f107c00e416f82de00721ffc3ff00390ff61fe801c8807100c00e43bf877e007222fc45f00390eee1dd801c87730ee400e445b88b6007222bc457003910fe21f801c88bb117400e44418882007221dc43b003910f621e801c88b3116400e43b5876a0072210c421003915be327801c8ac3196c00e446188c200722a6c655003914d6325801c89b7194c00e44ad8cb2007224cc38315f9057e324865502bd114e1138bb088170e441c985f10bfa18bc40643eb8a9a15ea19fc6dd0ebd044600b8015001a1aa2012c025000e01743f284f907220e3c0208111146e1e542f885b509ea07041f287f504be0ca41fe81bb0afe23e4027844d0d521aac20542b389c216320fdc4f50f2906ee27e8329097d04461c8838f022206ec0dfc1d50fe906ee02e87e50f5a0004390880d0c9617f421e88c907d61caa088c05d0fca203432580070722010414981f7050e1bb202ec11109d601743a08007156e147c3af838f071a0cdc180830509321ff2088cabd003a01743a08331000e201427d8111101a12c4327884b05661c3c3d681bb065615bc26185c9037e178404141bb837607ea159c64f09620a845ef8642822301743a08805157a01040178a4b02221eb43ca828b03f50446020800700ba1d0455e801d005e13ec1c7838d0566091c08842b38ffa066627289d481770e34227405d89e201041c6838f00ba1c8419b830105660c143fe80bb1576007205dc00707260e3405d85e5100a066402487ad0b1a196428e4199800e13f44068603087a2324613821b067e03bc3ca40bb800e0104017880d0a6a18243d686bf0e4e201202ec4f11581001e0038025957a0072008c4530e41001e02e880d000e11bc3fe84770b7612b43d680110ebe009415488090c12) (q (ReplayFast.packedGroup 6 0x28aa115c0850456058c1d5872b076d07960b181e488372bbc3b043ed800200aa1c9c393061d09262fa85f7022102762dc83cb013a084a09ec3b908060072012c7550eb20094143828105121ccc3a98713019228ac124851f172a295c088894107be06244358301027a132c24f413d8eb20094143873305021d4c1448713027a1db41248b950a3e125402080c90a4617d4287850d0ed615843288a0107be1dbc18087050c62127c0768acd0291092601282810ea60a2438980c9027a2de43b6413d804a0a0412482870e660a2424a825f0ea6010438980c905ae193432b86030ede1dac48184ed027a29f43b3862307da106c2b9855d128e1a2209ec0250502092409e4495804a0a043a9824905121c4c0648aab12c21db2224c4f114e10dbe30186e686bb180c256862086a7158419f42b786e20dbc19e41ed855a02de50582ad167e23dc5998110804b00942c287670eae0d743ac80b702570aa424940b78ed61db40f686030117057c30f402586ba11241ae80250eae29fc276808b03ba06445bd81db040a05d45bd885902561d640078697056d022e3ab835d004a1d641a9835d004a1d5c53f87590b0a1f3442c808b16f604ac276809b092a081410481d70b1e16440c58371066a0c3c35886b50cc619ec05b80508b0b0d7401287570b03064c3634567836a27a40e04025804a0a2c399444984d2264c3ab41bb8386120426b81ba8563159c0dc82b11722112431a41bd89f206f21aec753050a0092124c75305ae262c3b680cf0b0224c412f8603057215643b18991138617bc211871306ba0924381458193161db4210841f13da033c143894107be06242e2886a87db14ec5044161874a2c0c0b0844e87370f1c215858080df095c1cd806f07da0f4a2b8c00f0f150e562ed84d5072914de3c385010f050e562ae839513b914be2138b4e82cf05b40b380828a2314445b4451782da0eec00e45118a5e257a0dec481037a06ea1d6c3b90b3d0c961d6832515d61adc2fc81be875b18ac2df83ad0a220c94345811089572aac603899107b5128e3c38a89095512264418719051a1c42049c09308a10ed61d48496875b16cc2518aea8127024c227431b82be2a4a0e3c1c70da90ba61da831a8367097460e4069819a2b2a014c02905021e2a014c2b9136e004c004802904d20ba441c889b05aa240c466873d022a020c5d1823300d2154c14381b303f10ba614485168483090403381f88307064c4a040298b0a180c16b8029110a14da014c5850c0600a45eb84230826240c3d24029875a20b42d685850aee1e2c06782d70fc2292432b861b05da0ba42708bc303f207cc2b8897307be0e140f380290912064c0c7881b060a0c2c211857d07b22dfc3a8834513220a1c1948182875b16b42c285770f16180c16b854f1116221417682e903f20eb41c28301134a108a2c2c839131616122d6c1890ae216163c5857785021e922b8c9ad0e620a243d245378842107c5d48ba28a63057c2f0439192be0ab43f085270a4a14b41c88b688a5f14b42928527055a0e4659f86970721145e4e78730866f019431140ad864211bc182826307d21a8c25284d111c20cdc099820711ce161405644ef89ca0c1457044958052009c13944938d2e2cfc30a89710c2e235c2fa8371072209b2246c15f10750dde24a83770b3d038621d80e088db108430e446b835615e2223c23f0d890d661d4857906b2127220ec3fd08c5105638685a482e305a40b8808288170efc00e433f8a0a0cfa11bc2370b4d026627a8098869b107c2108018805f100c077856d06520fcc0e2802e833f067c17d402d8772135c1fe832904720174235834d12ea00b211cc56102e205a411c43b1906e00043018a4911321dba1d6c0cf07bd0e6e12b84f50ba9038628380e087271acc08840078a7e269a001c00700050e4600386ca82b3001c0ac438f800e111a1c6c00714690e2e0038a1682a7001c0a94213800e084a1c0c0071099061e003818686ff001c4ad4355800e2c421a9c00712210d460038a22856b001c15a434b800e23ea1a2c0070d910c9e0038af4845b001c1164319800e2c4a159c00716750a86003868c84b7001c43e4219800e14ba0fdc007092507de0038664838f001c33741bf800e1a1a0ccc0070b99053600386848297001c3414111800e1b0a076c0070cd902ee003871c8153001c3ed409b800e23f204cc1c10ddd01ce256838080e312b4312401993de005400b800d003101be20a838a808f106c20e85d4804b1c4c0008756803f10dc008c0070da61b44345868706460572003c7950022001c0234011804a1ff41d680250ffa0e3c1c6801103321f92008c071003e004403780bb0fc901be01281fb0ff90046039801f004a1ff400885ad0bb201bc40687e509621394182814b091901ce01287fd071e0e3426584d713aa1f9200fc38f071a0c0455e801f0996135c569401f804a00440398319005a026c00f85a70132100c39080010f5a090c3af409987220e3c1a68329037d007e00f88090962145404c409b8022007c404859f0d9e145c04cc80d022217cc48f8439079a13f419483fd07e101ce01287fd0022007c404837d06fe167c2d484b10a6220342f9891f03f61f941fe846b0136118a038cabd077101be26b801106aa0d4c1a8807300e201bc2ec85dd101a02a43ca84b10652) (ReplayFast.packedGroup 6 0x1ee414387a087df0ffc23343c9895a0b4a0d0c1a100490f063c38b650f710ede5b2878683cf079c01241a3834600921d9c5ef00150ebe3c6828b0e7104762148a3f1456047422841f783ee14ca1bbc5f915850dd6601802485ff216c01242d391220092040c8190f62020430184ad0c3d09f6386802484eb0ee427f85a884af15340d742398c060f6c311422b925e00920f5cbeb04e9077e32b81af95260092096c1eb0049016e0058716806b13d4005c1af0e320a1c009805b0e5a06bc38c800b0e361c442328035031208ac14087150322062c012854f11a61cc405f8b670cce1adc09683a90af2127438f830113f60e9460d412d8aba09ec4918591089e1154114812d01d900d60d7803480b706bc38c81df00b608ac01ac7190d4200d2115c9af0069077e0d786690e31016e02d81af835e070e5b28714835f004c0ad82830e2206bc396822708ca095c33987310bfa1c6c1658025136e2334420822b076e0e9438f8877084e27842aa84c90b1e1bcc3948521136a04d424a81b3840a026a0d7c6730e621924012854910f1004e0098535095a1cc4091c6730e3103c654385671441004e00986250026232c31040138842004c483809881af14fc01240a78772135c11c409997520092009c41f0025021e19084d880df152c01240458a860dda009c4210b15002e2ec85db0bba1cc4392800b0e5a004c397804500de1c7a022c4b10c920f042fe84d70bda01142a3858a80df176439886490bb60cc427487430e51004e020871500260a0438c4063931a0092009c60f0dbe134a005c5dd0e4a1764398800b0e3e004c2138b6f0879004e2ec87310596176439889e100821c54141871100161c7c2aa8013185e1c64020803585021c52009c5d90e6216ac2eb81230a6a136c39788610e31002e2ee87250bb21cc42ed85d70652004c0058099038a00d42e485cf089a11e42388063088a110c041800d00ae0c4c05340638d0209f432340358bb600d42ec87310026002c04c81b500821c54141871104ae021c2d785ab01e21ca45c2872f00c61c6411381d703121c8a01ac0d70bb6004c0058099038a00242eb80410e2a176439885dd0e4a109c21e8445010601bc01a40f1835e13cc485403580821c54141801300160024078803502ee0a0453740f18026015c2ed85dd0e4a0ca41a3839d089d035e2ed8013001602642ec87310bba1c942fe872f01ae186427987290b562e1206bc6050c0e003418985cb038a0ca425a86390d020dd402b80a787660d22009c5db0bba1c9419485d90e62010438a85d700261ca42b683a909e6070c30c86fd169e18e40d940138bba1c9406b83fd0bb6176439883290b56004c2e4848105fe02645a78479084e2e14397868f10ee1c62009c5dd0e4a175c02087150bb21cc42d580130dfa029c5c2872e814f17f40d9401380821c5400980a681af176c02087150bba1c942bf80a7804a035c37e4099814e026437e40a78bb21cc42ee81df0e49026602087150bb21cc414087190bba1c942ed85d70652026426285c9014e191c21388770879029e2eb85db0bba1c9419480410e2a176439882810e320ebc1418711055e0b4c078858b04f222fa04cc0990bb6176439885dd0e4a0ca41d7847f0a320b2c05340f180ae176c2ee872506520ecc1898347181a0ff2053c0410e2a0a0438c82570bae09fc1ba8057125a162c1d98313068e0fbc2ea8a190bfa1cba04cc5d70bb6010438a85d90e62177439282830e220a0438c82270652095c04384bf0986173c2aa851901321bf42c480f104fe0dd402b85db065216441ce80a7069103c631d82790d0102660788b4f0c760f22043c5dd0e4a176c043872d09c2119427589690e51021e2ee87250bb21cc42ed84b1010e0ca438f84e509e21ca404c8710810f176439885db0b82021c39484e70e2118d6185896f0cfd154e2a9802486370c6c01245b5948e00922c9c6dd004908062c982010b1915162a2802487272cfc30a861712e2279c2fa8371004e0e4a26cc5db126d0f961dc83e4882b152401243ab882a00921d0c28b0ee109ee26c855d074a0eac1d0816308ea214c31a862f037216cc2da85f906aa12940df827b15ed11d626c855d074a0eac1d0842b085e0a8423a8a0315e21062335c2430b51199620f8c38835706ac01246638de600921fcc0010f75067e1fc85e482bf0ea427e856d097e1fc430185410bca00dc274815f0ef206cc0cf4661875216da235c46b004906760ce802485f7005c006801505f5197e00087288cbb1de42dbc85700490bfe24082fe8967000439241a5834a00921bcc37d06f212cc1a3427b885a09ea1f2c16700390c962158aeb02c618d42db85b5064a0f920e3ca2b038e294232dc9b7004911de07288ed0d2a11dc0db86bb1545196623b81b716d919560c4858793560092274c6030b0d05ae0b58024813b13a41828bd5013a0f5a329c0010e29090e1218024862f174c2e583cd079e0a744e3876903d60c5c006464f902e249c3f3405d8772135c02e462b88de0c141858344847708ec012461d85161c520b1c429161905360a781630299186e1048acc808b141c02242e987720ba21b2c365004917362a780248b8b0c9c2cf45ad94560e022cfc0c91795161630086208ae7109c518450d82aa249a04ac095071512560eb841b031219dc13a81bf016a))) (q (ReplayFast.packedGroup 6 0xa20cfc56f005105f621e8028800725c45998a0b0006009c52f41778b060f6c1b0415f83d20a8a016c561005900de1fe84390039006601b802909da137400c84cb02be1ee40bb877302fa27943dd853110a105f63dc82570b1105de33087b882bf00dc27684f102be05dc0be87790f0e15842a2824304e905f6276803702ee05f44c583c9106905f626584f1006e05dc12b817d13161fc20bec56107721514335417782be00dc276817702fa1e24334878682fb05dc01b84ed09ba13c4265817d0996033c1ef8941060219520bec7ef106a073c2e6860b076a0c040c4892507ae26b440b83c50e5a19d4378417782be00dc26e84f10052132c0bb87790be60ea43b884f502fa0e6c31b417d89ea0ea42ec804f097615540cf877f02fa2e4c2138b4f035a1baa0cfc5f3073505f627a83a90976155402785f30bb2184428f849f17260c5429782f882ef2794014415f89ba05dc01bc4e700321ed401b879d039e0a0410540378052139c01b89e5105500de273879d09da139c41480190f6a195c12f82b90955006601482d709ce19fc0af8037005205f427684e709ba13c416b84cb04220e1c00c82390fe1006600782d7042214fc27a825f033e17c416b81a70b6a0fac373840f0031067e0008673001e0ea427a82d70736067c108c44d0781067e12b8285034d05f6014860f02fa16c20afc0370052057c0cf817d001e0aa43b8419f89da1e8426e819f0f4505de27681768377095c3f8417d89da13740bbc53f0899057e1f68028806f09dc014803702be2fe440c415f89ce00dc40984ed102e0b5c26582570966214429882850efd00de26e84f509ce13c416b84cb0422183c1268603037627240af85e50a8205f401b81770efa0f3a0ddc4dd09ea13b4000800b037611341db424d8cfe00a2108c02909ce0b5c33f802909ba0ea427884cb001e000412686df03761fc4154865c837713d419481bb07ee19d417e83cd097a084213bc02909ce137427881cf0f261e643ce86f1124108e62f2827706b60df411c469b838a1302347c1e702e202320b5c31502d51a362d587ba8d171e64343ca1f0e2d0fbe21c83ee883b10e420e459f8cfe0fb43b9859f0f551a1650f80128d0703141ef467f87da1ed233dc77112e61e62337c41f0cdd19de50f86388cdf18e44b989f68cdb107c21089ee8ccb162c3d5465f89661ec231cc41f08421ba215dc2bb05fd18b632b87a08b131dcc2bbc98b0f7512364d887ba87631e3402487a08723000439c438d871a1ce41408736871b000438840e181c200a21bfc6b90f3109ce3848421083e2a34164861e824b02642a386650c4102de18a86b880c3100427e8060805315dc3c580290ea21e9414388bc80531e942bb878b005220dc1d88731016e20b40c982890d8e1ef205bc7a5016e20e401488370aee12343c540298f4a02dc41c85770f161f842768125054e1ef414482b90052226c12f873109a61b5c061801b04e620b416985b5095a26442118b0b0b120fac3f942738aee1e2c06184ed0fc2064c13885bb0f82123c097838c837b033c139412f819e28aa092c57712aa1e2a05bc5770f161f8415680b7024a1ef441b83b105121cc2092c8370aee1e2c1568391105a0104092821f05be2da430a81890b6606f426e861a824b15dc3c582ad044a1f8447b8617167e0d2c07682e1025e04941bf451d8a3a2b8a2bbc62d0aed151e21085468c5b000439882850f4917ae15584648a530b5c14988830e690c96598832489f315840b882fe837b15142f5406189f201840de83f70eb91196273800108c9015608b873d0462015404143cf879e1b9a290c55300e50cde32386410df6132419b8534863308fc19f41d38316094413640cb899e176c2ae8b8704f6058c0dc8bb111aa08a40e985210a520c64065825a8c57086c0b3437f8c2a235c30b85f506fe09b2312c2b905fd17b64b7861087630ec43c580010aef15dc3de4437826610da1d8c58301920ec44b088388baf079c0f945c180de28ca2d5c0010e5d137e26f8b048b17000438f401788521d32006c0170019111627384448b13176c2bfcb4d126224a40aa80fd0182159e094847687970f2c05e83d88aa306ac2e6849c8a9f1e342a6c0010e2d152e186862a801b005400686fe862f197c3da40998bfe0262012c317004915265ce8024800f001c012454797360092223c447004900a601480248483090401240d581aa00922a1c6e5004908c6118802480ab01540124387870e009201ec03d004914fe31680248a7b1b6c012408d811a00921b9c373004904e609c8024823f047c012408981120092241c4830049029605280248897112c01240b98172009216ac2d5004914e65e1802482130424012453390ca0092274c8b100490cce199802489a7271c01244c595ca0092119c2330049130e4de8024897f233401244b591120092033c067004907c60f88024846b08d401244958a7a00920f7c1ef004907a60f4802483eb07d4012406b80d60092240c551004907ce0f9802483f307e401244718a7200920d6c1ad004908fe11f802488cb088c31a8bfd0c2e25c459e8b3f00060e2c245830d037e19e422a814d00a2087c0ee444d889a211c396444f8c060a72226c0010f720a043d04445860a084a05dc0bb12bd10a6222872d0db22d94214419b83360092222c0010853) (q (ReplayFast.packedGroup 6 0x69c4b986170f1104fe05d80150822067c20682c3070e08dc17382a301520a52093c51f04ae206409387b113160b9c3bf412784ae224c40c40f582e209ec1bc401584ae0e0c212400d802a0bec0be819907e20fec1ff82c3027e003411c80f48177151428f8257078202ec093839713161e0a093c38301760e243f5819f0726204c0938263084e0e1c3ce4127833e0e0c0708471187102ee0cf83830176132c09384e51822087c1b081410e7d02ee23883c9033e0e0c1e680bb07261f9c49880b50a3e1abc070897311de30143bc40bb87921efc12b851f07820e0c28a8397043e1abc3bc88ef080e065c05d43cd8386068c35743c9860a147c57043c18fe213bc415439382fa0664166433782fe0cda1bcc56108b60e4c0b842e785ce09341dc85610a3e0de401b89b106650ede12185a6872f0edc1cb85990b2a147c4d8823102e226c412682ee876f0e5c14082570f450ed62a283ec872f0ed4142838304ae109420684110826165c2ca851f0a8a0e5c5be862b00390ed628f82570d1a0eb45f48718875b147c44943a182460004246439784ae100c1cb821f0f2613443ce439787da1232151c2a304f6020a11bc50507721584440414189f6071c16682c508ae050411b4387833e0e1a1c9c2310585003600689ee8713070c0d18c38870f05fc166438582fe08e4165434f8772135c1a74379851e095c28f89b106ce0314397436793620d8e498881886c3071c2e481c303460bec25d435f849a0b120b2c2ef02ca0a520d8c4d703610d6e3dc82570f750d4e3dd888504e50d2607c846108b21a1406287b107b213f41948b5a868b135c1d640b9825a0d9c05c861305390cde10682c4830b08340c2820b041a00a2189c55505850c26089815e85f3082c16540bb855a2ddc5b48bf10d2e063c05d42e388e20eaa170c2310589021e2aa8087043d0b7e31385e085bb189c25742d18c4e0e5a167c6270af900a63238028859b18f401442cb8c8200a2162c63f00510b0e32180288583110401442bf89b600a2158c2cd00510aa6167802885470b14014427b858600a213bc2d10051099e221802884cb1464014424d857e00a211cc2c1005108c62ba8028843f12c4014420f8c7600a2106c2cb005107d6328802883d7192401441e18c9a00a20e3c5070051070e30380288347181401441998bce00a20bfc5e9005105de2fe802882c3293c0e3415f8b720d120a7c4ed0835052e2ef827a8273177c23a40ad8bc602b2090c5e309bd045e2758944822b100c1f241138bbe1962017c4f3005d03ce1538b7a81d309942a140b184ae1132057c24706a502a62018516812f08fc09c407b8bfe01ea00cc41f0031021627e83f680f714ec1af407984ae01de226878680db188430f8bd701ae19ba035c9f703d618e2032c43b005101662f780f3087e0fd2015c0010385008e29a8028803312b42c2400f96ca0004007802b00521e0c43b815b0796000c3c486030eea0b5c00c80850906084427088410046147c2a980d713ee101c019873517b226d40348a7b0b1e04d453940338002057a011c0010e2a006400187890c06003c015802909060bdc01183a117b1008e0ad8877084e0b8c15784d300461bac133829f015e02c43b889e113e2266c03d8478804701dc00488ff00460a7a018c0770462019c0d181f88033000c3c48001001e00ac01486030906000c3c486030002003c01580290e56134c00c808302b611541ce8877084e1c5416b8211100e1de4011844f053e04b408a81170dd627dc02c806b0aa60c4c1c480310bd21dc2018c647066e0de420083d30baa12e423f83488033000c3c48603097e1dc2007c877084e000c3c4860305ae003c0f385cd0b6a0b4c03c8019046a083c10685e10c8e171c227401983ea130c0f9803100d9003e001878910ee109c0ad860305ae17342da82d3001e06b403284230826103c00c81f9043a0b8c157829f0ba205ac24b87790b3a201c1084019835a109c0198067175e127424f80830ba20ea414f82af0e5604fc42a8029068610ac353400f890a21dc213815b00061e2430180010e2a17342da82d300320194211836313221d6c15781e905c61bac10e800f03f20a2c2c9806d039a025c25a81e10ef2201c29b40658c0616d42e6815b05ae0df41c28499093a277c0fc83a9043a167417185e1055e0cda00cc0030f12180c2da806505a6121443b815b05ae06240ce81a50dd61cd4133800f13ee0dac1be80190c4e05dc1088bd903ca26d427681d7040a04d404d40198e6a21dc0ad80030f12000438a877505ae00a42b885e1003217645b8842b0bca1a9c0e482b101d202a415786290ee102a61848b4504b60d541f1400f84ce1cd40ad845510ee0f2c0008715080e264420983d1055e2d1417182e1043e2f643248029061210ac0cc814b0d4e1a6433e80e9022602cc05a83df0242298c0bf400385562ae430a8b3f0c2e25c446b85f506e202a40df800304da122c1c98ab9092613ac49383a505ba155c0a640038ee2000438a800f005202a415786150bea17c44f38617167e2ae42f4828b0e6a08e40a7852702c2000a0a7cab9167e18542fa861712e20dc40a7423992e20dc455c8227029f119410c40a98c2a2cfc30b89710bea0bc41b882e105be06fc0a78001029a02a410f84930e6a057e30e8770808f011c0af420b8c12) (ReplayFast.packedGroup 6 0x6640be82cb055e02a401183ff02fa05dc1c981990596086c0b3801d073a155412b842909c2163428f807f00460ffc0be817707260664165821b02ce007418b8421083e25ec12b83c3052203a401886ea81531e3c0c3407d807602f4035800100260a44035802306f101ae05e8001007601ac173854d01e201ac05e807d007101ae01c803b017a0a2c03587a280ff02a407a406b80d601fc0cf82cd085101fe1ff817d059a10a407a816d081501ae000807f033e10a4035828b059a1e8a03fc00100fe0b9c259854d015a03c614180010e3604ac38a40ad8bba05fc270820b041a097c15882cb0aaa109c078407f85161e8c14882ab17fa2dac214807f099e0d9c3bc89730fcd01fe5b58429047e2ff403f86170ef2147c19f407f88520a9c30b851f063201fc3cc80ad0f2503d60be819904160e4c15482ca817b02f41a940cd80ca0b2a05ec03b007203340cf8429017a00ec4c58886819b262c3b9803b007203343dc80d70f560ee418c829101ea11c4037871913de0314032893108c60ff43d840d7839e0c141d786830e3103364c58773007600e414880bd8e3202c6062856a80ff087c29e403b80760bec01d80b10e9e05dc011861f0a8e01fc31040b180761ce401c80b1033e0b3400b40b1855600e439b82cd002e1a7c4b98bfd0e8a1cfc0be811480ff107c028c0d7146500ee0e88039000200ec173807d0e5a067c02881d1000200ec01c807d0e5a0b9c1558bfd0b160ee40cf819902fa0ff400e81430ad20abc16585f110c1014615584e717fa000438d84b31262249430a8617017a0334185848b0bee17d412483810cf20894028868b03b20ac40db821e80fb0004035c2cd05cd00ee0ea81d10076008c0cf8039089a0b34266403b83aa074403e803b0162133201dc03900760ffc105806105c100ee03f822704d200ec0bb85470c3e188406b841f0c72302c12c82af00d607bc14e403b8806160c40c8c0b04b2082c03082af03d6059c5be842705820194543811b00760374069810e80ff00e413e87f102ee187c310841f00fd09f64ff851d103101f60ea803903a20aac27382cd04220cdc20183b900fa0d9c2ed846f0c2e147c13e83ab0aaa08c40b384a50076020c18f8347063a1f1a1b3c21f10d20d1219bc2ab17fa0a143c942cd85562daa0eac03903a2075401183670046069c0cf8b6b0421075601c81d103aa06640be83ff059a16043c4817700f20e4c165821b05c3059c17042cd82fa00e415582cd17fa1de430b8b6b0a3e0cdc10841d583a200e40ea85810f120de60bb806c86cf16043c441d583aa0aac20182cd17fa1de20eac2ab059a2ff43bf89250c2e1de45b583010a3e084419b83b900fa109c1d581d504620c7c09d4115822a09de1188276866f0ee403e811504620eaa0e8c35300720cdc38c80c50ad61ee40cf89310f6205f40cc87a7013a1eac1fe856b0f7224c43d887a7013a1eac1dc801d028603f41ec80dd11b101f603e81d0866f00e4195832f850a1e32195c6a50ee50c5e011817702fa0e4c233862b05950bee1c8871085cf004c39742cd83260b3213bc27705850b860be801d07260e742aa8452859b0a9c4b642b184160cda154c21b0552020a0d8c20b05620b82081c1f509ae06c41bd8102846f147c0574235846a09f40e8c2c1022900e60e887830072262c41541f182fa26e2092c2ef02330b04119403980721ed40e8800f00721ed41f681770046049201cc119007212b4166815503a21e0c0f0874901d70304020c703018601045088941128e1c14075403980720466143879c80731d2460380d70aa630e430082cd0f3a08dc0e88783019203e44818559097e1ea408c81ef03e207a404180d912520f7c37087eb0602015c01c42cd8e520a243ce42c5883e05bc1f742a5825228f213dc24d059509760328384846f006404c85211871085623b868083a307443da82810f3907ae10582c3053a0b2c03a81c680c3096403041d185ae0c5c142879c80c3082c1588060835f07ac0d74103838e087c15183610205068e2e88a0f04ba27d20a0c17d059504fe19184d8822f013408b413d89760e4c1954103843e07d416240e18ab61b0205bc7f1016e201c3dd40b78fe21434149872e80c3079c14e4037816e018200ac9730f11003600a800d0a3e095c1da80370ac2123201bc00d0a3e26c401b800d076a103412b87bb01c205bc09e40f597de0032070c00d0a3e26c428f825701c100de006851f04ae00dc4d880e18a8a0f0201bc00d0a3e095c1d0803713621cba01bc3b9001a147c06280e1046e0edc4d882570e9e0ee419884cb09ae13fc415836711de00dc5ea818d0286040c1ec81d115f10386006851f136203141dc840f08261044206825701c2086c10a88e907fa00dc0a180fd01ba0a942e383f481c3003428f89b104ae03141dc8171006e0d8a05dc0010ce5003612b819f0176003411880e1081a045407a83ad0b5503d60cf800d046202ec070840d022a095c1cb83b90b1203d401b812710321e244c2872e824f262c08fc77f0217287c38a40e1801a0e5c28a838304ae2a444c589f6801b067c1c180e10726172c0e181a30019038605d819f002a103420880e105860b341c3832f0b8e049c09f8141124a24c418080b5023e0ee4201801d02160d1a0a0c0bb002a067c20682c3024e04fc28f82570b12)))) (q (q (ReplayFast.packedGroup 6 0xf641ef86f7077a1e9c1988309069102c6009812300720fb404e835b018a05442708bd50f761e9c2ec82f70a3e0b2453d8b75080e0c2c05880c50bb2051411780df06ee0e02058c7a716621a242c7822106a9027600983ed0246027439c81a10c1e00e41d0851f0a4e005c44780d703f207cc50f87ab063a079c09687b10772141402e82d10b45027600980c507da1e9c2ec803909ce02c449889b1089a1ec4292852d17aa02745a68a2b07be1eac1a881bf07020c0435b843500b904fe0dd87ee8253078c28940f783ce085c16380f70535040e2aa813e80df04a403780510e2101be037852902060152094c05500de040c1438125851a1dc2035c06b0e29040e4f2801280df015400983ed0e72262c3b9801307da046a02ac01700260fb402a806f002e221c08181df051a1e2202ac01700260fb402a806f8e9e077c39c405580260fb400b806f00a20152081c01300a2048a037c3af050e016e0ef87a280ab0c6c397403d80b617bc38b401d86fe1cda009c0390026007401e805500de040c140878f00d9040e037801d00aa03e407ac28d071901be00e812500a901ae140871680ab00e401e801301ea04a43ba806d007a04a407a80390e6a0154058878680ab00740fa8013025203d401c80550ef22cb4213820b049a0b2c161819900d5015600e81f50476004c07a8155025214140818455073a082c12684d3088e169c596806f08e208c4213828713ee0b2c0e680550eed04a607a89cf007903d601c803d029a04a401c803d01ea0072094c03d003a00e4094814d8e2a1c6c2884129852614a439d8510807b007401e812902830a043d1412b851e1cba094c01d002607840bb862117ae04a40aa8423018a287c2038b2d01fa10dc09986d30d262d340724129803a049614080cd851e1c5a01ec039007a1e24352801d011b1d3c01fc2870f4500f60928013003a05dc0f0803f007200f43528770807b004c00e817703c200f401fc0ad007e0e1201ec013003a05dc0f08039007a071c126808d0596050c451403d8ee2133c1e58ab902ee078406789731282247406683df07b2063c333854b0d6e005c191803d09b215541af4125803a0a243b880390d4a007408cc29305121cda081c21f0486040a080c0c5079616b2043c0c502aa287c59680fd0f62109c06e83a70d010076080801d0026021c00782830a9d040601c8013003a040408c877302370a0c3c641198f4e043e06489730e060f7c4d68b4d02520c340c788ec820300740e783af0e3103361868197113d02f6094842d11c5021e148800e80a3055420b401d803a0e4400e873900261c4400782850e6d007e2a98050803b021c00e801f000206bc3dc401f810e00043d38087002600e42738155108203144948a1f142228ac07e87ab0f622cb41e285af01ba04a4213801f0d0102b60bf800a810f021c00e8013007206bc2738211044e056c43b83cb100e26d40f28069157204d40d981d7029e06345134087810e0cbc38c4087865600e200ec01d0722021c1fc801c812b01340808448810f00740008039003a004c3d3806d82aa115411180c5125202c431a8a2b02a20e2a031c7a70a221dca00ec01d010e004c0318711050a003a031c01d010e004c01c800f00c60a14346406380c601b2043c719050a162200ec01d0f1a00e400984690b06021c39d874f0c6a088c0ad82ab08aa2cfc1728bfd0129021e01c80130f46160c3c785ea80ff003c2c4401d8072004c3c6801d0e6e1e8c036c6351572088c0ad82ab08aa2ff459f8b3d07150076009801d0e6e1e342c18c0d055e096447a81ea80c7089c27184a10a4e18d455c82230c2215940f2858f049206fc33c814f040e096c0a68451026a26d200ec013003a003c3b9401d8026003c2bb401380c6007415f8177015a019403680130c42026433b406d815a0074147816f00c605dc00e82bf05de08cc16082cb033201b2032c1990281018e031801d050e0192035c0870efd01960568063003a0a34149820b057e1a3c046829d02d2171c06682bf04161a3c5f24063803a0afc0318167003a0afc0318239058208cc08c40638f4602f400e82bf021e01fc00b824300c602b4161823100d5018e00e807f002e090c15f806305de019416082bf02e2117c11883ab05c61702031c06505820afc151820f077e018c1718a3280ff007415f8039024a02b40b3852709c203e403f811a824b05f41ab410f803a0afc087812b024a059e1058384824b007415f810f02560a040bf812502e2059c0d8878682cf00e40d480bc824b0afc11c81248257007415f80ad02560b0c0b3817105de090c3d0416784621e82095c2bf0582019411982ef02e2117c3d0823107560b8c0378a1282370afc17781710416018434782988233082c25f806a80ff0afc03f410f807202c405ec01d021e02f4173811585121e8a087c73705121c4205ec01d0072043c38b823905021c5437180bd0072007415f82810e2a08e437182ff0e59043e00e8039051e03d65f880f185121dc205ec2bf02de05c438a872d046225cc161817d0e4902b6126801c81530934177823305820be203fc21d0466163c160831280fb082c2cd406b82e20bba01dc2bf049a0964030817109f20bbc08c81ea8063082c13d401d807601ac05e800100260a2c01d806b04ae10a405e80390002004c011817700fa) (q (ReplayFast.packedGroup 6 0x13dc002412987520012092c60b000904662bc8004822313cc002410f8ada0012081c149000904064e9800481bf15ec00240db86e6001204bc09700090296052800481af112c00240cb909e001205fcb5f000902e62998004816313a400240af953e0012053caad0009028e2628004813b007410c40998b0e0012047c9df0009023624a8004810f126c002407389fe0012038c315000901be00e830e80db1204002406b892e0012034c49d0009018e24f800480bb11ec00240598b6e001202ac5450009010e2808004807b0c4400240398a06001201ac2bf03860972016c53f0009007e1ba8004803b12140024019851a1cda009c2870e7d001e1438744800b0014009803907da001c2ec801900aa139c00e87a7079601a400f8773006a0a14091892902aa031450880fb0f56114407e83c5005a1ec201ac01307da1e3400ecab9000a001c00c8055003e01dc0ef8039002617640028007003201542738069079600744948155018a284407d87f108a203f41e28819005b109c21780dd0429007600280070032015400f812b0f11006600c80f9003a00b401a873b121e0a0c3ba40358032004c2ec8039000a13841f6811d02aa031450883df14ee251c42085bd061a1c145988631056a08140ff8203144a163c080848b02f500b60098583076200b400c82f5142100b600e802d024a1cda016c0190072043c002401d8032004c01c80050b06001c1f6801d0f4e1eec16f80cb0a3a021c3d5401d805a007400f82810ee9007600e802d011e2dcc527402d802600e400284e100322f5408e83cb02aa031450f8b2d008603f4217869101c9007600f87708033007401680350032028c3884035805a004c0028ab9000e00643978035007a014e0a58b010e490066016801d00260fb400c82890059010e16c81fa805b010c01687168087004c2c183b0805b0a3c3b8801d80260fb400f801d005a0ebc091402d85120a1c388401d8072138400f80050026176406789470e0a0f7c18083d90b722ef44b9891d025e29dc55c83cb16620564318861b0e2e00743c9401f8d4a00e200cc2850ee5003615c86f8800f003400983ed000a00e400380190f4e01b40914019800e00340028039157201b400985f30c2a0ab4035400780260fb401c8007065e018a006c0130be6001401c8b8500dd001e14480130be61854156828f0ee10016002805d001a0a0438b80070072007c2738013003201a44d8852d0a4a17cc2ec80c5143e2d3455c8a2b12320d4405f85090496051452040198086001e002800d05021e8c25680190132001c0398a12803f003400983ed0912014c198801f0026001401c80c51362147c29385250a5a005c55c8a1f1456090c2b083b9015e1d140df85a5005a1adc081405380ba00340028039051a1c445cc873e803f0014006808d095a006400f809908420a34519401f803201c4146801e801b00e402c84e7001a004c02e80050bb2010c029809d13620cc4292852d131601a43ba87150f0e0f2c06280a708de02fa02cc00500ba003402180170026014c4f289b1046e1cd2029c0130072279438a8b990ef1003602e803905ce0314006805303060212029c03900ba0b9c009800d018a0f7c18283d9078a251c498800501621e243bc877f095a0ff43b885ef00b22f74119855f01ba09e44c480fc801b017417380c5000a02e4029801704ae15841dc874f088e0034199841d06c5014e002805d05ce031401c801309c202345a683d9149e251c51586f70b72036c1438735135a180c02980d70ab204a408840db800a036c3b88737083e10844d6823b1426062429c408d811a001206dc35d000902e602e82e7018a00e405c8919027d02e602e82e7018a001401c80b907be0c143bc873f0fe2250411d841f084206241438539142502e602e82e7018a001401c8a4f01722f2c4a685bd0b8a147c0388788817300141ae87f080bb0014147800502de017404ec013000a176402189b10a3e262c3c3856105fe0aec15782bd077e10242aa83aa810b01e43c4405d800a03c401c805d09ce004c0348005019e064c4b98a0704e20a2433d824f0b76094412987a30f1e1e4c247867104ae12b4301851f0d7a1e8416280730646284c59280850171017608c8005813a004c1f683af013a004c1f687a70072139c0028773019e2fc40c98a0706b61eec3d584030c061e3425f82710b7609441298195091e1244338851f06021af44b987b1064603bc592855f0d5a0ca406d845d087e04ea002c09d002600142c182850761010e009898100710016134801307da11341ad89b1002617cc01c83ed0bb2139c034852d0a4a02743d383cb088a084c3d58301090e122c20183b9000a01741a787b100860f1c0ee81d90b7e07f40bc8bce800b00e427380690796084c1808445002617cc2ec80bf07aa16fc002817903b209142544005800a095205fc93114560e040df823c813b004c1f687a70072048c062809d0ee627941ad87bb0b06138430180b10e72035c2cf89cd16ea065c0c7830b0f1a12fc06f81c10f4e02fc4988a2b07021ec428582cf098d037e01c801307da1e9c091809d0ee627941ad84e101ae03144e6818f16ea152c4c340d7864e16f44c340b1832626b204ec01307da02741ad858301621ce414183b08163004c091803907da02741ad87bb04e613840628bd50162) (ReplayFast.packedGroup 6 0x12fc39e817101060eec02b8067013d00de01f802f805e0a3c01b802f805e01bc00a803a80df01bc017407782e20bac2eb406f802a013c037844c80eb000c2f989dd146226c409a85230a5601aa037c0030be62e3c518813505022afc4d885230e2e01ae0628a1f02c100be00a802f00cb0afc4c58715143e0934032402f8be601ac017801507c2000c2f98b8f1362148c2958a3112ce04d41568715018a0582035c615055a047a017c015005e017e4f28076809f0054017404186e2027200ac015022a005414780378512016200ac015006e0a043454015806e010400a8818808b000c0bf820b021901060938037806e0504001872f0f121e8c2f78287008208e4105810d01ba1c0a01bc037050200dc198871700060f845968427007a0664126820b006201f401481f500e900f600185db02aa17cc382801f01ea02d426e80c101fa1e3c1e58476806f0f8419880371316000c3ba87150e6a176c062815509ba030407e8b4d0acd00de1438058805f01cc08e402d810200e4036803c805717242e8805d00bd000e00180370056000c0bc802d019e04a404386a0805b1dcc007807900470124011402b805a0a24001802d09ea00ac005802f0ee6097c0a683c5130d00be01684f50006002c062802f000600b40ef84f5001605e40cb813b028a01ac0aa840501fa0374228886f084e193c3a583f30ba612dc514402f800600b4097811109ea04a40bc813b02b204940b580930efa0532013c301017d000e0168003050a00b4001802705021a32013c1b1000700b402780c701be067414587890ee61cd400181a7008a08445ec84ed004e1de41728b7b12e2055c0a3809b041208142c883350ec1009e3ba8331005e1dfc30b8925126214ac30a802700de1acc12440df818e06743c48bf90ee5031e02782890059013e027868d13160332027c04f005a13d406387890e5e037c14387f10e9e24a415f82b104ca04f206fc4f502220a1c06f874f027a05543508703142203040c582a481bf13d409482650d35031e027898b005a08e438a80c5018e0afc49880658efe082c03240c7805a031c14381a8818f1c540aa80c512622cb407e877f084e03745958680809f02ec34e80df005a13d40278287018e1f743c482e70fe21d3c06784f1009a097c15c815112262a5c07f80dd042e09fc27c81b5106a11240ed81910316088451e87fb0565031e14385f30bb227943ba87150ef21cd406280c709e201344868913152e287c1e5814311da039409581750d2a0e3c3c3404f81be00b402787890572033c0888129023a196c07481c5059e18641b140e9822213d4094810f098203dc167404f93ca17cc2ec87151362147c50f804e81bf00b403f80df050e06aa06fc02d01d201fc15c81490346196c06f8a90829304442ec84f5025217cc308839b0a3e2794027c11102521dfc31b8619009e15543178427169e1bac038c071031a018a074c02d00fe0a1c07480418f121cbc3a789ad03220102074c5f30c1a0ae430884d30a3e12fc48187a90e7a020c0c68240805b00b407481490047008c0a2414f8c06154c2364149805a03a412b83b1027712b40a240e9836e02f2023c177041609644a985d501aa034c17e804701d1040e0b485f908e5026602a8098808b040c09d8044827b05c4054413b843e067c02a834481a30c1c06888968257040c2b0824300aa0bbc4bb85a0823b15841dc824300aa16a2022c11d0252087c0cf804506c104760e38129043e067c09e40cd8ca61dca049c40f084501ae3018623025204941be80ca805b00b404980378252063c0bd815906fa1c0400f402d80d6024c01b87a30f1a1cdc155815b10b200b4226406b812600dc09581a1052204a4035868c812700dc049408787be06241808068806f00dc0cb811d006e052439b813b0f2624a4066406b810e01ac180851f0bd904ee08881c7025205dc09d80870a3e0c042f681930346061c0e180b508650526146811d806e03860cb80bc807b00f403140bd8f4601664c58770806f00dc0d980bd025201640d240bd806e024e007878c806f06cc01b81790c06187c0bb8149029d00de0d981790bb206cc0ef80e10f1e1dc43d0811d006e1e642158a5513f602f40498324806f00dc0b781890d4105be301861f025201a43eb814f85da053a070c1b302de077c30787170ee21e84064811d01c20466498879881c31cdc0648a0109da1e3c1f081190f260e944678117152e1f8c181820101c205a20dbc1b10f4506ce0d987a2806f00dc08c41b38a3606c60948177014e06be05a801e80b3040c02c41ad8602018a04cc0990fae07e20d5c1a913ca1cbc609874e83531c543bc89290e69046627e812902220ca437a8118834b0b7c0a241a380da023454840a9857e02a20cac2f105e606543df419d970225520cbc1e10289065627883388087010c214400588fa00120c9c1a3000900de01b800482d705ac002407b80f600120c7c551000906360d68004811302240024081834a001200ec01d0101061e115800483070d94002417b8cc600120bcc5cd000905de0d5800482df164c002416d84ea0012084c109000905a600e81f682cf0674002415985aa0012012c0250009053e2a48004829b0dbc0024045808a0012017c02f0009052e00e84a282930d64002414585a6001209dc46b000904be1f580048257))) (q (ReplayFast.packedGroup 6 0x197c2e185c90b9e174402e83010a3e007c030817d030a018c2648343005202ac5794013800e1dcc008800b13160d4a008c0070006003426a85db0e321e9c0058155018a287c4208927145603f400884371659003600387b90e321e9c005800d0e72004c0cf8a1f0cbe06640be820b0596083414b40138006176c06284dd0afd003600387b900261c62005c00702460004003800d02461e9c3dc80150e72002c0bb80c5002e1a3430181790c46051416f83df004e0d3200bc003005e01d2005c00700061ee43c687a70ee607b40058603028a056416f84bf069a0b74096807a802b0054003811a802b001c00681230ee6030c4c5800b028a056416f834d07be0c04044400d800e000c09185df0b0602ec3d3800d06b617cc00a82fb09ba03140a88a2b13620f6452b809d0b72158c08384a7081204d40dc82b4802b001c0918013818a245406b400d800e004c17d8123001a05dc53780b507be0c04051807312521992009c0070246160c0e78050801b001c09180cd13ca0c6c005c3f9000f001c14080170e2e0054005800d0025002e003800b003a1e4a00ac019000d004e01d8006801b001c1478013001a002c3c987170f46180c0bc861f0a1a12b2009c00d00b61e82006c007051e005400680070026113200ac00d00ea1c5a009c055000e05dc03b8012801b005c0068007002a1c5c00ec1af122d005600a8017851e001a00ac0f5000d0036003828f00161c7c07d803d000f001c144800d01c1001e0068007002e0b9c00e8021050e05fc00581970fe200543a740218006001c01a817f057e002c3c48257029e2a04143802b026e032a00ec017001a065c01f8294802f001c0068064802b030c489814301510036003800d002a04ec08a4015801a279407840138006090c2b085db05fe0aec15783bf12721022006c003001a073c003800b002600542c181370006002c17384dd039e176c19682d702761e243f887a3002e00742f780c3121a037415c8025021a0fec2f88572802f000c026855d06da0c8419d804f0096057420c839e802b001c005813f027620d409d878905ce15840e780c31226050c312829480272794085800b001a008400981ed002a004e00b8013000e017c02a856105720bfc03b82ad031206f2010c1950e35005e00681cf0529004e3bf80070f0e1c540058779001a073c14a85ef00260abc02a856105fe097c0a1807703120252009c003048601542b0800b0ef2013426e85f30bb618c431985550ac616941ce833d0606031454b806a801b001c009800d0276262c08a400d8026001c09d800d000e04ec00989e5007d004e009873505260056003813b0f1201d438a4013805a1cd2003c007032e005c1448003006e004c00580210072003400a803103da1cba01bc287002f001c0cb801300161dc400b82930f46000c01081ed0e6d005e3b88013002e010c38b80319616003200bc00b016e273c38b40138026001c0cb401380260a243d0800700261dc40fa829300aa090c3d18007055a235c1368189049a175c0b240138016001c00b817f005a004c006898b002a2c2c3974017801601643f887890e5e24a4016800c802b1fc44e7871e80271e1c38a81f5165a109c018400d8e9e273c3884007801a005c00382d700260a240214013800613542ae83a516de164422a842f0122004c1168a9501d9004e00181fd03fe0e52003c003002a00340298013156a0e9449d83b3000d004e00185df0aba13541b6800b0e3e00dc0094053801a010c49381550e2d010e0058792802f005c0788714802f002c2868778801b005400b82890019005600a8289074603c200ac00300ae177c2ae84d506da010c0b1801500a60e9459789e50b221cbc3a7822904420324026811702262a5c48680ed056e0c1c51e87c102050056005801480af002c0d5802d801600b2029c00b13ca1fc2027c0030c9616e4090402d8852091c0164043801600e63bc850d0e2900b604084290086026200ac9e5016d002e00a813b00160a3c0058289002a065c001805309aa176c16b8771019e29dc4a383d913ba1c142dc861b0569003631681448017005409d8015032e002c1408717002a077c226828d0006176c2ae84d506da00dc39b400b802a065c001800b0bbe005416b800d000e10ac01684d5146216cc2fc85fb07ce060447881310c360ad44f980a0805b005400bc145002e195c39640078e4a005c0278006801b1a1c01c400b87c200e400a85ef0016015c06c800309aa03140aa80fd01ba177c2ae836d0bde005401b806f005a0032037c2870e69019e2f786031881015e1f08039002a17bc005801782aa180c0a28657029603ac00b403980a6000c2ae85df066213543b880cf0072251c1ec8a770e0a16e415087368073033c00a803907be05e404081ac805b00e400a870301ba05e40588159005a01c42e785d1000a108c20980b280a71e840ef8014809f000c2ef818100a600de001802f82aa2cb409c8454802b00540178114802b00540178140802b00bc00a803704161e8c0bf84bf027900de001802f0e5e1e2406185db0fba005419882d7009e20d42ae84d5006e1d3c3d181510572196c02b8a9106d601bc4ee8a310d12019c117843102d20ad4287861a80df030c4a34067800613542ed89dd146208bc515801114a1015e12f82b90f52183411984d3053e) (q (ReplayFast.packedGroup 5 0x640028915031d000600380090092000c12c801f002600a405a8019000a00040cc811880130024001801104b2007c016800d005202d400980170a3e009c036808d12621e644d8826703322122003c003000e002c0ac805502ee096400f802900320014057400b800e01540048003001e05dc12c801f001600ba007c00f0556185c43085f5167e2ae40208970801f001c02a8009000600360bb8259003e00ac005c013033607a401281008013006c001c0030016003c01180088007002c00682a70012005400e8021019e262c363826f0fba1d3c0c885bb0f8203cc42c800306950086006898b00421e8a000c047000100be42e8000800f001c108402d82120002001c61b000500ae0008007126500a606a8000804f001c06d40258396000a00ec5db0005006e14880008033034c0004017820a000200ac4d50005004e14280008023001c3dd400d8006003439a87890eea002c00484d50bb601240d388611416054c3228859028e004a006c0330017001c3b9826b000e0054005800d0ee6002400080070006033c1ff85830f1a03bc2f781590cda01740338183017e0294180813706820da41ee400b8006001c00687390ee61e9c00484d50b06004430180cf0d420f7c1ec8189031606440bc800b0602023c31180b9017e01a403185d1026e0cc40af878d06d608341cc400d800e00040e783ae8017001c0d24009800e0024301800d0421002605e8015001e002c2d8800700020844004819f002e039c1068044802f035c1748096802b001c2c4400d84ae105400b400b800e084402a8019000e000c0058211003a00842ed8011001a00540b985b100360a9c012832d004e262c3ee813f10320f1c190864b07d21a5c068802c804b00040cf8055046a05b200dc0070006004410885b1033e176c042873509ba000c130816703d20ac408081a70aaa06d416d84a6802b001c001800b001a084400e80210022176c012801b002a0cb42d8802700520a9c015898b0fba04fc40c83c70642074c32583e90d2e00b609980e28057000c196802712e61d12014c00700060cb4013817f0422067c2ed87790efe098c19083e9084e037413b81c904be083413f402780020ffc0f840258e0e262c375400d800e0032010c28b00010076003821100aa02f400cc60304ae005e007808b0ee5005602a807300e10046003807e801b1e9c3b987bb1702124a005c0f90003001c00680010022002c34680ad0a9d004600680010c1e1b7c00881af13cd004e00185b30c36026a008c007001a000400780cd13160b9a006c0070022002c1a980070006003438c80c5002605dc00885830016287c05383df16f2) (ReplayFast.packedGroup 0 0x30002096400f8029016a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480165 : (runProg 6 (evenMask 217) (s2480165,get4 s2480165 0) p2480165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h27 h28 h42 h44 h46 h58 h60 h64 h92 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480165 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4122,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1139 7),Z2258,(R u121 Z3137 121)⟩,⟨(R u71 Z332 71),(R u92 Z1421 92),(R u121 Z2529 121),Z3375⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1712,Z2686,Z3920⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),Z2858,Z4027⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4149,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1189,Z2369,(R (R Z3207 u94 94) u122 122)⟩,⟨Z387,(R (R u93 Z1497 93) u94 94),Z2594,Z3524⟩,⟨(R (R (R u14 Z674 14) u46 46) u142 142),Z1773,Z2754,Z3949⟩,⟨Z901,Z2025,Z2907,(R Z4046 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1222,Z2418,Z3260⟩,⟨(R u14 Z451 14),Z1586,Z2642,Z3663⟩,⟨(R u71 Z751 71),Z1847,Z2790,Z3988⟩,⟨Z952,Z2059,(R u121 Z2935 121),Z4080⟩⟩,⟨⟨Z187,(R u121 Z1276 121),Z2473,(R Z3316 u124 124)⟩,⟨Z497,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2658 60),Z3823⟩,⟨Z777,(R u101 Z1896 101),Z2815,(R Z4007 u22 22)⟩,⟨Z1019,Z2170,(R u57 Z3011 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1149 7),(R u37 Z2294 37),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z338 7),(R u92 Z1426 92),Z2551,Z3386⟩,⟨(R u92 Z588 92),Z1728,(R Z2699 u124 124),Z3930⟩,⟨Z864,Z1957,Z2869,Z4032⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4154,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1201,Z2385,Z3225⟩,⟨(R Z410 u137 137),Z1513,(R Z2618 u179 179),Z3559⟩,⟨(R u7 Z710 7),Z1799,Z2765,Z3954⟩,⟨Z907,Z2030,Z2911,Z4066⟩⟩,⟨⟨Z159,Z1227,Z2432,Z3292⟩,⟨(R u42 Z456 42),(R u93 Z1591 93),Z2646,Z3670⟩,⟨(R u14 Z762 14),Z1867,Z2794,Z3993⟩,⟨Z966,(R u57 (R u42 Z2070 42) 57),(R u121 Z2939 121),Z4087⟩⟩,⟨⟨Z289,Z1288,Z2486,Z3321⟩,⟨Z523,(R u92 Z1639 92),Z2663,Z3866⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),Z2829,(R Z4012 u22 22)⟩,⟨(R u93 Z1054 93),(R (R Z2194 u44 44) u171 171),(R u121 Z3038 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1167 71),(R u101 Z2310 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z342 7),(R u92 Z1434 92),(R (R Z2565 u58 58) u178 178),Z3424⟩,⟨Z599,Z1750,(R u37 Z2712 37),Z3940⟩,⟨Z878,(R u37 (R u7 Z1973 7) 37),(R (R Z2884 u64 64) u184 184),(R Z4037 u27 27)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4160,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1209,Z2394,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z431 65),Z1562,Z2624,Z3632⟩,⟨(R u7 Z722 7),Z1818,(R Z2777 u22 22),Z3959⟩,⟨Z913,Z2049,(R u57 Z2922 57),Z4071⟩⟩,⟨⟨(R Z163 u3 3),(R u57 Z1244 57),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3299⟩,⟨(R u42 Z460 42),Z1597,Z2650,Z3752⟩,⟨(R u14 Z769 14),(R u37 Z1873 37),Z2798,Z3998⟩,⟨Z973,(R u121 Z2109 121),(R u121 Z2943 121),Z4091⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2493 57),Z3327⟩,⟨Z535,(R u37 (R u1 Z1666 1) 37),(R u60 Z2667 60),(R Z3902 u22 22)⟩,⟨Z804,(R u37 Z1911 37),Z2837,(R Z4017 u27 27)⟩,⟨Z1112,Z2217,Z3105,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4145,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1174 71),(R u101 Z2317 101),Z3187⟩,⟨(R u71 Z366 71),(R (R u92 Z1446 92) u124 124),Z2590,Z3446⟩,⟨(R u93 Z644 93),(R Z1759 u106 106),(R u101 Z2742 101),Z3945⟩,⟨(R Z887 u22 22),(R u101 (R u71 Z1999 71) 101),Z2889,(R Z4042 u27 27)⟩⟩,⟨⟨⟨Z87,Z4167,Z87,Z87⟩,Z1217,Z2409,Z3251⟩,⟨(R u42 Z444 42),(R u93 Z1580 93),Z2632,Z3645⟩,⟨(R u71 Z742 71),(R (R Z1842 u44 44) u164 164),Z2783,Z3984⟩,⟨Z924,Z2054,(R u57 Z2926 57),Z4075⟩⟩,⟨⟨Z182,(R u121 (R u93 Z1268 93) 121),Z2464,Z3306⟩,⟨(R (R Z489 u78 78) u106 106),Z1608,Z2654,Z3757⟩,⟨(R u14 Z773 14),(R u101 Z1889 101),Z2808,(R Z4003 u22 22)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60),Z4095⟩⟩,⟨⟨(R u71 Z321 71),(R u92 Z1373 92),(R u121 Z2516 121),Z3353⟩,⟨Z546,(R u101 (R u65 Z1692 65) 101),Z2679,Z3913⟩,⟨(R u1 Z825 1),(R u101 Z1933 101),Z2850,Z4022⟩,⟨(R Z1128 u94 94),Z2221,(R u57 Z3116 57),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4123,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1143 7),Z2267,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u92 Z1422 92),Z2537,Z3382⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u42 Z1723 42),Z2689,Z3924⟩,⟨(R u65 Z851 65),(R u101 Z1939 101),Z2859,Z4028⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4151,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1191,(R (R Z2377 u78 78) u106 106),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u1 Z389 1),(R (R u93 Z1498 93) u94 94),Z2606,Z3545⟩,⟨(R (R (R u14 Z675 14) u46 46) u142 142),(R Z1787 u3 3),Z2755,Z3950⟩,⟨Z902,Z2026,Z2908,(R Z4048 u27 27)⟩⟩,⟨⟨Z141,Z1223,Z2420,Z3261⟩,⟨(R u14 Z452 14),Z1588,Z2643,Z3665⟩,⟨Z758,Z1852,Z2791,Z3989⟩,⟨Z958,Z2060,(R u121 Z2936 121),Z4081⟩⟩,⟨⟨Z247,(R u121 Z1277 121),Z2482,Z3317⟩,⟨(R (R Z514 u3 3) u27 27),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2660,Z3824⟩,⟨Z778,(R u101 Z1898 101),Z2817,(R Z4009 u22 22)⟩,⟨Z1023,Z2188,(R u57 Z3013 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4129,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1161 71),(R (R Z2299 u46 46) u173 173),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u7 Z339 7),(R u92 Z1428 92),Z2560,Z3388⟩,⟨(R u92 Z589 92),(R u42 Z1729 42),Z2700,Z3932⟩,⟨Z866,Z1958,Z2875,Z4033⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4156,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1202,Z2388,Z3226⟩,⟨(R u65 Z415 65),(R u14 Z1516 14),(R Z2619 u179 179),Z3608⟩,⟨(R u7 Z713 7),Z1813,Z2767,Z3955⟩,⟨Z908,Z2031,(R u57 Z2919 57),Z4067⟩⟩,⟨⟨Z160,Z1228,Z2435,Z3293⟩,⟨(R u14 Z457 14),(R u93 Z1592 93),Z2647,Z3689⟩,⟨Z764,Z1868,Z2795,Z3994⟩,⟨Z968,(R u57 (R u42 Z2074 42) 57),(R u121 Z2940 121),Z4088⟩⟩,⟨⟨Z292,Z1305,Z2487,Z3322⟩,⟨Z525,(R u92 Z1649 92),(R u60 Z2664 60),Z3868⟩,⟨Z801,Z1905,Z2830,(R Z4013 u22 22)⟩,⟨(R u93 Z1058 93),(R (R Z2195 u44 44) u171 171),(R u121 Z3039 121),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1169 71),(R u101 Z2311 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z343 7),(R u92 Z1437 92),(R (R Z2567 u58 58) u178 178),Z3425⟩,⟨(R (R Z625 u5 5) u29 29),Z1751,(R Z2722 u181 181),(R Z3941 u22 22)⟩,⟨Z879,(R u37 (R u7 Z1974 7) 37),(R (R Z2885 u64 64) u184 184),(R Z4038 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4161,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1210,Z2401,(R (R Z3234 u64 64) u191 191)⟩,⟨Z436,Z1563,Z2626,Z3635⟩,⟨(R u7 Z723 7),Z1822,(R Z2778 u22 22),(R Z3980 u22 22)⟩,⟨Z914,Z2050,(R u57 Z2923 57),Z4072⟩⟩,⟨⟨(R Z164 u3 3),(R u57 Z1245 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3300⟩,⟨Z469,Z1598,Z2651,Z3753⟩,⟨(R u14 Z770 14),(R u37 Z1879 37),Z2799,(R Z3999 u22 22)⟩,⟨Z976,(R Z2112 u106 106),(R u121 Z2944 121),Z4092⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2497 57),Z3328⟩,⟨Z538,(R u37 (R u1 Z1672 1) 37),Z2674,Z3904⟩,⟨Z811,(R u37 Z1912 37),Z2839,Z4019⟩,⟨(R Z1124 u94 94),Z2218,(R u57 Z3106 57),Z4113⟩⟩⟩,⟨⟨⟨⟨Z35,Z4146,Z35,Z35⟩,(R u71 Z1175 71),(R u101 Z2320 101),Z3198⟩,⟨(R u71 Z368 71),(R (R u93 Z1494 93) u94 94),(R Z2591 u122 122),Z3488⟩,⟨(R (R Z647 u69 69) u78 78),(R Z1760 u106 106),(R u101 Z2745 101),Z3946⟩,⟨Z895,(R u101 (R u71 Z2000 71) 101),Z2899,(R Z4043 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1219,Z2411,Z3257⟩,⟨(R u14 Z446 14),(R u93 Z1581 93),Z2633,Z3647⟩,⟨(R u71 Z745 71),(R (R Z1843 u44 44) u164 164),Z2784,Z3985⟩,⟨(R (R Z943 u3 3) u27 27),Z2055,(R u57 Z2927 57),Z4077⟩⟩,⟨⟨Z183,(R u121 Z1270 121),Z2465,Z3310⟩,⟨(R (R Z492 u78 78) u106 106),Z1609,(R u60 Z2655 60),Z3810⟩,⟨(R u14 Z774 14),(R u101 Z1891 101),Z2810,(R Z4004 u22 22)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60),Z4096⟩⟩,⟨⟨(R u71 Z327 71),(R u92 Z1374 92),(R u121 Z2519 121),Z3359⟩,⟨Z547,(R u101 (R u65 Z1698 65) 101),Z2680,Z3914⟩,⟨(R Z833 u145 145),(R u101 Z1934 101),Z2855,Z4023⟩,⟨Z1129,Z2222,(R u57 Z3117 57),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4124,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1146 7),(R (R Z2275 u106 106) u124 124),(R u121 Z3142 121)⟩,⟨Z334,(R u92 Z1423 92),Z2541,Z3384⟩,⟨(R u92 Z575 92),(R u42 Z1726 42),Z2692,Z3926⟩,⟨(R u65 Z856 65),(R u101 Z1940 101),Z2862,Z4029⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4152,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1199,(R (R Z2380 u78 78) u106 106),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u1 Z401 1),(R u93 Z1499 93),(R Z2615 u179 179),Z3547⟩,⟨(R (R (R u14 Z676 14) u46 46) u142 142),(R Z1788 u3 3),Z2758,Z3952⟩,⟨Z903,Z2028,Z2909,(R Z4049 u27 27)⟩⟩,⟨⟨Z155,Z1224,Z2427,Z3262⟩,⟨(R u42 (R u14 Z453 14) 42),Z1589,Z2644,Z3666⟩,⟨(R u14 Z759 14),Z1865,Z2792,Z3991⟩,⟨Z961,Z2064,(R u121 Z2937 121),Z4082⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u121 (R u93 Z1279 93) 121),Z2483,Z3318⟩,⟨(R (R Z519 u3 3) u27 27),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2661 60),Z3825⟩,⟨Z790,(R u101 Z1899 101),Z2821,(R Z4010 u22 22)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R (R Z2191 u44 44) u171 171),(R u121 Z3036 121),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1163 71),(R u101 Z2304 101),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u7 Z340 7),(R u92 Z1431 92),(R (R Z2562 u58 58) u178 178),Z3390⟩,⟨(R u92 Z592 92),(R u42 Z1732 42),(R u37 Z2703 37),Z3936⟩,⟨Z868,(R u37 (R u7 Z1962 7) 37),(R (R Z2880 u64 64) u184 184),(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4157,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1203 u22 22),Z2389,Z3231⟩,⟨(R u65 Z418 65),(R u14 Z1519 14),(R Z2620 u179 179),Z3610⟩,⟨(R u7 Z714 7),Z1814,Z2770,Z3956⟩,⟨Z909,Z2033,(R u57 Z2920 57),Z4068⟩⟩,⟨⟨Z161,Z1233,Z2444,Z3294⟩,⟨(R u42 (R u14 Z458 14) 42),(R u93 Z1594 93),Z2648,Z3690⟩,⟨Z765,Z1869,Z2796,Z3995⟩,⟨Z969,(R u121 Z2102 121),(R u121 Z2941 121),Z4089⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2488,Z3323⟩,⟨Z526,(R u92 Z1650 92),(R u60 Z2665 60),Z3896⟩,⟨Z802,(R u37 Z1906 37),Z2833,(R Z4015 u22 22)⟩,⟨(R Z1072 u69 69),Z2197,(R u121 Z3040 121),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1171 71),(R u101 Z2313 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z344 7),(R (R u92 Z1444 92) u124 124),(R Z2588 u122 122),Z3427⟩,⟨(R u93 Z637 93),Z1754,(R u101 Z2729 101),Z3942⟩,⟨Z880,(R u101 (R u71 Z1988 71) 101),Z2887,(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4163,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1212,Z2404,(R (R Z3235 u64 64) u191 191)⟩,⟨Z440,(R (R Z1574 u27 27) u29 29),Z2627,Z3641⟩,⟨(R u7 Z725 7),Z1831,Z2780,Z3981⟩,⟨Z917,Z2051,(R u57 Z2924 57),Z4073⟩⟩,⟨⟨Z179,(R (R Z1256 u27 27) u29 29),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3304⟩,⟨Z480,Z1604,(R u60 Z2652 60),Z3754⟩,⟨(R u14 Z771 14),(R u37 Z1880 37),Z2806,(R (R Z4000 u22 22) u27 27)⟩,⟨Z982,(R u42 Z2126 42),(R (R u121 Z2945 121) u122 122),Z4093⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z1339 u94 94) u122 122),(R u57 Z2499 57),Z3351⟩,⟨Z540,(R u37 (R u1 Z1677 1) 37),Z2676,(R Z3906 u27 27)⟩,⟨(R u1 Z814 1),(R u37 Z1915 37),Z2841,Z4020⟩,⟨(R Z1126 u94 94),Z2219,(R u57 Z3110 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4147,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,(R u101 Z2322 101),(R Z3205 u122 122)⟩,⟨(R u71 Z370 71),(R (R u93 Z1495 93) u94 94),(R Z2592 u122 122),Z3500⟩,⟨(R u14 Z653 14),(R Z1763 u106 106),Z2748,Z3947⟩,⟨Z897,Z2011,Z2903,(R Z4044 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1220,Z2414,Z3258⟩,⟨(R u42 (R u14 Z447 14) 42),(R u93 Z1582 93),Z2639,Z3651⟩,⟨(R u71 Z746 71),(R (R Z1844 u44 44) u164 164),Z2786,Z3986⟩,⟨Z947,Z2056,(R u57 Z2928 57),Z4078⟩⟩,⟨⟨Z185,(R u121 Z1271 121),Z2469,(R Z3312 u124 124)⟩,⟨Z493,Z1614,(R u60 Z2656 60),Z3816⟩,⟨Z775,(R u101 Z1892 101),Z2811,(R Z4005 u22 22)⟩,⟨(R (R Z996 u28 28) u148 148),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60),Z4099⟩⟩,⟨⟨(R u71 Z330 71),Z1384,(R u121 Z2523 121),Z3372⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),Z2683,Z3916⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),Z2856,Z4024⟩,⟨(R u7 Z1135 7),Z2254,(R u121 Z3132 121),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4125,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1148 7),Z2276,(R u121 Z3143 121)⟩,⟨(R u7 Z335 7),(R u92 Z1425 92),Z2547,Z3385⟩,⟨(R u92 Z580 92),(R u42 Z1727 42),(R Z2698 u124 124),Z3928⟩,⟨Z859,(R u101 Z1941 101),Z2863,Z4030⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4153,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1200,Z2382,Z3211⟩,⟨(R u1 Z402 1),(R u14 Z1512 14),(R Z2616 u179 179),Z3550⟩,⟨(R (R (R u14 Z677 14) u46 46) u142 142),(R Z1791 u3 3),Z2764,Z3953⟩,⟨Z905,Z2029,Z2910,Z4065⟩⟩,⟨⟨Z158,Z1226,Z2430,Z3263⟩,⟨(R u42 Z455 42),(R u93 Z1590 93),Z2645,Z3668⟩,⟨(R u14 Z761 14),Z1866,Z2793,Z3992⟩,⟨Z964,(R u57 (R u42 Z2067 42) 57),(R u121 Z2938 121),Z4083⟩⟩,⟨⟨Z285,(R u121 (R u93 Z1280 93) 121),Z2484,Z3319⟩,⟨Z522,(R u92 Z1638 92),(R u60 Z2662 60),Z3854⟩,⟨Z791,(R u101 Z1901 101),Z2824,(R Z4011 u22 22)⟩,⟨(R u93 Z1051 93),(R (R Z2193 u44 44) u171 171),(R u121 Z3037 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1165 71),(R u101 Z2307 101),Z3158⟩,⟨(R u7 Z341 7),(R u92 Z1432 92),(R (R Z2563 u58 58) u178 178),Z3422⟩,⟨Z594,Z1735,(R u37 Z2706 37),Z3938⟩,⟨Z873,(R u37 (R u7 Z1971 7) 37),(R (R Z2881 u64 64) u184 184),(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4158,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1205 u22 22),Z2392,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z424 65),Z1553,Z2621,Z3613⟩,⟨(R u7 Z719 7),Z1817,(R Z2776 u22 22),Z3958⟩,⟨Z910,Z2034,(R u57 Z2921 57),Z4069⟩⟩,⟨⟨(R Z162 u3 3),Z1235,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3298⟩,⟨(R u42 (R u14 Z459 14) 42),(R u93 Z1595 93),(R u60 Z2649 60),Z3696⟩,⟨Z768,Z1870,Z2797,Z3997⟩,⟨Z970,(R u121 Z2106 121),(R u121 Z2942 121),Z4090⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3324⟩,⟨Z529,(R Z1656 u94 94),Z2666,Z3900⟩,⟨Z803,(R u37 Z1908 37),Z2834,(R Z4016 u22 22)⟩,⟨Z1109,Z2200,(R u121 Z3041 121),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4143,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1172 71),(R u101 Z2316 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z361 71),(R (R u92 Z1445 92) u124 124),(R Z2589 u122 122),Z3430⟩,⟨(R u93 Z641 93),Z1757,(R u101 Z2736 101),(R Z3943 u27 27)⟩,⟨Z884,(R u101 (R u71 Z1997 71) 101),Z2888,(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4164,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1215,Z2408,(R (R Z3236 u64 64) u191 191)⟩,⟨Z443,(R (R Z1579 u27 27) u29 29),Z2630,Z3644⟩,⟨(R u71 Z740 71),(R (R Z1839 u44 44) u164 164),Z2781,(R Z3982 u27 27)⟩,⟨Z921,Z2053,(R u57 Z2925 57),Z4074⟩⟩,⟨⟨Z180,(R u121 Z1265 121),Z2463,Z3305⟩,⟨(R (R Z488 u78 78) u106 106),Z1606,Z2653,Z3756⟩,⟨(R u14 Z772 14),(R u37 (R Z1888 u5 5) 37),Z2807,(R Z4002 u22 22)⟩,⟨(R (R Z992 u28 28) u148 148),(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z2999,Z4094⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1368 92),(R u57 Z2503 57),Z3352⟩,⟨Z541,(R u37 (R u1 Z1678 1) 37),Z2677,Z3910⟩,⟨(R u1 Z819 1),(R u101 Z1932 101),Z2843,Z4021⟩,⟨(R Z1127 u94 94),Z2220,(R u57 Z3111 57),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4148,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1187,Z2358,(R (R Z3206 u94 94) u122 122)⟩,⟨Z386,(R (R u93 Z1496 93) u94 94),(R Z2593 u122 122),Z3501⟩,⟨(R u14 Z664 14),Z1765,Z2753,Z3948⟩,⟨Z899,Z2023,Z2906,(R Z4045 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1221,Z2415,Z3259⟩,⟨(R u42 Z450 42),(R u93 Z1583 93),Z2641,Z3661⟩,⟨(R u71 Z748 71),Z1845,Z2788,Z3987⟩,⟨Z950,Z2057,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4079⟩⟩,⟨⟨Z186,(R u121 (R u93 Z1274 93) 121),Z2470,(R Z3315 u124 124)⟩,⟨Z494,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2657,Z3820⟩,⟨Z776,(R u101 Z1895 101),Z2813,(R Z4006 u22 22)⟩,⟨(R u92 Z1005 92),(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),(R u57 Z3010 57),Z4100⟩⟩,⟨⟨(R u71 Z331 71),Z1393,(R u121 Z2525 121),Z3373⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z2685,Z3919⟩,⟨(R u65 Z843 65),(R u101 Z1937 101),Z2857,Z4026⟩,⟨(R u7 Z1137 7),Z2256,(R u121 Z3136 121),Z4121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480165 ok2480165)
