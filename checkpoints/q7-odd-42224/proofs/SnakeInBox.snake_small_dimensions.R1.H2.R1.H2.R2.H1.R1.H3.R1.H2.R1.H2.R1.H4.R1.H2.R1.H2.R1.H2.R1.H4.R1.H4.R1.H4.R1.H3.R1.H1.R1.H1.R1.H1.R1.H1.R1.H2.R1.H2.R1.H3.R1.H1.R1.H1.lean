import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2401419 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 100066027552796) (lf 286739) (lf 286739)) (lf 8707655931444491223180) (lf 16711950553) (lf 17114816699)) (node (node (lf 927837191354318982) (lf 136351925076026) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228309015) (lf 8265145767599913156766) (lf 3383707)) (node (node (lf 10478164982626875768844) (lf 131956831289446) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1728707) (lf 15906726115) (lf 3391821)) (node (lf 10773132750418740527108) (lf 778319) (lf 9372026984762097385646) (lf 3539321))) (node (node (node (lf 10000343173) (lf 11543371820) (lf 10000343173) (lf 10000343173)) (lf 12819226795) (lf 1810525) (lf 140754468946156)) (node (node (lf 5570256915) (lf 16644595832) (lf 5570256915) (lf 5570256915)) (lf 11585104751532957909034) (lf 9445746397715736690848) (lf 3277083)) (node (lf 6375596059) (lf 1630279) (lf 68727060930605) (lf 3424599)) (node (lf 1368103) (lf 15101206673) (lf 141303419363565) (lf 3539327))) (node (node (node (lf 1630343) (lf 117659824472116) (lf 1630343) (lf 1630343)) (lf 16174686381) (lf 139103053766869) (lf 141304359002361)) (node (node (lf 116558702747780) (lf 16643981391) (lf 116558702747780) (lf 116558702747780)) (lf 69823216672815) (lf 13134568226422340206660) (lf 3178801)) (node (lf 53328528793625) (lf 118761216065672) (lf 139104396091597) (lf 3506533)) (node (lf 11879637129) (lf 1531274456545771588) (lf 679987) (lf 14362402902))) (node (node (node (lf 95118293082253) (lf 125356540198966) (lf 95118293082253) (lf 95118293082253)) (lf 12550840499) (lf 1826911) (lf 3162371)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 140200551833759) (lf 131407143526599) (lf 3547567)) (node (lf 11476967587) (lf 1053962173398220994) (lf 69826572574823) (lf 3342703)) (node (lf 129205167055019) (lf 1540282755446259734) (lf 2056315) (lf 12214255640)))) (node (node (node (node (lf 1597573) (lf 13892812828) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 6241869851) (lf 2072701)) (node (node (lf 5436219409) (lf 1695939) (lf 5436219409) (lf 5436219409)) (lf 100617327796375) (lf 53332690051153) (lf 3162383)) (node (node (lf 121506572230805) (lf 136355548954736) (lf 121506572230805) (lf 121506572230805)) (lf 55531042021381) (lf 16846282987) (lf 3244369)) (node (lf 99517413499043) (lf 1827023) (lf 62129856946257) (lf 3391869))) (node (node (node (lf 11074117765) (lf 126455380754476) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 68725718605909) (lf 2089087)) (node (node (lf 46731190509587) (lf 14227767375) (lf 46731190509587) (lf 46731190509587)) (lf 855786745484361882) (lf 7181475939) (lf 3440925)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 59930162339885) (lf 3277151)) (node (lf 10846928735012479320070) (lf 1728595) (lf 141303419347153) (lf 11543830572))) (node (node (node (lf 9731907717) (lf 131953475846196) (lf 9731907717) (lf 9731907717)) (lf 1974449) (lf 139103322218709) (lf 17249067257)) (node (node (lf 47830836387863) (lf 17046683727) (lf 47830836387863) (lf 47830836387863)) (lf 12819325103) (lf 129757741859012) (lf 3506485)) (node (lf 53328528744465) (lf 745551) (lf 139104127590573) (lf 3424615)) (node (lf 11812520072) (lf 1531274456545656852) (lf 2056371) (lf 15301927012))) (node (node (node (lf 918828891648401540) (lf 138550679928886) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550824099) (lf 53332690001951) (lf 3252619)) (node (node (lf 10404224882845128286226) (lf 139652339056726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12752126112) (lf 127008761233574) (lf 3162439)) (node (lf 12013854883) (lf 7315529805) (lf 69826438291503) (lf 3457393)) (node (lf 1417261) (lf 972895731106496662) (lf 8389615675) (lf 647192)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 14832853203) (lf 1711436586065690716)) (node (node (lf 10805715081) (lf 14362894422) (lf 10805715081) (lf 10805715081)) (lf 104465886920854) (lf 1585320401457348640) (lf 3293455)) (node (node (lf 990879889489084564) (lf 139654620758136) (lf 990879889489084564) (lf 990879889489084564)) (lf 15369609413) (lf 62129722712165) (lf 3277139)) (node (lf 15369347237) (lf 53331750395921) (lf 62129722695761) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 139649520484396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695672337) (lf 53332555767837) (lf 1720444884026638398)) (node (node (lf 46732801155093) (lf 15033172047) (lf 46732801155093) (lf 46732801155093)) (lf 1126002723126591642) (lf 15772459235) (lf 3457315)) (node (lf 12819095707) (lf 14564335815) (lf 139104396091627) (lf 3408225)) (node (lf 15503515811) (lf 6107619411) (lf 1085498367919390896) (lf 12214919222))) (node (node (node (lf 24740152582149) (lf 102266795671606) (lf 24740152582149) (lf 24740152582149)) (lf 3959857203) (lf 121510330736797) (lf 141304224686305)) (node (node (lf 118209782210711) (lf 125358553464916) (lf 118209782210711) (lf 118209782210711)) (lf 12819292319) (lf 129757741613220) (lf 3178809)) (node (lf 10805813393) (lf 1679555) (lf 9298240007368016167084) (lf 3391851)) (node (lf 58827026571307) (lf 990910679573217428) (lf 137454121795762) (lf 16643981319))) (node (node (node (lf 647215) (lf 12482895930) (lf 647215) (lf 647215)) (lf 12148162724) (lf 123710025195735) (lf 3350935)) (node (node (lf 120409073885339) (lf 136354475212896) (lf 120409073885339) (lf 120409073885339)) (lf 140750240481440) (lf 66527500755045) (lf 3293511)) (node (lf 1351717) (lf 14027432077) (lf 140203907735783) (lf 3424627)) (node (lf 11068532859376786292772) (lf 14564384981) (lf 8255266875) (lf 15033171992)))) (node (node (node (node (lf 4630683653) (lf 98967589650476) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 14967070875) (lf 141304224768221)) (node (node (lf 14027071633) (lf 15302418532) (lf 14027071633) (lf 14027071633)) (lf 8120606745) (lf 141302345490593) (lf 3490073)) (node (lf 1302559) (lf 15369543813) (lf 68726792478765) (lf 3473749)) (node (lf 99517413499013) (lf 15101206733) (lf 13577312605488510992432) (lf 3408255))) (node (node (node (lf 581639) (lf 13087703092) (lf 581639) (lf 581639)) (lf 1450159) (lf 68725718556749) (lf 1153061709118554302)) (node (node (lf 117108525670533) (lf 15435874383) (lf 117108525670533) (lf 117108525670533)) (lf 34638576148511) (lf 8634112179769926238370) (lf 3309863)) (node (lf 14966841503) (lf 118761216065732) (lf 139104127639725) (lf 3375461)) (node (lf 127005875298467) (lf 14698586323) (lf 1007699) (lf 1695879))) (node (node (node (lf 9887797112474236461060) (lf 13893025846) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3691405331) (lf 8265136760400524181660) (lf 17249018097)) (node (node (lf 1677910037) (lf 138552693194836) (lf 1677910037) (lf 1677910037)) (lf 105015911309487) (lf 13208364209916567371846) (lf 3440955)) (node (lf 1335331) (lf 1925327) (lf 9298240007367613317292) (lf 3309933)) (node (lf 10994736874783114616866) (lf 52232641470535) (lf 2097401) (lf 17046757502))) (node (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (lf 12148048020) (lf 140202833862815) (lf 3482023)) (node (node (lf 1286173) (lf 131956697071716) (lf 1286173) (lf 1286173)) (lf 680003) (lf 7449976939) (lf 3244363)) (node (lf 29140078338053) (lf 14832738445) (lf 140203773452463) (lf 3424633)) (node (lf 95119232770189) (lf 16711885015) (lf 16980599003) (lf 16643981336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1062946280693907596) (lf 1117015867454570708) (lf 16846250171)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 34638307581975) (lf 9371954918371161129118) (lf 3178761)) (node (node (lf 88521223397525) (lf 136354877866086) (lf 88521223397525) (lf 88521223397525)) (lf 1859779) (lf 16846266603) (lf 3440973)) (node (lf 11611185315) (lf 909391) (lf 9372022478413690945710) (lf 3187075))) (node (node (node (lf 11074084997) (lf 13892943916) (lf 11074084997) (lf 11074084997)) (lf 16040452267) (lf 53332555817045) (lf 140754468946140)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 11585104751532957909018) (lf 9445746396616225063072) (lf 3293467)) (node (lf 4228112407) (lf 12027664488512300269574) (lf 62129722466349) (lf 3490135)) (node (lf 30239724199971) (lf 16174948497) (lf 132507192107217) (lf 196615))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 121510733455517) (lf 141304359002353)) (node (node (lf 116560313417877) (lf 16644694136) (lf 116560313417877) (lf 116560313417877)) (lf 69823216672799) (lf 13134568226422340206628) (lf 3375413)) (node (lf 18143888220177) (lf 118761216049288) (lf 139104396091565) (lf 3539301)) (node (lf 96768164659336) (lf 1531274456545771540) (lf 1666398938913718322) (lf 15033171975))) (node (node (node (lf 95118293049477) (lf 126456051843126) (lf 95118293049477) (lf 95118293049477)) (lf 12148170915) (lf 53332690034775) (lf 3187075)) (node (node (lf 32437673631771) (lf 131955757547606) (lf 32437673631771) (lf 32437673631771)) (lf 9371806279240076607646) (lf 131407143297191) (lf 3178821)) (node (lf 12013838499) (lf 1679437) (lf 62129856897071) (lf 3375473)) (node (lf 1053937981860438178) (lf 119311441649815) (lf 8523849851) (lf 12482723864)))) (node (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 6107586587) (lf 1711436586065690716)) (node (node (lf 9731940489) (lf 14227767363) (lf 9731940489) (lf 9731940489)) (lf 104465887019174) (lf 53332689952801) (lf 3211535)) (node (node (lf 121506840682645) (lf 138554572243056) (lf 121506840682645) (lf 121506840682645)) (lf 11953868503918561476612) (lf 16040943787) (lf 3260753)) (node (lf 125906229436579) (lf 1958095) (lf 62129856946225) (lf 3416479))) (node (node (node (lf 11074183301) (lf 131952938975276) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715651750) (lf 51133398294557) (lf 1720444884832075870)) (node (node (lf 29139004497941) (lf 14228774996) (lf 29139004497941) (lf 29139004497941)) (lf 1126004372998078634) (lf 6778806307) (lf 3522845)) (node (lf 12819112095) (lf 14027382981) (lf 68726792233005) (lf 3318163)) (node (lf 10847144907794593103878) (lf 5839167571) (lf 132507057660081) (lf 12080021511))) (node (node (node (lf 1122437) (lf 136351522422836) (lf 1122437) (lf 1122437)) (lf 16174686353) (lf 139103322218701) (lf 17249067249)) (node (node (lf 47832447000599) (lf 17047347326) (lf 47832447000599) (lf 47832447000599)) (lf 12819325087) (lf 129757741858980) (lf 3522869)) (node (lf 10625473221738958618640) (lf 876623) (lf 130307497500845) (lf 3457383)) (node (lf 11812503688) (lf 119311307530437) (lf 1859795) (lf 15435874311))) (node (node (node (lf 918828892453707908) (lf 139650191573046) (lf 918828892453707908) (lf 918828892453707908)) (lf 1482805) (lf 69825498701855) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 125359358771296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17181425840) (lf 130857387475110) (lf 3211591)) (node (lf 15235080355) (lf 100344827939109294114897932) (lf 110620845065368920025317422) (lf 3482023)) (node (lf 26941055131685) (lf 999917878962077846) (lf 8523833451) (lf 1695768)))) (node (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 16846135515) (lf 1711436586065690716)) (node (node (lf 11879456905) (lf 15033172035) (lf 11879456905) (lf 11879456905)) (lf 3691421721) (lf 1585320401457250336) (lf 3326223)) (node (node (lf 990879889489084556) (lf 139654889193596) (lf 990879889489084556) (lf 990879889489084556)) (lf 13758931077) (lf 62129722712109) (lf 3375445)) (node (lf 12148056197) (lf 62128917192721) (lf 62129722499121) (lf 3539325))) (node (node (node (lf 73735) (lf 100067638165556) (lf 73735) (lf 73735)) (lf 1369121227842879504) (lf 68725987057741) (lf 14093884496544365527102)) (node (node (lf 46731190509573) (lf 15034081376) (lf 46731190509573) (lf 46731190509573)) (lf 9224227823600260169882) (lf 15369789603) (lf 3522851)) (node (lf 14966579355) (lf 14027382921) (lf 132507057873069) (lf 3440993)) (node (lf 12282355879) (lf 5839151123) (lf 1153054011731607728) (lf 12483354682))) (node (node (node (lf 24740957921293) (lf 12214362166) (lf 24740957921293) (lf 24740957921293)) (lf 3557187619) (lf 139103053717661) (lf 17249050865)) (node (node (lf 100066162565254) (lf 126458065109076) (lf 100066162565254) (lf 100066162565254)) (lf 17114325175) (lf 1892455) (lf 3227961)) (node (lf 15100813469) (lf 1794253) (lf 8855504637150434525356) (lf 3441003)) (node (lf 32438613270563) (lf 972894631594852500) (lf 2039929) (lf 16644104312))) (node (node (node (lf 9961593105864873607174) (lf 13893058618) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148162708) (lf 123710025195679) (lf 3416479)) (node (node (lf 120409073901723) (lf 138553498501216) (lf 120409073901723) (lf 120409073901723)) (lf 17181311136) (lf 66528037642343) (lf 3342663)) (node (lf 29140078338083) (lf 14832738501) (lf 132507192058031) (lf 3252619)) (node (lf 11068532859376786243596) (lf 136903762043093) (lf 8255135803) (lf 15301640216)))) (node (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 14698569883) (lf 139105067180253)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 171527438237720) (lf 141302345474209) (lf 3522841)) (node (lf 4228128799) (lf 125908377247941) (lf 68727060930661) (lf 3490133)) (node (lf 125906229502117) (lf 16174948557) (lf 13577312605488510795824) (lf 3441023))) (node (node (node (lf 1122439) (lf 12080242740) (lf 1122439) (lf 1122439)) (lf 16174686383) (lf 68725718556701) (lf 1153061709118423230)) (node (node (lf 117110136348821) (lf 15436734566) (lf 117110136348821) (lf 117110136348821)) (lf 69823216705591) (lf 1876069) (lf 3309867)) (node (lf 1318945) (lf 972891882010476680) (lf 139104396091621) (lf 3391845)) (node (lf 8486322024707295297670) (lf 14698602707) (lf 1007667) (lf 14227767303))) (node (node (node (lf 9887797121270329483268) (lf 116560447045686) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959840803) (lf 9298167940976811344028) (lf 17249018081)) (node (node (lf 2214797335) (lf 139652204838996) (lf 2214797335) (lf 2214797335)) (lf 140200551866551) (lf 13208364209916567371814) (lf 3522875)) (node (lf 2617548835) (lf 1794243) (lf 1957999) (lf 3211631)) (node (lf 102816082665643) (lf 1540282755446358086) (lf 17181909208) (lf 10469212184))) (node (node (node (lf 1433759) (lf 125356808634426) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 140202699612375) (lf 3514795)) (node (node (lf 18143888236565) (lf 136354743648356) (lf 18143888236565) (lf 18143888236565)) (lf 811075) (lf 7449960491) (lf 3260747)) (node (lf 55528894341157) (lf 15906480269) (lf 9372026984762366017742) (lf 3449251)) (node (lf 130303739125925) (lf 15101272277) (lf 16980598971) (lf 16912449560))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 1062944631225090188) (lf 6376104027) (lf 16846119099)) (node (node (lf 3288604689) (lf 139650460008506) (lf 3288604689) (lf 3288604689)) (lf 11437260579116744491030) (lf 9371950412022486253726) (lf 3211529)) (node (node (lf 88521223397517) (lf 138553901154406) (lf 88521223397517) (lf 88521223397517)) (lf 1613893) (lf 15906726059) (lf 3490125)) (node (lf 12148056227) (lf 1712335) (lf 1974385) (lf 3219847))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 68725987057755) (lf 139105000063196)) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (lf 11585104749883086422042) (lf 1859683) (lf 3375389)) (node (lf 6375858207) (lf 12027736546106338197510) (lf 68726792429645) (lf 3359067)) (node (lf 56628540137507) (lf 132506252353681) (lf 132507192107185) (lf 1105944))) (node (node (node (lf 13745036271621) (lf 125356405981236) (lf 13745036271621) (lf 13745036271621)) (lf 16174686381) (lf 139103053766813) (lf 17249067261)) (node (node (lf 1237015) (lf 16912449615) (lf 1237015) (lf 1237015)) (lf 11732412989545260630046) (lf 13134550210374361710628) (lf 3424565)) (node (lf 53328528777241) (lf 647245) (lf 132507057627309) (lf 3359079)) (node (lf 11812520100) (lf 1531270608053633044) (lf 2056419) (lf 15033491552))) (node (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (lf 12550856883) (lf 69825498701915) (lf 3195139)) (node (node (lf 32437539397651) (lf 136353804124246) (lf 32437539397651) (lf 32437539397651)) (lf 17248542897) (lf 130857387704518) (lf 3195205)) (node (lf 15235063971) (lf 5436448837) (lf 69826572574767) (lf 3408241)) (node (lf 1053944578930204834) (lf 999917878962176198) (lf 8389615723) (lf 548888)))) (node (node (node (node (lf 1597603) (lf 117658213859356) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 104576584825608357357961242) (lf 208915598884972)) (node (node (lf 10805715085) (lf 14228676692) (lf 10805715085) (lf 10805715085)) (lf 104465887019158) (lf 1585320401457348688) (lf 3244303)) (node (node (lf 121506840682637) (lf 139654083887216) (lf 121506840682637) (lf 121506840682637)) (lf 11953940561512599404548) (lf 15772442795) (lf 3293521)) (node (lf 12148121765) (lf 1712209) (lf 62129856913489) (lf 3441021))) (node (node (node (lf 13221666949) (lf 136350985551916) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 53332555767885) (lf 1720444884832075838)) (node (node (lf 46731190542357) (lf 14362001487) (lf 46731190542357) (lf 46731190542357)) (lf 1126004372998078618) (lf 7181492323) (lf 3178785)) (node (lf 14966595743) (lf 14564253893) (lf 110016382146554406048989228) (lf 3342687)) (node (lf 11745419427) (lf 6107603027) (lf 1153054011731837136) (lf 12080701492))) (node (node (node (lf 1187977) (lf 138550545711156) (lf 1187977) (lf 1187977)) (lf 16174686353) (lf 139103322218653) (lf 17249067233)) (node (node (lf 47832447049751) (lf 117661971955796) (lf 47832447049751) (lf 47832447049751)) (lf 17114325179) (lf 125909249589412) (lf 3359031)) (node (lf 10805829789) (lf 12175328519692063703106) (lf 139104127393965) (lf 3506535)) (node (lf 1400875) (lf 121510599237781) (lf 1859763) (lf 15436144742))) (node (node (node (lf 647185) (lf 12482797626) (lf 647185) (lf 647185)) (lf 1387137825643986964) (lf 105784551419033653416149022) (lf 3293443)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 17181425824) (lf 1071983720075411622) (lf 3227975)) (node (lf 15235113123) (lf 14832771277) (lf 132507192090855) (lf 3359091)) (node (lf 24741897609229) (lf 999917328870719638) (lf 8523833435) (lf 14227767320)))) (node (node (node (node (lf 4630618117) (lf 138548935098396) (lf 4630618117) (lf 4630618117)) (lf 7449600047) (lf 14832853147) (lf 208915598770268)) (node (node (lf 14026940553) (lf 15033983072) (lf 14026940553) (lf 14026940553)) (lf 8120623157) (lf 1585320401323032608) (lf 3277079)) (node (lf 990878240020267148) (lf 15369674949) (lf 68726792478821) (lf 3391829)) (node (lf 15369412773) (lf 12396644407632502292496) (lf 62129454063665) (lf 3359103))) (node (node (node (lf 188423) (lf 102266661453876) (lf 188423) (lf 188423)) (lf 11879702701) (lf 53332555702301) (lf 141304358887615)) (node (node (lf 46732801187861) (lf 15301640271) (lf 46732801187861) (lf 46732801187861)) (lf 1564735) (lf 15772475619) (lf 3309861)) (node (lf 12819095703) (lf 14564253833) (lf 139104127639781) (lf 3490145)) (node (lf 15503581351) (lf 102157552558725185994768402) (lf 1153054011597390000) (lf 1597575))) (node (node (node (lf 24740957888517) (lf 13087719478) (lf 24740957888517) (lf 24740957888517)) (lf 3557187603) (lf 139103053652125) (lf 17249050849)) (node (node (lf 117658348609670) (lf 131955623329876) (lf 117658348609670) (lf 117658348609670)) (lf 17114325167) (lf 57731273482311) (lf 3359035)) (node (lf 15100813457) (lf 1925325) (lf 9298240007368015970476) (lf 3457387)) (node (lf 58826892337187) (lf 990909030104334484) (lf 25233924200) (lf 16912449543))) (node (node (node (lf 1302673) (lf 116560715481146) (lf 1302673) (lf 1302673)) (lf 99517749035156) (lf 140202833862871) (lf 3424517)) (node (node (lf 119857371906203) (lf 139653010145376) (lf 119857371906203) (lf 119857371906203)) (lf 565315) (lf 66528037642341) (lf 3162443)) (node (lf 55528357404707) (lf 15906480325) (lf 140203907735727) (lf 3375481)) (node (lf 97318390292645) (lf 15101272279) (lf 17114833147) (lf 15435874328)))) (node (node (node (node (lf 78582687194285503361908741) (lf 102266124582956) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040468655) (lf 16846119067) (lf 141304224653533)) (node (node (lf 1812111379) (lf 16107724912) (lf 1812111379) (lf 1812111379)) (lf 171531867439156) (lf 9445746397716005191888) (lf 3195163)) (node (lf 6375612447) (lf 125908377182341) (lf 62129722662989) (lf 3359063)) (node (lf 125906229436549) (lf 132506252353741) (lf 13577312605488242360368) (lf 3473791))) (node (node (node (lf 1237127) (lf 13893009460) (lf 1237127) (lf 1237127)) (lf 16174686383) (lf 123709890978005) (lf 1153061708313116862)) (node (node (lf 117110136283269) (lf 16107044943) (lf 117110136283269) (lf 117110136283269)) (lf 69823216705583) (lf 57731139264581) (lf 3375405)) (node (lf 18144022470681) (lf 114362498449544) (lf 132507057823949) (lf 3424613)) (node (lf 11879637157) (lf 981902380739748034) (lf 811091) (lf 14228185172))) (node (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (lf 3959840787) (lf 9298154428528259072156) (lf 17248952545)) (node (node (lf 2214797333) (lf 123159664394326) (lf 2214797333) (lf 2214797333)) (lf 140200551866543) (lf 13208337187768711561254) (lf 3309887)) (node (lf 87650737709102135901454371) (lf 1925315) (lf 62129856929895) (lf 3285391)) (node (lf 102815948431523) (lf 1540282755446358038) (lf 2040024) (lf 11543085080))) (node (node (node (lf 1695903) (lf 126456320278586) (lf 1695903) (lf 1695903)) (lf 4228309043) (lf 140202699612319) (lf 3522821)) (node (node (lf 18143888187405) (lf 138553766936676) (lf 18143888187405) (lf 18143888187405)) (lf 1614019) (lf 109412288176133265261609002) (lf 3293515)) (node (lf 55528357404677) (lf 663631) (lf 8855513644349823500462) (lf 3473785)) (node (lf 792728653582860428) (lf 136904298930389) (lf 17114816747) (lf 17046683672))))) (node (node (node (node (node (lf 1335429) (lf 10469629980) (lf 1335429) (lf 1335429)) (lf 1062946280693858444) (lf 6241869907) (lf 9372081034554964132026)) (node (node (lf 5436088337) (lf 1597519) (lf 5436088337) (lf 5436088337)) (lf 105015642841239) (lf 1843297) (lf 3178765)) (node (node (lf 121506840682651) (lf 139653412798566) (lf 121506840682651) (lf 121506840682651)) (lf 55531042086981) (lf 16040943843) (lf 3178833)) (node (lf 15369281699) (lf 1695943) (lf 62129856946281) (lf 3375485))) (node (node (node (lf 10000375941) (lf 123156845821996) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 53332555816989) (lf 140754468831452)) (node (node (lf 46730922074131) (lf 17047249022) (lf 46730922074131) (lf 46730922074131)) (lf 105015911211163) (lf 6913040483) (lf 3391773)) (node (lf 10805829787) (lf 15503909063) (lf 68726792429613) (lf 3162463)) (node (lf 56628540203047) (lf 8855446076609906966672) (lf 141303419363505) (lf 10470088732))) (node (node (node (lf 1188959098322862084) (lf 126455917625396) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1450129) (lf 123709890928845) (lf 141304358969585)) (node (node (lf 47830433718291) (lf 16913129596) (lf 47830433718291) (lf 47830433718291)) (lf 12819325111) (lf 13134568226422339960868) (lf 3473717)) (node (lf 53328528777233) (lf 745549) (lf 139104127590605) (lf 3408231)) (node (lf 11141415048) (lf 12544200348022960848916) (lf 2056403) (lf 15301640199))) (node (node (node (lf 918820095555379332) (lf 136351656640566) (lf 918820095555379332) (lf 918820095555379332)) (lf 12282388643) (lf 69825498701911) (lf 3227907)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (lf 17248542881) (lf 130857387704486) (lf 3227973)) (node (lf 11476983971) (lf 6241787981) (lf 69826438324327) (lf 3441009)) (node (lf 1053944579064422562) (lf 999917878962176150) (lf 8389615707) (lf 1597464)))) (node (node (node (node (lf 106663500628100) (lf 123155772080156) (lf 106663500628100) (lf 106663500628100)) (lf 7449468971) (lf 14967087323) (lf 208915598884956)) (node (node (lf 14026940557) (lf 14362001475) (lf 14026940557) (lf 14026940557)) (lf 100617260679318) (lf 12986944728738600452128) (lf 3260687)) (node (node (lf 720662262378037388) (lf 138555109113976) (lf 720662262378037388) (lf 720662262378037388)) (lf 14295867589) (lf 1941613) (lf 3342673)) (node (lf 11611185285) (lf 62128917192781) (lf 62129856716849) (lf 3473789))) (node (node (node (lf 13221798021) (lf 138550008840236) (lf 13221798021) (lf 13221798021)) (lf 62125695688749) (lf 68725987057749) (lf 1720444884831944766)) (node (node (lf 46730922074117) (lf 14362992726) (lf 46730922074117) (lf 46730922074117)) (lf 1126004372998013082) (lf 15504023779) (lf 3211553)) (node (lf 10671579287) (lf 13356277897) (lf 132507057873125) (lf 3375457)) (node (lf 12282290339) (lf 5704933395) (lf 1153054011731837104) (lf 12214255623))) (node (node (node (lf 1155085) (lf 139650057355316) (lf 1155085) (lf 1155085)) (lf 1466419) (lf 139103053717709) (lf 17249050873)) (node (node (lf 84023517546408279781031942) (lf 123159530176596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819292335) (lf 1062975421309026468) (lf 3424567)) (node (lf 15100813471) (lf 1695949) (lf 9298240007368016167116) (lf 3359083)) (node (lf 32438747504683) (lf 990910679573217476) (lf 1728691) (lf 16107233392))) (node (node (node (lf 647199) (lf 13087752250) (lf 647199) (lf 647199)) (lf 99517816152213) (lf 105785658223678075989245982) (lf 3326211)) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (lf 140750240481440) (lf 62129454243941) (lf 3260743)) (node (lf 8338730055520019054755) (lf 15906513101) (lf 140203907735787) (lf 3391859)) (node (lf 59926672416805) (lf 123709622509781) (lf 8523833403) (lf 14362001432)))) (node (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 11879702699) (lf 14967070931) (lf 141304224768237)) (node (node (lf 11879587985) (lf 15301640259) (lf 11879587985) (lf 11879587985)) (lf 8120623129) (lf 123710025212065) (lf 3408153)) (node (lf 990879889489035404) (lf 14295801989) (lf 59930565189677) (lf 3424597)) (node (lf 15369281669) (lf 12396716465226540220432) (lf 13577312605488510992464) (lf 3383707))) (node (node (node (lf 319495) (lf 12080144436) (lf 319495) (lf 319495)) (lf 11879702701) (lf 68725987057693) (lf 1153061709118554334)) (node (node (lf 99516339626117) (lf 15302516836) (lf 99516339626117) (lf 99516339626117)) (lf 34638576148527) (lf 15504007331) (lf 3162407)) (node (lf 14966579351) (lf 14564237449) (lf 130307900350637) (lf 3514795)) (node (lf 15503646887) (lf 14430150867) (lf 1007715) (lf 1105999))) (node (node (node (lf 42334217805837) (lf 12214460470) (lf 42334217805837) (lf 42334217805837)) (lf 3959873587) (lf 9298167940976811344076) (lf 141303956250849)) (node (node (lf 18143619768341) (lf 136353669906516) (lf 18143619768341) (lf 18143619768341)) (lf 17114325151) (lf 61029942616135) (lf 3391803)) (node (lf 1008894837821505680) (lf 1794255) (lf 9298226494919463764140) (lf 3539307)) (node (lf 58827831877675) (lf 1761367) (lf 17181909208) (lf 16912539772))) (node (node (node (lf 1433745) (lf 117660227125306) (lf 1433745) (lf 1433745)) (lf 99517749035156) (lf 123710025162911) (lf 3449251)) (node (node (lf 119859250970779) (lf 126459138850916) (lf 119859250970779) (lf 119859250970779)) (lf 581699) (lf 1925227) (lf 3195211)) (node (lf 55528894275619) (lf 15906611405) (lf 140203773485287) (lf 3408249)) (node (lf 130304007577771) (lf 136904298930391) (lf 16980599019) (lf 16107044888)))) (node (node (node (node (lf 9463472261) (lf 13087637548) (lf 9463472261) (lf 9463472261)) (lf 11745452199) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (node (lf 1812127763) (lf 16643981379) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 9445746397716005126304) (lf 3244315)) (node (lf 2080595991) (lf 8412670172895966150788) (lf 62129722662957) (lf 3408215)) (node (lf 8412526040113556504708) (lf 16175079633) (lf 13577312604388730732592) (lf 3506559))) (node (node (node (lf 1368199) (lf 116560312827956) (lf 1368199) (lf 1368199)) (lf 1450157) (lf 139103322218715) (lf 1148555359906676926)) (node (node (lf 98966516703364) (lf 16107823216) (lf 98966516703364) (lf 98966516703364)) (lf 69823216705567) (lf 55531981545509) (lf 3522861)) (node (lf 53328528793629) (lf 118760544960648) (lf 132507057823917) (lf 3457381)) (node (lf 11208532105) (lf 1744981) (lf 811059) (lf 14362001415))) (node (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 12282405043) (lf 9298167940976408625308) (lf 9482770506747171700960)) (node (node (lf 10330320810210796666888) (lf 125358687682646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 140200551833775) (lf 13208364209366475784230) (lf 3350935)) (node (lf 11208532131) (lf 1925339) (lf 69826572574827) (lf 3309935)) (node (lf 129205167038635) (lf 1540278906820018198) (lf 17181909208) (lf 12080021528))) (node (node (node (lf 1695919) (lf 131953878499386) (lf 1695919) (lf 1695919)) (lf 3691405335) (lf 140202699579551) (lf 3547567)) (node (node (lf 10478164982626875818004) (lf 139653278580836) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1630403) (lf 16040960235) (lf 3342667)) (node (lf 55528894275589) (lf 647239) (lf 9372026984762365821102) (lf 3506553)) (node (lf 1062946280693907620) (lf 16711885013) (lf 17114816731) (lf 98966515908636))))))
set_option maxRecDepth 524288 in
private def p2401419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a22569c25f04e92b4613a85cf07a52b3e39f84c2959b10bc1e14acb864e29c427284b506c12b262dc83c2958f0f0c562c71b0e6e1e443074ac38c262b0652683c2957f0fdc2ed4abd87f2177255dc73d09812ae6306897f0b3d28960d7898a8d83090c512423384661b0403949e9828a125239fc9e90e7d2ade32d85da8d33274c34c4ab58a36183254eca9b109d1a6e14c89108cff19fc34d468b8d1601ca4d1c5f51346176448849a38bea2a7442788a70fb2268a559c4a709b12ac605d8272955f06dc145493d852e244248ec93d0b9217d445387d9123927362ea89cd14bd2ab60ca827095570c8427446f98df20d32553c5c904e126c61d583c0927b17d4553899112211db625383ab078a24f438987970ed913164d884c4891f11842474aa98c9e189a553c5f5153a213a552c5c509952a8e05883c495430c442644a9f849216d254ec5f515370a643fe4a99899e061c54bc197001d1bee0d7828a8cd70d3433586fa952b171c18783f1079d2a4e10f816703cd2a4618c84cc951f12bc4d94a1f8bc6119c217862f142e183a39dc73b0f12130c2db860c943b28743108373143d2a3632c85d894ef110453b4a8b8f2e1c72544c265058e0ab2543c3770a0a0d82542c41501e92a0e27a851b15031754492860c94ff065c0e34a7d825a29ee04b808094f30c6c1e74a7787720f5253ac4af13c129ce0cb831d099929c623883bb07c929be0cb84cc92af255c36a4a6d8f2a1e5c3614a6b8a5e29a625884c894cf15c4532c1b709cd27e62fa89f8847b093411e808094c70e8c04046f5812e087404046638cc61bd41a64a618ac2119c3184a5f894e130a52ec3930b3d296e2f1860c94b30944136893b0c19295e3bd878c943b189c31185310a82287252ac3ab07b9294e0d081b71206294625384da949f17bc1504a4d8f1a292e3bd8716945708fc5154a498b76183a51dc1db147528b60ed8a2c948f0c542644a458ac2165a521c5c50c49261e322898694830c9c1f64a3f8966132a51ec6f7069928ee16c82aa947319043114a3784be09ca51ac25104d928ce2fd86010cbd28c6365826c945f099c0074a2d81de0202515c18303851a0634086d5054528a60ee82b093af0b244eb4a2788ce18ba503c127055a0ac40958a06944b08d40404a2385b60a32510c4010bb9287e2fb8a1d8bf20d8250dc2d105d128664c887fa942f25e43c34a1585aa0b5c0404a138392057c0e54a11885e12524c8c64f0bb11d164c88744941f0b1c1464a0d83ba07fa505c23b039125564aa826c941309a40074a0784420202502c5490995280e0c482708d4f1e2c3534a01895e13324ffc1010a1e108430f49fd8ece19de33b87790ba927ee1ba83730c3d27e62b8863893ef17d430f46ef8eba1bba4fac601056527ce19383e893e3178c293860c93df10ec4f6c5e90c1d27ae14a87e093d31dac3c749e7847e06340e549e587fe17724f1c2f302560baa4f0c3150999277e25384f1098919e633c873e93bb0b4c31c49db852a216a4ecc25f04e1275e165808093ab06cc167829093a71cdc3c849d18e7619ce33987770ba9086e10d812b01011b1e11c81b3039119e613686790d8d273e1c2838706811aae33f86aa939b248c39d49cb847202024e4c765138f1e2c39d49c5830a09c24e1c2cd055927061318270937f19cc3988494937b150c31049bb8cee1cca4dcc437020126de259800e936b0eac1e249b3864e13a234ec7850d3926c62de83c4935f08fc124882a935b08fc0c681c29357152431049a984c209c2446c88d001d269e32785de90df172c1e7473d8ef61cf23d9c86f0f66003a4d2c19504f1268e2e4891c8d53040435489a18cee1c5c1e4499f909a193c425499d849216ca4cdc62b133325e439749978b9a13324cac13301e9264e1f985da93231e5c3b1498f8ac615744c6c073069a1a2c3c286f693170a2c147813501a90f2e2e583cb099926262298622930f17d431047358e6e1cd24c2c49113071e243c5873093030edc1f4497f926e1d924bec9790ec51d263bd874892f70c741ea49798f2e1e5248ec91d04e125de3bd879a92eb097c14649738bf617424b8c77b0ef125be3a284da92db12bc273496b92661dd24b4c12f01a5259e23386810e3a0f724b2c4670921058e0b1800e92c7114c31246cf8f361dec367496184be06dc14584e909d612d4114857e92bf0f744aec79b12b71dec39046cb8cfe1b2a4acc3b707c9255e3cb878692ab19ec364495382e2072a4a8c76d0b85253e1d5843b07851a0e03980470d121e0c341494d817609da4a5c6f30ce301cc3388692929310dc248494780c2026a4a2c1670375250e0a781550101250612481c4927f0c141e2493d8756170a49dc6c50f1919ee33d871a9273081c101816103cd24de3c58788926b1ce4499c7970e891b363cb86cc82cb059425c4931820203fc02a80e501c624be00180730cca1e1434546698006199e3348666925b1dac39f492b8f161c52494c003069a199c3b986f88d8b19dc36243a5874a092c2d9466f800619c433749278bd21832492c78912471e2c3bb46c18d121e0c3604921831a09c2153c2a70405247e133828c923b06140c9800e923706dc0e4435d86ba003a48cc1a70ac6136a48bc38f086a125248ac4f310c9240618a83ce91ef240447b84f311f1240627a84f11201) (q (ReplayFast.packedGroup 6 0x280e1318a02874f0e141d340d5807a0352069c03d01a5251610f89448afb0e2c2be41bb807e06ea241c38909050ef618083bc8af70e2c2bd457f871615fa2c0c38b0b010596181816489730c0c25c448587121212240c38909010ca617f83288b070e2c2c14a8584462bea084c109150925a601e896896630b4c32582f08ef3158452847158ef21ddc3bd878b0f1a1c54597cac90c1d2cb614c87da9247248c2ea4b2b864e1392584c3ab01960f72347c68f00e52b2e300863e897f12fc55146658cca000a4bbc0490385248e2b0877912ee18b236dc6e10db51b563cb86d48437025c10d47898f12248c57f49518f2e2542543c1dd05551a7e30182aa8ccf03ac00186670d3d1bde1a6856b0dee1e143ad416392f21dd2086c163021a0e9252bc7790bc6295a504c2471649274e23083e4874b0a643ee410d963e043411f83a48f2b034414647178b9218ea209c413081e18ea22ec37706f2080a1d2c3a50c120efc22e845a89371724145445d85d2126c17543a5858e0b4c15a8609077e117422d842114121e1c3c4878d0f2e1e2c3bd87950eee1c5c54d85e30c5a156c54383a50baa0a643ed87f7016a13d41e189d30fe50e9632e83a4950f2c9414c87a4945f063c0e1410d963e043411f815305d2054c21082b505322a1c12885e913da1e1c3cb86d505460a8407081cd159601845174acb8bd2043c10181fd0146143c0b88a58950f0b1c3f14a2f8fd61e9459245a984ca180c0ef82aa821b08fc08642af960a182a086c2990f4a0abc2c28609077e2b2c5848b1f0ba616a417482eb021a05440a6865f010206cc14585c9145e063c10381fd150e088c207863e855f08fc58f82af0e5b00ec01f81c8855f18241df8299055e2b2c58484210b520ba40a8814d0fc61fdc04089ed03661e243c587770e5a17543fa81c509e206443f945a98c120efc14c82af1596174c16982cf164a054403082f30cbe286c1b685a908ae0d7c49c42af858e0ba43d282ae9653180c27f8638924b249430946ad847e0bca157c15102160aba0a5c07302961a243c186ac962301dc03a82e2945b24943074a09884227b4363888487d70c9c1f5445d869e0d5c22e468f8eba1a3a157c45b15962824083814d0102076c154c2af0b920aa236fc24502a21b7a504cb0908b62824516837708ad28b65658b0908b6282422b8379021e28b41014a09882a2c0c087806314112c0e209841505592b2e1a7835708ad251e43c888508ce21da36fc3a3128d125e24b86de9533063c0e5431f85fa0c7a54bc5710b6525be3cb896e94e303e422e4a1b809a026a363c5e30c1d141e3bc877b0f1a18520b1c29902c61b1c28349eb87560f0a4b3c38b070e13aa363c6c708421de43bd878d0c1e178c3fe46c78ffa1b1c1cf865d0842178c30787870f2e1e5412485b30ab618b415a82ea8d8f1fac3d287e7077e182422d82950baa1f84124872d0fea13c43f989eb0d8e259a4f5c14d1435259e124808115ea01340d78a9703951cb6124891b036e01340258a2f164a0a2a363c2cf0d8e01340258081145e2b6236fc5b30b6a0ddc27f83608d27259c3c345078532141c3fb458d856a156c31645078842148430a878d0ef61c5c3c4878b0eee1cc43c387970f2a058c14c81e9077e18242838b0916061a4c36f83ab0baa0f0457583050e5a1ff42f184670c561634246472d8f8a23ac2578a988dbf108414c86df0d251c76208840f07c91b7e29086150f121e2c3bb82950fde1f8457581b7151e1fca349c5210c2a1e243c587771621141e0b18299090e108429086150f121e2c3b287870f2e1e543fe87a30fd2178c38e87ef0d26141c3fa46938ac213cc315862d0b2e16640928089045e01cc34986df0e5a1c3c23683470729141e1fa87eb0fce0c9c5388b2715960d8428384e9036e27aa593c37306da0ce238ec5210c2a1e243c587770bc61e1c3cb87950e3a0eac2ea8aeb052a13cc3f987e10fea12bc0db84e709d2156c190862d07be0ad40628290964b0b441678080928700fc02084ea892f0bf417f833882c7058c14c8b1f0c9a1e943f582d3092e18ec2e4828b0366250c1764497892e11e41788b23848e272a284c63d0c760e2c2e48509051606dc2be4b21848e0bca58fc29913d52c765458774963714bc25884ca9633192c58bc24905e52c561c583850b65058e0b182990c96092414a87e116270b4c17541638c120efc0f48b031612108414c87f70a4218543c4878d0f161dec3bb8717052a1f841698aeb0fe61e944e983c1060a13440cb8163051606dc588c7f515ff13cc2ea49d3875617543f784f315fe1fd238dc71b13a61852587c60f0b720f02586c3ab07bd1cee293852111f119ce339873a96170c642684b0986a20d6c22b4b078c2a2c16339878896070ddc2aa835f08ad117e25784e488b7117c1a9845a9603012c53f4aff836e2a3a52bca570c1d2bf625784b10b052bee28581e295f3065c2654af7830607740fe4af584962bce02681c895e30ec423183da95df1e343054aed8bc618ba330c7830cc2000a373c7730dcd2bae27a85d48d5f052c37287850d5d2ba62b884e4937712dc2e8472193761c824dfc9bf0f112b9e149886a95cb08fc1754ae38bd22b8621b860e8dff1bfc1a64adf84c209da56ec50f0c492b6e1db83f107a12b660d9828a95af2b145664ad58c06) (ReplayFast.packedGroup 6 0x2f4e12f828a941f09945074bd186461bb437c494b92960c8a5e7c12901a52f362e684e487670ec41d989289797099c17e468586161b943424bc9862a13342e583d2978f281c0cd82790b9a098c267802d0f652f16315897d0b2d2f0e52d8bc192fe16625dfc92d0f1e18325dec4670c552d16545897907b62d1431549a1815a10ec4d089ee977709141794bb98f1a292c21789eb014609ca5dbc4c10b7a0f024cdc99b09192ed61d5842f0c161e1c3c687911516292c39a83c301ae02c442749978336265c5034bb3900202dc3ae4bb1885e26843054baf84c61da25d6c3930292284209ec0e3027a03fa4c7c59f0b320e4c1c7898e81af10bc1d58467159a0f7406b8490975719242ec4ba9964a0bb215cc2b9056e19d25d3c0e7023926864d0878c8eb71d6c2b54ba5816e1e0a5d1c25b09561c0a12ec25d075e1c0a5d0c19b099d22e61c1837f094a12bc26c88b896bf1c945bc8b5f13192e7e25b81b909cd1d6615d862c8a5b14b41a68758973b157c3164b9b901e02dc3b84b9986fa0e042464b9785f20bd41e04b9586fa0e0c2cb4897895e132a3e3c8b5112e1f1c4c64b93877617425c8c55d09b12d6e1798b5b05d92e3e25984ce971b095c1514b8b8dc61ba42374b5d96a62d7428e87249713097c5c3c2d305192e16463800d00121dba443c5f90bee1fac0048886970714ec30f4b818a8615345bfc8bf001a00240074b7d8bee17e444c4b7b9032153429c889896f30b0c160868a910f1fac2fb85f9110d2dde0a38494928b167c4a283930d152dd605b876a96e72d8c12b885296e3108c2484b6f86fa0e0c2ce4b6d86ce0d941e4442b86020c0c2e8440d8c8a2322202c3ad01ce10ac202840c96d70be417a83c496d319144274b678a921892202c3ad080a0f0a08ec3ad08461194206411b823604743174b6587060e043154b6385f20bec4a84b4d8bde11ac5a649458b3e16641c7894496c317bc15e8b5f8aca18b25aecb53098e0c1c3924a439486133a018c1010792013c182803096b70b4411e4b5984be262a5abc2b505d12d562b0862a8e1b0e5438686b896a7144425484c296a30eb421183c2969f157c2888598969b0afc3174b4b9186189c31185310a8217e441c4b4992fa16620f8c5f70a6a189202cc1f303e201640eb86630d0d2d1e17982ed05a21b025a2c3210ab613925a1c3970cc61c1a5a0c5470a6a226641e8898967f13fc2be4b3d85160a3c09a80d49677216400680090eb92ce64958b34966f27242cc4b35815a10c41e14b338bde289a52cc19d152128f619684c8943b17bc4974a07833609c24fac4e509d2089c2bf49c38c5625741ed421d843a15f24a2c55f0e4924be2b0862c914f19d4376832490ab002442a48a58a86189a41cc00910712286232846b131922761d783c2913720f431386230a6215042fc8899801a00243ab4895816e1da2448c2630edd22361c7898c91130c9c27285cb07c9221e006876a90ab00343d94839801a1da240fc1cf125d201611f82e88fcf077434f800c8f9f12c42e847cd84ca0b6c4fa47c984d20d6a3e0c37706ea0f523dbc26505b61ed630082aa8137012404d47a98c02270a3d3c9d7010203bc154479784d20ac23c5c5c707a51e162e783d480fb17a452c407980f201f2007c7cf001d1dc63e287708edf1f5c3b7476b8f4a1daa3b4c7d30ed11d763d8875c8eaf1eb43ab47838f7a22323aac7c10ea91d4e3e687528ea31e9c3a8474f8f921d3a3a5c7d90e951cde3d4873686c31ee41b047278f6e1c9a17fc04105fd1dee1148a068ee700fc4a24329870e0ca2395c7b90e550c961bf832486470dfc191432585ee0c92191c2f706450d863da8360801b00341b0400980120d82007c89d001d1dc644a800e8edf2294007476b8fce003a3b4c8a1001d1d7642a800e8eaf20e400747559122003a3a9c89b001d1d46402800e8e9f2264007474b914e003a39bc81f001d1cae444800e8e4f221c007435b86b6003a17fc2ff001d0c06180800e86a30d4400742fd85fa003a181c303001d0d36395834c80e71cac03940038e56000a351c72b0d451c36395870c8de31cac378470b8eba1c2a369c7730da51bb63b986ec8e4b1e1451e46658f0a1992372c7850dc919f63c1867c8d6f1e0c35b46e98f061c9a370c7830dd10576370815c803b1b8400e46bf8dc21afa2e1c77b0b8519b63bd866c8e071e2c38146b18f161ac2346c78b0d191b5e3c586d68d231cdc34847238e6e1c8a359c76b0d651a263b586888e231dac3b447058ed61d2a380c7970e0110363cb840c8b871dc42e147038ede170a27ec75309f91c063a784fc8dfb1d5c27e46b38eaa13f2358c75109f91036392840c876b1c441da436b8e060daa348c70506d51a36380836a869b1bf41a6415d8d660572344c6b102b901ce34880728cfb1a2403946758d1a01ca00ec67d003919b633a801c800719b40014a078c6a13fc2d0857e892f2c5424b46f787061bda4dbc2fd143901f603e8a068d070c0c4db403380661a0a57ec2650519297e2788a5e9477099451d41a9806e06a20d5c03703550ed617c83b4872f0df41cb430d85ea0c322b5c3830ad511be1c0846e88db0e04236430b85ea0c2a023c033008d0c9601c8324864700e4191439586fa0e52067c035019d2bee1c58afc95970b6c56546f587161bd253ec38914f9))) (q (ReplayFast.packedGroup 6 0x1dba635c65b045a072c0e28c5318d631b25dac83f10862104422851b176931ae2f1862913ca06bc0d88abd18de31c441f8843108e10bc5da84670ac231aa638c29310b630bc42f4c6f90ba0a4c4204c6d8cb616144f2804b007e1d5c17f87830ee20bf41a88c2f074e1d541fc833898d7164c4cd4c2f8bc618a46128bb50e26162c6174c69845a072c02581c50bb21924634884f052621ac0d7874a98d309c40b4874a98cf0e2c1c4863698cb020450a82f1025a18ea34cc69901bd318e43282931091318627f858298bf10dc0a2898498bb24dc4f84c5b9772182a62cc4670ac2315c3a687490e461e6c5d483dc850b095c15d828498af129c27784da956f2adc32c83a698a701340e54c51911a163c3804c4f825e0352560c025063d292613685c11582292251ec6c90d8a19ec3c68b2e8ef712bc27484e70ef628f253fc26705fd169e27484eb0b4e313a049c1c50126071a1f1c1b70ba617642ee83e3157a250c628828b0b9a093c133826509d20bfc1fb8321066a279451081c7039205c40c785a70c9e192453f8c53101a1f6c407880b0ffe205c40a8467016210bc5fb4c5398a6315c4278819108a20fc4cf87df109221042f7851f1769315e62a826d0d921b1433d878d15c62364473843113d5315605a80ab0fd9314e3f8882711e623ac42188ef0156147c03e4c518bba250c2ec81b704523144274833505ca0722628c5d9036e1384627803b0b4e07224a1c1b709ce250c2e6898a95c3178c5704c4f8b9a12d414586350afd25862578197030e0bfc274403b807606dc4b384eb09d217142e684b7051e0a2c21581350452012404043e38bba17640db896704be0a3c145803d026a313c1f184eb09d218d411485c5096e2584040842b047a012448d4c4f836e097c59e4c4d84c20ab2625c6531339312646185350a8e20e253dc12714f5311e46185410a6220e2622c32709d5310e0c589c098832b243054b138c962c4a2f2c5e50a2a18321e2c3c5187f16f42604c3d884e11942484acf8fc60fdc14c888093f32b3c4f849bf8bea21dc4fc823d05aa26fa61cc661183b1b8c1854c178af2083616a86388413083410484da82ef05dc3344bfd88aa2f1e2a0862494c705445314abf8ada12d45954a63829a02024dfca9710ee298a4a3c2d305da0bac38b86f4910b103c2098bfd0c6d21de2b88637027218e2401c04d06790fde1fb8bab11091a5e4df861487ef264444185e30fc60fdc11f82490bb2207443f865b0a4221e430687870f1a1e445458a4b0e6a279443a80d7182d0fde2ee8803056a0ba460e88510fc6200c43b87311322220c2f189470c1a1e3452585d90cb621e432c887f0d2e0b041618281052620d4438813b13ca21d461c83f7175a037c0098032928f307442887e30526251c41a4877983a21443f18293106a26444418937157d200e40189911106178c11f82490bb2207443f85210c1a24dc3cc865b0c522644441887715d9200e60e88510fc60a4c41a89911106200c55fca5b128f2f1c546887e90073074428899111061f8c14988350f0e1e344bc8a4b15da17744a388790cb62afc40149478c52121c1fc894690ef2af44a3480387fa21dc40188749877157c4464b4989de2d2239fc73f14b5200e61c83ab1322220c4f58acd087621e4401865b02a60bca61cc0a3186f2b4413c4c35885e12424ccc62f13321242619c0a7015e1992618c0a50cd12d264978561169130be4bc8bbc985b2a2c58647218bce2bc4390860e985712bc25981ba8e4324dc38f44698e421232231c46908c6263260ecc1d0bb11c5e094812d0e2d303e0a8814d164a303a4dac5210c290fde4c88883136a0f2443b842f07ee21e2614c565184f157c4c64ad7875610bc56b4c25875602c45664985930a183a611c0210056071a60fc025005e071a60ec649110a196c43c87e31322220c60b865910fe0f5c4a38c1f183a264444185e315da2ef415a855b0ac20a2c43e85cd09cd30860c881c4983f26444418649110a178c32d88790cb221fc60b87e3036e21f42b08bbd183b1e643cf892b0e461cd406b89e510e9306e0a28948978f2644441850f0a42146c40e8bc710f530660ca84ca982f2af443b4c15942e296a4c1c60b13061232390c72107b5304e277856115651de6277877898232b4c0b884c30e7e18524aecbbd12ba0f8238bc7170519303e36082ea87d30fa41f2813701a5257e145828f056a03144af8630981b0fe41944c058bd63012605c3ab07b530261db83ce980f158449786310bd62282602c5ed1319300e25a85d0980317b4315488d872622325ffc5f90882188a2ebc3ff0bad2fbe233848c8e8b1d1426c4be790e62fbc298854117ce2fc442a4bfd85aa15f25d4c5b91779272e5fd8ba9164a05344e582ea97f705445904bf98bee18825fbc3ab07860f6c5fac92b0e3d2fce18e802b09a11ece05e87b297e317e43114bef8c42189c2fb8be697db0edc2e84beb84c628925f3c87308822f9a4dbc53b0c4226dc2e284c895a3064c0c287b292ff09d4568826312fd2fa625784e897cf113c42a4be584ee173413184cf12ff0c7417e46118c2225fc2cd4be390a217a44344be18b861e325efc0ad08762b044f74bdd844a089c31c4bdb87560ebc26e86650dd60c8a5ecc21f17b12a1e1348a8697b3059c0f14bd7831a26a25eac02b0181) (q (ReplayFast.packedGroup 6 0x203c5ac89c50ee11efe06c888f0f7e22b45d9880d17ea0fdc4d4818503261d525fac145085e178c15d89ef17be26643c38791075a11ac4bc873516c218b45d68917184d2ece5ac8755138b098c4e24b59816e23e206cc46701b12c2655e8a6113ca17642ee8ca308022ee44c888e708ce323458489a912b60fdc3cd8ac585762cca530c99110d1273e28d8bc28e3702b421d871b0785267e056843b158d260e2fd8c4c925b20ac131875d176623e60c98278905709c413981851765037606e85d88e7f108431140dd8cb21cfa06cc3ab01b2037406d8bf515991cfe32d8c7918ea32b42f1858b0fee20ac4d483f713ca235463b873f05762192415c1850326003a3a0c7d7016e2fac3b7473f98fe2b4a06cc42f01b11cee3de8beb1749162e55e899e82d32af442e412582d2176439d8125157a162c4cf819511f231d439f860919590366248872f0e622a2c4958a5501b227aa39fc9e5031a17742008c7904be196446a882b121610bc62d471986ea0c7a351cc5d0f31162e092873b0bba100455e8169032a1764116872d0076162c35146dd8756119c53085610342257a351c25f0c92193c5ac8bb9122623f44738905034229822c5c22d0bb21cec09285dd08022af40b48195030a279439681710c922d640d0858b11fe23ac468898311bd162e324822d007617742008abd04be279436e858b11b6233c53088cc8b17162c217843b173628da2c5c4ef094e146c351858a8dbb19241168907181a23b44c188e08d47028c60841258e761764641812502d1162e28d8c870e821cf4162c67b0f1a3102092c58b045a2b140af89e502e2196c38c85e3125a158464b812501620b144688abd032223344128bbd0a423052162c51b0e7e321a092c22d192e15842f189e502e2049451a86c30d8a25e43c68bbd13da10bc55e88cc824b05c4617822d192e279413d872d07ee0994145828d037e06cc0628125058a32644e783f918e50b164058c71157a2032092c5610bc6051421b860f0f0e1e4c4bc86cb0d5624bc315826d01fe082c092846504aa03b416286a30db9325e2f189e50e5a05c445988cf016230bc64b807d07ee099414581b31932203c21d860f0f1a292c55e89eb11b9326653182e8992f148428d8827032223aa617c5e3056a0b1c49783f7192e1e82496c22d0e32196c606892d007623b2606c9e50076234a496c171016210bc6178c9907ee0994163828b036e2af447047198cb619244f288db11ea1c6401d89068e3310bc38c8c25157a23a238cc1710e32292c496878d190e23fc0c889b51061057e0af864f0c92244a530c56118ae31643a480c50f360a3415a8a60807717740db81c9066a00ea0afc9e519461cb4327865b118e2ee40af8905036e0724011804d164a28c614582670edd057e058872d02e230340af82b5058e0fdc1288a31143930362b084d304ce09942ee8abd0ede0fdc60688e7005e012c0cb818f0bde0cf423388fd105e0e34277851f1789057e2b08171051606840af876f032e063c47e882f18ae147c3a389c719092b1663a8ac5195b1964327890a958b162c32d8ac491f3196447c4ac593ca31ac63c842f0bc605c4562842f01622b34655c5c1195328f41364a3194621e82638c467184a2fd65fa8a54933f1964471458b8b161964424458b8ba6267c2c58649109d162e4f2883f0cb6210c217858b157a210239dcc830e7617643248ae70cb2318c32d8c9b0ba631c44cf85dd07fe0fe464e898318dd31c6641873b0bb21924573865918c6196c327829310d217741ff83f918e231ba573cae7109d329e3cc89370c152ade19f8339009a2ada652c9e510b51cee39d81691943064c0c28ca09947193c46c4ca18bba0ffc3c14c9f85fa0f3a39dc5dd02d21764641840107f21cec3278c8a9773193c479473b831a06540c981850eaa1dc43248659193e0fdc13082731772028c2178ad70c2a178c39d8830993f10bc2f48ad701ba2614233874a993b216c149883e9937210c149885e993328f451a4bfb97f60bac15a82cd13ae232c4578c771165325e3658a34992b0b1c1754c93875602b421d8527158532462f18c5f88ce317a62dc5e30a4e316a647c42f0d8d2ce659c871e991b21a4149884d191706140c9876e99130b542ba86389907320c5d587fc990f146c642c4a709de130a641c5d91906193c3fd4c8393ca1fb42ec85dd08020fe43f887ef085e162c640c6590fed31f62338a8b12f229541408a2698f7143c2da416982d217622c5c5e308ce162a0b4c169151a1fdc55e87ef0bba0ffc20087ed0fe2192432787fd0ff6260e2f18467085e162e63d8bbd0b1e162c4c14c7b8f321e7c49b87350c16164c24646cf93ca1fb20b4c1690bb21b3c63ac6490cb22432367c5d9045a072c2ee8401157a05a402581c5034231d42f18c7918fa26a432c83f711c61b3c63d4c7f81462b5a63ec5d90cb221241498c7b90ca06bc0074c798cb223ba63bc5e308ce10bc51389990f32037449589ea98d7196446a4c69919e23644058467086e26620b4cc69045a072c02581c518ea31ac2ec85dd157a196c19b833502d209c2367c0cb05760a143678a2682d318a42c2803f0342173412f8169099a1dc41ae87550e9e1d744fa80cb18b21d4a63ac99118da09c40b4876e98d731ac2ec4c73916622ac61788ae98db21341498869035e) (ReplayFast.packedGroup 6 0x95628d84a709ba1d1c3a689370e4618342dc83de838f146c5df8c8682d3071401181c881bb099c51240d984ce1bea01dc991007603645d58a2111e903662ee80d913ca037412a803b07f22eac46d88e9122617646128a4b0e661e343898933075610bc05887d9119631d44f683f704ca1dec163828b102e0f8c0d081450e36241c56b8a110b6e16242c884da824b17a456140dd81ba00ec5d5884e81b300ec12a80dd17562b9a01dc0d901ba00ec2f181c681b300ec2f18255052604944f2816901b22884129c99111e505a64c888d8824b00ec2f18a6081b3095401d85e30bde0fdc55e85b904ca0b1c4c8828d0fae231c47380c50ef6119c52a8b39102900ee12a80dd00760494129829302d20a4c4f28c9d01b22982129c25501ba049401d8abd18de094c4f2883e84a703640e3c991109905ce02583190679057e6558ac6824b176401d825501ba04943a087a502e6264432c81c704a619644c884bf02be0712129c9910cb2071c396842f01b2183c3c68a4b04a602c419a83c902e20c140e281af0eaa0bfc1a883f9156d094e129883d02f206bc3ab41c78096256c0e581c902e206dc0af842f0c1e1e3439e83351092211c643884482bf21340af890a82e719644c8823f04720b940b982471322121c0e380d904a60a2c01f81af03820bfc1a882fd074e0cf2129c267157a1d520e3cc6d146105ce4f28005009605cc426890b105e09440588abd11ce0eac0e3828b036e06f421c83290632134419e84cd0a020dbc2aa41c788ce17340e3826d0d8625e45a28bbd0ac224120e3c5cd02e205ec54888fc82e7174c06c858b085e183c3c8873517321e1c4bc893301b2012c13d8bad02e615845a68b61053a09440588253158e05c42de81c70342137c01c894a853b1eac14e86d30ce905ce025801102e6211c42081b7064e169a0b9c42f0c1e1e4439a8bad17321e345258b970f0e25e412880b104a62b1c0b883af038e2d345b081b70f9620a433a81730cd11e964c889e511b231ac3d28267157a1e0c46687bd047e20942908a5b0f0e25e45de855b0ac2250c46947bd93ca31ac4c888d9181a256c2b0880d11a11e964c889e518d622ac3de88d90f4a0ad41728b25181a314c330892f11a21e640c88937104a148452d47a59322279445587bd11b20a2c0db81b311a6158455e88cd0f4a2ef45318799126e296c290880510491d061fb8abd0e811efe1238c528f4b23644668c5f10151d0613282c7051a313c14581af03660aa456a81e3047e1b7617486cf8252035225fc99118d910e621c88d911aa234433088d2887310e448588e711fa1b744824439890e18a425f80b1087112fe5da884888732b5c47188df0cc2238219ac25104a702c42178ca882f31cb414581c900fb0134592403b84a6279412a80dd02f2288442187c5116623b41f1877b13220fdc47985dd007631e42ec403b93ca233c1fc88dd075606dc03e88eb095e00ec19a8961038d01f612880b10a36296c03e87870f1a254452584be84a7095406e8a21193505e612a80dd024a288442188cf0f8a224c45988b10f86264447986cf11d62af454685d911ba23bc1d587410ef60fdc0bc8827047e30844ad81af0ee105e60588ac7085210e42908a5b00fa1e340bc8a4b04a62a8a3bdc265058e0a3414581b3035e326411f824701021e9c0978ad503c51b3e4c888f3094e273c05888b30f8a31e447785df04920fe446e83ab0d9e254438989eb0876272c40746cf91ba0eac3e2825107ee267c5fd880e8cc3158428d84ef0d9e166415a8763051624cc0d08c5684ab1efc3d28bab0ffa09543f98a8d0fee19844f287ed0ef617bc1fb8265157a1fbc36e87f5036e262a3bdc7f70fe61dec3fa81b713ca1fb455e87ef08ce0eac48f855b1285247e4af89c30b9a2aaa3bdc9e50fda129c2b08abd0fde0eac5de86dd0f32093c38146618fc22eac3fe8abd0bb2193c3fd89e512ea1fb43c38c8e84ab176464086610fc229bc5d587fd13ca1fb448f8abd0fde0eac2ee85d908ce1dec0db87f50ac22ef43cc893704a929be2e682670ed6287e18c8a6e8ef7257c14585610ef61fd248fc5e3143119863308abd049208fc3fb87dd14322eac3fe852114b625d43c3466197561ff44f287ed123e1e1c12acc8f1431094e18686e30cc612b42e1825504a6198248fcabd13ca1fb44ad8bab0ffa1fbc2338a8b12f225d452a87e1018a26443fd8aed056a247c3b549758fde2eac3fe89e513221fb43fd85e318f9256e025819703951cee1b783a6866b0cd40e084e881bb1cec50c873b01ba1efe51087f08d9f178c28d8b4881bb1cec5d587fd157a1fbc06e86cf08ce1efc4ad8a55018a287c15a828112ea1f823dfc42f08ce178c3c687330f36182c246858917791cee2ec89e50e76193c5d58bf512251d0646e88cf1772203c1d5899e8e771efc4c885dd0802279455e89d9146e064c06089d9030a28dc07c873b0e822ecc06c8b9a8f7f1efc6088bab1322244a608c7bf13ca2fd655e8bab11d2236c1d58b09135209c413c83f704c62f7c3a580b7102d2c260c281930e951efe55e8b090f7e2174510885f01b232924e7c56110191efe58485e30c122af43df8ca113520fdc15d8a2113ca23344e7827904e2098c5d249cf9016233c0a28c68901b13bc4e747bf96122af406e8a210bc61efc46e83ab133e)))) (q (q (ReplayFast.packedGroup 6 0x2a822bdc53d154101e603a80788a9302ec5d245118a722e02245c6531149122643988548653230c41c404180820ca21fbc3f71101109e1d683af0cde1bcc37f83231721082618a83d282df14e431040dd8b263142039c9c516b21d2a012c2c9056205840f1401b8f8a00ec00d829900e623ec0128881058e037406c82d9084d03763e2803b00360a6403988fb0fa6121c2c288e508ce0372012c03b00360a643e2807311f61f4c243858502de009406ec20906520374105c187041503763e987bf091203743b44489863205cc39d84d081b72c043b440258076006c14c87c500e623ec24380db004a06cc0d7842784160a1e46187d30f7e20343b485cd152105be00d803b05321f1403988fb090e119c47280db004a06bc0b7820b832e1da20b7c03b0f8a121c00d829900e623ec23388e501b600940d9846111861f4c3df880d0b9a173c449828907ce0cb426640259206094414f85850c52009413380d9030e12cc15a816f143a07343d081e58db6293a012c8c30fa61da40cb81e5164a0a44068828b01021734105802483cb091c4bb4025832e08e4167822b03860094267850503ca152432f82ea8417065c2c0857b047213fc0e18025099d036e46187d302f103260bd882c80fb0b1c21340738532230c3e9807d0412240c2b084ef09121ce43e5882d047e01cc47280c901ba036c1488b250ed2013451740db8412240c2b084ef09121ce43e5882d00e61f4c06d85c91315036e10489030ac213bc24487390f9620b40398c4f11ca1a942538a89110217bc1288bbd0f321c0c1d489030f9620b43e980dd047e12ec46186dd164a0a1c02685d1038612e40b885010a1a321c101890f009e018431288130842051405581008193158427784890ec61cbc46087d1113e06845298c590e92036c064879b0922124c31586970c6210842f085eb0bda243c446820b15ba1662039c4bb11861f4c03981af14a61d243cd862b0c6217842f782b51102099454485a90ef61e5425c8b9301e91226499897914a618ac31885ef056a2204213c2650515082646187d3036e05e44728209164a013412381c884130a4414580c50b9a099427484e711020c842ad85ef12b905e60db820880fb230c3e988c10fa2119c23588e500fa01cc416817912060826193820909d2091c11c882882f3158427787cb102e1ce439e839312661d9c609822f129501f60d081b7035e240c2b08c570e8e271c3e5882d0ed2012c11f8a9880e708fc46187d300e61da40258a2e80e7036403e8a2a803700ec3e2884b107620dc41e84890036143c213883f00e6211427a851f0a3a14442ea88190eea1ddc11f893312f224ac0bc846702b621046098847041306dc24589b282f320f43d6862b0c6217842dc85ef056a2cd441a82e90ffe28ec531415b88ce11945e840739096143c24485850c5201cc42384f302b62bfc0d081af0eea24cc26d84a515f21d5a00dc48910961eac41b883b0b0a18a400d884500e6211c2798aff0eea1df449989790e22056c2cb859903420e3c1c984db0b6e12b4315862d041622820adcb01107a1eb43ab80d9030e024c59240738f5a06dc2578a8f09ce037403982390afe13fc4b084ca80e7256c3ab401b891220f43d58837107613d400d85d5107e1df43888599045a01cc42381b702f205a4133875680e713d42ea877d0e22165c1c9838f0b321ddc4e3877512f224cc545827b094e315c26c8a5f041206840ad8c0703520ad435c82910de201cc062832308d62952245c5cd036e05e2244c83d0f5a158447688470b9a06dc356401b89ea17543be87110eee271c3ba8979077e20dc41d8597071e122431585b70bd617b426184c10cc6006c60e44898916122448248ed8ab6158453288468d5b0a2c5048178884f121c35687ff028a23b43d6884b11e621144828421084e178431248f3862a291c26884b3032e0c0a213c8f310961eac41b883b090e161421084270c4a17145198b7d106a2a54187884108ce13244228aeb0eea1dfc4bc8735177a2d345b08c3b0925241627a85d50eea1dfc499873509221184233884107e2256419083271826211a117c51f045e166247ec31514d123ce3138621089e2df2476c84b109a178c21b8a8311e6183a356c84b0c5223b442685e30d5a2a0c52d88f3908a1e3418a897109922bfc25788468d5b161432f884d107a1eb43568521181e2062476c7ad08a618942e38b7d152a0c3c06e83d511c302e43ab46ad8b0a213432f85210d5a206246ec31d099e290c2588441089e0022469c5f70a6a1882466c7490f362872458c4a50b7a24fc26648938b9e0a241f648298b9a203240bc51f0f962724522480d964a1e5404047d9858e0a2a16cc26503660b6414547d788aa189a3e5c17b0a3e3212024c2470092072a3e2c03b0f7b1ef4149829910cd1ef6425829710651e960038021184600b40e584cd043212bc0dd474d942e28723a2c4b70362139a3a0c1d70e011cb62f1862c8df700bc3c246d3832602f4569428f851e04d414546978bc618aa27ec55d03ae13f233cc2f305d60b5453145a7875610ec0568ac28b17147c0bd8679190900fe01e803f05211626309878d14961cf45db44df82f609b225fc7450b2d10e60c2819306010fe64958937161d0f8e01e803f051d0b9613c89c504e21734266802d0eb90a760a284370d2d) (q (ReplayFast.packedGroup 6 0x108441185210c160a5c3c6885912e2097c2ea8aad09ea22da303c03b118606043f58357107a0efc2f182a7052e216412f8a83116e065413a8a2501810d5e01d89bf118506064558181115e259c45b8357054e25843f5801b11650d5e1db86290c121ee41ab8359032a26a43038a2f10b2097c2e88275096602f41814a2f8fd628ae01d82971185259e153803b11861ad62f18a82830300ec46185e3054e060445d89cd150622da0c0c2a70076230c57f82a70ac2178c1c283890eea1ddc4bc8937177a22cc1fd89670939000e00186b50301117e1538387071613cc22f4a298ac22f0a512c387070a05ca510caff1175156605d8be4869f0d641ab834f09120e241c58559059a18fa4e9c5210c19009601282ac93a30e241c585f50c7d25de2dc8b5492cf108436348bf949a182a153c38b070a0a9c45f82490b6125861c3838907de2562440c18f12c11e5e0c78027040d196613c89c503261caa32bc18d04f1191e05d8a368a7f27645ea8a368a230e241c589d0854f22fc1ab86590a222204120853f11862c5432b86471166232c3cb8123054d14fe45f865906ae144444089770a7d244e1d483d48a7f14fc45b850f13a6259c45d8241038a05c452f873d0f1a244a4e9c967117613c44e94977917e19641208385071625dc2d949d3950217842f18c6711952746169863c92ef22fc32c853f06ae14444408977107a27443bb89d3142f2164504c2970fd5274e4e988b692ef22fc32c853f116e25dc14a885913a706dc17288ba93a324dc2878bd7124e21ca4bbc777126e22fc32c83570a22220428789138c96244a32cc8bf0cb2230c4bb8359069e194c2ab89bf13a220f222fc45f117527460ca87eb052e276442c497792ee22fa32cc8bf0cb225da4e6c3870716117a4e4c195128126fe14c87ea93670c5419c498f89e227324c5c9d1098525de1248b1492bf054c24f493f89e219de33b878d14b524ee0db89669227296c465489d816e1caa415c29510791e5e55e88ae854f279445542058a3e1f2c2778b3680c30a9c00581dd00c21e5c57b821b030620ac10280ef12251e5e0ee8061113a0aa2153c00b000e0a9c0ee8061001a22743cb491f8f3218b2489c377022523ce499897918262d5419089d28d5b02c43fc40618016001c153806500c21ab244ec0ef1057002c3608af68407080c0fe850f02e2130a3e4c8fb1212146c487454b8bf6262229bc5370a950186005806113ad152e2a5800c8d030c3c22883ce8c8319042fa85458c420ddc31144df84c209ca22bc441089e2cea153c0f10c0a1f2451440a7814e2272086c2cd0f69018e03182a705ce043449d42a780c621643d8814d047a0bac32c8867021b2c7c419891f105501a62d9836f0b5d018e034824505d2018c0348245021a1ec442c89d700c2044c15380f10a8a14cc59d42e589e21752031c06900c620cc122893f05e5018e17280e100d209145ab806285cb01a408681130222009c4ae88f304e1018e0868069091621a45f188510f62216422b8bbb10d6197442f8063014602ec42d842f0d8e2b1c3c385c10d01018e08b806312bd01a6034810d05ca045c04588a1049a284c3ae4371885e0aba172c069049a03e4179865910ce244c4764225885e0f22034c7b110b201a442889d712e901a642c87b108ae21ac03480a3103603e412482f30ca619644348867044a21844f887930d960b94489883285cb094426f422585ca23b2034c10d022e0444034837b06e225dc3d88859047a020417482290b6101a6086811700d2262c42c87b1010208f40868117003e00a417482250385262e086811112ef04c44bac24905d1241e298862688af192c33c8457029a08f2086c10d1066241c415c0f904f2064c415496180c6081a4afc27312bb098c3ae494b8c5e085431541e18c060b240f082aa9127064c3ae445785e60bb41268a14821b043449f8b16821b09ac3f0810d0cb21ef2086c8930f622164531814d047a054c42f87e1020e05441358609084204341aa835f08ae252c42889ed0f0e25e417582b5142a21ac599885d13261ef24a5c9d703c20aa24a1c92b126e3102086c10d1127224c4344907923e20cc483893f8cb22c7c433490782162c5a086c90710b6043449dc5d910cd247e07c8913816e20ae3ae826310552416293817b12091e5e30187969127194c222845511262fe459d490788a2110c59d489386ee224a482c5e9146a24ec30948f383121d72476cb1f1065229630280f105591a7e282869e9143054402e81169127111434ac53116751a3e2988620819f1a3c34a80ce911b178c2f28a5b0c1e1494212898c910b06240cc876e910315142998b848567180c28282b290ab110430f425589de09523f3c2f90fcd0b960ca82e48e7717fc39d415b85ee056a41cc00b17d5156630085fd0bfe1222091c42f0bc6183c3c38979177a2a2c1d5846707b61e3452583c10f221cd4513821514aa048c1c180350922123404386750dda0c941b2867d0e0e15841cb45518aa20d542ac482996ca2d7a06ec37d01b9205e5b7898e8fcf16f45ed477b98ce319239dc35f11091c5e1c18c288be70df444644638702118a202c5f308091bce1c088a082b70e040ad46dd85ea30e2321c643137d0ece17c83b28d5b09a43f342e185c21c5a337c5f3174d164e3258c88823b17b408e4581895e) (ReplayFast.packedGroup 6 0x284a5d2c02f05f92dce4bc894a8d2b150434a489581721daa08fc541110d027e05e876a806f00e401b84dc806b047c04f803490db21b42f78b72807f09c413989c5007e00ac215450d8a1a05b425c487d938a225454a481d8012003421546578cae207228ec92d10650f1e183851d078d195e1fb84f309ea21f432b887a884f0eac213491f8bd6247a27ec51309f92e0632986c08e1f2e643874a8d91262a32534c1b717010e461c183908e43109439044fd8be213f23d2c1970f49229e01c88a69397013453448bb889222ea4aec25f12b922de45b84de8caf12bc4e5403d807a034404040cf905a033c32b4b938a8628aa5c8c1a10ef12e1661686c285f722b41d5837f07060e044e142f585ea0bec2604b81836606f45bb49fb93f60c7a5bbc5b30b6a14c42c14b71847a2d7c0d981c496bf08f4629808096b706bc0e24b4981b21da21e3cc3f078d06260cc81890ed12d1e0ca89a8968b062c0ce800e85ef0bdc17d84d8924713cc4914b3983261d42076c40b075e03b259bc2710e6f06340c281930e6d2cce01d88f0947f062c51f4b2584f22c564e28815962a2052591c8951025033e4168b23102500d601a80ce9647018444a4b15816e1dba587c9c504f2064c0c68736961b09841554b0584be248257cc03b0ff12bde13c8aef830a064c3b548b7938a2dd2387c6710de61c3c45b42118422136a573c3af12a12b7618383c895ab10b41c7849495a711542228a16959b2ff43118621088a2ade2988a16954730144c6871709521ac2532c5ed08ca18ba17cc2f905ea222c55187e48c0b171c302860314c92ace58686eb06492aae6458278953313c45594a95944a09e2547c4310ea1224e1c183810c6108162b082048ec306144494131855604c415843918be615ac37b8761072219c253fc56114fd2a3638b8c050c5904c609880f4941b062450648bb888222ea532c31b07a925ce1308972810b02145324a7f926625e426d85b716a925de4bb83dc94f717540b18b549487290c2ea4a6f862a0cfa4b5c96b0ba929a61d18340877b106c1de4a658112124a531c46516e12986582860e906324343e5883094af06cc0e14a53830a064c3b84a4d8c1e291e2788b0494871cd43bf4a3b8baa13c442248c7807e231c148491f895a159c381891e911f0bdc17c888f08ce0f6a519c03500720f821c5c5411131043e1c58131021d06062188180946325c457546b98de21ae2517c4671815229e1bf88a6945717ec3104a25830a064c3b44a05938a09cc5028270944702f421548cb836e2c044654a21889e285a4b3c2d3007e259a50bc009001a1daa50ac5fd0bfe0032504c43b15dd2816015876893af09342da452f8a7a14bc19449d18bfe11ec31b49cd928e204a4e5c191140926fe18884cc8dd30024006874e8d0f1ba434349b79782183206dc1b701b2036a4b3c6450bea0e124afc6450c45251e2228455065124ee2e681b709d205a453f48dd87a20cb41ea48bb889e22ea465c1b714fe2fa2463c1b30101230e2ff831b09991a061db83f10d0122fe004800d0ea922ee004800d0ee122de1cb848c86370c7418d88b386c222ae00682fc90e7188c2a28441065121661328a22907b15c42d6482b84ce1da21c3c42f070d0e164a389dc80ff0edc1c2406180fe01820bcc07f02f1208e03f8b228a6f01fc29b467980fe19e2406c07f1931202603f8a7a8fd701fc46e47b980fe20323d3c07f13951cae03f8a628c8701fc32146c180fe26da359c07f16b5196603f8b46801301fc004460780fe1b022acc07f0f4d003603f800c8a2301fc592421b80fe086a276c07f142908f603f823c88bf01fc4eb408180fe02021c5c10f022e105407b402d879e00b41e843898882113c1944387917e2b321c2c3f112010d9e46b881308a6243a153c49106ce124a03fc2a700fe14421acc25f155901fe03f803b11850d3e2af86b280ff01fc1a788cb05a6285a1abc39316ed0d3e153807f056a1dd44bc8a0910b20b1c4398a1d127622ea0c0c3ab016a0f0a03fca17054e060446389d111960d3c45d856101b21dd4499807f0342315c45b8387070a05cc395407f854e0d3c45d84f301b21ddc4e3838700fe0d641c2807d0516079c12f872b107a0d5c0b988b686af0a9c25387cb104608fc0c78203003e070a1a7c387071606dc14585cd09d90606303834f030215643f54181869e0604465803b11860e241c588731596216441583570cb222aa1a7c777126e117c459818111962024571834e8ab31ddc49b835711560a9c01d88c30f7217a4541860d116e143c29088230322156414c883c8cb302ec32c489d8bd22a0a303c2a70a2300ec4618aff0baa22ec27a89cd116d117e0c088cb0c9a1fac0c088cb0a2228ac42c43578302232c1a783570f1a25c4153803b118628840c088cb054e00ec461834f06ae1e344b889cd15d622da1abc5e913de2024307818111960e141c48421085e22cc326895e8303181c0c088ab08be1ddc49b86c7087620241ab889d1079117e01d88c30c0e117c2ea41818c0e06041c38385136522be52b85d483030a9c2c2803b0c5218240c083fb0cbd181e4b388b683030d5c41e81810076230c1538607115e22cc4df88b7113b310c44e89a4937f178c4b0c51b09ea0dc2457c357107a181c01d88c30fd6178c15383850712054c179849f047e))) (q (q (ReplayFast.packedGroup 6 0x181a17ec00505f90c0e002830286b700141ad435d800a0d72180c00506010d4600283508ab300142ac4511800a144210dc005043513b600284ec8deb001437a423d800a08f23dbc00514f9117e002845e8d0700143414081800a02020fbc1f705d119e65fe88488c831f045bf854f160625ea23ec295109104ce0028822821b0b3430086290f6e242463a86391652190423e8375026604345f58c1d0aa22a140b08a008267001416687b7121218a463a86010c7231cc1348a3919062a1415481330cf21bd41764a39800a18041668c7318420aa40998a3898430b3460ec1f705d511f600282cd165219043008c730aaa2dfc23e8a398c0e0baa320ca390c82104c5bf47b7859a1edc62e4c1786ee2c0c5bf4bf9852e1fda481c29512111ede31487b717f207dc60b890917fa240c4244c1798ea32525fec2990fed2fe63db82650d3e28565ec807c920709944818bd30d3e2f640fd89d880c720040318864823711ac08d849090070fc41f246c98746200a362c1b709d10b1621d80b50b7609b436486c5058916ee2dd85c11585134e2698c1c843b134c10e450d89a61432111c4d304450b2e50a82ca97d7134c6294bcd98d20b2a533ca6705952cfe2698b3e973f30841654b7797d60b2a595c4d316ed222644482ca8e8b1d141654aaf955e0b2a500ca01059525b64b682ca9197232c16540db81b60b2a49dc93b059520f641e82ca87d70fac165417982f20b2a520ca4105952ba662282ca957f305c165473b89a61cea54bcb2b059527d64fa82ca94eb2afc165487790ee0b2a321c643059527ce5e682ca8b0316041654897912e0b2a4decb9f059526ee54b82ca923726ec16548f795d20b2a3e9ca7505951ea64f982ca836b06d416544e389c60b2a0d8c1b1059506e60dc82ca864f0c9c16545738ae60b2a2bcc579059515de2bb82ca8adb15b416544e189c20b2a25bc4b7059506de0db82ca8ee7134c3b9457d89a615f20ddc4d3037513ae27582ca89cf139c16544e989d20b2a272c4e505951ae626988f68ae315c4165416589a6059225cc4d3097112d625a82ca895f12bc165404189a601022c1c4d30b050f8e48d82ca800b00141f1442984c21ea20d5c42917f9002e19286b9035500160058005052e2fe23d8c14909291eb632989bc800b00143d6800b17f20a641f1c03b0fa500163d8800512ba0f8a641c6010c7218ec6418a8508320aa2641c26908320ab24e9c5e913a5141e28d850715d532062fa82d30c8a18ea630c2c704ca0aaa0bbc67502ee26325a9c437160d05de0bb8b528df305dc37c413f886204fa563c2f305da090c22f48478bce2b1a3fac5fb0c9e188a3ebc1af00f90936176824d05e51d4e2a087d6849b093422f42cb8fea1d4c4238299059530761d180770b6631846074bd5835e3072152c25105490fe61fc87309207098408647538ea60b2e01d89028213098426f89a9059604245ea802490c7050c08047538ea6218c14b87f498ff064c4f4c0bd04f104fe09f8490842f10c44f441f583ea085c0f1403f8bf600fa63cc2f305da0b4441149659496259263bc0f901811d4e12f827104e600ac4e2875292af0a8c4ab860c98e7192431d4b8f83e20c7453b800896e7178c3638b730f0d14de29b8b8e98e3098c0c2894c98df0064186434f8bde075c1a74c6d84a217bc4a84c6b832e0122634c93b155d21ce21b89b487132d2c43985f70711207e2f782a3149e038c072881e947317d451c48ab862e0c3c4554c678f7a31963ef8c5f963e1fe262ec7f7052e21924bbca8b12f225da3acc5ef0eb119ee21d860b0f2202b433d83c894db29b45de4c5b8bd22542440c50f110131660b8817b135e072a4b2c73312c92f865f086128dcf1b9c3844b2f925624dc5974c538c020aac111863898a30e8c2d9462f80c21f72090c2bf0546048431741ef83de1672510c4411441043e22f869e80bb01740874c438316098c13a4c3f8a8e285a107c2bd0542083c3164c3b86a60d7c2a94c398bf6188a1f9c3f3181130be3018130985b0d4c1af855698530f741ed80cd114d309e21b8a6098071cdc4ec4a1598060d84004800d0dd2171417f84f515d22852601c5fd180530960ca81ca945b28b457f4c21836e2abc2e684e88403063c1004bc189de23ea18dc31b178130760c381c490e71a3c4394c1586ee1552461c5c5118530462218b7e82ff05ec0e3417782fe05da01fc265007d2e8e5d1830c929f02b44a74c0f874616d2606c21b01220722603c42d15b921f643e8812903b13cc26d450b8c72188c20985450c4213fc1b042238a16088c2be436186c220725fec3ad0785080602f8200932b0e044ca4a1b8f9a313c42c4a158bfa17fc0048a15001d26561bf8c0b11591c2e11e8a1a883310644ca46a18e161a825b2cb650bc6231212dc25b03a6293a5eac60317a92fee0b889de97a30c445e8411f823e189a5fcc0050ed52fd655788f68e7f17ec39f8490916700b41e7830f11652fae2e584b717712fa612f8a0497cb2d645edc9c50f052f5628282b097a314f426846ff84c22532295c0bd0ed1146629585190dfd2b1e21483ad158d27e60bd89f8978728940494bc18a7a1322442c0bd0ee120be442882e977f02f43b74bb9805a327a5dac26115612ece05e800e8a9309e413882630a9127e629389f8975717ec3124ba7847a) (ReplayFast.packedGroup 6 0x116a049c4a10125127e24f8092893b127404944a38946024a0aac1550125053e0a7809288e311c4049443f887e024a21ec43d01250fbe1f7809287eb0fd404943a18742024a1cfc39f012511de23b809289331264049447988f2024a239c473012511d623a8092873b0e740494447888e024a225c44b01250e661cc8092889b1134049465d8cba024a224c4490125194632880928cb7196c049464d8c9a024a1fec3fd0125054e0a980928cab195404943fb87f6024a407c381070617842fa862b119116062a385808feb0034004872688fb171c2fb85f908f913a619384e88fe327f45ca47e794ce215a3e1c42f17311d1e2108b988803100404946ff87020e0c1be85e317891b9e373899111891b9e2ec89e51152174c37380930c1210bc5cc86490e5e23244bc8b648df3154401d88c0897f146c25384be8dcf196c460458d951624cc1ed85bd0a5915661c0837f0baa2c741ed455185321fa2296c37f07061362195c6f90a590b96198832b07a5001e00380be835b08fc0e240938fe206b459987f101260a64582884284a704a457e41dd832207fa0dcc32707d105762ff85d0812705740dc88430126294c4a041ad80761634478415d82ba1fc401d88f1036e16320aec551014606e4421803b0dce233c04981dd11e2209c12988eb02ba149c27884a710f20b943bb89c70dfe130c4078b9b02e21efc4a08167035a1562172c253007623c417288ea84a706e44218093049215446128aad0042094a0aec82703ba17a42a886e7119e06e4421803b11e223ac293815d0fea05c40c28a5f17361cf4504415d8372210c01d88f109e2077441385270aa2028c37388cf01261f0c0d0815d101e2e6c40f81ad11ea1cac58c415d894e149c2f4843b0dfe162456186130b761d1c18487930fce074c0ba815c8dff24dc495843b188115460dc85508dcf1b9c0ee88270a4e23ac28781b9108628fc37f485f830a06c44a0481f83ba00ec49f88f08dcf228437347f59282024a37fc1b91086065448585cd0dfd1b9e0dc8843110a1b9c40f88ea8dcf06e442187f1007623c43fa878d0e7a1b9c0b888b28dcf00ec4788a5f01261fc43d4858c872b0d9418586e70729024e049817103ba06e4421803b11e223bc4138521032a23ac27a8a830b6e262a049c8a103ba06e4421803b11e223bc41385210fe2240c45d829710be024c48588cf08761c6c2dc8a60812713cc0db8aaf01261442485c88504e922ee0dc8843007623c445d87f0920722840dc8843007623c43f88b9b116722cc45dc25f0b1922ce0dc8275108522962f48a80914306e44218a530372270442147898a421e2430a481f8372210c0ca82750b9a2a44129480984ae316a3fac1dd0c1a17a426f88788faf13c425389f8837306e459947a9836e092457a851117990f2e18a8bc907960f523b8c4af0ba11bfe539825384c61dc20eec1dd04a623c2320c5710c6d18161f887a88b1b0a5c42f41dd83ba217c14b87f08aa3210c529827883bb07744218a5313b1152e2fd8c95058e2a241768239101111f645d88b2863b25ec2e842198a6a23f209ac25b103d034e069813502520bba0fbc45f0559077612988f103730a643f8413185d20ab40778132821f06e44de810d8b1a0a2a04bc2ed043204a404b808080c30774030813081e721fc08680f303ee043c0fd87f512120c74424847d001d0c7618e8c5c88fb07ec3fa8909052a1f5c432431d8bf63184302816113b107de08785050a0631841af87f718c62ac4098410f84d2003a079c1f701e6140c630835f063a11f40878c2f0fee0984631410f88a602e4087447d863a140c6308865005e11f42a586ff0c9e240c424447d86be30bc1308bb8863b140c63088650aa22ee2087c7851142043a079c1f708fa242c154831d004e00ac320835301e622942aa464183ee11f448582a9063a02e407a812f141e2faa18ec2a9063a19042e787850f8210545bf46418556171c320490b8aa221241638ba68aa3001c1308bb304ee2d140cc855088fb17ec0fd87f5121231844328beb09be11f2452c60703f907de003850503ee07ec3fa8909114a09943028678914b14140fd88650fea1a4e5fc890883f7113c2208b7e83ef14140fb81fb0d260ddc6084693817224340fb88650a0a0c74485850f11421e1422f88a516fe0dec08b81530fee23bc1ea83a9076e238c52d80cb0d2507de282831d04ca0b1c60b81f6863b0c741ba854e8c0b2ecc13941f7858e0994485850f0c0a07dc486890914b61e344b885d517ea0f542e58a728c0b02f43fb884903ee0fce14c890883ef0b1c282807d141e2f641f986cf03ed07ee282800710ca2f2c18e81fb182a15540f1835300f6088407a860517d72e9c05e8848974f2e9c43246058c0a1e1415641fb83f621925e5c55103f707ec4d48bb990922e9e14987f6974b117c040807905d10436086887e800b001463c4ac7800a2b1a126c0050499043e002810e915700144554b77800a2e925b8c00518191c2e002870a96bf00145bb4b29800a2e9a53ec00516bd28e60028bb8944700145b84385800a0e124bfc005144505e60028178901b00144064809800a202221cc00508711ee600287b88ef700143bd47a7800a1e9a395c0050e55190e002864292f700145e54823800a25fa215c00508551ace00286b28cb3001432c4607800a)) (q (ReplayFast.packedGroup 6 0x66e1cc86e71182057445488c50f861cbc4bc8b6511921ccc4b88a8b132a192c45e8aff02f216043f4415d881a05742a8883a82bb066c16588ad02ba173429b8b990e5e16343f442cb82ba17342e585c5082e22d41f882cb07a61be441d83fd12fe13c425b42cb82ba105c45a832f117a0b2c278896b0a590b2e1f882cb16bd057620b88b502ba0cb619788bc85970c9c53a871d1155057628185d7082e22d41cc88c503360e041c1832d09e20c3c18b823b07a214dc5cc872f12f21a5c464815d059514de0cd8399118a10dc29b43d1862e0ee418088ab0ada1d12196c5d7082e22d41cc88c503360e041c1837d0baa1dd43bf893312f21cd42968697091a232421084370ae223dc4038a97065a02ec45683d1075215622ebc7e9082e22d419788bd0bae1be427883fd10750cbe27a89fd065d175e2eb88c9052e1f9a2ebc399118a066c1c083830d2e1e7c39a87e90532306c41d8807052e191c42b452d89e214b220bc4170a071be441d4417862a0ff428188c9082e173411d819d0999105e1cc88c503360df420b819d09a2143c3f4829d0a6f2ac4403450383360e64462838107060dfc1be85e31336108421b807f100e22b405d89131385105e20b84f3117a29ac0ca89e1118612cc25fc97f04e9105e3e9818b0e4d0ff61cc88c503360e041bf837d0baa1dd43bf8a8b0e6a12342108437100e02ec1ea83a9076e0f6c456423b84c61c9a0cdc399118a0d2c1a4834500e201bc036838107060df40cd864d0cba232445e85e316ca1be411d8bc50f3a20ec28785210a361c1441085d70f8d08ee0cd823b06960d241a2807100de01b427a87c70df220ec0cd823b09e61f3a197c399118a0e0c1be851b09ea165a11dc65b1181066e40f83fd033622d41cc88c50a6e140c27888bd073e08ec2b685b3047a090423c882111921a8c5b2423b8e8e0e7c1fd83fd082e16cc11e823b08e60cbc4558342882f1d1c1cf83fb07fa15cc19783431156103c20b8473165228e2197c3fb07fa01341978081097e04b43fa844709451d1e1cf83fb07fa272c19c8341061e1d1c2b9856d010211cc3fa47478b66070427545378a6e1bfe3a388bc8a5b129c296458d87320e041bf8a8b12f20f845b280c5019623245c488568a6f0e64462819b116a0e0c1be851b13fa165a0cdc3fd0ec622f437c850310760fec18a87cf097e1bfc456858d1042066c4118537017a1c9a2c6c399118a0e0c1be85210b1a165a37fc3fb062a12fc37c883b073223141db807f08ea0f4c22388c9017a1fd437f87270962143c0c584ce8ec70ff41fd831514d612fc3fa844710de15ea25fc40f082e0f3a24bc19516350ff624b83fd07f612fc1cf8315093a29ac21e87f4892f0fec24b85db1181125e1cc8497116a13c4253852d0e921e6c5b288c907fa0fec25f839f093a024c21e87f50ade18f410d85b2892f0e6446283fd07f612fc1cf849d0126108421e87f5092e15b410d85ad0c7a143c46485e3194e2d922eec57113a21fd225fc39d088e12721fec3fb0732231445e83fd0a061be441d84bf11922d9437f879d0a1e148438288210baf22e418a8ba0897f0ff437c883b0f9e22f425f83fd115a140c37c883b0bae16362c687628baf22f41cc88c507060df42cb8b6f0a1e14841168821033607fc10382230c7a13b40aa808f01250ff645a85d707fa23022ebc399118a22f428d850307060df42cb8a310ecd0ff61fe85dc8a07140c45a84f50bae2302281c50309e6207e46083fd0bbd1f3e0ca87d28a0712bc3e98a73030e1c9a25fc8bd103e1be441d83ef076e0d2c1a4834500e201bc0368959104e0c9c25f87c700fe0c54223843d07a61fd405e84b10e4e098c0c587cf0a06133a25fc399118a0e0c1bf837d097d200e1938802904f13cc193481f93262302407c44b0c4d0e661cc880f157a2302407c6f91076271439387e90df220ec0c989d90b030a5c42b439987321602206c9e511810e664568399081a16343ba880e881b0e64279840c901f0e6457f85d5081b22f41cc834b06920d14038806f00da13c4206458d87020dfc2c647f1873e16d23a3cb17029e05543f4823d052e0bac28888568c872e0425789a5138a0d643d2835d13e906c625b81b109d10e661cc8581932223021ccc34b06920d14038806f00da0e6440f8643117a10365c087c6873310341cc85810c460e041be842114861232321c38107320df420685810c461084246872f12f213d445e86430492232417582b5112516061c0838306fa17842fb85f913461fd42c0880f133622d43cd842112e2189c2ea854109ea22f21ccc40d08fa22a43a387f10bc217e44d182fb0fea0c9c1fa83990896189c1ba83388fe3188c2a2843f0fe91d1e20685f70c42143c29888bd103e1fc223ec47d0892188a206c653117a207c37c883b0caa17543bf840d0e6a1d1a40fc6f910760d2c1a4834500e201bc03684f50f8e06544e284af15221c9a206c40d0ca622f43ba881f12f2143c4078624903f0d2c1a4834500e201bc036838107061dd43be89790e2218ac5ca85ef09ea21c45a387c68e17020411e85730b65197e2f48956841f17bc10741218bde048218dc3530635128603a870a84a704ac129447d87f611f2243c4870cbd100e243840282af121c0ab4459890e11621d3c487074d120e24384828903121c240445b890e) (ReplayFast.packedGroup 6 0x334407856909ae10c42ea87770efe24ac39a83c1091a1244043836508350e0e14b82950fbd06fe14a81bf063f0a5c3ef41bf852e200c1df846707ae18a43e98a8b12f231f44478a2f158a18c42f685eb0f9e0c84192855b0c861bac275880f070610c41b189f304e609c40518193037e27ac18f833d14960e3433147d3852e200c1d584670e261cbc3ba85d50fa61f3c51387990f3e1c8c52a8a2f04fe0c9438186eb0dca12f421787fa8f9f178c2f787ce8fa71c4c14b88030756201c2f7880f08620f0c05187d2901f1f6c45b87e2900f0a5c40187750baa1cbc38983ab08ce0f5c3148a270f321e7c391888f14aa28bc13f8321064a1c0c32186eb0dca12f4211842d070612a43f944bd87860f0424684bd06ca31ba401c295052e1f7c14b87f58fda1fa657b87e7817a27143b547d389be30da3e7cc8b1352220a3e1c08709191eee23380848f7302f41a8479b8ca62e4a3a5c6550f71023e124808f0cba0baa047c65d0ddd01f60db807c8117023c045833c87d3173c1f4407380e61e6c3a5853e8f731bbc356479d8a222b643dc474b938a2c244f4874a8f371ff4435803b12791d9e32e8bba8ec705c413c475f836a282a3a3c92b138e2eda394c5210ced19f622f82aa84a7094c0ca867d15591c9e26585af044e2bea378c64110ee1202129c2530076235c37887ed052e1c963d4885a8e2b0d94281470b829e11dc04946f18fda00ec46b82530de21c2c14b8b1310b51c2e12482528de31fb401d88d704a6134c378829710b51c16095815689a7092c26946ff82e2288a378c2530492187e28882ea8bbf112c30f441d948a25f450e44018802177a129c68b04a619d20fac26105d60bb40998079024e180c15489a9138a07d21d9c3b307b9094e20e8875058e325417682530265107620e86f08df30b5c276813302aa0bca378c6ad0cea1bbe288815500091b9e07280e7084d1ab617582ed029e04ca342c2d70265107620e880b0fda0a5c3d3885a883b1fb40a280f911aa234427a8685104a1eec44585d50eea1ddc3bf877d12f224dc39a871113a6236420e88db134614b44c385450aa60d7c22c441d922e147c5a68b61187a0ff4118841d03ae0f42120c2410b691a8e2e68aac8bbb081c0ff808d02561772342c6850d1700ec46b4685960a19d633a885a8cfb17341318a910f05153e1a9835f0a9d19d614b87ec8ce30fd424e462b829e0554040416382c618aa335c3111705198e399848c8c8f0a6441f46178b6616d427f85828bbb088404045d7958e0bac0aa845e8b5b19740aa814f0e150ee61dc843d12011636378875e8b03039405280fe8adb097c2e845518dde1ca229bc5510a6e1d8413c4559876e200a2a8c537017a27143ae45378ba61ef2296c5f512bd011e34280468a33111c21e8b3a865719a41ba406d80da0caa09ac06d026905de03681768a0701b45a144d180da1462213c06d125100d60368034883b01b4551441b80da30120a5c06d0295105e0368426846701b4119440d80da22321d9c06d07650ff60368944857301b415c43f980da2de21e8c06d13190eee0368b5c80b301b402c434d80da0d321d0c06d0cc50e66036866a870701b4392438180da19c21bfc06d0d150df6036867c86eb01b433a403380da00ca1a5c06d12610d2635688d686230d24188432d836e25b2188c32d062217e42fb85c5001a2ddc2644349865a171455043458caa203a197c1550a210cb618885f9065a06545a0432d8bf2151c30b85d9065e3122188c3110bf226446248aa486232a9c19685f90bee22642e28b4106210cb6196832f8532221a188c311099d0cb62a38aa4817f03e405f42cb883610742e8419b84920baa0aec645130e0bac176824904721edc59f863c80e310bc38a85d480df0924589406d86fa0e04036806f00e20d141a4834b073223140ae88a90dce230416586f91076066c21783fd091a13c439887c7125624dc0ca83bb060a133426885cd0a1e09d40518c408477053c040419b86fe0e0437388c105960574454823b115a302c545877503362bfc37f423b87320cb423b847511922d943ce870505961be441d834b00da01c41a2834900de1b9c460852d0f8e04cc4ad823b15590cb619688570dce230414b87e8865b0fd437c883b0336097c17d87b90a2206cc5e942fb8742055404941c384be06140d780d9051e1444099804d03850b2e37388c1059622d419682fb033605744548399118a0e041c1839b073e1f0c3978a8b12f2265434b8a750bba232217dc15d11520e644628375065e24dc1fc88c90bc62d9417d879f07a21cd43e143f983360e6446289bb107a08f428788770bc218321bac30506ea0eee1cc88c502ba22a421783f90f850dd60cd8375081a26740ae88a9073223142b884ff077510360cd815d11520e6446285ad107a15b41ddc8c90fea178c17d847107760c9c1fa83e486eb066c0ae88a9073223141b983750b5a16d42b885731192178c17d83f509461edc24e43fd8dce23041cc88c502ba22a452187c287a30c9c1fa8338865f05744548399118a1c7c39889950f860c9c1fa839f06710b2e37388c10fd21be414b883b06b2215a0cdc6e711820e64462815d11520d2c1a4834500e201bc036819b0cba22f419787c70c9a23242f18b6505f61e6c4b885d515fe209c25789f5152e1be427f8c191075))))) (q (q (q (ReplayFast.packedGroup 6 0x8e4178872b165e204c3988217071a185a0dec62b04720bc20c0c84b03661fe41028181037a0b4c11d41818ca6152c1fb87a7102609440d9820b166232042fa877b013202442da81cb188e05c423d818111c9082e05886530a960fdc116882d0f4e204c0d9891104762cac1788099010204a4096828711f614ec1058726850f0944253817b146a060436188e518da0ea41f6833107cd08ee329823989a61442116cae50a8619644b385110bba02645344205877e06cc0ee82d30c8a17d44ee81bd0f4e2cfc2be835506be11644fb41dd83ba1fe20dec655037a08ec17841c18382123414541dd9212244400d874a838300440b4882a837b055432a82f082ff244400d890881b70b4c48885e3058e0fdc15a86090cba242406d87a10f321b6c49b82a10c1a073428781dd0f9104be3a689d281b70ad41698a1d122103460a2869915c100461168059049208fc0998239048e2424416801101a206840d781c1037a2764425812f11f6036c3b4412f840a1f2c48887390c8a17d449989dd0ab6315a06dc2d1050e106c18883191616287c020833d0a8e31242e583a708e60a3421f812f083d034602c801102660b4411f882d049224241168291026e32044888be910960814172401182660b4411f882d04922424116828912220044148828f026e106c5e080da802304cc16880d9048e08e43b48011121e08fc4168249121208b40de82b311f603445c3885904be0fdc42585e902fd034648484ef0a420b443e8889f018a034409b812f11ca088c28487cd0c9a0fdc2f489d3136e2ae40e387870ac615741c9838f02ea2a2c23183b285670b4406c876900960a1c20d831916160104146833d026e0dbc28483a70c990a260998249045a0a241a482b311f50d2648789cf12110ace168841b05190a2648782491212158411f882d0a4204cc168822d01a204bc0208349035e06f414487690cc223ec0b98b0b071a166c3b2893706de155415989d307ed0d264878909139e0b9647d841b051d036e13283f70b92242448785210bd228a448884190c7d016621a8469105a01f41fb81b702f223942468bd3155e0a445cf884b0b9a093c2e7882b1276031427380d50022012c6118c1f045a156c09b805901b623ea02cc3210ff205ec02c834911ae2e14136405982f60c8444f83bf05ca23741a1842107f601644878367190202ac34d826d0bde29b202cc17b0a3e17a4482861501561e4c30887210d7e0e4c1c78058891b0b44288813315e511a611f81b712760724145804d0a2110d63d489088303060405a89548837173450f882a8833156c4db402f8d9200bc53e43e181ce038c1e843dd8b7e16dc15143bd8eee2bfa16dc60105b6099415582ad0832088a11ac23514ad088e111863f159617f4549409b9062213a014c0290135057e2f1815e86d309442c5432588ce29fa161c65d12110a9e47182a711d10a06499828111c60a9e3bc88de8503119c53f88d510220604424427d881e120213bc43b165d06fe1fd818d873e128a0a5c2970fb5021e14a808681fb1f8c3ed862f1129021e07e80870586119c0a5818d07560a5c13e828114aa1c7c545872f0eea17543fd892b0bc610bc381827f09221abc25e418d82960c7c04382bb052e1fb43f18bb50fb5052e18f80fd010e0aec15a84670c52174c140814b086229540918a8b11061cbc0fa8491090e04ec4ba414b852e021c140827d01fa0b0416182bb0296063446c414b88ce178c21b814b0e5e1cc43998a8b12f224dc4b883e10d2e182c2ea84f90b0e135c192858d0ad5052e21b85e308ce09fc24681bf151625e45b18a3307ba0f8434b837d0762229c383814b09ae0e5c2ea8369124906fe3c386c6831b27140c6826115a21ecc13c418d84e60a5c04f4161852e1fea07ec467010e0ad415d829701fa17543bf873502c21f8c3fb865304920bbc09d873e82c303f42ea877d0e221dfc39a8297037e021c16082c30576119c13b87bb04fe0e4c210859f0a1e2eac3f140fd81fa05c414b8087057603341c140fd852e06fc04382bb056a119c14a8281031a1af4389872f07061fd41d580fd054e17ec13089a909be0aac0b080a300562dd454789ea854f21fc0cdc653033503f64078431092212341e185950b22028c07e81f309be195a0c6c467151625e41ee83e10fc616e41908bbd0ab613ac3ef85fb04c226a4155818d030a064c1ae8bd88507203c3ef427f8f86124213bc4670eea2a2c51983d7111e1dfc39a8979114e30a45788ba90297157c38b85f3054e123421a814a837f0a5c1eb808705760ad413f81bf0eea175414a84f104ed06fe0df808708ce2a2c1408a5484ef09dc43f8b8110f509de3ef8261155a09da13fc08708ce2bfc279877504fe25da0dfc295037d09fe1418a7e837f021c15d83d7056a06fc25d87e30fbe09de2fd826113060aac28685d1077a1f9c21c8276837f1f8c3ef82610bf626a426f89c5032a25fc468413f832a03364d487e2810f200c1c18297075606fc23383d7019a1c4c39787750baa2bfc278813f0f321e7c391888f14aa28bc13f84d5123e1c0c2f785ed101e10c41e0848d0922021c38a413f8756119c5628a270c62203c2f685eb0ad2135c218813f17ee11a41e084910146021c1b289a50f8d03361c18297075606fc23383d7151625e463e888f146629545178ac50c62) (q (ReplayFast.packedGroup 6 0x31844b3807d007e194c3a5850d0d7217543ba87771266271c14382a701e6026c19286788137026c47f40f38a96194c16382650bf60a2c0d089670c9e01f401486b9007e1d2c630850d0baa1dd44998287054e1ddc4958131053e16a411c8281064a07ec0798baa850f0b1c13285fb151204c43ca82cb01e908e6582864f153a00a2093cb67047e09941638a8902622c0c174812701e908562328c008423108c1e041bd842a0842089c5ef0546096c37340c984620e52008c011058a114c0648113131205fc31385f70bf20a3c2a9800d0176226c14c889482270b1412c81130192004416284530162194c11c81bd050e0a3c4b185530cf2114c14789630a0a13fc280850f05c20ea41738c6105a10b9e2298adb05ce0c3c14c87f2861f13d42ea8777138e1f2c16881b709cd0b9e5b48845106a21042f784f508ce17543ba877d151625e438883db169a2d845aa88a705cb08c452e42e1851e0f5418b831d05a314dc3f0428f8b8e17dc2fc88ab07a90a1e0de86530cf223b4143888700362472143c0b10ca619e405c89630aa613fc282835d18c20b4413380a305321fcc3f181af06d22ba459e41bd8ca60c541478287037a2122143c28705a31f7c00d8b68850f0c5414781bd853222540c3c187037908e6008838302270b14229823881ef1ff404387ee81930044162830f0d02174c229828701ee26240648c6681ef114c143835505c20b6c1a984530192258c1bd82e505ce0b4407b8112819317242e383d5167a06bc06442e585ca036406442e587aa036c08b42e18bf62ed416d8a1518c10b6e2e982b3063e20ca008c2c508a6004416d884b156215245d780bb0df50b6e1ff89a6802309ac01d801105650b16162899111ad087e29185968263087c163826502610b163f6829917ca20fa159c26b0f7a317a11cc239050d0a3e2298b8f03e229dc1ea800d06010a260148866850f02ec1ea8785087225320afc5c5096a18842a28552816302c40af881b052e1f72136c71d15b5096632a847c84ab0c5c05e83d284a3053c37a82ea849f16144d785ae84770fec1dc4239817631c45bb8278811316640448596845b0964573417f8622188a0afc17f02be1cdc40c42238cba0bb411182ea82ff27640bf4097812e0baa111c14f0479087e63082650e56087c3ec4213836e1232105c65d0fe102260448232840b06dc465828a84032abc5c8828a83cb068452881b683bb0fbc60441c189b2137410981a8837b12cc4f0417f9032057e1d280b082332c4438240c981720d42058c03b1059021602a805304ae04d2037c9c5144a14ac13c405980b20a8c204840b17c1016636c86d50b861e1c2038612807b159c0eb81e50df900b63298b2a80532fa4008c1c10366004402c87f9109602c446b802905a601bc01e802d019202141118a1b07ee212c640890f05a60324174872b0122204c0558ae30f261b2c4a98a34819319340af408580ea120406a85ff03660d7c2be89dd0c8a243c4848b8710b220ac1fb8a930bd2256c47d854f038e0804064402d838206bc0d980290ed2020408c80590ff2004405888d700de00f402082d312b6012c18b8085067600b4284817f0c9900b609b8479170e0e9c2e7836d0059021602c8011038200a4037890911f613bc42584a702321fe405888d7007a239416981a10fa2227c1fd817f08c204b409b82f1170e2164322824f07ee243c3e485e9124e071c3c3878f0f2205ec49989510e221cd462b83b1010905fe02c8011038200a4037890911f613bc42584a70ff202c446b803d11ca0b4c0d087d1113e3204111890f0f9205fc0628c4f04aa1f341fb82510bd2249c0e387870f1e1e440bd893312a21c4439a8c5707620f64042c8170ac60214119417f85a62e1c42c85c907ee18fc493855b12de1e1a01ec1b3076e05fc040803d08fe0fc41f3417f85a6212c0d9896705d2243c395862b10260b6c21b80ab07ee27b43c986cb146a05c43df402980b200440e080b10ff2030c0bf8028833f0d0c1f8804082ff06bc4ad876882bf18ac1784029909623ec2c2891111ae06bc0d9808f02be243c0bf8029102602ac648814515c223943c983f10d961aac4dc804f033e0ba45a4804b062e31640e58343146a09b4015809907ee093c3c58ba4833f1444173818187461282014c72b05d20b442888a23009a0e8c01486df033d05fe11c82ea82bf194c1c440c380b2004406181c081b7173c1db86cf0519030e0d980c303ba243a061c9091222212c3fc801b018502c642581b30ff20604487815f121202c4488817f018718ac17486ef056a0b1c1fb8251025e036c41640b182be060448787f9109602c40d981bd0c9a10bc51e80c302e22922061c181121e1fe40d9884b0162057c0de864d05a6203442587f9016210bc597873105a60efc40980c3028a306c2308223040a0fdc13287b4840b10bc4f687930f1a1aac5258205169106f6169850905e2118409d872b0c56204c2178b2f0e6225220afc181121e212c0d9815f1662192c170872b0102204c04c8a2302e231ec162415f8302243c3fc884b037a19740af82d1058e0fdc37f833482bf060448781bd0cba10bc3fc8911109602c40d986c702be1e4c3c6817116921aac525820b101a204a105c42f01620efc07c8145018608160258030837b060448787f9109602c40d981bd085e) (ReplayFast.packedGroup 6 0x2bfc2b0877512f21d643f18261004a033206dc02b0c4615144698a17082212bc06d877081cb00ac311854511a6285c20886210a761cec19884af01b7098c52c876a8167188c2a2845881371934090404d802200c458f87df15de0332018c0310162007c3f082bb0bde052c31480f7009a1fdc27a89230baa1dd44bc862d0ab62c7c3ef8a970b9a2482026c02b0f5900c600f87e102961e8c3f2804d0fda00c43fb80898056194c566808880630aec28f84f5006217542168307071e1dd43bb86d5138e1a3416281ed098d022614f8629003e194c0a5824905e60464175404d803e174c3f48c64805700ac02687f6805717dc329802b0fda288408f402b805602c42fd87e301121f6c00f87e104ae17d43fe82bb110e0d8c18887f30bc2052c3d187e508620e6c04d82a3058a021412d80e301ce03940e781d7084e0f4418480b3028e1aa204dc6d70f3218b42ad8c4a8113221c02687f70ca61d4a026c3110fe600ac058801f0fc217ec3f185f50ffa0aec443836302961e8c3f2803113221fe2018c51f09ea17543ba877d12f21c445b08b4d14ca2a3411883fc8057221c2a6823f00562aa400f85c912423192015c8870a9a17ec2fb814b0c322b4c1bc845d127201dc03d822102ae0bba00fcaf90023052c3d187e500221fb401587f7007e1f8c00f804d01b617543ba877712f2271c01887fd0bde2d845a6810d0fe6022415a851114ca020c1dd837e811317543ba8979021a0d4c3f9403180221fb401587f7009a036c2ea87810d96007c01f87e30c8a0b4c0f987a700610136026802c806300c43ef404d80561fdc0a580110fda2bfc3be87110f021b2c3ba897912e213cc00f803f0fc61e8c3f285ef16c22d342b08a1d16aa085415a80d90ed6013416785f305a2167429182310de5013601f87e30f4602c458287df013600c63ed80b51469007e01f87e3029600ac3fb80110fda1e8c3f2817113b21f7c02684f315fe1dd43c087770efa25c44bc86ab12561c440d68b61169a158450e8215056a03643b581ef0162022411f850f01360ba43cb82070fb604ec00f8431016a00c20f7c4f3059e17cc0f782d0835b00b4026c17113b21f7c01f87e3009a259c3fe404d81b617bc02640db89ea08143f9404d836e05c42ea877512f204343f9817b035a02c2015c6530492259c175833b0a2100460158311007e1f8c1df814b040a0c5402687f7043228845b3807f00221fbc06d87fd0c8a2774169857d043a0bc403b807b02ad036e27984670bde29ea026c6530cd629ac510402b807e1f8c0a587f312ce1ff42f7804d0a2203641a984f106d606cc3b5804b062e08043fb82490ca60bc459581cb0276036c1c6802b07aa1084521849486d717bc288835301b21dac1b582010fed0dae124816886a706dc3d48179155e1fdc3f785cd09ea119c273855b02c50136123804d07c6259c19d87f7007e1f8c3fe85ef02961fcc100c56109ea175449181630eea0ad4233893304021fbc2e783f111e50cee32984d30f5107ce12f85f50a15052e32a80570ffa048637c86ac80af1d2c01d87f90caa0dbc1b687f306a61fdc27a87e10d5a0ad41ca842108961134224833b110e1f6c3f684f702de18840a580b102121f8c02b83850ba9015e12b85ef0f461f941d287390e861cf409089790d7e0c1c02b862d03e6163c1b543a589ea1e8c3f284c706120c1c0898a310db10e5632a836f0c46172457782708243095c39c87430daa25e435f82a30242083c04280e7151a08c40f943858eee271c49587750daa00ec3fc865506de0db43f983530fee13d43d187e502e20e1405183950842112c226833b078e221c3ed84f702de02c40be8175019a1b9c2f782bb17190e560b8865506de2a9c311438b84ae25421c2c76306df0dbc3ef4205842608121b7c03b06ce1fe21b6c17f11a60cea1b4c39f0b590d4e3288353023d0d9e3a58b1e823f047c311435386760d26298865104921fc21a1c195137d0cee21f844b142d0cd650180b082c7058c2ea43318bea1dc2196c0cb18662aca192c2bb0c6506260c48adf0312283410380270ed10c7e2fb868e863b003400482fe861f12dc18142e7862226aa0c8c19101610b8650981ba85a317cc2cb42cf895a13f2086c32d036e232c08642cb948e27c2162c2570576293a153c94b04fe0dfa143c42f0c15091612280b0850314c41c5426f889e2f1a11cc8e10ffd057613f894b0e1d030e33283f8809319142fa8987138a08e42968377070a0a04061804904f209cc0c985cd05fe0d7447b85528187191406185f5070a27140ae84ed05aa06ec5b84049809209c40c985f5138a10aa024c645018617d41c28bcf0a5a042c140823904de0a1c0248c23004213b45ee81cb0f6e18ea143c26f0c8a14b44c38377138a17d41ad80c105fe0d7422483cd1302154c378859303762502140c9c5032a2ab44d285cd0f4a0bf426642398c8a2b944f3804d09d907ee00d87de83e3196c20040f3938a03ca0a5c50f0c4104c62538307082d04be15d812e824f052c40040f3967227a43a840c385da1a14179409b8162022411f8880805b259c04d86530492001417582cf0a220264016409b92ce1ff4039884f05322644061403f8e96099416385fb18c204c4145803f024e2f641aa835f0a6a07c447e8458807f0b1c13285fb051606842a5864f0052))) (q (ReplayFast.packedGroup 6 0x18a424240738c6e01ca1f7c63b00e50f9e31c807287c318f403943db88f201ca1ecc64d00e50f4e2bb807285bb0b7403942d785ae01ca16ac2d500e50b7e16f8072878f11ec03943c188fe01ca1ddc57900e50b36166807285a70b4c03943b98aea01ca1d9c56f00e50ec62b88072874b18d4039439d8c9601ca1cac64500e50e263248072868f17fc03942678bfa01ca125c60100e5043e133810e805f092c01741898076062202cc5e700b100f62f8803c866310c41a3431780760c5a023c5f10661004e0098046869f144c1a740cf8076033a19dc03b169509a639b833a8437092c628406184d20182105c249041507f610d81fc870b00ec1c44349887e0d2211ac26b04690e0601d852e86f3097c55743738076311a1b7c7b90f810db602b800686d700ec3e843678076227a1a9c0ff02020154373409784be2f4c04b828c869319545f84347815a051408043458c8e1fb218dc23b07f60c541cf89b314d60c7418d85cb05a103ae23a8072811706143a740358846022a019c20f01d60a8a00ac5e3085e183c3c887350f0e25e408d87930d561b544d0899f015a05142e080ff0202083c01a801500650d0613582350fe504d612b808510c604d219dc1210139045e08b80f28673095c2e14317886210bc0798317121d0cc628b8740862f194c18f8653128e2d2a189c3a313ad067e0cf833c831b19740c642e7888a03ca170c44301e503a60748b0f0042009c0ccc19902422a4c04e42d1888e29e2164c4710ce1015e02b85f90ca210fc31140ab815a02ac41f42a5836e2cf20e9c1d303ae109a02bc3490076015c6238345065108d601d82350f790906254851709850306056840481370a8415181cf07c1015e02b86510136188431383450b9211342248009018209ca04dc0570ca2026c1ce8a9e81370d9c44c4057813601cc02b8297011e1a520f5c03b109502ee05d80f281a30edc1f88208809b0ce41a0804d158100ce01980d081cf17a436c878d05420a8c30981cf01ce038c12040dd83d611ac06e424d82420bca039c073109e00ec54d8910847f02d45a8418d87f60da40c6415382a603ca0ecc65d047e088a093c1d9054903ce093880b049a03cc3ff42b18a4e13c445242af898613040be81750db90a9e287811e853f0edc30241278076049c14f83bf0a7d0a7e3ff824d80762cb44094127824e204a121c10d0c42172459b41a383461a22075c0eb0d3a0dfa120c38109a108fe22f8155049908de00f87fa83930b840e4402f80ea303c364802f0e3108d614c8221807600a2054c3af01520f0a108c96513d504c61848130841b0c2405784c482df17dc0b740b185ce02c20c4c189016107a60f48c3a82bf07a40af4207846a02c2101c5d70161080612080b083ff1e6c05841fd8bba02c2030c061016104260f4810882df05bc05841f983d230b20f9ca87016100960f4802483df2b9405841ed83d22f620f3c6590161078e4cb80b083bf201405841db8c0e02c20e1c48b016106b60f48a84833b279c0584199935a02c20c7c1f90161062e11b80b080d707a4035418383be02c20b6c5390161051e0f48556827f07a42a94121847e02c2032c0650161047e0ff80b0823b081c05841198a6602c2086c543016103ee0c780b081ef060c05840e9833202c2007c5e3055d001e07d8865000e03a451b8848800f03ec43280f7000e2ecc0748848800f003c0e1800681ef03dc07dc03b0d2503de01d8909001e21943fb82990a7e2122007c0e9001e2122074c7f700760fca007c9c516b2003a072cbd70161036e4668778819b076c058409d83fa02c2045c3ad08ca17b41a381630baa15943ba87770efe25e408e892b0e6a046c1538b51042209fc24883750dca1a7400c80fb013a19a45d180e8811317ac5ce405f8ece02c202ec253107d013618989fa80930124026805d00be151c1b986a3099e062c0ce876a80bf0124026805d003e1f84015814b142e14d425888d3130e193c3fc80f700be0edc2e882630ed606743f5405f8092013402e814b08b2017c1318b751349017e024804d155a0172026c0490056189406d87f30a6a30fa024c02b009214b431180db0ca6193c3f9813f0296007c3f087f901ee1fdc3fe835f0bde0aec49184af064e27d2024c01f0fc200ac208804d0fc6012432986450c9e187404487f70ffa1fe43f985ef0576248c3b882630ed6067444b4049809a1f8c208840f06be00ac31085d9019a143c3fc87f3009200c43fe8641082618dc55f87f7187613b427a82430baa1ddc4e3808b04c61dac0f3819900be07f2045c5d11236129427081e70982080c182808a809b1054208835f00560984581897308520ac4164816d0ffa078c07285d9019a01343fc40e584c2193c3fc8a07009b01343f940db805614b406d862280bb1fcc02e80e50c8a036e32780db0ff90396130802b0a8a188450b816f02121a7a06dc04d0ff101763f987e301120174059c5d90ff101763f987e30112271402e40898c8a193c3fe80310ff101763b5802b0a8a285c31084ff0fc6052c01887fd0c720834276805d0fd202ca02ec72b16ea0172024c7f30056188c20884150bb2036c3fb80e50fc6022402487fc81cb09844b9850d0561036e3fc85850e7601343fe40cd803e1f842ec87f9005618842a286230a76234c17387f7142e105407287fd01b6) (q (ReplayFast.packedGroup 6 0x1a402385b482cb00b401d804d01ce129c57c8097121e0a241ce8249037610dc29385e90c261e1c40483a90f221cd4073839d049206ec0a2803b005205ac1dc83b3039205940258baf0ba106ae21b81450a4e17a430987930d5616043c887350f1a292c3c3836b06ce02b40d582250662301c09e830900a605ac0e9809b0ab61c0415b83d082d709241ce821b0b660f3c1c6848f07c1011e1b787c10ab60564051804706a505960b284b902d625020ddc2eb05aa0bca04bc91d005a0e542a28621009a039c0dd8097027e13c428784a7000e0b7c0c987e90baa1dd43bb8933138e00dc17a801285ab05441e741bb923a00b41ca85450c46188407389c508c606ec0c9813f00de176c1ae83cd11f106ee0168097872a271404b824905d60f3c16a81bb15e9118e2a28621018e04fc16fc9c505be23e41ae42df816e0d72016c0e7009a0dcc2e984f1005a118c426845b056220d46338265859a092c16c8a8904ca03bc0fb813305bd118e1ff817b014900b61b985d300590dce15783890bb100b60168c66855f00a463340c78c420cec1738372814b149c4c74043818a010a009c4a709ea147c0a28aff131e1dd43c087770efe1df40ba817d126619fc49589c70e6a1c44260891705ca1174157830b0026029437180df0dc21adc14b80c688bb04c459a445b8a4e2d4a0d2c1a50d110f061e083ee838322743f140c78382031c1914451860e1d1a221c6150b121e342db8aba882310bc58343db886e141a0c9c5450c42064c31142a187b20c3c221841084a318842a284ff027d075e228804c82ab2b3c41a40e787b20f6c0aa83e104a20bb204dc52704ae17a4056843b01ce184c52587870daa0a840eb8add01350f6e1ed813307b20554175445987720e120aac3cf07b2055222bc24b16191156133832888a700ec4874105873e04143f8445189ea001a145c1b30515113e28d8b06889b052c3fd409d813a0202155c39d18a201a40cd41f3800a041e16983d9029e18ac0d989d509360c3c07580d4820b024c24e40cd87b2054c16982f1049204cc1ed83ef07c21724133821d155d027612581f3019a0aac1548107020a040c3c28b7701390fb60a0846b13310cbe28084ff152d079e169891d087a0c3c002802d07761edc175408b8bf22152026c08b009904262fd8c39021228aa0c5c1e7065e062a177c16d01d1022e045803b11f6097c1778860822f09241f640658812019408b40438086037a109c2b51246084a1bcc21306f10b7e0a882e885bb0b4c1bc41f783ee03bc040409785a6025a0edc1e7029a05440ed861e83d30544040418b85d60bb40c5862a82ab0554590419383d21052045c2710326022a145c2df05150aae12582dd055505763ba89790efe1cd408d815c887b0b4c1f3419b87620f3c0cd843c888f173452c889086970d2c222c29712b90d2e14b819304c2097c4308be310d22a0c43282490096072a15cc2b7057230c41a5444387b604ca220c0eb07dd10fe2e48622887b0ec41ce83e688230b4c1ec82f08557033415543ff85321fea1adc29910990cde4e28bbe830b06145ad414798ee310c1ad4093870a169402b837709fe10f420881c5044e023c2d085a30126051c02f40938396071402b803b07fe18ac1f68a71081e024c61583370999017e315805e887b023c01d8c66882306540a3873687ff10f428c8329052e285a1f6c15305e50f3e16b82d501010e161cf865d13390d463fd8341852e21a2199c869052a213218fc1b703890c3e16983ee85ff243c4728af90bc6169a177c2970fe5066e2e2834704ce0c7427240d3805e194c48e83b107ce0b5c11e82d518a20202026c341108900be17785f90ca61884017865304920bcc175812b01a616cc199875f0099034e2b984e315ea0202026c3a30b56278c040402f809a194c1c286c1036a034c017808081a70924329819b02560bca026c2ef0ca617e4311840f082218841c286c100ae00ec27585a50b4601343d4840301a62902177c2ef0ca60c7c17f800c85df194c177831f00120bfe1cd8541153d0bbe329803b06020d7418782ff05fa1da41a883cf152e15cc36286c90492020406983ed027204b417743cf887e015a1c2c0570ca60e145ff83cf089e110c310853100120034180830f053e22fc04384570ada1104510429f853e0ffc2ac44438ca60f3c2278bff070a1b0402b85fb0bee186c5f386e900120034189844308ae021c124875501a60a7a221c653070a1444018809708830a6414043cf97fe015c1c289070c4e188c45585410b8a171c1e7831d07e210fe45f80870d8a2cea140c89b089e11045be82810c41083e15d86d512f2083c162825b0eb2075c332875a88730b9c3134407880e189a21ac4210c4d10ae1248bcc8853194c3354423947607aa20dc50f0a42064426544198816188a1ffc13707fd0cb61d5833909560cb220bc3db0101055e11e85b281f303e40ab441581f2116208ac0f908b501ae07c806a80cf03e403340f581f203d2079c11501e5044608880f288271134079414d829a03ca05cc0b901e502de05b80f28207040c079410b821603ca0a8c15101e5102e22980f280cb0194079440988a203ca203c45501e503c607880f2820f041c07940ef81de03ca082c10501e51006314848685c718a417143ff8c52120a1fec6290b050fe6314857e87e7) (ReplayFast.packedGroup 6 0x64c13c89410f7e2c8c0b3867c803b000c2f1804d0a4e0fdc12b82bb0cbe016412d80330cce05f418480af008a014400e40c7800601e42298653018e00ec014824905e60bac084812b05c601dc07c40c7867600ec06385f7139901e606780790ba6001c069c08f18cd033e00180790ba601340ac8849019e1f7c3de82cb0f51033e0ac884900f2033c2e9884d0fbe319c0a280d30492194c0748171038a072c0d7804b0ead03a6001804d09e217543bf87350eee271c3ba8933131e090428785290b6a16bc1c6855b01d2124a0b5c4fb0225056603c8003009a174c0ac87d7000e1ea4633415980f2174c14c8c6700220ffa08bc1510ba9033e03c8003022e013429380cf1092174c3ef87bd0cee054602684f10f51047616c8164822f033c424884d0ca601e42e982490fbe1ef417582f302a2144207ac42d0a521142074c15b1531033e0018079019e013414c82950fae001c3d487e0819f033c003800300f200bc1ff40e785321132067c079009a001c0bd898f0a1e033c11a87fa819f194c2038299110e188203cc03b055d01ce00380698cba045a02dc34708a9011e1a383c707dd00b608e802718ed000e0168073008e039c026800300b60664074405b81ce011c0398003005a013402d81d7000e146c2088137161e02dc19a878280b70e740b5400380d200b4039803b008e1824073804d00de0484587808d11ae028c1ce842f12121f244a18731175a000c0a28ad500b60fdc12582cd04c231340ef818900f2153c07a405b885e250c3988c1b0bd22b8c4d088470b4e1e4c18486ab027a0cc4237868700b5000e01d842f01461f4444f826b019e2c8c1fb81590bd2182c5d883870f1a0c241d583af0e7a23940018c87036101a602380e700d210dc016807315f201340cc8507000d06661ce808c82af02ec51b413f8fda04de05d8b0e80e7011c073813f086e04dc0f5804d00e6141c4244073805a0484039803b073a1ef416982ea827f00b4039813700761ef4169812903be05340a880810eae03ec0258206826f08d4039c047005a039c0268069086e2be40908507000e0e7403985e902aa0b341754073886e01ca074c3db000d01ce5268072813b0ee42d74069808e00b4026813701d201a41ce80070fda04840e082cd05d20b340a68151013904de0268047005a039c2178137027e01a41ce844f000d04fe016804d09e201cc0eb4137805a03a603483890ff1011e0168047007603a448787fb052e02466018868811b1cdc09081ef05e60b341e781fd011a02441348505033104a616980d881d300b41ca816f014a012414b8b3701ca03a44ae40a580761cdc59b89a901d22eba023c157109a1fec14c890f008e1762039c3b1048a0aaa034c1210375011e1c48395121d00b60268073008e01a40eb8129005a0294073845b05ba0d42094c02d014a0b74026806900e609ac073816b073a001c0eb851f0a3a04a40b0413191b202ec555406980e6029401680e7009a01a4003851f026204fc1c48136827f147c2ec8137921e1fe443987930f1a1e4433f8a4b0e6a040c021c145086e02b438d8a11129e30d41e483a9071a23942308305064e2904021833c826301a40528073005a039c026816b07121fe409f816b0712064c03788d7121e001c14487d1113e0eec1e983a5026e04c20c9c5c9138a2c8c139413f8e8a025209bc16b0712115c13081ed178607da098c3f70bd2274c3c3878d15160354472832d15ad03560d8809596462a52034c0a5005a00ec1ce83b1049201a42d9819b012a28940e54073814a00b40738395123a188431180d306ee057c128813f07ce01cc16b827d05be064c5f6826318fe0d72052c0e706e6029406a884d009a06ac2e9802d0262075c22d40d586e6174c0168395123a319c16981b7061e0a4409b817901a906ae1b980a502ae213402685d3008e21246338265113a20d20b2c14d03d1055e1b983950ba6079c633413198ce0b4c21540a5814a01340bd83730ba600b414c8c670ff60b4c293842b03ae19ca052c3730133174c14c8097803e319a023c02d07620924155402d808e01342788097005a039c04c8007014a116c009c7d50ff6228c00940a581ce011c026802d012e0264003851f09e202cc05282b102e204c413582790822147405d826510e904c602684f101ce04a614b841101df1fb405d8af68167147c4c7817116490266278839d02d6116c04c80b310d10266124839d05a6097c5e9828d05160bc4094808101320c4c28784f11446055c0b8855b14be24d40f240b3852e0e740b584f108b61fea023c097005a039c0268047094e001c28f84ef01de02cc1c4889f0fa21fe448788730f0e1e344998a4b0e7a321c260817508ba040e03788d68167059407780b30bb20514277851f094e227c3e8890f051221cc21b85e904ae1e1c3c9878f038e24cc355871102ea05f448c858105ca0ae4332865f01c60dfa077c16b0712227c3e8890f051201bc46b842f02620fdc12582cd04c20ab40778133152a040c174413189de147c25389d30bd2095c2218787038e25444998175026105ae0dd824702660f3c0a682ec808f0e74016804702cb0fdc16681f4808f025c01d890f01ce00b41ce8249037610dc57c814505120134293836b06ce129c2f486130f0e1e4c40486ab075206ac46b8165068e099c19483630736)))) (q (q (ReplayFast.packedGroup 6 0xd3a034c00b163e0a6411b40438706002a012c1d103aa0caa005c03b00150056260817d0191002e01e80150016235c21d80030bc600340268ab50f261aac3c389790fa2227c1448029008601a43fc80ad192623941fa81b1064e0fa403783f700f20ad4012813308ee0fac4448969035a0aa2012c2b50d5a2d5c09d862b093203fc0da81e107ca03840e285c7004901e62f18aed0c5a11842ad888880df02b421d80030bc600340268ab50f261aac3c386d50f1a0aec09a809b010a05f418480450cd901a600185e3001a013455a878712f2129c0e389cf125e08b40ba817d0462030a021c28911ae002c00185e3001a013400a8ab50f221cd43c68a4b0f2619fc3e8889f0a3e01e402187f88017002c01ec06f055d00ce144801d85261fe2005c003051200a44878015001a161446b82af0ff202b403486550d5a0ad408483f7007a057c00e88e50756032c005871313d6108431185c91409002e36686d515160a14162825b07be073c005401d8caa000c019801d0b8e188201ec0150512095c00185ef015a00a43e8889f009a003428f84a7007a021c47283ab06721db436c8309060e044a043c003009a129c12b800d0a3e00f427783d707ea021c39c8c85098205c40be830704e2044c1f486d906421d246094087809a129c001856104ae17bc36a893312f2029c1518c130c660eb407183230aa211b2034c0ad00060a243e8889f001a0134218814500d2021c1fb85ef05760fb44cc846501121a94389872f0662301c1ab80850e2e1b5c3cc8758811305142f784310576266423283ed0daa25e4042875916c2022419883910d4e1cc410b406988620a243e8889f00d20fdc043ca25135101a6026800d09de129c001851f0bde0aec12b803d083a036c4cc8393071e069c3794015802a01a200ec3f50371005601d80150ff201bc00e401580060abc026800d0a3e00542f188d7050e1e4439a878d14961e1c54587d1113e0a2403c87f901ae0354472407980061e3c388878d0e7a1e1c4bc8933001a178c026851f0ac2129c2778c8716aa24642cc8597042a037200ac01500d307c4028c87d055d00ce54b832f09d2089c1fc4015802a01444e289910065014643e80148067205455540158006003400d8014803b003400d8002802b28643fc400d800e013400a800300660034165801c806700ec028803311ad0146006839f0cba00ec00180150bc60134293860900a210ec17f861307ea1c2c3c3823d12f20a24082838508c207642ad832507ed01460068068802b00540034033801a197402b8003073e0e14105809307f607e427f81bf093a22ac0a781dd07e500760ec82490cba0e7c1b4838504161ea417880930ae6127c09c82e2802b0034019801500ae0a5c0478868802b00341b68452801b001c00e8079001a005404a804d00062b843c8873500a2324414b82cb1836118439287a90ab22172028c00315c21e4439a878712f210dc2f1826b0fda014442f809f015e021c23387a305362dcc13f811b06fa1b42057c0030fde0fc414f832704d902560198079002a003400e8003052e02bc14b809511b221a43698249030a1dba04ac0030492194c04a82f305d60e8c09580f8814f17bc1c5405984ae0aec162816b0eb100560068003003a01342188059028a02b410880a70a4e178c570867b0e36261414e82970f260c1c23586ab066203fc0298015072e1a8407640a7803a000c02c8297014e02be01787a910d1029e00e8059000601340068297028a10c4056821100f213c42ea87750eee1dfc499892b01ea1cd45cb8b51042e0e34001809510d2097c053879d11cd029e001804d01062bd4281856703c902561248653189616d417584ff04520ff202cc00d08620074001804d00f200cc29385e315c2048c16587870f1a1e444bc8a4b0e6a046c0548b970f461fbc0bc87e100b21f8c26f832702f210c4051822515860c141d486c908be25d407c8bcf025a290202cc9790daa10c4001804d0cde0aec162875904ae02140e784fb041e0e4437b83090d2100ce03c80490ff5003600e805900f200343048033069609ca019c079006602ec031c0b717b5016603c803301dd014602682cb000500ce001800d0bc60134293801d06e213c40198003003a013400685270bc601e41b884f115ee02dc0158033852e1ea4031402b90be1daa006c079001a04c4135865300ba02ec205828f08310036015800d00f2000c0178aaa8057000c006802f00f2217c40a400d801a0074015803300f100360068b1500f1003603c802b003a0034019ca370065003603c801d009a13c4253802b0baa1dd449980370eee03d44e3892b0efa00340b889d900670a5c031400d81462d445b580b70ca613c4253898f041a090428786210872189c2038435145617dc08580a70786122400686b3084e17040e981a50eb900ae3fd86530056188c2a2862105ce2ada00ec007007601e4144810300060134063801d13e21e4439a878d14961e4c355878712f21e3c21b8af9028a178c293836b06ce02b438d8331042e298c053811b0b76301c2de805500a60e5c28187090e0e19a41be817503aa068a00ec0790006031c2f1804d0a4e00ec57c836b06ce01bc46b8317050e1e1c3c9878d0f221b544bc8a4b0e6a046c053801d10be025200ec03b00de235c144804d094e007451282610076) (q (ReplayFast.packedGroup 6 0x300c3ef812103b610042c280210baa22bc3ba87810eee108421284330daa25e463686cb126e01bc5a689270bca10341cc834d01061aec28881df029a231c040800100da0ed451a80a30059000600080a1024d00b60d9800d0016000c1eb8bbd189e156c0798a23031e08aa010c7e301fa00b408e8020805b04841af81190306010c08f80fb0ed5008e015800b02420f8c18f802301ee1daa015c0330ba6002c009813f18cd008600a806500420442013c0b90ed500860788a16802b10241708a168027003400a8013005d0076601801a8027004c0058c030055004e00e8013004e008414b87ae804f000c009804d09ea17543bb892b0eea0efc005886d05f2039441b4021803a000c009804d001a13d42ea877f0e6a1ddc495877512f20efc0058021004e00c42188145015a0d5c5648917023600d44198121161e1cdc4d48b3712ba0bbc0164035801a000c009804d09ea17543ba8979006a1c5c316877d0e22002c41482c104662d3a018c027003a004c14b851c80570074001801b0019009e00e829900250086009801d002a0d0200ec01d002a1fec02487de803b000c009804d001a13d42ea877f0e6a007421883570eee24ac5cb80a9138e1dd44bc8933047e02d460383c3159216f408d80210f461c5c0bb862d16c206f403e8ace8043004c02684f5003a003400185d50eea25e4218877f0e6a1ddc49580b51592046c603823f06ae2e5c05489c70f461c5c0bb862d05821f8200ec01d00260054008c0110ff500760018013003a013401882830fc20a54009401d802a1fea009c00d077e004c00ac0030bc60034026803312c20082006c01500560034345401580760034005801d002a243c3a582b2803b000c006800b0bc60a24014812118ce015c58787370146014400e843b07ee184c3c387930daa1aac16281cd04d2047c027837b004e0404033813b00ee01d417182e880a30034028401d801a002c00e80e503d50076006801c80af0034005804d0a1e146c0308086802b07ac01d890f0caa05bc052400d802a002c0a98057001a062c32e80070006178c005821303bd003600682da80af00540a9800b001a015c0c5844d0caa0d6a02bc0570665003600a8073000600340058068802b01e40158345005601e402e88d904a6197400a88d480bb00ac03c86550e96276c02e40798016021421d807901110216005808500d3113414b80910caa0d24034818b02de112c59d409180160242044c00700bf088c02f82290709021e39b812103de07f417940698caa01a2042c0850ba6002c0438007048a1974633820302aa27bc3c68971022d021e21d80798006013427a8078810b113414c87c50e96213203cc51b001d01be15e85690e59018632d82c28087180c030403d946e0cd404f402b83e200f4021802a80af1954126402b8016039c02b802b0caa1124034c43f166d015e426865508922ffc5bd8626801b178c00640438086005600a804c808700ec01e80070cba002c12280030086178c02683fb04160e1408280930ab611840c684f102c5010e003803b00ae002c0158037909a0ffc487402b866e2c3a010c033005e010c00380210016091401580370f5220cc39b819d009625741384037885e000c2f1804d094e13c41b885d50a1e145429287750eee1dfc499892b0e6a00dc5cb815d02b62a642ad85690b621bcc1c687b080571f7c60187e08043010c003829704f6002c12287df161e1cdc0ce8021128200ac00185e3001601342788773054e0dc2021c42f0006013414c82950fc2048c45787ef09e205e2017c0330086002c003802f109a2c3c39b819d00422244138402f8006002c026810d0386194c01784210486129c27887ab0fbe108c3ba877f049e080449987350ab60e3454c84db17de1254191813b02920504376800506ea069c41940438066001c14c800b000601343fd803103fe1f8a019c03b006500e63df879c8067002c01981eb0e6e06740258baf04e1004e01d890f00161fe41448051052607ac052835506be17dc0b684150c490036541804c8017004c005804d001a005635a8002802701a40098043007221a41bc8015009a129c001800d0ac2002c2c281d70a3e2bac3ba87770efa263c49989c70e2205d43bc84c10b32165c11781a9060e08c43864039808601a4009800d0b0a002c0eb8003009a147c32a874b0d5a11343d78853125a00e415a810915d602b442887750eee1df42f786d51256271c037825b080a0f1418483070dce109c1ee825c804b012c19f40138086002c006804d00d200944348379002602ca012c06900860034005804d0a3e009401c825f13b205c403c80868073271442d876113d21d72012c00d0006002c2c281d7009a17543ba8933004a00e43d78c1306f10096026800d0a3e002c0248085004a24b412f89d902e2021e4c782a4810b002c006804d0a3e0124012892d00f327640b8898f02f10096005800d0b0a075c026851f000617543bb89c705ea00d43be871105ca1dfc39a80f512561dd44bc8b35015a10c42dc85bd075e0f1408d84c306121c5c0ba8427004a1ac2034c00b02c2002c021829700910056001800b009a00342c281d70baa1df43888777138e147c2b084a7131e166400a8596808701e4426806900861d2c419407980d2039c0054069801a000c03481fa80df0034001804d0952) (ReplayFast.packedGroup 6 0x82c02b862b005601ac24f8181082d005e00183d907ea03ac17d83cf008e11042e3826707ca0c740178006802b0abc00685e3002a28b4003800301a50056000800508760052000c019001a0004020800307f6001404a806900960c0405f809e8003000c1fd80b5010a00141db80b70066019c21080b1000e00041578299142e005c03e80be800300340f5889909e6005c0008b06800700ec001400b86260f3c1e080788007003400e87fb0006243c00580410032100c14b886910721dbc0168024803b002c0018005002202cc00c80290ff2235c472828907ee253c1d582570bd21c4c4a885a7094a143c00e4029803202cc0088005086e00a43f687ef0fc617a44f78ad70f1a028c5258275136217340674029800a006400880b313b200c200cc011012a00a42e285cd097d002e01b800d000a000c157800b068a319c00c87df0fde31540918071025213cc0038249013500660068437028a0a64055884113d608441d58a4b12562f7c3998777106a306c57f824b08c2001c1ce830e80170254002843700fe0064003824900a21dac14c800a80331e24006400b812a092403140038006243c3fd801900720d02001c00b000600e612f80110071000e01e800b07ae001405980450fa2227c3fc886711ae0fdc2f480ad028a10dc4f789a1130a211c13b87870f260c1439887990daa1aac0268217066204f41b2805500b22e2c0014045801a02cc0088005086e00c43f185e9145a001c04182490172014405e8a16806300340088115086e051433a8297015a21445f189ef13422f7c3c98071130a0c141d486ab122a118401880ff010602e42e280e1083e2cea01ec00b07e20edc019c255018e00a6008805c801700340058c67000a00a41a2803318aa0a6403884f300e900ce00687df015a01c4279803c8017001400680b100ce003c05f8045009601440378377033e09241d340058076002c1578019000a319c019800d019a023c003809d89e61ca2040c07d0edd0016005800480f308f404e8080801701b400880cb006a1734018400598ce00a400c800d0016319c002842f00f20a643f185e9145a01d6003824900ea026e028876a80f30034005842f18ce001441a85e9145a00f601e800680c701443ab403d8492014403a87568067319c09080af038a1efc0d9851102ca077a002c00518cd00be2e2803c800b0b1c13282d902ca00144ba84008017002c46b802f0cea018c51b402f801600561a288d68017002c00a40278b8a173400b8360802b319c014801500330d6c3fd4015812a003c00c8299004e00bc00a85e30bd209943f14015801a108400a8a2d00f2001a00cc095003200bc20482e11132005c019875680ff025409080af00a20c0c02e402f812a003c03f83d5005e0c02006c03b001901ce068809a801b003403940238112008c2ef40d58caa02242098622814b195405240d181222732067c3050061032e02189c5009e0bf2064c0890a8a0224048862305ce2262039cc67138a010c008804f05fa01ca000c41b0001031e3418000818b111c00040c39602000205ec147000102ee214800081732f4400040b785a2000205ac31b000102ce5a380008163034400040af83220002054c2190001029e1c08000814b02c400040a18686000204fc2090001026e0bf8000812b061c000409191a60002044c3110001021e5c08000810b08ec0004083892e000203fc3cb000101f650f800080f329ac000407597aa0002039ca01000101be635800080db0d64000406994de0002033c07f000101964e4800080c322c4000405d93c2000202bc173000101464ad8000809f1e94000404d83c60002022cbf30001010e4d28000807b15ec0004035955a0002019ca73000100c62668000805f065c000402d86320002001c003061900ae29e80008047151c00040218992000200ec4cb0001005e2588000802714ec0004011832a0002007c3150001003610280008017000405d89a4800712ec000c0330016003c14c8011001a000c000804d0bc6309c27887a903ad002e0098017001620fc601800e802f003c006800b0006008400e8c030036005c003401d801a002c00780210002000c00e84371806006c4248151115d008601e87de803b002c426882f13b1005e3298280801f174c009800b18ce19d439b833504e209e404f80bd0889000600083670002004c445800f02ae20dc14c87e4801f00043f28001052e214a000c021001e005c0018001001a002c00e4019817608e200bc609005e0032007c00f04420082007c001001e008400988d902ae0d6a007c013001e008400086470016300a007c001053200840058c030006178c006804d0ba600b40ed840102a217543ba87770efe25e439a8023006220d45a6806f0056005c007852500320f44041851103be03640a6875701f6288a00cc00d0016000c2328a6509220ad409d81de802f000c0268001001a05442ea87770eea25e40058031106a00ac0378b4d138e1e0433f8013084a10cc1e883a101060524371851103be053446380c5002e0c2c5fd8a22802f011406f8019002e277a018c2c7023a077a011c00b0242000c0db810f02d21d5a010c0330042008c28e402d826e1eaa015c04d126e1792011c2970001008614c80018056007c015800300460134253800b002600343f687a30ff6178c57c85d309e2))) (q (q (ReplayFast.packedGroup 4 0x514633830f08c2004400380bb0016103c20a804108062c9a008c00d15fe1dfc39a84910862026441f400b80020e5404480130015000e0068001000a003c00183950112319c169843d015208742be82f100ee01ec07c400f872a032404c8072800b319c000801f0036000404380068007003c00080890ca6004c13780210116009a000c00303e2001400087fb121e000c14b8869020e04a415085c5010100160068001121e1fec00c88d9000a02b400b80030022009400380c504ea158427985d50eea1ddc499892b00c220740d080c318ed006600c8017800200da00ac1070541000600180050002005401483d904a6005c3fc80ad003a00ac47283ab087602cc04683f70a420492015c001002a00a400b800307b20fd407582fb079e11042e280a100b5007600680150002000c01483d9002e001c015801c802f003400183d904a6005c1de8005087624dc4da802e802f00340038017003b0104001820b01260072014c015000200a4016802f001a0a24059812f07ed00be39b89d901960132016c01500060094003402b873e0fd4385823d0b6a024c16480a6805300342f180050052001c015843b145900ae006867504be027459b402980060096006808300ca0e1411383fc802b000c00a83d903e6319a00ec003073e017c1ec800508b2) (ReplayFast.packedGroup 2 0x191c57f87750f021ddc3be8971126625e4355892b0e220bdc0038299007e1eac41a80c1059e28745b082bf07a2050c118805313fe1662003cb6d043d001612c80008007000c002806d006a010c0278bae800b000c036800100920a5c4e28043009e1d72001c2af0002025c00680030002001400783950112)) (q (ReplayFast.packedGroup 1 0xc06a86550046001400383490122002463b8042800f0abc00080030112319c00a800d0002000c0a5800506da13cc63380d50156195405280890ac2) (ReplayFast.packedGroup 0 0x3b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401419 : (runProg 6 (evenMask 217) (s2401419,get4 s2401419 0) p2401419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h64 h73 h76 h84 h92 h94 h96 h100 h116 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401419 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3963,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1125,(R u100 Z2266 100),(R u121 Z3144 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4062,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1347 28),Z2430,Z3341⟩,⟨⟨(R Z678 u30 30),Z4158,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u101 (R u65 Z1703 65) 101),(R u101 Z2732 101),Z3672⟩,⟨(R Z885 u20 20),(R u37 (R u7 Z1973 7) 37),Z2857,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1169 71),Z2329,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u1 Z405 1),Z4098,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1469 u30 30),Z2486,Z3446⟩,⟨(R u7 Z720 7),Z1765,Z2768,Z3719⟩,⟨Z917,(R u100 Z2055 100),Z2887,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4026,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1221 84),Z2361,Z3291⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4126,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,Z1571,(R Z2562 u58 58),Z3545⟩,⟨Z765,(R (R u100 Z1869 100) u116 116),Z2793,Z3782⟩,⟨(R u84 Z1002 84),(R (R Z2138 u44 44) u58 58),(R u57 Z2928 57),Z3924⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,(R u121 Z1268 121),Z2382,Z3317⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,Z1598,Z2632,Z3620⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),Z2811,Z3825⟩,⟨Z1064,(R (R Z2195 u44 44) u59 59),Z3105,(R Z3943 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1135 7),(R u37 Z2285 37),Z3158⟩,⟨⟨(R u7 Z344 7),Z4084,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1381,Z2437,Z3382⟩,⟨⟨Z685,Z4162,Z685,Z685⟩,Z1732,(R u101 Z2740 101),Z3691⟩,⟨Z895,(R u101 (R u71 Z1999 71) 101),Z2862,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4012,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1175 71),Z2335,Z3211⟩,⟨⟨Z447,Z4114,Z447,Z447⟩,(R Z1494 u94 94),(R u57 Z2493 57),Z3454⟩,⟨(R u71 Z736 71),Z1817,Z2772,Z3754⟩,⟨(R Z938 u20 20),Z2064,Z2899,Z3902⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4030,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u96 (R u84 Z1226 84) 96),Z2367,(R u96 Z3297 96)⟩,⟨⟨Z500,Z4130,Z500,Z500⟩,(R u96 Z1581 96),(R (R Z2588 u116 116) u122 122),Z3569⟩,⟨Z776,(R u37 Z1879 37),Z2797,Z3787⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z2143 u44 44) u58 58),(R u121 Z2941 121),Z3928⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4048,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1279 121),Z2389,Z3322⟩,⟨⟨(R Z620 u5 5),Z4146,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z2644 u116 116) u123 123),Z3642⟩,⟨(R u65 Z851 65),(R u37 Z1908 37),Z2824,Z3829⟩,⟨Z1076,(R Z2220 u123 123),(R u57 Z3112 57),(R Z3949 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3976,Z35,Z35⟩,(R u7 Z1146 7),(R u101 Z2307 101),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4088,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z3388⟩,⟨⟨(R Z701 u94 94),Z4166,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u100 Z1750 100),Z2754,Z3703⟩,⟨(R u84 Z903 84),Z2026,Z2871,Z3878⟩⟩,⟨⟨⟨Z87,Z4016,Z87,Z87⟩,Z1198,Z2342,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z456,Z4118,Z456,Z456⟩,(R Z1498 u94 94),(R u121 Z2519 121),Z3483⟩,⟨(R u71 Z745 71),(R u100 Z1849 100),Z2781,Z3759⟩,⟨(R u84 Z947 84),(R u57 Z2076 57),(R Z2908 u116 116),Z3906⟩⟩,⟨⟨⟨Z259,Z4034,Z259,Z259⟩,(R u57 Z1242 57),Z2373,Z3304⟩,⟨⟨Z538,Z4134,Z538,Z538⟩,(R u96 Z1585 96),(R (R Z2593 u116 116) u122 122),Z3581⟩,⟨(R u96 Z798 96),(R u101 Z1890 101),Z2801,Z3803⟩,⟨Z1027,(R Z2166 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3933⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4054,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2409,Z3328⟩,⟨⟨Z635,Z4150,Z635,Z635⟩,(R u96 (R Z1657 u92 92) 96),Z2649,Z3649⟩,⟨Z864,(R u101 Z1935 101),Z2837,Z3837⟩,⟨(R Z1098 u30 30),(R u100 Z2251 100),(R u57 Z3123 57),(R Z3953 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3999,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1161 71),(R u101 Z2317 101),Z3187⟩,⟨⟨(R u71 Z369 71),Z4092,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1410 28),Z2471,Z3437⟩,⟨Z705,(R u100 Z1754 100),Z2762,Z3712⟩,⟨Z907,(R u100 Z2048 100),(R Z2881 u64 64),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4021,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u96 (R u84 Z1213 84) 96),Z2346,(R Z3259 u123 123)⟩,⟨⟨Z484,Z4122,Z484,Z484⟩,Z1565,Z2537,Z3505⟩,⟨(R u71 Z751 71),(R (R u100 Z1865 100) u116 116),Z2788,Z3775⟩,⟨Z958,(R u121 Z2096 121),(R u57 Z2924 57),Z3920⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4040,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1251 57),Z2377,(R u96 Z3308 96)⟩,⟨⟨(R u28 Z549 28),Z4138,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1590,(R Z2615 u59 59),Z3593⟩,⟨Z811,(R u101 Z1896 101),Z2805,Z3816⟩,⟨(R Z1046 u5 5),Z2181,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z3938⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4058,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2418,Z3335⟩,⟨⟨Z652,Z4154,Z652,Z652⟩,(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3665⟩,⟨Z881,(R u101 Z1940 101),Z2850,Z3860⟩,⟨Z1108,(R u100 Z2257 100),(R u121 Z3137 121),(R Z3957 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1126 u94 94),(R Z2272 u76 76),(R u121 Z3149 121)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,Z1358,Z2432,Z3351⟩,⟨⟨Z679,Z4159,Z679,Z679⟩,(R u101 (R u65 Z1704 65) 101),(R u101 Z2734 101),Z3674⟩,⟨(R u84 Z891 84),(R u37 (R u7 Z1974 7) 37),Z2858,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1171 71),Z2330,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z440,Z4099,Z440,Z440⟩,(R Z1470 u30 30),Z2487,Z3447⟩,⟨(R u7 Z722 7),(R Z1787 u36 36),Z2769,Z3722⟩,⟨Z928,(R u100 Z2056 100),Z2888,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,(R u96 Z1222 96),Z2362,Z3292⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4127,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,Z1572,(R Z2563 u58 58),Z3563⟩,⟨Z769,(R (R u100 Z1870 100) u116 116),Z2794,Z3783⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z2140 u44 44) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3925⟩⟩,⟨⟨⟨Z290,Z4045,Z290,Z290⟩,(R u121 Z1270 121),Z2383,Z3318⟩,⟨⟨Z602,Z4143,Z602,Z602⟩,Z1605,Z2639,Z3632⟩,⟨(R u65 Z845 65),Z1905,Z2813,Z3826⟩,⟨(R Z1072 u69 69),Z2205,(R u57 Z3106 57),(R Z3944 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1137 7),(R u37 Z2294 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4085,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1389 u92 92) u123 123),Z2444,Z3384⟩,⟨⟨Z691,Z4163,Z691,Z691⟩,(R Z1734 u36 36),(R u101 Z2742 101),Z3692⟩,⟨Z899,(R u101 (R u71 Z2000 71) 101),Z2863,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4013,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1177,Z2336,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z452,Z4115,Z452,Z452⟩,(R Z1495 u94 94),(R u57 Z2497 57),Z3458⟩,⟨(R u71 Z739 71),(R u100 Z1845 100),Z2773,Z3756⟩,⟨(R Z940 u20 20),(R u57 Z2067 57),Z2901,Z3903⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4031,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u84 Z1227 84),Z2369,(R u96 Z3299 96)⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R u96 Z1582 96),(R (R Z2589 u116 116) u122 122),Z3570⟩,⟨(R Z779 u32 32),(R u37 Z1880 37),Z2798,Z3789⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2145,(R u121 Z2942 121),Z3929⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4049,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1288,Z2392,Z3324⟩,⟨⟨(R Z621 u5 5),Z4147,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z2645 u116 116) u123 123),Z3644⟩,⟨(R u65 Z853 65),Z1931,Z2829,Z3830⟩,⟨Z1077,(R Z2221 u123 123),(R u57 Z3116 57),(R Z3950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3977,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1148 7),(R u101 Z2310 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z366 71),Z4089,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1397 28),(R (R Z2460 u44 44) u64 64),Z3390⟩,⟨⟨(R Z702 u94 94),Z4167,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u100 Z1751 100),Z2757,Z3707⟩,⟨(R u84 Z904 84),Z2031,Z2875,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4017,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1203 u20 20) u32 32),Z2343,(R Z3237 u59 59)⟩,⟨⟨Z458,Z4119,Z458,Z458⟩,Z1499,(R u121 Z2523 121),Z3486⟩,⟨(R u71 Z746 71),(R u100 Z1851 100),Z2783,Z3760⟩,⟨(R u84 Z948 84),(R u57 Z2080 57),(R Z2910 u116 116),Z3908⟩⟩,⟨⟨⟨Z261,Z4036,Z261,Z261⟩,(R u57 Z1244 57),Z2374,(R u96 Z3305 96)⟩,⟨⟨(R (R Z540 u73 73) u76 76),Z4135,(R (R Z540 u73 73) u76 76),(R (R Z540 u73 73) u76 76)⟩,(R u96 Z1586 96),Z2594,Z3583⟩,⟨(R u96 Z800 96),(R u101 Z1891 101),Z2802,Z3805⟩,⟨Z1028,(R Z2167 u122 122),Z3052,Z3934⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4055,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2412,Z3331⟩,⟨⟨Z641,Z4151,Z641,Z641⟩,(R u96 (R (R Z1658 u92 92) u94 94) 96),Z2652,Z3651⟩,⟨Z869,(R u101 Z1936 101),Z2839,Z3854⟩,⟨(R Z1102 u30 30),Z2252,(R u57 Z3124 57),(R Z3954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4000,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1163 71),(R u101 Z2320 101),Z3192⟩,⟨⟨Z386,Z4094,Z386,Z386⟩,(R (R u28 (R Z1415 u20 20) 28) u32 32),Z2477,Z3439⟩,⟨(R u7 Z713 7),Z1755,Z2764,Z3713⟩,⟨Z908,(R u100 Z2049 100),(R Z2883 u64 64),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4023,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1215 84),Z2348,(R Z3260 u123 123)⟩,⟨⟨Z485,Z4123,Z485,Z485⟩,Z1566,Z2541,Z3524⟩,⟨Z758,(R u100 Z1866 100),Z2790,Z3776⟩,⟨Z969,(R u121 Z2102 121),(R u57 Z2925 57),Z3921⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4041,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1253 57),Z2378,(R u96 Z3309 96)⟩,⟨⟨(R u28 Z552 28),Z4139,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1592,(R Z2616 u59 59),Z3596⟩,⟨(R u1 Z814 1),(R u101 Z1898 101),Z2806,Z3820⟩,⟨Z1051,(R (R Z2191 u44 44) u59 59),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4059,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1341,Z2420,Z3337⟩,⟨⟨Z653,Z4155,Z653,Z653⟩,(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z3666⟩,⟨Z882,(R u101 Z1941 101),Z2853,Z3861⟩,⟨Z1109,(R u100 Z2260 100),(R u121 Z3138 121),(R Z3958 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1127 u94 94),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z342 7),Z4064,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1367 u59 59),Z2434,Z3352⟩,⟨⟨Z680,Z4160,Z680,Z680⟩,Z1712,(R u101 Z2736 101),Z3677⟩,⟨(R u84 Z892 84),(R u101 (R u71 Z1988 71) 101),Z2859,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1172 71),Z2332,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z441,Z4100,Z441,Z441⟩,(R Z1472 u30 30),Z2488,Z3451⟩,⟨(R u7 Z725 7),(R Z1788 u36 36),Z2770,Z3733⟩,⟨Z932,Z2057,Z2889,(R Z3896 u76 76)⟩⟩,⟨⟨⟨Z152,Z4028,Z152,Z152⟩,(R u96 Z1223 96),Z2365,(R u96 Z3294 96)⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,(R Z1574 u32 32),(R Z2565 u58 58),Z3566⟩,⟨Z771,(R u37 Z1873 37),Z2795,Z3784⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z2141 u44 44) u58 58),(R u121 Z2939 121),Z3926⟩⟩,⟨⟨⟨Z293,Z4046,Z293,Z293⟩,(R u121 Z1274 121),Z2385,Z3319⟩,⟨⟨Z605,Z4144,Z605,Z605⟩,(R u96 Z1641 96),(R (R Z2641 u116 116) u123 123),Z3633⟩,⟨(R u65 Z847 65),(R u37 Z1906 37),Z2815,Z3827⟩,⟨(R Z1074 u69 69),(R Z2217 u123 123),(R u57 Z3110 57),(R Z3946 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3972,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1139 7),Z2299,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4086,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1390 u92 92) u123 123),(R (R Z2456 u44 44) u64 64),Z3385⟩,⟨⟨Z693,Z4164,Z693,Z693⟩,(R Z1735 u36 36),(R u101 Z2745 101),Z3694⟩,⟨(R u84 Z901 84),Z2011,Z2865,Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4014,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2340,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z453,Z4116,Z453,Z453⟩,(R Z1496 u94 94),(R u57 Z2499 57),Z3469⟩,⟨(R u71 Z740 71),(R u100 Z1846 100),Z2776,Z3757⟩,⟨(R u84 Z944 84),(R u57 Z2070 57),(R Z2906 u116 116),Z3904⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4032,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u96 Z1228 96),Z2371,(R u96 Z3300 96)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,(R u96 Z1583 96),(R (R Z2591 u116 116) u122 122),Z3572⟩,⟨(R u96 Z787 96),(R u37 (R Z1888 u5 5) 37),Z2799,Z3791⟩,⟨Z1023,Z2156,(R u121 Z2943 121),Z3930⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4051,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1313 u30 30) u58 58),Z2404,Z3325⟩,⟨⟨(R Z625 u5 5),Z4148,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z2646 u123 123),Z3645⟩,⟨(R u65 Z856 65),(R u101 Z1933 101),Z2833,Z3833⟩,⟨Z1082,(R Z2222 u123 123),(R u57 Z3117 57),(R Z3951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3978,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1149 7),(R u101 Z2311 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4090,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1398 28),(R (R Z2461 u44 44) u64 64),Z3427⟩,⟨(R Z703 u94 94),(R u100 Z1752 100),Z2758,Z3708⟩,⟨(R u84 Z905 84),(R Z2033 u36 36),Z2878,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4018,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1209 84),Z2344,Z3246⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,Z1553,(R u121 Z2525 121),Z3495⟩,⟨(R u71 Z748 71),(R u100 Z1853 100),Z2784,Z3762⟩,⟨(R u84 Z950 84),Z2086,(R Z2911 u116 116),Z3914⟩⟩,⟨⟨⟨Z264,Z4037,Z264,Z264⟩,(R u57 Z1245 57),Z2375,(R u96 Z3306 96)⟩,⟨⟨(R (R Z541 u73 73) u76 76),Z4136,(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,(R u96 Z1588 96),Z2597,Z3589⟩,⟨(R u96 Z804 96),(R u101 Z1892 101),Z2803,Z3806⟩,⟨Z1030,(R Z2168 u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3935⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4056,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1338 u92 92) u122 122),Z2414,Z3332⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4152,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u37 (R u1 Z1666 1) 37),Z2658,Z3661⟩,⟨Z871,(R u101 Z1937 101),Z2841,Z3858⟩,⟨Z1103,(R u100 Z2254 100),(R u121 Z3132 121),(R Z3955 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4001,Z61,Z61⟩,(R u71 Z1165 71),(R u101 Z2322 101),Z3198⟩,⟨⟨(R u1 Z392 1),Z4096,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R u28 (R Z1416 u20 20) 28) u32 32),Z2482,Z3443⟩,⟨(R u7 Z714 7),Z1758,Z2765,Z3716⟩,⟨Z910,Z2051,(R Z2884 u64 64),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4024,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u96 Z1217 96),Z2356,(R Z3262 u123 123)⟩,⟨⟨Z486,Z4124,Z486,Z486⟩,Z1568,Z2544,Z3527⟩,⟨Z759,(R (R u100 Z1867 100) u116 116),Z2791,Z3778⟩,⟨(R u84 Z997 84),(R Z2112 u73 73),(R u57 Z2926 57),Z3922⟩⟩,⟨⟨⟨Z284,Z4042,Z284,Z284⟩,(R u57 Z1254 57),Z2380,(R u96 Z3310 96)⟩,⟨⟨(R u28 Z558 28),Z4140,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1594,(R Z2618 u59 59),Z3611⟩,⟨Z833,(R u101 Z1899 101),Z2807,Z3823⟩,⟨Z1054,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4060,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1342 28),Z2424,Z3338⟩,⟨⟨Z663,Z4156,Z663,Z663⟩,(R u101 (R u65 Z1692 65) 101),Z2722,Z3668⟩,⟨Z883,(R u37 (R u7 Z1962 7) 37),Z2855,Z3862⟩,⟨(R Z1123 u94 94),Z2261,(R u121 Z3142 121),(R Z3959 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1128 u94 94),(R u37 Z2281 37),Z3155⟩,⟨⟨(R u7 Z343 7),Z4083,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1379,Z2435,Z3372⟩,⟨⟨Z682,Z4161,Z682,Z682⟩,Z1729,(R u101 Z2738 101),Z3689⟩,⟨(R u84 Z894 84),(R u101 (R u71 Z1997 71) 101),Z2860,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4010,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1174 71),Z2333,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z444,Z4102,Z444,Z444⟩,Z1487,(R u57 Z2490 57),Z3452⟩,⟨(R u71 Z733 71),(R u100 Z1799 100),Z2771,Z3750⟩,⟨Z935,Z2061,Z2894,Z3898⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4029,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u96 (R u84 Z1225 84) 96),Z2366,Z3295⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R u96 Z1580 96),(R Z2567 u58 58),Z3568⟩,⟨Z773,(R u37 Z1875 37),Z2796,Z3786⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z2142 u58 58),(R u121 Z2940 121),Z3927⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4047,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 Z1276 121),Z2388,Z3321⟩,⟨⟨Z609,Z4145,Z609,Z609⟩,(R u96 Z1642 96),(R (R Z2642 u116 116) u123 123),Z3635⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),Z2817,Z3828⟩,⟨(R Z1075 u69 69),(R Z2219 u123 123),(R u57 Z3111 57),(R Z3947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z3973,(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,(R u7 Z1145 7),(R u101 Z2304 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4087,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1391 u92 92) u123 123),(R Z2457 u44 44),Z3386⟩,⟨⟨(R Z699 u94 94),Z4165,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u100 Z1749 100),Z2753,Z3696⟩,⟨(R u84 Z902 84),Z2025,Z2869,Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1186,Z2341,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z455,Z4117,Z455,Z455⟩,(R Z1497 u94 94),(R u121 Z2516 121),Z3470⟩,⟨(R u71 Z742 71),(R u100 Z1848 100),Z2780,Z3758⟩,⟨(R u84 Z945 84),(R u57 Z2074 57),(R Z2907 u116 116),Z3905⟩⟩,⟨⟨⟨Z247,Z4033,Z247,Z247⟩,Z1235,Z2372,(R u96 Z3303 96)⟩,⟨⟨Z519,Z4133,Z519,Z519⟩,(R u96 Z1584 96),(R Z2592 u122 122),Z3575⟩,⟨(R u96 Z794 96),(R u101 Z1889 101),Z2800,Z3801⟩,⟨Z1025,(R Z2164 u122 122),(R u121 Z2944 121),Z3932⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4052,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1322,Z2408,Z3327⟩,⟨⟨Z628,Z4149,Z628,Z628⟩,(R u96 (R Z1656 u94 94) 96),Z2648,Z3647⟩,⟨Z859,(R u101 Z1934 101),Z2834,Z3835⟩,⟨Z1089,Z2250,(R u57 Z3118 57),(R Z3952 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3979,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1158 71),(R u101 Z2313 101),Z3186⟩,⟨⟨(R u71 Z368 71),Z4091,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1404 28),Z2465,Z3433⟩,⟨(R Z704 u94 94),(R u100 Z1753 100),Z2760,Z3710⟩,⟨(R u84 Z906 84),(R Z2034 u36 36),(R Z2880 u64 64),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4020,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 Z1210 96),Z2345,(R Z3258 u123 123)⟩,⟨⟨Z483,Z4121,Z483,Z483⟩,Z1564,(R u121 Z2529 121),Z3498⟩,⟨(R u71 Z749 71),(R u100 Z1859 100),Z2786,Z3763⟩,⟨(R u84 Z952 84),(R u121 Z2093 121),(R u57 Z2923 57),Z3919⟩⟩,⟨⟨⟨Z267,Z4039,Z267,Z267⟩,(R u57 Z1248 57),Z2376,Z3307⟩,⟨⟨Z547,Z4137,Z547,Z547⟩,(R u96 Z1589 96),Z2600,Z3591⟩,⟨(R Z806 u76 76),(R u101 Z1895 101),Z2804,Z3809⟩,⟨Z1032,Z2170,(R (R (R Z3099 u116 116) u122 122) u123 123),Z3936⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4057,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1339 u94 94) u122 122),Z2415,Z3333⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4153,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u37 (R u1 Z1672 1) 37),Z2700,Z3663⟩,⟨Z873,(R u101 Z1939 101),Z2843,Z3859⟩,⟨Z1106,Z2255,(R u121 Z3136 121),(R Z3956 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1167 71),Z2325,(R Z3205 u122 122)⟩,⟨⟨(R u1 Z398 1),Z4097,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1447,Z2485,Z3445⟩,⟨(R u7 Z716 7),Z1763,Z2766,Z3718⟩,⟨Z915,(R u100 Z2054 100),(R Z2885 u64 64),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4025,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u96 (R u84 Z1219 84) 96),Z2358,(R Z3263 u123 123)⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4125,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,Z1569,Z2551,Z3534⟩,⟨Z762,(R (R u100 Z1868 100) u116 116),Z2792,Z3780⟩,⟨(R u84 Z999 84),Z2117,(R u57 Z2927 57),Z3923⟩⟩,⟨⟨⟨Z285,Z4043,Z285,Z285⟩,(R u121 Z1265 121),Z2381,Z3311⟩,⟨⟨(R Z568 u44 44),Z4141,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1597,(R Z2620 u59 59),Z3613⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),Z2808,Z3824⟩,⟨Z1058,(R (R Z2194 u44 44) u59 59),(R (R (R Z3104 u92 92) u116 116) u122 122),(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4061,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 Z1344 28),Z2427,Z3339⟩,⟨⟨(R Z675 u30 30),Z4157,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101),Z3670⟩,⟨Z884,(R u37 (R u7 Z1971 7) 37),Z2856,Z3863⟩,⟨(R Z1124 u94 94),(R u100 Z2263 100),(R u121 Z3143 121),Z3962⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401419 ok2401419)
