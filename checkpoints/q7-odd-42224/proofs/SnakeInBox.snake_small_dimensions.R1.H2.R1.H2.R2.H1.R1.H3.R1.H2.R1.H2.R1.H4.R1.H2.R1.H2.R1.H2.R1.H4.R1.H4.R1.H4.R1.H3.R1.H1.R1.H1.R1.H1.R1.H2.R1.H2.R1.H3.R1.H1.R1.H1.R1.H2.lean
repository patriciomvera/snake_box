import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2459268 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1105944) (lf 155653) (lf 155653)) (lf 1876133) (lf 1053962173398220994) (lf 8255299691)) (node (node (lf 1302673) (lf 109963645616186) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 51132995625029) (lf 140203907735787)) (node (node (lf 1677910035) (lf 139652204838996) (lf 1677910035) (lf 1677910035)) (lf 4501284809600976371738) (lf 68725987057741) (lf 8389492828)) (node (lf 12819112095) (lf 11953940561512800755716) (lf 15369789603) (lf 3195163))) (node (node (node (lf 1409359877) (lf 17046757502) (lf 1409359877) (lf 1409359877)) (lf 1368201) (lf 1062963875027648652) (lf 68726792478765)) (node (node (lf 5436088337) (lf 14362001472) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 118761551593620) (lf 508967238280806448)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 53332690001951) (lf 141304358887647)) (node (lf 35736342732825) (lf 56630687899719) (lf 1062977070778040484) (lf 3309867))) (node (node (node (lf 1122439) (lf 17046683672) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 53331750363153) (lf 132507057873069)) (node (node (lf 1812127763) (lf 17047249022) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 9076798002144061472918) (lf 1007699)) (node (lf 981871590655615122) (lf 8523341871) (lf 8265145767599913156766) (lf 141304291885280)) (node (lf 123156108116112) (lf 360328107062231048) (lf 9076870068535266394278) (lf 3260747))) (node (node (node (lf 9887797121270329483268) (lf 102266124582956) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59926672416805) (lf 8855378520966094717072) (lf 9298226494919463764140)) (node (node (lf 46731190509587) (lf 15301640271) (lf 46731190509587) (lf 46731190509587)) (lf 103366039732372) (lf 8255168603) (lf 139654554501334)) (node (lf 846763051944411276) (lf 1614019) (lf 123709622460577) (lf 3326217)) (node (lf 8338730055520019054755) (lf 8560262142083443753096) (lf 132506789404901) (lf 3244383)))) (node (node (node (node (lf 1106053) (lf 1105984) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 7315529805) (lf 15906726115)) (node (node (lf 1433735) (lf 117660227125306) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 50583239802948) (lf 140203907735727)) (node (node (lf 5838675991) (lf 131955757547606) (lf 5838675991) (lf 5838675991)) (lf 855787295844221082) (lf 51132995575837) (lf 17181941948)) (node (lf 14966579355) (lf 125908377215173) (lf 8634112179769926238370) (lf 3178785))) (node (node (node (lf 2483134469) (lf 524312) (lf 2483134469) (lf 2483134469)) (lf 1908913) (lf 778319) (lf 68727060930637)) (node (node (lf 10805715085) (lf 16107044928) (lf 10805715085) (lf 10805715085)) (lf 62126769446957) (lf 52232641372183) (lf 141303419363565)) (node (node (lf 50031738724379) (lf 139654083887216) (lf 50031738724379) (lf 50031738724379)) (lf 35738356244511) (lf 69825364418591) (lf 140203773386943)) (node (lf 53330676293661) (lf 127008023060679) (lf 1892455) (lf 3244351))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 101553901283135817486237712) (lf 139104396091621)) (node (node (lf 3025491222364862709779) (lf 117661166649416) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959840803) (lf 123709622509769) (lf 679987)) (node (lf 18143888236565) (lf 140200551866527) (lf 53332690051105) (lf 3187075)) (node (lf 3422855203) (lf 114912455614661) (lf 9076870067985174806694) (lf 3211601))) (node (node (node (lf 95118293049477) (lf 11543371820) (lf 95118293049477) (lf 95118293049477)) (lf 486413501586505740) (lf 5704933395) (lf 62129856929839)) (node (node (lf 46731190509573) (lf 16107044943) (lf 46731190509573) (lf 46731190509573)) (lf 4228177943) (lf 14967070875) (lf 8389615675)) (node (lf 2214846487) (lf 1613893) (lf 1153045214564909216) (lf 3211535)) (node (lf 1315075282931302404) (lf 876623) (lf 16175145191) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 1695879) (lf 1204359) (lf 1204359)) (lf 6912598055) (lf 6241755149) (lf 15772442795)) (node (node (lf 927837191354318982) (lf 131953878499386) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 50583239688212) (lf 9372026984762365821102)) (node (node (lf 86871553228934) (lf 126458870415456) (lf 86871553228934) (lf 86871553228934)) (lf 12685107357) (lf 105181121531399715726917660) (lf 69827243663455)) (node (lf 8191210140627843104918) (lf 117111747289221) (lf 486445941139456068) (lf 3326245))) (node (node (node (lf 2508919334607006007301) (lf 1695768) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 58827026571307) (lf 1827023) (lf 68726792429613)) (node (node (lf 14027071633) (lf 1695939) (lf 14027071633) (lf 14027071633)) (lf 11216124826914795126800) (lf 51682885550102) (lf 141303419347121)) (node (lf 10404369013426501148690) (lf 8523358271) (lf 123710025195735) (lf 1153061708313116862)) (node (lf 53330676293649) (lf 1646665) (lf 61029808136231) (lf 3195205))) (node (node (node (lf 1188989885118226436) (lf 116558702215196) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1053944579064430763) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 14161191059) (lf 131954818023496) (lf 14161191059) (lf 14161191059)) (lf 1466515) (lf 123159866687688) (lf 2023603)) (node (lf 414348759850450956) (lf 139650795946142) (lf 436900847076114464) (lf 3260675)) (node (lf 11208532131) (lf 119310502125705) (lf 57731273498697) (lf 3227987))) (node (node (node (lf 253969) (lf 123156845821996) (lf 253969) (lf 253969)) (lf 130304812884139) (lf 14430150867) (lf 69826438324327)) (node (node (lf 117108525670547) (lf 17046683727) (lf 117108525670547) (lf 117108525670547)) (lf 4161060886) (lf 68725987057755) (lf 8255266875)) (node (lf 4228112411) (lf 55531042054213) (lf 1859683) (lf 3326223)) (node (lf 15369281699) (lf 1679555) (lf 15638241481) (lf 3211631)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (lf 15503581351) (lf 14027432077) (lf 68727060930667)) (node (node (lf 2214731785) (lf 13422362688) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 118761551708356) (lf 62129856716849)) (node (node (lf 17593863946260) (lf 126459138850916) (lf 17593863946260) (lf 17593863946260)) (lf 139100906021021) (lf 53332690034775) (lf 69827176546366)) (node (lf 35736342749209) (lf 8412634141899923931268) (lf 130307497681093) (lf 3309863))) (node (node (node (lf 13221601413) (lf 15301640216) (lf 13221601413) (lf 13221601413)) (lf 10994736874783114616866) (lf 62127843418185) (lf 110016824881924623630434348)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 9076798002144061571270) (lf 9445818464107209818288)) (node (lf 120409073885339) (lf 4228341791) (lf 140202833862815) (lf 141304358904033)) (node (lf 123705863938193) (lf 57729796874309) (lf 495452590436827174) (lf 3342663))) (node (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (lf 26941055131685) (lf 123709085524113) (lf 130307497500845)) (node (node (lf 7748434236364146507923) (lf 14362001487) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466517) (lf 6241869907) (lf 135255098540210)) (node (lf 88521223348365) (lf 4362584096) (lf 141302345490649) (lf 3350935)) (node (lf 12013854883) (lf 7969930299079227113608) (lf 7584161893) (lf 3244381))) (node (node (node (lf 647199) (lf 138550008840236) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 14430134419) (lf 110620845065368920025317422)) (node (node (lf 14295474325) (lf 125358553464916) (lf 14295474325) (lf 14295474325)) (lf 549473243359494186) (lf 68725718605853) (lf 68727664902236)) (node (lf 6375858207) (lf 46734412128261) (lf 7181492323) (lf 3277077)) (node (lf 1417381) (lf 1925327) (lf 7315742819) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 10470088732) (lf 286725) (lf 286725)) (lf 15369281669) (lf 1679437) (lf 7449960491)) (node (node (lf 1433745) (lf 12482895930) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 51132995624981) (lf 132507192090799)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 105016045559963) (lf 53332555702301) (lf 141304224653501)) (node (lf 14966595743) (lf 117111747322053) (lf 15772475619) (lf 3244315))) (node (node (node (lf 2483101701) (lf 10469212184) (lf 2483101701) (lf 2483101701)) (lf 1908903) (lf 1695823) (lf 68727060930661)) (node (node (lf 5436219409) (lf 15033172032) (lf 5436219409) (lf 5436219409)) (lf 62125695688749) (lf 1761367) (lf 508967238012370992)) (node (node (lf 17044376608787) (lf 138553901154406) (lf 17044376608787) (lf 17044376608787)) (lf 1135011022429847708) (lf 69825498701855) (lf 141304358887615)) (node (lf 53328528777241) (lf 1468220762757857351) (lf 1044961022799544484) (lf 3326251))) (node (node (node (lf 1237127) (lf 94568469331996) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 62127843385361) (lf 139104127639781)) (node (node (lf 3422740499) (lf 13422420040) (lf 3422740499) (lf 3422740499)) (lf 483379) (lf 9076798001593970114710) (lf 1007667)) (node (lf 981886983952629915) (lf 8523341855) (lf 9371954918371161129118) (lf 141304291786976)) (node (lf 1335331) (lf 468414498119122952) (lf 8781695141208057757862) (lf 3293515))) (node (node (node (lf 95118293082253) (lf 11543248940) (lf 95118293082253) (lf 95118293082253)) (lf 216197523944275980) (lf 1728595) (lf 1957999)) (node (node (lf 15944596496389) (lf 15302516836) (lf 15944596496389) (lf 15944596496389)) (lf 4228276263) (lf 6376087579) (lf 8523849851)) (node (lf 846764701413179532) (lf 1630403) (lf 141302345441441) (lf 3178765)) (node (lf 1351717) (lf 647245) (lf 128108608659657) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 1597575) (lf 1204357) (lf 1204357)) (lf 15369281669) (lf 6241755205) (lf 15906726059)) (node (node (lf 1433759) (lf 123157785346106) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 50583239802900) (lf 140203773485287)) (node (node (lf 5838659603) (lf 138552827412566) (lf 5838659603) (lf 5838659603)) (lf 846779546229620890) (lf 68725718556701) (lf 16980476092)) (node (lf 12819095703) (lf 117111478853765) (lf 1876069) (lf 3178789))) (node (node (node (lf 2483200005) (lf 1597464) (lf 2483200005) (lf 2483200005)) (lf 1908873) (lf 909391) (lf 68727060930605)) (node (node (lf 14026940557) (lf 16912449600) (lf 14026940557) (lf 14026940557)) (lf 62125695672337) (lf 51682885648454) (lf 132507192107217)) (node (node (lf 10404224882845128286226) (lf 139654889193596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823350956091) (lf 105784551419033653416149022) (lf 1153061708850118878)) (node (lf 35736342700049) (lf 7896134315035445444742) (lf 61029942616103) (lf 3277119))) (node (node (node (lf 40133852209157) (lf 109961632350236) (lf 40133852209157) (lf 40133852209157)) (lf 129204361715875) (lf 101553901350691461298487312) (lf 132507057823949)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 123709622493385) (lf 67076786634802)) (node (lf 144131132739452940) (lf 105015844126878) (lf 53332689952801) (lf 3195139)) (node (lf 2886000675) (lf 119310502125765) (lf 1908841) (lf 3244369))) (node (node (node (lf 112711552966797) (lf 13892943916) (lf 112711552966797) (lf 112711552966797)) (lf 486415151055273996) (lf 6107619411) (lf 69826572574823)) (node (node (lf 10182728842672787832836) (lf 16107823216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4161159206) (lf 14698569883) (lf 8523833451)) (node (lf 4228128799) (lf 46734412161093) (lf 1153045214564843680) (lf 3244303)) (node (lf 1315106069726666756) (lf 876635) (lf 15638257865) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 14228185172) (lf 1335431) (lf 1335431)) (lf 1324114368627269666) (lf 3984911095072614285324) (lf 1071986469458690218)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 119311307530437) (lf 9372022478413690945710)) (node (node (lf 117658348609670) (lf 131956428636256) (lf 117658348609670) (lf 117658348609670)) (lf 16980091067) (lf 105181121517887267174711324) (lf 69827243663423)) (node (lf 1318945) (lf 125908377182341) (lf 486445941139456036) (lf 3162407))) (node (node (node (lf 13221568645) (lf 14227767320) (lf 13221568645) (lf 13221568645)) (lf 32438613270563) (lf 1958095) (lf 59930162339885)) (node (node (lf 14027202705) (lf 14228676692) (lf 14027202705) (lf 14027202705)) (lf 11879702701) (lf 122610110881991) (lf 9445818464107210014928)) (node (lf 102815008792731) (lf 69823350956079) (lf 140202833862875) (lf 1148553160883421374)) (node (lf 87046200935750735069642768) (lf 44535120453701) (lf 495453140528414790) (lf 3227973))) (node (node (node (lf 9731907717) (lf 117658213859356) (lf 9731907717) (lf 9731907717)) (lf 1053944578930204834) (lf 123709085556881) (lf 132507057627309)) (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 123159866671304) (lf 1859795)) (node (lf 88521223397525) (lf 35738356162593) (lf 53332622934048) (lf 3285391)) (node (lf 11476967587) (lf 119311039013061) (lf 7584161895) (lf 3277139))) (node (node (node (lf 385041) (lf 125355869110316) (lf 385041) (lf 385041)) (lf 130303739125901) (lf 14698586323) (lf 61030076833839)) (node (node (lf 14295408787) (lf 17047347326) (lf 14295408787) (lf 14295408787)) (lf 1531963) (lf 53332555816989) (lf 8255135803)) (node (lf 6375596059) (lf 46734143692805) (lf 6913040483) (lf 3178773)) (node (lf 11611185315) (lf 1794253) (lf 16175145161) (lf 3244399)))) (node (node (node (node (lf 873787397950718084) (lf 15436144742) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035923583015338118) (lf 15906480325) (lf 62129722712109)) (node (node (lf 3288473609) (lf 647232) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 118761551708308) (lf 62129722499121)) (node (node (lf 13745371906056) (lf 131956697071716) (lf 13745371906056) (lf 13745371906056)) (lf 12684992669) (lf 69825498701915) (lf 69827176415294)) (node (lf 53328528793625) (lf 8412670170696942895236) (lf 130307766132933) (lf 3326247))) (node (node (node (lf 13221666949) (lf 15435874328) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609451) (lf 62128917192781) (lf 110016824868412175078228012)) (node (node (lf 1812111379) (lf 15436636262) (lf 1812111379) (lf 1812111379)) (lf 16174686381) (lf 8191327264458147414166) (lf 9445818464106941382832)) (node (lf 120409073901723) (lf 8523341883) (lf 140202699612375) (lf 141304224686305)) (node (lf 88521290514576) (lf 44535120437257) (lf 128108608643271) (lf 3162443))) (node (node (node (lf 24740957888517) (lf 131951865233436) (lf 24740957888517) (lf 24740957888517)) (lf 59926672416811) (lf 132505178546321) (lf 139104127393965)) (node (node (lf 1220629) (lf 14362992726) (lf 1220629) (lf 1220629)) (lf 1548453) (lf 8255152219) (lf 17114783975)) (node (lf 6936696433977169445004) (lf 35738289045536) (lf 123710025179297) (lf 3178761)) (node (lf 15235080355) (lf 8560226109437932765320) (lf 62129454227529) (lf 3277149))) (node (node (node (lf 647215) (lf 139649520484396) (lf 647215) (lf 647215)) (lf 8707709976289488486540) (lf 14698569875) (lf 110621361578709332567638062)) (node (node (lf 14295408773) (lf 126458065109076) (lf 14295408773) (lf 14295408773)) (lf 549473243359494170) (lf 53332555767885) (lf 8389607532)) (node (lf 3468267126628559306774) (lf 55530505150469) (lf 6913024035) (lf 3211543)) (node (lf 11611185285) (lf 1794243) (lf 8255283307) (lf 3252619))))) (node (node (node (node (node (lf 286739) (lf 11543830572) (lf 286739) (lf 286739)) (lf 11611185285) (lf 5436448837) (lf 4501501009324950700074)) (node (node (lf 1695889) (lf 13893058618) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 46734814781461) (lf 140203907735783)) (node (node (lf 2080579607) (lf 125358687682646) (lf 2080579607) (lf 2080579607)) (lf 105015911211163) (lf 68725987057693) (lf 17181941996)) (node (lf 10671579287) (lf 125907840344261) (lf 15504007331) (lf 3277083))) (node (node (node (lf 4630585349) (lf 11543085080) (lf 4630585349) (lf 4630585349)) (lf 1450149) (lf 663631) (lf 62129722662989)) (node (node (lf 2951695242168969035784) (lf 15301640256) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 62126769446959) (lf 52232641470535) (lf 508966138500743216)) (node (node (lf 32437673631771) (lf 139653412798566) (lf 32437673631771) (lf 32437673631771)) (lf 1564735) (lf 69825364451415) (lf 141304358756543)) (node (lf 35736342732817) (lf 1468229558850879559) (lf 1062975421309026468) (lf 3178801))) (node (node (node (lf 1368199) (lf 102265050841116) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 62128917192721) (lf 130307900350637)) (node (node (lf 5570224147) (lf 13893173320) (lf 5570224147) (lf 5570224147)) (lf 417827) (lf 123709622509781) (lf 811091)) (node (lf 981886983952621714) (lf 96114251527134608856825886) (lf 1843297) (lf 141304157569248)) (node (lf 2617548835) (lf 468418346611163144) (lf 9076843046387410583718) (lf 3342667))) (node (node (node (lf 112710479126669) (lf 13087637548) (lf 112710479126669) (lf 112710479126669)) (lf 486415151055323172) (lf 5839167571) (lf 62129856929895)) (node (node (lf 46731190542357) (lf 15435874383) (lf 46731190542357) (lf 46731190542357)) (lf 4228276247) (lf 6107586587) (lf 8389615723)) (node (lf 1302559) (lf 1728707) (lf 1153045214564909264) (lf 3195149)) (node (lf 55528357404707) (lf 745549) (lf 15638257893) (lf 3293535)))) (node (node (node (node (lf 1335429) (lf 13422878792) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 7315497029) (lf 16040943843)) (node (node (lf 1695903) (lf 125356808634426) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 46734747664404) (lf 140203773452463)) (node (node (lf 5838725143) (lf 139652339056726) (lf 5838725143) (lf 5838725143)) (lf 855786745484361882) (lf 68725718491165) (lf 140754468831420)) (node (lf 14966579351) (lf 125907571875973) (lf 59930162520133) (lf 3227941))) (node (node (node (lf 4630683653) (lf 13422362648) (lf 4630683653) (lf 4630683653)) (lf 1044931881714614408) (lf 1712335) (lf 62129722466349)) (node (node (lf 10805715081) (lf 17046683712) (lf 10805715081) (lf 10805715081)) (lf 62126769446929) (lf 51682885648406) (lf 141303419363537)) (node (lf 10404368998033204142098) (lf 4362592303) (lf 105785658228184424664121374) (lf 1153061708850118846)) (node (lf 53328528744465) (lf 8486430125394151096454) (lf 61029808365639) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 10469629980) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022243) (lf 123709085556937) (lf 132507057823917)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 123159866687700) (lf 2023651)) (node (lf 414348759850500116) (lf 139650796044462) (lf 53332555735073) (lf 3227907)) (node (lf 6644097059) (lf 119311039013063) (lf 62129454243941) (lf 3342673))) (node (node (node (lf 918820095555379332) (lf 116559775957036) (lf 918820095555379332) (lf 918820095555379332)) (lf 130304007577771) (lf 5839151123) (lf 62129856897071)) (node (node (lf 10182981046450943836164) (lf 16912449615) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4161159190) (lf 122060489244826) (lf 8523833435)) (node (lf 6375612447) (lf 55530505183301) (lf 9445746397715736690848) (lf 3260687)) (node (lf 11611185315) (lf 1486246157188972620) (lf 132506789388489) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (lf 11745419427) (lf 14027432133) (lf 1941613)) (node (node (lf 2214731789) (lf 139650460008506) (lf 2214731789) (lf 2214731789)) (lf 11745452199) (lf 117112149942421) (lf 1974385)) (node (node (lf 18143619768341) (lf 138553498501216) (lf 18143619768341) (lf 18143619768341)) (lf 103916399599773) (lf 105181121531399715324264476) (lf 69826438225983)) (node (lf 18144022470681) (lf 8412670172896167502018) (lf 468429893160960036) (lf 3211559))) (node (node (node (lf 10000375941) (lf 14362001432) (lf 10000375941) (lf 10000375941)) (lf 58827831877675) (lf 1712209) (lf 68726792233005)) (node (node (lf 7674638256168252833928) (lf 14362894422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849709) (lf 135804653084887) (lf 9445818464107210014896)) (node (lf 102814874558611) (lf 69823350956063) (lf 123710025195679) (lf 141304359002353)) (node (lf 87046201075363972919820304) (lf 40136939708425) (lf 495453140528414758) (lf 3211591))) (node (node (node (lf 13490004101) (lf 123155772080156) (lf 13490004101) (lf 13490004101)) (lf 1053944579064422562) (lf 132505178579089) (lf 139104127590605)) (node (node (lf 12013756563) (lf 14227767375) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 1794139) (lf 1859763)) (node (lf 103914654638235) (lf 35738289045536) (lf 53332622835744) (lf 3293443)) (node (lf 15235063971) (lf 128107668906181) (lf 62129454243913) (lf 3178845))) (node (node (node (lf 647185) (lf 126455380754476) (lf 647185) (lf 647185)) (lf 130303739076749) (lf 14295916691) (lf 69826438324271)) (node (node (lf 10537312389) (lf 117661971955796) (lf 10537312389) (lf 10537312389)) (lf 34638576050203) (lf 68725718605909) (lf 2072701)) (node (lf 4228112407) (lf 55530236715013) (lf 7181475939) (lf 3195157)) (node (lf 125905692565667) (lf 1925325) (lf 1925227) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 16107233392) (lf 1089541) (lf 1089541)) (lf 1368229) (lf 13758931085) (lf 68726792478821)) (node (node (lf 5435957257) (lf 1695808) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 972894631594852500) (lf 508967238281003088)) (node (node (lf 17593863946248) (lf 138553766936676) (lf 17593863946248) (lf 17593863946248)) (lf 16980091053) (lf 53332690034719) (lf 69826371108926)) (node (lf 53330676293663) (lf 8412670172895966150788) (lf 130307497435301) (lf 3195179))) (node (node (node (lf 13221798021) (lf 16107044888) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318601250) (lf 53331750395921) (lf 132507057873125)) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (lf 132503030833297) (lf 9076798002144061571222) (lf 9445818463007429755056)) (node (lf 120409073868947) (lf 69823216705583) (lf 122610245099679) (lf 1157564759124345056)) (node (lf 123156108132508) (lf 57729796874249) (lf 127008828350631) (lf 3195211))) (node (node (node (lf 42334217805837) (lf 138548935098396) (lf 42334217805837) (lf 42334217805837)) (lf 59926403964965) (lf 132506252353681) (lf 8855504637150434525356)) (node (node (lf 15944596496403) (lf 15033172047) (lf 15944596496403) (lf 15944596496403)) (lf 1548437) (lf 6241869851) (lf 17114783959)) (node (lf 846764701413228692) (lf 35738289045536) (lf 141302345490641) (lf 3211529)) (node (lf 12013887651) (lf 8560262138234951729288) (lf 7047258185) (lf 3162463))) (node (node (node (lf 1216014783430770704) (lf 12482773050) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8707709974640019669132) (lf 8043744303020015894674) (lf 110621361574202983892762670)) (node (node (lf 954848892909928580) (lf 131955623329876) (lf 954848892909928580) (lf 954848892909928580)) (lf 549473243359428634) (lf 68725987057749) (lf 8389607516)) (node (lf 10805829787) (lf 55531042021381) (lf 15504023779) (lf 3227927)) (node (lf 15369347237) (lf 1925315) (lf 7315742763) (lf 3187075))))) (node (node (node (node (node (lf 141839281831940) (lf 12483354682) (lf 141839281831940) (lf 141839281831940)) (lf 15369347237) (lf 6241787981) (lf 16040960235)) (node (node (lf 1302663) (lf 116560715481146) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 51132995510293) (lf 132507192058031)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 855787295844221098) (lf 68725718556749) (lf 140754468831420)) (node (lf 12819095707) (lf 112713432342661) (lf 15772442787) (lf 3326235))) (node (node (node (lf 1409392645) (lf 12482723864) (lf 1409392645) (lf 1409392645)) (lf 1908901) (lf 647239) (lf 62129722662957)) (node (node (lf 9731940489) (lf 15435874368) (lf 9731940489) (lf 9731940489)) (lf 35737416605713) (lf 52232641470487) (lf 132507192107241)) (node (node (lf 32437539397651) (lf 138554572243056) (lf 32437539397651) (lf 32437539397651)) (lf 4362592315) (lf 52232909938719) (lf 140204310388927)) (node (lf 53328528777233) (lf 1468229559387799623) (lf 1062977070777794724) (lf 3326257))) (node (node (node (lf 1630343) (lf 10469507100) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 101553310987325458780586000) (lf 139104127639725)) (node (node (lf 5570256915) (lf 116561655005256) (lf 5570256915) (lf 5570256915)) (lf 417811) (lf 119311441764553) (lf 811059)) (node (lf 1286173) (lf 140200551866543) (lf 53332690051153) (lf 3162371)) (node (lf 2885984291) (lf 468418346611146760) (lf 9076870068535266164902) (lf 3178833))) (node (node (node (lf 112711552868493) (lf 109962706092076) (lf 112711552868493) (lf 112711552868493)) (lf 486415151055323148) (lf 6107603027) (lf 69826572574827)) (node (node (lf 46730922074117) (lf 15436734566) (lf 46730922074117) (lf 46730922074117)) (lf 3422871575) (lf 4501428942933745877018) (lf 8389615707)) (node (lf 2214846491) (lf 1859779) (lf 1013431976446263456) (lf 3162383)) (node (lf 55528357404677) (lf 745551) (lf 132506789404873) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 1105999) (lf 1597573) (lf 1597573)) (lf 6912532515) (lf 7315628109) (lf 16040943787)) (node (node (lf 1695919) (lf 126456320278586) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 414377900465750036) (lf 8855513644349823500462)) (node (node (lf 10256777031044749778962) (lf 125359358771296) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12685107373) (lf 105180088500219139439820828) (lf 2089087)) (node (lf 14966841503) (lf 125908377247941) (lf 59930162274341) (lf 3309861))) (node (node (node (lf 4630814725) (lf 647192) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 1695943) (lf 68726792429645)) (node (node (lf 11879587985) (lf 1597519) (lf 11879587985) (lf 11879587985)) (lf 11215908654132681342992) (lf 47834259308566) (lf 141303419347177)) (node (lf 10404369013426501156891) (lf 4362592287) (lf 105785658223678075989245982) (lf 1153061708849987774)) (node (lf 53330676293657) (lf 8486466157489704943750) (lf 56631493189671) (lf 3178821))) (node (node (node (lf 1188963496839159812) (lf 13892812828) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1053937981860438178) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 12013707411) (lf 126457259802696) (lf 12013707411) (lf 12013707411)) (lf 1466531) (lf 119311374647496) (lf 2023635)) (node (lf 414348759850500108) (lf 139650796044446) (lf 53332622934096) (lf 3252619)) (node (lf 3615787041520735256611) (lf 128107668906183) (lf 7047274597) (lf 3195219))) (node (node (node (lf 918828891648401540) (lf 117659287601196) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739125925) (lf 12470404365078758055954) (lf 69826572574767)) (node (node (lf 10537312403) (lf 16913129596) (lf 10537312403) (lf 10537312403)) (lf 3355754518) (lf 53332555817045) (lf 8523833403)) (node (lf 2080595991) (lf 42336097181701) (lf 1153045214162190496) (lf 3293455)) (node (lf 1351843) (lf 1695949) (lf 16175145189) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (lf 15503515811) (lf 15906513101) (lf 62129722712165)) (node (node (lf 5435957261) (lf 1597504) (lf 5435957261) (lf 5435957261)) (lf 12819226795) (lf 119311307415701) (lf 62129856946225)) (node (node (lf 144128933447761928) (lf 139653010145376) (lf 144128933447761928) (lf 144128933447761928)) (lf 139100906021037) (lf 1826911) (lf 69827176546398)) (node (lf 35736342749213) (lf 7822338331541218279556) (lf 486445941139210276) (lf 3227943))) (node (node (node (lf 11074117765) (lf 15033171992) (lf 11074117765) (lf 11074117765)) (lf 10994520702001000833058) (lf 53331750395977) (lf 110016382146554406048989228)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (lf 16174686383) (lf 122610110881943) (lf 8892402629997261095088)) (node (lf 120407060603027) (lf 4228341807) (lf 140202833862871) (lf 141304359002337)) (node (lf 123705863954589) (lf 44535120453641) (lf 468430992672604198) (lf 3227975))) (node (node (node (lf 13490069641) (lf 125354795368476) (lf 13490069641) (lf 13490069641)) (lf 1417261) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 14161240211) (lf 14228774996) (lf 14161240211) (lf 14161240211)) (lf 1548467) (lf 6376104027) (lf 1728691)) (node (lf 86322065875085) (lf 4362584112) (lf 53332488618016) (lf 3326211)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 7047274569) (lf 3195229))) (node (node (node (lf 385055) (lf 131952938975276) (lf 385055) (lf 385055)) (lf 6936768500368374268044) (lf 14698602707) (lf 69826438291503)) (node (node (lf 117108525670533) (lf 123159530176596) (lf 117108525670533) (lf 117108525670533)) (lf 279255615845777434) (lf 51133398294557) (lf 68727732019293)) (node (lf 6375596055) (lf 55531042086981) (lf 6778806307) (lf 3227925)) (node (lf 15369281699) (lf 1794255) (lf 7449976939) (lf 3309935)))) (node (node (node (node (lf 872488965) (lf 16912539772) (lf 872488965) (lf 872488965)) (lf 1450151) (lf 15906480269) (lf 59930565189677)) (node (node (lf 3288604689) (lf 14227767360) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 117112082825364) (lf 508967238281003056)) (node (node (lf 17593863929864) (lf 139653278580836) (lf 17593863929864) (lf 17593863929864)) (lf 16980091037) (lf 69825498701911) (lf 141304358953151)) (node (lf 18143888220177) (lf 1630279) (lf 1062977070778040516) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 16912449560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218878664867) (lf 62128917192777) (lf 139104396091627)) (node (node (lf 5570207763) (lf 16913031292) (lf 5570207763) (lf 5570207763)) (lf 16174686353) (lf 9076770979996205891734) (lf 1007715)) (node (lf 837756402579759250) (lf 69823216705567) (lf 140202699579551) (lf 141304291885296)) (node (lf 123156108132496) (lf 468418346611163204) (lf 9076870068535266394310) (lf 3244363))) (node (node (node (lf 9887797112474236461060) (lf 139648446742556) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055082509) (lf 8265082710607389065360) (lf 9298240007368015970476)) (node (node (lf 46730922074131) (lf 15034081376) (lf 46730922074131) (lf 46730922074131)) (lf 1351829) (lf 6376087635) (lf 16577781975)) (node (lf 846764701413228684) (lf 4362469408) (lf 141302345441489) (lf 3227913)) (node (lf 15235113123) (lf 8560262142083443769480) (lf 7584161865) (lf 3211615))) (node (node (node (lf 1187975) (lf 13087752250) (lf 1187975) (lf 1187975)) (lf 8707709976289488437388) (lf 1744981) (lf 132507192090855)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 549471593488007194) (lf 53332555767837) (lf 68727664902236)) (node (lf 10805829783) (lf 11953868503918762827780) (lf 15772459235) (lf 3277079)) (node (lf 1351813) (lf 1925339) (lf 7449960547) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2459268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c9e36385928f7b1f843ef87fb0ffe1e5c3de83ed0ce2084a15ac2bd056a0242592c243060d2c8e12281e08f0713f44e6474d857202421a7c12d000e1d343c1434d869e022c1a64b2187da19e43de87ff0fe1201e4428806963f091c1834b1d8dc61bfa58dc64d0b4d2c660a08308962f14a42928996962b121424447898f1201f2589c6dd0e651e263b387fd0f112c4632681fd0b4d130654f888887b308ac1ec44bb89761b3c2604b0f841a0baa586c6df075213023d5c3450f5601f23b6c7f50ed92c2e17484ae9613018c0ad4b078ca61ae21cec36107392c1602b80b4960701241ef4b0188ca122257fc6c10df1121636284850b292bf60fe89e095f717ac2df49898cc6262257cc5ef15ef18f457ac57f0b412bce219842d0d752bc6315870095df1bf4576c6c109112bae23284ae95d318c4315891a95cf086434685c095cb1b8c37e4ae38afa2b3a403c80701212b86307824e95bf07b4121827695bb090c0f04adb826a057256cc46b0a3212aa56bc6e30e351d1e3fe8747000d1ece3fd87b295ab0c941754ad385060baa568c10902351d7e3fd875e959f1b6c34285be959b1b6c2c286d89597193c3824ac9893e128423884d0958f1ba4562c5050df91f163e283ec9587181c35d4ac1859a0c3c1704abf8c2a1c0255ec6150e152aee1938a9e87a311c41e84ab988e2131c24d4ab788820f121e8c4bd07a2130a55ac49d0dae0b82559c6d30b912ac61ac8aaf864e2252556c6230e0115ee2bc857b12a92aae360848a95530414080895e954f068442f4aa586e229d2551c43f078d2a861b486150b492a7e08482ec953b0e842db4949855e252403e4a9b8346155a54cca6110f51da63b4807c952f0aa45434a9585ba127a549c3a1152315cc2d94a8f83120512546c2c3064e0baa545c44f0d792a261ac81af10812a1e0d4835e950b11942454a83840e0b82540c41d0b4929fe2f085a094fb10fc2ab4a7b864e259a3dfc7bf07d929e61938a7783420d6253ac5730b2129ce084848b095a29c62a4811894df0dc42ed859694db06bc08c4a6b821204624d8c9b10b2929a6193835894cf0dc44db4a6589fe298e1b8849094c30aa41af4a5f828a057252ec32706ad1f063ed875387da1d4c3e04a5b80d609fa52cc38d0b45295e37f8a558d7e164a529c317048e09f251dc57d0bca28ea528c62b12a1293e2c986bf0df51eae3b687f50f55293631186fa94970e3c24c4a4988e6127a523c57d0712178c2d14a4584060e4c2d14a438cfe160c2df4a4183260d6251fc33106ad28f62398498947707c42d04a39856e024251bc63d0afe167a51ac369136d1eee2f986bc8e931d243dd83ec94670ab4518c4450d4928be1d785eb075528b618484e90e6528ae37186fa9453061c09f41c18c0e1a4414e8299060d06f60de80810381289e04d809906b928962fb85ff0b21288e0c484e90a85288623284ac943f0f0c04e83be943b1bbc17c4a1b8d861c6a50cc8fd0e7623da50bc33b05d9285639d89bc94270e242cf4a118cd61a72507c3a9098528362c085a094171ef41f64a0985860c9c17d4a0787521b7c2e24a05861e0c22501c34706920242500c8a50c9222a24ffc73713fb14dc36e872e93f70cec45649f984860c2a4fbc325061127d6238849a93e70d4418449f18a3e1c6a4f4c309061606044f449ef8da6126a4f6c85510ba217c39b870893d7090c13c49e9852e02424f3c57d0b3d279618e81f305c1278e10386570b4127862be85a293bf19242d049dd8c2a1c124edc09b06bd276620d870493af1a1439649d587521b7c25f49d38dc6274631886fa939f142c4e6c6e90df9272e36685a09393271445249c78712168a4e2c5730b9e16524e1c27704f2107c03649c18522060404849bf885a10bc1ef49bd8ca21c1a4ddc473093526e61c485a4936f119424649b58dba12f23c0c7ff0f0126ce07989a093631b1424649af90c60aec45449ad83fa17c411649ab89fe12423cec7ff0f3926a629a84ec934f07e443948b39166006a4d2c2010b4d268e40988d70121268623a80d890ff21fc403801a933f1cdc451479f8f0a1fd43cf499d831205024cdc33b0e3526663368665132f01f41f687690ffe1ef2249c6d30926168a4cac2011199264e23884be932313fc0d48552931f15f42f285c081a706140698110931b19ac34f498b83420d7a4c4c5170e2d261e23884bc930b061c276498388e212e24c0c50b0df925fe285848a92fb012408e497b80fa01443b387fd0eb525e607c82e092ef16d436382ee92eb018c13f47718f721d6603e87590ee125ce282855292e3075c10d496f85f21bec12d835692db0da4246496b8c9a081c2d0496984fe09ec0e9825492cf06bc1ac496588ba15aa4b1c32712c306a41ac41d583aa16224afc00700fa1d2c3ff87688e9f001c3a6c74f0e9925762b9859292b7192438249598102020c1a5495781b60b824aac00707da1d343fd87be92a7185437d4757800e1d643ab49518dd21bea4a7c2bb0d69253604f894b80fa0ac44a4c7670ffa1e924a3c315060a09ea4a2c1b9036e02421fec3fd0035250e36382ea92830424257493f842219b42da493d821a1484197893b895a1b241764939887624de2818556926b13cc28c855292670e2424c4931926224642e9891a926317642e78920925f0c9c496c2a906ad) (ReplayFast.packedGroup 6 0x6400780171055307628b871a916b235c45a4b7b982e2dea60dcb770c9e22a260cc4510ad53056328865b1829305e3248655182b23ac00c800f002e006a5bdc91b11c6193c00c800f16f5304e22b856a982306bc1af4c0f86860d043b44c0d82ea0462605c1a70aad2e363528b8d088a1da2604c1f314b60062603cbdd091630165f58510980703bc07a881298030a1c38c4bff863e211a4cfc99f11592ff65fd89290e76245a5fdc7370e6a244a5fcc42508561a8a5fbc407080a12425fac31d063e210a5f9c7f70cf92fc61b283670db12fbe21284290aa92fb621d84fb0a9d2fae245840b091914463a987db0a211f565ee87670eda1f543f1852b08ca26dc245840b0a212fa63a5879489cf119c09484f717ba139a5f3cbdd0a552f960cc832906b12f8e46e873b11d12f86456873511512f7e32b870a97bb119c26b848a97b7119c277851b09cd0d3e271834e97731bbc0bb8bb897b31d9c3b487af0e9611a4245848d08160e025ebc16b02da1c6a0dac78903690d3e060834e97ab10ac214871697a71bbc2918bb8971b1a9434f843b17192f46377833d179f19bc38c4bcd977e165c1bb87d29797198c2e04bc98c4a1efa5e3c32b0e352f161958b969787096450e4bc18cd61c5a5dfc6170aea164a5dec0ff02312eee23384ef09152ee619f871a976f0e142f1859e976b15c42c94bb38242145c2764bb18092047a5d7c6430e1522d600788b4975b0cac53b4bab863e1c225d4c84310e22e9c4374b77913a2dda5d3c46517392d9e0078b66974b0ccc19a8754974711243a487c69743181c3474b9f835e068442a4b9d81ca13fc2454b9b8dde27c25ccc015001a03f25cbc6ef170d2e561b88594972713bc27d87c497230cac1ab4b8f888210dc5be4b8d8cce1f4a5c5c57d0d4a1a8c30a86630b3e16fc1b48b89873e0efa5c3c66b0e312e163aa87b707492e0e2b985b696d3003c5b44b81830e063c2764b7f8c2a1c325bec51b0a46265a559cab309850326234810101912dae0078b6a96f7005c3f74b7988d2122a5bbc019002e003c3ff4b7589c604b23cfc12d0f3e08e2537c62714dd2dce03e87f70cf12dc607a816296df03fc50b4b6d8876265a5b5c01700321f925b4c019002e21fa5b3c019002e1fd245ac01911692d9611a8b2096c7145c3974771884e1dc41d34b6185521a925afc6150b252d762d185a108360e5a5adc6db0d1616fa5acc31500c609da4afc8dd12bd2d5e1528619132d25d618a897496ab1b8c56b835906ae1bf40b684d70a56027c5a9c7590fd12d4634585830c252d3e3d6895e963f0b5458f8016969b12ec25e86df07592d2e2bf86d896930b5416983fa968f107424f4a2f8836127a505c8b7061126a602980b4934311cc09d89a892e315d436548c18aee1b2a45fc2d5134122f638086fb09f2143437287be91770b4c18548b98dae127a2e1c5c30d9a171a45bc13d07f522d600b880291671b5c16988b186c2127a432c24104861f74048401b903a006a424c81710c920ae40f88489027200441547ff90121ffa401c81311651ff640a87fc8ff7206c3fd47f590061fd23f7c8190fdd1f9e41087e68fcb20143f248af885e28ba200c81108011eb640787ac86c7011c1b14897853a2d1a405c04512e10ebe21783ae875710bc1d543ad885e0eb23eec8110fb90e9e21383a6874b109c1d243a3884e0e8a200c80b0801006600c8400801f003c2004017802e100200dc8bd0035219645b801a909322fc00d482b9056006a3ffc89700351ff645a801a8ff722ec00d47f59092006a3f7c8b900351f9e460801a8fcb219400d47dd9162006a3d6c8af00350fee1fd801a86c70d8c00d436586ca006a1f8c3f100350d861b0801a86cf0d9c00d47a78f5a1e9a3d1c7ad0f451e6e3d6879a8f231eb43c847878f5a1e1a3b0c7ad0ec10fb63f383ec80fb1f9c03e40078fce001a3ebc7e70fc91d463fa875088df1fec23747978ff61e5a3c6c7fb0f191df63fd877c8eef1fec3bb47b78ff61eda3b5c7ff0ed51f4e3ff8a0a8e971ffc3a547d18ffe1f5a3d8c7ff0f611dd63ff87748ecb1ffc3b247678ffa1d9a3e7c7fd0fdd1e4e3fe87928f871ff43ee446f8fa211ba3b7c7d308dd1dae3e7846e87db1f0c1f6407d8ede01f23b3c76700f91d563b5807c800f1d5400347518ea2001a5a3c7230c0e1aa43484b2188562c820e0c43303812b9e36d8ae6968b11cc2764a538c8e294a4aec5cf12b928be1b18a2e93cb0b3c4f24a178586285a33dc42b0cf5112621284488cf310ac33c467d885619f2297c4290a5d14ae214852a8a5b10a42964447884a111a225c42508950e5e1b0839688c310b4230445f885a117a088c0430221044e021811292e30a544b8468f88661a3a10dc0450435150e218854288fb0d9423e439586c20e521ccc36107310e6e1b0839a8d2310cc34841d586ce07522c4c3670b1115062188540875f0d8c1d743ab86c60eaa349c4330d250eb61b183ac95c30a645704a238862288a069c04301a52cc6218842d16612d0e44785d711012d0655586fc967f14dc2b44b3d8dbe0ea42df4b3b88ca0424256476d8eda01f259cc10905dd27862f289e0966f15f42d04b35821222223a5c74b000d2cce4a8888a9663159c46f4b2f848a09e2596c5170e652cae27e86f893830dc41df40af815e2702594c58103c1)) (q (ReplayFast.packedGroup 6 0x130c1e784bc995b147c28d8cac9b7b189c151869e997f179465f4dbb8ae21b144b685a28757011c1d54db986321c2a6dbc585042e17025c1c5d117052e562e88573172936d622081b10aad36ce18a813502c12a762e88573153934366b48d0c9b630db41ba89549b5f147c4f886c10955288e51184c29b5b1b8c38b4d9790ae03d46cb4dab8cca08d43024da983de07fc1b248bf826a22fa6d3c5050e013696369849e819711d4065849e9b4718ac515498987522cf44c484b89b430ccc33b87189b3f06a44114d9d8c2a28aa6cdc1ef03fe1f9a6cccae10e6525fe072897e9b2f1fbc07788569b2b0b34189830893bf08044ef439d88360e726c9c8a1055221ba6c8c89f055221b26c7c8a7055221d26c6c33b172d362e24d849901e60d826c4c297049d361e3118838981f303c3b485230e3536162b985cd0b25360e0ec8d8185a21ffa019c3ef085a10bc01983d69aff0aa44124d7d96da1a643024d7b898a126a6bcc5330e5d00ce019839c96cf1b8c5624a05859a2812427c84f16cd35de198871a8b8f1b7c2f583a90b8d307623186c1183a13b26bac2970536078261bc6dd186d2a0620f8a809ae7100400b801906ca0d8c3fe85370dba0444261447b88f603342764d718c822cba6b7c38b156935b655586f89ad70c6c4bc4d698dca187437d4d67891a359636285909ac713cc28d85529ac310fc2a74c678aea319a688c4f91a21357e279851b0a9d35761b889b09ab71d1c6acc7af06fd355e1988ad69aab1e5c3aa4d53850e0a0c2da4d5186e212326a7c73513af1b6c4eb49e78bc2279a63dc5e118f53536327870a9a9709fc13b864104a9352633f85831679351e15d8a5a9a8b026c04e86a495c717845714d079a0e1bea6a1c5370e721caa68bcd3d1a861bf438086e50c6a345a6a1c4f10a02342a6a0c6850db61cac0c7872c9a7f027404c855496af17cc35d4aff95fe12223d2c32d065e1d643b387a516ae13c42808d010f8a0ac469ec6e50c421bea5abc7670f4a1bf438086e50dce2d5c4cb863505612cd659a811c9a77188c5154d398a02265a69bc2ad16af18a45ab4d35820a05ac08e4d33874212c2698c7df0a5934be0c681109a5b04241d084af0d920bba695c2cf05a221fa694c4fd0aa5349e36484ae9a4b04241d08aea9a4703e424d4d2181b6047a68fc11b1a3b037c073874a9a37110c4cb4d19880a265a68bcd111a153456367849c9a2713c4688c6e70df9343e31487009a1b1bf437d840f09e21efa685c35706be32d419681b1132d34262908519132d341e35f85909a0b0e8425746ff8dfe1642681c333066a265a67fc369093d186630c8cfe9a030a945ab899719ff1b9437d4cfd8cde199c4cb4cfb887e17545084cf983f601a413f82770c16095267bc1a312e533d6238893299e717541d083c499e317343358a90952719ac5494cef81b6126a37fc6bf0dfd33b61b4859099d71c24357870a99d31b6c34287390e59339e25f84b9031a3396065811099c72e1c35f85b299c31d9c3b1805e99bf10fc2aa4cdd855a0d7a668c6eb19a1336e23284aa99b3286c1754cd786660a941ae4bc98c2e2f2266ac4710931334e3358b870e3a1bac5be4cd18dda265a667c6c50b6533362c186d899971bb438b4b6d888a2db2664c109153e1b2425642938d7a1acc1498692998f0e7c2584cc58c4e1a7a532c0e514c9330e49f8aa8998319243834cbf8afa171265ec0ff0a2e2d3265dc6d7093532e624f859d0e1532de2f789de804f138c0a7814d004e018265ac32f052b06741ac41d7852a075a659ccb110562c961698b2499630b5409a830883af075c1274a39857e28e20c5c537097212ec23c89fd03160442657c14d02a205c403087650ed132b61d18cab8f6e1efa654c499194f126c652c03b07312bee36886d515f5328e3618718994311ac2368954993f09340f04c9d8f7e149c3aa4c9b858a0b1c3a54b0786fe1ec43ae42bd857a11545834c998712168c64bc6d30939324e57186851925325628f8716992712cc3984c918b221b142444c8f8b0225aa646c2fb01820be417d85fd025a1e1c3e24c8b84161f92644c31b01de0b822ffc5ff0d952666352869f088a10ec4cc4c8786762e6a642c0db09190ce619c83370ea9320e23d82d10db132062858ae498ff0c943984c7d91ba265a63dc57d12d531e616386ca865305a40bb855282cf0ca40b3835898ef0b7c13f4c7581ea03bc40148c185922302165c2cb18e711a4365416782ce0bea638c287164131be2ba859098470b0c0828c2298db1a043954c6b8856109c2b8857d0b662392634c0ef01ea1eb2633c7bf0aee1d3a632c39f0985318e3e98c0f179e265a630c1050231317e1618c5a98bb0cec38c4c5b86760c0231bc63718b30fb43f64c5788ce122262ac6750e31314e0d5835e98a3216c18d8876989f246c4878739123d31360cd81050239312e33387188f831f042874c4982de0bea623c85501de03d44244c458a0e18a437c4c4381421a92620c4250852153a61fc42508561a7261ec57d0bc6168261dc869132d30e64708996986f11dc36c4c3583422982619c04d023d283e36f8a0e986319942d94c2f85860bb2616c1ab0ea930ae2c085a498531b0437886f317d61f12613c19906b130960d1811898470ce41764bcd977e2f3431287d29843037c2464c1f91de) (ReplayFast.packedGroup 6 0x35ae2118d6b11e61b8c1988a3f0e361c645158ae506b217dc143840f09ae2f5c04f89969ad700cc475842d086210cc39c86b90e620a7c70747dd913a1f746b54ddd83621d626b5c8eb0b9617bc2f485f311c6239c4628573084635a465a8d6b09e2140468587c50fa6354c3ef87f10eb219ec0d880a30b6615541d0852e9ad732d46b4857308461c0437e8db50c5e1b9c4cb8d531a15305627e8ad586e22bba3eec5450dea00cc475842d08661c3c3a086b90bde0aec47189d310d50e760fd803504fd09c61618e0884df0dc42cb422181fe130a0c5c6dd031500ce475826f07ee30546ee80330c2a0884138830f073909c632688e31c3a239c2e7857304ae185421183f707f20fbc4ae86fb0d861ba437386e516d21644380802f08161d243c581e9059a083c56a8306844323ac13888eb04de0fdc60a8ddd00661abc32682bb0c2a08841cec951110908860fc83f7011a021418782770442270c00581411c35088616681f911c61854217842d1ad601a446b839d1c3604d43ee82170442239c1ed89bf1189386e18782cd06152bce15387a484df23ac1378af3041a00cc70d88ef0e6a1c0c10688f3113a0fdc047808d07f20fbc1a8833105d60b04161830716d1386e44e886b0c2a108c51586fb1a7a1c0447986c30dce1ce446f850105d632d4685832d1a730a9c4cb4af384de23ac138c223043e2bca137c86b11d609c41374661864a1cca137c86b07f20fbc33088ef113a185413749538fa60a84153876884e323ac70e88e7006618541fb83f916f609c4442889d1a720c9c16186150e6a254a69cc885113a023c046843108660b0c193834b0e62254e47986ef05f20d5c12c895c84e30c4c1668307011e0234384873506a107763878350806723ac1fb808f07f200cc60a8251049e075c0ee81d304e20c4c67542b1953e0424158427186260b84138883085631b24682427181b6227438486b10e7608b446f8049035e047a019c61511d60fe41f788ef006621ac330889d04df17bc211842d086609bc14f82a1054e1aec51587010df634f447986e70e72237c65a8d3884df28fc4798e0f084610c421987310e72345c46f40339c3623ac158826d15e609c4139826f12a6090c0198e23859a388a019c64d11ae238c30a89bf118a00cc46b88ef0c2a0fdc1fc83ef1c4a1ce42b188f31c422c74285884e9c4b20c446b88ef0c2a0fdc046808507f20fbc46f81bf165638843608b9d109d0ac647788eb0c9a238c70d86150d5e0ac444e4e2385c203cc07d87dc8563172c2b9825711d6108c21884330be623142c8836d0df628ac6b486c30dce23cc3e287310f4e0c94175835906ae0a0c04f82b09c3f0b1c08082ee9c3723bc47388eb0c2a17a470f8e1a9c43057c0b1813501ea1f7270fcdd3041a10c421986db0e661d36192874d0df52ace36f8ab292a7254c4774e1d8bd2374a4a9c8850dd2254a70dca2b11e5386634f8bf90d39385e18c87089c2b0aa451f4e0f864a0d5a56ec43f0d3927e627e87008e9b1b0c17541ed88ca2502057c21715b9003618a8b25002600340f680af052227e40c3874c96b31b8c4f849f9862a057a45dc6451c1d00361218013001a27e418a82d300d6018c00c8a030b0e22ec0c383511aea0a7413a861283db090c009800d13f20c5416981ed15be2d6403580190b0e22ec6ba81870121384e32d8647003138460f98d6a9c1f196400c4e0d8c46165a705c15d02c202a40374e0986760baa703c32117bd27e618a8139169227e2702c5f1072d2de606f8b789c07118c2454e01995a16ca6ffc393117137f635d84170d6931de24f8ac90bda375a0abc15718ed37ee12688ba9bf317746fbc3711acd37d60fb82e09be722e41704df18e360a3c38b4def859a0b826f6c07d0fed37ae12082769bd304e41844de78c160c1a6f2c0b902390e561ca803e9bc703e424f4de18c5e140438047898c9618f460f41b38f1206ca6efc1f3040a20aa56ec2d30b0a07b456e4bcb841a2f2a6eec6530c82307a6edc13902c127ce09c853b0a7a27ca6ecc13909d9375e369859e956f013455b40c981be0322505c011141535ee2388d7a993f161c64f4dd5808a011c2e14dd3885e10cc2e14d7d89fa2b92680c2ad1a01318e5ea8c6297f310946be47d588521f524c4c6df131126665fc8998980f10a46034b8f88522e3a67ec42b19f92db62128b6c9a1310a46844c9d8852327258bc429162d302618d8c0889cf1bcc2734b7d88522df2656c429195933e60068cf8992717846494cb3862a32ca6e8c8f1132d373e47489969a8f21344cb4a938b9a2a4a597c6531a8d032616380c891670b544594aa58c8a2cba4dfc5d1154900ce01989be9a871b746a14a7f8afa29fa64fc2d3193d32261688c8897b71bb45ed4bb78afa2eda6a4c5e71a91279e32489e698eb03e463a4c158c8e305260bc643182d2d6e2c18b5a96d721ac5b54b69910a2da2695c2cd1a5522be02388ae875f011c1d743ad808e0eb2597c1f5165d3706479800f1b8130c623384690eae1ee43e283a318613736123830a984b04246124dcb85761ada6e4c43f077d371e36086fa9b8b0c4c3844dc38eb21fa42964dc191e6006400b87e69afb1a6c6be4d898ae617442c94a0b827a0b5400a800b07fe282c6c4830a8bab17541d08ccf999e12ba6dfc61519d912f655e869e879f))) (q (q (ReplayFast.packedGroup 6 0x11a417680b909153a4618e8a82944711e451180d89cbb11e472e4e8f944212c41d088c69d1b118c2554e8b845e0782744c4eb08f93a1e18788789d0b0e242f683d69d07028c2aa4e818fe219ea73fc1ef03fe212273ec35906ae027c15081b29cf707bc0ff87fe932b07bc0ff87fc919f265446785dd123126562eb85cf132922c61b288b09cf31c646d0867116f939de12d8592978f1bbc5e34e758a920d62739ccd10d9539c638587090c921d0a737c3a1109539b6153835e9cd7065c0d287549cd30c5c5ef408f8aa6023c27787d2852b0cd414a4daf8a3e336a5c2c427170932ae28f89f11b5e2c042a786eb0dda0e942028caa962b1c2438586510e85298e1b88b1514c5399e1b984889ccb06742a94e63945e1972646c4731bb131266248c8c93eb03e44fa4e6181e603ec5f84e5f8e6e108a72ec13501b1396e01d85a29cb301940b14e4b801e00647254e57886a0efa72ac6450b49394e29d87329ca30e4c10485a4929f17a44a74e4f864a0d62726c3850b45392e00b881288670cb42194e49801e005c00c87ee96a3091c5a848df801e237a723c385003102ce35980b30d6939165a58dd29c870c9433185170e6131c62fb8c70915f172445785c095bb177c56e4e418cb6093a71fc6430b4938f639a87089c7338e448d85dd11a138ee20583be9c73177c2ec88cc87f30da41fc4e3782ba05840bf80a9037d38d618c83089c6717746ae4e3188f21b62711c47709d93886264856c9c27005c00780191091374e1c9838f1b9710046b9c01700320d82697c0170032003c3fd4cf58caa1c12652c5810db1310e1c786590b4d306e06d811a98131a146a14b1f899233d2567c7370e72249a559c5e7159d28e63b883c2940722a431f8c1a93d31cd44ad49d98086011c25f498d81b604624a2c6850b8123ce19289fc91df1fa429748e79a5e12e2471c55709ae14ba1fbc47107ed00ce0198e12917700cc45d400d8066003246fc0331ae5236e0198a3891af00cc604400f8066003a00bc033002d22760198b1e803300cc00c48858066280a15ac033056921ae01989e8812300cc048483180662512219c2a506ad10c61698acc885f126401d849a8847126424d89d919490fe655e859087ef131c49943ef88ee37620a9c3890941023e2a984070aa902361988966810b0e840848cce8067023c046889d010a0d2c44282c3064e20c454f803311b610cc4794033864e0b0c175820d05da03fc0198bc511ce2acc46d8a9f1061021604288ef07ee023c04682cd06261c2c384861507de07e45ef8ac111c6036c1fc8351060e0c245928273019a05040a98e2087f300cc2ec8831113a0214477842f084610c439b88df035e28cc08f811901fe042408288db086612ec621832509a6235c1ae83b11ace0a94012897a87df20c430a808511de0c4c16683ef113a00cc34a83f910d61974154820105c2036c4c688f30e6e237c0d7835d02320c94084843311b52636019889d10d60aa4047808d07f21c3c1a8830703ae374c47385d31319346e0d78a6099bb0c5c3854c4380661a542178431097611c426284c30dba1d0a605c36907b52c4e1568c52886710c42198b1296630ab41ae48c583623372432c4451815204601e83988f1f1d5c3dc46618dd22932042c085113909b63118b2a800f001c3c781e8810b021447180330c46108c2ec86fb0d861afc37286e70b2238c4380840b065a0cbc680899718860d7a042c6610d9a00cc37a869508460fe41f78201010a21ac32f862b055216842e585e50be21bec47388c50d7e1b94373835706be1c04352893f02d6101c68d4085810a38cc44240859062080433086cd15820c3c13680850c2a1bec51588110d8223cc1b486db0dba168c47388db0be2042468288c484db1b4414f822906ae272c192826c90232b0406d830f0df628ac36188f30dba236c4db8a9f11ae0c945928e228cc338cc44280330dea1a542118431086608046e58811053e0aa443580850c2a20c437d8a2b0e021b0c37388f30e5619843a28359153e15140c9819911b62cc468084c50a0e235a408ca3f06ae19844794085861e2044046808507de09fc13c839d10ca32240364e338066108c7194dcb8066108c6e588851c671ba416183270df618a4717c2fb06ae059c37e84dd1a01372e6e586c30dce1b8c37288f30cc238bc4718e318066188c21185d905da0d5c1ac8d070e0205a415682a50816265a717c0331c1224b44354dcb806638bc4718e091b9621aa717ca4d006538b61d084aa9ba717946e94e2b826a0c540ae4e2981ea01a40b04e278c52386e28687009b9718ac37d4ab3885e10c42198ab284db09b41834d6b8346154a68bcd1d0fa923ae0fb820b08ea0d923eec4d70df910b61008cb6806710cc216803311d61f743598d170e7222744798433085a00cc6b588ea9a2f386c4778433085a00cc47587dd0d6e372c44e886b11be0a7c2118d169b9723ac3ee8033085a10cc6e54661886210cc3304e1b8fba23ac219842d00661acc39a88f3113a35ae35b829f147d1f7644e87dd11de35ac2168033086623ac39d86b9053e386c1ab4e2583f22b0270ec33112c135ae46f889d0fba23bc6b581af106135ae01988eb085a10cc1af8359053e1ae439a833111e51f7644e87dd1ad6237a70dc43108660c9419888f30e721cc2704c2071581) (ReplayFast.packedGroup 6 0x14aa73ccbb11582081400d8d65802204d46d9805b82ba018c435403180b6079c0258030891f35942474cc58552331273ac73b12b538d60f7882a981711947164be5981616425e1c4f50df92c661ff8b1889cb13942348130962b0c4c7434a0d904e0c3c412437983f207bc0ff87e4800300041bc8a0d122a20dc18f8b0f866235fa506c001106e0de41988a0d10e22374773831111162b9428384f506ae2f9433ac2a11a710de6000870f161e0cc458a891506f219d444582c31786297233ac0010e1e20dc1988b15122a0de40f18d7f028e237416682e101b63a4c0cc81ab195635dc33a87189aff2e7c1ac4b1586622c3c000883711ba2b9428384f506ae0d6415081991a712c3e000870f10e22c3c58a891497b306ac3ea4b0f800220dc19888dd0dc61c645ec888b17ca2b9437d835706b213d469b809f161d2f66000887119023b9c0fc800d188e2b025e5c1ab0ed1283618e831b1dce24524f9c27117961c623bdc147001a311a3bac1f7141900061988967066235f46bf81e30e1e20fc5ec877505c20b0416882cd059e1c2c1758e710e12209c409877b041a20e43a186af00021ac4116805510591dd638783311afa20fc5ec89611046036c16c877b106a1dd44f988270dde39d24f9ce170e161d0c327863f1c960fbc09c89f31c6a0a5c185477589161b243ba496992d2217271bc039072d300e6018ac09aff1c3c6bf4d9f8c9a1af26bfc3791dad25a607a882a8faf1f5c3cc4711853225a21bcc3790e22301e0d08e928e231c441bc88dd0dea0cc474981ab033235fc65587190e3619d63ea828d0cea0bac3648c0699571b0c3608ed105d62fac6554d7f81ce037c08a82ed05e21b0c1628719051a257a602cc05155530060ff81ef00352ec607780f500350f061e083c70bae0e9a587c2871295288e06d8a07976208b24f3cc0112951d864d5811f004a1d82388c08d06f335fc41e883713ce0cc44178bd906f213fc5f688231072300c6cf883b0bd2085c2c2877b1d2e20d4503882c86f3036c41786f517a6122c1bc86c90d82119441c871b0e3220d453187110cc620b441d8b0f0b8d279e1988837105e2f644f384ff10462fb441c8d9f1076288c71b82e10e160b0417587090ef63a5c10686a9106a171c4164e3783de07fc4094a23906e20bc168877b1d2e20d441686df0752288c0698e369b3f2af44ae4bed8c921c2a5ecc31f1b3e0d624f3cef51de620e40f781ff1026258405b8bed0ee90de606d848b0d821c6c248836916da20bc2c589e7107639e46d0836b17ee0de42ab8bd90352070c60188229aff1a543a183311afe1c2277ac2011de535fe18e8d7f06ad3bce17082c10ee93bc614585b49ddf196c5bb4eed8caa1c2a3b0c4910aae047c04e8bf70776112402887610f993bae6f488b49a7334f469c4ee99a7e0472773cc8110a9115622a86b69dcb1ecc1bf4ee388ce11a40964ee1801a205c7098dcd14a601a41fe4edf8c8e091c13c4edd86ee124276dc4fb0876155a76cc65b0e153b5e0468d7d107d3b5623286ca9da71d2c3ae80509da31b043758c069d431bb428d871a9a17102c7504953996a254c6854ab5996a34f469c8d0a91d70e2455a88eb09393b3e57587b50749338e3358ce29d9b0aa45c84e3f8afe38fa765c46309353b262ee8a249d8f191c18b824714a609e415c806c93bf17a44ef4ea5994e3352749c33106b139962ed8627087e2d824efc57d13bd36be33886049523173c5484a638bba298a66cc1c504251dd6198877b16da2f4c4b0877499571c741468cd08ef70cc428f877b19b11dd6175877505d92fb636482c5091612241be8e9296e719ac38e4b6d8a4639923bdc3311d8a147c5b6877b127a36bc38e81b107420a345f68b7297a706c41ae8b938146155a000c5dd06e20cc476286ef04e22f4c6bb8719038a0a345128001171e2e4c1e38a270eb11dee198851f195636bc38e8a1b0b620baa3bacec50eea122c3608eb30e321dfc146876c8eeb3b1405c810f0ef61dfc3ba876d01d60a340168ea49d8b10ac214871c9d8707ec1164e9786e2177474b4deb856637aa760ca4707553afe28f8d60997b32f438d4eaf860e3abc1854ebd8b0a3aee16986d896db147c1988d770d861b0437586ed05d624f4255871d0aaa0a342d8843d96da19e459087f9087a1d6262cc40918b13ae61988ae51ceb39d46bb438d871a169a75bccfd19a21c6275ac71d0e361bb467e4bed8e3a1c6c3378bed19a13ace2328469021d3ac619089bc9d5f061c0a04eab8c7e22d26e6c2d5026a373400b4e0185060a1c65182ea93d707cc4f547118ae6173c28d89c506e20ddc3888719170e39e43388eab03620a9c1ae47118dd61c447004e67840a0b82000cdb500021da41768c9b0d92399a756c28d05d53aae4ae89c506ee316662c86389d53178c753c57d13c537760ce8ddc9d4b2bb438c4ea380720e6274bc9c51d2d1e3e3c783a49cbb0b5472e4e938ea21de407540019b6a0ca43b487551d261df4000810e96030ddc5808ea1881e165a74fc0a103653a761668e9b05c215c40f185949d370b3436c4e83813e3a0a74ccb8f077d3a5e1b8859714c6165420784ef0d7e15d42bb89430f7e1c64146879704253a56331820d0b8532ae6d789f1084e0e9437586ed19561ed427d87d296e735dc38e86eb08562dca749c74b1936)) (q (ReplayFast.packedGroup 6 0x1bec35f8309060e073c2dc81e303d616442e5827d04820b2409980910082011411642c990be215442d88591812214a13ec87b10e221dc4378ae11a85016e31b86f718ce1b2a000c76306620d640cc81a106ae027c02d89e709ca00042a288930dde1c6438d8287142a30b45e580df01ce1d3c3c082c916ea0bea02dc9e706620d640d087630332064c1ab809f09ca2d54000854500b621e41508f5080b7217418881f9001a2cbc4b4805b1c560ffc320827c8ec70cc41ac819906ae027c4f384e50dc62b94515871909ea141c14385f7132d13965ea86e311d904c66338594818314245f584e5029901863b387630eda1e14657806109ee052c060813093cf315c603833106ae043c0008359013e06642a28bcf13ce0a8476286f51ea13d3e1648233143928567628f4e93cf3b145fa8a1510c21bbc4f34bcf813e3b1437a88910dde1c641438bcf1e9d315e37a80010a8a043c1898c57180e3d34474887706620d5c1ac82a1013e06647a8cbcb1e9e045468e82c505d93d3e77f87d50e35315e1898257142a39e41988c5710b53d3639d87089e970b3c7a4c1f905c13d0e10a81e09bbf35d41a84dcd83de0b8202dc00d059a207c4b48c1f0272016a13ec00d183e377c415824700d209f202dc05b02c136ce6d9806b1b9938de20e8e36929b25344de810f107a39d47a1494d905e20fc198894c9cef0e147944e0193a623e24dec83310720cc44de4c579d8a0d5c1ac81a5032e38044a54c0389ea315a4decf43021e20f47a48f05137a209c41286ef0586300c50e85730b9e0d5c12c8e769e9320fc417894c9e8f26fc1308b94929b043c4a64f45802200244094f43800220ca7a0c8890622214a79fc2eb05da08441078aa893870d4404182b313853cf6189870a9e77026c150897a9e730e242f882010b46326436685811cc13cde28f8cc89b9710bc24c83831b953cd636985851e153cce3358cc49e630c441878842824b1bbc092852314360bea797c60b06153cb61618a9e9e57130c06984ec9e53192c2d34c7194562b9420784d718e13c9e2628d229e3b0b3478e4f2589e23c7a791ca2b15ca34f4790c40f0f813c7e31a86210f8933b62b98cec9e3b0c444bc4f1b9a72127a78cc7670f8e112a78bc64b0b3d3c5607d80f310913c4e2fb8f118af216ca3b5c52b0ed61f7a693c1091a4d3c3e0068c751c113c361b48cd4997b1bbc65e8a169a4f349c54f4f0b885e362a00dc0fb01e6006a784cd2310b53ad626b846b09553a561528c2c9d1304245808e9505e139ce0068c749cd700f41b040f181e203dc409403380661c2a71ac0fb01e6204a630c1ff1c69300e1618271143a1c6414686031da219e43cd87f8979f045450b4321925a2fd2087cc0306620c8408780e706b23b1408a82ed19361b0c5e78bca8643043c5988ec50002151419086f518c1338e2648b0c994718440ef85889807043c1988ec51d692ee63af80509603328c54f40d781ae3a223bfc00f00322fc2247c2e11cb62d72190c69516a9043e34a8b55066224b4412810f0ba6176441d8ea71071043e3bf882705861a545aa8331000215142478b01125a20941908271142e2f445e28bb910763a9c41c810f055a0d7455e8e6a86430c841ab82a51e112c0642688450dde3c2a3bfc48f104638546018824821f1764417807d0eb21db43cc87e90efe338c7598213000a07140e6810f160239ca735ce6b1d3e1a92735c16917ae1b0c176448f891e0cc41ac8433104e0cc47628e6b0f2e2f14768c2c30dde3b44138416f82e605bc50d82ec9d8f07140034a5394a600d4763448f86620d5c1ac829f055a0a941548197091d338e3358ce3170d123e34a8b5506260cc441282cd03f20b8418b80db17be1c2c41c86150cb6176472584d5091e3ada753c5e51d4d3c2676288610dde3c22785cbd11e131c6c773c35906ae027c7734c3188ca30c274ec3131d3900c607180309e0f17741374dab8c3636aa75bcec51d6d3bfe3718efe80630dd4018443d885610f2047cbef011d3a7e2128e9e9e0b1cec6e249bd8e7626f262cc42518b13b1e1fa8ec682af0b740ab4dab8de236aa76fc32b12c13a8e1908ed8862f0c5c76f49eb861e27aa6e6c3151b992bf62f28afc9c530c6c7144e538dba394a3c4c6490f1138461678e109a731074751448f8a120ddc2474cab834a0d7a5aacb551a72249c47683311d6a32ac073835908662f2c08a8efd99360bb275acb31000215140d080e51e06335c08481050eda1f8c5f3871b1d6a14245554cab966200042a28c61995606646304cab99563bf2781c1a101ca046269ccb55107d338e38e8ce30d861bb417684a90a552d5676b88e9066225363718719000215144a68357050e2d524a6cae509ea141c3718ad70e320d5c1ac8529050e34e44a64ed786623b5a59bc5e5166d2cc60d58b309e03186461d8d0118a53b5e37187191dae1bea601c1f9001a300a77fc6eb0dda301277ec7190e3619bc3ea4c058d82301277dce7910ed3be6283862f0df13bde2d08b5d0cb2191400747958b2231bc2bb89430fa61e541094bcb83322f2a77ac65516d526f618e89bc9de708145604ee782da06ca616c199185925a642e80ef12d139e61668311001a39e276bc69706ad3b4617c8d978396084a6b2c2cd10ae21cc0068d97158208146b287ee9d2f37a460f4e878fd2) (ReplayFast.packedGroup 6 0x1dfa045c53b07dd0196047805b064a0194449888913fe222c0d7805b1126220c000832d065e231468d8c1110c20a7c18e81f90182036c07282e1108a34ac67c80690106022c0df8162818301f43d0876d0fc61d543af811f17762c54297823719be000c0284065811e0194166805b064a0304485890306260cb41978307045e06bc46c800106be0ab46c981f905c2036c58a40c1811e019416683250dba281c1898307018206840d581af06a62e7c46e8cb11bd20cb45e587651cfe205c1178313059a0b843d1877b049a00644388abd080600a2060c08f140e0c946ca812100ca28ec07283bd01ca2374196832f06be0aa4156876d0f0a3c0c08f814b0182007c0304a3b864a0b341898307045e36540698a3b059a0004196832f17620d7c15482ad162a036c17081f906f239744214b158eda1f8c5dd811f0a5e155466f897b004a123436086c517f128ee18982cd10aa0d7c6588de9055239fc4388ea31dc1281e032805b122a281c68d8b14940f016c48a81af059a0c941838695122a207c36e87450e5e1cb41af85170a7614fc3078299053e0aa460f80910d1e21e403381f919be155413f88d3086a106c2f5805707520f6a032c05b00ca242c39b8dc480cb016c19289fd0e6e019458a831107370aa44c5885c80cb016c19289fd0e6e207c36e85370e660b3418383090c1e0a6403280db01ca21740998b711d2d019619289fd0e6e14dc166830901a61a5436e8733060e183c14c868f19c6198c02d88d30bbe0c941668309103e11fc50381a106a6217434f86a3196204cc74b8615086a318404882e100ca10844b480f514760e6a503c32f065a016c47682cd064a0d7c530811f02320ab443c804b0eda2c940fc878505c225a40608060877b13fc0a6408f864a016c6878a07124e2244196832f059a0c4c6ca8913011e036c07282e110b632c4600408f835e0d7c4748001023e2eec04d876d0ed21f8c2978991011e216c2fa81391e7a0ef45bd4a0780b632bc634889311061cd450380e517562112634c32500b632bc6878bb1140e036c072805b064a31a4166885d19830c446588c6105c132be657890a940f0c9402d8d0f0dba281c44987350e5e1cb429d868115962da2503c32f065a016c68c8a07077b0ef45dec4fb1db90ef60d7800106be047c5dd809b0eda1d9c4cb894b0fc61f1c30f852f0aaa11241de8df6940f016c68c81af08fe2ef469082cd0402281c39a83131981281e2f78af700b60c9460f835f1ca630dc14f86890d0a160410d8a06977b1b745de8d2198d224725dec3f3040217bc3c48a7f0b42169c369838509a60eb45de84be9a3331a448a4d0f959e27f44858909195f2224634c3131c79315e3428732989f10a46274c0d82d63032609c17502f228825e7c6e70dca2f3a0e6cd1d193607343654aaf91b2265a02dc05b0002304c5574c5381363482627c42719b62362609c3271826016c441888b065a0cbc0d784fd0aae30440f586fd15de028c3728d1898270c9c6094bc39a7a19d45e14c1398a6016c192888912fe313c4228b3b0a2e1ce439787310db61a244478d251102304c0db81b9100d314e19289fd0e720c9c627c05b1122220c196832f17ab08ec0f58619179f34045e1cc53132d2c1646d8b0480b7016c19286a1176323745bac1af17dd1a8600088f1084e10a466d88d90dba0fa41f383e300f601e403a842b084a14dc4fe87330e7223a43508c3b16ea2814426812103420394285814c96eb203c166831106120c1c0998299012220c4592806318d2058a350c2a90c561a824cec4e913392dc64188e5901212d5600687630fce07e4644476381ea399a1dcc76d0eaa1da43f1874f193614b40e686e70d95016e16683250002016c0c981a116aa3cc4183876307711e8e07a8bf08ec72d5402d81af035606641928001065a07ac0358dc3167501ae0f58001032606840d781ab03322dc40358b9f10a627f439c87a310b501ae1668f31060e091c1848de9026601ac20188df1c2501ae1668f31061204cc6588de9060e091c59281eb00d631f46238a150c321d8a035c1eb11be01ac0b180f5132e1ff430c89fd0e722ec25b8c1eb0002163c11d8f0096ab016c0d58199065a07ac69e899708fb141c20643b990f6217c59282471bd232c46e087e700d62dc202fcde919621cb4183847d15c2077c36c402984ce0994014805e80e701cc14786a10d3e0ee4223440d8c6a1c020e6c1cd05dd016e1af840d00b5260617983111e82217c42d848310a9103619783c183d60f045778701081a19d21e0c5070ce9016e02d8b55078125fe4c086c112fd0f06072832f0781016e02d8b55850a0d7a50ac1eb1ad217e44cb49e78c5e1c023d1c6190476265a02dc05b181a016c1e0c35f023e07ac04d83c080b70cbc02d4763859a163c5418905123e313c4fe890e8bf3141c1bb8aee8b1f21ec438887710de120e39c89fc80b7016c1af81eb0783252c13ecd010477141c687405b80020d7c14f82ad0136028c08e805b03d71b9c5e1405b83d63cc4166823b15de1c04206805a847707ac79882cd0a0e016a0f5c6e50df61bf42fc848305ca1b2a02dc0e701be0bcc19287d30f8a1f7c3f887a30eae19ec11d82e902120b142978d2900b62bbc37e87010d7e18dc2c781ce80b71f143ab81c30f221f4c3da8093090e120c1e083a300b6)))) (q (q (q (ReplayFast.packedGroup 6 0x78208ac6271bf1016e0b080a902b9007e16380068003000402d814d125623c400f823b039a068442f811506ae0c7c5d5889517fa0b341548482829b016c000826510be23c400f814d039a22540cc82cd06220d5c1e0848396aa21ea229cc670f7e040c3db83a515d5016e132805a882f116c3dd43cf89860f3c1d6426583420732030c061023d062e37886f31809022e23b853b1e55016e0c5805b173e073202dc18b003e259c00f805b1756105c18f86f511ba099408a89031116022c1ab82a910e23a8c0fc8ee0882f007c4b38bfa8643384c31f8912859306041a5418b80b61cdc5d5801f0316216c19087088317000402d8737175621342a2801f0d2a105c42982c91a86198c73a88570ae6173c22985b30b6a037c073839f0422083c0c58d1d09922f2c4258355172a3d1c00344538e6e0ef42b985cf109616cc264839f0315105e39b8bab003e2a7c78282c310890ef62ee89dd1bed073e2bd85b50c06073a1cec3d50d7909f639c84570a6e388210dc7e30a59073600f835880c301340258f3e80b7016c03040658c9617b4359405b80b6217418888ed022a224a02dc01f00ca21341ac814d0332211402d8f3080cb08ec00f800100ca0d641ab81eb033206ac0e6406586220534032406180c2086c47682658212007c5108a9f05e20d641ab82c5050606640d581af1a2e2f2a10dc061003e00041ac835703d606640d581af039b04246938b3b05e2109c296828316a5018603081cd00c20536374801f058605320e6c8ed022b0b0c00f82ed05d6308c1ac83570202045414181ab17961d643c08c2905f604b477184dd0915053661182ed05d60bec17c835703d61bec0808283039617f412d879e80c3007c03282cd00c2053430a821b039a21741ac8357035e245456782a910f200340fc896905c1073600f82650e72007c1ac835703d61c0437d819903560a7c28386c30dca0734175820d0506265c6e78c3b101e30fc2ef85d9110a230c6b280571359086e1a382cd003e086c40f885d121609f44b3891484fb1b7441885370e560fbc303808f082e15aa10dc6150436007c132cbb10476205c442835906ae07ac38086fb0126066428386c30dca2b4c4cb421b8c2a0b3400f835906ae07ac38086fb032606640d585070d861b9417582831a8e2abc4cb86dd0a6e203c395856b07de22143038453011d019600f88931112220c11d888b06b20d5c0c9819900ca224439c8d43043627f414e818712b2201a10dc6dd0a6e1cac3408c191c462da20a6c061003e053410d881f10ba22141ac8357035e0a7c48a83bd159d086e00f821b1afe007c5d8823b102e22141ac83570326066414f83c104c908ee00f89668437007c39c821b109a0d6442d819908662f5210dc7390e4a0d2400f835906ae07ac0cc81ab053e073477d8433047618645578c3b03f20fbc52d8279048e237a0a6c3470692007c1ac83570326066414f814d10ba214c4268b9f03d60f04421821b04fa216a10dc9eb0dba14dc39582cd18121a0410d8c1911be30dc2c48a83040e09fc2f7839d00da029c116414d803e0d5c14f8359035e0d1c0a6881f12162454442853700d6249c1dec2a910f207e44ba414d803e0d5c14f8359035e06640c9814d1762205c1e0888504cb21c40068063188e251c0ae414d803e0d5c14f83590332064c1a4814d11b2205444283c110de018c4a3815e829b07ac00f8357053e0d640d5819903260b3436e85370e560fbc0a681cd1df608ec2198619187607e452d82790c1e237a0e6c1eb055211f469e82a11b9d053639586811832023a035c83112c901860a6801f10ba214c4268359033206ac0d78b9f13fa1ce41ab806110b60a94035414d859a32c46f48307003e05340e68b250ec6091c3d687fd0dba023c201835906ae07ac0cc81af1a0221242418e78829b007c000835906ae06640d581af00c221e42c7886900cb08ec0f58d0080c30a8415480611a1e2452030c47d03d634f463e86a11785016e1e08356803f29b413280e503420194000805b125623c41928327065a0cbc1af88951b2a0484781811f029605341de809b0822007c5fe8a6100c10996032800100b624ac5368add0e06217c30a88f1064a0c9c196832f112a0b346f483071bce08bc6e084031dda196c327891f10f624a41548b1304ca099c0f38ce096e3217c58ac31f0e152b76032800100b624ac1938f3d112905360d080e5029929b60008065064e225402d8dc5125528ee327884e93ff1cd475847d5864e222a3d1c463173909363138bb50db108de2c486d8839b0b3411b406580ca073412645fb813625ea0e6c7a30e6e27fc51d81471626304c232805b00020cb40848bb116761da43ac87e90faa06bc76d8a6d023a342407381cd12f617ec3008adc8fab042423287d50a5a039c27081cc9477128c5cf835f05522ea419381091e0604644228a0781b638924ffc73508ca0c945fd81af173a0c9c084811910b6224406d831f059a32c460082e08533183c14c868e8f472eac19381090e120c4c78188448eff145c59d408f8802023a126c24d00c91dee1d088d2849b016c1938893059a0424197832d064a09342a28a211e0621741888cb118c20b8406d8bd90231093602d832711260b340848325122a3c0c536885d01b6330211bc7631965019619380648183119c245408f802e) (ReplayFast.packedGroup 6 0x39840478219145e115205bc2cd064a16d4174820f023a046401080db12be02dc06e8e7f13020b823cec8cb118627f22c4c5d70bba25942be890f11c227f211dc471047603fc677811884771c3c34a89690fba2c6c69e860d0dba11c416686d90ae2264c11d839f12ca0eb42c485b28c1b10ac6f6867a8b132b844ca423b8dba11c44ec82cd1e6a1b620e3c739098a11c429b89b501fe2c6c3ee89691a4608ec0d0885b109a1da43ce87f90552071a11dcb1b0fba25a4530811d023223a4784802101ba1da43ac8d1119361d2c5e18f1f05de072c0e2805d04d1086e02f821b047621e448a81af0b12242c0848a61124e23b44b4835f054224f41ac811d02321da419286f30042217464d80dd05de1d2c10789d712451626530892706b211c436e8325064e1bcc44982cd0e5a1cbc36c86810a76220c04786dd08e21b6430686850b1208042f785fa8477086c387823b0c1f2a2c59f886910e2183c4b34b3f951621a44378871021206bc4b74a8b96361f744b48af315152c6e1978c2695e706bc570cbef13f92a2e4818109077125a60d58e6c8477086c11d805f0dba25a4579832715162b840d7888a95e7259c496891295c30c9454581af173e2abe1888f1d196239fa545ca6106be23a457989128477086c11d499588e21b744ec82cd0db23ce448785cf1e6a244211dc05f0dba08ec4b4c87110d2259c60883250f4a2d8c741423b8476064c0d78b9f0ff2222c07c85b986223c7456d8e7e84771f7423886dd06be0d6414f82a7064a0c9c197858f059a1cb439786d90cc61a14340853b0ae2023c20189650b72047408c80db004228bc11d89770b660b8c10784270ed219d43a586e7017e1b2a11dc2cd0dba1cb4340872f0a76023c2e58a8b047516e636e8471059a1b642b883250e5a198c07f82e90b7216d41cf823b098e264a4b2c91111ca27f211dc2cd0dba1cb4340872f0a76023c34284710db2172c11d88830b1208042fd4883802a077c4ce830c8bf73914794423b8dba1cb4340868508e20b3436c823b03aa3c722c7c88b110627f211dc0f908e2163c24d8c931685086e10d887900be08ec2fd477b80b621aa2fdc90b021223b42fd81930342217437983571a4e2a7c178893b05420b1428b8c2d0ad21e5c265877b04251bce192832711260c4478e8cb118c117ee485810911da29841af811d02320d6449382a705420084192832f0eaa1da42fd8c9b05de33a449183a1041e12bc236874e8773259421384290961086e02f86f30a8a1c3c1dc806b10ee21bc0848b13155e10cc434835f06b20c9c19788610eda1f8c4188a4d0df621cc69b82011a223c74421406b8a8a1c3c4b481ab033206840c985450e1e1fe403587dd132a086a4b4c7dd06be0d6415482a7065e23a44b4890880d7224444182a900d50ee634a83b910d221bc084896f155f064c0d08843155e218455dc2c315752abe07c8f1d06222b6c1bc496f823a0d7c1ac809b065a0cbc4a543b987721fe637482c3064e25ba1dcc3b9032606840cc81ab0a8a1c3c3fc87dd132a22244418968932b03e42a2870f1e3a0c440f781ff02ba04d43d6899512d304244b2c76d0eb21f8c41886fd0df63c7c479c46b09ae12b2418c6c10dce14b425647f984361f7619682a106ad086e69e87dd07ca18d46e3821a8773393c00087f91112220c084835f054e0a841ac8119023a0cbc1dc80210eaa1da40a3897b19361ddc3cb82ef01da00142368d0504251fe63fc8e6d06b20ee6196832f1a7a151438783b90c2a18c431a87dd1a2230e410085ef15ee272c2d38d791ba51f764298d4702121b9c23587dd09590ee637d87010d821b9c10d850d155e04242578119023a12b4213802101ba0ee210dc853109a04243b6821b09591fe616680f91e3a0c440f1820103de07fc1838cb1044e087457083630fde22c42e1863112ba206a379c6f3032625a2379c8f306b108ee26284711a46131429b8471136a25a42b2817f1061017e00088ff00be000443688d513fa23dc39c823b11f909f632586bc80bf000447f886d11aa27f402f823b9b2201ae5288a61033224b41968bcb0f3a071a02fc00111ee23f402f888705860c9c54f88f50dba14dc6048c6d06b2064c60c827d116a0eb4045405f800223f447b88ff10da01ac47a81091a7a1fe40c981a110a20c4443688ff1a7a0b3447b88d500be1b3436786db047623ec4b288f90de6173c2b987010df61644373840b0f81259610085ef05c2168c57b848f1c8e31d202fc8f500be0c941a383491276268c28b89648ff3000447a810911fa2354387835f06b2046408e82a705420c9419780210eb217ec3fc867b19d223ec1d085d7199d27f60d7835f054e1e944b3406b800214dc4fe8325068e0d244d1807f00d629dc4284af588e6023a56ec64515e92b4e69b8e1a94db141453e4a5b81a604440bf815a935b05f40df8083057233e24bac53b168925a62628b3e928f07e41668ac1015e398246fc5f303fa0e2458d48c59ba63c5a418c0b103751eee367849e8f3f2b84354830d0b4e0e4c45b8dd28de723fc31888f88d43101c3e0460f982223143d2458f84023c72135c347049e0c2a0e3cd3d0c561c0437d8bcf0822099c13581c7047915ee70c86f1132d120e114877488ab115404843c191820e02132c8bb0b4908ee2998dd8839b1b24175414d842e)) (q (ReplayFast.packedGroup 6 0x3c9437d4ba5974a0d6474a83568bb7188c2ed8590967f0b3c0f78978803f173c2b9895d0b2200bc00f8f3e87a7175c1d08b3e873b126c24f83d307391dee36d8ccc85ab0b5409a877a975334f423e81eb0f7d0e362f8838c88a715d42b98452951f13a454749ef8a0a2bc21ecc3d907ad20c62198e2713420cbc41849a18c32344471389971a0232aa1c1c38b070635ca0a6c9a1029a132c24d86cf0e6e12841c186d7172a1c14303872d0e5614e4384860b071611d44f783130696022414d88b103de07825b8c873138a21d20a6c4cb1342128424d838b08ea2ec42a289290fce0534382899f13ca2dc443d82a9131621020a6c4cb134227bc24d86d709420da41c48383172a2ec4494838b08ea1f9c30a860b123e05345d48924829b2f3c0f1814c979f17642cb4ba98ae617342c84b439686218a4d0c9a10e6e2ea25e1c6d30b0e372a4d0c0f301f626843f38bc310f60c740194bc3908203e442f8bb1125230d445649a19762132c2a28473093224cc1b48bc3133e2ff439b88211a463c2c420885f134229e444a49a1923e17641ff83f306263cf44d086150cba2c940f982cf0b2215c46ef4bc3899611cc49983ff07e62ec43828709063a19725d8c4cb0e761c14565863f176a2ec44dd4bb588020064007801706c20d9424c4bb18e762ea616e8708972b26ec24d8b7b8d9e023a5b4c33b19792d8e3778c5c96ab1ba43654b538a2e34ca5a1c6471ddd2cfe0848d27199e390c2584b13819a0c2257ac311108d2b86374887c95a70b3c3ff4acf8dca187437c47cb8f661f2a557c45b0d752a2e00688248d2f1b8c56b871906ae28ac34b8c7094431b7c23886d9059e3c2a4fec51f0961275e18f89b59c3a208a4d6c94d1065265637d86fd081e3c4c31b498185860bac17c820d1d1505ce19f82fb02e61c6a4b7c69f0d4a19b474f496587b610d43514945824e1d3a479cf1d1045220e3328f10906334441ab8359032e340240bcda50b491f8e2ec8e0c867b1d8c0348e29059a26b40b14289867a0be414487188f4b2f84384479f8bd2191636d8944852f1964322801684a715fc129824f052e0c223cec3f307fe19723c7c0f31cf51db62328a210956042c3c746f3895a12ac0868b848c1f1c5c38e828519a117f60798ac08bf717bc6cf40bd8232047401080ed017e02f43654409835e154c0bc8bef0aae1c0437e84090dca265a2c7c1af0a0a30441428d110e021bf467b855717de102437281790146265a135c2cd0dbe3af4730849f1cd60b8211bc26b1e3a086c2c7883e843701ac11b821a84d709ac05b883e84d70b6c03581e31026209441c82d108ea18c44ae883b0db633342c78cb1026a09aa2c7c06b104a20e42c78826816f01ac05b821a8b732294455886310fa163e31889508a7f082c29f4589863e25e407c8eed175e2bd465c453f83ee0d9226ec17d028912de6b48d3d10e512ce3fd85cf0fdd115637486fb05f20bec37e85fd09ba3c821cdc6e91c5d0a0637486fb05f2059c1ab828104b6252a1b7c3a10bae16da186c04b06de0f1a0e3c43908863ada05bc30d18c20b4400088ff08ea080448e81f910f2078c05b8acf0bb2093205bc0b712460c3400088ff040224740fc887903de1d1434a8685038d02de100891d03f221e40f18001016e23fa186c201123a07e443c81e3000223fc36d8923016f25743138acf016d08de11b891d00be21e41cd8acf08aa248c05bc915035e0d6443c835f05420a9c4768b1b0de602dc3b48755061a217222ac9270db617a43428db7038d0e6e154839b1e3a2974449423780be21e411b82a914c2068442e86f306ad08ee2388f26846f080402f8927046e2b8c11d8ec0846f2b3c48a81af00be248c1008879103e23b458d835f06b20aa415382a1064a0c9c3798927159e1da43aa889310ba17bc48a82cd046e0c364858109184a03740718c9b0e9e083c177423795ee1b7423886d90b021e7c72985fb011d02de48a81af016e21e41ac832711260b3448a81af06b20c9c44983250de6248c48e85cf0ae611c436e82370db2220c0ef8733061a198c0698c650b6508de48e87450d2a071c3408236816f1b7443c80b70e8a1a542f486851b6e08ec48e81c7922a06bc40f88ed06be25a415081c716360d643b38325064e1bcc3e3889310ba0b3439984f30a06398428b89530aaa187c22483b10bba2b241b48c6e847717a436e86851b6e08042be8a7f148a1e2441582d1186d071e1ac8553064a2cb205bc471098a348c1cd8ace80d7086c05b806b10de0424434870f0c1e2c6c2a2873910ee2c4c21986190eda1f8c41886fb0dfa18a44798c3a80d702dc10d805f0e1e2a2c39c806a816f017c23886dd043602dc43481c70e8a21c434a81af06be259c4b783250f4a03fc7418517136a130c2638454838f11c439c84c510ee2c6c21981c71a46210a0e3c619162621a40d08d1106be2b4c61d40b780be086c0e38745038e02dc4b38d7f06b203e40c987f90b72222a05bc1c7064a02dc0d78b9f155e1f5205bc327064a34f458d87dd12d21a540e384710dba1c3c1af829f0b1e0b3436c860d0476131c3ce858908aa02dc06984b7061a1ccc0ef86110d12093a22ac6dd0966315c1d640b78fba11c436e84c30e4214ec29f8ae10dba0c9c2c78471059a1b642b8869509461c3c40b80b712ca17a42188b5b0b86) (ReplayFast.packedGroup 6 0xbbc3cd8521094a24940d68119023a008404d809d0aae0f5405b820f134a12cc1c4849e934b1b14231880f199e127c1b48389103228942c8840f19410f561418047008a1b6c1ea8cbf0cc61a1440c881d0bb21a8a492c28b101e1d9c3ad84090232047401080508f371b2454f810905de0a2c235846d0d8a118c00980090022212420087e7076212c43cd820f124624945a789311327102408e49318042102408c4925981a34d40108ed2924706b477448fb92ba00bc2c8479b85160ec41418047008a203c40d83a50db61ee43db879b07aa1a1440e8213197e071440c85d91792164a1eacdd507aa127a200c1090a3e27f425686c90d820bbc64a85b10cc6206c2f58dd485070a0c20080131e8a00240088849008e010c06d8923102a12ec28b8553034624943fa86dd18ea208447d848a924b036c02380130012010c008899319ce380c401492381b6004c0048011184a2a14490cc750fe90a0e14188150012004400988491e8a100402380430976145c2a98409835e2022141c40100263d14004801110920224043807f101e042446789a3101206bc49e8119023a154c2ab80210a32027420482f11dfa0d74141876888130224043807f00120c94193832d100e34ac204881f1376183c49847a99c7a20721a2c80f0f560d140d687a902320474010874e919f004c4838f448b1f001c2c9440180263d1400480111092163c40a88cf01b6248420086cf09362442490c013001200444248815199215241ac88088803004c004801110923d142c78815119e036c20089bb122110061928013001200444248f450b1e205446780db00fe2484491892512620c640b1870b083e1004323806e9263021c00881411b2924960098009002221247a2858f102a233c06d80870a8224844918325011201fc407881f0a0a13f428084f10fea268c3ff84a106620cb43f38ab50e5e1ccc3f28745062a1a040b1841d0801248e0098009002221fc19388089243021c03f81be9233188c34e458f80260024008858f1223200c483c0011011163e02380430976145c044808700fe264c66a86df0dba0da405b88211336201c4838ad70b1e286c38d871d103e207417586bf1e7a16ac30a86490b222062483c331101123ee3608d771011233e044808700fe004c00480110212309445381190fea268c2a484ad08c631d424d48a796760424538488f820a066c08c48758b96216632489a4907711cc20047fb84022062307c08900260c6438583071bd2379c72084008b1f1b7c36e80b716e62082029c0531d850b7e1978e9e83ab188c6d3414d99fa183c34f40b7914e2fe40a680b712460c4c453870903aa244416f87370e76249449083311b1e0d5a0eac8a703aa06bc41d41d5829a02dc4918f3d114e075432d864f119e24820eac0b71246053479e858f114e34bc0ea8c090ff621620eac4731e7a0c4c38482cd05c22e545248cb9007a3d2432e81d507321cd436c84c70dc11fee05b8923029a0c4c45382cd0ff6393c18347fb81f603cc3fd80b7124605341898709114e090c43a87351c3a249243ac875114e2a5c490458f829a02dc4918313114e0b343238de70c7e0c944908d8f06b9162651784751b5100de1f98ddb027200dc70542df8b12053405b892306260b34453883b1e92000447d80fb01e60b7c3848f3d1cd21fec39b865b17b22c941218187138516260a680b712460c4c45382cd1c2e30147a687371e7a078c49089250c2a0cc408788fb0476241c3708589123224c441d8b27153d02de0a6858f10b20c444538c090dea0b3441d800111f63c747a480b717aa24922c7c8a717f2229c37a814d059a20ec0d08359064a0cc4492806b061e07e47a485fd164a306217cc32505d90536447814d0b1e0be2616c40f0aad2c7e39a870485f31854453891105f2248c1938961162a21622c7c88f1076229c0008b1f11f50536453888f0b1e24440a68bf8963f229c19382c3153e29dc483823b10b1053645382f912460c9c1618b1f1812216441d8a9f120e13140a64b1f914e0c9c1618d7b120e2a7c41d458f914e223c19389610b1d26ce16889b28b1f223c2c788fb163e229a2c7c8a705f221646028923063e163c4928e3d1076248445381af03f2233e53088748b1f229c17c8923180a078c18f8c090a8a1c3c7388919190e241c4fa8471098e127c467858e983f1b9c27886f893371bbc4cd4aab820a0464606816d12751f0e082819502310e0627f80e5023e04644d58bbb1556154c60f83bb013a0414012840507021ebc3e187670e9214bc1a08c54984f1b743964c1f89fe2a6a60cc0fb0ff5304e3188d06929b0c4c17048e580022532132c473092a09922c7c3690b2d0cfe2c78960824b0cfc09242f991ca059e3748327058629741ac82eb05f2059c141809f1aaa365a604c0f917f1301641d8923063e229c40d800111f625e478e80f9167e1b4436b82d11e162eac45c87fb071600e41d6816114b6058c5478563098613425fcc8fb163f000441d414d88e2206c78582cf029a246458f85810db21b745b48924829b162c41d8471029a397c5fc8924829b05345fccbad114d2fbe31f870497b30b3c1898f3d06161c246fd82430e7619725eac3310d2d1a865d783931492003a2a6c62b0c321bec38086a50dce15343504bcf917630aa132c6d308ea09941b24bb18dfa))) (q (q (ReplayFast.packedGroup 6 0x2cdc05b48af944202da3bdc77b016d1e7e3cf80b690eb16a45b8426b84d602da322c645016d20ee2d48ba0879f16a41e74821928e02da40fc9f3016d207679a80b69037290c05b48199d1202da40acdb7016d203e75380b6901b278405b480b9d7a02da404c9df016d201e75480b6900b333405b4801931e02da3fdcb51016d1eee4a780b68f532acc05b479b95fa02da3bcc8af016d1b8658680b6886310c405b46df941e02da057c0af016d1b6e4c480b68b8f171c05b46ad997e02da149c5a905251a4e63d80b68d1f2cf405b468d9a9202da345ca7f016d1a1e6a780b68d0b350405b467f95c602da33bcafb016d183e5db80b68bd730f405b45e996b602da2f3cb8b016d179657380b68bc72b3405b45e1948e02da2e4c9d5016d086610c80b6842f085c05b43a9875202da2e2c687016d170e34680b68b831a2c05b45bf8cfe02da2c2c585016d16f636d80b68b771b7c05b45838bd202da2bec5e5016d13362f580b68967178c05b44a58bce02da204c5a9101510062d4868e8773172405b43af8b8602da1d6c5c1016d0a2e2e280b6850716fc05b423b8d0a02da044c5bb016d021e2de80b680ff160c05b406f8afa02da030c5a9075d011e2d48692808b16a41d640438bc202da020c5a90dc1004e31e86b2802313d4060400990022024021881500fe022404380410a8a004c004801102122aec4038d2b008a207c0238311061e2c6c3fa880503421f744b4835906620ee2023c04100fe022404388cf1012010c40a81091576201c0048d2b008a207c2a280130022011c3fa81a106be046408e835916360a1406d809b06623d241dc8804808f207c03f8089010e268c0098c7512f23d24402806b040220844e98818808b022404380130012004418987090e6e0d443078b19060e1fd412781a1131a3d22021c809008201fc0448087119e268c262847113b21b7441080110476011c02184bb133a145c6bb83510dc61bbc40f8d95100d0106043807f0112011416188070026002400888491e8a018448389a3008e010440a87e70dba010c23884c30a2e0a0c263880d0516207c67b87f51e3a0c4429d87ff035e01ba145c5170026002400883130ffe06bc66f87a880c3021c03f8089008a0b0c40382c7058a1b243618041102a004c7a282830012004442480611be21c6c1a182e512462d3c14580e70042038c01689a30fea131c78e880d094a133451c428b8112021c03f811b00960094406848d098e268a030c08700fe02240228041102a004c7a282830012004442480470086145c29188cf134611c426384c3101a1b7c05b806108120b1c16286c3002600240088119023e0b94025804d0e3219dc5a7406180822054141807f0112021c46789a3098e011c28b804308e2130c36f80b7002600240088849008a0b0c40382c7058a1b0c1608f4501b601843a8877901da2b245628369103e13344a640618026002400880e3005a1fd42668f1c808b004c00480111e8a244414580131e8a002400888490112021c03f84010ffe01140378359064e201c188806080df021c03f81bf0082205414184c7101a11c40098f45001200444248047008612cc26185170a86337c40e8e3d103e33dc3fa80f902c62b2420e8d39040e01ba022c08700fe06fc009801100121ffc2008041102a0a0c263880d05163d1442480450112021c03f8013001200441ac8327100e3c74030c3130fea0cfc40f404588e2004c00480111092021c0238043008a02dc03084c30a2e150c66f881d1c7a207c67b87f501f23c7452f4061901e1b4436e82e11042036c1988060808b11c40098009002221240438047008a010c36f84c30a2e150c66f881d1c7a1a1440f85c919ee1b544bc87f4899b078c4e287fa8967078c00886df016e08041bc881912ba1854318870b103d100602088150516004c00480110ffe10041ac44a58bba1fea200c0470026002400883310fce0f5636e808a868b081c2bf8e548517004c7a2800900221024424404180263d1414180090022212425184cd08fe010406d8c25124101060098009002221247a281091326004c004801110923d1408482830946134426683d5095a1464290894108021f9c23f8041153e0bc416282c7051624c45a78a2710110a2e1d88047008a0a34108881b074a1b6c2f587b50f6e170c3d8828a8083004c004801110923d1408482830946134426683d5095a146428b894108021f9c23f83b1064a010440d83a50db61ed43db87330f62198c145c685103a0ec40238045101e17ac65f85c5103215c42ec8bc91262164434e840506fd01060098009002221247a281090506128c26884cd07aa12b42908517128210043f3880f094a12cc40c893100820bbc4bb82c5058e0b0c64d828f169e0d145e589da808315cc19283b1101e0a2c17185b112f61b2c0d6809b013a155c351881d0be601041b485910c2a1bdc58f881e8083011c02083db0f761cbc35687328967004c7a281090506128c26884cd0012004442484010fce0f544a084a5095a148428b83b1008e0104407838909660a2c2d889310be225ec1ed809b12ca207463b849f0c7a113c41d44b387120c94009800900221f9c4bb86630f761cca252c5a90026002400885cb0ba612cc40e8389162221d43ff806b103d0f5600980090022212420087e70762042423186c9153e) (ReplayFast.packedGroup 6 0x1584004445d88ba00222afc55f0011116622c800888af115c004455d8aba002229cc539001114d629a80088a6714cc00445378a6e0022228c4510011113622680088e731ce400441b9837200222acc55900111cee39d80088e6f1cdc00444cb89960022571c6550c1d2b3600c8017001e1eb2564c5d90d392ace2dd83a9051529fe0fe80b6922f245c4174a71921e226a52fc369148f109c21283be9487177c61f4a39885210ac6d64a21821212c24e0c427084a17444e049f38956278636288f6922f000446a491391ca2352487c3311d8923de213842b0b65228e6c888fc90ab10dc2808556903f0cec40f483795ca13c428082950ce91f561878b24867b03ec77942b385720acc04840098012228a059c5bb0752339a02dc05b10d60572004c837001207e400088f70166002418d833c846f0c9453b40b38166000447b800903f22e7c1878ac11e2a393c59240b38faa2152004c8371146002437a823701660024489890f10e308046ce80b68167002437a88a3106e21c4059890f13a608de0358916816720dc451800111ee08dc00486f5040217bc57b89e1122e1d044f986150b4e0a4c1c4838f08be020c02380b293e728ac00449e1906e228c00489d58dea01aa489c00913a621c246ec50b1ad91e7e2c282170f3d222e2f68492846f228c11b891310e2275441b42379226222c10081ff13e623dc4f0800910e218ac37a88a3046e28ac48b47cb880a0dfc3e584469117244c004888b11ba20c445149fd8a162bba445c91310aa002443889f311ee3c74528888a93e727cc41b43b98cc60ee24f0c009122621c43158837002a39fc4f0885513fa002478e8b3293fb23dc4f9c001114522f62ec86fb0d7e16442c987011c4e22f4017850b1dc927860a3883710e2275445149c38be229624afc2c316a91036286840c8db7133436d459f8dc60b0c19d8c81142e28ac0f5847d189115fe2f7863d0afe2d2c57b859f08ea07c44c74915986e374a465c58106cd1916021806f0c89124e1c48c990926127a424c06f0db11a2e324868a84b708ec39540099146245441b800111ee0024438831d03f2096c19ec0f91c22322419e884884b7228c41b885504b61f563ea8a7684b7228c12d88cb121e2454004887103f20c7441b800111ee23745608f15038602bc592832513862cc430a801e8013096c451883713aa095c12d88a3106e000447b891501f20c7c497888b1e3a3cf40ff8e7f001204d470548cb84b6228c41b800111ee245410088cb07ee257c43889d501f20c7c4bc8ac9167e0b441c9884893ab2e7c530495f863a2f7a481c2a5065a0d72465c2011146096c41b891511ba240c4af85cb0afa17c446584d10742220c4ea8e3f06d20f0c1df804b0872042469684af041e32824eac00111ee24544e186550b3628f470949c3922a1c2c18e831f10e230d442a495f906e000447b895f122a168c4e389e30b420e3c26888710c86384c15489bb01f22e7c1af495f8d9a1b4c36a858112ca25a424f838909a1096e41b825b1206244c451891507a227841898abb11150f4608483311a4e2c04178839f0cc608342d883218b060eba12dc91513fa0c4c44588a307a2215441b8bad122a27f4189888b05860c7443888a30faa20dc1e8885513e62e7c00088f7064211c448988dd122e275436e890f0db215c41aa82a70542308c175807d041a1e64510895f003a000c0f3884904b6084a4afc2ed020223744af8f3f03ca2d7c4e14a218b9e177411d85c71195283e26385c893fb20dc1e888a3173e3a4c4f0c91313c224524f9c9131146245416682d711162eb44f0ce3d122d0f464518837000223dc1908f1508e2244c48a831f157238f424f8bed122e34e41988a4102c50c864518837000223dc48a82cf03de0c8418f89788643245448982cf114620dc00088f708e20c8444583d10db21b74587891687a30c4c4ba81ef059e005423886cd0b0a16a40ed87091e7a0c2c7578ceb0d62034c274822d09860f44022432190aa228c00088f705e62eb4190891692eb16042164321922a2fec00a89130dba1c14327832112ea14ec4f0425b85860bb41aa895d01fe096c4d9812105ed2786514872e93bf131c66a49db823e046c0cf8aa893b32f441388a17042604045f449d593d2245a4e1c69517f626962de82918476160c396872b0d6a02cc0c7888505220d2a4d1c109142d092616982491e85267600a8243001a3aba2c4c4710b761b62004c0090b110996004826485ab002416a453f801214fa457c009115d0e0e0048382932700245b4498f801239aa135c00904d5208600488209313002479c497780122c1240ec009103925a60048f0a91d7002447548b1801222c24b2c0091cc1253e0048da8929b00246c548db8012236a4a3c00917e122de00488b6928300245a448b3801222ca1b0c00906c10d9e004836687f700241fd43fd80120ff21b2c00906c90fc600483f0926300245a648858012221215ac009056921ae004886a8123002404849258a0a2afa490c2990b79244610b83ae920f148c5eb855291cf131c25c47fd90261f9e3fe87e70012000445888028ffb00240008803116231d460387f48fcf0024409800110060b6406d87e711ce1fd40d08e610dba29ac3fe48e79026000407c8802919f10e418644bf91ce12fa2d4c5a919450a662d48298816f)) (q (ReplayFast.packedGroup 6 0x3d43ff800d10fa0b3c0e180db085622ac3748453114a16041618b2b0022151c456858f186e22844db85af06d21e6a2c7c31b1176163c3ba8229154916be23281090d9612bc2d782ee8b1f22ec24188d688a722ac336800d10fa1ba40e185d90ef619b42ec88ab001a21f40e18585042e01d437480111ace37dc77c837d1132133455988a108a60b2c2c7466d801a21f445586e9063607cc0e189af115235c45978b7709aa19b44568b2b0a8d19b633f88a5001a21f437481c30f3e19b43bdc57312ba359c165802f000d19fe2f78c8e8cdb172c2e78c8f1149151e03a82c306762c742838c2304e22a7c5b1899b051a1ef45f3442b884e20a4212831b01de03d43ff800d10fa0b3c0e180db0e120b0c611842b115a1bbc5b1899b067609c41468a9f0a8e22a4328870a8a8f1a545c3874304261f5c5f3442b801a21f416181c30e1e1cdc5f08e07114a37e42ec8899085613342c282170bc62acc2318a73114110ae03a8d6706ee0df4336442780ea109407780f501b611fc00089ad102621040e182cf001a209c2138615085620fc5d58e0713fe1cdc41c883d0bb2359c6fb837d06ee0c9c16182eb041a151c336c5731b0a30c436581e90f2230a22a3c82d038616f426685850bc60eb455984630cc620d4245869d0a8e1db2215c4270c2a000407a80ef10260034214c951104d109e00080f501de204c0068827084e2c5441f82bb107a08a43ba8d8712a1109e00080f501de204c006882703e60c6c13c81df0e1620fc37482cf03e60c9c4c04425904a000443143e98402269a1f3c66d05461a8a1f1c52f052301d43f087df0f6e1f4c1d1888280eb226c03a891680f701bc100857d0b4101d6213842500f6238403a88c30bba0a441b483be80eb20bc03a807b11c223dc0bfc4c7103901d603d88e100ea27044744075852201ec470807507c6172c2ee85cf11860f9c620807502fe23b4282884d01f2126c57d889a87cf0e2c367847508e60d941c185bf10290f8e148836900f623840bf88ed00ea10a42158427084a23dc6d683bf0a9e23c44618505047612943d4884d0d1e0f2c07c8afd11b101ee03d829182fe23b403a8429084e10942a78505109a03e424f846308e212ac46c407b884e10941b483890726230c53888f100f60efc1c488c30bbe175c4748079075619fa03dc2d1059e1eb203cc4710ef601bc48a4075852229c4478873911d20fa41f383e300f601e403a842b084a270461c88590d3a31ac30a890f040226e446149c182fe23b421584250c462b22346c457099614c41d4868d07060f5a148c291138220be2148427105d27060bf88ed0a6e28e4478490f840210ac213842518d60efc550869c90d3080457b42919382230c148886911aa29c447889f3159a31b42de86dd121d27ce2398569093602c427680f902fa06ea4e0c29110d2246247bc5cf0ae623da48cc4570ac9244e2388ea491ab11442b248698852109c262882f91b22884417429182fe23b447482911226236446a842b084a1a7430a862b10d227cc53f491391c205fc47688e90c4630fc46ac8590bb2238242cc5d31076177c461483b84021782272c4b300de284a148c17f05221b7427288f0852323a426283e907ce0f8c03d807900ea260c148883b008a21641fb8c3890b305fc476842b084a246241dc8e90522131423883a91186297c24c44bb8752239a148c5d30bbe0ea446140b18ad202c42b2417f9486226c42c817f0a6e23c44898a4310b205fc298883b17c623a4573829108e233541b484bb1186175c52344bb97de1d120bfca4310762f8c4748ae710b20a442b485650162115c02284bb02fe23544fa81ba91ab290c41d88e917c62b9c2b2845711860a441f483e707c601ec03c807511aa27044ad8c3895cf226c5218859098a245a41dc2911136290c42c842b084a1a542e98a7111e21b7439b85370e5e1cac14e883b0e0e0c7443482a90d45290e573889a90b30a441f483e707c601ec03c8075189e235452185cb0bae174c2e788c311d230e41c488589487290c46c4b058aca115c32486ab08461b3c3954a43852227ce214842713e5278622b86bc921f23642eb842913c238b2148c82f07d201d403d807907c60f9c521831f1a8e226c18e886903420a4453088e88523243c44d800111aa29c447885bd0e6a08ec40482910e56193c31f8acd08e614ec29984d10845290e3848a7111e2243c461873511d22af4521490f960a226c2de890f11e12c1658788d91622226c58288d515f62bf2588cb0f11b22c1446a889b0852109c07d80f30ffa0b3c2c28e8d0db12c3e44d8b0511aa2bec23880b309352c362c2821715652c1644d8001105d2bf621484271d9612aa57dc4cb15cf2dd4417457b8a6e1caa0e7cc3f0af5053661f814c800b00140e7438183460e0245ec623117925de19d8ed083171ba40c54073850a01ca144c6ef051105ce3778172918b0fcc46247458996372a227c08112ed019622780648e7b17bc58845458a8a1cf23a0c5450e81134e2a284d2837f15140df44d18a8a13423a1c5450e8515b62a2874488bf151422f41bd8a8a06f22a1c5450a8515062a28540801315b400445678ace00222b5c56b001115a62b480088acb1594004456f8ade00220dbc1b7001114c629880088ab7156c00444c5898a00222b1c5630011132626480088ac3) (q (ReplayFast.packedGroup 6 0x23fa066c06710da033444f8e0112021bd411bc05f1065033641988ff019a08dc50280cd0ec623fc18a8901063e0c4c490889e862b160c343825b0d0a14cc18a88db08b908de47f8763019a227c520831f062621444438edf120208dc3434a41913e06bc06688ff1c7a3a4c4804a058d2a29c23b1c89f140a20cc066806700be29040d78359064a1d8c21a85550a2e284e38286ab0e611d8e4198a41035e033447c85cf06b2284c3b188c70be615cc35e86bb0c2a198c4ae85b503c60834116804905d20472520ca051066019c02f8a13019a1d8c463869508ae27845388a73062614cc2b2888709922aec47a4a13940a20cc3b188c7019a0a7c46d889f06be064c0d784570a7215aa502c901113e23e4066806710da274c53f4763913e1d8c47a83b1008a23e406680671066281447f8a7f12021b7458f808b14e5281643686f513a601ac48049a1863e0c4c490c851175a221a3b1c8f90ec6240441983a10762173c0848d27199e1c54747476387a620ca0acc1e706ea1652066c8f900ce21b447e8763110e03344808e15113d033647e80cd0bb2019c43686271242227c47e82cd00ce21b41548a871c1e1a7c42881590612198c6f48189184e1502066c313062223fc0668850924323f42ec806710da189c44f88a30d4a1a7c70786630bb2019c43686270e621cb451085170b7a23d42b9895d11f61994419859103ca0424202879109591d8e3b188fd00ce21b444f8ecd120220cc033886d186a284c02f476391fa227c419806710da3b34480870900bd1ae6033886d11fa20cc68d889e80cf1ae430a806711fe0c743864207840e17aa388c33f1065019e03388870d721d8c47e86290e22227a3b1c69500ce221c51c889e897314dc25c471185860c9c1cd427b8e2209ea35cc6b911fe1ca618e87088d73019c4a88886837b13242b24067913e07e4033890106622b0473981bc80cf019c166830f0d721cbc59286dd11ea227c394876310a11ca60fc8ac11066036c0d08a6a8d730c9444f805b037b21441ac81a110650566397830712421cc2066c831113d019e18780cd0d72290416681bd0a6626745028885148e214403381590e52268444f4a419202056428b80cd15ae1ca6166830f13ed1ae606682cd061e27dc520889e837b056435c805b03791ae6066889f059a0c3c394830b140a090c1928885148e258442842b5856a1ae2523cc7516111ca628b89011aae227a0acc30f148d033627481891c4a03340ac40678e521c840fc830f059a0c24274818900ce056602d814080cf0c3c166830909d206241838247116a0904048806702b223f4523889f026a290e418885082b3290c0ac4aa5865a1d62523c70911fd268641888fd12c226845218a468ec71d8c658880295430c944b34a7f91fe29fc5d5885094ff23fc4ad89bd175a37144434a738c9e3aaa2a4cae515ae0d642a488ec94e328643844a5f8e6e1c22341c63112b91176228845d012222d4341863f0d69291e22e86b89487194c32088b494730b0c1938a5d06b2027c14049e18be62782510c6dd0a6e1cba18ac5390e52236c35d405b801a0c541668c7500b636cc3b188028c6f103c2fb8636942b1b8c5c34a13863e214202dc13900b524ce39d895a91cf11cc499468d88e216ec1d488e7094a1a324ffcd4d1b81004e2df801284b716f412d49f39c162d1c0b049db975e3bb400b44bb8b7611c425d49c186fe26e63d984ea936f2c1c02849a7848a191c13c49a18e720a7c15a83570a7231fa457c81d115d245e1af816b0c561a7c2a6828f122d265e4e285bc8a430e8421f8cf3095e12c4025846d0a4220de3a78452836b198c1414099813206d203ac075106d22f603a88bc8b3f01d42cf499580ea276a4c0c075176125ee03a8ba4906301d4418401f80ea007a1c0c0750701059e03a81668a9b01d42a6495580ea2ea24a9c0751791252e03a899488ab01d422a494980ea2e8a140c0750501245e03a89a08a2301d4288439b80ea0e6a002c0750009245603a8f3a921f01d478f48f780ea2552478c075142923b603a8f2291d301d478c413180ea04c2470c0751e7d236603a8d028f2b01d43ca48d780ea3bfa461c0751dcd19d603a8674917701d44a548a780ea254a44dc0751569216603a8e7c909b01d4668482f80ea319a3ebc0751bb906ce03a81b28fa701d461847c580ea25223e0c0751a191efe03a8db08f7b01d460747ad80ea334a3d5c07519c11ea603a8c488f2301d4650477b80ea1eaa3b4c07519851d9e03a8b8c867301d419c41b580ea06d23acc075132d18de03a86368eab01d43e0475380ea2f321f6c07507d91d2603a87488cdb01d43a945af80ea1f4a2c7c0750f89163603a87588a8f01d43b4407d80ea01f229ec0750ecd13ae03a87be88a701d43aa442b80ea2aa2213c07512f50d365bb823f802e006400787fc83231b1c173836e831713ac36c4159856a09fa0abc427084a03bc07a87ff063611fc21586150316114c45281570c461c2c4554157863603bc07a87ff001a21f416781f3135e22a46b888d702ae09fc13c815900c608fc0ef8091186e14f4456834d16de06420c5c427114210ac30a84271052109407780f50ffe003443e814701b611fc22988a500ea0b0c2328a85091a163436588a70315114e0f9858f0eea30ac1f98e048857109c414842501de) (ReplayFast.packedGroup 6 0x131c0e9ca1b10dd00de52384cb098e21bc00184c70996051c79880f9006e0b340e9887a948f03e424d8a4188ea253a50dca1b0006132a50dc0f9093611d41bc48bf90c6275441241d3917e0c24183813303a615046cc48bf81f20d2408988bf06f128163218ef493ff0e8475a84af1c5a16bc0838d30884711cc21149f5818a0424237445b9d061f12227c45b089d06160c284ec93e3131445749c780fe184a013c4f3004e154a4e1c6550c86005a4d0c5330ad525ce5fa885c92570da44e2492388ae159a490c3691cad247e20d870a921b2fac5ee89018b5e34c217ec6c70d7e0bea17bc2f70d860bf2479c50b1681233e0bc89728973131423886dd0971205e2f884928407080c1c98816912b11d41b248098e561cbc442829d05911fae22c80088f6b0a9c15084528d7311d41c583648b5708342e586630b5616ec35c409f813e22ea3b3c56b0ad2115c26747638996115c2b7475b8eb621744118109108e0cc46938b0105e216c434b475b9046042450b88450626211c411810900060cc46938b0105e224ec1cf85b1051a14a4292870910321cec2e5885b1662151c67e8b85119e3bf2078c82710462a2c078471d91e620ca33ccaf510f918ee037857d148a24441fd44ab81f61a8221ec0cf1625104610189c284d31ed42a94003800609a421e42e9841a0ba466383ae85cb144c2a942698a3e0424258839f00060b94177820d095612b43608c950cc60ebc2e583410686248c03e87f70f322e1423586c50662084c6cb81c50c763afc67e840f08221d9c13487c48c77172c33c85f70b2615f42c1891a8957000c28f84ab02120b9425684b105de1b042d88c9485cb1b2417284ac8957000c21ec3311051098e4a782e0834f0c4c43e4071863e249a001cf370a3e24ec4f8871d1436043436086ed0dd6198c17584ab041a0a341cf85b1075e10f42e5854f00e214f403e86f3109a1d6c3cc840b078e013c001821280e3147c4f886ed0e3a1bac49d810d14360bac14686c1095616c421e854f0aaa0834331839f075e172c0858b5900e21d8c69f81a7012a0f1c2058b210cda1d2427586a50fb61fac289837106e618ec3a781c50396098a04bc095012e15523dac0a10a9d01c6038851f13e21c743b186c10dda1bac255843d074a153c3da87b70b5e1fcc20786a50cf11d8e28f8e8287e303cc07d83f08133046404c811a8eaf0b4471846b980de0eb2358c42b1a3e151a342c6d7097f0b4425f45e58be2271a00ac00b002a03cc4b4854d893e132c1cc4237915a08dc2a686850bca22521fcc6310e0108de420892b115a08dc18f8aa70ead08de2a6890107f2243442088ad046e064c0d0885f0ec603e478e82931b3508de49586b90d622ff44568237123e2f7c54c42379256153435888410d7222b41fc890d17fa2aec44a8f3d0c2a0b3408485d90232036c08e8e2505c23514010887b03c60aa45b08597077608da358c3f9121a210445686b10ec72aec44a46b1925622b442081af0d720fe448687570e860424166811901b63d241708d9b141627fc31f870a87f324ac420854d120222b435c83f904021ac40d78743196e25d436686d512ca1d5c17046b188e221045fe84c5093627d416e885f17be068454c43f98a9a2404238892b0d72247c3588bfd098a176424d88af19aa0b742b983f88d63210435c892b115a247c0d787430eae1d8c44a8809064a0cb479e82cd060e210435c854d120211c430a86af0d62194431f887b13fe075c5058de91b3609ac42f82e1045a25742e7857311f6036c02481e51329202654488ac8ec722b453d88408eaf0c4c558470784020e2403785a28d73153445686b9112a371449585e58e0e0c3c188887b0bca217a383c2cd0a9a2404383885f01f23c7471281ff1b361c4623a813513e51c1e42088ad034229dc2f2883106be2c6c196887b1176314c7a446b990821a144958bab14f2217a342c2c3064e21044b38455064e29dc42045e5908206841af8b1b0fba0a9c2c68d3d1a22243c70d8dd08a9b210400088ac8a1317643118d6689ef17cc22b83e0872f18cc30f8396890b17741b885911bee165c63786c50aee00ac07084890eae13dc284858e81d31224248846708d203a4242839783ca23da18ac5af1d010a4e1888ada846f165c3e586a4819b175c1d085b280cf08dc47e889f00ce228c06685d310da0a4c18a831f072d0c5611b88fd113e019c45180cd0ba621b43848293871a23fa066c23700ce0334480889f114628fa066c0cd05260e5c5d5806f046e019c2de8315118e12cc10085e5016e168c20d865f0c0e17a439583cb079214e42b785498372024218ac23711fa177c1cb8bab11fe019c4368147113e228c18a43979066214411b8067113e228c4c5438d90620c562a6835e85271ae411bc0670526240444f8237052624044f480cc8527227c1c6888706561a1406683970bda0c54387820115ee0a4c22b841592ce20ca1c6c685019a0e5c2f68775113e1c3c18a80670a9223fc100838d15ee169c4018293082a115c45a8a0b06221c44428454986261c1a1cbc89f062a0334342870f00ce21b410085ef0b4e2bdc2d082930daa10541cb88b5007613541708833066226841ac88ff03421522342c0cd0c92367447f4315862a20ca22ec53304b50c56066880900ce0c54480805f113d0c56066880910e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c2c881e3005e26dc17080db07e2045c296c1c3085511562b886c70ae62a7c2c4886e804f21cc481869510da07040a0865d0806035406786150bb20cc4197887b0e6e28cc2a387650f620f44637802718750f461bf802d004a047a1cdc1a1104905060e080d50d2a002c430860907fe0fd438182cd1bce3cbc0c3839b0db21c7c3a1801502820de478e439b88ea253c4bc81408383002c79e886081ab002c6e2886080f31ba419382c314721bec314839a8017002c43c83d108fe0c9c161882512ce29dc22a400b81aa258c42183d1063e03e40058baf00f2219c10088168017209417981c101f20c7c55c847110ce127c0678d3907ea0ffc0b18161073205f4005814487a3109443640eb80022f4c19484530eee1df47598489091600b405c80ea81ab14fc43d80d510ee1cec4ad83d110da10c600089bc87a3035443b873b12b614fc43d83270862219c1ac81930ec5035629f887b0dde0c9c087886d0a5a0f444338b87021e21b426588af10de0354412453f8e6e1c24296c32717ea12d653b882487a30f445d784308787266c13883c316c50f46296886f019e21e403c8873096a188c43b882510c60f44035887a8a5b033c43c807910e612d4317861d104a11c4262849b01b603e442187c310c629dc19681a11a2230cc3ac45258096013421544b5819e21e4412807910e6177425b8a2b0df61b0c35f86c10dce16441b4836d148e16bc43787df02122a7c25681790a5909ae0d78a3308560462067c0cf104a01e443083130e121c2c1d8826b10de042425a887b1c7a1cdc431865d09a206bc20d898d094112d6412810900061cec43188770cba0cc4598840312762c0417885250a520a3475b426b819e2184166807910e60c4c38583b108e20f1c13581d9148e106c5b543c7893e28bc40882e084d711c441283130e1618542ee80db01f203ec07988430fca09ac0d181c30ae6362408c88fb0202001a067c82500f203544378471019e10c443d43c3851a17747648b8f078e0efc02683c28863209443980d510de11c41d88993098a09c45b1828d13360cec61185dd10c629dc4218bf501f2127c1b48d391d92058c0b08b8f02fa06fc1df8093078716c43b840cf90c60c9c53b884317ea03e458a8e3d1cc501e60678861058601e44128863064e2a7c53b886f108611c46f141c181aa21ba067c079019e21ec0e0884307861b4c23a847316d614fc2d28a050c9621e443b883110c50fa639b8cf487870ec424c849f078621bc268882501e603ec4cb87e508620f4c39b821b10c50f0e24f86dd03960b344b241cb8b023aea0e0c0791bc611d436b81471e6203e455a40cf80f207040e588b9093e3cc406741cb81f2210a0e0c825180e218a067c475156901e641283b11ba601e443d80cf0382072c43b83c30b76010c43783ab10320cc443143c390f201041f483c310c10fa643c8a3910c50f0e41283b103b20f0c0d78862878721ec37184d510aa0f0c4218c8d0a2e2b5c6f887170aaa0d0c338844118750f0e5b3887a83b311cc0ec41cb904a374c03c887b038221e437180cf08e60e3c1d886950cbe072c020866b17822d8c28b886109da37640698843126213140d18a6c8397162c1f441c1819e1b4403c887b0762072c430831317da1c2c50588770c2a07041e185bb075618ea1e1c4730762010467d81d9898a14c45a280d31261072e41282c306762a7c43786ef08e60ec417d8121168a12d44c940cf80f221ec239839306d220940e581d910f21b642cc870b0626218416180ce83b320941b4839308e601e443d81cb09aa162c37181d910c21b640378581116e13b428b86fd0df61c5c5e0863683b3209437183b105860cec50b899b153e03fc28b886f09860114037857d103d072e160894110c2033e19d8a9f10de1bbc17682710e321c6c07f85ab051a145c27684c302420e7c62d8a1f0786072c025842a80f311cc1c98369104a01e406d849703b2191436c80cf059e1f92322c473104a0ec40378581008a1f94673847b10de145c0848d3283b316f436e85d710de04241d08d2d041e084455584af0236287c236804b106d01e61c98825137601e40ec85bd154e218c39b806b10f1076641289bb098a21bc239853309da191445b81d88c8b20942c086d91166076643080d59576218a03cc47307260da41d884d10a761b74276808b073e011403c80d50fca076432288770bbe372255ac53f05c12ac62ed86bf149906d630a859b0b3206d434e4aa98b2231bc2b9867c954f131443783d310492a6637286e709d504c606f813094e71a7c539869c95170b1c63943e987d202da544c53d1ab129fe2c186ba94e7028c3e24a21944219ea538c5730cd633c42c883b30d39291e2628cd494430a3c14383568aff17bc36784731bae15fc6e9440f881e164201bc0371e391ae626589690d72128250dc84317ea25e24cbc1f7191523ae2668b0c917f16042f247118e72288201ec457099620ec0308e84806f03e40a38f31006e07dc10587110fc900de0a38f3101f200dc238849f007a27cc09a837883a733fc4e24037806e03e452081d290eb263c24f41d390ce21cc2ee886f03c6127c1b485950d8e2a7c4124037828e3cc407c81e3006e22fc4758d1510e60da443a89970b76074c43d48bf840200dc50d887b0b7a078c439895d0c2a36e445f88789437) (ReplayFast.packedGroup 6 0xc5415082a708a6151c01481a906a6326c2c687e906da1d6430f895d03ca097c3a787a5066214bc2aa83b30b66070405f80c702950d4e2b985dd062a0a9c150858d0fd200a40d4859b17062a742da83b30e06155438a852e862b2a1c01442e5876616ca12cc8330bfe208a014c5dd00520a842b98686805300a4062835f196a0a9c2a3419d86b6155a014c5dd0ae6166c1b8836d05ca00a42d983b3033a0dd47328c9b0d960d4c2d7861f0c0a257412c8d3d18221b320cec7d1062a16bc37286eb0a26155c2a7819d0fae23ba1a9c4df09b2153a18ac4e109b6153a0d8c51b199500a6732859b06da0c5401483eb0e0606740d881af0c1a146c376871b06a61b32381ce6506b212de25b83eb065e0cc430644b79b6a11041adc4d70aa903160ce81b10a8d025e2c688ee805339942cd836d062a0dc41ad861f1cca166c1b8836d062a0d6c301867105ca0dd44ae81e5012e1d943e885131b6a00a4062819d096e154a062cdb50e9619c42c687e90a5e154c1a98c9b1dfa03140e040978fbe32d42978547012e0a9c0d884411a7e029225bc17906b10d6e2d7866d06b61fc43ed82a70cf6144c5b68758862b095c2c5863113a6307c25b831485cb166c1b685730bba0e8454e85b315b20a3444d85dd153a15cc1d085b3051a2b642cd837506da0dc438182a70f4a07144ae861f0cda163c68487db0fae0b923d2c3a10b660a3456c893d114e151c3a58c9b08da07023bec4af02ee38b2381c5dd153a15cc1d085b3051a2b642cd837506da0dc4732835b0c3e180c133893d06be06c43d5435b8b5e19b42c787f10fb61f5c33d851306b636d446c459b8ae6177473285950b220984318859b035206bc36646f389de1222366ca3f0cf91a1e14783568cfb20f441f884110461cd45d5428f851e3bc22cdc5730bba16442ca854984c20d7a28ec573170616cc1468b7d0cf618343f8851d0b5d03a6319861f0bba0dc407445198e6a26921e1c4c51325080e0db8548839f073c23f8705063a022a0e7c47f0cae190c32a814516ee211c0e7838907ee0e6c52488a11052036c61241cf85ba190c32a8b7708e6162c5008703093e26ec1c9859b0b32073c1e182030b7616243ab8ad2840722841d58003040616f445643c3898a0eac41484c5114204240d382030b7a1a1a101c6d91b060a2a0e7c9bb08e622640e784c5114220a416b86d907a601020e7c5df087e11cc24f8369034e0f0c36c8455077e22b41d086dd1141022e0e788a50e06069c16e808b11522f8439d8003114211c424f839304060f0e16782d11161080e238842d0d9a1154722408b8402080c40b80b7113201146c688ad133e0f0c24d84d1093e1b740458e451ba60b3c16883fc8787174c238847506ca228441481c31a5a0e840848211156e14820e7c145108e002c0d382dd0de6189c2ec82c3039e126c24f83690b2e31bc2c881e503ce15c435f85730a320cec1e18173143a0a2417d84cb04b204a444c81c70d49146624f88ad133e16f436c82cf05a222c41c58899087e1a9434e82a304b219f417f89450fe5073e16185d90c4e118c3678471114220a46118a9f02120c9419d8337095a22b44cf85170a3230940d1873301ba038c49c811d0cc620bc6a2869f039e09642c946f391522f8439d83c38006228455c84711132127c4148369019e0f0a0a2c31f028a226444f86f301f22cfc35c476d855628c20f8c1f1117d1bce44f841f114a1c2c30a80f91572228400187a50bb22cfc2ff83690716165c3ff81e305a225e2370c66b07461ee43db86e114221a7c051843b0b1a0d0c3d646e18c3618b46568ccb09d51b1e316869c8d43000c47a4145913e0c7c0a24687942e22b220fc70b175e3bb407c84ab083e382c6e9859d026e25e416788b08a97127c2a584a08c8b034c261441f8d422ebc524849f13b600641b241458bfe107c07c83b1028a25e41008e7b08ea18ee1e3870a828b03e459f83b10daa1b4436b8cbb059a0b443858a2f10fa22c4255803909a2058c0b08a5b02fa06fc54784c3028a2564022879d0d0e160c11b86298dde207a20fc3b10e12107c1fa8baf01f217fc69c839902c607fc2b18cbb12f117fe07c849f117211d44a78978883f1c2439d870b01f2107c32e8b77095611cc4f98137167e1ffa20fc41b083e12842b181628b572adc3e2454b88e2134222dc45b065114fe28b80ff0dc1066e22c856a819f066c1a180ce8a471ea450b445585860cec37782fb1766266a212c1a314f9100e2828a9a83130e2c07d849c806f06242a0400b8016218a013c6230bb2341a005c02710f2100c212886d08aa002c01b8860896b028c4a44455908612d4013887908070cc443d806b10490fc623884c509350e6e26588e68653174c4cc41c18c0217fa0bdc32d1d5905be0ce832f06b9050623285d914660ddc1be814112060cb4152869f0d4a0a342a582eb058a1db20a0cd090de5045e49f8211065a250a06ac329065e0bb2013c42510da035401388770e76002c430873510f60cc401b89611085033e082816f0a4605ea013c86d0016218401383130e162ebc5028655019e282c2558867132e22fc3f2402790da07040a086950cba106c0058861059a009c4218a1b01f2290424f402780162184166886d01aa07040a080cf0d2a197420187030c2a21cc2ec839b120620940138b3108aa)) (q (ReplayFast.packedGroup 6 0x3e41f889090496249c35c826915762242134cb3f01f20b347128f1d1e7a107c0ff8895078d092e41e800111fa03e455d88911c4a3c7400589d5040224a45748a2a80e320f40a380710636314418889d511220a044944241918605e448042158b0e085412581e082930904005412b84ee002a016c4670a361bb41f287170cde2f6c48383c317761bcc6b082690aa6114c3d88781005a052405d874f078204aa3d2c6eb18951e46455877d94061c123b2c8230212214a394c32713f51b8629984b68d5f2f3c005469791c6155233ece6f10a519ce22384a98b1a1f32221c2cf1be900de1848307053228b401b8732855f15cc3358cf1127e06c41d186e10f721edc3d389530d3a1a7c22282ae877309c438c820d07710f2e0068828863b0c740054333879620a41898827064e0b9441e8333001624b441443cb813e1c22199c729013f1cdc04f42f38a6215a204fc841013e20a2172c73b0e120bcc34a82e510510bce39d870485cb0034420883d05e60b9437a867d06260cca179c2f3063e0c4c411833392c6209a179c649107218fc3278e4b0c2a00344208735063e0c4c4118827090a0c9c41682f308ae064c4d042f386b220a2172c63f0c9e392c41984730c9220e439a853304b62c145a2857309960b9441680cd063e0c4c00a866314521cc215ec2011c9907ee33180cc83a30af4005413d894a1a3a078c20b09662962006c9ad013e0034413832b01e204f40e8882301f22e6c1ac8835032611c455c8f1b02c5074600688270656258404f413d81e207ec41f809f0e1e19ca078c1fb107e275c04f400d85e607ec41f809f135a0c4c0e8800b067a04f41928359032606a441180f1001a2b6c3fe413d935a0744005833d03f620fc18982cd164a0c243fe813d1db222720e8c1fb107e0c4c19981d10e110cce0fd883f013e36e44da41d18e1e027c3a1825703f620fc18982cd135a18fc324864f0d521abc41c834d1416074407c89b483a311cc30a82e1172a29241e381e30796263c4ae81d1075d0bf631f864f069907ee3718eb9013d01d617e86e300ea26043eb835e813f07ec41f86e305fa027c19888c30e350bf63718da106661a5a04fc1fb107e0bf4371833110622f5451f83591b42065c04f42fd83f620fc37183311aee1f741ac8521032e230a140c32b14ba0b0c153828083f707ec41c8933107a0bf432b8e1500150bf60fd8839126620f43858f3d063a209c497800a83f726b40fd883d0e761c1431f864f069a11cc6e28455104d07ee70a800b063a002c2ec89ad08fe1c2c76c86150c8e0d3426a81fb104e1bbc1958bd10e361c6433382fd09960b94416852908861a941568eb706da0efc2548a1685fb26b438586471db20d34377832b0e36145c5a2812105fa1d7a0fdc9ad00161c2c3238ed9069a1854384876503f620b4265877d137507ee4d684730b160ec40fd8ca7147907ee1d884d5001617644d6847f0ab2158c172855f168a04ec3c886bf0aea07ec34f86a50cde110a0fdc9ad08e6162c14f877d1492153469c81fb1bd626a404844438872110c58b88d90e351e464d6800b0bb216441b48a490efb26b40578e348ecb26b423f85730b9e1d9441e866b178a3314413800b06261d7c26582e5152620b23b2c5cf0ae626b439d87050e12185431f864f0b220d341b482dd14910d161a2800a8ebf1c2c76c86150c8e0d342c88369147919ce3848bed0e851936326800a8c0b090c1118b28850f1a94143869c846319cc11886048e0716f442445238a461404572452386760b0c37489511a26148a366c1091a3a3b3a1b1ce070015081e103800a83eb07d400540178032003c00b83628d0f000441c467b92d6002a2ffc58506cd166e41a800111e907f60fe800a8b2b078c38e454f8c561a7a293c5791b5505b60b68169127514861ab82a71a7a21642c68d11121e386c2c7436f87421afc3608b0b06dd13861ac835f065e19d225bc4570e721592253c3310dc628ac56b8a3f15ca0d645eb863509ae19d2235c9f90c6a188468988a688970b0c19d8a1c87d7335436e85370e6e260c1e2c3c90ac90f0e6f882690a8d0d6e07380df105d098606f8507105d07061d08ab71a5a042410782110a410646554869e821b15cc1b883770fa5041e23883c2814301341e280a10239031e2b980c70ae617742ca83a10bba287c54e83a10bba15cc2d9828d03ca00a408386270b21041e1d085730bba16cc2c883bf1d9218cc3c8877d11d1013e01485730bba0aa4150810703ce079413085910bba0e841b6804f078a23a4086844b02f205dc77e87c8809f17742b983a10b66013c086835b03820644257435b8d9211b4253874f05da0cbc229410d874238b4258846d0e9e0434229404f86da0e843c8804f193a38b2027c75f0e9e013c08184ae820f0fac1ad837506da0a8415483a10ae617742d9895d078a187c25b804f020e2c5c510860d0fe2149c0ac4107874238b4258846b020e1d6225bc61f06da1d743af8159193a11ac71643eb8ae617742ca435b80520aa41b6844b0f8e1f3c3e482a1074215cc2ee85b312ba23a430f81590cf6149c37683350e350d4e2628982862b0cc411b42e59066131441a41598c3e18cc2d740c78bba0562014c02912c20c5415080290352166c73282e5196a031a172c5dd0ae6067425b82e4818f15cc2ee859b06ea) (ReplayFast.packedGroup 6 0x23b426b8d56807b1fb4428885f007a12e41fb8044862b174c16cc2a9071900f669e87ed10a2214c01e884b1cde175c18a86fd0e021b04373863505b205de0bb84ae862b3ad43aa84071c750b663f6885110a600f4716884a82d3211c035893310b6174c154816910be19ac5e2869f108a0c4c55e416980d61fb4499885b108e214413583e90e6e190c4278dc50736211442580450972214c21983d302d109ae39b8704843718543814167835e240c135406b8fda21440b3806b0b0a0b3c3cf885f0eb61624429406b8de2059c035821b05aa2fd43f68851108e21cc43b85830fa2211428c86d50c52217a10dc06b02ce1a5442387ed10a2217443b886c80d7211c0b387ed10a221cc411806b05b6093442e821b17aa217a126c7ed10a20c4c126406b90461fb4428887300d60b34126c845064e2aec429896707e101ae41187ed10a221cc17081ff0402225442b824d10ba01ac4e9885e849b1fb44288e3d0936217c18a875b10a6259c26241678fda2144423885b02ce24bc42285ff10ba0c4c16c82cd10e60b840f1870703fe080444a88570de2093216cc84710b6059c49788450bfe217418982cf05b237322ffc2a90fda0d5c383891685b32174423882305b2036c2ff81af0eca04622ffc85305ba297c3ad885e85b30b3c2c287ed0b1221420b3c84710b61fb4428870710461bc443b884502ce0c9c1618abb184625cc59882ed10a603fc2388a0f109621ec16c80f301f617fc36c487b87e210fc0d789030ee20efc43cc369108521de40780af10e703cc07d87e71c6921be2388a0e90db28e442247078fda21442e585d90bbe215c383884a8fdb211c00088228de316f42dd885f0d5f1d6c42942ad80fa2fca09dc3131009014e09d88b70566014c04841b38de225c20b4c327058629741768359055a05a40d94481849627820bbc17712010b162e7857312ba164454588fb0902001c16286ca8c7318e41f687ec8adf07d435744cf8ade15ac29884ce90cf0b44079865090c705dc29741038206037408c427d88a209f23e0c7c11bc22a62309c83f000223fa2c3c2d50e0911a64168001118d02fe05f876e848b161c122861281c311a4070848a90c30ae443e485983fa0aec2d246878d0e23e2086c37d0219039e1be80e71361210e45c879d093d21062398032904b03ec1028d6e90430ae419e87f111291e763ea879d05c1207e4b2857a8f3b081444a46878d0e2292068c6d301a2396c1b24157939e055c423475f83e6263a24cc41b0931002e3af800a8c0b1814005425784ae1e72045c2570115051612b814490233c3c005480f9c4a002a02dc05b00150ad615a800a900f39cc00548059db2002a13dc27b00151fee4d3800a8fe73944005405f84ae017a19ec33d001519fe33f800a8fe3267400547e584ae228a159c2b300151e6e3cd800a80a7014c005426584ca002a057c0af00151f6e3fd800a8faf201c00547bb8f76002a10dc2570435094e12b8252852f0a5c00540338066002a134c269001517ee2fd800a80d7095c03545fd8bfa002a3eacf4b001516e612b85b88fa33d2400547cd9bd6002a3e3cadd00151cf639e800a8f63237c00547ab94a6002a3d4ce6900151e9e77b800a8e0733740054693901e002a32fce9100151976751800a862f0c5c005465b9886002a32cc9e30015195e349800a8ca7382400546519506002a323cb250015190612b8a0a8bc7352c00541d784ae075a2d4cadf001515ee560800a8a9b2794005406380c6002a139c2730015091e123800a848b0914005449584ae197a13ac2750015107e323800a878f095c32e406980d2002a121c2430015093e12b824e84a3095c12843c38cb2002a1e0c65b001509e613c800a84ff09fc005432384ae0c8a18dc64100150c3e329800a85ab194400542bb8cae002a15cc30f001507ce0f9800a840b081400542098412002a12ec2b90015092e15d800a83f307e4005423d8636002a038c25d12a208f201bc6dd0af5006e454883d000223f400d8927006e092c0388bd5125101c62de882100d5006e454824b107a00dc038885b0002068447e82cd0626006c38589f1121229ac06d82e1052611d4600429385c2126c517820103fe153200dc293107a092c18982cd000223f401b87430b7a208416a83c1100a178c00d8e631e790f0612582cd107a01c442d847108ea2424600895718490b563818201101a125417042939b8a092a01bc83d00e2216c01b81a1115100de4548037124e092c00088fd0526006c712806b1d2624a2149c037124e01c442d824b06be0d64192829312521f5403542939a220a7c5728a2b066a143430a8675050327ac0054037915201c442d81a11c9e092c79e8281049622a4494831314be0b3400088fd00e2216c0d08de7006e1b3c36e890902120b541498a0702310b56140824b115224a436e890902120c4c166807110b60684100898d05c10a4e32e811901b628ba01bc307053200dc5168471182e16a436c4281915201c4603885a84ef0a74200424b9152092c448807112c6216a125c8a900e2216c4488277049624a41958a771079092e52f824a84ef22a444882dd107a000447e83f115762422134c5871645092e51c892680e322a4038883d000223f407c824b1e3a300416a8292849720f4454824b035e29a4448424b907a000447e8071167e))) (q (q (ReplayFast.packedGroup 6 0x15ac04081450e221cec3978731015a1a2436784970406256c5658e3d05ca08fc00084ed00ce0b9e1898015027d02b634486630d9e1cec12d8061092e24cc45288a10ad62b2c38285730b9e2ddc30a86a709da05f40668091113202b45f241458e761bd434a8145010612e42b5819304060b9c44f879106062562173c00b05ca1cec12d8933114a173c2b98093064a039408c811f021211744508663099216d444c82e70096238225cc4d9163e051439d84970c9e08fc4ac806706071c241818b44828b125c39d84b900ce1c2413585870ad6193c0c081bb02aa05145a2823e897312e426cc001066512e644283250e7621f4161856b10121b744508a9f0665125e39d8bee890711a444c40c786e2031a22ec47f0e7600dc219c59b11411036159820502550fae2e283ea880f298400d43f7878622d21f5c6d10daa08642c183ac87d308143e640f981f2002a1f2c2c30a561f7c3c085af025a180c62d438d83ca1d3a1b1c295065e0d7c688840d0ce90d461c4839b0add03a60748484852b1f741ac8a77032e1482134c45d046d06d66a28426835b109c08d4167835a351408f40c386c6002a05ec83f12163cb4449406b8be62aba01ec369171206d200fc2cf1949002e423803d10ae007c42f800b13a6217405e806b0b9e3ccc42d873b02ce030c38d86ef0e120c4c42240c380d6007c42f80bd0186064c423803d10ae002c4e9885d0b9e3ccc42d873b0fda214428b8569098a1aba0b3c847003e0cc442f40c3908e007c749885e817b211c00f885f001600f442b806b0ae6173c0148823035e02f42c988fb03ca030c15082a7052a151c213874b1bca047a061c8471822208a05ec847104606bc005803d10ae01ac01487ed0c6602f41e88549138902f601e88570016187c3198847003e217c3d787490dda146c6bb401f817a00f442b806b0ae6173c42380c30b220da43f68851001600a442589df0186211c005803d10ae01ac01485730b9e164c0f38591003e1fb44118765035e04742ab8405013a26da061c01f001600f442b806b108e1fb442883f910ba297c13488530626211455d8822803f007c05e8167001600f442b806b0ae6173c3f688510b26164447d81e506d2102c0618a470eaa143c42987d9019a1d3c300846d18f1059e005803d10ae01ac2b985cf108e1fb401485930b22079c061c40b06fe27043d987d91a7a144a05ec00b007a215c31380c310b5007e00f885b02ce21743f68851007a215c423806b0016136426d84d50ae61b2c16080bd08e21b7436c82690052212c2638bc312d109a625c84c507d601120b3c84700d6002c3f68314803f136c26a80c3003e1bec42e401f8e6a007a061c00b007a215c30a8631163e217205ec4d909b601ac01e88570ae61b2c26b83e50016173c3f688531c5a02f4278885d095a030c07686150c4e2c7c42d40ed8b2616440f381e51ab502f626d83e509aa002c01e885700d615cc2e788470fda02f442d862712ba0c540f385150fb23b942c840bd801600f442b8739003e274442e401f8e0a18fc51d400b908e002c42e801f057202f205cc4731041007e005885d007a215c00f862310b618543f68851108e01e442281f9049615ec1408872803f1fb442888470016217401e885700d625744a881e3108a15ec4118873038602e442f8647064a2214049801e81731fb4428803d10ae01ac2b985cf0b220da405c8a470d5d002e05c884700d61bd45fa89ed01da0b5442d800b178a2112076c6f501722fd44f6884700d61c0c38688450e762f1442d40b9817221744b9870b0fda21440768823108e21cc0e180db0172217401e885700d615cc2e7861505aa23ec0b3885a82eb1fec10f826881db203c42288470172208c0d787ed12e61f54035803d10ae15cc2e787d105860c9c16882ed06ba0bac3fa81011aa6083c00e842b0e8e289c3b980ed023d02e668980b9104502f603c884481730d44280803d10ae211c6b4858f0f0e0e3437b87c10eee188c3f6806b0ae6173c0d78967182202f414781751176026c0fc811f01b602e42bd812d141221121c6c8470fda2144035803d10ae257437d81e30dd221142bd82b910e6191c550882286a31c0442387ed10a218541a88873104606bc37e835f0dd20a7c140884486a31bf4374880f10890996205875480170c4c6e28a5f0015093621f81af11c2337c0ce832f012d05a62c687e88017216c3f68851007a215c03585730b9e217c3a1800b19e21314265867c807b00f412682bb10ba1fb4428861502d2211c0fe8873059e16044a888450572090c323830b03c20c946ba8187041a0d4413282f0849b05a401e88470fda2144126884510e6120c140424d849a211c0b4803d05860c9c17681fd04cb1fb442880fb10e61d9413282cf0b021b7436c424d908e05a401e87ed10a2217c126875b10a607f443984710b4a1684167838d0712125c4c9884487a728ac371871915ae135c31b438d83fa1812126c169108e1fb4428858110e505a601e87ed10a2211c329884500f221744b9854d0cbe0aec43387f50daa1fca01ec82302d2211c01e820115e6217412682e10daa0b342168845125e216a0b4c847007a01ac3f6885101b621cc41181c303ee06bc57988bf023e046442e884b12ea175c025804d10b6045c215403d908e05a442e806b0fda0c5442d803d15ca) (ReplayFast.packedGroup 6 0x1d3c3da40898a6608da03dc737046d017e2ec81c3015e15cc6c288fb000d016e4428236805f01ec0178887064e1052017c02f11fe01ec02d8833067e017c408800a805f016c3d4802f046e019c39a801b06260b3403d805b05522a1c0058eed0146022445a40a386262eba02fc02f00be08da03dc0a300f6016c017823700ce1ce439b801b11fe0c5440888310015028e017823700ce1cdc051407b80b600bc11b8191040e01ec06840d78622002a068c06f0b7a0b3436c84b303fa194c15c81f501a2062c17b407b805e08dc02d819100ce081c10d806f0b7a0b3436c84b30fae2b8c189820901ae36541858723075a075c321807a840f064402d8887054a006c10388ff125e1f5a104c06f01e212cc2de83a90eae17a440188b508ee007a103c2a50036221c02d81910dd21bec5288615040d07d617e820903ea200c14b860f0fb622d217ec4b30bd61f1c1fb419190660c5c02d802f046e064400d893300be195a0c8c8c700b615f401782370b7a177c17e88c70bbe016c2be831700de10e40c881fd0d2602dc3d388ff0c2a135430c88310eaa1c020c8c02f046e064439b8066862f231c01782370b7a016c2be82a5003610fc2ef82fd8bce0aa40fe879b007a02da152c05b005e08dc32b89e90435028e47f8079110d016e02d802f046e028c10dc05f1065028e051801b005e086c11b40a391f2016c05185d903230b6447f40a39066016c47c862705521764017823700ce1cdc0d78b61087e111421d816f00fb240c29e807d0f5e1fdc1e8819080b720cc47c802f046e016c47f80a304371cd403340a391fe006c051821b005e08dc1898a5e843723fc00d80a30626176416682a5064a0c1c123821b00161974775421b8626086c1928647059a06bc0178903065e1f442c680db087a1fa408f8c2510061a5c00e843f084d0a9601785d9043606bc1ae82a5101e036c403888f023e0464005853d0b1a042449c87af0fd21a5c21f869b084e0f4401185968437086c51940a391fe028c30a813b863a1c2a051c5d9005e08dc0338737035e221c5198abb064e0b0c4818c2306ba0bac29e858d00fa1ebc3dc87e90f321a5c34c843b087e0f441d18591152215dc109405b91f2028c00d805b0cc2221a02dc05b1486006a051c067005e08dc39c833f00160bf4033802f013f08dc53d8738805f028c017809f1c01028e01786f50e1e019c39f86950e820f54224409f805e1bd438780670e7e1a542c586e30dfa0cc425383d2805f0cc401788ff010e00d601b892d003500be47f8087006e006c01a809f110e0c5c005813b066207e4407800d0f521eac0d088f9116a0d742ec84d501461a6434d87190f4a1b0c35f82eb05da164c2c88101038a00bc3df87ca8277027c443813b11fd0c5e04f82fd80b6221a044ce0f1bd1021e1988450806b027c44388ff147e11b44de80350fca00dc0d785550a2e147c79e88f505fa0fbc70e800a806b019c47f809f110e1c3c18980350e86014e16a870a806b28fc23689bd013e221c4078807001606845cc88ff01b60a7c0fc8317062623e401b801b100a176445a8f3d0c2a1a743358a6b11ea16ec29884771d3611ec27680fd01a600d426183e90112021c0294497883e1c2a236c8ff013e221c23682a90f5111b61898bed0035117612389c6813f0cac04f845192ce003204fc8ff08a2027c033445191fe019c50c832b0dde2e1c1ac81ab17a225ec3cb89768893019c38786f50e7e1a5451c888687ab006c0338739046e003400d805b0016019c39c8c07046d0ee639c8236875f0e6c265838908ae17b47428a37002e23143698a4a872f131c23884a509760ea42e4851701fe155408e843516050e3629b8236805b13bc01643738a0e18d437c436b8dae1e72181c49b19761e7217bc2430615058e0b1800a85e7171414d83ae85cf12a422442e58006242a135c03711a5096e36786d30dde0ee211fc5bf0f7506f62b2844d176a22d20a2c6131155031e29881bc815b14d44c240318d96164c018846d071900de01b82370e76031c4ad8333028a14c423b84ed1756002c1f9825b05e6131426480ad00ce10c4072823e84b7002c384817d05ce06ec0568067016210c407284c9047f0ef444c414586661cec3848bab001600dc11b8c07028908ce119823511ed05160d381451141061e10b81e0828b04243948c2e824315cc2e789c90b22079c1cb40c78e76125c565834c815b229421888f8810315d430f8592806f2c7c01b84970e76193c0568b770a662c1425b85650ad202c444f8899086a020450940ad8c9e192401b8497015a08fc39d842309b2019a056c4970dc208fa040c8850102202201bc4970d2a00dc2998b1f0c9e08fc5014081864a1cec4ad825b092e1b3c393870508ba185416a89bf111a229416185d70742020426a84ed02420bb417582f7077e042c107823506e60dac47b4081818e392201bc73b0102256c2288561092e1bd434a81450cc600dc39587310ece1b3c05684ed047e1e420a2c73b0102256c12d8457008a114424b8145114a2ddc44c8573019a0f5445041458e76096c0408457008a114424b823f07aa02042288497047e1cec4ad85610ece09ac5a284730d561cc4056c1870e122eac1734081892e1cec0a287110e5e1cc43678689015a020404882e502fa2b2c276823e85cb1cec2b540818e76)) (q (ReplayFast.packedGroup 6 0x1a720b2c451059e0004103887305a21ff46ff82cd02ca09340068431112509360008207059e0b443fe82cd10e637fc44688b9071622042ee836918260b5a0b2c001040e0b3c16887fd10e622e41c586d7085e125c26884a3035e0b346ff888d110217742288369003a1b4416088910a2a240c1ea843f19be01341df8517049a0e7c3b884c302ca044224bc001040e0b3c16887fd0dae10bc16688731bfe223445c845106d20b042628889153e0cc403d83b91126009c4484451859e0004103887305a21ff46ff88b9071634e41668451092e12642c78a691125163e24b807905af000410382cf05a21ff416688731bfe223445c838b110234e424c8369003a0b5c48185db0fc615cc2bb800703d2387c3c5879304250b5e1668001040e0b3c16887fd10e637fc44688b9071622042ee8d39131e0da444882d70ac7092c16782cd04fe178c30a8a7507d512660c981a1047a058a24bc45105a20b3c000820710e622e43fe8dff071634e41b482cd05ae12643fc84968933224c1938a7706b2064c0b144979102223431885dd1a0d114616b8708881f03dc1c588b887e708ec25b4381817a224c19388aa86f30a0c1e483aa86bb052418343138ba6177c46985d9123a20ec0a2430d826a0c22131cba70701091e2628498819710144e0408786261c0c2e08708801b032c0438331001a086c22880f9063e1c2409f81dd8dae071e23a8262827f127c24d8d390ac6058a036ca250b1a163c5c78e990aae1dc42d6840e801b0cc404380cb00da00d40068961006d00364b0831d001a125c402834c801b086c00d8e39063a0fcc26a84730e1200546548559098a13b4006813f034205943d28bad19ae2cc42a38881111216bc0e3830d19362a7a036c3310196086c1898035067a02e440282470bce1c2428a870b002a107c00687fd06f20d340d0824317020d7414f812b00da020c0ee45e781960cc401a82d51e7900d64b08034848f0b341898d95060e191c12388b7069916f62de880e810f021c06545c581f22ae2043c0870b8917461678dcc8b9329a444645c5843617141988a770019170e26585c28b8b132c18f80f90b871ae465d8dcc8b830b5428a430381f208f418145bd8c8e21ca24ec4c7072e24ac24e45259a72058a065c3310436032c1ac8193107e259c0d080f90b820fc424f8d3902c613c606b80bc8657036c439811f0232070c29240cb923a086c2de80ca81b327144ae863307a1032e278883f0b82032c449832b178e2e5c1ac89670a2e249c0c984cb1245032e07c82cd01ae0b840f18c61138a04d41b480cb01b1170607c86d708e211d46308331017a16fe06b82e089e30cc41ac84f101f220fc0d784cb13762ae424d84a108ea0e0c1c5836118c202f410b8c9e8b7b3a4c278c1a1107d0f3609a815c805f000401743c9871a105426c41778d821b9437383a106da05dc7164353871a10541a94017877209a420b8017050506361e483cd147906160c681848827131c278405d8c66140c02e836d082502ae055845e82b3151c3ac815918dd0d3e2ec8cc486031bbc180834f0e3516a64528371156115fe450810911320eac69382f1074208342bcc23b064113a654f86c31499103623884c5082a0e341fb893087330c2c274856b015616a420688b6807734e40b0803b123e0e622b7c51701fe1b7a2b0c6150c5607f42d04277811209da2a6c311023d1526798824301e204e4185449988e2126448944f188e221bc25d80b3031a26ec27845458cc6145c26c4543826a1ffa29dc663096502d602b845900c602d2056c4ed015a0774044453981ea03bc3ff427789b209dc25c41ed873e0ea40f688a08a6f0e8444189fe8a6b145c1c68c0b114114ce2b480b10a6306dc0484181837215aa004c3250692060443e80090586132428fca9f1141147646d8b56856b0c6c15a45198cc608ec2b980cc8647111404841bb88ae1d8c2f985650306022446d8ac30705051e0a3832282b7051c0dd40fd828e03f2036c14700d9050e0a38142827f051c09f400b82b6002a0afc15f001505860b0800a82bb0574005423d847a002a0dbc1b7001506e60dc800a80c7018c005406980d2002a07bc0f7001503d607a800a86330c64005431f863e002a077c0ef001504e609c800a82ab055400541338266002a09bc137001504d609a800a8a2b1c3c3a145138e1e1512287c70f0e810106387804089e31c3c2a140478e1e011a26dc70f0d2108de399823689b31cac11b44b98e5e08da25bc72d046d12ce3988236895314e411b44a78b8208da1a3c347046d0d261a48236894b14ec11b446d8b8608da233c71f046d11263928236888b1a2411b443d8d0208da11dc23b046d10e6390823688631cd411b44178b7a08da20ac6dd046d0fde263898687df174428e42398d8a1f4a038c07104710fa62b988fa82eb07cc0ba416d82d605b2027c2a7009d022e23f808a87ab177c55142318af208c21e9c4670de50e8e36b8ab4862f1b5c2bf4311804a26da15fc6d10d09005623a801484a71b8c38c41df83be094a035c2bf00d503c616987f0808701bc07840138086004a17ec5ef10d10bde12585fa857b0afc20b42a5912a253214bc5ed1ced02e616680b8843710c4017420991ca00ba103c02f113d080e0eb88aa83eb17c415e41d7806e006a0c8c2030015034659682368147) (q (ReplayFast.packedGroup 6 0x20a40538099115203e41f8810509961d8c4dd849b094232ec0db81b908ea253c1c583830122085415241059142042444c83ab0a32041425983251a4e0bc41d0820d0641041628b84a9011212c446d83a105fd0266053812d115618c402d882901f225442dc83f10cf20b3445084e905c20c941868e7a80b7081c414812d014e016c04c88ab00f6029c41480e5025a1f0c01b826111320414450810908ca2cec08c8517121a064c2fa8705030a15aa082c415071a13241e484b9053a371416485688133039431888dc80b7029c0968829040e09840cd807b077222ac00d86310bb217e42dc829909ea06041b4837d090e016c450810916762aac04c89010cd236f202dc5d911320e34264805b0ace0f640c981ed0232047c2b9893f020a06d202dc38d082a10d422c869d0cc6016c11b42998bf218c45bc8c9114ae2b3c37c837d03ca1b9c47b419b88fa029c0968829040e098444c88ab0c620c3c450819b1152115c3bf8767036e06e4191851c833718c434a8951167621f433c8517059a0a641a38349012206e40cd430f871a13241ad830f12a221f21adc1b90fd5098613088ab00f60ef4072847c84c30dc42ee863118063c1c6fc8c910b22079c13043358bb2006a187c38d082a0f2420e84b885ff105c2c1823b103637f45bb412d825a0b16455813f80f6060a096c13f025a029c41482f911520ee405882c501522262162c3b10756228428c810905fe0b0c54f82c516710bfe1d881f910fa218419e85fd0ffe191c192857e85f3188c0fc895110fa218419e85fd0ffe017c32382c702020be209fc1f9025a0c0c07c823d098a0b8419a813f1052228416086d10ab609d613a8a9e858b0c9410684b316a60c82096c207025a0ee4162801a825b081c096850b014e0bfc454835b1132115c240831b061e20a45bb80e501122a142b284c911410d6e28583711052039424842ff840e0b1609680a70b5222f2096c0a7025a0ee400d840d0cc221f20c0c5d90c4614241ad8590825b029c16288a9135e060410381f9047a20a41b884211806185430e862f0cda09e413f8785045e018c099887d0dd20b0c61182ff1dc630840964133859a04ca0c0c8990be6115c24086bb06360c3c2228b7701120604298856a88430dc460184510a0e2bfa162c207014e16a43118701081a2b8416241578a72055c169887c858b081c44c8829081a21f4162842116750b1645082c5071a13241e4846d0a65108623282c312be230461181b30ae61b34486440d85a614e440740a98996115c0548564878f132c4dd838309410ad628689e683a327342868758830b11341e34183863a1c22054c76308ae060c0ad80890152074421e834d07060c3c21040b1871a103423884c511aa0ad41a681850ad202c40ad42b5887a0f220e8c2b503a20d3227bc333107d126607a87fc88fb0c7c384445186e217746fc85970b2231bc01585770e921e2c0f44133847a074c0998090885f0ee43b1441d853a0d2404843cf895215aa1c8c1bb09ed0b4e169854886bb0ea42dd84cd05160a0c10c860709b5029e05388a4853312cc18384b90532105a0e9c2cd03a50cd607c83031086132c292413f81f20c0c1b584cb027d0b6e2e9866b0a9d0ace19284b1199e145c29d422d88d6142c37e83630fba1b9c37281a5032e11f43ac41ef88623712053c1ef1072068405382b3045a247419f8362845b07bc41c81a1045a246c2188dc50b910ace0f78839034229840534275864a12e2116c839001a029c0f7898b15ca143427c8a77066a19d20f7c22d04ea029c0f782e101ae0c7c44687f9123907be3438839045a09d405381ff03de0acc44a82db06ba2474006870b0e120a4c2188d1b12350d7641c868704ea029c57987f9111a127c00a8135083a0582159c1ff03de1fba053c1f9014e08f413a82e1045b027c41c40a7845a22340538831147108b6343883903420d640edc325057102e605c86fb0c2a0a044b44133869204ca0e9c34706b9029e34381d31072029c53c888c814f0e4441c891d001a0c744028873059e074c42081751c921c240d081f301b621dc121864706160d241a3844908ce034c0c58119056602440ed81090256241405383cf04590e4648e831d1072027c3e841d3923a0c7413a81d30e1509d607c868683a724741e0841f1c920c7441c8687013e2924170875f04ea04dc0b041339e6204cc18440d991a60c9441f861302ca0cbc19682b903a6036448e81f10be221cc24940d9835e0d7c00082a70f6a1ecc06c81e503ce10ac48a811c83a7078c630820108ea03cc0e9891c85730ae42de405d886e017216bcc35003505961938892813f11440008207059e0b443fe887311720e2c36b842f1bfe0b340b282d70b1e1a5404f83910bba28e446943919472247204fc2d702ca0b3c000820710e60b443fe8dff0722000410382cf05a21ff436b842f08a20b344398dff11720e2c0b282d70b1e34e41b484991826003404f4499893229a22c7c56d098a0e441c0849792a2188c51c439180f2247216bc4510002081c16782d10ffa21cc45c839107160da436b842f1bfe007436886f5001a01ec21884d11c720b5c18e870b083e006c1a684a509da034c261839f049a372446642d79a36006a126c31d0e16185420f801b0b22165c637834d0aee07a426a878b0f9e1d2421d82871552) (ReplayFast.packedGroup 6 0x337c28b870b0c2a2d0c0958b44816307e405780b0830b11c420b831f0e1618545a184a5168a12ec09c889910fa04ae21f80d309860e7c61186a5050e16aa01fc0a70bb200540118829007e068c27f8a6501ca30945ce87c31db635ac06088990232228423183e30a2e07b407f8415098500fe2ec831d081a21f41618c23007e2cec0848a9f1672145c5758325066e05dc2d8812a82ef105c11b81438cc604ae55e8a72807f1764206887d18460c740958573127e050c01f80db17762ef41f1870b0c2a116a01fc8990bb20c740fc869502b600740348055007e0da41c3824c82870dc44df83d307aa185c312804d0eb104ae45081f90286226426688eb0a720b840ad86d500d22acc347821f0432129c12a812a828717641b8843f07a60f541df804d074e1dc43db8953050d032e1bb8c9080c7107c0654023802a008c0318001040e050c0d780a88287008c00a80630002081c04f833f012904ce21f8cdf0a8a1a72031c83f00460054053814300c604cc0d4835f12c20a142828cb5172622ea099c1f90301018e10380c50c2a187431781f90036092c3c18c1502ee08f4413827f00c604ca0bbc4fd03522a1c2ab8d130969050e00a80a7028611fc0fc8176830311fc38e817b80f2209a0bbc62303aa1c7421441438c4603164fc8206814b16bc06283588047005405388ab1052050c0bb801b135e07e401185cb0b9e105c11d8815014a2b1c43e80b1859a207a052c1f901f2025411e880f02b60fac03485e2804707e44d7801b08fe05ec28281a3158e33dc2018acf10fa0cf42fe857b0ffe036c0578281023e18540c080a5004602c20c0c85508820edc1f7417b83f203e404a823d02b601a443c856282ef22ac053882905f2050e00a8207028625fc10389af047a07e427e870102ae18540b6c27f00d2056e2e88d8105c1050e27e8aad014d03a60d48a8705420a9c0748c91006a0ddc4c8855702f20b9a09fc17b055904b620b83f2822703bc24c40cb894e117205acbe108f902c660f8557159e032c37f40a5983e295c2cb85930a0215d44dc83d080af15c42b984170db1013e19a80a680631b0c37484c0804f243459d40158062005401b801b004e04fc61a8332804f01ec23e4015806202d40538057004e04b400a81a1080e0ee4058890b0212013c26585f308ae044c030897d07bd013e4858109080e0ee404f88d3075614640278355064a12dc2598b53082d013e1dc829f009e029200ac12d00ae00c405a8027013e029c07c83f10286006c1dc801511a6132c1e385f308ae128421e81bb0d650056053803100ae02d404f8027025a03e41f8814300360ee448585190702035c1708c61044a089c6fe8014828703e431385d90702035c2e882e103c607fc2cb889519fd04b601880b5004e027c02b8095034202a61ac81db02c9009e01880b5014e015c0548105004d044e22b83b9047614742548564820b06841b1402780ae00c4053809f01f2041426583c70226128423a894f06d20e2c4588027042a006c0c8842e820b015c01880a7015203e41f8809f08fe0eac08283b9025a173c2bc821f014904b631886fb0dce0fe469e8265182504160538105003502a60a183b1025a22f400d83b90151050e09681a114ee2c6c1af832d064e076c4408831003622ec1dc80b1009a2cd2096c09f0129044e07c849a816b20fc0538057006202d408986310e020ad437d8363052a13e437281a5032e2a92089c47f020a006c1dc80f90226115c3b183c7036e10f428e41138c6220b42ee87f9149e165441341058bb20b6205ac031107e029c02b81f9016a20c400d8a3904960ee44138a0d0572076c166880f03a60d241ac88730122064c121839901e102d623f871d092e209a052c269082e08ec2c1881b1bfa023a04cc87703b60ac204ac23d01f21f42038c20f11ed015e01882070002029c02b84f7014a11a4038838d0992000427b809500360ee448c40958c6200042ec892d1062026453040718062029c10380570b36000427b80a50c6208b42fc87dd12aa35a40f584e107da1edc120816d0f42336c33a88f1074a0254341826703ca01c2052c5dd06e2304a04ccb61065a0b7a039c23b14fd015e05380570061016e034816280af081c02d83b90036000427b883100ad016e103800109ee015c285883115aa1c0400d84690c2a120202bc00109ee07e402b801b1472092c4138f31026606e4031844f04fe11a430a842080af000427b8623092e10844138469026606e412e80b4806320a409680a700b60264018807b077222ac039801a8063026402d812d00ae00dc38282570062132c052838d06a60f1452340a589961c14384847f105222846e281a705862a7c59c8325041a029425986070379029641488a10212132c28b84a9095a044c0a1846313661d144b48e7b0c16182416781e08063029c02b80370036176402d87050c2a1c2404c8829025a226412388a1034e04241618a9f064a00c428b84b30972198c2ea841680630b0c08484ad09621b0436280310b220ce41da83b300b20aac0cf80a480af026402d8829025a029c4558073115202c408284cb08ae1d8c2b284a902b6015c1c882bc80e718c42ec88bd004e293415a83690d861b9c3728a551532291c2d781e50f2e22843e484e902ee2ce403982128133060403d83b90132006a0c0c47d00b6))))) (q (q (q (ReplayFast.packedGroup 6 0x8c1d88829002a006c2188005040e1c240d3802b11420b7455c402b814e173c61182c30ae6068c0848f2d184a2ce4081811d051e038c10784270e8e016404d809d0f5e00ac279850306fe0482015c1a3014e053c2a884e305ea048413386331ab5001600e80a7000e008c1d88829002a039427f85cf03462e9c4d5837706fa047c3e180e109162eec364802b0e9616bc0f2820f000900ae3ae87df00a214bc04e8550805300ec455401d8046001c00a8a970056005401180070352029c00d801d006a00a42c1823b00721854319861f150e0a7c15082a70d6e258421a8555033a05e43ac40398052105c2ee81a9150e0a84153805d12c2369c192883f065e08dc28b85530aaa13cc453815901020dd401c403591a60cfc416401d803600ac00a80a70046001c218803513ba007201ac01b0862008c003812d064a00d200ec02908d211fc00e403b8c62369a015c0150046001c54b83b1002a029c01180070352006c01d80570c6618c430f883f0c26017c11d802b1216028c4c584f305420a9c68489490aa9015e1d881a900ae081c04b823b0056028c282883f1216262c1538961065e042461287b5023a038c5dc40a3882e06a44b08553064a034204bc1a91b4e017e1d8805e80af11fc23581448077006c2f983b1086200ec103805713ba007202bc4310be6105c11d812d09b201ac0c7809100561474179818d0a8100760d485730b9e25741af835903ce097c15082a700ae140c2c8870506fe0da4327863f0f5e007429e80db02e2052a02bc1a906b225740f281e704be053c0a881710176028a01dc431035213fc1ac835f0aae0c9414f8435025a1af42e7861501d100e60f283bb08560472011c007014e008c02b80b5063e00fc31385d9012e081c07c870b04ae03041b4859703c60b840ad82d1059a103c01c803b09ba058a060c8b9038e127a058c57312ba16440f183691be5025e0118057063e02d44148007002a029c04b84170bb2189c3b680b103c607940f3807d06e204541e98c9118de037c27d88f680fb189c2ec876d113207b4060842b00f903062668dbd0cc6244433b853905c102ce21386b0816317643138b2714de164c07388990ae215dc26681ed05160a0c106866305de36f421540978bb2189c41485730b2626fc0f281e70eda24fc3b4807d80fa34743ae854700a2313203ec88f0359015e0538023000e005418f803f0036013c02b847f0552189c0b78a5d1cca0d3c51986a50876025c058882d035e01f2058c0f90162078c170840f1a5502c65938bbf027d025e2b983e9022e2a242c84057807e006c1548627063e081c000816f16c210fc2348a5d069e209c33182cd00ae105c266881502260b840f1821d0b26171c2b8877880af36144cc81e312ae2eea01fc43108f9008e0038015014e008c01f883f00ae184a02fc0d906b1015e07c81af013e0d640b280d705c227dc09a8c60807f344c6f08d69114d00ae0bf813c8047001c00a80a7115600ac07c863112a221f433c82cd0ba20b840f18e7b12ba11d420b8022805722ac31880c4804704d436c830906160d1c308824e800f008c003801b05aa10c4382401d949222e45bd849e800f008c18e8007002a00740d48023014e17644818963007e11fc40281f9012e0d3423987090e161854519802b104e027c17080571272036c195854d0b2100ae05385d9002a28cc23981f910ee076c15c833d0bfa15ec166802b07d22e042338449128e339402f83f7058e2384176810b1069025e0fc8097104e027c170817510e5025e1ff833d0bfa03c41fe403f840e000427f81f913222194413857b01b62a14060848b0d92035404b402b802a01140c28415094a19145a2401d800e0074000809f012a081a00ec023063e001c00a80a7003a15cc2e6802b08fe1c2c6df82588057173408b831f040e07e40318827064e0b0c54682ed041e03ac27784fb0e1618544ae80b107d207a411c878b03661d2200ec023063e005434a80a7005611fc40285d9012a096416882cf06d20d8400e824c8057008c18f8007002a029c10381f9007e018c41380b3105a1c2c161832705da03fc54682070bb218541e0834d0256166c232810b036605046b3859700563b1a095c41708ee12941d484c28167176455e80b186e20f4c64884fb08a1018e16981130af500fe0fc8417063e0fd420f807f094e018c122882702262a34170820d05a20eb440984cd045601a41ca40078046001c019cbe10b0e006a003c0b3014e005441480b1034624e401f82070bb2008c0a1887d058600cc45081c116723094081820f01c6001c6ad89c880670c740fc841508e204ac44c84c70312056c06d80f302321ffc07f8033094a0fda0a1c31d03f20cf42fe857b0ffe036c08c870b0202185402f40b3814e005441480b10ae6008c01f82070bb20c7c38586151686164426a83691492036c0b3893f111e1f1419440b1802a20a401f82070046029c05981771142105c2ec8c2501b607e418e80b105c221f436a82c118463cb459c8337041a050c3bc4177814e005441480b31142008c01f8207063e20143858b4308e60614266831f0e121764206887d0586308c7968b39064a0cdc0bb851708720ba20c2c4d1195102ce00a8829007e081c05380230bb206140d18471082e07e418e80b110fa04ac44c84c7031202cc0ad412b88e2) (ReplayFast.packedGroup 6 0x28ac02787fc8137008c12584c5000a0f2c3718023060602e40484097804607e4002807f015e024e19e85fd0ffd015e44c88a10742033408480568123301c03fc05d10f901f643987fe80ef0c6c11f40598d9605cc17d871b024e04a43b5405789621c54693404f8c2a0a0201cc0251afa0012012c0050436008c00d88ab063a014a011c023004900b669d80048053224c19d81070179009600280a7004a1a540278029001a00b431388ab09ee00e402c8057040e0ec402e806d01b603ec07980f900d61f0c3ff88a103862b44026804b00e100e601280050d2a013c01c80a680e3151c229874b0f2e084c70f406d90fa3cf416681a705c20a4c23a8e7a80bb268c08388a080b300940028695009e029c3138a7080af001405380250d2a013c014800d005a189c45584f7076209bc02b84851bf2078c0f281e7063e036c17082cd13b221f2016c005001a22ac01286950a2a1c2401280050d2a013c014843f014e189c34e8667050e1db400688ab17fe069c02e8d5f024a2df40a64029800a003445588990052009434a804f014e189c27b802d040e132c03588a11346016443e81a7099a207479e85c304ae1e3c07d82a5042e092464f874509b61b3c1d6406b948e33b44f8402d814e00940028695009e00a427b800d113222ac313802d099a07b403588a11676042440c85290e2a2bac1a0869f05562e12035c4cd014e00940028695009e003431384c911d616ec03582bf034e01b40f182e101b6339c6b3847906ca0da402a83dc80db00940028695009e029c31385970b2629541b4857100d900e63378dbc80530014001800d004a1a5402780a71156226445083cb055e104c1d4820700d600a401c81a703c607940f3807c80b3001405380250d2a013c313866b0ae6257434f80590d3901b626684c9075223ac36d83dd08f201541b2402d804a00140538695009e189c335857312ba0fa449f869f0d3a16440f282ab080a111c3b480b30f920d0c77e4029814e00943138695009e0014016876d005229545df875318c601dc3de40598b22079c15587ca804b008c0124057814e001423f821b137e2262012c02500a300140068202804b006c02b803b000a00344558051040e015c03881a3014e000c4508471004a16ec1cb889900ba0164036887d059a202c4b2863a80b301b40d34025800a068c0538d630006081c2e7807f004a0162040c471098e12740c481e302b5009600281a3014e358c00188a1040e036c07980fb0232047c3ff81010092070c09080250e96020444c87bf009a187c37582310f7902061b483b10be6131c1f08d5b086a24da03fc0a70ae600140d386ef05860cec50b844b0d963d3c080823508de1dbc09084eb06f61d42039c99310f901c6002800d105101b64cd82c308962d8c28d828916c9014602b805100bf03940d184ff0ec1015e0118005001a22ac0288005014e033c00188a1063e015c10380f90b8a11c4060889906d234e42ee816102c605f40c981bf012601642dd8e9d10fa0cec4cd8b6304e23a84146806c80b3029c55e80b080af0014053800311420c7c02b85bb0b0601640f181e503ce017c17086d5059a18a443e405f800a000c45085bb014e033c06d853917762ef44758585113218a46fc861f00bd016602b8005014e000c450805900e222642ee8a6306e200a40738d5d09de04c2038c31f03da01ac43e82cd1e7a1c24170821d0d52171a035c33b1336285c12d856e80b3036c29c88eb1c66226202bc005014e033c18f85730b9e00a402b806b03c607940f382e1059a21f419d8ea100b101ae05380050b9e00a42b9895d0102039c30a806b1e7a21f2035c6ef06760b2c1388ea100e1015e05380050b9e00a42b980cf063e036c29c8bbb03860b3c02b81e700b221f402f86eb0ce21c6419283070c3e08bc6d7405f8cda23dc3c2812f0191016637782c306760b2c50b82330601015e00280a70102039c33688f70f0a032454586ef025d01461e5800480772d9c002403594560012014c4fb0c66032a011c00513a6029a00ec6d9082a134200ac41700fe129c1d6400781de03d41fe4005802a029c0038023003a001444c8029006a01444148a65040e068c20b843f0c4e177421284f30a0615543b6869d050e04cc28b8663011608dc192879506d20dd406080db01e603ec08c852d0ffd00d644c843f014e189c2ee857312ba079402e85910eda1a7435282870cca097c41481a3033a1efc3ac80dd0246052a014c015003a00140538023000e00d4014801b0476160c20b8431025a13640c788db00e637f422f808303de0d2a01ac01b003a029c00a8007004600ec455843113ba007405380070046001444c8015007622ac00d843110522994103803509a2108c3be4035803610c438485dd0ae616441b484711529001600e8023000e00540538035000901464f788aa806b00d42ec8627076220a40d18051040e015c4508939126a040c61280ed01c620ba02bc4c7115d014641480350073039427f81a3174e35ac08c88a10a2e03fc3d186de806b0ec441485730bb2189c0d1895d03ca164449c876d006a03b418880dd023d00d60868b9c80570b3c1b04005814e00740118007002a20a40028029003608ec20b8431025a01ac26c8325031e02441a3829b10fa171c161851e800b007400a80a70046001c014801d000e)) (q (ReplayFast.packedGroup 6 0x12098c975000904be5718004825b1a2c002412b8afa0012094c801000902de05b800480df01bc00241278d5a0012092c5e10009048e0a9800482432034002411f83be001208bc00d1295045617b800480cb0194002410d8f8e0012085c73d0009041e3d880048203262400240f1891e0012076c65f000903ae3ba800481d32d7400240e78cb20012071cdd3000903863c4800481bf272c00240dd9b76001206cca8100090356216800481a32ebc00240cf92b60012065ca450009032631e8004818b190c00240bf8b46001205ec20b000902ee0fb8004817317b400240b38c960012058c3c3000902be32a80048157166400240a7871e0012052c59d0009028e1c98004813b1684002409b8b4a001204bc5a70009024e2c08004810f19ec00240818c9a001203bc5ef000901c6324800480a70804002404f870a001201cc389000900b62f88004805700b41e58039000a01bc2be8a450402014c2d182d1005500e61e58070805b013c455809f007200b4029c00500de080402985e10b120eaa016c8ab066229dc03b88ab066203e401683f109e101de04688aa80730014455865703fa00e449385e10342234c481832b0ca6224c5d6807080e7001443380f90faa19446ff882a809f00d4027807100e6001441d805313e20eaa039c0050a0a080455f80b680e300140fe841700de15f4522879b0cb61f1c1a684731906007c1b0406b867e068c2828a7d1131013e002803901f2013c41d83f10756014e002841700de15f410080b70b460a0c1c7823b094e1252027c00501f2080405b802d0c2a035c01dc95115e621f201cc0f9047a00b201ac871000900b6002806f0afa2914100815b013e0b82012c23d000a03e422188670ca237fc4584023800a03e4328865310ce110c6ff887e801b162c002c023000a003401a8b670059008e0118025040d008e0538005005a0f2c067803b00460c740fc80530b9e00e434a806b0a2a2dfa01cc0a70b9e15cc01181f9000a00b400188a1063a22a44d7804f05aa25741f4859104f208bc204807111320db401c86eb1b5d00e605385cf0ae600b401a81a3000a358c0018025004613ac336878d007207a40e481c50d9616d438982ea80e3008c0fc80a7005a00d40d185f314460202029c005005a000c450841300a61a5428a870880a700b401188a9135e0b542c1827f00a61064055405380460b5401680050d6e198c029404f800a00b437a8023009e17dc029cb63010e21f2027c02d006a068c0028d63004618e462c8c2c807722ac01a803b005900d60168023000a00d418f870900a6145201ac035000a01c4053862f0c3a013c371802d00e60cc47508da1014901ce03880a70c4618540128207004626bc07c823d03f205b2027c04f006b00d4038404f80e20014016850f014e188c027801a80e3001400688aa809f18540128207004601dc12587bb01f208f41b580c1073a203c69c827a807327d405f8118804b11fc01c8025000a00b434a803908fe086c01188ab0a2a060a01cc0050dc611fc01680a704da00e2016c02d009e081a030c4610ad5015610280f505c1013e0028055004600b410d83cb014e018410185f90dc626bc0fc823d00e21be430a8279045e01cc027887c80e7266c02c84e318bd01c601680550046001410d83cb014e018410185f90dc613d402c840d10f9013e11e828104f214e40a48191009d018600280a71a76001402a80230796029c2ec823d005a086c455840d10fa0cec1388b631e5a2e5c030820d0cc622842e3889906e22af46484061800a029c2ec8055067609c44cd8f2d18462e5c5e887a509ae14ac28887e11a161e5c66c40599346308c50b899b16c604041f24055805a081c00283cb01ca086c01180a700b2080c45585d903061f0c030855f0ab201c443e8703101e18545a1847b090a359c03580fd11320da426681ed00aa0f6a038c02d040e039400280a70f8617643778bd109ce268c19d827113362e1c29587e10fbe1e5c66c875280c300b410380e5000a029c10d87c300c222642428a671aa2185445084631e7a01ca030c005005a008c10d8207014e060c2ec806110fa1c0c40786151686359c1b4806b099a02bc0f683dd07ae01542ae847b0ffd01ae0118005014e15cc335893f14e5018637789a30676285c4cd88a1170e14fa02cc005005a3204103405190d604d43f3404984d62342016c0050092029c69d8049014e176400283cb005a132c011800d11560c74412870b054a18545a18a3d06d216440358573114202bc4d1887c805b012400280a7005a34ec006402d805a13dc0118005014e22ac03f80970e0615cc1238056809b1f0c4ca804d00e100b6024802d014d013e0b1815d00d2150a024c051000a008c00d83cb009e115c26585f300b2012460383028093008c00288a1134621f402480af03f2024a024c8a1000a268c43e81090996008c03083df0092306c40740598be6115c1d88023049611fc3468059000a029c2e785730dc635dc19882530cc619c435b86150df216441f484d70816270202cc005014e1a342e7857308e2128c2658023049611fc0fc81890606016443e85fd0ffe0a0430a8f0d0b210166371833b05860162027c00507960144011801b0496026c027809710ee027c0488094809f00141e580a7004615cc02b809f03f20254048833d0bfa) (ReplayFast.packedGroup 6 0x3ac166801305c1015e34a81af008e00a410480370406081c2cf867880a31354029805910fa0b3409c82e106160c2406d811f064a02fc60e896c808f021c11e8014806f00a401b8145040e0f2c34a805f063e052a01bc0291afa081a01ac09f012a035c01a80bb017a06e4028402980ae011c0c6803700a602441e5809f00520cc453b809581f216fa048c1410d2a06bc02980570796011c23f809115ca28ac69e86150c6a025c07184d5180e1d52048c3cb00ae027c023818d026a025404880f3101d015e02380371156063434a83cb035e00040298a2b0c2a03ac04e80f30ae20fc402b40d580a603e403f82cd0b7d011e1e5808d008e01d6455813101aa03cc36a814b019e022c076404782421bd42878075008d04865b3808380a603e4291887d0cf237ba023c0010d2a06bc0408115021607e41258107014e061435a845f0106011a087c00107fe09da086c0010bae0e847968109056503f60848d2d1a4e12c4050821102f21dea01ac2cd01f200d42e881dd10ea0b8207bc2e101b62d02077c90b006e2422068c56b0d56037a065c0010cd61c5c5c38be7068205a2062c19f18650306000862b0dc60b6c5c38bc1163a0a8c155817909ae163474340b7800219ac0d8843f19f61a8c1f3862d0c360aac3d6875916fa05ac66f40b18dc618ac59540ad812607cc04e407b97ee1b1a037c03901f20302033c70b01a202bc725402788ca009a030c0010ba62e1c5e08c0d17ba0a445f3405d8c2a025a02ac0530285010e000862b0ba6010a027c4cb01f2048a025cd8d0001010e3718a150cd60b6c622869d06820d0c155867280570b8407080ef01ea064a00ac0070daa024c02a8366801f07e401680b1009d000e0b08039027e127c05e88948003000c000803700de05d402980b7024202bc0628015082e01ec0258dc504a200ac02e83610086003c04484b912b20b24030405d990605b2015c05300de0b3c0c34015800200ac001820703ae043c00a81a7016e0494095806f0c521b3c22a40158006000401581d7040e043c095806f0666005443e8629134616ec2194015816e0494029812b02ea00ac03782cd0c8203c4170804301fa005202dc0af0e09005e59d851704e90056037813d025e04ac18c80d10e121c2c1a68641027225041fd83090176092444b80ad0d9e2052000c00100560512009c1130a71001e16880ef0fa100060158003002e081c095806f00a602fc1b489fd0056081c05b812b00de014c05f841b0026006c002841700b612542538015102a0a0c106800700020eac1c6874d046d0006095806f00a602fc009801b000a010c1b082d112a20b8406b86790002209a02dc04b032202dc095806f00a602fc20d8417047a04341a68c8300ba0fec07a805a80bb08f405b805300de0b3c10b805c80cb203c413403581de0f3200bc0350056019a009c06f0476160c1dc80cb08ae019400980168197105c037823b07720de2001c0f70006105c093805302420da4015806f01aa006c10384ff01961224231801f02b23a6c1688361008622644b18880824f03dc0018417005601bc06a801b00a604ac05f8369016e03140578175063e081c0658127000224bc41382cd1d360b842318c84824f01bc5bb88991052320c0158207008607b43ff8217024d03de09580530056081c037814501c302fc04e83690c2a13f45768b2a809f013c04b404b882e11b407b4003809600ac103806f0256035402980b7017e006c001810f114216ec09681ad1131019e10488aa8097012c01586a105ca13f458e8615016d012e2dd80b700ce012c2dd806f0b06038431484771d36224a025c01b025a0c4c469843f00a6012a033c0b70c2a16ec015806f0dc62cac0338513016603244a888b5110e11dc74d40b780a602da096c06f06b904a671b827e811f1c2c06880af011d049605780c5069903ee062870481ef0864094405d83c2062c139815e807b028c07b854a805700f402e802a819710fc2ef804a80bb105c037812b0196014c05b8121018a038c2398c8301f5013621880ce809704ac037819c807b014c015803d02ea04b40928333025a0eac01b806f0256006c06581530366228402e806d0212206406d80f900fa0d0408d81c3009601320d9c09f186a03e418f82e082a70eac464889906622062096c1530292132c09780c517690496199806f0b12291c0ec809f01c60314068808b0e0900f6029812b005601bc092812d0242027400d81b3105a000c2ef843f007a20d20d9c02b025a006c0ba85150e1211f40d18a61029d00f62dd803c827705dc09d41af80ee006a09bc89513760fec2688137094a13b20d6c43f0bbe00f20cec0b7007a02fa07dc01f06c103ce07d807c8137038c1a680b1013501f6079807c833713541a640058ac200120c9c8cb0009030e0618004801b0034131418f852e00120c6c3af000906266ff8004807b00f4002418595f200120c1c27d000905fe1a88004803f007c002417d90b200120bbc2bb000905d6349800482e707d40024171868a0012021c043000905b64e1800482cf072c0024163874600120b0c1f100090576445800482b32124002415389ca00120a8c3170009053e0e78004829b12ac002414b97da00120a4c39b0009050e2f280048027004c002414185fa001209fc817000904f62088004826b19fc00241338926))) (q (q (ReplayFast.packedGroup 6 0x1c0298161005a21cc099400f800e04ec001833f035202a2001c00501f2000c007883f063e008c033818900de174409b400f8006003600380530301000e003809f004a03e468d801b0006152c00280a701f2014c0d7814100660d340558473003a26ea005c039005a025a004c10b12420452003c0090d2a20a4002800d000e002c10380e511e622ac4cf805b001e043c07d8b76801f000400488290016081c007800701ca23cc455800d000a267c38481a70a4e105421987c3004d002e0078007001a00244148005001622ac31586fb0e021b04374850d10fa0b3400980010ba6011444c83530a6e2282009c4cb0201003e0068005058a20a4007820712fe001a008c1f900720524265817f02e203cc64b809a801f000409d88ab0012174c003800d10520014007804511320d4c45083a1110600041d081091a5a349c05084af0962084426f817903a21dea007c00f007205240b88b76801700144cf814f0e11001e000800d00121a54414800500a60044455800714a221f433c82cd006e0b84103801301ea024c12481910016120c07485351a4a088c2198c9f03c21054200801f046e11dc182801901b2057a005c09300a60b3417080db005a05cc07580bf092a0da46f38c9f091a0c9410681cc800f000400280111156014c414823d000e0094103815700521f440ad81630906011436880690a6a349421984c301a604440db800a8023267c23e400d800200242e98829000a00341038011034603945d3893909fe29f45dd81190522218c6b540118002003410388290012174c002801100a60054455831f002e120c02284d3038210cc20a82bf05c2339c23b808e802f0014004800d040e0044029801511560c7c016802901b6004c00b8093082a02fc51a84328053014c170815b0daa04f200bc00d040e014c06d80130126007c05f846312d9005631584fd14a235b443e867901b637ba008c00d03f208f400a801102ee039c0be802d045204a2008c001000a20a4004800d040e08f4003801503f21a542b688ab09fa055c07b80e102c60b04368802d002e011426984bf086500364148009000a003400889ef1156000402a889900a6174c0a781c10e162284057841508e2053400f807d02b500460fc813b115600a40358ac702c221f419e87fe801b0024414802500a6003423e88ab0c5600ea006c0f900a6002434a856d0116015401e815a801300044548829000a003402082070056080c02580e50a16002424180450bae2a1421988dd082a0e3406284910022122c31a862108c61b142d784c301fe046c08c83b5032a16cc2db828d0a8d0026414820701ca00140a08053031e0d3404480090c2a2372004c45701720ee44f080df11b6002425c404b800222a4002802b077201041038829035e05040238483008a14d402580b3069a015c1e48d250865015e00283b9088a1aac0c884ce809700040298005013a037c07585710da61b5425c801309b20c9417086630cf2033416182ed044210ca023c0050772115c02386bd03061aec064834d088a022406381910ecd011e1dc804a805722a400288290082081c015897f115601c407281af00a6025c1b489aa805706bc05a8053115603843c186d50cf200aa020c001115220a4002804107720634022889906a6011c450404b856e236c0c883ce808f00041d085d7021a03f2020c829008222a403a81af11521414563814100a621f43808cf70c2a145c075809702a2028c0718043916e13b2020c00d1152001402188ab035e0102021c8a917c2033a020c82901f20504029815d0066185401dc03b006f0b3404a403381f200140758097014604dc071400d801a22a4414810b06d200cc10380e513561244285820280670004454824b021607e40d7800d0102001408380a3015a027402288990ffe15c401988ab00520ee41a986b503f62282014cac70bfa21f2006c8a9035e011a002c3cb0052001402182d70002003401488a90cd6010c2e98041040e0f2c00280e500f600dc0a2805300961f0c0d380570906349406280cb0d7e24fc4264057800219ac2e9807b076200b406e893f00ae213415584bc80af000433585d30b6a2e1c03082e31da900361e58041040e003400240418002010c01488a91b4622ac2e983cb00aa226405b814f00fe012c385806d024a03cc239816703b2010202ac05302c2015407986d5029e0b82021c0050796010c0d0802900363b5c000808d005e04ec5e28cd71126203c079817f0656234a021c029000a0f2c021820712fe014609d814480870004454866b00862d8c4304043800204ec4558a15064a012c43e880f0c8e03ca011c31f01f20b8438581dd014a127a002c001000a00a41e5801b00a6008c017809f055203e404a82e106620c7c50a8b911125008e00080530052006c00283cb0046081c01b814508fa0c7c28a870b0096049443e8139059a3654170832501b6235c5c34037800202c40608d250085008e02980f9004622ac18f82e10312056a011c083009e0352002c0010046082411e80150052006c33580c3028a094c2e986e30e2e05e4025834110fa29cc4078615000a004c11482808047000401480c3047a008c00d807306762852014c02904121a5401b8203040e320434a81af008e05040298029041200dc10186e3040e0f2c1b9805700a20d342cf80b310fa) (ReplayFast.packedGroup 4 0x4003800b001e005404f8003000a004c022835300020684530804901de175c1d081091a5a349c08e81190142083c108832f0206008441b40158006002c0038105001f000409d8003002200544698005008a0d4c48580070132003a00ac001000e002c0018005002229dc19281a1008a0d4c15c801500f200042eb8d11111220c41d0836f022d005653488808017001c04f800301f200d401183f10016242c007c89302ca3cb2005c001000e027c0128003006a013c07c83f100a60b8400581ab0332003c00a801b055218ac52883570df60dbc4444015828201dc00086950bae001c69e80050fba005419388890c1a021200ac0070fba00141dc8d3d06ae00c414f86fb030618d40cd8758801f1fe4440400b80a6001c0018005004a29841af8359003606bc14f8325077205040c1834d08e6022427684b9096605540684003801e002c41f8007000600540028017950e0aa4026883c8017001c0018015001e06a4282800b105a2b14689835f0aae258437282a1054e10dc46787588017000c029892500150056007813b107e000c0038ac712c2076c413400f8006001c002800f152e006c02680070006003c54b801b067e050400a81a911a62a1c150832b000e014c04f82e1028e00142a580a301c611cc4dd84d1082a129400f8042802b)) (q (ReplayFast.packedGroup 3 0x2c001820700a600242858af115de1c040d7836900b90026029800b0012001c001802f001e20f40d7800d00f2209c16680d705c203c40498112801f00042e982a90c5629841ab816b12dd003601680468017000c0058007005e081c47989cf01b60192005c1f9000e00bc031817a8013001c001802f040e1e0c27e88271682036c235880e80070004003800b000613dc23f800500120c5441e818d008a20b41a98835001a00046888d3d06c61f740cb81a50a421d641b7850d0df900360058003001a13da004c0010006002c0088025105a175c0008011105a00140228353106a0e8400384f7106220f41dc80088017) (q (ReplayFast.packedGroup 1 0x40058003040e001c017800909ee00140a2803f107a174c154892f104e0b340b78001000e0aa418f805305c2036c5dd8abd1331002e00180510013) (ReplayFast.packedGroup 0 0x6001c0178005001213dc0a2800b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459268 : (runProg 6 (evenMask 217) (s2459268,get4 s2459268 0) p2459268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h26 h27 h30 h33 h44 h58 h59 h60 h64 h84 h90 h92 h110 h122 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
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
  have good : Claims4 f s2459268 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3896 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 (R u84 Z905 84) 90),(R u101 (R Z1904 u69 69) 101),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z320 71),Z4053,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),Z2122,Z2834⟩,⟨⟨(R u27 Z496 27),Z4139,(R u27 Z496 27),(R u27 Z496 27)⟩,(R Z1473 u157 157),Z2343,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z739 71),(R Z1735 u33 33),(R u121 Z2523 121),Z3443⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3938,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 (R u84 Z1004 84) 92),(R Z1957 u110 110),Z2762⟩,⟨⟨(R u7 Z343 7),(R Z4071 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,(R (R Z2169 u110 110) u122 122),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z599,Z4158,Z599,Z599⟩,Z1546,Z2389,Z3245⟩,⟨Z770,Z1773,(R Z2589 u122 122),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3959 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1051,Z2029,Z2783⟩,⟨⟨(R u1 Z398 1),Z4102,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,Z2221,(R u57 Z2924 57)⟩,⟨(R Z647 u69 69),(R u27 Z1571 27),Z2430,(R (R Z3313 u96 96) u124 124)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z1840 u44 44) u164 164),Z2642,Z3666⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4001,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1089,Z2060,Z2804⟩,⟨⟨Z447,Z4120,Z447,Z447⟩,(R (R u90 Z1339 90) u122 122),(R u37 Z2290 37),(R (R Z3050 u91 91) u124 124)⟩,⟨(R Z703 u110 110),(R u101 (R u65 Z1692 65) 101),Z2479,Z3359⟩,⟨Z859,Z1870,Z2674,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3910 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z909,(R u37 Z1908 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z328 71),Z4057,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1145 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2841⟩,⟨⟨(R u27 Z503 27),Z4143,(R u27 Z503 27),(R u27 Z503 27)⟩,(R Z1496 u125 125),Z2347,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z746 71),Z1752,Z2537,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3945 u76 76) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 (R u84 Z1014 84) 92),(R u37 (R u7 Z1973 7) 37),Z2767⟩,⟨⟨(R u71 Z362 71),(R Z4075 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1197,Z2188,Z2887⟩,⟨⟨Z609,Z4164,Z609,Z609⟩,Z1556,Z2401,Z3257⟩,⟨Z774,Z1799,Z2594,Z3609⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,Z1060,Z2034,Z2790⟩,⟨⟨(R Z410 u137 137),Z4106,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1253 57),Z2254,(R u57 Z2928 57)⟩,⟨Z653,Z1595,Z2439,Z3318⟩,⟨(R u1 Z819 1),Z1845,Z2646,Z3690⟩⟩,⟨⟨⟨Z290,Z4006,Z290,Z290⟩,(R (R Z1101 u30 30) u150 150),(R u57 Z2074 57),Z2810⟩,⟨⟨Z458,Z4124,Z458,Z458⟩,(R u27 Z1358 27),(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨(R u7 Z710 7),Z1712,(R Z2484 u110 110),Z3384⟩,⟨(R (R Z885 u20 20) u26 26),(R u37 Z1880 37),(R u84 Z2680 84),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z935 27),(R u37 Z1914 37),(R u101 Z2745 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4061,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1163 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2856⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4148,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u90 Z1532 90),Z2353,Z3225⟩,⟨Z754,Z1756,(R (R Z2562 u58 58) u178 178),Z3496⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3950 u76 76),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1027,(R u101 (R u71 Z1999 71) 101),Z2771⟩,⟨⟨(R u71 Z369 71),Z4084,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1205 u20 20),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2900⟩,⟨(R Z625 u5 5),(R u27 Z1560 27),Z2409,(R Z3261 u125 125)⟩,⟨Z778,Z1818,Z2613,Z3633⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3971,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R Z1073 u69 69),Z2051,Z2794⟩,⟨⟨(R u65 Z422 65),Z4110,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 (R u90 Z1271 90) 121),(R (R Z2274 u76 76) u124 124),(R u121 Z2938 121)⟩,⟨(R (R Z678 u30 30) u142 142),(R (R Z1604 u91 91) u96 96),(R (R Z2457 u44 44) u176 176),Z3323⟩,⟨(R u65 Z840 65),Z1853,Z2650,Z3701⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4010,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1111,(R u121 Z2093 121),Z2817⟩,⟨⟨Z473,Z4130,Z473,Z473⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2332,(R u57 Z3123 57)⟩,⟨(R u7 Z719 7),Z1726,Z2488,Z3390⟩,⟨(R u84 Z894 84),(R u101 Z1890 101),(R u84 Z2689 84),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3928,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z950 84),(R u101 Z1935 101),Z2755⟩,⟨⟨(R u7 Z339 7),(R Z4067 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),(R (R Z2164 u110 110) u122 122),Z2869⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4153,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1536,Z2383,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z764,Z1761,Z2573,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3954 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1046 u5 5),Z2023,Z2777⟩,⟨⟨(R u1 Z389 1),Z4092,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1220 84),Z2217,Z2909⟩,⟨Z635,(R u27 Z1565 27),Z2418,Z3298⟩,⟨Z799,Z1830,(R (R Z2620 u59 59) u179 179),Z3651⟩⟩,⟨⟨⟨Z261,Z3975,Z261,Z261⟩,Z1077,Z2055,Z2798⟩,⟨⟨Z436,Z4116,Z436,Z436⟩,(R u92 (R u90 Z1317 90) 92),(R u37 Z2281 37),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z689,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2467,Z3328⟩,⟨(R u65 Z851 65),Z1866,(R u60 Z2658 60),Z3745⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4015,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1124,(R u121 Z2106 121),Z2829⟩,⟨⟨(R u90 Z485 90),Z4134,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R Z1469 u30 30) u157 157),Z2339,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z725 7),Z1730,(R u57 Z2499 57),Z3417⟩,⟨(R u90 (R u84 Z901 84) 90),(R u101 Z1896 101),(R u37 Z2706 37),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3898,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z906 84),Z1905,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z321 71),Z4054,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2124,Z2836⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,Z1476,Z2344,Z3199⟩,⟨(R u71 Z740 71),Z1749,(R u121 Z2525 121),Z3445⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3939 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 (R u84 Z1005 84) 92),Z1958,Z2764⟩,⟨⟨(R u7 Z344 7),(R Z4072 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1186,Z2170,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z600,Z4160,Z600,Z600⟩,(R Z1550 u96 96),Z2392,Z3246⟩,⟨Z771,(R (R Z1787 u3 3) u33 33),(R Z2591 u122 122),Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3961,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1054,Z2030,Z2784⟩,⟨⟨(R u1 Z401 1),Z4103,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2222,(R u57 Z2925 57)⟩,⟨(R Z649 u69 69),(R u27 Z1572 27),Z2432,(R (R Z3315 u96 96) u124 124)⟩,⟨Z811,(R (R Z1842 u44 44) u164 164),Z2643,Z3668⟩⟩,⟨⟨⟨Z287,(R Z4002 u96 96),Z287,Z287⟩,(R (R Z1097 u30 30) u150 150),Z2064,Z2806⟩,⟨⟨Z451,Z4121,Z451,Z451⟩,(R u27 Z1352 27),(R u37 Z2291 37),(R u57 Z3106 57)⟩,⟨(R Z704 u110 110),(R u101 (R u65 Z1698 65) 101),Z2480,Z3372⟩,⟨Z864,(R u37 Z1873 37),Z2676,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u90 Z910 90),(R u37 Z1910 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z330 71),Z4058,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2843⟩,⟨⟨(R u27 Z509 27),Z4145,(R u27 Z509 27),(R u27 Z509 27)⟩,(R Z1498 u125 125),Z2348,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z748 71),Z1753,Z2541,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3947 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 (R u84 Z1016 84) 92),(R u37 (R u7 Z1974 7) 37),Z2768⟩,⟨⟨(R u71 Z364 71),(R Z4077 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1198,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2888⟩,⟨⟨(R Z620 u5 5),Z4167,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1557,Z2404,(R Z3258 u125 125)⟩,⟨Z775,Z1813,Z2601,Z3610⟩⟩,⟨⟨⟨Z156,Z3968,Z156,Z156⟩,Z1062,Z2035,Z2791⟩,⟨⟨(R u65 Z415 65),Z4107,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1254 57),Z2260,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z673 u30 30) u142 142),(R (R Z1600 u91 91) u96 96),Z2444,Z3319⟩,⟨(R u1 Z823 1),Z1846,Z2647,Z3691⟩⟩,⟨⟨⟨Z293,Z4007,Z293,Z293⟩,(R (R Z1102 u30 30) u150 150),(R u57 Z2076 57),Z2811⟩,⟨⟨(R Z461 u26 26),Z4125,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2320 101),(R u57 Z3116 57)⟩,⟨(R u7 Z713 7),Z1723,(R Z2485 u110 110),Z3385⟩,⟨(R (R Z890 u20 20) u26 26),(R u37 Z1885 37),(R u84 Z2683 84),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z940 u3 3) u20 20),(R Z1931 u166 166),(R Z2748 u125 125)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,(R u71 Z1165 71),Z2145,Z2858⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4149,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,(R u90 Z1533 90),Z2354,Z3226⟩,⟨Z758,Z1758,(R (R Z2563 u58 58) u178 178),Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3951 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,(R u101 (R u71 Z2000 71) 101),Z2772⟩,⟨⟨(R u71 Z370 71),Z4086,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1209 84),Z2201,Z2906⟩,⟨Z628,Z1562,Z2411,(R Z3263 u125 125)⟩,⟨Z780,Z1819,(R (R Z2615 u59 59) u179 179),Z3635⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3972,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1074 u69 69),Z2052,Z2795⟩,⟨⟨(R u65 Z424 65),Z4112,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1279 121),(R (R Z2275 u76 76) u124 124),(R u121 Z2942 121)⟩,⟨Z679,Z1614,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3324⟩,⟨(R u65 Z843 65),Z1855,(R u60 Z2652 60),Z3703⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4011,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1112,(R u121 Z2096 121),Z2819⟩,⟨⟨(R u90 Z476 90),Z4131,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1447,Z2333,(R u57 Z3124 57)⟩,⟨(R u7 Z720 7),Z1727,(R u57 Z2490 57),Z3412⟩,⟨(R u90 Z895 90),(R u101 Z1891 101),(R u84 Z2692 84),Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3930,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z969 u91 91),(R u101 Z1937 101),Z2757⟩,⟨⟨(R u7 Z340 7),(R Z4068 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),(R (R Z2166 u110 110) u122 122),Z2875⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4154,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u90 Z1543 90),Z2385,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z765,Z1762,Z2579,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3955 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1047 u5 5),Z2025,Z2778⟩,⟨⟨(R u1 Z392 1),Z4094,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1221 84),Z2218,Z2910⟩,⟨Z641,(R u27 Z1566 27),Z2420,Z3304⟩,⟨(R (R Z805 u76 76) u96 96),Z1831,Z2623,Z3661⟩⟩,⟨⟨⟨Z264,Z3976,Z264,Z264⟩,Z1080,Z2056,Z2799⟩,⟨⟨Z440,Z4117,Z440,Z440⟩,(R u92 (R u90 Z1325 90) 92),(R u37 Z2284 37),(R u121 Z3036 121)⟩,⟨Z699,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2468,Z3351⟩,⟨(R u65 Z853 65),Z1867,Z2659,Z3746⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4016,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1126,(R u121 Z2109 121),Z2830⟩,⟨⟨(R u90 Z486 90),Z4135,(R u90 Z486 90),(R u90 Z486 90)⟩,(R (R Z1470 u30 30) u157 157),Z2340,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z728 u143 143),Z1731,(R u57 Z2503 57),Z3424⟩,⟨(R u84 Z902 84),(R u101 Z1898 101),(R u37 Z2708 37),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3902,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u90 Z907 90),(R u37 Z1906 37),(R Z2722 u181 181)⟩,⟨⟨(R u71 Z322 71),Z4055,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),Z2126,Z2837⟩,⟨⟨(R u27 Z499 27),Z4141,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1487,Z2345,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z742 71),Z1750,(R u121 Z2529 121),Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3941 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 (R u84 Z1007 84) 92),(R u37 (R u7 Z1962 7) 37),Z2765⟩,⟨⟨(R Z360 u136 136),(R Z4073 u96 96),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1191,Z2181,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z602,Z4161,Z602,Z602⟩,Z1553,Z2394,Z3247⟩,⟨Z772,(R (R Z1788 u3 3) u33 33),(R Z2592 u122 122),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1056,Z2031,Z2786⟩,⟨⟨(R u1 Z402 1),Z4104,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 (R u27 Z1250 27) 57),Z2250,(R u57 Z2926 57)⟩,⟨(R Z651 u69 69),Z1577,Z2435,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u1 Z814 1),(R (R Z1843 u44 44) u164 164),Z2644,Z3670⟩⟩,⟨⟨⟨Z288,Z4004,Z288,Z288⟩,(R (R Z1098 u30 30) u150 150),(R u57 Z2067 57),Z2807⟩,⟨⟨Z453,Z4122,Z453,Z453⟩,(R u27 Z1353 27),(R u37 Z2294 37),(R u57 Z3110 57)⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),(R Z2482 u110 110),Z3373⟩,⟨Z871,(R u37 Z1875 37),(R u84 Z2677 84),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,(R u37 Z1911 37),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z331 71),Z4059,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2850⟩,⟨⟨(R u27 Z512 27),Z4146,(R u27 Z512 27),(R u27 Z512 27)⟩,(R Z1499 u125 125),Z2349,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u71 Z749 71),Z1754,Z2547,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3948 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1019 84),(R u101 (R u71 Z1988 71) 101),Z2769⟩,⟨⟨(R u71 Z365 71),(R Z4078 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1202,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2893⟩,⟨(R Z621 u5 5),(R u27 Z1558 27),Z2406,(R Z3259 u125 125)⟩,⟨Z776,Z1814,Z2606,Z3613⟩⟩,⟨⟨⟨Z159,Z3969,Z159,Z159⟩,Z1067,Z2048,Z2792⟩,⟨⟨(R u65 Z418 65),Z4108,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 (R u90 Z1268 90) 121),(R (R Z2272 u76 76) u124 124),(R u121 Z2936 121)⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1601 u91 91) u96 96),Z2450,Z3321⟩,⟨(R u1 Z827 1),Z1849,Z2648,Z3696⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4008,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1106,(R u57 Z2080 57),Z2813⟩,⟨⟨(R Z465 u26 26),Z4128,(R Z465 u26 26),(R Z465 u26 26)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R Z2325 u110 110) u125 125),(R u57 Z3117 57)⟩,⟨(R u7 Z714 7),Z1724,Z2486,Z3386⟩,⟨(R u84 Z891 84),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2685,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3924,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z944 84),(R u101 Z1932 101),Z2753⟩,⟨⟨(R u7 Z336 7),Z4064,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1167 71),Z2152,Z2859⟩,⟨⟨Z547,Z4151,Z547,Z547⟩,Z1534,Z2355,Z3231⟩,⟨Z759,Z1759,(R (R Z2565 u58 58) u178 178),Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3952 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1032,Z2011,Z2773⟩,⟨⟨Z386,Z4088,Z386,Z386⟩,Z1212,Z2202,Z2907⟩,⟨Z631,Z1563,Z2412,Z3292⟩,⟨Z782,Z1822,(R (R Z2616 u59 59) u179 179),Z3644⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3973,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1075 u69 69),Z2053,Z2796⟩,⟨⟨(R u65 Z430 65),Z4114,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1280 121),Z2276,(R u121 Z2943 121)⟩,⟨Z681,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3325⟩,⟨(R u65 Z847 65),Z1858,Z2653,Z3742⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4012,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1121,(R u121 Z2100 121),Z2821⟩,⟨⟨(R u90 Z483 90),Z4132,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1461,Z2335,Z3158⟩,⟨(R u7 Z722 7),Z1728,(R u57 Z2493 57),Z3413⟩,⟨Z897,(R u101 Z1892 101),Z2700,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3932,Z35,Z35⟩,(R u92 (R u84 Z998 84) 92),(R u101 Z1938 101),Z2758⟩,⟨⟨(R u7 Z341 7),(R Z4069 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),(R Z2167 u122 122),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4156,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u90 Z1544 90),Z2386,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z768,Z1763,Z2586,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3956 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1049 u5 5),Z2026,Z2780⟩,⟨⟨(R u1 Z395 1),Z4096,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1224,Z2219,Z2911⟩,⟨Z644,Z1568,Z2421,(R Z3311 u124 124)⟩,⟨(R (R Z807 u76 76) u96 96),Z1837,Z2636,Z3663⟩⟩,⟨⟨⟨Z267,Z3978,Z267,Z267⟩,Z1083,Z2057,Z2802⟩,⟨⟨Z441,Z4118,Z441,Z441⟩,(R u92 (R u90 Z1326 90) 92),(R u37 Z2285 37),(R u121 Z3037 121)⟩,⟨(R Z701 u110 110),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2469,Z3352⟩,⟨(R u65 Z854 65),Z1868,(R u60 Z2661 60),Z3750⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4050 u96 96),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1127,Z2112,Z2832⟩,⟨⟨(R Z488 u76 76),Z4136,(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R Z1471 u30 30) u157 157),Z2341,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z733 71),Z1732,(R u121 Z2516 121),Z3425⟩,⟨(R u84 Z903 84),(R u101 Z1899 101),(R u37 Z2710 37),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3908,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u90 Z908 90),(R u37 Z1907 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z327 71),Z4056,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),Z2135,Z2839⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,(R Z1495 u125 125),Z2346,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z745 71),Z1751,(R u121 Z2532 121),Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3944 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u92 (R u84 Z1011 84) 92),(R u37 (R u7 Z1971 7) 37),Z2766⟩,⟨⟨(R u71 Z361 71),(R Z4074 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1196,Z2183,Z2886⟩,⟨⟨Z605,Z4163,Z605,Z605⟩,(R u27 Z1554 27),Z2395,Z3255⟩,⟨Z773,(R (R Z1791 u3 3) u33 33),(R Z2593 u122 122),Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3965 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,Z2033,Z2788⟩,⟨⟨(R u1 Z405 1),Z4105,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2251,(R u57 Z2927 57)⟩,⟨Z652,Z1594,Z2437,Z3317⟩,⟨(R u1 Z817 1),(R (R Z1844 u44 44) u164 164),Z2645,Z3689⟩⟩,⟨⟨⟨Z289,Z4005,Z289,Z289⟩,(R (R Z1100 u30 30) u150 150),(R u57 Z2070 57),Z2808⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,(R u27 Z1355 27),(R Z2299 u173 173),(R u57 Z3111 57)⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1704 65) 101),(R Z2483 u110 110),Z3382⟩,⟨Z883,(R u37 Z1879 37),Z2679,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z932 27),(R u37 Z1913 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z332 71),Z4060,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),(R (R Z2142 u58 58) u170 170),Z2855⟩,⟨⟨(R Z515 u3 3),Z4147,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u90 Z1531 90),Z2351,Z3211⟩,⟨(R u71 Z751 71),Z1755,Z2560,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3949 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u101 (R u71 Z1997 71) 101),Z2770⟩,⟨⟨(R u71 Z368 71),Z4083,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1203 u20 20),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2896⟩,⟨(R Z623 u5 5),(R u27 Z1559 27),Z2408,(R Z3260 u125 125)⟩,⟨Z777,Z1817,Z2610,Z3632⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3970,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R Z1072 u69 69),Z2049,Z2793⟩,⟨⟨(R u65 Z421 65),Z4109,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 (R u90 Z1270 90) 121),(R (R Z2273 u76 76) u124 124),(R u121 Z2937 121)⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1602 u91 91) u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩,⟨(R Z833 u145 145),Z1852,(R u60 Z2649 60),Z3699⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4009,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1109,(R Z2086 u33 33),Z2815⟩,⟨⟨(R u90 Z472 90),Z4129,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2330,(R u57 Z3118 57)⟩,⟨(R u7 Z716 7),Z1725,(R Z2487 u110 110),Z3388⟩,⟨(R u90 (R u84 Z892 84) 90),(R u101 Z1889 101),(R u84 Z2686 84),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z947 84),(R u101 Z1934 101),Z2754⟩,⟨⟨(R u7 Z338 7),(R Z4066 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1169 71),Z2158,Z2863⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4152,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1535,Z2382,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z761,Z1760,(R (R Z2567 u58 58) u178 178),Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3953 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1044 u5 5),Z2022,Z2776⟩,⟨⟨Z387,Z4090,Z387,Z387⟩,(R u84 Z1215 84),Z2203,Z2908⟩,⟨Z632,(R u27 Z1564 27),Z2414,Z3293⟩,⟨Z788,Z1825,(R (R Z2618 u59 59) u179 179),Z3645⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3974,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1076,Z2054,Z2797⟩,⟨⟨(R u65 Z431 65),Z4115,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 (R u90 Z1315 90) 92),(R u37 Z2278 37),(R u121 Z2944 121)⟩,⟨Z683,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u65 Z849 65),Z1865,(R u60 Z2655 60),Z3743⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4013,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1123,(R u121 Z2102 121),Z2824⟩,⟨⟨Z484,Z4133,Z484,Z484⟩,(R (R Z1468 u30 30) u157 157),Z2336,Z3166⟩,⟨(R u7 Z723 7),Z1729,(R u57 Z2497 57),Z3415⟩,⟨(R u90 Z899 90),(R u101 Z1895 101),(R u37 Z2703 37),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3936,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 (R u84 Z1001 84) 92),(R u101 Z1941 101),Z2760⟩,⟨⟨(R u7 Z342 7),(R Z4070 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R (R Z2168 u110 110) u122 122),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4157,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u90 Z1545 90),Z2388,Z3244⟩,⟨Z769,Z1765,(R Z2588 u122 122),Z3522⟩⟩,⟨⟨⟨Z87,(R Z3958 u76 76),Z87,Z87⟩,Z1050,Z2028,Z2781⟩,⟨⟨(R u1 Z396 1),Z4100,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1227 84),Z2220,(R u57 Z2923 57)⟩,⟨(R Z646 u69 69),Z1569,Z2427,(R (R Z3312 u96 96) u124 124)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R Z1839 u44 44) u164 164),Z2641,Z3665⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3979,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1088,Z2059,Z2803⟩,⟨⟨Z444,Z4119,Z444,Z444⟩,(R u92 (R u90 Z1328 90) 92),(R u37 Z2287 37),(R u121 Z3039 121)⟩,⟨(R Z702 u110 110),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2478,Z3353⟩,⟨(R u65 Z856 65),Z1869,(R u60 Z2664 60),Z3752⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4052,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1128,Z2117,Z2833⟩,⟨⟨Z493,Z4138,Z493,Z493⟩,(R (R Z1472 u30 30) u157 157),Z2342,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z736 71),(R Z1734 u33 33),(R u121 Z2519 121),Z3427⟩,⟨(R u90 (R u84 Z904 84) 90),(R u101 Z1901 101),(R u37 Z2712 37),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459268 ok2459268)
