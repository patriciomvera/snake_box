import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2487063 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15637815461) (lf 136904298930329) (lf 141304358969569)) (node (node (lf 3288473613) (lf 14362992726) (lf 3288473613) (lf 3288473613)) (lf 16174686381) (lf 123710025212121) (lf 3522869)) (node (lf 2214797333) (lf 69823216705591) (lf 7181459499) (lf 3359079)) (node (lf 53330676293661) (lf 1679437) (lf 811059) (lf 85772107743256))) (node (node (node (lf 4630683653) (lf 12482773050) (lf 4630683653) (lf 4630683653)) (lf 102815948431523) (lf 53332555817045) (lf 3326211)) (node (node (lf 1812111379) (lf 15033172052) (lf 1812111379) (lf 1812111379)) (lf 12617949332) (lf 6913024035) (lf 3408193)) (node (lf 1269787) (lf 1144019320927797406) (lf 68726792233005) (lf 3252619)) (node (lf 6644129827) (lf 647239) (lf 8389615675) (lf 16644243480))) (node (node (node (lf 1368199) (lf 647232) (lf 1368199) (lf 1368199)) (lf 130303739076749) (lf 123709890977949) (lf 3293455)) (node (node (lf 46731190509573) (lf 16107962464) (lf 46731190509573) (lf 46731190509573)) (lf 4362526745) (lf 1062975421309026468) (lf 3211601)) (node (lf 51129237069845) (lf 5704818693) (lf 9298240007368015970476) (lf 3506559)) (node (lf 10773348923200854310916) (lf 1008921229322190992) (lf 1711436586065690716) (lf 16644276252))) (node (node (node (lf 95117487743109) (lf 14362894422) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 105785658228184424664121374) (lf 3440925)) (node (node (lf 84022336846697872777953286) (lf 17047683198) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916399599773) (lf 1908841) (lf 3211615)) (node (lf 6375858207) (lf 1477237857080344584) (lf 132507192107217) (lf 1695879)) (node (lf 56628003266595) (lf 1540282755446358086) (lf 1720444884832075838) (lf 139649520484396)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (lf 127554490237064) (lf 136354476007576) (lf 141304224686305)) (node (node (lf 82209907429036952849055752) (lf 15302516836) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3557187619) (lf 141302345490593) (lf 3211577)) (node (lf 88520954929301) (lf 96114251522628260181950494) (lf 16040943843) (lf 3506535)) (node (lf 123705863954589) (lf 5436448781) (lf 2056403) (lf 102264782405656))) (node (node (node (lf 13221568645) (lf 13893058618) (lf 13221568645) (lf 13221568645)) (lf 1053944579064422562) (lf 51133398294557) (lf 3514795)) (node (node (lf 10403094675) (lf 2031700) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 15772475619) (lf 3375433)) (node (lf 50029725442067) (lf 565315) (lf 132507057873069) (lf 3375485)) (node (lf 15235063971) (lf 1695943) (lf 8255266875) (lf 98966515908636))) (node (node (node (lf 1677795333) (lf 15033172032) (lf 1677795333) (lf 1677795333)) (lf 8707709974640019669132) (lf 139103053652125) (lf 3211543)) (node (node (lf 86321931657363) (lf 16107995236) (lf 86321931657363) (lf 86321931657363)) (lf 1531963) (lf 61029942616135) (lf 3391829)) (node (lf 10478164980977407000588) (lf 112163408068740) (lf 69826438291503) (lf 10470088732)) (node (lf 99517413499043) (lf 5704933395) (lf 208915598770268) (lf 100067101294636))) (node (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 140202833862871) (lf 3359011)) (node (lf 100615582834835) (lf 139100905971869) (lf 15638257893) (lf 3375457)) (node (lf 10671579287) (lf 876623) (lf 141303419363505) (lf 14362402902)) (node (lf 15503515811) (lf 122610110882003) (lf 141304358756543) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 32438747504683) (lf 6107586587) (lf 1157563659344281824)) (node (node (lf 11879456905) (lf 1966287) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 9445746397716005126304) (lf 3359035)) (node (lf 119307280507017) (lf 140200551866543) (lf 9224444023324234498218) (lf 3285391)) (node (lf 123705863938193) (lf 100344827939109294114897932) (lf 17181909224) (lf 10201194520))) (node (node (node (lf 13221798021) (lf 125356808634426) (lf 13221798021) (lf 13221798021)) (lf 24741897609229) (lf 68725987057741) (lf 3178761)) (node (node (lf 945840594210685075) (lf 125358687682646) (lf 945840594210685075) (lf 945840594210685075)) (lf 105015642742935) (lf 1876069) (lf 3490121)) (node (lf 87421711769747) (lf 1614019) (lf 132507057823917) (lf 3473789)) (node (lf 1351717) (lf 6510223437) (lf 16980598971) (lf 13087506460))) (node (node (node (lf 10268844169) (lf 2031680) (lf 10268844169) (lf 10268844169)) (lf 7449485359) (lf 69825498701915) (lf 3408153)) (node (node (lf 99516339658901) (lf 16108011622) (lf 99516339658901) (lf 99516339658901)) (lf 855787295844155546) (lf 13208364209916567142438) (lf 3539285)) (node (lf 6936696433977169445004) (lf 1035941177349128326) (lf 140203907735787) (lf 12080701492)) (node (lf 15369347237) (lf 14430134419) (lf 1153060609606910140) (lf 13087637548))) (node (node (node (lf 647215) (lf 2031811) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 9371954918371161129118) (lf 3457325)) (node (lf 118209782161559) (lf 1564735) (lf 136905372803301) (lf 3514795)) (node (lf 14966579351) (lf 1794253) (lf 8892402629997261095088) (lf 15436144742)) (node (lf 127005875298467) (lf 999917878962176198) (lf 1153061709118554302) (lf 12080283700)))) (node (node (node (node (lf 1409359877) (lf 16107618358) (lf 1409359877) (lf 1409359877)) (lf 32438747488291) (lf 14967070875) (lf 3227907)) (node (node (lf 14027202705) (lf 16913129596) (lf 14027202705) (lf 14027202705)) (lf 3557072917) (lf 6913040483) (lf 3522875)) (node (lf 972865490711134356) (lf 860289795624386718) (lf 68726792478765) (lf 3391859)) (node (lf 1008894837687255184) (lf 15906480325) (lf 2056315) (lf 123155503644696))) (node (node (node (lf 319495) (lf 138550948364346) (lf 319495) (lf 319495)) (lf 59926403915789) (lf 51132995575837) (lf 3162383)) (node (node (lf 46732801122323) (lf 138552827412566) (lf 46732801122323) (lf 46732801122323)) (lf 12282282134) (lf 13134568224772871192612) (lf 3260747)) (node (lf 837756402579759250) (lf 1613893) (lf 139104127590605) (lf 3383707)) (node (lf 29140078338053) (lf 132506252353741) (lf 16846250171) (lf 123155772080156))) (node (node (node (lf 24740957888517) (lf 1695939) (lf 24740957888517) (lf 24740957888517)) (lf 7449600047) (lf 69825498701855) (lf 3277083)) (node (node (lf 810733704834072708) (lf 2031856) (lf 810733704834072708) (lf 810733704834072708)) (lf 1126004372998013082) (lf 1071984270166999206) (lf 3473751)) (node (lf 1302559) (lf 7047094341) (lf 8855513644349823500462) (lf 524295)) (node (lf 99517413499013) (lf 1531270608053633044) (lf 2089087) (lf 123156845821996))) (node (node (node (lf 1433759) (lf 17047249022) (lf 1433759) (lf 1433759)) (lf 1369121227842879504) (lf 1585320401457348688) (lf 3309873)) (node (lf 7895918115861830975622) (lf 69823350956091) (lf 1117024664621465828) (lf 3424613)) (node (lf 53330676293663) (lf 1794243) (lf 1007715) (lf 2031751)) (node (lf 15637733541) (lf 999917328870719638) (lf 141304359002361) (lf 126455917625396))))) (node (node (node (node (node (lf 1106053) (lf 102266795671606) (lf 1106053) (lf 1106053)) (lf 15637717129) (lf 136354476007638) (lf 141304358904033)) (node (node (lf 5435957261) (lf 15033172047) (lf 5435957261) (lf 5435957261)) (lf 16174686353) (lf 123710025212113) (lf 3359031)) (node (lf 1677893641) (lf 69823216705567) (lf 109412288176133265261609002) (lf 3408231)) (node (lf 53330676293657) (lf 5436448837) (lf 679987) (lf 94568200896536))) (node (node (node (lf 78582687194285503361908741) (lf 12482797626) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1053937981860438178) (lf 68725987057755) (lf 3350935)) (node (node (lf 1812127763) (lf 15301640276) (lf 1812127763) (lf 1812127763)) (lf 12148048020) (lf 15504023779) (lf 3506497)) (node (lf 17044376608787) (lf 4362592305) (lf 13429720636300764741676) (lf 3449251)) (node (lf 87650737709102135901454371) (lf 778319) (lf 8523833451) (lf 138548666662936))) (node (node (node (lf 1630343) (lf 1695808) (lf 1630343) (lf 1630343)) (lf 6936768500368374268044) (lf 139103053766813) (lf 3326223)) (node (node (lf 46732801187861) (lf 16644833376) (lf 46732801187861) (lf 46732801187861)) (lf 4362510361) (lf 1062977070777794724) (lf 3244369)) (node (lf 10477894764999764770828) (lf 46734412128261) (lf 9298226494919463764140) (lf 3539327)) (node (lf 11611185315) (lf 1728595) (lf 208915598884972) (lf 138548935098396))) (node (node (node (lf 112709673787525) (lf 15033983072) (lf 112709673787525) (lf 112709673787525)) (lf 16040468655) (lf 105785658223678075989245982) (lf 3490077)) (node (node (lf 84023517438318590189256710) (lf 139654889193596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139100906021021) (lf 7047274597) (lf 3277151)) (node (lf 86441664369572614550798358) (lf 1477237857751433224) (lf 132507192107185) (lf 688135)) (node (lf 10846928735012479320070) (lf 1540282755446358038) (lf 1720444884831944766) (lf 100067638165556)))) (node (node (node (node (lf 1204359) (lf 12214460470) (lf 1204359) (lf 1204359)) (lf 127555161342088) (lf 1794139) (lf 141303956250849)) (node (node (lf 10805715085) (lf 15435874383) (lf 10805715085) (lf 10805715085)) (lf 3557187603) (lf 123709890961617) (lf 3227961)) (node (lf 84122774184073) (lf 105015911309487) (lf 16846282987) (lf 3457387)) (node (lf 123705863954585) (lf 5167947789) (lf 1859795) (lf 10201071640))) (node (node (node (lf 10000375941) (lf 12482936890) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 53332555767885) (lf 3522821)) (node (node (lf 14161191059) (lf 16912449620) (lf 14161191059) (lf 14161191059)) (lf 3691405335) (lf 15504007331) (lf 3408201)) (node (lf 50031738724379) (lf 581699) (lf 139104127639725) (lf 3391869)) (node (lf 11476983971) (lf 1827023) (lf 17114833147) (lf 100066027552796))) (node (node (node (lf 9739988966106397196292) (lf 15301640256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8707709976289488437388) (lf 1008927827197264028) (lf 3227927)) (node (node (lf 99516071190675) (lf 16644866148) (lf 99516071190675) (lf 99516071190675)) (lf 11585104751532957909034) (lf 13208364209916567371846) (lf 3424597)) (node (lf 10478164982626875768844) (lf 1630279) (lf 13503516619794991923246) (lf 11543085063)) (node (lf 125906229436579) (lf 6107619411) (lf 141304224768189) (lf 102266124582956))) (node (node (node (lf 918828892453707908) (lf 1966147) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 140202833862815) (lf 3457315)) (node (lf 118207768879251) (lf 139100905906333) (lf 136905372803303) (lf 3408225)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 141303419347121) (lf 15033491552)) (node (lf 12282355879) (lf 119311441748119) (lf 140204578824415) (lf 13087703092)))) (node (node (node (node (lf 1597603) (lf 123157516910646) (lf 1597603) (lf 1597603)) (lf 32438613270563) (lf 14967087323) (lf 3162371)) (node (node (lf 14026940553) (lf 2031695) (lf 14026940553) (lf 14026940553)) (lf 1482805) (lf 9445746397715736690848) (lf 3391803)) (node (lf 119307817394325) (lf 140200551866527) (lf 1941613) (lf 3309935)) (node (lf 123705863905425) (lf 14832771277) (lf 17181909208) (lf 13892780056))) (node (node (node (lf 7231862348606289805445) (lf 126456320278586) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 59926403964965) (lf 53332555702301) (lf 3227913)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 104465886920854) (lf 13134568226422340206660) (lf 3162443)) (node (lf 102815008792731) (lf 1630403) (lf 139104396091597) (lf 3506557)) (node (lf 29140078338083) (lf 53331750395921) (lf 17114816747) (lf 10469629980))) (node (node (node (lf 684626317392527492) (lf 16912449600) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228243499) (lf 53332690034719) (lf 3522841)) (node (node (lf 99516071190661) (lf 16644882534) (lf 99516071190661) (lf 99516071190661)) (lf 1126004373065261226) (lf 13208364209366475784230) (lf 3359063)) (node (lf 8117414157133615939732) (lf 5436399685) (lf 140203907735783) (lf 12214255623)) (node (lf 12148056197) (lf 981902380672499858) (lf 1153060609606779068) (lf 11543371820))) (node (node (node (lf 9961593105864873607174) (lf 16912449603) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 1843297) (lf 3522861)) (node (lf 100615985488019) (lf 35738356244535) (lf 16175145189) (lf 3539297)) (node (lf 14966841503) (lf 1925325) (lf 9445818464107209818288) (lf 1966087)) (node (lf 8486322024707295297670) (lf 999917878962176150) (lf 1153061709118423230) (lf 117659824472116)))) (node (node (node (node (lf 2483134469) (lf 16644489270) (lf 2483134469) (lf 2483134469)) (lf 58827831894059) (lf 14698569883) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 17046683727) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387137825643986964) (lf 7181475939) (lf 3277119)) (node (lf 972861642219094152) (lf 1144019321196298414) (lf 68726792429645) (lf 3424627)) (node (lf 1335331) (lf 15906611405) (lf 8523849851) (lf 125354526933016))) (node (node (node (lf 581639) (lf 139650460008506) (lf 581639) (lf 581639)) (lf 11068532859376786292772) (lf 68725718556701) (lf 3211535)) (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (lf 104465886920854) (lf 1062977070778040516) (lf 3293515)) (node (lf 981871590655615122) (lf 5704884293) (lf 139104127590573) (lf 3408255)) (node (lf 55528894341157) (lf 123709085556881) (lf 16846119099) (lf 125354795368476))) (node (node (node (lf 42334217805837) (lf 688195) (lf 42334217805837) (lf 42334217805837)) (lf 91277957943850287122169894) (lf 69825364451415) (lf 3326235)) (node (node (lf 1237015) (lf 16913399932) (lf 1237015) (lf 1237015)) (lf 103916399665325) (lf 1044962122311188646) (lf 3490135)) (node (lf 4228112411) (lf 5436383241) (lf 9372026984762365821102) (lf 1105984)) (node (lf 125906229502117) (lf 12544200348022960848916) (lf 69827243663455) (lf 16107536428))) (node (node (node (lf 927837191354318982) (lf 688207) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 1585320401457348640) (lf 3375413)) (node (lf 1253401) (lf 69823350956087) (lf 7449976939) (lf 3457381)) (node (lf 35736342732825) (lf 1925315) (lf 1007699) (lf 16912539772)) (node (lf 15637815463) (lf 136904298930391) (lf 141304359002353) (lf 16107601972))))) (node (node (node (node (node (lf 1204357) (lf 12214337590) (lf 1204357) (lf 1204357)) (lf 96768164659336) (lf 123159866687640) (lf 141304224751857)) (node (node (lf 5435957257) (lf 15034081376) (lf 5435957257) (lf 5435957257)) (lf 3691421747) (lf 123710025179345) (lf 3408183)) (node (lf 2214797321) (lf 69823216672815) (lf 16040960235) (lf 3424615)) (node (lf 53330676293649) (lf 6241787981) (lf 1666398938913718322) (lf 98966247473176))) (node (node (node (lf 10000343173) (lf 13087752250) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430763) (lf 53332555816989) (lf 3416479)) (node (node (lf 3422773267) (lf 15435874388) (lf 3422773267) (lf 3422773267)) (lf 103366241058964) (lf 15772459235) (lf 3522881)) (node (lf 32437673631771) (lf 4362592289) (lf 132507057873125) (lf 3187075)) (node (lf 11208532131) (lf 909391) (lf 8523833435) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 688192) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 139103322218701) (lf 3408145)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 171528109342772) (lf 1892455) (lf 3342673)) (node (lf 10478164982626875818004) (lf 125907840311429) (lf 1957999) (lf 10200743943)) (node (lf 12148056227) (lf 5839167571) (lf 208915598884956) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 15302418532) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 123710025195735) (lf 3522845)) (node (lf 84023517546408279781031942) (lf 103915996946589) (lf 132506789404901) (lf 3318163)) (node (lf 10805829783) (lf 647245) (lf 141303419363561) (lf 1106004)) (node (lf 11745419427) (lf 1540278906820018198) (lf 1720444884026638398) (lf 102266661453876)))) (node (node (node (node (lf 1335431) (lf 13893025846) (lf 1335431) (lf 1335431)) (lf 127555161325704) (lf 6376104027) (lf 1157564759124410592)) (node (node (lf 11879456909) (lf 15436734566) (lf 11879456909) (lf 11879456909)) (lf 3959873587) (lf 9445746397716005191888) (lf 3277113)) (node (lf 119307280507029) (lf 105015911309471) (lf 16040943787) (lf 3309933)) (node (lf 88521223381137) (lf 7315628109) (lf 16779067602) (lf 10201096216))) (node (node (node (lf 11074183301) (lf 117660227125306) (lf 11074183301) (lf 11074183301)) (lf 26941055131685) (lf 68725987057749) (lf 3547567)) (node (node (lf 10403111059) (lf 17046683732) (lf 10403111059) (lf 10403111059)) (lf 3691307031) (lf 15772442787) (lf 3424585)) (node (lf 10404368998033204142098) (lf 680003) (lf 139104396091621) (lf 3416479)) (node (lf 15235113123) (lf 1958095) (lf 16980599019) (lf 102265050841116))) (node (node (node (lf 9731907717) (lf 15435874368) (lf 9731907717) (lf 9731907717)) (lf 3288719403) (lf 1826911) (lf 3277079)) (node (node (lf 99516339626131) (lf 138553766936676) (lf 99516339626131) (lf 99516339626131)) (lf 11585104751532957909018) (lf 13208364209916567371814) (lf 3473749)) (node (lf 121506572181645) (lf 6912925767) (lf 13503584176538449985582) (lf 11543830572)) (node (lf 12148121765) (lf 5839151123) (lf 141304224653501) (lf 11543248940))) (node (node (node (lf 647185) (lf 1966275) (lf 647185) (lf 647185)) (lf 16040452263) (lf 140202699612375) (lf 3178789)) (node (lf 100615985504407) (lf 1135011022429847708) (lf 16175145191) (lf 3440993)) (node (lf 14966579355) (lf 1695949) (lf 9445818464107210014928) (lf 15301927012)) (node (lf 15503581351) (lf 122610110881943) (lf 140203773386943) (lf 12080242740)))) (node (node (node (node (lf 873787397950718084) (lf 125356540198966) (lf 873787397950718084) (lf 873787397950718084)) (lf 58826892337187) (lf 16846135515) (lf 3187075)) (node (node (lf 11879587985) (lf 2031823) (lf 11879587985) (lf 11879587985)) (lf 3557187621) (lf 9445746396616225063072) (lf 3440955)) (node (lf 119307280490633) (lf 140200551833775) (lf 68726792478821) (lf 3482023)) (node (lf 1008894837821505688) (lf 15906513101) (lf 16712007896) (lf 10201235480))) (node (node (node (lf 73735) (lf 16107651130) (lf 73735) (lf 73735)) (lf 26941055082509) (lf 68725987057693) (lf 3326217)) (node (node (lf 46730922074131) (lf 16107880534) (lf 46730922074131) (lf 46730922074131)) (lf 12752183462) (lf 13134568226422340206628) (lf 3195211)) (node (lf 102814874558611) (lf 1728707) (lf 139104396091565) (lf 3539325)) (node (lf 55528357404707) (lf 6510223377) (lf 17114816731) (lf 10469670940))) (node (node (node (lf 1155085) (lf 17046683712) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 69825498701911) (lf 3195163)) (node (node (lf 99516339626117) (lf 138553901154406) (lf 99516339626117) (lf 99516339626117)) (lf 1126004373065261210) (lf 131407143526599) (lf 3408215)) (node (lf 8117414157133615939724) (lf 7047094343) (lf 132507192058031) (lf 12214919222)) (node (lf 15369412773) (lf 1531274456545771588) (lf 1139548160517701820) (lf 11543412780))) (node (node (node (lf 1302673) (lf 16913031292) (lf 1302673) (lf 1302673)) (lf 35737416622125) (lf 53332690051153) (lf 3506479)) (node (lf 118209782145171) (lf 35738356244527) (lf 16712016101) (lf 3375461)) (node (lf 1318945) (lf 1794255) (lf 9445818464106941382832) (lf 1966215)) (node (lf 11879637157) (lf 972895731106496662) (lf 1153061708313116862) (lf 123157382692916)))) (node (node (node (node (lf 4630618117) (lf 138550679928886) (lf 4630618117) (lf 4630618117)) (lf 58827831861283) (lf 9224371956933029675162) (lf 3260675)) (node (node (lf 1204243) (lf 17047347326) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 6778806307) (lf 3350935)) (node (lf 972865490711134344) (lf 1144019321196298398) (lf 68726792429613) (lf 3473779)) (node (lf 2885984291) (lf 14832738445) (lf 8389615723) (lf 126454038577176))) (node (node (node (lf 1122439) (lf 548928) (lf 1122439) (lf 1122439)) (lf 11068532859376786243596) (lf 105181121531399715726917660) (lf 3244303)) (node (node (lf 46731190542357) (lf 125359358771296) (lf 46731190542357) (lf 46731190542357)) (lf 4362526773) (lf 1062977070778040484) (lf 3342667)) (node (lf 981886983952629915) (lf 6778626117) (lf 139104127393965) (lf 3441023)) (node (lf 55528357404677) (lf 132505178579089) (lf 9372081034554964132026) (lf 126454307012636))) (node (node (node (lf 9887797121270329483268) (lf 1597524) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702699) (lf 69825364418591) (lf 3375389)) (node (node (lf 47832446984211) (lf 17047617662) (lf 47832446984211) (lf 47832446984211)) (lf 103916399665309) (lf 1071984270166769830) (lf 3539287)) (node (lf 6375596059) (lf 1477237857751449668) (lf 9372022478413690945710) (lf 1597575)) (node (lf 125906229436549) (lf 1531274456545656852) (lf 69826438225983) (lf 16644407340))) (node (node (node (lf 1187857) (lf 1695828) (lf 1187857) (lf 1187857)) (lf 16174686383) (lf 1585320401457250336) (lf 3424565)) (node (lf 1677910037) (lf 69823350956079) (lf 7449960547) (lf 3506533)) (node (lf 53328528777241) (lf 1925339) (lf 1007667) (lf 17046683655)) (node (lf 15637733513) (lf 123709622509721) (lf 141304359002337) (lf 16644472884))))) (node (node (node (node (node (lf 1335429) (lf 12214362166) (lf 1335429) (lf 1335429)) (lf 127555161342116) (lf 136354006220952) (lf 141304224751841)) (node (node (lf 5436219409) (lf 15301640271) (lf 5436219409) (lf 5436219409)) (lf 3959857203) (lf 123710025179297) (lf 3506487)) (node (lf 10330320810210796666888) (lf 69823216672799) (lf 15906726115) (lf 3457383)) (node (lf 88521357631641) (lf 7315529805) (lf 2056419) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 12482895930) (lf 11074084997) (lf 11074084997)) (lf 1053944578930204834) (lf 68725718605909) (lf 3449251)) (node (node (lf 10134659219) (lf 1966164) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 15369789603) (lf 3547567)) (node (lf 32437539397651) (lf 1441187619047604256) (lf 139104396091627) (lf 3219847)) (node (lf 11476967587) (lf 1712335) (lf 8523833403) (lf 94568469331996))) (node (node (node (lf 1140924421) (lf 14362001472) (lf 1140924421) (lf 1140924421)) (lf 8707655931444491223180) (lf 123709890863261) (lf 3277077)) (node (node (lf 83417800140907063963435012) (lf 139653010145376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 171527438237720) (lf 61029942616163) (lf 3375445)) (node (lf 10478164982626875817996) (lf 125358017388738) (lf 69826438324327) (lf 10201653272)) (node (lf 15369281699) (lf 6107603027) (lf 1711436586065690716) (lf 98967589650476))) (node (node (node (lf 112710479126669) (lf 15435874371) (lf 112710479126669) (lf 112710479126669)) (lf 12819226795) (lf 140202833862875) (lf 3522847)) (node (lf 87421443301523) (lf 139100905971885) (lf 136904835916005) (lf 3342687)) (node (lf 12819112095) (lf 745551) (lf 132507192074449) (lf 14362001415)) (node (lf 12282290339) (lf 1540282755446259734) (lf 141304358887615) (lf 12080119860)))) (node (node (node (node (lf 1335443) (lf 12214501430) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 6376087579) (lf 1157564759124345056)) (node (node (lf 10805715081) (lf 1966159) (lf 10805715081) (lf 10805715081)) (lf 3959840803) (lf 9445746397716005191840) (lf 3309881)) (node (lf 119307817394327) (lf 140200551866551) (lf 15772442795) (lf 3211631)) (node (lf 123705863938201) (lf 7315496973) (lf 141303956185305) (lf 13087473688))) (node (node (node (lf 13221666949) (lf 123157785346106) (lf 13221666949) (lf 13221666949)) (lf 26941055131661) (lf 53332555767837) (lf 3383707)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (lf 11437260579116744491030) (lf 8634112179769926238370) (lf 3457353)) (node (lf 10404369013426501148690) (lf 811075) (lf 132507057823949) (lf 3441021)) (node (lf 1017906985415508131) (lf 1712209) (lf 16980599003) (lf 10469507100))) (node (node (node (lf 10268778629) (lf 1966144) (lf 10268778629) (lf 10268778629)) (lf 3288719399) (lf 53332690034775) (lf 3326231)) (node (node (lf 86321931657349) (lf 139653278580836) (lf 86321931657349) (lf 86321931657349)) (lf 105016045559979) (lf 13208337187768711561254) (lf 3490133)) (node (lf 121508719730829) (lf 963883583311200390) (lf 132507192090855) (lf 12080021511)) (node (lf 11611185285) (lf 14698602707) (lf 1153060609606910172) (lf 11543273516))) (node (node (node (lf 647199) (lf 2031683) (lf 647199) (lf 647199)) (lf 16040583343) (lf 8265145767599913156766) (lf 3260711)) (node (lf 118208171548823) (lf 1135011022027194524) (lf 16712016103) (lf 3490145)) (node (lf 12819095703) (lf 1679555) (lf 9445818464107210014896) (lf 15435874311)) (node (lf 15503646887) (lf 119311441649815) (lf 1153061709118554334) (lf 13893009460)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 58827831877675) (lf 14967070931) (lf 3195139)) (node (node (lf 14027071633) (lf 16912449615) (lf 14027071633) (lf 14027071633)) (lf 3557187605) (lf 1859683) (lf 3506491)) (node (lf 720660063086346376) (lf 140200551833759) (lf 59930565189677) (lf 3359091)) (node (lf 1008894837821505680) (lf 14832738501) (lf 140754200363224) (lf 117657945423896))) (node (node (node (lf 188423) (lf 16644522042) (lf 188423) (lf 188423)) (lf 59926672416781) (lf 68725718556749) (lf 3178765)) (node (node (lf 46731190509587) (lf 16644751446) (lf 46731190509587) (lf 46731190509587)) (lf 12752183446) (lf 13134550210374361710628) (lf 3244363)) (node (lf 120409073885339) (lf 1859779) (lf 132507057627309) (lf 3359103)) (node (lf 55528894275619) (lf 12396644407632502292496) (lf 17114816699) (lf 117658213859356))) (node (node (node (lf 24740957921293) (lf 1597519) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 53332690001951) (lf 3244315)) (node (node (lf 702645114753925252) (lf 139653412798566) (lf 702645114753925252) (lf 702645114753925252)) (lf 1126003273486385306) (lf 1071984270166999238) (lf 3424599)) (node (lf 8117414157133615890572) (lf 5436399625) (lf 140203907735727) (lf 12483354682)) (node (lf 15369281669) (lf 1531274456545771540) (lf 1153060608667254972) (lf 117659287601196))) (node (node (node (lf 1433745) (lf 17046683715) (lf 1433745) (lf 1433745)) (lf 35737416605713) (lf 53332689952801) (lf 3178801)) (node (lf 118209782210711) (lf 35738356244511) (lf 16712081641) (lf 3391845)) (node (lf 18144022470681) (lf 1925327) (lf 9445818463007429755056) (lf 2031623)) (node (lf 11208532105) (lf 999917878962077846) (lf 1148555359906676926) (lf 125356405981236)))) (node (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 1810525) (lf 3285391)) (node (node (lf 1543675923) (lf 14362001492) (lf 1543675923) (lf 1543675923)) (lf 12617949348) (lf 7181492323) (lf 3375425)) (node (lf 972865490711117960) (lf 1144019321196232862) (lf 59930162339885) (lf 3506547)) (node (lf 3422904355) (lf 663631) (lf 8389615707) (lf 16107372568))) (node (node (node (lf 1237127) (lf 1597504) (lf 1237127) (lf 1237127)) (lf 130304812916909) (lf 139103322218715) (lf 3260687)) (node (node (lf 46732801155093) (lf 126458870415456) (lf 46732801155093) (lf 46732801155093)) (lf 3691421721) (lf 1044961022799544484) (lf 3457357)) (node (lf 1286173) (lf 6778691653) (lf 9298240007368016167116) (lf 3473791)) (node (lf 55528894275589) (lf 132506252353681) (lf 2072701) (lf 16107405340))) (node (node (node (lf 86321394720901) (lf 14362001475) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 105784551419033653416149022) (lf 3391773)) (node (node (lf 47832447049751) (lf 16913465468) (lf 47832447049751) (lf 47832447049751)) (lf 139100906021045) (lf 1071983720075411622) (lf 3277149)) (node (lf 6375596055) (lf 1477224662940811272) (lf 132507192107241) (lf 1105999)) (node (lf 1368103) (lf 1761367) (lf 1720444884832075870) (lf 138550008840236))) (node (node (node (lf 1140957193) (lf 14362001487) (lf 1140957193) (lf 1140957193)) (lf 11879686289) (lf 1585320401323032608) (lf 3506485)) (node (lf 2214797335) (lf 69823350956063) (lf 7449960491) (lf 3539301)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 811091) (lf 17046757502)) (node (lf 11879620745) (lf 136903762043033) (lf 141304358969585) (lf 138550545711156))))))
set_option maxRecDepth 524288 in
private def p2487063 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1562520c315062e01ea51fc0510135129629284a5097925961d683a70ae91b3e36789650b9128f62e2857b07a928ee1e283e4947314744644a378946135a51ac583052e0f62519c50d044528c60eb84bc8487070c110824287970f2c22783e0945f1cbc2e04a2d8b36178a515c7250c260002514c5e70569289e06d83e48c671c8431946d788f6189e31386d6944b0fd41fb83cf08e1288e27b859492a713dc4a94a21867e233a50fc5a1143b10d42e246bd8d7a0daa50dc2c1103d258615c82b704d62582502ca05142928661e2833f07b2259c2594a17893e128447b4a15885a0f5a509c57b07ad28463058900941f075425f4a0d83be0ae24f9c33f13e5282e172829e94130f14503c3d7140b1b3c37887330b89280e2e38a0193760f5a4ffc3fb0b2527f627a84be93f70d34267496983ce250a37dc4cb0a8a15ca329c9690df518b631686528c7718ec03949f98b56172c45648f184ba0892317c1ef0569189617388f08b9727e42e585ab0c4a233c31781d5053d27e62d589f911c1139627284bc93f316ac312894d119d27de46e87178c0a2402312c5ab11c218942d587168c4b16ac31288e0927f06c415146b78d6e0daa312c62f0b6216ac41d89f70b96181c2c782a1053e189446348ef927e2792312c4e1113a1dfc43c85990b1223bc27781f9014e235c1a882b907ea207c45d828d0c4927de2d589f5920223724f9c499096518be2d588010c5e1e944f8c2c310a9245e24c83c507b2245c4f886c68c5f27d42d588e110f222743bf83ff069e18bc46b84ef13b716b42d585870b22135c26d860513b518be2d588e10c5e1c5e4f985908c5f16ac40088e113ea0ffc45d8401118e16c441d82870b32138431284f5119d18961a683c5067e126448b87170e3218bc31286a90d8e1b541ae83d508ea0f824fac5ab11c2164c4f9c60511b927c639c871693df03c41fa49ed87fe16524f5c0c313cd27a619f895893cf10bc4f2c33f07b9278e1ff859293c30f1445d49df81b60ada4eec4010b25276e136855a93b303d415c49d781e20ada35cc1e70569187e1b5861f0d7127560ef84ce91f7161c25288fb0b9d248e0c5892293a703c415c49998b36115421689958bc61b4e4ca85c4872f0b4c16885bb02d204ea0ccc1990ba20e5c4cc469b8e721b4a184c073061218fc388869a93a313d40eb8208924f153c25484d68e6f249c348467b8e6e1ce433d49cf8a1616324e6c27d00f51ace25581e909b5185630a86b306d5272e3938616932f166c2e141998bae174c2938533132d06560ca8075033113ee27d84fd096505b60b6841908e127261e283e2938f0d84042835c938b077c0f788d3093213324e1c5a7059527062be85e2937f09b4131820a937b168417989118b8a244419349bb8e5e1b2e39186ca937315f42e2421f843e01ec331c133061a0b5210fc21f0cc526de25384bc936b1ad41b549b3851a0bcc166466386160b4a314c6290cc526c6143829a935f0c44189807a935b17f44d5c4690be526a60e18204934f088416b46238c9e0dac31186bc934b11542f149a384f601ea4d0c2f1056d267e18782b6933b07ac18582b29337033415049998b5a265e2d7837e932b24dc394499384160694106499183d601ea122c2210489263e14081d1041926360e38208931714ec25e497f839225fa32fc72d0cbd262629684bc930f07344c2c2810419260e18b82b6930307bc104497f85ce0a7a4bec5ab0b9d25ee15e881a92f30af4407497781960a8a4bac59b12e714742e149099212133a4b8c43b12df16842e2496d921212da4b5c57b0b8919c63028590847b08f433885c292d31c5439849678df61c5436649658de21cca4b1c26112c3059c03d495f83ce0ae2332c62d0cc919c639887150ce11bde39686f692bb071414f495b8a6a1742313c6270dd925661e283d88cab1c9c32a495781960a8249fc47f0d9324fc36449558f9a0a0442749538c0a165a42ec85d00291be639186f8904b20943ab801492a3189c36583dc929f22844568601115119be388866e925724ac193494d89ea16424a5c9370dd1252625384be928f01cc1b5863b128b1c9c35a4943856a0ae40b780f88ddf1bc4377494188f61cae395893f8e5a1baa495c92b0e6d1c163918704927b03a415b493b89ea12f249cc42f030211ea49bc7390e6d24d60f782b509b61374254826f0ab524ce1f189318e7a24be39186d6925b144c2e8492b8e721a7a340c62d0d0124a62c285c50e2e249e39c8728924b10ec2e24923832601ea490c7170b09247e032824a8c8701cc3118642923b10d423d491b83be081248cc53103b612f248bc3c50b09245633e872e922718a436749118d42243e396872a921b0754151490b877e1242484c6f50e031ce438046838e721a0a483c1d5120b13cc141820d012615da0d4c1a9095d240e0a5814500b2049c092800100e6185c393863a920313dc2c8461b8002186630d861891ff1c5437d46a58c5a1a9247ec72d0d9123ee21f844506fd23e603a8077063123de000836b0c321c8435b48f581660a8a33ec6270cf923ce1df82830ae9188600086230c4119de03982790c721c9433b48f1839a0a7a0c4c191031201ea477c1c503a60052476c4ed03de082a475c83110560cfc1ea437b86f60052474c425089e11ea473c2bd0ff9239615e82c10f09) (ReplayFast.packedGroup 6 0x181c2c9496792ce0f52475c3c511d5202624c880895a7081c104809100a5066629685d10332161c25d4ad18cea1c22567c1d3038a2092566c5f90b252afe55f85ee9597128c26d498989e62622500c0bd087628044b8426d84d609b42f84ac98c0227fa562c26515892b1e09a82d4958b06ac11149cd85062732561c1cd05b60a7a560c4f711b529862dc8603061e298255fc54509952af622a85de95770f742eb833b128d254605e843b12a225c255cc1db14bd2ade259857f07a924662538918956b0f1c2138aad0b892ace3d3899b0d612aae3de80d515552ac63d580d50e212abe21689510b812a0e33386cc82ef04940bb814483b30a7c15081d903922a0a4a8c9510e5d2ab639786cb07a92aae3de80cd0dc92aa61e483d8954f10d43da4aa584a2152a551c54709952a862bf84ce953f15442d985ee953b033406a869c8e1b1adc24e861a8a47148c1b5870c953719540964a998ee621ac4a34a978f7e0b943ed47d98f720b943ec4a958f72033406a871c8fa70e7c1d184788f9f0cb419483d48e971f4c3a587cf128d2a4e44c80130012004438d4a91889a178a29ec3b909210c1e29a853d1122004c004801100290c1618383050c752a3e06680d510492a36210847a95170ba43d74a89870a0e0c1ee4a87866a0cdc2c646df873e0e8c23e443d8c3e1b7c21e4a85870611fa541c0cd00292a0627e85de94ff0cb419483d894570e941d185de8607169c22c8302942f190439e49b583b20a9a2ebc3c708420f5a181c3030bc516be44a85d70ba6149c29985af0e9918de17485d28c2b185431b491f85fa0bfc30e48798dee1aaa43ac33f10e31b3447f84b690db1bfc25b48698b4e0be44d247618fde1d82432c2b5057205bc431c0a701f1218647e83dc90bb169c4d248598946139c25e485789ae136c136855a907f177c49883e090130cfc25b47eb884210ac35e47d1876a0ec43c747b18932133a3a6c0090e991e3e2288459128d068e10984a103451db61e483d68ed317e442a47618026004400487068ebb035406687148eab18143a8c4eb0b211d3600980110e291d2625f84bd07320d2239cc43503020512396c3bf0c061252393c3bf0c0615da392c2e1123d1c8e32186e68caf088432b80128e430a24145861a8cdb013404d41c19456186c33686b70a36070210fc2e1043d00563ba80148e3b1dac38e471b8ef61c6a38cc7470e311c563bc87148e231d54388470b8eb61c2a383c7510e0d1c7e3b2885c8de31da437846e58ee21b9236dc7490db51afe3b686be8d771dfc35d46b18e9a1ac21bfc76106fd1a763af869c8667010c199434f87520d3a1a8c3a906a11abe3b086ae86ff1d741bf401380260dfa004c00906fd0046008837e802b21b400a471d90c6005238dc87500291c663c780148e2b21c400a471190120052385c83f00291c1e3f580148de3218400a46e590d2005236dc7b100291afe43280148d7721e400a46b18fa20052357c85900291a7642b801486f30de400a43338666005219ac33500290dbe1b7801486630cc400a4337866e005232dc69d0cb5193e34e864e8c6b1a7431a436b8dca0daa039c6e500e5000638880008d171c84345464b8e42192a353c7271369185e39386168c571c9431541638d4e058a011c6a7004519ce35386728c831c8c32046ad8e461ab231ec72d0c791a4e39686928ceb1bc436d466b8de21ac2281c7150a050e4638a83908c731c5431c46698e2a1c1a333c7150d5d068e39c81a28b0b1c742c246458e3e1612320c71b0b0918f638c85848a071c2c28143918d7e0e421b5c6bb06d5096e33a825a834719a40d146398cd6068a0b1c66702c50226322808880e71904039462b8c7201ca30ec63d00e5008e315802280031874000454b874a152a197c32f142d0666198819891f70cdc47d4a4f830e293a4c7c4f3131d078e01c81e281c300dc070454d874a1532231c3a308c5117e1d1845e88c30e8c230404b806a012a1dbc39f076d039601b80e481c700dc0714a7b861e29ea1a4c3310691014e01e805287830e9c1e040f9807e03e22acc3ad0ab107ce02081f288e30eac23843d3866a0f4a1a3c331068d156e1d6855a83530cdc0d444af866e12ba237c3ab08dd0d3e199834e8abb0eb42ae435186660d42519c269146505b61d5816c94fb284c2e2463f8c7e01ca4e5c0011396192253dc5b70bed29e625184bc928b0dac4a286e08c2f185c0004a77809a08124b1c15f14591a6635386988d231ce43484095812a258a4d1c27f134529d625381ae94e703d415b46138002070430987250cd9248639c89208d6b088416946578b720b4a30cc33907a90c7609680010c32195a18dc31d00f20c6a2a5c36b0a961ad4393870e94e3013c08e439d80a228fc08f839d005601aa537c44d07e129b607b82b6882b105420985f294d7002c01f8003007a036408b4a6988d217da533c1ef0571299607883f694c70acc03d4a618aa217c21c9c393073615ca159c03f00820aca52fc5310985297609d82d494b7117422d894694b3077c1054a5788f20d4c1f0463f8e2218fa52ac4551459294e417883b08aa20b2528c1cf0419293e06480e7023129362cd85c4949703ac1f94a49878a0f5a523c0b3023129161d683a909b9264615b82b501da2642521c04100861372285c5f50be60eb428582b503de)) (q (ReplayFast.packedGroup 6 0x10b457d4305860a18ec22c85e295bf2b7c23d48e591ca1e1a58ec84f16370b0c3fd49f193e22002553c0cd154d2c662d3883494fb10bc41a4a458586214a521c2e5054d0f6e3f782c310850afe1ed82bf10090f6e16183da92871c1c161870a907f0eb41d585ee906f243c4ba467f81662aba157c28d06020aba15fc7e7057e1e2a1edc8e50fc50ca6196832907b502061d186170c361b8423182f905960c9c12680810c3916a631f8659128e04b42d482cc8cfb0b7c41b82f910a1185622a88b684371adc10d861c8ab7119c2da85f289ab07c415c43ef8cfe19f4489872f14f902461038091041102ee0f783ef01760ad4277855b03de09bc25484db069f010c1a744a995c207bc27784d50952250c2b4820a8ab707bc277861514860d3a05dc3ef03de002c05d834f0c2902ee0f782b5057203a40b780db00160fbc41f84ef15c229142f3855b0c1618144e688ed008a2c6c58c80bb10021f9c3f98b1d0ffd02ee05d87970f4a1e2c3d18b1d88aa28760c089cf8b3605f621a850e817705f405d81070ca2243c161885510a626fe2cd8a1c8ab70ad413785e7057202bc25489cf0ab50fbe0f789d909de165458f8ae103de2c7410589bf0ad207bc25483ef09b512a625482b50bce156a58fc1ef07de185258ec4ef0b2a07bc4a183ef87de0ae258dc7810f5e0b0c3d44b198f32260642482c30fe9250e01e81ef09de291430a84db0b0e12ac15c82b5150e05bc137804d00f520fe277859515c207bc52282b9056a00fc0b7883f12860fbc30a84db0bce09bc2c384ab126a01ec54389cd009a23b24a1c1ef057200fc2778595128604441a7898109b6074c0e28336907f13bc0f782b9007e291457080e901ea0ad405382a3039a0a8441f8595069e24d43058404907f17e418782ec8e0b0d3422a87050af215fc41f4b17912a14cc293874c962b099c13581ae9627167428a85c2961f1094228847a8e1b126c3864b0b81da04720b2c11f02ca046a584c251049e1332580c05d106d17560db861a8893112429985d48a9f153c25484d895eb039c08b4ae388d2180c2f7482b8ae617d41df846b00f5017602e880310560b044104a8f8546009402946e38c3e1b8c231496b921e23f4216896b1429294e03b805293ab060c4a5c42d08f520d62f1894b08f520c61a68a3a905b109c4a3482b8f1220ac4178401160120ae415883309de20c44168a8f0b2920c6415883309de27b2415c83109ea27b44158831106a13d42398a5291d717fc2c8483180ba200c57a88391062138c57189ed105a0d34415842d11d6275436382ad160b1a6c51d4879896621e41ae4af38bfe2402571c4f710692afe47e83d4951f0f7c200882b106a13ac529c59115ea20e42ff8b048c4f02cc022811e88f3189c23c4a0588ae113c4a349d58962126447584cf128319a4366405d80ba2b8a43ac44d157d209e380882393aa0ae23abc49910e91cae1e2842d1409143e4a085c4881f1cac2e2407f804a00b4104405d90422bcc585878915ea20e416187e500fe017415c82b703ce07ac52982f1053e0a8c0598a8f10561eb4176843b02f6292436886cb0d4a19943978327029617142e4827300aa1664289858d048e143c114405d96161e2416187e515ea20e45798823104e036c3ab81e714a60a7c15180b3151e029c41587ad05da035c21d817b0456005c52486c70da21b2c34d862d0cca1cbc4e48107028a052c2e285c9081e0172529cb0b0f1207bc41982c30fca2bd441c81b1039a07543e588310a3a2c2424c8af5107220ec4cb872f0df212d627184b48eaf2c2c57983df15ea20e43ab8943056a029c17882a3039a07543e588310a3a2c2441d89970e5224dc5168b0f14a5185627784dc881709bc18f407f96161e2416187e516260f0c57a883915e60f7c58587890eae208c41380db015e2b3c4b48825053e0a8c00b80b301aa20ac1e987ad05da102c21d817b04560f5c36886cb0c5a19943978107029617142e4805d80fe0e3c02e859d0c292c4e5898b0f105d2c4e41582b705e22bd441c8af313322c2441d4af396161e2457a8839105a20d430585ff104220bc41d81830b360b0c3f284f70b2a20ac21685c50e6a1cbc399862d0d961bbc23f847b089a0d6c5798b1507f20f0c1e88b1307ad2c5606d80f5020e2c4e56788f495e71d5c579835086b70d6c08183dc96230ec44a34a8395060d8a56fcadf0dd52c2e5858b0f8c1620d2586c40115e12c2e57a8839160220ac1ff8b05161317fc41a4b07813e0382582c82d078a20bc216883b14a6166c2e287290e5e1ccc34d86cb16071bbc52b83d48bd303c41fb85e9056d2c0651188348c4f189c1f04aff8c96038257ec4f50b292bee32985c8929313c44a44af983fa047257bcad107cd14e625384bf097a14e41a44af595c6181441a4a2587ee28940b98a6c92670ad415c82f101b624cc2f24af38eae0d3c1f783ff0f120b0453388028063216401884ba95e313bc2ca46c98d920f52575c5a315d52bbe1e283e095db1c043544aeb8b4a251a574c0d105412b9e2bf84b88abb1c0426542638aee15b4131855c95cb13c42c8403180620d22571c90110692b86277859095bf23f41eb4add880a164a382c4cb0e121c1433a873d07c215ec55e48ef817a05f421788ee8b5b16b42e84adb885e2b661e283d707c22b5e47e86d495ab) (q (ReplayFast.packedGroup 6 0x1043d286050f46166c3c5878d0e8a1e442ef85e305e20bfc19282fd08f611f421883b5056a251c0f78b6488472404305879916ce1ca449b86050f461e2c02087a50b36108c228850f064a178a58fcb1f0b2906161da818508fd2d9e48086050f4601043d2859b0c162d9c3cc49fb876a11f24c3c4e30d1712644fd440587020aa402087a5120218143d1859b0c161e643c584f705260b1c2ca86890d1610144c3873b121e2d9e2e2842d0f2910163c987470e8a1e44178891f056e0ad403e81eb00f603dc20249878c0a1e8c2cd860b0f321e343c889a50f2e1e5421685c50e5e1b2c4c382a3016627941ee85d70f360cec42c86a70bc22d962a3879c930f07140e981d50e321e6c07a8b57057207bc3ce438180821e9448086050f46166c30587990f160afc3c382fb07021e7442c879b0f2a0cfc2168ab50b8a28f4394872f0dd61cec34886cb0df217841ea83dd0b0615fc05982a1130e1e0c28e8b63927e12e24c3c78d15860b9402e87811386060427f825508fe0ec42a5485989ee075442c84a30ad614bc25f820d00520d221c0c0410f4a1e2c48086050f460afc305879909ee13144c3879b03aa26dc262878705f6166c3ca842d0b8a1ca449b8a2d0bc22d3422884590a8e0e024dbc20d041209f42b589b703e50e060ea838116c3009415143818f1a1d143c884f700a601f403b8091128e07cc1c083491291261e02087a50f0e1e2c17d89010c0a1e8c15f859b0c161e643c687450f2213dc2718795067e2bec216851b0a3a145451e87830d561cec4c38a2d169a01143c783b506c52d7615684ce96772d7c25b4b0588aa26942bd83e081fb0d3419f84e3093203f2547ca8f041103f607e84ce92b30ae40b782b481fb1c0c38488fd0cea256407e8a3a943f2cec3a348e586a2273407b8a6d10f305cc1fc43db87b61e4a15fc2bf11ca1e2a1f4c84b05822052082c33f069a138c24c8878820729145a7898116a22c8c19f842d09c6041423f86eb0dda23f435689e502060d8a082c33f020a04041f4483f93e229145a7898116a22c8c2cd8827867e10b42718ab687d715bc2ba8395012e0f02020caf307d6209c46d8ae10b262d744278b1d0582010440c482796ba0fac4a68827107e2bcc4608b1d0b222b8427088d1143e147457d88a6943f1f6c0e68ac3053e017454b8a1f086a229c5ab872e95070cfc55b482796ba209c5798b1c904f0fac4a68b5d107e2bcc2c88ae113fe213c27088d1116a0b044538499069a206419f8a83054602cc5b08959062e1b1c4318826950713840d881f9096e0ae437a80db160920fe57988c88ab30f94055c6750c89010602083fb015607ea243c813058221221f4ca8313c9080640782c1108907ee2d585f30bde09bc2ac837306fa14142e785d105d2112a055c59307f616ac5708591129a0fb423683e9057216340f381f9095e0a7c1b9850705d2112c2e740418b5620fc57085930b222534312804105420a8c17481f9040207140e98203056a0ae418b803f01f22904057858d095e0dcc1be850900d617bc243846e80830c542d5883f15c2164c2c8894d16c20c5c43182b90082079c0fe81fb148202ac543802b080a121c2f7855906fa14241e9858c890f121c242809a815716ac05584050b1a12bc28485070bde12042e74b61862a0adc285817110c52d7e33a86fc956f171c39786cb0df22ada5aec3eb12021e7a1f5c5ff07d61e7a5adc1c503a60cd258dc2b107f128f647e890f14790fae2ff85d907d62c6a522ca450ffd2cee0058003001a250a1f5cb3b07d52d2601f804105712cee2ec8b3b09ea17fc46484ef11a2180446088a7085a2d5c39785c50b92168451c805d15861f6a596c0cd054528a640e82c110a50c560f5831505690fae59685950c0217fc2ec8b3b165e23043ba88910582206451488c903aa0a8c0598405114e25ac37589d5089a2d241f5801501ea0f4406683f901760d421f5c1d505460a7c2ca85ff0bf20354012802f0176083426183eb047e0bb25a4c1e70d7202445204a298bfe165445385ff0c0223042ec8b2f167610145a488d103de28a458f4b49885a17fc2628b570e5e1bb44ea844d07d62d225abc4e309320cfc36586f913ca12dc059893e96372c6c5974afb95f627ca596cb5716592d662bc857b099e2b441f24027840e009c10543eb8b6e0c3c53d82b5056e07ac1f585590a1216325abc5ff16352d56202859494a309fc0268a5095432a841f243ef817e0fbc5034b5385f2060c1934b2396461fc25a8c7f9058621325a7c7f70586212a5a6c2fd0a9217825a5c1d704192b7e0c0842f15bd2d262e285a100b92cde06a8b3681ff115407f4a8b883e10bc54585d2968f0b7415046cf817a10ec36783d6968b02f421d8a0692570b7c02e886905f224aa5a1c5b105be0b52594c7ab05d22ca259bc1d3054d2ca63d5899b053e0a840e28ab0942f169c434828d142d03fe1e28b37020203fc5948a149683231430288c0967f0c942874b3d90d2017259bc42d166d2cee59c860515e6238a59cc8db0bf2237259bc47b0dd21bac34d88fd139203f45244b358a8a1372599c8ab0c0a229a41bc8370e752cc6427860510a52cbe42a8b2d8bfe213a595c60b109d0fbe2c183ef05352ca656b89c8964f1cec48785c09437286c42a4b258d362722591c2c310892c862fc859095f7) (ReplayFast.packedGroup 6 0x2532168c2bd1019092625381c7127505564ac830b00f504de1fd834e80d304dc170800d044201a41688243012a070c190824902660552168c2e1044201a425682d0826f0b8409b822100d2004c25688e48a230344153439b8e7617820aac39b02a9087e4e58b0680d304dc1708069043e195a256c133064300344d182428483237452a88da843f0884006813705c201a40328013135e12b447285b902d6087c1908b1504de0904288494987fe0d3a4a1c5d10736174a4a0c8e11186180c46c413785c204dc2dd89a6816b02d43b643958aea0e542b747138aa215ca039c0730e2524560e987109223147454148e58b720b5a42cc5a1136224542e348578b7604dc16a483f87a2292a072c63f0c9a0392415c4350302115441a480988762822133c959056a06bc133831e8b7b2a1c1bd83790b7914de0688b468a5314dc2948a928fa710042a047d1885a166c2e287290d360f1422a872f0d960f5439986ef14ad0ca61948aba8f6313cc4db479d8c0620aa3cdc3a30fa11e662718afa8f2f0e8c50247938746296a3c7c3a30f1d14e600385388f0b223c54c477b96922582198c00d0661076617281d88ac7167c55a41a3851e068a218c27f086108fe2b1823e8e9b138c4f944e589461392295cb2b10910c1e295830686a322543a6404380860d4225ac89d001212d23b8c41f07a91d96302895a8e8f12641e2834d067e133c4a083d88cd70d341e2849909c60cfc25b86f50dfa1a6c335891307ca0d841ec80db008a02cc08d46d383be0f6a23ac47507a912f606586ba873312fc25e83990692001c12fc04f13a2083412f81f28d7f034c33fc1d3054518c637a84b68c570a6425b4597886a17222a0c4f70c16165a080c0fb0201132615e8854896b227400980110d75121e24c84b48847234c0f7842288ef1de40268351080a1c52218c1cf14ed108e2748aca8063128c26b885706e61414018430b83d60c2c15a43ef89560cda1f4c04d041904060488100847f08fc282854086bf02f44f34201894e1d22081c4ab03d21362080c8190582213a048c04112021814305835f02060afc50d8a29090e0804029810107d1014e27b81d510b226dc5b084f700a601dc04881f3094e252425e852f06910406216859b0b8a1ccc37787d30e5e1b2c3e787350d4a1ca4348833f13ca2ad41ea8101017a02d42c1850f08fe108c22c83b1076a10c44ae8b3713360fba218c42305ca0b7402e84310eb220143e68301138608442d4443185820be45a987530f9209d42d444238f560b043d743ef8e220b0438543db89c61ec2198c00f12d1040e01489010c1613dc5aa402986be2404305860509ee010401488ad16662114450876510fa2c8c2cd81830862040c38f83d101ea0ae415b81ef05e20d44202844d02da20d455380b080530d7c480860b0c0a13dc020802911c62d0452288530ef62264218818302061c6c1e880f505720adc0f782f106a21014226816d016202cc06687c3085e20d42bd8ade820713dc198402986be2404305860509ee010401489f1113a1dfc42a843102060cc60e98381053e0a8c14089cd01aa29b418682ec8207231c3bf86bb07a203d415c81ef06a21014226816d13aa02c437580b312d500a627b835f1202182c30280410b3600a417886b902060f6c50f82b7066203d44a14331930210b417882b514da07bc0f589cd00f60134528820d0362075c1f78b4f0f8e147441f410380520bc435c859b1202182c27b82b716920ad453680f503de108c198888502061c72198cb4909ee0cc42168b4909ee074c1c082a30ad6273401785c509861cbc5ab8888820727341c0402986be240430584f7008200a44c08431020610ec3dc8a9505460a840e982dd0e3a103e1e880f505720adc05881eb058b05ac18f41039202182c014884906be260427b84310ed6166c2e28729126e11dc2a28b1f06a2178c22684050e3a074c26482a302f62a52014c59b085a1b4c2cd84f708ee151458f802900160f4407a8351017f2a441fc402989ee10b423b8545163e0e941af859b1202108c2a485470bc600a40f38959086200341ed89cd040e06c40e381c3169e0fbc3e3833f09c6147455b402988a210b42cd860b0c0a13dc162894300520b0c0c187e90e9e1f44207847e8053005c228842d0b3620f43ac87e7017e25543e687d1039e040c106802914bd02fe05f83ef0b8a281c0d9872f0792186c36586b706760f72162c2a9052618ac41e82c50e161a240e983810d4e0a8c4aa833b0a4219fa315cb49085a060c2648331885a0cdc19885c50e5e2d5c50786be89930e04139891088470d7c27b8b51111a1dc421884230dca0f0c472838088ef166c2f04431838a079c0488a8e88471b940e982a3168a2aaa202c3d101ea0fe21c0c1d305460094106435f9202182c30284f700821e943c587a30f32166c1c084050f0a2d9c394872f0e6624dc35686cb0df21bbc211843108aa1e5c3a385e108aa1e5c3ca842d030a11642cd878d0e8a1e442a28b1f0f3a1e4c5a6854708ee18ac4a38abb0c620cec062804b06be13241b147938b361e343a287910f3a2d342f087950a8e10b40c28b1108fd1d1e3c9874709ee0bc435c82b5056e29b40f781eb01ea273403d879d0e3201343ca820d0362075c3cd85df89c62022218c4231202182c3cc838116ce1ccc3778729126e)))) (q (q (ReplayFast.packedGroup 6 0x1a9c31f8547049e134a0d9c9a10302236422a834d0bc6179458285790a8a1b7436c869b0d4a19a4374832708fa09cc1d781639046138427185710a5a232a091c18108aa0d341f386dd0d361ba4587817f08f6150c09182ff1579048e34086a50bc627042f283270b4615241b589470d6e19e40b1812304f2050414d81b30372186a55ec2fd128e2bac2a38abc95f301440c6811694d7045c4d1c187134522560d8820890f30acc44a82ba8227292c43c8aff022629ac08a80b3080603c402182b705720bc40ef81e70ffa21bc3bb88d30f8206042178ae3089a0fe420283c3066a0f5c01686c70da21b2c38089370d4a19943768327029611fc0c2827307122bec10684e115f102fe1e1857b017d2bfe5258879080603c402182b7057205b417881df03ce1ff4437877711a61c543e0804f030210bc06181170ef601f4571844d07f20f0c1eb86c70da21b2c38089370cca1bb40a5847f07122bec2bc85db15f20d542694afb8bc22d342a3878e95f315e42ed84cc95c710bc0c088350af6275243cc40301e221e4565c0c9019e0ae455fc1e70e2921e6201804310f120ce41986e5009e169c17c811702ea20d243cc0f116920adc15c8a2502da079c1358117009e014419a887900f5259e24c833f12ce12da36bc34d030210bc36b8a8291ab14dc58088690fa21d0446a8675069a2a0a53ec18114f92aee16f82a1053e043415c81a5151d0e6e24f85470c7a0e6a55ac7d111a92aae57f891e954f19340704a99869a1ef254ac4ab0cfe0cda549c1ef057203a40788959056a2d2415082a305be07140e9831f15230cdc13784de82fb06040be4a8f96920b7c2d882a10196034c54344ad885e12b24fdc0cf0e0d023615c8a251692009c086808c82ff05fc4fd4a8388aa2bba53bc28b01c11eb63db88690f5929ce45c88691071298e0bc847a94bf27b41514a5b8196034c38a493188aa0f143e887c3119a0604217833f0d9211ea415c59b1055217622a885d1262272252bc45510d21cec3a0890f0cea272445587d512ea228a525c1ef13a6100c254c1ef129213bc2544a458b362022520c8b9115628143e14a3791621eec502c455140928a619f8abe89cf0f1439d874111fa19d4581403189ce00c2512c10f13e5287e06480cf0e35286e06480cf0de1283e06480cf0e3d28263fe88a9140b0f144ea4151826a05424f9c18d0ef505b61e880f5016205b420249ed838a074c38a49df83de12ac0e282669397257415089cb053d07c625581f093b704d405849d581862b7a4e8c35d138e0eda30cc41f0c3127361ca8350939700b438a49bb809e047a4dbc1ef057526be27688d29353075c0e38714931707444c549a78232047c077805100f5268e0c6807a932317fc30088c0931b063408b821d819e086e064871484330e2c00e821b0c36086410e894691db2204476453b886209fc4d4871489b7063c3e044c18a7613020f8c1f109b5260603d887d14d925a65a4887d105125960f3898c92c3075c02f803292b70ffc2f4859292ab01dc0cb493b809e29c408d8095005a0812244c40115e203c42ca859300860fdc2448af913a524d6078888512471654484c4ef008512a626d84dd05720ad4074826f09510d2e1a58b3491f729cc38a48e58ab60d4244ec8f310f9137e1a784de913313b42a984dc912b07ac03d48918aa62b8a446c55700f522264678601117913660ef82f1057505562a984d8804f009c0aa4069804e01a2442c02714491e76013879c8333009c0cc4881804e2732004c0270011004601380108027009c0094095804e025243ec0271481210e01389ae9053009c4c8480d804e298a3f7c02713b51dee013877a8f63009c47d46af804e248a32bc027126901ee013807a8313009c0c4456b91fe12ca04cc0930132082a046c08d02ad150e23d838508f914c646984f711a114a62008ad4895b0f1406183d6875b074c1bb43ab87fe2bf21d4c4ef09ad0e9e1a683e087030f1422a8ade86ef034c153437587aa26ec2e0436d85d22ba2168c0db07cd009e44a889109ee225444883ad074e009c2b68605113217fc44e860b110a0244168859483ff07fc151430781d20ae2170c2df05410b461ff88e480a712641a689090e99009e289889106ea014c29883070a520a04444889509ee25942ff889d1086265c394893705a21fbc01389970e5e1be415e880d03de22343a6887c85a30a0427b8965108617fc44e860b110a2b0c4148869110227b40484027850213dc4b285ff113a210c4cb8729126e182c44282d107520eac103802703861abc202865680a72254170889100a61c5c44c405390860ddc1b685bf0a8613dc2b584ad0fde07541c082a303aa253457e87b1022a014a2b5c3a9075a28da1c0c4f7129a079c2b5860b0702221449d86ae895b0ddc1b685bf0a862bcc44e84f7129a15ac3058885095a08344aa82bd101a079c357804f01212556168893b95e622741d483ab080a239644087d110f912b628989970e5224dc34d83a9075606940eb82bd0d5e20340f78405111a220422a8a55069a0bc44ef83e685c3144c448837706da12b444c854310860b840e381d503ae1abc3f78895129a182c2ff8885113a265c3948937057a20344ec865791020ad41788a5485c30ddc1b6854309e60b8444a44ad91221c5c44a432185be0a7a170c2070ad6) (ReplayFast.packedGroup 6 0x2474599409592622aec38b805d119221a439e87bf085e2d5a045c36d0a6e235402e87d5114622ac41b886880bf0ffc459805f0196034c086895f0de1017e1ff889f054606c40e681d509b21f5c45880e90932138c19f82b7057212dc0fb86f9022e00cc397808b12ea2aec45c400b82260ffc525800b021a257c02f87e7109a211c4228455011a0d3404a87ae80bf0ffc02f87f9114a22cc1e2845513aa1ef406780c90dc9017e1ff805f08aa02341c481a1021e1ed450e8241114d023622a80b3141e033c064834d002a2b6427b8671085a287a02fc0b307fe227c3f9876710be286c3db808d00be290433888b480bf10bc0c0859b143a293450387290e5e1ccc2bf8701126e1b2c3778b4d07ba11fc3cd835906a62a8a005c11307fe292c00580db007e03a4076811100be2134423884f108a11541a684f7110227244c9820b041a1b6438581df03ae19a41ed884a80bf002c08983ff1496017c1f580db07fe0e240ba81a1021e21ec3b1885b02461ed2087c7d1021e09063388a40834313dc453810f88aa0f144ea87be811b13dc1b8405f82260ffc525805f114a22cc55a85310ce2234202fc00b022203b4074803f01b6044c0ba845500be0d3445383e709ee220436c899304160834334871f03be075c4c388a280bf1154088810f01da03a401f80db13921b5436c892f11fa19a439e886916020c2c03d808d0d720ad40ef81a10fa20f144c38241002a236c46482e300be258430c81568483220410686710e36075c46641a189c213d427b868b11910236076803f01b611544e4892f0e7a21a4580830b00f601f436a86f70dba1a941e2811105e20ac44d285e50b4616942a481a1041609cc440824105c60d340468327083e05e423c83b10f0906864d285790b3213842c784f509ee2324120833f09660b8c4964175822203b4074803f07fe227c0ac81870d721bc44148a51034205d410641a18fae06c40eb88b1116a1264271833f096e1be439789750ce222e20c3c03f0562082c0bac8811169056627b88b48017044c1ff8a4b00162134423884508aa0d3454186d9125e19a439e82b9056e077c17883db145a212c598894c812b030c56d403393e6045a005c11307fe292c01982b705e2056400587f9114a22cc1a387bc8017056415b82f10572002c1ff8389030e068408b81750129068617881eb055203ec02881fd00f60d8c186887b0ec6216c3da817f00b9061e1ff815907120adc17882b900161edc0c081a1022e02563bd809500fa061a0d0c3ff056e0bc415c81eb00160014022805103ee07f403d830d02d6017405885a7050e162c1e1874903410e263f987f10f52115436b4187830e083427b8371114e115457187be86e30ffc45a418787fe06c40fc818708aa0d8c3da89cf114e2ccc480436388aa1f4457188711481061e44f876710be1edc57180c3085e061c1ee83d70676160c2bd829b0cf62bea0c3c6c70da21b2c49b86810cca1bb414d814b08fe15f41c48afa82b30adc17882b903d60274005800507fe0aa407d8af9030e01ec08b8159061a04c402281f703fa017405885a70b160f0c2c8874906c61fe4433888b114a22cc143885d08aa21a407087430e76139c32786990c7a1fac28082ca86c701741ff8363050e1fcc3f887fb0fa218143ff43638b4e068422a88690e8219d41d341a1913e22c424c84e3067e18f449086ab0e761b1c1b184750bc500ce089895f07fe292c0d08371009e00cc1f5c7f9114a22cc50287bc86e31c1c378871f140a1b6a019c1a1022e00cc15b808b82ce255418f4033822e0684089895f07fe292c15c8b49056e1dec1788095011600cc38386f10e3e1b6c1a3c45515c500ce17883ff07d600cc10684f509ee0d1c1b8837307a612bc2c685b1116a24c445343eb87fe06c40eb81f90ede20cc1f587f10f52138c1e2842f12cd0fae22a8175146e229c3da84e30e0a273c2a28b3307d528de22a893115c621c633887be90671fdc51b88a28edf0ffc44f87f30f6e22c4271833f13d6126443841a18226257c1ff8a4b14be01742d382f915561fe43b788671116229445986e5050e0f1442e845510d2005c41987430e7610ac21086990c7a0b3416585010342028c47b4aab8226297c02e895f07fe2aac02786f10e3e2af6434834d0e8219d45414aab944a045a535c1eb0409297e57c899d056e0c345a4807a94b3220410649a18196034c38e41138226230a0b6c0cf02d9061e57c8186837324dc0dc416d81921c72089c11302da03a40868a5e904707140e9871e8cf30a8c26cc1c503a61bc20b6c113149605b223eca5b0545109633e88de87970db43e888de82db010c201895f14b605b452f42798542257406580d30de1093e3e188cd15be075447a4113822621420dcc69b0e020f842bd857f0bc6136426741b3809e033c5354187830e01ea089c1131151048e1a6845507ce24bc39e812282ff060422a834d0b4e0be44348287106a1d0c3a0873f0866109435286990cea1bbc3348327059a0f9c1f0817f024a028c2bf81b882c7060422a834d0eee224c15480fb133a06cc3a187410e7e1a9433a86ef0cd20f9c1e583e102fe11f42a1857f079a0ebc0b1832705fe2aaa0b1c8d9069a1de43bb886f11260aa407d82730372056403d8051049e15140b1424f869a1c1426984e114b106e607086490c9a)) (q (ReplayFast.packedGroup 6 0x1401981750b2900ce4708027800a00cc0138afd15e21654021859309ee0d64427860f119216fc1b68b4109ee22d43df853116661154217893916ae1bb2013c85100660014046803d009e01440ac835303de20a415c8959004e03a403d89df152105660468051006600140d080cb01d205620d0c005011a010c1ac803311860144027803d0342234c1e6871503ce009a0d0c04f0de2257c0858678811b00cc002808d0482230a0c3c1d509e6057e15180d30e910236461800500860d645a48033011a236204fc1e70d72129c13382cf035d02360af808d013e27b4106415f819603a408d409f91020a0c076877b1615023646984f309c2232c45b8455011a057c05980cb030e036c07683631102027a0c3c2b912be077c3a3871e82bf059408d888101b603a41b1809f83be08140d8866b1045023606981d302ca046c44080db06e20812019c005055200cc57e8af1011a213441e87590fce212c422815f008a010c1ac809f108d057e5788935108e211457e884b109a213c33581b1037604443e6409f869a138c07d83c5067e19ac1b081b7037e1aa4355869b11fa28ec1f083d902be027c10f408d800a00cc578808d02c7017c2ca411189ee2612046c005011a1fe40b1804f00a2010c1ac81110711058e04680331692001449a87f10fe62bf43fb87f90ff60e2433584f7079606c40768a588247077c045408d806600140468935144616540d088b4811b023402780510223001408880331692048c06d80e901da01ec185805d05f2061c185805d05f2169c0f58afd12a613dc13e820702c6217452b81c30e3d058e45988b1113e1bc445c81c3104e14743eb412392be048c0acc77b0231048e0648122811b00140198b4902220f2c07680db07d62bf41f1807b031a047c0678159011a1b940f3817f11a1023622a80b3011a058c0f386b901161b74497817f05e21f6c340873d119206ec14d43e383d60c2c02e82f902fe061e45a845510d221743a083e3114905fe27b817e82b303b450d86b902b2061a1e5c3eb0236257c0678123943602343724033918600cc002877911be0f9c1e58123116d0f9e08888b70246237a1f1c67502c5048e3e888a8806721441f1800502462d241e588b708aa00ca14dc9c105350f8e002812316920f2c0f782b9116e036c07488a908aa07bc1e283e3125e1cf44348b01004e24cc028818d0a8a047c26f80cf07dd0f2e0f780f106b227644db895f12760cca0bfc8810415058e1a683e68247001415480fb00860d643fe8163024622da0b1c163000a010c1ac8b490ffa234c45b88a9079a19ac18585b105c623640d881bb0cc622043ee807b0a6a1c920b1c3cb000a010c1ac88b70ffa0aa407d81238246224c437877711a62c040bf87c08247224c437877711a61f0409180db02c50fae07480c902350f2e465800511b2010c1ac83cb11a622dc1e6c8a9157a2c021e5c2e309e60c2c2d88b490cc601ec4408051031a264c106811d03ae03a4543437183be0d8a168c7b515322a0a0dcc69b05a206e21b1c987069a2bda1acc0f111090d4e078808f110a13541a3c0cb01a60cca120c353116e115445483470f82060421783c508f61ba434d893707c621a406d8b01056e09041788a5511bd0d4e078808f09aa296a1a3c0d10796023c45b4241951e0b7c2d8829f001e001c25581a70482163416b841b07a50906078888509aa0cca0fec7e510d21fca0b6c2db0fbd044e2a188e9128d044607880431109023e078811b0232023c3bd403394121f02005c451151900165258005118e235c00588bb022605b440080330196034c0868110806705b440088ad078a0a8c0d881d5119e138c4b38033085e1f120b6c855069a22b415480fb02da1f14019810d019e0324088c95f0d7500ce1a688ad0066036c0888a3b0daa1b6437b866902ea07f4467849909c60cfc4c384b703be22520fec0ed01d21dfc4b286bb03ae083444088dc82eb13dc46e416d878a0604061842f13aa0f5c22784570d8e1b44365869b0cca1cbc51d81450146237407084f70ce21924471865512de04ba019c95f069a22b43bf8af90066011402786bb0572077c0f581f703fa01ec09880b10b161d2446784e3067e261c576836082270014470410f879a027c1f2408b8386081413d827f00f5002e1ff88e0800b292c08983ff001622fc45788a10116257c00282b903be02544d082a2812b06c40ea88bd0932138c19f896d130d0016089800b149622fc045895f07fe22bc45087f5000a02cc0b6805f012a1ee2002c1130016228452588bf01160ffc45780050f72030c02f8095948a231433888c081170ffc457834d11421dac06d80e901da044451d86d90cd2017c04588811181022e4c9820b041a1c740ef81d7130e22f202fc4f711810016089800b11420ffc45783c50ed6292c45f8af90116001451282b9056e045c0ef81eb03fa07dc03d830d026220bc05885a7050e162c3a488bd0932017c4c3408b92be002c38e804f0065017e33485848017044c525800b00be022c427884512021f44598408b88aa043c1518095038a07340e981d5114a1b94045893101d21ef455d82b7030210bc02e82f11631043e5a480cb01a2034c08682b712be0bc438f8a870db6166453e409588aa0a8c0e681d50116025441187b511460d3427180e90302229c0dc89010dd2) (q (ReplayFast.packedGroup 6 0x2084180896f147a158c394872f0e761a4436586f90bc20c0c4e182cd06e20f544f284ff025a15fc14c86590972146c30f4027804e01a43854279809e073c088884e848b214c3e681bb0a3a25d4107c2d10e5d07f642983ff01c71f4442340c7808e0564002824503fa0bec171820f0b3610b4063818102fa1f444df844d0746116413c87290e6a1cbc39989370d4a1bbc57e883f0bc20c9c23f808704a20b3c3a780e30456087a167c95d075a165427b801481c710b436587cf0b361d3c3e387f7060a279c19f851d016e030416881b50c2d031e02382e3041e0b3c1718005008e05641228afd0686031c07187f70fda083c216859b03fa0bec1c4805d067e0a345268a3d0ac61ca439782410dd61cec34886cb08b217844e182cd04aa13fc3a7818506530ca418280a115350e26561802700d21c1c02781cf02221fea063c0c706871ea44ae83ad12ae1b6a063c34315fa083c21680fb149a1cbc574842d0d961f3c3a787f7067e279428e83d505a20f2400f81b5018d0d0e3e3895d075a2aca171c04702b2001412282bd03fb00140fe881d000a10b4526872f0d962bf440a833f07aa0f0c171844d04810b8e49183f085a31be43658ae707a909161ff81fd048a0af4167c7d104f309e43f94245857a083e3ff895d075a255c38d41fd903a1f444084159800a05620dbc0eb13d905660ac8850828f051c3f34159817e206a089c7c10ffa038e0e68510817f106c473404782b202fc422804701c6044c4a988a682270bec43d885b0ec60ffc44f8455057a1fc417482df05ce1ed402e87d50302169c146886912561d0c3a0827704ea1a6437789c3059a085c092811281c7056405f8845046e0af43f840bf817e011c38b884e817f02fc0ac82fb008e038c15e81b712a62bc40fe87fb0342115445a41fd92a60bec15e82eb0ff62bf402181a105be113402e83f107ee0f0c01f8b5b054602cc14685a711a2232424c844913cd06de17d82bd07fe06dc0d084550e2e22d2071c04702b202fc0fe8953057a1efc17480e283fb0ffc15e81fd05d20b7c3db87ad0e8219d416887550f7d07f63d487f305c607f43a0867515060d343fc87550ff502fe0ac82fb008e02fc4ae8957075a0ccc10786db0342113422a86f107fe0fdc1f8829f007e2d6a107c95712ba2cdc38b8014817f056402380bf057a038c0dbc42f027e0ffc4a483890fe61fe41e281b700621bac51487f6817f056402380bf12a60fac3fd40e392a61fea05fc2fb07fe252415e87a90fe602fc2cc89a50e8219d4541834d0ff213bc3f740bf848a1fea023c8a9008e2142044c3c307e1011e05f8159000a0f2c3bc83ef08361f0416f82e706362c043ee85a7085e060417d8835089a115445b883f13da02243418046811327b43bb886f1126197434f832704ee09d435f87150546066c0598902808f10bc2d382fb030220d422a845908a20a343bb886f112603ec3488937059a270c2f08127041e084410982170a8a0b3c0ef82af01c6192432686a70c2e18fc02d83430182011c13b83b310c20222167c455116e11343bb886f059e0c9c35186ef0f3611fa167c273040a081c13888d900a201ec27682ce8797239c0ac437788b2298a1acc47f04a2087a05fc0bf115108de4ae89570e3e208c1bb40bf817e21420a3c95d12ae0eb438540bf87ce02fc3fe82e7083502fe0ac82fb0ef2239c3ee83ef0f820604217841b05be2c042d380bf0c2a20d205fc41b05be2c0414685a707de1f0421781810eee21bc17d80fb11b20fd4465833f06b211640a38115017e077c21582af07960c9c34f86a30d2208da1e5c777112609cc13b8275041a1874276864b11a60f2c24c83d50893244c322442b8d0a1a1c34982378dde270c23f8211042e1e6a05fc205041209cc44084ed064e03bc46980430d3e126449b80bf1241051e0d889ed053a0f4407580b102420b3434a86970d221b2c37c86290d3e0f540a383270afe08dc25c441b92ba296c15043f583aa13cc29c847c87df0ba4068899b13da0a9a05cc0b915510fae15e815887cf05640ccc2bd10a105660028805101e0fac0ac87e307ce2ca401983ef07fe068422a881082b30fac002880502b21f241f7880f07fe25244088a050f56066440a81bb07e906664078031102e0d3440c8a83033224bc171873d16790fd619f88190eaa205c24c834d09c612dc5af8a8282b30fac002815907df254c40c42eb87a203ac2ca890907e9056640788051016201c3a983ff102211541e289d50f560bac0ac881507de01742d3828710d21cec27388fd0c7a10ac21089e9018a02e438643ef85d616c43b2881882b313d40ac858713150fae002881a822b045415143e785be257417086bf01961c421f1c1c512290f3621d85370f7106862178181106a15ec0d043cb878a0f24071437181721db21acc83508f615ec364435385c20b4c14f80cb01a6069c38842cf80860a6e07783f684cf034408c42458c0a11242e985d10886149c3b042418b362cfc2cd8994833318140cc421f810e19da0e1c1c9048906de22a8938804f0324013414182820f520ccc4f1033106862d38adf00ba02cc17041758f561ed43e187b705f626620acc8190a5a18142e840318eaa00c2013c0eb004d031e0008647018d02360d884b6807b1b342bc856a80670bec17c8802804f0f444ed4005804e) (ReplayFast.packedGroup 6 0x232201bc03701c9093e0808183085a166c17882f9056e2c042e280db0e6a1cbc399862d0d961bbc23f835b020e02cc05e82a105ba02443df42458b3615d42bb85450a262c9c2f04211800a0592107c3d101ea0fca0b1c029004e00143fe816305e20bec17c83250f42224c437877711be206c580859b085a03fc2878a4d116e1774394872f0e6629b415a86b906161c0436586ef101a077c0f788fb016a11fc03e88d3002e247c30d84a109a60d5426641638c1a058c0ba8183112621bc3bb88df0b3610b441a8a4d08b2236439487350e6624dc35286ef0bc20c9c23f854504e609d413b83af0016031c2ba4175800a1e820b1c1750306224c3bb88df0b3610b441a845902c505d600287a30f0610b41208459039a05d40c08a0b0f0105d6216859b0e8a1e440b1ca4d0e521cd439989370d4a1bbc2f08359064d031e27988ca801710b42cd800b08fe031c4a3851502b30cfc10785c0818f146c0ba8a2e805300a406387171181031e461802982c605640028183018e0ba417382df042201742d382f9049202f42178835089a0e8c22a81010052024405d877310d622d402188d1080a097c15180d7004a093c104820d03be09cc1228326849f138427a824f1191097e0e981c50029093e3ab89e680531f5c01487da84930ba438b87be8423058c06382df05ce0ba40ac8183000a1f0405e842f0582206c33e8b010fba169c41a844d08aa22dc46c8211053a038c4658249004a035c4ec840503de010a124c7790eee21bc449821f03be07bc4698245064e09cc1068409008613841f883c312cd09162d3869f0d4224dc0d1865f169a240c02b814a843f2564440820484230a8c0e981c513da23ec07a83d113b202c413582c4818f05640b1800504220404150829f005a087c09f80d7014e0adc17881a1089a115404880bb018e22d210fc2a1053e00b44ae8717043e005211bc0cd01aa005210fc0cd0f7d085e22c8377106a1bac47e8a128423058c10882f105f22c045a182e10152272a108c1590306058c108889310de1ddc3e080bd085e0b0440d862513960a7c3ee809d03aa232c1c088b713b2077c0f788d30932085c3a1873b0e821cfc352866511fa1bbc193814b07ae0ddc13a827700b208bc2c1863b0c72185a10bc42f042e0c9c35086a30cbe23f4377814b07ba284c49c838b00ae2bea10bc42f04ee085c37986eb0cca23f40a583dd14260e2c57d8834842f24e422680c68423058c0fec99b139505d61c1838705a1058e013800502c6059604887fa82c7009c3fe4159800a04b602f87a081c714b427284f3098600bc06b80c780861012013c005004e031a06fc6350d89031e3c58293163a02444284027804e0b0c04ac00500bf02443cf4027800a0b0c3d04005804e2384002880100be238c45688c7085a025439786cb018e22ec1e28a1507aa02cc15181d5144103760688a42812b10b42e285c90b42144c41d8ac30d7e1f8428e88cf03aa092425e82a280d30594440405f804e27dc01388e0800b001401384c9103d00c627786b2804f009c01888c510920014461812d0fea031c457816310260bec2cd88a100d21ca449b85e10a8a1cbc36583c51292017c45f84ef09ae125c2518641117a0a3419f882f079a0f52034c069149a10ec3dc87d901a225d448688bc80bf0d3426288a1078a204c34d8a3b00be0aac1568921028e025424b83991179001e00380e28063009c01880df12a62302018c027000a204c06f83ff129222bc09687f501ba20bc01888bd11420f142d3828d0b7e051c45f8b4115c1051e1a684e3093218f42ac870316b900c627a81d5006214e407189770e3904b6002802710260af442440e389ea097a06fc0271185037616f806992ba255c35f871c808f25ec47387e2804f009c4228005101e0bec02388ab115201a43f880c7113e295439d890f046e20ac3da80d105ca1f544ba890d114501a60138845000a25e2013c04700d2009c42987d1018e211a013c069004e011c00280e305f6051c063834f01ba166c21687d1149a1d9c43f87f304821ca4397873308a2116434889370d961bbc0c280df0b3610b45268729126e17842a287330dde1cbc37c87350d4a11643e8887f10be1d9c0c0832708fe09443cd821f0a3213f42a388b30d7e0ea425584a311621bc419f80cb16c5037e17d85e102ea0b7402e828d13860b3412a84ff0651037607180c70ffe22e41e28455112e21cc17d815900ba29cc2d3828d10ba285c3a184e701ba037c34c842f0842270c1668501025a196c3f54159878a115429b89310962093a0a3c04700d20af4071c005103a1f4440880c787fe164c2ca84f70c1d01a60138047000a183442888df085a293439986ef06ee166c394893714561cd4352881b05f61784034822b018e0604193847f04a21ddc10f40c791ce0b943e04069885a293439489370b360bec2f08545145a1cbc36587cf0e661bbc39a86a511ce01a40c0832708fe1ddc1398087075e0ec446c8afb135e15d2034c42d149a1ca449b82fb145a114439986ef06ee166c515872f0d961a443bb87dd0f82061416e8b01051a270c1668211042e0ca2013c0c7028e011c063885301c6011c0ac80c703fa214c57e884b004e26fc39786cb13d5009e06387af008e0564002880503fa2bf4425828510a610b42cd883d10820cfc1228279004e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c01b802f05e204b415a82f100ae275c45b82b30016077c0f381ef03d61abc46f88d301b202cc04a80cf03ee00b408e80e90e29033e03c88cb0566033c41440d983de234c1a682b303d61abc0f381df127a1c54027811701b628ec41486d90cd20f6c46581d7019f2364304852d1209025608682b680f3138c3a340578016100456a87d311b500be01382fb001600bc01bc2bf10361f4c40c40338362073c0eb88d30fba232c4ba851d0ca6121a017c027025a00bc17889d7116e0f14159859b05fe0bf417d800b00660ad40f381ef03d61abc49e8715002e013c08b80db105200dc03e886f0eee224c469891f069a1c8451d85590daa127c48789970b8a0e34416403785e200da017c2f10016100401782b7056a03a40d28057005a025202bc7d3002900ce4eb88b7056a0f14059859b00ae0324019405783ce0f14059859b0e2a033c019ca0708761f02017c2f100161004019809505f2017417882b701da03a415a82b3005e042420085bf019e00ac1cb826500f61f4c57e8057158a09fc1258a3f077614fa02bc37d0b722972019c2f10016100404a82f1056a077c15b80e901e2002c20082b30b7e02cc01982ef01b21f4c4148afd03de294427088b50a62166c40487470f7500ce17882b701d2033c017c7d30d720052013c2fb05e200bc01380330f0e207416f85b106a5009e017802704560be4178800b00ae038c0948957159e255c15982a1005a03440e2871b06f60de42d88b4305a604ec03c822282530bc415982f9053a04a456780e9057607dc0f5821082530a7415982df038a074c10b871a81c71e243d182e105be16c45a1802d05a602a40d3871880af00bc17c8057053e0bc417c80e305461afc06586b91049038e16f82a301a6032c35c871a814b0d3451d8ad109a1015e3c483210f4500be013832305f6002c2cd812d005e00cc3a9880b100e02940d881d507c6205404e80cb12ea147439a823d0ce6015411d80570f560b740c7815080af166c17f82fd0876016402d8057123e186c24e8215033e251c1e38928814b0c9415182fb100e202c3a9859b05fe0bf400584730166034406980cb0f561c4421d819b0b8a1ca439a872f126e1994365814b028a292402c805b00ae247c321861b0dce0f2409480a5128e117c5408928805f04b40b180e30542255c068802f12ba0682071c12d02c60a9c07180d1025d058e09682ff05fa0bec178800b02da058a10bc0e9057626740fb82118d5e045a0b6c29d02da0a4c01b41a183a61b6a01bc893006d05b6200809482c704b42df80270456058c176816581a20a8a0b1c12d05ba038c151812f85e20acc06980cb0db6079c15b80ed0216081444087be81c704b401782a2812b0acc41480510326047a01bc2b30eee0b1c414868d00fa18fa017c59b0876171439786cb05e202cc06980cb14920adc07886b90de100a620883c9025d009e17c8027005200bc01b883905ce1f2a01bc2df02d900a63c186250f45009e17d82f9004e00dc014803305b61f22014c2f905e200a43e581cd0546032c15980d3104a079c15b80ed0216022a014c2f105b60b743d3859b056e03a404a80290545025607887d700bf02cc40440378f120b6c3c14027804e00be14f8957005307340e281d30d61009e17c878915861e0a005c00b0bb2001446180911181002e2ec8027000a002c0b287fc801700a400585d9000a08440178037030606c446f82c1046a21bc3bb88931036169c31282a3053e1f7405982e90f8210bc10b8835089a115445b88d901c6232c0de81b500be0c9c35088fd06bd017e13a82770c76240c30b86610d9602d201bc037005f058c1088029001606c42ec8005012a017c01780910ee500be080829f0492068402e82a30b4e10bc1748455089a024405d886b116a2344021840501ae00bc1228241119109164a684f50b9a130a120cb5711de1cf41da83b115f502562ec809482c700a400581b10bb200140b142118052002c2ec800504220be40d8823591be0c84580421185f2176402e81b102c70a7c16f8ac10b22024430740298bb2009c01487fd0bb2009c014821081ff1d743e040298bb216fc014860d001603fc21682410582206c3bb886f0306166c0d882a3016629344b5872f0d421944375873b0d9611fc1d78a8902c60c9c139808711b2091457d817589da14c20b1c2f1056e036c0b140ff805200de2ec8174805310b42cd800b03621764002802903060b0407f82410746116412782a3016629344b58a070e5e1a8432886eb0e760f24365832708fe17841288087006e058e1ad8106805310b400581b10bb200143a2878d149a1ccc377818504821144014805d11ea10b45268729126e166c17c85e108a21ccc37781850e5e1b2c3488a1507ba160c19d89c315f6095427f854a805310b452687330dde0ddc39786cb0e6a199435287910e8a06c416482a3053e02cc16d82dd142a1e0c3c083c903021ce4097814b0cb208d431f82fd064d002e2ec80290016001402f816283970b9414f82a1133600b40e485bc80bf024446d400b8bb2058c002800b00bd03965a482a303ba072c20785bc801710b42cd85d902c6009c10880050582060c07f82410746116412785c50e521cd43978733126e1a9431686cb0dde178419387cf016a11fc128808706b600dc08380b3054602440ea87730016) (ReplayFast.packedGroup 6 0x166c0b1805f02da2a5c574409d8086002c20085950a62002c2008afd15aa0bac3e982cf1032236c464859b0932017c3ed8a97158624945808729051a24dc49085e3078629ba02fc9750a3a1cbc37c874c80971f4c45a4019825a00640058b0d169207bc15c80f101d203b41a788d9008b13b447681f1009e1c5200cc05f025a002c2ec804304221ff4469801911be031402580a3116e0d3402285a701be2c0435486c70dea02e41a683c50ef2002c18581130d5e04a2022c05f0ffa04b4013813711960d341e2800b013a1aa436380e106c20f6402280b30186136c08f4137826e1b1c37a80b8826f12641a683c505521c0449b892104460f6c5a682890c9a19bc0f1404b80be002c09683fd116e0d341e288df112621bc3fe84730096168c2d280df0d521b1c37a80b902260d741ec83d501860e1421e41139196237c070800a81bf15e438081130371031646984e109c6232c46c86090a5a037c3d88a3106920dcc1dc82628097017c005812d07fa22dc1a683c50ffa009c239809d0d521b1c37a80b9119603841ae89c706c20f641ea80c5070a012c31986c3076d038619c88d901bf1824279852d0f6212ea05cc499067e18ac4f4409d869a1a6c49b8a3b0bc2236406d85450c1200cc46584f30a5a15b43d88a3109760ee41a440338e0228341ed401984221ddc44988d300be1ff4005812d0086006405188b711b2166c06f88cb09e60d341e28027013a03843638729124a265c2e287c10a2610dc213818f0066130c19c8a3507b202e405980c5065e046406d85588067063c01940e1869a0f142cd87790ffa002c34d89371476178406d84c70572257c49081eb052e1abc4048a710232086c3e0409d8422234c005812d0086006405188b7069a0f142cd80e102c61f040c7809d0d521b1c094c3610c4e0f6204ec3c50b3604b434d809d147610dc06d8a47140d038610888d300be1ff4005812d0086006405188b711b2166c06f88cb09e60d3419c833b013a1ca449289970f82144c0c784c3006700cc0e3821b04790276449886f0ef204b4154802700161a6c49b81b91476178422d845d01b6151c15c895f0d4e07ac32486af01c229c404e871481bf0cfc09b40a38ef203c44f782b912be0f4419a81eb0d5e29c200cc21111a604a443787771126017c3fe800b025a0ff445b88d909e60d341e2859b0552009c00c80a30d8e1ca449289970b8a1f042898437084e063c10a823d09860ce41ec8a35017203141cd832f0d4e19042ac86490e7a258c58340a380be002c09683fd116e0d341e287fd0b36224c43782a9004e1a4434d893701c628ec2f0845b08ba151c26380a31242085c14589b901c210dc31140198422234c094886f1126002c09683fd116e2364279834d078a166c2398235124a265c2e287c10a2610dc213818f042a08f4261833904821aa4363835d138e0d841ec83b70032037c0254241825a0aa4013869b126e06e451d85e108ba036c2a3895f022e1a9c02786490e2a0274070423d8066071c38a80e9022e07dc15c423580be002c09683fd116e0d341e2859b0eee21bc01387290e5e1a4434d893703721ab43658a3b169a178422d845d0a8e028c4e383d5086e1e4a051c0db0ffa224c3bb886f05520d0419d86a70d6e19243908b0701c2202405187c1059a085452f8b008253017c005812d07fa22dc1a687fd0b36224c437847311961264271833f0252158c28a851b0d4e192436082230d522742111c3c505521a6c0dc89211476117453b42178e521cbc49086cb146908560868aca842304b400584010fa62b5424488db001604b43e988d100be002c09681a10fa61004464859b067e1fec45a81378cd60a6409b41a5819227ea09bc295122d017e096805f026d061e2c384ab0d7e2a1a09bc00b026e0d3c0c384230343100457e41878bb204dc0d088d3119607bc19f82b50572256407489ed030e237c549832113be296a0c3c9ed116e0f143bc85d90b36058c0c387c1152a0a9c16e840b09bd0686200819f8b2a2bc429841878166034440487c082db23243df833f02c710ec5568924826f0ff4078808f026e257c1a341518c1216642d38b0105be16bc2e8843f162d04de1fe80f1011e27bc5a4895f01a6032c19a41138bb6132a02fc11300be0a4c09682a90016237c163836d0d121a3420d87c10cde0b7c58085a702a222dc097813682a30ff4078808f12be296a09bc8cb067e138c24c889310de0f141a68137054606c425b89670dea10e4214870115461a9a09bc0b314b627a403c819b0d8e078c49b8b4c822704b402f8113025f075415188d914b6129c0c341138b36017c149812d0552009c00588cb058e1a3c097892512ea1f043ee82e5022504be449886f098a010c2cd87290e5e24dc37c8a2d0bc21d3422685470a3604bc1b5845b116d04be1fe8a648253170c39786f90e9a232a02fc293025a0aa4013800b080227742ca8ad50c16122457e8909058e1a2446d800b13ba182c45a83c5111e21ac464805f067e1b1c394856307aa2c4c21b86a680bf166c4ee860b08021a6c49b8a2d089a299445a834d00be28ec0c980db0ef5017e1a68a3b01b6099c08c805f0f7d038e1e283a681b3294c18f40cf8a5a1ec44c4409592ea1ca434d893714760d2c2f0405789de2bc409b8656806f109c2e2402f8c161d42013c00b05f6)) (q (ReplayFast.packedGroup 6 0x5140ad82b701b6050c4e4405f827e08ac178805f133e0ad405480cd05b205a4056813b083217cc4c88940819b143456240a982620502016c2b3019a054416a82d305420ad405481ab158a0dec016829e82a30b743e280410f81048e1608101103503362db85b90b76048c3bf881f0f8a12d406686b901aa0dba0a3c5f3089a27220a1c46114761b8419586a68283230c53488b6826f25044d588b6825304a445a4131932217c202fc8bb118e237402f88e0825f16dc46388dd14222382094caf3116d048e2db8b470f89044e00c80fb1586042e3f080410fb904264b586eb129503f630089aa806f167c01b40f78a42146435e40f3884e0f1c50340198032002c4544019803203cc07d809081e7002c45340eb81e203665338042800300045534045808a234a00cc0d9003222a206cc0d90016176400287d3114d039e200800481c3073415140d980161e5201dc0d303ba0a8a01cc03b0072133a06bc2c30ff9031617481fc814f00240098a86814712a4578409589c6259a003c1d7000d02365a4821e8007000c49d405389c6014a045c00303650036006808a80d30b6c0e1405f87f6150202ec0d1034900fe01f80f700f5015e2748a78809310dc28d85c08067141c2574027878a0cfc24c8033004e02cc37a808d054500ce1e289e90d8e009e1a6869b144e00ca012c7bf152e257411b82a08047002422381568017006402b82c30ffa0b0440d805d0c4a1f742df877901f6002c2ec88d90c12054405180271196109417482df0f822c040bd8025054606c44f681d3004607bc15a895901b223b2011c0bd067e176446980c50932008c25b805f0dfa276448989e9116d009607d85d9009207bc0124049817a0cfc31287dd01f6176446980c50932008c02f8024804701640de8049004621b202fc33f03be017c24c88930eee21bc03486c70da21b34380866511fe27143a684b70a8e147c11c814b028610a409388f680d30cfc0ef805f11261ddc43783dd07b210e42148583079201a431087030d7a151c4e2405f893206d40d18630804b0ad415c8959014e27b44e5832105d20c7c06b8261004a081202ec0190582015c40d82c30ffa002c46f859b11b2017c0ea82a301660a7c27980fb00ba079c0f7875d00861f040bd8925087620245a287350e5e22dc1e186650d9605141ee81210672130c25f8ab90a5e14942c38ac505da0d4416c84651635017e02b801911b2237c2cd82c110360b0c3fe87791196017c27681ef056a0ae44ac82f101b6220410389ed039a27643ee8095116d037e07981310161033e35c88fa80bf015c46988df0032015c16187fd11960cfc02f809f0fb902e607d88b710ca077c07e409f839a0a7c56182e5160225443e04057803203ec02b80911639015e00c810101f6002c02b86070b2227fc270809115c2253407d88d1116a23241a6833f093203f40ef82b910ca036c1518a3b03622cea02bc01901f6002c04881010bb22d2402b81d515fa0a8c14f809f07f602cc46d88b50b3620243df82dd019a03542de405d80fe2b4a02bc5d90016006408080fb0122015c46888db1192017c19f87db1586076402e89510f7d028e0ea80ce80d30cfc24c86930dee048c165404b962e0d44023c4450b9d01160f78779057203c407480ed069e0112013c5af088a10fc1a88b170b5900660138019009604b406f804701c201a446f841b05be176418d82e70ef2002c46c84ed0c12028c05c81c513da0a7407381ed0aaa09f4138856f0a4e089a073c6af023e046402880e700f502e63bc82a309da106c17382df0196296c0c381e9035e081c2a788f08147002c03488df11b2182440d88cb067e106c16f8b01051a169c1f787c10ef20ff41a788b7078a028c4f6829d017215142f087430e761a6447e82cd028227a205cc4ed11e613740f681f70d5e2bd403d40a389da045410481e908f901a640d88cb0ef21314005833f11b213b403487c1031e034405c81190146269c07581ed04fa27b410340a38016206c465833f11b201a43e084c50172042402884ed0ef20d3c45b83c5014627b40fb8a4f09ba155403d40b98b36232c437800b07fa22dc1e280a3036207343ee89750a3a1ca439a872f0ac624dc33986f905a2178425c84370936152c55282550475028e068859b119621bc06e82a70fba0b744ba856316021ca4397828d0d2224dc3658921138617841ea849b04aa10dc2a5406989da166c3bc800b0172028c49288b70e5224dc51685e1089a151441f89ed0206296c38a804f00d20832084c18f01a2047a070c1d509d2128c0af40df8016012c586812c80970064013812d0096234c023812f01bd033e30480ce81bf1de400585d90086037c46f881b11962364062841b02a2182416f82e716021f74146811301c222dc09485e3089a0fdc41f80ef0d7e1c544f68881054604240858493040a0efc0f2807a82530cfc24c87430e761a6437b89c302471d3411984b682270ff445b80e1878a051a06fc7790016166c40d88cb067e017c3ee81cd01ba1f0449287290d0624dc2f1844d014602e445b83f7107e036c0778ac30d7e0a8c58087150216048c15740b9878a058a051c3fd02c60f1445b404b825a0064013800b0fa6012c3fd809d857a2062025c00b0fa6027402588d10016100457e800b0fa610040518ad511b5028e464833f078a) (q (ReplayFast.packedGroup 6 0x156c15a82b70f3a077c06d85450aa20d441dc857709c213cc0fc88cb0546029405c8067826e16dc033406f8bda104c1c9844a806b21f401a4047808e03ec21f846712fa17bc2b084070919011e02380b508d226b454f8317009610fc03740b594c20c3c472406f879e2244234841d0086101409c40478a66011a032c5130a3a031c393403f81f601041618023003203ec3fe87c10eee224c437806f03fa033416e82e51602042c2d0803f1186060c2168064807f006401f808588e6250201fc2c301f600fc066804100df1ff406287c0807f03ec020803f0046006407d80d70f821ddc449886f118607f40c1842d05ba0b94580810b0b42019628785c50e6a1cbc39986a50d961bbc19380b508fe09dc13a806501660a8c0d881d51196147419f82d080cb16842e2872f0d961ca434880f3140e2a242c182cd02ba16a201fc0fb0082048c16180fb0ffa1f040fe88d90f821de418a8189007e0cc403780ff088e11040a782a306a202142a883bf05060194479403f8ef211a401f898080df1de4037846b00f6101c39640af82ce0c62054c4eb11d502163bc835110fa16cc01a4083861e0ad2032c203013500fe30187790312242c01f844106a216cc032406f880e123a032c5ef0aa201c4223853c80c7237c4b588c280bf05ec05e81448047008c00c80fb004f238404888dc80470b0c013801901f6008c06685cb02460c9416082f10152018c02f80850105018e15b80db056a00642e580fb0c5e079c0328473032a018c03780a78bf62362037c06f0be61ba42268b2480c70ad40f383150032172c15988b711f629b44c081d3054600ac46c8881005a018c3364065814e230c2fe85f30be211ac07c8863015e0a8c2c681d500c902a617480a903f9033602088de815317e405440ad882e1632054c5f10ba610544a185d10a0a01c61bf8070814f26b4409805f1185020e2fc82b715ba0ad41368082810b17ec2f885f315ba164c2c884810abe173a038c011014d01be2f9844d08f624e420f86370f81013615b80f50099017e2fc805e80c717ec2b385f0805310bc0a240238032008c4f882c3005100be4f48ad701c500a6011802781f601043fe402385e2006401180290b32009c41d82f505ee0bcc40f88e1003203ec15a806f00322374017860b15ca235c2c889ff119e1384038403f8312111c485402780520bc4091859901f618bc15a8027007e01040ef88d3116e230c395842d01661714151872903aa1c044c388ca807f0adc18a85b30b6a00fc07a82b301f601b4026ca6d06a2236406789ed11020ef4031804d0546026c06a8194804f0bc409180290032008c01340838c02164428581f908d6218c151406788e60acc564894100cd009e317808315e6180456488d1116a16444a684e1004e2322041c473056a0c5435c82b3160216cc2da85bf06a223644a083b900ce22dc1e28a0101fe1f041518447031207e40fa84910bd60e52033c8d90b6a16cc1a886b9062a08a415b862f08d229b401f80f500ce033c2fa888113da272c09f8063005a0bb42af824680cf0adc18a86b90b6616d42348ac914da00fc1a8847711b21f0444083bf0322019c04d40358c0617cc2f8846b111900a601182f116020bd417b82f3005200d2038c027117500d600c881f11c20ad458085a101f600d4037c8c7030610b42e2850f0e5e1ccc36586ef00de22ec39580b3054607e45aa406f918e10b444d877d0b7e0f7c0c286430dce118c2eb856301660cfc07288ce806b0064470877f160216fc03788bb078a28043e281cb0fc2207c15a81df0c5e00d446b8b2d03aa233c28e805280df00644ff860b11b900a60118b0105e60bdc17a82f1005201b607d804080cb14242574035827e0acc35c8a87006a19fa02fc2b70be60fb42c94029960200643bb889300521f040bd80bd12e210ec39a872f0e66199436586ef02960514524812b00be230c084847f08c6020c391405f88e604da014c81b160216842df80291186060c216850f0b8a113439485f30bee1a6c30885650ad2154c2ab803791a600b415b88b701b620c2016c779019e26040e983e88053006407d802908e61de44a088d90be2156c2ab855103120d441dc8447080e1252014c47307be04da011c2f100520e8c44980231106060c01687b3017a0422016c8930046220c00c889b0b6e1d7c1b4836706ca01c4037806d05ba2b1c169802d0e961ad401b8a86805b060c36f86eb121e10b43af83a302121724059851d054a221c0d381dd150d008e00c889b0b6e0e8c1d080fd0c0221fc01187b3017a10ec56c40238b6e17c416e802d0ebe0b7442b8ac705aa0b4c09982690a1a01ec0c486b500ca2a74011869c806f03544da403581aa2ac41598a86805b16dc42b8ac70be20b4c1e98a33035a1632014c32505920bc400c80fb022608ac1608123005a02f421d805f12d6042432886eb02c211fc15b80db020e00d4042830904b2094c014886f008221da014c43b017a25ac375847f0ca2041c36a810900520d5c51d4029817a006405485210a3200a401b86e280531cd439786650d961ce450a85d714fe00a432d80f6815310ec05e85c90d9e1cbc398857b065a15fc1e386cb0a06118c544894480bf03ec00c82f1022608ac1608123005a04bc21d80bd05e2017c1e28a49168a1b3c36386d10b3a167c290869b0cca) (ReplayFast.packedGroup 6 0x19da0d7c139128d06b609c86a6835704e435e41a98272190a0d3c1390c39069609c832e832304e4481414f89e624620a3c16303060fc209cc1391125050e0ea89768273050c43d8139112e053c0a387908283064c04b81908273210409c88930032226c2fc806d13c61e4209cc87f0282069c0d28887093204e43848675035221ea0d2c1a509ea224a0d2c1a5112506a61d183a115dd069e44984e1034b19c444741419126050444d85f901ed012e2d0804a834711cc201419788e6065a0d0c47307810676239847081e7124c0794195892203ca0c9c48f01e5064624680f2831f1254079418b832603ca0c4c18b01e5061e21f80f283070ff4079417f890a03ca0bdc48b01e505de1df80f282e3120c079416d88d603ca0b4c46701e5058e23480f282c30ee4079415f888a03ca0aec60301e5056e0c780f282b3120407941578c1603ca0aac40101e5054630480f2829f007442041478b2a0e8c1d0839f07fe100443d887f01e610b41e28478828713dc44741418032210209cc3a1074a132a011c0230a4503d6074899e81e704e4461404d81e603d4026413b80a20832019c34f0065044e253811280e70cfc48b40578756001c27a804f13fa0d3c02b8073019904e609c8901118104e629589910032231a067c175019d04de1a68a3b16be1d32099c69b0e022a82054c0a9134504c6054817e825f02a4440411381520cda085c0a906f10426054837a820f02a41b74103815221f207fc0a9108501ee054807a80c702a4543405780ae018a026c04d00c500ce019806281fb249c03140f98206018a051c0a300c500c60188062800f131400340bb8176018a07bcae100c503d60f4806281e712ac03140e583de018a06bc4ef00c5035626281f2819f137403140cd89ae018a063c55300c5031626281a8817b131425740b98946018a05ac4c509f1010e2628042815b13ac03140a981521dd201ec03d07a902a6054877f00321d6a054caf30ef1029e216896e814b01444b4409f83a21302011c0230d6d021e0278b4a805b079c01640858bf625f2040c1250599018e469884d0032235c57988d080970b3439b85c2805f00bc480884e805f213c2ff804a800b21140318005010200bc42985f91299018e0318081805e068401783ab109200bc27a88470fa22cbc2c84073868a08fc10640638a52214a017c84b005e01cc42480050bb2018c4298081109a02a442740818102211c1ff8b2f0b25020621683c5127e0252031c00510920cfc2d585f9159a0ffc42383c515160f5457080630d8d00be42580b301a2032c06987af0e1601cc42489e70d8e1b3436587010cce23fc397808110a625fc01785d9000900be3e6833f0eb220f442a876916422b3427083ff108e2b84426849900f21d341a6802f0a2e147c26589c704ae1e5a040c9bf10aa2bcc427407388022cac2c9406f8b3a14542e0406790a203ec048884e80cb14740ac40638d3617e4422884d01c6113438b81fa80bf0064456801d0f490136276815480972cac0028090801b079c006404783aa13cc106403f8326001201bc3a500e6153201ac19d0c2500ce0f78898805b071c1034023837e175200ec01901f6009c07d8041003a00fc01680a7118610bc09188930eee02f40bd802301f60334308806302121a8436a86eb089a0c9c23f8087006a2c041878a7b0c5e15940194035817a25c42d08a010e521cd42c186910cca0b2c0a58177049a08bc33b403384e60b0c3fe8315006d00b600e8019010900760918779003a07bc317895910fa23642a984ed110202642ba401d807e00d409182c30ffa006400e85cb11b218944698315017a03ec01685130a5a149c58b88cb0932012c18782250066011c45b84e31431011e3bc804710f900ce2368417066200cc2c6404b8d7217cc01980ac805b189446988c3062a1de409f80fb0ba2173c16f802d062e21f4440806f0bde2a7c2a28225120e232c24c804709c60d7c45b86c7069a1572023c4090086083c1fb83f113da0ac42c5808d035e11da016c3150ef2105415b85f30be205c42a8807b009a11ba00ec8d9007e00d4461842f01f603340bd80bd00c61bac23f83af00461a84193827302121134469813f032a048c16187fd062a21bc3bc87770032011c2bb85130d9e17242c1857b078e0f241e287290e6a2abc45b86910cca00b44c0873902960c3c0ae8055003a2c0404d8081033611da023c0fb09e6232c19f8799013e1474085403591b2048c3bc80350aa618bc276889c806b1de4091803f027e0064469805f0b9600d402383bf05062c5c389804a80bf21bc44987790eee0b0c3fe8123007e02f40bd8023003203ec066843b00be144c032830f10fa2c0403e85a10b8e280c39487350e5e160c1e383c90d22199436582cb029605dc10c83dc80cb0adc06d8065078a292450186c70b321a6c0a3406588e6019c45b405f807e03ec066843b10de224c3bc877705861ff409180bd02f604fc0118019016a029418b830f10fa2204580807d077e1c9c2d0857309c213cc2a288cb09320cfc1ee8ab70da21b3448980650a36145433288ff00be052c0bb84b7024e04ac4a3801b038206740f0825a814b1de415a80a5050607d41408035053e16dc17640b581f603343bc82c30ffa048c00c8273014a0c3c43e8b010e4e2544279833f1195029623983150ef2)))) (q (q (ReplayFast.packedGroup 6 0x1f0400188a9078a0cfc015820503be03944c380790e06030c47e87fd07aa189421d88de8057214400c88e104fe25a2005c00307be214400c88e1060e03940068969031603a413f80511152068c08d80b3001600a601588ca801b003c428801911c2000c1ef802901d225a4028811d03460032007c85100322384052800e80531c540278851003223844b4853b03be03940148a5b0cfd00a6001834d07be214400c88e112d22944270804f0002003445481a3023a047c06d821d026604443e0400f801e079c29d8968803705a40c38194801b006c0c5818900f6071c0e781eb001a0064014887902060c1c35d401b80360064014811d02aa25a4470402981d203b403d800d038e073c38a81dd0d75006e00d815500520394183853a805305544548075001a000c019802911961c540748307022e077c059807880670554015c98f11b1006e13f801b131e074410684f511b1006e06480e900ea003413f801b01ca10c41058109020e042c06b8350803703240748075001a006c38a802984fe00ca00dc019003622242c9401b8006047c00c80b304fe002c4a78592801719ac03c81b112350006001800100361fdc3f8803f00a2062c01580290192047c00580b303be01e40724029800200a2019ca5100c202d404d402b800200fc0c5805100ea017400d80191002000c3f883c50fee0f7c3fd8033025e05dc24c809b09c60d3403e802b022e036c1f281370db2144c33486fa8057000c059810d005601e44af870703be0c1a03ec18b00a2026c08f8115029a063a02ec019100200044c887fc807f25a400b402982aa1ff200dc00103a61ff2005c0ed01d20144218800d0e0d000600080ed0ffa0174027800b056200fa005c00b00ba013c3fe800101da036c00d80e50176035c03f802880371fdc00187f1069a28ec36c87fb0cd21b4c098400b8fe21ff4005801b1001017600080e90e0e079c07687fd0fe2002c400896900a200fa014c00101da03a435c8707009e00a405481eb007e1ff2014c00101da000c1ef804f023e00a40d1804f007f04c43fd4029809e047c00187f10002036c1ef81df01ca068c00180e7069a28ec36c8669130e1fdc00dc94d0bfe1fea000c2b7057203940f382f10e9e1fa40018017133e040c3f2807d00ba06043f883c5085e00042c08579094200a41ea86c70da21a44352866500360b2c1938125024e09340d381b3006b186c060819080531fa43a785790942127c01487ff09321fdc24b8339013e1f1c19d849f030200d43518697064e006c13a812b024a06ba01ac42f078a244c37783d711d2030405b81a4805310bc1e28181014e008c395817d0e66008405b844f0dde2a140dc40018572079c00b810300ba1fc42178003078a267c3f280e50e9e1fa407d82a90ffa0d3401487ff0b42029c01189290e5605f43948021051e1a6c51d829108ae0002014c7170ff5008e55680a6803716042bc82cc802f00644004003825203c406c80230252023c1ff816b007e0bc400180f107f2113400b89d9039a07ac05880b30196006445488e10f821ff44cf8181085e2c0449c86f30dd61a0433288fd1362052c00d8028802f04a4078808f07fe257c38a812901e2008c1fc804f002e00fc2268129011e0ffc0b582f1000603c44af8019115223844cf8103160226343e0818112721bac47e86f30d7e00a6454842f0eee21bc3fe80c313d6284c0618287085e1a0434c86651362052c0148127059608c401a40238252023c1ff816b000603c44af83c30b120f444e9806303be07ac072804f0d7e022c00c88a90ffa21bc3bb88e10f82267c4c180c3030210bc58083d70d8e1b4436687010d02199447f89b1029600a40d8812b024e2364097820d09c213cc4658499067e1d340dd84cd09f60e3c011408f8252274c0728139007e04f4094808f01e21dec0c680b302ce05ac001844d01d627bc1e7819d12b60f0c4548adf0f8103ae0758128827b00fc09480f1023a01444e981eb027a03920b5c03f025203c40c189d303d60394064813d80f605cc09cc04314c90326028818b023900fe4eb8128800704a4064812901e2257c09c870b009e04744eb800302ce07ac072807b008600fc2f4859310a104e609489d901ca0f4402189ef01930ffc42840b1811e060c07883d1019202c4202816b083204e44cf813c80bb1ea402e8af883bb05544c88592825304a44238019117507662798086839b274c1e881eb0191071e13d8a6a805b079c0e38a75005a0974097828101da0aec18684a5044902d60bb80b4822b0e740c741118d8e12b207fc34d14762d7c2ef40df8316062403d40af8bde17cc08180ff04de02ba01dc27704ea069a013c03b004d02b628e85c880772384056803b0fc2237408884f7022a1652056c1cd0fc200ee01d80ad13e900ee0a181d501be00ec10086ba81bf13d447040c981d2032457c80df00f5074e0aa8afc839704bc2b9413b825e04ec03d41c3824e04ac0dc41c1914e06fe4548af3108a006445640f382ee03ca0b2c1630be5055e2bb85e70ae104e620c819c815b233c46e8139107614dc3e280ad115904e60ab860511c614742d085c30e5e22b428e833f027210b40d882d0827302b40b287c4815b237419f81570c0a10bc471851d0b921e6439780ad0d9616541ea83ff13c1008e09c8022837304e447b41b38272) (ReplayFast.packedGroup 6 0x60e0801d025a0004042c05300190006000801700a6020e0cc881a80f7003c01c803f00f601b2033c067128100f61e2851d067e00f4488408180ea174a017c02f10a101ee137806300f501fe465802d119101ae2c6806b00aa02f203ec18300d20a6a03cc04d00dd016e1d8805a808b0134035403f801e01ba002c0050f4100260378587008a00fc00480cc80b7147c219805b067a0e4203bc13f032d01060a9804080eb0ba4020407381a20102038c1350081015e2fb805680df17bc02b406d8be6015a035c5f100ad01a60b6805680cf264402b40658622015a031c31300ad01662ab805680ab154402b404d818e015a024c5fb00ad011e2fc8056808b16d402b403f8b66015a01cc5b700ad00ce0168b16800b048c0194001800a0002019c10110a100c617b8080804b1ddc0168772804705a402b402190de00b4435401f828a052c02c81c2802b0b74020400f82c6015a000c8d910a2011c01f88df004600e40208049115210ec059800f1196000440d877710de006402b8021009a010c00a8b01051a16840228073116e060c0b1814707ee162c077801f162a0c6200ac025006216dc00a803305ae144c02a81210e9a052433286fe80930124023ca5b008d011627184990b420cfc21d8181014e1e642b189bd0e521ccc28a851b0d221c0437781ab13662c240c281250351003e022800f08f9006e22180408027232c08288b68023004402b802d00c50046009801102be0212009c5330023004403285ab02a201c40b4818703260504057401180ca00b40088169002614cc1a840138022056404240118b560544008817b0bde15840424011802200b4428401180260544032802d037e0074096818b032a006c008401380ca00b400985ab02a202bc0ca406582a215442d585ef0a4e1544042852702a205b40b881ca80c700644284061816603444f3804080bf10b4032405d82b6010202bc8e100a700b4003405181a626ea020c7c10f7e00b60488af309ee039c2ca402785460344016400580a2009c020805f00ce0012020c041004f03ec002c005004e17fc00340519202001a024c0230545009e00c8026801f053c007404781c2003a01cc0dd001d00ce121800e80630884007402d84560bb2012c2db001d008e0e4800e80430a04007401580d2003a003c8d9114e00e4036879f008e16fc0198991000e067c051894907fe206401888b5078a008405c80230ff6050c0ea801500ae0a7a011c0070072213c036879f01460272010c047109e232419f8021057a1fea010c42d07aa1b2c39785c9004628e40288b00800f00e40198991109e01b43cf8047085a010c003895b07fe0eac40c88c9067e0af43fd8799147a28e4375800f004a2b0c49c8b01089a02240114007807200cc4c888b5078a011c216886b005a232400383d70166008448687fa804300e40198991116a0d344358047005a001c1e2842d07ae02cc1ea802106720cec02487290d360f9406d884f00da1e7c25687bf15f225a404e4049919213d4023803900662644216884f00da1e7c43587730b8a167c2ce85a1160224343fd83710b9206e4289819b0986075c00a80f50139001e4358047006600e44c888b5005a232427a834d078a10b4036879f0d8e1b2c34d872f07ca036c2e285990b422c044cf800700921fec0a181d50402018a024c047109e00e40198991085a17142d08b01133e0272016c34d078a10b419f84e307aa1b1c36686cb0d361c0433388ff0e5e038c4e3835d0e9a01bc1c3802c8067011c01c806d0f3e21ac07b89e3129a16442c988b5119213840aa83c5069a0cfc24c842d07aa1b1c36686cb0d361c0401986670e5e038c2cc89c700de01240164047909e00e4036879f0032236c59c85910b5603dc4f1894d09c2229c45a88c9078a011c19f84990a2600cc4be86c70ee10146561800e809f02ac1f0404789321d3401986f4808b076c007403f92fe003a00bc0170ff900e646e8019005d004e0c3801182be0d42004c0130012004419940378aea0e540d0809900ee024c4c980d4800b00143c54017802e2bcc3fd4033869a1a6c380887501c5005e00b87e6803f162400f402d893200e41ed84cb04ae1e3c2a680370e1e114c0d6402b801a206a014c1750ae9007e0ae8164801f007c00787cc803f1e0c3ee801f09ee1f6a00fc7dd0b2a039c47587da801f1f7400c806d0fc1003600087a110a2002e00e88a880032364022800b11b2003400180011196214400c88e1001e25a415c805101b602340d880ff1151003e0ef88cb00061f743bb886f069a261c381870911fa1bdc33a88a9078a014c19f89e90bbe038c28f851707aa043c00f81b5081a06e2000c029000200a40f580df09e600b4428801911c225a40078051050605dc158808702ae026c4c6852f00d500a6279802d060e26a438a804f01190006279802d1602214400c88e100060f7c4b4800f00a20a0c1588047041a00040d881a3131a1f0408e811b012e02cc4548157085e144c296885911bd003e2798851003223844b482b700a20a0c07489a90419003646c87dd10a200644708003133e16dc041830f001a25a406d81df01ca0a0c00781d91195003e271834d003223841b18b590266113439485f30bf625cc46f400d90a2006447080f5157e020a005c00f00161c540278029039e013c00681c70152)) (q (ReplayFast.packedGroup 4 0x5403f801d054606c41018095006e0f0c02a800e803b003447c801b00ee0c6408b811f04d6068c0db8204803705bc0b38116802b05d4026804500de23e40b9812f00520e540d040098012014c0154013802a004c00bc017005e001c01682bd00550056029800d000a01fc0018001005e014c010802511be00ac47381c100360054580842d015a1ca4348828d0b420bcc16582130a3a012c39786cb067e279402f8563014206f4116831d02f226f200dc053017e00aa009c07513f2004404085d1003600cc0034011808e012446c400f818a1632004c2bd002d000e0018011000d000e01781c1003a04b40e080010012060c007883f07be000c0298083002e27b400983df0006060c007800700ce021c01f806d00f6016402680430631004e01c802708350026042800900a6237a004c07f000e014c033881b0106005c004843b116e00f4027834f09c2138c0348023009a03f409789cc801322dc1e2807f0a3a0174039834f00a20104027841f032a0ebc0b08013009a05d4004404f867e0f1428e803d06ea138c2cc807880831134034817f02b204bc0208b01051a16840148499069a013a014c04d00510146028811f0232036c09b804d02ea03e4067871503ee25da020c015054e010403889ec800300040174043808601f2043c18b01e5) (q (ReplayFast.packedGroup 3 0x60008019005d000601780130002000c03f800900a60034002805311be00ac0128021000e070428e85970e661bbc39786f90e6a19943948691086a060419f874d001e24741688175009a2c0422681b10072015c03180650275003e2d089bd051a0bcc16589b3006209d413b8213024e00d401d40098012002e029800b025900260e08003001227e4003801100a6003420d82df002a2c040128021002600040c0807f085e007400782a300fe06c404a83c313f20714035400f8022014c003800f025e07fc00d401d885e02cc52d806103361b44366866511fe016c3a68517003d003e0098003085e27e4006841b05be) (ReplayFast.packedGroup 1 0x5c0018007000a002c0008008800f0034003400b8d7e001e005802e800b0014003400182260002006c143000100263a48000800b13cc000400383aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487063 : (runProg 6 (evenMask 217) (s2487063,get4 s2487063 0) p2487063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h28 h30 h36 h44 h56 h58 h59 h60 h64 h84 h89 h92 h96 h100 h106 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2487063 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4033,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1009 84),Z2268,Z3296⟩,⟨⟨(R u7 Z337 7),Z4117,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1221 84),Z2462,Z3570⟩,⟨(R u28 Z558 28),Z1566,(R u37 Z2719 37),Z3784⟩,⟨Z774,Z1905,(R u57 Z2927 57),Z3939⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4050 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1054,Z2330,Z3327⟩,⟨⟨(R u1 Z392 1),(R Z4133 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u57 Z2503 57),Z3615⟩,⟨Z599,(R Z1604 u96 96),Z2773,Z3854⟩,⟨(R u1 Z830 1),(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4068 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1121,Z2359,Z3388⟩,⟨⟨Z458,(R Z4149 u56 56),Z458,Z458⟩,(R u28 Z1400 28),(R Z2592 u122 122),Z3690⟩,⟨Z659,(R u36 Z1727 36),Z2803,Z3885⟩,⟨(R Z887 u20 20),(R Z2059 u100 100),(R (R Z3179 u58 58) u64 64),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z285,Z4088,Z285,Z285⟩,(R u71 Z1163 71),Z2406,Z3454⟩,⟨⟨Z514,(R Z4166 u60 60),Z514,Z514⟩,Z1534,Z2647,Z3752⟩,⟨(R u7 Z725 7),(R (R u36 Z1842 36) u44 44),Z2888,Z3920⟩,⟨Z930,(R (R Z2191 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 Z1020 84) u92 92),(R (R Z2275 u100 100) u106 106),Z3304⟩,⟨⟨Z360,Z4121,Z360,Z360⟩,(R u57 Z1244 57),Z2471,Z3582⟩,⟨Z573,Z1579,(R u101 Z2738 101),Z3791⟩,⟨Z788,(R u37 Z1909 37),(R u121 Z2940 121),Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1075 u69 69),Z2336,Z3337⟩,⟨⟨(R u65 Z418 65),(R (R Z4137 u60 60) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1341,(R u121 Z2525 121),Z3652⟩,⟨Z606,(R u37 (R u1 Z1666 1) 37),Z2783,Z3873⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57),Z3962⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4072 u96 96),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1127,Z2375,Z3424⟩,⟨⟨Z467,(R Z4154 u56 56),Z467,Z467⟩,Z1447,Z2600,Z3708⟩,⟨(R Z677 u30 30),(R (R Z1760 u100 100) u106 106),Z2824,Z3898⟩,⟨Z895,(R u57 Z2074 57),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4000⟩⟩,⟨⟨⟨Z293,Z4094,Z293,Z293⟩,(R u71 Z1171 71),Z2414,Z3477⟩,⟨Z522,Z1545,(R u84 Z2677 84),Z3758⟩,⟨(R u71 Z742 71),(R u37 Z1880 37),Z2894,Z3924⟩,⟨(R u84 Z947 84),Z2197,Z3247,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,(R u37 Z2294 37),(R Z3316 u96 96)⟩,⟨⟨(R u71 Z366 71),(R Z4125 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),Z2485,Z3589⟩,⟨Z581,Z1594,Z2748,Z3823⟩,⟨Z799,Z1931,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4059,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1082,Z2343,Z3351⟩,⟨⟨(R Z436 u89 89),Z4141,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1384,Z2541,Z3658⟩,⟨Z626,(R u101 (R u65 Z1692 65) 101),Z2792,Z3877⟩,⟨Z864,(R u36 Z2022 36),(R u121 Z3138 121),Z3967⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4076 u60 60) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1139 7),Z2385,Z3433⟩,⟨⟨Z478,(R Z4158 u56 56),Z478,Z478⟩,(R Z1494 u89 89),(R Z2619 u59 59),Z3715⟩,⟨Z699,(R Z1814 u100 100),Z2834,Z3904⟩,⟨(R u84 Z903 84),(R u121 Z2106 121),(R Z3206 u122 122),Z4004⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4098 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1177,Z2432,Z3531⟩,⟨Z529,Z1553,Z2684,Z3763⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z2908,Z3930⟩,⟨Z958,(R Z2217 u123 123),(R Z3259 u123 123),(R Z4025 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4046 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1034,(R u101 Z2317 101),Z3321⟩,⟨⟨(R u71 Z370 71),Z4129,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1302 28),(R u57 Z2490 57),Z3596⟩,⟨(R Z595 u92 92),(R Z1600 u96 96),Z2762,Z3835⟩,⟨(R Z810 u96 96),(R u101 Z1937 101),Z3105,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1095,Z2347,Z3382⟩,⟨⟨Z450,Z4145,Z450,Z450⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2566 u58 58),Z3666⟩,⟨(R Z646 u69 69),Z1712,Z2796,Z3881⟩,⟨Z881,Z2051,(R u121 Z3149 121),Z3973⟩⟩,⟨⟨⟨Z264,Z4084,Z264,Z264⟩,(R u7 Z1149 7),Z2392,Z3446⟩,⟨⟨(R Z491 u106 106),(R (R Z4162 u56 56) u60 60),(R Z491 u106 106),(R Z491 u106 106)⟩,(R Z1499 u89 89),(R Z2642 u123 123),Z3721⟩,⟨Z705,(R u36 Z1830 36),Z2855,(R Z3909 u96 96)⟩,⟨Z907,(R (R Z2141 u44 44) u58 58),Z3211,Z4010⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4102,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1205 u20 20) u56 56),(R (R Z2456 u44 44) u64 64),Z3550⟩,⟨Z541,Z1557,(R Z2694 u100 100),Z3778⟩,⟨Z768,(R u101 Z1898 101),(R u57 Z2923 57),(R Z3934 u60 60)⟩,⟨(R u84 Z1000 84),(R Z2222 u123 123),Z3291,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1012 84),(R (R Z2270 u100 100) u106 106),Z3298⟩,⟨⟨(R u7 Z338 7),Z4118,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1227 84),Z2463,Z3572⟩,⟨(R u28 Z560 28),Z1569,Z2722,Z3786⟩,⟨Z777,(R u37 Z1906 37),(R u57 Z2928 57),Z3941⟩⟩,⟨⟨⟨Z61,Z4051,Z61,Z61⟩,(R Z1072 u69 69),Z2332,Z3328⟩,⟨⟨(R u1 Z398 1),(R Z4134 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u121 Z2516 121),Z3618⟩,⟨Z600,(R u28 Z1611 28),(R Z2776 u56 56),Z3861⟩,⟨Z833,(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4069 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1123,Z2365,Z3390⟩,⟨⟨Z459,(R Z4150 u60 60),Z459,Z459⟩,(R u28 Z1406 28),(R Z2593 u122 122),Z3691⟩,⟨(R Z673 u30 30),Z1730,Z2804,Z3886⟩,⟨(R u84 Z891 84),Z2064,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3978⟩⟩,⟨⟨⟨Z286,Z4090,Z286,Z286⟩,(R u71 Z1165 71),Z2408,Z3456⟩,⟨⟨Z515,Z4167,Z515,Z515⟩,Z1536,(R u36 Z2650 36),Z3754⟩,⟨Z728,(R (R u36 Z1844 36) u44 44),Z2889,(R Z3921 u106 106)⟩,⟨(R Z938 u20 20),(R (R Z2193 u44 44) u59 59),(R (R Z3234 u59 59) u64 64),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u84 Z1021 84) u92 92),Z2276,Z3307⟩,⟨⟨(R u71 Z362 71),Z4122,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1245 57),Z2472,Z3583⟩,⟨Z574,Z1590,(R u101 Z2740 101),Z3806⟩,⟨Z791,(R u37 Z1912 37),(R u121 Z2942 121),(R Z3945 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,Z2340,Z3338⟩,⟨⟨(R u65 Z422 65),(R Z4138 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u28 Z1344 28),(R u121 Z2529 121),Z3653⟩,⟨Z609,(R u37 (R u1 Z1672 1) 37),Z2788,Z3874⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1999 71) 101),(R u121 Z3132 121),Z3963⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4073 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1128,(R Z2377 u106 106),Z3425⟩,⟨⟨Z469,(R Z4155 u60 60),Z469,Z469⟩,(R Z1469 u30 30),(R Z2615 u59 59),Z3710⟩,⟨(R Z678 u30 30),Z1765,(R Z2829 u56 56),Z3901⟩,⟨Z899,(R u57 Z2076 57),Z3188,Z4001⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4095 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1172 71),Z2418,Z3483⟩,⟨Z523,Z1546,Z2678,Z3759⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),Z2900,Z3926⟩,⟨(R u84 Z948 84),Z2200,Z3251,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1028,(R u101 Z2304 101),Z3317⟩,⟨⟨(R u71 Z367 71),(R Z4126 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1288,Z2486,Z3591⟩,⟨Z585,Z1595,Z2753,Z3824⟩,⟨Z802,(R u101 Z1933 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3950⟩⟩,⟨⟨⟨Z87,Z4060,Z87,Z87⟩,Z1083,Z2344,Z3353⟩,⟨⟨Z440,Z4142,Z440,Z440⟩,(R (R Z1388 u89 89) u92 92),(R Z2562 u58 58),Z3661⟩,⟨Z628,(R u101 (R u65 Z1698 65) 101),Z2793,Z3878⟩,⟨Z869,Z2026,(R u121 Z3142 121),Z3969⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4077 u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1143 7),Z2386,Z3439⟩,⟨⟨Z480,(R Z4159 u60 60),Z480,Z480⟩,(R Z1495 u89 89),(R Z2620 u59 59),Z3716⟩,⟨Z701,(R u36 Z1819 36),Z2837,Z3905⟩,⟨(R u84 Z904 84),(R Z2112 u106 106),(R Z3207 u122 122),Z4006⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4099,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,Z2435,Z3534⟩,⟨Z531,Z1554,(R u84 Z2686 84),Z3764⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),Z2909,(R Z3931 u56 56)⟩,⟨Z969,(R Z2219 u123 123),(R Z3260 u123 123),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4047 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1038,(R u101 Z2320 101),Z3322⟩,⟨⟨Z386,Z4130,Z386,Z386⟩,(R (R Z1313 u30 30) u58 58),(R u57 Z2493 57),Z3610⟩,⟨(R Z596 u92 92),(R Z1601 u96 96),Z2770,Z3837⟩,⟨Z811,(R u101 Z1939 101),(R u57 Z3106 57),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1098 u30 30),Z2348,Z3384⟩,⟨⟨Z452,Z4146,Z452,Z452⟩,(R (R Z1392 u92 92) u123 123),(R Z2588 u122 122),Z3668⟩,⟨(R Z647 u69 69),(R u36 Z1723 36),Z2797,Z3882⟩,⟨Z882,Z2052,(R u121 Z3150 121),Z3974⟩⟩,⟨⟨⟨Z267,(R Z4085 u106 106),Z267,Z267⟩,Z1151,Z2394,Z3449⟩,⟨⟨Z493,(R Z4163 u56 56),Z493,Z493⟩,Z1531,(R Z2644 u123 123),Z3722⟩,⟨(R u7 Z719 7),(R u36 Z1831 36),Z2856,(R Z3910 u96 96)⟩,⟨Z908,(R Z2142 u58 58),Z3225,(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4114 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1209 84),(R (R Z2458 u44 44) u64 64),Z3563⟩,⟨Z546,Z1560,(R u37 Z2703 37),Z3780⟩,⟨Z770,(R u101 Z1899 101),(R u57 Z2924 57),Z3936⟩,⟨(R u84 Z1003 84),Z2255,Z3292,(R Z4030 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4035 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u84 Z1017 84) u92 92),(R (R Z2271 u100 100) u106 106),Z3301⟩,⟨⟨(R u7 Z341 7),Z4119,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1239 57),Z2466,Z3574⟩,⟨(R u28 Z563 28),Z1571,(R u101 Z2729 101),Z3787⟩,⟨Z778,(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3942⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1073 u69 69),Z2333,Z3331⟩,⟨⟨(R u1 Z404 1),(R Z4135 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,(R (R Z1339 u89 89) u122 122),(R u121 Z2519 121),Z3619⟩,⟨Z602,(R u28 Z1612 28),Z2780,Z3866⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57),Z3959⟩⟩,⟨⟨⟨Z141,(R (R Z4070 u96 96) u106 106),Z141,Z141⟩,Z1124,Z2369,Z3393⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,(R (R u28 (R Z1416 u20 20) 28) u60 60),Z2594,Z3696⟩,⟨(R Z675 u30 30),Z1757,Z2806,Z3895⟩,⟨(R u84 Z892 84),(R u57 Z2067 57),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3979⟩⟩,⟨⟨⟨Z287,Z4092,Z287,Z287⟩,(R u71 Z1167 71),Z2409,Z3458⟩,⟨Z519,Z1543,Z2674,Z3756⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),Z2890,(R Z3922 u106 106)⟩,⟨(R u84 Z944 84),(R (R Z2194 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z2278 37),(R Z3313 u96 96)⟩,⟨⟨(R u71 Z363 71),Z4123,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1248 57),Z2482,Z3585⟩,⟨Z576,Z1591,(R u101 Z2742 101),Z3816⟩,⟨Z795,(R u37 Z1913 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3946⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4057,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1077,Z2341,Z3339⟩,⟨⟨(R u65 Z424 65),(R Z4139 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1349 28),(R u121 Z2532 121),Z3654⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1677 1) 37),Z2790,Z3875⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121),Z3964⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4074 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1132 7),Z2382,Z3427⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,(R Z1470 u30 30),(R Z2616 u59 59),Z3712⟩,⟨Z696,(R u36 Z1773 36),(R Z2830 u56 56),Z3902⟩,⟨(R u84 Z901 84),(R u57 Z2080 57),Z3199,(R Z4002 u96 96)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4096 u56 56),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),Z2420,Z3488⟩,⟨Z525,(R Z1550 u96 96),(R u84 Z2680 84),Z3760⟩,⟨(R u71 Z746 71),(R u101 Z1889 101),Z2906,Z3928⟩,⟨(R u84 Z950 84),Z2203,Z3257,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1030,(R u101 Z2310 101),Z3318⟩,⟨⟨(R u71 Z368 71),(R Z4127 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1290 28),Z2487,Z3593⟩,⟨Z587,Z1597,Z2758,Z3830⟩,⟨(R Z807 u96 96),(R u101 Z1934 101),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4061 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1088,Z2345,Z3359⟩,⟨⟨Z444,(R Z4143 u56 56),Z444,Z444⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2563 u58 58),Z3663⟩,⟨Z631,(R u101 (R u65 Z1703 65) 101),Z2794,Z3879⟩,⟨Z871,(R u36 Z2029 36),(R u121 Z3143 121),(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z247,(R Z4078 u96 96),Z247,Z247⟩,(R u7 Z1145 7),Z2388,Z3443⟩,⟨⟨Z483,Z4160,Z483,Z483⟩,(R Z1496 u89 89),Z2632,Z3718⟩,⟨Z702,(R u36 Z1824 36),Z2839,Z3906⟩,⟨(R u84 Z905 84),(R (R Z2138 u44 44) u58 58),(R Z3209 u122 122),(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4100,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1184,Z2437,Z3542⟩,⟨Z535,Z1555,(R u84 Z2688 84),Z3775⟩,⟨Z758,(R u101 Z1895 101),Z2910,(R Z3932 u56 56)⟩,⟨(R u84 Z997 84),(R Z2220 u123 123),(R Z3262 u123 123),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1041,Z2325,Z3323⟩,⟨⟨Z387,Z4131,Z387,Z387⟩,Z1331,(R u57 Z2497 57),Z3613⟩,⟨(R Z597 u92 92),(R Z1602 u96 96),Z2771,Z3839⟩,⟨(R u1 Z817 1),(R u101 Z1940 101),(R u57 Z3110 57),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4065 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1102 u30 30),Z2353,Z3385⟩,⟨⟨Z453,Z4147,Z453,Z453⟩,(R u28 Z1395 28),(R Z2589 u122 122),Z3670⟩,⟨(R Z649 u69 69),(R u36 Z1724 36),Z2799,Z3883⟩,⟨Z883,Z2053,Z3155,Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4086 u106 106),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1158 71),Z2401,Z3451⟩,⟨⟨Z509,(R Z4164 u56 56),Z509,Z509⟩,Z1532,(R Z2645 u123 123),Z3724⟩,⟨(R u7 Z720 7),(R (R u36 Z1839 36) u44 44),Z2858,Z3914⟩,⟨Z910,(R (R Z2143 u44 44) u58 58),Z3231,(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z334,(R Z4115 u106 106),Z334,Z334⟩,(R u84 Z1215 84),(R (R Z2460 u44 44) u64 64),Z3566⟩,⟨(R u28 Z549 28),Z1562,(R u37 Z2712 37),Z3782⟩,⟨Z771,(R u101 Z1901 101),(R u57 Z2925 57),Z3937⟩,⟨(R u84 Z1006 84),Z2256,Z3293,(R Z4031 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u84 Z1018 84) u92 92),(R (R Z2273 u100 100) u106 106),Z3302⟩,⟨⟨(R u7 Z344 7),Z4120,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1242 57),Z2468,Z3578⟩,⟨(R Z568 u44 44),Z1572,(R u101 Z2732 101),Z3789⟩,⟨Z785,(R u37 Z1908 37),(R u121 Z2939 121),Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4054,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1074 u69 69),Z2335,Z3333⟩,⟨⟨(R u65 Z415 65),(R (R Z4136 u56 56) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1340 u92 92) u122 122),(R u121 Z2523 121),Z3620⟩,⟨Z605,(R (R Z1630 u30 30) u64 64),Z2781,Z3868⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57),Z3961⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4071 u96 96),(R u36 Z154 36),(R u36 Z154 36)⟩,Z1125,Z2370,Z3417⟩,⟨⟨Z461,Z4152,Z461,Z461⟩,(R (R u28 (R Z1418 u20 20) 28) u60 60),Z2595,Z3707⟩,⟨(R Z676 u30 30),(R (R Z1759 u100 100) u106 106),Z2817,Z3896⟩,⟨(R u84 Z894 84),(R u57 Z2070 57),(R (R Z3183 u30 30) u58 58),Z3999⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,(R u71 Z1169 71),Z2411,Z3467⟩,⟨Z520,Z1544,Z2675,Z3757⟩,⟨(R u71 Z739 71),(R u37 Z1879 37),Z2891,Z3923⟩,⟨(R u84 Z945 84),(R (R Z2195 u44 44) u59 59),Z3246,(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4041 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u37 Z2291 37),(R Z3314 u96 96)⟩,⟨⟨(R u71 Z365 71),(R Z4124 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1253 57),Z2484,Z3586⟩,⟨Z579,Z1592,(R u101 Z2745 101),Z3820⟩,⟨Z797,(R u37 Z1915 37),Z3095,Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4058,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1079,Z2342,Z3341⟩,⟨⟨(R u65 Z428 65),Z4140,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1367 u59 59),Z2537,Z3656⟩,⟨(R Z625 u5 5),(R u37 (R u1 Z1678 1) 37),Z2791,Z3876⟩,⟨(R Z859 u89 89),Z2011,(R u121 Z3137 121),(R Z3965 u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4075 u56 56) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u7 Z1135 7),Z2383,Z3430⟩,⟨⟨Z477,Z4157,Z477,Z477⟩,Z1475,(R Z2618 u59 59),Z3713⟩,⟨Z698,(R Z1813 u100 100),Z2833,Z3903⟩,⟨(R u84 Z902 84),(R u121 Z2102 121),(R Z3205 u122 122),Z4003⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4097 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),Z2430,Z3503⟩,⟨Z526,(R Z1552 u96 96),(R u84 Z2682 84),Z3762⟩,⟨(R u71 Z748 71),(R u101 Z1890 101),Z2907,Z3929⟩,⟨(R u84 Z952 84),Z2205,(R Z3258 u123 123),Z4024⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,Z1032,(R u101 Z2313 101),Z3319⟩,⟨⟨(R u71 Z369 71),Z4128,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1291 28),Z2488,Z3595⟩,⟨(R Z593 u92 92),Z1598,Z2760,Z3833⟩,⟨(R Z808 u96 96),(R u101 Z1936 101),(R (R Z3104 u92 92) u122 122),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4062 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1092,Z2346,Z3372⟩,⟨⟨Z447,(R Z4144 u60 60),Z447,Z447⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2565 u58 58),Z3665⟩,⟨Z635,(R u101 (R u65 Z1704 65) 101),Z2795,Z3880⟩,⟨Z873,(R Z2035 u56 56),(R u121 Z3144 121),Z3972⟩⟩,⟨⟨⟨Z261,Z4083,Z261,Z261⟩,(R u7 Z1148 7),Z2389,Z3445⟩,⟨⟨(R Z488 u106 106),Z4161,(R Z488 u106 106),(R Z488 u106 106)⟩,(R Z1498 u89 89),(R Z2641 u123 123),Z3719⟩,⟨Z704,(R u36 Z1825 36),Z2841,Z3908⟩,⟨(R u84 Z906 84),(R (R Z2140 u44 44) u58 58),(R Z3210 u122 122),Z4009⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4101,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1196,Z2444,Z3545⟩,⟨Z538,Z1556,(R u84 Z2691 84),Z3776⟩,⟨Z759,(R u101 Z1896 101),Z2911,(R Z3933 u60 60)⟩,⟨(R u84 Z999 84),(R Z2221 u123 123),(R Z3263 u123 123),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4049,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,Z2329,Z3324⟩,⟨⟨(R u1 Z389 1),(R Z4132 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u57 Z2499 57),Z3614⟩,⟨(R Z598 u92 92),(R Z1603 u96 96),Z2772,Z3840⟩,⟨(R u1 Z828 1),(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57),(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4066 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1117,Z2358,Z3386⟩,⟨⟨Z456,Z4148,Z456,Z456⟩,(R u28 Z1397 28),(R Z2591 u122 122),Z3675⟩,⟨Z652,(R u36 Z1726 36),Z2800,Z3884⟩,⟨Z884,Z2057,Z3158,(R Z3976 u56 56)⟩⟩,⟨⟨⟨Z284,Z4087,Z284,Z284⟩,(R u71 Z1161 71),Z2404,Z3452⟩,⟨⟨Z512,(R Z4165 u60 60),Z512,Z512⟩,Z1533,(R Z2646 u123 123),Z3746⟩,⟨(R u7 Z723 7),(R (R u36 Z1840 36) u44 44),Z2886,Z3919⟩,⟨Z917,Z2170,(R (R Z3232 u59 59) u64 64),Z4015⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4116,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1220 84),(R (R Z2461 u44 44) u64 64),Z3569⟩,⟨(R u28 Z552 28),Z1563,(R u37 Z2716 37),Z3783⟩,⟨Z773,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3938⟩,⟨(R u84 Z1008 84),Z2259,Z3295,Z4032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487063 ok2487063)
