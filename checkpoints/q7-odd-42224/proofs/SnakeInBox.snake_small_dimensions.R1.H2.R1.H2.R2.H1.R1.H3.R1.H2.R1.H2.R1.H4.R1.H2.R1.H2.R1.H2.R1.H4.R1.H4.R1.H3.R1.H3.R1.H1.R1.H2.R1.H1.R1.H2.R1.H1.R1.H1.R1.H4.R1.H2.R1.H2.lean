import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2480017 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123159664394326) (lf 155653) (lf 155653)) (lf 1368103) (lf 14832738445) (lf 1126035161941164210)) (node (lf 1216014783430770704) (lf 16040452267) (lf 14967087323) (lf 3260675)) (node (lf 5838659603) (lf 137451705548954) (lf 59930162520101) (lf 3309933)) (node (lf 14966841503) (lf 125907840344261) (lf 68726792478821) (lf 15436447846))) (node (node (lf 4630585349) (lf 26940786663461) (lf 12396576851988690042896) (lf 2089211)) (node (lf 3288604689) (lf 106114751766673) (lf 69825498701855) (lf 3293455)) (node (lf 101715094462613) (lf 12953575599) (lf 61029808136231) (lf 13422878792)) (node (lf 53330676293657) (lf 1646665) (lf 139104127590605) (lf 13087801408))) (node (node (lf 1368199) (lf 1400875) (lf 14430134419) (lf 69827243663455)) (node (lf 10134659219) (lf 1466531) (lf 1843297) (lf 3178801)) (node (lf 1270064574955216914) (lf 35738154827808) (lf 57731273498665) (lf 10201194520)) (node (lf 11208532131) (lf 7969930299079227113608) (lf 140203773452463) (lf 14362001475))) (node (node (lf 110512261111941) (lf 1062946280693907596) (lf 9076798002144061571222) (lf 141304359002337)) (node (lf 29138736029701) (lf 4228177943) (lf 9445746396616225063072) (lf 3244363)) (node (lf 2080595991) (lf 680003) (lf 128108474212521) (lf 117659019165736)) (node (lf 10773348927598900822020) (lf 1794243) (lf 1007699) (lf 125357748158536)))) (node (node (node (node (lf 1335429) (lf 139652339056726) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 663631) (lf 2056315)) (node (lf 1695889) (lf 1450033) (lf 14967070875) (lf 3350935)) (node (lf 118207768879251) (lf 68723839311925) (lf 468429893160960036) (lf 3309935)) (node (lf 6509830175) (lf 918844288368394372) (lf 15906726117) (lf 12080144436))) (node (node (lf 4630683653) (lf 57727112241161) (lf 14027432081) (lf 8389607532)) (node (lf 10805715085) (lf 12953460905) (lf 105784551419033653416149022) (lf 3277079)) (node (lf 101715094446217) (lf 140200686117023) (lf 495453140528185382) (lf 15033491552)) (node (lf 123708011454623) (lf 44535120437257) (lf 1957999) (lf 117660629778496))) (node (node (lf 40133852209157) (lf 11611234467) (lf 671812) (lf 69827176546366)) (node (lf 14161207443) (lf 32988906012708) (lf 6510329888) (lf 3244351)) (node (lf 119857371898002) (lf 141300197744801) (lf 7047258185) (lf 125354526933016)) (node (lf 15235113123) (lf 8560262142083443753096) (lf 16040960209) (lf 15301640259))) (node (node (lf 110512261243017) (lf 3288719399) (lf 123709622509769) (lf 141304358772929)) (node (lf 172037) (lf 4161060886) (lf 6778806307) (lf 3178833)) (node (lf 6375596055) (lf 1728707) (lf 7449976939) (lf 138549740404776)) (node (lf 125905692565667) (lf 1679437) (lf 679987) (lf 14362001487)))) (node (node (node (node (lf 1335443) (lf 139653010145376) (lf 1335443) (lf 1335443)) (lf 10847144907794660253730) (lf 1712335) (lf 8523833451)) (node (lf 1695919) (lf 1369129474381430800) (lf 138553499295962) (lf 3326217)) (node (lf 18143619768341) (lf 4362592303) (lf 1062977070778040516) (lf 3219847)) (node (lf 2214797329) (lf 56630687899719) (lf 130307900350637) (lf 13893009460))) (node (node (lf 13221568645) (lf 468400752277372936) (lf 15101206673) (lf 8389492796)) (node (lf 11879587985) (lf 434227) (lf 140202833862871) (lf 3326235)) (node (lf 119309428007049) (lf 1581121) (lf 9076870068535266394278) (lf 17046757502)) (node (lf 123708011454609) (lf 468418346611146760) (lf 13503516619794991923246) (lf 138551351017536))) (node (node (lf 40134926016521) (lf 1053937981860438178) (lf 557076) (lf 140203773386943)) (node (lf 29138736029715) (lf 101167217918116) (lf 141302345490653) (lf 3195205)) (node (lf 17593931038732) (lf 1153027620231119024) (lf 15638257893) (lf 11544100904)) (node (lf 55528088969251) (lf 876623) (lf 17248886961) (lf 16912449603))) (node (node (lf 95117487743109) (lf 4228243495) (lf 123159866687688) (lf 17248821441)) (node (lf 99516071190661) (lf 101716973658265) (lf 15504023779) (lf 3342673)) (node (lf 10805829783) (lf 55530505183301) (lf 4501501009324950700074) (lf 1409091)) (node (lf 125905692598437) (lf 14027432133) (lf 2023635) (lf 15301640271)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 783718705347707014) (lf 1712209) (lf 16980599003)) (node (lf 5435957261) (lf 11879702697) (lf 53332690034775) (lf 3162383)) (node (lf 13745371906056) (lf 69823350956063) (lf 1062975421309026468) (lf 12080701492)) (node (lf 6509830161) (lf 127008023060679) (lf 15906676909) (lf 126455917625396))) (node (node (lf 13221666949) (lf 8560081976655523119240) (lf 745555) (lf 140754468946140)) (node (lf 1204243) (lf 417811) (lf 140202699579551) (lf 3309861)) (node (lf 7969822186296669536392) (lf 35738221944865) (lf 9076870067985174806694) (lf 105563317338136)) (node (lf 2617548835) (lf 128107668906183) (lf 17114718439) (lf 647235))) (node (node (lf 9740205152083120300036) (lf 130303739125925) (lf 51682885648406) (lf 9445881521099197104318)) (node (lf 3556941843) (lf 101167217803412) (lf 9445746397716005191888) (lf 3227975)) (node (lf 1302559) (lf 1153027619828400288) (lf 15638257833) (lf 13087604776)) (node (lf 55528088969221) (lf 1794253) (lf 1153052362329948336) (lf 13422420040))) (node (node (lf 647185) (lf 11879702695) (lf 1794139) (lf 3195139)) (node (lf 1677910035) (lf 105565532782744) (lf 15504007331) (lf 3318163)) (node (lf 12819095707) (lf 6778626117) (lf 16040943787) (lf 1695916)) (node (lf 99517413499013) (lf 14832738501) (lf 2056371) (lf 16912449615))))) (node (node (node (node (node (lf 1161964990027153412) (lf 125358687682646) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 2751782947) (lf 15906480269) (lf 17114783975)) (node (lf 1187975) (lf 12819226791) (lf 14832853203) (lf 3285391)) (node (lf 5838725143) (lf 137450900242586) (lf 59930162274341) (lf 3211631)) (node (lf 1318945) (lf 112713432342661) (lf 68726792429645) (lf 16912842876))) (node (node (lf 1409392645) (lf 22542605918217) (lf 12396644407632502292496) (lf 2056427)) (node (lf 5436088337) (lf 12953460909) (lf 69825364451415) (lf 3326223)) (node (lf 101715631349911) (lf 12953575583) (lf 495453140528414790) (lf 1105999)) (node (lf 53330676293649) (lf 44535120453701) (lf 139104127590573) (lf 109964048269376))) (node (node (lf 1630343) (lf 163830319898658) (lf 14698569875) (lf 69827243532351)) (node (lf 10403094675) (lf 1466515) (lf 53332689952801) (lf 3211569)) (node (lf 10671579283) (lf 106115691389105) (lf 7047274569) (lf 13892780056)) (node (lf 11476967587) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 14362894422))) (node (node (lf 92919001391241) (lf 1062944631225090188) (lf 9076770979996205891734) (lf 141304359002305)) (node (lf 1677893637) (lf 4161159206) (lf 1859683) (lf 3260747)) (node (lf 4228112411) (lf 811075) (lf 15638012073) (lf 123156577386536)) (node (lf 99517145063587) (lf 1925315) (lf 1007667) (lf 126457259802696)))) (node (node (node (node (lf 1597573) (lf 125359358771296) (lf 1597573) (lf 1597573)) (lf 6912548903) (lf 647239) (lf 8523849851)) (node (lf 1302663) (lf 35737416622121) (lf 139103322218715) (lf 3178761)) (node (lf 118208171548823) (lf 8389140541) (lf 486445941139210276) (lf 3342703)) (node (lf 35736342749209) (lf 1026930679425286276) (lf 16980484331) (lf 13087703092))) (node (node (lf 4630814725) (lf 26940786647049) (lf 15101206729) (lf 68727664902204)) (node (lf 14026940557) (lf 11879653521) (lf 105785658223678075989245982) (lf 3326231)) (node (lf 119307280490633) (lf 17114325167) (lf 495452590436827174) (lf 15301927012)) (node (lf 106113677861009) (lf 468418346611163204) (lf 69826438324327) (lf 123158187999296))) (node (node (lf 40134925950981) (lf 129204227498147) (lf 671764) (lf 69827176415294)) (node (lf 7748434236364146507923) (lf 32988906012692) (lf 53332622835744) (lf 3277119)) (node (lf 2214813717) (lf 106115288670369) (lf 7047258153) (lf 126454038577176)) (node (lf 8338730055520019054755) (lf 647245) (lf 16040960177) (lf 15302418532))) (node (node (lf 6198790635083801870468) (lf 4228259887) (lf 123709622509721) (lf 17249050849)) (node (lf 434197) (lf 34088216215574) (lf 7181492323) (lf 3211601)) (node (lf 6375858207) (lf 1859779) (lf 7315742819) (lf 139649252048936)) (node (lf 125906229436579) (lf 5436448837) (lf 67076786634802) (lf 14362992726)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (lf 96218610196643) (lf 1695943) (lf 8523833435)) (node (lf 927837191354318982) (lf 106114751783085) (lf 138553297944780) (lf 3178765)) (node (lf 13745439023113) (lf 4362592287) (lf 1062977070778040484) (lf 10201653272)) (node (lf 4362346521) (lf 12027664488512367419458) (lf 139104127639725) (lf 117659824472116))) (node (node (lf 11074117765) (lf 468400752277356552) (lf 8265082710607389065360) (lf 141304224653533)) (node (lf 14027071633) (lf 3557187619) (lf 123710025162911) (lf 3178789)) (node (lf 6789122479188201341064) (lf 35738356260913) (lf 8781695141208057757862) (lf 92369177608216)) (node (lf 1008894837821472912) (lf 114912455614661) (lf 13503584176538449985582) (lf 139650862661696))) (node (node (lf 40134926082057) (lf 97318390292645) (lf 1761367) (lf 9445881521099734106334)) (node (lf 1677893651) (lf 101167217918100) (lf 123710025212065) (lf 3227973)) (node (lf 32987496529940) (lf 1153027620231119008) (lf 128108608659657) (lf 98967321215016)) (node (lf 55528894275619) (lf 12175328519692063703106) (lf 1153052362330144976) (lf 16913031292))) (node (node (lf 112711552868493) (lf 7449468967) (lf 123159866687640) (lf 1157564759124213952)) (node (lf 83572884127876) (lf 106115288604825) (lf 15772459235) (lf 3162463)) (node (lf 12819112095) (lf 6778593349) (lf 16040960235) (lf 1597612)) (node (lf 99517145063557) (lf 14832771277) (lf 2023603) (lf 15302516836)))) (node (node (node (node (lf 872488965) (lf 139653412798566) (lf 872488965) (lf 872488965)) (lf 1035923583082487942) (lf 53331750395977) (lf 2072827)) (node (lf 2214731785) (lf 12953460911) (lf 69825498701915) (lf 3211535)) (node (lf 17593863946248) (lf 8523341871) (lf 1062977070777794724) (lf 12886007872)) (node (lf 6510092321) (lf 7896134315035445444742) (lf 16980484301) (lf 138550545711156))) (node (node (lf 13221798021) (lf 8560118005452542083208) (lf 679955) (lf 139105000063196)) (node (lf 1543675923) (lf 1482931) (lf 8265145767599913156766) (lf 3211559)) (node (lf 7969822190145161576584) (lf 35738289143856) (lf 1908841) (lf 10201096216)) (node (lf 3422871587) (lf 119310502125705) (lf 16040911023) (lf 1695811))) (node (node (lf 92918464454789) (lf 792728653582860428) (lf 47834259308566) (lf 9445881518900173848766)) (node (lf 1677893637) (lf 4228276263) (lf 9445746397716005191840) (lf 3342663)) (node (lf 2214846487) (lf 1597507) (lf 128108608430249) (lf 109962437656616)) (node (lf 55528894275589) (lf 1925325) (lf 1153052362061512880) (lf 13893173320))) (node (node (lf 385055) (lf 12819243183) (lf 6376087635) (lf 3219847)) (node (lf 2080579607) (lf 104465551409306) (lf 8634112179769926238370) (lf 3342687)) (node (lf 14966579355) (lf 55530505150469) (lf 15772442795) (lf 14362706006)) (node (lf 125906229502117) (lf 15906480325) (lf 1859795) (lf 16913129596))))) (node (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (lf 56627600613411) (lf 8707854109071898083468) (lf 17114783959)) (node (lf 1302673) (lf 16040452263) (lf 16846135515) (lf 3293443)) (node (lf 10256777031044749778962) (lf 1126004372394033306) (lf 486445941139456068) (lf 3244399)) (node (lf 2214846489) (lf 125907571875973) (lf 1639370194860933196) (lf 17047060606))) (node (node (lf 4630618117) (lf 57727112241189) (lf 14027432137) (lf 2056411)) (node (lf 5436219409) (lf 11879686289) (lf 69825364451359) (lf 3211543)) (node (lf 119309428007063) (lf 17114341567) (lf 495453140528414758) (lf 1695879)) (node (lf 106113677910169) (lf 40136939708425) (lf 139104127393965) (lf 12885549120))) (node (node (lf 1122313) (lf 163834346455083) (lf 981902380672499858) (lf 69826438225983)) (node (lf 14161191059) (lf 1482805) (lf 6510329936) (lf 3244337)) (node (lf 14698143899) (lf 106115691389089) (lf 7047274537) (lf 117657945423896)) (node (lf 15235063971) (lf 8560262138234951729288) (lf 16040960233) (lf 15033172035))) (node (node (lf 110511187435657) (lf 1062946280693858444) (lf 9076798002144061472918) (lf 17249067233)) (node (lf 3556974613) (lf 4161159190) (lf 6913040483) (lf 3293515)) (node (lf 6375596059) (lf 1614019) (lf 1049465172316979368) (lf 125355600674856)) (node (lf 125905424130211) (lf 1925339) (lf 811091) (lf 138551887888456)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 6912532515) (lf 778319) (lf 8389615723)) (node (lf 1433759) (lf 35737416572945) (lf 139103322218701) (lf 3211529)) (node (lf 711652314142883974) (lf 8389107765) (lf 130307497681093) (lf 3252619)) (node (lf 53328528793625) (lf 1026932878448541828) (lf 15906726061) (lf 109963242962996))) (node (node (lf 9463472261) (lf 468400752277372964) (lf 123709085524113) (lf 8389607484)) (node (lf 10805715081) (lf 12953460881) (lf 123710025195735) (lf 3244315)) (node (lf 119309428007061) (lf 17114325151) (lf 128108608643271) (lf 15436144742)) (node (lf 123705863905425) (lf 468414498119122952) (lf 69826438324271) (lf 125357211287616))) (node (node (lf 22541666230281) (lf 15772000427) (lf 5503483924) (lf 69826371108926)) (node (lf 1220629) (lf 29140413874196) (lf 6510215200) (lf 3350935)) (node (lf 4093861909) (lf 141300197695665) (lf 57731139051561) (lf 138548666662936)) (node (lf 1351717) (lf 630851) (lf 16040927409) (lf 15435874371))) (node (node (lf 1155085) (lf 7449485359) (lf 119311441666201) (lf 17249050817)) (node (lf 3556941829) (lf 106115288703145) (lf 6913024035) (lf 3244369)) (node (lf 3468267126628559306774) (lf 1613893) (lf 7315742763) (lf 12081004596)) (node (lf 99517413531813) (lf 7315529805) (lf 2056439) (lf 15033172047)))) (node (node (node (node (lf 1597603) (lf 138553766936676) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 1827023) (lf 17114833147)) (node (lf 1187857) (lf 11879702701) (lf 138553499295948) (lf 3195149)) (node (lf 18143619768329) (lf 8523358271) (lf 8707908163813707907236) (lf 11275395112)) (node (lf 6509830169) (lf 12027736546106405347394) (lf 16980484325) (lf 123157382692916))) (node (node (lf 13221601413) (lf 6789194545579406164104) (lf 1728595) (lf 1153060609606910172)) (node (lf 14027202705) (lf 3557187603) (lf 140202833862815) (lf 3195173)) (node (lf 7969714099905612644488) (lf 35738356260897) (lf 9076843046387410583718) (lf 11543969816)) (node (lf 1008911880453079184) (lf 119310502125765) (lf 16040943847) (lf 13422362691))) (node (node (lf 9740061028098951421956) (lf 130304007577771) (lf 52232641372183) (lf 9445881521099734106302)) (node (lf 3556941843) (lf 828761849185206420) (lf 123710025113761) (lf 3342661)) (node (lf 32987496529932) (lf 1153027620231053472) (lf 128108608659625) (lf 105564391079976)) (node (lf 29139809902597) (lf 1695949) (lf 1153052362330144944) (lf 17046683715))) (node (node (lf 112159850864772) (lf 7449600047) (lf 119311374549144) (lf 3162371)) (node (lf 98966046916740) (lf 105565532881064) (lf 15369789603) (lf 3211615)) (node (lf 14966595743) (lf 4899512325) (lf 15906726115) (lf 13423181896)) (node (lf 125906229469349) (lf 15906513101) (lf 2056419) (lf 15435874383)))) (node (node (node (node (lf 1409359877) (lf 139654889193596) (lf 1409359877) (lf 1409359877)) (lf 1035923583015338118) (lf 53331750395921) (lf 17114816747)) (node (lf 3288473609) (lf 106114751766697) (lf 69825498701911) (lf 3244303)) (node (lf 17593863929864) (lf 8523341855) (lf 1892455) (lf 1105987)) (node (lf 35736342700049) (lf 8486430125394151096454) (lf 16980484269) (lf 139650057355316))) (node (node (lf 1122439) (lf 8560118009301034123400) (lf 5839151123) (lf 140754468831452)) (node (lf 3422724115) (lf 12148170915) (lf 9371954918371161129118) (lf 3244331)) (node (lf 7969822190145161560200) (lf 35738289143840) (lf 7047274597) (lf 13087473688)) (node (lf 3422904355) (lf 128107668971721) (lf 17114718383) (lf 1597519))) (node (node (lf 92919001325701) (lf 1062946280693907620) (lf 9076798002144061571270) (lf 9408965512754617893054)) (node (lf 3556974613) (lf 4228276247) (lf 9445746397716005126304) (lf 3162443)) (node (lf 4228128799) (lf 565315) (lf 15638241481) (lf 11274936360)) (node (lf 10773132748219717271556) (lf 1794255) (lf 1153051262549885104) (lf 117661166649416))) (node (node (lf 647199) (lf 11745452199) (lf 6107586587) (lf 3227907)) (node (lf 5838675991) (lf 137451705614506) (lf 1876069) (lf 3195235)) (node (lf 12819095703) (lf 6778560517) (lf 9224444023324234498218) (lf 15033794656)) (node (lf 125905692565637) (lf 13758931085) (lf 1859763) (lf 17046683727))))) (node (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 3154452519) (lf 1695823) (lf 16577781975)) (node (lf 1433745) (lf 16040583343) (lf 14832853147) (lf 3326211)) (node (lf 87421443301523) (lf 4362575925) (lf 486445941139456036) (lf 3285391)) (node (lf 4362346527) (lf 1026932878649893058) (lf 1639378441399517260) (lf 105565196386356))) (node (node (lf 2483200005) (lf 57727649128487) (lf 15101206733) (lf 2072701)) (node (lf 9731940489) (lf 106114751733905) (lf 69825364418591) (lf 3227927)) (node (lf 88520954912905) (lf 140200686117039) (lf 468430992672604198) (lf 14362402902)) (node (lf 123705863954585) (lf 44535120453641) (lf 9298226494919463764140) (lf 13893107776))) (node (node (lf 22541666164741) (lf 11745468587) (lf 5570600981) (lf 69827176546398)) (node (lf 10403111059) (lf 33538661720085) (lf 53332622835744) (lf 3309873)) (node (lf 14698111123) (lf 141300197744825) (lf 57731273269289) (lf 123155503644696)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 17248936173) (lf 15033983072))) (node (node (lf 110512261177481) (lf 1433647) (lf 9076798001593970114710) (lf 17249067201)) (node (lf 3556941829) (lf 3355754518) (lf 7181475939) (lf 3342667)) (node (lf 4228112407) (lf 1630403) (lf 1925227) (lf 126455112319016)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 811059) (lf 139651399532616)))) (node (node (node (node (lf 1335431) (lf 138553498501216) (lf 1335431) (lf 1335431)) (lf 6912598055) (lf 909391) (lf 8389615707)) (node (lf 1695903) (lf 1369121227842846736) (lf 123160135155916) (lf 3227913)) (node (lf 1253401) (lf 1564735) (lf 130307497435301) (lf 3187075)) (node (lf 53330676293663) (lf 1630279) (lf 139104127639781) (lf 12080242740))) (node (node (lf 10000343173) (lf 468396903785332744) (lf 14027399313) (lf 68727664902204)) (node (lf 14026940553) (lf 1466419) (lf 140202833862875) (lf 3277083)) (node (lf 101715631349897) (lf 1144019871287591070) (lf 9076870068535266394310) (lf 16912539772)) (node (lf 123708011454617) (lf 468418346611163144) (lf 69826438291503) (lf 126456722931776))) (node (node (lf 40133852274697) (lf 15772016811) (lf 5503483924) (lf 140204310388927)) (node (lf 1677893651) (lf 32988905898004) (lf 123710025212113) (lf 3178821)) (node (lf 4093911061) (lf 869299194036617376) (lf 7047028777) (lf 139648178307096)) (node (lf 29139809902627) (lf 745551) (lf 17248919785) (lf 15436636262))) (node (node (lf 1207006482650996740) (lf 4228243499) (lf 123709622395033) (lf 141304224555201)) (node (lf 99516071190675) (lf 106115288703129) (lf 106993846205060452603936802) (lf 3293521)) (node (lf 10805829787) (lf 5167980613) (lf 7449960547) (lf 12886310976)) (node (lf 95119098552453) (lf 7315497029) (lf 2023651) (lf 15034081376)))) (node (node (node (node (lf 873787397950718084) (lf 139653278580836) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 1958095) (lf 16980599019)) (node (lf 1140957193) (lf 106114751783081) (lf 1826911) (lf 3326221)) (node (lf 17593863946260) (lf 69823350956079) (lf 1044961022799544484) (lf 1409159)) (node (lf 4362346513) (lf 12027736550504854511682) (lf 15906676941) (lf 125356405981236))) (node (node (lf 11074183301) (lf 8560118009301034123428) (lf 712787) (lf 140754468946156)) (node (lf 7674638256168252833928) (lf 417827) (lf 140202699612375) (lf 3227941)) (node (lf 7969822190145161576596) (lf 35738356162593) (lf 9076870068535266164902) (lf 98966247473176)) (node (lf 1335331) (lf 110514274869385) (lf 17114718443) (lf 13423370312))) (node (node (lf 9740205143287027277828) (lf 95119232770189) (lf 51682885648454) (lf 9445881521099733975230)) (node (lf 172051) (lf 99517749035156) (lf 141302345490593) (lf 3211591)) (node (lf 32987496480780) (lf 9445602264933327044768) (lf 15638257865) (lf 11274838056)) (node (lf 55528894308389) (lf 1679555) (lf 1071986469257216176) (lf 17047249022))) (node (node (lf 385041) (lf 11879702699) (lf 123159866572952) (lf 3187075)) (node (lf 1237015) (lf 101716906541208) (lf 15772475619) (lf 3277151)) (node (lf 10671579287) (lf 55530236715013) (lf 15906726059) (lf 1409103)) (node (lf 125905424130181) (lf 14027432077) (lf 2056403) (lf 15436734566)))) (node (node (node (lf 2483101701) (lf 1384489) (lf 53331750363153) (lf 17114816731)) (node (lf 5435957257) (lf 11879686313) (lf 53332690001951) (lf 3260687)) (node (lf 88520954929301) (lf 11732696719620923834398) (lf 61029808365639) (lf 1597575)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 15906480301) (lf 12885450816))) (node (node (lf 1237127) (lf 8560118009301034107016) (lf 14698602707) (lf 2089087)) (node (lf 5570224147) (lf 12148170899) (lf 9371950412022486253726) (lf 3309867)) (node (lf 1269787) (lf 35738289045536) (lf 57731273498697) (lf 109961363914776)) (node (lf 3615787041520735256611) (lf 8560262142083443769540) (lf 140203773485287) (lf 1695939))) (node (node (lf 110511187370117) (lf 8707655931444491223180) (lf 8191327264458147414166) (lf 17249067261)) (node (lf 204821) (lf 3422871575) (lf 9445746397715736690848) (lf 3195211)) (node (lf 6375612447) (lf 581699) (lf 15638241449) (lf 13892911144)) (node (lf 10773348921001831055364) (lf 1925327) (lf 1007715) (lf 123158724870216))) (node (node (lf 647215) (lf 12819226795) (lf 549490837693284378) (lf 3252619)) (node (lf 2080563219) (lf 137451705614490) (lf 59930162520133) (lf 3178861)) (node (lf 14966579351) (lf 97926681079912863791333380) (lf 1941613) (lf 15302230116)) (node (lf 125906229436549) (lf 15906611405) (lf 1728691) (lf 17047347326))))))
set_option maxRecDepth 524288 in
private def p2480017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ba463c8c70c6e0fe4464491581ca0b3a489c3ff0aee0f9a488c0c3090e0522487c2ef1075243634f87070d95242e05880929213042c2304907864a1952482c58b0ba5240e256843f08b9240618a833a85330a6404948ff8bea195214dc2ad0536024a33bc6770dba0f4a47ec4e50a0d23ee305862a918f18f431c858b0b36231a47cc399115a17ec29a48f7813a026c19f48f58ad215bc28248f382f6122425e48f1886e1162477c3ad013e0eaa476c2cb0bd21132475c5e30c9523a62de82990bb5239e335889291cb10d423048e38bc618b2470c283047922a617688a890c7198c43148df8732119a46ec4f50a25236e36f83d291b307b439a48d783da20ea41bc32b106d23562ca87ac91a71984468c4b10c0a195a467c30f062a0bfc466c61b0c42207244fc321113d232e24e864a917f05bc17f830302e622fa464c617118f18641f348c5864e0ca404948c3847a070411f48c18492097245fc27f012522f627885109177079c16b48b983f622de2d18512916b079c16848b3853e16742ee48b1862a1922457c1ed053e08fa456c3990c0e118a455c5ed05fd22a614e81ed047d084e1098238914f139429e8508914b005c451c36506ce0f12450c25b04ba100e2018074913f0c8c049427b84f605cc049489d8822104c1e3489b852e024a44cc1e305a1225e19282fe912b0af416848938b3a18da448c3c7078a0fc41c6488f886e1132446c5990546222e21586710bb922261858630910f18142304885857e220e07782d291030a740f682ed046921fe14f82a90edd21f60f88561047121ee0f6877e90f30bc4179878690ef19843d548758aba1e5a439c2ef05e21d52438c56105e207d411d48698552176a433c17b0291219604083d30d361c4436f48638c2a18da42bc19b099120ce30d8600818f05dc063810c90571274264481f83260d02327c4970c8d1736105852486f71664152826501561772056c0ad06f616e43f1853d0fc221243f285bd0b9a1e8c419881f0eb614ec327865710561e340fa883b85760b42415c30f0fb20c24415464f8b7216dc2de87b70c9e215c3c682b11075215e2f985ef03ea0b5428b851301e20fec1c4483b8be617bc39087db0f6e0c2416481cd10ae145c289823f046e0fec031885f07ce024c0a283049067207c3ad837b0b7a16e405685cd0f4614ec42487e50fc60bc43c6853d05620c243f088330bde0b240e68513107315fc318483390921f941bd85bd0b7202b42e687a3103e1d6c178878d06121f8c3ec8657061e20aa416c1ad012520ae1588832903f0dec2dc80ad0cf715143f145cd8a761f8c39087db0b9a15143ad45cd85520bcc41d867b10ca0d5a056c86310921f941bd85b90fc616f42d487210fb620e432b85ef0c0a1f74056875b0416149443785df09ca03f43f0873f08ea173443587a28b9b0bbc433835688eb0a242e685cb045a073428940ad8fba17cc39087db0f6e02b404984750e7e0bc440f467b855206941ab44758fc603f4437820108ea1e8c15482ed06ae20b40c18045023511d623a80cd0e421edc33d468b8102016434c870f0d1519ee17f82d7028620aa23ac193022d02b63f187dd0556212c3d180ad10d21cfc07e886f0fba03f404a821f0fb21ed4107820d08ea17a415c84590cf6038c08c8021089919ee00186750cf219dc33d868b0d360164040815f023521a6155806305e221a223ac0950fba1f6408780fd05ca0c4c04086990d3619dc33d868b0cf221c4071811703421f7c218847509bd21c610f87210f6e1ed402c8003023202e4066882b05ad02b61558095043e1f8c3ec87b5030602b443482f10e7e03f408d8117003a016434586770cea1a64437820f041a02040018313017a0b92437c5250bce0b9a434c7e30e4220b4100821d0a4a078c272823f0abe1f8241cc869107120b611e8235105a1dd2434c5b90fc621a4436c5e310d70c2c31646a38db61a2604086890d4521a618787d9061620ce172833d02b620ca433c1a510cb06ac04948638f1a2124430c85d0fc9217e0e3821c90bb0ac442dc30d10692166151835490af0a7c3ba4855835206c4049485384160b8a41dc2f306520aa40498063107521462cc81fb0a25213e0eb82c88dff19dc37f8586909b066c19e484b85da0d4233fc003010219e4388869a8cfb000c33f867c909318dc2ce8774908f0ac4165484585620b32421c48b091a0f9a420c0cd05ad20fe1bc883d80060f4c33e870d0dc10dee1bd8774907708f411f81c1043920be21882ab0bb50dee32c865306f616743f286030fc618143ee882f10730c943d1482f8afe0c3c3ec830b0c56178c417437b8cb20cac1bd482f9066040c172437b8ca6180c3f186590c0a1c843ed882f06f620de1968092906b03ac165483385c60cec19e820b041e0284418c081051e1a6438786c086f71f7418787d90f6a025415285d90baa10c429d87df0c6e1f9441885df0c1a183c19287a305c60b94412820b041e0834080875b0102157c34d87e10cf619e436f800307a6160c1bd850490630b8c105875b0abe1f8427284370bd520be39087db05621e341968093054a17642ea80ab04ca20b60f681fb0ac920ae0f181f3002d0f8e1f180169053082c29288278bce0b8a412c103093e0c4c411c4590bd20b92410c4990991207e2f982d105a603bc07881e3002d) (q (ReplayFast.packedGroup 6 0x2de032842f016d0ace15982b50cf91f5e31287bf05fd1f4e31082fc8f9f188444b47cb8be622aa3e1c4870c4a1f0c16083028f8f0ac417247c38c4a0f843df82c3060514ce29985ef0a6d1efe0a383e08f7b00d403a41df8cea19f435986e10b06077a3dbc0130ee51e8604588a2802f1ca400b478b8e5e1e2a39ec7130e791dce38d87728eb31c643ac47118e4e1c42387c72d0e1d1c36395870c8e0f1cc438346fd8e2a1bf237cc7170df11bce39086f28e4b00e41c443e78e4a0f9a366c7230d990d9e021836686b71c741ad471f8082217a1cfc413073d0e6e209839a873b104c1ce46ef8e4a1bba1cbc40b072d0e5620583948727102c1c9439786be0e5a1cac35f07290e4e1af839287cf1c7c1f34015802a0f9a005c00b07cd004e00983e6802f1f1c00b478b8fa6005a39ec73d002d1dce3d080168eb31e2c00b47118f86005a387c7cf002d1c363e580168e0f1f5c00b46fd8eb2005a37cc773002d1bce3db80168ddf1efc00b46cd8f7a005a1f0c3e1002d0d9e1b3801686b70d6c00b436986d2005a1ebc3d7002d0d961b2801686d70dac00b46878d9a1a1a358c6cd0d611aae36686aa8d2f1b3434b46918d9a1a421e9c6f907a5020637c808080071be400146e58df21bba340c7070d011ade38686b68d4f1c3435346d98e1a1b62277c71109dd1b4638888da8cf31c4433c46a18e221b4234ac7110d291a6638786988d3b1c3c37944ef8dfa13ba1e9c6e507a5020635080808d331a6404046858d3a0202001c68500051a0634080028d0f1a1c001498b9312262a463c67113591b7e20786de917f0d9446348a3811e22fa448c8a31121210e1b5884291f3181c47c45158aaa1452131c59304c523f629e88fc91770af445d488d8aba2232438c06910e113be1b184ee8b67103c2d94421881210821bfc35d06fd16c620785b08957103425544a9881a12a2211c409084522d615e88b487130d941c4406b807a01aa219c4110865043601f810c90bf09f442f421b8082086a10cc04104310876020821c897b105425e444586d211121c3c365070d0e2e1b2838a89f70dac27d44bf882a12fa25dc41509750e7e1b3839e87370d9c1cd45c3882e170a1cec367073925de140897691e7105447940c7807e031a504c4e50a49281e4a9862c940b0c344bf4a038c0e0e642974a01886e03f422c49558732255234fc69f010127fe310865c93fb10ec2f549fb8bde146233cc679000527e61b185ea93ef027c119424b849609724fac5a90a49142e1b983aa84f70dcc28540b1816209ea0e5c4f5039527ce2fa853093e3179c28349ef81ca26924f6c4b1085611a426c49eb854a0a5404949e984920bf24f3c62305f91b7e1e985b10dbe1c4438149e5892e11724f1c4850902195a4f0c3ff080209824efc62313bb093417e49db8c1618a24ecc3f307fe17624ebc0e5108927562fa851893a7166428d49d1855a10c42ec49cf81ca211a4e6c3250cb1272e17b83589393129c2518864938f268c22449c589e2154428849c38cce16e42ea43a3898a0e8c22b49c18e4e125c22f49bf840606fa4dec59903e2146a4ddc5bf0ca911961b6893488bf117c2f8846481eb03d409a46b58e221ad24dcc607073211924dbc5530a21243618f890d01011a7e383869e91ff115429343018b7223fc4b542fb860217e417d49b58562214a4d9c485090e0bfa4d8c2b105c5266e2cf85d89317262c4cd438d86ca0e324d7c18306a926b626981b110aa23142de8658909f0ac442749ab81ca112a4d4c0e51275269e2788512934b0ac418682ca93471794223850893430424230451583e213c428a499f819a04da4cec55f0a35266e2ed85dd07fe15cc1f34999861e265e2d48648932b120c240845c93270fe41f983be93230db41df498f882e10543af87f70cb2263618788528cf719ec2a785430ecd262e1b28367077d19ee33d875a913703ac49d465b854e226a32cc65b0bda19624c4c4170822176a4c3c62d130b17842244983886e116a4c0c8e3059112562ae8510892312541ec849092ff182c316497d81ee11824bdc4f112d525e624b846092ef15e412849758bc618a24b9c60b0c9519d6387867500051b4e38686d292e30c34318496f80d208f24b6c36d08911a3e386868e92d7180c2dc852e922717dc1b486390c6e120c489496981d6211a4b3c2ed05b1259618487b28dcf1b9c1e9496381ba0b2a4b0c2b105cd257e20f83ae92bb0aec16b43bb88c20eec233495b8bf614e24acc0e50239255e1b9844c92ab01a41e249538bc2112a4a8c0fb01f219fa4a7c1d7108924ce1b98932929b125c233494b840a149a4a4c0fd05c9251e1c8852685430a841498092928b065426649438b5217624a0c0fd022d1a6e34d8080927f1394291493d83360d0249dc437089524e60fa82ed05a124de0fd82d69253154428946ff81be24a2370c6e107a51b761e986ff0db924d621b84489267139428249318342045a497c0eb125524b628485e50899223e1b9888e92570dcc2284929832a2492493c36d08a12496029811c92470394226492181ca0b32371c5630bb91a0e1e986830dc5247e0298118908717d427988430c69098e1268262905b069c416491d89e2181c1cc85530a69246e30588ca9233141c2ef862a922f1504105822c82ef0bf417d862502ee0522464c20b0a8e) (ReplayFast.packedGroup 6 0x78c0f98368974f07bc11f46b38d66116a5d2c3170b5e19225d1c1e303e61c1a44cc2bd11312e861f2848e973f186c5c64b9d87f60e325cdc39907892e6613f8250972f2a6434d84a10c952e5620b84150ca52e4e1ea8411082600c41df4b9180d208fa4eac067047d22fe2ca88bf13aa18da018c03107192e3e18683070f612e3615d82fe921705bc48545378c0e156c1cc853695832b045c548638b46218a55cc61f0c0a2ae244ac1eb1129220e15f82ef11052e2e4a98628971318342c0862a970f11342f28504970b126c2644b83840208d256dc4e715b52dfe3018b7e9703053c2664981861a26025bfc5c1064e19525bec30712d12dee15980d496f309b41348524906b0c1c41a48b38cd622ca06ac0d505952dde0e9867c96eb035433c4b738c2a197c31c4ae58aa22b925b8c5b509ee280a5b7c2a905da08da5b6c0df144d25ee2a8897a96d712c4332865296d316e430186530302195204dc09f0136132a5b3c20b0a512d961c8845696c70ac41644b61853e17525afc19f02352d7610382030cfd2d6e0bf810c96b30a8c2cc85110a2617740fe83f107112d5e07e8b5387222d4a5aacb010d352d4e17385e908b52d462c081d11079034e08c80d301c619e256ccad902352d3e58082e6969b0fac4324b4b862a26c25a2c2b1168a0cea5a4c4f109ea08725a3c60f0c592d16171822105912d0e1878183069d2d0619d834116360c440d18864967f0a340d18340967b127c24c8864847700bc01b823a967706542644b39840214a259bc43508952cd62ef862896670c1c19e4b31872214a2592cb250a212cb63088b2c965f10dc22b4b2d8c262192595c0f708bd29260eb8a48965308ac08e4b278bd22ac2592c03b07112c8e0d0833e9643165431b88bf0bea144258fc3f90a352c760fa89668047008c0374b1b8626063c19e4b1985ce0b8c34081670d52041258bc4370876149c58ac6790dae0e4a212c42508090aae13e82aa9627076c16649e9858227a2155c1c704a10a661558298962305f40864b0f86da0f02586c06f0d2a1a6a585c39316131b643704b0782e20432582c42b0791036e02380db02392c0e2f1864896030adc15c867893370a94214899a95ff082c1184afd862a192a57dc49d0c8d2be62288a5506de219257bc2a306b12bd6142821895e707ec4e94af18a0a17942244aef81be064c4924aed85a60b6415f82bd03f62bae0ff86f895d315bc2f54ae7886e1274225845902221322572c4f110a12b8e0ad816909912b86139826d04592b7e0f0822e8d67179429346758cea1aca56ec3ab0fb12b6e37084e90cf92b66170823095af0a2c18b833a95ab0df40ec892c95531a6c04086790d8e0a4455445858b0a0f4c3804ad3887211222d6c5ad0c912b463ea8864959f063407d811a959b014c1d64acb80a60eba564c409158f1034262411385ce044c1174ac586c20d742244ac3924a0474228804706fd2a5e2748a96958315fc4938518957f13c42a98512957b29dc4324abb8fe21f244324ab9887e180255bc61b0c71237e30388de954f2a9c3cd4ab58d322ace360829095630b8c50682e48d671acc0f04aaf8726149a556c4f50a312aae2ae8388955308cc0dc8230954f21443c14aa5832a045a551c7fb002a002c009878a954303345174a118c32185c3a1800b142118d62ca8634953f185c30c8a1a8b3716542cd4a2b809a064408e4a298b3a28aa2cdc7f30b3600540058a28953b16742ca877e8f6f1edc3b74a9b83420d0254cc31d06361a6a54bc1d10a0d2a560c68a9382ce045a0cec04d033928463a186170c322842548c19909992a3e116801f04612a36029822e951713b42934a8988421332543c2f905b106760ce811c950b198c337881090ef21dc3d94a838cbe19ac4084a8187d6114253fc1a114f529f61b4836b0c0129ee204840d099529e61f7845094ef0d8453ac35d089929ce33587ec94e319b432f87b294df168c31d4a6d8dea12a2535c28d033a0cfa0c5c18b14d305a408b4a678872126c23f4a658d36289c33c4a6382ba057c3254a61881e103432349f986c227e252dc75f14b5297e0fc82d894bb03341694a5b8016005400986fc94b308842844a57861e0d3a52ac439089512561c08494936f0e044db4a538cee1a4a528ca4f1009286e3d38a1a949f10dc5214a4d884e1772525c31706321a12524c4e50a82141a523c4210cee1ba2522c6870de1288e3c88a229487037c2254a4183f60b4251fc3730a1128f620f841b146128ee0cd84cc94731a1436c8394946b082c2a08a34946f082c51ac4e50a4d28ce2ce863c9463126c2508864945f01340cf811c92b7256c2334a2d823a045c026895094571de42cd8a1980162862514c0130e19289e21d844a944b1e4431e86390b16166c30c8a23802a004c005875894370054009800b0ee51ede31c86190c7a16942c987a7143600543db4a218e1216c250fc2bd0f1528761c7845e943718e431e86170c3216940054a198026005437c4a17873214bc50ac5fb08b9284e0e6884094230054009873c941b081c5064a0f892e1322506c20312a1282e1ba84508d47102c351839693bf145c28983fb071116fe30185bf0a5d26b6405854b0ec51bee34486fa91b70a74179834e91570a8c338835491470b0c4ef8012912f117c23086070739217e16182c107c1))) (q (ReplayFast.packedGroup 6 0x1fdc432897b0b061fca4c6c53b0abe15642b187f30fee1f6c1858b1b171213943dd84070c6218b45d885830c1e21945bc8b4092b70dcc4c346ef86160cea315c3df00d5169e10582e887bf182c4354089819a2572035c02d0822105c3d3806b0ebe157c2ac856305521fcc3fb87db0bb2199c33687ff0ff6182c3af80890f4d02460f68966811318b41b9892b114e033416381cd12ce1e42035c7a7005a104420b806b07be1fba035c7a7005a104420b808900d61fea044c7a70a76169c3ff860b012202243a186ef01fa14ec3d385a70ffe182c04487430dde1fac4ff86490c5626c43c8895b0b5e09b43fb82310aae014c3ed495b855e03ec29d87bb080e2d5411781cd12b60b5c550898c93ff02243a1853b0f4e169c3ff860b0dde03ec203831b13fe08bc116804d156927fe29d87a70b4e1ffc30586ef063603ec4ad898d033e013456c89cd814a13324c6c0f901f614ec3dd840712a2074455487f300a615743ed495b880e009c5478a2f15691bbe3dd840705ce0ba45af831b063a2e5c5aa8b01045e009c08c40898f4e2634016885d0f220bbc15d808907aa220c41d82d3006e01d4377877903860982048c7a7131a080410587f70aa2155c3f980910f2223ee0eb89808123169c3ff80910e8623ec303895a91f71d0c26085a70ffe104c20b85390bf623ec4adcae70fd523ee209841508ee1172048c413082e0bbc04887eb0c0e14e427c883b11061bbc0fc87788c57104c20a841710a60b8c17287f7040203dc4ad45cf8b561b42035c66d00d50f7e338806a8123182c24e88cb16861322035c98d0bb100b647d8779005a0f7c3d387f30122173c035857f07ba16745c989cd0c561fda4e6cb9517dd0f7e1ee83df145202442e787fb131e27343ff498f8afe276a048c57f0122263c333866d0ffe276c3fd498f8822105c2ed898d85461de2048c02d11f61fcc10f806b0afe104c1ee80910ef216745c9898f0ffe18ac3fb896b167a13e410c462b8f4e23f40eb8791057618ac2f18609131a0bf24c7c57f07ba1de42ce8b930c1618ac3d348fb8b321de22d3c667139900b63bc85990fe61d7c2bf802d053e105c20885db0ab2169c3fb408f91320872016c75f0ef201ac47d87910b9e0a7c0f683dd011e022412d88a1000e00b40a488a905760244047830305f61884197498985da20ea47dc77907ba16745c9857f13121ffc18688fa9313199c3d383090c6124ce05d82e685570c3c4ff42558abe07d45b7406b87ba0f7c514877905561fec2bf8255131e2624035866717ed01ae12c85990afe01ac3f984e50afe104c208853d126614143ed836d078601a43a187fb0afe227631481318bc2290a035c7f30ebe150427284130112104452489330a0a1e443ed836d113a0f0c03582d902620be25f7cbef0ffd01ae095802f00d504a616882d702520be24c7c7fb0b321fcc155851d0afe173c5fd87a70b4e2fbc3ff898f0bc618aa5fdc57f0b9e2fdc4e6c415082e27325fcc2b901f20b9a315c30b0c55169e2b189330fb50aae3fb82ab0b4e1fca5f7c30b11f50aae1ef85990aa20aac59e45a78ff61fdc2bf85a70ebe15645f78bf793b61ffa5f7cb3d0402105420b86210c0619741878bef0c51169e1ef83d509fa169c12487f70ff615fc048821f04322cf42e789db0ffe2e5631086031729256e303895a97eb1e5c2a5875297e703943a44bf184f2086a5f7c5e305c52fb6258839a96eb2b145ba4beb86122d125f4c30f06752f9e184833a97cb18dc1ff863892bf01444af4be38a8e082c1c888530a4e14a42f2864508ad2f8615d82d297bf0c1c1a0833d059e0b241468a4b01cf039c15949dd857627725eec0e315a92f6e06681cd05b11f4e19287d297b32b4429149f7814a27da1fac5db07ea17525c3c54906e62e1a5ebc64b04ea191a5eac04d02352f4e040870897a30d641a982ad11892f3e2fa8656979b0aa41ac4aab8a32144c1fc8aaa9797162428949e78aee279a5e4c58b0c6d268622089a0978f0c5440b4bc583aa073c33e4b7f8c0614cc29785f509f22dfc10c4bc391d6214a5e0c5bd0ba92e4e2cf858d15452dc6126858d0b6a15f25b5c2ef05a52d7e0268b5e962f0d8458b4ad186be2b423ebc00d0fad2cf620984170a65299653b8a6495f329dc57c4b178bca2c5a1b8c35d06e128f62068a3c964f103459e4b0b86c22c9a4e4c40d139128c62068a3095a3103458545918ffa2b42180c6030601092e2c8824a8faf18943eb49338a7e24ca44ecb931139299e3028b6a925313c449449b78c26299a3d0c4f1136d12562cb8494810b02143d04a858aae2dc24e2c595138921de54288768b7f13dc2df4a198ef228623dec3fd0f790e7e021839e873b010c1ce424b83d2092a5dfc5ef006a00cc28c4bbb8ffe002c5dd4b55809a011c5aa44bf890212fa51fc4e50a7e28fa5dec0f103e60b52552c0fd15492d5e1058b5697771ffc00a80130e0d2e661908303038609423ebc1470586004400383e50fae2e641814bb98bde144a153c2a713a90ee623383b908c12c2e24e849b16152ede2c786368737010c1cd4bb58bfe117211dc009005e08ec01c823f0a2e09e4278821c9767037c4954bb1883e068c2664947883e132a1bbc53f09ca251a1b8c37106ee20f25d7c49d1196178422b4bad91e6119a5d5c60b0c8d2e861ed8ba09753) (q (ReplayFast.packedGroup 6 0x114c23883a1189d2d1618a8c1b0c36043c60f846d168a1e34602854f18d12d1618a83071689314618a83a108da1d846288b0898d7068c59684c507d61122627cc4f1611312e625880498d3311c3fa87990fc61f1c4d8820704062bd65d88ae30d361a1462c86a7000204124e4c95d039a272241fc64d0c92128c2f185df0c220b94284810106fa20fa4e4c31505c623ac18a82e3104e08b42f189f10a120a3414586490ad20de44e441c18a6a14bc0e08af491ff082c2a28bc30b4e209c47f4c67857620cc16b84e3039a1422631cc63002d319649b85f914dd20ce15d8832988b0c5410588531786169c41482b7057205a42d781050d4a1aa4622867897bf02845ef4c6383f20b5a5d7c2e305ca04045ae4b0988a62ebc604840b1611318658082e298bf0df42844c5d8a960cfc1168233031e068c10386850d1e015c00e8ad498b70dcc1d583ad09860cfc1158bee98af2aa43ba8c5518ae0eac1d684c304560cfa62ccac50cf22c0421d82e50176112a62bcaa90efe2fbc3ba4c558efe0dcc3ba4c53840e1b7a628c49d062a2bf42f182e3181214843264c4f893a2f0a625c10f189611b43b08c4d8a8a0c546234c4b8eb60c5433d8c46989307fc0f586fc982f305c16b4c478416214c2d38829104e149c15c88eb081e16bc1af84a1020a1a943548b01188b1a7c1468a8e975b11045d680ca9887033459b4c41819a24aa603cb7d180d30fe01e8138987b10bc1e34c25984a1eaa61dc3df1031302e3e687f518461e625bdcc07060e2dea5efc0a509952dee0cd833d06820a344bf87f90fa22f7c52581d516f6302a21ec43d0176116a61ccb7d0f6530de1838792986b03bc0788710986719245d285ab146130c62ef86410a49297652e844a985f1ea424e8437185b0f742644c2b8c1a1612614c35f06c21f0424e8456984f165431d4c258fda1f143b18c23860e0ad46058c0d95ae3032610cb7d0f31307e5be879296ff00f45bf4c1d8b2a15742894aad8b462ab260dc84d18330c1c3b64c1783d607fc3b94c1581de03c43b94c1386162132608c0ef01e229f2607c92b0f59251e0cc8946981b30341a0833d051a292a606c187032e1a12605cbc501cd0ad615a80d489cf139c2b48506981312745974a39881628e25d7c35f175e1f02584c49d11962ebc49a84c50c22184c1ca83eb1611301e1ef879a81cf039c1644c058f1a153c0cd879d0f1e1e245d884c909423004601879714df2ffc5374c0392562fbc06b80e903a219f2600c68514960a2c19f4bff938a2ff61fc89f297f7167431d4bf78ea60c243b44bef86e6271c4954be986ea11225f3c18f099127ce4e28595071200ec494490997ae1b7c323428388d612c42dc85590cca25944f9882f0cb217dc141890901252f461d688ef00a92e660058015173125b64b68518937718744dd4bb9835606940494b618ab22d825cdc61f096e194a45bc1f1116d2e66009873c972b002c00980150e192dfe032809293e716e42ac89f314cd2dc62c7851896b716743c04b438882180259ec6690c422342590c46909bd2b9e0058013002a1c4255ac0130016005400b4aa98a9e152c3f04aa18842131254dc18310b21e0250ac013002a002c38749eb8cce0e642dc855716fd25962dc8a66922701141e0490b8aba213a463c0150de5231631b86390b8a162c51484810ca5212642487e4917f16e4298465b96b61172016c02d0cb5228e0168bd0913f00b44854855805a22fa427c02d16410a660168298801700b40054013805a004a421c02d11450a8601682a0802b00b400a40b1805a02c241bc02d106d20b601688c4903f00b446347ff805a27aa3fdc02d12250a6e016829a8fef00b442147f3805a20b23f7c02d10a90e0e016889e812700b4049406180c20e0c5cd47eb92ca207205ac0af016a08f227bc4f70c462dc23edca9d0b321e0a3dec36d07851e9e066893a8f2307cc0e3477985f60bf416181488ebf0aec52047438f7a0992377c0030d72077233fc1f505a1105e0dc867e882b0334225441397320bfa208c14f09910b3e075894e81cf039c16743dd829e112a1eac5f9055704b41684219893a215a0e3c0f105b104a627481be80d7071c10c402d82520f5420b8411005a01ac2eb82ab0ef21fbc3a187fb05120a8c3d3830b15350aae0168411082e01ac2eb85d30ce21e9c09487430512207c0168411082e01ac2e986710f4e0f5418587fa82530f543fd806b0252105c208802d0ba619c43d3866507be1ffa094c77900d600b420884170bae174c1ea87fb05120a8c14f87a70ce61d7c1ee879102520aac15187a705121bba094c2a3053e1d7c14484130bde17cc301860510a21fdc3f587f304161514272822d039a0b4416b81290a4e04b4078889107221f6a1eec30917ce0aac4278b630fe607345dc42ab882a105c15543d580d600b420884170ba619ac1ea406b80d61fec1ee802d13ff19ac4c6c61b0c6d0f7603583dd0ff518ae32f863687bb00b41eac61b0c760f741ea848e880f07344ae406b80d6101c31587ee8f7707ec4ae4539942a14e2315c30b0c5625fc3ff462b805a104420a84170cca176432c828917d1101e035862b0ffe2634185875f0f76101c58d862d130e18c4471860f0c1a0fbc4ff8b410dce0c4414686889493068c34449ff96361eec2098407067a0cec42981a30516) (ReplayFast.packedGroup 6 0x1a12419c2bb09e220cc3d88b970edd20ce15d88331886305a356c20b0a8a14a4437838f165502660758a1308961ab4342843b03320504266809902a1209e261831b063a0c3c3cf87a5099213140cc80810d321a2434287090dd21b6c5098787104e1eb42a58c03176a0e4c51b88f3173e1ec43058629175616042d848f391e62eb25dac93506f210825d6c7a30f520e4c51b87af0c0e26e41cc89a1169b042c22e843f0291209e3cf87a5099206643428a130f0e131427e88270f62182c4bf8629175630b41f6856908721612413c2bb0f4a1a643748bad0c360bfc6138487091e173e1f4842089871e7c3d28b4d092e126c24e87a9188e209c3d78607185e26843d184c30f62182c4bf8629140a19243c3876f0ad2173c5cb814f181d2e5e2788c1703f603345604827841615142d3882718ad2d3632588eb099213142f086110c260b8c0cc81890892081c5a64b7b8416282245cc19b11721d7418a833f10ae13342508a7b160709a41368af596060b8a53dc0a5106123060f388c09173043c5bd88b9062a066c1ef87f9136e0cfc42b84cd0f060a2c250849d0d1231343788c3b0d462b945da88149173049418a819b021e26dc19f885714f613341458497094212743448c4d0de21a8c45c8bb510262bd4617880295eb066c4db8857099a29ec19f828b0d121bc43518bb50d362b143f08af5172e31825dac54b18b62ed245cc10f10ae12746268b7b17b220143bd861b117229ba5ecc627024a0c540cd84fd0fb6043c42b849d189a125c19f828916f6311c5ec893703f603bc0788bfd04b92ab61b68aac97fb2b94124870e97b3043c42b849d189a066c18a833f051626dc3c08c0917f92dee5bd8125021e0c545be861b1836215c24b849d183e31346058c2f18092ed6210837907da2bc2320c4e50a7a126c453837306f2190432485ab17691906308864117b1311e2f98c4698af03dc22f8c53871e149a628c89100760f12627c1d918bd312e2f185e7056e0ae44f886490a1215a41b84c47855e17fc4be82e495eb2b1457a4aeb83d62baa617c399137214e607b853897d307e43874af5881a081c1018bb115ea1a6c1728b010bd22fa260ec1eb03fe1c3a608c27305c514e630382e905ca08042f188eb0c92125c2d4853898130e64303855309e2070460e4bb591fa229c1bc86dc968b17cc5da4af98c9619342f085af0992063c63543d58576186c60882d2824b04943d58763062a1f143f68c230f2a1df41ef880f07aa0e84236880111fe203448d84a71172202c4d68a498f561fb43e28c230f2a24ec18a89b7019a03a406b8b5d139126de1468197067d22e62a984f11171246e18a88ff086e23ac22b82e3072a080c36b8c5901d224ea1eac471021e1eac3e287ed08a61f7c2a78c45101a181c3be8c230f2a0f54405856f86e611242288435019a319a1eaca6f03f60f546324125824a1d543cf87a50ade1ec4305897f0c5228143b7878712360c7418d82ab0f5a251c3d1846d185d251e2c185810a9e251c24d8c030dc1251e5d58947082215a457c491b8c1618a44bf879f0f4a246c4b986490f52126c250856908da1e8c5cb85cf03320f742f4843b1491173e2a784cd08361b8460185848adf1e7c3d2856f063a0c6c5a287a308da1ea424e8437126a302426484c508960fac0cc814b165a2a6451c89b70b9e191a5a2c56f06360c74187879f0f4a153c5d6864509d606643428c03168a1eb43c382ab0edd13ae5d6854f0c361e7c3d284cd083e28f43428c030f5a23545098787057618ec4d9848f07f227143d7820b09d61492509c0eb108a284c2254bad8a9e186c3cf87a5099213144a3841b0d0a2cb460186470f5a23545a28787057618ec17f89b3027e123c4db83f910ca27142d587ae968b25a407583dd108a284e21d8bc48adf1e7c3d284c308da1ea424e8437126a1324475844b005206640c48bae89871e7c3d1854f0ade1e1c5cb8b4503322eb42618a130f5a0dcc5f78449076217a411182e294271e7c3d1854f14262eb63258bc311d6193426286110c260b8c20d8c52968b1e8c2a78b970f3e1e9426484cd0942107c50987ad06e624ac22480d716892e5e0748a0a94271654250871b0f3e1e9450987af138a24a44f9836d03fe07ac1eb844901722d162f48a4996ba0b8a509c20b10a620a46188b010b5e2e5a2b7c7a3125e26d43d687af0c3629bc3b74125824a2df462887530eb60aec3a882ab0eca15244958a1317dd14b60c78a48824b049418a819b14f62dec087884d067e0c2c14687d10f06215c250849d1802201c23687e50a9e311c6018c3b15ca2052155c2bb0f7607ec1554125862a313c18a812508e21fa41d0819b18960cfc42b84cd0aae0a24146828b094210643bd86890b3a1bc42eb84210b520fac4c28648824b11b418a819b14f60cfc146828b024a1ed442b84cd09421a2434d86f108422a0407480d716ba3182092c315021e2d14236819b067e0a341458bfd0a9e311c09280cd025a03bc07888b50e1e24ac572870c824b0c545a287bb03360cfc145828d051222ec53d861b0576257416981cd03f2049426684c9158a128420d8419147a2cb432485a90ade15a42838813153a1c3430385d708822eb4296860097fb0c540cd8a7b0ee21dd442b861b0a9e128462286a30f02315c4e28bfd184d2d1618a8b45189f)))) (q (q (ReplayFast.packedGroup 6 0x30043c9849701ee0fac36986d911be2b0c1c98a350f31190601181d70e8e235446c83150e66033439d87410c4e23fc22589470bd2178421b87490c9619243a28a130c8216a439f874b0a6e080417148d980461d1c399873711b220d246ac31511aa008c3a380cd14aa1cec3a0862711fe114422585e10bca19244a387490a96248c1bc850715c215a436f4947819a112c2f0864b08a20db439d89c50e9630cc5408a3a91ab008c0eb8737062a008c46a87490a96087c3a38a870e761d043138bef0e7e248c3a58b090aae1d14303839905f207042fe82d29247190457c48d58046235248dca110b4a1cd246ac21f150e07ec39a48358e6e0b5c157891a83af008c5be81d70f6220d40e687390c1603943cf87a50c5215fc4d48a55089611443d4843506da140c1f787ad0b0a146c4fd85690aa215745d58477073a2792378c68914621bc455041d796fa008c491873903ae1eac07284510056289a0ebc02316fa1ce43d580e512460734514879f0f4a075c51787ad11aa24a43d78545089611445b68a950bca0db45e289470d0a09c61388524946f169450d4a2996fa248c01187390f560394225845116da17841b6802b0c92192c2508947144f0654510c451099a047404f8a810752108402c86910de1251e3cf87a503ae28bc5e287ad0d0a27142d787ae92472df441ac02313ae1ce234ac045047118d65ff86348b2318e45f285908b9f164c126825c8b2326cc24745718b4a18ea06ac9470c9103161b0835d12461cea050c0270f8e02ec0504023818a1ecc4088023103a03543ce87fd0faa041c3b5830b0c5a261c59f8b1b0c62183430783ef16820a2c2c840d58f6620743fe87d50fd60ac406a884716c618b44c38b1b0c6203b4306860f07de02843688b4106220cdc4e6869a838f03c40ff82d8804703142b8879d0046041e1788899110a2e8c0e38706804703143b580c50f6620442b8879d0ffa186c0838b3f1636066c1a0833d0f0a0a2c1878bfb0d361a5415d8b9f136604fc247815502a60fa40114107818a1ecc408861b0ae21e743fe810f0d7a205c2a5819b099a1e1415d8bfb0b3a1ca4083833f0b9e0c3c0e689e9065e0b5a083c7b30f0a0a24146828b06662304083832f81de03c438341078fce0aec40887b30336133442b87310ffa25740fc8707020e123c1f484210dd21a6424f8ae31012169c2368441021222b440d4107890e120c3e189b30196091c083832e8b9f152c62e8233061e0c4c188809f13661a6424786e90b9d1ca64958bef019a101a35ec78503f61eec06680ef01e211445568706882f01445ae40a186760cf44d880a104d2105a2b8c0c5187107be185880e818b07bc06286bd0f2a0bc42b846bd83de0ac441a87aa8cff13cc5b84571857622644428bbd002d14e61788728848705d425e41ef83de031412187b110ba1e42121c243062a066c599821f07be246c3cd85e905e207b420ac2110895090e1ef87828423033416c41ef818a19fc3c8889b0cfe07bc18d82b10f3e1e94062821f021e1dbc07580d9108a114452a844b039a00ac2f085e5082a1eb40e983790a0614e4343867d0cf20b9c37386bd0d76090c10885ab0ae124fe29e893e942715245f741ef913607ba4fcc1b9042107be3e389b10f3e043c0f780eb01b22114228802b0a7107be15881b903dd19fe4fc80c5043e19fc48dc3150332246a4fcc0c516fa1e3c18a821f1392246c2f186490336251a48dc31513920b8c0cd833f123613324e4c4a117cd251e19f84cd04da29ea48dc26914f523fe0d189cd067d23ce0768b128f2321e43c38729913222143c887728d030bc446b467f85e20abc2f48a5c8be30bc433f45398d021aa45718104882b168c075845106da26720f7c0eb05990666207840d0c9904960f78238818b06643d580c507be203a062c199021e1fb43e287630f5603244068125018a10543ca85f1101626b429c81990ec61eac400872907422924253891a8e5320043ef856f86e624d229cc7ab062a14e4303856f0fbd17c6572877c888b03ac422441583323092062c435082a066406287950be217fc2fd810f0fda1f143b187ab0192203418a8445101626b4394880105ae27240e68201040624d441f83730b521f7c2ab85308e5317fc220877d1176318a222c9370ef9032618a854511fe3112062c1990f561d8c18a87290efa26d440680c9019a0314222894f101511162d188f318122afc22281e903fa0f82064c1990ec61eac064880b03ae0ede1838b62819306643b187ab062a26d4406877d058a0bd42f885fb024a168c4798553157e22f40e0803b03d20edc1b380c9027123ce2fb8a6e91731f4430589f882930bf40a48302883b16c436f870b083a1a22419c2e505c626dc081820701022882413c221189514e645683990a71190e51e84cc87ab0fb436e417982f200441ea4601886e10ec08240d981b2289a0e2c8b517d20b420bcc61b05760f5416881c50386180417e8303087e05260bc814889d703c452f44c38b1628a20ccc12511721e943cf87550e36130c187831d0636209c24b849b093a191432187a901321e1c15d86ad0f5e181c4d088330f5a06643d8897f0c5216044a385830ede21943d180951372042c0bb82470125066635687af0c0e268441987ad173e06643d18399169a26e20ccc54b0f3e1e942758c030332) (q (ReplayFast.packedGroup 6 0x152c3fc80df14ee064c08e833f04560a2c4968379033a177c30886130dba141a0cec54b125a0de40ce86490c96139c55e48338bd613fc31448278c462e6a0c5c18b1069142656982830a122d44282470b813a20c2384c28d0465161e2c3870904f70c2c13d47098b0e1c240c9830b01be04743ed87690f0601142af81f5053e2b9411c871f04b91c262c38331021e087c185878305f21d7a380c3fd15c51ba65268681964a144a2e7c5951319032600180c90b0f0354254c59513fd032600184a907be1fe43e887690f060324611879a81931f443fc8ae501922062254c42300060f7c3c1858709521e6a2c3c55f03e2274c1b680eb11d912a6178875e81cf03ac07388ec879b0c2c3a6414f87021ba207fc2f10ac62f62001c00301aa1dfc1ef88150cd628cc4738b4d0916185c5ca4003879a0c54001842301aa03fc183861b0cd612a445b876d144a2d342458a23029e1e3421588b2829f15241b9814f0512112422885cf134512a6473875081ff0c5400180fe894f1e641cc8792894b03c45f043cd862a000c21183df0ed21e0c07f868104f70c1c3cd40ff83320cec19e8197030e2c0c418400381aa108c13d86270a96066426089b7094e000c324864d0bc6177c308861305ca0b8c6278169040e1a7c04086f70e0212a45d783cd0b0e2caa001c4a50a9626dc0cc85e30bbe184417282e3189e081c10185b10e161c24344818701fe0cfc001822106ba1422252c5a9094a192c24b866b109211bc21584df09b2060c245833f05122fa2253c0c906be28d213dc19907be1f44064827b094a1f94237842b0a960f7c40c84a50fca155c3e88199094e178c2f0861105ca0b8c1ee80f70402080c19f88f90442201c419883e894f152c1ef8819094a1f942ab87d1136e0664324864b0b52125c50b8807086e129c1ee8c01067e1b64144828b072a175c04089830afe1c240808a970b6219f41be88f4894b152c4db8373029e0a2c25285e30bbe296417144a58a960664324864b11ea16c4385868902d21294172882705d109ee1ef81990fa2032440c89b709822b5c19e827b030e1f94040869b08de1c2451d84970c96193430885b094771f440cc8c2f100e24ec0748b01175d09ee19d819907be1f44064827a8847035456d8a3a84f70a2c1b989b70a960cf460681870db215bc1cb83ab075a108c11583ed04f5053e19d833f029e11425f4c4c30bb12f9e00680050e792f6603488ae94db29843688a6d12112f2e17182e5041e08344a845cf839a173a5e2c1ed05f1252e1c9894a977b16ac3244b9b8aee0c0a374c5970a35108e34c86e908452e4e32285249167158c4594b7b89e62f2a5bac61b0c750ace14682b2882f00ec1b2404b8096105a2bdc5430a7a1f8227dc5830a0907262bd81c909f529f649d877a94eb002c00a8a7c82cb2dfc1e0416182ca058447582e4916f0aec1788a7511ae221444c86f8858f155445b40a1858e0282076c0ed16e9231630a88c484f7152413d49558ab62552599c66d109d1bc656486f081cf0d74073441d881e1072462c65f11892126335884895b719ac59943d588120f52141c36315b508ee302828283ef07dc11d45418a822dea4aac46d12a901862ad80609147199c4514a7585e22ef24e8c67113a1292e3028b9a9377180c4dd47db89fa1f6a13ec59d172501ae13e806a916f13c445b444f860e03ac16585e9149629d43ab80e7089d29d60758a7518450096012806e976b10e423f42b3832e0d02073c0e705660b2a5d6cb0105c92eae52788069747064c06f8116972f03c4077878a934f15544d34abd8316295455e4b718b3a26322bac57509f516862d08a189093189c42487750c2e18645a688c78026002c4634b4d891a169431e4b338c3618dc31c8be50b16122c5cc4b2b86ba0d8c2824b2980a608c2159c02b05652c8e22585e50a4927562b1829913aa024a50bc607142d2c26305864894931c3445a877e928f0d7c1b1852291bb10dc5b2417784fa05da37ec1f5189111f623e843b028107ce37e81ed03c607cc37c46fd8ea207e40f386fc906b09b441846418b1a2ad210cc1eb11b90356198863f00460354524874681ab18fc19881d70046190439b8219062a035210cc3310c7e008c0eb864104321cda320c315106a190406ac0df0342254c06a46418c820c5441a83310c7e008c0e6821f150e03340d08b29164520d618a8947066218fc0118641039a075c0cd80d5106a03344a94947866218fc01183df0e9a0c5432081cd043e2a1c06687410e7611440cd89b7005627242258c010876251c33e81d10e912bf6015845095f30b8c577c5e908912b8e01a8388955b073441d4aa184221142320c63f0662190254ac9370bfa214253dc5990bb90356325840d01a9190618a864094df014c2a7823294bf160431449fb8b0618a2320c0230c8227ec51d4a5d87da133251dc3df0e9903564e480d48c8328ec3208a498326037c08b811d0fda112c4a9893b0bd210e418a80fb15fa0b8c47b8649095209cc37d4a3d857e1be251dc3150c8227ee0d08b8503322b144e484cd11fe037c2288a81023a0ea44fd4a298a9a2fba4fdc4210dd61ba436886990c2216b24f2c0251441264606f892388a204740108a2091b30a042e148d59322112210cc1a10f1e037c5218aef1456086442b811708a2272426684350f1a) (ReplayFast.packedGroup 6 0xde41448351076a19c440643b594862c2c13584b70521094e302865481870d3c06182bb05fa1e04129883a84ef0a743c041c58e96220c3c082bb0389096660e8895120506260c484c884870df433e40c38bf20b4c1688623144a004407780c301820bec128834f04861d9c46b878084871d2c30d86210c4a1a5c2f685f70e5a1e04123825704b229443f7880d0922090c37f846708c21f8c1da842484a3094c13b8250944b17e45124a378f761e02512c1c50f01285e0f6878092070b64078870e83cf07e40f3870e8dcb125434bc6250c4628522c4c62d061a1d7c3cc41978b12165c0054155902605540cb818706161fd43e6831902c70a2c188833a82ab0c2c4098b471712152c3fa87cd10d618c42ef85830dce1a5c1598341067a313c135806f10ca058c0aa46c78cda18da360c55d152912de36086c70d321b940c68a8887fb067c02684cd014a08ca096c43f08ba240c25b8022824304b40908462871b00d41fe838c94171104084846293ff0d641a881ab0705041617382e302ce041208fc11f01822c1a4f6c9ed0edd27e611189f893db164c51b49e3839a21fc11f4913871e244a069c0fd086e116c50082e71292080c105820702d628e41ca804d01a61b5a4eec0e31415151e2a38b28939f082c2d3854105ce09d45aa41d783ae1eca4c5c60d14bd253621785da90ab19b442a493181be2a9245fc603117d248e22c8457020628e248ac55f14f502f605e85ea91ef00fc61f47c782d21f1a466c3910a86149a273c40f17a616ca0c9c4a70f19054e1af836108b504c62cb85dc81cf2d1c370404f83b62dda00dc13101ce006c408819301be1f543fe811d08a2290c01085e9009d04c600d80e702a61e14185881d119a239a00dc1930035013e47b8a20803704c4027861b0f7a006c3be877701be0474521845111fe00845858a208263013c30d866109cd013e0a98331171e04c43c180df0f361fe400d810f009e0be43b4875f102a152c5ee8a2b1616290a027c13101be064c10f804f1246203a027cba30262199407e804f100d23de00d8a6b156123b658086ea91a72f74585844a910f10d44a6484983da21245d4429985320a7c424c00d000a003c37c47bd8cbe224a37dc20d0ddd18ce59a85068b37235c3c24575948a1082286c395130504a60e881288773119c1dc839c82a7064c0a9404f8c42234439788370862259440c8a670b520cb414c804f055e15d43f2859108d2158c03385dd13160f242868ab88aeb179c2a1852505be2e8a027c7d10ff212c406f819300362e8c07b804f0fca16442348563110e10fc4c5404f809e0472286c50d173a00242ba458b8b16166a2c8c66513d90686332842b09622c82027c04f00922f2a0a9c01b0679025e02287bc8037039c09881a1103a164400d86330c362fec3c2401b8342039c00d879d060e068407388490037039c18781a10262207430d81530df6130431d81a101ce0cd4098881d0ffa0c3c1888313173e0aec4d9813f091e037c0a883e9023a025c00d8b0c8df718ec408848b091a2eec4ee878482a706840738131103a0c3c5cf813f0326054a2c8c0e7034204c440e861b061e1bec2c8879d060e039c0d0830f0262207430d86fb0b2221264e7879c8b230aec2c846fb8342039c098881d061e186c37d879d060e273a37dc2bb0c722f9431b848b13ce2eea2c3c40b081a2cba0d0c1a1060e273c0d0ca4f034112e62c38638834312e418781a11092039c30d879311a61e543c7833506220c4c06f86fa89730aec424830f026212e430d865f0b2112e630d88d30971212652788488df71bec08e4849834204c418780df0ff20cd407383110626047447b880f0df7295442b84cd0956027c37d457797ca18dc2b985768e17122c31c457787ce15da0d0ca4f0341161e469860517ca278c2474577802629d225cc2bb100e19845f286370c720bf42bb88ec82a7037c0a941a1861e04c425c88f71092037c0d044b98c42201c3c9865f05762dcc5f286371366162c57341a1861e04c447b862114ee1814098830f0662043c38582f909721e6c3ca865f0342283c32b44b98c0a04c418789150b0e197c5cf8be10cae18e425c89108b0f068415d831102620c3c3b48341167e1e0c17e875f1262047406d8241102a0b8416e822b0b0d1c2e10f8313062204c4187891503420d04385811c922b1814407865f0cae19545f284b70b6e2ad247bc6210cca23444038be50c6e2dcc2c588ed89162b9a3f4c40d116505760ae8a928d8b1fa436248b38816219e59787e8909329fc3f6483f8912219a41acbe1178a0b5a418c60f0bd51b760ff82d68d8b1f04432458782522542098c13110d50c665a38b890632219223ec60f1769113e24b8a0086330de44c3428f94c2182c3fc418b8c162982073c18b0326037c19e831901ce0f7c3fc83170682047404e869f0d5e112c23e815281cf161c227821f0316064c06f833d0682047418c8317013a0a3c41886c501ce1e3a227c6dd0b0e062c0c980df067a0d0408e809d106a1d4c3ae844e906b037c0c9811d03160d0411589150ed91b7630d88e701a9161e0c5819301be0cf41878b9f027e054a0c5c0d50316186c33584e78c7218dc24584c2833b0be441d418b833a0c2c3fc80df0326047410f8315067e23dc4a986490316192a0cec30b0ed20c542c3830b102a))) (q (ReplayFast.packedGroup 6 0x49620c8497008600f40078005007e003430589db09360fb4092843511be119c00c85f30b220f0c1b68451019a0b5c0e688a70e561b0437c45918ac6157438a872b10a619142a0412596da010c01e8723089611242f580e306da0a0c1e1855d0e5501060078005001a005c5f3801b0e3603d423b849f08e61c9c26484970cda186c15d803f0c7226345f2859111be0064092861b008200f418788530e2a220417682768b23186c5f28639087e123a089cb5d0225162630284668af300342a785490dfa1caa1d4c05314de23241d4822e893f003c002800d002e06545f3447381ea114c23940f5801e03d45f38005001a005c021803f093e1c9c22f8497167512de0708b1289530f9c2c98716893f003c07a8be7000a0034498801681eb0014006803d007e127c07a800f001a001424f8719002e060c07584a8893f003c0068005002e00f401f849f05de04ec47b8183019a12a6021803f12762704264449f801e00340028017008600f401f8773093e04d40668857092e24ec22f8726893f022c04181b48193006c064449180360b062548002824b26cc4f383e680b7016c09240118c42195432b801112ee0bf417d82c3107d004600882c1107e0bfa209c29517810ed61548354869b0394495415f8b2a1fdc44586e882ab1304248412789822e8208ac06905e608fa027c04f0dc1033e1a9812706b1006600c8799022a033c1678766819f033c3d780190f321cb41548155052e1d2c4f7815f10310a5e17989fe82ab033c3d7866d0cce206440d897f019e1ebc3368155103104564098115019e1ebc0aa881903671654336898c82ab00641868798822b00644b48798819f006461040c381e20b5a00cc7810186206430d80190f5e033c06a87bd1035033e06188190c36239c3c040c380321ebc18580c3019a281a061c0190f5e030c3b38a3702a9030e00c87af0616006c3a582f1140e033450b82d88033033c33688190cce206c30586290afe0aec00c82ef0e96030c40680cf0cce06cc1a6834705da1d9c08a853b0a9619ec409829705fa23642eb83218832251214bc5f50dc9045600c82ef0e96030c40680cf0cda2064333881b0c160bb43b387f50f9a0a5c18d820717ae192417482e3093615a413680f9056e2a3c118883d022a297214bc01905de1d2c061880d032a0064177874b01862034067866d1032199c40d860b05da1d9c3e684cd099220ac1f6849b09420a5c2c084b7083a01340528ad90c910a5e00c80c3101a0bbc3a587f50f9a079a0d9c01907b6033c1a382bb0d2e0ed417e40cf80320bbc3a580c3101a057c40c8297019e065459d84cd092e106415d869703660c8440d860b0f02093417e830f0686265c2ec43218fa60c942bc8658836720343a586971676125c0d9881b064a195c3028a50836720343a58195099a106431f8781064206ca1dac24d0f010c861a18320819f0fa41ed829700320bbc3a580c3101a0bb43b381951676133420c80cf0f020a8c0d983218bb20c842e141b385460d542ec85c3010e02340d940cf892e065406d87f50f9a188419286570c0a201407e8aa5093e0ed408d80cf16ba014c17388ed08410a5e2bf801905de1d2c0af889d1031057e30d8b5b0c6d030e06188190cde0a5c3c040c380320bbc3a58a510e5a030c11a881b02be19242d484130706263c4e84413803208d440d80c302be19242d4867105da1d9c177874b08260d2c2c4842b131e17622c4c7e300a616220afc23510360c7418d830f00320bb43b382ef0e961fd43e6872d02be0e842c8818301b6037c4ed8a2b08a2295454c83ef10ca1a844c5837e8b2311a4215867106aa137c259829a8b13037c08e8183082722ac3c0415f861e006433882ed0ece0bbc3a587e30cf6014c0af82e104620a241aa818301be04720afc01905de1d2c17687670fc6014c54d811a82bb03ec08b815d02be208a1dac19117a9096607d8185022d08d61928b3c8187182430580c3103619a446841f78dbe19220e2c5ef179d023e0d0881f0b21006612c8813038a023c18781f70be624e400c41f784b2204c0e2808f061e07dc00cc76701be22543fa87cd145608d416882af057e2ac400c870e846b07ec3c041f784b2204c44a81c5011e0c3c396893903ea2c7415785ff057e1c3c0fb802f0ac20e744a482e505c6201407b820108ce08d40c0802c875309a43514297969a0a5c31c86370916164c50a42978c32185c50a427785762f8441d83231222209c2094259838a023c18787f501be09dc3b3854b04b202544694277838a037c047830f04b2112c22885e906e60b8c3f1820100ce22043c042598e5a0e0a061c60b0185049e191829a81870c9440d408f811e204c061874b11060962061c08f1026030c0c187f50f9a049c4068a5108a6079e06f811d022e114452a8953099225141d4809f01f600841f5837f0d9e1a7434c867709560c6c2d641278e5a1fbc093866f0cd2206440d860b0b121e02093c35105261e02047c1e704ee1e0406181e7052e049c3a580df03060474022808f11010a5e1a881270186021c04686710365049e0f380c30e5a2ee414b8781035607b404880f1024e228438f888083cf1e041da874b110622d40f38902896f1f3433686671032206c4c58a30876b1d9c2a58bdd0186060c19887f50f9a037c5158117124a2834556892d045a) (q (ReplayFast.packedGroup 6 0x1664579837b0e85190600d87ab03f225fc40886670efa0a8c0f787630fda1f1440589ad1276200439780f50a62292c1fa86408e5f1394228851d07de15fc2c086770baa08144fa42118422281a396c29d109507be0f787ab0efa1cac3ca81ed13111cae42e81f883df006c3a3877d03f2189c395879505e207bc07f875f0fbe256c405472b83f20c244b4403f85622d8c165803f05c91c9e2b18b908023199c00841e383c608541cf8b6e8e170af40f182ed05a906ae385835103561a82391ca4b073516ce13a85b28e4313d41b5471f85e625ba38ec03d01e6180a38bc3c301ea19520fcc7170f56203c3368b710ef9030e0fc80c28e370cfc1ee833a8e330e6450547178efa203c06a861b0f7a204236ec0f10db916562ca85568e2b03d432942a1823a04640c88950834b0e0c17f40a18a7614f4298403f807e02820bbc1770e1d033e57b8715034a0a82002c005019d0a5e0028296811f00140474417800a105a38ac00513fd1c4e00289d482f300140bc470f800a2ee211dc005047500b6002802c8e17001445146fd800a227a374c0050f7d1b96002885e854300141504365800a0d921b5c00506d50f8600283e08dbf001445243e3800a0f8a1b4c00506d11b3e00287c287af00141eb46c1800a225a058c00501611a8e00288368d430014416469d800a1ffa14dc00505351a5e00287f2870700141c14093800a024a33dc393151519de5ee8a5516da20f232dc4a114c61322160c33100361cf431f82c1004518d600d873c8c5f196c231460785da0d6228ec9530c5d072628e81c88033269c00c4603917e00621dcc51d07710b1e16380188bf318d400c41c1838200622e1c9f3003117065b080188b7f26ec00c423b847600622ddc9eb003116e64b280188b6b255400c45ad8a3a2fc2030c061003116464dc801889ef13dc00c458991be006229bc537003115e657280188acb280c00c4301860200622adc8bd0031156654280188aaf24a400c4555938a00622a9cb69003115464bd80188a6b1e8400c4533957e0062298c9c3003114be2df80188a2b147433d44f98a2a0062278c96b003112a647c8018893f247400c4491915a006210bc2170031085610a801887330e6400c44778b760062239c5c1003111c62da801887cf13e400c43c38c0600621d4c60700310e7e2ac8018873b155400c42ab8ab60062131c51d0ac9094e2a98018846b155c00c421d8a3a1c7a10dc51d043506d628e821c82b714cc00c41338a620062092c5350031044e297801881eb16e400c40f389e20062041c51d073d010e28e85c2808314741ce403d8aa20062007c3250c42094a006c2bb0f9d0016002803d16fa1c62002c03d0e320104041800f000a003438d804301d60c34422872f0df20734337861b169a01d4131870b07cd022e1aa8353053a0bda021c03d12d21c6201fc15b067900f60208043007e022c393803d00361c4c235845f092e12c4398831512e61244397403d8e3601040458727001e00f45f38005057608d4398800d01e6037c07a84690e42096416982d705da07342bc87151456247c07c80530e3a1c8c1d4822f075a0dd45ae40f5808600fc006845f092e20fc16982ed0e2a03d459b846281eb181c3e58019061e2f0a01ec03d007e11ac0d782ef0275022e020800f000a0034045877301ea1cbc24880f50e5e003c006800500821c1c30d86610c6e18e45f2848b095103d6007800d000a022c3b9804101ea1c8438e8723061621ac4c38b470c6218341b9836f0b0903d600d8713008600f4237830b130e10ac587408b949e1c4c02081af007a00fc17787a702650106045804101ea044c38c80eb1136269442287270e5e07342368721125e215439541138576022c02080f50226033449d872708da1c84495872b121e07ec38b411381162dac020408b824a0db4007800d000a005c02080f50116020c021803d007e1dcc01181b501aa2df40cd871910ae133424b841908e6112c066813305e21c5437c84770e4e11c441283c30a760aec15581130e56180c16b8019039a082c2a088fd013a2b842b484e682271c8c092800f001a001400b87730082008c42b849708e6112c014819b099a0fac07a8b7d0e3203340458083036a00f401f813305e21c5437c84770e4e126406b89370e560db420c804308e20f0c29d83a1021e1c7416b81cd02261b844c588c50e5d11de021803f08da1814390846706e617fc49b872a88e7010c01f8435086e16243934125801e003400280170082010c01f81250ee6008c49a87270c0a11244438856824b003c0068005002e0104021803d007e24d439384510892033407584350e320bbc16981330be6060c5078466813b08b404e822e82271c74347867d040608b4117809d00ad038e1778be08083003c02085e914862f9a020c4730e4e003c5f380f5000a003400b849f08ee010438c80e512b2045c422801f01c6132424b80e5008600f438e8723007e13344d584510832027c21a85e506da237c1e180190a762f2c32282e10a49038e0728a0f0e4e003c002800d0e0e1814021803f166e119a020c00f000a003400b8be700361c6c07a8477093e11cc3938043007a1c74391803f00821cbc26484cd16da125c20c81250e0e181423385ff086a112c22480cd01c60db416b82d307860734176853b0e2a0ff4558816b0225) (ReplayFast.packedGroup 6 0x62e2a28b6682e31c7c03080230f1e1cb43bb4123885a06c4007411f8ce60182086c469021a0184011878f0c820a3c3fe860508ba110442481ff0eba1fc42a581ee821b11a4320810d0ce21172086c469168a117c03080230f1e1c7c220810d0856003a086c171021a048c08f82d480c301843f8840b0812062c0fb87d88317094c0c58297032e1f6214bc0610a161fc20c5c40b08120db4564818b0a7608d456e418b80c21c7c14b83870062062c2ed836908de1d0400d87a505461dda1b4c40d08160f1c1cc8866831719040c587f8852f1c7c32087f907f6174c0c5c0f50315094e564842a832f2b242158235081a22cc0afc39908d20efa030c0610fb2065c3ae854f02be1e3c079840b08121c5c3668ac90ffa1d041e187e9075611ac258836d134207fc01e851683ff07fc34b419780c21f640af878f01e61c7c1ce81f513be144c38b87fd01ea1544391819680c316443ae825307a20f3c1e5807f00fa01e42c386c507520e6424f8215159211a438b87fd0a5e12c422e843f08820da403082968b23190433583d100f201fc03e83cb079e16443a085870d8a087c00d85bb0f491646206840b10ce094c1cc849f01e615941428591159211b4259809316fe10b41e3459188da0e6420684090b22042c0498b7f078e1314216471f95921904295866a8e331fe4258818b83161ff238bc641051d1b362058409011d1a5e0f586cc8ce714f40f7c4e503dd19c6302866b851e1ff2320cac914e619ac320866f8c2e2f22335cac914e628cc3bb4641959212343204669891a18f2332c42b0bb9142e2a4840b0812142a330c3c7078a0fc4005464189160a5a2dcc093053611dc2ed434988de06bc27041e7832a079a0bbc34902ed004619280108837158c20d455388da1c6226fc55f1379035633680d489831304339448f8982123a219c4c1086512f626084bc8977130425d400f89be003a26ec4dd001d136e26d800e89b3136400744e189c2003a0d6c1ad001d06c60d8800e834f069c00741a98352003a256c4ad001d122e245800e835f06bc007446b88d6003a234c469001d11be237800e886310c400744d589aa003a216c42d001d10ae215800e89a7134c00744cf899e003a259c4b3001d135e26b800e896b12d400744af895e003a258c4b1001d1346268800e884f109c007448d891a003a295c665001d1476338800e8a1f19ac00744f18cc2003a265c669001d0ebe337800e874b0ffc58f430188e2241206ac65f0cd6035214bc0150026002c366423b8cda0816154829683430ea41cc8124803307c400c415f9592003c0d0875d0742008c1cf815f0ffa03d4332882f06021a843d28205073613c40ad85f5042e154c049420584760812180c66501ea0c045f6865882bf2b241478a7302be06643d2415f804606843ae8ac9001e0a3c1cf840b08120e94154815e874b1fc40fbc5490a1506862a7840908160eac1b687e906e61fc40d08ac7001d0686011855500460a3c3fe86210b71023e2a78aca80ab102c204853f0a15008e0118ac9001d008e01184e50fe2023c3fe80550eee07dc44684cb0e81015601184e50fe2023c3fe81a109da179c3dc8079081e102c20487d90a860b2429482cb12c60ad41d780270cf2088c346805483431ddc183830d0f4a218c3fc408f8046177c530402380461fc429e81ee80470e943ae855f081e102c0f7852b0a8608043ec808f0c7e0a3c28781a10836008a287c7411666132e00d87a4811f1ff426581a10e82006c3f4808f0f49132e2878741001e103420481950995143e287829f0eed143e034887d0eed106e154871e8343157c237806908562c141e3808303421ff420987a50552222c287811488270c1c06441a18856199447486970341066618a8198874b15140f7420580361d020fcc5450816103c5b341f78cca1664215846f0aba1774209869d0d2e12d426f41ef8816103c29141d7899a13240528b2682af106c26640d58046075c0ab80d50e9d055e00d81d6809f013c2c2406f8d461972036c8a711920e9451a401785de13aa007c1f903de1d8c3be872b0f2a01b418587ab002e20440ab8621064a199c3a3871701be151449d88010416003c2d48b22802f1df40fc806d06161eac151872b0f2a182c03786290afe230400b81f903de1d8c2a287ed0f8a1d1c06f8a4f08a2295422583ef0bca06ac2c285690b9906ae22585e514aa11444c583730cee1b4403dc2050dae2aba037c1f90e561e54305877d0f8a15e440589fb131601bc3a380df149e29544848a6d02d601ec0fb406f8efa07e4036830b0f560a8c39587950c1618a42bf88c1002f0bbc2758883002d01b60fc806d12fe2042036c72b0f2a01b43a381f900de0e840f787630efa1fb43e28a07130e18c45a3862d019a03a406b83ef0c1a1eec2c286d1107a26b4281868d02ae1eac1598057040608ba0abc2a305de199c0d5406f83f21fb43e287df130e0dcc1b78631168e30ac316406d80de07340fc80df0efa006c3d582a302ae01b4132857f0a3901be397880b03f2037c320853b00361eac0f787630fda1f14496837906fa055c48c8a2b14aa1604529806e82af07e44bf88110cce1df415181568e5f07e406f801b0f5625fc40886670efa0a8c0fd859904ca01b40abc325135e055a320c01b0f5607e44bf88110cce1df4151864103f6))))) (q (q (q (ReplayFast.packedGroup 6 0x94c37b80c9109a215c49e8b1b03360c440eb84aa803f0bb400880cd17c100465c5801f002102862a285cc80f310ac237800e80ab0ae44fe40118ee2295453c828f00221d442a58ad514aa1dc4225843b0379004603c801114aa1dc453c828f09fa000c3b781df00aa1a9c39a857f10fe028438f841b05ba112c100843b0209028652a877114f20a3c03ec4fd03b901e63c280110ee2295453c8451089624ec0ef828f06e60df42f4843b0ef61a9c3ba867d020a0804101820d0ea203d429b40558bd20adc15c82430899004600f8a550021007e4938054802329e40878061003615fc3b880110ea20a3c43f84fd003e1c7c0ee401f94f21dc4147801108a20df451340118ee2004453c81df0db208fc1478079003e223c07e807d0a1901e62a58ad500f228bc15b82c106d1007e08780610a3a1dec2a584fd0ee211440d5803118a9004600f8a790ee20a3c3c2854b021e01843b880110786293c0d5401f8f0a1d4453c877103be043c030857f05520a3c00f839f0a61007e08780610ea20aa405084fd0cce007c2b181dd98aa114200fc4e5021e01843a882a90d6e1b642ea85dd0b5210642928523041a15ac1b9834d147e0ec400f81dc8ad71dd41c98aa5085501562c0877f0ad215ac2bf872f0eda1cc402a87510b9a00f42ad405580aa2672398c77f0a76146c2ad80550a8a1d42397c5810efe15a42b5857f108a073428d853b0abe00f42e687508e5b153c546472b8a3a1c8e1a9835103520a6a38fc51d0be11c661f783ed0761193614d835486131dc4326830908e919363c187db0c36168606a8636862f035448542098b5e082418b8ba51862193210ac2ab0429034606883aa8b1f163c2d04717807204f238ac29f0e4d13ae27587848dcf143c42746e38a7a2822370c05d174d1b462af87968d9b018c5c141a7835a069c04946858d0a2602216c1ad085a003a342c68512e108561f3821503411b1621883828d7f10ac27043b58a3a0ed2350c10f0ebe000a308c61115d1115e2a5860b13f620cc204441d8856174a1d1c6d903bd0b7624e841d05ba114c614831b063a10dc59783a30892028c262845707d60f442f543a3814610dc22483a31245184e439873905da1cca051c0a30991178607985128a4315a42d8451f83de2aca16ec5e905ba116222bc5df0a3e2bea20ec49d08a630a441188cb0c9a23ac08185e10c261844171845704e6148420e84c48147028c262469f81aa2dc2146c28d15fd1a5e21383888cf70afc5a1427983aa0384422417181fa03ec0cc81710db219ea137cb01175a0b8c07c82030cf1091616181a50286024a0dec98b0d2e160c13c81df07f61afc34c81bd0406091413782e28d3703a456a46998cfa0a0c0e882b7137d1a5e4c58a970c52177c2828c4f06f20fea345c94f0ed513ae44284eb116a1c1a344c30f13691a162c18581061a2d1c15a804e8d072a940f3459b83ce122a083c1070e9e006c3d982ed0b3519de28e8af686ef0e44272837311ba260c1bb852311de05a413988f509cd188e2b1842b079114462a4837315e10fc619887d507e220743f58475856a2d1c31689870c62238c30683ef009e0b221f8c0d50b9d058e58d8b3f02c6066217dc8410231094628883f10ba5071632c81c508e905be25780e6810b06a4259800e805b0bb415d835106a600b4042816f0c460bec41d889904a11906176835106a606a40164173853e1b8a054c26504ba02a40b986408ce711a426c46718d3a1762335c1a90362024a334c431001d199621885d88bdb17b42f9800506a2021414d464184fe024a2f8c5630cc916e630284b10cad164603382388b0f0a642ed458595ee0d442a8c1b1070514be245848d023d07ae0f583668a5b122425e4031885608d423483990a16057c27083c7132600c2285c51d036206a42dc4509903a13d600d861b14e2224c3c2440f81d61142073c3c30e29008e01180e6809f008c02741ab804606aa01fc023007d0a8601182a083cf008c0f3440d8046273a205c023148d1026011850887f7008c41e431980460c621e9c0231795012e011804a87a3008c596428380460a0a1e7c023175d0f2e011852c8133008c04c43b380462d521b8c02306e10eae0118b5c873b008c5a04387804624321b4c02315610b560118a648583008c54c429780462192147c0230b0909e601183d284a7008c341423f80461b420ffc0230dcd07e6011868883ef008c34f41f580461a6a040c023010107be011869883bf008c370419980461a120cbc0231459062e01181de82e3008c4a8415d80461a2a091c3af0cd1047e50d8013002a002c160410d8bce0b7c293407f8bce0b7c466407d804603f40ae89cf023101e6011854b12a6262c4fd867680c31cd400d876e80ab07d443d40239592103420588670c821c6408687d9023e1e9401181970eb9008e1e8807900fe0f2c1e7807d00c2015455d854300461e3c207840b1672095208fc06100461e3c1e8807900fe0f2c1e7807d021a1f6402a8abb0082103c00d874108d62d1435685f10eb9043603083d1079e0f2c03f807d00f2103c205811f1576062c09187a503321ff403080230f1e006c3a0875d05e201a408684690e3e19040fa856110e208fc13c81b5057a13d455c851707020ecc24984d8824711a438f86410246065c3ae81710d4219aa0cbc1f900c1) (q (ReplayFast.packedGroup 6 0xb02127c3fd0815057e215823502bd06961d78bcc83470a74008418f831e068c0fa418d84ea09c20bcc42b0d2d0486352810481f3168c00840c785ba1d1203ec617176d00e616e87928043031c233401180421dc4008878300721db4127873502f2037c07c807d03cd019e30d8a9d0c6d00e601080110f06186c07580390ede01f454e86c680430484010877b00ce226c3b6406780421dec01c876f00ce0bbc39a8179926203e2033c06717c1057610f82ed12ce0b4c15f81f280cf033453e802180ce11b439a846908a60e843b880df032a05e43c281e701f6045c08e8a4308a2132426680f7004210d42f48497013e16240ee815d06360f4a0bcc0110f0600e43b786630c2a0c9425c40e7832a039415881e7129e12dc5104067824205e439a80df166e09bc4c6857f0c36114c13781790e6a039c03384e50a7a141c0e6850506fa06343a880df034a1db40e9844b01be0e8401c8771162e0804107887f0542158c34a41a581be00e43b782ed01f218e45f282d1032a123c2f98117090225f2033c18d0ea2114c13781790e6a039c27e80390ede0ea41cc82ab0c3609dc248862f018e001c16181a500ce224213bc61b0bfe10fc22087fb02910636229826f02f21cd407380df0742253c18b876d01f206545218117086a0632073c7710efe079c07341798c3609bc01c876f121608ec3bf8751059e1db431c82ef0c6e05e413b85ec855f186431c426f80721dbc3368120831b03dc24840fb831a0c7407d40f981ce1dfc19c857f01f214443ba40f980721dbc19c857f01ce1dfc1d783a101f209bc07e80310ef509be01c876f01ce1dfc19c857f088e1d442a58a9717ba0ebc1d080f90ee209bc1878ab707fe122c5b68a190cf216fc06f8a2b05821e12137c54b04de0b9417486bb055e27c410381cd13f20bea223c0390ede0ebc073877f067215fc1d080f9055621fc215850b0c0d03e616280390ede1dc429e84e5062e1d441768641061e23f428281cd00560b4415782e505c603e437d433980721dbc1d781230c7a18dc24586171431039e01c876f075e039c4c643178a8a1dc45ee854103ba16a407e8a010b4e125c18786450cb21e1209ec46f035e04f2127c0390ede220c1278aeb0efe07cc0e687750a9e3154184c9c71259093e01c876f05de0b6416880f1088d090e0ca80db03bb152c1058541146a2fe41c986d704de19e4580827503a20b9c04e8170832f036c0cb41c9849e15f20b6c48902f612ea0b4c87f0ac6175201cc03902410586052840a824300443c140ed86223042073c58f09162ada030c0d90cf203b457e8844807f0ce419b803e807300e41628c1912d100e600d803900061e1432f877f0662018430d86270eda0aec55b88b70c6e1d44261854b0916121c24088cf0606039c0cd81c909ca082c2648ab90a4e0ba422a877a80730cc403086270fb6058401c855d02421db42e782bb116e086436e86e70cbe1d4437c87850fae0c5416e8a190ef614d424a846d088204245e185ef12f1048618b803982c2189c3ed8b750c361dd401c85a1066201843b8876d0b9e22dc57587d70a1e197c3a88a1917621e142a783e907f20c544e48555178620a4104849b0b560a5a01cc6270fb60cc40308557008200e42f785fb02d2033449d877b024220ec184876c82d300e42fe830903b900e631387db16ea1464555803902d1058631387db16ea13cc121816102da19fc01c8aaa8487189c3ed8b750aba0f941ed848f0dcd05b60b08169861225743b641618eea0f6c2e186270fb613cc340855f0ea2082c29d8567039a08b404e828b02d21dec0b0844115d6090c3b68333136905861ed84f30d02157c3a885c30eea0cc4030861b0ee20584235816d0516159c18a80c917860ce43214169841623741c88b5302d214a403f8be309cd058630d816102db18ac3c2416184160c545e182e9092e03dc36040fb81f60584250816c875b02c400743718036000a139c17b0a5901262a482dd14620c6c24d864903be09cc2d786d917f20b8c1cb82b70cfa0dc402483ac88af262c314858303fd111e15e8a3c848707345758b630ed9077616b876c83af125c5b2401f81ea1972008c011003e03ac3b640898d4e041200fc01f0112004200fc01103ae007c3bf8aeb1106077200fc1d70022033400f81cd04860b621cac60d0c1e077a129c5e5087613ea00fc01f0ea2152c00889a30892007c3a8854b0c6613f462a837306f20044014801f0ea2152c4d1858109fe111c06b801f0ea2081c101825303ae1dc433e868707f61c1436d860f0a420e542f582db05be19244c187850b761dea223c25309fa315411a857f06e60044014801f0ea2152c4d181d70ee20d34116822f013a0a24298878508ae2c0434680df00ad094e0eb8331003e1d440088771041615141a6801d04a613942a084fb088e0de4286891711fa0274570858105221b0c11f8b01106113ee27d84088a1b004400f8751041615141a68771003a094c0e8867d0d9215040eb83310a06276c4ba885305ce059c13a831e803b0074013822e869b0ae449942538efe075c00880cd15da090e17781dd81be1cd20ebc01f0ea21dbc0088771061603a406b886b168e18c44c3860d07de0a3c2a581bc803f1dc400f876f00c20c2c4358b470c62261c30683ef06da0a3c27e8c5500d2075c237862283af) (ReplayFast.packedGroup 6 0x115401f8337099100fe54782310cfa026c0cc40018a8a20a401b80a109da179c105886f02ce14a42a0894706fe043c000831102ce082c2a2803f04d607dc0fc86a90db61334082839301760e9c4238333046100fe01f8335151e058c165834d0cf90006188820b00020cdc0c7822d151e1ad40f04001841609ac0fb808103f21aa435c86db099a04141c98001074e2b7a135c28d013e133201bc5451052082c437816704d6073401b426b845a0274135851e806f00dc008859901421794271896c838f071c3c540378142177c2a08037102a18b42a084f10f5a00dc40a8545105202842f2820b06fe125418f8415013912563d6826b045a10560e6830d0f2e0bbc20a431f89e2028427685e50bce1514414820b10de059c294894706fe07e40fb86db0d96043c18f82dd092a0e4a278c541006e20540e1c0a10bbe21aa01bc541006e0ab43cb40378a8a20a4187854106fe13c45e387ad0c360bbc15d888310762f8417e81c3006e1c32278c54510520c3c2a086150cbe0aec55b8be50c6e26cc4f38b9486ff0dfc05085e5148513be36b86db0cf207e400e8a2e8973067c20f84cc896f151c5478b1486ff12dc1bf87370562216c3a644b786fe0ab439b437f843e0dfc17c85410e9212a63af801086ff082c2a284710e9a150405085290a8a179c10584ed0bca1cec1bf84958a8a082c1c8844b003a12461a68b1886ff179439d844b089200741a686870daa0dfc1f78b3488eb182c32786ac88e319b4227cb71002109361268010882f0e641d481250aca08042d48af486030c0427883af0e9e0fc6211873886030c0431e8301123618e2180c48d060228445e443e78b2600421e9c42b046a142a180c48b06010f3e1c8893e86f7167c00842518b2e0942180c48d17310b864cd801085b70de44c289fa858f169400842ad8d3e0042151c8b50021089e163801083e3186c61341eb86f600420c9c5990021040e21583d281a31674008406f8ce20042010c56103e2045200fc20b0a76152c01080d11552007c40b82dd085601bc3d6851d0a16040c0c9881505ba14744ed857f03d309dc2ee4193891a0c040adc48b1729040e16e851d085607a426e844f0e9101be2a580d1003e0dc440b401f840214ec10580d101ea056c1c786030bea0f0c2a587c9004210dc5978497003e01bc4c1830f012a0b7c081844b079e00a449a415383f60042068c1eb0326082c07982010a76180c0688021044e054c3d982ad05c2260c1c7815b024a11dc23882a3092a2eea156cbeb002215e43ce42a38416153c103830f062628e404a8093028a1f2a0a9c021086e152c2a7853b0416080c103820105ba182c21582a3130623c40a9838f092e056c2d484770c920c5416d80d30e7211bc1e94227804210dc068820b0a9614ec10182070402089c1518983071e056c2e384650ab5089e10580f3040214ec30181eb0f660fc425c879c83d7082c07982010a76180c0688021044e147416e87d5002215e40f542278326082c07982010a76180c0688021044e0042151c60b05c20b7c32485eb0c2216c42778702844f15e415185990bba10ac16e82258faa07ae3ce830d08e9064e10580f3040214ec30180d10042114c2a7839b0fce056c16e85a903261e8c28e8b590021064e30588b08267006c3d840d1841614ec01080d1109e03cc44d8aa68233120400740d1841603cc100853b0c06008411380d1103a0b7428e87b1086e0c5438d40d18416008423285548043153c29d820b0402008402f80f301a204cc403884f01aa0462099c0f30752127c09287e50c3616542aa803b062e03543c6867b03d5017e2a5853b15521d24401834908da0ea40d0815b141612a41f384770e1a042c02f8c3d01250346100820b0a9e152c25b8491044e0344185890081a3082c079853b01a2217408cc4b90f250346105854f0402127c3d1820b0402127c1d482010a9e082c079853b00421cfc09980d110ba1e32068c4770e1e0bbc08c85c70009008610582010042152c068801b0f5903462a780d1093e006c3d140d180361ea2010c20b044a008406883a913ae1e4a068c21f021e008417b82010416153c2a584b70922089429d82ad0c4e182c20b80f3024a04cc2d48649061e0c7417082db0e5622e40688192882f152c08782250f2e2fcc42242ad8a9e14ec20b83490559105e59985048693152c554839910050ab62a5853b024a03cc4eb879680430804105854b0a760ab455487c910060ea40d083990bea17f40ad8021102a19b431c859b0aed0086100853b04160ab4554854b10060e640ad85a9034217f42fd85f50752043c2a784b70922182c3248647061e125c01082fe855b082c29d822981e612e210cc2ad0bad07a6215834882330864441855b082e1782070c1e900210346114811916be03840684367802a002c00983668a0b1f9424f88068977006c3a444b990a2004225bc54f0a761c743f08803073203d40ad44919012205c24f87e689130f9c1b540b583e20042057c5db07ea10cc05a8087015e111e46181b487fb0e3c51a43d3834e003a1e3c7970a921e32037c62100dd028e5eb80a303e90f160e6833993a6004218bc61b0bf109be1d582e904de0b9a17dc54d06e62f74129844885431884483429d80361cda13bc2a3002102ce1e38891078a02cc38b427181462f5c378426f9602))) (q (ReplayFast.packedGroup 6 0x41c3ce82b1061a036c18782e50222211a0acc01b088e1e740ac81070ed6153c02989dd16da036c0c2819101be06ac22585e509d62de428f415982b2006c3d9851d0fce064c0f0415980361ecc28e829b02b21f9c2158a4f101211a4042415981b6006c3d9829b02b20a24223879d020e1dac5b689dd00a6153c0c881ab8faa041c3b583ab0461036e284824f01b606ac26683ed07d62614314424f888e1e740d581070ed613d440e860d131618a440b8569000213aa06dc4470f3a06ac083876b0faa11ec0ef86d309ea036c40e84cd16da0fec12780df1585093e2a582fb03a2093a23dc1ab099211ec52141ab888e1e74083876b09ea20743ea80df1276249408e845110121f9c022836d08d210ac0af83c90a8a157440b83790355111e07284f5134a2072098c427026110e609d825c87c70d64054835083630e0c0d8800487af0dec52d43d580361d321b5c01b0e7d08f6223823c80170054005432f8a960cba06bc43b01ae112a1adc11f0de50b5e21c80e30ee60aec061414b886e0b7415f80ef05ae0734509844b029610dc22580e9017203bc15f82dd110a0b5c44182f1039a0d6c0cd836b0ed206f43b5436b899a10dc22483790506152c28383d50ada1a643768421013e1c221adc7b10f6606f630d84d6829710dc24c882110ae052c23f88830c121ec426b87b2823f0dac0a9870d023e1e2c0f9854b037a0d6c5f082ef066a1dca1b5c1bd12b9047e0de8be107ae0f8c1f082ef023e186c26b8706837b0f5c1f1836507c2033424787a70e220dac386852d037a1e2c2618b74837b0d6c5038529039a07cc5c5830915aa254c52a84ff00aa06f2296c54b0a7a16d452d45298616243c3b9436b86ca0dac0a9851901f22b043c545218afe2a5a25dc15303861d92005c013001618d20a4c4bb0f590246124814880230244008402180420042286c6e10021141638a801089f315c400844f78b0a00420b9c173002113c63508010815302a400840cf819e0042061c0c30021005e00b801080330064008405b80b60042276c4f7002113ae2bc801089cf1704008408b81160042271c9150021137e41a801089af1ef400844d189be004207fc0ff002109f613e80108497092c00844b393d2004224acaf300211246520801088eb210c008446591b6004222ac9e1002110e645d8010882b22a400843a7915e0042038c0710021095e12b8010854b0a940084295852a0042149c29300210926124801084bf097c008426184c20042039c0730021097612e801084cb0994008437f8b1a00420fec1fd00210a7e14f801086c7214c2d380f7143a0432076c03710a603b418984e6866b0c2c34d8a0701ae2d1c0de405786122f6c228402393160b6c4ad8631130e2cfc5a380230816140c1be823f0d1e13340c78057051608ca199c61b05f90cbe1b98408863f062c4b8425b85da070c41d42478afe07ee460801081cf0b7407341ed88d6136a0e2c4f90021070e0f6801082c70c941a8413b848e0042048c0ef012104de0b587c6826b096c00841018f760042050c8830f15026e17784ea81030d7c1b18526809b01345ef8ad880fb2164008403f8872180435581fe806f00dc2f380a0806f00fc000807d09ae125c040854102020dfc04d846b04160b9c07b80370142177c323881703861ecc1778895065e04da01bc03f000201f4268809b095a125c04085410142177c3238037103901f61bf800100fa026a040c37f0002026c2358134807f000404d803f09620dfc03ec46b0d5900fe1bf8001013611ac09d8081007e150418a87ad00fa11d43d8407d956e01f42974081810204041bf8001013611ac35684b3002216643dd869d11820cba09dc37f02020bbc00081af013611ac1058545007e0c3c1ab82890462011409d80f710dd040608081630f0e07141bf8001035e040404d846b007e0c3c0fd879d096216e426d800f0c3a187c1f98a2283f70dfc000809b08d6028435685df0c9d0716000851c82c704041bf8001013611ac01f83150f3a04d625886ac82030dfc000809b08d6114c087820b0a8a00fc187894701421ab42ef84ed092e12c4259831f0c8e0c1c3d981af0a3a1932056c5e709da2c6204dc00106fe082c2a2833301362cc40b180ad007e150418787970fc21eb4237842b178e14ac43782bb0c42004407b8b8d05fa091c0d3810309c212d44888b7f026902b60b1809b00020dfc08080ad08de0712056c54504162cc4000837f0f4600fc18783150fce004429586210f7602b45c680ef107d071604d8083000210ac2ae81fa8203058c199810103861e1a0b1c09b0666020c000837f041615140e284fd066a058c43a846f085607ee23283be838b0ccc19a85410f2d026e1998793013600042a28829038a147429587a9062a20220e2c54504160dfc0008829061e0cd43d483151012071400881fb12ba16644608c34838b15140e284b5066f1a7400843358a8a0dfc0008829061e0bbc395433390ba040218fc2b10592211c0ea849083c310ac2ae85dc8203020c000837f0416151408088070a82078440a42cb835e0bbc135c6770021078621b8b310fca11bc215855d11a9058e3c98b310f19040600080bb8a1e113a04dc541100502062a08816807f151441440378c36162c31d4001841615144378947014214a4414816709da00dc18880010202) (q (ReplayFast.packedGroup 6 0x63c3cd801b003e000c012c1bd0055007e0c7879b0c36007c09d80f9184e021c14a826108aa09740198074803f063c3cd88570336186c07c8c270b9e007c0fe80cb091e121c241802504ca0a2419f830f05fe17f42e88512804b07f424b803500e22efc28c851b012617f407982ff061e1a8c0be884d00560ee424e8c36803f13f40cd818f0f36186c07c8c270b9e007c065848f0dca26cc367830f04920cfc3ac8289004a09941138075036a029c36882388197186c61380f908020e942e88264803f063c3cd861b184e049c2e784fd01c202d43ac802514460fa41fc817f0ea6066c0c7879b0f1200ac00f8b850aaa082418a89c911fe0a5c1e88bbc804b0b0c3a9819b099a215c06b801b0e6e11e44d9848708860c3c47f833f067a0a2c32f802b139212740fb81ef186e1abc34981090282032c066845102a22a04012418f861618b43068ac5168e18c44c383ef03fe063c58d8311073a0f2c4e681f88047261c1f78ac500460a3a0c7c62d168e18c44c385e30c1a0d741f7833d067608fc1718269031d08a610e825e844b18840154219853e0e7c286415b839a08ac0ad41e98a5600aa0d9c4b1005505fe2c5862a80631474018413f88d212b4007409185de0a8a00fc01f00561514112853b012208a43c38a050f620354427412581760562048c01f0a9e0244092813f0f1a14740c9827703c104fe29d854f003e049405d88610a3a10ac0c981e8824b024400f8125027e06cc3cd413f803e14ec09f417785ba201a09fc0eb08a221141b683c4824b024400f85450a9e00ac29d81770f1a03cc10f813f05ba1e4c1d481c1024905de502802a827f0b74253412581e6087c092806b04ee064c12e40918a8a13ac00f405f885e086200fc54b0a8a153c112821f0fc21eb400f851d01762054018885d17ea200c3f083d300be293c3a4405f900610ac28e846f05de003c048893b02fe267a00fc02b0a961f2409f801e808f0b743e481e6803f00ac112854b0f5a087c00f8bf50e920bbc2a787e10a8a0b74401834900be0ea42a9846d04020aec067804702ee03dc08582e90536295a00fc54b0f9208943d6854f0fc21514015801f05ba200c1a483a912c203dc023846d01ce1d22112c231044a00ac00f82dd04a6093c05d8b4b0f3509b605d87e484a70f7c015424f8a8a13aa118c37100550896015854b066206c401582310a8a0c5400f854f0a76093c5a58224849f03cc20b42318a96151440180c90616201c2aa836d15de007c18a82e2844b13ac3c64213827619ac045420587aa1ec20f6c4ad03d90796256867283bb037c22841b186e21eb20d5c53d0a8a1d920cec36b0f4506461c1807c82b31e1c05cc85d0f6101264ed87b0801b1da4399800d005605643b280b905761d943058757032a2cec4a28b8513b6262c2c180490816027c0adc841023902e60f980b90056182c3ab819516762e1425084570d6205040ad4049883e01220b7c01b0ea9056639984fd0eae04fe59d849d03cd00360ac87550e66003409f815b832a037c0a889e508a1056600d8732825b0dcc02b410782de00aa076c46d00d2158c2ac83a907320564096866081b71edc246848b153e27b431b40d98cde047c0ad86388123138425f800e8057036c048879d05621f5408780ed0ed6041c40e8191102e03e406c80eb1136103c166836d005607340e785190cf203cc352820b02090646048879d01d603b4345417183ca084a0b5c46d02b30ea40ac40ed820e2074048879d01aa2df4076410781220892076c2050f65026e0758a54812305ac40e809b0f66041c3b5809106160acc43585e30c1a03b4275416b81b61af4048c0910fce041c3b588170a961ca20a5c30908920764129409181221ecc04dc09b01b7036c3a740918122205a08fc48d09f10246083876b0a961f5404883351039024600d874f0c4e186c068863b0c6e143c42b84970576030c0a5811f01220924367414b820e1dac3ea814b101211b44d0810907520ff422f416786620bcc439875282c71474335807c828f14740d8872a828715fc12e407385860bf417f813b028e050c0498475053201cc1324021834600820acc2ab00d208542a986de828b0dec152842900e6175c2028265046a00ec1c54123884e01ba011c54b0036008a02dc1450dd20a6402d809282230b1c09140ab853e17c2026c287034d011e231845f0bfe17dc21f827305fe0c8c25e40018156036c333800101ea0f0c150400184ee036c333833100020134023809c809b16a4105821f0742014c2a38263159e09b428f85db07ea025421940478a8a000413b80db0cce044416285a904160cc4023885305ce0c3c0b3827506aa19641c38183092e0132023c20b17f202042f382b70a4e011c567823104da13bc28f839301fa2d7a023c20b0bce149c15b85e917f20204023822b0cea12dc07e84590b4e05ac206409d8a8a082c0408ae1045e02741168047052205c45a786c28223087c08782f702c502ae06d81930156199c13b8111000216a419085d8822300f429840ab81b602ac00d89ef0f0d02ae10f810f09d6054c00085a9033a054c0c9866704ee17642ea826507ee02ac2ae843281b704440ca80da822313d440e815902221dac00d87b30a3a205c2a587d517ba0bec3f38a4f1012077401841118222006c3d9411181b6060c1da84f5103a) (ReplayFast.packedGroup 6 0x12ec056c2f10421008e19881b102720aec0958225031a0c3c17e824d004607a408380370b52093c11880330159008e5a3862d0c621834011418d866206c409c82bb02560cf40cd810710da214a083c1e9044a03d40a784ed020e094c5ca8209052104ae1128227025504e640a8371004902b61488b94803b1514105834d003a04e41c980ad0a4d04e636b86db16021aac08240bf8cb609c2047c08f098a0e5c24d83a280db053c07a833b060604e2028c8150fca14fc272818d0fa20c4c028806d041606640fa81d903a219f4580834d05ce02fc4ab4223861e0c5411284b283f30afc50f41db836609820e3c393127d04f607a82528227044c1a4839a827303d40be8252825704ec17e40c991361e6a058c93103cd01fe42280cd05e601a409e82dd100e11b409c80f712c2080420d407986e20324183879b110a22540e3404d97561d32024c07f001615fc05d812b009a1474024404d801615fc4ed804d001604ac24080bb0f6202c40d78078827f263c00540b1801615fc4ed857f017602c2026c00b0afe02ec02689db0163064c1b0404d801615fc05d8119009a276c3a6404d8856002c2bf80df01620cb402689db01761da421583a10a7608d42ae8815063e23f409f8bdd03a2060c08e844b04462c5a058c00b0afe276c06f842b0906121c2428481017602c41438281175611a409f8183022e03dc18285f308c102c6005857f13b602ec06f842b0cd604fc18440298036108a005c0bb03d200a405881bd03f2120407c800b04fe0f52005c1e9016206f401481f9090203e405d800b085605640ed813f03fe201c3cd89a90e9907fe42e8793149e1cda0fcc0b1001615cc1ff80bb1546217451140b183d20ffc058812f869217dc0a08127002502c601481e900fe12042428107049e09a404185f303f202c40ff893512760db406684df085611bc00783c1025e0b4a0ffc02900fe07a4240824f03f202c42bf80bb02b209ec44d86310f3502c6014807f03d21204127832d03b60c840ff833b053602c44e541f98afe02ec40381f90f522174190879283f302ec444880683b719ac0fc832880ff02ec1ff84928027004c1b381b302121174233846b1622093a014c1930afe02ec1b081db0052002c42e879680530ffc0ed83270fc202ec2bf83610f9207a42bf8349100624ec21b893500520dbc15088dd0722125c22d843d049e0c3c03f82e3041a19f41ca8628854307a41ff810706fe2e520edc1e907fe076c29d857b0a922aa407a830306561d6a0edc37f070e07a41ff838b03b60d243ee893b019a15fc4638107113623f4203878c83b70e1c3da80bb0afe0d841ff8573001603d4463878d11fa11e40ed82a08717050409388c6870f0dcc2bf8af086c31f942888814869306cc08482688653147426983290cd50c860a3834503de10ac28e857f064204fc4ed827c85b3053c129404d84ee176a005c00b009a172c2e3857f13b606f433589db03de0d5215ec0370c25002e005804d05de0bb42e485730b8e17142d483ff0afe02ec3a68aa3043603d4285832101be04fc3f28b8703262052095c19306e1013615e800b05e20ffc05d84930902121424385c90b8e15fc0c9812b171a013400742bd8afe02ec102827f113a1ce213fc57f111104661f8801b0091002e0c985cb0ae617141ff857f0176046416c81c306920804142826b0016121c0a4836107aa0dc418580f512b606d41b582bd04fd0d862d487b113b61b8c07a42d98232064c2d4857f01760b64135814906c21d543d8803713b603d21b0c5a900360dc4399854101e90b662d480bb08ee0b640de41198b9617142d4857f017604641428477037a0d2416cc9db043504662e585c5034e046416c8349838608da16cc2cb032617242b985c70b520ffc2bf812b001e120452d8a1b006e13c407a412b817616a4235846f025603d428a80370eca1d841bb875a843700dc3b441198596064c2bf80bb0232086c07a812b86e2012208cc1a70b92171c2e283ff0176070c1d382d902560464249426b8cd609aa031c287008608f4031833b83fe07e4049432d8ac610ac28e886886570e7c0a7826904a6133c0c08586865306f4127400b8016286a193c141024e2e52192c42b046a0f22190c2ef017615fc4ed831f01be1d3218fc9db061324ec4034303829e17d40a0812706ce044a174c9951326123a172c35106aa1c3c17b42c584ee1752161c23512990ace05d87b0855f132421a8117092e03dc2c440db8f6221dc06d42a5846a107214cc22504c109fe112830305fe09fc10e820901260a642c842a1861a2e244c088fb056a074c18f429185c2024a146c37f00dd0a2e2d483cf01e909d61bd8a1a84e718fc26040438c7e010a015c65d005509a6329802a84c3195c01542538caa00aa127c659005508c625a802a8457132c0154227865600aa104c32d005507fe194802a83f30c9c01541f788e600aa0f7c325005506f62de802a831f16dc01540f581ea00aa0bfc651005505f6333802a82a3198c015414f878600aa0a0c61f0055049e30e802a8213181401540b38c2a00aa051c65b0145019603280b282070c6c58140f988de040a01fc361007d0386154871e816311bc21640a9816202a2065c29f09c5007e245801e814f15740a740718752154a028c051051900ce257802a803f0ebc157400396fa)))) (q (q (ReplayFast.packedGroup 6 0x106434d80d703361f444db833f051203e43f2810b0afe0fb42eb8421046a1bac580885282172bc454b83790ae903e6514837304422be2074c54b158a0cd2071c00500161e7c3aa87b102aa152c0d882db0296089415d80d70d36262c1b987a301c600dc10580e90b660c3c382870305fa19f45808241025103a642980e911c5038e0c68225029e038c104802b02f62e32071c005066e024c217814501c503a606b88530bd20adc22583dd07f6208400e40e38a961e7c27682351436175c23c857f152e0fea05cc00302b102963ab876905b6066c1858c13131613345a3834116360c4405282968157002c05580030f0d02ae0058003017102560fb82d8811f08ac047408b8212076a033c28b0f25002e04a8067001608ac047822b005a0bcc112822b0426022c17e81a90be603a4115822504261de2033c00b045602ac13b80e3012a093c0de806681c7002c13b822b01c60d540198231045619ac26a81bd00de0a341eb40e3806608c4115833b02fe10c4170828d14b502ae0558005001608ac04a80e3049e16a401b814f0531038e115823105360d5433582670306152c11580df036207d45628521032d036e17b84f68157002c02780aa815b21743a940ab801602540568277015502b611581af0cd61cdc0de889b049e06cc3a240ab84560d5204ac1ef001502360f78355053608c414c40678cd60d52027c1ef031a058a011c2250045003e11581ef0115002e05d808d001e0014005804f0036044439d81b3021207a411280db0692098404a85a901ea0c3c29e84e50a4a083c185833d030e0c62027c005001e023400581e908d606cc06d81ad0cd1002e0f4800b00360444185895b0c620dac2bf80aa8017013c403800b0ade1f92005c29f08de10ac00585f0809f0c2c02781c30159013e185895b009e14f4097878d11361f72027c29f12b6013c318878d0afe17c2027c307056a2e245a386310afe160c055806701c60ddc3da804e81c71f04027c04f076d036e0d98109044a0d240718260811b023406d40e98066098205bc7a306e62a82059c4a504ba100c09a408d83d221743c3800f000a020c3d1842b015603fc09f837f06f61ce450d80df006624ec26c84690f51020e10f83730106077439c40838a920dcc49a879f021e1444224845115a6035c2c085830bd203a44d1818b047e06e4090406781ea139a007c00f0236003c033876901662a0c31b811f011a18e2033c00f0eaa07a4185800512b61d6c237842b00ce04bc19b86310afe03e42ec81b30066063c0de808314b6069c0b283f9026d0236245801387ce296a007c00f000a006c00981110a96006c39d8334802707a405b80bb022e04e4046846b036604241a485f70282118413e80130216048a0c4c225069204e62d4821b01e9045e00288070ade1f94237842b00ce06c4037800b801609f401984d8816f0014007830b0a96045c237842b00ce04bc27286310afe0cdc03785a9037a069c2918b7f01260e3c1e0838d016d04be07a88390549045e185854b12b61ed419a410381761e6a07cc42b00ce03e40de806e801f003c06d408d824e063c1a4400f800a023439c80df03d224ec3d481b302121e7c17d87a308d2003a07bc5f70691003e49d87a90f3e0bec3d1842b001e060c08b844b01ee2392046c1e9000a023409787a9126a0dcc3d1846f085604dc03384d90206069a097c1b308d6136426d81a7084e06f4097408d800a04e43d4893506da0dcc3d1846f009210ac033806f037a03d4041816480cf0234033413988d606cc31381b10692093c0a0849307e60eb44ec413788de1afa08dc16f0e650446180874c820700cc0de828d04ea01ba078c5e50876313c27d40e3850e082404940d982fa033a036c17d046a0b0c1fa806c812315fc070408f834613da042c295066e019e11880f8800b00143cb806710ba2052033c0670f5a001400180670f5a0dc40598a8301b1019e33680668097012c1194053813204dc0c44047891606bc0f6402383de0982002c005102a008c3d68047075e007c33781111729011e02381390e91011e01187ad05de220c00b8a48800b00143a4804701e203bc386802301221eb2023c0050e92008c07187ac800b008c3d6800505da1d940298001008e014e01187ad000a0bb402981ab0eca2aa40188a4f1005014e01187ad000a023c3058085061e192c24b8b090b52014c1a28343068e1b1426e813f0bb1023e01187ad03de0212029c08500461eb40f780230f5a00143058085061e192c24b8b090b520b744018343068e0bb43b286290afe15a42ec85d50832014c1de83630469014e3b287c90fc2098c0298719011d021609c8084813b040c28f408580461eb413b800505da1d9428e83550306021440180fd0236045c02980cd0fc225741e981cd013a00da042c0230f5a060c00282ed0eca02143f080df1249021601187ad0a3a0bb43b2842b08d2021409f837f06f613642568b948423182c24d80be83eb0d5426a85d8836316a401b80f4831b0aec0954149844a093c129810902d904e63e480b0820f080c1fd4005800a2f843e480cd0d05001601187ad0a3a0012042c42b08d200c404280370536250a002c0230f5a00140f780230f5a0d441a982930dfa0aec11282fe800b011c01187ad0e46001401185510f59008e09c830b02720cc40a480230eca) (q (ReplayFast.packedGroup 6 0xb60e181a305da00b4054835880af001403d854b00da0004009802b00e2015c4ed83a10b02160c42e869b0f121cdc06b80df07a61394017407b8056004c036800100e228144ed80910ea501c60008005140a1cdc5d9878c80db004c002811101be01944a7810280cb004c08880df0056016c05d851d08561da40b9804904fa0794184405b8026044406f8005125609b2009c02b059600ac0d7801300af000401589db0afe011e28e807d03220c3c1918431161200ee2d4806e8027040c00282cf002600ac002810b0a3a033a009c02b00020dc401d802b01d606bc422889b039a015c3b48761075e011c009898c80af0bcc0d18465061e0e0c36689b0807706bc3a9879b10f20692015c02b00020dc401d81250a721d5202ac005036e13a40e882b7040630540df82e305ae090418782bf066500ee00083710566276c000860b000a0dc42a5862d0d36160c2c0802b021e1e7c06b832f08121e8c1b684ff0a0611bc215803b046a057c19283bf0f5201141c78437045e260c16f85ea807700142a5869b01ae10241b6832f0002182c01789a3029a17ac01d81bb045e244c293403b87f611f4251801c805f24ec52a83fb047e01ea015c00106e200ac3c38a05056500ae0008371056600041b883f100561d540e18627000a04642bf887f0106099412e8a4f0f460e3409d824d0f5210ac2b1815f0086175a015c00101be0dc43cf80050a9624ec4ed87a90b02160c5ee82fb16da295422887a3050608fc1fd836d0dae252c0af40278b52071a008c011004e03a43994027802201b400280270ea6059c017802b0eb500be2a4812c8057004400082dd0ec201b40138753002e059c3ab827700160e84236802b046a01c41cc81f3091201940d0806b016500ae000860b000a139429e862900ae16042c180bf06fa2b4410880550a4e08341fd402780fe002a008c06d00160014008807f004e24ac066815d17661cda013c00b00da004401380e90e7d009e03f80e90ac6000416e82770e6e1d140ae81c305da10540178b6f004e00ec1d482170882030402d40278002182c10e81430c510046036800b0002182c002810f05e601fc01580110a920dcc509862900ae14042c085830f12196c49a892b08922b4c02a80270bd200fc22b823f0dde1a4436b80a303722f441758b93072d004603f82770002182c3c6801700221bcc123862880570bcc13b8001000a03fc2b180690836141428688c304020b743ac879300e211b401584e518a6314203fca05000101b60058001000a0dc43aa808300020dc403f83f10c4e09cc3cf87a3000200144ed806d05b615fc2c0819f042208fc0b482c10b522c2203fc00510ba1e1c43c81c3015501b600089db099a15fc20c8172801700041b8800b00fe001404f80a500da11c45d9874c814b00143c8823b0f3631040ae409f813e01b423887e50f36158c0ae81c305da105401781f905a1027e3c8823b0fca03fc3cd400b80020dc4005807f8ed211c43aa406d800203a41f8400b800a24bc000800b018a039c156874c8017000416e8371001602dc17984710432201c0b587e48017000416e837110fe01b4179887f00fe01a42b180e313c60d4406a800a80ff08ec3f2406d800a14f4272800106e21ec43d187a901a20354034856308da05a42d4893f0a4a0e3c1008c510471016e38983bb02ea06041a740598502010a01dc73303c61cf2015c0050a7a0f1c0b5809f007616d2005c001000a284c03f87e48003002c015805900da0004036802b00b601640058627021e00340be8277023d0036176800c80db00ac02d800b03de08945c6833102fa09dc052814906a216a415e406786e6052a02dc00500b2002c06c81210f1201440908753005605f4005812101b2001402d878d1676125c11281ef04c2093c084806680b700ac0be81a3001603640ca81210ac601b42668419044a07bc25981730bb62cec1bd837f037a125c5118261036a016c3e5412181b227bc02c40d981b200ac08bc1ef044a087c0be827703620b9412985f302550366015811701b21ccc0d1817d023f07bc1a840d981b200aa08bc0590056001408587370e761a12085c2f302ce1d5c34240598056002c0028025021601643e886ff149e1f94121806c80b300ac02c8025022b1d34050c01705de0a8c050410b80b20094015876902fa03e60f7802c813f0aac08a40598056001404f879b01f21d34167800b000a1f4415888f313520654075845112420dcc0e98061023a096404d805881f31e6c167879b0ed2068c179876901d611441b988450fca0734393409f88e200aa036c0f504ee01b202cc68d0dea0164255809f098d038e470823c816f038c3d1402b804a02dc00d800b01f21d3401580b7116e000a07cc0b70016001444485810b0603e4562819b061624f42668b4702c103e6185895a816f00ac00280b7001600ac076c21f01d306544c840b7816e1ce2071c0ed0f5102de10f8159038621cc055c0ff016d004e1638012814b053c09e402b804a00ac0b780a5026600aa052c02b00360014015800b0f3e01460ca84cd1316037c37f82db14aa28ac205402b8156038c002800b014a00140748205000a152c00581b1044a0aec0aa819b10ae133424b80f9061e088c46782fd005604240a780c3100e01443c586e90f4e24d413e847512ba0db412b842481f3) (ReplayFast.packedGroup 6 0x60c4a040218cd60d2c21c401d8456217439b8a4f03de019200bc0670046005c0508017003a01c200bc0230742005c010403187de0242010c01d004200c408b4021815a0084011403190ba00e200ec023003a028400c879b074203ac01087690a8a082c22281d5039e2c5c225401d804600741d0801785de220c151801706b50076087802108a60e8405681170032182c50286290f1200dc2d5801d14aa00fa011c023009a018401180730106020415d822503de0bfc0b689310061020e00c82bb0e66031c01b822503de16a417f817d029100c600c8761006e16a401881ef02fa093a039c25b00c3008c03080718192201a030c02303fd017e42e878900161cda011c02300c21d32011c071074201cc011403181fa006403d80ab04ee029c02b803104ca01d4043804300bd008e00c845300461cec3998037003a082c06b89530c521144225856914aa0fbc2f4808903bd008e59d8497010204240be802281030aec59d81950c16196c073802f001a033408e80190a8a00dc10586450b5e02041d9885280e7096c038c45310ba1e24069873680cf01ec033403f94f20242013c0b5007e0dec01340658f260894045403180e203fc0324019803202ec018406b85f2004201ec22b01f100c6018803c80a303f4487403d8032014401e8969029e2e3c1158072807b014400c841310ba1ec407582b100d60b340e6803d04ee01de02b808280d708d442e841300ce1ec2028c01900d600f403b805080e708940f780950cd60232035c79b0c160f7c3c380730032051c03581af05ed01ce3cd839f07be1e1c00c806713b615fc039407781ea07a402b82a480d700f428e827700ae0d544cc85d480cf1474215827700ae1772028c05101c203d40f480e3060501460a780e101ea07a40894049853a1e1a00cc031003203840018787009203ac068884508a207341b680668093006405c40278092019200cc01901ea00f40be8057058900660188051004e000c3c382dd0f52034400c80d480a70ac407280fb04f2211451781cf05aa0c6c1b4405188e2009e01380310171009e013805300a205da029c02700a60454030c7d108a6034a029c02700a3038407e809f00970334017402780a202cc03583a9003201cc02587d10f361da4222809b039e014c0308077004d012e502860b00e61e243c687530cb6035c2a780730662038401e8277010607340e0838f12be0274025822c816715fc4ed811880e702d40d1807301e5006600c80d880a3015c028806b807228140bb405187521894028806b07b203840594083810601ce380826480d7038411a839901960704035827704b90146070839f016a068c079826504ba1c0401a8565042a0a041f080b500e609140288347054d02ce01e80b281b30ea407082350732070406c40d581aa041208cc37b06fe2a8a046c22b0119041e1ae835f020e1ed2085c151089d041e2a78acc80032d240004105862e0002058c7210001002e00580b0814f029c000410382620002080c171000103fe0fe8000816b02d400040218042000207ec153000103ce0e280008033006400040f183c20002074c1f10001039e248800081c7094400040e181e6000206cc5330001034e00581e68197127c000403d807a0002060c1cb000102fe42a8000817b032c00040b789a20002059c681000102ae5bd80008153095400040a595560002051c24b0001027e5608000812f1254000409180160a3a041c339000101fe28b800080f715740004071870a0002036c5130001019e28c800080cb146c000405b89e6000202bc193000101562af800080a307ac00040498702000201fc561000100c62758000805f04040004013801a00462548000801713f400040058a8e1cb415d815a8003004c000837100621e7c002801100160b743d4802f0dfe065406f8a430f46090c157402f80020dc4018801305ba1ea400280110016152c01787870d36035c3d880d10f3e0fc402a868716ea1b6c02487a3072628d401f4049802200041b88031000a004c005802f0f0e31042038a12807f0ea41cc823508da0ba2018cac508e2001400980110016000416e880700621bfc0ca80df128a090c3f2811d08a210641cc8235012d00c60098011001600bc08a879a80571a9c015867c805f0b3c002402b84060adc08240278582081c4d840118022004c0028ac500a2004c0008027002300440094027800a035c2a5869b0c16196c56289db0b0616043168067004e00ac016cac514aa112c2f4803f020e0b9a015c013000210445c0849b13ee102a013c54b03b2140428180f1081202f42264013805600140008013004e152c01682770a3a276c2bf85830d3600bc39d80310e7e035c1974031885617642ee85a90a8208d2017c02d000a009c2a580010d36276c2c185810c16037c5278b6d158a29544958283005e29b4484818514d100b600280270a96087c009802b0002044406f8bdd145629dc02d83a1017609dc28e842b04b200b413e803100920794403403181a603f415c826e805b17742ec82350b52086a013c02d0056015c009800106e2009c399861300d9009e01683a100ca0004015800501be276c2bf85810b062b145278a5504ee147421580e10ec208fc2ec80310dae009a016c01300ca015c0158001000a276c2bf851d005a1ccc5d9875a80db1cac13582870659))) (q (q (ReplayFast.packedGroup 5 0x3c00980010222006410f822b00722d5c23881890089001600780010456002430d866f17ca007c0028a5a8013004c0104005807a0022000c0190026003c000820b0216005c00480050fc9000600c8013001e002400b847102fa1da400681c300aa02a415480af037a00040da806d00fe1c2c1bd87248027003c0158019002600dc2d4800f001205f415d81ef044a052417f4013801e004c015c04f001100860158008801f003c010800908e20282010c00f005a1474010402d805a0064004820b01fa00e405f800580321d340ca80048073005c23887e4805b0024238802b84b61da2010c0190012015c07e827704ba0f8c010813b049a06440218664801f003c004801100ae002407e8021008d003e011800f0056006430580090cb6276c00b8039006e16ac01d802f019a114406b8a7906ea00b201dc0190b5616bc0ca84b902ae2e1414b402b8026008e0288008802700243138012801f002402880170e7e189c04080098056003c004803b004500fe00c87e504361da440385a904160072011c0190456005c020826d004600fc00c820b006e16a400e80450366042423580f708b9011605d8806807f02ec3b4403b8056003c004885d007500ce00c820b006e16a41278033036608c402b806f0862109c049803f003a2b9c02d8127039100fe1c588c700b6072201dc0190456005c3c680230ea6082c01b81ef044a16a4045801d0f25008e179808e803b00642a183910d66043417188cd061e17940eb824e801f00ac00e81110012042c007401d80560074004c023001200ac0d7801900ae147403e8191064600dc218803a8073041c39d402380561474004821f04ee00ac06d40098056008c50280190176005c3f287690a86006413b80570a3a015405b80bd016a1754081836d083210c41d880450472087414281b504be002403a402380461d4a015c0390056042a01cc02b007201340be803f00ae09dc02981170ed1014e015830d11c60b240e681ef08720b9201fc01902fa005c1798055055200fc05781bd0e1d01360be811702ce033a01fc01902fa005c179805505520d5c057818f00c500e600b805f0fca1e6c3a686ff00461da44f78732805711c401c8019005600fc50287d104361da44da85af063a026c04c403f8032005c1798055055202d405b8057046e1c04114402b8f36005c3c6810f0662008c00c87530c16150c32d878905ba035c015841f152100ae00c80370b5e082c04e8199151e00aa01cc03900462814062874d00a61da2011c017004500e602f879a802b028c00a4023855202d402a8076802f11c400b400f8f360374115822503de022c403874d001e) (ReplayFast.packedGroup 4 0x6400980030016001c60381e9001e010400a8017007e002c0098003180e003c00381e9002a21740044017800a11ac0848a0a8013000c0048752802b02dc0bc80bc802700040ac400d81760344006400f800a07a402b808501e1002e00080570016186c05d800d800616843c3400b801a002c00b800f03d2015c0d8801b0029003e0058013000207a402b8755001e06c400dc42b00f6174a00bc001000a002c17a801707be01e200bc0010249005600c81e900660c3c4da8009836207a43c680090f2608941a440138ea62fdc4b4400f800200640f487870eaa1a24019400d80ae015405a829f016e002c006836502f202f42eb81e9001e004c013801480270064380838904be0f6c02c400f803200141ec83e50712010c0348100801b001400c80b500ba00d411482388017000405c40098032082c0d8801c800b00040048005004a0812004c0090036189c1e6800b0096281a005c0010012006c001804910ba0442004c0010e721e7c004800b056627bc0358786801300040048738800b000400c83f100521e7c00282b3001a046c06f8a5513b629e404885ab006d003600083f10013037c49380b6800b0004004811b07e2001407e8a87019a11441b6809700f61bfc0ce4009800203b41f8400580020fc40248a05055a04cc000c023000a)) (q (ReplayFast.packedGroup 2 0x2c4052400180ae0024001800101fa0aec017800b00090006000830b0c6221ac3068b47158a00c44c3400180ae002400180fd057600bc000800b83f6092400580c08013000c0048010800b2e5c0024001800a000460a400d81860012005c5ad003100261788004800f03bc00240038002000c30d800c8007) (ReplayFast.packedGroup 0 0x60004074805701fa0aec017800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480017 : (runProg 6 (evenMask 217) (s2480017,get4 s2480017 0) p2480017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h27 h28 h42 h44 h46 h58 h60 h64 h93 h94 h106 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480017 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,Z917,(R u101 Z1940 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1171 71),(R u101 Z2304 101),Z3323⟩,⟨(R u27 Z509 27),(R (R u93 Z1497 93) u94 94),Z2548,Z3816⟩,⟨(R u71 Z751 71),Z1750,Z2758,(R Z4012 u22 22)⟩⟩,⟨⟨(R u1 Z39 1),Z971,(R Z2034 u56 56),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z342 7),Z1222,Z2392,Z3388⟩,⟨Z575,(R u93 Z1581 93),Z2613,Z3916⟩,⟨Z777,Z1818,Z2796,Z4066⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1023,(R u121 Z2106 121),Z3225⟩,⟨(R u65 Z415 65),(R u121 (R u93 Z1279 93) 121),Z2435,Z3545⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2651,Z3949⟩,⟨(R u65 Z840 65),Z1866,Z2850,Z4087⟩⟩,⟨⟨Z183,(R Z1126 u94 94),Z2219,Z3293⟩,⟨Z454,(R u27 Z1358 27),Z2487,Z3665⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1677 1) 37),Z2689,Z3991⟩,⟨(R Z889 u22 22),(R u101 Z1898 101),(R u57 Z2924 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4146,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,(R u37 (R u7 Z1962 7) 37),Z3105⟩,⟨(R u71 Z322 71),Z1182,(R u101 Z2317 101),Z3328⟩,⟨Z523,Z1513,(R (R Z2565 u58 58) u178 178),Z3824⟩,⟨(R u14 Z762 14),(R Z1760 u106 106),(R u120 Z2780 120),Z4020⟩⟩,⟨⟨(R u1 Z44 1),Z980,(R u120 Z2053 120),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z362 71),(R u120 Z1226 120),Z2404,Z3427⟩,⟨Z586,Z1589,(R (R Z2619 u59 59) u179 179),Z3926⟩,⟨Z794,Z1831,Z2806,Z4071⟩⟩,⟨⟨Z156,(R u93 Z1054 93),(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z428 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3609⟩,⟨(R (R Z647 u69 69) u78 78),Z1642,(R u60 Z2661 60),Z3954⟩,⟨(R u65 Z856 65),Z1870,(R u120 Z2888 120),Z4091⟩⟩,⟨⟨Z187,(R u7 Z1135 7),Z2254,Z3300⟩,⟨(R u42 (R u14 Z458 14) 42),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u57 Z2497 57),Z3689⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1703 65) 101),(R u37 Z2703 37),Z3997⟩,⟨Z897,Z1905,(R u57 Z2928 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z940 u3 3),(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57)⟩,⟨(R u71 Z332 71),(R (R Z1206 u22 22) u56 56),(R (R Z2378 u78 78) u106 106),Z3359⟩,⟨Z547,(R u27 Z1558 27),(R Z2588 u122 122),Z3868⟩,⟨(R u14 Z769 14),Z1773,Z2786,Z4024⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z995 u28 28) u148 148),(R u120 Z2057 120),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R u57 (R u27 Z1239 27) 57),Z2414,Z3449⟩,⟨Z592,Z1606,Z2642,Z3938⟩,⟨Z804,(R (R Z1844 u44 44) u164 164),(R Z2829 u56 56),Z4077⟩⟩,⟨⟨Z160,(R Z1072 u69 69),(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),Z3257⟩,⟨Z443,(R (R Z1336 u94 94) u122 122),Z2464,Z3633⟩,⟨(R (R (R u14 Z674 14) u46 46) u142 142),(R Z1654 u94 94),(R u120 Z2674 120),(R Z3980 u22 22)⟩,⟨Z868,(R u37 Z1880 37),(R u120 Z2903 120),Z4099⟩⟩,⟨⟨Z285,(R u7 Z1146 7),(R (R Z2270 u106 106) u124 124),(R u120 Z3310 120)⟩,⟨Z480,Z1434,(R u121 Z2516 121),Z3696⟩,⟨(R u71 Z736 71),Z1724,(R Z2722 u181 181),(R Z4003 u22 22)⟩,⟨Z903,(R u101 Z1932 101),(R u121 Z2937 121),Z4120⟩⟩⟩,⟨⟨⟨⟨Z35,Z4160,Z35,Z35⟩,(R Z964 u91 91),Z2011,(R u121 Z3137 121)⟩,⟨(R u7 Z338 7),(R u120 Z1215 120),Z2383,Z3382⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1563,(R Z2592 u122 122),Z3904⟩,⟨(R u14 Z773 14),Z1799,(R u120 Z2792 120),Z4029⟩⟩,⟨⟨(R u65 Z70 65),Z1019,(R u57 (R u42 Z2070 42) 57),(R (R Z3207 u94 94) u122 122)⟩,⟨Z387,(R u57 (R u27 Z1251 27) 57),Z2427,Z3495⟩,⟨Z596,Z1620,Z2646,Z3945⟩,⟨(R u1 Z814 1),Z1852,(R u120 Z2837 120),Z4081⟩⟩,⟨⟨(R Z164 u3 3),Z1109,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3261⟩,⟨(R u42 Z450 42),(R (R Z1340 u94 94) u122 122),Z2482,Z3645⟩,⟨Z705,(R Z1658 u94 94),(R u120 Z2680 120),Z3986⟩,⟨Z880,(R u101 Z1891 101),(R u120 Z2909 120),Z4103⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1161 71),Z2276,Z3319⟩,⟨(R u27 Z496 27),(R (R Z1445 u91 91) u124 124),(R u121 Z2529 121),Z3756⟩,⟨(R u71 Z745 71),(R u42 Z1729 42),(R u101 Z2742 101),(R Z4007 u22 22)⟩,⟨Z907,(R u101 Z1936 101),(R u121 Z2941 121),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4141,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u27 Z919 27),(R u101 Z1941 101),(R u121 Z3036 121)⟩,⟨(R u71 Z319 71),(R u71 Z1172 71),(R u101 Z2307 101),Z3324⟩,⟨(R u27 Z512 27),(R (R u93 Z1498 93) u94 94),Z2560,Z3820⟩,⟨Z758,Z1751,Z2770,(R Z4015 u22 22)⟩⟩,⟨⟨(R u1 Z40 1),Z973,(R Z2035 u56 56),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u7 Z343 7),(R u120 Z1223 120),Z2394,Z3390⟩,⟨Z578,(R u93 Z1582 93),(R (R Z2615 u59 59) u179 179),Z3919⟩,⟨Z778,Z1819,Z2797,Z4067⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1044 u5 5) u22 22) u29 29),(R u121 Z2109 121),Z3227⟩,⟨(R u65 Z418 65),(R u121 (R u93 Z1280 93) 121),Z2444,Z3546⟩,⟨(R u93 Z637 93),Z1637,(R u60 Z2655 60),Z3950⟩,⟨(R u65 Z843 65),Z1867,Z2858,Z4088⟩⟩,⟨⟨Z184,(R Z1127 u94 94),Z2220,Z3294⟩,⟨(R u42 Z455 42),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2488,Z3666⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1678 1) 37),(R u120 Z2692 120),Z3992⟩,⟨Z892,(R u101 Z1899 101),(R u57 Z2925 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4147,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z926 27),(R u37 (R u7 Z1971 7) 37),(R u57 Z3106 57)⟩,⟨(R u71 Z327 71),Z1187,Z2358,Z3351⟩,⟨Z526,(R u14 Z1516 14),(R (R Z2567 u58 58) u178 178),Z3825⟩,⟨Z764,(R Z1762 u106 106),(R u120 Z2781 120),Z4021⟩⟩,⟨⟨(R u1 Z45 1),Z982,(R u120 Z2054 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z364 71),(R u120 Z1227 120),Z2408,Z3430⟩,⟨Z587,(R u93 Z1594 93),(R (R Z2620 u59 59) u179 179),Z3928⟩,⟨Z801,(R (R Z1839 u44 44) u164 164),Z2817,Z4072⟩⟩,⟨⟨Z157,Z1056,(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z436,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u14 Z653 14),Z1649,(R u60 Z2662 60),Z3955⟩,⟨Z859,(R u37 Z1873 37),(R u120 Z2889 120),Z4092⟩⟩,⟨⟨Z188,(R u7 Z1137 7),Z2256,(R u120 Z3304 120)⟩,⟨(R u42 (R u14 Z459 14) 42),(R (R (R u27 Z1367 27) u59 59) u155 155),(R u57 Z2499 57),Z3690⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1704 65) 101),(R u37 Z2706 37),Z3998⟩,⟨Z899,(R u37 Z1906 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,Z944,(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1210,(R (R Z2380 u78 78) u106 106),Z3372⟩,⟨Z548,(R u27 Z1559 27),(R Z2589 u122 122),Z3896⟩,⟨(R u14 Z770 14),(R Z1787 u3 3),Z2788,Z4026⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z996 u28 28) u148 148),Z2059,Z3198⟩,⟨(R u71 Z369 71),(R u57 Z1244 57),Z2415,Z3488⟩,⟨Z593,Z1608,Z2643,Z3940⟩,⟨(R Z806 u78 78),Z1845,(R Z2830 u56 56),Z4078⟩⟩,⟨⟨Z161,Z1103,Z2170,Z3258⟩,⟨(R u42 Z444 42),(R (R Z1337 u94 94) u122 122),Z2465,Z3635⟩,⟨(R (R (R u14 Z675 14) u46 46) u142 142),(R Z1655 u94 94),Z2676,Z3981⟩,⟨Z873,(R u37 (R Z1888 u5 5) 37),(R u120 Z2906 120),Z4100⟩⟩,⟨⟨Z289,(R u7 Z1148 7),(R (R Z2272 u106 106) u124 124),(R Z3313 u124 124)⟩,⟨(R (R Z488 u78 78) u106 106),Z1437,(R u121 Z2519 121),Z3750⟩,⟨(R u71 Z739 71),(R u42 Z1726 42),(R u101 Z2729 101),(R Z4004 u22 22)⟩,⟨Z904,(R u101 Z1933 101),(R u121 Z2938 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4161,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z968 u91 91),Z2022,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u7 Z339 7),(R u120 Z1217 120),Z2385,Z3384⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u27 Z1571 27),(R Z2593 u122 122),Z3910⟩,⟨(R u14 Z774 14),Z1813,(R u120 Z2793 120),Z4032⟩⟩,⟨⟨(R u65 Z71 65),Z1020,(R u57 (R u42 Z2074 42) 57),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u1 Z389 1),(R u121 (R u93 Z1268 93) 121),Z2430,Z3500⟩,⟨Z597,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2647,Z3946⟩,⟨(R u1 Z825 1),Z1853,(R u120 Z2839 120),Z4082⟩⟩,⟨⟨Z179,(R Z1123 u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3262⟩,⟨(R u14 Z451 14),(R u27 Z1352 27),Z2484,Z3651⟩,⟨(R u7 Z710 7),Z1659,Z2683,Z3987⟩,⟨Z884,(R u101 Z1892 101),(R u120 Z2910 120),Z4104⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1163 71),(R u37 Z2287 37),Z3320⟩,⟨(R u27 Z499 27),(R (R u93 Z1494 93) u94 94),Z2537,Z3757⟩,⟨(R u71 Z746 71),Z1731,(R u101 Z2745 101),(R Z4009 u22 22)⟩,⟨Z908,(R u101 Z1937 101),(R u121 Z2942 121),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,Z1957,(R u121 Z3037 121)⟩,⟨(R u71 Z320 71),(R u71 Z1174 71),(R u101 Z2310 101),Z3325⟩,⟨(R Z515 u3 3),(R u93 Z1499 93),(R (R Z2562 u58 58) u178 178),Z3821⟩,⟨(R u14 Z759 14),Z1754,(R (R Z2776 u22 22) u56 56),(R Z4016 u22 22)⟩⟩,⟨⟨(R u1 Z42 1),Z974,(R u120 Z2049 120),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u7 Z344 7),(R u120 Z1224 120),Z2398,Z3424⟩,⟨Z582,(R u93 Z1583 93),(R (R Z2616 u59 59) u179 179),Z3920⟩,⟨Z790,Z1822,Z2799,Z4068⟩⟩,⟨⟨Z141,(R (R (R Z1047 u5 5) u22 22) u29 29),(R Z2112 u106 106),Z3231⟩,⟨(R u65 Z422 65),Z1288,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3547⟩,⟨(R u93 Z641 93),Z1638,(R u60 Z2656 60),Z3952⟩,⟨(R u65 Z847 65),Z1868,(R u120 Z2886 120),Z4089⟩⟩,⟨⟨Z185,(R Z1128 u94 94),Z2221,(R u120 Z3298 120)⟩,⟨(R u42 Z456 42),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3668⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),(R Z2697 u124 124),Z3993⟩,⟨Z894,(R u101 Z1901 101),(R u57 Z2926 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z932 27),(R u37 (R u7 Z1973 7) 37),(R u57 Z3110 57)⟩,⟨(R u71 Z330 71),Z1199,Z2369,Z3352⟩,⟨(R Z540 u91 91),(R u14 Z1519 14),Z2573,Z3854⟩,⟨Z765,(R Z1763 u106 106),(R u120 Z2783 120),Z4022⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z992 u28 28) u148 148),Z2055,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z365 71),(R u120 Z1228 120),Z2409,Z3445⟩,⟨Z588,(R u93 Z1595 93),Z2623,Z3930⟩,⟨Z802,(R (R Z1842 u44 44) u164 164),Z2821,Z4073⟩⟩,⟨⟨Z158,(R u93 Z1058 93),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z440,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3613⟩,⟨(R u14 Z658 14),Z1650,Z2663,Z3958⟩,⟨Z864,(R u37 Z1874 37),(R u120 Z2892 120),Z4093⟩⟩,⟨⟨Z247,(R u7 Z1139 7),Z2258,(R u120 Z3305 120)⟩,⟨(R u42 Z460 42),Z1431,(R u57 Z2503 57),Z3691⟩,⟨(R Z728 u143 143),Z1712,(R u37 Z2710 37),(R Z3999 u22 22)⟩,⟨Z901,(R u37 Z1908 37),(R u121 Z2935 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4156,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,(R u101 (R u71 Z1999 71) 101),(R u121 Z3132 121)⟩,⟨Z334,(R u120 Z1212 120),(R (R Z2381 u78 78) u106 106),Z3373⟩,⟨Z551,(R u27 Z1560 27),Z2590,Z3900⟩,⟨(R u14 Z771 14),(R Z1788 u3 3),(R u120 Z2790 120),Z4027⟩⟩,⟨⟨(R u65 Z68 65),Z1017,Z2064,(R Z3205 u122 122)⟩,⟨(R u71 Z370 71),(R u57 Z1245 57),Z2418,Z3489⟩,⟨Z594,Z1609,Z2644,(R Z3941 u22 22)⟩,⟨(R Z808 u78 78),Z1846,(R u120 Z2833 120),Z4079⟩⟩,⟨⟨(R Z162 u3 3),Z1106,Z2188,Z3259⟩,⟨(R u14 Z446 14),(R Z1338 u122 122),Z2470,Z3641⟩,⟨(R (R (R u14 Z676 14) u46 46) u142 142),(R Z1656 u94 94),Z2677,Z3984⟩,⟨Z878,(R u101 Z1889 101),(R u120 Z2907 120),Z4101⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u7 Z1149 7),(R (R Z2273 u106 106) u124 124),Z3317⟩,⟨(R (R Z491 u78 78) u106 106),(R (R Z1442 u91 91) u124 124),(R u121 Z2523 121),Z3752⟩,⟨(R u71 Z740 71),(R u42 Z1727 42),(R u101 Z2732 101),(R Z4005 u22 22)⟩,⟨Z905,(R u101 Z1934 101),(R u121 Z2939 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4167,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z969 u91 91),Z2026,(R u121 Z3142 121)⟩,⟨(R u7 Z340 7),Z1219,Z2388,Z3385⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u27 Z1572 27),Z2594,Z3913⟩,⟨Z775,Z1814,(R u120 Z2794 120),Z4033⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1021,(R u57 Z2080 57),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u1 Z395 1),(R u121 Z1270 121),Z2432,Z3521⟩,⟨Z598,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2649 60),Z3947⟩,⟨(R u1 Z828 1),Z1861,(R u120 Z2841 120),Z4083⟩⟩,⟨⟨Z181,(R Z1124 u94 94),Z2217,Z3263⟩,⟨(R u14 Z452 14),(R u27 Z1353 27),Z2485,Z3661⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1666 1) 37),(R u120 Z2685 120),Z3988⟩,⟨(R Z885 u22 22),(R u101 Z1895 101),(R u120 Z2911 120),Z4106⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1167 71),(R u37 Z2294 37),Z3321⟩,⟨(R u27 Z503 27),(R (R u93 Z1495 93) u94 94),Z2541,Z3767⟩,⟨(R u71 Z748 71),(R u42 Z1732 42),Z2748,(R Z4010 u22 22)⟩,⟨Z909,(R u101 Z1938 101),(R u121 Z2943 121),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4145,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z922 27),Z1958,(R u121 Z3039 121)⟩,⟨(R u71 Z321 71),(R u71 Z1175 71),(R u101 Z2311 101),Z3327⟩,⟨Z520,(R u14 Z1512 14),(R (R Z2563 u58 58) u178 178),Z3823⟩,⟨(R u14 Z761 14),(R Z1759 u106 106),(R (R Z2777 u22 22) u56 56),Z4019⟩⟩,⟨⟨(R u1 Z43 1),Z977,(R u120 Z2051 120),Z3158⟩,⟨(R u71 Z361 71),Z1225,Z2401,Z3425⟩,⟨Z583,Z1588,(R (R Z2618 u59 59) u179 179),Z3924⟩,⟨Z791,Z1825,Z2804,Z4069⟩⟩,⟨⟨Z155,(R u93 Z1051 93),(R u42 Z2126 42),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z424 65),Z1305,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3550⟩,⟨(R u93 Z644 93),Z1639,Z2657,Z3953⟩,⟨(R u65 Z849 65),Z1869,(R u120 Z2887 120),Z4090⟩⟩,⟨⟨Z186,Z1129,Z2222,(R u120 Z3299 120)⟩,⟨(R u14 Z457 14),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u57 Z2493 57),Z3670⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),Z2700,Z3994⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z935 27),(R u37 (R u7 Z1974 7) 37),(R u57 Z3111 57)⟩,⟨(R u71 Z331 71),(R (R Z1205 u22 22) u56 56),(R (R Z2377 u78 78) u106 106),Z3353⟩,⟨Z546,Z1553,Z2586,Z3866⟩,⟨Z768,Z1765,Z2784,Z4023⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z994 u28 28) u148 148),(R u120 Z2056 120),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u71 Z367 71),Z1235,Z2411,Z3446⟩,⟨Z589,(R Z1604 u91 91),Z2641,Z3936⟩,⟨Z803,(R (R Z1843 u44 44) u164 164),Z2824,Z4074⟩⟩,⟨⟨Z159,(R u93 Z1064 93),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),Z3255⟩,⟨(R u14 Z441 14),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2463,Z3632⟩,⟨(R u14 Z664 14),(R Z1653 u94 94),(R u60 Z2667 60),Z3959⟩,⟨Z866,(R u37 Z1879 37),(R u120 Z2896 120),Z4094⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u7 Z1143 7),Z2267,Z3306⟩,⟨Z469,Z1432,Z2511,Z3694⟩,⟨(R u71 Z733 71),(R u42 Z1723 42),(R u37 Z2712 37),(R Z4002 u22 22)⟩,⟨Z902,(R u37 Z1911 37),(R u121 Z2936 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4157,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121)⟩,⟨(R u7 Z335 7),Z1213,Z2382,Z3380⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1562,(R Z2591 u122 122),(R Z3902 u22 22)⟩,⟨(R u14 Z772 14),(R Z1791 u3 3),(R u120 Z2791 120),Z4028⟩⟩,⟨⟨(R u65 Z69 65),Z1018,(R u57 (R u42 Z2067 42) 57),(R (R Z3206 u94 94) u122 122)⟩,⟨Z386,(R u57 (R u27 Z1250 27) 57),Z2420,Z3491⟩,⟨Z595,Z1614,Z2645,Z3942⟩,⟨Z811,Z1848,(R u120 Z2834 120),Z4080⟩⟩,⟨⟨(R Z163 u3 3),Z1108,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3260⟩,⟨(R u42 (R u14 Z447 14) 42),(R (R Z1339 u94 94) u122 122),Z2471,Z3644⟩,⟨(R (R (R u14 Z678 14) u46 46) u142 142),Z1657,(R u120 Z2679 120),Z3985⟩,⟨Z879,(R u101 Z1890 101),(R u120 Z2908 120),Z4102⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1158 71),(R (R Z2275 u106 106) u124 124),Z3318⟩,⟨Z493,(R (R Z1444 u91 91) u124 124),(R u121 Z2525 121),Z3754⟩,⟨(R u71 Z742 71),Z1728,(R u101 Z2736 101),(R Z4006 u22 22)⟩,⟨Z906,(R u101 Z1935 101),(R u121 Z2940 121),Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z970,Z2029,(R u121 Z3143 121)⟩,⟨(R u7 Z341 7),(R u120 Z1221 120),Z2389,Z3386⟩,⟨Z573,(R Z1577 u29 29),Z2606,Z3914⟩,⟨Z776,Z1817,(R u120 Z2795 120),Z4065⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1022,(R u121 Z2102 121),Z3211⟩,⟨(R u1 Z402 1),(R u121 Z1271 121),Z2434,Z3524⟩,⟨Z599,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2650,Z3948⟩,⟨(R Z833 u145 145),Z1865,Z2843,Z4084⟩⟩,⟨⟨Z182,Z1125,Z2218,(R u120 Z3292 120)⟩,⟨(R u42 (R u14 Z453 14) 42),(R u27 Z1355 27),Z2486,Z3663⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1672 1) 37),(R u120 Z2686 120),Z3989⟩,⟨(R Z887 u22 22),(R u101 Z1896 101),(R u57 Z2923 57),Z4107⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1169 71),(R (R Z2299 u46 46) u173 173),Z3322⟩,⟨(R u27 Z505 27),(R (R u93 Z1496 93) u94 94),Z2547,Z3810⟩,⟨(R u71 Z749 71),Z1735,Z2753,(R Z4011 u22 22)⟩,⟨Z910,(R u101 Z1939 101),(R u121 Z2944 121),Z4131⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480017 ok2480017)
