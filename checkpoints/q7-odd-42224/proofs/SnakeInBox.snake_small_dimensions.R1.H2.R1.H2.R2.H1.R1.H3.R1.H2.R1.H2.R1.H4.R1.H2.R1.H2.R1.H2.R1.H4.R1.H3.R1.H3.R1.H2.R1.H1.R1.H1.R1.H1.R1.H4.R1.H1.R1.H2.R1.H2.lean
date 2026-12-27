import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2485788 : Store4 := (node (node (node (node (node (lf 286725) (lf 7449600047) (lf 6241869851) (lf 16846250171)) (node (lf 1812127763) (lf 549473243359494186) (lf 123710025212121) (lf 3277151)) (node (lf 1286285) (lf 680003) (lf 136355080093924) (lf 13087506460)) (node (lf 15235080355) (lf 123709085556881) (lf 1007699) (lf 12885450816))) (node (node (lf 73735) (lf 106114751783085) (lf 53332555767885) (lf 572024230805094494)) (node (lf 14228357266) (lf 138551351525532) (lf 106993846205060452603936802) (lf 11543085063)) (node (lf 14966579351) (lf 116561924366530) (lf 8389501035) (lf 1376335)) (node (lf 100617059377319) (lf 48384216547396) (lf 16712114405) (lf 15302418532))) (node (node (lf 24740957888517) (lf 12282388627) (lf 123709890928845) (lf 3252619)) (node (lf 18143619768329) (lf 69823216705583) (lf 15638241477) (lf 15301640199)) (node (lf 53328528744465) (lf 1794253) (lf 139104127590573) (lf 116559775957036)) (node (lf 11879653513) (lf 531476438982377494) (lf 2039929) (lf 15436734566))) (node (node (lf 1695903) (lf 828762948696850582) (lf 105785658228184424664121374) (lf 3178785)) (node (lf 32437539397651) (lf 140200551833759) (lf 1071983720075411622) (lf 10201096216)) (node (lf 123708011454617) (lf 15906480325) (lf 7449976881) (lf 126456051843126)) (node (lf 1053937981860438178) (lf 5973385241) (lf 8389615723) (lf 138553498501216)))) (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 14967087323) (lf 68727664902236)) (node (lf 1466515) (lf 12953542829) (lf 8302034753247350751392) (lf 3285391)) (node (lf 2080595991) (lf 1728707) (lf 1925227) (lf 123155772080156)) (node (lf 15369347241) (lf 696403) (lf 549504032302579762) (lf 116561118134336))) (node (node (lf 1122439) (lf 106114751766673) (lf 53332555702301) (lf 572022031244836926)) (node (lf 1677910035) (lf 35738356244535) (lf 15772475619) (lf 12482723847)) (node (lf 18144022470681) (lf 113263053914246) (lf 8389501029) (lf 15302197348)) (node (lf 127005875364007) (lf 14832804051) (lf 16443547861) (lf 16644595832))) (node (node (lf 9887797121270329483268) (lf 1499191) (lf 123709890863261) (lf 3178765)) (node (lf 396334361072549896) (lf 96114251527134608856825886) (lf 61029808136231) (lf 16643981319)) (node (lf 87046201075363972919820304) (lf 1925339) (lf 1957999) (lf 136350985551916)) (node (lf 128104984289417) (lf 8120901717) (lf 66528373178456) (lf 16913129596))) (node (node (lf 2214731789) (lf 106115288719513) (lf 1008928926708908190) (lf 3309867)) (node (lf 837756402579759250) (lf 1581121) (lf 7047274597) (lf 116558433779736)) (node (lf 8265006124671624773776) (lf 778319) (lf 7315529777) (lf 105565599039546)) (node (lf 59376849494028) (lf 66526963769369) (lf 8523833435) (lf 138553766936676)))) (node (node (node (lf 1597587) (lf 35737416622125) (lf 9224371956933029675162) (lf 8389492828)) (node (lf 12013756563) (lf 16980074669) (lf 1013430876934635680) (lf 3187075)) (node (lf 6375858207) (lf 6778626117) (lf 7181459499) (lf 138548935098396)) (node (lf 15302230184) (lf 679955) (lf 2056419) (lf 136352327729216))) (node (node (lf 1122313) (lf 483379) (lf 68725718556701) (lf 140204511707358)) (node (lf 3691175955) (lf 35738356211759) (lf 486445941139456068) (lf 1105987)) (node (lf 53330676293663) (lf 7047012361) (lf 8389500973) (lf 17047027838)) (node (lf 11879653543) (lf 6376071191) (lf 991351) (lf 17047249022))) (node (node (lf 385041) (lf 531458844581576726) (lf 8265136760400524181660) (lf 3211535)) (node (lf 14563877015) (lf 106115691372719) (lf 4353927054535982366758) (lf 17046683655)) (node (lf 123708011454623) (lf 6241755205) (lf 7449927727) (lf 105565330604086)) (node (lf 58826892337187) (lf 6510288921) (lf 136905574121688) (lf 125358553464916))) (node (node (lf 5436088337) (lf 136901614297241) (lf 53332555735073) (lf 3195211)) (node (lf 18143888236557) (lf 4362584096) (lf 8121032805) (lf 136349643374616)) (node (lf 6644097059) (lf 1827023) (lf 60480387940400) (lf 13893058618)) (node (lf 1433647) (lf 136903762026649) (lf 114248139091603012690067514) (lf 139653412798566)))) (node (node (node (lf 4630585349) (lf 4362477613) (lf 53332555816989) (lf 16980549853)) (node (lf 14295474323) (lf 16980123805) (lf 6778806307) (lf 10201653272)) (node (lf 10671579287) (lf 55531042086981) (lf 16040943787) (lf 12483625018)) (node (lf 10847144907794593103878) (lf 981901281160872082) (lf 1859763) (lf 14228676692))) (node (node (lf 9739988966106397196292) (lf 3691405331) (lf 123709890978005) (lf 1148555359906676926)) (node (lf 100615985488019) (lf 69823350956063) (lf 59380608049220) (lf 14227767303)) (node (lf 35736342732817) (lf 745549) (lf 68726792233005) (lf 11543273516)) (node (lf 101716705222823) (lf 7986733079) (lf 8523800631) (lf 15034081376))) (node (node (lf 1433745) (lf 105015642742935) (lf 8523620447) (lf 3326223)) (node (lf 14564139161) (lf 140200686117023) (lf 1071984270166999238) (lf 94568200896536)) (node (lf 123705863938193) (lf 14027432133) (lf 140203773485287) (lf 13893025846)) (node (lf 10994736881380318601250) (lf 6510288981) (lf 136904768684216) (lf 139652204838996))) (node (node (lf 14027071633) (lf 136901614182553) (lf 436900847076180000) (lf 3342667)) (node (lf 50579682598938) (lf 12953526449) (lf 136904835916005) (lf 94568469331996)) (node (lf 1466531) (lf 6510223437) (lf 974947) (lf 126456320278586)) (node (lf 3154468903) (lf 136354476007576) (lf 16980598971) (lf 3154468903))))) (node (node (node (node (lf 286727) (lf 16040468655) (lf 8255168603) (lf 16846119099)) (node (lf 369322658980085779) (lf 549473243359494170) (lf 123710025179345) (lf 3318163)) (node (lf 2214846487) (lf 811075) (lf 128108541542568) (lf 10469629980)) (node (lf 11611218083) (lf 123159329751244) (lf 1007667) (lf 13087801408))) (node (node (lf 188423) (lf 106114751783081) (lf 68725987057749) (lf 572024230805094462)) (node (lf 14228357272) (lf 138550948757660) (lf 15504023779) (lf 11543830572)) (node (lf 14966841503) (lf 125358017388738) (lf 7315742765) (lf 1695912)) (node (lf 127005338443943) (lf 50583239802948) (lf 16712114389) (lf 15435874371))) (node (node (lf 42334217674757) (lf 12550824099) (lf 139103322218709) (lf 3285391)) (node (lf 17593863946248) (lf 69823216705567) (lf 9003074085041039229124) (lf 15301927012)) (node (lf 53330676293657) (lf 1925325) (lf 139104127393965) (lf 123156845821996)) (node (lf 15637815465) (lf 1777753) (lf 66528373178456) (lf 16643981391))) (node (node (lf 1695919) (lf 855785096552431766) (lf 140202833862875) (lf 3277089)) (node (lf 50031738724379) (lf 7084410014100092207262) (lf 1908841) (lf 13087473688)) (node (lf 123708011454609) (lf 15906480269) (lf 7449944113) (lf 136351656640566)) (node (lf 1417261) (lf 66526426865689) (lf 8389615707) (lf 139653010145376)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 14967070931) (lf 8389607532)) (node (lf 1728659) (lf 12953542813) (lf 1013431976714764448) (lf 3309935)) (node (lf 4228112411) (lf 1859779) (lf 7449976939) (lf 125354795368476)) (node (lf 11544101026) (lf 6107603027) (lf 2056437) (lf 123158187999296))) (node (node (lf 1237127) (lf 106114751733905) (lf 68725987057693) (lf 4686022498755334094910)) (node (lf 30238650343447) (lf 35738356244527) (lf 15504007331) (lf 12483354682)) (node (lf 35736342749213) (lf 5436399685) (lf 7315693645) (lf 15436415078)) (node (lf 6715398561535624495238) (lf 14564368581) (lf 1135043461982748884) (lf 16912449603))) (node (node (lf 112710479126669) (lf 34638307581975) (lf 139103322218653) (lf 3195149)) (node (lf 48380659310600) (lf 96114251522628260181950494) (lf 4353927054535982596166) (lf 16644104312)) (node (lf 123705863954589) (lf 1053962173398220994) (lf 7449960551) (lf 138550008840236)) (node (lf 8560118009301034123400) (lf 5973385241) (lf 8121024600) (lf 17046683727))) (node (node (lf 2214731785) (lf 136902151184567) (lf 1144036915530023070) (lf 3277119)) (node (lf 981871590655615122) (lf 35738356162593) (lf 8121032807) (lf 123155503644696)) (node (lf 8265006124671490523280) (lf 909391) (lf 60480388137040) (lf 12482797626)) (node (lf 11879686315) (lf 8120901657) (lf 8523833403) (lf 139653278580836)))) (node (node (node (lf 1597603) (lf 3288719405) (lf 1810525) (lf 16980599021)) (node (lf 14161240211) (lf 16980074653) (lf 1859683) (lf 3219847)) (node (lf 10805829783) (lf 6778691653) (lf 4501501009324950700074) (lf 139648446742556)) (node (lf 1368103) (lf 14698586323) (lf 2056403) (lf 138551351017536))) (node (node (lf 1140924421) (lf 417827) (lf 68725718491165) (lf 140204511707326)) (node (lf 3691241495) (lf 35738356211743) (lf 59380608049250) (lf 1597575)) (node (lf 18143888220177) (lf 7047094341) (lf 7315497005) (lf 100067101294636)) (node (lf 12416524455) (lf 5973270551) (lf 8121147447) (lf 14227767375))) (node (node (lf 9961593105864873607174) (lf 531454995955236886) (lf 1826911) (lf 3244303)) (node (lf 119307817394327) (lf 106115691372703) (lf 131407277777063) (lf 17046757502)) (node (lf 106113677893785) (lf 7315628109) (lf 8523735087) (lf 12214362166)) (node (lf 58827831877675) (lf 991321) (lf 136905574121656) (lf 126458065109076))) (node (node (lf 2951695242168969035784) (lf 106115288604825) (lf 53332287299617) (lf 3244363)) (node (lf 51129505521691) (lf 4362469408) (lf 860261) (lf 138548666662936)) (node (lf 6644129827) (lf 1958095) (lf 60480119504944) (lf 116560715481146)) (node (lf 3288719399) (lf 136904298930329) (lf 17114833147) (lf 138555109113976)))) (node (node (node (lf 4630618117) (lf 3288702993) (lf 68725718605909) (lf 16980484317)) (node (lf 14295474329) (lf 16979959965) (lf 7181492323) (lf 10470088732)) (node (lf 12819095707) (lf 55531042021381) (lf 9224444023324234498218) (lf 12886278208)) (node (lf 96218610196643) (lf 1744981) (lf 1728691) (lf 15033172035))) (node (node (lf 92919001391241) (lf 3959840803) (lf 139103322218715) (lf 3195139)) (node (lf 711652314142883974) (lf 34638576148527) (lf 134706081112293) (lf 14228185172)) (node (lf 53328528777233) (lf 876621) (lf 139104127639781) (lf 13087637548)) (node (lf 97318121824393) (lf 531476438982475846) (lf 974951) (lf 15301640271))) (node (node (lf 1302663) (lf 7010591510958326464662) (lf 6510338079) (lf 3195163)) (node (lf 119309428007049) (lf 105015911309487) (lf 1071984270166999206) (lf 100065759117336)) (node (lf 123708011454621) (lf 14832771277) (lf 140203773452463) (lf 116560447045686)) (node (lf 102816082665643) (lf 66526963769429) (lf 1121530463204868280) (lf 125359358771296))) (node (node (lf 14027202705) (lf 864792845495894168) (lf 436900847076114464) (lf 3195229)) (node (lf 50579481247756) (lf 12953526433) (lf 128108608659625) (lf 100066027552796)) (node (lf 1859747) (lf 794705) (lf 974931) (lf 136351925076026)) (node (lf 4228243499) (lf 1794139) (lf 17114816747) (lf 4228243499))))) (node (node (node (node (lf 286739) (lf 11745452199) (lf 6376087579) (lf 2072701)) (node (lf 1237139) (lf 549471593488007194) (lf 123710025179297) (lf 3342687)) (node (lf 4228128799) (lf 1614019) (lf 136355080093864) (lf 13892812828)) (node (lf 15369314467) (lf 114912791199888) (lf 811091) (lf 12885549120))) (node (node (lf 319495) (lf 106114751766697) (lf 53332555767837) (lf 572024230804963390)) (node (lf 1237015) (lf 138551351410844) (lf 15772459235) (lf 12214255623)) (node (lf 8191210140627843104918) (lf 1630279) (lf 68726792478821) (lf 14228455508)) (node (lf 127005875314855) (lf 50583441154116) (lf 16980549861) (lf 15436636262))) (node (node (lf 42334217805837) (lf 12550824083) (lf 123709890928797) (lf 3350935)) (node (lf 48380659310614) (lf 69823216672815) (lf 1892455) (lf 15435874311)) (node (lf 53330676293649) (lf 1794243) (lf 1067481769849749676) (lf 125355869110316)) (node (lf 15637881001) (lf 6510288981) (lf 8121139304) (lf 16644694136))) (node (node (lf 927837191354318982) (lf 855784546461073558) (lf 140202833862815) (lf 3227943)) (node (lf 10404368998033204142098) (lf 9371810785588751483038) (lf 7047274597) (lf 10201194520)) (node (lf 8264866511433774596240) (lf 663631) (lf 7449747505) (lf 138550679928886)) (node (lf 26391299309580) (lf 8120967257) (lf 8389615675) (lf 126459138850916)))) (node (node (node (lf 1335431) (lf 16040583343) (lf 14967070875) (lf 8389607516)) (node (lf 10403111059) (lf 16980123835) (lf 1013431976714698912) (lf 3342703)) (node (lf 4228112407) (lf 1613893) (lf 7315742763) (lf 126454307012636)) (node (lf 15302197410) (lf 5704933395) (lf 2007267) (lf 125357211287616))) (node (node (lf 1368199) (lf 797232803100295312) (lf 68725718556749) (lf 140204578693311)) (node (lf 2080579607) (lf 35738356244511) (lf 8634112179769926238370) (lf 12885426183)) (node (lf 53328528793629) (lf 5973270597) (lf 7315693613) (lf 16644374648)) (node (lf 8486285992611741450374) (lf 9003002018649834406084) (lf 8523817079) (lf 16913031292))) (node (node (lf 112711552868493) (lf 279253416822489110) (lf 139103053717709) (lf 3326221)) (node (lf 10805780631) (lf 106115691405495) (lf 4353927054535982596134) (lf 16912449543)) (node (lf 106113677910169) (lf 1679437) (lf 8523735147) (lf 139649520484396)) (node (lf 32438747504683) (lf 794713) (lf 136905641107641) (lf 17047347326))) (node (node (lf 3288473609) (lf 101717107875993) (lf 1843297) (lf 3350935)) (node (lf 981886983818403986) (lf 35738289045536) (lf 860263) (lf 125354526933016)) (node (lf 1335331) (lf 1712335) (lf 60480388137008) (lf 13087752250)) (node (lf 11611234445) (lf 136904298930389) (lf 8255266875) (lf 136354877866086)))) (node (node (node (lf 106663500726406) (lf 4362477615) (lf 53332555817045) (lf 16980599005)) (node (lf 10537345171) (lf 12953428125) (lf 6913040483) (lf 3277179)) (node (lf 12819112095) (lf 5704818693) (lf 16040960235) (lf 11544100908)) (node (lf 56628540137507) (lf 14295916691) (lf 2056371) (lf 139650862661696))) (node (node (lf 1677795333) (lf 417811) (lf 105180088500219139439820828) (lf 140204511576254)) (node (lf 100615582834835) (lf 69823350956087) (lf 57181383442500) (lf 1105999)) (node (lf 35736342732825) (lf 468422745127436356) (lf 68726792429645) (lf 102266124582956)) (node (lf 11342766217) (lf 6376022039) (lf 8523800679) (lf 14228774996))) (node (node (lf 1187975) (lf 531458844581478422) (lf 6510338139) (lf 3260687)) (node (lf 12416458905) (lf 140200686117047) (lf 128108608413863) (lf 85772107743256)) (node (lf 123705863938201) (lf 6241755149) (lf 69826438324327) (lf 13087719478)) (node (lf 58827831861283) (lf 729113) (lf 136905573990584) (lf 136353669906516))) (node (node (lf 11879456905) (lf 136902151184553) (lf 436900847076180048) (lf 3260747)) (node (lf 51129505521677) (lf 12953575609) (lf 8121032805) (lf 139648178307096)) (node (lf 1368227) (lf 1712209) (lf 59380607877168) (lf 123157785346106)) (node (lf 4228259887) (lf 136354476007636) (lf 16980599019) (lf 139654620758136)))) (node (node (node (lf 37384200716293) (lf 4362477585) (lf 51133398294557) (lf 1139548161054703836)) (node (lf 10470228114) (lf 105565599924380) (lf 6913024035) (lf 1376263)) (node (lf 14966579355) (lf 97926681115943859833552900) (lf 1941613) (lf 1376323)) (node (lf 100616656707747) (lf 414379549934633028) (lf 1126034062429536434) (lf 15033983072))) (node (node (lf 83572548509830) (lf 12550856883) (lf 123709890977949) (lf 3219847)) (node (lf 819742003734659206) (lf 34638576148511) (lf 130307766132933) (lf 15033171975)) (node (lf 53330676293661) (lf 12175328519692063703106) (lf 139104127639725) (lf 11543371820)) (node (lf 128104984289447) (lf 531476438982475798) (lf 7986798647) (lf 15302516836))) (node (node (lf 1433735) (lf 855785096552530086) (lf 69825498701855) (lf 3277083)) (node (lf 7969822190145161576584) (lf 140200551866551) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 106113677861009) (lf 15906513101) (lf 1076488969238724782) (lf 123157516910646)) (node (lf 129205167038635) (lf 53332287332377) (lf 2056315) (lf 126458870415456))) (node (node (lf 7674638256168252833928) (lf 1116998273120665752) (lf 436900846807679008) (lf 3277149)) (node (lf 50579682598924) (lf 869299194036617376) (lf 136904835915945) (lf 102265050841116)) (node (lf 11476983971) (lf 6510223377) (lf 974899) (lf 138550948364346)) (node (lf 4228243495) (lf 6376104027) (lf 17114816731) (lf 4228243495))))) (node (node (node (node (lf 548899) (lf 16040452267) (lf 4501428942933745877018) (lf 68727732019293)) (node (lf 1269907) (lf 9224227823600260169882) (lf 1013431976714764496) (lf 3228003)) (node (lf 6375612447) (lf 1630403) (lf 136355080077480) (lf 116558702215196)) (node (lf 15369347235) (lf 1728595) (lf 679987) (lf 13893107776))) (node (node (lf 581639) (lf 97318390276241) (lf 68725987057741) (lf 572024230268092478)) (node (lf 30238247673875) (lf 1564735) (lf 15369789603) (lf 12214919222)) (node (lf 1318945) (lf 843847) (lf 68726792478765) (lf 15033761888)) (node (lf 127005875298467) (lf 14564368595) (lf 16980549845) (lf 16643981379))) (node (node (lf 9887797112474236461060) (lf 837769598262853778) (lf 139103322218701) (lf 3227913)) (node (lf 48380189523976) (lf 69823216672799) (lf 61029808365607) (lf 15436144742)) (node (lf 87046200935750735069642768) (lf 1925315) (lf 1135037413930401964) (lf 126455380754476)) (node (lf 15637749897) (lf 729173) (lf 8121139288) (lf 16912449615))) (node (node (lf 1187857) (lf 106115288719529) (lf 140202699612319) (lf 3195179)) (node (lf 120409073885339) (lf 9371806279240076607646) (lf 66527500755045) (lf 13892780056)) (node (lf 8265006124671624773784) (lf 647239) (lf 7315726385) (lf 139650191573046)) (node (lf 59376849494058) (lf 6510288921) (lf 8523833451) (lf 136354743648356)))) (node (node (node (lf 1335443) (lf 1450033) (lf 14698569883) (lf 68727664902236)) (node (lf 12013723795) (lf 12550774941) (lf 1013431976446263456) (lf 3252619)) (node (lf 6375596055) (lf 5704884293) (lf 7449960491) (lf 136349911810076)) (node (lf 15302230178) (lf 745555) (lf 2007219) (lf 126456722931776))) (node (node (lf 1630343) (lf 450611) (lf 51132995575837) (lf 140203773386943)) (node (lf 3691192343) (lf 69823350956091) (lf 1876069) (lf 12886007872)) (node (lf 35736342749209) (lf 4765294601) (lf 8389501005) (lf 16912810108)) (node (lf 8486322024707295297670) (lf 5973368855) (lf 8121147495) (lf 17046683715))) (node (node (lf 112161730035853) (lf 531458844581576742) (lf 139103053717661) (lf 3162383)) (node (lf 10268893321) (lf 140200686117051) (lf 4353900032388126785574) (lf 16912539772)) (node (lf 123705863954585) (lf 5436448837) (lf 8523735143) (lf 102266795671606)) (node (lf 32438613270563) (lf 8120967257) (lf 136904835801273) (lf 123159530176596))) (node (node (lf 3288604689) (lf 136901614297257) (lf 53332690051105) (lf 3227973)) (node (lf 1286173) (lf 4362584112) (lf 8121032807) (lf 126454038577176)) (node (lf 2886000675) (lf 1695943) (lf 495455339618631728) (lf 12482895930)) (node (lf 1941677) (lf 123709622493337) (lf 8255135803) (lf 138553901154406)))) (node (node (node (lf 872488965) (lf 35737416605713) (lf 68725987057755) (lf 16980549869)) (node (lf 14295441555) (lf 16980123821) (lf 7181475939) (lf 10200743943)) (node (lf 14966595743) (lf 6778560517) (lf 16846282987) (lf 12215189558)) (node (lf 56628540203047) (lf 14698569875) (lf 1859795) (lf 14227767363))) (node (node (lf 1677860873) (lf 3959873587) (lf 105181121531399715726917660) (lf 140203706269886)) (node (lf 100615985504407) (lf 69823350956079) (lf 59380406698052) (lf 1695879)) (node (lf 53328528777241) (lf 468422745127436296) (lf 68726792429613) (lf 105564659515436)) (node (lf 15637749927) (lf 6375923735) (lf 1040503) (lf 15033172047))) (node (node (lf 1302673) (lf 105015777091751) (lf 69825498701915) (lf 3293455)) (node (lf 14563877001) (lf 140200686117039) (lf 131407143526567) (lf 11275534360)) (node (lf 106113677893777) (lf 3984911095072614285324) (lf 110621361574202983892762670) (lf 12214460470)) (node (lf 10994736874783114616866) (lf 8120901657) (lf 1121530463204868280) (lf 138552693194836))) (node (node (lf 14026940553) (lf 136902151184537) (lf 3579091739248066953248) (lf 3293515)) (node (lf 17594132414476) (lf 12953575585) (lf 991337) (lf 11275567132)) (node (lf 1400995) (lf 6510223437) (lf 1007735) (lf 125356808634426)) (node (lf 7449485359) (lf 123159866671256) (lf 16980599003) (lf 139654889193596)))) (node (node (node (lf 1105927) (lf 97318524526761) (lf 68725718605853) (lf 2089087)) (node (lf 14228324498) (lf 138551351525548) (lf 7181459491) (lf 1376391)) (node (lf 12819095703) (lf 125908377247941) (lf 7315742821) (lf 1597608)) (node (lf 127004935774371) (lf 50583441154130) (lf 16980582645) (lf 15301640259))) (node (node (lf 24740957921293) (lf 12282388643) (lf 139103053766869) (lf 3227907)) (node (lf 1253401) (lf 69823216705591) (lf 15906709733) (lf 15033491552)) (node (lf 35736342700049) (lf 1679555) (lf 139104127590605) (lf 13892943916)) (node (lf 101716168335497) (lf 531473140044840982) (lf 974903) (lf 15435874383))) (node (node (lf 1433759) (lf 855785096552530070) (lf 8523604059) (lf 3326235)) (node (lf 32437673631771) (lf 140200551833775) (lf 1071984270166769830) (lf 105563317338136)) (node (lf 123705863905425) (lf 14832738501) (lf 1144045712696787118) (lf 125356540198966)) (node (lf 837765199746654370) (lf 8120901717) (lf 8523849851) (lf 136354475212896))) (node (node (lf 1204243) (lf 1531963) (lf 436899747296051232) (lf 3211615)) (node (lf 1319069) (lf 565315) (lf 136904835899561) (lf 105563585773596)) (node (lf 12013854883) (lf 6510223377) (lf 1007715) (lf 139650460008506)) (node (lf 7449468967) (lf 6241869907) (lf 17114816699) (lf 7449468967))))))
set_option maxRecDepth 524288 in
private def p2485788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x240e1898902919313fc4644929833a20da464c5290fd5222e19384ce902f08a411080648ce30f9c486463d87da17521d5c5290c15066e2f987b10f9a208c3ec858b03361f8c2fa8817111617dc2c983ab075a245c1ac8487022e11aa1d5c5f303361f8c41188c90fb1066e2f987b10f9a24ac49287f50e6224a427f87eb09fa1fc42fc877f111608c40cd86f507560d343d786d10f96177419385bb092a0dec1f384cb099e162419b84b303fe142c1c78037067a11f4338845b0c7a19463288052925717cc2718731125317cc49287f50b16174c0cd86f50bf21dfc13782750ece1e54493c2370552245605785bf04a1066e2f987b10f9a222c41187d903361e5446d87f50bea205c48a87e3124b0f944904919892a132a48ac1611231236e13b881c833717cc39885f310461f6432c819b0fe9196613c881c833717cc2fa85f90efe1ec43e6888b0756208c3ec881709ee1f3436987b1012e172c00a83e50fc6246406a865905e2066c48a43ab8be6208c3ec83ab11b61bd440e87f509ee17cc3d887cd1116208c3ec85f5102e049c46d86f512321f8c1d5881d114e1fd246dc5f310461f643d887cd111617d440b812711b61f8c48b88c987da248c3fa43ab824e17cc3e685f50f62208c3ec881711161cc41d587f504f209d437a879502861f8c1f68916875717cc3d887cd1116208c3ec89250e6217d418f87eb09ea1ec43e68359024e205c1d584910fc6236c37a88c904da1d9a492c5f30f9a17d43d888230fb2205c2c9858b075a248e1e189218b62247e27b85c891b704dc0a188db0e25247627885ca922f164c2c58916913f0f9444f491b8b26162c06c83ac9233164c2c583ef122f12441ac83ac922b165415382a904ba1d9a489c1a504b924462c284b2921f16c42e4490d86f611fa485c5c9121315e425a49078b661d9a339c6730679241609a82f092071254258490186260e8247fc46f018923d618984f30971208e309882291c709bc12f48d587ba050c06248238be6208c3fa88e30fd62354389829b11e923de29684b291e70c4c25a8585074123562f985f90efe208c3fa88f711c61fac4798795046217742c588d50ba2138c18988ff026a1bd41388767055212d4141858501e60e8a47fc73104de1d9c47ec2a905e123ee21288f987b223aa47bc5f310461fd447187eb052e23d6479874d0b1623542e883130a5a231a46ac5cf11a923ce2c588f18baa23be1e188ed8626216a475c313074923a610c82f291cf10941ec88e587120e7a471c5f310461fd446a88e189fe1cc246ac58b0ba223541e1885a91bb09c41f985d490470f7c41185c691b70a643ca48d58b22162c186831311a9208e1ef85790af6208c27185ca90470f7c2f987b10f9a222c2c8858b11b613d43f5853f1045236e1ef85f311b623743f588df862612d246ec5910b16208e41184c291b717cc3d887cd1116147429f87eb062612c246cc5af07be235e27785c891ab130c3f548d3833a097233ac67d0c870cf4321867491a3183c467c57f096519660a78658919b0fac2e548cb8a62202a464c5b307ca1722463c4e3097123162d985c89187008c0128252918312cc45fc57f0c1522f62ce82870726046407548bb82ba08ac13982fc8597014c165866b8caa1a2433548b989ee22ba45bc5ad0b8d22d605b806491670e4c1d648b1834a1372457c5b10b8922b62d685c491571824454c581073d229e1f285ca914b094412780b1032e065432048a386fe15d20b5c5df0c15046e08d80e882cf059c02b816a8c530e241de46278c5215dc31348a18bd60a0244fc5cb0b8e13d42d687ea913b16e415f82509137155431048998ce20cf244bc23705520a0a44ac2bf0f29224e1ed85c691231164312488f85ba097a446c1e503d214340ec488b8bea17dc1a548898b66171a443c495096922160ba81ca91070b3412f48818342019243fc59f0ba1214e429871490fb16cc2e2487b8826187243cc2e104bd0d7e1b0835f0c3921de1f985da90eb17cc30e48738b42175a438c5ff050d21be2f2860c90db0e8c2c0860c90d7067411f826090d305841f980dc90cf0b543194865892a139c25a45db8b3e176a431c1a105a2098a430c19d047e096a42fc2230342072a42ec22300c9216e1c483a090b30f3c2e3485789e2171242ac6930cb5214e14b872e908f1cec351884690a31a4c33347998f320052427c3c90b8d213613c82730f21212e27585c490931aec3da8064908f025c00a48458eda1aac00a48438be618c2263c4c70c45210627c85d0907f0474075483d857e189241dc54b1073014c19e86510d2619c241bc25d04c2047c05d483589f2174a419c2b505dd20c61f885d6905f109409e8478905b128c27d84da905704d4179482987261672413c4310c1919660af80648c8b014c3228658904b0f0c2e44823861a0e82410c14305e1207e138881d87e2168c2ea481b872e167240cc0fd01f2010407080df0c830024029863b0d26194231fc0090c8218fa40bc43f089a0d2a40ac2d505ba0a72409c05700b20b8a408c4950965203e004833d0c7e1a3c339480d88861872405c5e50c1520262fd85fd0695201e0ac814b00c920163bb877306260e721a3c3470029200e0cb855109992006059845b05660ef42c382508fff0de4214847e8ffb13c427587e48ff70aa43fcc21905dd) (q (ReplayFast.packedGroup 6 0x278e2f582af138616dc2c486230e56124c4f149c3855e2722498c2310b3e1a7439085d30baa138c1e18389073e0e841878313062a1ca441a872b0b760c9c1dd83bf08a60ff405489310b12132c2ee85eb0a9218c439849b982860dec4ed82f108fa1cc4411899690331bdc10c829b0e29084e13582970e2a167c2ea83c313ce138c10987270712206441a872b0b76270c2f5854f1372083c17e82a70c4526e61c48819106a1cac19385bb1371270e4e1873093730eec4dc89f0903324043944213846209ac14b87150e3a1a7439089f3041e084c17e8299054e1bdc2128137103127ce135859f13ce0a5c38a837b09c627c62cf85750ae61474296861d0e52066c41a854f0e5527be14c86f693db05bc142451f8a9e16d431044978a3e125c2594415871610541cf49eb90561c1a4f4c7370e66279e13585d2934b1e1c4d249e58046008406349e38a9213624f0c14305e5277e15b82b90ca5277609a89db855e0bc24ecc59f0ba2124424584e306ea114c2ba851d0c3a17740cd82af0b6e18924ebc5eb055e22424eac5150ab9274e12e8261023e274604280ba939f050c09a8708939b1d6400980110d29272e2f58890939317ac4db49c789b21374105855e938b136410581750355270e41182d50c3a18cc17e853b1383080c2ae49bf882a108433c49bd854e18cc2a4856c93770abc17749b988a60dd424648918b6e22424dbc5b50a9e188a47fc0af07120f7437188ff073d26d624584530c4926ce1178914936316943f349af85321c3a041c38d014e020a4d6c237122926ae2dc89a9815e1d524d3c38d073d269600980110d25206607c80fd01be038c01f80450c8a206433c81cf0bda0a024d1c63508a61b8a4d0c52d11e9267e1bc8838908b004c0088844933b004c008868e8e3f004c38f499b892616224ccc9150dc6265e153899588a618d24c6c01300221a8a49cc1cd0c8124ce10c85749133015c11648718b72093a3d8c55909b11eb610a852110711a1632286848f530f3c3dc47a587ae1ada3d0c3eb0de91e761f283eb0dd51e6611e82dd10e108d61228243068908ce11982350c7d1e0e29487288eab08bc128473b845e093a38fc0110d351c062de89328dc716fc4c640158d7e005235dc6cf0e3d1ade34c86e28d471b2c38046958d4e1a52349c6af0d251a6e35d87988d231b1c348468f8d361a3a343c6c30d0d1a0e36986828cf71a7c33d466d8d4619b2359c5f712710d2e35b834a860f00bc183432986de0ca21a5c6b30695004e009834a802300441a540158f3a005238fc7ad00291b8e37180148e031ea400a46958eaa0052349c78300291a463d280148d1f1c0400a46878f420052341c7b1002919ee38f80148cdb1cec00a4345868a0052183c30700290c261848014867f0cfc00a4305860a0052185c30b0029197e336865e8c9b19b4326433d8d060cf2029c68300a5128634784a08ccb1a3c33246778d262262004c6930011195e349867a8c971a4c325464f8d22193a2f8c6950be1128634384a0867b19dc19e40538cae014a327c64f00a5194e329805292670c3c49948a58b762292195c3cd065522061368880925b008c49648018b7e2002498c303126126361e5898c90f30b8443c49178882245a4c9c5b1109d212e2d7884a900716f44014939872624e24acc4e71021227611b889c90bf099c42f486984ee21a20ccc0250331128618184a08aaf0dac2ab446186d2118218ec2ff063900e601080388c770b7431d48418b422102190c305064100f6014803c87070db41c140bb805602ea05ec02b017906b601681ac8abb0dcc2ae41ab805a06aa0d7c02d035d0e66184839886470c14191455f86e6157a256c30b095911ae1b8846a88d30dc42344329860e0ca241ac5a11069081e10389589323153c24a84cc931f0b5417e498d871202bc1de46558caa014a31dc5ff0c71002631d800892bb0f6c4ae498b886221ba333c3df116d196e0728284800b1a4c32d866701ca00140eb487988ca21e44c4c5950c69261e015802d04c926164b886350342260e2ca825c84b72024032823d005600b412d48098ee220224c0c5af11ad19863308052865711d419583ba8cc3193c348866092ff1564319497d8a9215ca4bdc37106da123a344c54f09a119ae00580a085930b2433580528cab1a2432a49078b5a241a4bcc3db07c61baa4bbc77508b21dfa4bac41311c925ce454860c9103097c12e80b7110122261ef888885a7152431142d185a60b44032485d845621724b8c6370c6a0dcc2ca851704ba06942ae496f85be0b84032435b86b60e161b6838492db14c4308496b807601f2487c3df121d25a61ef85c892cf0e241df496586f615d24b1c4a309b125862bd839e92bf177c306495d873e15ec2e348098d5601923b6c5ff0eda20224adc5c70aee18324acc51903c122c62c688b092af0e3c22a83ba92ab177c312466f8d1e19ba4a9c42312a314a4308494f89e2170a4a6c0af018d252e4928790929302941df46478d1e191a4a3c4ab0b392516193833490c7099c43149438b7e1d9a4a0c5e5127f10ac30646798cf20cf2497c389125d24f61ee80ca9277097c0df8264927310fc208493786fa0cda49ac389078e2402499c4ed062a24c426784cb032a152c407493189361274407492f88460e7a496c0ab014e1902495c19304c1) (ReplayFast.packedGroup 6 0x26241314ab58b2a17ec2fe825d08d218dc4c4c4d30ab9044e0898117131125de1f6897695572aac3bb8719156716841378ab189fe174a557c0a512cd2aae2798aab078623ca556c26f09fa22c4535488789d2221a555ca51031a1df42ec85d509c616843bb8aa98a522a9e18984b8954b108c4af481189ca204228fc45f0a3d2a862908aa0954708543d68839154317843054a9f8aa6153441c4a9d854e208254dc2a705e120ee543845b08aa11fc21385750ad6085441d4a9989fa137a54bc52912052a562768327066d2a4e27285b50a9e24624c8c4e51321231e2db88c6952314a43bb4a8f88461842546c42b08fd26264c4825e9517136c2c685d08c9f26dc2bf84ca8c930c9c26843218642130a023c64f0c92011a544c21d05e52a1e1bd847c950b179c2f4883895070eec540c585099529fe254859c94fb098453dc241047e0c1a4cfc37f133d29e627684ca94ef0ad44104a7587a229b2539c1fb059529c6209847894df128c4e2c9c509b929a624a84e911bd0d861c483ba831b06343ba859f0e320dec5388a6b0ba617543bc84e309fe0f0c3bb83610dba20743b98945862625121b0c3610ed206343ba81430b3e29c42ea83c306f629a410a821d0d521dbc537847d08b6116416582f094e31c6413c86dd04de1d3c0c6877507ce29be1b08769031a1dd40a18a6d815e0312534c18d0eea0dec38c859f14d21b7413c8a6b0ef213b42b98a6d0a3a15d2536c59f0e3209e45358779031a15242a7877f033618c4319861d024610242344a6b89fa174a534c18d0eea0d844f0876894cf14b42b64a6581360a72531c2df0ab90d861b08a6514c61de2532c4fd0e31298e14b873506c2138c38c84ff0eee14b440848f185ae1572472c59f0ba9231e24a854f11170c9c2654689864e1a222edc49511150d862cf83610ba5130621288e4831b06343bb88c70ee6167c53188f0831b13042cf8a63118e1dcc1e388350ef20c9c2dd818d0712279c2ed874f07e61b7405783be94c70d840c648c7831a231c1b0c2750e3106362cf8361031a1dcc530c3ed0ba106361b0859f0ba606343a78a5184de1c620c6c18d126a1dda0c6c59f06c229843bc85d107e61b7405785bf0d560ca40c6853b14a2128c30984d909ba082c2af84630c6a0a9c3aa4a618b3e0d842e9818d126a1ddc26287690e3209bc3a7853b14a215043098735043220cc3bf84630c6a18c452fc20d0ab90d861b0877311df24d4260877686c30d84463c59f0c790d861b084c189fe1c621b0c3610ee61ddc0c6851d0626231a1b0c5cf031a1304137827909fa1d3c36e877911de0d8419148ef8b7a110c2cf83ad070e02bc1ea8327077d13060c681ef032106362cf8771098223bc3b983ed088618742fb85f50ba21754422891701aa03fc04e800f038a063252ec11708d523be2cf84c10eee297447785d094bb1ddc2cf88f1038a1c62402c38907360f1c4024a5b86260e8c52cc585096913063b4859f09821dcc38c84ff03120a74225861d104617442e985b707e609bc36e874f147702bc51d44c18b3e0fb4221861d0b260eb426085d094af167c2e94a55827a0bca529c137018929463b8853b0a7e2112527c4a309b925de3ba83c312ee11e2526c74f0bca1d92525c2b3149304c4178493d828624f2104c209041618ca520c2051481291e0658a4580320e82521c5b9147520a62d18828948305f40f04a3f84d6175251ec9350fd128ee11782b504a1220e11e8882947313142814a378872118c2454a358b06188a45ac26905a2097412f81a91169190605680a90c8128a61178a289467177c1d54a318a92132a517c5b708b21882187c3d9074a105418788388a1b09ac4f3858f04bd0206141808105020a0c28680e50cbe19e2516c41b0c1928ae298860a945316f4513c0af04a5216e1e5885a944b0f2c47249cb857e272a15ec2bd0576194a511c43112bd2886211860c8ceb1edc33a4a1f893616224b0c2370156258232dc587071a196a50ec1d7050119d635e879b107110d633a843494370b5412f410982120a0a304c42d0a5e182250cc8c30d49285e4f289f71071084e10987250dae28561f18920942720843934a11827e0bca507c037019528362c085ed0bde27e433c4961857a0942295c49712c214ac33b4a0b852e1d0238fc7b50e3d24ae052892a9413029412f42c7858e0b143284a0792f2171a502ca0305361b52501c13d05e128064f8839f13ff27e433e49fd86120c2c2ce49fb86ca0da423e437986f2108423a49f9873e0d441d0467d8c8619f421b44078716038c20e89f1080d27de18082ff074127d609782ad05e127ce1f188b693e30e2c1fe839e93c704140838624829319840a449d986d60da431049b986020c0c2c442c18bd60b042a9862292c3125c25c83190ced084e39782130e5924c6391893084271c6439282130e2e08dc36b89610e62208c4cc4961857e16e44d486d684271c6439282130dad24c600980110cf5084e109871b0462167c38e869d0e4224c41f089b90e4e278c245845312c2208c30e838913b20e8410c83130e2a1504394496187c208c42f582af13b60bbc3128627050604bc09f82150af625842a684010ca20e84187867693c7167c34f85cf06520e241d083130e52278c39888230c3a14742a0871504320bbc15386330a920cce2b883330ad9))) (q (ReplayFast.packedGroup 6 0xda4500470185fe1c0242fc5a110bd2a5e2768a968cb7160432d493787ce24da58bc5b7162d2a7e1b58a9e933f0d944cf445586d211521bcc3d906f119060118640880f17bc2034a818b762a0205cc00b01712d561e2892e8a3f17a428f4929801a24a2463c4e5118d2d4e2f18a2c810708e4041490389d2240a56bc26f15ad1ec625487b0908b1dc4422498d8f8a26323bdc1130ef52d4617782f3055605143294b4f82fa06b25a6c431073d2d2e04280dc969329a43f54b4785521d525a2c1850d052d0e05783d114a52d061bd84ed06692cfe2c0860a967b015c01d8b3b817a037259cc31709692cde1ea80c4966b1f3400980110d052cce276832715012cc6038806f0ae12a0654083be965f02643874b2d834a2c82595c19d0d452ca6166823d04b92c9e1308b25847e09043514b2383061a8a590c4fb149d0c1e27d830693df27bc3974b1f8a621fa2505ca0b0fad271e0c48740906f2c0c41b485f894613644e383430a2a0c8201ec059007a217a16dc23d03420b6c12e4b1d83121cca564c4ed0a9e2b2258dc2110cb924a6007892886fb0df423e4b1981321ada2edc4e90bb52c5e22c88910b020eea08fc261023e097258ac3291559144e2a581d30a252c4e14d873696230e642ce4b0f8a5a2042586c5bd11152c2e12080ba96130f9c1bd8a8c960f0dec2b54ab18b422ac2582c42b027a11fa581c02b005a0982546c13715192c06046879895ff068416f825c899f16ec2674929847e24a208cc2410231234e11f88d28233021412f408d811a046257ec13d0da92bee2ef89b695f3152426f4af78f1208643a04af58f1e08643a34af38a6214a43a18af183121f6a577c2bf13912bb6118858895d714a440842c78b720b1c328845d0c4902e612082d101720192574c37306e218c205cc0b904bd2b9e18082ff0745197632a865d107203942f682828233046405d4ae5806a032a571c4630bfa18d2570c23f034e098256fc431144922c653584fd065222c24cec4dd065300bc194493f8bbe24fa183c4a3030a0c1c26e47058e0a267256ec413073d2b6611e84a309f2168426e89c709b2069c30085190b3a0a1c049830895af13f445885d695930c9c2db8459099615fc3104ab78f8a14ec29f898c848f004c1234aab872e021c2084a9180220272123c0110696091c4fe45258bc214943054a5187421614258422384e608ac11182d100ca02dc1314a2788560fa44ad48ef883e294222bc41908ae11d2406c26d016e03720b2c1130ef613d40b2476f8b4e2032266c1f703e613323b5c4a30dfb1694261418d80320c720b2c113115e1dea089c7190dfa044c3a78ad702ca16e40c682750ed20ad43aa86a981820bc20c6c165031a1df40b5818d0efa2a4438c8165031a1df42ef81130e9e1aa43b482b50b72188c55585a10ba51aa60b28719031a1df4354822502ae1cd2354cad700621c643b581cb03261aa23b5c18d0efa05942ef8719156e182a354c1130e9e08bc0b285b9144e1bf20b2c77f0d5205943b4871904ea1dac3b985a30ba617542718ab707da25943ba476b82ca1da438c82750dfa23bc2e9885b0b420c4c3bb46a982261d3c117877f02ca2b5c03686fd02261d3c354876f159224540fa82c882cb1c6437e81130e9e06343be81650eea2b643b985a307da174427e8ab70b7e02bc3bc832707aa182c2c083be82cb1dbc3b586a9031a1df4089874f02ca2b5c03687ad10421bf23d6c2b30f5a105c2138aa295b71784293860a8f5b183430885e30f59059638c86fd0ee227843ba8ad90ee6168c1f685d105e60bbc2718ab7024e0a9c0b24ad995ae1bf4089874f0b7e02bc1e5838912ce0cbc1d04ad78dfa0f54089874f129a1bf231ec5a30c792b5621183dd12e52b4e1e5894c95a30ad44d54acf856a2552566c21d0f5b14bc3d64acb84ea1762564c1130e9e16fc37e80ab0e32245415981110ed21b8c13a87730b4629ac1ea8779158f0c9c1e0467f8cfe1182562c14101912b0e18a83a0957f0f8455f4ac184a6161e2c383be957f16f40578abd864e259a55dc41b10712ae62dc84dd03261cea40ec5a310611bf636e87190dfa16843bb8279103a24d43b94ab7831a1df427f8a90956b0dec1e6847490e713fc43946fd84f2174c27f86fd0ba92aae27e854f0ef11bf60c6877d07e60fc437e4a6f882e29462f1860c92ef0bbc1798a4b0562051441c46fd8eea1bf43b9483b89f229ba402c4f910e5133e2bf84ce8edb0c4c19a445588b6115441c46fd88462012355c1350195044e528811282cb15d42b683750a92124431984410ed9044e0898769031a1df455587730b461aa43b5876f0baa174c40e83c307da138c36e877502860dec4f0821d0e3213fc53587770ef214a441d411395561dcc2d1818d0efa09ac51f88db07da1b743ba811302ca1cd414a86fd085604dc4bb82d505fa089438c416582262aac3b985a3147e0fb43ba826b13ce138c0c6877d0d561dfc16a82fd041e0dec29885748227059439a86ab0efe0b5408946ab831a1df40abc5df1455044e135811302ca2aac3b985a3147e0fb40c687710d560a8c0ab8065156a16542fe825d08d2082c31b4ab584d6236c104898993a2098a0b2c12715561dcc2d18a3f07da1dd413588db13ce06343be82f7052a1bf421589770226059402c8ab510ce18d4234834913a2) (q (ReplayFast.packedGroup 6 0x1fda1dcc3b901f215ec4b18bb9177a2ac45e0cbb310be2f1a5dec96317952ee631e8bc892c70ee407c85d30af613f441a87270c7a258a4cbc99705e124ee209893a877303e42ea8143078603141dc8a868b9f06243a340f98b9e09bc07c857b065216ec42f8bc317a22f32048c091082103e62e7826f01f1173e05f85cf177a09ea07cc0f916eb16fc3ad493b8a3a21d22e7c5cf01f225ea2e7cbcb1276173c1e180f9177215ec251872507420c34261851d17822dd43974bc184d61c6c25185cf0a8214ec29f8715126208644f0872706522b8c12b84dc927703e42bd8725179e24ea5d9c5bb0fa521ee43d839e81f303e45e0826f04ea2eca5ebc44d13492f562dd878e922f17ec48b893097a7110c1914bc181f21c6c5dec26b132b16fc38b40f981f22ef4137899517820ca45de826f0b762f0c5e8c1b316412ef65e883ed01f22ef43934bd1979e2efc07c4bcf90822f2a5e6c5bf0ebd2f2e2dd872a979316ec3ee4bc78b761f925e1c5bf0ec111ee2dd874681f303e423d826f132b26542e884fd137b16fc2dd8760932b0fb42df875c903316ec3f7447b81f22ee423d85d109c61cbc2f98995026a2f0c28e881913792f1614d86f6937b17cc4de82ee978718743b7844f139d26562f982f305e21c9c10c82a70ede1c54571853d0a8624c223dc3ed0e4d03e62df80f902862ee417982f1054e26542e8847b04de1d942f983e70a1111ee27185790e521cbc2f9863508a612cc28e85690c3a104c23d499587862f0c13789950ec92f0e39789958be614264ca8a8681f32ee42db81430b820bcc1788219042a03e41378b1c81f30a9c0a1872f0e3a1a7438a85f30a8218d430e8b5905220a6c2298413089a1dec37b847b12620ab407c80e30a12267a5e0c57713c2182c30685290a5e105c3af87bb0d821e7c5258aa2977f1e0c5ba4bbd82861a7438e87210aee0bcc178860b0c1a14bc20b8aa302220f9c5434bbb828623a25dcc5b7176a09bc4a14bb789d61faa42ec5bb0fe10186030885c844701841114a9180c22a42123c061048d02e603080b8916b018445a401180c2004240bc061102d004e030801285a30184168496f80c225ba440c0611101096e030825a80cb0184032480780c2201a5dac5b70e612ece2df8750966b14f459a4baf8b7e1d925d3c2910e912cbe14c809c95cf10fc226898c86470eb41af832295270a44399497b8af6258e392893b8e52217e1f08900906313f42ec47c986522b5a3e2c4fd0ba11f0627e84f90e511ef62d185d08f7313f45c647b5965e1a8a3c3c02d09b91d6614c87ee8e7f13ac3ed472389f2217a373c9db0ef513ae2bb83aa86e3113c21f844d0e090dbe05280c9847a0982030c06106de1f1406485b50b721f04573875886df16c4030c0610f8a0dbc27584f10f82258c3de436f80c217143e2436d89ee2332030c0610f920db41b8836f0f721b9c3da83ed12f51b9e49d836f0f7220c4373873f0f0e0324391826f14761d6249dc93b00c2295c3e4493b8e4613fc49a87bc906301843e480c90b3e1c8c13c887714d613fc3e0832715261ef21b9c4fd04f220c21b7c73f174e1f04573872306de0dcc54c819312752e9e56480c8971b09bc2eb473f80c21f242cf872304ea29ac3e08ab10f7a0a5c587873e968309d4558493b8eb2032443887868f9b13b419383d5015e2a02064c06101921f223d4c2a905dd1dc61938b4087af0514544406187ae2ebc3e687710f8a01843c3872306e20dcc49d85af0b661f043ac8b8d174d0f5e1eb87a8975b0fac2e1491f87c6171a3d4c771123e1f121ebc7710f8a01841eb87868ee31c8c030878704ea0dbc1b987710f8213f426c858d0ba51dc639180610f0e09d45758ab10f79159e2b382ee80c301843b885e50f520eac3de47a98f521f044b1c72306de0dcc27d89628f532bac5d680610f512eb65d687bc976310045664bad8e4614c45d6406180c22ec2573c723034a13f45734bb18f9a2ebe2ef87230c1614a429887bd175b062439f406186e60dc431d82e900c12eae2978b62975314bc3084ba785aa18e25d2c52f174710cc3084ba185161dea5cfc17503592e7629488c0973711644174b9982fa06aa5cbc28d0ef52ba61c4845900c70c9c1dd406180c601841b883730c6e2ba42ff82e2972b02941e04b93816a09825c8c2a914052e3e0a28644971b0dbc1b9859109c125ee22184868f53202c3b843d787860f5c3d486e702c225ea49dc5af0b6624ea5c3c217107124ee3e081a50eb103265c387cc806300c443983c30192029449d4871845e0ad44384b8b8786171a5c4c6770422085c3284b878be62ba25c2c51d102108e611c80a704a52dce11b8b7292170a4c4854b8395922c3c3a1490b830a1fa42be87ef051e2c3c3a5457d8956067c27e899c84ab0c4c485424d84aa15f41264b818fce14a43f94b7f8bbe22425bec4f30e512dee19484e096f31e2c3ca8b7795921e3a5bac5770c152dce15f887096e3108c4374b6f8c4a08043104b6d8a6e2dae2f2860e96d30fa445b4b6786fa20e25b2c7eb056a1d7a5b1c4270c212d86147870696bf168c1f68a3e8cc319840a34b5d854e0aa431a85ff0ef52d6e147877a94ef29dc3b24b5983362d5e2d3843f0c3928064fb8a008cb70e2c32d4937806e24da573c36f06e6137a551c21d15450c3e573830e9403) (ReplayFast.packedGroup 6 0x9c445888e4985b0f4c45b4bd7887e2f5a615c79107ca171c3c8410d821a0ef2207c40f073130a639389250e59309e1ed88b6982b280c3874bf98bf2169c2ce4b95954a1e4a5c5cbf90e1d22c660a88b10fc62e2c13683f10fb20f0c260871301a202544358682971722c45c587f496ef2c3c3a64aaf8fc6224c3fa48b1982a09b45ca8b7711621f74557886b07e21f3c60d8c270e12288c52b87e0955f0c9c1f887cf07862aba613c4ff118e1f6a5bbcb95182a09b445880d110d62ddc1f883c315921f4c22c882f0e1a309604a8690972b2e5460fcb8b0fbd306e04a8014972b22c41e18c1b17161fb41938459172a307a611c327184311641e04c1f8faa22c43f68c15078621861368b17054e218460ec0970d452c5e1938b1697c323dc5f0826298370e6c1fa4c15982a1c9a60cc28f0e99305e55287ee982b1cc45c588b107861cb439583f115d21c92609cae90e1930464eb877a969f08145a74c0f851e1d02606c2930ed1302e4fc8a8486df11640d28c090b0217ac1de836f0ed1302622c81a511221884153854904ba16645bd437d82760df2603c12b0272194a601c28f0e852fee22c8360804f008c0138966977f026c5fd48b1971622c2480c23d019217e45818bbe91630f0c48088b10fbe1e443fa8c0308b2026c3878c05827a2a1a601c3f5116309b445849018e5a300c1f883c312021e2c3c484c10dfd24061f889010fc61f64473871292030fc413883c3180a1f3c1c48901106a1f6a602c3c307e230125cdc7d717361c42602c72517361bda601c3f10e361cc43938c03154a1c92601c72f18030a4c5ffc9d702252ff604a86ba97f7025434d4bf9905e1f52084c53711810206084808094ff17d453f4bdf83061a525e9c5a717a52f260c28694978f13d44534bb3889a1cfe009873e81f316c407c4a7d84da069453e8b20964f25043bd497f8bf625fa111c1a50446072a527cb250d46069c12e414d82ba053403249bd8fee16e43b243b98b6e1fda07cc3b901f22f7a4cac1850d4503e61dc89bd132a0ee407c473f80221ada275c2b1042a0bba07cc4fd01f21cfc13c8a57156216fc27549958772265249dc01100261a1a484ca030ded237e27c8a4e8e7f16fc36d45798be618ca1dcc3b90af21cfa440c9a10fa915e607c86f11772069444080b5164615e43a448819772069440cc26d164d15e65dc832916421f9c279852d0af212ca39fc3b90e5915ee04d87d48773237c1dc826f01f215dc58a873f0af60fcc43988e5178e0eac40c457b81f22c5439f826f17922acc32c8bc717660f345fc881914ae138c1898bf91032167c2bd8579073a24ec258485d960625bc44043b9877203e442e873f04e20fcc40f85d50bb22ecc2d084e312112ed649a878c90bb0ee45fd885d04e220d45da4bfb90ba09c45e5c3f311c90ee61dc8bca97e70a9c2a484530c6d24265f98bc68e7f16ec37743b9877213e4271885d103e1ca4392831312121ca21dccbfb17fa16842d1872f0e7e0ee43974bfd90ba09c42e94bfb81f2167c2e982710dad237e46f894289d71d7c275876497f3108c2bd831307b20e725fbc29b0e992f6e04d86fa928716dc4a148df91be2f6c57c4bf587e609bc2ea4bf3862624225eecaa50de52f6e13788b11029237e46f8af98b6e1fd2510c0950d45258e09e89da864b064c1928af891bf28845ed88df17ba0fcc2ea85a112c5288646f8bdd103e15dc2db8a2091bf167c5ed85d310ba205441a881f09c615e42db87eb11be1f625edc0f904e22f6a510c7d90fc628843fb4bef8e4a2a943974bdd81f22f6e2db86f492f7026c389485d81f21b5a40ac5b710b903e607c8bb90b6203e45ef85b1102a25ec0d2832901f225ec59087e709d61fca40ac36d01f22f6c4bd81a5102a1f5407c857b0652217c59087e6902b03e43658bdd0be625ec0d284430ede2fbc16f832916422fc45f9862f17ea07bc40a4bf58536201c2a2835d09192fce5f885f30ede138431884ab08c626342a18bed10292fc62ac84a909c12fbe2f9876f0a3a15e45718ab70fce13cc2594bdd81f22f745dc4bed81321a8a5dcc5b1177129ee2cc81a514f613725f5c1890e912f765ee8bdb0b6225ec07c85bf0ec6069416a8be984ce2c9412e4be787d224825eec5b117b92f8e2518be30b392f662268bd897cb0b7411e826497c7069453d8b2097c306840324bdd81f22ee407c87910b7e1d8c4bd81a50fbe050c54d80f90f2216fc3b187df07a2050c07c80c5014a2f724bdc0f912f52f7e2df876297bb2c941324bdb81f216dc2d887f4978316942238bc097b30044009801497ab0a643fb4bcf8026062a18fc31f069600440098304979b00440098690978716a42268bc18a7e21d24d7c9af0fe52efe0d389fc911f08f44474bbd86ea0cda5dcc5bb0fd92ebe2ff823d0b3925ee2d8872c90cf090400a40f990ce03e42d185a10af62f02433c86701f216842cf897b162a13ac5e6497b962a2eba433c0f90b4616844bd43b989d62d543e840f981f2219c1dc857710322f2c55883ab178d23de0158bb88773219c07c85d309c62ef455883b90af22f1c14b88f708f52ef64338bca8773219c1dc8bd4977300b4131486781f2174c1dc84fd106a219c5dacbbf0e5d219e2db819b017e2ed438d85bf0e2e0b54433863509a62ede131825d02422c2a4b1c5b7176e)))) (q (q (ReplayFast.packedGroup 6 0x242e09880d712160abc08982930daa258e09e8955884a3112485c90b01ae0a6c14886d512c61b72485c0d710031fe436c413181ae04c437487cf16d21f52098c13101ae200450387de90032f7456a83dd0b8e1fca098c0d702621bc43ef87d50286276c3bd8801084a2186149870e9003035c09886f10fbe1f541ee814308b211e2098c0d70262281c3e7413181ae04c42e344b586020bfc1d0879683e70d4461d413187d225e437440d78262035c25a87f510021fdc3f181f310c1131e52584c690c31844398827911922072400c0d70fb21f8c1ec80d702621f8c3fb892f0fb1131e5c48976896b035c42c87e2876b14dc308436f812e2d120f9c42b12f504c61b780d70ece1e543f187cb0f5e1b440f9859f02620fc4398827906e6207443987f109c61fac24a832701361c4c09e82f3042a08741e684b5062220044ab8325892e20e2098c0d706de1f8c3ec879511ce1c4c0988bf6841f13f42558ab482631d9c3ec88e70e2604c43fc41f381ae1f8c42c87f482630aa45f740d7841e0c9406b87e10f160dbc3ae8131098e1f7c2d183730fba177c15a81f30eaa0ed44aa44c7856a1d544aa83b10b8d083e098832506de1d743c580d7041e1f7c3f084c70f9d20c615a887110c2188a263c22f0bbe0ad41948389098e1f7427e899a898f177c0f9c22f056a1624263887081af035c2d383250f160dbc3ae82b5026207cc1b987dd0c9f13b4264c327042f153c32741f386de0c943ae878b01ae04c43ef887d09921f6c273809b0e12301415a86bd0f6e1d0c43882ef05e207cc10b812b0ca6063c332816d033113260c28c0881af04c406b84c904f220c419287dd0f16242c4e1877492170c941b7875d0f161f3c09880d7099209e441887dd0a9e0ad435e879b0f6e0a4c38482f1027204ac31184eb0b022a141e389f889930c943ef8325041f213c3e740d786de0c943ae878b0f9e1324098827907860ad406b887111da0bbc0c987db041e13fc0e548b1843226ea264cc1f064b0c942648c2909920c9409885a711620dcc5bc48b19856132619284c911620ad45bf802501361c42458c32506de2f6c264c3250b4e04c41b784c906e622c404d80250b4e0dcc61748b195921d82264c4c9064a026c62544c986de24943b14325864a1e241b7875b056a242c621432592162e5448584c9116204c41e689d7154a2e6c1948113051e0c92458c36f116113264858a02864b1d2c22c82b509922c5c27f8325182d280e5528c270fe5242e5748a990f12242c15a8c0114061c1a54cca9912160ca45bc872317692a661ec8ae9056a280c574813112160ca454c493389e614b41bd89329533275c089829305221be426487231825132615a845910e22fec31381930a92132454c8ab993421f92485c90b15722f7c60ac8930f212466273891897bf2ba409883c5056a2f7c14d88b718292f7e6138749078a116415a8bdf10e22fec31384c90fda13ec4d087e6987b0dac1b4862697bf116415a832510e22fec31384c90fd92ba661e813104f20dbc3ad8bdf0e662ba46274c5184f221ca627c873189d2ba63ad83c306522ba4627c9a10ebd2ba63ad872315d21d825efc13106de1d6c0c4875f17be23ec37d482f88b20f144174bdf86de04c404a8bde956b067c26e41318e4e04c438d490988b22ad2430c19310c104c61b781310e2e0ad404d8908989b025c3474bf98956090c5fc4bdb8eca24fc5ed4c4b856a280c624c8b90e1d04c6098871a864b0f14192413188b204c2623ca9f150a188a1bcc4f30ed904c61b787170e4a311c0988145056a1a7438e87210c4e18942a983791509311e39283d9150d31161ec890c98872dfc3eb431b86360e8240dc245103520ee194883a864b1cec5fd83250c4d31061478732987f17ac3124c3d86de1d6c613876297b310fc5ec4b8f82622e3a012c2b51405008e011802504992ae62e387d49337266c55c4c3b86a612e25ffc0710cc12d262a4819309bd2abe189874491632a943b2436f91620dbc5578bff04da2d2443987c90fd61fc404b868303062dda5a4c36f0fc624943fa4aaf86de1f644588bff155e1f243f8827110e62d22611c5e515d9306660c877e97ff0dbc3984bef85261dfa557c36f155d2e0e04a868292170f3c1e287d482d305a406e436f97de22c41b7890b0f922de2485c8b117de0dbc3e4890b04da21cc3ed87dd17fe2e0c602c18318112ffe3e787c904da21cc3ed8a690fb9242e1e6890b17de2ffc61d80a508b2308c6024c3b84da21ac04b8c3a97ff242c22c8ac90fa620bc386490b879a026c5f7836f04da30f405b80a5012a2ffc61186910fa6234c552890b05c92ffe16d8bfe987b09b404a886b18772b24348486790ce09821b7c36f18721f7a604c09700290dbe1b78c390fe6302449f870e98131fcc552857a90c315245bd436f97de09b4430879118120f3c1b74c098f1e235e1e788d690c32fbc4308c2d079a069440c80a504da11641de8581181130460d2830697171a8c0c18b0f0e9121866088bef171630e43f683cd184602944304c3987a6171a5c5c3cd08b224945c54c37805600b402d805d11ee03241724c11852624946084c3595921d1a5f7cbef0e4d30ce17980690cc130c6252851a9827304c3834c298f26026c49f86fe97df30a440f8bee980b30143864c2f95921c325f7cbef1852) (q (ReplayFast.packedGroup 6 0x15242b08565153e20b41ab83190fcd041e17882ef00de041a503c0f91845280e2d48be28a27148c28948a580462292018c26f0061280607c8aec8447099c11143238b4e0c8a4ddc36517fd085e2da8216935316ec59945138bda144a42ec26d10b9264607c8b46884b16ec21245db8b76176a449c0f911251d5607c87548e7703e439d492f88862f621b9c5a306e521de1028b98906320c407a845d05a613dc356483188ba03d416985c50d5b0a4433ac7f90e9103d661c82af08ba0b4c3bd886108ba0f1c07a821d027304e417940f585a60ae415b82af0cea0bac1c4877b0f861b243d389f9073e107407a8839174e148c0f44675855e1dec304c2f304322e9a2b3c5811815117622e82d318721fca1dbc627042e160c1db825088bb177c2b3845d05a6055c3a48675061d159e427830f05a61e9c36487c30ace1bc430487490ceb05ac0c48b808c130ae415b82191375159e157877b05a60ad43b1823d054e09b448987ed15d61f9c0ab8bea88bb17142b3860a828316040a0430f85a61cb427b82d30b8a1cb2169c30f08ba0b4c27f81310c3e0e6c356865b156620c433a8608906319d437746ad861e0b4c30f839b0d5a19d43f746ad8736187c22e82d3061e19d40ab85ce861f117416984ff02620c3c559865b0d5a28ec098845d05a613fc18781891566196c356873311620864089829310561bea356c6db13860ad408982911001196e13c88768c9f0ad457d430f8c9e0ad422e82d3061e1d94264c15716390b4e49a82d309921f92169c93505a6167c22e861f14d609e413786ed0ebe2d944d444c989da187c49a865b16ca132232dc2d30b3e117413785d309c60c9c10b830f88ba09bc15382af022608f4187460994761d822f3cb0f152511be47686f285a718242c7858d08ba179c3f486c10f3e1eec2ef846f0cb61f9441884fd04de069412e82d309b5196e3568afa88df177c2c6845d02621bb432d87e508de20c6418875e8cb7270c32d81128bcf182422e8a030bce28cc3f78b1512f50b4e15382d28bcf280c575897b1406163c22e826f02621f1c3d586cd08da2644497854f136e189c2c085e7079628024c8c2a704ba064c4c84a038b1e163422e8131140628cc37987ef08de1d9427e887103262672501c45d15d61b343d587c70de6270c13c8b0f02261d2c1478711125e0a9c15a830f0ec9182622e89350fd21b043cf87bb1406281c57d87e5162a18243af4a078f761e7c36086ac9407177c22e81310dda0fcc13c88330fca26dc22e81310c3e2fd45b249ff93661d924bdcad10ec90b0e09782c2925f26dc2c085e70bd20bbc178821d042a04ac41c8319085e0e8a419c4fd0bad1176419845d0c0a04c41cd897b017e27fc08989db024e04d449749ff8262117441989eb12f7167c36b83f311ba210438b872b056a270c4bd811290671ca441988ed87c223b2497c92f0ded27ae1498291134f1bdc38a899f843220aa419c13108ba167c36b88dd0e2e0ad439487210e3a1a744bd81130626268438a8bc5046e17ac15a82f1027204ac14182c10c4620cc07180f101e6311c2b0856506ad25ee14889798ff21c52497c44b04251c162fa85f70e09041e0838660915309c42ea445d8e5e177c22e88a902d6188c2b082ee91531c8438e869d0d5920be140880582de066233ac3290e4511762ef867502621b5c402816b0f06117413887170c4615844194805854e0abc15a81130e2e09c411e825f04ba02d40d3867a8f9310b45d446ad8bbe0ae43568a2d0ed32b340b546098bbe182415a883309d60bc43068aa1043a04bc55d46ad856e0ae44dd46758e5e1cac0ab87151386044c511828f0ded0c3e187825e8cb705ac298874514460a3c385430f814a0c3a2a9c21914cd11be1f987c888bb0fcc402442587120f1c031430f878e2af2098c61f07360ba409842c3827e19420eac2370ef505064ff88a88263035c09886df0f161e241ee8141125e1e4a0a0c45d02621e2c3c48141084a1bfc0ea871b05261da415f875115661e3447a852d1625075660a878a828304c43c5845d01ae1e2436f83dd08de03bc60683dd134e0e941cf86ad0f021e1416082c306f60c5423f81410ca20c3c42a800903aa196a285cb0f0f1d11be37f81371219117609887890f16035c36f845d084a1bfc21083dd082a303435687810bd61894285846f141d11761ee84150d5a1e043c2839f0b021894311845d0aa615344cf847f02820c3a285c62312f21892098c0d7026220bc28586e90f9e1f5c41082af02260adc15c87b30f2e1ae44f0893f12be1c1c2138417181e2b6c5c3450b905e04c44bd89eb0fc2142c15a875d055e044c11e82a70cea04fc179872700da09bc50480c28ceb257c2188709083605ac1a982af02260adc15c867515b6300a285c5df0c460bc4177816b12be07dc09f812f06a6142c20d867493d704c4417897b15aa050c4ed811310420a9c15a8765047a1cbc137825f014a23524ddc5df05e604fc4af860915422aea4bdc0d717ba1baa417c82f0f9e035c3748143026225ec4ed811292f70a441498af713d520be09880d7105e25ec375499b87862b921c6c38b071a03924bdc97b05220a6c3ba82af121525ee3a182191162044c149882b0e11238e05288e29217273c178482f8262242c0a189db02260a441498bbb105e1be24bcc45d153d) (ReplayFast.packedGroup 6 0xca459687ed00460f5430f8af9056e0ae43f987c30d921e9c119855506a62faa1dcc135064e00d401b8787093a159a1a9c32707aa0ee44af830f06a50ee61ea86ab006e147a119c02307aa1fcc3e186c90f4e0e245f58973085a106c15b82b90bbe08cc065813f15b620e2119c2b7057200d401b89df107208cc50f435382d6257c56d835308690c6629c85270cf1097e107872c849b17a4107c023041e09343f0845907ce050c54387e0849b083c126831904be1f5c011832909120ee43f7448987da16845e888328773168412f87d707da13fc5c6876507aa0ad430f89bd064e161a18cc20f0e5d097e30f83b905a5083e126802304be122418c8ab30c3e0f544a187bd0aca2dfc19482b505720adc3a986a5127e1bec2aa8761041e026434a45558bbe050c22c860d082e109c5b38555145d1596568875c86331224126802306320f54420864f0dcd0c66244824d00460c643bd82af0dcd0c662b283190dcf2dfc39343198786193c194861f054e0c62327c2b7057203e43de85df0d3a1c74393872b02861164193860d12ae109c44d8b668993126c265448984be093424483ed1081122612685a104be0fb424484ff171a132228fc2b7057205ac56d88ef0a7220e2264c02309922bec4d5876089930ad4264448984be09341f6884109110c6625184f9063112262448afb0e551226011851f0912193a32dc4ed0e55193e0ab87148a3f1cac15c87210d3a1c7437b813505e6147c3b44587815e161a12fc24d004603e4169825f0c9e2acc4d5875a8c9f03e416982b515661d6a12fc0f905a61c92126c02304be1cbc12687e102861b9c3f087e914ee1f840a1823d04de2a6c489825d05821fba126c25f0e5e0934011865b12f5097e12680230c3e28cc327802307aa1ca407c826f0cb61f6c22c8b7f054e0abc3bd823d1226097c3f280a5158d1ef62ef89d88f0f0adc3208b368d5b0dac265465b84de18f2327c75f16ca26aa312c0990029161e2c389148b070eb404c83048acb187c4a187270e2e11645674489855e2d6a207c0ef01390c3e1fe82e5871e0eea126c0f905a609343eb42c18326176a126c0f905a628cc3e8411f815e0c3c5a4824c81e3064c39d4023804a047c3b182b50b0603e430f82e90de2035c23682e50ef6276c160802301e10b962c18025023e1d8c15a86ac823f159401286f1081e025c4ca85650c4a0094378840f0c3e0ba4194826d012e047c3bd85eb136e1fb40d28819016e1a8c52784ab05ca0834270411f847a00943f384f30b061594378840f01f2187c17480d707de0ca413684430b4e025c351819d03061d242968b0f0fda12ac5fc890109c2047c1c980cd0a9211ac24483750ad5189601287e70de209b42078097054e0abc3bd823d12262e2c3f64623949e1fb22c1c40f0c46159401285830de1188e01285e98fe62e040b54583830a30722b3c54f14f11596012872c88bb0e241e3839e881f009400287d4842f17ac50040258c3e0ba401283b708ba314422e82e90c3e00941db821710821caa10bc025081e207c38b82b509da0c9c10b4561863e0eb222ec2e90c3e00941db845d0ac21fa4394856384f223922b0c45d004a103c2b080f90c3e0ba406b837304f22f2c3f78b0f0e96060c04b86ba8ac30094207845d01f2187c17480d7076e207c397871708860ad45e5897905221dec2f5809b01aa276c37b848b0046114c5b7454d8bd60ad407c852b93b6049c4da445d804a103c22e8a3302ae1d1404b81830d0d11765198728881f0ba430f802501f2035c169840f08ba1f5c39284ff0cb5117607c82d30e4a055c4e3440f81f20b4c174861f076e1f4451987d70b3e1c9413c8833118e1f4a1dbc3f301f2035a012c6d7004a0edc27f80f905a61ef43744405831220021dbc4050de6009436b80f905a61ba437683b70dde13f43de43b7881e1b6c15a8b0f136e1b642f583b6881f09bc4724405804a1b5c07c82d30dd2168c2ef8a330dda13fc5c686db056a193c39d86230dde064c2a4882c804b1b5c20286f301f20b4c37483ed0dd6103c36d80250daa0a4c4eb86dc881f0fb437585a304de2b2453586ee880b03e416986e907da1bac36b893f0daa101413789291631101636d82b516fd0ede14886dc86331e1c56c40f58db20a3c36e4005863203e416983b701ea01bc3bd86c90f86276c2f588b1046204d409788a105060b043118625080a0b0c2a68004876f03d415783190ef503d618c80f48763069413240f581f20ec407a82d310c10ec6037839b017e0d5e07780a2863316b448f806e861f16e451a89148127024c2074131802627f207ac0f908b901be07c883100de04c423680f508ba0b4c078cc490ff20a6c177821501e105c64dd857481e7040c4f1858304a1008e0118c3d180e19944e182370bd620bc5b9406f81ea1fe417782f1132604ac10a821d00de03d416987630d921e9c3e18749045e290c60386510cca0e2443880f30ac6189c31183b10acd03ce39687c30f4e03cc0cc818902e21f9c29585e90b1103ce2a783b7136d01be07a883100de04c423682d305de085407984f705a603d4098846d00de20c417782150b8a03ca078cc3d0e6a1a8407840f38ef61b243e180f1820e30fa037cc2d106203d417782f1025601bc18782d30ef61b243d385eb0462270c3f681a50506188c07980e301e2))) (q (ReplayFast.packedGroup 6 0x4bc17787c30d9204322c0c3e101f2171c3d344d78116135c3a986a50eae15de17882ef025e043226bc08b13650f8e4d9876287bb022c17843b1821e1182109c2dd04b908261f183dd0fbd07ee0458820821b1f245a98aa2811714ac045810d0fee08240fd80ef0a56022c08687f705d20ec4109827f053a15041dd42138a5604340fd808b0fee1dfc148899f0e9907ee086852b0e260ec40fd808b0fee0a4c14d861b0e9a14ac086877f05521d9c045839b017e23a4093821315660eee47687ea87630f2c1c4852b011604343fb882310f508262cf81fb821a14ac50a87f4821b14ac15381fb104618d422980f9021a050c1e58389041104361e583890a56043415381fb104618d422985790b3e03e4045839b017e0eec093857703020e7c209862910ea084c052851504de0fdc43c83b0830318d42bc8181011a048414887990176003c10343bb879614ac15381fb104618d4229838901f2082606583bb065e216a0c0c6350af2167c11e888f17ca09bc0c082910412081c26b85808aef0e2407c83cb0a56043415381fb104618d422983bd015e1d745718577139a2f0449a875e8aef15e42cf851512ea18722b2c447093f150c43a443788960a721afc0930f310b0e1af853f0ed5043607c83cb0b8e127c0a1813f026a0f2c07c8389021a155429581fb1046022c15387c30f4e1c3c31a845305261dec1558231058619141cf86570c52216c4fc8a0d086e1624200828502e60c54320449f942a1e9c3e183cb01f20e240868555018a032c2b2877b055608c41798a47073e01b4320864513f228342c4849f02e6285c20082848acb18240fdc08b073602fc2b285770b2a17fc0fd82a90eca289420985cd024e181a2e6c3cb0b99181e30382128aef022c2b285770eca193e3978607956628f22e6c08b054e1cbc47180c48aef08bc4cc4565811628543f945618eea0aa43ae437f86fe11fa1fbc26f07ee2392104c635041209921d8cb150aee1572098c34b0261082610481ad0303003c0c0859d08160e62100c181001e2c42098c011026107ee2f985ff0ef9022e295808b0da21f2c3d782010a56022c153877f142a1fd40fd8767047a1cc41378b15156609743f882c10fd507ee295808b01f20e241e5810d15aa1f2c36882b1015e0e7c20d86e3018a118409f86848117022c0fd85ff15aa1edc3cd86bd0eea080615582ad0ac907ee0458389079603e456a87b70f361af408681fb0bca0aac33a41fb81162b54153820107120f2c50a820f0eea18cc39380bf04de234c447808d169a1e64384828f040d07c6097813f14e5022e07c891f01f2022c2ee85ff0ef60aac156823113720f2c2aa856106d20ec2045c201054e0e6c1e581fb15c618d4319845308ca12d42b081f103ea0aac3bd823d130e0194303897f162a0e6c1e580f905e6049c4b984130c5202945f2888f09ae24c41c084910b9a022c5d74607817e157428c8799011a2f94447826f173d158607c855507120f2c0868567076115561e58026876315544b941fb81f20e241e5810d12e610c420d87a70d921f0c387856103ea0aac3bd828f0e9214c40fd427d847a0ec413e888e821b044408645818f32024c5d7457780b209bc57f8b0b17c1022e04583988403285410082ab055a0aa435287530eae21bc2aacb53085a2a842aa42018ef617fc32785e30b0215dc15387690eae1d4c352863508a60f2c42d8a250f9204343038695154608023b4c2b105661f241e586948dcf178c2f085548d2b15dc34a86ab86d2159a34ac5e30bc21a5450b464f8ef6193c41386fb0c1614c46204695827e2a22327c2a70c9d19d65508973145a10b42aa464f8bfe268a2f4c7a70d921f0c4c6834d1071179e1e58a6c8097012c03e456786ce0d822b2cb530ac32a843e4855590722a8c508454d881a20fa0fdc1fb03cd14e6103863286671464520420184020cca29ac8270b022d32292cb530a4a20e421685350c2114ae4f98022847708ec0e788a0886b22dc01143b980161ada169c0230572199c3e842b9804613d44568022856b093c1288197032a24b212fc18517d9083e56a87de8047097c3bd82af0046047c10789dd0e1e0a6c33a425f841e008c08f8291052609363a4899f0e1d047e15a824d041e008c169811f04be1dec2958329165a1fe40c482b8823f0ad416984ff023e083c2cf8a6085a70ad4126820f00460b4c1dc877b086a149a295c231104224543ae45279042147e4d9875c886b17ac2cf882104de26dc53587dc87730f5421a8143077110d648282930e110b4e08f82b5049a083c2cf802307da239413787c505a61dec22183ed0bd615344db876085a70fb4472826f0b3e174427e89b30ebe179c3b0411f856a0934107832901f20b4c01189050e0e0a4c3bd85eb136e1f4c58a84fd023e1d6a1a9c5930bea17dc2b042b5849a083c01189eb0ef6284c07c82d30bd61c941f684430a55097e149890a849b008c10782af0ef60a4c15a89eb049a147c4e783d504be267c1a984348a3f0fb4472826f05221bec244c99f0e6510d63ae83b988b22a1a1a9cb1505220ae661a874284bf1bec3848b15185d093607c82d3056a1d6c3d9879707aa2c5414987d30e0e0ee43554233933e1bda107c20f04661d8c56880228467083c126825f06522cb43f6823315f61fca15bc417063108ce107824d04be) (q (ReplayFast.packedGroup 6 0xa3c02541b9892a13a41fb419180960aa45ad414188561842025c1410e2a012c1194141832209342d18141009609bc58a8ab30c7a174c27181b904be11ec3a387450e8612541938a3105d5097e4cf8bbb0e1106e60258191049a0504137863d0372267c3a58b090e8506e60dc8708849b012c0138707133e1d020c8c04b0499050602589a70282122409a820e8283050402580270df22eec0c8414180961c3c09a814083732eec37c41918e0e1be438485a307da08243e284ff0e1a2c3c385416f87220efa025c027009605bc0dc825f0e4a1c5422781910be6167c30e80270e4a2f0c29d893107260b7c1f68209097a0eb212fc59f0be6009c1378ab314ae138c12f8741089e18f430e87430a3a0dec2b5854905d72a742bc425f8b3e29ac013825f0c7a2eec3ed8b0f0fb9097e3e88b0f0fa506e60dc80bf004e012c0b7871504de1d0449480990cd906e60b781b904bd0b8e27188c084bf097c16fcbbb0e4d097e10c80270e4a0fb4104844509c60bcc12f81270bfa245a12fc21905de0bcc15381270c6612442a483750ae506e60b7804b03722acc298852d0fd106e6025816f037209bc31e80bf12522eec31241b982de012c0138ab30fa2009c58a88110fa505be025872d0e9205bc0dc87e704be190214fc3f90645097e01387d5089e17cc3e186c901de187c3b782930a3a1dec10c881103d2079c3f681d3039a097c097813f0c8a1a342ab84f3097215bc1a78317008d097e3e186cb0d9203bc17682a7055a18cc31a8ae312fe156c232898d100e01941a6835d00ce011c4cd84908373009c3ea81b90c8107c62768574837317cc3b78ab70a760ca42318ae3165a298c421416f809605bc3f382e9053e1fcc13f87490a6e1f0c36482490c3e06e40f382f303e20bba0dcc2190e9105be12f872c8097012c0dc816f0e6506e6013804b0372167c16f871705c61d7c5dd875b0eba0fb458787c50ec10b8e013875b09fe082410c89e10eb90b7e02582930ff61dea0dfc813070906e6025876302df0a4c26b404b809605bc5dd873282df012c0a182f102de1d2c025873d0e721a844f083d70f5905be5dd804b804e0ba405f82e3082a0b7c025877b124e1d945268a2b0e65012e013804b0fae1d2c3f085a30815012e013804b0eb61ccc3ae82090a62138c27f88c10ebd012e013812700961d043a185a3088a0fb407c848b0f8a114c3a383d5015e2b1a025c5ff04fe012c4d986bd0f6e1e6c09782b105d614c4308860b0dce0d540f4404b8ff204fc0978127004e0a9c15882eb16ba18cc2a4804b0b460fb410487c509c613fc298816f11821f920b7c53109c6182c2bf8b0c80971ecc35c8b750ca208bc057885100961f4429b825303ce2b6c0b781d8809715242328ae30b4213fc55885d106520f0c24189a90fa625fc2ad8b210e3e21240dc81bf0095135e493877a882b1cb43f98749082a14c425ac4f3118110563f3825f804e097c3ea440b87da08243e284ff0fde2c3c3f442e3804e0ba405f82e30ef6102c16f84150ac20bc220ac4150b460fb410487c509fe23f43b2876115d61d7a20ac02711fa1d6a205c8fd0ec50b8e01382e9017e050416f82e311d21cca171c5ff05c6102c47487428817082427184fd09fe23a43a38745092a0bc415383f78c66152458643dd8432154c58f856c85c7009c1748af705e50b7e392872704f618f2107c0af166d08262d18a6083f71254586414187aa29b43b140c183420b7c132408b865e259a013ca15004e14ac398852b004e022c4d987670fea24d455987ea80db102c235402781f2247c0368027126a0602036c0270b1e022c56a80c10a3e083c2d0806d0a521c9c137814112260b74405811282832b540a0806c818317340fd88ed004e168406087e5162a1ca2060c3cb12e6104c07c80c107b907ee2e680270b42022c30441818302167c4d841818fe616843f4414195d61f72036cad50fb5009e013813507b9009e0458141004e2084384402789ae0b8c1498141073602fc0c0811307ee0a6c1cd83cb096a03e435580270462022c393814311aa24f420a82ed00da0e2405480ad13f2197410887148303050410480f909ae0a4c14d81810b8e082407c86ab073612d44f2823101161d243ef8143127a235420a838905da01b405480ad13f22c6a0c0c1fb0ee9050617184d7028228543878181082628920c0c52b10460e6c17480bf10ea060414e8541126a1c2a0c0c2dd030114464b78079090d050623680f909ae1814045839b05260a6c288823107120f2c51289f9096a0502288c08b0ff21cd20a0c6ab0282162414082830a22100433e41418bda17bc0a042e389ae022c30d82e30116149a327c8f50fb519065dd87de85c714ac411808b05d2112c14988750c122f04314846315c6210c409820d070a0b8c08a848c8c532f0429d82468c3726cc37d46099366216c189875e8b0f08bc118874e8b030d741c245778b7e161a26bc4d70aee285432787f28aef022c4ff44d789ae2b5435e87b70f36022c2bb44d789ae18242c0808b05e204bc1778b1501f20f844b9841b085a1554390871d1545182604582ef05e203e41f089730826106c2168609018313b40604609825e1e8c3df86c5154503061938389024e10941df845301822ef42464607824e0bc22e6c7a70b9916062c080f907c2171c2e6c08b05e2) (ReplayFast.packedGroup 6 0xc1418483ac8597166c1c3894904c10aae01b8ac4853f116c1e04285815e15dc5408bf3078103c615380f084ff02243c440d994ae036443f427d8c02167212dc00f0139093661680228467087410a8660842315b42ba8551137507b60f68a5f15c5083e2d283c307be0d4c37441ff887e2eca0fac54b099107b6231884283d703e43ce85c682f7008c3ec80270de90226044871a826b0ea430e4089811206143c68135038a05ec0ee879109fa0fb43c788e515d61e4a0eec4e3115d05ee09a81c50112060c3c5817b01360a944a581d787e223920bdc6df026a138c04481850f1a060c39b80f902f61e4427e850a82f70fa42e44135826a1e4449281350f2202240c2817b030605d40eb878b03ba026c152829d0bf2110c3c6861d0a3a25644ce878e83bb1e3407c86df03b70fac4a741358112003c0ed809d030a04d43c641db84f22072044c693013202243c982a503121e3409fc529096902260ed87910d26075c0ee80990dfe025c36f8089036e071447283ed13a604fa0eec0990dfe025c36f85d10ba60fb4137813e83b71a4c04b836d0dbd075e07c85a30b521e4442b878c82cf14a4085413f8f162d0c3a8413581321a4c0c18737161e15f43c7412f81f2215a085c4f1118103961a083490a89032e310862703ea2a12061c1370ce1023627a88cc810f043c3aa40538562084417740318bfe14e43cc4021804e02fc0258087002e17cc010872505361bdc09a82910ef600c4029808d0e4d014e14d869f0b3e17cc22183ed0aca1dbc29e8a9108c62b8c2888a368063249c38b4021810e005c02580210536014c1378ab3162a18f44e783d50062030c209890c8187167c0f788748063273c3ed80310fb9014e04380170096008414d829100a6075c4e785f3011b0f4441082a70a11014e2cf85f307da15943b785410a7a2f4c1c9824680430a6c01080270e0e0f0c09a8a6d0eb609bc5598b150fa21f4c018c08d01962cdc15386a8804323940e2887e802f008439780170ef6014c37b81350061014e010872f002e1dec34e871d0e42012c0f18053041e1c9a029c0170ef60084029872901821cba029c021002e1dec397869d0e3a1c8409780210e5e021c07283ed10821cac19383d5088a03e400b877b0bca1a7438e872105560ab40298127027e122c32284530c1614bc29082e50cf1014e00b877b00421cbc018c69d0e3a1c8402581e300a5005e010872f0d3a1c74390804b03c6187c13f80310492059c3c1828f0dee04d4550861111de10cc33c864d05e20bcc08580170185059e010803105ba17fc39780e5010e012c07c828f0dee04d40b3872707a210ac308847f0ad227820b3c5a307da174442086350c66138c39584530a920f541938a828063008404380e505d202fc38b827b0c7a1c9c0a18a748043021c072804b032200c4194802104de18f43f081890fd220840a1826f054e03dc3f7808d966e029416082628043021c13783d5017e24a43bd8021011903de13784fd034a244c2cc84dc8043050c2f2823101f20bcc43780cb084e105c01089b913f627d4551408d810e09bc31e877b0c4a273c384879b0f6e1af407b4031810e03940c8826f0c7a012c17480bf04fe17fc11e82dd05b6223c48988d3051e02340b389cf0f3207740f581ed0aba18ec090825b08d20d044148383095a00c403e419183b606443bd804b03c607fc3a986a50eae1d943ae820f8286014a0ffc19109ad076e0c8877b010e03942d183ed0ba2138c27f89270eca2e743af419184660394043819107da273c1e185ff03fe1bec3b2875d132e076a0ffc9cf14d90646119804b0322273c0eb818914ea1bec3b2875f085625420ebc9cf041e1d720c8c0e5010e168c2e881c50c7903de07b82f0825f0bc4097827c81cb009c3eb8191004e021c392804b01f21e5c35c87b3162a2acc3e987d109d20c9c24a81d7026a04bc09f8707051e1dec2f2823118460e441c785db09962ce40ff865110aa002407289ec83af009c043872504de012c3cb86b90f66078c0eb877b00a7014c17841d7849a223a0c8c04b004e1d6c05789910ef6083c013813516c1046e29487d0821703dc056882b042a087416540f7855a21bc1798433083e2a8a00bc215043a0b2c08580f7002e0122060c5e50755021e02580c105361c3c482804b0182009c3ea80870fbe0a6c38781350be6169c153863508a60f4408d853d14e221d208dc04b004e1f5406080870be6169c05f8ae7023621d41c98541053d046e2d38ae7093e2632043c5f305220a6c2d385650ede14f44c6846315c61acc043811a8183064439687a70f861b2402587f30182075c09a812f0e1e0a3c3bd827d84621794437828305de2ec430541d780961cb40c882f10183030409a870f051e1dec3f985e50756097a060c7f30f4e1f0c36481e3018217fc0eb40c18fe61e9c3e186c903c6014c06041db88560f4423c40c1817e1dec06082a70c660ba413e85190f32023444781b317c9030611e81db1602030213ec633017e157413e824d814a2cda0ebc77b00a70aac15682310bca03e443782f3043a014c550860b0cd22b341c7840118460a140b981d68323012c126819084bf06243f3424d8ec60a443bd82a90536241438741918ec6093409a870f032226ca126c7f30f4e1f0c36482f10566064438782f311de2b345d18aa28467))))) (q (q (q (ReplayFast.packedGroup 6 0x2c06e81530141005e353800d0016027c00b868305aa099447b4017813e1a9c00680170d96032413482a48193032434c83cf12410326006800b017e07b200bc017019217ac04f86a7005a0034015800b16be09ac00a8263054e224200bc09f01b2005a04fc6a7001a002c349809f086a003400586930046187c61b83550f49027e45c800d00161a0c35386cb013e09bc34f409f802e1b2c2cf86a700ba016c02a834b0d7e027c31e88488697005c36588e50786003400586930d961a9c34f8ab30d8600bc5568099001a002c0108699103e1a6c189877081b30a64335409f805a003401588dd0772009c357826b05aa098a00bc6cf002e1abc353802d005603642cc83f904c60a9c16a86d306961b2c35786a7005600b413182d50da60a9c06485e500ba016c02a800d0016027c4248b5f1122005204fc0290056002c1cd8b55013e21a435f434b81f200bc0168029001a00ac00583e9069603745bf86bf07de1a6c4b484e309de1374363434b801a002c0b0834a879f00a401583c3079e03740b086be87f31a9c0068265801609a413581ed0d95036600b86af0d4e00b4015826505ea2c0a00bc0d9002e1b2c1f4c00d054b002c0f64017801a002c2e080230d06036400b83b881b31b3c06486a7005a0034015800b01b21b2c13882610b1e237400a805d00b60154006800b12822dc4347809b1091036607c800d0016036442c801481b3015402e805b005a1a9c015899310921a7c1368263054e0362064c6a700ba016c02a8809005600b406482a506ab09b434f42a5805600b45f286d3001a002c11e8265059a1a4c152802286972dfc00a42a58f4a22da0f6c7a512410366014802b07de181c06e40c1800a1a6a04cc72b01821e3c0f688b90fda0a5c3a380d90fa6026455c40d981821e3c06c835483db0d540f687d301821e3c06cc8b901b107b63f781ed0ef203043c7898b082e1c320f6c0c10f1e0a2c144870d0e8e10c44b640c18e5603043f2834b0b9d02661aa80990fba0fcc62840c183da1fbc15280c10ef10d2e152877903da232c3f742a583da1fbc174834b0e8e2bd429882a50fda008c3f885ff07d218cc2a483f90cb615b21fcc0990fba0d541f981ed04f2176455884e307b90fa61a58747069f0a9c3fc42a5854a22bc39587fd093e0d521a5c28f054b07b417482a50e1a1cac1a581ed0fde1fb401187f1069e1f4c1d4c3c70a6907b61d488b901321f741aa81ed0bf21fb4011865904121fc43b7850301321f745e083e887530d5404c87dd08ae264c3e941ed83da11ec1d4812f0fc90ea61aa80990fba169420a819b07f20ea422383ef06a5105622c81e305d202643ee84370ede0ea43f841ed88f602643ee848903da12b45e08414895b03e43fe85c483db0d240f644898ef2116445887f088f711640f182e906aa02643ee87ed00460fcc2cf88dd11ca1fc40cd887f04f210dc23d8502886f10dc43a447b81321f7429d81ed0c5111663a3834b01321f741aa84578fda2f2c13c872a86970d2c457441785160a5420b877886ab0d543f680f90b8e1bbc1aa83eb0fd90d5639586ef0b820d543c7827501321f7422b863d0fa5115e39586ef0b820d543c7827509910e1e1ea894c86fb24441de412d8be60b5431a40998e5604b43e983870fca026420988f8825b0e1c3f2837d0fde04b4377812f09ae1fb21c3c12d0dde115c492838688af02643e9841308ae25743f64457825a034c377437d8132104c25a8099082606244a887e4825b04b4386813706f904b609687ef0132113c3e98027095904b6096878f02860df604c84130ce104b604c8413025a030c386412d8132104c14a84b4821b292c086847a81a709e455840cb86f6115c4848459085211f41be812d153e032c2b940a3829a034c431409981321f4c05188930fd9028e04c87d30a121bbc05180270f1e1d6404c87d309121426395827901321f4c264c93515621f9225ac96d0e8d02661e6809881b3236c3f64099896a1de404c87e501b203043f740d9813224943f685090e1a142c26486ef01b2075c13c85028a17142c46d86ee8a1704dc53687610e5609ac0628a87014a114c22c88630fe20b544b84509924a026c28c86ee813324943f685a3096a1de428486ef0a161c3404c86910a221fbc28cc299099114462f28a2b030e1d1a285c6ef0992142c4a087ee8a171bbc09b8a8708a611643f8819b10ea18d4318853b11e1142649283870e5512d625a87470a161fbc28486ef17760bb43c7828b0e19142e28486ef0a162f9c3f6450b8b820a342644509896a1d1c04d870d124a1fb417687ef0e56135e13c81d6896b0a3c38684b505221fbc215869112a2061c3f244c986aa1e3a25ac28f0e1a025c37782890f1e0a443f78a2706a912b614c878e893f0614612448995aa1bba1a7c659069d11d6211847488f72a843e48b5312ed11e62f5883c882f17945158746882b14ec5e6408381c2020a094c0ab02520312019c0330039102e1e185d487f317dc2fa8bcc87ef015c03a8b3a87d314ec0f68bcc875300143e943878fda09e41f8887286ab008c01087f0869f170401086ee856f183415b860a86971cac0c487fc8683134c2814285864e0a12176c42b12d90bae2f582831142037c070893885cb0a243bd4139954223bc5d28839154604e216fc17516f50b6e1a580130022) (q (ReplayFast.packedGroup 6 0x27ec1b5836701f22a0c42587c30f8e167c27185d107e21b9409b81430e060a643c241a781f2235a084c3670d59012e1bb842708fd00360068726802b089c10f8028801b012c084878b001a1f7c13a8b410fb600541e185d50bb2168c20a8a970f9d05ae21888ea802b00343ef804b02121e2c5a087db03521c2429a87cf0b462bac0dc400d801a069c3ed8183002a03e418284f502d61722182c1a70fb6023437541a9801a042414a878a8213012c0068109060a1f7a084c1a902121bac0258279103a138c27f8b9d0fb506a602587cf061206a42ad870886132bcc025430582ce2bc2152c0b5111d07ae2c7885c83c309045c941a982121bac00681831835069e0c4800c821313e43ef80bf03d5003608487df061200343ae8743034e06a405a872703c2149c3ed41e18096042e29b810a8353069c006875d06121c9c13681a510d6219a0d3c2a502131d0c084815700950426006875d061204243ed8271034e1f3c182881c834f0e6c3f181090fb6012c3a18531061200343ae82710c160ca42d0804b0bca1dd411e82130326133c0a98435095206a40d38baf03c20d7a267c4ed064e133a292c23d04250426084874286131d0c18487db021313cc084804a861300340f587df0eba2acc39342a590961f7a0b5c3df012e1f3a006c04b0e8614c400686eb06121f7c29287db054a20440b587cf0fc6168c3938021082a1e2c2b0c2750ba51496375872709f22d043c5430983d6003600684ab0fbd0036393804b0e8614c418487b70f361af42b0821905660ac400687db161e0dcc3e781e905e601a4292400d8432012c13c80bf0a621edc35e84ff10e620741e187cf001a30cc0f445618f1615845a087da8a230dcc19485108ac3012c5758373126a1f3a184c8b90e861fe43a1804b0f1615843ed85370e4e20443ef878b04ea1cec0c984150ba6163418445618e4e2d043ef455d82a616722adc4310c2113e62e0802300421f8a183c1a509f20e5418342eb84760baa28fc06105f912ae27b887c868f10dc11f859c86130ca41aa404b80960c221a2c269131d0cfe2d2853b10e90c2645c87de81ef09b42a5404b80961f3c07b80270dd61c9c06983088617054c0178435065209c413c852081ef012c3e780f7061324d43ed430589fe1c9a025c5c10fc2012c011878b06121f6c2cf85c100461e2c39382970e860b4658781b984ea12d207bc3090f15012e3f085c10fc60b44375804b052e00843c5404b8fc61f8416886eb033617043a180f700961e2a07bc6eb060a0c243ed81b906521c9c58780f68373167c3ae872704ea06e425a430996821c9a182c2a705aa147a168c6590e4d0a9629484af0c9d0a162d189e6814708ac4b5400b8016028a132c00b0b050536005814c8447002c11140618016018211ac00b095507b600589fc81af002c11a40c98016205a060c00b0609027e005830a8133002c1a2406580160d1a02ec00b0611016e005833e80ab002c168402b801625ba014c00b00c9007e00582650d6e0ba419f8345068e187c04c80d70182169c23683ef125e0b6a00bc4530c55003621888aa80170034005802b002a0324564801f001a002c01486b7005600541f380c909c6005c2de82850d0500a6006800b005600542ae855b003e0dec06484ff0d0e138c02e805b00aa00a41e183f1128a2122014c55d0ab609e4006800b003e13fc34380c90056017402d8055013e239401486bb152e212200fc01f03da157200fc55d001a002c015801f002903262ae800d001600ac00a855b082a07b400fc693003e0a9435b402d93962e5a015c55b001a002c01683f30d6e015402e805b07da21241c4801710be2afc015402d8ab60034005855d005a1a4c15280c90cb21ada016c02d0abb0034005867a8ab722e4365402b80561b0a04cc5ad004500ae0158098898b13144e042df85be02622acc4c513a903de07b809885870b0c04c45538f8a02622a5c913013114e659680988a571314617452798220262290c9c50131146641d80988a231c8c04c450b95c20262284ca7f013114162628bb88a0729ec04c4501898a205227ec97f013113ee5f8809889f3280c04c422384460262277ca7d013113865bd809886e70dcc04c44df8f82026226ec4c5169d136e3dc809889b32c8404c44d595ae0262183c3070131134e58a809889931dac04c44b594d60262256ca8b013112ae45a809889531ec404c44a3928e026224fc841013106a60d480988347068c04c448989aa02620cfc19f0131069e0d3809888f7134c04c44598ab6026222bc559013110de2558098834b069404c443589f2026220bc4fb0131105627e8098835b13140d643f9898a15720d7c4c5035d0fa62708098879f137c04c43b989b602621aac4dd01310d2e26c809882d312a404c415389460262086c4c50a0103662628504805f20d404c402d82a60362015c8b90d9600bc01688de805322e4365805b00aa00a401583f1013605a200fc8b90d9609e4006800b0d26005c35886b5003e207452b869b021a1b3a152c00d0016099645c802300421a0a0f6c02d005222e43658275039608940068ab1031d054e45c86cb07da168c13a85d481b30034005869b11721b2c06486af159613fc49a86c281930034005869b11721b2c014802b004e1a6413c80dd02aa028204fc8b90d9609dc46d80290056) (ReplayFast.packedGroup 6 0x83e2d0859c831719bc231414980460864055c0210e99020e041827e813b0c9c1bd8a95077e0f0401a839108b6022e31f83708107170404186df109a1c6a041c3cb01f21c6c137875115a602bc045885a803f03e4118896111fe24542f38ad3057601ac0a440118b4a18142c885dd0bf217d42fb819b003e184c00885c10046044c0418189168213fc04e87890f021cdc37e8a5704620d34186826f04f217443a886df07860a7415f875501de02ac140828307420e940e9838b071a13a432f848c82db0c9c2ca89a912561342041c01f0e4a00442e0819b00461c6c14b8082818306a42ea408380fe00442e0819b0046184c2c885a501060304261871b0022066c2fc81130b2a169421a84e301f2153c232816d0316064c324416d8dae09ac1078716810700442e0819b004617e4089823101f217d42fb8bcf069a01fc2ee85950b4a05b40ba871b0e2a1a7438e82990dee062c13b826b0dae1c5c1f082bf12c2020c2038281039a074c267848302662b920c5c5c100461c6c01784650dae20dc55f87168023062c008801f0f121e44333819a831700440cd801f0bf2062c15780050e4a062457b82ee8213042417542b782120ada065c10901950c960848324846704241194139821204e2274c1090cf90c660848318899f042440742b582120ad2083c109020d131e08484c6895304245c7449182121982247c10916a1123608489be858f0424163448b82122a8a023c109008d121e08489768103042404042c982120b2215ec109057905260848148890b042441c44838212285a19ec10906791206084864288f3042433b447582121912236c1090ca911a6084865088c7042433943718212194a1a9c1090e0107fe08488a4831700143b9401180221cb427b801f121e1c9203fc00f03150046008829705320d3400f819b0bee17d42fc85dd0b2a061402d807f03fe1dec3ea87490e1e08c407c8353054e0afc3b1826704ba06dc0c984ed0d110d4e08486c90f4e0a0c140823b01be038c0e681d30bd2203c01f8033862a00ca0ffcc2d033506de19485388023184c0cd85f70bea17e42ee85950b2216940088013108a24c406084c3082e06dc0e289b715de0a9c12e8bc8823f0bec213408580be226200fc11f0b4a007c226835307860dc427185cb010a066c01181ff0f21047e042819b0b82047c0ff8088803f17d42fb808503360044009801e86e302142fa85f7063e118a00fc01f03fe1a4a04ec9a50022004c00f40858bea17dc18f8591010a184c37e4085882e13fc2fa85f7033606140db81c5010a02fc1b8844d0022027400f8bd6810b138c2fa8085115e2b9a042c5a506a60f0c04288b7033502160cd85f90b2a1dec37886a3010a09843b1820f857e26ca04ec1ff082e083c077819b0bf2165430a8371013a1b740428aef04c21b6a1b8c19b0b4a0d4c564820883ff083c2fa85f7063e118c234847503fd083e14c85f50bee0c7c107846308d2138c2d2837106a60f0c07c85c90e1d083e2d285f50bee0c7c2c882990e0a14fc0c284c309c611a4347870f012e233436a41ff83fe03bc23685f50bee0c7c23184e3041d11b62d281fb08da08241a9420f841e066c2fc8479115a1dea23cc5f50bee0c7c0cd85a5114e2b9c1a9891b01a2307428589cb0ec5083e2fa820e88eb03bc05f846d852e096c0c54469833610d456485a503f606441a9446584ee175456481a883ff066c2fa85a508ca236c0ff835315920642232c5f50bee0c7c23184e30b4a18541a983c30b961cb2107c6f103fe083c2e544638bee17d42c886fd0a7e15045e74079887601e421c445182c2109a15ac5bd056903ce08280f2889716ec54140638b76018a224c5b718410aae1f382aa80630b74018444784d6263a051c15d014511162dc847887eb11b41fa444388da11421c1c46d070511062368468801b123c006443d891a003221dc48b001910e6243800c884f1244006415f82be00320b1c1630019052e0a5800c829f053c006415182a200321f9c43d00190fbe21d800c87db10e4006416182c200321e9c48500190e06241800c86ef0e04006436b88ca00321b4c46300190d9e220800c86cb1124006435f888e0032184c445001905560aa800c82b3056400643058896003210fc481001908261f7800c83f7110c00641a987e600320c8c3ed0019056e0ad800c821304243e183d3021224843e141098e42042420a81910f8e295c13c86e50b8209d410f41918b8218140d4827904ea09bc3728785004606443e541a98212105407c85d9096a0f0c2d186ab0f65042642587c303521c8413c810915621eea084c0f9021106a637281fb001a06a43c2814306d20d941f3847c835307ec37281a90e42212c3e1830904120c143d9430986d60d9427184ff0f7614a42b543058b461582104c00d07ce0da41b2847483f71b9442587c3060a07ec2d185a10f661eec1f08208860b212c3e1836907da10943d941fb90961f0c1828a3f0eae0dac3908acb09fe138c0fd87ba860b1b94425821f8f0a008c01087ca835306a410f83d50dc9087e3e3884b0f8606a41e185630e4108261b3836509d21db20d4c1a904121eca084c49509d20422104c36901f2159a0d4c84b0f861f1c2cf836b06ca06a40068443043e1f2c104887509c614742b5421f8f860fb401187850e4209d447241a986d2))) (q (ReplayFast.packedGroup 6 0x143a04261854a19b2037c71504da09843a28235047a084c3a680bf0e6e0614336806f012e1d0213ec1850cd9098607c8857007d08d601f80f9046a1d041e4894f0e8a00fc11a87410e2a0f2419489810a7108d611a8a650db109061f5803e846b00fc1f58119924200fa015c02b0e2902ae2d2855c80cb05a413e403f80ca1d14279803f173a1d2a032c749046a090439b40418652148201fc0ab008200fc39b40418e2a1d242cf81190e6628fc1e182610e8a010405581b905321be41bd8137118e1d340cd812d08a6019430e841308ed046608c80ab16860102130c74904832d0438a40418e920abc3a5859f0482010438a42418e920abc3a5859f04c20f0c0c887410712090443d8749055e1d2c13081910e8200443a28aaf110d09063a4826103221d0412089350e8909063a482c104820abc3a5859f05d212fc4f442c18e9209840c88741157e02aa130c2410e920abc3a5859f04c21752157c2af0e920b042ea8749055e0b042ec871509fe1d1429484150b46240c3a042c18e2a1d241208b410e9206443a083890156217c3a242af8e920904130c2750e29097e2d181910ba109662d18255832228fa120c737046b00fc05541c387aa0c9c18783bf00c611e4056867e82330a6437c40ab8db202ac38a4109887e22ca07bc1fb064502ae3a482790cb2034c3a087450156105452b85d90e96254c0d440ab81a61d1432c8a690e81019630b871500822e143a240418e9212d40dc82790e6e1b6401fc023015500ae02a86d8802b010401f82370211002e396800b00560054032805713a2099c07b40658e5a00ac11a819d0342099c03240f7964a286a00ac72d002a00ac0e187f3052e03dc3a48b0f0fce099c08c899483871fd4120828903850906120877a803b0c5401a801c84831fd42f588cb0756097c3a4423f90161dea11ac72d0056005407b8be8844f058c17e40f7859a03dc3bd41eb8a9e18aa0eec8cb0ef503de15382d513921fd2032c0b90d4500ae005800f801e1bc200ac00b0de20054007c00f0f210056396800b04ce069459289d2801f008c01087f480171cb401580150e5a002c032800f14420a72032c72d002a002c4ca87490fce0a744d0857a80572c94005879100461fd413682a51656084a00ac72d0056002c3c880230fea1a8c120885d0076288438780f711ce0052015c00f16450056136806502be053c01480150342072c27188af04da00a40d08183004607ac5f0802b03c21a0a032c26d00ca077401181eb01ba06a43fa8b2510b907ae05a81830d461a0c0f580c483bb01941368923101a00a400a81a103ba072a032c06507860824113884b04da060c0d284ef03c213dc34382550d35089e0d4826d044e06940f08b22844f06a4136818303121f9c35180a185820782032c18904da033c05a8183044e02840d281cb00ca016c04c84e3082a22bc4c640a184da033c05a81830142212c35140a184da033c05a81830d0e09b406780b5030629a45df80a0844707d40e3c9f913e206c623c867e831f038c06f8484819f00ec0af80dc819b078c0c740c5835222a202ac0c51096002e0628055014a02dc03080cd0786002c0678505064e2af43ea8209068a11243fa40cf80aa02dc066800b018a0184223850103520fc41e180a5157a08d2066c055019e03340d840cf819e0152050c81f014106c61368055016e01840e382cd04b2072c02a80b5018a09b40d8865910e61754050859f052a15a457581b5926a1f5a0d8c6a3030a043202ac26d10c605340da80dd10c60534136805504c606c417e41c382ae1d2202ac1c3044608243ea838904da2c9450d87f50d921e9c1e180c5054e015416680670ef6231c3f38189030a1d2451082310e1e2b0c0844223838609b41fa886b1839070e1e183f1038606a20dac26d036a00ec02a82628387218c0a681c3018a088c11acac90fb1070e16a844703861432111c26d10d6031411a84c1044508d65648b82844714ac38941c784da0bf44068060826b102422040f7983a1f52062c0c50076071c2818234818b15b40ae805700b2088c20a84e309de0694136823f01ee098416a80b50ae6060c21b82df0abe0d2428a851708d60d1c09a80c5055d14263bd87f31702202a09ac5a7026a14221a3c399068e16ac2bb86190af915de07c85c30aed15f61e183cd087515ce0d2826d047e03dc16a8261016a15b402c85728aef1f9c3ea89a10e9115ce032809f0abe138211fc23f048216642b68059034a13842b982d500ca157a2b9c8bb0adb088c20a84e304da08d402a8241115e188a2b4c7e90eee232c3a2437982be053c01442c9872a017208ac209070a10e2063c115005101b60c887f7033607ec2d384af018e01b4191861d06ba1d341c98b3484970c9c1bc406d8fee167c257819b049606440fd80c70c3a0c8c1ae838500ae01b403c424b8a5a23d43ec40c7832207ec191842708720e4c52e40c584ce0694594406b849607f409480c7018a01ac16443df87be24722b3c9070b8915960d488728ac7169c0fd861c8a4f04bc3e844ef89de02d4293456183c60a720acc15900510c6618c8b628a170fbc1af871e89f30d7c30e40e181c2038c26744e986520d2a156c2ad149113460a88163005112de1f588b689072274040880a879708bc07c8252871b22fc25b42eb83521762157c09b0545) (q (ReplayFast.packedGroup 6 0x1b440a183e710422784025837b05be122a0d3c0630fee0564398876700aa1bd41f3837b034e2a3409f41a7840a018c3fb815911960bb4181417b851604fa031c7310ece069c005826f0b3e175403186f500aa0eda031c06302f61fac3b381a700161cc42cf826f161e12d2031c7310ece069c005826f02f61fac0f1813f02b204dc2cf85d5078612d424a8a5709c61ebc368818b0f2a20ac10e87ff00c5078e0bd87eb02b20a643ca89330689069e0bd889f02b105ee3988767034e05ec3fa41a784de078a0bdc17b034e056221cc09b027d078e27f8a5682f71cc40db876682b31cc43b38159036e0564398876701f213b455985c50fe9025604a813e82b31fac0bd87310ece04bc005826f0b3e078c0ac84b4886f167c0624409852604fa0f1c17b0e621d9c137859f03c61022206c7a10b8d05ee0bd88b90fe90c46184813e82f71fdc0bd86f50e621d9c13785650fd62bac0d4832909a9070e27288c082f71cc43b3826f0b821fdc05f840d0f2a05ec2d1819109b6175c43988c90fd612540c885a30bae138c07c87af167e182c2f084b10c220c440e1440d8e621d9c1378b4105821fac3ec8a9709a510260c58794880b0a6409f43c9835223921d5c43111a10e861e6877087330d1409f415b82b604fa125c6f3135a1df209fcc490dee170409f827904ea1b5437f802100461c4a09fc3990e16170409f86ff00461c4c01086d50742092c20a837314ae1c1c4a9871084970e8409f86ff04960e643858933027e1bfc2e080230e26008436a81831899092e1cc870b07421c1c1bd83d904950e861cc870b058224d4383413f827e0e6627f85c103122d0437f80230e26008436a82790aca207452b87070e220e56211896c80cb0d241cc806486071dfc1458712823302cc08c42b789520ada0e5c0d5084d043e1e38389064e03e450083030936043c21241af835e072a18cc3190fa10e3e1c786d486330c643c641e38b820b042ea81a902f5077e0f181de81cb078c072415983c605621b8c1e30ad105260f18148810b078c042435b83c62f3a03fc1e300fd0cce0f183328193078c520402b819200aa110c2210055013e0f1804e86af078c2a343538a7a00aa156c1e30a890896112802a845b078c116404d809a00aa151c54300550a760f182a28537150401541ef83de00aa114c2290055041e083811103610a465ad802a801b00341ad843a810f04440434183830600aa12dc2a91129095e3e8809b0e15085623d8bb68297052c36b41ad841606b2106c97d0af1052e0a586f104de167c25a8ab10dda0a5c36f820d054e00bc4998a0500550836017814b0de209bc10686f50b3e12d455886ed052e1b7c1bd88e507862614229893300560a6c57e847c841b052c378859f005e093436f8ac90371052e492802e825b062436b40ff87ae0ab4247821506e1031e11b858880f30da4096403186ee109a017c02f11721bc2017c59f06a61b7c12686f5033600bc01580ff0062187429e85430e7e0da431a8631087601e410680c68063167c07f85d109c600c4376841303f6296c37440ff80621bb40c886e9071213cc18983c306a61b7c126819b0b3e2b7430e851d14a100c61a986df049a00bc015819b0a82158c374859f074100be1a986df049a066c37a859f005e1ba40fd81910ac617440188bc3067e12f4084873e80630d4c36f824d033600bc374856303220b040fd81e30dea167c37680e5161e154c1918395065209ec148873f06ba109c21c80ff0a9a0a7412d8030805f0d4c36f824d0dea066c2cf832906ae1b5418282930c3a2684376833f0a7e1cfc1b486350c6208341fc814b005e054c21a843d06aa0e1412b881286af0e6c1ab43538b3e0f240c886e9080a1bb4008835307431874209845c86a70eac20286ed0792064437483c30a7e14ec39f83fb06a61b6c55986d686a700bc19380f907121a5c1df80b106a60e82202c18b079206441fac9a10dd10f2647283ab84ea1b5a1c7c6d70dbe295410c818886ff13fc13f82a914ae09e420243478fd213fc397433784322eec52a86d483ef15d40fb856a821f259c08781c6866b16bc48c418d866e063419a4345853600aa0c3c1870055020e0418a56863b2884387428f851e00aa18cc0270dd90ade56d82b70bc60c64243431596962cf20c4c189005506be44281ae861f008436b42e58936144a16fc45b020a11f20b8c96502e1065e11b82bf114102ee13a8872811f097404780ba822f045c17e409d864e24dc2dd8a29015e06540cb809c80c716ec19381f5099a1154031429585ca00aa148c4fd04ae13ea144c2890055081e148802a840b0a5401541df840e077c10283b8827f22e4385813f0e221c2c387859f03720a5e14b8b0f00550b36296818a8583168c0c885d483170a5c015415996ee1faa056c2ff03160c72031c32700c60f041c780ad0909052e0a58158855f0de4213427d8436228a130c299011109061f383e50de105160058762823b103408e844082330acc128403f828a0dfa015c119007e00ac4448732823304643a042358cca0dc20cec4a70486167208cc119033a00fc1f586d909ea1c543a2809704f902ae18a84ce80df0044055402b81f201bc01f85c707d600aa0cec8af007d01be08c806f04821b62037c2350e2a09b4037819d055e09843a642af8e6e1c54037819d108e) (ReplayFast.packedGroup 6 0x77407a80790246096c17485c1004a012c1c785a10bfe2c640ce83a70bae06140ba8177008609ea07ac25b0b82009402584ff061d034e12d812c80f3096c02386f305d200141c78b7101e9011e12d85c1008e01e434b802f02961b6c0008207068a1dec5c8813e80f3011c050807912c6096c2e0802500960c2c03c837b09da04fc1a28219069e083203cc25b0b820094023830b01a613b438e80a101f210dc38b822f084a0f1c19381190712088a023c25b0b82009402585f30b42011c03c8345053604fc30e8413027a006a03cc25b0b820094025804707361684174807916b204241f886d702961b6c1bf86dd05260cda03cc25b0b82009402580791786168419f873f07e20b6a03cc25b0b82009402580470432113c52a813e808f17cc2d0802f0ac60644084820e80872c045f2403f86d2012a010c03f00420fac4908021804200fe017814b068a081c36d813f17221b7200dc3cd1219001e07785610096000c302882300f2268422e87e70302104c55b861c800703bc14e40018ff20aa410c8123000e00fc17982b105660f5c15b847503de008c00082b105660f5c10c8a5505e611d423481ef10a22234001804300360e941d1847307160784263400388d2214444681e5008e0cec0ec400185620acc117821914aa03e400081e503a205cc1c483c50b120e74001832a83cb079c0f28533008d07be246847103c3148c2b8850f03cd00fe3fc82a90ef6086452a813f05260e543d540079126048a001c0070006100c2f8846d0902108401f418f8552093a09ac53102560bcc02989bb0ae1048e05088b90fa90086126802100950286126804b0b820284392802101a61ba2050c0a102462c3c3e8412381421f4429387d5049a012c3928021082a1ba413c893305d5028639287d104b61ba4091818f026a139c43e875b04da02820c7c25b0dd21f44091818f0eb613d443e418f84da06940f0813583061a6a091c7d109e61f5412d86e9049a012c09181ef0fae018c2f98345027e04d428e861d082609840d480c1031e21fc13c8a3908ad09863ea837b027a1c9413c88e5078611fa09ac5490faa2c1c09a80c083df048c2a487d501f2096c37487d10c0a1c9413c826105d6105424a888a82471f5412d86e90fa2048c0f782650fad07be0d488e5026b09e439241238faa093402582910fae018c2f985790c62048c09a81ef0c390a463e8826582362302130c7d109e61f5c08d8b0684b70934025836d0041090e29888b90fce236c54787d081931494064879884670a4409f421190ee146a107c5630a7e14ec04f420584ea147a028c6050d921e9c25787911702202c3bd82050ff208641da8a2b071a0acc15882f30bc617841a88051090908163c886c90f4e071614781c4839f073c0e984ce83fb243c3ad41f18266283a0c7c1fb0a15051e5d6802e820b0a0414181cd031d027e0fd82090b4e0b6a038c3ef0a16243c4c64005800a1bca028c06903d1001610c86e105de0bcc0828531000a2a8430887c916a6156c240833d0846198c345814700a22cc403881f10aad017602e809f041e06a434385290cf609e42ec89030829078e1228243040a1a8c2c781fd0b36078c4c9869a840b0914121858f03fa030413c867a83fb09141218bbf0cf607f421189530d0e25b40c441fd85261aea0f1c309041209920acc0230f2103ce5a583f6810f03e404380f3150d05560aa813e829300ec18a4103974204fa036c3cd0195018e2cf85a30fad012e02584ed0205012e081804b09e61faa025c04b0fb21cc403187f503c6144437a404b8e6201b43fb810309c6018c3fa804b0f5e1b4427683730dea097c1f381fc80db040c27180630fea18142cf81490ba201b40d487d90dea08441dd414980c61fd408184e314ae1cc413a879509e61fac0c482790dea05244f041098ba212f4084410380c61fd408187d902b208141e183f10dea08cc3fb804b015e096c529813e84b7012c1308293124e1dfa119c04b0f5e1b440fec0af06f608bc1e5891505562a845378bab03fa0b7c24242058e62081437a815902061f6403187f50b46012c3d786d10aa60f4404e42058e62018c3fa81030cb21f620e2c12b027d056608187d900c61fd40c885a3058217440e2873080db018c3fa85a30322174447087eb00c601b43fa410380c61fd40ac86f5059a06a408182990fed040e0ac86f500c61fd416681a902061e5413b85d50b422aa43f54139840a04fa081c2cd02b2012c3d786d1020604ae275813902560acc1784103827e012c12d82330566040c3aa425b85d2012c17982f10432096c60c4233809613ac09f82e90da208cc4dd82ef0aea096c2988c18859b2d540ac86f500c61fd43fb828b076e018c3fa82998b3e175413c873085170a64473813e82b3056409f80270f2a2f5401380630fea1e543988b410fd614a41f0831314a105660ac87eb04231cc40f1c0270f2a018c5a087f482b30f84013816b0fee1cc43ca80630fea167c16689030371018e03180f90819018e39880630fd6012c12484f50acd050e159821080c703e41b7884f0fb1012e0ac80630fee012c3ec8423078a050c4ad87f4834f0a3c09f41438e621d9c0d3879500961f6401386f504da018c3fb8159076e21cc4a987ea8097012c37a81590ece03e442c881f0015012e0ac80630fee069c3ca8a6f0f5e)))) (q (q (ReplayFast.packedGroup 6 0x172000c05d012a000204ec17b0eee009c3f488cb00b9025601381570fd100063af80270fd21e7c36080010dda096c3c6809517ce2b543f387d10b461ca413a81b90baa13b41e1809c812b1bb404a872904b61e34055836d0fcd02ae13a82c0812b1bb43e8825b0f1a1b040bd801f0eed000621c80bf0ebe017404a8001004e1fa43cf86c10a6208643fc860b054e0acc2ee81d90a9204d2000c0010ebd0256013805d0f1a05ec1b8405d812a096c3768439012a017401387e90246108c0d3886f0eed017604a825b0dda10e404a805d1326048a04ac1390f1901763f381a70eee04e43c6825b0dda10e4091825b0dda06a401387e90f3e010c3af88a90b1e162c39480950306017202fc39b04b6095c3764027804e249402f4027804e1e3402f87e70c0a060412d86ed0d8203543af88a904e2075c1e18a57024602ac3bb80f509bd02ae3f3805f004e1e3412d86ed03ae048c055840881ab009c3c680d5043206f420487a90eed06f6013878d00be035408bc21914a9017e45c805e820b0d740e540e18876053c07440d591720e64013878d04b61bb43f3805f01561f4432c87288157009c4b1878c80bf1f9c30280270f1a060412d86ed01021ca2019c03f01aa10ea013c8b90e52009c30287e7030209d425a818b01ca02ac30980330ebe2b2410982650882017c2ac4033815600cc3768b43080902ae0c580330dda1ca430281810fce09d425a80270f3e1b0416087d1157e1d7c1468a3f0eee101430980e101530f5419380f901520e2410b82e5093a101c42d89f901550386109817307a6071c10240338c0a1f9c0c0827711b6030414587d0804f038401385f50ac6249401940e1806603e442787d08067009c2fa8349068618143f381810c3a101401988db04ee07ac0604033804e17d430281810c3a104c3768033144a1f42019c6ed0fce009c2fa8605030210142b181370bea0d243948275096a2b2452b8b37014a02bc3af81730426098c22081bd022d009e148893b004e1f442d3844d0c3a066c01987e70e5209d425a8ac9058100ce01387d10b4e0a4449d844d0c3a164c49083c3075a0d641f583e508a21bb2013c605051e0a4449d803301c2009c4c987e6804f1d7c202826b147e279c1e184e311ce0d7c30e84df0a9e009a070c291127603842024033852224ec202803301c3066c30e88e706bd00ce0c5828d0eee0afc2f5840504620d343cf86c111420a0c00a823b03a6038401981048523101414882930bee2d5a149c8e70fa10a462fb860507de158c30e87d1051f264c0c0427b807e084a12ec33304b907060b0803b031e070417e426582e60762130c1c700c1094627b84f30fcd08460e2811f04220fa2116c1d905fa05dc116423782e60bf2111cb6b0529063e0c7817f0051084e0b981e0841f239c3ea420d8b1a0d52100c14303b107e621c809a83af09c40eb4083810609fa0f7c4530a920742041c0830e3507b60b481c509c1020e0418bb4836723ec1cc4083831213fc04187930a6207b40d986de83db16845478080836706cc5598abf0ea106ce55881b3065213620bec58b02fa0782077c0ef0ac107ae0778442809f03bc02740eb81de03aa074c0ef01d103b607780ec827f0c1409f41e986ca04fa0f3c3f3027d0406080813e83cb187c17341e38c3e157a025c6310095078631a804a83b318cc02541d18c6e012a0e3c36b0095071622b804a835b119c025418f85b2012a0bfc2d7009505f6170804a82ef11640254175859e012a0b9c2d5009505be316804a82db18bc025414385ba012a096c5fd0095047e2fd804a823b17fc025411993ee071a013c5bb02d9007e013801e821f16d40f540a9815205ba084c17f040103fe11b818e81cf004410740d38b4a0b0a068c18b01350326301881a807b015401e40658bea0192050c1f91009026e0918788810309e4060407984ee0f22038c2c10322047a034c1fb00e1019629d8c30808f13ac12d82190ff207a417982b300d20adc2484043845e03e415485e510de225c4058251080214bc0404025886221b417f812a800b00140218065027e04f401284ff04f220744aa80a0804b0094032813f00f2011c39740938e3a04aa012c04705d2019412d85c1004a012c00282a104e216842ff823d05ba149444782a503da129c0ce817d117a024c1434065800a096c2e080250096034c04d8271111e01940688c5080cb096c2e080250096001402180d301360a3c13882a503c6084c16e85a101fe0fc4073815300ca2ebc04980c881cf17fc26e828701ce047410081ad0c7103fe002809b0b4222a204dc0050136034c0238043051e028407f8001845e03e4461800081ff0e543b240d38b82034c3bd88cb008e0014397818517f903d61c4837b04b60f5c07f8647152a291401c40d3800a011c069872f03062ff2069c5c10ef6034c0218b710141034e04d80048087168400281a90ba2138c24f80c104f2031402384af068e1c7434e8717008614c410c825b05e604ac0a187f8808700142d080c104f2031438b81a90ba212bc02383470d3a1c740e285a1000a06a42e8849f018209e40628047095e010c04d813f068e01e638e869d02561c5a021c0a10e5e17043bd825b004a1794087400584b61704012804b061e096c02180470b4213fc2e88191014200140c4404384b6011c37985c101a6) (q (ReplayFast.packedGroup 6 0x2860b0800113421f541048311087501360288001004200ec0408145054e26cc026406785020a0c0e680a101be08d2026c021031e058c02880010076020400586f104e6013406282090faa019c0008021134204e2040c275010205cc047821309a6074417e811f0989020613a80ab014a07440f0858b023e06e404085d5098a0f0c17e812702b6033c56f8a6d0eb5033e0b586e8816b058c0d480c4814b05d405a8003014a033a05ac0cf016a04e2067c275031e058c055804d019e019c49a86e8819f04e4587841501e20fd201dc0510042071c030803b04ce023c11b406b800214dc0a285bf015e0f541de858504a212ca01dc0010042014401d80cf00d60514079c45301d716fc05783d5070e0ef41e08331065e2962035c1c705d202ac13a820502b60f4c2ec84e3082a1254035877b161e0a22035c529140e2dac18083ff086210cc3ad86b900d5033e01080eb000200ec02880cf016b02ac4d080b50eb503ae010803b00a20294067c0b5028902960ba82a7015604e42c38adf122a1d6a01dc1c700a2008400080a50076033c092816101d5033e0108051038e02940c7804d0076000406780eb8de202ac1fa40cf82c6000403080c5041206a41c087d512d60e24189839d08620402026c163078603143788275009903161398148814b05cc047812480cf052410481a902d61f52026c163078605240a8403b8042071c000804d09c6139401d812502c213441e986f1034605dc256403b8002008402684e5054e05d40b6803b01d61dea026c021038e0004079803b027204940b086f1015614d4374403b800214a401082a702ea063c0bf816d02de031403385870042071c030803f00021cec3aa8193014a02cc026803b0de21b8405581ff0dd20e2418d403b80c209cc01d80cf035e06a4086404d82c613842c681690372091c3788377009a25aa079c1c701e604940b081518de202ac1e386e8824b018410282fd04e61bc2079c52901f20a9c0ba818f02da1dec2c38067143203ac24a8125018b1d8c055813901e60312092c5e501f21cec3aa8803032a02cc1d9846903ea214450e40eb81d61d8c36d841501e103ae39d875503260ebc2708493140d0146028872e817b047c0e281d880a301440b38000816b0a9c0ba81d5122902160b0826902e60bf40018085023a08f444180bd04f602d40754105831e08b207bc1c702490146396872f000203dc12f84e30f062344000802101ee014408282590e2e1a7438e825f09c60ba420f843300d702bc1e589b307aa01ac07c896113660e1c15d80370649041601088db0dad03de082805101ee000429b872500be0eaa07bc05101ee041651e87d6818b1ba43ad816104d2031411b8105005503de01087250f0603ce218822280a3014439640e182f608fa028c0510042096438b802102b6014418881910876114c12f84e311b6000407c86d70e5e1e0c05783d506f9027e0bb81d880a30144000809f018726843eb409f8002017c3928537154d01d603a80f280a304e40104027823e263200fc0f90aaa007a010c0f90042215c000402180660144061805102a200cc0108001161e054402881fb0412009c08580330042066c2b1832901ee165c60e819f03da0fa4156817706ba0aba010c19b0ac60e6410383530546008404f803f01c21aca028c18102a200cc013805104b61bc436d826f05810146124818102a200cc013800104b6014409a81910b4614a40e1855283030544013800102fa002c028417d8b460202085c59f010104160e3817c80a301443f940f184f20baa028c0510ec503860fd8209012e0382049c5b101a900ce00080f910ae0352013c0010e3600cc013872f033605440fd856304b604bc36b872d04120b0421b81050e2e0ab4587851503b203c40f64027804e0004019809302161cb2049c5370322168c17185d0804f009c0c0809a80670004019812f0e5900ce38d802704b61b5c0d4814301360b0440f871701261cbc0cd81fb0ac60d4c15180331261024e34e809283031e0c2ad41718b4e168c3f941518136050e49a8000817b047405e814304ba0a1a013c0270e36096c36b4135805e1bca061c25b005d009e01380c303f104461fe81b0804f009c0aa81110e5e1cb40cd813f0b3e06a421b84270c3a10241ae82ad0a2a06fc0ec412388121dea088c02707321cba06ac0830f21030e1ef8000817b0474100405f89e6000202ecb9d0001009e000852916fa2302000c0c30e52009c3f4800100be10ac45c87e700ba1d7c02a80bc80bb030c02f800100ba2d0c376405d80be009c3f4824300b9030e02f837b0f1a000401387e9079a2c1205ec0c30dd902562298444811f05cc133805502a213440d0808f10c5017e04a805f0e5209bc16080010fa2009c1d487e880bf017c3af409d838e02f202fc05f012b22e43f3405f8e52000401387e900be1e3405583a90fa1017e00080270fd21b0412d80250dda19643e8405d8002009c3f488db05121f444c587768003025404e80010fa2017c3c6400180ba000401383950fd10006000872902221e3402f80d48223056c0b9826701eb0bf403081c703c207442ca811f098a152a06ac7d101f21e3418c80d5109e1f9a06ac0010e5209b412d80270fd2017407c86c1035214c410c85d909a6138c1e3832707ba0d843fc82f30aa204440b84095812a) (ReplayFast.packedGroup 6 0xcbc1df406d83f6008c06a8161041201a6146843b012a1dea028c007028a16e412880690d921e9c036400980020dec0038b0f0b7214b41f388cf04fa07dc04384b909660b1c18b849900a2002203ac8810001006e0038023080a0352009c013003501a60038023135e0352033c5eb018d01760e7819680a308e40538199055608d2013c033000100860968026803709d438b401384d6002a003c0210026006c003800100a210ac144886f02c90086010805c80c705a40e283b880bb000402e80630026006c00387f311b61bcc0b880f902721cbc09b82750372175427283c314da1d940b98327092a176c26581930a92260c132405d80a2018c02e87d6809b09d402640638026062c00d4051802604e400d4013802600860038bc70001004e000802100261cbc019c52d00cd004e01980210026006c003800100a206e447d82ed00c5014600382ed0fe500ce010800100360144019872e80cf000402f88c080a30004009801b00a206e40bd877b1342232c03140518042000400d87f3006714dc07040218026006c003819b004200cc028859f03721b5c03385d316861c5c0b98265042a084a033c01b0026167c0dc86d7000e09ac5a1871680a3051401980210de22d0c0034021803600ec01980070002008439688db11f61c92010c0130336014402e87d50b4e008400980cd02f20e9c25140618462233c033873a8043006c3ea819b00420ca40c7809f017a07840a6802915ce0bf4090832301ba165c0dd81c906a9017600088fb000d00ee13982770e5900ce202801a804301540ae80c48037028406a801b000e24cc000401b8066006c01080070002017401d812f04b601840a586da80c3051426b88fb0135017601980070036000401d820717220592028c279009900ce019827e80770e6400d4033800e03541ed800109e2024c2e1401b8066096c000812f005e1fcc07c800700661bcc0108279000200ec0b8837307e210e409e80510eca0f3419383a10036176c186841303260b2c1d64051800e04f4000837309ca03e43d586cd09d60f341938a870ffe0bcc0fa821d08a900ee0008007013613cc1ec88f2805f0004279805c80431c6c12d8001025e1c6c003800112661cb438d800700420e6436b80010366026c0eb8717040e2e443bd40218042096c38d4021800e1cbc3c18141004210e436b40218136001c3978783151d001e010803b0336062c00384d105ee027c009cb0f0001001e00380130076066c0108051004200ec030802f0336004c003806901560004153808d07c50186010803b0026001c0178061000101a61098261046d0186046818b161e2204026c41514ad00be003803b03360084017805502c20134104856303f6109c1ae80c5070901360108007007600bc009816103360134028c2fd00c2071c0f0404d8042000401d8007009a13dc0c7804d005e062c0b08055018a0f0c46289a10eb5013601781610316042c02a89a10faa08240fd843b038e0494062818e800f00ec00384f701f2051c0108161000200ec0108013009a08dc0cd8213038e0994101802900f6001c27b85c10a9202d42e583c3084e01a405e8335065a2192003c0210076066c0268213038e099405a828d080a062c009800713121cb41a08a56800f066c10981c704ca058411b8203005201ec003820903f6109a003c079000d0136028807d0b820132028c0210076066c05a8013005e058417e80510412158c0fd80750b02109a028c021002602d401d802f02c20bf403e80010336062c0288297020901f601d808f005e066c05a807d03c102d645c872d004205cc153803b00f200bc4d9871680a300ec01784f70042058c00981fd00ea0f0c46240138076066c0108001002609cc13a8267005e014414682f505f602d42b181fb0b4e03940678b0f123a02f41e1824706ba109a067c76301e6078205ac021007600040098273005e09d41b688ed0fa902963bd8763003e1f52009c03b0042004c1358269005e01361b6872c800f001c3ea40138076066c02681e10076004c017807d8e2e03cc0004013807601340cd81e1000200ec010804d0336076414682f9007e071c04780f909ee058403c8051161e02f40bb80690052141c194807d041a06ac0098377104a109a03ec61d048e0d8c1bb807d01b6109a034c35f00d1023e010803b00f21cb2028c03b0316008201dc02100a200ec0b98267011e03d201dc0010042014401d80df01c603a405a86f3011a029205ac0b502c20bf403081c7019d02d60ad82fd045601840e380b507860032074c0e301be00040108051007602943b285b3044a0bf40b081db0de5038e000802100a200ec0c782a70eca26cc09a80810369037e01d8001004201440528273011a1bca05ac91d014b02943f980ab0fae268413a822505fa058423740a58fe602ac3eb8173031e02d4237403b8076028609780008103058c10480c480d70944457404d85ea0082024c12d07da0e4c55580e9082100ee050802100760134028800101020514364806b014a1dec4d982bb01f225841c380eb006e00d4234846d0c961a042308339083e038c5b6804901f501ae0288001004200ec040814501f202843d3817b0ef6179409c853704a2258403584970c1e07cc08840a1809a0144000802100760204378827302c20bf411280a1019f000c052c11d03c1))) (q (q (ReplayFast.packedGroup 6 0x7c3c887f30ec61b2401288b9003e1e443f987630f4e1b24021877b034e14c4023401f800622e43ea87f30752007c00d80291172000c050805f00a207a4010898d038a07b405e804b02fe018c19481ab0696084401e810880a3017c45c801f0e5a00a40b0801b1172029c031843d00a2016a031c0a702c202fc05081c7065204940b6834a80b7006c01488b90096078402d843c80bf22e400f872d0052058400d803f03ce10f409681e1031e01dc03d88b9014e09cc442831c803f22e400187d50de22b7c45c86f100061f543b1817b003e1dea028c58b00420d74028405b838a063c1bb898c80a3000c050807d06b2014200dc8b90052000c050805b006e00bc00d807300fa029c396401b9172056402d818b00061f543b187a707f60a343bd8389078e27e415f85b90036019a02ec2bf078e0e243aa80b11586017202dc8b90fe6177c00187d50ec61e9c117805b0ef60afc413886f083610b4241405b9172000c3ea8159075205ea024c4531555010604b81ed09120714031887700c900be008803700be13e2016c011006e000c05080a701260a34030807d00d6091c1f7803f01320e5c048806e8053249439689250052000c1074029805200244928763005a1dec20287fb0f2100b620480288037065c11d81d3003500a600189250faa2d543f9401b80da118a001c01b0006236c06640039172002c001801b014200a410480490036000c01481fb041222e43b1815902c201a2014c8b900060044017802d005201cc0208329012e2b9c30e40419172000c03980410022028405380d3012a01bc0608079048a071402d851a805322e439688b9005a000c1c9806f01ae1dec19480f90ec600a40478791032603fa016c8b90006056401687628093000403f803f016a053c0248154812f0284035821080b70284053806103bd013e03f80008053000c0208011003600bc05080a7051a1014194809306aa013c1a583830416028c0e2818f0052091c0d681e08007000c018c8b90015000e01880410036000c21c4031818a010404b805b00621c6c04f86c90f4e1fcc3b185310256011a04fc05b00621c6c04f84ab0ec9027e00d871d0d3a1c5c09584388063016c050801b041202d408e816102ea02f40f0809f038e0d6c01483670061031602089250fe607740208925012e1cb402dc11d005e028405380c5038a0184164859d01ae091403c805b06ae0142062c0a109d1010645c8040816b00bc1c980c9016a026203fc03f07da10ea020c0750037006c0668041010e0a12020c01b010e028402080cd005e06e200dc0d10036052c12d807f0022031438d407f803603440c58011018a01fc597401b81aa0db406d86d70de6006c06880c5023a232c36e40db86da002436b401b8036035600580d08037034425b801b0dad034e03082c881a303e445c87630de208bc057825303261cb4194808e819b00140414097819a034404b86bb00c21cba068c0cd185a055c03ac0751839033606686f306da1fca066c1570199033e03087b4818f08bc0638102819b30b4065c0090e5902d630180b4818f0afc48a400181ce0002032c065000100160028000818b0c1c00040c385360002003c007031902ee05d80008183265400040b5833a0002037c06f000102b600380ac8023004400040ab96820002053c417000102860a98000812b1324000409381a60002047c4d90001023628c8000810f10d4000407d8642000203cc31f000101d60c3800080e72adc000407195660002036c007094101ae29d800080c30614000405f8a7e0002028c4c3000101362528000807b12ec00040378b4a0002019c5a1000100be2d48000804f04b413d401b836e0002004c1890001001e2578001828602840008007004600240178a0a8003009c00d80011592001a00dc0070142008c00588db001200dc36b885300362c2400040278066009c0178764804f02840038027004500ce00380a1004600240c5800700020284011801b028600f449f8032807b006c5a180008037001c00d80a1004500de0d28415007a0ca41aa83cf02d2078a019c7d70de6236c3f94001801200040a180330286000400480a1000e0b4c06a811b0512202c3b94001800e000401b804d05721c6a026c001006e00240c5872f0a520a2440587188047008c06a4037806e001c1268088806f00dc0be8009031601340288508809b013401b405180120a22026c17d00d500de003800105720024017804d01aa00dc0c5800905121dec0038765057e092a026c02f000e16b400084f1175a04d201bc259001500ce06887d6804f00240c5401b8272002645c8008802709dc0604009800200cc013800700460354000805f009a168c46d8009032204d451f801b161e06e400987168037009c2d180010a5a1cbc4088552802708bc003802301aa009c2d1800101f214b40fd801b051a0a5c467877b037226e415f80710d3a018400a83750266086c01b80728013009c02685a3000e008c06a800100120b443974009800e008c06a80270012004c02685a300be000407c8b0f0372102c38e869d01961012004c027000e008c06a804d11b6168c02f8001161e06e438e869d00121b5a026c00101860004003802301aa009c587804d13421c92013c02700ea1fcc1288007000214b40a285b900a201b437884b9096616141ea80af070e) (ReplayFast.packedGroup 5 0x5400e40318156001a010c003000e00b42a78017003e10140178011006606440fd8563051a02ec03581130e2e0b6c2f582bf081e0124087401f800e1cbc03880bb0eca0f0c0578030802f055c006c02d001a04e400b813514461ba200bc00903161cbc003800d02722b7c01a875b00e21c92006c007005a064405d86d7000e00b40c880bb0066095401a8716800f000c00388b90f4e03e400b8039001a015406c8021064e1fcc00f813902f610e4298877b0faa0b941e3803d16d5003601c80171172001c3b18041008600343ea83a90fe60a343bd8003064e0f1c07c82e50712259c21280b30231006e1c480f9073e1074217801a801b0584104872d0076070404080dd1696027400640438082062c3f9807507521f52020c00301f21e9c20287f3027214c421c87d5064e0f1c0bd877b0bca0b94307803d883610b400dc4810d02006c1b040399172002c45c86f10ec6005c00183d5064e02bc07c80298eaa0a9c4d481ef0781005e45c800b0006001c45c802902c21d8c01c80cb02ae1fcc2a780f90e5a00ec146877b0bd60afc01e87d50082010c00b800c808708ac02182268083000c15f85eb0f4e1b241e1810f08be0102021c05900ae0792020c389073e10bc02e403d805e058410481fb01020e1421340398e5a018418e40299172002c01440358006153c3e6402991721d8c37887a70d9200a400180f9064e02bc1ea89b3070e2b041df812903e20b1401a81950722022a014c8b90ec6031c3784021800605841348237004e00dc008802f003209940108029098900c64d48002803308240274007917200f4202803111ce000c146877b031613b407c82e5080a08c41bd800700060a343bd818b064e0b941e68145080a02fc1bd87a70d922a541d08957003202b40228039027603f201cc0030072191c15e804103fd001e0018327079a1e9c20c842908c619bc003404181660a7a01ec8b90fe600f417687f3007a0a24593403d8fe604e40bd81dc8063249400589250de209043b18031026e29b2018c9250e5a2494378817b019e0292016cac9000500ae2a4844a803f058402a826902e60214013823705120884114802b0172007a010c5910b32013409840038042000c043803313ce0332014c51500f900860018033019a06e404640038062000a00fc0ed016e03da00dc3b112cd000e014801f003600bc01b88b9000602840108073131a01f405380408043034445c8763045e03e4014801b003e004401b80a107de00fc30e81e10096147406182a70a9205dc1948379087a0dd401087910432093c2b7819309c60d52010c0290036007c45c802d0e59007e00188b90faa)) (q (ReplayFast.packedGroup 4 0x2007c00f020d000e1fc8002805707d4001402980061094000402792e60002010c0071025007e2168000803b106c0004019878e000200bc32700050056276800280030004003809a8003005c00388b9004600540004017800e001400988b90f221e9c36487f3087204ac0a24001805e001400a81fb0002006401f815f022900560038013124a1e4400a8117000a004c4928074802b10e40024013800e0332002c00310960012007c25b00190016003800d000a003a006c00d0006001c041879111b2026a006c089000f001c0068033003a28fc00b80270156004c3978011005e084c498821f00d61872009c007015600cc00b801d04aa1c9400986d715be005200ec007001a02ac00b8013000603e438b86d7064e0f540578028802f000c003800d0066007451f83c313ce138c00b80ab0e5e0044193821304ca114c015401d802a001c055871716861b5c46d801c802f001c00a842b12da005a00ec8e70e49005e14489410225004e0198012802b005400380ab13dd0056003813902f6232c089400d8006001c0198465005a003400a815702690056001800d0a9e001c0168033002e007c202801504aa01c4392869d0e3a0a340548112802b000c0108007001a153c00b801f080a00c439287170d3a1c741f0822f03e20a3408982bf056a) (ReplayFast.packedGroup 3 0x22e4009800b1172001c0098009006e0044006802f001e00040168005027e1874039806b007e10f41c280590042000c0e840019172001c00980150012003420480f90f4e006400b802b0001003600688b9001e086452a8009024622e400680130ec61fec007c8b90026032a004c8b900261cb445c801300361d8c00488b900261fcc019800d00a600640148adb004e22e4006800700261e9c364801f003a003a00dc8b900261d8c00688b900261fcc01186c9004a00c411940079172001a000c01b000100ce1d4800080632dc40004023872a0002003c007004500160aa8004805b001c0774025804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485788 : (runProg 6 (evenMask 217) (s2485788,get4 s2485788 0) p2485788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h26 h28 h36 h43 h56 h58 h64 h74 h82 h94 h100 h107 h123 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u136 := (R Z3393 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2485788 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1149 7),(R u37 Z2285 37),(R u121 Z3149 121)⟩,⟨(R u1 Z398 1),(R (R Z1469 u30 30) u157 157),Z2462,Z3754⟩,⟨(R u94 (R u74 Z695 74) 94),(R u37 (R u1 Z1677 1) 37),(R (R Z2694 u100 100) u120 120),Z3967⟩,⟨(R u65 Z853 65),Z2052,(R u57 Z2924 57),Z4065⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1210,Z2340,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u94 (R Z1549 u90 90) 94),Z2511,Z3901⟩,⟨(R u71 Z749 71),(R (R Z1760 u66 66) u100 100),(R u56 Z2755 56),(R Z3988 u20 20)⟩,⟨Z948,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z2974 121),Z4092⟩⟩,⟨⟨Z264,(R u121 Z1277 121),Z2366,Z3322⟩,⟨Z551,Z1568,(R u82 Z2583 82),Z3927⟩,⟨Z776,(R u101 Z1891 101),Z2797,Z4008⟩,⟨(R u82 Z1008 82),(R (R u43 Z2195 43) u171 171),Z3052,Z4123⟩⟩,⟨⟨(R u71 Z331 71),(R Z1391 u123 123),Z2406,Z3469⟩,⟨Z605,Z1598,(R Z2646 u123 123),Z3946⟩,⟨Z803,(R u101 Z1937 101),(R u56 Z2863 56),Z4045⟩,⟨(R Z1072 u69 69),(R u36 Z2238 36),(R u57 Z3110 57),Z4151⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1172 71),(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u74 (R u65 Z421 65) 74),(R u94 Z1528 94),Z2483,Z3823⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1703 65) 101),Z2700,Z3973⟩,⟨(R u82 Z903 82),(R u57 (R u43 Z2067 43) 57),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4070⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1222,Z2344,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u43 Z497 43),Z1554,(R u121 Z2525 121),Z3907⟩,⟨Z759,(R (R Z1813 u100 100) u107 107),(R u56 Z2764 56),(R Z3993 u20 20)⟩,⟨Z961,(R u74 Z2150 74),(R u121 Z2980 121),Z4098⟩⟩,⟨⟨(R Z270 u5 5),Z1341,Z2370,Z3372⟩,⟨(R (R Z571 u28 28) u140 140),Z1577,Z2613,Z3933⟩,⟨Z782,(R u101 Z1901 101),Z2806,Z4014⟩,⟨Z1015,(R u43 Z2226 43),(R (R (R Z3076 u28 28) u58 58) u188 188),Z4129⟩⟩,⟨⟨(R u7 Z336 7),Z1426,(R Z2430 u107 107),Z3524⟩,⟨(R Z646 u69 69),Z1606,(R u36 Z2650 36),Z3951⟩,⟨Z808,(R u37 (R u7 Z1973 7) 37),(R u56 Z2875 56),Z4050⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2242,(R u57 Z3117 57),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1184,Z2325,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z430 65),(R u94 Z1535 94),(R Z2487 u128 128),Z3866⟩,⟨(R u7 Z725 7),(R u36 Z1724 36),(R u37 Z2719 37),Z3978⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u57 (R u43 Z2080 43) 57),(R u121 Z2939 121),Z4076⟩⟩,⟨⟨Z141,(R u57 (R u26 Z1242 26) 57),Z2348,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u43 Z509 43),Z1558,(R (R Z2562 u58 58) u178 178),Z3913⟩,⟨Z768,(R u36 Z1828 36),(R u56 Z2768 56),(R Z3998 u20 20)⟩,⟨(R u82 Z997 82),(R u43 Z2177 43),(R u57 (R u43 Z3002 43) 57),Z4102⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1364 u28 28) u155 155),Z2377,Z3384⟩,⟨(R u74 Z576 74),Z1584,(R Z2619 u179 179),Z3937⟩,⟨Z794,(R u37 Z1910 37),(R u56 Z2813 56),Z4035⟩,⟨Z1030,(R u43 Z2230 43),(R (R Z3099 u123 123) u128 128),Z4134⟩⟩,⟨⟨(R u7 Z343 7),Z1430,Z2450,Z3663⟩,⟨Z654,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u56 Z2658 56),Z3957⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z1999 71) 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4055⟩,⟨Z1129,Z2265,Z3129,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1197 56),Z2333,(R u94 Z3203 94)⟩,⟨(R u74 Z473 74),(R u94 Z1542 94),(R u57 Z2497 57),Z3896⟩,⟨(R u71 Z742 71),Z1729,(R u101 Z2742 101),(R Z3983 u20 20)⟩,⟨(R Z940 u20 20),(R Z2112 u107 107),(R u121 Z2943 121),Z4086⟩⟩,⟨⟨(R Z162 u20 20),(R u57 Z1251 57),Z2356,(R Z3263 u123 123)⟩,⟨Z531,Z1563,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3921⟩,⟨Z772,(R u37 Z1875 37),Z2773,Z4003⟩,⟨Z1001,(R u43 Z2189 43),(R u57 Z3012 57),Z4119⟩⟩,⟨⟨(R u71 Z321 71),Z1384,(R u43 Z2388 43),Z3390⟩,⟨(R u74 Z588 74),Z1589,(R Z2641 u123 123),Z3941⟩,⟨Z799,(R u101 Z1932 101),Z2843,Z4040⟩,⟨(R Z1049 u5 5),(R u36 Z2234 36),(R (R Z3103 u123 123) u128 128),Z4139⟩⟩,⟨⟨(R u71 Z369 71),Z1440,(R (R Z2458 u64 64) u176 176),Z3670⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R u94 Z1643 94),Z2675,Z3961⟩,⟨(R u82 (R u65 Z845 65) 82),(R u56 Z2025 56),(R u57 Z2920 57),Z4060⟩,⟨(R u7 Z1141 7),(R (R Z2274 u100 100) u107 107),(R u121 Z3138 121),(R u7 Z1141 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u71 Z1165 71),(R u37 Z2290 37),(R u121 Z3150 121)⟩,⟨(R (R Z410 u10 10) u137 137),(R (R Z1470 u30 30) u157 157),Z2466,Z3756⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1678 1) 37),(R (R Z2696 u100 100) u120 120),Z3969⟩,⟨(R u82 Z891 82),(R (R Z2058 u100 100) u120 120),(R u57 Z2925 57),Z4066⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1213,Z2341,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u94 (R Z1551 u90 90) 94),(R u121 Z2516 121),Z3902⟩,⟨(R u71 Z751 71),(R (R Z1761 u66 66) u100 100),(R u56 Z2757 56),(R Z3989 u20 20)⟩,⟨Z950,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2975 121),Z4093⟩⟩,⟨⟨Z266,(R u121 Z1279 121),Z2367,Z3324⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1569,Z2588,Z3928⟩,⟨Z777,(R u101 Z1892 101),Z2799,Z4010⟩,⟨(R u82 Z1009 82),Z2223,(R (R (R Z3073 u58 58) u64 64) u188 188),Z4126⟩⟩,⟨⟨(R u71 Z332 71),(R Z1392 u123 123),Z2411,Z3472⟩,⟨Z609,Z1600,Z2647,Z3947⟩,⟨Z804,(R u101 Z1941 101),(R u56 Z2866 56),Z4047⟩,⟨Z1076,Z2239,(R u57 Z3111 57),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1174 71),(R u101 Z2313 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u74 (R u65 Z422 65) 74),(R u94 Z1529 94),(R Z2484 u128 128),Z3824⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1704 65) 101),(R u37 Z2703 37),Z3974⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u57 Z2070 57),(R u121 Z2931 121),Z4072⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1225,Z2345,(R Z3237 u191 191)⟩,⟨Z499,Z1555,(R u121 Z2529 121),Z3908⟩,⟨Z761,(R u36 Z1819 36),(R u56 Z2765 56),(R Z3994 u20 20)⟩,⟨Z964,(R u74 Z2158 74),(R Z2998 u90 90),Z4099⟩⟩,⟨⟨Z288,Z1358,Z2371,Z3373⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1579,(R Z2615 u179 179),Z3934⟩,⟨Z788,(R u101 (R Z1904 u69 69) 101),(R u56 Z2807 56),Z4015⟩,⟨Z1021,(R u43 Z2227 43),(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),Z4130⟩⟩,⟨⟨(R u7 Z339 7),Z1427,(R Z2434 u107 107),Z3610⟩,⟨(R Z647 u69 69),Z1614,(R u56 Z2652 56),Z3953⟩,⟨Z810,(R u37 (R u7 Z1974 7) 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4051⟩,⟨(R u94 Z1104 94),(R u36 Z2243 36),(R u57 Z3118 57),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u56 Z1186 56),Z2329,(R u94 Z3193 94)⟩,⟨(R u65 Z431 65),(R u94 Z1536 94),Z2488,Z3868⟩,⟨(R u71 Z736 71),(R u36 Z1726 36),(R Z2722 u181 181),Z3979⟩,⟨Z917,(R u121 Z2096 121),(R u121 Z2940 121),Z4077⟩⟩,⟨⟨(R u36 Z154 36),(R u57 (R u26 Z1244 26) 57),Z2349,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u43 Z512 43),Z1559,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3914⟩,⟨Z769,(R u36 Z1830 36),(R u56 Z2769 56),Z4000⟩,⟨(R u82 Z998 82),(R u43 Z2179 43),(R u57 Z3003 57),Z4114⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1365 u28 28) u155 155),Z2382,Z3385⟩,⟨Z579,Z1585,Z2627,Z3938⟩,⟨Z796,(R u37 Z1913 37),(R u56 Z2815 56),Z4036⟩,⟨Z1032,(R u43 (R u36 Z2231 36) 43),(R (R Z3100 u123 123) u128 128),Z4135⟩⟩,⟨⟨(R Z360 u136 136),Z1437,Z2453,Z3665⟩,⟨Z656,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u56 (R u36 Z2659 36) 56),Z3958⟩,⟨(R u1 Z830 1),(R u101 (R u71 Z2000 71) 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4056⟩,⟨(R u7 Z1135 7),Z2268,(R u121 Z3132 121),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z1198 56),Z2335,(R u94 Z3204 94)⟩,⟨(R u74 Z479 74),(R u94 Z1546 94),(R u57 Z2499 57),Z3898⟩,⟨(R u71 Z745 71),Z1732,Z2748,(R Z3984 u20 20)⟩,⟨Z944,Z2117,(R u121 Z2944 121),Z4089⟩⟩,⟨⟨Z184,(R u57 Z1253 57),Z2358,Z3319⟩,⟨(R Z541 u107 107),Z1564,Z2578,Z3922⟩,⟨Z773,(R u37 Z1876 37),Z2784,Z4004⟩,⟨Z1002,(R (R u43 Z2191 43) u171 171),(R u57 (R u43 Z3013 43) 57),Z4120⟩⟩,⟨⟨(R u71 Z327 71),Z1388,(R u43 Z2389 43),Z3443⟩,⟨Z592,Z1590,(R Z2642 u123 123),Z3943⟩,⟨Z800,(R u101 Z1933 101),Z2850,Z4041⟩,⟨Z1051,Z2235,(R Z3104 u128 128),Z4147⟩⟩,⟨⟨(R u71 Z370 71),(R Z1441 u90 90),(R (R Z2459 u64 64) u176 176),Z3743⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),(R u94 Z1644 94),Z2677,Z3963⟩,⟨(R u82 (R u65 Z847 65) 82),(R u56 (R u36 Z2028 36) 56),(R u57 Z2921 57),Z4062⟩,⟨(R u7 Z1143 7),Z2276,(R u121 Z3142 121),(R u7 Z1143 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1167 71),(R u37 Z2291 37),Z3158⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R Z1472 u30 30) u157 157),Z2468,Z3757⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1692 65) 101),(R (R Z2698 u100 100) u120 120),Z3970⟩,⟨(R u82 Z894 82),(R (R Z2060 u100 100) u120 120),(R u57 Z2926 57),Z4068⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1219,Z2342,(R (R Z3234 u64 64) u191 191)⟩,⟨Z493,(R u94 (R Z1552 u90 90) 94),(R u121 Z2519 121),Z3905⟩,⟨Z754,Z1765,Z2758,(R Z3990 u20 20)⟩,⟨Z952,(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z2977 121),Z4094⟩⟩,⟨⟨Z267,(R u121 Z1280 121),Z2368,Z3328⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1571,Z2594,Z3929⟩,⟨Z778,(R u101 Z1898 101),(R Z2802 u120 120),Z4011⟩,⟨(R u82 Z1011 82),(R u43 Z2224 43),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z4127⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1393 u123 123),Z2418,Z3501⟩,⟨(R Z621 u5 5),Z1603,(R u56 Z2648 56),Z3949⟩,⟨Z806,(R u37 (R u7 Z1962 7) 37),(R u56 Z2869 56),Z4048⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R u36 Z2240 36),(R u57 Z3112 57),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1175 71),(R u101 Z2317 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z424 65),(R u94 Z1530 94),(R Z2485 u128 128),Z3825⟩,⟨(R u7 Z722 7),Z1712,(R u37 Z2710 37),Z3975⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u57 Z2074 57),(R u121 Z2932 121),Z4073⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1231 u120 120),Z2346,Z3253⟩,⟨(R u43 Z500 43),Z1556,Z2537,Z3909⟩,⟨Z762,(R u36 Z1820 36),(R u56 Z2766 56),(R Z3996 u20 20)⟩,⟨Z966,Z2164,(R u57 Z3000 57),Z4100⟩⟩,⟨⟨Z289,(R (R Z1362 u28 28) u155 155),Z2372,Z3380⟩,⟨(R u74 Z573 74),Z1580,(R Z2616 u179 179),Z3935⟩,⟨Z790,Z1905,(R u56 Z2808 56),Z4016⟩,⟨Z1025,(R u43 (R u36 Z2228 36) 43),Z3094,Z4131⟩⟩,⟨⟨(R u7 Z340 7),Z1428,Z2435,Z3613⟩,⟨(R Z650 u69 69),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u56 (R u36 Z2653 36) 56),Z3954⟩,⟨Z811,(R u101 (R u71 Z1988 71) 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4052⟩,⟨(R u94 Z1110 94),Z2261,(R u57 Z3123 57),Z4159⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u56 Z1191 56),Z2330,(R u94 Z3194 94)⟩,⟨(R u74 Z467 74),(R u94 Z1540 94),(R u57 Z2490 57),Z3870⟩,⟨(R u71 Z739 71),(R u36 Z1727 36),(R u101 Z2729 101),(R Z3980 u20 20)⟩,⟨Z932,(R u121 Z2100 121),(R u121 Z2941 121),Z4078⟩⟩,⟨⟨(R u36 Z156 36),(R u57 (R u26 Z1245 26) 57),Z2351,(R (R Z3260 u123 123) u128 128)⟩,⟨Z522,Z1560,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3919⟩,⟨Z770,(R (R u36 Z1839 36) u164 164),Z2770,Z4001⟩,⟨(R u82 Z999 82),(R u43 Z2183 43),(R u57 Z3010 57),Z4115⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1366 u28 28) u155 155),(R u43 Z2383 43),Z3386⟩,⟨(R u74 Z584 74),Z1586,Z2630,Z3939⟩,⟨Z797,(R u37 Z1914 37),Z2817,Z4037⟩,⟨Z1041,(R u43 (R u36 Z2232 36) 43),(R (R Z3101 u123 123) u128 128),Z4137⟩⟩,⟨⟨(R u71 Z366 71),Z1438,(R (R Z2456 u64 64) u176 176),Z3666⟩,⟨Z667,(R u94 Z1633 94),(R u36 Z2661 36),Z3959⟩,⟨(R u82 (R u65 Z840 65) 82),Z2011,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4058⟩,⟨(R u7 Z1137 7),(R (R Z2270 u100 100) u107 107),(R u121 Z3136 121),Z4166⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),(R u56 Z1202 56),Z2336,(R Z3205 u128 128)⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u94 (R Z1547 u90 90) 94),(R u57 Z2503 57),(R Z3899 u20 20)⟩,⟨(R u71 Z746 71),Z1737,Z2753,(R Z3985 u20 20)⟩,⟨Z945,(R (R Z2138 u58 58) u170 170),(R (R u121 Z2945 121) u123 123),Z4090⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R u121 Z1274 121),Z2359,Z3320⟩,⟨(R Z545 u107 107),Z1565,Z2579,Z3925⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),Z2788,Z4006⟩,⟨Z1003,(R (R u43 Z2193 43) u171 171),(R u57 Z3014 57),Z4121⟩⟩,⟨⟨(R u71 Z328 71),(R Z1389 u123 123),Z2392,Z3446⟩,⟨Z597,Z1592,(R Z2644 u123 123),Z3944⟩,⟨Z801,(R u101 Z1934 101),(R Z2855 u120 120),Z4043⟩,⟨Z1058,Z2236,Z3105,Z4148⟩⟩,⟨⟨Z386,(R Z1446 u90 90),(R (R Z2460 u64 64) u176 176),Z3746⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R Z1657 u128 128),Z2682,Z3964⟩,⟨(R u65 Z849 65),(R u36 Z2029 36),(R u57 Z2922 57),Z4063⟩,⟨(R u7 Z1146 7),(R u37 Z2278 37),(R u121 Z3143 121),(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u71 Z1171 71),(R Z2299 u173 173),Z3166⟩,⟨(R u74 (R u65 Z418 65) 74),Z1499,(R Z2482 u128 128),Z3769⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2699 u100 100) u120 120),Z3971⟩,⟨(R u82 Z897 82),Z2064,(R u57 Z2928 57),Z4069⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1220,Z2343,(R (R Z3235 u64 64) u191 191)⟩,⟨Z496,Z1553,(R u121 Z2523 121),Z3906⟩,⟨Z758,(R u43 (R u36 Z1773 36) 43),Z2762,(R Z3992 u20 20)⟩,⟨Z958,(R u74 Z2147 74),(R u121 Z2978 121),Z4097⟩⟩,⟨⟨(R Z269 u5 5),(R Z1282 u90 90),Z2369,Z3353⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1572,Z2607,Z3930⟩,⟨Z780,(R u101 Z1899 101),(R Z2803 u120 120),Z4012⟩,⟨(R u82 Z1012 82),(R u43 (R u36 Z2225 36) 43),(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188),Z4128⟩⟩,⟨⟨Z334,Z1425,Z2424,Z3519⟩,⟨Z635,Z1605,Z2649,Z3950⟩,⟨Z807,(R u37 (R u7 Z1971 7) 37),(R u56 Z2872 56),Z4049⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R u36 Z2241 36),(R u57 Z3116 57),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,(R u101 Z2320 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u65 Z427 65),(R u94 Z1534 94),(R Z2486 u128 128),Z3854⟩,⟨(R u7 Z723 7),(R u36 Z1723 36),(R u37 Z2716 37),Z3977⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u57 (R u43 Z2076 43) 57),(R u121 Z2934 121),Z4074⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 (R u26 Z1239 26) 57),Z2347,Z3257⟩,⟨(R u43 Z503 43),Z1557,Z2541,Z3910⟩,⟨Z764,(R u36 Z1822 36),(R u56 Z2767 56),(R Z3997 u20 20)⟩,⟨Z969,(R u43 Z2174 43),(R u57 Z3001 57),Z4101⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1363 u28 28) u155 155),Z2374,Z3382⟩,⟨(R u74 Z574 74),Z1583,(R Z2618 u179 179),Z3936⟩,⟨Z791,(R u37 Z1906 37),(R u56 Z2811 56),Z4034⟩,⟨Z1028,(R u43 Z2229 43),Z3098,Z4133⟩⟩,⟨⟨(R u7 Z342 7),Z1429,Z2439,Z3635⟩,⟨Z652,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u36 Z2655 36),Z3955⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1997 71) 101),(R (R u56 Z2882 56) u184 184),Z4054⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2262,(R u57 Z3124 57),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1196,Z2332,(R u94 Z3202 94)⟩,⟨(R u74 Z470 74),(R u94 Z1541 94),(R u57 Z2493 57),Z3895⟩,⟨(R u71 Z740 71),(R u36 Z1728 36),(R u101 Z2740 101),(R Z3982 u20 20)⟩,⟨Z935,(R u121 Z2109 121),(R u121 Z2942 121),Z4085⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1248 57),Z2353,(R (R Z3262 u123 123) u128 128)⟩,⟨Z525,Z1562,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3920⟩,⟨Z771,(R (R u36 Z1843 36) u164 164),Z2771,Z4002⟩,⟨(R u82 Z1000 82),(R u43 Z2188 43),(R u57 (R u43 Z3011 43) 57),Z4118⟩⟩,⟨⟨(R u71 Z320 71),Z1372,Z2385,Z3388⟩,⟨(R u74 Z587 74),Z1588,Z2633,(R Z3940 u20 20)⟩,⟨Z798,(R Z1931 u166 166),Z2832,Z4039⟩,⟨(R Z1046 u5 5),(R u43 Z2233 43),(R Z3102 u123 123),Z4138⟩⟩,⟨⟨(R u71 Z367 71),Z1439,(R Z2457 u176 176),Z3668⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R u94 Z1635 94),(R u56 (R u36 Z2664 36) 56),(R Z3960 u20 20)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u36 Z2022 36),(R u57 Z2919 57),Z4059⟩,⟨(R u7 Z1139 7),(R (R Z2271 u100 100) u107 107),(R u121 Z3137 121),Z4167⟩⟩⟩,⟨⟨⟨Z88,Z1209,Z2339,Z3211⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),(R u94 (R Z1548 u90 90) 94),(R u57 Z2506 57),(R Z3900 u20 20)⟩,⟨(R u71 Z748 71),Z1755,(R u56 Z2754 56),(R Z3986 u20 20)⟩,⟨Z947,(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 Z2973 121),Z4091⟩⟩,⟨⟨Z261,(R u121 Z1276 121),Z2361,Z3321⟩,⟨Z546,Z1566,(R u82 Z2580 82),Z3926⟩,⟨Z775,(R u101 Z1890 101),Z2796,Z4007⟩,⟨Z1004,(R (R u43 Z2194 43) u171 171),(R u57 (R u43 Z3015 43) 57),Z4122⟩⟩,⟨⟨(R u71 Z330 71),(R Z1390 u123 123),(R u43 Z2394 43),Z3449⟩,⟨Z602,Z1597,(R Z2645 u123 123),Z3945⟩,⟨Z802,(R u101 Z1936 101),(R Z2856 u120 120),Z4044⟩,⟨(R Z1070 u69 69),(R u36 Z2237 36),(R u57 Z3106 57),Z4150⟩⟩,⟨⟨Z387,Z1447,(R (R Z2461 u64 64) u176 176),Z3752⟩,⟨(R u94 (R u74 Z690 74) 94),(R u37 (R u1 Z1666 1) 37),Z2688,Z3965⟩,⟨(R u65 Z851 65),(R u56 Z2031 56),(R u57 Z2923 57),Z4064⟩,⟨(R u7 Z1148 7),(R u37 Z2281 37),(R u121 Z3144 121),(R u7 Z1148 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485788 ok2485788)
