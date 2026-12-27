import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 286725) (lf 29139809902627) (lf 119311039013063) (lf 1941681)) (node (lf 2214731789) (lf 128104447402149) (lf 119311307530437) (lf 3195149)) (node (lf 30238247673875) (lf 106114751733905) (lf 123709890928845) (lf 3227973)) (node (lf 121506572230805) (lf 139100906021021) (lf 9076870068535266394278) (lf 3219847))) (node (node (lf 11074084997) (lf 125905424130211) (lf 1679437) (lf 1859795)) (node (lf 14027202705) (lf 129204361715875) (lf 6510288981) (lf 3490073)) (node (lf 10330320810210796666888) (lf 12148170899) (lf 778331) (lf 3342673)) (node (lf 1318945) (lf 483375) (lf 15638241481) (lf 105563585773596))) (node (node (lf 84122371432581) (lf 8412490009117514285188) (lf 8707854109071898083468) (lf 16846250171)) (node (lf 46731190509587) (lf 6936768500368374268044) (lf 123159866572952) (lf 3522857)) (node (lf 972861642219094152) (lf 846776247694688404) (lf 1859683) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 55530236715013) (lf 68726792478765) (lf 87046200935750735069642768))) (node (node (lf 24740957888517) (lf 127005875298467) (lf 745555) (lf 16913268928)) (node (lf 99516339626131) (lf 35737416605737) (lf 68725718605853) (lf 3506485)) (node (lf 981886983952629915) (lf 138001260044443) (lf 13134568224772871192612) (lf 3424615)) (node (lf 8265006124671624773776) (lf 1630279) (lf 15906480301) (lf 8265006124671624773776)))) (node (node (node (lf 1335429) (lf 29140078370853) (lf 8560262142083443769540) (lf 1007667)) (node (lf 3288473609) (lf 8560081976655523119240) (lf 972894631594852500) (lf 3244303)) (node (lf 3691192343) (lf 1466419) (lf 139103053717709) (lf 3408201)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 9076870067985174806694) (lf 3441021))) (node (node (lf 13221666949) (lf 99517413531813) (lf 5436448781) (lf 16577781943)) (node (lf 3422724115) (lf 1417261) (lf 6510288921) (lf 3277083)) (node (lf 10330573015638421454856) (lf 12550824099) (lf 14967062686) (lf 3473749)) (node (lf 53328528793625) (lf 11732417493144888000542) (lf 1925227) (lf 1474612))) (node (node (lf 110512261111941) (lf 30239321546787) (lf 1513254010118275088) (lf 208915598884972)) (node (lf 46731190542357) (lf 8707709976289488437388) (lf 104576584825608357357961242) (lf 3326251)) (node (lf 10404224882845128286226) (lf 3691307031) (lf 7181492323) (lf 3473761)) (node (lf 106113677910169) (lf 117111747322053) (lf 68726792233005) (lf 106113677910169))) (node (node (lf 95117487743109) (lf 1035927981531652258) (lf 14698569875) (lf 3252619)) (node (lf 99516339658901) (lf 11215841098488869093392) (lf 68725987057741) (lf 3473719)) (node (lf 51129505521685) (lf 1126003273486385306) (lf 1062977070778040484) (lf 3309933)) (node (lf 3422855203) (lf 1884359) (lf 139104127393965) (lf 3422855203)))) (node (node (node (lf 1409359877) (lf 55528894308389) (lf 8560262142083443769480) (lf 1666398938913718322)) (node (lf 5436219409) (lf 1400875) (lf 5570617367) (lf 3457297)) (node (lf 100615582834835) (lf 3557187603) (lf 8265136760400524181660) (lf 3539273)) (node (lf 270367) (lf 139100905971869) (lf 57731273269289) (lf 3359103))) (node (node (lf 22541666164741) (lf 125906229469349) (lf 7315496973) (lf 8389615707)) (node (lf 10403094675) (lf 11068532859376786292748) (lf 48933972287513) (lf 3178789)) (node (lf 119307280507029) (lf 169328347856916) (lf 12986944728738600517664) (lf 3408215)) (node (lf 53328528777241) (lf 12953559217) (lf 7449960547) (lf 1572928))) (node (node (lf 110512261243017) (lf 56628540153895) (lf 15101206729) (lf 16980484317)) (node (lf 29139004465157) (lf 16040468655) (lf 16846119067) (lf 3522861)) (node (lf 120407194837147) (lf 100617260679318) (lf 15772459235) (lf 3309923)) (node (lf 123705863938201) (lf 125907571875973) (lf 15906726061) (lf 123705863938201))) (node (node (lf 918828891648401540) (lf 57727649128487) (lf 51133264076821) (lf 3326211)) (node (lf 117110136316053) (lf 106114751783081) (lf 68725718556701) (lf 3375425)) (node (lf 10478164982626875818004) (lf 106115557187757) (lf 1062977070777794724) (lf 3309935)) (node (lf 6644097059) (lf 57729796874249) (lf 7449927727) (lf 6644097059)))) (node (node (node (lf 2483200005) (lf 55528894275589) (lf 1794253) (lf 2023603)) (node (lf 10805715081) (lf 102815948431523) (lf 1540279456575832086) (lf 3277079)) (node (lf 100066162565266) (lf 92484965266054652776169490) (lf 6510338139) (lf 3293515)) (node (lf 10805829783) (lf 532535) (lf 128108608659625) (lf 3506559))) (node (node (lf 40133852274697) (lf 125905692565637) (lf 15906480325) (lf 1007675)) (node (lf 15944596496403) (lf 103915460059301) (lf 119311307448473) (lf 3408169)) (node (lf 88520954912905) (lf 103915996881045) (lf 15101305049) (lf 3539287)) (node (lf 35736342700049) (lf 46734412161093) (lf 9224444023324234498218) (lf 1835104))) (node (node (lf 1155085) (lf 127004935774371) (lf 1728595) (lf 210014909087838)) (node (lf 83418980732527781374738436) (lf 1071953480082866342) (lf 68725987057755) (lf 3375413)) (node (lf 102815008776339) (lf 135252212498582) (lf 1876069) (lf 3457381)) (node (lf 106113677861009) (lf 125908377182341) (lf 15906676941) (lf 106113677861009))) (node (node (lf 1433745) (lf 10920940888539839889416) (lf 12544182333624451366932) (lf 3514795)) (node (lf 117110136283269) (lf 11879686313) (lf 123709890977949) (lf 3506497)) (node (lf 88521223397517) (lf 103916399665309) (lf 13208364209916567371814) (lf 3391859)) (node (lf 11476983971) (lf 99135754527527676485877768) (lf 16040911023) (lf 11476983971))))) (node (node (node (node (lf 286739) (lf 55528088969251) (lf 114912455598217) (lf 1071986469257216176)) (node (lf 3288473613) (lf 128104447402121) (lf 121510599237829) (lf 3244301)) (node (lf 1677910035) (lf 12953460905) (lf 139103322218709) (lf 3227975)) (node (lf 121506572230797) (lf 106115557138605) (lf 8781695141208057757862) (lf 3375485))) (node (node (lf 13221568645) (lf 99517413499043) (lf 5436448837) (lf 1859763)) (node (lf 7674638256168252833928) (lf 129205167055019) (lf 5973385289) (lf 3522841)) (node (lf 84628054144109948558278664) (lf 12550856883) (lf 778271) (lf 3375445)) (node (lf 35736342749213) (lf 483359) (lf 15638241449) (lf 1277980))) (node (node (lf 110510650499205) (lf 8412526037914533249156) (lf 1712209) (lf 16846119099)) (node (lf 46732801122323) (lf 8707709976289488486564) (lf 1794139) (lf 3195179)) (node (lf 972865490711134344) (lf 103366241058964) (lf 6913040483) (lf 3375457)) (node (lf 88521357631641) (lf 55531042086981) (lf 68726792429645) (lf 88521357631641))) (node (node (lf 9887797112474236461060) (lf 127005875364007) (lf 679955) (lf 3162371)) (node (lf 117108525670547) (lf 26941055115281) (lf 53332555767885) (lf 3522869)) (node (lf 981886983952621714) (lf 846779546229620890) (lf 13134568226422339960868) (lf 3457383)) (node (lf 8265006124671624741008) (lf 6912811079) (lf 139104127590605) (lf 8265006124671624741008)))) (node (node (node (lf 1335443) (lf 24741763391493) (lf 7969930299079227113608) (lf 811091)) (node (lf 5435957257) (lf 1044928033423917192) (lf 990909030104334484) (lf 3260687)) (node (lf 3691175955) (lf 3691421747) (lf 121510330736797) (lf 3424585)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 1908841) (lf 3473789))) (node (node (lf 13221798021) (lf 95119098552453) (lf 7315497029) (lf 16577773750)) (node (lf 3422740499) (lf 11068262641749675245580) (lf 5973286937) (lf 3391773)) (node (lf 10330573015638421438472) (lf 12550824083) (lf 1843297) (lf 3490133)) (node (lf 53330676293663) (lf 1581121) (lf 7449976939) (lf 1490998))) (node (node (lf 92919001391241) (lf 56627600613411) (lf 1513262256791060496) (lf 208915598884956)) (node (lf 29138736029701) (lf 909359) (lf 16846135515) (lf 3391789)) (node (lf 10404369013426501148690) (lf 1396146124410372118) (lf 6913024035) (lf 3490145)) (node (lf 123705863954585) (lf 125907840344261) (lf 13429720636300764741676) (lf 123705863954585))) (node (node (lf 95118293082253) (lf 1384489) (lf 119860996235410) (lf 3260675)) (node (lf 117108525703317) (lf 11215908654132681342992) (lf 53332555702301) (lf 3522871)) (node (lf 51129237020685) (lf 9224218816401005428890) (lf 8707908163813707907236) (lf 3211631)) (node (lf 6644080675) (lf 1646665) (lf 9298226494919463764140) (lf 6644080675)))) (node (node (node (lf 1409392645) (lf 55528088969221) (lf 8560262142083443753096) (lf 2056439)) (node (lf 82209907429036952849055752) (lf 10994736881380318601250) (lf 6375923735) (lf 3178773)) (node (lf 100615985504407) (lf 3959873587) (lf 9298167940976811278492) (lf 3195211)) (node (lf 253979) (lf 139100905906333) (lf 57731139051561) (lf 3383707))) (node (node (lf 40133852209157) (lf 125905424130181) (lf 14027432133) (lf 8389615675)) (node (lf 10403111059) (lf 11068532857727317475340) (lf 53332287234073) (lf 3211559)) (node (lf 88520954929289) (lf 1387137825643986964) (lf 12986944728738600452128) (lf 3424599)) (node (lf 35736342732817) (lf 12953559201) (lf 7449960491) (lf 116561655005256))) (node (node (lf 756688309946753156) (lf 10846928735012546469922) (lf 14027399313) (lf 16980484285)) (node (lf 46731190509573) (lf 11745452199) (lf 9224371956933029675162) (lf 3309873)) (node (lf 102814874558611) (lf 135252212596902) (lf 15369789603) (lf 3375461)) (node (lf 106113677893777) (lf 125908377247941) (lf 139104127639781) (lf 106113677893777))) (node (node (lf 918828892453732493) (lf 57727112241161) (lf 51132995510293) (lf 3350935)) (node (lf 99516339626117) (lf 11879702697) (lf 68725718491165) (lf 3408193)) (node (lf 10478164982626875817996) (lf 106115557187741) (lf 1892455) (lf 3342703)) (node (lf 11208532131) (lf 99135754527527676485877828) (lf 1648378493627318318) (lf 11208532131)))) (node (node (node (lf 4630683653) (lf 88255274378863047984037892) (lf 1925325) (lf 2056419)) (node (lf 11879456905) (lf 129204227498147) (lf 1540282755513368598) (lf 3375385)) (node (lf 1253401) (lf 12282405043) (lf 794719) (lf 3342667)) (node (lf 10671579287) (lf 532527) (lf 15638257865) (lf 3539327))) (node (node (lf 40134926016521) (lf 125906229436549) (lf 13758931085) (lf 16980599019)) (node (lf 29138736029715) (lf 130303739125925) (lf 123709622395033) (lf 3424553)) (node (lf 720660063086346376) (lf 103366241173668) (lf 15101304993) (lf 3359067)) (node (lf 53328528744465) (lf 55530505183301) (lf 1941613) (lf 1867876))) (node (node (lf 24740152582149) (lf 100617059377319) (lf 696403) (lf 2072801)) (node (lf 86321931657363) (lf 1450033) (lf 53332555816989) (lf 3391797)) (node (lf 120407194820755) (lf 1107986125593821334) (lf 13134568226422340206660) (lf 3506533)) (node (lf 123705863905425) (lf 954875284611965060) (lf 15906676909) (lf 123705863905425))) (node (node (lf 1433759) (lf 10920940892388331929608) (lf 12544200348022960848916) (lf 3547567)) (node (lf 7822122132367603810436) (lf 106114751766673) (lf 139103053766869) (lf 3522881)) (node (lf 103914654638235) (lf 139100906021045) (lf 13208337187768711561254) (lf 3252619)) (node (lf 8338730055520019054755) (lf 99135754527527676485861384) (lf 131407344877742) (lf 8338730055520019054755))))) (node (node (node (node (lf 141839281831940) (lf 29140078338083) (lf 128107668906181) (lf 1007715)) (node (lf 5435957261) (lf 792726454291169416) (lf 990910679573217476) (lf 3162383)) (node (lf 30238650343447) (lf 11879653521) (lf 123709890928797) (lf 3342663)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 9076843046387410583718) (lf 3391869))) (node (node (lf 11074117765) (lf 125905692565667) (lf 6241787981) (lf 1728691)) (node (lf 1204243) (lf 129205167022243) (lf 5973385241) (lf 3195163)) (node (lf 10330573015638421454868) (lf 12282388643) (lf 15034212570) (lf 3391829)) (node (lf 53328528793629) (lf 450607) (lf 128108474212521) (lf 1376296))) (node (node (lf 92919001325701) (lf 8412526040113757855876) (lf 53331750395977) (lf 2072701)) (node (lf 15944596496389) (lf 8707709976289488486540) (lf 6376104027) (lf 3244331)) (node (lf 972865490711117960) (lf 1499191) (lf 7181475939) (lf 3408225)) (node (lf 106113677910173) (lf 11953868503918762827780) (lf 68726792429613) (lf 106113677910173))) (node (node (lf 9887797121270329483268) (lf 819750800968704162) (lf 14698586323) (lf 3195139)) (node (lf 117110136283283) (lf 35737416605713) (lf 68725987057749) (lf 3359031)) (node (lf 1286173) (lf 1126003273486450858) (lf 130307497435301) (lf 3506535)) (node (lf 1335331) (lf 179227241021511) (lf 139104127590573) (lf 1335331)))) (node (node (node (lf 10872832132) (lf 55528357437477) (lf 8560226109437932765320) (lf 811059)) (node (lf 3288604689) (lf 1044931881915957384) (lf 990910679573102740) (lf 3293455)) (node (lf 10256632915856673923090) (lf 3959857203) (lf 139103053717661) (lf 3457353)) (node (lf 8117414155484147122316) (lf 103915996946589) (lf 57731273498697) (lf 3506557))) (node (node (lf 7231862348606289805445) (lf 125905692598437) (lf 5167947789) (lf 1024123)) (node (lf 3422773267) (lf 11068532859376786292772) (lf 53332287332425) (lf 3522845)) (node (lf 88520954929301) (lf 1482805) (lf 53332690051153) (lf 3539285)) (node (lf 18143888220177) (lf 4362477601) (lf 7315742819) (lf 105565599039546))) (node (node (lf 110511187435657) (lf 30239724216359) (lf 14027432137) (lf 1711436586065690716)) (node (lf 46730922074117) (lf 11879702699) (lf 14832853147) (lf 3440941)) (node (lf 87421711769747) (lf 100617327796375) (lf 13060772241828668530722) (lf 3514795)) (node (lf 88521223381137) (lf 125908377215173) (lf 15906726117) (lf 88521223381137))) (node (node (lf 95118293049477) (lf 22542605918217) (lf 1744981) (lf 3285391)) (node (lf 99516071190661) (lf 106114751783085) (lf 68725987057693) (lf 3211583)) (node (lf 10477894764999764770828) (lf 1126002723126591642) (lf 1044961022799544484) (lf 3244399)) (node (lf 2886000675) (lf 44535120453701) (lf 1957999) (lf 2886000675)))) (node (node (node (lf 2483134469) (lf 29140078338053) (lf 876621) (lf 2023651)) (node (lf 9731940489) (lf 96218878664867) (lf 1540282755513466950) (lf 3211543)) (node (lf 100615985488019) (lf 3691405347) (lf 1826911) (lf 3244363)) (node (lf 253975) (lf 9298010295745849426076) (lf 15638257893) (lf 3408255))) (node (node (lf 40134925950981) (lf 99517413499013) (lf 14832771277) (lf 1007723)) (node (lf 7748434236364146507923) (lf 11068532859376786243596) (lf 123709622493385) (lf 3260711)) (node (lf 119307817394327) (lf 1387137825643986964) (lf 12986944728738332016672) (lf 3473751)) (node (lf 53328528777233) (lf 106115489988768) (lf 15906726059) (lf 1638472))) (node (node (lf 900803498022609028) (lf 96218610196643) (lf 15101206673) (lf 1139548160517701820)) (node (lf 46732801187861) (lf 16040452267) (lf 1810525) (lf 3195187)) (node (lf 120407060603027) (lf 135252212596886) (lf 15772475619) (lf 3391845)) (node (lf 123705863938193) (lf 117111747289221) (lf 130307900350637) (lf 123705863938193))) (node (node (lf 148437157003280) (lf 10920688686960707141640) (lf 12544200349672429731908) (lf 3449251)) (node (lf 117108525670533) (lf 12953460911) (lf 105180088500219139439820828) (lf 3440961)) (node (lf 10478164982626875768844) (lf 139101174472891) (lf 61029942616135) (lf 3482023)) (node (lf 11476967587) (lf 99135164195684672269221896) (lf 16040943847) (lf 11476967587)))) (node (node (node (lf 4630814725) (lf 95119098552483) (lf 1925339) (lf 2056403)) (node (lf 14026940553) (lf 129205167038635) (lf 1540282755110715414) (lf 3408153)) (node (lf 18143619768341) (lf 12550840499) (lf 6510338079) (lf 3178833)) (node (lf 14966579351) (lf 532511) (lf 15638257833) (lf 1245208))) (node (node (lf 40134926082057) (lf 6641602578041397330052) (lf 15906611405) (lf 16980599003)) (node (lf 46730922074131) (lf 130303739125901) (lf 123159866671304) (lf 3457321)) (node (lf 7969714099905612644488) (lf 103366241173652) (lf 15101272225) (lf 3391835)) (node (lf 53330676293657) (lf 55531042054213) (lf 68726792478821) (lf 1884262))) (node (node (lf 24740957921293) (lf 127005338443943) (lf 6107603027) (lf 2072769)) (node (lf 99516071190675) (lf 26941189365801) (lf 68725718605909) (lf 3424565)) (node (lf 120409073868947) (lf 1531963) (lf 13134568226422340206628) (lf 3539301)) (node (lf 123708011454617) (lf 1026932878649892996) (lf 16980484301) (lf 123708011454617))) (node (node (lf 11678236816) (lf 10920940892388331913224) (lf 12544200349672429617172) (lf 3227913)) (node (lf 7822230220957683957892) (lf 12953460909) (lf 121510733455517) (lf 3547567)) (node (lf 121506840682651) (lf 103916399599773) (lf 13208364209366475784230) (lf 3449251)) (node (lf 1351717) (lf 114912455614661) (lf 1958125) (lf 1351717))))) (node (node (node (node (lf 1204357) (lf 55528894275619) (lf 119310502109321) (lf 1007699)) (node (lf 2214731785) (lf 1044931881915957412) (lf 990910679573217428) (lf 3211535)) (node (lf 2080579607) (lf 12953460881) (lf 123709890863261) (lf 3375433)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 9076870068535266164902) (lf 3416479))) (node (node (lf 11074183301) (lf 125906229436579) (lf 7315529805) (lf 1126035161941164210)) (node (lf 1543675923) (lf 1053937981860438178) (lf 6510288969) (lf 3244315)) (node (lf 10330573011789929414664) (lf 12282388627) (lf 15034212510) (lf 3424597)) (node (lf 35736342749209) (lf 450591) (lf 15638012073) (lf 1409068))) (node (node (lf 110511187370117) (lf 1368103) (lf 53331750363153) (lf 1711436586065690716)) (node (lf 29139004497941) (lf 8707709974640019669132) (lf 6241869907) (lf 3309867)) (node (lf 1269787) (lf 3691405335) (lf 6778806307) (lf 3440993)) (node (lf 123705863954589) (lf 11953940565911115702276) (lf 59930162339885) (lf 123705863954589))) (node (node (lf 9887797121271134789636) (lf 1035923583082487970) (lf 14295916691) (lf 3227907)) (node (lf 86321931657349) (lf 35737416572945) (lf 53332555767837) (lf 3408183)) (node (lf 18143888187405) (lf 1126003273486450842) (lf 1062977070778040516) (lf 3539303)) (node (lf 2617548835) (lf 1638599) (lf 130307497500845) (lf 2617548835)))) (node (node (node (lf 1089541) (lf 29139809902597) (lf 8560262138234951729288) (lf 679987)) (node (lf 5436088337) (lf 1044931881915941000) (lf 6376071239) (lf 3326223)) (node (lf 87421443301523) (lf 3557187619) (lf 139103053652125) (lf 3490121)) (node (lf 8117414157133615890572) (lf 139100905971885) (lf 57731273498665) (lf 3539325))) (node (node (lf 1122313) (lf 99517145063557) (lf 7315628109) (lf 8389615723)) (node (lf 10134659219) (lf 90673421184014633310388236) (lf 53332287332377) (lf 3178785)) (node (lf 84122774184073) (lf 169328347856932) (lf 12986944728738600517712) (lf 3359063)) (node (lf 35736342732825) (lf 175926222913568) (lf 7315742763) (lf 1523770))) (node (node (lf 110512261177481) (lf 56628003282983) (lf 15101206733) (lf 208915598770268)) (node (lf 46732801155093) (lf 11879702695) (lf 14698569883) (lf 3457325)) (node (lf 102815008792731) (lf 135801968320663) (lf 15504023779) (lf 3539297)) (node (lf 106113677893785) (lf 117111478853765) (lf 16980484331) (lf 106113677893785))) (node (node (lf 112711552966797) (lf 57727112241189) (lf 46734814781461) (lf 3293443)) (node (lf 117108257235077) (lf 11879702701) (lf 68725718556749) (lf 3350935)) (node (lf 85837127537679366701088780) (lf 106115557187765) (lf 1062975421309026468) (lf 3285391)) (node (lf 3422871587) (lf 44535120437257) (lf 7449960551) (lf 3422871587)))) (node (node (node (lf 4630618117) (lf 55528894341157) (lf 181426532859980) (lf 2023635)) (node (lf 10805715085) (lf 102816082665643) (lf 1540282755513466902) (lf 3227927)) (node (lf 86871620378770) (lf 3691405331) (lf 6510338139) (lf 3260747)) (node (lf 10805829787) (lf 532539) (lf 128108608659657) (lf 3441023))) (node (node (lf 22541666230281) (lf 125906229502117) (lf 14832738501) (lf 1007707)) (node (lf 1220629) (lf 97318390292645) (lf 123709622493337) (lf 3375401)) (node (lf 119307280507017) (lf 169328347742228) (lf 12986944727638820388896) (lf 3490135)) (node (lf 53330676293661) (lf 1613893) (lf 16040943787) (lf 1736788))) (node (node (lf 900812294115631236) (lf 100616656707747) (lf 1008921229187940496) (lf 909407)) (node (lf 46732801122309) (lf 16040452263) (lf 53332555817045) (lf 3227955)) (node (lf 120409073885339) (lf 1107986125593821334) (lf 15504007331) (lf 3424613)) (node (lf 123708011454621) (lf 125907840311429) (lf 16980484325) (lf 123708011454621))) (node (node (lf 1302673) (lf 10920940892388331929636) (lf 12544200349672429731860) (lf 3482023)) (node (lf 117110136348821) (lf 106114751766697) (lf 123709890978005) (lf 3473729)) (node (lf 88521223397525) (lf 103916399665325) (lf 13208364209916567371846) (lf 3359091)) (node (lf 12013838499) (lf 99135754527523827993837576) (lf 16040943791) (lf 12013838499)))) (node (node (node (lf 10000343173) (lf 99517145063587) (lf 15705260236) (lf 2056371)) (node (lf 11879587985) (lf 102816082649251) (lf 1777753) (lf 3424537)) (node (lf 18143619768329) (lf 12148170915) (lf 6510338079) (lf 3211601)) (node (lf 999887088878043286) (lf 483383) (lf 128108608430249) (lf 102265050841116))) (node (node (lf 9740205143287027277828) (lf 8412526040113757855906) (lf 14832738445) (lf 16980598971)) (node (lf 29139004465171) (lf 130303739076749) (lf 123159866671256) (lf 3506473)) (node (lf 972865490711134356) (lf 99517749035156) (lf 8302034753247350751392) (lf 3277149)) (node (lf 53330676293649) (lf 46734143692805) (lf 59930565189677) (lf 2064508))) (node (node (lf 42333143965709) (lf 127005875314855) (lf 5704933395) (lf 1843393)) (node (lf 117108257235091) (lf 35737416622125) (lf 51133398294557) (lf 3473717)) (node (lf 981871590655615122) (lf 102816351084699) (lf 13134550210374361710628) (lf 3359079)) (node (lf 7084274890716363292816) (lf 1026937276964839556) (lf 16980484269) (lf 7084274890716363292816))) (node (node (lf 1187857) (lf 92919941079177) (lf 121510599237843) (lf 3178765)) (node (lf 1237015) (lf 11879686289) (lf 139103053766813) (lf 3178821)) (node (lf 86322065875085) (lf 139100906021037) (lf 9076870068535266394310) (lf 3187075)) (node (lf 24741763391523) (lf 110514274869385) (lf 1941713) (lf 24741763391523))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c3c0876a928712ec228853e907320e4198443f887a10fc16249418c9624fe395833691d323a4325493d80a2051249cc32306fa24e249dc3231273190449bc29d06c924d62ed85709267148c29088108d5f1abc03a43ed8a5e0fb424a46af8d0a1dfc357489d81aa2272345c62d0c950da63b7868a86c70da430f836292631334498818500da2192498c4cb099a0d9a3f4c4530fd11af635e82768ad710dc21e856a925f0d541a9811310d124b62ba84948dbb18b436e40fd804e03f2495c30b0fd520d6180883492530c8c1b98366924f116c24c49258b42159a44ec3310dbb1b7444e864a9247153c2a885fa8b6f16dc1534921846615a248fc21d05320b0248ec29903f5246e0a9818892330c3419a451788c2145c24a491780d607340c746638efe198c00247018ef61c0248ac109024d244e028828c8cfb1dec33e473387e6125412287068ceb14c433a873292230cc4487c7f908ed2436260848c8e371c6c20b490b863a0ddc1a048c78252231c1d7490982561b6e36d8330920f0c2c1a549058a1a121a481c505096a1232480c44707f123fe1a8827f067d23f647788930c9523ee19f88f98c4a122247bc6090c1a193447ac7590ab923ce1bc833a91e315242a587c891df139423b410586160cba080c105020219a2476c24706ad235e1de88d69073183c23b46b7848a1ada35ec8390d7923ae32688e9912611da473c3e30af523461da884b85f60bb403e483f8c8e1d6642587588d4712cc46846a1907e1a8234fc77d0d3d19ee33d86a28d0f1a1c03a48e58db604aa471c0f10679238607b833c858f01bc16346778cee1af246fc44900ea1c743bf86848fa71f4c13e46bb8efa1aea46ec2310675236e2ca856891b303fc1aa47d38fa61aea38ac715082d235e2a1855a82c702cc0b144ad81aa139c25683bd08f923460d888d091ab08b42b448d38962234601e812a919f033c23c48cd82660a1239fc25706a51c5e1e9856e8417082c13e466d8e7e105c3368716919701bc16441638336058a464c74d0d41231e3e9869e8fe70c343f541cb83961fca462c55d0c0a1922460c62706da119446048c386ca0d8c32188c18336057a45fc2510b2209e23edc1bd0fb61922410c4fb117d1cbe0678336848b1e4c397423f847e0024122469386de208206cc00501b2198c3bf8692917f119424548bd8a9e0f342cb856c917708cc1ec856c917317d42aa857e916f044c03e48b58e562282459c46509091e463c887930db122c6372878285e70bcc03e48af8b9a22b62a88566915703bc24448a9808e0f3c20748a787921212168c30705ea01f204fc09f05a201f2452c30d065d228e1f4859f07cd22863168648913f0c3419a872b0c9122763be87889137116c24b489987ee022c1f94897819e12c4198860f08f122563d482110f75224e3c487278efa1c9a448c5ef0cb1223e304864a8d9b1b34446c07d1117053c1b346cd852e0d92157c6cd055d22261e68566910f117426e847a910b054c40b48838e26105a440c31b067921fe0a7819e90fb0a641b5487b8646053c4274879900a0cf243bc25b06a121d625c80eb027916be15582b50b5e0a4a439c3cd091921c6310848690df201c3c1486d8a86157a435c28d03e60a3a434c25b00f9219e3fc847890cb0cac194800c90c7088414548618a9e159a355c7870d55217e1d78825066d21762eb856890b70be41474859871e0cea42bc62d0b8a192242ac4670911214e319864a90a318542b4484f86aa21363098366906f0ad441b864890971dd43c54849879a15b2423c257064a0d5a3e7c7cf0abd211612d884386a218641ac484184ae0c941a8483f8e9a1e3241ec2f104b60a3241dc2210ad920e633b86de8d5b19ec35648378f161b3e3ba86ce906b0bc403e47558f0e1d52419c21f067520c618f833a905f119424343df8822103c21983de8ceb19d43a3482d89da05d240cc6210aa62064244482b88b611e2352c7810d491b2e3c386ca9053039440b48278642037419e482583aa1bca411c4b901be0502361c7810d851f763ee86aa90430c7419d481f88a2104240ec4bb0f71206e25c87b69033037c006481788ce02d23abc77d0ead1ad63b786b4902b0c8419e48138a36125a408c075082e1a1c3c08712901f0edc24444818c4212042b6480d8a0a121a3edc7db075d1d2e3a6874a901714c43c2c7850f0e1d12404c32101ca0cf23b0c77d0ec11bae33d86ea900f1e4c3c8480586420c7c00648038a3614c2400c25f06a51ffe3cb87fd8efa1cca371c67b0dc51b6e36d87870d391fee2dd86488eef184432587770f261e0a3fcc6790dc11fde06f8467090d1fd6278864a8fe7076c03e47f18eee18423f7c0f706811a3e03582c88ce701d4339868e8fdb13b429847eb84120cba3f4c06b01451f9e10b832e84d307e413447e58bb608dc2b447e384220cba395c7c70f1119e633c872a8fc30c3419847df88b611da3eec7870de51f6e37987d98f0e1e123ebc7530ebf1e4c3af46e58f261b923eac007001609023e9c77d0de919a600280750cca1e043434667800a19a433347d18aba1f3e36f87cd8eea1d623e5c30b06611bee33d86fa8e4b1e1c39247c9800a105c333877b0e291f1e33a86dc8f8b18cc32441d58f0e1b6a0e3c1d5038e01f23e1c59d04be0a3226dc4db0a2e14c23e0c3cd0909) (ReplayFast.packedGroup 6 0x1252511c62f0b821922510c1bd075d287e27284af107109362f788108493093412486688dd3042425583e3143e1264307860b06961ba42bd4a1f8e721cd437586d5069618342bd4a1d81ee2032093c127017b02f40668664943713744084a1981d6123250bc7d90d71282631885171412192a50ac6170911284e26c8a118c62192a507c64b0c9210bc26c8714941b06841da4a0b837e0eba504c7d90e611ca636a8728940f1e243938992940b031c0d788e591ca0cda501c337065e28060658774921f1a1c33786650eea02ec1984839819e243c3c787890dc61c9c41c490f819e223c32589310c0e243a4ffc5bd0e291d761de875c93fb091c2be49fb8f1222824fcc687041e0804188866493370c6c4cd4949866e252419848fd88b6139447e48ef88b6033c477480b9016192a4fbc6e3065d1e163c2864a93eb007c013828a93e706c43f649f18b7a228223bc4770e8927be3c2864e90df21bc45049ed814e04324f5c6470f0a14ba4f4c6970219279e07b848693cb13b434549e3864a18a44f0c26106b5270e4e1849a93bf150c3c5485984522162031c6850cfe018a4edc63513b518de31b896a93bb02ac08649db8c6e20424ecc5550c4d275e0778489004605024eac4fb090d274e1e788aa93a3182c2b046a3818e1a8a4b1c21112c509b62c6854304d91a4618587e288ef1c9423b426d8e621cd43aa86910daa157c1fb826d0af51d862bb87650ec21c343cb84950c0e25aa4e7c4e708b611dc24a89cd8e4a1cc23aec0cf0eb9272e3f886d89393154c1138848938f0e1c46e49c5836204924e1c70d0ec927063488748937f089411c800c937b153c2c247d38fa60eba42ec5a310b926ee25c84888ff31fe419849b9889a1102182c2d3060926de1948944936b0cac0a98366860b07e415342f3860a0bca4d9c229063a0ddc19d489783aa1c9444b486786460d523aec2110eba1834305886706651a060b881750326019434086868ebb08443ae49b188a2104a4d7c50501d6121a374c6d50dd11ac635884370f0d26b601880c5025526ae1a9835504c622da4d4c46108c61f224d3c325064e003218bc107020619a218ac315062e19924d2c3cd0ada268e3108488934312bc33a88a88f3f0e143cf499f8d3e1d1a3c5c9610b8a1f343c5864887c30914403849507c219624cec72b10a525862e2896093370e1419e42d785ae09924ccc0c9035e234a4cbc45d09ba2634325411d894a139432387830f121e3412287270e960472415c4a51055265618d833e932712943ef411d89ca116c28d88ef092e047429849918e161e224c7c4af11dd10ee21d818e931b1e24393847493170b843ed498988be11e24c3c60b0af5261638a85470ccd260e1cd839d102126062cd897f8c52155c13085808ed30b9c40842eb8da60baa2e5c5cb082e1da2336c2e703720eba27ac66d09e9080e2a3820292fb091424c420b8062082a4bdc1b90cdd25a64b4812884f7154c2b741e784fa079c13d497980de11024b4c96904f506b601b81ad025525de1d383a50d0d25d63ba87148407080c2ae4973861e0c4410789718cce25924b7c235068525b631c87f092d7146c32c492587962492158c29105611d762af875d0eb61b8c33c83330c1e233a4b4c24701fe0d6a1f0c3e10bda15fa4b3c20910bd25961cd839d0cdd258e2a1858f0ab92586106855c92bf02bc08b495d8e9614c24adc31b0675256606b87c88fff19643ff849492af0ef42af495589ae138c38d49538cde1c0c1f249518a8615ea28fc025031d146628c851f1021253e171805d05692536012800c929703cc070800c9263033c198489f863e088c19d48838642038419e484d8ada15a421c83da8f27083413e47878c3a121a347c37d0d1d0d461918299043a095c0fd861506a50bb61b88787076a0bb4425811306a11e1e17b83b486a30c8c1a883550c2618a41b2829904cd1e0614c87e9083d1dfe32184d28efb1544313477b809a114c051477982ae190c4944775861e0c44333476f8ec610fc162843b09151d8e21e843909151cf6321815d06cd0bee1b882ed05f61cf23a8c5450fe11d3630c884c8e830cac233810f02b202d239ec07d0e77053c1b146b18c3a12222c3c6250915160e2c186150b0d05760ae800c8437198c33386b10e2a170c10d4737858a1c662e8841e8e1f0df449846cd86fa1b32377c633113d19c637786708d931bbc36444178e82105a03ac74100e900163a080048cd71dbc33543198ef60c6234bc77b0d2d1c0e3bd87028d131e0434446fd8f02220a332c7810cc91a063c086808d0b1dfc34246c18dfa1b02368c6fd0da11c2e3be870a8c231e1c308468d8f0e1a32386c74d0e6d1b5e3a6870e81271dd404946d58eea1d8a348c7750e1913263c984c88c231de4308454d8ea21532264c73b09911a3639e84c8882f1c6420b43198dae0c62344c6d50631024e348809280eb1a3403a46858d0a01d2337c68900e9001633780048cd719ac00246718ce200121f6c4a707d91b3619186cc915312944a5484f8646213a43bc4b9115116de191887684d30b4c13442d585aa16da4a5c45b0212125a1b4c36900e92276278889c92930c44187820f0ccd1996332800485370a6c16149478b2a15fa3f8c7930fe10bbe17f82ef00f9251614c83648fd319041b2476b809a1fa2389c4170be6)) (q (ReplayFast.packedGroup 6 0x1612431c25710c52c4e0208b128f67128425387b2962b01040a24b13839a0512588c8ed04e92c3e26a84ed090e2c3607587a296170e04584c3970f5d2c1e4c6868a960b073436645898b12228c2c04a7f81c629fa581c4ff0a1e107a580c25f14c2269a57fcaf90ad9025e0c4818d0332025c0f14afd87020d9a57dc4e90c8d2be61e9841e95ef1d4c20f43d58a160f5257ac8c5065d2bce1e7848c95e303fc577c24710852bb60f9826495d71e243fd4ae98a9e176c44447d18fa20cba21fc06f058210fc013818e87ab03d41ea848c95cf1214014848695cb13ec284841e81430274050828c8dbb1b741974a898aaa1904544463d8c7618f420f49fb8b7627ea571c3d100192b863db87a30a1a1efa212c531084a14d256fc7bf0f4e18fc56ec5df0ca9271e18d89c695b70e4456947058ce21c1256cc3e309292b5e0cd884295ab073c1da4aad955a0cda569c0e911012b46113823b159f119c0064acd863a2382565c1f904c92b264998658958f03fc24d4ac584120cda561c31d14ad2b061bd833c957f08dc4854aa384562a8a4cdc0f71335283628d8a0d0a6118063008286951f0b8410482ac923b07cc1a948c58dbe1f1c3e68789118911ce239864a90fb0ca43c0c629151d1cee3c08299001221f41be8a8b058a1cec1774781801221f41be806f0f01234612c891c8edf0a641be8363029e26dc004887d0f02187446882ef0edd23461be89b7001221f43c0832905320d8c0a7806f0c2605dc468835303e60bbc16048d18f560e6446887b0957b141429f4abb8c3a0d9238bc2250bce1c5a55ac5d515692ae60bf848a8e6f0b142f08736956f088c1ac4ab58bce107a559c0c7035e217a480c03b1201223e0ea87d9111e0cc2558c31d06792abe1d78337065e0b9c4b28aad81a21dd243ec37d02ae190c432887c921b122c4868aab8b4228ca554c775141d2a9e10a877494931f1c5244aa58b8a083441b4aa380da0b22165c2cb0cb12a860dd803702512a7e3208a9d85460d9254dc5cd0ad12a66321815706cd1fa62da87e8952f1b8c5014a958b8613a43274a938c5a27c4450864b0b8613644084a9189e2116c25188e8951f09841a94a5781d2295a357c20f0402199a0e0c6af038124761948557043a2472546ca63090d1e4e2c987929517178438c4a89853a17442fa85b8950f19042da836c8eff055c3bf4a338c42159a513c9a30acd26c644483cd0972268a46fc04b0275023e272862d0c961e0c403896b0942091422d851b0f121c9c23a878d0e960fb4165889b032a14c4297808f0846237a0c9c4610325265e2ce8a3291fb128447e48d58b2a23523c0c3290f0124962f08a2691b718c44cb429b8baa0a6a46bc58d11ad01262d280488eb7153c46d47538bb224920afc4b702bd1d0606f87408537089414d4729897626c223cc54308b60f8c25183bd0af61ca423c467989460f8c22d85430b1a0ef42af87530eb6091436b867909320fdc23c80ff005e02dc0a04a8581da08bc19f4a838ea6157a540c75f12a1015e09f809900ad271605b880e935f0a741b540118022036236dc3cd091119a608484a9138911062dd864e857700ec01a866885730f0410c855e856f12ac36d812482bf185c4d740a38a8616342ae406980d2001c015802105720adc15d8367014611040be815e8e7b0cac00580070e790a2e12f8629051529fe07a800c937b0c8c1a948ad879a1694456428b8b3226f204dc09b00aa0a2a53ec32304b60d4a4a8c58d12a129ee233848a94f3091424a4a77876e15b24abc58d0a86255a53ac4470a6929ce1be81530319239e2c6854311cd29c64f88a0e87f7111c1fd4a6f87760f043e44a6d8c5a1962535c70d0eb529a610b833494cf119c5328625067d299610f822f0019296e45d83d914b61544531c50b086f13f420f43dd8912121c21b83dc94c30a1c010828c94bf08ac1474a5d864a1cfa52dc8bb01ea18842454a5988ce02bc245435784be0d5a0cdc0b3033501260248233051d11de0db84e708ed20ce18f883294af0de419e477781921dda52ac0c914a713c44744a518c7e0c741bd8366949f0dcc526ca25076923be257851b11de273444d4a4b890e03940064a498f12215a3bbc4f10eed23ae2e288ea948b18b428d8a468eef18b4475446f8c8e1e243ab856108de1dda23bc4770a611a861938a4500f9048e3508122948f13b40d8880a948b04541aa4a4386f60e1c3d783970f6120c60de88308337066c08b4a41819600cc09548b19162192a0c9c2450c5a1484264849d032604323aec4b10b261d7251fc0070016090a04dc28701360a2a51ec51b146d28ee28d8a39836e28de316898589da202a3ffc5850c460d4a3b0c3e3094e146c3b086050c161ffa2f1c2650c52099a2eec5d30bc6107a2e7c5dd0b9e107a418c03d096604aa1c6c22710610d661c687ee8667084418880bb06650c062a2898485e30c04178807d02260d62508c111104527fe47a88569357138450846ff866e0cbc05f80d10c120c3c44786670c92138427989fe8cc718a44d543c58cc61bfc1e24a35828a06640a04a3384be0a340a2814103320bca518c487090a02dc1db87cf066d28be05f8330945b08442b14a2b8a1e177432a4a2583a62892514c303050d289e17c88ca944b071403e48d58a9e176c46a408b8116021c29a4987930e) (ReplayFast.packedGroup 6 0x1a9437e8369029613ac02f842502e61ab43a7487b836e146c434c2450e860e7426d8b43084a0e6c40889db0bde25aa28fc0350a3e2c223ffc5ef102206fc53a41c3910a0b344208869038604ec022800c8a3f03ac16685b7070221ec03e42cd8096073409d41318f8611b401a849f0ffe01444c28111022604c409a851b165e1e8c1cb87af064618fc1c0877b00fa096c1b2829f059a0a8c00682851606147a3bdc0510b4e0bcc3bd886b129a0a3a4c2c0350ffe0144236849f0a362cbc3d189850276036c0738a8f908200324c2c1cd038621a6434884288d7095c00640358f621ee401a849f08d62a3c28d87bf0f6e18b40788881160a26143d14b0586f22c22547c7b701e21ade521888088d71f0c01a831b093e2b6c3d1851b08b6290c19e8431816e11da01ac7b1006a1ee213bc4f1165109b64e588a4806b00d43d4413d877a09b201ac43b027a1f0c01a41ab8c5a146c345880b14121e340d581bf0e962044222852e806b206c24f87b70f7e1ed428d8a390f462c2408d8345093e1e943de859107c61d842f780350f4e03ac13b88850c262c1417740358a3618b41708209073a00d424a849b0c1e118c086832f0d2e1f1c3c48a0e806b082439c87310dc61b043ec87eb04fa00d4507427781d6221419187bd07c6146c3d28591093e11ac17787a705c208241aa835301fe091c24d86b704ed0bbe39d837d001a01b40c2818f029e055c28582ef0e6e0a7420f413d8f4a10c409e87a31036127c3db87b516622c243228a0b8f4e0dfc59a413d893e04f43d1443188622c2440d89558702149c25e443188da1ffc5938b0908b610ec3de849f068a046c191863f16ae1e9c4da8afd06ca0a444aa84310b62003c5a7800c8863051c10482e10d9607541558a8f066e004c2dd80b7086205f432a495585c21e6c4038a0a8b63146c1cd839d05c2116c3798731075e226c0df847f12ca19cc34b87750b6227b44aa891088630824170851b0d9607541558a8f0fd601642188609061e0c440c7896b0ce213542f7868d0e352d5e31f876a93d3118c4f4896496ab1a640864b538bae19525a4c0870381099e5a4826696a3184c56e4b4f870218fc57e836502ae0a94515841e969b0b941d74b4b90860b4c1b24b4986b607e60fc836484cf0d6c1b282d304cd26160db8984968f0b841d747df89ce03543ef4b458a36097c31486590bda0d4c3118588968706d453a4b4185ce25920d1c1a3036619ba59fc6af1559277610487eb14460cdc187831112b116c6403863512d616c41ce89dd0fe12cf6188810c955b2ab41974b39822204c4532833e887710ec18d8629093e1ee43d88b390f4606dc59e881b0a36139c46cc53111b21d0a59ec43b0f721ec459c87a3036e0c6c24f87ff0f6e03c419e851b148628dc3df4b3b81ba03b40064b3988761ec418d8a5716112b4e3dd89e1844e08ec43e800c8fff11b425e439195a60e443e1c08f0f7d143e3ac8562887710ec3d8850f09721c4e1f3825f0c5216743ff450f8f72127c287863b8f46146c597450f897a01443e181130386278409d413d8a3604f227fc2cb0e261962235c13506a901ae31f83230c521cec3668b1900d6073448b818509fe143c0a9846b0c76107a46cc24511b2226a43ec11106a910ee24f87a90f721ec43d2851b087621f43d181b7165e28dc25c87bf0f6a2cc459bc7a706fe2c2243ec51b0f522c9c58480eb0ae60e041be888510fa1efc3d3800d0c5a003c3b986f303aa1f643f58aa994462aa23b9c20905c20e6c1d7839d037e19cc33787730eea0cbc36c87c7100e1e245368a230be52c9e3db808f164d10ee3dc851b0f521ec43d2849f08761e8c0db8b2f09721ed451b8b31166a2c22598c51b16612cd63d387bf166724ec5728ade966306dc1708209075e217c37986f901a207543a587eb0a6a1dd42238964965f1ea43db813d88b604f221dc43b0262278221dc7a90f621e943dc843b0f7e2cbc58485278a1a0c8c31f888b0caa149c2e7877f88ca1dfa597c7a90f622c2425e87b90f621e9421d87bf0c7e2cbc3b587a6965f1edc28d849f05c22cbc07f889b0e720914505c6fb141611fa4b8c73b0d9a00340e6806b0aab054c0c2447f84121b644b887ea8877023c40d87b70f6a2c24316888510fa00341918629165e04d409b843b08fe1e9c036855488ff0b841048b2d0f76153c5988627004a11fc0c74b2d8412164c5964b318a9e0f642b7802d0b76016441b4b2f864618a41aa4555831e11fc28584fd0c4e155420f4885864604444424b2d8f1617143068af4887718743208643083e142c21d848a806b00d43ba49e18c52036c07389a713c12cae3d3896785c2259a594c0d50c5a227430788e8964f2c2c3df4b238c5a1394325878f0dc60cbc4b8c337015302a418780d712e12236446862904c60d6a4f0c9e100192766419833d16460cea31dc63b13b12c5e2ab8b16964b039407c800c827b035423b404181ce01040e6813c8ed71dac36648ab87b222aa178c25f05e12c8e013800c91eb23d43244b2187b208e42b741c983b2072403e4a8b95161e9a58fc5d90b9a107a2b5c23304420032219c57100460f6c2b584330a7d2c760e6807c963713f457c4b1981ce036c00647c385e61f0a50cc50d14311dae17f81cd0ed51406280841e916715bc2f385d5083e13dc4594b1784c2))) (q (q (ReplayFast.packedGroup 6 0x177e3d487bd0f6a1edc5848679064629f431f838103fa085c44582f30f4e01f42ef868e8467004c01a82330c760fa43dd80510b4a218c20783d1001a269c43e463b80261ea4304c60916121ef43da87a3094e147c055c0ff015518263d9863a8857044406d814084671eec01a801316120e042d1832314fa18fc445807d05e6012c0e6886b051e050c119842a8c0b18b417088570b8a20dc3c7839d07361bec1d78081038116c627884370f1e1a2a136c30d04d9149e30486050fa113ae1228ac709d50e4e47384a707c6270a0dfc61d0c822a3202fc4530821004e3dc80130f61010607585df0725004e02f87bd00260c6c02080f1067a290c33040418a360c6c31487b707221e8c0db84e709422362009c05f0f4a1ea402080130f46149c3df81bf1611149e4f2849d8f1e10de37d86e3125906fe3d481b712aa1bcc0ea864506ba21a450586c503aa1b2c17082090fd60e6c4b2830f00ba16ba009c7a9161203ac0b2846d006a046c1ae88850a4e1efc28d80130f4e03ac442876f001a0f541be849d127610dc48b40138c5a1ef41ce839b0b62003c00680130de21bcc37a880703aa1aec32c80110bda162c4bf401384120b845a381bf0d0e1b0c009878f14462612009c0010dc61b4400983368b63082431687730de607543ec8aa9065d01063db87c310f601043d1406b934e01aa020cb090f4a1ea402f87bd006a0c8c31f8381008226d4035c781001901063db84a10a360e0431f8323001e01ac3788245113603fc020888c80d71edc2508345023601ac3d38b470b6206fc0ea89650eea1faa035c38100d5017e02f87b8925b1adc434cb3f062228ba35bc39b03462d041d7405f80be1ec2358c4ed111d193e21284db1021017e02f8b0888ef08ec113813f08570444006405f88ee017c05b80f101d603bc06f87a50f521e8c00681b713621efc27689e5111e1e3c37986e3075e0e6c1ce89ce80bf0c8c23b8573006a0fa43d2851b08561efc02f833d14ae0ddc3d187a7036e13b451e84a70f6a1adc42b86b10c9d1ade3c4878d0eae1d2c299844305de1eec23fc5430b1e2582177c3cd0b42102202fc7a506ba0d1408d87a905de1e8c0db805f13ca1ed43c786fb0dc62abc0fe894d11290bbe3d487a50236059444282ef0342073423f84a70f6a12743d38b470de61f6445088570d6316ec43687ba893b1b3449c86430d62107a23fc1650c5a146c236880b09aa1e1c36687a704122d1c37886f30dea091440381d50d7629b419780110c1e24b2177c7a508da046c09f80ff093a0bba215c03506461e941ae847708da046c56085270f4606dc4aa86f30df207543aa874b085511de58486b708fe02dc3db851b0942116c4348adb08ee1e8a434c7b70942146c3d287a9165e21a43d1497186f60cea23fc47f0d6f1f0c3db447f88fe1adc3d4447f96120cb423f887b8f6e146c43d447f8f6e00d4191863f0f4a1e8c1c0888b0a3612844f480ff11361ce412286fb08fe1e9c3668b1312e111fe5a381bf08fd27a61918141027e2d2c04c807c872714341c987870ca9273e19b833105ce27e24d8c7a9016e259c3d3863f06fe26da177c51b14da1ea43db87a50f46273c37886f30dea0bbc12281d50d7626c43d3449d8a361e543cc87550fb21c3434584d5091a0edc24e87bb112a150c2c7855e893b0f3458787b508b20f8c24e49cf8f461ea428d87b70f4a29b42f782ef0f4e273c4c2c8571309273e3c1878f048a1b8c36089b18fd6004430785750939004e00985ae930b0e741cd862d0d16192427484d90b9620440df8b4680bf129c02f486d8b4226c2215c7b7085616442c787b5130a1eea215c7b70f520d1443684a70f6a26143dd88950a86258c19b832f0abe02fc068830f08560f124c2c3cd104212242ee8aaa90db06dc28d805f0a621ed426a848d076e0f343dd889510d925563228b471415149e1c085268123024429a401185c208243f5827d066e0c3c1888010929b16844d2487b89422cba434c32301ce036c006873b0f4e21a45a787be84cf0c8c13348698c5a1394325878f0df608245a381bf1645217659787a28fff1a5412586648d67150c3dd41ab81aa273a01ac0350f7104c633286b304a500d63d88131063600d459c81aa8877023c3db41ab826200d421d81aa8b6f2cec19f41ab8356206c1cb87af0b6e1f0a0d5c7bd0636127c3da84bd07c603c419e833f04621eec2c687610bde17c40e187a30356290c3df41ab89da06aa2dbc37b110220cc59d413182621ec2275c2450ebe12543058aef0af504c621d849f02621ea43de881b0f6a0f8c28d84eb01fe126c39882450ffa1f643a18797072e1ebc28f87a312aa1efc450868b14da0e6c21784d9073a1ffa28fc3e30a36126c3fe879710d113ae3db851b006a127c27587bf14721e8c0e1c0eb072e070c3d744eb8f6e10ec3de881b0f6a00d424f851f0f460e5c3d780ab8a360f8c1a2811b09d616dc191851b07c60d1408d8869073a0e6c420884306aa091c30a80ab0d320da403f8b4300fa1d0c3a0875f001a25443dd823310b902ae1f189ed021a02ac23184950e721cd437186d5066a25440fe885d0f7521a60db851b07c621a424d405f8a360f8c02f84eb8f321c343a5839d093612545a189e880bf06dc28d83e310f6126c28b84950c0e118c1ce839b12d604342f786950d32) (ReplayFast.packedGroup 6 0x2ae118833f1676154c05544798b221e9223bc477067d11a632487890eae235c3dd442988b6128c56c44278b1a11e2211c2d3118510863df8b3b0c7e07d41b243c394ca1e921c8c45109761022157c92f0096076c0a242a38c52200211bc95b0f4e088c59d8880812f054c04b8a73016a01bc30e84690b1106b63dc8065875611b403187a900ca023c1cb87af03fa1efc18e89708303252c3d140898f4e02243d14065875611b4032416f846e176c3f2860305860a5c49140898e76252a032c7c30f721b345218064810b163c2b14065872e1b3403284d509ce1ebc3d1863f14a219540ab85ce80cb019429681bd07360e741cb83990d9a1eac3d7831b14a2051c04487a505c2021403f816f0f4603240d6416f8c7e0d94445815700fa28ac151841e81130c6c1c880b113b1021631f8365052229440a381bd095e05bc0d687a3136a055c51585cf083e19542d482a5030202140068341047602243dd41ad875e1f740b8416f8d0e18fc1b2829114a2051c25780b7019202f41a087a303ca26d40ab800d145608ec20f87bb0b520214044c0890786171c29b86c30e8d02262118429084e0aba042c5191022276c298845d0d1a1d12032c39700ca135427387af0f4e1f443d140658a5a06f41cd839d072e0e6425786cd0f561ebc3d3893b0c7e294456e8147099a2c0c28887a30842032423e87a502de01940d6869d0d3e1aac3a3808480cb19cc34287210cfe1124032808882df03240de84af002e20c2032c67b0d5a26b4032816e88fb0c6c42c44238846109c361401781921a7434f86ab0e4a1bd40ba847d075e0e6c3368017085a0b8434046cd80c61ea2341c03b04f914b6179879c80c7018c3d8408b811604a2033c62d037a280c19b868312ca032c33682e7006e1bc437986f70fb6201c3ec868b141e13a451185ab00ce196429680928d1f1f6451185be85ff1b3417f868e8bd3091c01782888b7f0754447833109ba25d2271c931154e1cba26bc5e90ca902263a7853680c71edc03182f30f721e7450f87be80c70bcc3ce87b90f6e0e5c3d7863f0f66135427384e309ae1e8c1c08b530f76018c10b87d10f4d018e3dc81bd072e1ebc31f87a307022d4c3dd84af019e0cdc42f86e10dbe2324367812b073a02241cc839b136a1eac40883230fa22d3c1b287a7001a0a442df800f00c60aca3e8c63f07022b7222fc31108bd1ece179879d0f721edc25781bd0f661c9c3a388028f67033c4c947818b561c523bdc6a702950f6e30e86430c820f6a3b9c3cd117a2b44244476f81de20620a0c0c30ff2050239fc32101ba0cfa382ca490fcd1b4e23289d48d871d5c39389d108e9117e061845e8ca320cc59d8343067a0c8453241418186262208cca350232050231dc4a70b220f8c4c346098fb227922efc0ed12dd16261958153135e107a22fc45f1221021629b808502dd0ba603a86d305d1147e1ef802b081d10c60bd834088572b343d743db95f2122a179c2f30f610e4618e8ac085e7004c0e142d78e0a0f92119c7bd03c316443da40918b0a15fc0f982d6811b023404841cd82a626d430e80b483870e643d5417b8476089c006410d87ba00ac244404191e204343ff857a806b0c6c0e1809f0465004e3d880410636004c01a81cd02f6070e028804501e20cfc10f8231159e0f720bdc013039a012c020831b006a0bcc30b81c301ba044405a813f067a065c0bd81e08387070c3dc42f380820c6c43e8013039a0104022831b0e7e00320e6c0410636004c01a809f039a08ce078833f150a087c00641cd806a004c02087b9013e070e0db851b063629943db83910f460cfc22d8430836f12843db40ab8462168c19f80ed1099027e06e8111028101063dc87b10082004c01a87bf0c5a02ac314825f1086044c0478b450f6e1e543ec868b13ca13543d180eb091a21c42c481b711460f9c1ff828d013e05120dbc59d0b0902ae3df87bd07d2146c05587a3036e27942768a390f1a129c3a587b50a66014422185a7082102ae3df808f0f6e02ac08881130386129c11987b483871efc05580ff011e1edc075851b0c5a070c30b8b0f0d16202c3c181a1048a051424d805107c61ed20e1c7bf011e1edc07581c3028a011402589a7125d070e3df80ab0226073403e8a7d161102ae04781c30f6d017e3ec885280831ec4009804104be18a41cb89bd0f5d010600980350082185c1f4805f0f521ef43d1851b0bbe02ac3da82f30222044c119c05104650bce028882313ae2a3a055c4a7072e147c05587ae8467169c17988770c75017e0208617002600d411983db08562c2402886130c320e04445805f069e169c179828c885700d43d487b30f7a1ed43db851b0b1a0f8c58483bd0cf2116c2758381042e1c8c3d3847509aa2d421edc3e9002600d41ed805108561eec2d2840f10c62b8a1edc0350082185c11986130c2a004c3dd8b0907022d4c32885a3145624841ed8566846703ac482405f8c261864445814316962c72020c0350026010402882330c120fa43618113161229f403e85a700bd1b0e02888470282208c330c0ef001918ee435800c8c13146c2efc7b709422172119c013008200d4028842b16120c8c53e863f0702222c03e81cd0ef5010600987a90c12004c11980350f52177c01a8a19076e01043de87b50f4e150c253858d07c6146c10b84eb1505)) (q (ReplayFast.packedGroup 6 0x1edc24f87a5073211e402080a987c60fcc36c8707066e0cbc44c80a880830f8c22d862d07720efc23482450ebe1fc4493842906221484291804088d31b643c18473066d0fce1f182450ebe10a412fc6570aed094e3de859d0d9a1c4c12f899707e6210a069c25301a61e941d5879d05e6070c3de86cd0e26265c02887bd0d9a097c23489970266210a234c7bd0b3a1b343898997027e0fce022811107ce217400640d387561e7417980ab00261ea43dd821104a61ef43db83ab0f3a0bcc29585b10f460e5c30281d10f5e1e9c544837d0e762c64069425387561e7417980ab03861eec23b85730f6e0eac3ce82f304a612bc3ce862d00261ea413587bb0f6a0ef423486b50b7a19e42518219040e050446d821a84a71e743dd84770c5a004c3d4826b0f6e0eac179852b093e12ec3da858d077a11a412983e311b6170c2de870707e6226437e872e88ef070c3ce83ab05e61e942c7854308ee02aa04fc3ab013e1e72136c63904d911de00987a90f6e0eac3ce82f30c5a16c43c587a3072e1e9c0e887af0e760df458c86a5056213e42838939083d108630e86410c862be424243918c86107a11bc0ef1629072e320836c80af15442e68888807f142c27e85888027004c0e1403580a201141ee4013865a00fc1d580570f3a1edc3d28035096e004a02bc0570f3a1efc1d5809f8cb60bca02bc32d007e0eac02b879d0f6e0bcc18d80f1067e211c04f84b713c21ef4423826b03960d4a02bc62d04d60c6c196803f07561e7417987b701e212dc19f81fd046e185c2448487076e00ac26a823b00ae1eea11dc58f0a86157c3ac864a846f0c6c078833f013e1e9c56981678b1e277a04fc31b01e20cfc43e822280af05ec1e6811100ae027a076c0ed04760cfa069c6a50562141c27c841e81831a9411140ab8cb61efa01fc3970f5e1ea43ce803f15861e8a01fc3970f5e1e741cc87ab046e0c7421087bf0c5a1fd43c786fb0da21b0405582a30b6e18a43d287bb06a61adc17085c5154a0834123867d075e253c030816704ea2a4401f40ab872e1ebc1cc87ab0f3a10843df862d0fea1e243ab87270f1e1bec3c1824509e208dc18e845b035a0e743de83e901561e9435b82e108fe030434b83af0f7610a406981a10f6a127c22885a108120edc23d80b708ed02ae22d85110946144423685c709ce0ef405587ba818318b43fa878f0df6030435b42378f4e0ddc11b40d388b6294c4f68496818318b43fa87890e4e1e0c3af84f108b606b41ce83990cae0e4424f848f09461ed4228857908120edc23d80c101a6199c2a5824b0af915e62c585a10d6615da1c8c6970fea1e0c3af824508b61e7452985c70182034c4f683b70cce249c2a5824b07c615e43da858b0721137e1ce80c3019206bc27186a712ca01740b6817509be052a451c7a916561e921abc62906ad226e3d288331106252c3ffc3c306850dae111890a85632c643ff429186f60c7431f81b300ba0ac405b834103fa253c15585bb052219541b584d5028e05ca158c63f02ea05b426a81470caa0dac2dd82b08fbf1cf40bd4069883201a2250c4a10fbd01a603b8068838f0df40e3488d89b22822389c4bb0e2506ae25081aa8d4b0df43524141862205020e6c32b03990bc631482f0829b0c9c0a6488581c62212445c4b913a516261be8588910f18fc57e487b8b2a2ba2434c1d911bd1c5e2a9871690bb18a458b4859863e2ada169c2d31595211e31487bc8187030c41bc3110661207e0d983ae802b1b8c3568aad066205b400a877488430c8c3228a431102108419d480186a21f76191862d0fea1a2c3d184d503a20df449c8a991002107a0e3c73b15320d944da8297053a00340e387dd083d0b6614b82d88fbb01b43ee480180de2c640c745b7872e0e643d787ab063a18a41aa8353022209840bd85b68fff063c036800c8ff31ea43d387af01122afa3f5c857042e24fa397c71f08951a26476857c84171cb439386e30f1224c439788a110ae27c418783110432086a0f7c2110e5e1f1c37a878907360e74264866d13e213bc50d41e98c5a1b74325860d0f121d5c2af41e78df61b04336839b0d0e1a240f481ef04f1049e36082e104161bec33d86c10cda079c3438317024d08d611a890a802f12c400b41a7834e25ea0a4c6fb0291005e0d784f1002e26623f2c1c703151a960a987e5031116fe06784dd1282033c26e864b0f1e1e2437187271262221c00e87748993033c316864b111e1e3c37981498dc619b449889730e5d02b61ce839b072e033c2d8862d0b7e06e44c1868709ba1174352864b0f061e3c26486e3029202b449845bf875e217c379820f0b7d1f9627c85070b131624320841e8fbb141c0c747db803e0a123e8c23106360cfc05b8a5d12961e8c3fa84f1140d1ece18d8231067e02dc2d1811b07d61bdc12b894b0cfd053608a814d01691c8604182e88def27d404d46cd84be167431489f5134e0d4a0e5c26304c2072c120802102891b0e22d84a30b8d1ad642b85c50f121d5c46b468d80960512129c54307c6116c1a2875f0fe21a344a8839b061e1a6435a82528d1b116c1a2824509d61fc449385231679088e11a822300191a0642b85c5041a143a33fca910f45171e278898d0fe914de413817a8a5b196c0d645198b4e207a288c7b509cf12ec257c05108fb169c22883e90821) (q (ReplayFast.packedGroup 6 0x1b8c3568337155a03443538965034619941d786950106064c0a5817280771ed400883970f5e1e741cc87ab06460a8c3de83e300261ea43df83ab05e6001425b87bb0a86163401d84d509c213cc02089f1130601fc497805b8c2e28c2020c58d0a861e0c3c787890ebe1b8c3ab8577155a1e04051403b8d1607a436e878307760f04187831111ee1dd433285bd0e2a1a540c940118f3a0eac1798005096e0e5c1cc87af0f560c8c020801109aa1fdc210803b0f4607440758871091a20341e983d9001a119420f85cd054a0db42dc814f0bee14a403e8455157900ee00987a90f7e1e9421b878f114216ec00884f309c21e74002804107560bcc25b84d50fee15643da83990f560e6c1ce83e701021ef4119805b0a9200ea040c54f0b2a1d6c2b3885d005700ac006405b80261ea43df87a5086e1e3c4508767002213cc27080410ab21ed41cd839d0f7a08cc1f185770bde00ee2e582e10075004600283970f5e0e643d5832300261e943d487bf0f3a0eac17984b708da1a2c36e878f061e0c4437186c1086e0cdc3d180b701b214144428787001e071c00683e70f4e00442c5885d046501061cb87af07321eac19180130f4a1ed43df862d0f521e741d582f3000a12dc23687bb165a1e9c020805b0f4603ac0df81c680b7164c1cd839d086e1384279878f13e21da401d40418b261a2c0f486dd0f1e0f0418783110dc610dc06c8336807726ac408803b03661f4a002c3ab0f3a0bcc055800500820eac3ce82f3072e0e643d787ab0646020413687a4800b004c3d483ab0f3a0bcc29587b707321eac0698041010e269c1cb87af01021e9402d85b1000a18343d184dd09de0cbc0e087c70f4e1e2406b408189760144151847c80b71e9400987a907561e7417987b7008216c43d181d101a6021c00284d51286145427784dd072e1ebc1cc87ab0b4218b42ac808108b61ef4423854f0186016c51187a701af1cec3ee40c388b61e0c3c783e10dc611c419b40878b42011c1e8872881031edc22d80130f520eac3ce82f30b621e8c0e883970f5e0e643d5804108a2034c2d084bb0c5a15642b983e90822102402383cb000a135426e84ef12861454040805b0b52288c20f87a70c861daa02dc8a1073618b438a871b1306172c36482e713ba1b6436f87f10d9e0c3c3ba805b0b5d02063c1878f100e1fc43718659061e0c4419b85ef12b100161cd80130f520eac3ce82f30f6e16c43d181d1072e1ebc34586dd0f1e0c3c18886fb0dc61b4419b80b701ae00143ba86c712ca0b9c1d780810b5e1e9c39d86a5001901061cc80c30f3a004c3d483ab05e61edc3d5804104da1e94129854901a6168c316860d113a1e8c0f5860b0a8207f43da80870f4e085425183e305fe137427788f114ee050217fc4a30d16117c58387830cce19ac1dc869903261c52061c1c30f3a004c3d483ab05e61edc020826d0f4a094c3da862d072e1ebc25184730db21e0c06188a10c96200421784dd0f4e288c10a82050f9109b60fe80130f521edc2d882090f461e9c043c0d30bb60eac3ce82f303a20e5c3d7832306fa1cec17f893915322c6430d841f0d4a15bc1eb800c80831ed431680130f52034c2ac87b707561e74179852b00820e643d580870a82183444e832f0dba1e8c36c87c709ba13bc0e882450f1222842dd85ad0b9607043d285a304a6128c1f18429124e145407f8143108609fc21941c18c1a0cbc3e38789114216b420b86c70dea1b7c3678677072e0e6c1708b47073a260c5a4808104ea07c42d74087810e1ed400987a90f6e0eac3ce82f30f56094c22d84a307e609b446d8b070f5e13bc23980130f521edc1d5879d05e61b643c18337065e200406b877508ee1e9a043c087038502a639d87a6810f021c42380d30f7a16542a787b507ce21742bf85f90f6e128c22d80d30b2a153c00987a907561e7417987a50b621e8c0e8839703821eba043c7b508f2004c3d483990f6e128c1f980a880831ed41d5879d05e60f9c020808704a6070a043c04100261ea431680d30ab21edc3d284690c1a0cbc36e86d90dbe1f1c26e84ef100e19dc37a8789073622842d684170b9613fc2a682e1168e24cc0f8808704e911a60e180d300821ef42ca854f108e21742bf85f90082211c00987a90f6e127c13b83ab0f3a0bcc3d283970f5e034c3de85950a9e1e8c0e8845b03830e741cd846911b62c1c27781c10db21e0c3ee89dd0f4d07061cd839d0f3a004c3d487b704ee1e8c58c80d30b2a153c1d582f303a2116c316852b0fe20f8428a847500fa01fc4b281c10eea003c06b800d0d4a228a234c45b0c5a0efc23487f107c21dd428a866f00fe01f423ac11310fd01063db80130f52127c069855907c60e64020860d0a92152c19786dd0db21b7c3e384dd09de091436787890dfa105c49384290736228434a86c70a4624cc1cb85cb13da0a4c172885f01020aaa020c04100261ea43db845b07321eac24f826d0f5e0fcc239849f0f6e004c3d488db02820eac3ce82f308b61b643918783066e0cbc23a880101ae0c3c27787a70cce11de511871488e70f8c122875f124e10a407f865713fa210a1f9c3e308b618b41df8469048a1fc44938429061e0c44291866b16a9010600987a90f6e1e9423c80410c1a152419786dd0db21b7c27782450cee10a41cd893305ce1a0a020c0130f52) (ReplayFast.packedGroup 6 0x57e1be832312722a6420f4011842e004201dc00504d6057c3db84ab0646046c0b987a700761ef41ab80ff033607d43d1837d0a0a24e454c8363083e0a5c03787e483eb06bc06381250d3a075410d8336807700140b987a704d6057c3db83230a5600ec3d1837d0a0a24e439d8a99083e2494037822b03cf00340718a7280770f8c2c6854302be12ac0d780c704be00cc01d8207069d05ce1cd839d10ae085c3c783b90df61b8c1d78a03034d057e25583bd08b6233c46d820a827b1efc3da810786460a8c3de858d0a86001425583e3136605cc3d340c1841a07d2044c08912721e9a000c7a503861ed43df87bb020e1edc1098005007a1eec2c9839b00021ea444a82ff05ce0a92000c323000a000437887830cda215c4f888a10f4e170c1bb893b027a260a000c3230182211c00284ab007a164c122800107e50306002803d075a030442b8a170f2500064038323000a18b400086f30dea1f6434f885713e2228409487a70b86124c1bb893b09fe04f64d580888003201c196839b073a0c8c1a2800506ba18b433683af12ca01d417087710f4e0ddc49d808902be040c249849103ce196400085f306321d42044c7a70f46022409e41e787360e7403a8771100e18b40818317092612442a386590fe217cc0f3878f13e10fce1918005095600f42c9852b0c5a0fd420b81b907e50fd61cd839d095600f42c9862d082e108437a869f0d761c2c4b483f507f110863168593007a12ac20b866d07e5105e1dd85c307ee264432443f387360e741f983f90e121f644f8868b01a6260a109c7b50f7614ac10987be87eb0b9c1f940c18f4e06840d787a3011203041ac421387c60014255803d0b260e741cd82130de21c1c1fb83f9077619b41f9421387c6150c2c982450ebe239c2bb824b0cae17bc24a846108c629bc1fb87090eaa156c2af85c3042626a21f9c6850e3a112a083c323068a164c1ae87bf0c5a00143ae83bd0f521b0c34087a301121e9c08387bd151204f61be8a99083e242c283806f14e6088a083c45b077a1d74255803d0b2618b42a183e3027a249c1fb810702061c1c38881e70fe10d46316835087c317642b343c78c86189a126c64315f107a628d83e30b2207a40e88761088a111c1264351837a146c1f1880b111a13a41e385ef0cb21e6c3ca87990df61f643a58a2114460d421e3c71510221c0401c84470a6a1d3c3a3867b0e1629041e383f480cf209403341a38646068a1ebc51b0c7500561cd839d12ca00543c788a1144626ac2e48810855f1bec371866d12ca280c35780bb1291083e0d780c7140a2424095820f055d07060e0848687a303d40c743cb873a0e6c48743b990ae0b943c78a970cdd086e1038219042e086a1a8c08d05d10d3e255854307c6163415b803904bd086e0ea87d9066222844f889ab0622086a12fc12b12121a6c30782450ebe097c24a42b787360c5c4b28775056d0bfe1cd839d0c5a259403a8a030ee21b643e388070f1222844f885c30be62b2201dc58d0a8600441cd839d0c5a00cc01c82e912ca2acc501808700762312157c69f0eea1bd435b42a58fa609f40d386b903aa280a136cab3086e0b9c3c789ab1305094e259803d0d3e1c2c41889c507ed07d617087d283d72b9c52541e98a2e136433a41d18a6a27041fc41c195ce038c00641bf873e1eba0d9c31d03470de4470419381ee299c50e417390ae1e0c3af825f09d5057e0d7862d118e04a4173869d0fb219244f889ab0b86260a069c4c508c2125201dc5c3007502ae22785e112f1021e5018775139500ee3078af50dba16f426384f4802717144c540118b8a27fa002c3ab0f3a0bcc32d801103fa1e741d582f3000a12dc01d8013079a168404388190ad9004e01d80130f5200440fe879d0f76225410b87a50f4e01442d3885a807700440fe879d07560bcc00284b70076034c2d1814101ae02ac2a985690c02095c0e141418aa22a6a069cb0901a600ea06bc4f70a01034e00987a900221eec10b87a705f207f43ce83ab05e6001425b83990f560d44191809f055e185c1ee803513ae0d3c142409f81be198201dc7b500261ea400881fd0f4a225410487a70bb61d6c3de823307c62c243ce800500261ea41d582f3096e1efc04f8011112a00ec0fe82090f4e176c3ad87bd07321eac4d380ab0aa60844316873b05321e8c0fd8437048e1d9c3c7857b1142192c4d5854909e6172a061c8490ede2692055c03b0fee003204fc0130f521efc00283ab0f3a0bcc26a85050d1612743d1404181de2bca01dc3d90075004604f81c3002201043ce805107560bcc00284b70a320fa43668996808300443df800507561e74179852b0f4a01043d1839701d61ebc4818885079a0f3c3dd800d0c0a02a2020c0130f4a00443df862d0f521e741d582f3000a12dc0b284370f1e228432589ab0b7610bc26a80410f760f343e083970fee123431086250c2e18743d780ef0ade00340f981f511820d6a020c9f10dfe1f1c37a898305ce207a01dc0ef09190046008879d07560bcc00284b7072e0e643d787ab064600ec3d1815f01d60aba01dc7b500220e5c3d7879d07321eac19182a30f7a0f8c00987a90f7e0eac1798005096e00ec02084d50fee02ac077800d108204bc2d18862815712dc1578617090d01061cd839d07320e5c34586dd0f061e3c18783110df6))))) (q (q (q (ReplayFast.packedGroup 6 0x49c3d587a309aa082c46783b70156024e1cb815f0f5d02263db87bb0f7e070c22d8005094a18b40448a550f462c1444d408988b60014252862d072e024c3d7884702ce295404440938636116c00284a50c5a00041f58397073a0e6c3d78a5501120b840b38857041a1e0c3c782450df61b0433683af12a6249c07f811f162102263d1831b0111018e1cd839d037a018a032c3cd081e102404e80530042007c4d2406393ca031c01c878f0432081c37d86e30d5a243c5108083105900e64f280c7127d005645089f10b8609b2000cb09002a1ed400284ab0002191431f81250f7201943db803916a613545728ae100b700140de851b0a621d3c35686fb07321eac191893b06ce1e9c0a38171075e031c17087a9020e1e9201cc1250f7200140de80150f6a0f9c000837b06fe0e043d487a70f460e6406387ab11460a2c3de84ab0a3600e41f180c7037a0e741cd805b066e085410282b6807306f401c82e5088e01745a180930e91016e28d86d90dc20914403874b092a193c3038890802b2c2400280010f6a1eec0a587a9024a1ee40de816b0756018c32283990f560054019cb330f4d00563da87bb07321eac19180c1000a046c000814b0f5204943dc81bd02d618fc1b3819b06ae1ef42c685430756018c03284c109561914154821700661e8c570805b002905ae255837f07021e9c3d182170065052e0608001024a1ee403287b7020e04ae1bd8b08820f070c01dc31b007503063dd87b5000a12ac00086450f4a00f42c9810708da04943dc81bd02561ea444a8a05072e1e8c57087af0702030456f412b96121e9409287b9000a1ed4083811b09821eec2c9831d000218fc3d28005037a290c3da84ab0a3600f408d8399073a0e6c52887ab033604ac31489e306b62c9412383430da607f42e782790caa1afc26a895c8257000431f87a5000a06f4521851b08da1ed401e84ab0c8a1ef413383e30ec2185c12981d10bde1d1c223864f0f462b844f341258cb60002083c00101a714b43db4087818e2392019c51b018e239419b80330dc21b7c464874b0f9a049421284db0a6a040c18083f107de157a00ac3230c7e14341c088870caa0d940cd87e9060a0d6a000c0010385004e26c80ac80070c8c11888f28003000400983e705161ef43da800509560e5c3d7832307360e7413585590f7e041c3db816b0f520d443dc80030f4e08b400a87a30a0a0df439d815f14fe179c03782c7038e0d840c6401587c612ac0d780c7002a04ac484869b0d3a183430782450ebe1f6412f8495093222842c5865701fe16ec4288688802b031c0d7839b073a00cc01c82b7061e0cc43e386f505d20eba001c3e309560e6c001808701a61b8c00a81b9034e280c079c215040a0f2a00ac67b000612ac520801481a71ce43c7868b01a603ca00ac39b0df619ec1d7812905ca259400a8316810f000c1f184ab073600cc01c8965002a0c5c1e586670db2118c4be40158eea18b4102854b065e021c3e384610f1203ca001c4ab035e031c001812b1212281434f830f042a1bd45a682b68007031c0d7839b073a0e5c3168033007225941b482b7002a1aa400182050a96052c230808682d700040098005072e1ebc191811b04620cfc07c80e5001a095c2d186f6820f001425583970f5e1efc316845b14aa1e8c08387a902d61e9c116837d03e905ae41c84ef09ba033c1cd839d0c5a05ac0e6869d025606e40d3881109c61cac51141cd819e225c1df868e82d70e6c1ce80330072259440884e30eea15244e541078f661efa079c8a10d16288c21784f48027004c58440ad8b92170438d40138f7e1e9400980ad0f520014157878f0d16135445085bb023600041cd83230f6a00f4255820f0f4603cc3d3873b06fa057c53f83d300de122c0c6861703360d52079c0050f521ed43d2803d07ce0004154820905c20a942c5823301021d6c42e8007047902b6000839b073a1ed4002803d0f7e041c3d382e1015a1ee40de84b314421bc4403862d0f6a0f9c0f4896b0f7a211c2f6854f128d02b600081070f4e0c8c07980ad0f450526320877c820f2afc1bb80f901ca24ec0068717072226da079c50501ee0de43f78a9902f6073452c89b50c822be2056c2e10f6a0014255803d0f7e06bc46383af02061bcc37a86cb0fb21a7c35d812b135a22843458a23135617240b5871b0ce207fc13a81ed0555004e3db81ad0f6e1ed400284b10f7e1e9401e80130f5220e4107801789aa13bc3d1800502921cb4067882b076e005c3d380ab02bd005e0a4878f019e0e6c1708967144606e449980ac80271ed400287b70f7e0c8c1ae87a500020cb400b87a30ff20de41708a99002606840dc80f3020d049e26e845d11d1041e1bc834302f6054c4da81890c82141c20f40f38f6e116c3da80050f7e005c3d1800109620e6c1ce803d0c5a02dc070894b01e623a40bd8553109a1374277858b1306049c3c78a2280270de425887a5007a0ebc46386f501fe1a7c46980b7068607340bd400183862c2400980050f6a00043dc84b30f7e1eec08d84c11476041c0d687a30f521edc0b9813d0f4d004e0e18b090f4a00143df87bb00021ee431680130f4e1ed4259811b098228ec0d687a30f6e04f60af873b0a1601bc1ea81e680030004584403b90122762000c1c300021eec09e87a90f7e00ec3da41f5924a) (ReplayFast.packedGroup 6 0xdf4512829706c5005e2e288570f1e1e243718757002e0cba067c419083a17aa060ca23141d02f62c98960815b066408b40ab83b60724179409789122c6c243405f89aa017a049caf907c10216429872b0fc1020e110828680cf1dd419880bb0005016e2e282170145013e027840c80af05540c64033817a0c5430881f10695005612a81fa801f19044d74005842a0cda001c6670eea081419740018386003c0018001002a00143d385e50066016c572855100871684444403380062cdc002c0050002000c007801500661ee40de846d0c8a0aa402b87a90086016c27d8ae515c2177406388ad1145010e02b87a9000a0004001800f002a00cc15487b9037a0f341f583970f5e0e043d180c7114616942eb857103fa010a02bc0050002000c007801500661ee40de805700761e9417083af0df21d2c041805b800600545a9863f1611015e002811b0002000c007801500660f342eb85a10ae2222419c855115ca2432019c3cd0a0612d405587c1091a189430b846708ca17742b78027123a003200ac0030c8a003c236801515c21e8c01983970f5e18fc19186551532173a019cb0b0005005e3068560802b003c0018645072e1ebc02d80330f76005400b87a90f7200140d780c700020fac02b405b8f76005400b87a90f7200140d780c7072e1ebc001800107d60dfc3d38057842e010e19b885f0dc20b9416f839d0e961a1438e84a90a3614d42128448802f1ee4001800f0002005c3d3838f00ae010c2848ae50c7a2c243d3831b126d010e0218adc80af000c3d3838f001e191424f83970f5e18fc56f84d500b62b9200bc7b9000a06bc001800f0002005c02b803b0f4a0b8410683af0de61be43aa874b00ce020e26a807f8952200a033c03b0f4a019c021865480cf16ec2e785fd08ca07ac2428981076e02143de40578256000a00bc005035e000c007800107d6127c28d83970f5e0dec01d87a505c208341d786f10de61be440386ab0d961d2c148853509b61094298844909aa1c7c00b86fd0b7618d415685b30cb1010e30e88a70c79005e31f837b0ca9005632d8002801f034c001c1c30106015c0018001001e0f343df8005002a1ee40de862d072e1ebc00b87a3027a1e9c02187a50b4a12a428d880b09aa1f04056848c80af1ea43df800f0ab2001400a87b9037a000c3168001093e146c02b880b0f46135427484d900ce1e9415780430f1e1e6c450896b0b56172a033c3cd0b4a296c033822114fe29ec0064067879a120442480638916154c53f4043800a1efc00a87b90f52015c0de8b470412019a00bc0150f721efc02b8004801f1eec00780050f7e025c3d481730f4e000c00a87b907321eac1cb80630f5e04f43d1400f800a1efc04b87a902e61e9c00180150f720e643d581bd0c5a000408d83ab093e146c51d839710160e741cd87a30f5e135439d837d01260c8c53f8017079201bc006818d031e003c0a781e300fe010c5498965005a1e3c3ba81fd13ed025e0e18083800a1efc00a87b900060e5c3d781a30f46015e2548a3a802f00543dc87bf14761e8c28d8005037a18b408d83ab10160e5c26a80970f5d005600a80570f5100560008003002a02ac1e684b50106005c3d387a5045a22ca055c4b50c42154406b87c0802f000c00084b5002a0f343df8005055e1e3c00b40838006000400a83cd096a0014041878f0df61b8c15787a50b4a02ac3d1850512061f04056ca7f0c4220ea055c005035e031c1d7833705ca03ca02bc0150002000c25a84510b420bbc055805701ad02ae3e083e908ce02760bd88bc8107000c0008015079a1efc25a80178d16228426a85bb15561f0200ac1c3000a1eec3df80170f5205cc3d38001000612d41cb839d07361ebc09e87a3035e031c00a8083075e2acc10d86f281071e9400281730f4e1e8c17c80010b4e114406381af0f5e0c8c316811b07560ba403f8083013a1e3c3cd868b114213542dd86030bda196428a853f03be06640cb807b06ae17ec14e81ca813b1b8c3568337066205d40b68219062213843ba877a802b1ea43dd8005112a0abc3c78014802f005c0e14059863a0ddc40482230675005e3dd8003002e1e9c00084b5072e1ebc1bb893b01ae01644db861d0c861214044c3c9083d01660f58467164a0daa00bc1c306361efc42b87890eae1e3c37d85c50006000425a862d000a0e5c3d780590f4a00ec0c982a30f461ef40d78543075e0b6c2d3801703fa299419c856108ce203a02cc2e1154a0ebc02c81a1035e1e8c07b850506f2063a00bc31b067e0a1c07c80e508d5000e3db81ad0f7e02243db862d000200141cb83990f5e1eac00187a9002e1e9404e87a301561e9c11682f90bb6024c1be88ca8157001406780ab03720b941d7885f0de6085444784ef0d1d02ae002839b073a18b44b286730b7e138c05688b4813b0014067839b073a0e5c31681af0fea13c43c786fb0dc61ab41d7817509be1c8200bc005000218b41cb87af07321eac00187a90b62005c2644003864611442d0809d0f4a08c400187d10f4621442dd84a508b61dda04ec5a1013a1e8c0d787f50f1e1bec1d782db05c21e9c1bb816e813b0de454c809d12960d0c0bd89b50c36190457b409d8b42154c11387530282107a044c7b7035a1eec3db87bf01121ea400280cf0fd61e9c0f7862d094a116c1cc82771072)) (q (ReplayFast.packedGroup 6 0x9ac0a180ff0222043424f83c307c61ea42b587bb024a1edc174812d001a087402d87a6825b005411587a7021a05ac0fe814301fe127c088856b0f7604943db82e904d60f0c3d483e300b7047c398875500b604d2092c3e3124e29ac4ab410d825e04940e4883d028604b413681cf03ba044400a816b04d60f0c3d187a907c60fac28d81ab0f6e168c086412f828604441f5801503fa05ac010804b025e269c006892f0442185c3dd83dd0cf21eda092c2f3028a05ac00a8027016e050c0898835022203fc0fe834504d6129c1e1800d07c61ea40f2821d044221ac28d811f0f4e1eec2c587310e6a150c1c987550daa157415c85770b5617c409283110261050e42281c9034e050c17988450392069c09d83eb069e210404f41a7802a09fc4214137884e1ed200ec051103a050a00ac2f30cba1efc00e801504ae096c0148035811e0e72014c1c903b222dc09f401584d20a140258843022601f40978029125e0cfc08886170c2a0adc1da8045003a003400a81fb052a0a8409a8645072a02d43db8097006902d604782f2803b007440d881d011e04d200ec2f302d6069c123801d01fe044c09b80b50f6904d632e87be816b127c1f180b505c21d9205ac835051e239c2d187ba803b069c12b825b048e00a4179813502d60d5430a86170f6a0d3c1f1809f027621a4022828300fa197400687bf003a02d43d1815b13ca0da43c18a810f75069e1348843026e0a12014c623064a0e641818285051e0adc1a683b5027600a40d385a50ade0e6c1cec09f0f6d0e6e32980b716321ed43df862d0cfd069e192832306360bcc3d487af0f76027c3db8b190f46169c32e87b50f7e12b444981a68347206c3d781a30f7d00a601489a6873301144d34259934e08620b5c25902d509762d2825c872f1b8c45242f5903a24f20f5c2f503d6081c143439186060ed209ec39106de04f21c8c79f0f590e3e25c87c08703070c2b443478c1e0d1c24b437f80a212e40a2437b8c460732145c5c505150de61f381d082b30cac1b3815900f90b360e4814482fb05f4069428b842e05520a6c5a51091037606e81110515007608880db059a053403e401b803a006c19b437787ce071a190c07906410dae3b685f286d3050457f430588ca0c143e04361870a220a1afc31b108e189a003c007001608f21aec38712b50d6e26784d10c4d0276173809c83c7078c0e188888127106404942df8b4e0b7a1abc4fd0efd02ae03c80aa808312e402043518cba0b3a1a7c52b09790cee29584be867314ac28943318a561302190c52b08ad0c662958524862f14ec3dc430589ee1ee20eec1dd0f710bfe29e87b885f711443dc42f98a0a1ee2179c65f0f710bc629c87b885d312dc3dc41d783ae1ee2173c4b50f710b962e9888885c31c3408f42df8606244a16dc5a1058e222216bc309061a189c32187ae859f00043d842c7879a12e440c42c186360e0c19e423581f208d215dc37105f60b0215bc1c904b62334422403f82a600fa157c84713790ab62d088488557087c0ff81eb14510a961c288e083b3076434642a3859e2bb214fc31d06de0cf2148c1d904310a2e18d8845039223fc09d4277860605aa13ac8b5125509761e689a50902122a072c46702f6120204ec09d01ca0972076c31b01d909b630b862503b224ba134c8350226210a0fac1f506a5099e1d981cf0846072200ac329053e0052045c51b0a5604241d283a70936125c045895308b20fac260848484cb0b3c132406986fa10d421e806d029e05f4425843f05920a5c1b0835f00d201f2027c5a708a6013a131c0c70f950016316800484c30dbc3d7416b82d61ef204ec09d0f79097e45c87bc810302043de425d8ee61ef2048c0910f79096617887bc80d701ac3de425590f61ef2129ca890f79093646887bc846723543de422d90c21ef210dc75b0f79086633187bc842b26043de421392fe1ef2107c8bd0f79082e13187bc840f09743de41ff84b21ef20fac2610f7907c62fc87bc83df17d43de41ed8aae1ef20f5c59d0f7907a62cc87bc83cf167c3de41e38b2e1ef20efc59b0f79076e2b9826883a3160c3de41cd8b021ef20e5c5850f79071e2bf87bc8387153c3de41bd8ae60fa20dcc5730bf506be2ca87bc835b15cc315416983120e24038412982d204a2045c1bb0115005e10b8016834f13944294135839204d4422417782ee034a0d1c63311f90336066832e807f00fc0c4419b94020cda060c37315a9020e12b808280cf2894069829702f20b12002c0c100ce032c0024147816e03bc19b88190f8e051c2b340c3879a12e40614087896600f40434197864220a20c9c1091025063618e88dc82eb0c6c43e417380da0f420b8cab504f5004e32580130c91040e24b849502060b5a0b7c0bb106d05b6186896c82d7167458082a282cf11fc2e2883e82bf239c3eb80a2824b085c092833507760f0436c89a914f1055657a85270c1a23d20a5c30b0e09051e3c4844082170f8c2c8825106160cbc36c86df0dca1d7c33b834b0af622fc1d383a50216152c15d41258f9e0cd2066c7c7024900ce272862d0a36116c08489a111520e9c1d281bb0e721cc434386eb0e4a263c0668032827b0de43d0412b8a3613fa093c641049904963c489e4823f146c24d410784120c2c12886bd065d03ce18687e681af0a7417d82c481a7) (q (ReplayFast.packedGroup 6 0x5cc006806d0592009c0c2417386e226d2090c37105fa01bc4658121147e03842aa412185fa0dc4465806f0e7600340158027137201a40c2406780021ec41b882530bc217f420f815715321d341bd406186e20bf40338a250bfa0b6201fc73b14fe05cc01f800c80bb0dc4413403b80021ec40ec87a905e619743df803b0f3a01740ee81be80bb06ac3dd81d90f5209c413980010f620bcc32e87bf00761e7431681b110ae2a943c7806100ba0e9c1a4867b049202e409041dd8f4600043d8865d0f7e0bcc01981b30f6d00ee01d839f0f5e0c74471843a807700043d883b3076200ea0ecc0010f6206ac09a814b82961eea066c30b019906ae00087b103560bca0dbc36f0fbd06ae01781ab04a200043d8826f036e06fc1b7873d02f61a4a0dbc1c300021ec42c582470f520c2c06687a3036e0cbc36c8807073e1ebc1b9835702ae145453685ed0e9a07320dbc7a906161edc27286dc8357162c1288247034e06660e18b1f111206620d3c1a30f6e023c01741a380020bcc3d84199845a2be40f78378832311943e0416b844a1e9a0afc6db10e6119421e841e829b22940a1c72b0f8904de1c3838d104e2cec0bd834282632674452412f8a3a064429a412d926a1e9a092c4e50c8d03f612480fd0695048e3c2852e822f2404343410d85fa1e9a07fc3710f4d03f618a897680bf088402f408b89521b64370824511921d2c04540fb8662123207cc39f0f55036e00887aa81ab081c48940c18dca09141a3834a816303c402682cc815f0f3c07c84888147070c107888903fa16ec45a832e812f0b9c182407b8c5e18c438a405f8aa6053202dc2fb05ce02740de82ee809f1a4c3d7404984a2241a022c7a5101220cc1e18b25068500ee1cf82610769004616782f300921e940088257059e016c022851b00761efc316804f016210ea027c03b0f7e1e7425481bd048e07f4114827f050208c43d387bb0b8a057c3da804f1336291c3d1404f8676147a01dc1bd048e271c1ae83870f7609fc140822f007622043db833b016e0f7c09b40498f4a011402d80c1059e004402f87b70f52095c12d879d00f6168c02482f306a21efc050804f0f46119c52d800c809f1efc3ce833101421e8c53f8a4f012e07043d7814109aa0c340fe86dc8093095c024800d00be1edc1e685a304b606f402786a10c2a0ab4021827f0bfe103203dc7a90f7601ec01782f301060dcc1c487af0f4e0c34382407b84b60bcc1a8807b0f7d020e05087a280f7028452687a280bf0d4405a87be80230b3c05180110f6e01141a887bf108603fc3d4879d11de0bca008c011005f0d443df401181461e9416780c100b6011400887a70f521e7442180ff00be0d4c31289a704560a14017801f004601ec244849f05e2020c3d183890a1613f438c8aa28107031c06a405f80221e9c02f87af0c66210c3ce808307121e8c056c2f3014312a452240838c2e0ed40d08199015a257c04184a90a36202c26a848714b20cc420284070519020e30b82ff062e121a02fc371137a2b5c3a640118f521e7415480110f76017c4de8ad70c2624a43d180c706462b5c309836d108603fc3ce85a3050e298414680830ad600bc05780a100aa0f3450a849f01aa0b9a050c2d500f202841538a870c05017e42180ff0f5e00443dd87a9055219143ce85a3050e2984146808303fa15ac4d3846706a6185406d87b500aa12ac1f18099076a0bcc1ca8331023e070402f873081b722243a983cd0b76173452c86ef083e031c064c4fd0f4500463d4879d01920bcc42180ff0b8a150c28d801111421e0c1228807093615d453640c989520bca051c7a5059e016c022879d01b607f411482310786087c3d387bb0a8603243db899b00762c9423387a306de0e1c3d787bf0c72171407d864d0f121e343ab874b0ac2028c1db87b509120b9c28d81b1093e1fb207dc03b070e1efc4cd87a301bb13b417940c98f4a0b3c06d83c304621eec11487a7008a1e74252845b06c21e8c06480fb01ba220207dc36f070e1ebc3df84f10c7223aa06dc31b0f4a0304022828501b60cfc058894b003e03ec06ec0af1085036e004800b0f4a210406087a5050a0a1c022811700ee169c02a40d58362048c4f240c18f4a0c0c16740b1964a265203dc9a70b0e009c3ed405b8f4a000413b87b0808b1e9400a82ce8053002c03d85e3108500760228a5e802b016c3da8029039e0054075837e802b00a400a805b0f6a1edc00e80b11631007601481cf02d6005400e856b0f76150c13583c30f52016c3da805103fa043417a8113106a03043d7830d15aa03541c583890f7e1e9c27286330b8a11ba06ac02900b61ed4028810d022620d406081cf028a0bd456a838b034500a61358015003a0f0c3d4856b0f7605ac2a181fd0f46036c3d780290f6e116c06a891902da1b62014c01500b61ed4236802901620e72014c05b0f6a12e4014825b05bd036e00e805b0f6a005406d802b001a037401384b90052285453e40dd802a00743d1826b0786016c3da805101fa0374086c845039204ea06ec7b708b609ac00a801d07861ea407f82f3036e146c25089cd092d036e00a805b0f6a02c60f982de803b016c3da8051002a07f400580dd142204443d487b7108a072400e813b006a02dc06d80b10f7e1e8c250872d0dc624643d78375109d016e00a81fd02d6) (ReplayFast.packedGroup 6 0x3163df80a10f46020c0d987ae8153266c3d140a38b76162c02780010f62015c1a887bf0f3a019c067808b00b300043d883510f7e01643d7879d0107020c4cd80f881171ea444a80390f4613f401f8779029a1eba033c3cd0386083c0f18b1f05b211943d482d70145015e00087b1009e162c054808b05e604d43dd88470f56184c30b86190c5a015c033839f0b8a1ebc06287a309da02e4323879d0f1e1b8c49581770f5103161b98a9906ce053c06281ef153a018403e40c5883e02242858ab91371019e02b88470f56184c30b861904d6027406287a3043a0e7c3d7825300ce048420f40c58c5a02e43ce888b13ca1e0c403839f12d61ebc2f680ff05520d94030800d03b2056205cc4ed0a3612a408482bd13e6031405c83a70e861d3c372867b01f902763d5809d028e1e8a04ec16509fa0a9401f40578c8a211c3d586130c2e186404e80cf028e1e8c10e84fd007e0a6c1428b25044609a402b403f8f4608743d587a9112a0e7c01f80670f5d051e1cf87af01fe0a541b3815d111603de050879c813b2a2c2dd87bb0c8a211c3d586130c2e1864236820d013a096c15d876305aa206c07b80830f3902761cf87af0b7618b42da809d0f4613b4323878f0dc60d94495836f0f5102761b987e88117211c10781e303fa16ec045809d012e177416a87be8117078c10783cd108e1eac30b86150f62051c3df82e5044a17745728821071e02dc3ce839f01161ebc56281b70f51051e0f1820f079a211c0a382d9163d051e2dd81fd05a902a630b861500021ec4027858b0b1e1eec1e688891092175c58f81fd0f7e02a40be838f097226ec3d484d5028d02a630a8849111216ec135879d0152025c0fe849f035a146c11687a9014222843d1878f04c31de437182be845b266c3d184ed13de27ca048c261056d013e166802f0c5a00042c5826b0f6207840e1804f070208b40fe82c50f520bcc17085ed03de2be423282e9012203bc3d7896b05d70e5c3cd409185d20b342c581e1009e09ac1c081c3012100fe06687a3073e087401f87ae85d30b342c581e1009e09ac00087b1058a0b842f6802f05e61ea41c081fd0c5a211c3d5896b0f361b8c08242e185e608b41e9838105c2211c1f382a303a10b860e18376858b00043d882f3059a07842c5804f0702089c11683d902f6070c00087b104d60b140db87af05c203e2048c3e701210b865928acf100a211c1af835b0996065c243811106610b1611681c315f206640f782e107ce097a151c2a3058a2bb2170c613108e0b4c2dc404f859a078400087b1005e18b42c58173163e17f417482e103860f9c0e38847009d0b860e187a905c20b22174c5bb0386159416c87a911420b863c786e312561eac423837685b311940e18227036e2c943d7848b09960d7c07c42d58f561ea445a8104809f1eac1cf804e859b1ed42c987ba85931fec10d4237843a043456a406188a60182058c4b9016105be285806f137103be19183c6804703bc11b81450432008c47c400382de0cdc0658002836b03dc3d140b1863602c410c419585960daa08fc2c9023e145c0ca8a37024606d422288108593182439841c18f462b3c0e0429d843a1e8a13dc2f90f45075e0eb87a2824f03fc13d82570652049c1b2417d879a12e4078885502f902c603c80b084e705cc10d40d783522042054c1bd00c901a63ce87af039e02a414e8b1904e60034036818502ae01a420f822901ad09ce1958153001e06140378273083d0a760548b1912360a72148c27f06460a42162c3210c0505c60b5817085870c2c3d540058e721cc437187d90009021e104808680f729c454a807a804f05cc0968567144e009c40c42c1818e1ac2125c5430b1e0f8c4738577049616ac4d442bf914a1eba0a0c5a302810af60d8807f133e19a215dc439087a1212150c2a10e7d019e03387a6824304843d3403f807e1e9a00ec01d0f4d0ae626b87a6856f2c843d342b185821e9a156c5df0f4d08d611a87a6855325143d340078552001a153c89f0f4d093612687a684a7094c3d3425584aa1e9a034c0690f4d035e06b87a6819f0aa406742a185521f5202cc0590f4d003e00787a6853b0ac43d3422384461e9a119c2330f4d0a6e42c87a685331cdc3d3429785361e9a14ac9b70f4d0a3638b87a6850b0d643d34283937e1e9a140c84b0f4d09fe17687a684ef247c3d342738e1e1e9a138c93b0f4d09be15e87a684db0a743d34269857e1e9a130c5d50f4d096e15485ea80db01b43d3425785321e9a124c2f70f4d09061548240847b0aa411e4073855201ca038c2a900e1091e16287a680df01bc3d3423f8bce1e9a11cc2a9047d08be16187a684570aa41ca42298ba21e9a112c5e50f4d087e11c87a6843b0e243d3420786fa1e9a0fdc3830f4d077631f836481fb2a8407e40878362021a0ecc2970f4d06ae310888b058d05c60b887a682fb03c40bd88fa82ef0dbc471407580ea0baa0b9c5db0f4d034e229804d0825019e39d817d144a034c0bb829702a605e415d802b0b0e2aec2454061860e180a02ec7af027a2ac201dc1ab0f7600043d8803b0f4e164c3da826f0b160944123826b05e619743df81bf00c21e8c06687a900021ec432e87bf05e601643db805d04461a4a02ec0010f620174019879c80c300043d8837104a60bf439d806100ce048420f81570c86)))) (q (q (ReplayFast.packedGroup 6 0x29a406c80a5014e056401180730019056624f881281c71edc58680c51036038c0a2814b809a096205ac02f000202d43d8413b8f520d443df814b01b503d61a188090445030608480c080f701ec1b140a181c20032012c5e9120d008605780c501420cf45588343063e090401080250276009c07a84cd02c5055e30f883303020cf2089c0e50225035602881e710360dfc51a883501a9054e050888082a307fc592412983f6011208ac109022a12ac0944035806a1e720a7c1df0399053601e8114828f025c075826f06c5050e04e806f004d044e067807c8107044c04140d581aa072209ec07901cd04be3e58ac501b504b61358010824f070c1af412187c612ac1fb4119819220ba02dc05b052904562558914801f01e400740e3808e038c0a240838106067a081c165045503f60b2816081eb06143d140eb83161e8a074c1870f45039e0c487a281cb07143d1406d80da1e8a071c0e70f45038607a87a2819f074c3d140c5839e1e8a061c3730f4502be1c287a28157038c3d140a381c21e8a050c0e90f4501be03787a2813b142c3d1409782ae1e8a049c17f0f4502460c187a28107053c3d1407b82f21e8a03cc1530f4501ce19281f480530454014406b82d6049a034c6250861019e2a8809080cb0dbc0c640638a120ae2030c41b0125016e10387a280af031c56240538f52013e3e587aa80832a643d14035806a000402087b0806b2cec00087b103f60ab443c4027831e1e8a00fc69306de14da004c1430fc100160d380010b16013c3d88057000a163c3dd8009005e0f34033805b08da007c0de82ef10360b9c3ce80a10f46009c0218a3300c5009e0b98035163d007e02d83cd04d6018400f805309720b6c0138b1f00ca025a00fc3cd003e008409689a500ca0b9a030c05b079a22bc03c81b903460184032817280cf06f420640658f520f344578209006a2c7c20f80430a1606ac3d180390f39016e1e688af04d605f432e89c90f3a1efc59281bd00b60194072848b0142016653187a2801300142c787bb0b16013c1e688af00ae00043d8844305f6113420f8465001219743df862d13922c9436d848b093e135428d812280130f34457844d083e0bec1a887bf006a05cc096804303fa087c16380090f3900d63d4846504d60824004879d0356030c4458067071d00263d48465079a00e43d184fd091602dc53f83370aa61f1c4fd8888800b068c0278009001600143dd400b963e078a002c00b009e00043d883510f7e001401a87a90972015c42b878f0dc61a443d5805901e61eba02cc32310ce0abc0888267004601aa01ac0b101e21eac016c39f053e1eba005c00500021ec400587a903f60ab4153803480170d443df804f04aa1eec0048a8b00021ec40868005097218b42c5800b0f4627943c1878f100e1b8c4b586910bda1eac03086030432113431289a706722b9a005c001046e1ec2004c26b009e00043d88057000a01ec2c5835100b2002c0168041112a1ea43df8009043a03fc3d187af09da04c2004c26b009e00043d88057000a01ec2c5835100b2002c0168041112a1ea4004811b0f7e01cc12c87ab073e033403487a280e7043405583b4808307ec153402d8b16013c00087b106a2001402b805904d601ec0058465097200b40fd80af006b2024006402d8b16013c00283510f7e00d400087b100ae0164135807b001612e43d48895005a003402080ab009a0512020c0010f6209643d5839f019a1ebc3d180ff0c8626d2016c4651115002e3dd8465083212e43df826b019e002c01a8083079e0104057804701a613f411c80730059020e3dd85c50c5a09ac00682a10f5219243c1878f100e1b8c4b586910bda1eac0308258801712e400580830f5202c407889bb07fe0462041c5c50c5a19243c1878f100e1b8c4b586910bda08543d5407b88ca12e40e1820f04aa05f40c888ab00cf08f426581f70c4d0166135887700b21eec0e1820f04aa05f40e581f3047901663df8059009a21dc20c862d0ab2019c2f681f112d6072403e87950fb227943d184fd01d605440b4818680cf1efc02c804d08ca09ac0e381d10c36188c0f68219006a099404e89bb019e100c301405990ee12e4135841108a601640e381d10c36188c0f6800d04321fdc3d582d3099a0e7c1b687ae80b3114c23284b90c5a17b40f8896b039201f43ca87d900b227943d184fd01d605443c384d280b3067443a89e50f45001603d84c30b16013c00087b100ae0d443df879d00ce1eec31680050a3601643d48895011602842de85c30f4613fc27e879b04c200fa03dc0a30f3a0d443df805700021ec4027858b000a043404187430e8a201c3ec810d0c5a25ac2f68603089a107c2d4851b00ce1eec03d846109fe170c57d40838952146c4f987a30106107c0f7825304be180c3d7840107fa110c1cf852f0f5613541098a7f0919020e1e4816e80f7043404184a90a36019c3dd83eb092a0f94381807a810712a428d862d048a1ff43a18797059625ac2f686030886113429a852f025e107c0dd84d909d216a4408400586a21efc2c5804f00021ec402b80670f760fac05087a3000a020c09e842a800b1714254851b0c5a0012051c3510f7e162c02780010f62015c3ce80670f7618b41f585bb0146146c2548a8b018a00163d48705002e0014307830f0c92040c3c786e30035) (ReplayFast.packedGroup 6 0xa050c2ef0005027e436800281370a5c0014093851a000a048c7530005023645d8002811715b400140898442000a03cc227000501ce2d0800280df08fc001406387a6000a02ec3d90005016e2b3800280af15a400140518ade000a023c553000500fe2a88002806f05cc00140358b46000a017c3cd0005008605480ad0f3900760018847038606bc030825502e60f9c15b8081134e097c06f8111102e0d6c20f401b88ca03ba00bc2cf00061ea400b879d0f56007c0df40178f7e0b3c00b87a900360bcc05c87aa8037000c05781b50f56006c13d81d701ce0e7c3d7831d00f210c200dc1b50f5609ac0df8003035e070c030831d068205ec39e81990016107c58f81ef0545005e001811b03861ea43d281e9117608c4402820f067e054404d4003816a1edc1678135002e1eec00182cf003a015c3d48011042200dc0d1862d09da279411d87830f121e34122875f0eae1d2c4b185c300361ed41e0851b04960fb200dc01d002e000c16780570f52004400d879d034600dc4f2878d0e961e3c37187bb042213b4316823b076e1e0c2a181bd0a36008413f87af123205b405b84591375008605a881b0346068429984430816011c09c8133134e28541aa401b8f76084401b80390345005e167813500060b3c00e80570f5200dc3dd8011042200bc3ce82910f5e0c340d189e50f1e1b8c19a80bf01a21e243ab8783100e18e401087b5059a006c00b855d02da16f428d846109fd00863dd8003059e015c3d48011042200dc14887af061a068c4f2878f0dc60cd405b8847016a206c0108a11028a01cc00681c9079e268c02d402f803a1eec00182cf00ae1ea40088211006e068c01c8134803b02d43db87ab0f7600d43d482cf006e068c00e8211019a04d200ec2cf0cba1e9401b81a30f7e27943c6874b003a06fc3da803703461efc27682cf0006092407f803a803b00d43d480370f7e068c4f2878f0dc6098c3ce802f0f4a06fc02882cf0006092407f85a705be007443581db001a0d8c0598822805f1eac01a87a9005e1eec01b81a309da27943c7878d0dc61d2c34882630f3a1e940df82cf0006092405a81a301fe093404f80d50f6a00ee2538a0c806b000c3d582cf03f600d43df839f0f5e08d431f831d14a20774031829502ba09b420f4035800600d41678129034602e401bc2cf0cba1efc01d80a100061eec01f81a700ae00dc3d4821102621ebc03781a6806f1eec01f80030076015c3d4821100ba163c0aa80030076015c3d481a309d213643dd803f00ba163c050829d0b7616f401b87af021a01ec1da40378f761c5404886df0cee1b843a5821103460e8c1d08811006e146c13e84a90119017605a87b700ba00fc3dd803b0142000c02b87a9042204c43d7806f8006015c0d1806f0b76022c545406f8006013614e827100f60a74026810d008a095c1b18093048d01760d387bb007e000c01d80570f520844050805d02aa068c28d808880bb068c27484d909aa00ec01f862d014202d400187bb0f6e015c3d4821100ba022403785a904a613fc17587ae8113068c27484d90c5a1eec2de871509fe1e44048406f816a1edc16681a30006022c545841f011201bc4dc40918422066c3f1403f802200ee3d58003034e00fc3d281bf021a0a7401d8045004e0394067807b00fa2a2c0ec809706c5009e086829d004e0134114826d048e02441b1404d804e050c064841e807f1efc0d38003053a02943d5832d073e1ebc1358003053a068c01f809d0192043402640a58f5206d407a407b853a0394067828100fa076403d824681431e74001806d853a031408683b4809b107c545826d009a08bc14c806d0485017628d81a2804f009c073806f00da01e404b841f009a003202dc847041607c40a7401b8b86006a02bc1fb05620a9c592404d8c820a52022c0ab014100ee02d82770c861904037841e805b01f40ec836280471e94057883300450086023814a803713cc1dd850f0c99000e0d1802f0006006c07b4003805e1eec2e2801b0f3a00043d88003015e008401687b7036a22043d5803b0f8a017201dc7bb0f061e2412287570076258430584a9032500ee01d84a90a360302016c02f0c5a1eec2e2801b023a1e72010c00300021ec4057802f0c5a1eec2e287a5008a1edc09287890eae00841558023830220543ff4021815e01143db80db0f76171446b87b5037e00841e180a31561008618e85a7015e055c1a18a2903f2060200dc0010f62000c3dd801b06a21efc2e2862d09da192c3c187890f1a09143ab874b0042036c3d5820d000a1e2c0b385630c16023c3db80b10f6a146c1f6402186a21efc00087b10006023c3db80f10059006e00180010f6202bc3288020800700043d887a9000600bc09d82f300361eec2e2821713ca13b43c787890dc61d5c02b892b0f3a1eac04780230612183447b82190ac2162c166804d08a60edc40d841280471eec4f2878f0dc61f9a00dc62d0f7600043d880dd02cd005e40387bb0a8a151c180851b0cce065431b4003816a1ea4017813b00021ec417987bb0b8a085c42b878f0dc61b44011879d0666000c3828017051603cc362830f0036164c1e28415085a0ad415982dd0525008e3dd88570f1e1b8c49587ab0f121d5c23f88470f0609143db85c500021ec408d80c501c61ed416680bd145a182c101860d0782)) (q (ReplayFast.packedGroup 6 0x1ebc0038a37034a0ea2007c0010ec217bc2f883e3111a003a008c5c909d211144f5400f84121fcc09886e109d21b5c37e83a3022d001e0618006801b000400187bf0f6a18b423c84a707c6146c3b085f10bde01b4276811e801700141a280030f52002c006879d0f6a021c06d400d80020024002834500061efc3ce87b501b618b4259803d08f2003c05b80bb01960cc41f1851b0ec222342f885ef001a1354091880b088a111c06b400d80020f8c24380fb001a11641db81e50e6611143e4400f8002082419b88e50dbe1f1c0dd81a90cee1e2413c8013049e19ca005c001001200143d4834500061efc3ce87b501b611e400582c10d3a1a8a005c34501b61e7400187b5007a12cc3df862d006e0434026829d0f5e0cc428d83a10016003426a8853010a04c4091880b0f1e0064100844703521b8c487400d804a0702005c001008e03d4049809b00a2107c1db8119024202dc38886e30fc1002609680058cba0004001800500121efc3da87ab0f4a27941288783048a1d7c1eb4009800a000c3d487b50f6e1eac3d28009000208240854009837e00dc03d806b008a009a002c7b700121ea400587ab037e1eac00187b50f7e03fc4f2878d0e96001406680d1017e08143328977094e146c5a1400b8606002400187bf0f6a2794276878d0e9600ea004c0090016030c07c87ae801703141c840098f52002c3df879d018e0022005c0350f520b0c3df87ab0c5a002c007839f0f5e030c006400f89aa027406486dd083e07f409b400b84d602dc022800b008e02243e38aeb00ad0036001802501f62194031800d083e04dc54f80ef022604f2006c0ad012e0d9a001c65d00060bca005c01100a5000e3df8001037a000c21d84b90252010c2ff80a080071efc07b8002801327943c786e3009d00164f2878f0dc604ba001c2f300061efc04787b700e60012003c0c5000e0c641da808305a1001601784b9161a027c06e80f28007000c00287bf0f3a005c01987aa800b000c3df87a9143e1e72001c7b7000200bc00180a9015e06d4002848b09aa02740648ae1083e1e7401187ab04a2042400487af0c660c4c458834a8013000405781b5000a02a418e81ad014d00162338068800700143df87a90022002402380030412003400587ae801b22943e387890c6619242dd8042801700240238007001a024420f40098022002c104800909aa0274064841f0036003601f832301861fa40214009808a00bc245862108ca0022005c045005e0a7400e84d5013a0324545841f007e019c00680510016003c0fe801b82621eba004c0b1008500163df800100361e743d487ab0f4a0014128802103ca000c4958209020e1b6436f82dd05c61b9433b804904f200c40804003808e00bc14e80f50172014423280c90b76000c24587af016e0022010c001005e011408480490dce0754495801d013a0324545841f007e010a00ec48b0c421194567811b00ce01bc20f401b8b4e00bc06e805f008a016401780e30916119c0774017815e256c44080a30149002e193812500a1001e19180c3008100060d183510f7e000421d4003812e051c06780e500590006167865d059e005c3df8003065a006c179862d0002005442380d5017a002c1f381c7000e17b42dd886f12d5002e05e8001005e12e400580d308ca222c12c401b802e007400040078166001c040400186a2008400187bf00020d1406d884701aa00ac2dd88a10f1e1b8c3f987af003602c2015c0ed068a036c135832d0166001c1f3808080030084001879d059e1efc1798037068a036c07687b5007a12cc00282cf0002035405e813300b607f41db8039009a1ebc45286e10dbe1b5c33b83a307420fec03a827c804b017407080fa80430d4400bc2cf0f7e005c3d582f300060c2c316802103fa033458680c5004a041436e86d90f8e13a426c88070f12288c0954025819a0e7c01387ae80430cb409981390f1e1b8c49587a5060602d406a80bd011a0184073808b050e0a3c0f581ff00960724006807100fa037c087874102b604fc24180e902060e4200bc7bf002e000c01081fd0f5604143e387891142288c2e482f30f8e1e2436c88070c5a284c0954021800618b43d5879d0056098c3e387890dc2232436c86e5018e03043da80b30b76193401080bd01821ed41818109004a0452015c003002e1eac05985bb005609d43d2402b81aa02f4045805d01ce03240608303005607fc1448055013202540df80c3012e03aa015c0d5017a022c02e80e7001a06fc061873c804305343d2401780061efc09980f5017a035401b805b00560bcc0fe87ab073e03343d780ab00f6009a001c2cf0f7e005c3d480a90636008407880d911c608644ca836f00ee01e45678003027603f4093413b81b21344093c00d0222065a001c127000504e6164800280c30184001406780ce000a00fc01f0005002e005800280d701ac00141378282000a032c065000504ce1398002825306ac00141258506000a08ec1370005046e15b800281eb05ac00140f382be000a077c56b000501a6034800280bf017c00140ed83c6000a073c3690005038e12e800281bb22bc00140d981da000a021c043000503560e180028183083c00140bd835e000a05cc171000502d611980028167086c00140b1963e000a040c081000502b61ed8002814f052400140a582f6) (q (ReplayFast.packedGroup 3 0x600080050012003400a87a50006078400784ed063618b43da801f094e1ebc28d8761011e001c09183a10bde1edc3a18445088e03c43f68995034a02944088175022200a440b84c301f9003e0048005015e054a006c135000a002400b879d0362000c3da84b3068a036c276807f000e1d0a005c11d0f7d002600487ab000a007c0df40098002002400585910f560944374879c80171e943d5800500ca06fa004c0030f69001e00083e30a3609143af863b15e2126a002c2f30cba1f0c32e87b700020024002834500060eac00587a9001a1efc3da80db0c5a11e425383e30a361d8444685f10bde004437e86ed001e) (ReplayFast.packedGroup 0 0x2cf05e60004006800b0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h43 h56 h58 h60 h63 h64 h92 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z866,Z1849,(R u128 (R u120 Z2900 120) 128)⟩,⟨(R u7 Z336 7),Z1000,Z2145,Z3373⟩,⟨Z496,Z1225,Z2366,Z3635⟩,⟨Z685,Z1536,Z2642,Z3868⟩⟩,⟨⟨(R u65 Z64 65),Z894,Z1905,(R u121 Z2942 121)⟩,⟨(R u71 Z370 71),Z1062,(R u43 Z2224 43),Z3437⟩,⟨(R Z567 u28 28),(R u121 Z1271 121),(R u63 (R u43 Z2394 43) 63),Z3696⟩,⟨Z758,(R u63 (R u31 Z1568 31) 63),(R u120 Z2685 120),Z3965⟩⟩,⟨⟨Z178,Z913,Z1957,(R u121 Z3149 121)⟩,⟨Z447,Z1123,(R (R Z2274 u107 107) u124 124),Z3515⟩,⟨(R Z596 u92 92),(R Z1339 u122 122),Z2488,Z3756⟩,⟨Z780,Z1728,Z2762,Z780⟩⟩,⟨⟨Z264,Z958,(R u57 (R u43 Z2076 43) 57),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨Z472,Z1193,Z2339,Z3569⟩,⟨(R Z649 u69 69),Z1493,(R Z2566 u58 58),Z3787⟩,⟨Z808,Z1765,(R u120 Z2795 120),Z808⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z875,Z1865,(R u57 Z2925 57)⟩,⟨(R u7 Z340 7),Z1019,(R Z2167 u122 122),Z3385⟩,⟨(R u43 Z503 43),Z1235,Z2372,Z3653⟩,⟨Z701,Z1540,Z2646,Z3876⟩⟩,⟨⟨(R u65 Z70 65),Z901,(R u37 Z1909 37),(R u121 Z3040 121)⟩,⟨(R u1 Z395 1),Z1076,(R u43 Z2230 43),Z3446⟩,⟨(R Z571 u28 28),(R u121 Z1279 121),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3712⟩,⟨Z765,(R u31 Z1574 31),Z2700,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z183,Z919,(R (R Z2034 u39 39) u56 56),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z453,Z1128,Z2299,Z3525⟩,⟨(R Z620 u5 5),(R u31 Z1358 31),(R u57 Z2499 57),Z3761⟩,⟨Z790,Z1749,Z2773,Z790⟩⟩,⟨⟨Z285,(R Z969 u67 67),(R u121 Z2109 121),Z3322⟩,⟨Z478,(R Z1205 u56 56),Z2343,Z3577⟩,⟨Z665,(R Z1497 u95 95),(R Z2589 u122 122),Z3816⟩,⟨(R u1 Z819 1),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z2799,(R u1 Z819 1)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z879,Z1869,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u7 Z344 7),Z1023,(R u43 Z2185 43),Z3395⟩,⟨Z522,(R u57 Z1245 57),Z2377,Z3660⟩,⟨(R u31 (R u7 Z713 7) 31),Z1545,Z2657,Z3880⟩⟩,⟨⟨Z155,Z905,(R u37 Z1915 37),(R u57 Z3111 57)⟩,⟨(R u65 Z418 65),(R Z1100 u30 30),Z2238,Z3488⟩,⟨Z576,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2458 u64 64),Z3718⟩,⟨Z771,(R u128 Z1647 128),(R u37 Z2712 37),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z187,Z926,(R u120 Z2054 120),(R u128 Z3198 128)⟩,⟨Z457,(R u71 Z1165 71),(R u101 Z2322 101),Z3534⟩,⟨Z629,(R (R Z1388 u92 92) u95 95),(R u121 Z2519 121),Z3773⟩,⟨Z797,Z1754,(R u120 Z2783 120),Z797⟩⟩,⟨⟨(R Z296 u69 69),Z977,Z2130,Z3327⟩,⟨Z482,Z1213,Z2348,Z3614⟩,⟨(R Z675 u30 30),Z1528,(R Z2593 u122 122),Z3824⟩,⟨(R u1 Z827 1),Z1837,(R u63 Z2824 63),(R u1 Z827 1)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z884,(R u101 Z1891 101),(R u121 Z2938 121)⟩,⟨(R u71 Z365 71),Z1054,(R (R u43 Z2194 43) u59 59),Z3427⟩,⟨(R (R Z545 u67 67) u107 107),Z1256,(R u63 Z2385 63),Z3668⟩,⟨(R u71 Z736 71),(R u63 (R u31 Z1560 31) 63),Z2677,Z3885⟩⟩,⟨⟨Z159,Z909,(R u101 Z1937 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z441,Z1107,Z2264,Z3509⟩,⟨Z583,Z1331,(R u128 Z2473 128),Z3724⟩,⟨Z775,Z1723,Z2748,(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨Z247,Z947,Z2064,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z462,(R Z1177 u95 95),Z2332,Z3563⟩,⟨Z637,(R (R Z1392 u92 92) u95 95),Z2541,Z3780⟩,⟨Z801,Z1758,(R u120 Z2791 120),Z801⟩⟩,⟨⟨(R u71 Z321 71),(R Z994 u28 28),(R Z2141 u58 58),Z3337⟩,⟨Z486,(R u120 Z1221 120),Z2359,Z3618⟩,⟨Z680,Z1532,(R Z2616 u59 59),Z3835⟩,⟨(R u65 Z849 65),Z1843,(R u120 Z2839 120),(R u65 Z849 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z868,Z1857,(R u120 Z2908 120)⟩,⟨(R u7 Z337 7),Z1006,Z2154,Z3375⟩,⟨(R u43 Z497 43),(R u120 Z1226 120),Z2367,Z3645⟩,⟨Z687,Z1537,Z2643,Z3873⟩⟩,⟨⟨(R u65 Z65 65),Z895,(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨Z386,Z1064,(R u43 Z2225 43),Z3439⟩,⟨Z568,(R u121 Z1274 121),(R u63 (R u43 Z2401 43) 63),Z3707⟩,⟨Z761,(R u63 (R u31 Z1569 31) 63),(R u120 Z2686 120),(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨Z180,Z914,Z2011,(R u121 Z3150 121)⟩,⟨Z450,Z1124,Z2276,Z3519⟩,⟨(R Z597 u92 92),(R (R Z1340 u92 92) u122 122),(R u57 Z2490 57),Z3758⟩,⟨Z785,Z1729,Z2770,Z785⟩⟩,⟨⟨(R Z269 u5 5),Z961,(R u57 (R u43 Z2080 43) 57),Z3317⟩,⟨Z473,Z1194,Z2340,Z3570⟩,⟨(R Z651 u69 69),(R Z1494 u95 95),(R Z2567 u58 58),Z3789⟩,⟨Z809,(R u43 Z1773 43),Z2796,Z809⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z876,Z1866,(R u57 Z2926 57)⟩,⟨(R u7 Z341 7),(R Z1020 u92 92),(R Z2168 u122 122),Z3386⟩,⟨(R u43 Z509 43),(R u57 Z1239 57),Z2373,Z3654⟩,⟨Z702,Z1542,Z2647,Z3877⟩⟩,⟨⟨(R u65 Z71 65),Z902,(R u37 Z1911 37),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨(R u1 Z401 1),(R Z1097 u30 30),(R u43 Z2232 43),Z3452⟩,⟨(R Z572 u28 28),(R u121 Z1280 121),Z2435,Z3713⟩,⟨Z768,Z1606,(R u37 Z2703 37),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z184,Z921,(R (R Z2035 u39 39) u56 56),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z454,(R u31 (R u7 Z1149 7) 31),(R u101 Z2310 101),Z3528⟩,⟨(R Z625 u5 5),(R (R Z1365 u28 28) u59 59),(R u57 Z2503 57),Z3762⟩,⟨Z791,Z1750,(R Z2776 u56 56),Z791⟩⟩,⟨⟨Z287,Z970,(R (R Z2112 u97 97) u107 107),Z3323⟩,⟨Z479,(R Z1206 u56 56),Z2344,Z3579⟩,⟨Z670,Z1498,Z2590,Z3820⟩,⟨(R u1 Z821 1),Z1818,Z2804,(R u1 Z821 1)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z880,Z1870,(R u121 Z2935 121)⟩,⟨Z360,(R Z1049 u5 5),(R u43 Z2188 43),Z3412⟩,⟨Z525,(R u57 Z1248 57),Z2379,Z3663⟩,⟨(R u31 (R u7 Z719 7) 31),Z1546,Z2663,Z3881⟩⟩,⟨⟨Z156,Z906,(R u101 Z1932 101),(R u57 Z3112 57)⟩,⟨(R u65 Z424 65),(R Z1101 u30 30),Z2241,Z3500⟩,⟨Z577,(R (R Z1312 u28 28) u58 58),(R Z2459 u64 64),Z3719⟩,⟨Z772,(R u128 Z1648 128),(R u37 Z2716 37),Z4105⟩⟩,⟨⟨(R Z188 u67 67),(R Z938 u3 3),(R u120 Z2056 120),(R u128 Z3199 128)⟩,⟨Z458,(R u71 Z1167 71),Z2325,Z3550⟩,⟨Z631,(R (R Z1389 u92 92) u95 95),(R u121 Z2523 121),Z3775⟩,⟨Z798,Z1755,Z2784,Z798⟩⟩,⟨⟨(R Z297 u69 69),Z980,Z2135,Z3328⟩,⟨Z483,(R u120 Z1215 120),Z2349,Z3615⟩,⟨(R Z676 u30 30),Z1529,Z2594,Z3825⟩,⟨(R u65 Z840 65),Z1839,(R (R Z2829 u39 39) u56 56),(R u65 Z840 65)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z887,(R u101 Z1892 101),(R u121 Z2939 121)⟩,⟨(R u71 Z366 71),Z1056,(R (R u43 Z2195 43) u59 59),Z3432⟩,⟨Z546,(R u121 Z1265 121),(R u63 (R u43 Z2388 43) 63),Z3670⟩,⟨(R u71 Z742 71),(R u63 (R u31 Z1562 31) 63),(R u120 Z2679 120),Z3886⟩⟩,⟨⟨Z160,Z910,(R u101 Z1938 101),(R u121 Z3136 121)⟩,⟨Z443,Z1109,Z2267,Z3510⟩,⟨(R Z593 u92 92),(R (R Z1336 u92 92) u122 122),(R u128 Z2477 128),Z3733⟩,⟨Z776,Z1724,Z2753,(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨Z259,Z948,(R u57 (R u43 Z2067 43) 57),(R u128 (R u120 Z3304 120) 128)⟩,⟨Z467,Z1182,Z2333,Z3564⟩,⟨Z638,(R Z1393 u95 95),(R Z2562 u58 58),Z3782⟩,⟨Z802,(R Z1760 u97 97),(R u120 Z2792 120),Z802⟩⟩,⟨⟨(R u71 Z330 71),(R Z995 u28 28),(R Z2142 u58 58),Z3339⟩,⟨Z488,Z1222,Z2361,Z3619⟩,⟨Z681,Z1533,(R Z2618 u59 59),Z3854⟩,⟨Z859,Z1844,(R (R Z2858 u103 103) u127 127),Z859⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z869,Z1858,(R u57 Z2923 57)⟩,⟨(R u7 Z338 7),(R Z1017 u92 92),(R Z2164 u122 122),Z3382⟩,⟨Z499,(R u120 Z1227 120),Z2368,Z3651⟩,⟨Z699,Z1538,Z2644,Z3874⟩⟩,⟨⟨(R u65 Z67 65),Z897,(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨Z387,Z1067,(R u43 Z2227 43),Z3443⟩,⟨(R Z569 u28 28),(R u121 Z1276 121),(R (R (R Z2429 u103 103) u107 107) u127 127),Z3708⟩,⟨Z762,(R u63 (R u31 Z1571 31) 63),Z2689,(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨Z181,Z916,Z2022,Z3158⟩,⟨Z451,Z1126,(R u37 Z2278 37),Z3521⟩,⟨(R Z598 u92 92),Z1341,(R u57 Z2493 57),Z3759⟩,⟨Z787,(R Z1734 u33 33),Z2771,Z787⟩⟩,⟨⟨(R Z270 u5 5),(R Z964 u67 67),(R u121 Z2096 121),Z3319⟩,⟨Z476,Z1196,Z2341,Z3572⟩,⟨Z652,(R Z1495 u95 95),Z2586,Z3791⟩,⟨Z811,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2797,Z811⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z877,Z1867,(R u57 Z2927 57)⟩,⟨(R u7 Z342 7),(R Z1021 u92 92),(R Z2169 u122 122),Z3388⟩,⟨(R Z514 u3 3),(R u57 Z1242 57),Z2374,Z3656⟩,⟨Z703,Z1543,Z2650,Z3878⟩⟩,⟨⟨Z87,Z903,(R u37 Z1912 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u1 Z404 1),(R Z1098 u30 30),Z2234,Z3458⟩,⟨Z573,Z1288,Z2437,Z3715⟩,⟨Z769,(R u31 Z1614 31),(R u37 Z2706 37),Z4050⟩⟩,⟨⟨Z185,Z922,(R u120 Z2049 120),(R (R Z3183 u30 30) u58 58)⟩,⟨Z455,(R u71 Z1158 71),(R u101 Z2311 101),Z3530⟩,⟨Z626,Z1381,(R Z2511 u33 33),Z3763⟩,⟨Z795,Z1752,(R u120 Z2780 120),Z795⟩⟩,⟨⟨Z290,Z973,Z2117,Z3324⟩,⟨Z480,Z1210,Z2345,Z3608⟩,⟨(R Z673 u30 30),(R Z1499 u95 95),(R Z2591 u122 122),Z3821⟩,⟨(R u1 Z823 1),Z1819,Z2806,(R u1 Z823 1)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z881,(R u37 Z1876 37),(R u121 Z2936 121)⟩,⟨(R u71 Z361 71),Z1050,(R (R u43 Z2191 43) u59 59),Z3424⟩,⟨Z531,(R u57 Z1250 57),Z2382,Z3665⟩,⟨(R u31 (R u7 Z722 7) 31),Z1551,(R u120 Z2674 120),Z3882⟩⟩,⟨⟨Z157,Z907,(R u101 Z1933 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z436,(R Z1102 u30 30),Z2260,Z3503⟩,⟨Z579,(R (R Z1313 u30 30) u58 58),(R Z2460 u64 64),Z3721⟩,⟨Z773,(R (R Z1653 u92 92) u95 95),(R u101 Z2736 101),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R Z189 u67 67),Z944,(R u120 Z2057 120),(R Z3209 u122 122)⟩,⟨Z459,(R u71 Z1171 71),Z2329,Z3555⟩,⟨Z632,(R (R Z1390 u92 92) u95 95),(R u121 Z2525 121),Z3776⟩,⟨Z799,Z1756,Z2786,Z799⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z991 u28 28),(R Z2138 u58 58),Z3333⟩,⟨Z484,(R u120 Z1217 120),Z2351,Z3616⟩,⟨(R Z678 u30 30),Z1530,Z2600,Z3830⟩,⟨(R u65 Z843 65),Z1840,(R u120 Z2833 120),(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z891,(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨(R u71 Z367 71),Z1058,(R (R u43 Z2196 43) u59 59),Z3433⟩,⟨Z547,(R u121 Z1268 121),(R u43 Z2389 43),Z3689⟩,⟨(R u71 Z749 71),(R u63 (R u31 Z1563 31) 63),(R u120 Z2680 120),(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨Z161,Z911,(R u101 Z1939 101),(R u121 Z3137 121)⟩,⟨Z444,Z1112,(R (R Z2270 u107 107) u124 124),Z3512⟩,⟨Z594,(R (R Z1337 u92 92) u122 122),(R u128 Z2480 128),Z3735⟩,⟨Z777,Z1726,Z2758,(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨Z261,Z950,(R u57 Z2070 57),(R u128 (R u120 Z3305 120) 128)⟩,⟨Z469,Z1183,Z2335,Z3566⟩,⟨Z644,Z1447,(R Z2563 u58 58),Z3783⟩,⟨Z803,(R Z1761 u97 97),(R u120 Z2793 120),Z803⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z996 u28 28),(R Z2143 u58 58),Z3353⟩,⟨Z491,(R u120 Z1223 120),Z2362,Z3620⟩,⟨Z682,Z1534,(R Z2620 u59 59),Z3861⟩,⟨Z864,Z1845,(R u128 (R u120 Z2887 120) 128),Z864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z873,Z1859,(R u57 Z2924 57)⟩,⟨(R u7 Z339 7),(R Z1018 u92 92),(R Z2166 u122 122),Z3384⟩,⟨(R u43 Z500 43),(R u120 Z1228 120),Z2370,Z3652⟩,⟨Z700,Z1539,Z2645,Z3875⟩⟩,⟨⟨(R u65 Z69 65),Z899,(R u37 Z1908 37),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z389 1),(R Z1072 u69 69),(R u43 Z2228 43),Z3445⟩,⟨(R Z570 u28 28),(R u121 Z1277 121),(R (R (R Z2433 u103 103) u107 107) u127 127),Z3710⟩,⟨Z764,(R u63 (R u31 Z1572 31) 63),(R u120 Z2692 120),(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨Z182,Z917,Z2029,(R (R Z3179 u58 58) u64 64)⟩,⟨Z452,Z1127,(R u37 Z2281 37),Z3524⟩,⟨Z599,(R u31 Z1353 31),(R u57 Z2497 57),Z3760⟩,⟨Z788,(R Z1737 u33 33),Z2772,Z788⟩⟩,⟨⟨(R Z272 u5 5),(R Z966 u67 67),(R u121 Z2100 121),Z3321⟩,⟨Z477,Z1199,Z2342,Z3574⟩,⟨Z663,(R Z1496 u95 95),(R Z2588 u122 122),Z3792⟩,⟨(R u1 Z814 1),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2798,(R u1 Z814 1)⟩⟩⟩,⟨⟨⟨Z35,Z878,Z1868,(R u57 Z2928 57)⟩,⟨(R u7 Z343 7),(R Z1022 u92 92),(R u43 Z2175 43),Z3390⟩,⟨Z520,(R u57 Z1244 57),Z2375,Z3658⟩,⟨Z704,Z1544,Z2651,Z3879⟩⟩,⟨⟨Z141,Z904,(R u37 Z1913 37),(R u57 Z3110 57)⟩,⟨(R u65 Z415 65),Z1099,Z2236,Z3469⟩,⟨Z574,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2456 u64 64),Z3716⟩,⟨Z770,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2710 37),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z186,Z924,(R u120 Z2051 120),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z456,(R u71 Z1161 71),(R u101 Z2320 101),Z3531⟩,⟨Z628,Z1387,(R u121 Z2516 121),Z3764⟩,⟨Z796,Z1753,(R u120 Z2781 120),Z796⟩⟩,⟨⟨Z293,Z974,Z2126,Z3325⟩,⟨Z481,(R u120 Z1212 120),Z2346,Z3613⟩,⟨Z674,Z1527,(R Z2592 u122 122),Z3823⟩,⟨(R u1 Z825 1),Z1831,(R u63 Z2817 63),(R u1 Z825 1)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z882,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2937 121)⟩,⟨(R u71 Z362 71),Z1051,(R (R u43 Z2193 43) u59 59),Z3425⟩,⟨(R (R Z541 u67 67) u107 107),(R u57 Z1251 57),(R u43 Z2383 43),Z3666⟩,⟨(R u71 Z733 71),(R u63 (R u31 Z1557 31) 63),Z2676,Z3883⟩⟩,⟨⟨Z158,Z908,(R u101 Z1936 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z440,Z1103,Z2262,Z3508⟩,⟨Z581,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2461 u64 64),Z3722⟩,⟨Z774,Z1712,(R u101 Z2742 101),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R Z190 u67 67),Z945,(R Z2059 u103 103),(R u63 (R u31 Z3231 31) 63)⟩,⟨Z460,(R u71 Z1174 71),Z2330,Z3557⟩,⟨Z635,(R Z1391 u92 92),(R u121 Z2529 121),Z3778⟩,⟨Z800,Z1757,(R u120 Z2790 120),Z800⟩⟩,⟨⟨(R u71 Z320 71),(R Z992 u28 28),(R Z2140 u58 58),Z3335⟩,⟨Z485,Z1219,Z2356,Z3617⟩,⟨Z679,Z1531,(R Z2615 u59 59),Z3833⟩,⟨(R u65 Z845 65),Z1842,(R u120 Z2836 120),(R u65 Z845 65)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z892,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2941 121)⟩,⟨(R u71 Z368 71),Z1060,Z2223,Z3434⟩,⟨Z551,(R u121 Z1270 121),(R u63 Z2392 63),Z3690⟩,⟨(R Z754 u95 95),(R u63 (R u31 Z1566 31) 63),Z2683,Z3964⟩⟩,⟨⟨(R Z163 u3 3),Z912,(R u101 Z1940 101),(R u121 Z3138 121)⟩,⟨Z446,Z1121,(R (R Z2272 u107 107) u124 124),Z3514⟩,⟨(R Z595 u92 92),(R (R Z1338 u92 92) u122 122),Z2483,Z3746⟩,⟨Z778,Z1727,Z2760,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z262,Z952,(R u57 Z2074 57),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z470,Z1184,Z2336,Z3568⟩,⟨(R Z647 u69 69),Z1490,(R Z2565 u58 58),Z3784⟩,⟨Z805,(R Z1763 u97 97),(R u120 Z2794 120),Z805⟩⟩,⟨⟨Z334,Z999,Z2144,Z3372⟩,⟨Z493,(R u120 Z1224 120),Z2365,Z3632⟩,⟨Z683,Z1535,Z2641,Z3866⟩,⟨Z865,Z1848,(R u128 (R u120 Z2899 120) 128),Z865⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
