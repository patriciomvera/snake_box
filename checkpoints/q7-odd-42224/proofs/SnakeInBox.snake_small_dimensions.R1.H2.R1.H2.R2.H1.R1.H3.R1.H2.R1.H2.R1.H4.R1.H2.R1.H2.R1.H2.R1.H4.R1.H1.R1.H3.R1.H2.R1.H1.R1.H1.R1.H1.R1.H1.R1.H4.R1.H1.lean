import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 57349) (lf 130303739076749) (lf 1585320401457348688) (lf 3318163)) (node (lf 5436088337) (lf 12617998506) (lf 139104396091597) (lf 15033171975)) (node (lf 50031738724379) (lf 128657491869900) (lf 17114800369) (lf 136350717116456)) (node (lf 29139809902627) (lf 136903762043081) (lf 3522851) (lf 15435874371))) (node (node (lf 4630814725) (lf 132503030849705) (lf 1062977070777794724) (lf 3457387)) (node (lf 46730922074131) (lf 4362559543) (lf 8892402629997261095088) (lf 98966247473176)) (node (lf 8117414157133615939732) (lf 778319) (lf 1135043461647171776) (lf 139649520484396)) (node (lf 30239724216359) (lf 104576584825608357357961242) (lf 3506485) (lf 15033172047))) (node (node (lf 40134926016521) (lf 103366442524836) (lf 136905372803303) (lf 3441021)) (node (lf 117110136348821) (lf 1613893) (lf 7986798647) (lf 92369446043676)) (node (lf 1318945) (lf 6107619411) (lf 3227913) (lf 109963377180726)) (node (lf 10920688686960707141640) (lf 68725718556749) (lf 3178821) (lf 138552693194836))) (node (node (lf 112711552966797) (lf 136901614297269) (lf 7449976939) (lf 11543085063)) (node (lf 10330320810210796666888) (lf 40136939708425) (lf 8523833435) (lf 139648446742556)) (node (lf 123705863938201) (lf 12618104422856248672326) (lf 3227927) (lf 139650460008506)) (node (lf 129205167038635) (lf 1826911) (lf 3391829) (lf 1966308)))) (node (node (node (lf 286739) (lf 401455) (lf 15101305041) (lf 3440993)) (node (lf 10805715081) (lf 103916399665309) (lf 139104127590573) (lf 15436144742)) (node (lf 120409073885339) (lf 7315529805) (lf 17114734785) (lf 100067101294636)) (node (lf 29140078338053) (lf 136903762026697) (lf 3424553) (lf 17046683715))) (node (node (lf 319495) (lf 3959857203) (lf 13208400242012188368934) (lf 3342703)) (node (lf 29139004497941) (lf 4362526767) (lf 1007699) (lf 10201096216)) (node (lf 1302559) (lf 1827023) (lf 3227907) (lf 12080242740)) (node (lf 100616656707747) (lf 122060556427418) (lf 3359035) (lf 1966287))) (node (node (lf 110511187435657) (lf 1499191) (lf 136905372803301) (lf 3359103)) (node (lf 1237015) (lf 11953868503918561476612) (lf 8121139304) (lf 105563585773596)) (node (lf 18143888220177) (lf 51132995624981) (lf 3244301) (lf 117659958689846)) (node (lf 92919941079177) (lf 123709890977949) (lf 3424585) (lf 126458199326806))) (node (node (lf 385031) (lf 101717107875993) (lf 16040943787) (lf 12214255623)) (node (lf 1261025489527668744) (lf 12101424440460528091144) (lf 208915598770268) (lf 102265856147496)) (node (lf 8265006124671490523280) (lf 103367511432038389123694614) (lf 3408153) (lf 123158187999296)) (node (lf 1053937981860438178) (lf 69825498701855) (lf 3359063) (lf 16108011622)))) (node (node (node (lf 872488965) (lf 16040452267) (lf 1876131) (lf 3539297)) (node (lf 3422724115) (lf 139100906021021) (lf 69826438324327) (lf 16644104312)) (node (lf 10478164982626875818004) (lf 7315628109) (lf 16980517089) (lf 116559775957036)) (node (lf 125906229436579) (lf 136904298930329) (lf 3309867) (lf 15302459464))) (node (node (lf 1368199) (lf 3691405331) (lf 1071984270166769830) (lf 3539315)) (node (lf 46732801155093) (lf 8523358239) (lf 8523817079) (lf 117657945423896)) (node (lf 253975) (lf 53331750363153) (lf 3326211) (lf 15302295604)) (node (lf 127005875298467) (lf 53332555816989) (lf 3350935) (lf 16913129596))) (node (node (lf 900803498022609030) (lf 11437512780695877238806) (lf 136904835899561) (lf 3506559)) (node (lf 84022336846697872777953286) (lf 125358017413317) (lf 16712016089) (lf 116558702215196)) (node (lf 53328528777233) (lf 12544200348022960848916) (lf 3244303) (lf 16107618358)) (node (lf 8560118005452542083208) (lf 123709890928845) (lf 3195211) (lf 139652339056726))) (node (node (lf 927837191354318982) (lf 101716973658265) (lf 68726792233005) (lf 1105987)) (node (lf 119307280507017) (lf 8560262142083443769540) (lf 8523800671) (lf 11274936360)) (node (lf 11208532131) (lf 118761685827734) (lf 3195163) (lf 136352327729216)) (node (lf 26941055082509) (lf 105785658223678075989245982) (lf 3490135) (lf 16644964472)))) (node (node (node (lf 1409392645) (lf 35737416605737) (lf 128658297356450) (lf 3506535)) (node (lf 82814444134824463330082835) (lf 139100905971885) (lf 13503584176538181550126) (lf 17046757502)) (node (lf 121506840682651) (lf 15906611405) (lf 16711950529) (lf 126455380754476)) (node (lf 125906229502117) (lf 1794139) (lf 3375413) (lf 138551887888456))) (node (node (lf 40133852209157) (lf 1387137825643986964) (lf 57731273269289) (lf 3219847)) (node (lf 83418980732527781374738436) (lf 175926222913568) (lf 8523800679) (lf 16107372568)) (node (lf 14966595743) (lf 8855446076609906966672) (lf 3482023) (lf 138550545711156)) (node (lf 26940786647049) (lf 53332555767837) (lf 3473729) (lf 15302557780))) (node (node (lf 9887797112474236461060) (lf 101167352037526) (lf 132506789159081) (lf 10469212167)) (node (lf 118209782210711) (lf 1035941177416278150) (lf 8389615723) (lf 126454307012636)) (node (lf 53330676293657) (lf 990910679573102740) (lf 3457297) (lf 15302344762)) (node (lf 58826892337187) (lf 121510330736797) (lf 3342667) (lf 136354475212896))) (node (node (lf 2214731785) (lf 7084382990303170461848) (lf 139104127639781) (lf 14227767303)) (node (lf 7969822186296669536392) (lf 745549) (lf 17114833145) (lf 123156577386536)) (node (lf 1368227) (lf 119311441764505) (lf 3522845) (lf 14227767363)) (node (lf 11068532859376786292772) (lf 9371954918371161129118) (lf 3490139) (lf 139654620758136))))) (node (node (node (node (lf 155653) (lf 8707709976289488486564) (lf 1585320401457348640) (lf 3342687)) (node (lf 5436219409) (lf 12617998490) (lf 139104396091565) (lf 15033491552)) (node (lf 10404224882845128286226) (lf 1679437) (lf 17114800353) (lf 138549740404776)) (node (lf 29140078338083) (lf 119311441666201) (lf 3326247) (lf 1966147))) (node (node (lf 1105927) (lf 132503030833321) (lf 1892455) (lf 3309933)) (node (lf 29139004465171) (lf 4362559535) (lf 1007735) (lf 100065759117336)) (node (lf 8117414157133615939724) (lf 909391) (lf 3162371) (lf 100067638165556)) (node (lf 56628003282983) (lf 14967087323) (lf 3522869) (lf 1867855))) (node (node (lf 40134926082057) (lf 103366442524820) (lf 132506789404841) (lf 3473789)) (node (lf 98966516727957) (lf 46734143692805) (lf 7986667575) (lf 94568469331996)) (node (lf 35736342749213) (lf 5839151123) (lf 3326217) (lf 12214460470)) (node (lf 10920940892388331929636) (lf 68725718556701) (lf 3227973) (lf 139652204838996))) (node (node (lf 253969) (lf 106115288719529) (lf 7315742763) (lf 11543830572)) (node (lf 1261025489527685140) (lf 57729796874309) (lf 2072701) (lf 94569274638376)) (node (lf 123705863938193) (lf 12618104422856248672278) (lf 3277079) (lf 109964048269376)) (node (lf 102816082649251) (lf 53332690034775) (lf 3424597) (lf 16644866168)))) (node (node (node (lf 9518817198302440767492) (lf 385067) (lf 8302034753247350751392) (lf 3473761)) (node (lf 11879456905) (lf 139100906021045) (lf 130307497500845) (lf 1966087)) (node (lf 119857371906203) (lf 6241755205) (lf 16980582641) (lf 11543273516)) (node (lf 99517145063587) (lf 119311307448473) (lf 3457321) (lf 116561655005256))) (node (node (lf 581639) (lf 3557187619) (lf 13208400238713586106406) (lf 3482023)) (node (lf 46731190542357) (lf 4362526751) (lf 1007667) (lf 109961363914776)) (node (lf 2214846487) (lf 1958095) (lf 3252619) (lf 116560312827956)) (node (lf 100617059377319) (lf 1810525) (lf 3244351) (lf 16643981391))) (node (node (lf 110512261177481) (lf 3691405335) (lf 132506789388489) (lf 3383707)) (node (lf 30238247673875) (lf 117111747322053) (lf 991350) (lf 10469531676)) (node (lf 35736342732825) (lf 1531274456545771588) (lf 3326221) (lf 123157516910646)) (node (lf 128104447402149) (lf 139103053766869) (lf 3457353) (lf 16107880534))) (node (node (lf 9961593105864873607174) (lf 136901614297257) (lf 1925291) (lf 12214919222)) (node (lf 101715094462613) (lf 12101532526851584983048) (lf 16980353213) (lf 105564391079976)) (node (lf 1335331) (lf 119311441649815) (lf 3424537) (lf 15302393920)) (node (lf 1417261) (lf 105784551419033653416149022) (lf 3408215) (lf 136354877866086)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 1925351) (lf 3359079)) (node (lf 1812127763) (lf 106115557138605) (lf 69826438291503) (lf 16912449543)) (node (lf 10478164982626875817996) (lf 7315496973) (lf 16980517057) (lf 117659287601196)) (node (lf 99517413531813) (lf 136903761928345) (lf 3391789) (lf 126457259802696))) (node (node (lf 1630343) (lf 1482805) (lf 1908841) (lf 3252619)) (node (lf 29139004465157) (lf 11732696716321784971294) (lf 8121147495) (lf 123155503644696)) (node (lf 6375596055) (lf 12396576851988690042896) (lf 3350935) (lf 126455917625396)) (node (lf 8486285992611741450374) (lf 68725718605909) (lf 3375425) (lf 17046683727))) (node (node (lf 1155085) (lf 101167352037526) (lf 128108474212521) (lf 3539327)) (node (lf 84023517546408279781031942) (lf 56630687899719) (lf 16711884985) (lf 117658213859356)) (node (lf 53330676293661) (lf 1531274456545656852) (lf 3260687) (lf 136351656640566)) (node (lf 8560118009301034123400) (lf 123709890928797) (lf 3244363) (lf 15302656096))) (node (node (lf 1187857) (lf 136901614280873) (lf 1639370194860736556) (lf 13422878792)) (node (lf 119309428007063) (lf 8560226109437932765320) (lf 8523735135) (lf 13892911144)) (node (lf 11476967587) (lf 123709622509781) (lf 3277083) (lf 138551351017536)) (node (lf 59926672416805) (lf 123710025195735) (lf 3539287) (lf 16913399932)))) (node (node (node (lf 2483134469) (lf 35737416605713) (lf 15638241477) (lf 3539303)) (node (lf 1220629) (lf 139100905971869) (lf 140203907735783) (lf 85772107743256)) (node (lf 86322065875085) (lf 8707854109071898083468) (lf 1144052860462039232) (lf 16107536428)) (node (lf 1026915284316102818) (lf 6376104027) (lf 3391797) (lf 139651399532616))) (node (node (lf 40134925950981) (lf 169328347742228) (lf 66527500509225) (lf 3375485)) (node (lf 99516339658901) (lf 565315) (lf 8523800663) (lf 136349643374616)) (node (lf 10671579287) (lf 5839167571) (lf 3514795) (lf 139650057355316)) (node (lf 57727649128485) (lf 68725987057741) (lf 3506497) (lf 126458065109076))) (node (node (lf 9887797121270329483268) (lf 12282282134) (lf 136904835670185) (lf 10470088732)) (node (lf 819742003801809030) (lf 1035945575865442438) (lf 8389615707) (lf 16107405340)) (node (lf 53330676293649) (lf 120960776315028) (lf 3358995) (lf 16107651130)) (node (lf 10994736881380318609451) (lf 139103053717661) (lf 3178833) (lf 138553498501216))) (node (node (lf 3288473609) (lf 9150449853405299277976) (lf 139104396091621) (lf 14228185172)) (node (lf 7969822190145161576584) (lf 876621) (lf 17114833137) (lf 15302197288)) (node (lf 1400995) (lf 123709622509769) (lf 3359011) (lf 14362001475)) (node (lf 11068532859376786292748) (lf 9371954918370892693662) (lf 3277149) (lf 139654889193596))))) (node (node (node (node (lf 155655) (lf 8707709976289488437388) (lf 1585320401457250336) (lf 3375457)) (node (lf 82209907429036952849055752) (lf 12550750362) (lf 132507057627309) (lf 1867783)) (node (lf 10404369013426501148690) (lf 5436448837) (lf 17114800321) (lf 139649252048936)) (node (lf 29140078370853) (lf 136903762043033) (lf 3375401) (lf 16643981379))) (node (node (lf 73735) (lf 132503030833297) (lf 61029942616135) (lf 3211631)) (node (lf 46732801122323) (lf 4362559519) (lf 974931) (lf 102264782405656)) (node (lf 8117414155484147122316) (lf 1712335) (lf 3187075) (lf 12080144436)) (node (lf 56628540153895) (lf 14832853147) (lf 3359031) (lf 1867983))) (node (node (lf 79791760605864921497911300) (lf 101167217803412) (lf 136904835915977) (lf 3506557)) (node (lf 116558702772373) (lf 46734412128261) (lf 2039929) (lf 98966515908636)) (node (lf 35736342749209) (lf 102157552558725185994768402) (lf 3178765) (lf 13893025846)) (node (lf 10920940892388331929608) (lf 105180088500219139439820828) (lf 3342661) (lf 123159664394326))) (node (node (lf 385041) (lf 106115288719513) (lf 13355992209000642732074) (lf 12080021511)) (node (lf 1261021641035644936) (lf 44535120437257) (lf 208915598884972) (lf 98967321215016)) (node (lf 8265006124671624773784) (lf 12618104419007622332438) (lf 3293463) (lf 116561118134336)) (node (lf 129205167055019) (lf 69825498701915) (lf 3490133) (lf 16913301628)))) (node (node (node (lf 1335431) (lf 909359) (lf 1892581) (lf 3490145)) (node (lf 14026940553) (lf 103916399599773) (lf 139104127393965) (lf 1966215)) (node (lf 1286173) (lf 7315497029) (lf 16980582625) (lf 109962706092076)) (node (lf 125905424130211) (lf 136903762026649) (lf 3522857) (lf 117661166649416))) (node (node (lf 1122439) (lf 3557187603) (lf 13208400242012120989734) (lf 3359091)) (node (lf 29138736029701) (lf 8523358263) (lf 679987) (lf 10201194520)) (node (lf 2080595991) (lf 1712209) (lf 3285391) (lf 117659824472116)) (node (lf 127005875314855) (lf 53332555817045) (lf 3277119) (lf 16644694136))) (node (node (lf 110512261243017) (lf 3691307031) (lf 132506789388457) (lf 3408255)) (node (lf 30238650343447) (lf 125908377215173) (lf 8121139304) (lf 109961632350236)) (node (lf 53328528777241) (lf 1531274456545771540) (lf 3162383) (lf 15302311990)) (node (lf 101716168335497) (lf 121510733455517) (lf 3539273) (lf 136353804124246))) (node (node (lf 1302673) (lf 136901614297241) (lf 1941613) (lf 12483354682)) (node (lf 119307280507029) (lf 12101532530700077023240) (lf 139104060407996) (lf 11274838056)) (node (lf 2617548835) (lf 122060287959238) (lf 3490073) (lf 126456722931776)) (node (lf 26941055131661) (lf 105785658228184424664121374) (lf 3424599) (lf 138553901154406)))) (node (node (node (lf 2483101701) (lf 35737416622125) (lf 1892515) (lf 3424615)) (node (lf 5570224147) (lf 139101174472885) (lf 13503516619794991923246) (lf 16912539772)) (node (lf 10478164982626875768844) (lf 14832771277) (lf 16712081633) (lf 123156845821996)) (node (lf 125905692598437) (lf 9150593986187843240136) (lf 3522861) (lf 16107765832))) (node (node (lf 1122313) (lf 169328347856932) (lf 66527500755017) (lf 3449251)) (node (lf 46732801187861) (lf 1581121) (lf 8121147479) (lf 15302066200)) (node (lf 778271) (lf 123709085556881) (lf 3416479) (lf 16107601972)) (node (lf 1384489) (lf 53332555767885) (lf 3408193) (lf 117661971955796))) (node (node (lf 24740152582149) (lf 12349530278) (lf 136905372803273) (lf 10200743943)) (node (lf 100615985504407) (lf 98530627489893313900199942) (lf 136904768684216) (lf 123155772080156)) (node (lf 35736342700049) (lf 119311307415701) (lf 3293455) (lf 138550679928886)) (node (lf 8560118009301034107016) (lf 123709890863261) (lf 3260747) (lf 126458870415456))) (node (node (lf 1140957193) (lf 136901614280857) (lf 132507057873125) (lf 1105999)) (node (lf 7969714099905612644488) (lf 8560262138234951729288) (lf 14093884496544902529118) (lf 116559507521576)) (node (lf 1351843) (lf 119311441764553) (lf 3391773) (lf 139650862661696)) (node (lf 59926672416781) (lf 140202833862871) (lf 3359067) (lf 17047617662)))) (node (node (node (lf 4630618117) (lf 35737416572945) (lf 130307766132933) (lf 3228009)) (node (lf 15944596496403) (lf 139100905906333) (lf 9372022478413690945710) (lf 92369177608216)) (node (lf 121506572230805) (lf 663631) (lf 1144052859925168320) (lf 136350985551916)) (node (lf 1368103) (lf 6376087579) (lf 3424565) (lf 14227767375))) (node (node (lf 22541666230281) (lf 103916265447573) (lf 1621353597059530792) (lf 3391869)) (node (lf 117108525703317) (lf 581699) (lf 8523800631) (lf 138548666662936)) (node (lf 14966579355) (lf 6107603027) (lf 3547567) (lf 102266795671606)) (node (lf 57727112224777) (lf 53332555702301) (lf 3522881) (lf 16107864148))) (node (node (lf 9887797121271134789636) (lf 101717107974313) (lf 8855486620552901755048) (lf 11274616839)) (node (lf 963857191877664902) (lf 1646665) (lf 8389615675) (lf 136349911810076)) (node (lf 88521357631641) (lf 118761551593620) (lf 3178773) (lf 136351925076026)) (node (lf 102816082665643) (lf 139103053652125) (lf 3342673) (lf 139653010145376))) (node (node (lf 5435957257) (lf 1531963) (lf 132507057823949) (lf 14362001415)) (node (lf 7969822190145161560200) (lf 12175328519692063703106) (lf 17114833121) (lf 126455112319016)) (node (lf 1351717) (lf 136904298930391) (lf 3424547) (lf 15033172035)) (node (lf 11068532857727317475340) (lf 1843297) (lf 3211615) (lf 11068532857727317475340))))) (node (node (node (node (lf 286727) (lf 1433647) (lf 1585320401323032608) (lf 3408225)) (node (lf 10805715085) (lf 103916399665325) (lf 139104127590605) (lf 1867911)) (node (lf 102815008792731) (lf 6241787981) (lf 17114734817) (lf 98967589650476)) (node (lf 29139809902597) (lf 136904298930389) (lf 3408169) (lf 16912449603))) (node (node (lf 188423) (lf 132503030800529) (lf 13208400242012188368966) (lf 3285391)) (node (lf 15944596496389) (lf 8523358267) (lf 974899) (lf 105563317338136)) (node (lf 8117414157133615890572) (lf 1695943) (lf 3195139) (lf 109963242962996)) (node (lf 88859811120685952419553286) (lf 14967070875) (lf 3473719) (lf 1966159))) (node (node (lf 92919001391241) (lf 103366241058964) (lf 136904835915945) (lf 3539325)) (node (lf 116560313385109) (lf 11953832472922519257092) (lf 8121139304) (lf 100066027552796)) (node (lf 53330676293663) (lf 1744981) (lf 3195149) (lf 116560447045686)) (node (lf 10920940892388331913224) (lf 123709890978005) (lf 3342663) (lf 15302574166))) (node (node (lf 253959) (lf 136902151184567) (lf 15906726059) (lf 12080701492)) (node (lf 1261025489527685128) (lf 57729259970569) (lf 208915598884956) (lf 100066832859176)) (node (lf 8265006124671624741008) (lf 12618104422856248573974) (lf 3375385) (lf 117660629778496)) (node (lf 129205167022243) (lf 69825498701911) (lf 3539285) (lf 17047519358)))) (node (node (node (lf 1327238) (lf 11745452199) (lf 1925349) (lf 3514795)) (node (lf 7674638256168252833928) (lf 139100906021037) (lf 1957999) (lf 16643981319)) (node (lf 85837127537679366701088780) (lf 5167947789) (lf 16980582593) (lf 11543371820)) (node (lf 99517413499043) (lf 136904298930377) (lf 3195179) (lf 123158724870216))) (node (node (lf 1237127) (lf 3691405347) (lf 128108608413863) (lf 3424627)) (node (lf 46730922074117) (lf 8523358255) (lf 1666398940255895602) (lf 116558433779736)) (node (lf 253979) (lf 53331750395977) (lf 3318163) (lf 123157382692916)) (node (lf 100617059360931) (lf 68725987057755) (lf 3309887) (lf 16912449615))) (node (node (lf 756688309946753158) (lf 7986405399) (lf 136904835899593) (lf 3441023)) (node (lf 47832447000599) (lf 125908377247941) (lf 991336) (lf 10469629980)) (node (lf 35736342732817) (lf 1531270608053633044) (lf 3211535) (lf 126456051843126)) (node (lf 8560118009301034123428) (lf 139103053766813) (lf 3162443) (lf 138552827412566))) (node (node (lf 1433759) (lf 136902151184565) (lf 68726792478765) (lf 12886007872)) (node (lf 101715631349911) (lf 110514274869385) (lf 2089087) (lf 109962437656616)) (node (lf 10699336765825203077155) (lf 122060287959190) (lf 3522841) (lf 16107700288)) (node (lf 59926672416811) (lf 105785658228184424395685918) (lf 3473751) (lf 139653412798566)))) (node (node (node (lf 4630585349) (lf 35737416622121) (lf 1925283) (lf 3457383)) (node (lf 3422773267) (lf 103915996946589) (lf 13503584176538449985582) (lf 17046683655)) (node (lf 88521223397525) (lf 14832738501) (lf 16712081601) (lf 15302230060)) (node (lf 125906229469349) (lf 8265118743802991411352) (lf 3178801) (lf 136352864600136))) (node (node (lf 22541666164741) (lf 169328347856916) (lf 66527500754985) (lf 3187075)) (node (lf 46732801122309) (lf 4362477601) (lf 8121147447) (lf 126454038577176)) (node (lf 10805829783) (lf 132505178546321) (lf 3449251) (lf 136351522422836)) (node (lf 57727112241161) (lf 68725987057749) (lf 3440961) (lf 123159530176596))) (node (node (lf 42333143965709) (lf 12349530262) (lf 136905372803241) (lf 10201653272)) (node (lf 118209782161559) (lf 127008023060679) (lf 8523849851) (lf 15302098972)) (node (lf 53328528744465) (lf 120960776315076) (lf 3326223) (lf 139650191573046)) (node (lf 1400875) (lf 139103053717709) (lf 3293515) (lf 16107962464))) (node (node (lf 5435957261) (lf 136901614182553) (lf 139104396091627) (lf 1695879)) (node (lf 7969822190145161576596) (lf 630851) (lf 17114710238) (lf 117659019165736)) (node (lf 11476983971) (lf 136903762043093) (lf 3440925) (lf 13422362691)) (node (lf 11068262641749675245580) (lf 140202699612375) (lf 3391835) (lf 138555109113976)))) (node (node (node (lf 2483200005) (lf 11215841098488869093392) (lf 128108474179749) (lf 3359083)) (node (lf 29138736029715) (lf 9298023808193998979228) (lf 16175177905) (lf 94568200896536)) (node (lf 121508719730837) (lf 647239) (lf 1144050660901912768) (lf 138550008840236)) (node (lf 30239321546787) (lf 6107586587) (lf 3473717) (lf 14362001487))) (node (node (lf 40133852274697) (lf 103915996881045) (lf 136904835916005) (lf 3416479)) (node (lf 117110136316053) (lf 680003) (lf 7986798679) (lf 139648178307096)) (node (lf 14966579351) (lf 5704933395) (lf 3178761) (lf 12214362166)) (node (lf 57727649128457) (lf 68725987057693) (lf 3547567) (lf 136353669906516))) (node (node (lf 95118293082253) (lf 101717107974297) (lf 1925227) (lf 11275395112)) (node (lf 1253401) (lf 44535120453701) (lf 8523833451) (lf 138548935098396)) (node (lf 88521223381137) (lf 1761367) (lf 3211543) (lf 138550948364346)) (node (lf 102815948431523) (lf 8265136760400524181660) (lf 3227987) (lf 15436906598))) (node (node (lf 3288604689) (lf 11585104749883086422042) (lf 132507057823917) (lf 14362402902)) (node (lf 1269787) (lf 1794253) (lf 17114833089) (lf 16107503656)) (node (lf 24741763391523) (lf 123709622509721) (lf 3506467) (lf 1867843)) (node (lf 11068532859376786243596) (lf 53332690051153) (lf 3277151) (lf 11068532859376786243596))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a2005c527001516a632585a890eb12cc442437f86fe21d2414c599103f192c41445d18092207a24ac2fd092a174431c862492ef036412b4901920208da49dc269127525d647f84e6929719bc4a5497380e225c6017803104a525be018802f04b522be14688ae92db11fc2104825851a20924b5c40105be0d824b4c47f032a1082313c0b502c9154e26b84e68673189c2a94315862a0ce240fc337103d259e14681e092cb0e9414141e183c20a024b1c40d0df5258619d834c92bf1d344aec40d0e9d1a26344800e92b710941b049598fd2255e20687e092ab10343f34953881a1ad2470c4b111c12546206876a84cb0994472494f830a1bea4a6c3f506d90f261e486c0886b253421d84350df9253637784370f2514961bf85249297222412a452587ea1492442c92f0ed517962f2888509d1252627384a90695251e449874c928b0cec1b2494384ae2506017800e927f10343a648b1808e21422cec8b11042167431a8641127b132c25184e6927709540d5807101aa095a49cc7d5126f10343e94935894e1294493416582ca08da499c40d0fd124c64588236925f10343b645ed9162132c11b84a302cb16740b284e6893b1034207849c88d311a40f443e386820f8c1b0405f80be057c09345c38c66170a2a0c6330a8114de20185370bd924b63f784c10ead24ae3e884c30ead24a621586130b09249e11b882d905a0d32492c3bf09cd17662ec82fc924702c42b64921850e091a48fc4d5123b115428e491b833a096a48cc26104ad245e07388d3057115b62b680e8922b1f9c20687ee92132424054856d8ada183c2d08236839b095c0e6825a92271a6440787e692230dd41ad490f86620bb2486c1ab04a9242e48288bd09cd242605480e8920f0a241204905876e0d32481c4a90699033606680cb0a552406256834c90ff15742c2458b90fe162a47fc8bd069923f6169842a8adf22142b6456b8c6a15aa29ec53d0add153e2a7806a91f720c407448f98182090a47bc44f0fcd14e629c858a91eb0ccc03585db0c6e1532479c80b038d162631a858891e3066412348ef8192095a476c50d0fb9202e4058588905f202c2e445d38ba60bf22f0c82f0bc123ae06b837091d306740e148e782b2038a472c0d704ad238e02180e891c312cc3f748df81ae2376134825691b702c41a748d98966133621a84cc8bf706a412a45d58bf614b617e852d0ba9235e0ce842a840b018410248d58c1e15b2469c80b0ad5234606b8258919f056442684e48bd302c411d455d8c9617a2085c3a50215148e03582b30aa6189c2d640b9801602e429186370ab9233625884ca87e70fcc1b64221844201c2463c65b118d232e20a800e91931b5c20686d8918f203c36b447788ee173e24083008a4b035c1b743a78a4a173c17e416989ae13920b2c6350c8101b60b2806d02d104f609e83a707f1231619d8362918702c411b84ad069d230626584b10fcd22fe21d84ce917b19042f1c6350bc522ee0ef8280917312ac27348af915a22ba45bc1d7050122d62e882fc91670a1c14145358572132c2da84a50a6a17841a748a3817a228a458c4a7099520964128280915f209c03848ad83ba0a02401c45b100522ae0e9817103a922a6416834e914f077c10148a585220a0a451c3db06b522860c681d0913f1bec44ec40d0df915d631f8574913721dc35a4899896a132a44bc22303a9217e0c9885e908708ec2cdc8430b35225616b8370908714d44214893896e132a448c3c309ba139a447c4a909cd21460e9885103a922361c484d4911719bc407876a911306a400748878062003a442c60f0c89220e00788818352096243fc5390b3d15e629e85788cc7198c407871690fb1cc4333880e90f7062c120456588b61352297c52f0ac914de29b860890f30cec1a74877881a1ada43ac3f506dd21ce20687328ae318e42b845938c7e164a438c68d001d21be348800e90db0eac1ad486b8cce003a434c6fb0cbe203a433c44f09a921962cb85b490c7198c007458f8c72163a430c6b50cae203a42fc2990481206640c857490bb1224276485b87260e2c3df48598cde003a336c66d001d215e3db87c30a061efa42ac39307061f32429c00f02ea091a18bc31705a121460b8800e909f01ac17e854f0c721742426c8150571212e2dd860d8c1e183220fc4d1083e0d72424c275108f0e3426a4845880618f631e863f0c0d210e2da82b89083066412046158c6a185241fc3b902a6100a41ec80d048919263258648907705ec00748398276036a41bc109075120d60d682549067193c1eac6350bd90f261ea83c90601168e29e85a29063166c417c63f0ad118b625784e70c5a192c31d482d8a761682415c3c309cd20a631684ae8a7f01ac022854d0c6e14fa413c107050520960ef800e8aaf017c102453380d614cc2ab4823877e100a410c1850469207e02f808e8a7714ec2f2481d845208da40dc3c707a20c0240cc63f0b69205e27388158b6a204e31f863c9023063c00746138c96184a2d2c64b0b49203e208800e901b0644007480b8c6a16da295c00b00d6149c31c854e8a53002c29585288b7b14f42de48098c7e1782403c00b05fa14a431985d2900b14dc2ce4531801614cc29845978c7e166a10fc06b043e153431b8596900709cc26a480182e6003a3ffc4c3019e0d923fec2cd06ad) (ReplayFast.packedGroup 6 0x27960cc896c93c702ac0a588e293af0cf41d989d709cd2786227838f12f5277e28c87d493bb098412249db9066063c43849d99026139a4ebc6410bc60d2a4e0c7a11381275646685d493a71034099c4110d1104ae095813308050d161a2881e93a3171416349cf8e9a104430e49cd84321ea24e5c2af0562213a336c759082219b24e4c46102d1271e2a786238302002a239c0d301cd0bf623982fd0c4526f64de87d2938b1a5c3c4884e93871a2c3c1884e93831a043be884e937f08740aa82b8937b104431545d58fc21f4c28387e6878b17541e249ad83320644431485d857e0aec1a5470b90ba26cc42745138e1e1984385884e8007000c3748703135a1bac28986fe935b1c0c37f84fb135926660aa84988ec31d840734987886e18da3d8c1c702da07123d4c15905711d864cc81c48007000c4d546a78f620c02001c9870006133c21b899c8b9f10343dd41578b9e055a0a4c03d029203a22e7c47b090e1ea418041578fc21e942e74003930e000c0ab464b8c62174a2cdc6390bd208ac11681870a21055e46681568a2314a44c844ff807a055407441578ec213ec3ad40038006055c35385130d7112260b8825482af0a9c0ab4299831e081418041578d7e13ec35c4003930e166c0018157119a14420abc8cd02ad0806013802501cd055e0ab84fe83ff05f412341578156026c0ac815704320a641004157857216d42c988c70536049c276824700a611b40be81ff02ad08061238157853213b40ab848909f61c6a0abc1990402049c36b4003930e2334001851102ae192c46a85bb09fe087415c4003800614464dc87f50a221f724dcc4fd09f61f5a14cc29905361b0a001c0030bce16f429e84cf09fe0564074830b837e0ae2001c30b00060a9427f430b8f6613ec3d3400389961294185834f096e12d41d684ff00061a5c27d868a80070564001856b0c1222fc4dc400382b2238c15180029377183420249b98546127419c85db0bfe0ccc1f78404863b0c74190840486170d34185834e93670afc15d834e8b37261c4d9859b016226e22cdc4ff137220742cd85a1007a055446a80e893731cec2e0c4fb0e69166e40e84cf099624d42d0843b094a12d425b88d50a760d3c185859b0546170415280028b831e8428887a68007217424e83390b82158c1638003006e034c072459b8452056449181bf0b3513fe27f877509f61dba27fc4ff0a261fd2244c4890e4126de0a2813301c526d619e839b069926ce4668986936312742a785c100160cfc1a6834f06160b1a4d7c323064213d2379c6f30601023617a82f1011a013a4d6c2a70e09261e4c389ab8fca104431049a9871e19ea4c3c98713490eb619e83ad06990c6e160831a934f120c27649a593421f8a4d1c4bb0f9911e623c84ec93431044437499f90ca08d24cec7bb133710343dc4999833a265e064825a906317a441888e2932b061438b485d804e0094072459b8b36207206cc0d906e10a7614e885c932706144214991855e0ac424c498f88921daa4c6c58d0a7a071c0e2817d033a091412c809b13170324072498982b2052c36a47458e8a0c024c3c50f09f2142c3ad876f054e1fd24c2c19d04a9260e2ae8566930305c40d9497f91de231206cc0d906520db24bdc26109a922d6227838109a920ce13082408d2b13d441983608caf0cc419786568cff0e0433dc44509a919ce20687ec8ce31fac32dc40d0fc5195e1f283e9109d192e01e815701d1032e20687ea81330cfc06580988c7f0cfc1a64639816208da31bc7ed081a1f92244c4ed09121f9a31ac57d05d518ce1df81530221155e14685568baf0c7c2eb852a8c6308ac11685288c5f130c4bd462b8d06003a310c695001d187e32b800e8c3b19ac00746178cf6003a307c67f001d180632d800e8bf31a1c00745f78d32003a2fac65f001d17c6339800e8bbf19dc18045d78cea003a2d8c023001d0c9e019800e863f19c400742db864e0b6a16cc32705b10b5618f82bd05a9160e2d885828a9716c42a545438b62150a17ec60105f901ae300806a868b18cc1a245cb8c6618722b0c6330ac116fe31c88b4801718e400545478c72151a24ec637093905be2df816e8b1b16fc2c645958b7e16522bdc6350af514fe31a853e8b9318d42e445558c7e15522acc60f0ab1160630785f08ab718ac2ad40858c5602122bfc62b0c2d15f631585ca88cb192c23243a18c960e822a6c64b0a9902663258098895f18c4257457b8c5e12ba232c61f08c9156e3108464874317d41d045598bf20e822aac5f707410d162ef834485fb175c17e416f8b0205ba2a8c57f02dd15362bd816e8a7f15f40b740998ab60262042c559010901ae2aa806a893b153403544998aa201aa24bc25d1069033601380cc892b0c8c24a4469804a14fa1e4c6f307910fe6191849881a3009c06841a78052069a1a2c2bf06890fc6191849686670c7419942c785760b1a1f7c32107e10fae19083ea87db0c841f642c985760b22022c02500890b5601582d486570c841f740d3804e034a192c32b09390c561928314809f00b40274051805a014206ec02f01b9036e01780da836700c40d9432986520fe21fdc32907f50846108846882170474085413d865204f241cc02f107125f648184e692f70cec067836286730ce403546278786189a4bcc3b709cd149e116822b030e)) (q (ReplayFast.packedGroup 6 0x1834278830788060c1c2024217843a085c0ac84bb097a129c11a85a111aa1834100831d056213c44c8849d080a15842ed833311c6010c04f8472934f1fdc38e89a70fe10bee25382f705f6002c0ed816e928310541ba894111292b4613584d4959b0a6c5664acf84c609520b6c16d04a12a6654c823a959b02ec5644acb88fa18c40528236883f02fc13a8849083e0912484c445130105360a689088f4b03241b346778cee203c3d24ac984be090a0b9c173048d2b1e1458242958b05e40d94ac384ba27da560c21b109d073601a80e70192073255fc219030a07e2137c26f04812af61db89ec957709cc43d4ab98f7202c435a4ab78f7a1cd435c8a170fad2ad625d872c91a309b44684ab390ba02940054ab1855a1d42557c74d055a1daa556c28d11750b2e16583d906ad2aae38e85030e412aa625184e4954f1a5c2818680954b1d5c281874a95471fe43ec85070fe12a863f38a9f8a021f82487c041121d2a762cb8813117208da54dc2b9047608d410e8991153302cc3184a9787121ff21a6c0b1069918fe050863e88f311e427684870e892a5616c8370841b083427a4a938e9a064430e4a9182f61872547c1730c392a36084828288cf119c1404a8b8672158c0694a898fce2a1e156874c90770dc44fd802f027a20ec14248bd878622f24fcc26113b725c446549b18176299a4b5c455111911f60c381810a5111d623e84750d4d17861dc80b50676249a191c0ab0bc10266050809881030edc26b84e70c7619244f4855d067612ec1f386410bc60d2c322860d12d6083446281310646009c201840101020c1447a4657936626c2240c31d0901067e1908656805300a40cf4299852e0a6234ac4bb0d29175e2d885d6938b0a344fc49c38f662712242c7a7138501f6242807c93af0a5c4ed423189b6275a04cc231013128a61358a28950b09ac41a4a838182185a540c0bb0c3d1eb63d6830085b700cc16d42d980660b6253fc2b90546056c24c4a7d82ee06ca2f0c3c30bc1162e2c582348173004c05c4a7b88921f9a2bfc1a5087215fa53cc5fb0bed29de2fd886e94eb0a040ef886e94e706a4437441b88360d5a538c02f00660dc2168c5fb0d1106360c68688811727ec16880d880a3022c0284a6f8662056c2034a6d866210120e8c5fb0c3d014602881d094d7135c27a4949924617e2444c8091026252218bc31706b921ae2fd886a80630954018888894d304dc06e461982a60ee430c4a4d949a0952533c2890485179605583c30bca0d32532c0ab078625d2531c28b14c30a9c3364a5f85160a0a524ca4904a9297628587d694b71fcc27c87f494b31f0428587bc94af295c28b850f0fe5295e3b7850b0ee5293e52787750a021dba52ac76b0a2e1f82529c8590a2e21c2528c55d1189186630c8402949f141428b87f4949b06a43074a4b8482091414480c48ebb1d7426a4a49835218823aec38f0a390a5614582950eba0a9c3b841cf82b2238a09dc13b01b900e6056803901d1022e0e7808b03a1291e1df88448c2b135c49245df85a612ec1f3861488ef1eb423b43e58bbe003a1d8c3b107ca100a522c0d706f20dc2521c3bf015217b2520c2d7070623aa498c5b50b2e24c24a6c2d7129928fe24d84f6890308242038403010604d424c4223835a09a412a40a3814608da102c3dd090213b203ec223040901e603e8079080913262598437886e132251ec37709a928ee1bb835a9473136423784e4943f0b84234488f8bfe0fba295c81310120edc447890483431244427419f8342067c29545a7846e287c273457f8982033c169857f06ca12b412885a7085515fe260857f0bdd28de0ac8a35876e100a519c37701b528c61d18328945f0284057800a945b02f41ac4a2189b60f8c51084e69457114426a4a29888e1352513c4e709ca0c441d785d2944b056c4274a23887e1352502c21d140915fe2bf842a9443204c2f548fb8152052c47d823a943f026c4364a1d8b2e286e11d8235015a18c250cc54f0932002c318809f046d285e1db882d816220b432386410b46178c480482d816222e42738639095220b246bc8d704b128562a78187030208b40054a1388b62232293c23b0a4e08da508c33b12170edc4854845908a139a31ec63d09cd283e31889908c3318643034a0d8ac2034217fc44109a90b4617f83a305a1282e04d835a941306c412d40db86e20db409f80da9097212c20244e1893a151402c44df89be1382503c33b06c128160ad82b889c313844274a03930a10a2418c0b110611866404834c8c2b109c30c86150b02193c1b084a913d1280619d834d06c220242f549ff90ca18e2474c53911d117860a5834d0bc2038a4fec1910481248e12e85fa86ab10841aa84d49017098427582428c1715f43054317862e0d6a0e2c80b038923ce47982b891ff0564491489181560f0c47f889093f70ddc1b648a984e627da113c20f044d08e605688a901d215a42cb88090472008446d48a9802a005c45449f991761882113c17703d10886113822093ef064c14382409187165c40488c2938f061c4e348a9915208e24fac111022a04bc02d85470a9d27ce05e835a8b4f15fc2d342d185a20d5a053c037014e03a24f8c25f04b108be1178231001527be166835c93db213427448bd89ce22f44b049eb8ad618224f4c4bb07ce13d24f3c5e101c9) (ReplayFast.packedGroup 6 0xb9c4e845c58b16053425385cf0b8a1ee22e7c4b3094e173c2e2c159016223fc26789310615162e0a6843f0e021dc43ec87bf087e129c2528159047202c434787ab0c7224d447f85a1100a0ed401e804311aa14ec2db834d11b60b1c2e281bb857208240988532829b10fc2c585ed0ed617b413d814d0fa606ec44ac8bf0f21143e29e80c901cd06ee25987df02b212d43f281bb07561f1c1ba88950a1e0d6a2f6c27b029a12cc2f6840d117e1e4a0ddc4a3094e139c32385bd0b461ea411a81bb099d17b625a84b3059a10343f687c906ea099c1ae83ab013617b213dc43f0fc610fc06f823304f610343f584c10ea625c4407416586ba0eac04d8164829b10fc0a6858b8e021bec259889c829b24cc0a6858b09661f7a2c5c43f0fc5053649988f7068e053414ec435099d0536271843f0ee21f643cb87eb008610e40a6858b0dba2b4c14e871c9267206c2068932887710ec3ca4915887e196a47bc81b11ee037c1198915126713ec3f0491586ea0b34133835d12170f6c06148f791ee12cc25a899f0f9123de21f875d8f9a12fc33844d192aa23820a6c4a7029910fe3ae80cb087e2a9426084d10fde14043f444d181961034550443f95da285c21f87b915da285c3ae843f081a2b9221fc43f12661d7450980df11ee242c26884470e9a0b6426080db15b1242e3ae88f7126628f456f48f7926610fc3ae8a2b06ee2ae23aec43f12661d7447b8505129523de3ae85030a02037c5768233156e2bb43ae8503087e24cc2808a13106a0b643eb8adb02b20ddc1b888f70a1f143c06485690136038a0e6c1cd03a9215e42b87ee8ebb2bb4065875d0f86146650b8518911b14043f9443f887e2234476c5010a061f5a446c43f019614663ee85150fe910fe446850115da146406588ed149e1bfc27183fd14aa05642538795008615b404d88f7087e1f8247bc4a305b22b6c4fd89df147523b6576888d0a0224cc27183fd14aa28f44ab8ada911b2bb4065875d142e1f0a3aec0cb0eba29ec3fa4857897e1f423aec0cb126628f448a45199266032c4858857068e223427185190a02140c52a4519911a138c3ee85190a2a23dc3ae488d95ce23b43fd4857898a032c42b888d089e2ba428187d295cf13e428187da921712942518ae70162242c576c0cb15da140452d4aed81962bae3fd850b14b52b9e4998ae715d6113c22a87e095d7138c1fe8933019622343e1850114a92b9e0658ae7111a113c57484f90fc92ba606587e695cf1f0c27c87c09237246c0e0458b830a08642c54ae58e8e13043dd4ae3826208242344ae186e200bc4074ab99572103456c450f8946129c2cb850e95bf1d3426187c695bb030c1ae4adb8fd212fc3e54ab989822ae256cc74f09861f2256ac75109821fa255cc4bf0e91253e4a789950dc524ce0658933154125ce556861c926725cc135881b0a021d44260893292e7206c281850109f225cc52ac0df04662adc3f94973819625cc5274a0b955a17d24b9c81b12e6140437f49739036140c4de881b0a021f840ac881b0a02134c27c80cb0946129c4b98237013627bc3f9840d05b21fa425f87cb14760db44efc3ab07c221124b9c1590946168440288d50c82296c27383ab152e1e5450588e2922b1f4425f8914924b128c4924965955a17da4afc3d304cd206e06589128cef19dc40d42218cee088214cc67705310c0633b8300927719dc49d492f8cee25ca457c677115d01c633b80709193032c4aa483b92de003a2d3c96507c90d3605888e68197032c464421787960f5c3d640cb869a085c25d84b901961f241bb837d0f761f54058883b0b4e1fb241dc4a50946242a2d3c4b90196142c3f440cb842e032c25d85a706fa2a1437b45a7950a169c10b80cb0976129425186f70df21c0c1bb86f50162242a2d3ca85019612c628586fe842f085c1a6c4bd0972257a10bc4b90196085c065834d088e10fc37d434d81962b444b142178dfa1f7c1358a2a81b31b744f3866c819712c441d80cb042e2952065c4b909620364065426786ea1ff206cc217097224bc1a684bb097213bc2d3851904ce10343e48377147a22d416c89fb01b20e8c20d45a7897a145c3a8450f9026169a1a6c4bb097a12e44648ab915aa1f243a787bb04ce1f7c45a89df0f260d3428787ec95ab266c2068ad51572232428c87d295ab02c4253823701622ae446484a50b4214ec482850f0fc92ae610b84b911090d361db804311de0d324f3caad10dd06c60d8886e842f12c410b883b897219c210bc217107624dc4f389ff8a2a1f824f3c40d1077085c25c883b0fa9267e20687c6933b12e4065483b8a2a1fa22c5c4a70b16071a1a6c4a50162279c1a64637864e20ea239c55307562a5a10bc159097612e406f84a708e618dc10b88c9057216d42cb823701362672464c4b9096219c210bc63708e6085c25d84b90962037c0dc88c9013619c44cec99d081a1f2451d87ba933b026c55c8a3b0f8d23260ac84a70ad918de10b84a70c6e06e447f4637894e27fc3d4447382b212941d584730c6e0d342f18609133d11ce0ac84a7015211ca31bc15907562b5425c8637133a0f6c4644ad5894613c6278884488e72b5411b421782b2085c2394ad78a161b6a56ac5a10c1a267e278840288e7129c4cf82b8842f11cc10b4ad38f7e1b741ed87f688e7056425382350b42))) (q (q (ReplayFast.packedGroup 6 0x1d7e153875e92672ab430b448389da120c28f4931854e1ba205bc0b7047524b60a384028363035c0d889f09257091448ac19110dd23fe1f3889e91ef02043f248e187ce227244fc153113d236e3e787c1106e1b7a468c7c7106e1b5a059c3e7016520de1f3883691931bdc04086f4892b0a4414687cf11421c7a106c20d092a13d2450c3e70f0e1a4c3d787c1114216cc2ae897e914308641f382b902b6095c04880c914a1196e3df80810cb5085e38e87f703c2085c4d340b382a608640c282b9108616d42dd80b30b2e183441084050c620cc44c8489f89ae291a44ec7370f7e20de19d885687f70f6c28f882709da0fec41b8476812306142cc80911041221610c84d709ce2114323815b0b46163448d8821132200ee01d86308b3b167436e8153016a0ee4153866d0e9e1fdc147871d10eb08644c9474f816a135c31384ad12e916762ce865b88621fda2cec68f0f0a1eac1db84d709ce19143068a6f0a22061438e82a7051a19b2288c4d7076e139c32385a3046a024611d8091045602dc288452592f6110428e44f182b2128c1db84f0891b21ec437436d8f8612ec3da43578bee12ec30741ad93461fe2065c01f156a1cea00fc1ad003e12cc1b687d511c2032c35b84c506ae12dc292874e86db007c25981ad098a0d5c06586b7096e1d3c1b6826901ae2204344436d803e12cc0d687df003e12cc0d6836d0f761fa437e84a5094e12343f683b70c46167432386410e32168c2f182350696133c0be82c1086625b2246c1ad003e13ec470436d803e12cc0d680cb0d6e13141ab837904c729c440741ad84c60db424680d7035a196c4b14857816a1862131c263003d196e246840d06da007c25b865b0e99104e20983008cb7007c5208894891b10342c5801e84cb22ac437401f8196123435d801f0cb60d5c3f584c104ca1d4a40dc71d13ce1b7232dc48d0cb51ff63fd84bd0ea9141625d87ca891b007c0658505091a059c0c6826509351d763fd84b90fd909663ee84bb0f8905363fd84bb0f9d007e0a6801f0ea61304338414d829a007c11c82588c47128c4bc42598a022b5211cc40d0829007e06582390d76007c134875d01ae29cc12c41ad835a09a412c437f84d2188a0b2c3db1459007e11c877101961aec0a687fd01ae215c1bf836b0fee032c35d80d70e021a3c3c287ab0946129c43a87e3030a206c38e84e70c8e16f42d1823702ca1efc313801f014a1b7423e88850cda2ab412d828d115a06ca442c2a3054a153c10e8a7e82cb0de4522816505b121d606586bb0946129c11a88050c82206c27345d1844a057c2e848578472196a1bfc37f0fb1206e1db87bf06f210fa3fec2390eb9017e146805e8c4725c449d437b8352228211cc14d091a188c11c837b0d7f035c13682568473188c35f826d04711afe06585010d71059625184a70ffa0b340b246238a022b6a2f6ca230ed510be1c2842e803f129c11b8235003e029431145cf875627ca246c14d0a02255a024c04900e105360a6848d093724b425c84bd0e9d12364aa84bd127d122e49584bd09761d22223c6bf097a1a8a221c0d706e22b44223845b05b110fe1d583bf06b602f436e414d829a1f8c4ce87f888630a44530442f91a210bc475437585b223aa1b9c37514790db60658952829b0db40a687df09721f9a0a6c36d029a0dec1b9836d0f8e12ec3f3437b81961ad21b9c38501ae13541b9837086eb29141b9c42f11a1017e02f88ae86db0534065840d02ce063411cc38501ae22d454a418d90ae12e425d87c882cf1afc25c86b6829b032c13686bf0972226a090c48d07ba13b2065c23906f612cc3ef823906f612cc09080cb087e059c1ab83f5029a037c11984a5094e0dd43f6836d0f7618e426785a1100a10cc29d864111b62aa4160846d031a10821b6c37306da0b640ddc2cd03750dd621f82390242032c27e816684c712dc49f42399192048420685070fc1059e47087f8824305341ba84b3096e04840b3874f04c60b420b3c375024212dc0b3412186ea12cc49c83750966048421887bb04721db2218c3750862254411cc4a5094e18e42d0853b11b620142db860d11aa05340da815911fe0d3426782b904720c74173807b15c510c6090899a87af04d42914375887e1f6409087bf103610fc50b87f706d713ec3f841ab879e0f743d6412186d606ac25981210916206a1b5c43f024206ac0a687eb09821d4c1318a7686af0d5c25984b50f910d5e3e684bf0fd506ae48a84b70242059e49f814d035a2b3a090c37b096622141bd84b3024204ce09987de82430dec25b893f1036255c24d814d0886059c0d68941086210343e981590242026c18b836b04b5059e1bd84b5133d04de1eb8300824b06ac0384121894e08dc2d088d5132e038a043c121024a04dc043816685970dd416542cf86e60b3c1ab414d829a0dec25987df029a105620a85f8829b206c1bd84b3029a1034245c5090fd10b3e1678300887705ac007437b887e1f8c21f89a084f70b3c2458420829b09ec259889f04f612d4259814d1036133c1bd850708750dee28387cb06f61fa22e2c40d05b1162e25a87c6876b13f428387f286f70dec4a641bb92be2b720a6c58b096624e42c588750b1605342e286f5094e12940ac8239016219743788639126a23fc26789310b420ed415c88d50a7601ec1a688db0376) (ReplayFast.packedGroup 6 0x185a059c0b3008209a411c80f104ca1dc214ec61311ad08e6059823884cb131c219876b06f6216211cc04102a309a44408858816708e405984cb0f561e1434787eb0f7e216c1bc87970aaa0b4c1f3812501920d9c2f5855d07aa204c302864f054e19b406886dd144a1fdc0b4855314d60abc18883af05620992068c2d307ce0d9c1ea864f02a60f9c169829d06cd015e1f382d300ae19442c0860d05620d9c1b0815113bd015e0a983e705a60e4c1b383e306c212a41a182b1055e27a406884910abe158c2b885bf067204141de8057060e044c2bc86108727054c1f3829d8aba181415883b102a20c1c157884f09be12444f442658922213c0ad8a6c84a70884455861681db057407640b3808209a40598125005e035426587f1009a11641108264824b237402040ed92e2049412940b380820d1c46f839480830104059829d071603b448c438b8d32277440687e6853b08e405987ef0e0a13243fc40b3853a1da41c580b30ee10e2e11c829d0eda10dc375438389ae25e214ec9bd00820a741c18701070a0e34153866d071625b21c1c29d00820e0c37a8379017e1bdc56483e7054e1ba414582890e06227c3604383853a0d1c1c98703119208e41c18435098d0e4e14e8041159a1b043ba86f707ce0cec30c809b15920a9c14586e8853b010411c829d098a0e141c683930aaa1d3c1f38a630f82135c3e189930da10e4e1c984ab0b3a0f9c3e180810fda1e6436f82d302a60ee429b89548f87097c2f0c9b114c116762558393070a097c3e7867d0ef61f243c683b70872154c31d86450f8e184c30682af0b3a1b4c0a98823080e067c2488a028b3b0e1405d89dd0322183a255c38b14c10a76020823909560a742f083e7119a1fdc3df84d7017e2b243e189930b391f0e1448a608bc312ac46685e08eeb1254020429d853a1efc05f829515910a7614e84c90f751d3e12f8243048202fc076861702e227c22f0c7cd06f21efa255c5e10956233404087f68957010412f84cb09551786020825f159a132c36e85e107ce0cec14a8243013618622f0c25f095723943e6449584be23921c5c25f0516090c12080ed13e205c44b14041899601043b887750ed202ce1c2838d0ece1d940408a568083132c11c80410e5e1f643ee87d50df209b41c28393071a1f143c787b705a610e405987db14c21be411486d501e6257a114c3c30e9d02ce3ec8a610df21f541c9878f08720e143e282d3071a1edc13686f901e6268c38a40418996010439b873b070a0e34396872b0e6a142c04087388083132c11c80b300821fe438287fb0fde09b41c28393071a1f443cd87c306760b4c21c83b707161b8424a866d09ba08a431644958e0a03cc4b28720871702d42f084ab142103ce10c818504ae0954064819d01e62512020c38b10b6092406f8041070a0e342aa86f50f761f043ce86790ef21e2c1f382d30872227c2ef86d1092200ec388893314c1051e26b83e70aa621145108645028e056c306884f065e1002020c85b0f7e1fdc3cb83790f9a0f9c44f86dd0082298201dc3e709ae08640c282b100760d841b384ad0686034411a8561100a1904513403b830a17cc2f585a30b1a204c41081c70076289a020c7eb06f21f3416983e70e0210e402089e70e3a08640c2825704aa03240ce836701e721fc0e140418fd60de43e687010872177c249849107ce1a3c3c287ab01e6279c38e8219030a221415883bb075e213c0ad804111e50e2e1a3838b070a25b41c58a61070a0e4c08c826d068e020445088db0e3e125445641198cfa1e7c3bd878d0f9e0edc08c855287171eac3c2868f0e021fdc04083b710aa154c3cb81198c8219142f1860d055e0ac453785110a9e12640c0818708fa2acc19f89048167132c05987f90a161fd2059c4cb016612c438040b389c6132c11c811907161674059838d14b102ce42d87ab0f0a1a3c3df879706f21f340598a6109c6085e38e828f042d167636e838d0da10e2e2ce826d070a27cc1c58a6093e70f9c19d885715ad0e2e36983b9016a24042da838b13470a3c503459d8dba054c1dc80b5054e19b448085b50c0e0ae420182190e3a16741f388548b3b0d1c1ca879701ae16744d149018b2e20244804119899608e44f9811914c2216c1488a2504da281a512c29107f60e522aac7cd071a1ed208cc9f3099608e41a38a250726215432d8a61047228b200cc0ff030a08642c9859703ee2afc11d801908da026c029811909d9014e0c2821907ce164c2cb81f7157e20840298313095608ac116812713d214c41d584910aaa1762516c99701e6281a2e8c6910ba128965308347072a28361368291140f0a0412a820f841e29f24f9c4cb04720e141bc83830f2e1efc2ce8a6101ae265a456caad115a06cc12a49df868628344c842bf857a0afc3bd83e706c12716512897e8ebf27143af49d189da11ec28f45d1915e174428f4997933a265a4e3c99b132d00ae013802b06cd0e2e369838b0e25269e14789a39176265a1c5c15312fd0a761c5829c8093094c1078280805b00b4024499d8522266e12d81770501265e12d8281041e06ca4c9c153148d25fe10c82b892db2324381496384be250a0a8c15114d9053e10e89908287050c0a78498929711f44a5495f8e2a2ab4315495587ce281a4a6c0270056251433e494b953208d249ac21d138d)) (q (ReplayFast.packedGroup 6 0x10401d897b00ae149428e844908aa0b64475876b027a1f1c1f386d7113e1f9209ec26d0bc1015e00c850b00ae1dba08cc0bf10160d6a02bc0190076015c53040b5935a20ca02bc963051605d4419403b803209b401d8057016a211c4c7851c81f315743d2829c816b00ec00c826d008217b401d80570ee61d9400c804101f202043b34057803200ec285876e807700641368041016a211c21980570a3a1104224896b05b2291401d86f10dda197438186f70dfa1bbc1f385df05a6227c2488493028e173c360403b85b229141368847086600ec39986650e4a1ca439c872d0e4e135c1f385df05a6124424989930d8a02f443681468077298408c803b00bf1f943d186850efe03d436b403b84da25c44238433017a092406f87e50fbe1e8c342877f0f22177c1698491092600ec0a387170756017a08cc2d9148a1f1a02bc01904da02d402086bf00ae288c1d8405784da211c02b844f0761015e285826d108e092422e811914c2037c13e813d0f2a1fa434587830f4e015c36d413d85220f6c0b2841d09d9046628587ca816b010400c826d023202d417f851c823302d400c804101f225b4020801904da135400c80b5123a010400c80b501f21474224873108921ee447b811881f309b426a88eb123a0b6205ac0190962006405a826d13b502d635f826d0a16298450687350a16138c05a825314b102d636987b502a602d443a89a30e2503ae2d185bd01d61b4a07ac61501df191c029c5bd0b46014a00cc4cb003219c2051c7c10146191c30a40eb8f3e19f43bd80528147168c2de879d0cf21de40294089827a0dba00cc0190fb210dc37c40538092252c11680a280930abc0a1814f0571006600c877109921baa00cc01914c100b648a87e2803300b400c809b017e02f402487ab0f0a1a3c38082170e6d006601680190082239402487cd01121fdc02989b111fe1b72048c2cd08960bc2029c8e50f9a1a3c3c287ab04fa092406f80530dba015c0ae40538e6e1c0447287cd01be0434048814102be04341f386910f0a0d1c457871d030a25fc2d985b50b6e157432485970b1229ac11a8053095a256a048c34701be03dc0648229035d0226020801911ca0124380827d005a0d1c07a40498032239426488990ded00b653080190122012404d801911ca23343e687bf07ce0cec0168acd0c321b72016c7bf07ce1c0434787850f561cdc44e86dd011200b205cc28b0481012600c80490123239426587bf0fee02043e640498032012404880ef0e6e0a541214091958e1cdc56384c90dc9012653082330032239402484cb11c21f32024c04909961efa024c0410032239446687ab0f0a1a3c38086910dba1f34148882707ce0124044c0c9118a17cc2ae85bd0112279c38e408992fe056c048404981f203dc024808900e100664458a61003202e43df825f0e6e1c0434787850f5603ac04d80bd042f1b744378153042e1fdc30a86470b7a168c15782b1057208ec11b821d1429085e39b809b10ea1c7414788ba824b27443f140eb81d6035c09241af87ce29ac39b87010f0a1b7410b85b30b6a16dc4f3855d0b2e16240d7871c84531934409843f0aa5085e36e873707ce1c0434787850f5629ac24889e70e3a04e431d86470aba168c2c681af9042014c256842506d103ae00c80b90f7e01040758125824a146a09cc2b1055e135c2a984e507760ebc4e282fc824b02e413e80190f7e1c0402080f581be03d436e8153024a16ec306813882bb1e5c4f787e282731f343df824902a60f9c34787850f56015c201879707560d6416687e2824b138c4bf821681eb0a441fd40ef899224c2075c42306e20b641b7835b06ba0e8c1778329027203d205cc4c910d102de041840480a708640c28821038e08ec115822d004a02e200cc88b14c2097c26587370e021a3c3c287ab003203ac04d8423005a1b740a98052805b1a3c3c287ab10de2ab438e802d133a1fda00cc0190dd610dc3b84053877221d438e89a70fee135c2a98a9d0c4e191c2da822d0b460abc1588a9b126a0ae2016c4d7076e139c32385bd030a25fc0ad85108033097c01683e70676049406480ef06c617cc2f5855d07aa168c302864f107e020426582a70fee1eac3c2868f0e021cdc36e866d08620a0414181d701fe00643cb85d10e3a061405b8052824b00b41f3825f068e0494265889d0db9049601683470846132c32d82a70cda02044cb87f680331eac3c2868f054e19b404087f70502075c452810906760b4c3f88955040a17ac1ea87ad0c9e259c00c871c805b00b43e384110c1d03c62078300805b00b412f80b389961cda016c0d7084600b426587010dba054c05a83b904520a9c48087f70cda16d44bf89a70e3900ce2088326805b00b421180d700de2b1412d402d8082108c1ba803301ae01041b880b3005900ce02080d701ea05740af8371006601c4059c327035e096a020c0b3008209a453c40b381660494020826904ca1a0c13480d501e20ef421a82210fad10d6455862a877b11443e943b18a161f821c9c3e70136185c2f882d310e2280428583b70c41094e1f3833b10ae1b6a092c12501e2035401780b3071a0104134839307621ef422b8252876309a42fd808110e2142c310439588ae1f821c9c38504d229321a1c73111a21ee2059c0b3008209a42fd862a84cb220431542398316) (q (ReplayFast.packedGroup 6 0x31e1d58124815b132c347401d815615a42b58575101216dc08a835305720abc4df801d061e08644fa40a580a621f2051c2ef00a61a8415386a5012b0a2c140817b0c3d0216139824280fb0984121405380a6222a03cc48709d9014e177835902ae014c3db82ad0e8e1ef403c807d0dea09ac4b8880f0f7101f60be82ad0e8e0a9c33681b50146061436887b90e220a3423f840d044a00be01789c680f31abc3db82330f820ab43a382a70cda0abc158879d0ef219e403e86f504d6243412b80c900f220142db86410f5218542a986d107560eec1d78087018e0212043ca39158102163ce86790e22087c1468073010e041c4974079855a1d1c35787b702b21e743bc8679143608d44c884ad00e624bc4bb87b507ce0d8c2f9855d0a7a181403c80e680fb0ac415687c109ae05643ce87790cf2028c02e85990b42201432488d50b6e190450281690aa604e44c883af08c215844f4807d01c6034c04a822d103d01f6056809f0c620d1202ec4d702b2286c11d8549132202b44df821d007a16cc2da85b9119e19244098553144e0eec51c846100ba13d41ff808480af061417e405382ae0d640ba80b1014a1e843be86810fb61f5c15682a705620abc3a5866d077a05f402986f904d6095c06480570e2a060c0c4882d078201f42b480e302aa0c4450c407d902628e41a1405784d6095c06480b100ae00d403e86d513120f0c0708a9d0ad101f6146896700fa0f2e546830080a705f434186810efa1e840c287d30e2a11fc1128052877b0ab43a580b10bd2168440288d50b6e0c440aa89bf10861be403d826b11de0382188c8050c82154c1e186d5076605a418882a70cda0abc15889c11472257a1d1c47f044b22bc1128556814b0d640ab8175142e0ab43aa80a50e060d361358a48814b0ac41568a170f5e1a4c05883a30dbe0ee448085b50ad20124052834c8747285c058815910ea0e8c38f40098cae002406983e710f20c1c16343a3942e1d7a1c9c03701d105d617786b30d7a0ab415886a302ea0dfe13581d082eb0edc2a986470b7a195435486ad0d3a28140ba43438b2e2a7411b83b30c9505d6288818702e9055e1ac84e314b2055c52e83588653116c568415786b20bbc1bf80b102b20a9c33682ad0562055c1488328814b1584052415785620ab41ac837f02b20a9c33680b105de055c194c393120216d42b4860705720ca4473834308050e4e1dc8ad682af0564058839310ea055c2b488e701920e5412b826b0961055e0588901075613b445284670212055a052c837077202921cac50b0ea10e4e090850b0e3504860908aad12ce229408483e486ff0d64177837b8a161ae21b8c611080d0d661ac88cd0f7d0d661ac82ef06e2132c3ec437186d2285c1b7c4cb0fed0da626586ba86b3132c3ec87bf054e19b41ac83ab07721b74148812486b30bbc26586bb0fb21efc05881590d1e24042da85690c0e0ac415c88e708060ab41a1c48107ce1584052c0d3045a0292194c0270cf20d3432a43278e4222ec2fb42ef8032244a14eca3d08ae147214ac2ad0ea9057e1f4892c814b02940af42698106101a132c277145504fe51d835d059a0b644fd8371027e28c2129c445062d08ae21c88fc803300644454229855a1c8a00cc019055a273a111c04105160a045478240842f1c6c0e9caad10e106be285873483532ab42fc417589ae0edc2738647055e168c24c8acb0a21059605d827514cd057e19f892680ef101c03b810e82b7063c453415188ee147a0a1c4cb0e01050620786f2826f0f2c09b413d89061c5a07dc4150fbd03b650586e281ab0ab43a540b7855a1d1a03fc07f016d03460c785f8817b0ab4373404d89961d4a023c2ad0ea5010615682a70e7900664898041003209a4023804d14560e544bd4047803209a4020804d14561dac0208019009a28a41348a2b008e1f4a02bc457112d011e00c8269009a01045158047072a211a023c01904d201340208a2b008e110c1a140478032015c023837f0031015e020801904d2013402b884708ae228c28e405780820064134804d0aca010400c804d04d225c40a1805701aa28ac486807102be03f43e382d104d20e4c0d487e108ae056a02bc269110501360268937009a1f643ea8683003213343c7813d0fa5013602b80bd0ee225443b9801900821db402686c90c2a0efc322860d01a20b6c3b383e70102100426687650ede0cb43b180910ed5034606b8150809b1db4337801904d201040a182db0ece03b426680d50ec60134040876502ba03443f040bd80ae006402088cd0fee050c3e683e7017a227c36e40bd8fee02043df80bd0d2209a407d80fd008e24ea07dc7f701021efc1f384d7028210fc422405780ae1dc44a880190eda13343b1866f027a1daa076c269099a1d8c02680fb02be03b202bc0190446015a068c04d01a10576166845305e9056e11081d281a31164110885080af0064134897100ae034446f813d0fc6053e44c87c681a3006402082d911d6053c26587ab0f0a1a3c3f587970dba034406488dc829f1f343c688d90f91050e13480d711d62204193413d84d20134229837b001d015e02b88c10fc5015e00c851f14c20a442268269121a25c44138071044222c2029c6d500770f0c02986470aa5006601d8057003209b402084d50a3a11243e940578076297400c403b8032) (ReplayFast.packedGroup 6 0x2ce4eb80b281e70e3c43340b58306029c36182890169035e37f87f30fd2135c3f0810500121ae434587a70f061cd41c8803b09aa1b6c219844f02c21e540c880f701fa032406b80350f960cec16989450bd617bc409857d02d2139c17683ab07820ecc19680f305fa102c23083e10d29064634587830f4e00ec36d809b10e2064438d8aad14c1064610c818504760954474859e820b04144ee87e1032221c2082c009020a1f844f08794820b002416e81cd01361ae405d810513fa18040ec8620820b002435c823f03c20a9c08241e18176026c36d81d989ae22f448c80d70f9507360e683910d690746409882a839b135428a845c83570e4451141a9935217c20c5c3911455054e0c585f882870f042df411d8766139a087c1e1079104163368833051602e628a87f2814b0cf43164095873e0cfc0824087842a021a040c1550a9d002600489bc809b0984419825502e218aa004c00909de0ad41a380a480130a9c33682b509de0bbc004808102a602e415680950286097402640c78eaa0974381409589de002404082b505de054c04a836f0516132c063817d0516091c04d8a5f01fe056415a81a90e3a086408787e30dba04744e841a9851629d20c4c60d0639025615a82ef012a1af205cc2a70cda05f405c836e82a70ab4153817d09de19b40a982610eaa0a2c123818902fa0a2c1238a5f0212047423c8a8883130d1c062415382fa0914120809b05160a1c14486bd0eaa1c7c4c486df12320ee406488e70ad215ac2ba85b7022a07c415c4081856a13bc1a3805302a606240a984ef056a0d1c02982ad0e460ac415780810e520bbc350800904d606a43724081856a13bc1a3805302a602040c4c8cd0e6d020627782b5068e014c0a982ad0e46002417786a103121b940be873102b2138c27782b50a3a114433383b70102154c396864712ee14f411081cc83130ab415882af0e5206a20a9c18902a6002415882af055a06ac466804d0f5609740d48700835709cc13082ad055e0ac43a186e7035305641db80810aa6191c32085bd0a7a178c4df87a90c7e06e402d80e6831313bc15a82ef0312054c15a84ef05de067e130815f855a1a8a0a9c00902fa057c0a982b509de0bbc0c4c8cd0d75054e004817d02a6057e0ac83b709ae0ab415782b10352091418e8a37080e026c1f3852b12ea16d42b4833f0f52239c041805a82a70edc271800902fa13bc15a82ef0102154c35886410c8a07742f1860d0d5629bc15686a313ba026c1d68a61076e154c322860d02be19042f186470af21ab432a817d04fa0914120809b0512241434d833f0c6604142b982af0671002627782b5068e00240a94151852e204412040ad92e220f2053c2871081016e0138a8a801313bc15a83470012014c02d80a705de0ab40a880ad0d4609cc0e8415189de0ad41a38009076e135c029805b014e05640a881a9080e067c0418188833f28dc1f383b702b2101c18e82b1055e0ab426b81ab09ce191c32085bd0a7a16542f187a90402217431f82191322153c2a0856101a6239c07380ab015e28bc022832f033e01dc23781d903f906ae153866d055a06ac0f286e30e1217ec43141e5850e27dc120818f0be906ae51b83e702b20ab41db84d709de0ad40d587130e12095c06481dd0e1a010c07389d90ad107761c0891e83570a9c336828704820664068415182a206a63038813070505461db84d702a2062627388150f5105461db8159080e0cb4156826104e61b9c153866d09de084c10c87090ea20a1c544844902a1060e36b81a90e2d05d610b86da82a306640a8415380b626aa0a8c47f0942080c0ee832481b302bc1c940ad8012014c02d80a705de1af434e83b7055a0a9c351866d04c209542a986470b7a02b434d81530572086434f80b3850e05d2056c28900fa20cc0b88a80814f0ab439182ef0d42029c135886a814f1ce41db84d70c7a1b9439c83b70aa6191c320853d0bc618fc05385bd137d029e51b83e7055e0ac415687290e4a199433389910a9e158406988e7087628ba004c0530166002415684cb009a097453b400985de016c1b480090286056410c836f076e21342a9400980122334380400982b202b415782b1055a0364055836f0c2a233429586410f5616d42b486070bc6012450280a713c6239c2e1856100110366265871d054e036202dc0a500b6054415682a70e9619b40abc28b02ad05d6062807c82af0524140407987ba01e20a8c05b119a1f6202dc0a514c6016c05282ad054e19b41408a91029309844198971100104f6384812592e61b1a076c0ed0d81028e55d88a910c5016e15380a500b60eac1dc84cb0cda1b7452f84ed0212054203bc01109c1016e02d80a302b202b415782b1054e0ab405284cb0ea619b452f80ff024a1c0410c807700e604f436e80ab021d04f61408691104e042428f8071040a07943d640778502297c07f815900ee043c36e81090a3e08143d681e710dd043e15c8819022101de3d5854f0f0a28bc0b5886e80b7016c1d589d10279016e0518159015a0abc15882a7055a029426587ab0ea619b438e81e114be120c07f83a503560f7c36e83030156055c380810f00b605242b4856b0aea182403b405b8a6612742ee85450666016c1b8410f81561eac0ac801d039d016e29e8579014e016c087415784ba217a092c25d0919))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c1a0836081e302b409187b90fca03c400c40f989e21d2a078c4f10fa502b628a8123008f12e44ac4019808e00644d040478fc6006600c84ef056a011c078812d04ca006402380ad01f2007c27782b505de143400c8047015a04b407c84ef056a03c40a08295003e13bc15a82ef04da211c20d83c707a2103c35341418032011c056812d01f213bc15a80f102f202f400f84ef056a0bbc136884708360f1c1e8814082f3006402380ad025a03e40bc801f09de0ad417781918a2a2ac20bcc0f9003e13bc15a82ef01e209b428a8847083603be34587830f4e135c0774167803e08640c28929038503e627782b501f20bbc0afc5150e69051e2fd8870825b011c15a8aaf04da09540bc85f881df0eac1e984e701de1b6a07cc4ef097212f4065873303221c8a056c04701f202b2091c0090f7103e600f800909de0ad417785150f7902b600c80ad0e5503c61c2839101960bba023c019008e1a741bf815e808f03e402386a112a6195435486ad02461acc07a869b003e002435786b5025a1aac54b83d9079a03c2096c01f02461ad435b82dd05b21acc35686a90caa046457086b08247145435c404789a6011a08cc2af08720b4c2ef811909220eec0a3411985a6177c0ad84911396243c4178a04808f011c07cc37b0d79011e35086b5003e002435783870d660ddc35883e7055a1a8c32a86a90d5a03d434d83890d560a9c352804704aa1a7c0ce8219030a21dc21c82d3038603e42c24047851a2a3412b896702760c041ec806114d2048a00cc01902321aec12f8046823309d40cf402d83b20a5200cc02d0232006405f82ad1526091208cc233015a006405b402d82be006611980ad02ce00b40b3812d046602b427782b5035606b4286801904060e3408c42038f7608541b641ad846602b4096816703561f043f680bf10920e3420f8252835713bc15a84b905de14343e0841f0fc9059e12a81790c3d04b611980ad056a138c0d6812d005a13bc28a80190976059c0d58524825b138c27782b5025a14720d5c3850aa904b60d6812d09c608cc05684ef056a080c0d587bf017e24aa0d5c1ab083e1eea101c1ad025a08cc05687e30722080c05f87df13520c5a101c9f90f7506b644d812d846602b427782b509722184177812d0a2a00b63df80bf005a0912096c861046602b44b8812d107a1f82096c0bf0c2e10443dc40ad89de081425c84bd015a1cdc0d686ba815b081425e84bb097213bc05681af0442080c2858216815b081425e84b909de02b435087350e46032c399826d025902b610284bd015a088613a82610d4502b610284bd097612e42778203042e059c220851512f602b41c2899e815b129425186bd0d660edc4ba809b015a1ad20b3c167031a0e144bd845506e9085e35c87cb0fd208561c2842f12f5081600489a48407111c3a9849b09161d44096c38505fd024e096809300b5064e0c9824683e311ac0bd841883cb097443d894283c3064c49041d9855a088a0d8c13b1412221c12d415782ae29820d6c75304be06b20d5c1ab0a3906b60ec81ad03621faa0ecc9f911ca06320e9c2c506a501d619e8558804b009403a419184da0dca0a3c4bb028d062e2c782fa82cb0ddc31b415b875e288203bc4bf045501d603a807682430a440904105850e056a072c01f099502c623d8474806f052c05580e2802f26dc4da870a8013002401b8165002e0ab44ae401784d62a1416840098012145400b803700121e541c783291561005e01b801704d62ac200bc00902ca00dc22881cd0316064405882ad055e1a2c3d387830ea21f2c19d82d304ae03241b285f30bd6168c29e88c30c72039407180170209062e01b818b04ee09ac0af418b801205940c580368323002428a80090a1a00dc0b28451001206441be8ad1156106460c88ab080a31144139819700a106463e5833b006e09ac0c88165054e19b43f9873501ee135c53286da839b0df426a4191806e06440b280090317062c35c419184ee09cc350416593fe00220b0c38f065102060a28080806f00242868036820b18c408140d7829602ac06b882a806f00dc28a8008820705144cc403792ae00da068c1d30db500760a583c3003a278a059c6d7052e03444194097855a24fa01dc73102ca1b5a01bc7f30dfe02cc34587a70f061fa40828735055a1d4413686b909ae00241fe82af0562025c1e083b3006e087415b8991139614cc2e184910c06058405884d7047620c42cc85a10c92235429d84f507d621e406c82c6806f025c1d982b1055e135c01d810302aa26442998603006e05860c3818108fa18c450c833f105100de05884d700120ff411d85990b42167c2d1864911aa14e427a83eb067612bc31880371316246a081c2b1055e02c415c88430b6a16dc0c381810b2e15ac27f8a188077025c1e0849109e600ea04bc0b109ae139c54e86470b6a168c4df859a80770ac415782a7016200ec26b816102aa272c2a783b3067a15c4273863b0c8e0e842d18103012e18e20b0c2b9108616d40c38342820b098455840fd88720b52059cab101661bfa06bc56f01c502ce3f480d700121fcc05987350fc203cc3ca80430f4e1a2c3c180b104ae032407285690ad6165c46185b7046e0b0c4df8a0e8167135c53080df068e02cc38d82190fc227843ca843900862634323882b0db603de14489fd10e1) (ReplayFast.packedGroup 6 0x1b6c3d38048815302a443a40b58a1609ac12b813b05060a3c38d402d89c609cc0ab802c811313bc0ab8a5f03b220e428684d3011102c609083db0522229427682810276119c113825a814f002427782b50e561434029408b855a055c1ca4077832e09744834057814214c201cc4e9005711c423785d8803b00744d087e3003b0074015834d052900ae00e808b0e0600ac20684ef0eba00243e0803186ee098a015c019003a00ac04587db0ce61f3c1f384ef029a1e6402181590d261e1c3d782d3087215fc0d585df0fe61d54196832f0662123c248844902b2272c1cc83e3016217cc250853d0b1a084c3b0402f95a20a52015c0b9003b022c00c801d01de00ac06f802f014e0ad4017845109de122c0c480d502b200c4114819704e61474122809b06aa11b424f81d5006a03a42b4881309d20efc0cf4031836a0d1c15682b1055e1d0439f86690e92257426b815907ce21141d783bb05a600e4248805713d100be1358030805703bc00e808b003201dc53080df005600bc053c5c5146500be07b802b84c60d1c206802b0dfe11244bd802f0dc900ae1a3802f055e0ac408c815909de06340c480a702460f9c01580b50e4a1c9c399804301d502d64bd80b508921b6a091c72d016a1b4a053c10d014d04663978217016a029a03bc0ef003a022c00c8a6100ee0ddc07bc4ef0916062415682b1055e1b9c3a0873f0cd21d243a5804302b22574075c3e705a610e40d681ab0bbe0cbc19881a080ef01dc1bb8347081a00be15782b1003e062426b802f0cba1bb437786f90dee1bf40ac83e705a621140ad83bb0072124427a80578ca6193432885bd102618343d48a39041900e62e9884f0b8600fc19884050c22182429e85c900720b24174402f803e03ac07b818909ae04640ac802f07ce00ac42283bb075e048c3bb8793013e191c329816913d2124402b813910ca0172091c4d702b20f9c42283af0776007c015804302460af415d82bf0f0217bc21c863482470f9c00f84d7013e04b43238653038d00be15782b1003e09243c6877b0cfa073c02e817d030a1c4c3e5802f0745046600f81890d021df43c787c50faa027c021843905a617342f9861b0c8e0bac0b48553061a048c1e28461084d03de36081190d9903ae00f8189021a059407b88ff0c2a1bdc075864681ef1a043c786f90093010c0244077881a0ddc277818d031201dc086821702b202d433287250e4e1b943968733008610e41f382d30bbe06b40d58491065e081205ac26102f101de1bb80a70d8a1b0405a821900ed029e4c48141014d01de4c480f7057203242d9891904b6184c393872d0e66067403b414191fe185437b878d0e5a191c021850f1231029e39786f904c2246405380c90e2a086407bc9890572245c2da804310261e3c30a86cc81df022c00e80ef070e1144568819081b70e1c06d40ef94c203dc00e808b081a0e1c28a801905b21bfc3f487950f4e1e0c34580ef008610e40a087cb05a601240ba81850432059c0d181c282830fcc20782ce805f0a3401740f7803a022c07b8141070e1144568822882830e1c1398a2a81ef29840c8801d0116145439a83870a2a09844bd84330dfe261400c80f700861e5207bc261014e03dc38d814b0432071415c401d89de0ad40a0801d0443007c029401d8282022c00c801d04421cac53080df04e6065c5254221801212e420684f10fa900760a0808b0032007453042178e5e1b54130828913fa18aa00ec2ad003a1e2c39587b70dea1d1c02182611232056405380c90e22086448b401d855a002425c801d12b902d613080b4803b002427886810f421e3c39786f9003a013414486d48283022c00c814114c1073628a81cc808f011c00441418282061e28a8216813f16f42d189bf1322286c23e809f0a4d01260a580a911f615b407481870091085e00f8180842b02dc0e6c009097a1d420a0c2ad028214543a8414189de0504228826b150a14540e6818d030300243de41418282145437f41418282145407bc7350db6098407b41418a2a1ef43d387950d160072078c72b01960022045c7e501e213bc15a8181055a1d3404586fb04d627fc14e408b811603c400c8181055a1e443d1877f0d0a0d7c00f84ef13fe1f4c02f80f5054e0ac4157866d039e01740a08994839f056402185a1100a23542db81cf01ce26fc04f805a8303022c277818115121e4400c87c70df61e8c3bf868509ae007c13589ff0fa605641f3884505620abc1dd83af106a095c3ef80c905a60d9c2f985eb0aba16f440986050f52021c106c07f043d062626b89af0f4219440ac8188840b0cc44e541818116135c00c801f0d0a1dfc3d187910f8e27fc3e9815901ea04b41f3884505620abc1dd83af040a01740c3818114322814198884a840b0f9c26b801f0b3220143248641038f27a44e4820c809315ac31885b70091070e47981c7020628742c3402b8402260c01541198da61b5432c86cb0d9e046436c408b8fca1cc407881c309de2a2415a89ff0115070e0e186fb09de252454442039246003a0e1c7910032010c3e389ff0fa605641f382ad0e9a246406480e7122e15ac10c86090e2e208c05941ad87c60ebc29b41ab880a182c176419f855a01043638179851223e20b2c77b11fe1df20a0caad02c9022e1bb808b0a4a0b62045c377011504b625c81188247)) (q (ReplayFast.packedGroup 6 0x13bc0c68009006203ac286804f047220ca018c4ef031a002400e802d04d6284c2fd802f02c200c4027805300f900b60168033003a0e24017894104c60a9c023866c8067007401683890032037c15a8033008209e433d801d005a006406f80a90083006402080df054e19b401781b105050106017801901be0a9c33682830276271a019c01d005a0e24017801901be00cc04b801901be007401682db009200bc1c48033008101261c4809e808300bc020804783e20a02019c261106625ec12a8049121100b6019802d056a017c02380890115017e016850b0429011e00e8047005a098428588b50cfe1ee400484b90fd1011e016803309de013c0ab806e80671434016c033003a00b404687e4806700740168047006601744a08033005a011c02e807f00bd02361c0826280ff00741c082cb14e200bc153866d151a0c0420b800e80bf01fc02f86fa80ff006402380df0066007401684ef00ba0e04061813e80bf011c01987d300be1cc202ec019056a022c004801f01dd00ce023801d005a0e0400c80df09de0ad405a805d146600cc00e802d056a13bc1c08047016a2a1a02ec4ef003200740168381008e0ad405a80f3016d011e00e802d0032037c023805d13fe0e040dd405d808e061c0af4047803a00b41c0801901be011c02e844505ae25ec06d405d803a00b4023807f00ba2a1a03fc267081e19da02ec261005e0a9c12a866d041e0a02023c047003a0ab43a389e10f7100b6016808d00ba006406f801d009e01fc3f2408d8032037c00e805d005a013c046807f871201fa046c6fb00ba135c00e802d009e0e2400c87310fa61f1c343815900be0a9c1f3866d108a0eac1ad800f01362ab443a871680ff113c1668091011900b6016840d13fd00b6016801d071e006406f82db013e27fa016c5150059017600e84ef056a01741c4807f016a025c15a84ef003a01741c4807f016a006406f80a6816b098448f407f80fe103420a807f8032037c00e802f00fe0174054c389014f0b6c543809f889e0b34046407f906609844d482550092260202ec4ef00ba01be2458009016d0176017883304c209540b8861709de0d5c00440538f6a2a0c05c404980de037448c402f803a006406f82b5013e00bc02983810092200c04484eb011628ec53082910185012600e802f013e0ad403f80890092022a029c02f013e0074029807f009e01745434053803a014c017809f06520e24531804e80a700bc00e80530093012402ec4eb152d01260178049014e08a402e80bd003229840ac828f05220ab438480a90d8d029e017828b00810126017805d0092142c37d801914c2056414782910e3602a436d404980921cc2029c09f00fe013e27782b50196014c027407f94c600ba027c4ef01e101260ab802e806313bc018402f803a013c22d804901ee0e240174049803a013c22d809f0032037c27782b500920e24568807f1466200c28e82d7014e0b34133813f023e25a414f40a7803a116c053407f803a013c22d804907122b4426b8019013e0b74277848b016a11cc06a863b0c8e19140ac86490b7a18344d782b905620ab415786690e920f9c202830700fe23d205ac01d009e116c053804880bb027c3e94049803a0064027845b013e0ad40248381100602d4045404f803a006406f805d01ea1fcc07b8389059a03e400e8389089e006406f804e81ef027c00e801909de0ad43e080eb00120e0400f875d0ffa149407740f5803a017400c80df01ea0e2416680f701f322d4133835d047a047c06140f781ea017404f801d0032037c27782b50712113c28e804f809e024620682da809f0b3404882f5066e013a07ac01d00ba113c04f8019056a01241c080b50116007402488b504c202da05ac00901e6007c4bd80ee8093027c00c84ef056a02d41b687b50f6e0124153866d051202e647f86d080bb1f9404f80b90df600643e98159003e1a143bf87a300be03d4153866d051a253c38b805d10ca25fa05cc731003a13bc04f82b50a3a115405c838912f62a1a05cc09f09de0ad41108019013e03bc00e84ef056a147422a80b912f603dc3e087fd001103de3dc80f3801212f407c40ef8e561cbc39c84f1001102e600e8381017203ae27787c1029a002205cc09f00321ee405ac4ef001213c412c40a787122b44543409f8a1a029c00e80b901de027c0b0845b055a02d4075819504f6103c54b83c70e8903be00e809f02c22a1a075c2ad0e11027e05c8019014e007428a89ff0fe61e0c34587a70dfe11cc04f8646816b08cc15a81eb016a0a7a011c0230cc2209432c40b9830e029a056c161016d029e05380ad02bd02d61e98a96815b00744ff838f13de08f407940a7814e2982023c515008d029e053828b035d029e00e80a7015a057c4f08287039a1c42058c289050e1b0a053c01d015a029c0af89e10512073436840a7815a07ac00e82b5021a0a7c4f0851504290076053801d1341029e00e87e281130224004408b8e56007c0244089803e06ba024c4ef00a61caa018c25900121eda016c5050301007600e8019054e0ab433683b1009200b4018839501be09ac2fd890d04ae02d409d81eb050a103c0f4404980320074153866d0762037c0248089006300c4053801f097221ca024c019003a0a9c33682ad072a022c27780cb014e06bc06f80b10a161bfc3ca87830d16) (ReplayFast.packedGroup 6 0x28dc009809b0142018402983c108e20d2c187802280a70a040eb805308de07cc01588070a7e160c0d340538502075c02f846507f218942a3805280ef24f403ac3b700d61c143ab86e100ee1f9a035c06b0df2141c37f406b80d6141c36a874b00ee1f4a035c7e10db601dc3a840618efa1e24283878280bf0e9c2a2805380b2008a023c2890dc21b6c28386d480470a040eb801183fe07f2000c00104fa008c02385b50022082415c4047815600642958046802300440004047878615d408880ff11660106555871480230f0c055801100530ae42da88091026240c4154011803a009c1e180ab0052191c320853d0af2178c074811506a601ec008830f13e900a600e8027078602ac41584e91206179c29e857901d2045403d8011062627d2011c02304120ae426585b509460742011c01d02620f0c00c88930566001c2d682b900ba16d200ec0d709520c8a003c3c301560acc2d6805d0ad20804074807b067100060588001040e082415482b90b6a16dc2b5801d000e03b4014809b103614ac471802304c220cc12a804d02e206a40d9402380821c2200ec4cb0966274c0c14001803a000401182ab026a00fc023881a808302c402081990305011e00c80b100960344020818f0a2a18aa020c833024900fe2958607146900be26d83b300e9008e00c8001000e03b400e827d000a00bc0118522805f0064000802f0d1e1a5c280868a805f0074000800701da0014058802f0c8e19042de853d0bc60ae407180e901b226cc126824b0372033445b853e805f000400e8019000e03b400283390bfe12742ed802f0a66171c01983ed00820ae42d985b50b6e157430988090ad618bc4d980e301d20364471824f049a092c06682d500a605ac01f85f9037a1034215868880830ce42ff803307da14cc2e3800701da084c02080e30ace15a42ae8613101218bc4d9804b00a61364272846d020a17e42068689034a13040234041842600cc29985c7000e03b413e824f049a033c125804b0082159c2b48613101226cc0238053909e0f044be404789b213942368461020a17e42068689085a03f42144041819e00cc29985c700d6164407480d911c606e403f82d5019a00fc0ed884f0782139c481853b0aa100fe0b584d90bf213942308463081a05bc344861b085900be0028019076e14ac2b4860701c6238c51b8407019e007e1f782f90665001e05880a31035000600e8019000204c407184cf0ad210cc404852b0996231c252834f0582012c556887113ca17e2000c01d04fa006400080050046224c291400589fe234c4df4001803a09f400c8893056616ac2d685cb003e0ce40008005000e198432c8aad0bad007e076801f09960ae426784b30b6e15ac074803f0879007e058821300f603a42b48809102601744d980330782132c463852d09662aa4546845f008211b414c802e803b026c00f801d055600a2016c033117215344034029903602c403e813c803b006400f809b016209f402f801d0a461a3c03e8668803b017c00c801f0136011c07680af014202c413e80610c76191c32086450b4a16f429e85e30c1a0ae410083390a9e17fc02982f705f200a4117801d04a200b406783ef060d007629e8201049e00740c540538a7a080424e85db067217fc2a7860d015e014c42e822f005a101c51a83330086039c12780cf07de136c052402d813600b2029c09b00a50216117807f8f0a1e24280878280c3006404d80b100c20f04274830d06122224303840700590186019805f0162018427384d90502144c0ef85b1063e213a037caa70d1d01861db809b003200b202fc01f0136011c07689bf0b6e162410e803d0162245c027805f0e3a01f4384405f91e21f8c059874c80bb204c019880909ce13a4444885d09b20c34296404f849a07fc0e040478162021440d401f813602c400c8047055604c409a84cb003e0ae42da88130c4600b200fc09b0996013c25180b100ba139c42286470a7a039c26781bf0dc61be4087801e80bb026c058801900a70edc016404f896602c40c98040805b012c47885d4803f02c4360801f0df2058c016404b8e421c54283871a808f026c058827d0032011c26584b70a4619844788684808f028413e801900e6011c00f803d043a132c4498917096a0acc024c0d30a5e16ba023c09b099612cc25b81e100831c2424b87188067136c08e4031818e2922017cac30c3900b636086e3151a259c09380610de5007e32f86c1115e1b8a00ec1b901cd00664668009803200244d040198fc6002600e801901be13bc01680310702200c0048329005e143451982d7003e099c485813e805f0ab40188009003a0e0400f82cd06ba026c133802d08b60ca4401802f0eaa1c8c23986470b46207411d866d02fa103c21084110632169a00fc2ad003a00b4018838106521d32004c02d006200741c08803056a0024044850d011500260168031003a0e04401803302be007c00480ac806700b4018801d0702200c02e4031806210340204031803a00b422d82db00660e24018850d00820b34285815d05e2012c18a8a9680630074019838905b600c400c802d08b6011c06a8159055a1d543a4874d07ce0b3423982f10c8a0cb44dd4047803a00cc1c482db005a116c02082cd05e2102454b404180622a1a019c4ef00de00c60168a85003a00b41358a13005e))) (q (q (ReplayFast.packedGroup 6 0x1e840ac801b0d9e02ac01f401b8f5600443d082890502056433a8321007e026c40082468023006428187b2800f000400387a102b20c7430388130017188c265400780321ecc28387a68003000400380110296056400c804b016222ec41d861c800f001c44c80010296002c00bc289118d002e00c8281001605ec2fb401589a2132a005c0110002056414180df00161d2409d899b0c1d002e140800b02f618aa009c4cb096624e2005c28103d60fd400584f68023224c003c0190002052c0ac800701620c9c0588041103622ec281862a801705ec1084007800205640a58019004a000415b82a90016130c067835f0032052c0ac8155028a004403f8283050203fc0eb800708e211bc0098033109e12144e085150d1d004e261833b06be0aa40ac81550c76191c320855d0a7a178c317894d0026005c04084db076602bc117862c800f006403f8155028a001c0198a3909d20f0442784850092270a003c63b0c8e16942ae8595129a07ec0fc81030102006c003822f02d9002e00c814b02b205540a2806f020602040378533067217fc195806f002201fc02c82830502015c07f81d702d6002c0158033005e1912005c007006628e40a184e8800f18ec32380990b2a14a40fd801b03f1000600583c30156000413e8019000e14ac01f801d0b6a04d401382b9043608242918893002a008a003c00b078602ac014800b04fa0064104802111260074098800680430004104821b00160f0c13e801900de005401181310039005610483c30156191c2bc8111022a04bc0fa854f0ae202542f2401380320aac31780cf07da25142fe82bd0b7d002e000800b00420ae42da8813147200cc2dd860d0b6e16242b58809002a080406c8013076e2af4203863f10ba222401585310ba6170c163804305c61ec2010c3c108e227b2009c0130032011c140802100320004009800b057216d4409804700c201bc00a8a3900660aa4155803513da11c4016403580320004009800b057216d4409806f002a28e401983c105560aa400c804700c200b6427803d057216dc2c48005122e026c02740158002002c15c85b5102628e401985bb0c1a16dc2b588090b66157400981eb0032004400a833b040200d41db8abd0a5628d4203863f10ba2224238802b015e0f842e985310502170c0b582c704220b7c3ff84f7005900d61af88130066006406f8035055618bc06784c307da25142fe85ff057a16fc1e0805c802b002c15c85b5102600cc2dd860d0026006400a8025076e28d402e8135111d00960088281004300b44768aa2802b002c15c85b5102600cc2dd860d00320aac00a83b7146a0174447401585560aa400c80130022000400582b90b6a204c51c80331012164c2dc85b70b6601bc02c806105060a0407f81d70132015c0b5802513da139c00a84710952201c057805506a200840fb402580220a0402c805703c60034141856b004a01cc03881070daa140c36e403580220a0c140813b005a015c0bb825b0ea62aec373402d8eae05243fc400b8016000410c82090436084c009827d0032014401a8039006628e431184e9004611c40f98067026204d451b803f0c0a184430380a1015e184c29e88091112039c42e802b0b7e150c2c18625008a0fc417382e1084e07bc0d3802c8073191c322853d0c1a08041eb8a34806b004413e834701be01bc02c804d05060a042918039025204c404d810b00ae00340f181e7018a01c4084811b022e0c0419a808f006a03842b488091026139c27484a908da0c6c1a84051876e01ac02c404d8fb201343a5403980220a040b980568017000410c82090436004c00c82ab00a2008c31d86470c82157429e85e300160cec06784c312c20d941a580e7015e287a005c0390015008e019802308e213a201cc6470c82191429e85e30c1a080442e8a35080e14cc2a786030bba0fbc17c83ad09b60cf41188333015e0b9411780e7049e18b200ac06f0016018429980330071004614486e10db6140436e400b8c8a01bc02380610a660a0c30180ff065600bc0158059008e0a04030806f0c82178c3238011002a002a02cc7dd00a71fd428a87f8802b02bc0e9400b8c76011c14180ff013201bc2a78061001605ac02b401183ae14cc2ca853d03d6176422f8227002a026c05784e10021014615580010432082410d801300320ecc1e080230c8e1904321853d0b2a00961db806f0a6618a42a783c107660edc0f5804700c20a042ec802b03ae117c26c822700a600560eb80df01c603a401281fd002a0334234816b05ba015c38287f900a21f9a02bc62b0a0621ba029c0af069202142bd855b09820fe2011c21b1472270c2428023010e0126280868e804714043c2401380020064009806900ca082410582a90572132c2da84a31026139c311807500c20ae42db856b01b222fc2da88130996128c2728471147200cc2c9802b0ba6152c2e18059058e07dc29a817f00ad004e000827d0032004c15c88930996133c2da85b7094e128c25a88130ad6139427380331472188c10088c708e20a2403a80d90046148c098891701c606f40db80a1050201840eb853f100d008e00c8063000a00f415980a10092245a009c00104fa006410d8219112601dc31d86470c82191429e85950bc6183410088c70996148c14484a709461294259812f026204d401780e701c6) (ReplayFast.packedGroup 5 0x14f43068497080e1b8c04181bf000e000c04e80e8802716d4409892509950046150875880172a7c208850110e10016150874c800704ac02d400180320004002800315d500160018019002a1fe2001c005000603941b5800b0006000407287f68007000c00888990032000427d8a5b0fe100460018899000222343fb400b80022232001c011000613ec27c801d0f99000e008800b00061702002c4f90021000e00181591371000e15182a50542008c012896f09fa09f40008347056a037c009806d00060eac0108023004a00644dc84fb0d161e9c36d86ff0156001400d8339022217fc080809307de00dc4f5840280270a6c27d8013079e0fdc00183a9022e214a009c29b00260c0420787e0804b25bc101402389f61d42010c4f906d5004600089aa801700041da800b00221fcc39a875b0516079427c86ff14be03fc3eb81590fe2008c36d80ab00360082011c28b0502004c1e581e710e100861dc8110803715dc2ba856b0b6a03a418584ce802701e43f040118a02000400884fb049200043fb801300621c0a009c987099d002e00080190016296c3a888930fe1002e2808001001613ec3aa401189f61ce2005c4fb0002224c3fb40018032002c000873b01ca1fe400c800b0002146439d400b8022002c50b89bc80170004008834701be006c000801109c60ad439b85210002004439783b702b2002c26e84cb108a12cc1f08a3f0e65002e00080110e5e199439480130492002a008c02101ca0042010c0010a0e1cd2009c0130002008407287228043224c009401b8a022ada009c0010022037c1a38ab70026285c47687d88027140439b40118a0e140c3f840078c8e16f429e82b901ce06fc26740018032001c00a800700020a8c152801109ba132c2678013094a188c0ac83b70036191c3208645108a14f42f1860d064208041a58407060a0b8c04188f4803b132c25a87ca8023141c26584b312b1002e0ac80190036082400880630072002a00dc7a9099616d4409862280230edc0ac80190a460acc2d6805d0b6a181c13487a8800300043364007800219b415182a50542001c00c87570ff2098412a86990cda13741a380df00221f740ac83b709ce211432386410c8a16f42f1860d080e0cb400d87d106762844448834b01361b8416089dd02a21c844e68705092e072c0e482db12f60bcc1cb401b8fba0edc13087b30d2e138c15a835f03ba1e6c53785330c060fbc1d6809b0715004600c8052800f000433689a50a06001c48c80c90022140400d89d7003a1b6a00dc4dd0fae1c6c1db8817139900464d2850104c2051c37f4007854214043a8400180020c8400387ab0022)) (q (ReplayFast.packedGroup 4 0x16119803b0cda0ad40078275000a0914150874d091200aa002c0150eb2002c01280048017002c3f186fb099203ea018c495029d003e018800f000100c605d88c6805f0f64463402d89f6244a004c7e300121f82003c007119a1f8a014c0e50e61009e48985090fc1008e1e688c6801f03044634007800e002600e8501098a145c004400180021ee2005c00f0016222c013826e8017002c011400180021daa011c4c50045003e014800e802b0054331402b83d6066a014c18f0cc5009e14986628043008409b40098fce00243b5400180021ad200ac2870029008e00489128043105c007401f84ba0912006c4c90019004e05f8012802b22ec007400d801a005200ec00d101d003e006800e8037104c0994015919604ca006c68d002a1a44006801b0d320024529401b802a14043484015912625bc335401386f20d6a003c87108221f82001c00303d6004c3d48209077e23340ac84cb1132128c49289930c8e191419081350a7a183410084070106087c19c849d117e17fc2ed801e8007004c3d48209077e23340ac80030436132c44c84a7094612dc49289930c76191c19081350b5214f42bc82010672148c2ff83ef073a09fc0f681128007004c3d4820914861c1c38780130f520efc0ac84cb099e226425984b7124a1c6438486470c8a) (q (ReplayFast.packedGroup 2 0x2754002800b0d6a000c01087e48017003437d8271017e002a002c2b5000a000400886fb0012003c011802f0992006a007c00900221bec15a80050002003c44a84cb1222162a008c2b5001e00440a9801e80230ad4007874d02a6091c00b8010800b0ad4007800504e2002e0a98244800b1bec002800d0fc5) (ReplayFast.packedGroup 1 0x3a002401480070002009c3b540018012251c15a800300620002001c019000a002c35a87e10baa000c01687e48017002c009814e8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h28 h30 h31 h44 h50 h56 h58 h64 h66 h73 h113 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1121,(R (R Z2456 u44 44) u64 64),Z3756⟩,⟨(R u7 Z343 7),(R (R (R Z1495 u89 89) u95 95) u125 125),Z2793,Z3925⟩,⟨Z609,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 Z3295 128),Z3996⟩,⟨Z866,Z2257,Z3486,Z4093⟩⟩,⟨⟨(R u1 Z45 1),Z1215,(R Z2593 u122 122),Z3806⟩,⟨Z444,(R u31 Z1554 31),Z2908,Z3942⟩,⟨Z701,(R u37 (R u7 Z1973 7) 37),(R u128 Z3316 128),Z4016⟩,⟨Z922,Z2299,Z3569,Z4118⟩⟩,⟨⟨Z160,(R (R Z1336 u89 89) u122 122),Z2678,Z3876⟩,⟨Z485,Z1712,(R u57 Z3014 57),Z3960⟩,⟨Z758,(R u57 Z2076 57),Z3353,Z4038⟩,⟨(R Z991 u28 28),Z2346,Z3632,Z4138⟩⟩,⟨⟨Z293,Z1424,(R u37 Z2703 37),Z3901⟩,⟨(R Z567 u28 28),Z1822,(R u57 Z3117 57),Z3979⟩,⟨Z797,(R Z2191 u44 44),Z3425,Z4064⟩,⟨Z1058,Z2382,Z3708,(R (R Z4154 u50 50) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u31 (R u7 Z1137 7) 31),(R u128 Z2475 128),Z3760⟩,⟨(R u71 Z365 71),Z1532,Z2797,Z3930⟩,⟨Z635,(R u37 Z1908 37),(R u128 Z3299 128),Z4000⟩,⟨Z881,Z2263,Z3510,Z4101⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1242 57),(R Z2616 u49 49),Z3825⟩,⟨Z452,(R u31 Z1558 31),(R u57 Z2924 57),Z3946⟩,⟨Z705,(R u101 (R u71 Z1999 71) 101),Z3321,Z4023⟩,⟨Z945,(R (R Z2325 u105 105) u125 125),Z3589,(R Z4125 u56 56)⟩⟩,⟨⟨Z185,Z1341,Z2684,Z3880⟩,⟨Z493,(R Z1737 u50 50),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z3965⟩,⟨Z769,Z2124,Z3375,Z4042⟩,⟨Z999,Z2359,Z3654,Z4142⟩⟩,⟨⟨(R u7 Z312 7),Z1428,(R u101 Z2742 101),Z3905⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1840 u44 44),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3983⟩,⟨Z810,Z2196,Z3433,Z4072⟩,⟨(R Z1072 u69 69),Z2392,Z3716,(R Z4158 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1171 71),(R u121 (R u113 Z2523 113) 121),Z3764⟩,⟨(R u1 Z395 1),Z1536,Z2817,Z3934⟩,⟨(R Z675 u30 30),(R u37 Z1913 37),(R u128 Z3304 128),Z4008⟩,⟨Z899,Z2268,Z3524,(R Z4108 u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1251 57),(R Z2645 u123 123),Z3841⟩,⟨Z456,(R u31 Z1563 31),(R u57 Z3000 57),Z3952⟩,⟨(R u31 (R u7 Z722 7) 31),Z2029,Z3327,(R Z4028 u50 50)⟩,⟨Z958,Z2333,Z3613,Z4129⟩⟩,⟨⟨(R Z189 u66 66),(R Z1365 u28 28),Z2688,Z3885⟩,⟨Z514,(R (R Z1761 u66 66) u97 97),(R u128 Z3095 128),Z3971⟩,⟨Z773,(R Z2142 u58 58),Z3385,(R Z4046 u56 56)⟩,⟨Z1020,Z2366,Z3663,Z4146⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1434,Z2773,Z3913⟩,⟨Z581,Z1865,(R u31 Z3230 31),Z3988⟩,⟨(R u65 Z840 65),(R (R Z2220 u105 105) u123 123),Z3443,Z4076⟩,⟨Z1088,Z2408,Z3722,(R Z4162 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1193,(R u113 (R Z2537 u97 97) 113),Z3791⟩,⟨Z410,Z1544,(R Z2831 u56 56),Z3938⟩,⟨Z682,(R u101 Z1939 101),(R u128 Z3309 128),Z4012⟩,⟨Z908,Z2276,Z3563,Z4112⟩⟩,⟨⟨Z156,(R (R Z1312 u28 28) u58 58),Z2657,Z3868⟩,⟨Z462,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3010 57),(R Z3956 u56 56)⟩,⟨(R u71 Z740 71),Z2061,Z3335,Z4032⟩,⟨Z982,Z2342,Z3617,(R Z4134 u50 50)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1391 u89 89) u123 123),Z2692,Z3897⟩,⟨Z538,(R Z1814 u97 97),(R u57 Z3110 57),Z3975⟩,⟨Z777,(R Z2165 u105 105),Z3395,(R Z4059 u50 50)⟩,⟨Z1030,Z2373,Z3670,Z4150⟩⟩,⟨⟨(R u7 Z339 7),Z1441,Z2784,Z3921⟩,⟨Z596,(R u37 Z1875 37),(R u128 Z3291 128),Z3992⟩,⟨(R u113 (R u65 Z853 65) 113),Z2253,Z3458,Z4085⟩,⟨(R Z1098 u30 30),Z2432,Z3739,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1124,(R (R Z2458 u44 44) u64 64),Z3757⟩,⟨(R u7 Z344 7),(R (R (R Z1496 u89 89) u95 95) u125 125),Z2794,Z3926⟩,⟨(R Z620 u5 5),Z1905,(R u128 Z3296 128),Z3997⟩,⟨Z869,Z2258,Z3506,(R Z4095 u56 56)⟩⟩,⟨⟨Z88,Z1221,Z2594,Z3816⟩,⟨Z446,(R u31 Z1555 31),(R u57 Z2919 57),Z3943⟩,⟨Z702,(R u37 (R u7 Z1974 7) 37),Z3317,Z4017⟩,⟨Z924,(R u101 Z2304 101),Z3570,(R Z4120 u50 50)⟩⟩,⟨⟨Z161,(R (R Z1337 u89 89) u122 122),Z2680,Z3877⟩,⟨(R (R Z487 u66 66) u73 73),Z1727,(R u57 Z3015 57),Z3961⟩,⟨Z761,(R u57 Z2080 57),Z3359,Z4039⟩,⟨(R Z992 u28 28),Z2348,Z3635,Z4139⟩⟩,⟨⟨(R u7 Z304 7),Z1425,(R u37 Z2710 37),Z3902⟩,⟨(R (R Z569 u28 28) u44 44),Z1830,Z3158,Z3980⟩,⟨Z799,(R Z2193 u44 44),Z3427,Z4067⟩,⟨Z1060,Z2383,Z3710,(R Z4155 u50 50)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u31 (R u7 Z1143 7) 31),Z2483,Z3761⟩,⟨(R u71 Z366 71),Z1533,Z2798,(R Z3931 u56 56)⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1910 37),(R u128 Z3301 128),Z4003⟩,⟨Z892,Z2264,Z3512,Z4105⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1244 57),(R Z2618 u49 49),Z3830⟩,⟨Z453,(R u31 Z1559 31),(R u57 Z2925 57),Z3948⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z2000 71) 101),Z3322,Z4025⟩,⟨Z948,Z2329,Z3609,Z4126⟩⟩,⟨⟨Z186,(R u31 Z1353 31),Z2685,Z3881⟩,⟨Z496,Z1749,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),Z3966⟩,⟨Z770,(R (R Z2138 u44 44) u58 58),Z3380,Z4043⟩,⟨Z1000,Z2361,Z3656,(R Z4143 u56 56)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1429,(R u113 (R u101 Z2745 101) 113),Z3906⟩,⟨Z575,(R Z1842 u44 44),(R u128 Z3200 128),Z3984⟩,⟨Z811,Z2205,Z3434,(R Z4073 u50 50)⟩,⟨Z1076,Z2404,Z3718,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,(R u121 (R u113 Z2525 113) 121),Z3784⟩,⟨(R u1 Z398 1),Z1537,Z2824,Z3935⟩,⟨(R Z676 u30 30),(R u37 Z1915 37),(R u128 Z3305 128),Z4009⟩,⟨Z901,Z2269,Z3528,Z4109⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1288,Z2647,Z3854⟩,⟨Z457,(R u31 Z1579 31),(R u57 Z3001 57),Z3953⟩,⟨(R u7 Z723 7),(R Z2034 u56 56),Z3328,Z4029⟩,⟨Z966,Z2335,Z3614,Z4130⟩⟩,⟨⟨Z247,(R (R Z1388 u89 89) u95 95),Z2689,Z3886⟩,⟨Z519,Z1773,(R u128 Z3097 128),Z3972⟩,⟨Z774,(R (R Z2143 u44 44) u58 58),Z3386,Z4047⟩,⟨Z1021,Z2368,Z3665,(R Z4147 u50 50)⟩⟩,⟨⟨Z334,Z1435,(R (R Z2776 u50 50) u56 56),Z3916⟩,⟨Z582,Z1867,(R u31 Z3231 31),Z3989⟩,⟨(R u65 Z843 65),Z2250,Z3446,Z4077⟩,⟨Z1089,Z2409,Z3724,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1196,(R u113 Z2570 113),Z3792⟩,⟨Z440,Z1545,Z2837,Z3939⟩,⟨Z683,Z1957,(R u128 Z3313 128),(R Z4013 u56 56)⟩,⟨(R Z913 u66 66),(R u37 Z2278 37),Z3564,Z4113⟩⟩,⟨⟨Z157,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2667,Z3873⟩,⟨Z478,(R u37 (R u1 Z1666 1) 37),(R u57 Z3011 57),Z3957⟩,⟨(R u71 Z742 71),(R u57 Z2067 57),Z3337,Z4033⟩,⟨Z983,Z2343,Z3618,Z4135⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1393 u89 89) u95 95) u123 123),Z2693,Z3898⟩,⟨(R Z540 u73 73),(R Z1817 u97 97),(R u57 Z3111 57),(R Z3976 u56 56)⟩,⟨Z778,(R (R Z2166 u105 105) u122 122),Z3401,(R Z4061 u56 56)⟩,⟨(R Z1047 u5 5),Z2374,Z3689,Z4151⟩⟩,⟨⟨(R u7 Z340 7),Z1446,Z2790,Z3922⟩,⟨Z597,(R u37 Z1876 37),(R u128 Z3292 128),(R Z3993 u50 50)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2254,Z3477,Z4087⟩,⟨(R Z1100 u30 30),Z2433,Z3746,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1128,(R (R Z2460 u44 44) u64 64),Z3758⟩,⟨Z360,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2795,(R Z3927 u50 50)⟩,⟨(R Z625 u5 5),(R u37 Z1906 37),(R u128 Z3297 128),Z3998⟩,⟨Z875,Z2259,Z3508,Z4097⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1224,Z2600,Z3820⟩,⟨Z450,(R u31 Z1556 31),(R u57 Z2921 57),Z3944⟩,⟨Z703,(R u101 (R u71 Z1988 71) 101),Z3318,Z4020⟩,⟨Z926,(R u101 Z2311 101),Z3572,(R Z4121 u50 50)⟩⟩,⟨⟨Z164,(R (R Z1338 u89 89) u122 122),Z2681,Z3878⟩,⟨(R (R Z488 u66 66) u73 73),Z1730,Z3052,Z3962⟩,⟨Z764,Z2086,Z3372,Z4040⟩,⟨(R Z995 u28 28),Z2351,Z3641,Z4140⟩⟩,⟨⟨(R u7 Z305 7),Z1426,(R Z2722 u49 49),Z3903⟩,⟨(R (R Z570 u28 28) u44 44),Z1831,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3981⟩,⟨Z807,(R Z2194 u44 44),Z3428,Z4070⟩,⟨Z1064,Z2385,Z3713,(R Z4156 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u31 (R u7 Z1149 7) 31),(R u121 (R u113 Z2516 113) 121),Z3762⟩,⟨(R u71 Z367 71),Z1534,Z2799,(R Z3932 u56 56)⟩,⟨Z652,(R u37 Z1911 37),(R u128 Z3302 128),Z4005⟩,⟨Z894,Z2265,Z3515,Z4106⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1245 57),(R Z2620 u49 49),Z3833⟩,⟨Z454,(R u31 Z1560 31),(R u57 Z2928 57),Z3949⟩,⟨(R u7 Z716 7),Z2011,Z3324,Z4026⟩,⟨Z952,Z2330,Z3610,Z4127⟩⟩,⟨⟨Z187,(R u31 Z1358 31),Z2686,Z3882⟩,⟨Z499,Z1752,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188),Z3968⟩,⟨Z771,(R (R Z2140 u44 44) u58 58),Z3382,(R Z4044 u50 50)⟩,⟨Z1004,Z2362,Z3660,Z4144⟩⟩,⟨⟨(R u71 Z320 71),Z1430,Z2753,Z3908⟩,⟨Z576,(R Z1843 u44 44),(R (R Z3209 u122 122) u125 125),Z3985⟩,⟨(R u1 Z814 1),(R (R Z2217 u105 105) u123 123),Z3437,Z4074⟩,⟨Z1079,Z2406,Z3719,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1184,(R u121 (R u113 Z2529 113) 121),Z3787⟩,⟨(R u1 Z402 1),Z1539,(R Z2829 u56 56),Z3936⟩,⟨(R Z678 u30 30),(R u101 Z1933 101),(R u128 Z3307 128),Z4010⟩,⟨Z903,Z2270,Z3534,(R Z4110 u56 56)⟩⟩,⟨⟨Z141,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2655,Z3861⟩,⟨Z459,Z1606,(R u57 Z3002 57),(R Z3954 u50 50)⟩,⟨(R u31 (R u7 Z725 7) 31),Z2052,Z3331,(R Z4030 u56 56)⟩,⟨Z970,Z2340,Z3615,Z4132⟩⟩,⟨⟨Z259,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2690,Z3895⟩,⟨Z525,Z1787,(R (R Z3102 u122 122) u123 123),Z3973⟩,⟨Z775,Z2158,Z3388,Z4048⟩,⟨Z1022,Z2370,Z3666,Z4148⟩⟩,⟨⟨(R u7 Z335 7),Z1436,Z2780,Z3919⟩,⟨Z594,Z1868,(R Z3232 u64 64),Z3990⟩,⟨(R u113 (R u65 Z847 65) 113),Z2251,Z3452,Z4078⟩,⟨Z1092,Z2414,Z3733,(R Z4164 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1199,Z2579,Z3795⟩,⟨Z441,Z1546,Z2858,Z3940⟩,⟨Z685,(R u37 (R u7 Z1962 7) 37),(R u128 Z3314 128),Z4014⟩,⟨Z917,(R u37 Z2291 37),Z3566,Z4114⟩⟩,⟨⟨Z158,Z1326,(R (R Z2670 u50 50) u56 56),Z3874⟩,⟨Z479,(R u37 (R u1 Z1672 1) 37),(R u57 Z3012 57),Z3958⟩,⟨(R u71 Z746 71),(R u57 Z2070 57),Z3339,Z4034⟩,⟨Z986,Z2344,Z3619,(R Z4136 u56 56)⟩⟩,⟨⟨(R Z272 u5 5),Z1422,Z2696,Z3899⟩,⟨(R Z541 u73 73),Z1818,(R u57 Z3112 57),Z3977⟩,⟨Z785,(R (R Z2167 u105 105) u122 122),Z3412,Z4062⟩,⟨Z1051,Z2375,Z3696,Z4152⟩⟩,⟨⟨(R u7 Z341 7),Z1447,Z2791,Z3923⟩,⟨Z598,(R u37 (R Z1888 u5 5) 37),(R u128 Z3293 128),Z3994⟩,⟨Z864,Z2255,Z3481,Z4089⟩,⟨(R Z1101 u30 30),Z2435,Z3752,(R Z1101 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1129,(R (R Z2461 u44 44) u64 64),Z3759⟩,⟨(R u71 Z362 71),Z1531,Z2796,(R Z3928 u50 50)⟩,⟨Z628,(R u37 Z1907 37),(R u128 Z3298 128),Z3999⟩,⟨Z878,Z2261,Z3509,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1227,(R Z2615 u49 49),Z3823⟩,⟨Z451,(R u31 Z1557 31),(R u57 Z2922 57),Z3945⟩,⟨Z704,(R u101 (R u71 Z1997 71) 101),Z3319,Z4022⟩,⟨Z942,(R u101 Z2317 101),Z3577,(R Z4124 u56 56)⟩⟩,⟨⟨Z184,(R (R Z1339 u89 89) u122 122),Z2682,Z3879⟩,⟨(R (R Z490 u66 66) u73 73),(R Z1735 u50 50),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),Z3963⟩,⟨Z768,Z2117,Z3373,Z4041⟩,⟨(R Z996 u28 28),Z2356,Z3651,(R Z4141 u50 50)⟩⟩,⟨⟨(R u7 Z311 7),Z1427,(R u101 Z2736 101),Z3904⟩,⟨(R (R Z571 u28 28) u44 44),Z1834,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3982⟩,⟨Z809,(R Z2195 u44 44),Z3432,Z4071⟩,⟨Z1067,Z2388,Z3715,(R Z4157 u50 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u71 Z1167 71),(R u121 (R u113 Z2519 113) 121),Z3763⟩,⟨Z386,Z1535,Z2806,Z3933⟩,⟨Z674,(R u37 Z1912 37),(R u128 Z3303 128),Z4006⟩,⟨Z895,Z2266,Z3519,Z4107⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1250 57),Z2630,Z3837⟩,⟨Z455,(R u31 Z1562 31),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3951⟩,⟨(R u31 (R u7 Z719 7) 31),Z2022,Z3326,Z4027⟩,⟨Z954,Z2332,Z3611,Z4128⟩⟩,⟨⟨(R Z188 u66 66),(R u31 Z1360 31),Z2687,Z3883⟩,⟨Z503,Z1755,(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),Z3969⟩,⟨Z772,(R (R Z2141 u44 44) u58 58),Z3384,Z4045⟩,⟨Z1018,Z2365,Z3661,Z4145⟩⟩,⟨⟨(R u71 Z330 71),Z1433,Z2762,Z3910⟩,⟨Z578,Z1848,Z3211,Z3987⟩,⟨(R Z833 u49 49),(R (R Z2219 u105 105) u123 123),Z3439,(R Z4075 u56 56)⟩,⟨Z1080,Z2407,Z3721,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1187,(R u121 (R u113 Z2532 113) 121),Z3789⟩,⟨(R u1 Z404 1),Z1543,(R Z2830 u56 56),Z3937⟩,⟨Z679,(R u101 Z1936 101),(R u128 Z3308 128),(R Z4011 u50 50)⟩,⟨Z905,Z2271,Z3545,Z4111⟩⟩,⟨⟨Z155,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2656,Z3866⟩,⟨Z460,(R u31 Z1614 31),(R u57 Z3003 57),Z3955⟩,⟨(R u71 Z736 71),Z2056,Z3333,Z4031⟩,⟨Z980,Z2341,Z3616,Z4133⟩⟩,⟨⟨Z262,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2691,Z3896⟩,⟨Z529,Z1799,(R u57 Z3106 57),(R Z3974 u50 50)⟩,⟨Z776,(R (R Z2164 u105 105) u122 122),Z3390,Z4049⟩,⟨Z1023,Z2372,Z3668,(R Z4149 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),Z1440,Z2781,Z3920⟩,⟨Z595,(R u37 Z1874 37),(R (R (R Z3263 u95 95) u123 123) u125 125),Z3991⟩,⟨(R u65 Z849 65),Z2252,Z3454,Z4079⟩,⟨(R Z1097 u30 30),Z2420,Z3735,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1205 u56 56),Z2583,Z3801⟩,⟨Z443,Z1552,(R u128 Z2900 128),Z3941⟩,⟨Z697,(R u37 (R u7 Z1971 7) 37),(R u128 Z3315 128),Z4015⟩,⟨Z919,(R u37 Z2294 37),Z3568,Z4116⟩⟩,⟨⟨Z159,Z1331,Z2675,Z3875⟩,⟨Z482,(R u37 (R u1 Z1677 1) 37),(R u57 Z3013 57),Z3959⟩,⟨(R u71 Z749 71),(R u57 Z2074 57),Z3351,Z4036⟩,⟨Z989,Z2345,Z3620,Z4137⟩⟩,⟨⟨Z287,Z1423,Z2700,Z3900⟩,⟨Z546,Z1819,(R u57 Z3116 57),Z3978⟩,⟨Z795,Z2170,Z3424,Z4063⟩,⟨Z1054,Z2377,Z3701,(R Z4153 u50 50)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1472 u30 30),Z2792,Z3924⟩,⟨Z599,(R u101 Z1891 101),(R u128 Z3294 128),(R Z3995 u56 56)⟩,⟨Z865,Z2256,Z3485,(R Z4091 u50 50)⟩,⟨(R Z1102 u30 30),Z2437,Z3754,(R Z1102 u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
