import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 286725) (lf 792728653582860428) (lf 141302345474257) (lf 3359079)) (node (lf 1220629) (lf 1387137825643986964) (lf 132507057873069) (lf 102266124582956)) (node (lf 121506840682651) (lf 140750441922720) (lf 140754468831452) (lf 121506840682651)) (node (lf 29140078370853) (lf 990910679573102740) (lf 3195179) (lf 29140078370853))) (node (node (lf 13221568645) (lf 12819226791) (lf 13134568226422339960868) (lf 3359091)) (node (lf 117108257235091) (lf 12752216234) (lf 925807) (lf 1523770)) (node (lf 6375596055) (lf 15637979273) (lf 3162371) (lf 6375596055)) (node (lf 95119098552453) (lf 14832853147) (lf 3522871) (lf 95119098552453))) (node (node (lf 9887797121271134789636) (lf 91880723694654925561987088) (lf 1908965) (lf 3441023)) (node (lf 1237015) (lf 68723839311901) (lf 13577312605488242360368) (lf 2064508)) (node (lf 53328528777233) (lf 5436448781) (lf 3383707) (lf 53328528777233)) (node (lf 385063) (lf 139103053766869) (lf 3260743) (lf 385063))) (node (node (lf 3288604689) (lf 8855301943827497320592) (lf 68727060930667) (lf 105563585773596)) (node (lf 1269787) (lf 4228341807) (lf 1024123) (lf 1269787)) (node (lf 106113677861009) (lf 16174948497) (lf 3375385) (lf 106113677861009)) (node (lf 1400875) (lf 1576312652513886238) (lf 3359067) (lf 1400875)))) (node (node (node (lf 1335443) (lf 3288719399) (lf 9445746397715736690848) (lf 3539303)) (node (lf 46732801122323) (lf 1482900) (lf 139104396091621) (lf 123156845821996)) (node (lf 88521223348365) (lf 1613893) (lf 210014908956734) (lf 88521223348365)) (node (lf 55528088969221) (lf 15101272277) (lf 3211569) (lf 55528088969221))) (node (node (lf 22541129293829) (lf 62125695688749) (lf 129757741613220) (lf 3187075)) (node (lf 86321931657349) (lf 35738222026805) (lf 7449960495) (lf 116561118134336)) (node (lf 12819095707) (lf 127557309071496) (lf 3227907) (lf 12819095707)) (node (lf 99517413499013) (lf 68725987057755) (lf 3350935) (lf 99517413499013))) (node (node (lf 253969) (lf 132503030849709) (lf 16175145129) (lf 92369177608216)) (node (lf 10201784466) (lf 68723570745373) (lf 9445818464106941382832) (lf 138553766936676)) (node (lf 53330676293657) (lf 14832771277) (lf 3244301) (lf 53330676293657)) (node (lf 1384489) (lf 123709890928797) (lf 3244363) (lf 1384489))) (node (node (lf 10805715081) (lf 3557187619) (lf 68726792478765) (lf 125354795368476)) (node (lf 10404368998033204142098) (lf 106115691405487) (lf 1007723) (lf 10404368998033204142098)) (node (lf 8265006124671624741008) (lf 1744981) (lf 3195163) (lf 8265006124671624741008)) (node (lf 102816082665643) (lf 53332690051153) (lf 3375457) (lf 102816082665643)))) (node (node (node (lf 2483101701) (lf 4228243495) (lf 6778806307) (lf 3285391)) (node (lf 46732801155093) (lf 170428463464486) (lf 132507057627309) (lf 102266661453876)) (node (lf 990878240020267148) (lf 1459221259950268420) (lf 17249050849) (lf 990878240020267148)) (node (lf 88255274378863047984037892) (lf 1843417) (lf 3424565) (lf 88255274378863047984037892))) (node (node (lf 1188972292932182020) (lf 35737416605737) (lf 1612345847780524070) (lf 3416479)) (node (lf 117110136316053) (lf 33539064504349) (lf 16040935598) (lf 138551351017536)) (node (lf 8191210140627843104918) (lf 181426532859980) (lf 3293443) (lf 8191210140627843104918)) (node (lf 8412490009117514285188) (lf 53332555767837) (lf 3473729) (lf 8412490009117514285188))) (node (node (lf 1302673) (lf 97318390276241) (lf 7315742763) (lf 116558433779736)) (node (lf 48930482233353) (lf 4362592315) (lf 1007667) (lf 48930482233353)) (node (lf 88521357631641) (lf 15906611405) (lf 3260687) (lf 88521357631641)) (node (lf 10920940888539839889416) (lf 121510330736797) (lf 3178833) (lf 10920940888539839889416))) (node (node (lf 14027202705) (lf 417811) (lf 68727060930637) (lf 98967321215016)) (node (lf 120409073885339) (lf 1581121) (lf 1711436586065690716) (lf 120409073885339)) (node (lf 11476967587) (lf 12544200349672429731908) (lf 3490077) (lf 11476967587)) (node (lf 129205167022243) (lf 53332689952801) (lf 3514795) (lf 129205167022243)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 13134568226422340206660) (lf 3457393)) (node (lf 46732801122309) (lf 94905178124558541550665770) (lf 139104127393965) (lf 125356405981236)) (node (lf 4228128799) (lf 14295801989) (lf 17248952545) (lf 4228128799)) (node (lf 99517413499043) (lf 6241869851) (lf 3359031) (lf 99517413499043))) (node (node (lf 10268844169) (lf 35737416572945) (lf 7047258153) (lf 3539325)) (node (lf 117110136283269) (lf 35738221977629) (lf 62129722499121) (lf 138552693194836)) (node (lf 53330676293663) (lf 15705260236) (lf 3482023) (lf 53330676293663)) (node (lf 3154452519) (lf 68725718556701) (lf 3178821) (lf 3154452519))) (node (node (lf 5435957261) (lf 106114751733905) (lf 15906726059) (lf 92369446043676)) (node (lf 7969714099905612644488) (lf 4362592287) (lf 1666398938913718322) (lf 7969714099905612644488)) (node (lf 106113677893785) (lf 62128917192721) (lf 3490067) (lf 106113677893785)) (node (lf 1044931881915957412) (lf 8265136760400524181660) (lf 3391829) (lf 1044931881915957412))) (node (node (lf 82814444134824463330082835) (lf 33538661720085) (lf 68726792429613) (lf 125355600674856)) (node (lf 85837127663781805736280084) (lf 1441187619047604256) (lf 140754468831452) (lf 85837127663781805736280084)) (node (lf 29139809902627) (lf 120960776315076) (lf 3375401) (lf 29139809902627)) (node (lf 97318390292621) (lf 12986944728738600517664) (lf 3424613) (lf 97318390292621))))) (node (node (node (node (lf 141839281831940) (lf 1062946280693907620) (lf 141302345375905) (lf 3408231)) (node (lf 29138736029715) (lf 11363464594523139899412) (lf 139104127639781) (lf 105564659515436)) (node (lf 86322065875085) (lf 1153027620231053472) (lf 8255299679) (lf 86322065875085)) (node (lf 55528357437477) (lf 1777753) (lf 3260715) (lf 55528357437477))) (node (node (lf 11074183301) (lf 16040583343) (lf 129757943210180) (lf 3391859)) (node (lf 99516339626131) (lf 12752216218) (lf 7584210991) (lf 123157785346106)) (node (lf 6375858207) (lf 14564335753) (lf 3187075) (lf 6375858207)) (node (lf 125905692598437) (lf 122060556427418) (lf 3359035) (lf 125905692598437))) (node (node (lf 95118293082253) (lf 91882494582086001678942224) (lf 15638241449) (lf 3473791)) (node (lf 1677910035) (lf 33538661785629) (lf 13577312604388730732592) (lf 131956428636256)) (node (lf 53330676293661) (lf 6241755205) (lf 3178761) (lf 53330676293661)) (node (lf 11275657378) (lf 121510733455517) (lf 3342663) (lf 11275657378))) (node (node (lf 5436219409) (lf 8855301943827497287824) (lf 62129722712109) (lf 116558702215196)) (node (lf 32437673631771) (lf 4228341791) (lf 8389615723) (lf 32437673631771)) (node (lf 123708011454617) (lf 1080987069898653840) (lf 3408153) (lf 123708011454617)) (node (lf 32438613270563) (lf 14967062686) (lf 3277149) (lf 32438613270563)))) (node (node (node (lf 10872832132) (lf 4228259887) (lf 9445746396616225063072) (lf 3359083)) (node (lf 29139004497941) (lf 12148048020) (lf 132507057823917) (lf 125355869110316)) (node (lf 720662262378037388) (lf 55531042086981) (lf 210014103650366) (lf 720662262378037388)) (node (lf 29140078338053) (lf 123709622493337) (lf 3309873) (lf 29140078338053))) (node (node (lf 22541666164741) (lf 35737416622121) (lf 1062977070777794724) (lf 3219847)) (node (lf 99516339658901) (lf 35738222026797) (lf 132507192090799) (lf 1572928)) (node (lf 12819095703) (lf 127557845942408) (lf 3252619) (lf 12819095703)) (node (lf 125906229502117) (lf 68725718605909) (lf 3375425) (lf 125906229502117))) (node (node (lf 385041) (lf 106114751783081) (lf 16175145129) (lf 94568200896536)) (node (lf 10604437650) (lf 1564735) (lf 9445818463007429755056) (lf 138554572243056)) (node (lf 53330676293649) (lf 15906513101) (lf 3162383) (lf 53330676293649)) (node (lf 26940786663461) (lf 123709890863261) (lf 3260747) (lf 26940786663461))) (node (node (lf 11879456905) (lf 3557187603) (lf 68727060930661) (lf 131951865233436)) (node (lf 10404369013426501148690) (lf 106115691405471) (lf 1007707) (lf 10404369013426501148690)) (node (lf 2617548835) (lf 51133264076869) (lf 3244315) (lf 2617548835)) (node (lf 102815948431523) (lf 53332690051105) (lf 3408225) (lf 102815948431523)))) (node (node (node (lf 4630585349) (lf 7449468967) (lf 876643) (lf 3375473)) (node (lf 29139004465157) (lf 170428463464470) (lf 139104127590605) (lf 105565196386356)) (node (lf 990879889489035404) (lf 14295867589) (lf 17249050817) (lf 990879889489035404)) (node (lf 95119098552483) (lf 15101272217) (lf 3473717) (lf 95119098552483))) (node (node (lf 92919001325701) (lf 62125695672361) (lf 1612349146718060582) (lf 3441021)) (node (lf 99516339626117) (lf 68723570860085) (lf 1974385) (lf 1736788)) (node (lf 1318945) (lf 1794253) (lf 3326211) (lf 1318945)) (node (lf 1368103) (lf 68725987057741) (lf 3506497) (lf 1368103))) (node (node (lf 1433745) (lf 106114751766673) (lf 7449960491) (lf 1245208)) (node (lf 10330320810210796666888) (lf 4362592287) (lf 811091) (lf 10330320810210796666888)) (node (lf 106113677910173) (lf 14832738445) (lf 3293455) (lf 106113677910173)) (node (lf 10920940892388331929608) (lf 139103053717661) (lf 3211601) (lf 10920940892388331929608))) (node (node (lf 7674638256168252833928) (lf 3959840787) (lf 68727060930605) (lf 105564391079976)) (node (lf 981871590655615122) (lf 35738221944865) (lf 1711436586065690684) (lf 981871590655615122)) (node (lf 11476983971) (lf 12544200349672429731860) (lf 3522845) (lf 11476983971)) (node (lf 1417261) (lf 53332555800657) (lf 3539297) (lf 1417261)))) (node (node (node (lf 78582687194285503361908741) (lf 12819243183) (lf 13134568226422340206628) (lf 3482023)) (node (lf 83417800140907063963435012) (lf 94905178124558541550665754) (lf 8855504637150434525356) (lf 131953475846196)) (node (lf 6375612447) (lf 15369543813) (lf 17248952513) (lf 6375612447)) (node (lf 125905692565667) (lf 6376087579) (lf 3408183) (lf 125905692565667))) (node (node (lf 11342585993) (lf 62126769446953) (lf 7584161833) (lf 3359103)) (node (lf 7822122132367603810436) (lf 68723839311925) (lf 13577312605488510992464) (lf 1835104)) (node (lf 35736342732825) (lf 5436448837) (lf 3514795) (lf 35736342732825)) (node (lf 335911) (lf 105180088500219139439820828) (lf 3195205) (lf 335911))) (node (node (lf 2214731785) (lf 132504104607913) (lf 130857723322538) (lf 94568469331996)) (node (lf 972865490711134356) (lf 4228341807) (lf 2105577) (lf 972865490711134356)) (node (lf 123705863938201) (lf 1513271052884082704) (lf 3195157) (lf 123705863938201)) (node (lf 1044928033423917192) (lf 1826911) (lf 3424597) (lf 1044928033423917192))) (node (node (lf 10134659219) (lf 11363464594523139899412) (lf 59930162339885) (lf 131952670539816)) (node (lf 85837127663781805736230924) (lf 1441187618913386528) (lf 17181941996) (lf 85837127663781805736230924)) (node (lf 55528088969251) (lf 120960776315028) (lf 3408169) (lf 55528088969251)) (node (lf 130303739125925) (lf 12986944728738332016672) (lf 3457381) (lf 130303739125925))))) (node (node (node (node (lf 1204357) (lf 1062946280693907596) (lf 9445746397716005191888) (lf 3424615)) (node (lf 46730922074131) (lf 1387141674136010772) (lf 130307900350637) (lf 116559775957036)) (node (lf 121506572230805) (lf 1153027620231053472) (lf 210014909087838) (lf 121506572230805)) (node (lf 29139809902597) (lf 53332287332377) (lf 3309867) (lf 29139809902597))) (node (node (lf 13221798021) (lf 8781505959783715651750) (lf 129757943210148) (lf 3252619)) (node (lf 117108525670547) (lf 104466155389082) (lf 7584210991) (lf 131953878499386)) (node (lf 10805829783) (lf 15638077577) (lf 3195139) (lf 10805829783)) (node (lf 99517145063557) (lf 1810525) (lf 3391803) (lf 99517145063557))) (node (node (lf 95118293049477) (lf 97318524526761) (lf 15638241449) (lf 3539327)) (node (lf 2080579607) (lf 68723570810925) (lf 141303419117745) (lf 138553498501216)) (node (lf 35736342700049) (lf 7315628109) (lf 3211529) (lf 35736342700049)) (node (lf 11678318759) (lf 139103053766813) (lf 3162443) (lf 11678318759))) (node (node (lf 82209907429036952849055752) (lf 434227) (lf 68726792478821) (lf 1277980)) (node (lf 32437539397651) (lf 516143) (lf 8389615707) (lf 32437539397651)) (node (lf 123708011454609) (lf 6107603027) (lf 3424537) (lf 123708011454609)) (node (lf 10994520702001000833058) (lf 1843297) (lf 3277151) (lf 10994520702001000833058)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 827491) (lf 3457387)) (node (lf 46731190542357) (lf 12148048020) (lf 139104396091597) (lf 131952938975276)) (node (lf 990879889489084564) (lf 55531042021381) (lf 1720442135247568958) (lf 990879889489084564)) (node (lf 55528894341157) (lf 1777877) (lf 3375413) (lf 55528894341157))) (node (node (lf 22541666230281) (lf 62125695688745) (lf 1612349146718289990) (lf 3375485)) (node (lf 117108525703317) (lf 35738222026781) (lf 16108085482) (lf 125357211287616)) (node (lf 14966579351) (lf 127557846040712) (lf 3260675) (lf 14966579351)) (node (lf 125905692565637) (lf 53332555767885) (lf 3408193) (lf 125905692565637))) (node (node (lf 385055) (lf 132504104607919) (lf 1908905) (lf 98966247473176)) (node (lf 1253401) (lf 4362592315) (lf 1007715) (lf 1253401)) (node (lf 87046200935750735069642768) (lf 14832738501) (lf 3211535) (lf 87046200935750735069642768)) (node (lf 10920688686960707141640) (lf 139103322218653) (lf 3293515) (lf 10920688686960707141640))) (node (node (lf 14026940553) (lf 483379) (lf 62129722662989) (lf 138548935098396)) (node (lf 102815008792731) (lf 105565935485086) (lf 1007675) (lf 102815008792731)) (node (lf 2885984291) (lf 48933972254741) (lf 3277083) (lf 2885984291)) (node (lf 129205167038635) (lf 53332690018385) (lf 3440993) (lf 129205167038635)))) (node (node (node (lf 2483200005) (lf 7449600047) (lf 1876069) (lf 3408241)) (node (lf 46731190509573) (lf 170427658059798) (lf 139104127590573) (lf 116560312827956)) (node (lf 2214846491) (lf 15369609413) (lf 141304224686305) (lf 2214846491)) (node (lf 99517145063587) (lf 1777817) (lf 3506485) (lf 99517145063587))) (node (node (lf 10268778629) (lf 62126769446957) (lf 1908841) (lf 3473789)) (node (lf 117108525670533) (lf 68723570860077) (lf 62129856946225) (lf 123159530176596)) (node (lf 35736342749213) (lf 1925325) (lf 3350935) (lf 35736342749213)) (node (lf 2751782947) (lf 68725987057693) (lf 3522881) (lf 2751782947))) (node (node (lf 1433759) (lf 132504104607917) (lf 109412288176133265261609002) (lf 131951596797976)) (node (lf 10330573015638421454868) (lf 532543) (lf 811059) (lf 10330573015638421454868)) (node (lf 106113677910169) (lf 1712209) (lf 3326223) (lf 106113677910169)) (node (lf 10920940892388331913224) (lf 139103053652125) (lf 3342673) (lf 10920940892388331913224))) (node (node (lf 1543675923) (lf 1482805) (lf 62129722466349) (lf 116559507521576)) (node (lf 1286173) (lf 1441187619047702576) (lf 1711436586065559612) (lf 1286173)) (node (lf 93469629776035) (lf 12544200348022960848916) (lf 3178785) (lf 93469629776035)) (node (lf 26941055131685) (lf 53332555735073) (lf 3375461) (lf 26941055131685)))) (node (node (node (lf 10000343173) (lf 11745452199) (lf 13134550210374361710628) (lf 3506545)) (node (lf 86321931657363) (lf 94905178124557991190806554) (lf 7584211051) (lf 138550545711156)) (node (lf 6375596059) (lf 1026937276964839556) (lf 17248821441) (lf 6375596059)) (node (lf 125906229436579) (lf 104576584825608357357961242) (lf 3424567) (lf 125906229436579))) (node (node (lf 11342651529) (lf 62125695639569) (lf 62129454227497) (lf 3383707)) (node (lf 7822230218758660702340) (lf 35738221912093) (lf 13577312605488510992432) (lf 1867876)) (node (lf 53328528777241) (lf 6241787981) (lf 3522821) (lf 53328528777241)) (node (lf 3154436131) (lf 139103322218715) (lf 3211591) (lf 3154436131))) (node (node (lf 3288473609) (lf 132504104607889) (lf 1941613) (lf 98966515908636)) (node (lf 972865490711134344) (lf 4228341791) (lf 2105561) (lf 972865490711134344)) (node (lf 106113677893777) (lf 16175079633) (lf 3211543) (lf 106113677893777)) (node (lf 1044931881915957384) (lf 6510338139) (lf 3490133) (lf 1044931881915957384))) (node (node (lf 10403094675) (lf 1387141674136125476) (lf 110016382146554406048989228) (lf 138549740404776)) (node (lf 88521223397525) (lf 106115624206496) (lf 17181941980) (lf 88521223397525)) (node (lf 29140078338083) (lf 118761551593620) (lf 3457321) (lf 29140078338083)) (node (lf 130304007577765) (lf 12986944727638820388896) (lf 3506533) (lf 130304007577765))))) (node (node (node (node (lf 1335429) (lf 1062944631225090188) (lf 9445746397716005191840) (lf 3457383)) (node (lf 29139004465171) (lf 1482916) (lf 139104127639725) (lf 1409068)) (node (lf 121506572230797) (lf 140750441808032) (lf 210014909087806) (lf 121506572230797)) (node (lf 55528894308389) (lf 15101272277) (lf 3178801) (lf 55528894308389))) (node (node (lf 1122313) (lf 1450033) (lf 127558718357668) (lf 3449251)) (node (lf 117110136283283) (lf 12550750362) (lf 909419) (lf 138550948364346)) (node (lf 12819112095) (lf 127557846040772) (lf 3219847) (lf 12819112095)) (node (lf 125906229469349) (lf 53332555817045) (lf 3522875) (lf 125906229469349))) (node (node (lf 112711552966797) (lf 106114751783085) (lf 1974505) (lf 85772107743256)) (node (lf 1252017190694215698) (lf 68723570810909) (lf 9445818464107210014896) (lf 131956697071716)) (node (lf 53328528744465) (lf 14027432133) (lf 3227913) (lf 53328528744465)) (node (lf 11678310562) (lf 139103322218709) (lf 3195211) (lf 11678310562))) (node (node (lf 10805715085) (lf 3959857203) (lf 59930565189677) (lf 123155772080156)) (node (lf 10404224882845128286226) (lf 516127) (lf 8389615675) (lf 10404224882845128286226)) (node (lf 8264866511433774596240) (lf 5704933395) (lf 3522841) (lf 8264866511433774596240)) (node (lf 10994736874783114616866) (lf 53332690051161) (lf 3318163) (lf 10994736874783114616866)))) (node (node (node (lf 1409359877) (lf 4228243499) (lf 7181475939) (lf 3309933)) (node (lf 29138736029701) (lf 4228177943) (lf 139104396091565) (lf 138550008840236)) (node (lf 990879889489084556) (lf 1459212463857246212) (lf 17249050865) (lf 990879889489084556)) (node (lf 55528894275589) (lf 14564368537) (lf 3391797) (lf 55528894275589))) (node (node (lf 1188963496839159812) (lf 62126769446959) (lf 1612349146718289958) (lf 3391869)) (node (lf 99516071190661) (lf 68723839311931) (lf 16108085422) (lf 131954281152576)) (node (lf 14966841503) (lf 745549) (lf 3285391) (lf 14966841503)) (node (lf 125906229436549) (lf 68725987057749) (lf 3440961) (lf 125906229436549))) (node (node (lf 148437157003280) (lf 106114751766697) (lf 7449976939) (lf 102264782405656)) (node (lf 18143619751945) (lf 35738356244511) (lf 1007699) (lf 18143619751945)) (node (lf 87046201075363972919820304) (lf 15906480325) (lf 3244303) (lf 87046201075363972919820304)) (node (lf 10920940892388331929636) (lf 139103053717709) (lf 3342667) (lf 10920940892388331929636))) (node (node (lf 11879587985) (lf 417827) (lf 62129722662957) (lf 94569274638376)) (node (lf 102814874558611) (lf 105015844126878) (lf 2072701) (lf 102814874558611)) (node (lf 11208532131) (lf 51132995510293) (lf 3326235) (lf 11208532131)) (node (lf 102816082649251) (lf 53332690018337) (lf 3490145) (lf 102816082649251)))) (node (node (node (lf 4630683653) (lf 11879702699) (lf 57731139018789) (lf 3441009)) (node (lf 46732801187861) (lf 1531963) (lf 130307497500845) (lf 1474612)) (node (lf 2214846487) (lf 15369674949) (lf 141304224555201) (lf 2214846487)) (node (lf 125905424130211) (lf 6376104027) (lf 3522869) (lf 125905424130211))) (node (node (lf 92919001391241) (lf 62125695672337) (lf 7584161893) (lf 3506557)) (node (lf 117110136348821) (lf 35738221977645) (lf 62129856716849) (lf 131955623329876)) (node (lf 35736342749209) (lf 1925339) (lf 3449251) (lf 35736342749209)) (node (lf 3154452519) (lf 68725718556749) (lf 3547567) (lf 3154452519))) (node (node (lf 11678236816) (lf 132503030833297) (lf 16040960235) (lf 138548666662936)) (node (lf 10330573015638421438472) (lf 4362592303) (lf 679987) (lf 10330573015638421438472)) (node (lf 88521223381137) (lf 62128917192781) (lf 3457297) (lf 88521223381137)) (node (lf 792726454291169416) (lf 9298167940976811344076) (lf 3375445) (lf 792726454291169416))) (node (node (lf 1812127763) (lf 33538661834789) (lf 68726792429645) (lf 1376296)) (node (lf 51129237069845) (lf 1441187619047702560) (lf 14020088513050138345532) (lf 51129237069845)) (node (lf 1351717) (lf 12544200349672429617172) (lf 3178789) (lf 1351717)) (node (lf 97318390292645) (lf 53332287299617) (lf 3391845) (lf 97318390292645)))) (node (node (node (lf 11074084997) (lf 12819226795) (lf 13134568224772871192612) (lf 3539313)) (node (lf 99516071190675) (lf 104466155389082) (lf 7584211051) (lf 105565599039546)) (node (lf 4228112407) (lf 2670663) (lf 1157563658807279808) (lf 4228112407)) (node (lf 99517413531813) (lf 14967087323) (lf 3473719) (lf 99517413531813))) (node (node (lf 756688309946753156) (lf 62126769446929) (lf 16175145189) (lf 3408255)) (node (lf 7822230220957683957892) (lf 68723839311917) (lf 13577312605488510795824) (lf 1966192)) (node (lf 35736342732817) (lf 7315529805) (lf 3547567) (lf 35736342732817)) (node (lf 319523) (lf 123709890977949) (lf 3227975) (lf 319523))) (node (node (lf 5435957257) (lf 8855234388183685070992) (lf 62129722712165) (lf 102265050841116)) (node (lf 972865490711117960) (lf 516155) (lf 17181769944) (lf 972865490711117960)) (node (lf 123708011454621) (lf 15101206673) (lf 3277079) (lf 123708011454621)) (node (lf 1044931881915941000) (lf 6510338079) (lf 3539285) (lf 1044931881915941000))) (node (node (lf 84672462880915) (lf 1387141674136125460) (lf 139104396091627) (lf 98967589650476)) (node (lf 88521223397517) (lf 140750441922736) (lf 16980476124) (lf 88521223397517)) (node (lf 55528894275619) (lf 120960574849172) (lf 3522857) (lf 55528894275619)) (node (lf 130303739076749) (lf 123710025212065) (lf 3539301) (lf 130303739076749))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8ec3c782f88c470a44294c1b70c45078e13684ed0ede0a6c28481e3073614a2312c6c10a261aaa311c1b50f35186e250846f0de1186634f85e70d4d17b62b285ec8be317c432d82ab0cbd184613682cd0c1b1e3c17a460b84da0b343c7878c8c0f1ba43c245f1855a0af4340425f80a2097a2f3c51309f9178611784610e51173612782fc8b7f1b5c2cd429f84d209ac2954247848e094c14f45bb8cf211ac33d429f85d60a7c02b43a187420a9a2dbc265052515de13282908323148429585770b9211dc0c845a9840a120419c45338b5214ca2b7c5a90add0cc62f38330809f179c02740038bce000a296c6110a59169631285be8ae318ac2b845258c5614922bfc62b0b75156e315855a8a7b18a429e401b8b6e006a2acc5b70afd136631884d88aaf18c42d240798be201e22a5c61b0a95019630d80648aa7186c30c454f8c36181a22ac63d08a90e7631e839c89b3188c26c44558c1611522a5c60d08a90e762f0839c8663173419840798ab201e2032c55700c9013e2a9804e8a7b152c02745318a9e013a00dc53d0035000e29880028a5b14b400145338a66000a378c4390de11e1e24387868ed309b43b447038a321e8210ec21d0e051f4625087cf881a10ba3e6c79d09e91d5e2af85518aa2013a2c8c3b90b21149629280028c43020408645a78b6e169a2d1c63d0b4501be037875684af18f4310424984ae092402b456b83d60a82294c0e9000614a42b547538ea609fa1a9c35106a608123cac79509e91f2e0c386c68f930b1c159865e8aeb013c2a586290ae90bbe029805105dd164616380970b211f1e27084f48aa318442a847c584ca1e122bec2810afa073a22bc4c909960d4422b833886930d341a483268f8702a406f47c184ca1c123bac4cf06e1164613f85910eea13d23dfc19303d608023dec63309e11eee27085088a4318a429080028f73082425e45478c4a151a3dbc24f05fd1ed613f87b38e160dca39ec4490e79173e2e783308f63061c21e81d48f17103421c87810f16106a3d7c267055209fa3d6c26505291eae1e9837a8ebb0acc3ae45ed8bda0ff23d4c4d109aa13dc3d3c5fb08351e961ca844d007a0caa3d1c3af06e51e86223879f8722137a3cec4cf06e51e6e06280c30dc91e660c3875e8df70acc37d479785021d4e26b83728afb1d4c2be47958ed60dca14fc0ed053d1d6e129824700ad161e1208587009d189e09e83fc8bf71d6c2fd456788d613ca2b2c6270ac914fe29f85668a9b15340274793881a10b23c8c0b705111e3e2d7859d0f0914e629c857c8f1b0ab43c645c98b920cc23c6c13b05ed1e2e2fb857a8f130e140a480d48bc7144c28045cb85560bd2297c5e3066214bc2e542db836e0b6c14845378b22164c29b85390c6617ec27b84cd08351e1e0f682068f0b06ec1484783883613342794781887206ec0e7471989a21c62390c1490e4213ca3bfc09105091df616a82f48c7718ec31e858c8b8b1ba431645238a461714198477b84ce0aa413e4779881a106a3bbc4e109e51dd631386328ee70b54250843b0da51dc602e805b05f11dbe27682988edb1344284476b8c66176e31385da8ed30b7c149476789a213d2211c3170845171e25084ba8ae3171c198453b8a7615c23b2c1eb054d0bae17482ea848b091402b4763889a1cfa3b0c1dd02de077a3afc2650501180615b82bb0d1d15062fa85410c0212842174425892a10920d3c1a7050d1ce61c987388b8318442e0475d89ce13d23adc61b0c691d660cf828685d70bac02b47578436049c02b475582aa015a3a9c5390b251d461ca87368ae714fc2b94427862e109a3a7c6150bef18c42fb4195832a0a1a366c6cd050d1d3624784fa8e9706641434749865a0cac1a3831c8e8f128427085068ad318ac2b44581813e0a22293c1e70b02149c2ae80c68e8b125427d47438dae16b23a0c62b0b011cfe1ca84de8e7b143c26f473b87221ce628884de8e6f144c26f45f98c4e17e22c1c56d0c22160a38cc71905e91cd638a85e88e671ba42bc473181620a22397c0d50b33166431e85608e5b128c395c49d0e53013c198854d0c56171a393c5990a8216ac17b472587920dea391c3d309f91c8637a82fa8bdf17c42f7462f87f218bc31885ea8e3f1bcc30a471d897a141438dc7150c25029e05382888e33141c386c70d0c75168629f85a08e2f110c21247158c7a18ea36ac2870512029c36a46058c0a189c3204713894212f2388c6410b3b189c2ce470f88ba13ea386c63d0b55165e29f85968b1f163c31885628e1717742ca4709877213d2310c62109b1150e02780310a9618a42a14707816e0a2a2aac5c30a6b013c29a85548e0b060413e470382e6071a245c43f09161092380c08105111bfe0c3827c8dfb1b7431945dd8a76177237dc26704fd1bde0a486f68df31bd417b46f785ee13d437ac5ad0de718c431746f1881a060c0dd841b085e1bbe2fa86ed8c7a1802375c5ab0dd318f42cc46e7800a00240d846e58006013c292862b0a9914ae00185298a5614a2371c41b0b261b8630d85fa8dbf099413f45b58a7e16d22ecc6310bb113e61e384f88dbb14dc2c846db89ce13ca36cc0f1054d1b5e318858e8b0f152c31485868dab06540d2800a8da706ec21784d5052107060e084a3085d1b4618b83788d9f08d417a46cd8512027c05781950015) (q (ReplayFast.packedGroup 6 0xa7a421c54d0a62149414f808304fd1de623581870ef117b62f680d68f6702443d986390c66165c2ed87528f6702443b384f5065e133c3d948418bf218cc3bb483f887a061c0e7483d83ca115241dc26b0a4920e611785e10e52138c279462f8c5e13d241bc7150f7520d623287768f2710dc25087928fa310dc3e8451f87ca147a419c3b50f8d20c63bb82d50df120be1848418905b1284340482b857e0bd2397c72f0b6d205640a87ea905312dc02584e90a0d201e057800a897f0be440384be835f0b5c252822f035e142a411c4e91045209e16b822f05f1209625080e50a1613a42c1482389d61ca2410c0ab0511207e013822703ad2076275850486330c641bc404b86b2012a20fc4d3083d206e22e8631830e18c240cc4470e7d205e0a1809705f620563a1827e9027099437f46d1871a1b42408c3c109f9203e0a482f8901b17e430b85c69017057412c83068c1b08ec16a860c8913122427d434d869a10aa404c3c70a2213f2169c2d302720bda348c2bb055e1a4232fc2af0cbd201e2a985b0900b03bc151480384ca0b5414940bb804602ea400c42f085a06e42aa831e8f430f24056837a84e3153c2cf426f84de09c4292457f861e15fc2a246818eee1c7c25e465f85760afc16086910d021e8432f47ff8f3e11e43fec6e10c6a13ca3fdc4f30e3e12ea37ec2b30fce1bf43ae47f984aa0c1a3cfc4790c5515be28c835d0722102a228c29905361144074856f0b9d1c6e220879e835f1c6c26041ab835606bc0ce87f781a2196a3fac0a305150b3e1c283af059e13c23f9c4c3097a0d641ab872c8fe30e143d146f7875e1bda13dc26d05be09ea167c6330bb60dda090c11702420fe208ac2cf022a0bda139c27306ce136208ac11505350b6e13682da85bb09b406282dc8fdf08ac16b82f48fdb17242d2831e8c1f0abc159869288fb0b7c283433188fa0cc430744a98952141a297c239028a0bea1ddc52f07751f8e1db87d588e213c2208c4110fc5127624e842c8a530a44294829285bb0b74149446d881e1f5423685708fd7052417b47db89320ce2247c48f0fb51fa634684890d151f9e133832e8fcb0b9c172854c8fc705ec20d414182820ff23f0c0a30fbf02cc00547dd874e0fe219ec33d06760dda3edc4950d8d1f6616580e48faf125427f439d86ca0e9c1ee839c8237046408d8508829f15d40a746f189da0f7c37842e189da0b8425285068fab103c210830b0ae1000600086768b331da42cc87888fa719bc3d0c74b050e0a240d4871c8f1f16ac3c6c7150c451d3e04886678552199a38ec0a30015188e168862288bf128428243fb87f612dc285440f88be103c20d471186ca0e9c1b9470d89820fc428546f185c61422361c43b09421c72131c05500a2098a351c71b09791a263a1827c8ccf1ebc36b85ad05a20bda331c54f0b2518f616b82d90a6118c620684390835148e1ad85230ba118ae0c1841a8c531d3c25e462389da0392310c1ab050d18661d383ad0b9d184627682d105ea1c34072460b8bee1854389400180021b02303c1bb0872103421845cb8a1219142d0878485570b7c311400180020aac30c45858b7e0a020f3c04f0aa216142b681e701d20a722c1c3dd07be1ca2293c02d028e035a155c0010555127e01581d0891b1a342468338855b0d9c1b942ab85be13f413685130a1e1abc13dc4ed0f0a05b62ce864101cb12842834003836e129414887110a0d0006000826500061ae432b86a701220b340f187ae800705b413282a9059a000c15582ad065e1a142e581810b5609ec37485a30e2a022c04780e485570aa432585cb039b16b436b870480070aa413281f3039a0aac156832f0cc6022c13d818500050cbe048827e855b0b340f142ab839a07cc16682a904ca03d427e85110a1e0aac15684ed0b561ba42d187150ed215dc3b7829b0a12141c06180c5036e06d4229839b062303a42c181e685570aa4132809104fe18f42c641cd859a0aa41328651039a191c04b827f03c7181c2c641cd859a0aa413284fd0a1e1954276823b0efa16ac2d685a30dae0a6c13f80e10c41000600086c081cb1da406181e30092149a000c2ab01ca00040b6c64f09fa144428786a30d4a05243154001800219340b680450166044a0b6c74b01a3033c0054001800213f2067c0a305110006287851103e618c4166859b0b3e1ba42ce85570bb214e42d58641055a0b3427685070a1200040a482f904761afa000c4ed059a1b0c11d84a5093e0be409b81450a7a013c2a885b90b0a17941f0826d065e0e5c1cd829d03ce00040da816d039a073c06880cf087a0c441bb42ad8d6a182c35b404b86ae1ca2001c2cd04da198c156878d09da16ac37485a30e2a1da429382910ede141c061804b036a114c001858503cd039607282ab8c22192c155864e8c2313f4288850f0c221a0435186a50462052416a86288c230b3430885ab0c7b1ba4318c2cd0c4709b43c246118b961a24346860b829208ec17c42ab84620aac30845cb8462172a293c2df04da188c3b440e583e6182c32b864f0c8e09b416682ad09fa143c32a84ed04761df42d586e90b461c543b4829105360a6428381b7036a039407184530a4d182e305865f0d4e04ec27e850f0d4a18ae16a823b0c530be42d586e90dda1dca305c26d059a182c33684fd0a22143c333866b0292) (ReplayFast.packedGroup 6 0x19e43398247040205dc42048b383d622fc0cc856b03fe0a9c07688b2917f07fc0f587650d46041445f869382ee080412386ad030e1a4a45fc6630eca11740ff81eb0ad60b2c4618105117d21064208876917f22fc34c87c509c205b245fc871108322fc2fa46638d461d9419c848108ba07fc0f582a701da09442b582cb020a1b1c357867b048e080445b81770332103434d866308351a8e3b2833909021a8c0ff81eb054e03b4128867b11860414363845d11a61a6c15d88410c61234e0ff81eb054e03b42b5819911651a8e3b28339090207fc0f582a701da09442b5810511861a8c467c2f109de233c468c177033222ea467c2cb03d60804113819a8d4707fc0f582a701da09442b586a302ea087c0e246a383fe07ac3b28339054e03b41288105090222dc46182f108ba15ac16581770d45233615d88130f07164c36e86e10c661e0a463c091075e0e1427886390c66165c2ed87968b1f163c06a48c388521d940f581ff020a231c22e87db0d92230c3df82010cfa066434e82a10596198c31848cb887a182c31848c38eca07ac0ff8105118e1f6c22e81fd118619f412880ed054d23261a8810e9187089c36486cb11860a1c34e48c3887a07ac0c388c30af617dc31848c783d607fc10282470542086c153812905d91c362d786170e1a0be2462c7810e661f12461c1cf036605d20ffc1ff0ad5220e250888284a31efc12882448f9719ec3e5869a8d47138407286a30c7e08ec2fb88770d592306306869a833719e42f0867a820b066c08282068b7316e42d588bf8e2a1d1a45cc26504f910a60f582a1054e04a40ff8765049210a245ac2bb0d2d0416242810483ff07ac3b2804700860ce417582a702520bb410f822303fe116a455c6c10d7e1a5c35e88b90d5516a6243833882070e340814429840a12442d44105892e0ce2081c1eb0eca22ac19c856b054e0b2c09484291162040c459820502ee066424384810f7e040c0828309116922f6072869a916b22dc102845d116a0e941bd80810cee1af421085ff0b2e1e6434b48bb8ce219cc33c867d0cf622e615d887a820f1a6430686ac8207041c081837a9163086c45848b5840a16a422e88b5116f22dc21c843b0d8d22de33c84370cf522d633b88b509c213c431686330dd217e421087c50d3122d634e86c90842198e13286630f0922ce0f5821f040222c612382ec820b0de4082837c88530c5c0cd837908520f442428338915f11ac21048ad8fde13d2455c31307a20de2344c2650d121df2454c4fb06a213f2453c2df05211d9e36b86f30ece09fa049c093053d1d960788764855b02441b94085810a0ab2445c23d045a160a423c2e905491bf61d786fc8a4317643798520908b17643cb48378fd620dc2d548358576211a27ac4e1106a1ddc27a847707521ca22bac2bb0dae1bcc142827d108a222a295c18502f214aa0a6c575029922960d4800a91471db43c24431887210c2331c5a10bfd10c620681bb0f32198c218489b8726226a1d1c0f1074520e611f8838902f0ae440b477988761de2010c44700410e76275839c891b1f6c24647e987161e823edc4870fb5123e24787e8893b0d941b385330b86173c18f849c914310ec11d81ce8b0b0994048858505291d36287874c913f01ec06e41a58e9202bc0d244498892137a44ec1ed054d219e24384fa8e4f1c9c2bb42cd89ce0b3443345fb8bf613da0d8c1b10515226e224851909bd20be41783789133014401b84b981960372025c4b900951ece1c283af05761eca44bc5af05f112de12c84b6912b0f743f6489388de08a425e4891890613ea406c46f101a223a428c2cb10a1223e0c6846f10e1223617f830104962162445c835109d09860ec81db04c11ff623587fd10ed2226239877686530d540138328910f0d2c1b145e189c211ac2f0488581660692441c46b0d01220600580a30cd106960d2828c863b0d3c18e487f8d5a08d4345487d88d621dc2fe85f90bba18cc290487b88d6210443b487985fa089442c487788d621c243ac7e50a9a21ce1ef850890e3103421b841a90df1d840e3486d8d5608d4343486b8d56146c35f4869881a10dc21741df889a00f40ef44b78076077a025c04b096e1152433c26d055e1e142e284f487db18d42a9862d0e2a10dc25085c707da14120edc1d900d6076a432c09701161942431c2c705721ac22dcc2bb04760bd210fc21f044205d20cec19d050d14863ce84f0861f14842dc830e90c3082c1fe83f900c6048c298485f841a08242174087810e09fa42ec17f0a55216e0c3842090b305740a980568987017402f84c290af004c2a144e389c611a427945e1886e1a8a2b7c46b0eed115e1d783850f650d7611f84710bc100861c8851906ba0c9c1968021007e01a4035856f08120e7c22b47358a121cd41fc4855816e1c92351c0e509421a8a429c84d0c7213d2306c1bb05aa138413282bb0aee1834426859b0c72191436b84f309ea141c3dd88130e0a0d1425383970661213613285b50b2e168442682f490a31c5407240db82b202b406d484f89ea13cc1a283a90b91213614881cb04f9212e2708265109a0a440e5827d0b1a1b7438a863310952136270859b0b3a1bcc320884b89ea0fac3dd48498472052c17d443f8a3210fc26f471985aa1834250823b0e31210e16c8842908f0a1413e8845811e))) (q (ReplayFast.packedGroup 6 0x1a5a0d7c50f0e15065e16a84a10a16191432185a10a9e1dca054c2d5072a033433183f701521a1c35e806f0e9a04e40c386bf001608ec21e800d032d02a60d7874d027202a435f4139813a03bc40282a703da07a4176810b021a011c2b540a9847601bc16a86bd0016061c21e813901510fde0d7806f0fae06b41ea83c506db002c10fc0ef113a0ce20d7c2d50cc61a1a054c0a9074a13fc10f8499090e03c419c41ad8fae0f141ea8045035a1e1c19c4197835e17fc322840f0a12142c1b684cd09d612942d6841d05f20c2c0cb41af887a08ec2da805b05f20fdc0d7436d8bee1b5c284876d099a0db4140405b847616d42ac82f900b61ec209cc5e90be617ac38a85b50bee142428582f909d612940a5846d02721532054c0a907f204cc01a80de8b170d9c3da44898a1e1222121c1bb0f9d013e031804f1052162c121476b8572025c3b2c1c505ed065e0cb85ce8deb062437a436d86da107210fc0a9043d1d5602f83fc8df308c415e82f48d6f0b0437c468582860be4118823b0d0a1d3435b4753812e1b7a0cbc139032d1be637c87c68e931dd428347138c7216d4389474385522132351c4e105760ebc42941cd856e0734351471789c21f8c39642ed824e0bb2389c23110551c2e27e88a909f60f1423f83388cc70adc33146f5861a1072372c6e90e2a228a26dc03d062e111419542fb89a2133426d4151815a1eaa09fc2f70b5616b438a86d70eda09f209ac1990015021e15c88330c7216d42cb8086812703b40a84087857204d4049826b010d04d63f7813505ee04fc17d46e3881a10e43cf46cf85821be441943ef87de0bda356c3dd0fb9140e2668503085d196e1dc865a8ccf199c35046a98dae17643a946638462198a353c38f0d6505460a8810a8d470adc11882f48d3f1b0400582bf035306a4343452b8a0e1384360413f847218f209ac135027e14c2049c52b012609f2300c6010d3a0afc33f46938ce20aec33e469182720fe2344c69102d21a72331c2f50b5616b438a86d70eda1c12330c09d0152002a32dc09709c2164426b87948c531e9c279460f82c21d52212c1a30849150632c85410cdd00e601c815701bd182e37987c6853b061c35e416984ea05a430782bb0d3d05a60b486b083c31b0415986a082d30aa435341258d520aec35c4111853a07841004067821a0444092806702d116e63c1827c83df0ebc0f7456b878a0ce22a0c3c50b5113760408309074a0e0226dc6e304f912be30086b1058a1a0a249c8630cda0aec330449189fa22a427d8207077a0ce4243865a803b00741c041ef83de1fc2241c06d00e2077222dc44709bd10a63858280879b10f420d43a387221aea1a9c7c7074a1b421a5c50f0cd50c7628984fa84c70adc367414186b20502130c1a70eb2126a128c437110509260b586e4843f0114088421983761f42049c093050905b60b687c483e308ec30841ef8ed613c20cdc2bf0ffd016e02d8139005f00bc2a38530832f052c29a417584da229a0b9c18703a105c615d8776820f099416a829082071df437a8776800f1b0400386ab0a26041a003c6c105e212cc0b88007032e040c10f849309060bb419c812f078a0e8a0b8c06f05460a84078817102e607c40f783391152136c130400780de0bc410381950966001c0cd84ff09fa117426d84dd04320de41a7849b03e20a9c0768174843312cc18e83270e9201b4443419b8966066c03782f1032a0f541e2833903e20a9c22d80ed08ba05d6176821f02ee05d417884a110e210dc2fc861710da12f2103c51103ff0f3427e419b844612ba0bac2f10d1621fc34c82b70d1105be237888f086e18a2083c80b05d62232081c1970e2d02f644785f90c2e10dc23782350e2502ae08f80d480e7182c438406f8cc60cd4081800703d607fc004806f048e0814100835309220d2c0cc84ad01560bac0ae8073022600e405e40ab83d607fc123820102de21e2037c66311861d940f581ff020a02ac083817500de066c0c98251040e03b4464419b820e07fc3b281eb020a230c33180ab02ea01bc11382cb0ce6066c124849101da081c085819901020864338419b82ea089c165819a84330aec17a81c58e861b7a0bac1eb0f7e08143398491119d041e0558663118613bc3b281eb03fe041415280ed04a219cc16a8107040a080424888d0820f089c124819a8157041c055856a820f041c0e4866311861d940f581ff020a0814100845d092205dc0cc88b70d8e1abc466869a8157041c0e486630eca07ac0ff8105044e01bc0ba81c5040e11741a8849102261b1c05587cb0f15071611382cb020e1d940f581ff020a05dc0cc8429108105d603782270596041c3318103000e1d940f581ff020a00240ba820702ee066405e8841021603b412441758392124413188b0820f07240f581ff020e0664100817504320712083c8c30eca07ac0ff81050a821a4c11d810705aa17822a0c76503d607fc08288c30d46081422e8541047616e22a0c1c9096622dc3568871081a06ec2a046a38eca07ac0ff81051186089c35188b30d5a11ac46548b3918607fc3b281eb020a089c2dcc6a305aa16e2331c76503d607fc19c856b054e03b4331820508b6092410d84ae90831b1c462869a8e671ccc3c046a38d3211ac3c5466383fe07ac3b282a701da09442b582cb1186041435186631166) (q (ReplayFast.packedGroup 6 0x5241c2801b0bd217cc2f586e90e2a14fc2ec80d706ee1e740c2401b82920e1435683fd003619bc3a6867b045e013c322863f0a7e176406b885706ed06160098507041a14c42a68547030a00c200dc385045608ec29a854d0baa0d6c19e833b0682175c2ef801b0dd2062a0b5c38507fa1ab42d585ad0e2a17640b5405f82920e1417c85ab0b5a16bc2d987150bb215942f780c707fa064402f870101ad06461c283fd0d5a1c040b5c3850f3a0cf40b5418b830a19bc3a6867a830b09bc294416b80ca05aa04cc33b067e02620b5c35b0ba617442b8853d09d212a2092c0110d2d006e015801a811f0844217401180221aaa032c507032e1422008c00d002205ac32886b5024a1ae416a8082808313840a48835050a152431e808f0a5e08e401685ab0b5a16c439087150de61f1c42783b309c6113c020850507d201920bec6dd0c6613d2041c4e10fd620dc2d585ad07ba1c5436b86f30a0e05c43e3844f068a173c2e488350e8e06140be818b010614ca0c2c1850b920cc40bf818f0322020e14f8083102906160c38181066105ae008815702d61b1416a82bb01221b7c15d84e10b1a1b7438a85af0c66141c17b82f502e21f1c1068145030906b61dc86b6830b04dc2a68345089e0eac2b8416b801a004432987b30d81004600886b2829b16bc1314129838a098a008c6bb05aa0042060c3a507620d2c27e401182ae0044048826510290046008812900331d3435f401182ae05241c28091003219142da85970a7e168441382f90f12035c02e814d04ee00440608290829b02443af401982ae0e140a48019047e04861ac82f90b6617bc1fe83a509fe117404dc4a1097d00660a48385036e0adc0a4838501221b5c2ec81ad04ee061439780c3018a00642d585af0dd2159414880d702d600440904019870a02443888149104e05340a48827070a024404d837306ee17cc26780190a7e142406b83df0a85061611d8185101e1bac29441b78b5a17ac35681b7037b0eb41ab83fc82530adc34340d98e5a04a406c822f07d212fa0dbc82705f204a41ef83fa835b1c44140879709a21db41d68507032f0f7c396416f87aa15aa0abc00d0ca505361d6812882971b5c422409b81221c440a482ad018e133c04d41218a4a1514018408984d6022204dc09b0a0d041e06b881f05f103060b5879a80eb0d0c1a28420809b00542db8075009901c618b837c80c306ec450405b8e661e12026c2f505ee15dc03082090491003600686ba807313b415486230c22191411f822f0b6a165c2d382f704fe045404b814c801b1aac01c873100190126305863e801b1a5c01c800d009a0e3c0608763007a1134024832d098a077c0ee8177036622e42df8106809b00e4006838f0e7a01261c7803d089a1e94196831300e100e635986ab001a00e4024812105aa1b041d782bb0295012600680490241005e1d787c70c6e17bc06386330bb60b54270862d0e2a141c31c85b50dd21df402d820d009a153426b826f0f46005c1b84049819a012401c86c0813317e42ed841f06e101261d782d504ca0aec04487c70c5a18e431b86e90e2a16d42cb85ef1006041c02d82d30dbe0264024414b8f8e050e31686390e2a16d41f787ba80731acc01c86aa80e30d8c029807110de120a090c6cd0d2d00e600686cd05aa00e40a1876b0d2d00e61ca8665001a1cf401e844d0f4a0cb41a3803906c50136148804d0525031e1ef869081370be41fe820d009d0226044858a8093012406381bd0ead016e0a582f900c60ff2026c04d06e6133c02d85070abe084c2a8404d80ea031c2ae855f0ab6154404d8213002e1d22024c5330a5a14942af80c7009a0124090887509d2186204ec4a102dd00e60ab8039013a22620bcc143057a0bda0a8c2b70e09003600686ba81530b540544139914a0a32054c0a9032d003635586770272003416a86c102661992006c151001a1e4434b415185aa04e40a885ab0dd21f120a8c6c105760bd442582f6827319dc0068139027f1cc434b4139801a0e540a882d50cca050c15c81bb0e4d03ce15080f3054d04d622084228267050c367400d801a1aaa094c72d1046141a06cc50b0a1213ac396400d801a19da02dc367018d00361ca800d02860b5402d80d90d9e1ae206cc14305aa0ec435b86c080b7016c06c82d501521afa02dc2d500b61a1437285aa80b704a402d82d50dca065c2d5869b0df202bc346409f813e201a02dc2d50dca16ac37c805a82530b540a182650572205c09f81cb0e4d03ce09480f2815302a409984d10f0900360068664815f0a24143809f015e04d206cc50f08b50036359800d01b207b2099c4a10876039405486050da5036636082d50d45030615d86c0801b1acc00681ec81531674320859f0a9e06ec21d850301c9003605483df07ba0b54132800d0d4213b43a186450a0e1e1415484ed05aa09940e6859b0dd21b5c2ab85ab0f5e22e414d82990fde02240bc84530621003616a8265039a003435f805b8e9a1a1a006c2d504ca07341ef83dd072a08ec343806f02721984005800d035a1af40c3843d006a0bb411d843d030e0b5406688030aee03040db80d900b604cc2ff82f908da16b42ae86d7018e02243cc42ed8b36167c374859d0bee14e42d586410e1a11b43d884a50ee21532054c2d501521a8413684ed0b9502a605481ed9042) (ReplayFast.packedGroup 6 0x191c32588650251009e01986bf0002001400c806704ea110c16a83e506d2009c32b803907261d8c01e87a50d420cb418d840301ba037c03d800b000e02fa019c6bf00ce00cc360402789c20aec07286450b6a165c2d0802680cf001400c81a70d2d006600c80050002016e226873a8033026c00c403385aa0aec270805b01ca18ec3f340198d7e006400082f100661a2435084ed05a2019c364869904ce01dc3a787e7026e05142c686dd0b461c54319829b0a0e1eec1cd871680ef0f9401c406780ce008c34e87e70f1a1632033c00107ca008c01c869c8067006401986bc80b7024415d84e109420394322863f0b6a1bcc3b382f500ee0bda019c6c1006611ac2708005086e103401182bb05aa178445e82f30c8a18fc32185b50a7e17dc379854f10ee106427887d102ee0dbc1b581b3020d00ce36080050002008c15d82c10c02193432e839300de056c33080df013200cc033800a8047128423584e10eee18b438a82d50a0d006635f800503920bc43ac80230d921a2c43f801908e6040a011c75903921b04178801910da0942002c6770002008c288871b0002008c00280e900b609d428880cd004201f436387cb02221dfa03ec00101d21c62002c0230002144402d80cd00420014350807d03e21afa02dc0230002144438d80010e06008c00081150d420b4402d80e904ce039c0c381e30ef5016e288805b00fb081c084405b8d4201f4073805b015d045628881ff000a03a407381150cd613ec11d845d119504560c38097050a04462c986e1103613ea073c7190d8d02be07381f1015e1952073c1f10d1901f60f8869a80b708c4168818304da016a002c51103fe13f427d88a9077a01f407385a909361164002407d88ba07cc118849b08b2001434c869b030610f40394005854e03cc002800900fa06c2084c0d90be1030e27d84fd115211fc06140e98a220ae415b849081cf19fc06cc4fb09fa22a424380c3877a0ce2060c1770302122c34740238046026e3818000813301bc089810d008a03bc00540778fc60eac117813706ba08fc2a68741046a20e42b8862d0c72104c22a859703ca09a41974067877e0f2c10f40238046013633e80a90d95008e27080230cf60b5407286450c7e16d42cb85a10de601dc03386590fa619c43498027917216dc17b86df022e0132011c02301522302011c0a905aa030404d866b004e0a1c14480cf033a008a013c2d50182026c33581bb09c21b1c04c840d0d1a030c3508175059a09b4013859b0dd20edc1d5855704e616ac32f84e10eee045422840c3819e01bc14380230511030616a84e10caa2084057866b0d1a1c4c03340a38d2619c433d84a10cfa138417888b70b7619e445d868102e2063c0bf823f045e18b431c87150b2e210c072409b827606b2011c0230015026645b86c7081a066a01cc26705a200e201ac0350f850216226803d034900de01b80de80ff1c0c34d4077857e2222033c2c10e11017e02b82230991013e21f869a804f18b401386e9036a05d2013c26d055e138431686390dd2168c38a85b50ed20b6c16e876f05361eec283852f00ee114c1cd81e68003000435d401b81de019c03f400180020bc41b481248003000400bc177050d000617883690002005c3604019857e0b04144805f0cbd005e16a82f106d2005c09983af09c20bc41b480110d2e05241c286f700321cd415783df0d420a241438081004606ac0278085038a028c00d880f045608ec01340858eb206543fb404f8cd21a2c0378880802f0b5400680010cae004434b81330c8e0ebc02787c70286005a027c2bf0cbe0a240db864a804f0ebc27083850a9a15a401385e90bd61764379808509e2039c23b8465073a1ca2013c5350baa0ebc27083fd06b611dc04c87bc8033138415f86f680031aec0ab812500020b540a48385003202341d88179030a006a00cc38505120204027809b0032028c013409b832a019614380230e3a1992013c14904620be400d83a5004d013e1448149070a08d417c812102920e1404085af0aca035406285b30bde06f435685ab0e2a006c1d284ff08ba036200dc5b30bde05241c2804f02d5006633d81af0cb1000616a8157024a006c1d2800100ca026c00c40a38292149c11c8565112d006627e80190a1e1a3204dc149047e1e3c17c4065874a1a8427e850f09fe03041d284ff08ba052411f8359013500060068157024a006c1d283b1075a0e9c0cb818b0002009e27e850f0d7d00062768289000216ac38a86f10a0e0b84395400189da05241c284ef05f2209c113823b0002065403286450a7e168406b8175004e06cc0eb8023033e1fda000c4ed052e000432c866f021209b42cc80c50186028c05980650aa2002c322856d0332169c074811083170e9435084fd0a1e13fc0c880c181821a340c5806f05161fd43ef41918d420ec40c880a900bd06460a481cb05f216ac38a86e90321072e35083b1051208ec02fc1c5032a1d6402f8286838b196433781b780de1f820cbc701024906461d383ad074a052435084fd0a1e13fc145845d0316064414980c501b1064626880648317030434681fb0db21f6a0c2c5af0b6615942f7875501ad031e0ca8665110a034202fc0230fed006e0a4838500be1c04027801b00c601742f6404f87be031c39a85eb0bb21e7200dc05f0e02006c3ac86868037)))) (q (q (ReplayFast.packedGroup 6 0x126c19b81bc81530b1c054416582420bfc0b282ea838f17042f240318afe00c2008c5130021015602a825e838b06940b281b4833713f40a2c1a7033605141f14139887204e2011c46b0045026e276809a81f310ec07c416787ca059a0dec3e507b106e61f283d6836f0f941b141b588121aea0d8c4070d7506be20286ba835b102c35d416582ca1aea0d5c3bf0d75069e1de86ba82c7058c35d41a586be1aea0cdc3ff0d75065e1e586ba832b0f2435d415b82b61aea0c8c38b0d75062e1e386ba830b0e4c35d41838a3a1aea0afc15f0d75060628886ba82fb145c35d4179870e1aea0bac351069905ce28d8818801b113439c800c800f001c4394171830e21ea0b5c2470401055e090815310b21d6c17482fe82ab1ba40ba414d8f520532057c0ef015d00de0b080368233091c3ad81f901da04620a8c2b30db5053629b82828293144c02084fb115209820a2c12f0601050e255805682770b9425287b90aed047e17582a2817b08cc05e405d858e20ca017c1bb04ca0a543e2811f0f0205cc105805d005d04e60dd840d04ca02442c2875f086215f4062858d0b260c7c37685390b86217c0b9802d0a6903ce090811702aa1d6a004c00903d601bc07941118222195208dc3df02360fe209bc08b058e1b7a099c117060209641754129844612c2011c6370bfa008a092c5dd0f3900363a8800c809b14c4394804d081d03f607e808682430c1c180825305d502fe27280be8107020c27e40a9815209f202fc05f02ba2164175812080bf0c04183825d05d50106225825b05fe0c1c02f87610082077202fc12700d20c8c02f40af815e0432035c4e5075213c2028c05100d612e2090c24d05fd04761d886268233021c08740838a26020a04cc169095e01bc3308098821304243714117860e0bfc0b082ea822b1f142e2875c82231afc359851b071e116a084c4790bf5032603d80c8820f1f6c34141038b720bec26a862881f3128c0dc843281cf08f40e940c189da11f205ec181039d02e61dc84f10c6e02342ee837681531b7405440ab813e1d2c2c08138815318cc41940a58bb21bcc3e640a380de192a04dc2e305360474284408790b207a442340118a220042042c027096a1e02041c511001901fe3cc858d00fb1bb410c407786660cdc24d407184ca164202dc58f0dbd013e0ed824503b101360c7885c808308840e3403f8fb6123423f868c804713c426683cc80431e141388606803b0ec407c4007823202aa000c01d00fa008402782d50002143c39180bc8003007434b86bf05aa008c0278149003a0084277807d071a000405e83d306f6016c04080070ccd008e03e802110121aea00ec01d00f9008603e804f0042007435d82d50d82020c34b402180fa0e34000844d00420c5c19386d10802137a010c0210e061afa010c07d0d7a00743608023057601dc32f401d8daa0006060807d0002143c073401b86f20c4c19c40018d82013c066801b003a000400f88b50041007e1c68441062e0cac193806d007e007c21340218cee006c00e86970d7a013c0c380a5009e061c27086bb010e15d40818040803b013c00d80cd00fa0084026801d00e2028c15d80a90d3500761c88441062e1c6c195832700da00fc200801c80e3013c066802100360bc403f80a3053a22aa00dc07d071a021402780cd0d82006c038809a8037013c06682af057e0b0400d86a081371b0433b86bd05aa013c35d809b029220dc3f5852b106216ac25384770dda22543034085809e0334381807d071a0214083807188820c5c195832700da01c405c803e810b01341608084820f01340838679004619ea083c7190d7d000617880110001040e2d6884881d30e3426f407f80fe1a740118698817b1a5c05e86648183030435f40e7915213ec27e847f01870f0419c40c1815219da05fc3ab06ca1e52041c2bb010501de160860100ee197205ec13b01160ae43b2405b80b60dea052c4e105761aec2ba85ad0fd5010616b82d9030e0aec0be804080ef01bc1c4807680370bc4343866500de1c1c05b801b0d3d021642a866480ef0f24392805b863202940054025804a002a027c2f10ca602fc03e805b09b60214329807d00b6013c178800d00ee144433b841501520b543e2859b0dae041a03bc0850ca601f402d804f05e20034061867d05aa09943e280a90b361b2c36b87e90182124c13e404f85e2003433880bf0152013a02dc2f10ca6003408180bd0d9201dc02d867880ef02143298697017a0bc400681030d9203a403b80e6820f09940a8848f09f102f6081865305e2003405e805b0d8102f608180850ca601f434b82f1001a02f4083867b0cfa14641e384fc820f0bc400680bf05aa036415c80e90f4219b206cc8130b7e1f1205ec08505e2194c34b8103001a02f4054867d0cde144406c41038d7a0214329869701860bc4006889b0576008c35f40c3810a1a5c30686768003000434a40bf8726003205ac0a5016a002a00dc01b015f0f441e1821e8137191431f85b50de6212416988ac810b194c398807d80021aca039c43700e5000e172800280ef14540614067872a021201cc2c70cb500ce21b880c804f10e4121401986a21502002c4d306e90006000870300ce001400c84430002009c07487390066024421282d50dbe1b7435f814d0d0d00ce074851106d2195416a81ff0e8a) (q (ReplayFast.packedGroup 6 0x33e21b840d08d612842708309017e13c431686350c6e0fb437687150aa617bc08d842d0a0a039410184bb0fe60c7c1f885a510c102fe1d283b5070202b433240bb828e130c06b40b3856e0b0c0ea86648157065433240a5858e0ee404b814c812b057c332405f8dae17dc379828110b61374278405983f60252020c2c501e61f2201cc2df01b1008601080010d56084c1c686b301d20e0c28d804101561bf4350803900be1992020c4b300021aac109838d0d660e0c074802101761a5c03e80410ca60164332404180021aac28d807d01d200842708213071a1acc1d7805f019e1a840208289020219dc05981090d7a0674005405989c20ebc09e82c9011a20cc3178795014a02fc31686390c660f7c26985eb0c7e15cc2ed803f01f60ddc19d805906b6148c2e884a708d2115429e820f0a0d040e0bb818d050e1a5a074c00102061aaa010c0210d82122435e402180021aac28d802100821122010c677004202ae05d86528043008434b80010d56084c1c6809f0d65008600086ab0a36008422380e88043008407a807d0392105405d80aa80430004355807d0a3604a43598439081a199402f86a109da0aac16f826d0b36008426c85f7063e0d9431582070b7904a600086ab071a084a080c2b3056a034603e8696817705cc0ed40ab850e0a2411e80ba801f10e400740a790de077204fc187027101f61448101013e194c118841503b602ac053824301a201f409484ed0d42055c0b4412980fa034435f8199025101ce43880730bea089c38a87d905fd04a605581db09f60a1c206843702ee07f420d82ff10a217d203ec243014e034435f81990d660e141448081050e103421b8177033e106c0ec85f500fa19f2068c1db015603340808243043e08d4223814305fe07140938129050e13240d4836101a2059a0ccc45d03321afc0a1c1db0156087c11a844705fe132c263812706c2050c094419988d6117405584fb0d8102ae0cc81010156194a0ccc0a70d660664118c2310d790666121838500020a240408199075e21ac143817710f906660008624814f0a1c0d48199014d04be10a812f0455090e1d181db0426090c12380a90d7e092436040a9847e13f445480a8849311ac26f8435050e12840bb81af0bf221da123c2430746091626f84410d79090e0c181da83e70d3c1a8837882d713ec03b816a804b0094343409981321a1a03bc1f300ed025604a8686815702ac343405583e601520abc1570d0d03ce07986868013002434340af815e1a1a11fc8670d0d04860908686847b07cc373404f809e1a1a11dc7450d0d01be0378686820b041434342398f6e1a1a11ac7f90d0d08c63108686845b173434342158eb61a1a021c0430d0d07de0fb868683f307e434341fd83fa1a1a102c4870d0d08062428686808b011434341eb83d61a1a0fdc24f0d0d07a61028686808f011c34341cf892e1a1a0e5c4990d0d0716240868683430684343419383261a1a0ccc1990d0d067e0cf86868357094c34341978306074a0bdc0010d56144c08b413383d21a1a08bc133022d037e100868680f7037403d80de801f06ec01381870c12165c2d085590f32003c017416f88ba125425e82330d0d05ae27e88a9037905a614381cb063a179c24c81fb074206f20b0c26d04ad040e1d1821282031d2c34340fd872a071207cc43b09420d5c37687150406021c28284cd09d21fb42164087887612841ac835707be20042098583112a03e2012c06f0202216404380fd03d203bc07f816b004a0dfa054c1a7067102660ad8169013201bc0d5819706d901860b78646805b09940544017887a03140dd807d0af217d4309802d0206058436080170a9a14c43cd826f0b4a05ec3c08061044e1aac18f8513042a008200bc07d0af206ec21e822d107e073c00b869682c306ec21e8103005a11ac208879b045a128c25e4037889a0e543d2803d062a0cb40db81611132227c01b40a1871a11343d2803d06260cb40db81611132028401b422f8b2e1f9a0d1c1a30d0d029e053800a8457061406e81b5064a137a111c3b30fa905960b2868684430ebc278421f84aa1a1a10cc28f005a040c3cd41af89c218cc30b864109e212ec28283a5035d085616582fe8427146c22d421186020c1c177812b0436015a0f8c18303e1083625081e684131034185849c840f119c23d857084070f7440e408f842a023a0eac6b30d56144c391401b871a006a031c09d111e10dc11485f50bf21bb438a86170f26128418f85c30b4a07542e384bd00c60d5c29a82e7104907562318475112a20742e4413383aa04ca0ffc3e9097507461ca816301bd00fe1da8626802b00fc280400f801e00540e841e7897a079c25d41f182be0c1a0f6c4bd0976082c0f3c0630b0d07960dd87790dde1f420f1c1bb0f59072e2f3831d06a2072a0edc0010d5506460b1819101bd07661d7887c814b0ee405241198c6615ba075c56901d502d6335868d02321a92051c64f0c8e028c05a41d58496183a073c47901cd059612784430346080c10e81d8812b060c0b24005812a0c3400286f4820304040434125870a0ebc04888c709a210a43ce4023870a0ebc048818708d6008c09288c683130b1422b41038312127a073c18d020500b601680e6805308f401481d4835f0f6c1aa81ae83af0bac15041d3889a07361d184de8397) (ReplayFast.packedGroup 6 0x2d635e840d094209b427685a30dda1c5405a829b0f2614341b280e3063e071c1f0403380021aac03786bd0066065c30d867680c701bc03186bc806701bc01980c70cee027630d86bc80671af434b818d00de11bc01984a110e202741ac83570bea08a437687150f26080c18f85bd0b8615c429a84e907be117a05ac4ed02c100e601c86bc816701b41524085886e1af2017c40d0b36167c2fb85390a9e02141e640058762025c21c87990b1a16542c986e90bba14e43708005005d02c611f88a9009213f2057c0210d9502a604c80a880cb0194144405f8396017a00cc4fb003213f201ac2b309ce1b5c2ab86f30df60a6c27b808101c203dc1d2803480d711ac159817102a219d4117863880bf081419c403f80e601aa005c035007e017c0054045812a0482008c1790021002e022800a8153023c02b40778a2601f401084fd09f622a403b80a880230044055837a8137179c0ed406b813607e415240558dba046201dc32b064e00ec0db401388d613cc278822300d6054421b8055081a12ec1ac83f307ea02bc2b085f510ee106413c801301ad02be21b84bd081a1ba4376813b10d209040df85890e8220f42b84041894218b431a86ed0e2a154c0e0845f00820392004c1eb001201ec15340ad81ea059a054c0f50379029608586648137043c332409982a61992021c0430cc901160228664811f05743324047808e1992046c3d10cc9020e1ea866480f703c4332407381da1992036c0ff0cc9017e07786648063061c02f402f830e00ba009c0130061019e10f80b480ab0b140734051870a0472025c0210ca900fe0898664806f04f41c2808d0172148418485630bd6035c194803e806b0434332402781d61f92012c3c50cc9004605b8664801f0004339400d80421afc008800f001a060401281db02c60514108822a804b003c00681db030206140b1819b03610046007800d000200440c0800100421aac08b80508023060404184fb034e03cc083400d806e00040128369082a003c00684ed0d42009c34b84e909d600443878035030e05ec33b4035886e21c42fa85f90dda185c3c985c706ae1fb2013c02100fa02b4355400d8002003434b807d0d5611bc289810300e5003625080350c86153c013800c806b00041b480110e1e128428283df0a0e012c3188034809710dc20685f50bf21bb430b8793011e171c18f83590aa900d62508437081a223c4388419031e05fc01a861303d900f610584bc806b10dc20686ed0f26082418f8257107616f2007c037004a00040258697001e1b04270846b044218b431986350dda1c542fc8553081a10dc250888f0ef2117c07285c7097a0f7c04783590b0d003e012803700961a5c01a803d0cfa0334007403d800200d40cb86b0806b019c012803700961a5c01a818301e61a840808267006e11ac0a8862d0b461c5404d82e10c6a154c0c284df02c6009401e866503e20c04108812e807b10d42358001014a061c1064035804a00dc033818500961a5c01a80370ade18e42cb8185004a000413288130ce600f4036817703260684141800b012e015403d406d83be089c12840358926056c01a809880cf00dc360802500961a5c162818d10f501560ad866480970004355804b030a1b040c18248809701f4237841506d2008402a84e1044218b431986350dda1c542fc855300ce22dc20684a110e2171c22f80e5011e080c25e81f507be012a02ac36900fa1054033861b0cf900de1ca8036809315ac332403783b6008401b81830e7e074c22080490d9202a4028c16306020c1c0cd821b00aa03f402b404980de060c39f844103a619e421a816300a2012434b405180fa08cc2398821105a0b243324037804a01bc01080510d2e01f405784410ea200dc360806d0ced02be03e806f06d20084033867900da1b24056c513104205aa036c23309c211cc11080d90d850146012806f0d7a00842208751006e1b04270867704ca05b413d82cb0d4216443328159100a0bf4028811f03ae03b410b8056809313840b682cb06010096359813f0d660e3c0248025004202b40ed80af0d920c5c220813509be07cc193832b00da060a057c38f0042144c39b843508821b1c057823f09fa22a406140af837602cc05e857b0dae1f02056c0cd009202b4007c4a1001d02b60008021015d02860fd830680930124006c00d0ced012636080258d4e00940ed40418246079a012c025014201bc359818309be10d40b184e1094202b419281ad036a0e940ca83db0082012422f40ad82c6074403d80dd015a032c020812d025606c40da8305074a0d5411387c70e3e1302050c18309be1a5c35980b103220c841be40258042009435980a10d7d02be08886ae8143033c1224025804a1aca049c2df02d9009601080250d7d01be01086be804b033c27780210a3e0284012406d80da06da012c4e109de000443586770d7a01bc22f863f0de6024c239807d0d2e017433280db004a0d4a049c4e1012613c2037c43b09421384037809309e218b431a86ed0aa6021c25d4093862e02fa037c4ef08e611c4230807d11161a5c06c805d0cca02b406d80250f8e0e941bd4025815a07840378025015e032c00580450125036621d84a10c5a18d43768553010e1302050c0210141033e25084e108d6103421b80cf083217d42fc87150c66185c28281ff09e1))) (q (q (ReplayFast.packedGroup 5 0xcc06886bd03ca01ba00bc099011e08541758057026602cc0f4400f801a194a003c04305d5001601086bf0d7a000c0038053006601f434b8187001e0ec404b8005070a04f40a586030bd6014404383f8800b00cc03e8697001e000c35e8007000a014a007c017001d006600086ab0a2600cc05840178d7a000c0038053006601f404f8696801f00cc00086ab001e005c001800704f6014a00bc513047e1a8427e80f300c1003e0038009801a195a003c00300661af4003802100fa1a5c00480230d7d002635e8007006601f434b800309c20034025846b044218cc2fc8778800f0da4003800380061acc00680010d56060c0198009008a00cc00180010d56002404a8183014201f434b8021001e1af435082650202005c37f86dd0c6615bc35f4017806601f434b86bd00de01ac3244011807e0852007c6530066000435580d10012025435e81830142027c00c867c80130024270803300fa01c434b40098d7a194c01980d10012027c00086ab0066003c02c867d00be069c04d400f80021aac0198059063a19f2004c0090d41002e019807c801300cc32980d100421afc15887e70b1a0b7c05a400383b600340058033001e05e401780ab012a004434b8003030606b40d280090d42040401c4009852e0bac0338302800700bc0088697012a00cc0558179001e0bc400b82b30d42002404080a300161af4235843d030e13841b482650f3200c400185950b261b742b1857b0c7e1b84319840f115e0f3420884f109a601d41dd8399072e1eec173821900f20c3c014802b029e034a017c06f0066034400782c7002f1af40058171001f00cc06880330042003c329800b0d7a00560c3802f002e078a007c6cb02fa062c408801480170154007800d00d10026004800a80d301bc35e8055006601a433e846b0c9205e403e81830d2e021420684a1009a06bc05585f9105d01a60be818b1022017c2804055832e076a026c6bd058e015409b403d82660892003c06f006601f400680530d2e1acc35e846b09c2194c1108385012218b431c86330c6a049416781ef0e2a14fc2fc8553082e0c2c1b28367000e02ec396804d007a141a029c677001a1b0400086ab0066144c11c80a1047e049c27e805301060122029c0ad0066144c050806900a607ec22680a680c7015c09982a4806700cc031809d00dd018e00086ab00c60e3433b844d0e6e1b02031c0630067138403786bd00660b242b386350aa618cc2fc862d0e2a0004355846f0942103421b86e30ffa094422f87fb1126106411b81f50676152c33b8583032d018e037809d00021aac03181970ced018e01980010d56018c34b80770d81) (ReplayFast.packedGroup 4 0x18b2003c0130d2e001c16584e102da01ba003c697000e004a007c2df022a0ebc359400789c20014001806f05fa001c04986a0800f08540088073000e0a9406481f702620e7c00740138d2e01bc0098676800f029400380470371004e2708003000200b411684b708ba0b2c17580e50d42099401a863e800b000c0108009071a007c002803a8017023c04c80a905d6085401e400580020014009800a80470b0c3a9401183560bac008400780f60a8c00380a4801f008c0dc400b8016003a019c08f01320bac031400183460002018c16f000100be11d8000805b0594000402b820a0002014c8910001008e0ba8000803f007c0004019833a000200ac2010001004e0e78000801f10ac000400b862a0002004c31700010016222800080071104000c0050d66002c34b81db006600340008009001e000c35e8187005a02bc32b808b00fd00060ed8033000200262898811047e0ce40ed803303960f3c2f140018d7a01bc21b8003081a0004007803300260024270805d08d60102009c06f001e0134360400f83b600643608033001e005403e869705e201bc25086bd086e11ac206800309c2001401980410ade13c400986130c3e185437687150a7e17dc3e880e508be21dc14783e707d609e406a4015801e00cc35e8023015e01f400a86968047)) (q (ReplayFast.packedGroup 3 0xec409e838504ca128416180230d5202243da805b0b2a17ac31f84cf06ca031429d81410182001c07240018002000c0024001801a1b04001802100020ed400580d10012138435f84730d6600dc329400b8002002416386b308ae194a004c01f071a0024001802100760d241bc4007804e0072000c00d00060004002c18303990006000801900c9000636080010d2e001432981890d650016001802100120e3400f803b06660cd4046801a80031b0434b80070152001401080010cee003c3508017006604cc00a807b00da00ac25681c30015000604c821500060004016804f08ba06cc10e80df00da00cc350815102aa) (ReplayFast.packedGroup 2 0x76c00080210006144c3a8800509f613f439b802911520e941c183a3029219dc35f843b094200c4309861d0bde03e41fe8653067204f401240058002000c00283a30e6d001634b80010a26000c3a8800900de001c017800b0ca62194002400b8002144c27e802911520122003c00300021d4400486b2800b)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h43 h58 h60 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u27 := (R (R (R Z4042 u43 43) u91 91) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u51 := (R (R (R Z4142 u43 43) u107 107) u115 115)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1123 u94 94),Z2475,Z3784⟩,⟨Z440,(R (R Z1312 u28 28) u58 58),Z2783,Z4001⟩,⟨Z682,(R (R Z1655 u92 92) u94 94),(R (R Z3210 u94 94) u122 122),Z682⟩,⟨Z875,(R Z2169 u122 122),Z3519,Z875⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1172 71),(R Z2567 u58 58),Z3833⟩,⟨Z470,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u63 (R u51 Z2811 51) 63),(R (R Z4057 u43 43) u107 107)⟩,⟨(R u7 Z723 7),(R u100 Z1860 100),Z3317,(R u7 Z723 7)⟩,⟨Z902,(R u101 Z2311 101),Z3579,Z902⟩⟩,⟨⟨(R Z272 u5 5),Z1203,(R u124 (R u100 Z2687 100) 124),Z3883⟩,⟨Z493,Z1516,(R Z2884 u64 64),(R (R Z4145 u43 43) u107 107)⟩,⟨Z773,(R u37 Z1909 37),Z3341,Z773⟩,⟨(R u51 (R u27 Z935 27) 51),Z2361,Z3647,(R u51 (R u27 Z935 27) 51)⟩⟩,⟨⟨(R u7 Z342 7),Z1232,Z2755,Z3965⟩,⟨Z599,(R u63 Z1568 63),(R u63 (R u57 Z3106 57) 63),Z599⟩,⟨Z801,(R u100 Z2056 100),Z3432,Z801⟩,⟨Z1023,(R (R Z2404 u39 39) u43 43),Z3733,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1135 7),Z2486,Z3792⟩,⟨Z450,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2790,Z4010⟩,⟨Z689,Z1712,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z689⟩,⟨Z880,(R u124 Z2261 124),Z3546,Z880⟩⟩,⟨⟨Z153,Z1186,(R (R Z2592 u113 113) u122 122),Z3866⟩,⟨Z477,Z1501,(R u63 Z2821 63),Z4070⟩,⟨(R u71 Z745 71),(R u100 (R Z1867 u99 99) 100),Z3321,(R u71 Z745 71)⟩,⟨Z907,Z2332,Z3613,Z907⟩⟩,⟨⟨(R u7 Z304 7),Z1212,(R u124 Z2691 124),Z3940⟩,⟨(R (R (R Z543 u67 67) u91 91) u107 107),Z1520,Z2910,Z4156⟩,⟨Z777,(R u101 Z1933 101),Z3375,Z777⟩,⟨Z970,Z2368,Z3665,Z970⟩⟩,⟨⟨(R u71 Z365 71),(R u57 Z1244 57),Z2762,Z3974⟩,⟨(R Z621 u5 5),Z1581,(R u63 (R u57 Z3116 57) 63),(R Z621 u5 5)⟩,⟨Z809,Z2117,Z3443,Z809⟩,⟨Z1051,Z2437,Z3758,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1146 7),(R u57 Z2497 57),Z3823⟩,⟨Z456,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2795,Z4018⟩,⟨(R Z703 u94 94),(R (R Z1735 u33 33) u36 36),(R u124 Z3302 124),(R Z703 u94 94)⟩,⟨Z887,(R u124 (R u100 Z2266 100) 124),Z3566,Z887⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z1193,(R (R u51 Z2618 51) u59 59),Z3875⟩,⟨Z482,Z1506,(R (R (R Z2858 u103 103) u115 115) u127 127),Z4077⟩,⟨Z754,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3325,Z754⟩,⟨Z913,Z2342,Z3617,Z913⟩⟩,⟨⟨(R u71 Z320 71),Z1220,(R u37 Z2710 37),Z3951⟩,⟨Z564,(R u63 Z1557 63),(R u57 Z2925 57),Z564⟩,⟨Z785,(R u101 Z1939 101),Z3386,Z785⟩,⟨(R Z994 u28 28),Z2373,Z3689,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 Z370 71),(R u57 (R u27 Z1251 27) 57),Z2767,Z3981⟩,⟨Z635,Z1606,(R (R Z3179 u58 58) u64 64),Z635⟩,⟨(R u65 Z843 65),(R Z2138 u58 58),Z3456,(R u65 Z843 65)⟩,⟨Z1067,Z2444,Z3763,Z1067⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1161 71),(R Z2562 u58 58),Z3829⟩,⟨Z460,Z1469,Z2799,Z4028⟩,⟨(R u7 Z713 7),(R u100 Z1753 100),(R u124 Z3307 124),(R u7 Z713 7)⟩,⟨Z895,(R u37 Z2285 37),Z3572,Z895⟩⟩,⟨⟨(R u100 Z185 100),Z1199,(R u51 Z2651 51),Z3879⟩,⟨Z486,Z1512,Z2875,Z4138⟩,⟨Z768,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3335,Z768⟩,⟨(R u51 Z924 51),Z2348,Z3632,(R u51 Z924 51)⟩⟩,⟨⟨(R u7 Z338 7),Z1225,(R u101 Z2736 101),Z3960⟩,⟨Z594,(R u63 Z1563 63),(R (R (R u57 Z2929 57) u58 58) u59 59),Z594⟩,⟨Z796,Z2031,Z3408,Z796⟩,⟨(R Z1018 u92 92),Z2377,Z3708,(R Z1018 u92 92)⟩⟩,⟨⟨Z410,Z1305,Z2771,Z3993⟩,⟨Z675,(R (R Z1631 u28 28) u64 64),(R (R Z3205 u122 122) u125 125),Z675⟩,⟨Z866,(R (R Z2164 u105 105) u122 122),Z3508,Z866⟩,⟨Z1105,(R Z2458 u64 64),Z3778,Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1124 u94 94),Z2481,Z3786⟩,⟨Z443,(R Z1313 u58 58),Z2784,Z4002⟩,⟨Z683,(R Z1656 u94 94),(R u63 Z3225 63),Z683⟩,⟨Z877,Z2223,Z3522,Z877⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1175 71),(R (R Z2588 u113 113) u122 122),Z3835⟩,⟨Z472,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u51 Z2813 51),Z4058⟩,⟨(R u7 Z725 7),(R u100 Z1862 100),Z3318,(R u7 Z725 7)⟩,⟨Z903,(R (R Z2325 u105 105) u125 125),Z3589,Z903⟩⟩,⟨⟨Z287,Z1205,(R u124 Z2688 124),Z3884⟩,⟨(R u27 Z496 27),Z1517,(R Z2885 u64 64),Z4149⟩,⟨Z774,(R u37 Z1910 37),Z3351,Z774⟩,⟨(R (R (R Z967 u67 67) u91 91) u115 115),Z2362,Z3651,(R (R (R Z967 u67 67) u91 91) u115 115)⟩⟩,⟨⟨(R u7 Z344 7),Z1233,Z2757,Z3971⟩,⟨Z602,(R u63 Z1569 63),(R u57 Z3110 57),Z602⟩,⟨Z803,(R Z2061 u103 103),Z3433,Z803⟩,⟨Z1028,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3746,Z1028⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1137 7),Z2487,Z3801⟩,⟨Z452,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2792,Z4011⟩,⟨(R Z699 u94 94),Z1729,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z699 u94 94)⟩,⟨Z881,Z2262,Z3550,Z881⟩⟩,⟨⟨Z155,Z1187,(R Z2593 u122 122),Z3868⟩,⟨Z478,Z1502,Z2836,(R (R Z4071 u43 43) u107 107)⟩,⟨(R u71 Z748 71),(R u100 (R Z1868 u99 99) 100),Z3322,(R u71 Z748 71)⟩,⟨Z908,Z2335,Z3614,Z908⟩⟩,⟨⟨(R u7 Z305 7),Z1213,(R u100 Z2692 100),Z3941⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z1553,Z2911,Z4163⟩,⟨Z778,(R u101 Z1934 101),Z3382,Z778⟩,⟨Z971,Z2370,Z3666,Z971⟩⟩,⟨⟨(R u71 Z366 71),(R u57 Z1245 57),Z2764,Z3976⟩,⟨(R Z625 u5 5),Z1582,(R u63 (R u57 Z3117 57) 63),(R Z625 u5 5)⟩,⟨(R u1 Z814 1),Z2128,Z3445,(R u1 Z814 1)⟩,⟨Z1054,Z2439,Z3759,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1148 7),(R u57 (R u51 Z2499 51) 57),Z3826⟩,⟨Z457,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2796,Z4019⟩,⟨(R Z704 u94 94),(R u100 Z1749 100),(R u124 Z3303 124),(R Z704 u94 94)⟩,⟨Z891,(R u124 Z2268 124),Z3568,Z891⟩⟩,⟨⟨Z181,Z1195,(R (R u51 Z2619 51) u59 59),Z3876⟩,⟨Z483,Z1507,Z2859,(R (R Z4132 u43 43) u107 107)⟩,⟨Z758,(R u101 Z1891 101),Z3327,Z758⟩,⟨Z917,Z2343,Z3618,Z917⟩⟩,⟨⟨(R u71 Z321 71),Z1222,(R u37 Z2716 37),(R (R Z3952 u43 43) u107 107)⟩,⟨(R Z567 u28 28),(R u27 Z1559 27),(R u57 Z2926 57),(R Z567 u28 28)⟩,⟨Z787,(R u101 Z1940 101),Z3388,Z787⟩,⟨(R Z995 u28 28),Z2374,Z3690,(R Z995 u28 28)⟩⟩,⟨⟨Z386,(R u57 Z1254 57),Z2768,Z3984⟩,⟨(R Z647 u69 69),Z1620,(R (R Z3180 u58 58) u64 64),(R Z647 u69 69)⟩,⟨(R u65 Z849 65),(R Z2140 u58 58),Z3458,(R u65 Z849 65)⟩,⟨Z1076,Z2446,Z3764,Z1076⟩⟩⟩,⟨⟨⟨Z61,(R u71 Z1163 71),(R Z2563 u58 58),Z3830⟩,⟨Z461,Z1470,Z2802,Z4030⟩,⟨(R u7 Z714 7),(R u100 Z1754 100),(R u124 Z3308 124),(R u7 Z714 7)⟩,⟨Z897,(R u37 Z2291 37),Z3574,Z897⟩⟩,⟨⟨(R u100 Z186 100),Z1200,(R u51 Z2654 51),Z3880⟩,⟨Z488,Z1513,(R Z2880 u64 64),(R (R Z4140 u43 43) u107 107)⟩,⟨Z770,(R u37 Z1906 37),Z3337,Z770⟩,⟨(R u51 (R u27 Z926 27) 51),Z2351,Z3633,(R u51 (R u27 Z926 27) 51)⟩⟩,⟨⟨(R u7 Z339 7),Z1226,(R (R Z2748 u113 113) u125 125),Z3961⟩,⟨(R Z595 u92 92),(R u27 Z1564 27),(R u124 (R u123 Z3083 123) 124),(R Z595 u92 92)⟩,⟨Z797,(R (R Z2034 u36 36) u39 39),Z3413,Z797⟩,⟨(R Z1020 u92 92),Z2382,Z3710,(R Z1020 u92 92)⟩⟩,⟨⟨(R u65 Z415 65),(R Z1309 u28 28),Z2772,Z3995⟩,⟨Z678,(R (R Z1632 u28 28) u64 64),(R (R (R Z3206 u94 94) u122 122) u125 125),Z678⟩,⟨Z868,(R (R Z2166 u105 105) u122 122),Z3509,Z868⟩,⟨Z1109,(R Z2460 u64 64),Z3780,Z1109⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1126 u94 94),Z2482,Z3787⟩,⟨Z444,(R (R Z1314 u28 28) u58 58),Z2786,Z4008⟩,⟨Z685,(R Z1657 u92 92),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z685⟩,⟨Z878,Z2236,Z3524,Z878⟩⟩,⟨⟨(R u65 Z71 65),Z1177,(R (R Z2589 u113 113) u122 122),Z3854⟩,⟨Z473,(R (R Z1497 u94 94) u125 125),(R u63 Z2815 63),Z4061⟩,⟨(R u71 Z736 71),(R u100 Z1863 100),Z3319,(R u71 Z736 71)⟩,⟨Z904,Z2329,Z3591,Z904⟩⟩,⟨⟨Z290,Z1209,(R u100 Z2689 100),Z3886⟩,⟨(R u27 Z499 27),Z1518,Z2905,Z4151⟩,⟨Z775,(R u37 Z1913 37),Z3352,Z775⟩,⟨(R (R (R Z968 u67 67) u91 91) u115 115),Z2365,Z3661,(R (R (R Z968 u67 67) u91 91) u115 115)⟩⟩,⟨⟨Z360,(R u57 (R u27 Z1239 27) 57),Z2758,(R (R Z3972 u43 43) u107 107)⟩,⟨Z605,(R u63 (R u27 Z1571 27) 63),(R u57 Z3111 57),Z605⟩,⟨Z804,(R u57 Z2070 57),Z3434,Z804⟩,⟨(R Z1044 u5 5),Z2435,Z3754,(R Z1044 u5 5)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1139 7),(R u57 (R u51 Z2490 51) 57),Z3806⟩,⟨Z453,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2793,Z4013⟩,⟨(R Z701 u94 94),Z1732,(R u63 (R Z3237 u59 59) 63),(R Z701 u94 94)⟩,⟨Z882,(R u124 (R u100 Z2263 100) 124),Z3563,Z882⟩⟩,⟨⟨Z158,Z1189,(R (R u51 Z2615 51) u59 59),Z3873⟩,⟨Z479,Z1503,(R (R (R Z2853 u103 103) u115 115) u127 127),Z4073⟩,⟨(R u71 Z749 71),(R u100 (R Z1869 u99 99) 100),Z3323,(R u71 Z749 71)⟩,⟨Z909,Z2340,Z3615,Z909⟩⟩,⟨⟨(R u7 Z314 7),Z1217,(R u124 (R u100 Z2693 100) 124),Z3942⟩,⟨Z546,(R u27 Z1554 27),(R u57 Z2923 57),Z546⟩,⟨Z780,(R u101 Z1936 101),Z3384,Z780⟩,⟨(R Z991 u28 28),Z2371,Z3668,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 Z367 71),(R u57 (R u27 Z1248 27) 57),Z2765,Z3978⟩,⟨Z628,(R (R Z1604 u91 91) u127 127),(R u63 (R u57 Z3118 57) 63),Z628⟩,⟨(R u1 Z817 1),Z2132,Z3446,(R u1 Z817 1)⟩,⟨Z1058,Z2440,Z3760,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1149 7),Z2541,Z3827⟩,⟨Z458,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2797,Z4025⟩,⟨(R u7 Z707 7),(R u100 Z1750 100),Z3304,(R u7 Z707 7)⟩,⟨Z892,(R u124 (R u100 Z2269 100) 124),Z3569,Z892⟩⟩,⟨⟨(R u100 Z182 100),Z1197,Z2647,Z3877⟩,⟨Z484,Z1509,Z2863,Z4133⟩,⟨Z761,(R u101 Z1892 101),Z3328,Z761⟩,⟨(R u27 Z919 27),Z2345,Z3619,(R u27 Z919 27)⟩⟩,⟨⟨(R u71 Z330 71),Z1223,Z2722,Z3956⟩,⟨(R Z569 u28 28),(R u63 (R u27 Z1560 27) 63),(R u57 Z2927 57),(R Z569 u28 28)⟩,⟨Z790,Z2011,Z3390,Z790⟩,⟨(R Z996 u28 28),Z2375,Z3696,(R Z996 u28 28)⟩⟩,⟨⟨(R u1 Z389 1),Z1288,Z2769,Z3990⟩,⟨Z652,(R (R Z1628 u28 28) u64 64),(R (R Z3181 u58 58) u64 64),Z652⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2142 u58 58),Z3469,(R (R Z859 u89 89) u113 113)⟩,⟨Z1077,Z2450,Z3775,Z1077⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1167 71),(R Z2565 u58 58),Z3831⟩,⟨Z467,Z1473,(R u51 Z2807 51),Z4032⟩,⟨(R u7 Z720 7),(R Z1763 u97 97),(R u124 Z3309 124),(R u7 Z720 7)⟩,⟨Z899,Z2299,Z3575,Z899⟩⟩,⟨⟨(R u100 Z187 100),Z1201,Z2660,Z3881⟩,⟨Z490,Z1514,(R Z2881 u64 64),(R (R Z4141 u43 43) u107 107)⟩,⟨Z771,(R u37 Z1907 37),Z3338,Z771⟩,⟨(R u27 Z928 27),Z2358,Z3644,(R u27 Z928 27)⟩⟩,⟨⟨(R u7 Z340 7),Z1228,Z2753,Z3962⟩,⟨(R Z597 u92 92),(R u27 Z1565 27),(R u124 (R u123 Z3084 123) 124),(R Z597 u92 92)⟩,⟨Z798,(R u100 Z2054 100),Z3424,Z798⟩,⟨(R Z1021 u92 92),(R u63 Z2385 63),Z3713,(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z1310 u28 28) u58 58),Z2776,Z3997⟩,⟨Z679,(R (R Z1653 u92 92) u94 94),(R (R (R Z3207 u94 94) u122 122) u125 125),Z679⟩,⟨Z869,(R (R Z2167 u105 105) u122 122),Z3512,Z869⟩,⟨Z1115,(R Z2461 u64 64),Z3782,Z1115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1127 u94 94),Z2484,Z3789⟩,⟨Z446,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2788,(R (R Z4009 u43 43) u107 107)⟩,⟨Z687,(R (R Z1658 u92 92) u94 94),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z687⟩,⟨Z879,(R u100 Z2260 100),Z3545,Z879⟩⟩,⟨⟨Z141,Z1182,(R (R Z2591 u113 113) u122 122),Z3861⟩,⟨Z476,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u63 (R u51 Z2817 51) 63),Z4063⟩,⟨(R u71 Z739 71),(R u100 (R Z1865 u99 99) 100),Z3320,(R u71 Z739 71)⟩,⟨Z905,Z2330,Z3596,Z905⟩⟩,⟨⟨Z293,Z1210,(R u124 (R u100 Z2690 100) 124),Z3939⟩,⟨(R (R Z515 u3 3) u43 43),Z1519,Z2907,Z4154⟩,⟨Z776,(R u101 Z1932 101),Z3353,Z776⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),Z2367,Z3663,(R (R (R Z969 u67 67) u91 91) u115 115)⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z1242 57),Z2760,Z3973⟩,⟨(R Z620 u5 5),(R u63 (R u27 Z1572 27) 63),(R u57 Z3112 57),(R Z620 u5 5)⟩,⟨Z806,(R u57 Z2074 57),Z3439,Z806⟩,⟨(R Z1046 u5 5),Z2436,Z3756,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1143 7),(R u57 Z2493 57),Z3816⟩,⟨Z454,(R u27 Z1358 27),Z2794,Z4015⟩,⟨(R Z702 u94 94),(R (R Z1734 u33 33) u36 36),(R u124 Z3301 124),(R Z702 u94 94)⟩,⟨Z884,(R u124 Z2265 124),Z3564,Z884⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z1191,(R (R u51 Z2616 51) u59 59),Z3874⟩,⟨Z480,Z1504,(R (R (R Z2857 u103 103) u115 115) u127 127),Z4075⟩,⟨(R u71 Z751 71),(R u37 Z1875 37),Z3324,(R u71 Z751 71)⟩,⟨Z910,Z2341,Z3616,Z910⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1219,(R u37 Z2703 37),Z3944⟩,⟨Z557,Z1556,(R u57 Z2924 57),Z557⟩,⟨Z782,(R u101 Z1937 101),Z3385,Z782⟩,⟨(R Z992 u28 28),Z2372,Z3670,(R Z992 u28 28)⟩⟩,⟨⟨(R u71 Z368 71),(R u57 (R u27 Z1250 27) 57),Z2766,Z3980⟩,⟨Z631,(R (R Z1605 u91 91) u127 127),Z3158,Z631⟩,⟨(R u65 Z840 65),Z2135,Z3449,(R u65 Z840 65)⟩,⟨Z1060,Z2442,Z3762,Z1060⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1158 71),Z2557,Z3828⟩,⟨Z459,Z1447,Z2798,(R (R Z4026 u43 43) u107 107)⟩,⟨(R u7 Z710 7),(R u100 Z1752 100),Z3306,(R u7 Z710 7)⟩,⟨Z894,(R u37 Z2278 37),Z3570,Z894⟩⟩,⟨⟨Z184,Z1198,(R u51 Z2648 51),Z3878⟩,⟨Z485,Z1511,Z2869,Z4136⟩,⟨Z764,(R u101 Z1901 101),Z3333,Z764⟩,⟨(R u27 Z922 27),Z2346,Z3620,(R u27 Z922 27)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1224,(R u101 Z2729 101),Z3958⟩,⟨(R Z572 u28 28),(R u63 Z1562 63),(R u57 Z2928 57),(R Z572 u28 28)⟩,⟨Z795,Z2025,Z3395,Z795⟩,⟨(R Z1017 u92 92),Z2376,Z3707,(R Z1017 u92 92)⟩⟩,⟨⟨(R u1 Z398 1),Z1293,Z2770,(R (R Z3991 u43 43) u107 107)⟩,⟨Z659,(R (R Z1629 u28 28) u64 64),(R Z3183 u58 58),Z659⟩,⟨Z864,(R Z2143 u58 58),Z3488,Z864⟩,⟨Z1103,Z2453,Z3776,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1169 71),(R Z2566 u58 58),Z3832⟩,⟨Z469,(R (R Z1494 u89 89) u94 94),(R u63 Z2808 63),Z4050⟩,⟨(R u7 Z722 7),(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),(R Z3314 u127 127),(R u7 Z722 7)⟩,⟨Z901,(R u101 Z2304 101),Z3577,Z901⟩⟩,⟨⟨(R Z188 u67 67),Z1202,(R u124 Z2684 124),Z3882⟩,⟨Z491,Z1515,(R Z2883 u64 64),(R (R Z4143 u43 43) u107 107)⟩,⟨Z772,(R u37 Z1908 37),Z3339,Z772⟩,⟨(R u51 (R u27 Z932 27) 51),Z2359,Z3645,(R u51 (R u27 Z932 27) 51)⟩⟩,⟨⟨(R u7 Z341 7),Z1231,Z2754,Z3964⟩,⟨(R Z598 u92 92),(R u63 (R u27 Z1566 27) 63),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R Z598 u92 92)⟩,⟨Z800,(R u100 Z2055 100),Z3427,Z800⟩,⟨(R Z1022 u92 92),(R u63 Z2392 63),Z3715,(R Z1022 u92 92)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z1311 u28 28) u58 58),Z2781,Z3999⟩,⟨Z680,(R (R Z1654 u92 92) u94 94),(R (R (R Z3209 u94 94) u122 122) u125 125),Z680⟩,⟨Z873,(R (R Z2168 u105 105) u122 122),Z3515,Z873⟩,⟨Z1121,Z2465,Z3783,Z1121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
