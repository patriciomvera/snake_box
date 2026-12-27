import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2479496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551887888456) (lf 57349) (lf 57349)) (lf 6936768500368374268044) (lf 6241869851) (lf 1153060609204256956)) (node (lf 1302663) (lf 105016045559979) (lf 59380406698052) (lf 3326251)) (node (lf 1220745) (lf 125907571875973) (lf 139104396091627) (lf 16107044871)) (node (lf 1335331) (lf 1958095) (lf 9445818464107210014928) (lf 14227767350))) (node (node (node (lf 4630814725) (lf 17046683727) (lf 4630814725) (lf 4630814725)) (lf 11745452199) (lf 68725718556701) (lf 9445881521099734106302)) (node (lf 14026940553) (lf 139100906021021) (lf 56631426072614) (lf 3260753)) (node (lf 981886983952621714) (lf 8486466157489704943750) (lf 9298240007368016167084) (lf 116558702215196)) (node (lf 55528894275589) (lf 8855378520966094717072) (lf 2023651) (lf 123157785346106))) (node (node (node (lf 1122439) (lf 126458870415456) (lf 1122439) (lf 1122439)) (lf 16174686383) (lf 140202699579551) (lf 3219847)) (node (lf 12013723795) (lf 69823216705567) (lf 132506789388489) (lf 3219847)) (node (lf 2214846491) (lf 876623) (lf 140203907735787) (lf 13892943916)) (node (lf 15503581351) (lf 134154714497220) (lf 2056315) (lf 16107044928))) (node (node (lf 95118293082253) (lf 29140480991253) (lf 140752589553824) (lf 3227925)) (node (lf 14295408773) (lf 811075) (lf 68727060930667) (lf 13422362631)) (node (lf 8191210140627843104918) (lf 6241755205) (lf 508967238280806448) (lf 1695796)) (node (lf 102816082649251) (lf 1108003719927611542) (lf 16846250171) (lf 15435874371)))) (node (node (node (node (lf 1204357) (lf 14362001487) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 14967070875) (lf 69827176546398)) (node (lf 927837191354318982) (lf 105015911276699) (lf 59380406452260) (lf 3277119)) (node (lf 10404368998033204142098) (lf 125908377182341) (lf 139104127639725) (lf 17046683655)) (node (lf 2886000675) (lf 62128917192777) (lf 9445818464106941382832) (lf 15435874358))) (node (node (node (lf 10000375941) (lf 125358553464916) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 69825498701855) (lf 9408965512754617893054)) (node (lf 7674638256168252833928) (lf 1564735) (lf 9076870068535266394310) (lf 3318163)) (node (lf 414348759850500108) (lf 110514274869385) (lf 9298240007367613317292) (lf 126454307012636)) (node (lf 125905692565667) (lf 14430150867) (lf 2056403) (lf 138550948364346))) (node (node (node (lf 1188959098322862084) (lf 126459138850916) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16174686353) (lf 1843297) (lf 3285391)) (node (lf 1220629) (lf 105015844126878) (lf 7449976939) (lf 11543830572)) (node (lf 2080595991) (lf 1695949) (lf 140203907735727) (lf 125355869110316)) (node (lf 1368201) (lf 1098995421161226388) (lf 8389615675) (lf 13423370312))) (node (node (lf 112711552835717) (lf 3557064724) (lf 6778806307) (lf 3195163)) (node (lf 47832446984211) (lf 1859779) (lf 68727060930661) (lf 1105999)) (node (lf 35736342732817) (lf 15906513101) (lf 141303419363565) (lf 15301640244)) (node (lf 837765199746654370) (lf 712789) (lf 68727664902236) (lf 16912449603)))) (node (node (node (node (lf 1335431) (lf 15301640271) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 68725987057755) (lf 141304358985967)) (node (lf 3288473609) (lf 7010609527555859234970) (lf 8707908163813707907236) (lf 3227973)) (node (lf 102814874558611) (lf 8412670172895966150788) (lf 139104396091597) (lf 10469425180)) (node (lf 12013854883) (lf 132505178579145) (lf 811059) (lf 12482773050))) (node (node (node (lf 13221666949) (lf 139652204838996) (lf 13221666949) (lf 13221666949)) (lf 35737416622125) (lf 105785658223678075989245982) (lf 141304224686305)) (node (lf 3422724115) (lf 69823350956091) (lf 9076870068535266164902) (lf 3211631)) (node (lf 103914386137229) (lf 936859236700815496) (lf 69826572574823) (lf 11543150636)) (node (lf 125905692565637) (lf 14430134419) (lf 1728691) (lf 13422362688))) (node (node (node (lf 13490004101) (lf 131956831289446) (lf 13490004101) (lf 13490004101)) (lf 3959857203) (lf 6510223393) (lf 3211529)) (node (lf 46732801187861) (lf 35738356162593) (lf 7449960491) (lf 1105974)) (node (lf 12819112095) (lf 1794255) (lf 8855513644349823500462) (lf 139649520484396)) (node (lf 1908873) (lf 52232641470487) (lf 114248139091603012690067514) (lf 14227767363))) (node (node (lf 385041) (lf 30239925518358) (lf 15369789603) (lf 3277089)) (node (lf 14429642899) (lf 55530236715013) (lf 68727060930605) (lf 14362001415)) (node (lf 10805829789) (lf 1695823) (lf 132507192074417) (lf 17046683700)) (node (lf 59926403964965) (lf 6510256201) (lf 141304224768237) (lf 13422420040)))) (node (node (node (node (lf 873787397950718084) (lf 16107044943) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 68725987057749) (lf 140204310388927)) (node (lf 10805715085) (lf 9224218816401005428890) (lf 1892455) (lf 3244363)) (node (lf 120409073901723) (lf 98531217821735768159698950) (lf 139104127590573) (lf 13087506460)) (node (lf 55528894275619) (lf 123709085524113) (lf 2007267) (lf 12482895930))) (node (node (node (lf 73735) (lf 131955757547606) (lf 73735) (lf 73735)) (lf 62126769446929) (lf 140202833862871) (lf 141304157569248)) (node (lf 10403094675) (lf 69823350956079) (lf 15638257893) (lf 3342703)) (node (lf 846764701413228684) (lf 1044949476249731208) (lf 110620845065368920025317422) (lf 11543273516)) (node (lf 10846928735012479320070) (lf 6241820741) (lf 16443547861) (lf 14362001472))) (node (node (node (lf 13490069641) (lf 139654083887216) (lf 13490069641) (lf 13490069641)) (lf 3691405331) (lf 123709957996704) (lf 3260687)) (node (lf 14295408787) (lf 4362469408) (lf 16040943787) (lf 1105984)) (node (lf 14966579355) (lf 1925339) (lf 1974385) (lf 548916)) (node (lf 102816082665643) (lf 122609976533143) (lf 16980598971) (lf 15033172035))) (node (node (lf 647215) (lf 549473243359494186) (lf 1876069) (lf 3309861)) (node (lf 1319063) (lf 125907840344261) (lf 68726792233005) (lf 15301640199)) (node (lf 15100813469) (lf 909391) (lf 132507057856721) (lf 1597494)) (node (lf 130304007577771) (lf 1794139) (lf 9445872513900345131196) (lf 123158724870216))))) (node (node (node (node (node (lf 286739) (lf 139651399532616) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 6376087579) (lf 2089087)) (node (lf 1433759) (lf 103916399648923) (lf 59380406698020) (lf 3178801)) (node (lf 1319049) (lf 125908377247941) (lf 132507057873069) (lf 16107233392)) (node (lf 2617548835) (lf 1712209) (lf 9445818464107210014896) (lf 14362001462))) (node (node (node (lf 9463472261) (lf 17047347326) (lf 9463472261) (lf 9463472261)) (lf 12819226795) (lf 68725718491165) (lf 9445881521099733975230)) (node (lf 11879587985) (lf 139100905906333) (lf 131407277777095) (lf 3277149)) (node (lf 1286173) (lf 1646665) (lf 8855504637150434525356) (lf 117658213859356)) (node (lf 10773348923200854310916) (lf 8855446076609906966672) (lf 2023635) (lf 125356808634426))) (node (node (node (lf 1237127) (lf 131956428636256) (lf 1237127) (lf 1237127)) (lf 11879686289) (lf 8265145767599913156766) (lf 3227907)) (node (lf 14161207443) (lf 96114251522628260181950494) (lf 16175145189) (lf 10469212167)) (node (lf 2214846487) (lf 745539) (lf 132507192090799) (lf 116559775957036)) (node (lf 1035923583015338118) (lf 117112082825364) (lf 8523849851) (lf 16912449600))) (node (node (lf 112711552868493) (lf 3557179428) (lf 1859683) (lf 3211543)) (node (lf 117108525670533) (lf 1614019) (lf 68726792478821) (lf 13422878792)) (node (lf 1318945) (lf 7315497029) (lf 62129789599792) (lf 14227767348)) (node (lf 129204361715875) (lf 1108007568553853078) (lf 16846119099) (lf 15436636262)))) (node (node (node (node (lf 1335429) (lf 14362992726) (lf 1335429) (lf 1335429)) (lf 3288719403) (lf 14698569883) (lf 69827176546366)) (node (lf 1187857) (lf 105015911211163) (lf 130307497435301) (lf 3350935)) (node (lf 10404369013426501148690) (lf 8412670172896167502018) (lf 139104396091621) (lf 17046757502)) (node (lf 11208532131) (lf 62128917192721) (lf 9445818463007429755056) (lf 16107044918))) (node (node (node (lf 11074117765) (lf 126458065109076) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 69825364451415) (lf 141304359002353)) (node (lf 1204243) (lf 35738356244535) (lf 9076870068535266394278) (lf 3342687)) (node (lf 414348759850450956) (lf 128107132035271) (lf 1957999) (lf 131951865233436)) (node (lf 11611185285) (lf 14698586323) (lf 2056371) (lf 139650460008506))) (node (node (node (lf 9731907717) (lf 131956697071716) (lf 9731907717) (lf 9731907717)) (lf 1080961229026328720) (lf 6510338081) (lf 3293443)) (node (lf 29139004465171) (lf 139650796044462) (lf 7315742763) (lf 425991)) (node (lf 4228112407) (lf 1679555) (lf 140203773485287) (lf 126455380754476)) (node (lf 1908903) (lf 134154714382484) (lf 8523833451) (lf 647235))) (node (node (lf 112711552966797) (lf 34638307581975) (lf 6913024035) (lf 3326235)) (node (lf 47832447049751) (lf 1613893) (lf 62129722662989) (lf 1695879)) (node (lf 53330676293661) (lf 15906480325) (lf 132507192107217) (lf 15435874356)) (node (lf 1053937981860438178) (lf 6510272585) (lf 8389607532) (lf 16913031292)))) (node (node (node (node (lf 1335443) (lf 15302516836) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 53332555816989) (lf 141304358953151)) (node (lf 3288604689) (lf 9224227824150620029098) (lf 9003056068993060733092) (lf 3211591)) (node (lf 120409073885339) (lf 1630279) (lf 139104396091565) (lf 102265050841116)) (node (lf 8338730055520019054755) (lf 132506252353741) (lf 67076786634802) (lf 12482797626))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 62126769446959) (lf 123710025195735) (lf 141304291885296)) (node (lf 5570207763) (lf 35738356211759) (lf 9076870067985174806694) (lf 3244399)) (node (lf 6936696433977169445004) (lf 8560226109437932765320) (lf 62129856897071) (lf 11543167020)) (node (lf 1368103) (lf 14698569875) (lf 9224480056518695862450) (lf 647232))) (node (node (node (lf 13490004101) (lf 138553901154406) (lf 13490004101) (lf 13490004101)) (lf 3557187619) (lf 436900847076114464) (lf 3162383)) (node (lf 46732801122309) (lf 4362584112) (lf 16040960235) (lf 12482723847)) (node (lf 14966595743) (lf 1925327) (lf 9372026984762365821102) (lf 442420)) (node (lf 1044931881714614408) (lf 47834326425623) (lf 17114833147) (lf 14228676692))) (node (node (lf 647185) (lf 34088551759894) (lf 15772475619) (lf 3326241)) (node (lf 14429708439) (lf 55531042086981) (lf 68726792429645) (lf 14362402902)) (node (lf 123705863954589) (lf 663631) (lf 141303419363537) (lf 12482723894)) (node (lf 59926672416805) (lf 794709) (lf 141304224719037) (lf 13893173320)))) (node (node (node (node (lf 1089541) (lf 16107823216) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 68725987057741) (lf 140204310257855)) (node (lf 14026940557) (lf 9224227823600260169882) (lf 61029808365607) (lf 3260747)) (node (lf 120409073868947) (lf 127008023060679) (lf 130307497500845) (lf 109961632350236)) (node (lf 29140078338053) (lf 132505178546321) (lf 2007251) (lf 13893058618))) (node (node (node (lf 188423) (lf 138552827412566) (lf 188423) (lf 188423)) (lf 11216124826914795126800) (lf 123710025162911) (lf 3162371)) (node (lf 12013707411) (lf 69823350956063) (lf 132506789404873) (lf 3252619)) (node (lf 846763051944411276) (lf 647245) (lf 110621361578709332567638062) (lf 13087637548)) (node (lf 10847144907794593103878) (lf 6241820693) (lf 17114783975) (lf 15033172032))) (node (node (node (lf 1646729) (lf 139654889193596) (lf 1646729) (lf 1646729)) (lf 12550824099) (lf 140752589668512) (lf 3293455)) (node (lf 117108525670547) (lf 565315) (lf 9224444023324234498218) (lf 548871)) (node (lf 12819095703) (lf 1053962173398220994) (lf 62129856946225) (lf 1597492)) (node (lf 102815948431523) (lf 1108007568553951430) (lf 17114816747) (lf 15033983072))) (node (node (lf 9961593105864873607174) (lf 549473243359494170) (lf 59930162520133) (lf 3227943)) (node (lf 1237129) (lf 112713432342661) (lf 110016382146554406048989228) (lf 15301927012)) (node (lf 123705863938193) (lf 1712335) (lf 141303419347153) (lf 13422362678)) (node (lf 103915460059277) (lf 6376104027) (lf 1153060609606975676) (lf 125357748158536))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767375) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707655931444491223180) (lf 14967070931) (lf 69827243663455)) (node (lf 1695903) (lf 103916399583387) (lf 55531914428452) (lf 3260721)) (node (lf 87970997764232) (lf 117111747289221) (lf 139104127639781) (lf 16912449543)) (node (lf 2885984291) (lf 62127843418185) (lf 8892402629997261095088) (lf 15033172022))) (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (lf 16040452267) (lf 105180088500219139439820828) (lf 9445881521099197104318)) (node (lf 14027071633) (lf 103916332482716) (lf 131407277777063) (lf 3293533)) (node (lf 18143888236565) (lf 360328107062231048) (lf 9298240007368015970476) (lf 123155772080156)) (node (lf 11611185315) (lf 1728595) (lf 2023603) (lf 126456320278586))) (node (node (node (lf 1368199) (lf 138553498501216) (lf 1368199) (lf 1368199)) (lf 16174686381) (lf 9371954918371161129118) (lf 3252619)) (node (lf 12013756563) (lf 140200551866543) (lf 15638241481) (lf 10470088732)) (node (lf 4228128799) (lf 876611) (lf 140203907735783) (lf 117659287601196)) (node (lf 11208532105) (lf 134154714497172) (lf 8389615723) (lf 17046683712))) (node (node (lf 95118293049477) (lf 3557179412) (lf 6913040483) (lf 3227927)) (node (lf 954848892909928580) (lf 1630403) (lf 59930565189677) (lf 647175)) (node (lf 35736342749213) (lf 7315628109) (lf 62129655382064) (lf 14362001460)) (node (lf 129205167055019) (lf 6510272597) (lf 2072701) (lf 16107044931)))) (node (node (node (node (lf 1597573) (lf 15033172047) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 16846119067) (lf 69827176415294)) (node (lf 3288473613) (lf 102816351084699) (lf 9003074085041039229124) (lf 3178821)) (node (lf 102815008792731) (lf 7822338331541218279556) (lf 132507057823949) (lf 94568469331996)) (node (lf 11476967587) (lf 101553310987325458780586000) (lf 1007715) (lf 16912449590))) (node (node (node (lf 13221601413) (lf 131955623329876) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715651750) (lf 69825364418591) (lf 141304359002337)) (node (lf 1543675923) (lf 35738356244527) (lf 8781695141208057757862) (lf 3244397)) (node (lf 88521223397525) (lf 114912455614601) (lf 62129856929895) (lf 138548935098396)) (node (lf 15369347237) (lf 14295916691) (lf 1859795) (lf 548928))) (node (node (node (lf 9731907717) (lf 138553766936676) (lf 9731907717) (lf 9731907717)) (lf 1466419) (lf 6510321697) (lf 3326211)) (node (lf 46732801122323) (lf 139650796044446) (lf 7449960547) (lf 1105972)) (node (lf 6375596055) (lf 1794253) (lf 140203773485231) (lf 131952938975276)) (node (lf 1450149) (lf 1761367) (lf 8523833435) (lf 1695811))) (node (node (lf 918820095555379332) (lf 34088551858214) (lf 15504023779) (lf 3178785)) (node (lf 10256777031044682629126) (lf 55530505183301) (lf 62129722662957) (lf 14227767303)) (node (lf 53330676293649) (lf 13758931085) (lf 141303419363561) (lf 16107044916)) (node (lf 1417261) (lf 794711) (lf 8389607516) (lf 17046683715)))) (node (node (node (node (lf 1597587) (lf 15435874383) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 68725718605909) (lf 141304358887647)) (node (lf 5436088337) (lf 9224227824150620029082) (lf 9003074083391570215076) (lf 3227975)) (node (lf 102815008776339) (lf 56630687899719) (lf 132507057627309) (lf 10469507100)) (node (lf 1351717) (lf 123709085556881) (lf 2023669) (lf 13087752250))) (node (node (node (lf 7231862348606289805445) (lf 125358687682646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416605713) (lf 140202833862875) (lf 141304291885280)) (node (lf 1812127763) (lf 35738356211743) (lf 132506789404901) (lf 3285391)) (node (lf 720662262378037388) (lf 1044945627757707400) (lf 69826572574767) (lf 102266124582956)) (node (lf 56628540137507) (lf 1744981) (lf 16980549861) (lf 1695808))) (node (node (node (lf 1187977) (lf 139653412798566) (lf 1187977) (lf 1187977)) (lf 3557187603) (lf 141302345490641) (lf 3211535)) (node (lf 10182981046450943836164) (lf 4362584096) (lf 15906726115) (lf 12483354682)) (node (lf 10671579287) (lf 1794243) (lf 9372026984762097385646) (lf 12482723892)) (node (lf 1400875) (lf 52232641372183) (lf 16980599019) (lf 14362001475))) (node (node (lf 385055) (lf 1531963) (lf 15504007331) (lf 3178789)) (node (lf 963857191810515078) (lf 97926090784102505085681668) (lf 68726792429613) (lf 15033171975)) (node (lf 15100813471) (lf 647239) (lf 141303419363505) (lf 524342)) (node (lf 59926672416781) (lf 696393) (lf 141304224653501) (lf 116561655005256)))) (node (node (node (node (lf 2483200005) (lf 16912449615) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 68725987057693) (lf 140203773386943)) (node (lf 10805715081) (lf 103916399599773) (lf 60480052543558) (lf 3293515)) (node (lf 837756402579759250) (lf 7896134315035445444742) (lf 139104127393965) (lf 10469629980)) (node (lf 55528894341157) (lf 132506252353681) (lf 2007219) (lf 116560715481146))) (node (node (node (lf 319495) (lf 139652339056726) (lf 319495) (lf 319495)) (lf 11879702701) (lf 140202833862815) (lf 3187075)) (node (lf 14161191059) (lf 69823216705591) (lf 16175145191) (lf 3187075)) (node (lf 846764701413179532) (lf 876621) (lf 110621361574202983892762670) (lf 109962706092076)) (node (lf 11745419427) (lf 51132995510293) (lf 17114783959) (lf 15301640256))) (node (node (lf 86321394720901) (lf 12550824083) (lf 1153045214564843680) (lf 3326223)) (node (lf 10537312389) (lf 581699) (lf 1941613) (lf 1105987)) (node (lf 14966579351) (lf 6241787981) (lf 62129789829200) (lf 13422362676)) (node (lf 129204227498147) (lf 999917328870719638) (lf 17114816731) (lf 15301640259))) (node (node (lf 1302673) (lf 549471593488007194) (lf 59930162520101) (lf 3309863)) (node (lf 10805747849) (lf 125908377215173) (lf 110016824868412175078228012) (lf 15435874311)) (node (lf 15100813457) (lf 1695943) (lf 141303419347121) (lf 647222)) (node (lf 130303739125901) (lf 6241869907) (lf 1153060609606910140) (lf 126457259802696))))) (node (node (node (node (node (lf 1106053) (lf 14228774996) (lf 1106053) (lf 1106053)) (lf 8707709974640019669132) (lf 16846151899) (lf 69826438225983)) (node (lf 1695919) (lf 138001394393259) (lf 486444291670442020) (lf 3326257)) (node (lf 1269787) (lf 125907840311429) (lf 130307900350637) (lf 16912539772)) (node (lf 6644080675) (lf 62128917192781) (lf 9445818464107209818288) (lf 15301640246))) (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 1826911) (lf 9445881518900173848766)) (node (lf 14027202705) (lf 138551150084252) (lf 131407143297191) (lf 3211615)) (node (lf 51129505521685) (lf 114912455614661) (lf 9298226494919463764140) (lf 125354795368476)) (node (lf 15369281699) (lf 5839167571) (lf 2056419) (lf 131953878499386))) (node (node (node (lf 1630343) (lf 139653010145376) (lf 1630343) (lf 1630343)) (lf 132503030833297) (lf 9371950412022486253726) (lf 3260675)) (node (lf 7748434236364146507923) (lf 140200551866527) (lf 16175145161) (lf 11543085063)) (node (lf 6375612447) (lf 12175328519692063703106) (lf 132507192058031) (lf 123156845821996)) (node (lf 1450151) (lf 1098995421161226388) (lf 8389615707) (lf 13422362691))) (node (node (lf 112710479093893) (lf 29140413874196) (lf 7181475939) (lf 3277079)) (node (lf 1237015) (lf 1728707) (lf 68726792478765) (lf 1695751)) (node (lf 53330676293663) (lf 14027432133) (lf 132507192107241) (lf 15033172020)) (node (lf 129205167022243) (lf 5839167561) (lf 68727732019293) (lf 16107724912)))) (node (node (node (node (lf 1204359) (lf 15034081376) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 1126021967331868826) (lf 69826371108926)) (node (lf 2214731785) (lf 138001260044443) (lf 9003074085041039229092) (lf 3195205)) (node (lf 120407194837147) (lf 8412634141899923931268) (lf 132507057823917) (lf 10469408796)) (node (lf 11476983971) (lf 123709085556937) (lf 1007667) (lf 17046683702))) (node (node (node (lf 11074183301) (lf 138552693194836) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 105784551419033653416149022) (lf 141304358904033)) (node (lf 1812111379) (lf 35738356244511) (lf 9076843046387410583718) (lf 3309933)) (node (lf 88521223397517) (lf 1044949476249747652) (lf 69826572574827) (lf 139648446742556)) (node (lf 15369281669) (lf 14698602707) (lf 1859763) (lf 1597504))) (node (node (node (lf 1122437) (lf 139653278580836) (lf 1122437) (lf 1122437)) (lf 3691421747) (lf 53332555735073) (lf 3350935)) (node (lf 29139004465157) (lf 139650795946142) (lf 8255299691) (lf 442375)) (node (lf 10805829787) (lf 1925325) (lf 140203773452463) (lf 138550008840236)) (node (lf 1908913) (lf 6376054807) (lf 8523833403) (lf 1597519))) (node (node (lf 139271) (lf 34088551858198) (lf 15772459235) (lf 3211553)) (node (lf 10671546515) (lf 55531042054213) (lf 68727060930637) (lf 14228185172)) (node (lf 10625756950164884652048) (lf 1062963875027648652) (lf 132507192074449) (lf 16912449588)) (node (lf 59926672416811) (lf 712777) (lf 8389492828) (lf 17047249022)))) (node (node (node (node (lf 1597603) (lf 15436734566) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 68725718605853) (lf 141304358756543)) (node (lf 5436219409) (lf 9224227824150619963546) (lf 9003074085041038983332) (lf 3195211)) (node (lf 120407194820755) (lf 98530627489893313900199942) (lf 139104127590605) (lf 10469531676)) (node (lf 29140078338083) (lf 132506252353737) (lf 2056437) (lf 109963645616186))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 62126769446957) (lf 123710025195679) (lf 141304291786976)) (node (lf 10134659219) (lf 69823350956087) (lf 128108608659657) (lf 3309935)) (node (lf 846764701413228692) (lf 1044949476249747592) (lf 69826438291503) (lf 11543248940)) (node (lf 56628540203047) (lf 51132995624981) (lf 16980549845) (lf 14227767360))) (node (node (node (lf 13490069641) (lf 138554572243056) (lf 13490069641) (lf 13490069641)) (lf 3959873587) (lf 140752589668560) (lf 3244303)) (node (lf 10537312403) (lf 35738289045536) (lf 15906726059) (lf 524295)) (node (lf 12819095707) (lf 1925315) (lf 9372022478413690945710) (lf 524340)) (node (lf 10994736874783114616866) (lf 122609976631495) (lf 16980599003) (lf 14362894422))) (node (node (lf 647199) (lf 279255615845777434) (lf 15772442787) (lf 3227941)) (node (lf 10805764245) (lf 117111747322053) (lf 59930162339885) (lf 15033491552)) (node (lf 10805813393) (lf 778319) (lf 141303419347177) (lf 548918)) (node (lf 97318390292621) (lf 794697) (lf 1153060609606975724) (lf 117661166649416)))) (node (node (node (node (lf 4630683653) (lf 16913129596) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 68725718556749) (lf 9445881521099734106334)) (node (lf 11879456905) (lf 139100906021037) (lf 60480052543526) (lf 3342667)) (node (lf 981871590655615122) (lf 8486430125394151096454) (lf 9298240007368016167116) (lf 13892812828)) (node (lf 55528357404677) (lf 8265082710607389065360) (lf 2056439) (lf 117660227125306))) (node (node (node (lf 581639) (lf 125359358771296) (lf 581639) (lf 581639)) (lf 132503030849709) (lf 140202699612375) (lf 3195139)) (node (lf 10403111059) (lf 69823216705583) (lf 15638257865) (lf 3195259)) (node (lf 1302559) (lf 745551) (lf 132507192090855) (lf 11543371820)) (node (lf 15503515811) (lf 117112149942421) (lf 16577781975) (lf 15435874368))) (node (node (lf 95117487743109) (lf 102266595197074) (lf 1153045214564843680) (lf 3178773)) (node (lf 14295474325) (lf 680003) (lf 62129722712165) (lf 1597575)) (node (lf 14966841503) (lf 7315529805) (lf 62129789829168) (lf 647220)) (node (lf 129205167038635) (lf 1108007568553951382) (lf 17114816699) (lf 15302418532))) (node (node (lf 1433745) (lf 105016045559987) (lf 55531981545509) (lf 3309867)) (node (lf 1319061) (lf 117111478853765) (lf 132507057873125) (lf 15436144742)) (node (lf 1008894837821505680) (lf 1827023) (lf 141303419314385) (lf 1695798)) (node (lf 130303739076749) (lf 8255152219) (lf 1139548161054703804) (lf 131954818023496))))))
set_option maxRecDepth 524288 in
private def p2479496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x259623685bf063612dc257496389e221f24b0c03b007a09c24afc3e9106d1a26241858d0bd50b0e03d82c30cb21ad4344495d82a6028c044465f800a035431d86bd0cbd25562d4895492b70c0c1e0495987560f224abc46d05fa12dc2494955878217542eb830306b5254e2dc81af0612124a4a8c0f307bd25362a0894c929f140429f8580929b14042c0494b8a7e11cc254494988660ebc1ed494782c60b524a2c2b705a5250e1d583c09283069c247493f8482022249ec3a910c716e4431493b89fe11bc246493981c20f1a49bc05105fe0cd249ac5a70c41235e2e988d6805300a4016810512670f64198493185ee0f02497c0a3043e0222496c25104c524ae2328482925308e41c58564924f0c8425f831c924b170c2f548e98bfa17ec280851111d1248e0ac8409088924862e78278923f163c306491d8a9209042c4491b82f21eea300c2bd04dd17f62fe85970c0124662c785ec920b0764482491785fa123248ac471091d244e34b83469223095c155827a8123024416c490f821a0582486c2c5058e0222485c3f30f7524263168907887216f43114905821a0222481c48f0b4e17fa480c1db053123fe06f88fd8b6e23ee1d483c491f305e4082464f8c9e1a7a47bc14f11c70a5414c815111c523d611e808891e70a842fd48f181be0412477c5ad078923b61c7846091d71754474c5d706b5239e0bc88a091cb097412d801891c7088c04448e188da123246fc519091d2376285848e91b70914289858a91b30dac2fb48d78a8a188246ac3e90ec9234e18d85bf07c123462e184f50bd5233e06c83ad078d23362e485ec919716e417e8492919306f40e948c787d21ee2462c24f04cd230e2328484918322ec00c48bf843a054404448bd86f60df419b48bb85c60b9419a48b987560f1245bc337066a0d9c18848b58b6e17ea44fc5b90b5a11c444f83c6916710842f748b186360cda457c5bd07bd19a62e985f68cc7198c3608668915b131c12281d291571cdc12287c0915316d428c85f8914f06b426281d2886f10dc20747d38fa60062452c397066d228e2dc82fd091a16b41e048a1872e118244fc0d9003122761d680c691370bf426283348f2b1e5436a8018911318b43dd48818ed213043b646418c821fea43bc49b0c1521b60ac811e8cbb0af4306464580f60d1c32a86c10d2d190e1d483e08c83130c3ff463d88da12e42554619875616ca2b8c3a907b515be26e85ea8acf03641d683c483a310842f6413f82fa0222050c07b0c9e197204ec889100222042a287fd0a9214ac3ae809d01421dec127826305521dec12786e30fe604fc3cb82c70112022c132801d03a104fe2ac813e83a31fc43e386e104de09b405681b7036a001431f84c30c821fec32a869308ca01ec24e80eb062d0286440809d0ace15c42b7877b0eba093c44488010a8a1ff42a085490a5615643f886e10c4602843cb85c904c61ec415585eb04de09e416a814303e221da050c77b0eba093c0508103832a098a050c7fd0ef61d742ac84c30ff6119424f81b703a206cc3d8824f02921cf437187f30fe21f1c370826501420224045810310da1c6c0bb80610151040e31d863f0c7a19043418655047601ec15a82d28143032412781490e7a16942d086e30fe61f243f887c70dc2186414e871b01a221b43fa86430c8a1a64081829b014207ec01a82eb060a12041ad84f309c60fe41a341038c320a1408c8205020601a41ad4619852a0a4c10481150232076c1ad8069003105260ce826282070a6c0c98115003102862d285a3050a076c00c80ef018d02763ae877b110215240a487970142188c2d1809c8143093c37187f305520b1c044826d04c606cc124819500aa074a04ec75d02921e5c3bd824f1112200444085450ffa152429586e30fe6169430c80a102c61ec413182d9032a08bc04e8089029e0a6c44c810303a522660c781c2813b029404e858b09ba17ac2c6849f10f706cc0e940a18b421654295887b0b1a17142e3849f03661dec3ae824f04ca032413180a10bde0f1422d87f508321fe2050c1950ef61d7437187f30fe21f1c37084dd091e1fec0ce84f30e7a0d1c12286990b16074c32280a101f6190c044886d02c2043438d487b8ef61d7412782650192098c0ca85eb0bda137424787fb08ca164c1db83c50fe905263bd824f1112200444085450ffa15642e487b1055609bc13c827b04c617ac0a481f110f504fe15485c904ea1dec12787f10dc21ec4164813f10ee09e42f581ef05a5225e287848e912b09441324893873a1172444c8890b2a22042a285b70fea166c37187f30f920c7c1f483db0fed22461d985b2911f0fcc3fc488d800a01ec31f86c10ca92226444875c91170014322864291131dec12785f704c6144c285873d033a1fea443c24f04c9221628585f6910700141a386430d761a62440c61f0b7a168c2ca87f710d20fa43fa845b01fe0f1243fc39d04921622326c0050c9e193243ec5c90bd521ee3f886e110ed21e6122858290ef09b416982d5036e024c43ac07b0476194c35e868290e705ec0b9808890e306340f5835786ae0062437c1b70a66127a436c24f04c609940d0819901960012434c86910d70fb41fb87f690d320cc1f787f890cf20941f6882690cb0fb41fb87f7104a218e17e83c090c31e0c1f6878490bf0aac42ec23705a5) (q (ReplayFast.packedGroup 6 0xe361b9838c81db00ec076492f897a26ca491c381125d246e2dc895692170dfc4ae49058b6e2562186c2e306190e861bd83a0873f0dec1cf43a386f60e8a07ac04301e9226611088988aa30e042a841c3808a070a433c9c710cd11161bf844486170b8c185430f85c60c3a2a9c3810aa515561c08554888f0dfc223444386fe110a190c2e506410c76172831c8aaf0e042ab431f85ca0c7a26cc22509b123d61bf89228d030dfc1bd868091cb0e6404448bf8872116a457c5bf063612a234bc31b1329196632c807a8d0b0704116463f8c7e0012340c459101d18ee21386288997028c45f449b848623d220cc47103250f8e2d384aa851f16442414267800a068c31d86bd0ce9084e2c8826683ef1dd40fb8715040f034444341fd872e115a0fbc775042610643d787b50db207f40fb8207014605c447a41f7853a01ac0fb80650935081e3da86d903fa1ebc14e8997048e179409e813901920f8c08985df0bc20a3c319835b121623140ca820706d21182123c247047e02220fec1fd08331e444668791077622520fec1fd07e6246a1f1c29d01ae037400c88e50597076c14941fd853a1b643da87af07c626d420c806b053a0b2c20c806503fa126e47282910526044c4ec4419853a04e4482820087c70a7403089af0192035c06e88c5003206544dc42cb853a082403082ca865b178414942cb853a0824101896d00ca07640ed81df11ca022400c835b021a035c145c0ef0766031a109c213043a1b643da87af05160b2c164815102be056c1f987bb07ea0fa422d84590f621ee4309838f115e0f8c2d685b107620ebc196835b020a03740e681c700320e9e0ee81928517087436c87b50f5e0a2c166c24301110a2e14e815102ae04e403581f700ca23944c882988427084c340877509961b643da85e5051605e40bb890d0c690a2e14e877509961b643da890b059a0a2c48642cd855217943e286330b860fd43d8849b084e1832109c77505521ecc3d681ed082a107c1d38791049e084a165c2cd01060b2a1d3c7750832246c3dd84cb0552093c36c87b50bca09b4137868501ce24343e286330b8626c4305842709360e9a29cc3470a721a5c36086b089370e5c22c43a78a5606cc36c87b50f5e0e9c1ee8459063e15fc2df83df0b5a12aa1d3c52b03661b643da87af0f720c741d3859308c6126c3df84bd0959084e109826c8d0b0a74145c061135e0a2c06481951189132e265890b089226f4340c8cd0f210a2e14e813905160802327c6850d6a19c2265c2a9049e1ecc3d681ed0832105420f826d042626f43c842138b9209e413185eb030a084c26581d7068e193c34049bd853a246c3dd82a90db21ed43d7845b084e057c4d887c5058a10d404489bd01ae26ba4e1c79b1385280e2d685a909b5280614e89ff8bc2077c14949fd8b8617a24fdc50f092127e62f084d309ae27e43104191832216ca4fcc5a5052527de1fa877a8ce70d1c327867293e327c403d49f58b7a18a24f9c0c90209223e1fa888e93e3194c35e866c93df143c0d6849093db152c31049eb81a2099222fc37f06f6117a1eec3dd0b460f8a4f4c5bf06360f8a4cbc10d0522076c0fb89970265196635a8658926b151449a89a6852f0764148c2970b560a424f3c19503a5271e1f989c693cb0184099431185c60c424f1c3e90e89278625d85450b11277e1f4878293bb0c6c1ed49db8b8617b24ecc5e106b5275e154829293ab03c41ef48b18732117a313c05b11611896313859f0c49274e1fa87b093a30e5c21c845e939f165430f449787020dec2c44491892e166424849cd871215924e5c1c10a9e12aa4e4c4c10919271e1f48832938b11b44d349c38daa02224e0c0e7084e0f7a26cc4d903d526fe2da81af091d26f603089bb003201340d580a904020e540ef835a937706944dcc1db040126de0ed8192936b06540d281ab118a00640648111026d26ce2ca85990382151c25549b18b8618324d7c06102ee04f24d6c6bd0c760012348c6bb0d2126ae106826c9353016c19c49a78b76151425449a58b7611d42d949a38b3e16544d0c5110bed267e2e4899d883a17b234fc69f068d266e26985889333093c13843cb8b620f1a1e1c3c30b360f2a4cbc0dd01ae00624cac05b0669264e1278262932317842f1835a931f0c54250498d89d217aa4c5c5d30ee2174c2ec87ab04a22626064826492ab174c41187ef12e220c42cb895493030dac1e046558caa01ea498c465093923ae2e987ef104623ac498880312e220c44c383f7108e03fc4c049878b52165c1e249318ba625c44988830930b037c1e249838b52165c1e049818b52165c2308367078125fe0ac812092fb12d424746998d320d1a4bdc465090125c62e989710f8925de1f9884692e325dc2e987ef104625c43b888eb07e6211c1c7817908c217c42ec85d30f5625ec49649798b4e165c4bc497b8bb2174c3d587ef1046094447585c10b4e165c0ca897d12f61d424bec2a300d6081c10481d5045e09f416c810702c604e24bdc19d109e25e6262848e92ef174c4bac3f5100525ce25c848e92e3174c3b8872f0bb2174c3d580d1112924c62e987ef104624c4475496f8606125234dc6a30c930d1c324869a92db01ac10449318b52165c498496b8b6a169c2fb49698602124a4b3c29f03be081a4a0c46d0972250209fc175027d) (ReplayFast.packedGroup 6 0x2b4e20d8ad189de17ba567c5ed0bd60d942088698959b0b4c16c8a95056605b43224acb8b1a1202564c28f04c52b1e2718698958b0ae415d864495870bac1e44abf89c22afa560c23313fe191455fc5c50bd514be29a852f0c892af64938a2a9577099455cc0c907892ade1758480956b1eac4c58908956728942c6849c95532aa42464ab183661dcc15b891f04d92abe15c823305ad2ab61d483c08cff0bfc49c438b871619fa555c58b0b02087c2ab4aa980660c32553c4ed0abd15461158550954b06741344aa382a6111a550c5d70bf52a7e23684ae953b039c2138966953716c41e24a9991d6221246ec4c311b92a5e3b985c90f192a5615a8a9382ce0b52547c221151d0b2e12d82ca952309740888294951f063c0f5493f849224fa546c24f056e09ba545c39706712a261e08a87878a2a16018830e8183030407a48e588b6118421e88e4950710d422d4a8183ce064a53fc5b905fa29e42494a7d8b7a29ee21c857094f3166453bc5ad078d29d62a68620899b13342c94a73864e1602538c7f9063620ca0a0c2af05aa050413d4539842214e2537c5410bb6187a536c69908d2222a357c2bd0c1513ee27d83470d5d29ae425883f0c5e213a34dc69b084929a620f84ef0bd1299e1b983790ab9299623684b7091d298e39f86c70e721912530c8110fba1be43224a5f875e16ca52ec4710929296e032803486df01ac1b744eb89d6196a52cc81f002e003400a873a8fb7201c3ed48858b6a221250fca55143d295e289851d14a52956285851714a7206c00b800d002a006250fc84b1026144400b800d143d290e2898a4294a31d342858748949f1cac28587268ef31de439b4a4d924e1a62525c25104f529260b582d4911322243e24a47948e21643188846948f18b43158842948b0dcc1bc8562948714644254a4185ce0ba42d94a3f8a3216d42ff42c18b9e05341604a3d828a051c3064a3b86f20ddc3044a3985be0b842c944298b9e10a41604a378b9e0afc29a860a946b0ac43064a278562289a519c5310c11137e29784df0abd0b06160860c93930be44e44a3185f212dc2464107820e109c2074a2f8baa14142ff47db801a1f6a516c55f055214ac3104a1b8f6a286a508c00d142128ae15c82bb0c9528763b08a1c94531dfc00b800d002a1c62513c5cf144b14c43054a13801a284a511c3830ac928863a0874d0a22198e0068662943f005435a4a1d802e005400686c09437005c00a800d0ddd1de62fd85d70bfa147428487b5142e005c3bc466b8cd61aaa50cc3dd07c218542d684a88cff0e1c32241d7800a19fc0eb4a178bf617f42ea85d70a3a0032331c015002e1a92084c1090cc603b250ac5ad07b5284e00b80150f29284600b80150d751f6e00b87da941f08dc2b24a0d8926123c1b5830c941716ec2a584a882ab055405f80f494130a740308200820304040e94a07907e0664502c7d9101a1bd444649ff8466138432249f3873a18bc2c549d9836609c407381c9839204124e5c5c313620b5416985ed028e0fec217809301421aaa4e3c54b08e6136a477c59911dd26f612787eb04ca039c4f949b988c2185c22c451f861200cc28f8208936b076c1968016936709744ff801492db25b440749978fe60fdc40749958bc6103a4c8c84707da20f24b6c3ed1015259e1ee83df0b7e0c7a4acc25d04b60d52493c25304aa222a489c5e30fc60a5221bc04d015104661d585e3023210da47bc5b9092922ee12e83ad01de045406348998bde17ac20b84230b8a1a623f7c25b05310f2e2ce83ca8fd7093c13747e7849e09b2256c4ad0b4212c23f1c11b06a91f7e40381db03be00343edc0150d891f5e2ce85b104b61f4e17183c88f9f00b403647c9935a222c33a869909e6068a3bcc0150ddd020604088ba80331c0c00c475b8dee1de239dc7070eb51c66368873a8ddf1b6438c46c18d9a1b02362c6ef0fa51afe37986be8d7b1bfc35e46bb8d8a1aea35ac6fb0d691aa638586a88d4b1b2435246a18dc61a823d7c5d712b11bae1be892686b71bac1ad468b8dd21a2a172c04705c91b7e022889886430df4190431d86fa0c7218fc37d063d0c661ba8318862f0dd418b431985ba0c6218bc2dd062d0d6e36f835a802f005c1ad400d801a0d6a00ac01506b500663f380188ef31f6c00c475b8fd6006239dc77900311c663d780188d831d6c00c46bf8fae006235ec7e300311aee38c80188d6b1f7c00c46a98fde0062352c73b00311a863e480188d171f3c00c435586aa0062172c2e500310b9e173801886970d2c00c42e385c60062174c2e900311a1e34586868cd71a2c33543478d520d1a03dc6a900f5001635480048d3b1aa435246478d6a191a34ac6b50d4119ee35d867a8cef1aec33b46658d761992330c6bb0cc11a3e35d86948ba31b042e8465b8d82244a31fc6c10c7d195e360868e8ca71af432945d18d7e17421a3c69d068d01ee32d807a8ca7194c03d464b8cae01ea002c64b0009191e32380048053008c014453986f214e2474c2e311d122ee04288f6913f0ba444f48b7917622da432c3f310c925762dd89ca92b30eac20749578a12259a4a6c62b1299249e17289268c03095c30041b9807a06e20ddc03d037514ee1bc853a8a7b0de429e443186ee10c2217c377085d0bd616d82f4809300e40244319807e0c6218bc03f062d))) (q (ReplayFast.packedGroup 6 0x14a61be838109591486290834f0a512b0611c8ac081d300ec074451f805a147a574c2db160114be1bc852e87170dcc1c548e588be239205bc5ad016d024616d8090943316ec50c49b584b626d252fc4b914bd29de2dc8a76920716d448149358b7624d23ebc25d0fad07ae2f181ea95632ac445e49ff8b7a27fa4bec46d12f923762da88dc9503096c5404a3188da28c24e4c50d1391288652a8a20810301f40404a5789762ba2517c5b5145d29562848a5694a3141452a4a43948629424e3c5db138d282e2398a0a8cc71d043314a138f36284a45dc0d9117526f62f089bc8f9f0db43e746eb808e1baa190c04706410c7e023831e964b167c2d082230456136a591c29d027a04dc03281110d512c8616982d9055a05b43254b199046003458c4b1f83b20a4a58ec1df05312c6e55b83c09633208c00b80150d5126162d185951309244e1b383a083d7046c12e801300120d6448981eb05312c5e04a80930ac12c562d08595091d2c4e26e8ab6962313142464a9f89722a7a587c5050bf12c36278884c863b011c18e40b787820f1401880b705d12c2e2d883da96130674276892a960f11d40df84aa960b11944c74b038d1a2b3a580c2ed05e2220a57fc05d026529de184895301c629da57ec19711152bde27889248a6f0ae429b860a95cb1edc11b874295ab1efc11b874a958f1ef411b8748957b1a1c34f41eb844607aa55ac5490c412ac61a4837b06fa0c4419742d182da0b4413c818504162232536c4350bba188a143c28704110c460138310933b170c4ce4a5f88da06bc0d382e5095d284638f8a10938716dc54444b18b7e12fc18d84b0937b17642f18a58929f088c1138192928f17742de8a5e8dab005c36a48d7876602e420746d5802a00341ad825f14811a362e284e30bd5119e2338a6c8a7b06640d080cb0f91105e20b8ad488d309a413180cb019e163c1298919111617ac20b8423158d0c660ce84f504c6163c2f5404980921e42109c3c1078a0bac0648213090902464d6868d05e90126024879d01a211a2024c0910da61e4c18c81950332068402487a5097e016c3b9824f04ca0324065888b0a7a1e840b587730da61e6454a82d505b20aa415b82b3045e1eac32581d30b76022c11c81c113b2270c3d381530a8a261c314453d863206640d081950122016c3b986d5128e26f2024c319034206640ca809100921b4c3c9879911ae1e8436a853d05a51b563b9805b0f361b5436987930f32093c15a82b7056609943d580c90196222c325816905b208bc11c87a7072e131c31781d3123a04fc4ec48d7863206840cc819501221b4c3c9879902d60b5416c820f045e016c1f68773049e2a5413280cb1116191c3258667047203b43d3827110f7131c43d43198632098a048c0490f2e02441fa879d04d20324242865185d60f0a23fc3c5019209a2048c7970daa024424c831f07ea1e7432883f70f420fbc3cf8a7d08fe0b4a3cac67b0c951a4e065888a8ca30fd43ce81a10332012436987930f320fbc1fb879f0f4229f43b987ab056e14f2313c5b70bed14f616a816502d210b4325888b124e2be2216c211041a127a048c1a103321e5c36987930f32024423480cb04c20014323863f0cfa199c21682d502ca05a432a820d0fce1dca216c20f037610b223fcae50f5510b63cb8773056a09c41f780ec812302443d4842d08d30c64132442d833a06840cc86d30f261e64065888b05b2226409384e315aa1f22048c3f70f4206840cc80490da61e4c3cc82d902d20b4c048879f07d21e742db831904ca032406589870786222c1758a2b09021eac26e862d0bed0c66127877281230aa436987930f3202441fa879d0b6e0f140648ab5157a0992048c3a907ea1e72024c6d30f261644232846915fa10b43cb826504c6032c067847f0c7e1a4c3288319009205a40484319864a0fbc18c442d88ca1e9425f84650f4a118c21687a107e60fb43ce879f0b7e0c6c2578643126e06fc078879488f718ac2dd88d6885b10b43d3839708f510b657e84650f4a119c2c884630da61e4c3cc8af704c61acc0ca847d0aba159402d852b042208bc11c88af0c9614f40e9879f085a2ac223dc47b0f5211943d2879b0c62189c57f894f14252bfe23d87a90c62048c28885fd11b60a92313c4650f4a11ec3d4812311b6175c31882a50bf616dc3ce83e90c4e1e7a57ec38308f61ea423287a50b22118c1328263019203440ca819d0f3a1cd42db8afd0f2e12fc02d833905ee0bfc1e284bf0f361b542d883ad0756230450981bf074d2bf623d87a90b220994068879d0b6e03241e283a907de1e7a23dc58d0bd611ec2c8826308fa2b2a46dc63111b52bee0cc81a1124e18fc57cc0cb04c92bde2c8846904ca032c067888a95eb098c2c8848495e706644454af1833a08ea577c46d15db16d42464aeb8a2217fa574c53f08e622ba573c53f08e612aa0e2c1c506652b9615b877295c716d42fd49c5896a2712565cacb0bd527fe21c862f0c3d245e2dc8916862b15142dd861f02be1882074c0e9062a222c0c384a08d07131c2c4465385660ad405086530d0627fc208841b15821a7c11d8ae18b8a139c2f549ff8ca61a0c2f685ef0b8a171c4ff864509f208ea56fc4e912492b7620d864493ff13bc4ff4adb86ce0c3250cc31b14312b6606f83c295af104456ac5c70bd9) (q (ReplayFast.packedGroup 6 0x203c135c62d04d50ef60e38087103e0a7c3a0823705b20fdc1de4351810e207c2e985d910460ac43cd408588f202143e68087103e201c2db87b5038e0dec1bf8349132e116422b89c302c618b42d482d9104617fc11b82b10e820a7c3cd408588f21f3415488070f6a021c40f81c70ab20d44042835306f60dfc1a485231016265c22b89c30bea17c431685b1075a208c08f82b1052a1e6a405c4790f9a0aa44038087103e0a8c2db81c70ab20dfc1a4838101be261c1e283c30bf6168c187862900ca18dc0bc813c8d03058c0b58680900f1ed404383490a521e6c4de881b10161f34154880704d709ac411480786fe0e044fa47cd8efe071c3da82d3046608e44c98add110d05b60b6823905b114a6294877e84ef061413b45298f6a225449681c705560b4c11c823315b9021e04387b486fb0df41bd84c515610ef60b18680824f09ec16981410bda100456040878ec2021c411812704d70adc3bf41278ec2021c41185c3038e289440b877f124a1f9c27481b3102612e429440e982220a7409b4087838e1dfc09382370e8208cc11c822f049e1f34373837106a20d4c1a48993110e007456e82b5077a195432585bb0b7a202c0438271030618fc06580cd142226144034087902e00743bf87cd0dce021c13580ad01d218fc3f981810332016c0e188a710252b7600e87cd0dce0dc416a87eb0fce02b40a1888d83062232093c1c70bca15641a8835306fe0d241c082d305b20aa415982b5077a18942de863910161124443812702d228444c2881a824f071c55f87cd0dce0dc405086590ce205bc20b812715a21a7a50ac06502750bce1798480942713bc21185ee90370fa44034497969209a222fc06501ba04f213ec3ad05cd071e13e845f07020dec0e3881b0b0218bc41187b50b0a08bc4a2877e88bf09f424b43bd86fe0d241c08adc84fb1ed413e881f077a0dec0e38381103618c42c3822f05b2058c22f49d7854217f245ec2ab149109f63da83bd04fa1dfa1dec3bd10351a4e50a84b284fb1f34373837104fa208c2e182b7128a1834305892513b60b54264821106ca0fec51e80930c8909f60e3881b06f60dfc1c0862f0b0e1894117827c877b131c4cb41f983562d120e5c2571699071e40d81cb0a1e204c1a88a5514b207e426e81c7166a205c3bf83bd08ca1f34373837106a20d4c1a48761125617ac0cc81a10b92171c2e28a13110e12042f7829d06c228443498698877b1dfc2878813166a205c23284dd0f9a0dc41a88353069224ac2f585c10b92171c2e28a13090217bc1b086990ec2008417587cd0dce0664443888b01920ef405688070fd60f2c4eb41c79036071c3b0881b0aee1dfc0d984970c5e1ed43f78822893702b413841cb89ba206c0e58577117a207c24b862f093522f640d81cb0aee18c424bc8bd132d0bb611a864483970bb440d81c78396071c24b47ef849e0adc13642ed8e82206c3f782ec95bb0aa41558b010c510bb63a083530692149c40f87b509ba0d441a983490bd617241768a1295630bf419747ef90362cd440b835106a61fbc50f4a8f8c060b3a0fcc81b06a20d4c0fc8a551442287c54787ef16a125b60ce892a8fdf1374495819d0ec107e626e881b06a60d2440f87ef03f21d0429387b505db1dfc26187cd0dce0dc41bd838105da08bc11882350b1224942f785eb15c2208c2e3862f101e2a5456e42ed928a208c2ef827d06fe0e0431286290c5e16f44b641f983f2206c176850f1026119440f84dd15621d8424085eb16ab0bac2c7826501920f0a558c50f15610bb640f881b0a1e204c0fc84dd0aee1dfc3da846503da206c3e6837106fe0e0426387f309020bb42f589250d1a163c2e388230d3e189434382a904da0b54169820d012608ea0fcc81b102e2d540fc881296ab0d4c28784b5151e14a20fcc81f102e206c26e8353069211e429381f916a922f602d88bc96ab12f41c0837b0b122d5424d4ab1900e0fd455887f296ab0df41bf85bb0c5e269c2d683db12d91fbe3f7881e96a3205c59ac4bd0a511fbe3cd85c90add126e492882284fb0aa416941ff853a0044005827d03b607fc00b849b0fdd27062c8826c936b270430641ff8022002c13e829d00d607fc4da4a09837e2cd209cc1db0022002c13e829d027226d4148806b09370434008849b137525be2ec88b486570cac2558320859b06a428d896e827300440ff8a090996087409c8157059904e614e8138929f141c5a841ff83b60044005827d053a096c0358061002e243423b87ef0bc2055c167894f045607fc26d4a0983b60044005827d053a096c0d289bb141201ac00b84770fde253c0ab808896a71474284801696a3146c00b4b4f8eda28943b54b4d857a09b25a5c91904c92d26067892692030a8c28c85d70bfd09f614e81130bc6256448041f184a209f413181f10bd52d1e28085fc968b01941044b4387ee1dea5a0c3f30f011fbe2f087ee967f13fc2474b3d83b2080259dc5e302260a52196c4d7065927561d889d49673213c15b8786966f13cc20d85ee93e327c40b74b3584b611d40d289b696670a7414a4b318a92160a52cc5150a062962597c11302752cb60ef85030a7e136a595c5e109ae0a6a4cac11313292ca62dc8a7909192c9e0ce87508a3f0c1428f40b78b3202da0f5c00f03d52a0623b8a809603177c2ed85dd1425) (ReplayFast.packedGroup 6 0x1edc5d8882e87132eac09c86ee821313b41c48a0e80970fcc1f687b716821d8c59e872100960a840844b3d856e2922025c3f30ec60fb43db8b410e42012c084c1090f39012e1f9876307ee1fd443387b716820adc0258a1581ce1faa214c1131429012e5d5876300b61edc15b804b08521d0a4a8c1a70d8910a615b89e7098e2174416404b82721b144a88007009e06ac032804b020a058c0b882d7011208bc59e440380b60412084c5cf049e0adc546827b0852183405a840302112f1e09c8ba30d810dde1bc83770c1d279e15b87ef05a6264c0d9822f13cd2e861508ba0978306bc5e04bc5835a2c525e1c23d16792f060d38718977f14041994bbd8cca03b25ddc0c9110d2e4606c8b90936b26d43f54a9d953a18322f8c139053a16c42d483ab075a0b9c14985f103be00325dcc7e90b8628e25dbc29f0bb216c41d583ad023e077c2ff851d1421047e149811f05312ed623a825b16fd2ece1378a9d13612ec62e182b708952d0e2dc83c705fa2d0a5d7c301092114be307860d0b9a14ba08fc157023d0e961d28592975b03cc1ee489184ba22425d1c5d90542035c12e811115220a640ec8ba3026d2c7612e8111163a00524f4c5d9054228fa349c31b13d2039c2df827304de06cc2c7891f0c16109c2958692942b037450a4a1980a22862585c5a516152eae06b80c6975300ec01e8272974f262c1e44ba5805a0c3a063c25d01e2031a5d1c151059d2e860898136973f02544f84b9d8a3219ca5cdc06502792e663a482ef0e792e5e15b82b10ee5031e1d880c6972b00740c1865e94330c040d88a1897270fb43dc4b9181c21bba5c7c3f30f6d226e02d889a971b0fb43b24b8b87e620a25c4c46f09b52e1e1d58a8897030a7c39841d583aa064a5aec5b701be0a8c5c0898716b92e161f6883682cf22540b3892c96d704345b54b8385fa13041974b818b6e0a8c4c385fe86c70d8c0484b7f8bb216dc2d94b7d85fe00d2225c60d08960b525bdc5b5092526f64de86e696f313a42f74b778d6214ea5bac18309412dce16a82d3012608c44f84b7181ba035c3ad4167803a094415885cf04f609ac0b382d28fa70b9c3e94b0182e22c02302c58d0c0a127a5b7c1b309412db62878247041119ce2ec867296d705c40994b698b6a17fc2fd850b0c6d023e04789f096bb2d742fd40578082015a4f2c00f022227940444b678a1613042474b658b6e0a8c40d4b6382ca05a43254b61853e28fa24bc49704c5000600080d496bf01943624b5d8a2618da5adc0df12a12d66033813c92a3035c06e86c491c70eac4ca4307860e00d21f1c3f31055089e21c8545097a18bc47183e310fe18942d4822712a202221c0c5b707012d5e1fa8780818f04440634b5387ee1fd20b3c0af02cd2d46149829503b20434044404b81ba012c0bb8104927316e41848938969b0e6c4f04ab98bba2ae24f6c5db13d92d262ee843f0c512d162ef8a9090f312f443c4b358bba10fc30f4a1981ba296a46fc5b5035a237a1a8c4b90636016c4b28a19066a06fc0788350965b0acc11982d2960305dc0444add801a005400b86b48d6f077c4e34673853e17e229cc0f30591001600286b687e31d1c284833287d71604053c0a70b050f96339816e85a30b441f283f10fed0b4641283eb0fe9059e0b382d080af015c04444c9899214e255cc43f0c452ac62e9862d0c3d0f8e2a284bd07c51bae25986eb09550f8e1f189fe950b152c23984b2942f141424a49f58c5617ea4e1c98b092526ce21f8994934b0a8414a490d8b6a24324cbc00d002a005c35f4333802a003400b875a804b2594022831b096e11b41d783b105ce1f6c1808a3106d2124c012833293170c24181894f86b624fe00a801705c524a600a8017001a1af2486c5170cd123a6181851b0921238e2a289fe915320ac412882d0636271244bc2ff078521ce00b86a0904718ac442481f8a92022240dc8eb0bf5205e0d6874a902711b40d68492901f1514255480b854622a2403c25d0eb51fce0d6846d112d07fe4b8898b130e20c2042c08503fd1f360428b528f6b02144a74139810a04e236ac0850da91e6e042893e801b02140064015810a00523bfc085142d1d8604289b2802f021400b44cb810a132a3a0c0851219091e04282468e3f0214474413f810a04fa373c08511c5022604280888d03021443946578bbe096c4d245f181c614a618283c2880f194424343bd854225ba1c3c3c100620f121c0c3c1078a2364542437f8176096c38c437d880e16ca1b8c4730bc22cb21a9c3af13290d4618082e286930bf41e1426b85620b5205bc043016d071e14f85fe810b02143b0408785560b4a042c8070a521e6c3da87cd06a2021c40f85b7038e02142ff82a1053e1c7c3a082370d020b62042c4dd04d6203c04283230a521e6c3e68087103e201c2db83b50f6a071c49483bd0abe159410d838706920df4409434989ba1ed41a882a9038e021c40f85590dce0dc41a9837f06920e0423c8523053e17ec31b86290efe16ec15a88170caa24ac232865703420bd424043bd8f6a0d441548087103e16dc0e3855906fe0e0411b8741053e17ec31b86290efe168c1bdcab9110d09ae3e687b5010e207c1bd837f04d6115a042c5290f361ed43e68351010e207c40385b7038e1fcc0428813077a17ec2ff8a3f09ba1d0411b85650712)))) (q (q (ReplayFast.packedGroup 6 0x9541324bdb856e10543a98b5101a2099415b82b10ee6176436787770efa0aec15c860314562bec24b8b39124e066c5b0873296a308e4546c16905b1105620a8a698ede29a440e87e90e0a1e344b7ca8d05aa221c5ed8992885f0fd4400408597921124298860b0c1e0b4c16a858f028e08e4119808504c90f56307896f0b1e173413783d5085d29a615b878c882b10542e181d10e56180c3198bc902f229a422d8427136129a620a8a33856e1e2a4e5c5c30c162f2422483e905a608444e546a787ea1ffa20acbe305760adc15882a90b86180c3b9877d0eee1b3c368892503a22bdc5348abf13b61a9c26e84e90e221ccc20a878916720a740d68ac5097211b4045848f0b3a165c5a846a793b6105455f85c314d22f24224853117a228ec519865b0d4e2fde1f4842e97c7170c3058be30bd52f9609c8be4811f0fa441c40398072023a5fac51912d6237a5f9c51b0a0e28725f8c48f141a146c283800c97df144c3394a1785a60b5411c8233142d2fb628b866290e70054006887297d717642fd4be9854617f25f3c14713e12f9609b813d0222019400c4be38ab60b4a5f0c279031306240dd4bdf85b60b842404bdd827204f409b806502221b0258ecb1d0bc200525edc143079d2f6619088a4979f18c45e74aa7846e2a9a5ebc2a50bf52f562da86310986142c4b5848c97a702540b748a5898e22925e8c2dd05c212725e7c50b12d623725e6c4150bd92f2e1f4883a9793180c0254bbf830e164a5d9c02d06192ec6287858a974f08942ab4b698bc6044c4ac8294964f085c24f4a4d8a3a286a50ac5170bfd0bb657082ec93232b845a58265082a2932479c5d911e525de34882f491eb176409c86f706662c744ab806506ad223628481df040514f6237848e889b14742ff405f924e098a025c04b0ee22c9c02587c50f1e211c446885b049e017c29e841d0e5e113447a884f05aa0aac3d5829d02921d4229ec05f049e211c41087ed0e120fdc40188f5109e05243a8805b12ee0aac3d5829d0e5e093c0a48b4b132617bc34684170a7923d62dc8b6880bf211c5d385b9109e166c2cb85950b3a093c0a4899107ee1d44401805b12ee016c38582a905561eac14a8293059623d40ec89d507be1aa407980e103560bfc044805f006925de4bb8a14974f2d0c4c84b9581561aa250ac2d50e5e058c06f8a1502092dee2d485e30bc22e9a566ca9515c20bb45664b69908e1c2c4c883f70752200c49c84c505fa227c1e3849301b2069c35443cf803a1fac05683ce964f012c4238ab387e620c2446c04b111a1dc2478c0e1113d2236025878f0f8a211c446883111e21cbc4bb899105561eac2db83a907ee200c33f85b71326221c0ca80c916820f1c17b82fd1632213c4308b2692ef292442348f18096223441888ff13212236025897690ef016c17d8034879f0b4c16a87e701260834446404b80961d9c559804b11e221143dd83cf0f090f462e182b710ee1fac1e889b0879f2da4420824f056e1bdc3f589b101ce2dec1e7883296f70ea44698bb296d31bd440685378b860adc43b87eb136214dc1e889ca9567012c47887bb15661e1243bc24f056e164c43b87ee95672114413876707d2170c15b86f5101a1fbc3058219139523c602588f10ecd285e0b28afa92df14c455948f180961e143dd88f100b625bc50b4b5d8ace1d6a4f5c1a5037e074a44bc0e1112d23c602587850f7627ac4788a5b91fe21a24b7c04b0f761e14478896f13d71c9412782b713261fac3f782d305aa09940568183041a059404980cf140925be2ec85b701be0a844b78b410bfe18dc2888bbe91e3012c3b3804b0f761e14478805b13d6285e3d089e7097e131c4208a27108527ae02588f10f0a093c4138a17107e27ac025878514b615f43a34a5b8542016c5d1813916e21d6c0d5806512ae00d417d8b2f0665285e3c2824f104e285c4f5c9eb0e49285e2ec82a116d123c6025888f104d0e262378a16810b03444f8404b810a1dd4025875711e20fb45dd87c3049e1ee45ae82bd0f220fdc3d888fb0b721ef452d8389133a1c5252dc1490e6d0e2602d838903560bfc52d4b5d8f720ea43e185c316ba16544da4b5d8f722d0e1d4837a91e302144788b92968316dc45c4b3d89722dea478c0850eea2eec47e804a90c3142414f81df12ae080c121806c831f0fdc3d84085831e021443083ed176220ea225c3ed107502160c780850ede2ec43a9437f87ee1d72042c04b031e02142258b3d00b60ed41bf82b7151a0b54073816311e1112e15b83f708962002543c03505fe031e1fb8800810b1e34042899d0e2102161fb877b0752037c5a1878715b20bfc17b844b172e031c38c808511a21cca225c5c30895063e0c78753056e2a1c524870e950f063c02588ff171915de5438aac831f15dc0c7804b076a0fb44348b3d06fe2b645ae82fd0e8a20d42bec19d132515de02588ff031e0adc1da8a4906ff093c361871704c61fbc5468887015a2e520c7c04b031e21842db83a911fe1c440b583f70ef619fc52482bb05722e5c14f87330da21df43bb86cf05b208d411b864b15f61e2c24b8787032a237417e889e831f218402585b7075223fc38883f70ef6016c33f8a4905522e5c2ec88fd01b20dfc38c8293031e06342fd85ff0c6e15f42bb81d295f719543258afb092d012e02583f30f02) (q (ReplayFast.packedGroup 6 0xb4a4fbc1d113971fa41bb8ba912de1dba46dc36f00722f243c588db0e22272c47389f693971e34367877d1395236e0e8878d11b61d4a563c8e7155f0fd43fd48a18c620b540b188a0953b08445f3464f8c160b4c16a8211012628f40b7c23b0c9e05ba1b7c36f056e1e024ebcb5115f50dbe1b782b705522f24301803916722e5c3c586310ea6236c38882a113ae23cc5a385110b3a2cec51448db80721e2c06883f50ef60e5c134819d098e236c39948e78c62239a51fc3f50d250dbe5e482b70f0e28fc15b8781056e0aa420a8b970f1a234439981d10e2205e409c829d180217842f18a2900d60dbc09e82fb01ae1c620e8c5c303a128fe15b8a3e94830fbc4124a3f96ae1dea4a7c4dd162123e61c383c105ee253a478c74b02722c7435e48df8e6604e458e8718919714c455346ab8562217233ecbb50cf91a5626b82988d271fd401c87fe839716a42ea85d7039519f65bf867184ba0b92248c50d0921132649289db06ca0fec264466f924a276c57083650d35196627c84e70d3d183e286848c8c03178c4c545cd81c604f229ac0db01c61d6a297c5cf153a1802275c3c507820e1c06d82e286df0e4c28a836e89bf11bc59f44b3974a0c3c1b5820488bf0bf426288cb11e229fa0e3c5d9038d0f962ec8b6087ab18c4442438d861203841e1435f8a621272019c03305c50c96260805106022a2a166c3ab13160f0c07082e7059a005a160c5a90bc2178c0e5c98b078105360648b40828f2e9409a4085878a0f0c1d5898a80f71f342ff403f807e00f4250407582221af2038c00d002e290201cc559082a2f6c5e48449010a00e40a6885d064a051c1bb835f00f6072c51f82c100e201d41198a37155e14d40b787930f46182c2af866f09be13aa160cbc90ab22f6c0a38449010a0ddc5d482d305aa08e421589f08397093c1bb8ba90b8228e44b7407b8ab22f6c01c841517921124042814d10ba051c192837717521d542e781cb0c0228dc306860b169e06cc07382c1084e14ac03d823905ae1a4c26e83d50bfe16642ca859b07190f562d385a90b3e0e361ef86ea86bf0ddc5d4873912de1cc20a3c55917b62f24224808500721b3c3be81470ee50c9615182d304660f920a6c71d0d861c4c0a3c5cf181900e62ac841507aa0a845e4845f0c062f6c04285d908922ea41bb885d007208e411981470fd61fbc07381b3064a2e8c09c8a3f0b9a1ad403d814d01d6183430786bf0b1a14ac298855b09021af417784b10d410c960d987eb064a0534075860d0c1e1d142c6852b0a62156c3a585bf096218f45cc8481158d0c963f58377175201ea0a3c1790a5d00e62ac8bdb17921124042845f07aa217416b842b007201c429a816f0abe158c338835f0d2a0fd41c640398ab22f6c5e48449010a180c20a814708be10ac1bb8ba9054205e42ec8693173e00e426e85630bfe14ac2cc85950b6a14bc3f587ef01ce06cc1928ba30272173417284b30d79173602780dd11f10c963a586eb096612c4189873d17320c921eac45f1792156420a8bdb010a2174607870f0fde1fac2ec844907aa08e41198bfb03661b0c38e807b029a03ac306860f0e46163429585310ab61ca424084b105de1c6a1eac45f1792156420a8bdb010a2174607870f0fde06cc38687170e3a112416b842b028e1ca42e5872709be173422481470e52172c393842b0d861c742ec8693173e00e426e85630a5617fc2cc859509661bac189831b0e360bbc192407b80f6028432c867d0d56199c1ea81bb00060fa407645cd80e214d40b7860b0abe19bc275c5cd09d51a4e2158605973e159222fc6031792156420a8bdb010a1c440bc82a110ba1ccc5d1813908bd14be3878731178e03745ee442b828628f42c7826e85e7095c2e78be1039502162ac8bdb05e621742ac8bdb06ee03442ac8bdb082a021444387330eee1b3c3c48a170b961e1a179c55917b60b4c16a81650ab2105411b823304722f243a987310eb20ddc2248ba901421aac1ea876b0b961da4215860d0c1e14bc2c6855b05e510ae213844906ee2ea405086ab07aa1dac302842b0eca1a4c5ff460586ee02843558bf687ab14c41ea8a248b9712e446f43e586ee1cd436385cf1815051e1bb8531144a158c2af8bd10c1e172c2e6835f012a051c1f240858ab22f6c1bb8531144a0214307803d0c09303e150829f0e19303651b8c0b8c1a2f9e16a82d301262f9a176c23105d900961d4802483e317240f84697897e1a5a480c5b512010b362dc82cc83ff174c0ff4c0986d217f2600c29d180100962cd802497cb0a745f24b9f86e62e7a5eec29d17b921861a7886088cf0b8423349e5853a2792113c5bd044d2c8e09c8b2288530a74214432b86560c72458c17d1161301e151844c911b0a7c4464b3d88da2cf25b3c5b516cd2c7614e8b1c93eb174c4fa49a58bb226923f9c4b50fe530162db881a902712e440942cd88e20b325cec5b517390e262da8388980718b44864b498b7a2d2259ac5bd166927b62dd89ec950b16ec5424a598a2629625d2c36d1749237e23688de97ff0fd43ae4bdb882a2f24224860305520ac415b82b905762f6c3b9877d0d9e1c442ec8179054230045ff873298032a44165845f88be1c625ffc23705b22e7c2b284dd09da17fc2da8b3897fb0fa43914a158b6a28525fdc727147e1c325fcc0cd17c7) (ReplayFast.packedGroup 6 0x6542328193037e1daa352c2a909ba1a943a48a5110ba1ef2352c489090206540ce84650d4a29543a5433183fe01141e182f70b6e0f142d88c1105fe0bf417583ad11de304c42786a906621dc457a8195033a1d440ee83a709b608a40df8554866316dc02288ef078a16c41e182eb05fa07fc17b8c1105fe0eb435484dd09ae213c198897b10a90cc6244819514a901160ff8c13150601143b880c90b6e0cc442788630b5a111c30dc5050947145c1ad444785fa2ecc24a43318b6e22543d58aa50ea2071c28e8c18865716dc46c88ed071e0f045568446808b16dc31686270bf6290c06f8567054a01141ad88d911da0e3c5cc8aad02fa03f41988339008e0c8425187410c410116316850501fe134c26a88bf08c2116c1cc886d1656186c3a087030d92011437d86cd06562c2454286fe9657134c31085a51655290e31685b714863066284835a949b293439b4a8381920eac4318a830c5a213c3b885b707820bac44a82130f5606743a881c709ba305e2408c158b220992541c3ab10c616dc1ac834d0192304c0ff86270bf6148c14f8b65182a10d454187af11ae05d408e4c158ee222543d54c1383fe16dc3188627134214041ad8c1316810d6e1ad8017001a005417182e70781304e06481ff0c620e5c313851308ae0f5421a884f0ea21e3c3b8819d118930462db8b41078a30362d180708a5f0af429746af8b9e1aba111c6210446136a526c5091499302e3a089dd0c46056414a4c0187220ce205cc0b9052918062f0860097f713c42f74bf78b8a138c2f44bf585621322558c5e10b65156e1758942880f09a413180c90b22101a264c5c31362182c16989250ab6132213ec46d1236218c4a981a704f9111e22b8153088d075612b826d04f206cc0ea4a6d8abe15942998b9e8aa32ac42a88a6c97c3105c16982d502ca2b025eec25102912f6e0b582d8956310d45584b7384a217241f9892d112a267c2f581a10332197c23e8b7297ab174c0254bd183ce0a4a5e7c9c713da0634140822303d12f362748688857f0fbc3dc4215857e09e410a860a978f1d5c0648bb3832a09a25d8c4bd101f16ec4074ba98a36141c00a47cd8bfa17ec2eb87cc97470d341ac85228a4f0d341ac85269733168c2ca83c083f70a6c0fd829496fb130c5d841278b92049a0f7c5c90bd609e40a082d3041607bc43a4b738166164a5b0c2b304620b4a5abc50d0b1526de14f85fa810316c42d689b6809b0a740d580651786001c182804d079604f40408088969f06ac59cc0651671147e14e8065006a147c0ef82008a7b141c29e4b478a821f6a59fc8ef091d2ce60298b7c963b131c0d682fd13f5183e4c5860e959f1a642e38ace961b0d7434d48238ba6208a579c18304cd2a9e11b8aa7161a157a568c1a115e52b1e3da8494957b10d44ca4a55837e064a04cc13b013204da510ca55144214043a64ab5875e10fc1ef404d809a06ac01a4aa9881204ca223c405088d27760448741156926f62cd859513b92536263894c821f16f44798669137a140436a8b35075e10fc20785490c46043c1644a9d849e09443b946818a9215ac340845c95170ccc280884294a3294450f8501109505460a882c893a318bc4e84a438a3a19a251fc8d90a2e2bba519c00d13ef06ac4ab49e78f420aac3c249cb85561e324dec5110cd101c61ad801500e10d4e21f83529357236c441496b901225aa4c8c62f0c46188421e881e90db1024436496b8faa1bc43224903883e13e42f748e7883e2b4246dc5c71799228643a823b0db62af238fca3b0b86207234ac1bd03251a4e2f086948c9f04ec09b806b00c226f2215c36d17650746554848e839b073451f842b024607440b78bc911b618c42da8bd509862fd4152871e839b00e45e4816f03a20734327876d0072206438087e512de1e2a327c039146507362da850b0c620e5c260896b0b160734247442b83a205bc5e483f508561a4c5e7875d032a264c3bd442b83a200e40b78479179210ac52184c50c9e1cac3a682a3035a240a327c4c50c62239c5fa870c8857074401c8bc90892193c450842a8c9f0adc215c78b11ce1c42192c1390d79074620a816f085607443a7842f048a016c453878d0ede06cc3f741d1864a170c21581d100722f24224864e885710ac217842b0ede10ac20a805b0f1a05bc26189e688572f24192842b03a2272a215c9910d9e1ddc21587529323170c51d4325856e0c943c648a587d218261fa87f6864b10540e882b7056205bc5e483e907ea1dcc388877b02f2170c2618397064a016c54588a505f2011c3c18bab0e3211642618427086610ec30480170f3614ac27f858491b717641ea45378922034c0cd82688923222c493819704c510ae49289db09f20eec134819b13210dbe17c849082df05bc1b787d10dda20143b1896f0f0105be5e4803902de1e1c425842b0e4e14dc563884c8a6f00e442588110df211241f483f5106a1fec02d88a50636212429b8768885705bc3c38211840e1da20b7c21111b60dbc5e4844913ee00e45d4837705a60b54049816f0856163c4d589f093ef084446d836f1792272e22488a197520ddc16a842b16e508464e5821111b60dbc5e483f51142081c3ae49cb8072236c103876c8423236c1b78bc913ee272c2248a9c82df024c3058a3d042205ba54ec5c317520ddc4d8860b153a))) (q (q (ReplayFast.packedGroup 6 0x40c4208279018a0a5c1b682bb02310db6081884107120aee0be8460852f031454682790206210415c8851030a214c3f086ff073a0db408cc10310821bfc15d811908120a5c04442bb92521d840ef86a4818b2a3413c810310820ae442882bb08b60b2c08188410dfe04fc0ec8293052216742d880c5070e1af215dc10310820aec1c4c18510a61f8437f836d85521d04195c4c910a90aee0be889284f3040c42086ff1056073442a83f507d21ff441b843904f2241a15cc18510a61ca440a87e10dfa07f64778788830b15440c281fd0e960a7c08188410ed620543f086fd0b6e2fac316885512de1e220fec10310821dac0fe863110a20ae41478848857307f42a885b70ace1dac0c285d9071a1af412d84710572128c43182fd06920eac1c480c9031a111c2fa811e857315441b6832b106d07f62a881850bb21dac40a87e10dfa0ef4394895f10aa07f442882b910920db441b82bb06570fbc3fe42bb8206210431385050656218c1d589288573217415c82ba83fb061408188410bb2189c2db86ff13420f54280892907560f041c0805b03fa2f624afc5510206210430180450b3f0c7c3fe8a7d1305154641581cd10aa061408188410c5a176437f83f507d21ff441b8909087209e64588740830b1e940c281ed0aa209e42cf882b039a21542de895e8b3f167c2ca898517ad15463d2818502062104316863110aa1aac42842798f4a06142a882790b6a275c47581cb1229275e3348627122a21522a8c7a5030a040c42089d710a227fc2a8827918062aea13cc2790ed515461ac855093ff1e940c286ab10a9275e3b587a5030a142c13ccbdd109106160c288550ba6040c420862d0e961dac40a87e10dfa09e442889d70a32142428e8849125215442ca85fb0f120a8c1558a170e51275e0c288550ba6040c420862d0e961dac313882b112a03445f4872884f3061442a874b0206210431685d30a26189c13c882a87c708fc59842798206210437f827907d204fc41b854913fd06163b582b10b9e09443f086fd112a061449642bb8576275a182c5cf03090a3e0a4819d09da0a3a081c3050206214453a884907c61ca41f683f3106e20ac47e8ad910a62e661758acb89d22b2a595c2a3021d0f8e1f1830514ea21245cc88530b6e2caa5ccc10310a22e162748b69883a17ba595c3c507522e1203ac29d00e929d61f98a751055205e5688698864b035c06e8324896716dc0e34075827204dc25980748ad3177c2ce85951815040e08187be821f16dc2ff41038f12040c2248bc8820721541f9882b020616dc2e9862b0ad21ca40878b848ad3040c31585d307e620ac52482a90dfe0fb41fb88370ffa16f454184c700b6188c2a0843f125222fc600410387e620ac54a88150fc21bf442988170e522f6c5248103046a194a081c76b10a608341f6883705660aa43d285df049e1d2c2b48b6902062caa5b4c9890ed52cae3a583f70ffa08bc2ac88150dfa21d4263805b0116074c36f82050f9e0f0a40bc20d0f4a0fcc415876b01be205c5958b6916f715f44244b6989860fdc53f87fc96571dac478c24f0205205e3a5806b16560fb40d58817106d01ae3a5829d0dfe0194030806b11e21d045b44b2b853a037c37f8b2f16d6091c10485150a0624a2586c62b0cd12b1e260891694eb0fb41fb8a748bd3171c20885e88cbb173c32e4abb8a0a24a2541c5bd0c41260e1f78836922b073441543bf87560efc541481797560c922b4c5bd0a061454494843f169215a431147958a1e16e41c685670d7a06a448a4279876a0fa41fa81cd106e1ff44e88854841b205437e81898b920aac12b808705aa09b413c8141041a024c3ca81888c23095c0a089930b9b0f3c13244b380ca17321b6c8fd060b03243c488870ed507f631881fd086622fc2ea85010c4d0a1e2ec88530f7e177c42a85a90b2e2a9441582870c0221241b6830507810db656f8850860b0d3c1a686011092170437f82eb06d60d9c45f83050bd613d43a58af5048a06542c58585096618445d342878c0221242e085eb09ba13a427a88510e96131c122898305d60db41828af5032a0a1c25946018b82165c2d38abb0f4a177c3008ac7098617ac42884dd09e2205c24a4ac790aa165c2d3848d158313744924abb84a216a42cb8aba954b0ed40e64a8d8bc6178449444a385fa2b621c4c5b9078229741c483ab0945113e2788abf0bd617bc2b285c7089e2c3231fc993032e066c31f82d305b22cb40a28654950b13fc286800c950716e42d683ad158e0b9a53ac837127a1ff24b7c2b712dd295617b8ad8948716e45bd49ab97f226aa1b2c5c904a2233434685eb06ca1a6c23e897f87fa164a4b9c46d12e525ee2f784f50bda171420b81a103321f240658b4a92072b8448188db0d3125261d783db129210fc025493f898a2eba268c40912fd075e1d880f107c1052e089813b0c9e01944ac40ed84e209b40a580ec830b085400e892104f6182c2688185015e075a477cb2d142623b415a8be091db2afc20b8a130c8a2b0454648d9953a098a45fc2ff05ee24fa381c5db14e91a9643682908663117c262889b12a6069c172404583fe011435283308d9306cc3f346a58b6e0f142d183c305ee16c4608862d0c4e134c31084d707860bf45a08a4305fe0bac2db83c5075a16c447784dd0d4a1b043b484890902) (ReplayFast.packedGroup 6 0x20fc58487470022193c3f9c7250fd7081c3c2464f82722dc44d7864f0e0e043414981d901111f8e42288271792291c3f1883f16121d1c3f580118f42225449686f50fb220343c289e700211fae3c28845053e2f244b882070e4a301c09c8b710fd61d6c088825d0c9d1fae032842914651f8e5e48a47079f0f3c3a3885d13ce1bd411b82d910ba0514413880d17921a5453684dd0e4a25c415085fe8d2b08dc16c885d028a03441038169112a099416185910a662c9a1e7c827035a2f244b886f50fb220343c282070e4a1a543d089e7112a0044496400f801e0f3a34ac29f180e240447a41e184b6078434a411f8026076c09c811e8fc307b429047d787da20e22b4c3a906da16ca003c0070ad10efe00383be80d7001c035414b800e052a3e9c007117d1efe0038b008a5f001c2974033800e00ca198c00706611e9600389dc8c9f001c32744eb800e13aa22fc00708bd0b3600382cc8be3001c2f8479b800e1f4a1a8c00706a1089e00382268f2b001c4724789800e1e6a3b5c0070fc51d2e00389588e83001c3eb42e3800e0b8a174c00705d10d5600383548e53001c4604357800e0d5a173c00705cd0d2e003834a8e17001c4b344cb800e132a383c0070e81091e00382468dff001c49146fd800e242a09fc007027d1b9e00386e68cb3001c44f4089800e0222248c993110e22640cd80cb092110060df829a83e317242f588cd03e2100432c4075800e0d2c1aa835700ea09f62db835a80d709f403546fb92e601aa37bcbcf00d51bce5d8806a8dd7203c03546e9937a01aa371ca3f00d519f633e806a8dbf252c03546dd960e01aa2e5c5cb00d51b6659e806a8da327ac03546cd976a01aa1a8c35100d518f631e806a8d6f1adc03546bd969a01aa352c87900d51a5e3f9806a804b0094035468593da01aa340c8e100d5089e113806a8caf204c03546018d2e01aa2dfc6eb00d516ee32b806a86e30dc4035459f941201aa258c4b100d515fe54f806a8af7297c035449989322aaa2abc8af00d5155649a806a8aa32bbc035454f94ae01aa2a5cae700d5151e4be806a88f711ec0354315862a01aa2a2c9c500d514fe538806a8a5328c4035450d94ca01aa25fc9c700d512f6505806a897724bc03544b98d0a01aa25bc95d00d512d64f0806a895f269c03544ad928201aa255c91b00d512a64b2806a894f234c03541c1838201aa252c4a700d506fe0df806a86370c6c03544758a8e01aa239c4a500d511b62a7806a888f152c03543dd8a7e01aa1eac47500d50e262dd806a86db16fc035432b897a01aa192c4b900d50c8625f806a863f12dc03542bb897601aa15cc4990dbd070e24c81c2853712b40354287895601aa13cc4af00d50836254806a831b1514035418589321552081c47300d50316236806a817f126419040478932155a021c499063d010625a806a806f13fc5c44011879e1fac007c14305a9001e36880470022001c021800f018a00dc3ad83ed0de6190c2ca810311f500de06280bf0e0e1b4402380410dba1ba401b8011000e010c00786cd049e1bbc132896f01921aa40828a7d02f21bcc35d83ef02321b8c44d86fa818b02fc38386d1008e00440038043001e1b141f483f30de61bdc1ee842708721c2c4d882b70db102fe0238011000e010c00780c50d8a0fa41f986f30dee0f7421c870b017e1b62062c6d1018a1b8c1f781850de5031606280450da21b7437480370022001c00786cd12de1bba0c2c8fd0207032444386cc818b011c00880070086003c3ad83ed0de6190c2de804a817f0044003800f00eb0734362406b8f7e0614429806b0f4a08343c4406b830a214c0818841017e05e40358855122a037c03a874b018a234442440c5817e01ac42a891501be0d242dc87fd11f6260a035c0c50206210405f81790dfe177c0c68849098601ac0f6828704f2020c03e82c7087a04344c881610b4a2c54077829b035e21c2143c103108218bc2ef86ff09fe14344948abd086a168c340861e84f318bc3cd89f3103e160a035c6ff0e9601ac14e8325035a2dac5b6418d830a214c08188410ed602fc0bc83190e9601ac14e832502790316428818510a603143a58ad5020602fc09186fd01d313c442e82d90abe15940a2821b173d031605f8103108205e414e8325027203a45cd86bc817f061405f82a70e5203143c4818d0ed6081c415418d831a21242618794831b0614429876b102a1f8437e81198d1a105c4438993019e032c4bd81990846220a062c2b910a102fe394818510a6040c42080bf0e96031441581cd084221542ef82790c5e2fec42840c5817e1d2c3b5878916f61ca43c482bb0ed603140818841030a214c37f86010b7204642b3825b08e20a4c14a818d03c221b409f845b050e116215dc18510a620543f086fd11de2142143c57f0af6123a062c6ff0552031442a8741020621040be89b90732167a062c18510a61f8426440bf8e520614429810310821f8437f80c5017e0aa4195874102fa0e544dc40bf8576040c420876b0dfe0a1c16581fd0d7a036445d825d05260a540ec80bf027e022402a810483fb038429441198b720e342b386bc818b1ca406281fd10aa046415b878883fb040c420818510a620543f086fd03f90aee0c288530ed620ac14bc42101a22d2a0fec62f03fa214208cc18510a61f8419540c5951a)) (q (ReplayFast.packedGroup 6 0x1c9409c829d16e226bc3838a910eb601945cd8bc30f7d02062748ad10d1100163b380e9000a06b426189fb0096173440687d90dea020458e8301104e1e14007820705521c9409c829d168a1d6a040c08101d2001428784c3035a27ec02582450b9a022c004801302320ae40e18203040a01fc14e87ce8233143c26181ad13f609140c686970b0a16e456d408b81d200140d68081098627ec28782450b9a20343ec86f50f0a003c15982b5110e022c0ed82b90eb60c241f5408b81d2080c102829d005a1c943e7875b0196033c0458181140902060748005035a130c2878b15009609142e6853f03a6013c02d80fb008621a41f081d701020b9a002c78511e21e1440687d90dea0014154800f849e264c132800f04dd001641f8785049e004402580e9048a173440687d90dea001413280c902321c9409c829d168a1d6c027806503f2074c5b58bc30af202243df8436800b20fc3c280110b9a012c30185590fb21bd40d980050906070413846199326066400e868d0232197c2f7841f135509c61278011009603a440687d90dea099406481190e4a0a743df8b4517361d6a002c24f08ca264c132801d03321f9c138849f0d1a0acc05680050a75173600887a10b9220343ec86f50ece1e144f3861086cb0fd41b2892c81d303a43b3448387aa06fc379439b8bd6163424084830bde284c44c8021084225da1c8c4c512d103a607487848667086c29d40e981d218642e6863f104e219c447839b0cda016c261833907220cca1cdc4c305f219b4199c33309fe11bc02582a90b7a15042ed862909b611043c487bb0b0a279c1cd81e5011119b633682070e4919b61d787bb009626cc4f3463f8c32093c31f88690b72262447d463f8c3218fc07484c30cd30bf42dc805b08be226c0d381af017e1ca41d480d9078d18fe07486190986031431f8847031a0e2436e83eb0b72254c5ae43eb87d6209a31fc5cd056e1eea30cc7470afa20fa074c7470f760044421880d0fb21bd411b88ef01d117ce23882e88b9b093c40687d90dea09bc4c987bb05aa050c2e64551832a117a29fc041018a1baa29ac389031a1882251c0c50b6511fe18d81d687e3063430f401180221d9a16bc23305660b5a1e7c989168109de2db88f8802300443dd42758542043a008c275108a004413b8747009615642db8603079e20fc0ce8b0d0a222a2c1d5847e879f208c42342778a2609da156c3890cd109de2db8b0d0095004613a884504ee0ab43928011077a17641508637021e0e241e78747100e20fc5178618879f211415085d9021e16dc2cf8c070a1214d41e742ad84ee210c1f887a10946172c3a3825116a221743fe8263112a0ab40cd81970c7d128e12888430dea1f64406883f112a285c06580cf16a21ff42f9826287e309dc25186370a7e0d3c1ac8551107e201c3a383f1053e19b22a8c103071216dc28283250df6154425689bf097a00cc1d6867c8a7f0e242ec85b70ff212cc3a38807107e0c94062855112a614fc4c54807908613b4203c19d080d1fe61c484a30bb2210c2db86f50fb220342fa8619107e0a3c50b8747055214742cf83f107560e1c327876b052918662ec85b70a2e0c940628953066614fe327861889471764421838509ba0b243a3804b071214fa1c2c5d90c4d09de1c282770b6e004433984a30e8d09de1c288430b6e18dc2e984a30e8e2cac3928b510cda0a7c3d08251112a24b4064801d0196065447d88330ffa09dc1568a07140a117c0c18187131e1fe213bc7fd003a2d4416982d50466049413b8a048ffb0abc0b282d48cdb174c08745f3855a281a251c843051e08dc41f82d90be61c942518a5a8be71bd43ec880d02d217cc3c2463f819628122f9c237110e032c31f438590861bd43ec880d09ba17cc3a3828f046e217441f82d90abe15940a285050a2e14b410d809506660fe41d58645070a218c3fc45f389ba16dc0f685190a3a20fc1f884650ab7156c240453f846e28b442e42c98b6e26da13ac27505910fae1fa853e85930994127878484eb209c42285f301a21c9413a8be90e8e0b242da83eb107d19a60c6832b02bd0fae0ce89930f090b265e48669108d09d641380d10e4a03243dd8bc9108e21142f98bd5059220fc13a87a105420fac3a387fd0cda2faa3fec82709ba06741fa87f906d624ac30088668cdb16743a382a10cda0d641968a8b0fe70aa442e466d8666148c0898099000d0fae42282a10a1214741e7c14b066509d613a80108593209c2da880b0a161d1c421866d108616d41e7415f8c42187c2c183eb02be1c1c10e82c88fd716d458745f38be61eea3f1c5310d5d193e12d88068a7f1fe441383e910ce14fc1b686010952075c18081bf0eb517ce41388451792291c3f185f30c9e20fc2e587470cdb08dc37a87d910ba0b645fc81450fd60934132826301a603440ca81970df626b426e866d17a615923f5cbc9108e1fcc42e823705b2051415480c50dea20340918325096e1e144f38b2d134a27c4086808b0111193e41387e30be621145e48a4712e2211c3f5828f0e4a1d1c603864f00221d1c09c825d0eb610a400683f10d6d193e4228bc9148e0a3c3a387eb0e4a0a8c42389710c9d17ce4228bc9148e25c4423859d0b6a17cc41f87eb0e4a0a3c3a3864f8c9e00423f1c845104e2f244238a4712e21f8c2ce85b50be6) (ReplayFast.packedGroup 6 0x11a6022846888730114329440d808a28aa205c0450c891016022869a868f01141a343eb808a19221dbc0450cb50df6022869e814301140504375808a19521a8c0450d310d06022864a867f01143e4433b808a2262161c0450585089e4aa8227032a02dc2ec892d039a1e7219ac37908750c4617c8b108577175c2ea8517002a003400b895508f2287c05b87db00721bba113c227016e175c2ea8a1b0a2e25e40e542278b4e237405b89550bae17542ec85b5039a1f6c3ce882d0a2e289c37d41cb93a61eda066ca1b002a005c0068074816f16d40e54079880a0df203bc40b081a16ca039c5bd071e0f6a022c53f008a20640668634808b033405b8045100a0d0419f833b00f201dc03983e907e60fd44b587f106360aec1cb8227066e0c441b5843d087616042c584390dfd0cbe1c7843c84f31bf421e4227857601144028341067e0cec03c807700e60fa41f9896b06360e5c19740cd89f6033440480450af102de022880506820cfc19d807900ee01cc1f483f512d61fc41138279016e298213cc045100a0fcc11383730c5e2062113c7b3008a0fac41040cd86da12a423f81bf0c020c0434540b78ebe03341a8404586ea0edc1ba85f1008a16b43af80cd07aa02dc2534045844e2044022881d04f2155c40c4279866a0dd41a0833f067601e403b807307ee0fb43f8896b05fe131c3af80cd06da09e423f81bf0d1518c617f85a3075a0eac17387d307ba1b7219ac3750c62206419a83b68c6b2044317c045103a155e2748a66866b0dd41a0833f067601e403b807307da25ac1d4853f057609e42ab831b094e08a419a80f300ad089e3af82270fe20bf4066837506820cfc19d807900ee01cc1f6860112d50dd6317837510420dcc31a462f808a18fc3af8227019a18bc3f88819072e19b425a864e8cdb01143c484350c9f1c7c410463f89f618d431cc397087915de1d485768c6f0de421e4635903218c63af862f94ce089c3f880cd008a20741a0833f067601e403b807309ba13a4530862d863e031448b40a588aa029421e460f8b7a0e3c53745f187da20222e6c43d072e142c2b583810b46187a2bcc3e9100914fe066875e89fb0e5c2c544fb8fe2089c3af4045808a1d7a257c3d5037e09e21b3c337066a0d9c006447b871e187a1cdc4e907350bce15e82f2842b173c10a4461869a183a22ec4c313dd1126224863482ff11240bf445b889218da22cc4490c710e7e224839e874711241d1444588921112221c4490885001622c800488af1174002445588b6001221ec457000910ee230800482fb05f4002417382e600120bac175000910ce2198004872b0e54002439d873a00121ccc39900090e5e1cb8004887310ec002443788aa001221ac43d00090e4e21a8004871f10e40024379872600121bbc38f00090dce317800482f305e4002417b82f60012121c631000904fe3168004809718ac318804a80d716d428b8528808b089c3f887b3027e00140668045086e0c84035413f819a011411387f1064204fc3168242827f033402282270fe20c8409f8243904201ac1f5413f808a033406282270fe20c8425b813f0f29011602280050efa1ecc1218799117a1c741f683f3101223fc4024243844e1fc40228005019a012c1c4881106e60ddc40c828f0e7e090c1f683f31012201418d860112921f4a1bbc47b0c561af4383437386f20dcc1178563103211ec1638788808b01141bac7b306ee1df217dc5a90baa175c13b427986da0c6c13c4045844e1fc4022880507d2202411387f1008a016c410862d0ba603341c483210636180421c8909129212f445b82fb11621ba438386d4844f1ecc11380cd14ce291426e82370e7e0fd44028315102213a440e84b30f32225406488fd07de202218ac5b9035a1bea113c3f7000a0c8c066881906560dd4410818d0c5e21fc113831d095e0a6c2d381c1062a02221bac3ef07ea2024402871f0f660ea4066836d0b6e23f42b38387019201d436688950f310336066800506ea0ede1fb87f086eb0334002843706ea1194408858d08c60de41b985b905fa0edc40c894f0ab90ede56384dd0a1617ac40e40cd86ea119440880cd10320edc27d882100861fc41f788090b7a29ec1fa8804819b11241ba846508d616342c8837906e61ecc2b1855d046e1f2c1a0833f06761b941318265003a068c33a86790cee26b434e86ad019a032c21285ed09f9147e4438263003a068a27dc3750b1a28ea21bc3f310090586086844101e605821dbc4c30cd2016c1cb8337017e0edc41087b307d7073440243b7872e18bc48e813f13a10dde15b837686eb0dd41bc849c84e32b9441642438a121ada11ec1131665075609c85f109d5046612d86ee81d3205c27d4081857a0752008c243047a0222002c7bb01d200442f285cd000a012c2ef80810232037c14e82710356013c032851f16d62f0c121808884e303a414e81390c9e1d6c088809981321b9c09b411980220014421880d0fb21bd439288ef0f09022e2f5858f04c9020641387670096004400288430b9a03a440687d90dea2fe455f88db11ce1a6433b8081107e06b404581190dea1f64008800510861d9c5fc880d157e236c47386990cca2d2c48c80d304c6220c0c183e901da1e1208cc0e9002207b42f38785049e221c4c980d3076e2efc0d1408b904e177c07480111166))))) (q (q (q (ReplayFast.packedGroup 6 0x40c26d407780ee103a293c9050a4d0cde263833690270e4c22b48118ace00cc1e147a787860bac461433780b60cda317c3ef0eb918363b181cd0ee115461ce80a8842b036444e416784a20ac42e781670c1a0854317412584d6154409288948e03263c582846b04cd15462e782b11495101e1f7876486cb1db42618768811f1e2c04787010fca1c92047c08f105a0d9442b80190fca1c043d385d9080e189c52387f10f15101e1b28857011e20b42038a510aa22d02353c10309a615a42df4407811e20b435384dd080d00661f68019011e2044416436586ca212c18c86a686cb0d94047882d07da20461fb881081330a7404c4073875201ca408c7ff127a20e21b2c3650aa30324443878a86cb023c41683650b7215443ff88fb07de20e2404c9d90faf05f40ba808886cb15443ff808f105a1f94380884b06321d343d0872b06ca05e406f8be50f4d0066425878b0afa00623d0c469034206643d045518aa21e2a32ac3ad05cd154600c86550aa220e232ac08f105a0ea418c88631095023e3f28701011e215c35385378a6e1952353c0190f15023e30c808f154a0fcc5234619876a25c405b816e811f2a941f988590c320e3c047461990b2023c22fc5bd0d3a187c052845f08a90a960f682a4890b165430f862308bf1c1c1158150846305f41cc845682971c1c34e404d846a08c41a040198fca1c0422f804d105a081c395814b0e9a04e44f4841510b2203c00c8a190d4d0136127899304ca1f94380804d08bf1c943d3404d832a032422f874d0fca1c0400787f10552013442c445f803a03240a584790fca1c0439580cb04ce117c0c187ef10b1117e395814b0e9a117c1f2885688bf1c043f2814b08f2099c19d819508be1ffc3a684dd062a010c0c38183131e20e42de84850ae10cee2dc833b111606041e28567071a0b9a0a5c74d049e1f94380884b0e4a1e9c0a588570fe2221c131800f10b203240ca819903420aa430c882d009a1cac3d0c7a1012101362ef8139053a2d1400c8065009a2cbc52981df04020a4408680108c33093c13181a10332221c34688db17f218620a5c7010fca1c943d3874d053e17643eb872b0272052c0b78859101e006406e842900ca27dc0068c0716b216740bb87bf0e0e2c7a0a5c5d9053e1794595880901be052a3ebc7010fca1c943d38811040e221c007882d01920adc2db8a4711f61f5a408c5d90e9a20443958207059220b2408c74d053e04e41de816f10b2203c00c8429144217f2407c5df053a035c5488707058a0b1c0bb89e4901b0eb417f82e68aa30fa41f7882d0ffe093c2be82630aa2212a405c88b0a7d2026528857d1441201e2628a7e900b1c3c36187170fe21c52264c2b709911006062832512a610041aa40b9817602e21c8c1af07211ff6062848e8ff3142c2ff47f1856e003a3ecc04b17dd1f3e17582ef15b220c23e5c37906191e6628786a48f0b012c3cc87cb0b6e1e123e5c7cb11d617da3e5c7710f32142c289884f0ea21f2c1508bdd0f551f2e60287848f33200c3cc87c9872e1eee0bc843a8f331dc454c884f07e620c42db87b311d617dc26e8799080e1d423ccc79916ca1cba3d9c04b08b51e663f687090f3216dc47587b30a2621642fd829f0f561f140b582d9046608e415785f08f671e642db86730f561f1445e878e894f17943cc40918bd6163c2c685c50b8e099424085ef1166032c1b084a701211e6642d87ed0e121ecc3a8879908d21e8627984e309d2105c074825515f11e6642d87ed0e121e640cc87bb10060e6c3d088588f7717ac2c7858d0b8a171c13284810196129a3d0c85b03da1e823d9c19d0f311e863c784170ea21fb43848207110e264c41880cf01962c7442781990d1a186619f86188f33098c127878e8f2b131c1cb83388f0b0fd4418477d876e2dda3b3c3e910790086010801f04d114de5fc85368ebf037406b86a88eb7189c418474786021b1239fc7890b0d1c96155800e8e3b1c743ce471f872e10ea38ec71d0ec61bb43e8800f0f011c761558780844f089c16946f782f6022237ac0b70a0a17e437b850c8de7106c20885568dd30e4c1f846e7831a15140208a730d0112161fb838e85e3067c1788484855f0abc5494247848e161a372c0b711091af609f85fa8d5b0fb44124337872e0cda34fc39d08ad07be12b82ab010e0b5404981ee89fb131c27e469d8b7a0e3c311461d886a18743c485888d372afc2f4838a81672b4423e82550b2602cc1324699827204dc09e811116bd02662f1811301311a5605b868b8486221233ac5b909be270a329c3ab10c50fc61c483f0889f106c188c2f50d220d4215dc9cf0bf1089e16c814509e2157c227821b0ca502de11380b70f6e17542eb8955019a0aec2d385b50622274a113c955016e089c0e68762808b011456740e9808a03a2007c045001d1866022861886cb01141b2439b808a0e6a337c0450d2919b602288ee831301140c44611808a18420f8c04503e1113e022844e89230114248465b808a26aa32ac045120507be02281ee8ca70114476464f808a2f82093c045024d192e02288828c9301144504645808a19ba31fc045142d18d60228ac48c5f01145f345f1808a2bea176c04505d915e602288748aaf01145664467808a119a0b3c04502cd14fe0228b6289f7011459044a9808a2c0a253c04515d1) (q (ReplayFast.packedGroup 6 0xb1438387d70d3d1366339800684630b1414942218462188a10ec21d0c4107a626c81e904420a1a268c3a90a5d10361fb871a85e3189c2ea85d7019a23aa02fc3ef07ea0fdc2328323007e0bc416c82d5046e08d402182a900be10343c1857d0ec910362de838f0ae20f6c41685a9103d017e26887770f1e103402f875289a315f415b877080bf067402f43b989ca13dc1db439f84362c9a10bc2170371057e1c4818d02bd05ce0b986f686f70e5c3e5437786ee16e41bd875686ef0ddc3d883a9057d0dde1bb82fd073e16b447b8bc706910e7e2dc82fd073e0f221bbc377073f0324443875686ef141428b8a1b0b7222e2053c0a7073d02062e7808084f7001c1dc87b704f60a843ab87b10f220944268804b0f8215743de84ed13120dda2aec9890691134617d85b70c4e13443de86530c35134617d862709ba1d5c06f837787860bac1bb427b87721ec43db800705f6043c13d87bd09ba1d5c0ce84d107860bac24444d1833a0324267c8c50ee909ee17d865304f5133647d8b9287730ee43db447d8baa1faa0a3c0df0b6e205c0bc856709a2051c56c43b991fe0afa1bbc19d091109ee50a8a2f1435084e2f0825b17a1001e0038736820f095c15e85cf04f6041c32e41598812056422141618b86249427184f304c6276c059847d12fe0d42003c7330e721b1c0038751056e133204dc3a906da26d2003c2130e92001c3a788370e6a1ccc39c86c70bbe17c41dc83ed099e1d1415a82b301361d3422c84e9150614ac34d855c813720dc39a8377000e1d3c04d873d07720fcc39883ed0e8a17c409182130e921ccc39c86c7110e264c00e81950332131c02d865f093606cc0e982410f121efc0b043b9800e1d3c04d873d06ee084c3a483b90e862b641758acb0e9a183e1b987c8877317c441b87350bbe084c3a480070e9e0fa43a2869d06e61d3427485eb0b1a17bc1dc84808be30aa426744d58876185c00244cf8e661ce436384cd801e1cc21bbc6c704261d24003874f0e720ddc386432f86e60cba1d7c5df06e60e3c1d743778f421cc2142c0bf066d084e1428213000e1d3c41b87350e661ce436384cd0e860fd41f4873d0e8a133c3a684150ea20ddc33184d50b7a0e3c2ef8179000a0e6438386290a9a0224079890e86ef001c3a784cd0e860fa43a28285099e10543a8838f0e9a0fd439e87330e721b1c1bb800502f21356336870c899f13343a183f50e7a0a1410984c1072e133c33182f91351133e266874307d21d1414284cf039a1d42267c3730c1d133641f83858b72218c2b385ad06610a161f982850e85084e10983f30e860eac1fb83848427084c3a684cd09aa1d0a266c8370e6a178c1da83f5039a0fa439e87510e8a0dcc1c983af8d3a08c6118870684270fe43988213000e1d3c41b87350e661ce4363866d0fe21c343a8839311c626543a183af13c5084e003874f0e662a54596816d157e2b4c531414d899e1332003c14d07e61ccc41b8735029a084c2f8800700721d442ac85d9027e208c5d1863f0cc6134c35e85951072187a31fc733106e1cd40a68213000e00e43a8813f18121cc410387bb0e1917c60a6800700721d442f8813f106e1cd439982130bf9184e43781b7056627022fac2b504dd084e1098b80800f1ccc398814d106e1cd40038213840e303a003c74d029a0ed4109816f0ea218ac41b87350bb2001c2f8c3f30299084e25f874c829b1d0c0a6821300961d32109c74304261cc439987390d8e003c0a68733056e1d4409f8285850a0fb441044d5850a0eac1c2c8630e79084e2ac87430e661ce43638749070a084c291836b0e6215ac56c870c84271ccc3a485b7106e1cd439c86c70e6215ac3868213059f16c412d84ea84271b1c39c87330e9220dc39a814d070a1cc42b5870d09aa17d426e85b70bb20cb434982a902ae1f9c0d982130d4e119424082eb15b1084e0a685b7106e1cd42d18613059e084c275819503c10e1641b87350d8e1ce439987490bb209d4386856b0e61053641b87350bb2189c41f814d106e1cd41de870d0bb21ccc39c86c7070a20643a4856b170222d22b5c63f16a22cb415a85f0870b05342ac834d06b20eac4318522829b20dc39a85b70bb21ccc1c28a210bf62e040a68886870b20dc1c28734800f27d42b5817d000d049e2e482ab04ae07bc2f584ef024d20fe142873c824300240904839871e278a41bc7330e721b1c39287308ad727d42fe859514420e4c409856b0c3d20ce5d080dd0e9520ae238825b0b6514862ce8a9a867f032c19f44bf80961b921cac18d0c510a161f787450e660e543a785b7050a23ea1cac3ef0e8a0ea4399809b0ea2170c1ca83c50b2a1cc44da82b70e6d0e5639982858192221c398409b87ea1d0c1f7874507520fdc19185e50e661ce4363838f0b7a15c4021882b0e9a1cdc33681890e1a1cd40bc80df11c60f0c00283c51226026c1ca85b9026a04f43318521050a12fa415c5bd071e0dcc537818d0c6e2cd4331455586e6063419586250aaa0e3c18e48278b8a171c1a8449b84b2126a411c0b715c512d62ef881c893b0dcc25a4219893a128410c81b886c7098c57a8ac904a60954010836290431d1449e873c901b20341e144af864212ba40fc3730d3920761b98534894716d4251410382062ac240cc50517d90e062eb83ab0701205e0bc8454902b) (ReplayFast.packedGroup 6 0x149a13dc1ed04f51bde3cc80068deb07b437a4247848e001a379c80f000d113622680068d331a6400346eb969e001a373c7d9000d0b261648006823f047c003423d847a001a138c1ed04e100460088006862b0c5400346578cae001a368ca01000d0efe1df80068d8f1b44003459f8b3e001a1f1c3e3000d1ade35b800686e30dc400346a58d4a001a353cb33000d12ce259800683f707ec00346a39752001a03dc07b000d0cfe19f80068d372df400346978f9a001a349cbc3000d14f629e800688bb117400341f983f2001a166c2cd000d1a3e5ce80068ce72fc400341c7838e001a2e5c5cb000d19a660380068cc72234003464590c2001a214c429000d18fe5db80068c5f2864003461b93d2001a307cb65000d183647480068c0b1a5c00341398272001a2f8ca59000d17a63da80068baf2c8c00342cb8596001a0f5c1ed03d5165e3ef80068af31dfc00345778ec2001a0fbc1f7000d155e4dd80068aab255c0034525914e001a030c061000d08fe11f800683bf077c00341dd83ba001a291c1ed0a49142628480068a0f141c003451d83da148a032c065000d076e0ed800685470a8c003424b83da092a102c205000d01a6034800680c7018c003451b8a36001a28cc51d000d080e10180068413082400345038a06001a28ac515000d144e289800688f71464003429f853e001a0d5c1ab000d06960d28006836306c40034245848a001a14ec29d000d0a9e0f682a6889f16f423d43a78bb20a4a19fc477074d0c5e3b6808f0f81006600c876c83c711dc0de81e3032507660ec8006836f0ea45568567070e0b8a022c3f307ee0cfc0d084650d1a01142f784810bd22f7c227404587e60fdc19f868d034206640ca857d000e093c4b083ed09d213cc2aa865f02c2011424d868f016606dc18b85c70efa24c22aac52f0f8e1f9402d81b311590cfe127896106c502661f683f707e61e0c3c0877b0d9e1ddc1d480990cfe038449c85b70f0e1e3418c8007067e06ac59c8710813315543bb86cf07ee1dec1f987810aae1e342ad87870632001c19f871101be29542908b730ee6026446f433f863210742348bf7169617bc20b819903420cfa2adc4c50cd1155e2aa83f30f020fb43c183f70ef616dc49e8aad11f61e1c17580c908ca230c0ce8007090213740e38a9d04c915561f9878107da1e0c1fb854b0ef5080610080068a970db423f831b00b60c8425789370e5114e6274868d15be2b2c4c6839b0bde1a24384877100420d842e381990cb610120eac1d5000d14be16e82e10941143e38a87c90f6113ee3eb833487cb20a441a884d11fe1c9a14dc1b305350abe1f28006846705b415784fb04660d02272c23705b113562198454899716dc4a1420b841615e222fc3f7084b06741b143ff86e60e3c1f843fb8a0214440664167824a059a1f5c5ff089a1374284855b01990f5e05b88230ff2116a1cac50f000d0d763a585b2865f0e5c27242ef8486189a176c38f08bd0ba62db8b0c850b15dc47d837901ee00120d6c4c3178906a62a583dd06da0c7414d41698352001a0b2c017001a0054172414b87aa0ba20a1c1ad000d01ce039862f00e60fb41e6814b0286276c2f7877109ba13d427887690eda0dcc14286e682871d5c3ac807307da05a40a1835d083e108c27c870f0c8a283c3b8807307da05920b4c8db07fe1d8c2f584dd09ea13c43b488811145050e3ab8b6115c21b2c3ac807307da0fac351832f0286102c1768169128a1c3c3b882ef02cb183c3b6414382ca050a197c2d505b20ad417642ef95c20fac35183ed0cda050e1f4842480e71d5c3ac86cb0eca2d8403981430de61d6436582ef124a17ac3b885c10b7a0e3c12c876d046e13541134259872e0962177c4f509e21da43b6893d072e0cbc306425986e610f20a1cb610bca1d6436589db0bde175c3b884dd09ea13c427c85c10b8e16f4440876d0aae0dcc1cb838f0c46115c265858a80e71d741fb86cb0eae1d640a181270eaa09643b885df0eca16f4021838f00e61d8c26a876d06e6117a12cc2b70b8624944d8894513b60b5451e84f907f60bb20a1c75d04b2050c3b442598eca052c27a85eb0b1a120417582ef155a1d8a0a1c7590eae1b2c0c4875509921dc43b2875d02860aa415a827304b21db2139cb6109e208dc33682d9139a181212cc0c50bbe0db40a58545072a15541eb83f30ec624e42974143818a11e436582d305aa08dc1b2876d0dd606cc139826d028609645de804c89cb1f5c22b414b8eae17943ac86cb0b2a165c0a585590c7e10543b8866309ab08dc2788b6105a60b6457088e711b60aa415a8629081614ac58b414b8eda1d5c2f885970b2a052c27285b90ed213d4468887d0ee21d541b984d50ce6188a26ac2a90e0e0b541ce816309a913963b283e90ec5052e3ab85f10b36165c2ca814b0ed216e4306838f06e61a7430f854907be139429c414b8be2165c0f684f50c36234443e87710eaa0dcc052814a8be31d6436583f30ec616e43b484f516c217a42f885ee8c37179430d46738cc61db42cb838f06e61d9429a80bf066e18ba331c63f07e60e3c46a463f846e1d6436582268c371d64365876f000e234427a8b610bde1dc42f5838f0b8e17c620d85568baf17b43b745bb8bbe1c1c314455d93f6001a297c3a90bbe16ec2b4825d0d8113962cb85950c46))) (q (ReplayFast.packedGroup 6 0xf3c4c541e1816e16d405885f711121e3c3b8824f0fda1c2423782170ace0e3435481a704ca1c9406487ab03c220245404217816216d405b85f7111217fc08dc11b106105b61b6853482371e3c3b887ed0e12081c00382a10e4a1eaa08ac0b70d1602c60588ab3022a216c2db878f0ee2093c0a487c50f66183c40d8007053e22f43d5411587e620c43e281150ee202c42538007076a037c1fb88030dd61e3c3b884a7000e093c3f687091326099409381a103321eac32f81391729045605883190ee102c642783f307da0fdc418883d127a200a04ac25102c10086059842c803716f455c4007812a1c9c010872f000e046c00d891f02921c3a00dc01b00421cbc058811502c61c5404a8727000e234439688cb0e56090c2138454823702c438a80950e4e0084397800711a21cb400d82210e420ac438985d90e1e2c244b6872b09ba0bba08ac2210e2a0254393800700361b0c02f84250e1d02c604a8727000e1b0c110845f0e1d00860108007012a1c9c058801a8043001c04a872709da008439540b192da1c3a010c007012a1c9c110872109ba13d4174872c800f0254393801b08ca1c5438b870f0236001c08a868d004210b456b8b370cf60df41db86870d6205b44ed89190bde098c2748199042e0114058416d8d861c5c04a8727085a08840b685e707ee068e059836282db0254393801b08ca088439086510901008604a87270e1e001c346811b00361194110871702da008424085ef06c21012010c70f0236001c0b680950e4e1c54346801b04421c5c26e84e909e61cac202837d13b617b4343872f0042170410b837305521a741d7873082db045404a87270036119411087210b8e17b41fe859304c21e9a003c70f0e221cb408d82210e4216dc361801b012a1c9c38a87170e4a1c4c31f829f0bb2001c35e840d078e19fc17582f71682230c50881950c89046e0648114800f088439085b7012a1c9c00d8465000e1cba08ac8870e21025638787111776025206ac16d0815000e0d1800301a9025604a814304421c842dc88070e360f141d4847680c70974149829503b2046c08a80890aee00440318208812b025438741f1846e089a04ac0950e56130c11087210b720e342b386bb08e2069c3888675177622e204ac71504421c8400d87170d8608dc42e82d9044e058c0a2872d016e02540f881eb0c321cba0f8c01b04421c842ad840c83d704fc31340958e2e1b0c26e85050a2e157c2b28a110a6214cc296838307f21cbc1c5813f1025006e38a82210e421c5c361870f07760d1c1c3801b032a066c0cb819d0e4e1bec19280c509ba254c35d80ab111607ac11b885d05b215942af8145012a086c1a041eb8e1e0d1c1dd801b032e1c5c361819b033a1c9c06282210e420c944a986bb015619340ca83870df61cac52786750e5a0a9c0f881eb0e25006e3878387125a098c13487130b220324199872d0bb2006c393828f0e56012c2fb872704421c8426e85110a02121c50882eb0a4d006e387892d0e260ccc39685d904c60954129824d04d2138411087210e2e1b0c25186550036197a199c2690192098c2c7824d125a1c4c1c384e104421c8418c85eb0e4e137427880c514861cac2d980410a8e0eb4199438784421c842db85b90e5a0c6439343478e1e0d1c4c98710855b174c156434784421c841a385b70e5a13bc38843478e221c3c1a385b107761c5411087210e2e1b0c392871304ba0e1c35d43478e22138438a870f0e2e1b0c277872d0b961c9c366834689df1c3c38a8887003a065438b86c309921964007872f0e4e0aa415981990cf21cac277842d0cf62b440dd849a8d9b0884390872d0c7e2dfc23181c70d0b137458d467984421c5c274898d0d1a2b2c2f785c706c210141fb83108cb30eec11087210b72031419283150b9614f44a9860d09ba1cb45088655124a17ac43e872f0b821c4c1c4835c89570e542a343bb8e2a1c3c1dd87130e2e1b0c392871087771c541dd86590e5e0e2439581bf04421c8438b86c30b3e08dc25583a90d9a089c39644ab8e1e0e2411087210e2215f44c98727032a12ac18e857e8cb31cac38787170d86059c389859f046e18664a2871087771c4424183ba89c3138438845358642016c257847f0e5113be1b9818d0a6a1a1431285dd142210d428a824786f2091a270c3890777201439742ad8096144c156422187e608821d7c24509f90d1e392871284431c54110872d076a0734397813f0c320bb45fe422184421c3c2f785eb0b1e0eec13242218e2a1c5c36182210e26049c38842218e2a0fa439183b5039a1cbc2de83f3071e27541fa871b09ba1c5c1d785df0e4e08841b9872b09e213bc270870f11b60d1c33c8143127e1c4435d824f0302147a1d7c3b508f213a40b7872b075e1cba233c22b0fad061e0c3846704cd184615586108beb069c0df81d288eb11d40e0863c8abb0de45ab429b8a560a6a254c3c1070e0c3c1a683790c6e2a8c21d442d89522cdc413402f872a15742468b29005e1962075c0eb0be90cce019848c842f119416982d5085a024c57840b18666085c24f40218d1a119401f83191256230c134826309e60b6c01082530162196c3d0865e8e631c6c23bc3ef0e45077623b81dd09b50fae26184de83db20341e2400787d6001a0d6c1ad000d07a60f681e88e1b2fcc003452783da) (q (ReplayFast.packedGroup 6 0x174011808880530a8406e801b049a20cc5ac800d051218542ce85ab0d7a03040e78317046e16bc03f808303ca0e8c22184db09ba141409e8029139a1d7414787fa804703740ae8b6b00460412060c1cf0036097412d85b10b3a1d5c060819d07e61edc33f818e833b1f0c02780dd0b62167409182e9033a13ac0e5419d8b3a16bc19183910f7a143c0ce8bcd0f810ba629081050f6e057407a83f5071e0f643d883370c65030602781cf003603742d5859d054220cc5ac827b001a0ba447985ff027a10dc26b802d020a0fd406089330f610a262d5859d05110ba617781ce851327e42fc427f827a0a0c09a424d8e0e09fc1448afe839f0a7403280dd003604cc1468b6b02f300440d5820080371efc174824d02f203742d8859d00360ccc1f981ce866701cc0ce833113261e32198c31900e5073e1e288288037093402781cf02ee05e406e859d0b5e0e440d78307001a0cc419983170a461254184845900360b4641786ed0fa207c200dc415010a1c1c00d82d0866705e42d7859d039e037402781af060e00341c887bf0b4a11d4261804314ee2524168433181ba013c0d783070662130c53b8b8e866306bc291849506122e3a183c067060d09360e7817906620934177c3f304f509362ce81cf054216ac1988163049a2bac177424d8b3a0a840e7817901ba16bc0068113027600b4482824d07220f5c1a982d0849b167415085ab039e17fc198817702e20932177c4e5062d093612682ef0a390cc62d5859d085219a400642ef8b56169431587a484c3146c3ed40738ea601cc3b7424d81ba16c42ce808504530f140b741cf8f7e08a412681cf0b4a16bc0e0832b050d073e0e7824d0f7e07942d585af0452136c2d281c10c7a0bba0e7c7bf03ca16ac2d7822909b61414126817702f216940e085bf050e23fc25881cf010a05bc0c741cf8e0e073c25c424d8f7e07942d585af0452136c0bb81630b4a093404287070e06098431585050a120c5c272875716121ef2130c59d0f7e07940bb824d010a1c1c06e817902e20d642d282290b76110c47d87030b5616bc13084da85df1f84174c29d00ca0b3e0d5869284c313741ac84590a062a1413082cf109a25b43b742cf80e60c645c5424d8f7e07942d585af0452136c1ac8179049a0b3c542816f171d0b3e1538b8f082a05bc417882d0dda1f440f88506854f1414284850102de1ef43ab8b090f8109361ac817102f2180c22287bf03ca16ac2d7822909b616c42d2859d0cfe010c2b8824d077a140422d424d89ba0932130c75312da1e1a126c3ed124a20ea114c7bf02f216742a184d3043e1534042845b11e608a4126827304c20c5c3b180390ead09ce3ba878100721e2a130cbb912c21fc43e187b70a6e0a740fc42298b3a0b3a10bc3970939075637480848237067423c8085076a05bc08d80d1099d046e042811b08f20ed40b781d50f81078602d84c70a9e0db418d816d12920d9a0eac3f307ea143a0adc2070ee9046e18b804b08f202141da816f11a21f0a08ac179000d03060aa82990522056c06040fd883a03be1e180df81be001a042c0ef022a03f404240b1820a0f6400240858236213c18b84c30ee2045442d878f049e1fb43848263110e065400e80c9010a001c10380cb106216e419d84dd167d02163b8878f022a216c44380c9049e098c0ca80b1062e046c42787ed0e1205e4042883107ea14dc401824513b2016c29240858b720fac042411b8ee2045442d80b1094e001c0bc82170f8903f62ac863281df1dc408a885b01621fb407e831701de213c2538acb000e1f3c29c40ef822a216c07e831701de016c40183f5106216e43e2878f0ee21fb43848725001e19b43d582a9056a001c13981d481df03f418b811b022a216c3b8878f049e1fb438480ef04ca032408280e70f8a09bc392866d056a1eac00382730bad03be07e87c5100603bc06281e110620fa441e821b82da0c0430040ef862e046c08a885b0ee21e3c12787ed0e12156c093866d106209943d580070a6e03244ec862f0a4a04e4082801101de1aa20f0c5b905fa233c198411b822a216c058878f0fda1c240bc80070cda1f1207ec771022a216c058878f023605e40ba87d7000e1e24253884f0436200c11480fd11e20782114c0b10ee2045442d811b02f2001c253884f0fae05d43c4821b10060fd441885b90986088411481af0ace1aa2114c7d702ea1e2410d880301fe0782110c1a71191086e261805b072e1e5427e8589091608a40e9411b81621c7c4018771022a216c058878f049e1f141318887032a032410b884f07ea20c42dc83eb066a046a10bc7710f1e221c06487ed0e12129c2be8725000e175c3d541e189860fd42ae88310b720fac08dc8b916310456058811b148e0c5c08a884f0f0a001c475878f0ee215f410385130eb5046e08a884f01621e3c3b887ed0e121f14392811b0f5615ac2be800702f21d7c2eb411b8f1e1dc43f687090e4a1eac2b5857d0272001a08ac78f0ee2093c08d85050a2e2c641e78831023611ec26e8115062e16d40588217018a07841c8897483c302c408a83170236137423d8831042e145c0f086d9061a05b43b342178f1e1dc43f687090f8a08dc337800f05b20ad453641e18f1e23c43b8411b816e16d405885f70bfe222408d81e10b6a1e3c3b8824f0ace0e3435481a714ba) (ReplayFast.packedGroup 6 0x135404787da83f315141ff831c815b088c04285df00a100d641480350dda02b422f876282f30aa400740ad815a0c5c01a8829005220bc18c876282370f341f683ef017e0872056c829006a0a3c3b1406383b208c201ac8290fa21bb4056846500c6046c18b82450f021d8c392879d02f204e414e86c516b6013c0d5806503f22c4c01a41798fa21bb4392879d0446021400387a1105e18ac289829f0bf905562de8089088216ea08dc829015a1e0403184650fa21bb43b187250ad61e74003829d02721b145ad804f035601945b5803516260552031c063062e1e0408d876280c71e043b188f1044602143e886ed0e4a1e742ef86f3000e1e84417800f0a260a7c1548062815b20a43c08763015a02ac08d8217062d02b64148763044602143c08179062e09141958483042e1b1402781ab110e074c05681b3133105e641487630f0205e43e886ed0e4a1e742b5859f000e1b145ad829d00ca013c0d58b6b006a05541b5830a842f088c04287d10dda0ab44178127001e264c3ce82a915a210b425a411b844602143e886ed0e4a15ac08d879c82f31e043b18217062e088c04287d10dda1c942b5879d000e167c5ad86f3053a1b1403281ab059e2dac43b87bf02f204cc0898596842f088c0428245042e078435642238fa21bb43c082b7001e1d8a10ec3370fe907ae0ef881483cb0dcc042409d8b72194c17e839709822e0c49d816508c216b404e41cf8b92094451c41cb8b86164a0cec29d0d31063e1c7808482ab00440fc415187ee1fea0a3ca510bf1029e0538580827b0554082411b8de6001a07fc13d000d03de2b7854681eb00a440040c18c4e145c282827c814b170c51a409d8b72256a047c5db088e113a033c46b16e901761f788348053017412180290b6e1b941c088b901fe1c7a014c2430dca00a40428559005605bc3ab87b70236144c03389d280bf1d7402f876880cf090c02e86e5069a030202ec09d00ce00a404283fb0486017431385d90bfa023c34a81470fae0a9411f409d805202141fd824300ba0cd41784067848600a404283fb00ba0bc41bc806701490176014808500ce090c02e80cd06f20274052c32b0b150276014808500ba0334121824106f209e419a405d80520214121869500ce01741ee8559013a1a92033c2430dca019c12180a5069e1404060c2f104860ebc01480850ab2027402e40a580ce0e5c01480850486033428884c709310276042802b02de046c3ab408f85f6189a033c029010a090c021808f019a14444d1806700ba16dc31385a9095223ec32180f70669019e0148085076a019a047c029010a090c1a7850105e20174033c16f13a501760b787b6805705bc3de40298ba6090c015802906f2268c19a808f0fad00a6014806700ba174c01581eb0fb60e3c1f48996811f152410e858680bb00ac2e9824300b9019e01585d304860e4c02ec455014a1214586402b8a2200a40158259071e0e4c00b800d002a265c17383e904ee1f6a015c511005200ac1c78393132e0fbc439402b8ba6090c2e6809d07de0fd417688248053174c121802b0a8214040f586250576187c2d084db050201440148b2502a2115c1cb83e70139014638e87b6805714042a08243086a1cfc21a85010ba6090c1ce8b0d011216642ca82228053090c2e9844f0c120e5c4a68259072e090c2e9844f0726265c12185110b0e0cd44d1821d0df9008e3dc83e90f6d00662ce85b104b6097400c84eb0d8a008c04281cd0ddd008e12d801904ba008c2ce85b109d61b1417283e90d7e0e3c585402384ba096c00c82e30b6216741f986c516b60f1a00cc1cf0032008c13d83f30037073c00c802304f60ed400d883301ba0a845ac800d0b56167435e85ff04fe0214153802d07ea1ec41f486010f71008e12d85b10b3a13ac0e780190f5a1b5c3ab87c30a6e1eda00cc1cf003201cc2ce85b104b613ac011801b01ba16942d7899504fe019c015802d00ba0034014849509fe134c2dd818f010900a62d8899504fe019c006805d00e616940b780850b7614ac2a08aa7011d00662ce85b104b60064275801b01ba16ac150883316b21af40068a2f02de021200cc01b01ba00641e5802d04fd006600d8029106603741508b59001a0064042816f0f6611f200cc01b005220cc06e82a116b2003401181cf0b56169412682890c5218ac2958019046e158c11b845105b100a601181cf003603742d585a50b3a16bc03980290182021412686230c5211642b6857307e60fdc3fa819d00a20c0419c40c182de07341c88b528053037429040238b3a16c412d84eb039e008c03980dd003600a412e80c101ea06764178319105103060e78023018201cc014801b04ba06740478237039620bc37687d1044d072e06e80f587e60e3c21a80f507d20fd4082805b0fed067600d80dd0b3a16bc13f802b005a130c2494029804603040e780730036037412d85b10b3a16bc04280290506063c0ce816f035e130c249802d026906762d8859d09d5063e04784eb046e25141394029810a13ac0e68029105e2bdc416402981ba05bc0d784c3009e0c1c1f58493001a00b455440238182006c06e85ab0b3a16bc150883316b20034011850104ea17e4315808502de130c4df40238182037400d883305422d6400685b10b3a008c0428a2f0451008e06e801b054200a409e82a10036)))) (q (q (ReplayFast.packedGroup 6 0x4443774279822604da13bc26904c6034c129864a82f705ec02cc059073201840544053804a04340888113002203ac377805300ca0b3c044817b073202a213ac0dd01ae1bba139c7890d0505fe10b824282a70e5c38f84c7087a054c028878913361f4a091c123054904ce091817e81cb048c072406d824601b208ec1230239001e0998006826b04d4003413b8276001a09bc137000d09c6151800682f705ec003417182e2001a030c061000d0196032800681bb037400340e381c6001a096c12d000d04c6098800682ef05dc003426f8542001a06bc0d7000d036e06d80068227044c003410d821a001a097c12f000d0446088800684c3180c22d42598c06112212bc603088906163018184808f180c023424d8c06154a042c6290109092e30f80848493188c04242438c420212120c625010908f621a80848467111c0424231858a0212114c2c70109089e21f8084844711b4042421d8c2e021210bc549010907e62a08084831b063404241eb8c5602120e6c389010907162ee80848363176c04241ad8b7a02120cec5df01090626127851e830f0b840c3402f8b7200ba0b9c987182105a61d682cc8033095c00c40c1816e03020afc2db062105562db8810827f170c3054139864218c208fc5b50dc5046e2f18890820717840f540fb8b6e19fa075c25b023d039e122869a81ab16e416040c3872a06b205ec5b70acd02d60d7893e815b073400540a380161eda04fc7c300520c5a00ec5c90556093c00e826f016a244200ec01912c62bca001c2510466099413186610cee0074001408f82e6001a028c393010900f62db844c807704fc0424035819e032c32540278b720d3c230401b807600f44cc86ce80330aac136401787e6002e0288223010a177c3c0800b006a1d8c0138017062e006c2da861b0542285442e89930552065400c8b3b0fb611bc282848f098a2d4a00dc7810016006c30987d10dda20bc01bcad3157e2b5c54a80d4802f00d43b18027013e002c00d8223010a1ab400c8bab002e00d4261800b06de2d4a00bc08f0b7a130c2ef8781006e0ae40e9804f01f61b1455a81e7002d00de26180370366074c20c804f0d8900de2de87e713320aa40738037156a2d1a04fc00b0d5a009c01a8bab035e254201bcb49006e1f6a047c5bd0bbe09043c48249058e11040aa85750c45009e37687d100161e043b1800717b62a5444389930196033c034802680f30ae4102406995fa0132013c78100161d8c0038993110e033c0658a4917b61bb43e8801b044602142ef803508f2099c23581b5093e14ac01382af105d009e154800b02d61e0401a8223010a1f44376841d0cda10e42f78317012e137422981ad0c75002e3c08069105e1d8c028801b006a088c04287d10dda01e40a1800b062e19b4443800f000e0324154829d02722d1436280650d2605cc0ce400b8286130c1b98395048a11741d783e30aba0c3400580270386074a031c01d032e0acc031407984460214034882f0dda1d8c00d87d103e20c5c1b980510bbe003c154869d02362092034c7630446021402885df006a1f4437685b5027e00a434783170f0209c4596888705b2264c00e819700c6001c15086bc80c7032c4054025853a001a00dc025000e018c03c8035003616d44178223010a1bb43c081890f3a04e4379862f0d8900960128317006a006c2da882f0fa21bb43368780804b00d4031831f00f202b411180850ab20e54454802502bd018e01a80ad044602143fa8063011e0c5a031c781006a006c2da882f0ec601e42ce80ad044602143e886ed0e4a264c00788870cda1e740ca82a90192001c09c829d047a1a9c3688063168a1f6c08686c500d2146c0448307013e082203cc035003616d441780ad044602143e886ed00f21fd4047831704e2089a047c3f703f101e601a8223010a0e2403c860108fe12bc3a34079806a006c3b185b5044602143c0824f063e031425b882f015a0e243e886ed104a1ab43eb8079062e09c4047863d0a5603ac278866d05b22d845cf8560811f093c5dd89d880f30dcc40e83970c3a0fc200dc01b00a100961f68372803701e418b803500360c7c05680c5044602141c48025072a12ac047868102d2224401940258446021401a8079062e006c06289c9015a0e2401287db112203141c884830d89023e04781b102d21b1435185290d6e1f6a047c31f0a1a14f41304079806a006c18f80ad018a088c04283890722023c05187db00f21b7436283b306ba0142051c03500360c7c01281430a79009600d80350446021401288250146085c37a40a3803600d40628391063e088c0428389088e1b743628781096e0094376882f0d5a06243eb879d00b6097408180c3017a0412047c03500360c7c29482f906d226a203cc223010a0e2401a808f0afe006c0628391063e12dc2ac8025104a02b4028874b0b6601e41d9857b0d8a124c2cf8329064e17d412580a307da0012047c223010a111c00d8035018a0e440568389094a06fc36281c50fb60ecc047421787da04fa0e2c31f018a14a417c8369038a124a012c03500360c7c05680c5044602141c4831b097a0e4425786c5004a023e2d9825d00a1006e3fa8a410446021401a8325018a12dc5a987d70f0202b40fc83170fa21bb4047882f05a2049c0a1866d0f3a19cc50680070036251a047c13f121a) (q (ReplayFast.packedGroup 6 0x6b41ef8643044e038c10e84c701be0f0c2908897064e1f4c2c284d7045a06cc0de80190d6a1e8c088821481c71e24263858304e6137419380fd0bdd036e12789d9020a03cc3c488f103a502e600580df022a03bc05c884b14d61c7c19a8455174a0c3c0c78135009e04f205cc00300161ef4015c147109a0ed43ee86f903e1002e4148769028e213400187dd0df214da001c7690f7a1f7437c82d1017200ac3d187bd0016005c1da87690df2000a05cc147109a00ac3d182950f7900ae3de800b002e051c012802b02ee05c4044823103b202e4148823f0dfe11640ac402b8f7a002c00b819d048200aa05cc19d05960764081829104ba04bc09683cb00660802015c2bb01b6038c35a400b8f0e051c42687690f7a045400580df0a42261c01587a30b921f7437c86108057095c15d400b8f7a00ac108800b022a00940ce82cb057602e406e86b48577009409b80ff02220af2005c7a30f0e002c3b48147109a1f7437c801d0529084615487690fba1be400787868327037c0c9401d932600740698894828f051c02582ed1095051e2f287bd002a07fc162801705da051c10882bb02460b1a0a3c5b7053a051a163c7bd058a005c1da85e5058d0aee3de82c5002e179400a81ff00ea05ac1f6883505760bbe15482d4857717943de8015035a0bb416280170b6e07fc1248227057501a6007888713260ad406580cf00d10bb63de82c5002e0ed42f282c704221ef416282e982d61392162c787058a1e8c17487bc858b1e1c16287bd042200a442582370ed21f7437c80628487073411987f30485018e16c800f110e018c4c942c58f7a08442f28015007607fc03a800b155e00ec0ff826f0bf616742fe81150052115421d823d18120e6428e808904620cb2108c7bd04220bb43d142118f0e1ef410880170ed20b1412785e5002a07fc14f803d02d609944c982d9019206541178b410cc62b72176c78705d31da43ee86f90e49084616285e50f7a00540ff803b042220a405e88b50c4e0a7c284851915ba0eac028840f059b11540ba811c84231e1c10882c58bca1ef41628017076a0b1e1f683e4858b09c42f287bd002a00ec08a85fd0a12146456e82c180a21152120c25b04ad05660ce8241048606b40ac42bd80ca1ad215dc1ff109629440f585f6852b1e1c37c81ee8283067411480a6820706741188140814f00940868294812b0184044409381261ef405380950f721f0c1f68028814f153c0538093802a0ba449284dd07ba234408180930db62fd436940938ab2024c3c987f10ee5029e1ee834f0f7a02543e180290a02012c19580a6812b1eb436b809506320dc43c842b187de1d741e680bf07da0cdc5128316852708f45d6428d831e0922136c9cb0f5106ae03280e303560914100828d027509ae10587550ea609463658759024d082e12e825b0d81059e0c682428293019406e80fe828307641494125909a2004092883b070a0fa441741258436213208cc59b07620e4417340fb857a0c1200ac01514d1024e12885cf056209ac169814102922484049820a802b03ec00a812502321d72092c01502de16dc18b812504da1d5435582710576059c2ff42bb802a09b43aa8125062e1aac0b785b70a12146406683ab051109b60b781250bb209bc03a826103fb037c08a8193857603ba092c317002a05bc2db82ed00f6176414f82c5007a2e1c066407b862e1b2c3aa82b1146e289c16a853f0cf60bcc3a9401580f600540a840758b6e064a00ac07b02de005418b812500e9064e13785fa824b05bc02585d90b6e064a03ac07b00ea05bc03d8015062e012c2db80df024a064e2fb838107f504964c3816e80eb05ac1358048802b16dc2ac828f04c2055409282710d2e17ec2bc85fd053a175403a8519002905562db829f058101ee0b78029062e0ba4147815502e604942ec807a82e716dc16681678b520a220aac16f017a01d407081fd078614840aa8173174a0b142aa812504e103ee0b782c700520bec18b816701f602f444b807500f60a3c174407b8b6e0a7c0e3807b09ba2d0426580c905d6305c443878681f7059c014831702de0bec2db876905da0a7c0e382c5007a137406683ab099603ec175874b090212242318591032a1d4c15b826d036602f436081db03250bb611b89450ea5059e014831702ce0bb4355875485db0a3c35587a282cf05bc17686f90fba1da40b387a285db00a418b82ed0eaa0ac451380bd112e1b04169822f00b60c8436342ed85f602f444b8075059a04960928048859b16dc06f8271168201ea163c2cd02de0bb43a982b714920b1a176c2c702d60bbc3bb86cf05d90bbe15b82d485db1fc404c42c78bb216dc06f88b904de0b1c2ff42e98fba1be4168c7f10f0d0b36166816e859f02643a942cd8b6e0fb416680df11f61e7c37887d502ce1d92166cb9714910b1e2fd83fb04c10b162ea8509021d0b062ec803d09b20a7428480cc85772e9407f42a5854a2002156c165031e06b41ed424b831e06b412542a785460a961f7883a8547063c0d685708517079415081d5039a0a2a150c1cd0b4e07140d8828b82ca083208bc015022e0a2a0c8c3d503210a762db8aa082330fdc01440bb8e8202ec08c428981be0f12141c3e908aa063c3dc428183ba11cc19f427f81be23ea12bc02503b603ac089829882bb0f840ae825684f7) (ReplayFast.packedGroup 6 0xed40908b6901dd048634485ef0bd6068420d84110b1a17140af848081f31b2c3a98759024e03e2081c0610205043605c80250412019438c40f981be1d54012805d0356082a02ac091000e000c02a8017170a03be3ac86cb0ea6049c071875480ab015400b40e3804a037c290805c8123000c00387c30eae02443d686d700690246048875707e6028c07780e3062d03be3e187ad0dae2dcc3c840e3804a037c02e81ab017502461f980a30f86024406f84e910fa1e4401280db0b3a017206dc0df099902a60e68166814f09c42fd405d80ba05dc08140578112015c0544087835a0a3203ac9811511014e0248754803307141d588b911ae047420740078006014c003801903fe00ec31384dd00ea002c0148317046e13940b18a230875002e0ff803b0c4e14642848135001501d6014831703fe00ec45a827100ea08dc1478755010e1d4a00cc00300321d4c05383190f19029e00c87530f1a001c0018055062e038c3bb86cf006901565658b551319006600180190afa01ca00cc00700a6000c00c87050fd21dbc053856b062e079402a82a5054604b4021818c814f014c3f48705000e045406f8521001e0aa413680a7005700940c9401980a6001c00180190056079418b8acb01de0b6c365866c8057014c00c800700561d64365866d062e07bc06d87550eba04bc02182a3080d00ae0038003003203bc18b80db01f2063c15180830c6e010c015816481f303e400d803507de1f1a07cc7d50de2051a077cacb1776194200cc0ef000d002e0a8827c800f014c00381ff007600a418b800b003206b40c787f30491006600380030016028c0148317051e2352005c007020a014c051800711aa07fc1f4801b0f061f541038887001e1c94138811501920aa43cf80ff026e0b2c03281110d7d001e00380a30006002c0c780f907ea20040868019062d04360f2863881f30cc400140dd83ca03e2005c00300320c5c0f2800b11490066147807280170e5c00c833704e602fc0c640078006014c003818f035a028c00587050fd21e3406e81e5062e01a43c687e90e0a1dbc5fc8993001e2cb456882a9056a09b41a0819d0472021416c80e98a562e7c2b140dd831e037418b8055025a043410b818d0112010c14940dd8f1a1fa4382818f01ba01a62b5876e8017001c051800b03ca0c5c0c781ad13aa01a408a81530ea609443aa819d004a09040a486c08017063c05180e9062e18e4086800b07ea1dec37081ef0f2d04360be869e81d3028c274818f1166037608a8454800f028c00381e501ba0c5a053c19d014e040c008817a81bb05645e5406988422de2003c0a3000e2f2a02ac245072e048427e4007800e10845bc8317048a0fd407485ef0eba137427e400782b20c5c02a811501d21d643658753024e1d5401281030b4a082c03480dd00ca02240868006820700940a0810301110156122811500c201542a840e980362fe434688db02e213cc1f487830faa03a44c9417197f22f7c56485ef0bd62b4420f882682b3054c46a4059804a04540a0810300220164044415389d22f7c00d8bf9159226344738ad1104d024636b80910ead014e001805302671dd42be875681f30e5c0c6801904e5002e0c781ad033a092c005824880a7014c3e1803b03fe04cc07c8627026a29340a8c0510f5e02f416641338146014c3e183e90f7204160d6810480a7000c36b87ad0eae00d4029409189d22f340cc81a10121014e02980ef8006038c0778b99062d014e051805302661f0445583f50f6207941cb84c7075e16242818515042e286c028832e82671eb400183f50735014e05180030266079418b83f500a61ec2099c0a3022a0a0a029c4e910fa1e44012819d0482014c08a8275026d00d609984690332068420b868d0c9600d45f14147910e04cc4c980cb15a2105c3468350827b105c01a4135833a0b22099c42309e617ba097c19d039a07541b8806909f62872096c083031e06b412585a9038a0f7c2f882ad01e6091a090c5f100a210f2041c1b103f2092a00cc0830031041601d81ff031e092c22a8467049103e60ff803b04e222d2071c0ef01be04540f2871f066a11540c98ba5061e08f40288025024204d205cc19d048102560ce824102221b0202ec1410206025407f402b838a0752005c22b04520222001c00b0f7a00ac37c87dd028e2134001878700ba2f6c5248235087101763c38769110e264c3b48003019e032c06487bd0056005c37c87dd028e21341fb87fb0f0e017442583ed106a152c0d68245098e267c3d1819d00b6065413380b903a6060403f80830462085c099808503920f6407889370d6902e60ca826703a606040e14069833a08c40bf405d8006051c42687dd0df219b2015c00b0f0e1ef40a3884d00061f7437c802b0cda29aa015c76900061f7437c805d0055018e05f818f087901760348062805700ac41480b900ba036e1d7805b02a61e5202ec6f9028e213405c855903de1e8c0ce87fb01b6038c0d6805c81c709240c7805c81b71f7437c81790ed102e60a3884d00061f7437c866d109500ae3b482070005006611e832e8007000c005c7870ed21f7437c87f10f79000e3b487870006002c06f87bd01720fb441a802b10960544263805b01b603e400187bd028e21341f688350056212c3b480df098e016c06d817102ee022410b87890752))) (q (q (ReplayFast.packedGroup 6 0x28c00880070002014c2f282710b6e00543bc804b04c1014e029800300ae119402f8011000200ac05189fd156e03f2029c05f0002014c000805f000613a418b84dd002209640038757048a1d4c15b813f0a56160c263837e80af017c02b805f0002000c26e84e9062e0184029c01b00a6276a030c05f0002004412c80070d4a14ac3ab8753056e04fa02fc001002a1f0a029c0110836104400085c30056000c27183f703460d42022c053002100ae1f980118022028c000802b002205bc3ab800703ed00ae02f8001002205bc04f80610f861d5c003806500561e443f1865d0d5e0fd41f487b1008a1ee2015c2710bb2090413a802a80cb0454030c001002205bc051875701a2221c02fc001002205bc3ba405581ea1ffa010c9870482017a008c0210002000c02a8adf0002001c00a87570f8602f417d88970dde05cc0d280110f221bbc3ba88870fc603240a58521010100462db80070002071c14f80bb03b60b2c28c829902ae0044547855700fe01b202fc0ff078604dc032811105c50156010800300aa13a402bc925000101560008007002a1f0c02a84b30f2200043d8877509a20afa02ac5b7000e29341d58074809303ec132402b81fe04dc032827a8043008418b80070002000c122802b072e131c02d83370f2a0c4c17582f705fe015402f86c705c60364034809302ca22e429089870976045c3eb8a8f0112001402b8061084e102405281fb009101a6015831700b61e5417f8007048a131c001802100020cdc18982eb00aa017c36382e301b20bdc1cb87530d9607bc3aa8371041622ec50e88b90bc61dac25d87d7151e07ec02b405f88ca230c0ca8b6f03a5015602d879505fe0bdc2638397000e000412287750eae017c363813901262e441718a1b117214844c384bb022e041c3eb8a8f00ae1e443b581fa80570c5c0108055000200ac18e808d065601a403782b70fde0a6c09f408d8002170c0018465007e023403783d10faa1fc2046c7530eca0adc158402b8002170c015806900de0adc04d406f8002001c00187770d9e00d40b081fd004a2a72034c0010ea61d64264402b8002000c0038465008600fc034842713620adc5cb87770ea600d408a802a80d30ea42b8870b0b2a0a1202ac77500421b5c3d68001000601543ab405f8eea1eb4001800108ca00fc02ac24f02c1014e1f980a2808f05741ed403d844a011a003c001007a001a026c3ef0f05001e0008015000d011629586070d9212c201ec8d1000500860008015013d007e07f813700ca0252007c70101d900361278098800f04cc001400180060004099800d0002001c00182e9007a0c5c0f581ff000e000c006800102d6003c00f82ef0151007e3a987590d960c5c0038017076a000c006800102d60fdc232805f05aa0b6402d84c705660ad41178235009a0dd405086910d72007c0ca819f03e6074c24081b305ea127c19e853a803f0fdc0b5892b118613dc0fa83b905ea104c00f812a801b00340108052801b001c02980010006005c2db80df001a0c5c14782370ea6217c08487550eba09bc1e181ed00aa0b4c1548212801b014c00380170b6e037c0ff81eb0bee1444280804500aa0c3c45c800c80ab037c45c87d280a7000c0038001007b01cc007c57d013100060038003000207fc007803d062e07ac02a80170592014c45e82ce80ab0c5c0f581ff014e16dc00b403d800e00f416740458b6e24141e58c0d079100f600780070002000c022816b007a0a7c02982ab05a900f60078007008a000400185e500aa22f40ff80170b6e00f43aa806908ca01bc50e85ff07561a12037c5b703fe0d6428481df01d617e41fb875d07da1d940d683a90cfe082c1ab83a7043a2752034c5e500aa22f42db87550b3e06dc5c64055917a05ac16b824f00362d4454a856b06ea0d0c1a285d114710116034800308ca000413881ff00aa16dc06f85ff09ba011424085a3158501a600081cd00aa01162db827103fe17fc284803d01be01145a086d4808b037c022805d001a1d0202ac00f002e001a022c11300ba04ec032874a801f001c1f680010eae003c05185b70f722d0c3ba4021801e028c2db80db000d003e1f9800680030244003800300020084022878d062e091403480550ede119418b87e90e0a093c4c98887001e06540d0819901960acc1fb888b0c8e2004359866700b6131c0e981b3133203b4250849f07a6053429d4069848a0ed43f487050ede264c4438195034206641fb865f1002126c02d887a80ab0fdc400854b089501163c687e90e0a01a41da87e90e0a037c3b78993110e1c940ca81a103321ea432f80b901561cec032804f150d008600380170121000604880070006015400b831707ee03bc27984e3000200843a9816b05b22924107841d133e2a5456b8649012e0234229812b02520fb4057810b0cd610c2010c16b05b229241078ad700421ddc1be80350d0e01bc11d4021883a24641318195062e09144b080350f8e016c26381d307da06cc3ea852f03c1000607783b501f201142f380210eee10b43308001003602ca000c26306c609a412a80008043093c4c9896114720082022c0ef09ba03e412288cd1232098c0ca80450ee60094086820904ba040a022c0f9119a0ed402280e30f25011648c896104c606640d08b4b085a197c007867b09360acc02281ba81df) (ReplayFast.packedGroup 6 0x142cf80a30032023c1fa806080bb009400280c5029201742ce809e80c3009400280a3039a0fa43fb818f13aa05243504059800a2ffc05140338006001405180ad13a5000e00683230066014402c812501ba0c5c00180050146277c00280a3118e0fa437887d5003a1e7a02cc051064603fc062812500b2000c00280a307d21bc43ea853680b3016c05c80590b3a0974085872880a70734062818f063604641ed4051800a028c09288d4806700140568125004500361f9800c803307341118080801b00143568005024a2d4a003c0b700e100160028015018a001c0e6800d00760304160805100fa05d400c811480231d743e387970e4a1dea006c007039a031407f8091001a054418e80e7037e195400a8052801b001402380c5000e073400881510752026c00a80b70ad200340198123002a2ab404a8096808f005413f403384b609741fb86a080230ea400a822700fa09fc2b380470f5d001e002800700d6018418e80ab005202f400a80c501fe004401580f901ea00cc06d401181fe00541ac88b906aa04840df807f0021018600280bd001a02dc00a80c506da0ea42b4827f036e096c091810f005610cc207804787be03cc08e402b80de02240664007800e05444354007800a001c00680b7002a03fc09a826101d600ac06680890bed00ae00a829d024609fa013c2c101810046126821f0201001e062836d075201f404d8006801b051c0024007818a0db433e8046800b018400380050e0a1fa4052878c800b00440138061000e00140068317153a0ed401586cf0eee07c43ba402b801a07344c9802b032a1f5c0368081838203ea015c0c501fe02440a8800d039a00544c98265032a0324036802b010203ec36e831d05c603c40e4400d86560032030c00500220182013c0050022001c01387050fd21e343e1806100d31c943d4402780c2024c013831707ee258c3cb4027839a0054062818d0656009c106828705420c741d48569032207a412f80d913aa0f1c113811f0daa01a426d4061815206740e68015018a03fc048808300da08cc03f86550b661d2c12e80970696148c03040a9833a07340c6832b01070314106801502a2024436e80830639024e01a812f01fa13742f74005800e00143c687e90e0a024c052c7a90e4a1f0a049c0110151001600880f7000901f600a83ab0236055404d8354800b073400a80c502a203fc0488143026e02940a080bb01260eac0e280510032103c03e814f0742001207bc01102a202a400a83f707da1e5c3fb899f04fd02a60e680a5802a031407f8091028604e42cf80bb02360b8a04cc1cf0f25020e3388568802300443bb8759049e2ee2038c06f011201c2006c09d001901ae00a812f025201ac044835a80cb04b43ba404980920c5a006c0c5004e06340f2800d0516020c18e402b81fe0734062800d00da0832008c00700221e3438287f10f8500460038011013200ac054806501b20292032c0151172055c06280150656009c04e8a29020e06a4032818b0ace1c62054c02b01321dd436785c3002a0ed40f880f7062d026647880ff002a2b040864093818a005406f8289117216c42d48655015202ec09f82808023001c04c800702b223c406280150126267406f815d012e00440ab41598286267406f80c502b2057600a88b882b303fc05d406d81fe031400a80f90102134c036852282af249427883168177005404080bb012d05562f1813281272b0404940018be6000208cc1190001049610d80008007000c092401d8006007207bc0f70001009e013800081830304000409d813a00020a9c3eb000105461c28000805f00bc000414d844200020a1c1430001052e23d8000828f172c00040c3818600020a0c60d000104fe2f4800082770abc00041398cae000209bc605000104d625f8000826720ac000412f8c5a0002096c377000102de05b800082571bdc00041298ca60002090c4010001047e33a8000822f000c133411390c60002088c00306c904363fe800082170e4400041098ab60002083c93b0001040e001818880d701ac00040ff864a000207dc63d000103e637d8000818b031400040f5895a0002077c3bf000103ae08f800081cf15fc00040e38692000206dcaed000102d605a800081ab039c00040bb8a7a0002059c45d000102be0e8800081570e3400040a982d20002053c0d5000102965e0800081432d9c000409f941a000204dc9390001025e4c58000812b28bc000409391ee0002048c9530001023600186408113141400040818926000203fc1a7000101de0d7800080eb1304000406f8a2e0002036c303000101a6245800080cb0c240004061891a000202fc48f0001015e238800080a72194000404b872a0002024c4c3000101162858000808316d4000403585fa000200ac5b90001001e3b780730056001c00081cd0eae03141928953062a1c341358014800f01cc003837e805700045608314802b00042dc81c500a20eac03b40118002010426f400d800207340628041004e063436f828a800f0004329870d0c59000e23c800180021eb4001400180020054006899d0021000e02287570dae1dd400187c3000e01243c840078b6e0044003802b0001000e36b800d006a000a024c001049e001c024892c80571b9c1308154801b0044000802b05be0b843d680150eb200340e5402b8056)) (q (ReplayFast.packedGroup 6 0xb640a28005001e008444a82650b22007400182c2800b001c00480050002005401d80b7001608dc16982a9010e004c3b2400d801200040058237000a0054003803b016e01042fb84dd05a60b642af8565028a00445cf801b0d95002e0038009000a000400a803b016e010400c40078012000400a800b001a08dc42e82d9028a005c007800700422d4444a82650e0a0b0c2c88002802f002c0048001001a217411b82d9000a004c0a282a9046e005400d801f09e220ec3c6826d031e06b4596819d01d20212006c00b001a001c010878c801b004c0064007852e001a002c005002d000e1cf80028043081c003401f94da000a00ec03f0005005601c8006802314cc001400f81a2001a006c0070002002c5fc801b001a1e0c41d87d5049e264c44388e711b62afc1a880d30cca222c0c180ec801b001c0028009002e04540008039031e003400580090036003c3f480690f19003e0028007001600240008a9d04ca034c46c8039035a005c0c7801b17f2026447388db157e045c0c38351006a060c332831301da0f6c54b83a4801b06b44ea80250172052400e82e507b5002e00280070ede1b2c3ac8009000200e400b80730ea600440938115003e1d52004c00b00121d5c000800d000e056c3ab400d800e0fa408a87b90eea041400180b700821f8c3c8826f110e17fc064802a80131d5c36b87ad0f8600843e1875703ee001a000c001026a0c5a000c005001e005c0068005001e005c0008009062e00540f2800501660dec06a4015800a02b2007c00b001d004e1f48006801f000400280070eae004c0ad802313a6045413a80f10805000618b8135000a003c00b8001001b0054039400180020c5c024800c801f1d5c3ba8bbb0001003600180050096050c12280b3020200c415c80e5040604c41024001800a0c5c0068029002e001c4e98045016a0004377807f01410036002800d00e6003c00b8015800a001c0568317002a009c1fa8054804f017400340218a6e001a007c00d00e61f0c007800c802b000c0f2839700c60cda007c0070dae1eb429b400d8006001418b804b0092050c12280b300160034171837b01aa16140f2800f00b60cdc0a680bf0fae02c2007c005000610ac1868205069e00f2006c0030286013c016807903a5002e1f9800781460016001800f0016001c0648005001a00a418b826901be2d441328591007e221c44a8015046e21740cd82d9073e051429f82c3124e0b741af4015800e0324006800b04ca04ec54e400b801a1d4c0028029062e001c06f800f001608dc002800f05b225140b1803b004d002e0028029027601ec005400d800e037c007800d00222eec3c68003001e003400380df00220324134819501c200cc07781131776005406c82650ef60f04171841714262afc2c8803f04a622545a887770ee60d4432780a7026619ec1cf8635035a06e44c7878280231d64365876f0cda1d4a006c00701b2038400a8317001a000c0028317013a010c00780110e0a1fa402a80370f190046024800701b2038400080c9002a09942c785eb04d213740ca805e801b01cc08886c100960032003c0110006001400a88b90786025c0148317018200ec1e285a30a42001c05e80ab0f3602dc007807f03c6061450181dd03ce08dc5cb82d28023004400181090ef6005447d804c8023000c0848043001e00440028021003600bc3f48801006f1fc4153402f801e00440108993032a003c00d824f000a005445c83b50ace02ac1e185210f36025c0f187d713b22a0419f809903e1008600287590d961dbc03982510cda1d5408a80250041004600a805100fe2042007c0650eae00dc00887570f8600bc36b87ad00a6014455f8a13082e0d443328677092e1dd4001824f008e221c08180cf019606d40074051862e01240284053802a01dc03f85670ddd014600a88b902a6047c04b8a78808f124444384e709f204f40cb8992802300bc02382be800b014c02b805102d613940018051000a04241fb86e10276004202bc317026a0012029c0df008e038c43540058006001408480c680a30fdc017403797761dd2002c003000a0fdc0a8802f0f8e1b843bd8613006d001602880df083a038406485e5000a2d2c039405180060fdc1f68015021223ec3fb402f800604243d8400580060c5c0028043009600541f683f7011a1fdc017800d0186075c17140358006236c1a8867b0cee2fe413b80670cb6040c0698c15043100ce278808a8033052c2fb400d80ae069402f4005806a01d40174003801a000c028803b003203fc00280590082031402980af0112028c02c83f510e60fa43eb803280a7014c00280a307d200640a3803b0fae00a418b8059016e1ee412182c1132d016605b804100de17da029c4af00a501460068051000500ae13c802a80a3001401480a3062e00e44e980050052028c18b80390082031408583e902da1ee2019c4d50fed000e019800300a200143c083e907ea1e0c092877a80a3081c00280a2806700143b1805117fd007e05c8025003e052406b86c0803b16a41d8824105cd000e002800d000600cc0518059003a10bc00280a300bb0fd437087c70a6d007602c8019011e03fc0a1801d0e0a1fa43c687c30e4a093c13287a90192017200ec00500d60c5c02c80a300c207dc1fa877b0dc21e5c3e3801c80d706340f2812a80c3) (ReplayFast.packedGroup 0 0x40048015001608dc0068b5105a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479496 : (runProg 6 (evenMask 217) (s2479496,get4 s2479496 0) p2479496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h30 h44 h52 h58 h59 h60 h64 h76 h84 h92 h110
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4112,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1123,(R u37 Z2285 37),(R Z3210 u110 110)⟩,⟨(R u71 Z327 71),Z1475,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3525⟩,⟨(R u92 (R u76 Z586 76) 92),Z1754,Z2781,Z3931⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),Z2906,(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4130,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1167 71),Z2348,Z3259⟩,⟨(R u71 Z367 71),Z1536,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3692⟩,⟨(R Z651 u69 69),Z1817,Z2801,Z3971⟩,⟨Z884,Z2060,(R u121 Z2936 121),Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4148,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1215 84),Z2427,Z3320⟩,⟨(R u65 Z427 65),Z1569,Z2685,Z3868⟩,⟨(R u7 Z707 7),(R u37 Z1880 37),Z2834,Z4007⟩,⟨(R u84 Z950 84),(R (R Z2164 u108 108) u110 110),Z3105,(R Z4075 u96 96)⟩⟩,⟨⟨Z287,Z1296,(R (R Z2487 u108 108) u110 110),Z3415⟩,⟨(R u76 Z481 76),(R u37 (R u1 Z1678 1) 37),Z2755,Z3915⟩,⟨Z754,(R u37 Z1910 37),(R (R Z2883 u64 64) u184 184),(R Z4024 u90 90)⟩,⟨Z1060,(R Z2220 u108 108),(R u121 Z3149 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R u101 Z2317 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1485,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3610⟩,⟨(R Z621 u5 5),Z1758,Z2788,Z3937⟩,⟨(R u1 Z823 1),Z2028,Z2910,(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4134,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1174 71),Z2392,Z3263⟩,⟨Z386,Z1553,Z2641,Z3756⟩,⟨(R (R Z676 u30 30) u142 142),Z1848,Z2805,Z3975⟩,⟨Z897,(R u121 Z2093 121),(R u121 Z2940 121),Z4063⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4153,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u84 Z1227 84),Z2435,Z3324⟩,⟨Z440,(R (R Z1600 u91 91) u96 96),(R u37 Z2703 37),Z3902⟩,⟨(R u7 Z716 7),(R u101 Z1889 101),Z2841,Z4011⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z2168 u110 110),(R u57 Z3112 57),Z4080⟩⟩,⟨⟨Z292,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u57 Z2497 57),Z3443⟩,⟨Z509,(R u101 (R u65 Z1704 65) 101),Z2764,Z3919⟩,⟨Z772,(R u101 Z1934 101),Z2887,(R Z4028 u90 90)⟩,⟨(R Z1070 u69 69),(R u60 (R u44 Z2226 44) 60),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1139 7),Z2332,Z3239⟩,⟨(R u7 Z340 7),Z1494,Z2590,Z3635⟩,⟨Z631,Z1763,Z2793,(R Z3963 u91 91)⟩,⟨(R u65 Z851 65),Z2049,(R u57 Z2927 57),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1184,Z2408,Z3304⟩,⟨(R u1 Z395 1),Z1557,Z2645,Z3820⟩,⟨Z695,(R Z1866 u108 108),Z2811,(R Z3999 u90 90)⟩,⟨Z909,(R u121 Z2106 121),(R u121 Z2944 121),(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4158,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u57 Z1242 57),(R u44 Z2453 44),Z3352⟩,⟨Z459,Z1614,(R u37 Z2716 37),(R Z3906 u91 91)⟩,⟨(R u71 Z739 71),(R u101 Z1895 101),Z2855,Z4016⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2183,Z3129,Z4085⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2523 121),Z3472⟩,⟨(R u76 Z523 76),Z1728,Z2768,Z3923⟩,⟨(R u76 Z785 76),Z1958,Z2892,(R Z4033 u90 90)⟩,⟨Z1083,(R u44 Z2234 44),Z3186,Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4124,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1148 7),Z2341,Z3255⟩,⟨(R u71 Z362 71),Z1498,Z2594,Z3665⟩,⟨Z641,Z1791,Z2797,Z3967⟩,⟨Z873,Z2055,(R u121 Z2932 121),Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4143,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,Z2414,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u65 Z418 65),Z1562,(R u84 Z2677 84),Z3825⟩,⟨(R Z702 u110 110),(R Z1870 u108 108),Z2829,Z4003⟩,⟨(R Z938 u20 20),(R u44 Z2128 44),(R u121 Z2980 121),(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4164,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u57 Z1251 57),(R (R Z2483 u108 108) u110 110),Z3386⟩,⟨(R u76 Z470 76),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u101 Z2742 101),(R Z3910 u96 96)⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),Z2859,(R Z4020 u90 90)⟩,⟨Z1051,Z2214,(R u121 Z3138 121),Z4089⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1469 u30 30) u157 157),Z2541,Z3495⟩,⟨(R u92 (R u76 Z578 76) 92),Z1750,Z2773,Z3927⟩,⟨(R u76 Z797 76),(R u37 (R u7 Z1974 7) 37),Z2897,(R Z4037 u91 91)⟩,⟨Z1106,Z2276,Z3206,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4113,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1124,(R u37 Z2291 37),Z3211⟩,⟨(R u71 Z330 71),Z1479,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3545⟩,⟨(R u92 (R u76 Z589 76) 92),Z1755,Z2783,Z3932⟩,⟨(R u1 Z814 1),Z2011,Z2907,(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1169 71),Z2349,Z3260⟩,⟨(R u71 Z368 71),Z1546,Z2626,Z3746⟩,⟨Z652,Z1818,Z2802,Z3972⟩,⟨(R Z887 u20 20),Z2061,(R u121 Z2937 121),Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4149,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1220 84),Z2430,Z3321⟩,⟨(R u65 Z428 65),Z1579,(R u84 Z2686 84),Z3897⟩,⟨(R u7 Z710 7),(R u37 Z1882 37),Z2836,Z4008⟩,⟨(R Z969 u91 91),(R (R Z2165 u108 108) u110 110),(R u57 Z3106 57),(R Z4077 u96 96)⟩⟩,⟨⟨Z289,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2488,Z3424⟩,⟨Z484,(R u101 (R u65 Z1692 65) 101),Z2758,Z3916⟩,⟨Z758,(R u37 Z1911 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4025 u90 90)⟩,⟨Z1062,(R Z2221 u108 108),(R u121 Z3150 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4117,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1132 7),(R u101 Z2320 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z334,Z1487,Z2586,Z3613⟩,⟨(R Z625 u5 5),Z1759,Z2790,Z3938⟩,⟨(R u65 Z840 65),Z2031,Z2911,(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4135,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1175 71),Z2394,Z3292⟩,⟨Z387,Z1554,Z2642,Z3757⟩,⟨(R (R Z678 u30 30) u142 142),Z1850,Z2806,Z3976⟩,⟨(R u84 Z902 84),(R u121 Z2096 121),(R u121 Z2941 121),Z4064⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4154,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1232 u96 96),(R u44 Z2442 44),Z3325⟩,⟨Z446,(R (R Z1601 u91 91) u96 96),(R u37 Z2710 37),(R Z3903 u90 90)⟩,⟨(R u7 Z722 7),(R u101 Z1890 101),Z2843,Z4012⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z2169 u108 108) u110 110),(R u57 Z3116 57),Z4081⟩⟩,⟨⟨Z293,Z1358,(R u57 Z2503 57),Z3449⟩,⟨Z512,Z1712,Z2765,Z3920⟩,⟨Z774,(R u101 Z1937 101),Z2888,(R Z4029 u90 90)⟩,⟨(R Z1072 u69 69),(R u44 Z2228 44),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1141 7),Z2333,Z3244⟩,⟨(R u7 Z342 7),Z1495,Z2591,Z3644⟩,⟨Z635,Z1765,Z2794,Z3964⟩,⟨Z859,Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4051⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1191,Z2409,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u1 Z396 1),Z1558,Z2646,Z3821⟩,⟨Z699,Z1867,Z2813,(R Z4000 u91 91)⟩,⟨Z917,(R u121 Z2109 121),(R u121 Z2945 121),(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4160,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u57 Z1244 57),(R (R Z2459 u64 64) u176 176),Z3382⟩,⟨Z460,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u101 Z2729 101),Z3907⟩,⟨(R u71 Z740 71),(R u101 Z1896 101),Z2856,(R (R Z4017 u90 90) u91 91)⟩,⟨(R u84 Z1019 84),Z2185,(R u121 Z3132 121),Z4086⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2525 121),Z3475⟩,⟨(R u76 Z526 76),Z1729,Z2770,Z3924⟩,⟨Z788,(R u37 (R u7 Z1962 7) 37),Z2893,(R Z4034 u91 91)⟩,⟨Z1089,(R u60 (R u44 Z2235 44) 60),Z3197,Z4104⟩⟩⟩,⟨⟨⟨⟨Z35,Z4125,Z35,Z35⟩,(R u7 Z1149 7),Z2343,Z3256⟩,⟨(R u71 Z364 71),Z1499,Z2607,Z3666⟩,⟨Z644,Z1799,Z2798,Z3968⟩,⟨Z881,Z2056,(R u121 Z2933 121),Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4145,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1205 u20 20),Z2415,Z3317⟩,⟨(R u65 Z421 65),Z1563,Z2679,Z3854⟩,⟨(R Z703 u110 110),(R u37 Z1873 37),Z2830,Z4004⟩,⟨(R Z940 u20 20),(R u44 Z2130 44),(R u121 Z3036 121),(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4167,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R u121 Z1279 121),(R (R Z2484 u108 108) u110 110),Z3388⟩,⟨Z473,(R u37 (R u1 Z1666 1) 37),Z2748,Z3911⟩,⟨(R u71 Z748 71),(R u101 (R Z1904 u69 69) 101),Z2863,(R Z4021 u90 90)⟩,⟨Z1054,(R Z2217 u108 108),(R u121 Z3142 121),Z4090⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1470 u30 30) u157 157),Z2547,Z3501⟩,⟨(R u92 (R u76 Z580 76) 92),Z1751,Z2776,Z3928⟩,⟨Z799,(R u101 (R u71 Z1988 71) 101),Z2899,(R Z4038 u91 91)⟩,⟨Z1110,(R u37 Z2278 37),(R Z3207 u110 110),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4114,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1125,(R u101 Z2313 101),Z3225⟩,⟨(R u71 Z331 71),Z1481,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3548⟩,⟨(R (R u76 Z594 76) u108 108),Z1756,Z2784,Z3935⟩,⟨(R u1 Z817 1),Z2023,Z2908,(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1171 71),Z2351,Z3261⟩,⟨(R u71 Z369 71),(R (R Z1547 u90 90) u96 96),Z2627,Z3747⟩,⟨Z653,(R (R Z1841 u52 52) u164 164),Z2803,Z3973⟩,⟨(R u84 Z891 84),Z2064,(R u121 Z2938 121),Z4060⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4151,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1221 84),Z2432,Z3322⟩,⟨(R u65 Z430 65),Z1594,(R u84 Z2689 84),Z3898⟩,⟨(R u7 Z713 7),(R u37 Z1883 37),Z2837,Z4009⟩,⟨(R u84 Z999 84),(R (R Z2166 u108 108) u110 110),(R u57 Z3110 57),(R Z4078 u96 96)⟩⟩,⟨⟨Z290,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u57 Z2490 57),Z3425⟩,⟨(R Z491 u90 90),(R u101 (R u65 Z1698 65) 101),Z2760,Z3917⟩,⟨Z761,(R u37 Z1913 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4026 u90 90)⟩,⟨Z1064,(R u44 Z2224 44),Z3158,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1135 7),(R u101 Z2322 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z337 7),Z1490,Z2588,Z3632⟩,⟨Z628,Z1760,Z2791,Z3961⟩,⟨(R u65 Z843 65),Z2033,(R u57 Z2923 57),(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1177,Z2401,Z3293⟩,⟨(R u1 Z389 1),Z1555,Z2643,Z3813⟩,⟨Z679,Z1851,Z2807,Z3978⟩,⟨(R u84 Z903 84),(R u121 Z2100 121),(R u121 Z2942 121),(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4156,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1235,(R u44 Z2448 44),Z3327⟩,⟨Z450,(R (R Z1602 u91 91) u96 96),(R u37 Z2712 37),(R Z3904 u90 90)⟩,⟨(R u7 Z723 7),(R u101 Z1891 101),Z2847,Z4013⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2170,(R u57 Z3117 57),Z4082⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3469⟩,⟨(R Z515 u12 12),Z1724,Z2766,Z3921⟩,⟨Z778,(R u101 Z1938 101),Z2890,(R Z4030 u90 90)⟩,⟨Z1076,(R u60 (R u44 Z2229 44) 60),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1145 7),Z2335,Z3245⟩,⟨(R u7 Z343 7),Z1496,Z2592,Z3645⟩,⟨Z637,Z1773,Z2795,(R Z3965 u96 96)⟩,⟨Z864,Z2052,(R u121 Z2930 121),Z4052⟩⟩,⟨⟨⟨Z87,Z4141,Z87,Z87⟩,Z1196,Z2411,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u1 Z398 1),Z1559,Z2674,Z3823⟩,⟨(R Z700 u110 110),(R Z1868 u108 108),Z2815,Z4001⟩,⟨Z932,Z2117,(R u121 Z2977 121),(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4161,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u57 Z1245 57),Z2469,Z3384⟩,⟨(R Z462 u12 12),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u101 Z2732 101),Z3908⟩,⟨(R u71 Z742 71),(R u101 Z1898 101),Z2857,(R Z4018 u90 90)⟩,⟨Z1023,Z2188,(R u121 Z3136 121),Z4087⟩⟩,⟨⟨(R u7 Z314 7),Z1447,(R u121 Z2529 121),Z3488⟩,⟨(R Z545 u91 91),Z1734,Z2771,Z3925⟩,⟨(R u76 Z791 76),(R u37 (R u7 Z1971 7) 37),Z2894,(R (R Z4035 u91 91) u96 96)⟩,⟨Z1092,(R u60 (R u44 Z2237 44) 60),Z3199,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4128,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1163 71),Z2345,Z3257⟩,⟨(R u71 Z365 71),Z1534,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3668⟩,⟨(R Z646 u69 69),Z1813,Z2799,Z3969⟩,⟨Z882,Z2057,(R u121 Z2934 121),Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4146,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1209 84),Z2418,Z3318⟩,⟨(R u65 Z422 65),Z1566,(R u84 Z2680 84),Z3866⟩,⟨(R Z704 u110 110),(R u37 Z1876 37),Z2832,Z4005⟩,⟨(R u84 Z944 84),Z2135,(R u121 Z3037 121),(R Z4073 u96 96)⟩⟩,⟨⟨Z284,(R u121 Z1280 121),(R Z2485 u110 110),Z3390⟩,⟨(R u76 Z477 76),(R u37 (R u1 Z1672 1) 37),Z2753,Z3913⟩,⟨(R u71 Z749 71),(R u37 Z1907 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4022 u90 90)⟩,⟨Z1056,(R Z2218 u108 108),(R u121 Z3143 121),Z4091⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1472 u30 30) u157 157),Z2548,Z3505⟩,⟨(R u76 Z583 76),Z1752,Z2778,Z3929⟩,⟨(R u76 Z802 76),(R u101 (R u71 Z1997 71) 101),Z2900,(R Z4039 u91 91)⟩,⟨Z1112,(R u37 Z2281 37),(R Z3208 u110 110),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1127,(R u101 Z2316 101),Z3231⟩,⟨(R u71 Z332 71),Z1482,(R (R Z2566 u58 58) u178 178),Z3551⟩,⟨Z599,Z1757,Z2786,Z3936⟩,⟨(R u1 Z821 1),Z2025,Z2909,(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1172 71),Z2382,Z3262⟩,⟨(R u71 Z370 71),(R (R Z1552 u90 90) u96 96),Z2639,Z3752⟩,⟨Z665,Z1845,Z2804,Z3974⟩,⟨(R u84 Z894 84),(R u57 Z2067 57),(R u121 Z2939 121),Z4061⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4152,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1224,Z2434,Z3323⟩,⟨Z436,Z1595,(R u84 Z2692 84),Z3901⟩,⟨(R u7 Z714 7),(R u37 (R Z1888 u5 5) 37),Z2839,Z4010⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z2167 u108 108),(R u57 Z3111 57),Z4079⟩⟩,⟨⟨Z291,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2493 57),Z3427⟩,⟨Z493,(R u101 (R u65 Z1703 65) 101),Z2762,Z3918⟩,⟨Z768,(R u101 Z1932 101),Z2886,(R Z4027 u90 90)⟩,⟨Z1067,(R u44 Z2225 44),Z3166,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1137 7),(R Z2325 u110 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z339 7),Z1493,Z2589,Z3633⟩,⟨Z629,Z1761,Z2792,(R Z3962 u90 90)⟩,⟨(R u65 Z849 65),Z2048,(R u57 Z2925 57),(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,Z2404,Z3298⟩,⟨(R u1 Z392 1),Z1556,Z2644,Z3816⟩,⟨Z680,(R Z1865 u108 108),Z2808,Z3979⟩,⟨(R u84 Z906 84),(R u121 Z2102 121),(R u121 Z2943 121),(R Z4066 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4157,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,(R u57 Z1239 57),Z2450,Z3328⟩,⟨Z457,(R (R Z1604 u91 91) u96 96),(R u37 Z2714 37),(R Z3905 u91 91)⟩,⟨(R u71 Z733 71),(R u101 Z1892 101),Z2850,Z4015⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u44 Z2177 44),(R u57 Z3118 57),Z4083⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2519 121),Z3470⟩,⟨(R u76 Z520 76),Z1726,Z2767,Z3922⟩,⟨(R Z780 u12 12),(R Z1957 u110 110),Z2891,(R Z4032 u90 90)⟩,⟨Z1080,(R u60 (R u44 Z2231 44) 60),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4123,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),Z2339,Z3247⟩,⟨(R u7 Z344 7),Z1497,Z2593,Z3663⟩,⟨Z638,Z1787,Z2796,Z3966⟩,⟨Z869,Z2054,(R u121 Z2931 121),Z4053⟩⟩,⟨⟨⟨Z88,Z4142,Z88,Z88⟩,Z1197,Z2412,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u65 Z415 65),Z1560,Z2676,Z3824⟩,⟨(R Z701 u110 110),(R Z1869 u108 108),Z2824,(R Z4002 u96 96)⟩,⟨Z935,Z2124,(R u121 Z2978 121),(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4163,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 Z1248 57),(R (R Z2482 u108 108) u110 110),Z3385⟩,⟨(R u76 Z467 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u101 Z2736 101),(R Z3909 u96 96)⟩,⟨(R u71 Z745 71),(R u101 Z1899 101),Z2858,(R (R Z4019 u90 90) u96 96)⟩,⟨(R Z1046 u5 5),Z2207,(R u121 Z3137 121),Z4088⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1468 u30 30) u157 157),(R u121 Z2532 121),Z3491⟩,⟨(R u76 Z573 76),Z1749,Z2772,Z3926⟩,⟨(R u76 Z795 76),(R u37 (R u7 Z1973 7) 37),Z2896,(R Z4036 u91 91)⟩,⟨Z1105,(R u60 (R u44 Z2240 44) 60),(R Z3205 u110 110),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4129,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1165 71),Z2346,Z3258⟩,⟨(R u71 Z366 71),Z1535,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3670⟩,⟨(R Z647 u69 69),Z1814,Z2800,Z3970⟩,⟨Z883,Z2059,(R u121 Z2935 121),Z4057⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4147,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1212,Z2420,Z3319⟩,⟨(R u65 Z424 65),Z1568,(R u84 Z2683 84),Z3867⟩,⟨Z705,(R u37 Z1879 37),Z2833,Z4006⟩,⟨(R u84 Z947 84),Z2152,(R u121 Z3039 121),(R Z4074 u96 96)⟩⟩,⟨⟨Z285,(R (R Z1282 u90 90) u91 91),(R Z2486 u108 108),Z3412⟩,⟨(R u76 Z479 76),(R u37 (R u1 Z1677 1) 37),Z2754,Z3914⟩,⟨(R u71 Z751 71),(R u37 Z1908 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4023 u90 90)⟩,⟨Z1058,(R Z2219 u108 108),(R u121 Z3144 121),Z4092⟩⟩,⟨⟨(R u71 Z321 71),Z1474,Z2551,Z3524⟩,⟨(R u92 (R u76 Z584 76) 92),Z1753,Z2780,Z3930⟩,⟨(R Z808 u96 96),(R u101 (R u71 Z1999 71) 101),Z2902,(R Z4040 u91 91)⟩,⟨Z1121,(R u37 Z2284 37),(R Z3209 u110 110),Z4110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479496 ok2479496)
