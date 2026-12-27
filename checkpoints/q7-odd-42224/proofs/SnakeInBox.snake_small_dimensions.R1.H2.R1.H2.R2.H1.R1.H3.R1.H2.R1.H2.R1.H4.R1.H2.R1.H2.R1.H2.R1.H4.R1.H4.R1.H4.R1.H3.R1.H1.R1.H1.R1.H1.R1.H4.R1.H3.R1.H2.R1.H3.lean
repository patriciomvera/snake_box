import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139648178307096) (lf 155653) (lf 155653)) (lf 10847144907794593103878) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 112711552835717) (lf 13087801408) (lf 112711552835717) (lf 112711552835717)) (lf 62126769446929) (lf 46734747664404) (lf 16712130775)) (node (node (lf 17044108140563) (lf 136353669906516) (lf 17044108140563) (lf 17044108140563)) (lf 104466155389082) (lf 53332690001951) (lf 3211529)) (node (lf 10671579287) (lf 1728707) (lf 8781695141208057757862) (lf 3293535))) (node (node (node (lf 1089541) (lf 136349911810076) (lf 1089541) (lf 1089541)) (lf 15637815433) (lf 1695823) (lf 110621361574202983892762670)) (node (node (lf 1140957193) (lf 1695939) (lf 1140957193) (lf 1140957193)) (lf 16174686353) (lf 9076770979996205891734) (lf 8523833403)) (node (node (lf 6715326495144419672198) (lf 139653278580836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738356211759) (lf 1843297) (lf 3195163)) (node (lf 53330676293661) (lf 125908377215173) (lf 136904835916005) (lf 10470088732))) (node (node (node (lf 13221798021) (lf 136350985551916) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 101553310987325458780586000) (lf 62129722499121)) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 119311307448473) (lf 141304358887615)) (node (lf 10404224882845128286226) (lf 106115691405471) (lf 15504023779) (lf 3309873)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 16712016073) (lf 14227767303))) (node (node (node (lf 9740205143286557491204) (lf 139650191573046) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 4228243495) (lf 5704933395) (lf 1007715)) (node (node (lf 1677893637) (lf 15034081376) (lf 1677893637) (lf 1677893637)) (lf 1499289) (lf 1843419) (lf 17248952545)) (node (lf 10805813403) (lf 4362592305) (lf 1062977070778040484) (lf 3260743)) (node (lf 6778298403) (lf 8560262138234951729288) (lf 62129722712109) (lf 94568200896536)))) (node (node (node (node (lf 548899) (lf 105563585773596) (lf 548899) (lf 548899)) (lf 15503581351) (lf 5436448781) (lf 8855504637150434525356)) (node (node (lf 9961593105864873607174) (lf 116561118134336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 972894631594852500) (lf 17114783927)) (node (node (lf 30238650327059) (lf 126458199326806) (lf 30238650327059) (lf 30238650327059)) (lf 4362559517) (lf 105785658228184424664121374) (lf 3326221)) (node (lf 14966579351) (lf 55530505183301) (lf 1908841) (lf 3285391))) (node (node (node (lf 4630585349) (lf 105564659515436) (lf 4630585349) (lf 4630585349)) (lf 10994520702001000833058) (lf 909391) (lf 132507192058031)) (node (node (lf 3288604689) (lf 14362894422) (lf 3288604689) (lf 3288604689)) (lf 483379) (lf 119311441764553) (lf 2105581)) (node (node (lf 1253401) (lf 136355548954736) (lf 1253401) (lf 1253401)) (lf 69823350956063) (lf 53332622835744) (lf 3211553)) (node (lf 53330676293649) (lf 125908377182341) (lf 132506789404873) (lf 12214919222))) (node (node (node (lf 188423) (lf 12214362166) (lf 188423) (lf 188423)) (lf 97318390292645) (lf 132506252353741) (lf 508967238012370992)) (node (node (lf 10134659219) (lf 117661166649416) (lf 10134659219) (lf 10134659219)) (lf 303125) (lf 9150593986187843141784) (lf 1153061708313116862)) (node (lf 102815008792731) (lf 140200686117023) (lf 15504007331) (lf 3244349)) (node (lf 1335331) (lf 40136939708425) (lf 8255283307) (lf 15033491552))) (node (node (node (lf 13490004101) (lf 109963645616186) (lf 13490004101) (lf 13490004101)) (lf 11745452199) (lf 14430150867) (lf 811059)) (node (node (lf 5704425477) (lf 15436734566) (lf 5704425477) (lf 5704425477)) (lf 2039961) (lf 1843413) (lf 9482770504547611443392)) (node (lf 2214846487) (lf 12953575601) (lf 1062977070777794724) (lf 3195211)) (node (lf 10773348923200854310916) (lf 876621) (lf 62129722466349) (lf 10201096216)))) (node (node (node (node (lf 1335429) (lf 10469629980) (lf 1335429) (lf 1335429)) (lf 1368229) (lf 15906513101) (lf 62129856929839)) (node (node (lf 1695889) (lf 126456722931776) (lf 1695889) (lf 1695889)) (lf 12953460909) (lf 51682885648406) (lf 9372063017957162926262)) (node (node (lf 84023517438318590189256710) (lf 125359358771296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 532525) (lf 140202833862871) (lf 3260687)) (node (lf 53328528793629) (lf 55531042086981) (lf 66528037642343) (lf 3187075))) (node (node (node (lf 9463472261) (lf 11543371820) (lf 9463472261) (lf 9463472261)) (lf 102815948431523) (lf 1958095) (lf 140203773485231)) (node (node (lf 9731940489) (lf 15302418532) (lf 9731940489) (lf 9731940489)) (lf 3691405347) (lf 136904298930391) (lf 69827243663423)) (node (lf 13745371906056) (lf 69823216705583) (lf 15101272225) (lf 3211559)) (node (lf 106113677910173) (lf 8412670172895966150788) (lf 15638257865) (lf 12886007872))) (node (node (node (lf 1237127) (lf 13893025846) (lf 1237127) (lf 1237127)) (lf 1062946280693907596) (lf 132505178546321) (lf 141303419363537)) (node (node (lf 7748434236364146507923) (lf 131954818023496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307581975) (lf 6376087579) (lf 17249067233)) (node (lf 120409073901723) (lf 140200551866543) (lf 55531981545509) (lf 3277119)) (node (lf 3615787041520735256611) (lf 468418346611163144) (lf 16040960235) (lf 15436144742))) (node (node (node (lf 9887797121270329483268) (lf 117660227125306) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 14430134419) (lf 2023635)) (node (node (lf 117108525703317) (lf 16644694136) (lf 117108525703317) (lf 117108525703317)) (lf 8254906427) (lf 1745101) (lf 3227907)) (node (lf 6375596059) (lf 1153027620231053472) (lf 495453140528414790) (lf 3342667)) (node (lf 11611185285) (lf 1679555) (lf 132507057873069) (lf 13892780056)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 1908903) (lf 13758931085) (lf 69826438324327)) (node (node (lf 1695903) (lf 13422362691) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 122609976533143) (lf 17249018073)) (node (node (lf 118208171548823) (lf 139653010145376) (lf 118208171548823) (lf 118208171548823)) (lf 1423172670513840156) (lf 140202699579551) (lf 3227927)) (node (lf 18143888220177) (lf 97926681079912863791333380) (lf 62129454227529) (lf 3309947))) (node (node (node (lf 10000375941) (lf 123156845821996) (lf 10000375941) (lf 10000375941)) (lf 129205167022243) (lf 53331750395921) (lf 9372026984762097385646)) (node (node (lf 14027071633) (lf 16107724912) (lf 14027071633) (lf 14027071633)) (lf 12550856883) (lf 123709622493385) (lf 69827176546366)) (node (lf 10805780629) (lf 96114251527134608856825886) (lf 7181475939) (lf 3195179)) (node (lf 106113677893785) (lf 98531217785703672605851654) (lf 15638241481) (lf 13422878792))) (node (node (node (lf 13745036271621) (lf 125356540198966) (lf 13745036271621) (lf 13745036271621)) (lf 3288719399) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (node (lf 46731190509587) (lf 14228774996) (lf 46731190509587) (lf 46731190509587)) (lf 34088551759894) (lf 1794203) (lf 141304358904001)) (node (lf 18143888236565) (lf 7084410014100092207262) (lf 486445941139456036) (lf 3227973)) (node (lf 15235113123) (lf 119311039013001) (lf 15772442795) (lf 16644104312))) (node (node (node (lf 95118293082253) (lf 131953878499386) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688749) (lf 46734814781461) (lf 1728691)) (node (node (lf 954848893111279762) (lf 123159530176596) (lf 954848893111279762) (lf 954848893111279762)) (lf 105015911211163) (lf 1826911) (lf 3293443)) (node (lf 3468267126628559306774) (lf 680003) (lf 135805726941383) (lf 3162463)) (node (lf 1368103) (lf 1925327) (lf 16175177957) (lf 125354526933016))))) (node (node (node (node (node (lf 286725) (lf 94568469331996) (lf 286725) (lf 286725)) (lf 11745419427) (lf 1679437) (lf 15906676941)) (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (lf 11215908654132681342992) (lf 5704810516) (lf 16712130743)) (node (node (lf 30238247673875) (lf 139652204838996) (lf 30238247673875) (lf 30238247673875)) (lf 102816283967642) (lf 69825498701855) (lf 3227913)) (node (lf 12819095707) (lf 1859779) (lf 9076843046387410583718) (lf 3318163))) (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (lf 1908873) (lf 663631) (lf 132507192090855)) (node (node (lf 2214731785) (lf 14227767363) (lf 2214731785) (lf 2214731785)) (lf 132504104607889) (lf 9076798002144061472918) (lf 8255266875)) (node (node (lf 7895918115861830975622) (lf 131956831289446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356211743) (lf 53332689952801) (lf 3244315)) (node (lf 35736342700049) (lf 117111478853765) (lf 128108608659657) (lf 11543085063))) (node (node (node (lf 7231862348606289805445) (lf 139649520484396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 101553901283135817486237712) (lf 508967238281003088)) (node (node (lf 1812111379) (lf 13422420040) (lf 1812111379) (lf 1812111379)) (lf 837769598262853778) (lf 123709622395033) (lf 1153061708850118878)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 15772459235) (lf 3326257)) (node (lf 123708011454617) (lf 8486466157489704943750) (lf 9150666052579048063176) (lf 14228185172))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 6107619411) (lf 1007699)) (node (node (lf 46730922074117) (lf 15301640271) (lf 46730922074117) (lf 46730922074117)) (lf 2039991) (lf 1794261) (lf 17248952513)) (node (lf 10537361549) (lf 4362592289) (lf 8707908163813707907236) (lf 3293511)) (node (lf 3020201989) (lf 8560262142083443769480) (lf 59930565189677) (lf 100065759117336)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503646887) (lf 486432745389064204) (lf 1957999)) (node (node (lf 1187975) (lf 117660629778496) (lf 1187975) (lf 1187975)) (lf 132503030849709) (lf 1761367) (lf 16577781975)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 483373) (lf 105785658223678075989245982) (lf 3162383)) (node (lf 14966841503) (lf 55531042054213) (lf 62129454243941) (lf 3309935))) (node (node (node (lf 2483200005) (lf 11543273516) (lf 2483200005) (lf 2483200005)) (lf 10994736874783114616866) (lf 1712335) (lf 140203907735727)) (node (node (lf 5436088337) (lf 15033172035) (lf 5436088337) (lf 5436088337)) (lf 417827) (lf 136903762043093) (lf 2097388)) (node (node (lf 18143619768341) (lf 139654083887216) (lf 18143619768341) (lf 18143619768341)) (lf 34638576148527) (lf 53332622835744) (lf 3277089)) (node (lf 87045020344130017658339344) (lf 8412670172896167502018) (lf 16175145191) (lf 12482723847))) (node (node (node (lf 319495) (lf 13087719478) (lf 319495) (lf 319495)) (lf 97318390292621) (lf 132505178579089) (lf 508966138500743216)) (node (node (lf 10403094675) (lf 123158724870216) (lf 10403094675) (lf 10403094675)) (lf 3355738132) (lf 9150593986187708924056) (lf 1148553160883421374)) (node (lf 102814874558611) (lf 105015911309487) (lf 15772442787) (lf 3277117)) (node (lf 2617548835) (lf 44535120437257) (lf 7449960547) (lf 15301640199))) (node (node (node (lf 13490069641) (lf 12482895930) (lf 13490069641) (lf 13490069641)) (lf 12819226795) (lf 14698586323) (lf 679987)) (node (node (lf 86321931657363) (lf 16107044943) (lf 86321931657363) (lf 86321931657363)) (lf 136352328237208) (lf 15101239453) (lf 3162371)) (node (lf 4228128799) (lf 12953575585) (lf 1892455) (lf 3244363)) (node (lf 11611185315) (lf 876635) (lf 59930162339885) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 13892812828) (lf 1597573) (lf 1597573)) (lf 11208532105) (lf 14027432077) (lf 69826572574823)) (node (node (lf 1302663) (lf 131954281152576) (lf 1302663) (lf 1302663)) (lf 11879686289) (lf 47834259308566) (lf 2039929)) (node (node (lf 84023517546408279781031942) (lf 126458870415456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 532509) (lf 140202833862815) (lf 3293455)) (node (lf 35736342749209) (lf 46734412128261) (lf 62129454243913) (lf 3219847))) (node (node (node (lf 10000343173) (lf 13892943916) (lf 10000343173) (lf 10000343173)) (lf 129205167038635) (lf 1712209) (lf 140203773452463)) (node (node (lf 10805715085) (lf 15435874371) (lf 10805715085) (lf 10805715085)) (lf 3691405331) (lf 123709622509721) (lf 69827243532351)) (node (lf 17593863946248) (lf 69823216705567) (lf 9445746397715736690848) (lf 3227943)) (node (lf 123705863954585) (lf 1630279) (lf 132506789388489) (lf 1597447))) (node (node (node (lf 1368199) (lf 116560447045686) (lf 1368199) (lf 1368199)) (lf 1062944631225090188) (lf 132506252353681) (lf 141303419314353)) (node (node (lf 1220629) (lf 136352864600136) (lf 1220629) (lf 1220629)) (lf 34088551858214) (lf 549490837693284378) (lf 17249067201)) (node (lf 120409073868947) (lf 140200551866527) (lf 57731139018789) (lf 3350935)) (node (lf 11476967587) (lf 468418346611146760) (lf 15906726115) (lf 16107044871))) (node (node (node (lf 9887797121271134789636) (lf 123157785346106) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040583343) (lf 14698569875) (lf 2023603)) (node (node (lf 117108257235077) (lf 17046683727) (lf 117108257235077) (lf 117108257235077)) (lf 8254873627) (lf 1745053) (lf 3252619)) (node (lf 4228112407) (lf 1597507) (lf 495453140528414758) (lf 3178833)) (node (lf 15369347237) (lf 1794253) (lf 15906726117) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 1450149) (lf 1941709) (lf 69826438324271)) (node (node (lf 1695919) (lf 13423370312) (lf 1695919) (lf 1695919)) (lf 132503030833297) (lf 9076798002144061571270) (lf 1153058410315186392)) (node (node (lf 118209782161559) (lf 126459138850916) (lf 118209782161559) (lf 118209782161559)) (lf 1564735) (lf 9371954918371161194702) (lf 3277079)) (node (lf 35736342732825) (lf 117111747322053) (lf 66527500738633) (lf 10200743943))) (node (node (node (lf 11074117765) (lf 125355869110316) (lf 11074117765) (lf 11074117765)) (lf 1053937981860438178) (lf 62128917192777) (lf 1974385)) (node (node (lf 14027202705) (lf 16643981379) (lf 14027202705) (lf 14027202705)) (lf 12282388643) (lf 136904298930389) (lf 69827176415294)) (node (lf 14563877013) (lf 96114251522628260181950494) (lf 6778806307) (lf 3244331)) (node (lf 123705863938201) (lf 98531217821735768159698950) (lf 136905372803273) (lf 1695751))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 1728595) (lf 9445818464107209818288)) (node (node (lf 5704425491) (lf 14362001487) (lf 5704425491) (lf 5704425491)) (lf 9076653868811560468630) (lf 14967070931) (lf 17249018097)) (node (lf 2214830101) (lf 9371810785588483047582) (lf 468429893160960036) (lf 3162439)) (node (lf 8338730055520019054755) (lf 8560262142083443769540) (lf 1071986469458690218) (lf 17046683655))) (node (node (node (lf 112710479126669) (lf 136351925076026) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 5704925252) (lf 135255098540210)) (node (node (lf 954848892909928580) (lf 125358553464916) (lf 954848892909928580) (lf 954848892909928580)) (lf 102816351084699) (lf 53332690034775) (lf 3326211)) (node (lf 10805829783) (lf 811075) (lf 131407143297191) (lf 3211615)) (node (lf 30239724199971) (lf 1794243) (lf 132507057823917) (lf 126454038577176))))) (node (node (node (node (node (lf 286727) (lf 100066027552796) (lf 286727) (lf 286727)) (lf 15503515811) (lf 5436448837) (lf 15906676909)) (node (node (lf 918820095555379332) (lf 12885549120) (lf 918820095555379332) (lf 918820095555379332)) (lf 11216124826914795126800) (lf 14564368595) (lf 17114783975)) (node (node (lf 30238650343447) (lf 123159664394326) (lf 30238650343447) (lf 30238650343447)) (lf 532539) (lf 69825364451415) (lf 3326217)) (node (lf 14966579355) (lf 1613893) (lf 9076870068535266164902) (lf 3342687))) (node (node (node (lf 1409359877) (lf 100067101294636) (lf 1409359877) (lf 1409359877)) (lf 1044931881714614408) (lf 647239) (lf 140203907735787)) (node (node (lf 3288473609) (lf 14228676692) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 9076798001593970114710) (lf 8255135803)) (node (node (lf 7896026205551489900678) (lf 136354877866086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 69823350956087) (lf 6510329936) (lf 3277083)) (node (lf 53328528744465) (lf 125907571875973) (lf 15638257893) (lf 11543830572))) (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 3020201997) (lf 132505178579145) (lf 508967238281003056)) (node (node (lf 1812127763) (lf 13893173320) (lf 1812127763) (lf 1812127763)) (lf 417829) (lf 9150593986187843240136) (lf 1153061708850118846)) (node (lf 10404369013426501156891) (lf 140200686117047) (lf 15369789603) (lf 3178813)) (node (lf 123708011454609) (lf 1646665) (lf 1925227) (lf 14362402902))) (node (node (node (lf 9731907717) (lf 12482797626) (lf 9731907717) (lf 9731907717)) (lf 7449600047) (lf 5839151123) (lf 1007667)) (node (node (lf 5704458261) (lf 15302516836) (lf 5704458261) (lf 5704458261)) (lf 1581209) (lf 1794205) (lf 17248821441)) (node (lf 720662262378037388) (lf 4362477601) (lf 1044961022799544484) (lf 3342663)) (node (lf 6778363941) (lf 8560262142083443753096) (lf 62129722662989) (lf 102264782405656)))) (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 14027432133) (lf 62129856929895)) (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 52232641372183) (lf 16577781943)) (node (node (lf 47832447049751) (lf 136353804124246) (lf 47832447049751) (lf 47832447049751)) (lf 483357) (lf 123710025195735) (lf 3211535)) (node (lf 1318945) (lf 46734143692805) (lf 66527500755045) (lf 3342703))) (node (node (node (lf 4630683653) (lf 13087637548) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609451) (lf 1695943) (lf 140203773485287)) (node (node (lf 5436219409) (lf 15033983072) (lf 5436219409) (lf 5436219409)) (lf 417811) (lf 119311441764505) (lf 2089087)) (node (node (lf 18143619751945) (lf 139654620758136) (lf 18143619751945) (lf 18143619751945)) (lf 34638576148511) (lf 6510215200) (lf 3326241)) (node (lf 87046200935750735069642768) (lf 7822338331541218279556) (lf 136904835915977) (lf 12483354682))) (node (node (node (lf 581639) (lf 109963377180726) (lf 581639) (lf 581639)) (lf 792728653582860428) (lf 132506252353737) (lf 132507192107217)) (node (node (lf 10403111059) (lf 125357748158536) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 1794139) (lf 17249067257)) (node (lf 120409073885339) (lf 105015911309471) (lf 8634112179769926238370) (lf 3309885)) (node (lf 2886000675) (lf 468418346611163204) (lf 8255299691) (lf 15301927012))) (node (node (node (lf 13490135177) (lf 13893058618) (lf 13490135177) (lf 13490135177)) (lf 16040452267) (lf 14295916691) (lf 67076786634802)) (node (node (lf 117108257235091) (lf 16107823216) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 1843405) (lf 3187075)) (node (lf 6375612447) (lf 17248559295) (lf 61029808365639) (lf 3260747)) (node (lf 15369281699) (lf 12175328519692063703106) (lf 132507057873125) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 1450151) (lf 1679557) (lf 62129856897071)) (node (node (lf 1433735) (lf 136352327729216) (lf 1433735) (lf 1433735)) (lf 16174686381) (lf 51682885550102) (lf 17249018103)) (node (node (lf 87421443301523) (lf 131956428636256) (lf 87421443301523) (lf 87421443301523)) (lf 4362444829) (lf 140202699612375) (lf 3326223)) (node (lf 53328528793625) (lf 55531042021381) (lf 66527500755017) (lf 3244411))) (node (node (node (lf 11074084997) (lf 116559775957036) (lf 11074084997) (lf 11074084997)) (lf 102816082649251) (lf 53331750395977) (lf 8855513644349823500462)) (node (node (lf 11879456909) (lf 15436636262) (lf 11879456909) (lf 11879456909)) (lf 3959840803) (lf 136903762043081) (lf 69826438225983)) (node (lf 17593863929864) (lf 69823216672815) (lf 1859683) (lf 3309863)) (node (lf 123708011454623) (lf 56630687899719) (lf 16175145189) (lf 1105987))) (node (node (node (lf 1630343) (lf 117659958689846) (lf 1630343) (lf 1630343)) (lf 1062946280693858444) (lf 8855446076609906966728) (lf 9445818464107210014928)) (node (node (lf 1677893651) (lf 139651399532616) (lf 1677893651) (lf 1677893651)) (lf 34088551858198) (lf 1827035) (lf 141304358969585)) (node (lf 981871590655615122) (lf 140200551833775) (lf 59930162274341) (lf 3178821)) (node (lf 11476983971) (lf 119311039013063) (lf 15906726059) (lf 16107233392))) (node (node (node (lf 86321394720901) (lf 125356808634426) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715651750) (lf 8043744303020015894674) (lf 1859795)) (node (node (lf 117108525670533) (lf 17047347326) (lf 117108525670533) (lf 117108525670533)) (lf 4501284809600976371738) (lf 1679517) (lf 3260675)) (node (lf 6375596055) (lf 565315) (lf 468430992672604198) (lf 3342673)) (node (lf 15369281669) (lf 1925325) (lf 130307900350637) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 126454307012636) (lf 1597603) (lf 1597603)) (lf 1908901) (lf 1679501) (lf 69826438291503)) (node (node (lf 927837191354318982) (lf 1695811) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460881) (lf 8191327264458147414166) (lf 8523833451)) (node (node (lf 118208171532435) (lf 131956697071716) (lf 118208171532435) (lf 118208171532435)) (lf 35738356244535) (lf 8265145767599913156766) (lf 3326231)) (node (lf 53328528777241) (lf 125907840344261) (lf 66528037642313) (lf 10201653272))) (node (node (node (lf 13221601413) (lf 126455380754476) (lf 13221601413) (lf 13221601413)) (lf 1053944579064422562) (lf 53331750363153) (lf 62129856946225)) (node (node (lf 7674638256168252833928) (lf 16644595832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 123709622493337) (lf 69826371108926)) (node (lf 7969714099905612644488) (lf 106115691405495) (lf 7181492323) (lf 3309867)) (node (lf 106113677893777) (lf 127008023060679) (lf 16712081641) (lf 1105999))) (node (node (node (lf 9739988966106397196292) (lf 131953610063926) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449485359) (lf 5839167571) (lf 9445818464106941382832)) (node (node (lf 1946361877) (lf 14362992726) (lf 1946361877) (lf 1946361877)) (lf 1581239) (lf 14967070875) (lf 17249018081)) (node (lf 144131132739452940) (lf 9371806279240076607646) (lf 486445941139210276) (lf 3211591)) (node (lf 1351717) (lf 7969930299079227113608) (lf 1941613) (lf 17046757502))) (node (node (node (lf 112711552868493) (lf 139650460008506) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446957) (lf 5704925204) (lf 17114800375)) (node (node (lf 954848893111279748) (lf 126458065109076) (lf 954848893111279748) (lf 954848893111279748)) (lf 104466155454634) (lf 69825498701915) (lf 3350935)) (node (lf 12819112095) (lf 1614019) (lf 9076870068535266394310) (lf 3244383)) (node (lf 56628540137507) (lf 1925315) (lf 16175177933) (lf 131951596797976))))) (node (node (node (node (node (lf 286739) (lf 102265050841116) (lf 286739) (lf 286739)) (lf 12282355879) (lf 7315529805) (lf 15906480301)) (node (node (lf 385041) (lf 13893107776) (lf 385041) (lf 385041)) (lf 11879702701) (lf 14564368581) (lf 17114783959)) (node (node (lf 47832447000599) (lf 125358687682646) (lf 47832447000599) (lf 47832447000599)) (lf 4362559533) (lf 105784551419033653416149022) (lf 3178765)) (node (lf 12819095703) (lf 46734412161093) (lf 9076870067985174806694) (lf 3211631))) (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (lf 1400875) (lf 778319) (lf 140203907735783)) (node (node (lf 5435957257) (lf 14362001475) (lf 5435957257) (lf 5435957257)) (lf 450611) (lf 123709622509781) (lf 13946306040904549089338)) (node (node (lf 7896026205551422750854) (lf 139653412798566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823350956079) (lf 6510329888) (lf 3178785)) (node (lf 53330676293657) (lf 125908377247941) (lf 136905372803303) (lf 12214255623))) (node (node (node (lf 73735) (lf 105565330604086) (lf 73735) (lf 73735)) (lf 7315234853) (lf 114912724066449) (lf 508967238280806448)) (node (node (lf 3025491222364862709779) (lf 116561655005256) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 417813) (lf 9150593986187843240088) (lf 1153061708849987774)) (node (lf 10404369013426501148690) (lf 140200686117039) (lf 15772475619) (lf 3195197)) (node (lf 8264866511433774596240) (lf 44535120453701) (lf 7449976939) (lf 15033171975))) (node (node (node (lf 10268778629) (lf 13087752250) (lf 10268778629) (lf 10268778629)) (lf 12819243183) (lf 102157552558725185994768402) (lf 811091)) (node (node (lf 5704491029) (lf 15435874383) (lf 5704491029) (lf 5704491029)) (lf 2040001) (lf 15101239501) (lf 141303419248833)) (node (lf 1302559) (lf 35738289045536) (lf 1062975421309026468) (lf 3162443)) (node (lf 6778298373) (lf 745549) (lf 62129722662957) (lf 105563317338136)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 1712333) (lf 69826572574827)) (node (node (lf 1433745) (lf 125357211287616) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 51682885648454) (lf 16577650871)) (node (node (lf 84022336846697872777953286) (lf 139652339056726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959791645) (lf 140202833862875) (lf 3244303)) (node (lf 18144022470681) (lf 55530236715013) (lf 57731273498697) (lf 3252619))) (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 1827023) (lf 131407411994799)) (node (node (lf 2951695242168969035784) (lf 15301640259) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3959873587) (lf 123709622509769) (lf 69827243663455)) (node (lf 17593863946260) (lf 69823216705591) (lf 15101321377) (lf 3178789)) (node (lf 88521357631641) (lf 8412634141899923931268) (lf 16712016103) (lf 12885426183))) (node (node (node (lf 1122439) (lf 12214460470) (lf 1122439) (lf 1122439)) (lf 1062946280693907620) (lf 123709085524113) (lf 132507192107185)) (node (node (lf 12013723795) (lf 126457259802696) (lf 12013723795) (lf 12013723795)) (lf 34638307680279) (lf 8255168603) (lf 17249067249)) (node (lf 102815008776339) (lf 140200551866551) (lf 1876069) (lf 3326269)) (node (lf 6644097059) (lf 468414498119122952) (lf 4501501009324950700074) (lf 15435874311))) (node (node (node (lf 1155085) (lf 116560715481146) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 14698602707) (lf 2023651)) (node (node (lf 86321931657349) (lf 16643981391) (lf 86321931657349) (lf 86321931657349)) (lf 4228341803) (lf 1843357) (lf 3195139)) (node (lf 2080595991) (lf 17248559281) (lf 61029808136231) (lf 3293515)) (node (lf 125905692565667) (lf 1695949) (lf 16175177963) (lf 10201194520)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 1368201) (lf 15906480325) (lf 69826572574767)) (node (node (lf 1433759) (lf 139650862661696) (lf 1433759) (lf 1433759)) (lf 106114751766673) (lf 122610110882003) (lf 16712130777)) (node (node (lf 118207768879251) (lf 136354475212896) (lf 118207768879251) (lf 118207768879251)) (lf 368669) (lf 140202699612319) (lf 3211543)) (node (lf 53330676293663) (lf 97926090784102505085681668) (lf 66528037642341) (lf 3277179))) (node (node (node (lf 13221568645) (lf 117659287601196) (lf 13221568645) (lf 13221568645)) (lf 129205167055019) (lf 62128917192781) (lf 9372026984762365821102)) (node (node (lf 14026940557) (lf 16107044931) (lf 14026940557) (lf 14026940557)) (lf 3959840787) (lf 119311441666201) (lf 69827176546398)) (node (lf 10268893333) (lf 69823216672799) (lf 6913040483) (lf 3326247)) (node (lf 88521223381137) (lf 98530627489893313900199942) (lf 16712016101) (lf 1597575))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 8265082710607389065360) (lf 9445818464107210014896)) (node (node (lf 46730922074131) (lf 14227767375) (lf 46730922074131) (lf 46730922074131)) (lf 30239925518358) (lf 1794259) (lf 141304358904033)) (node (lf 1286173) (lf 140200551833759) (lf 486445941139456068) (lf 3195205)) (node (lf 12013854883) (lf 128107668906183) (lf 16040943787) (lf 16643981319))) (node (node (node (lf 95117487743109) (lf 126456320278586) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 1744981) (lf 1859763)) (node (node (lf 702645114753925252) (lf 117661971955796) (lf 702645114753925252) (lf 702645114753925252)) (lf 105015911276699) (lf 1008926177527169180) (lf 3285391)) (node (lf 6375858207) (lf 581699) (lf 495453140528185382) (lf 3277139)) (node (lf 125905692565637) (lf 1794255) (lf 15906726061) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 131951865233436) (lf 873787397950718084) (lf 873787397950718084)) (lf 1908913) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 1187857) (lf 1597519) (lf 1187857) (lf 1187857)) (lf 16174817457) (lf 9076798002144061571222) (lf 8523833435)) (node (node (lf 118209782145171) (lf 136354743648356) (lf 118209782145171) (lf 118209782145171)) (lf 69823350956091) (lf 9371954918371161129118) (lf 3162395)) (node (lf 53328528777233) (lf 112713432342661) (lf 132506789404901) (lf 10469212167))) (node (node (node (lf 13221666949) (lf 131952938975276) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 62128917192721) (lf 62129856716849)) (node (node (lf 1204243) (lf 17046683715) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 136903762026697) (lf 141304358887647)) (node (lf 1269787) (lf 106115691405487) (lf 6913024035) (lf 3178801)) (node (lf 123708011454621) (lf 7896134315035445444742) (lf 16175145161) (lf 1695879))) (node (node (node (lf 9740205138888510980100) (lf 136351656640566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243499) (lf 6107603027) (lf 9445818463007429755056)) (node (node (lf 46731190542357) (lf 15033172047) (lf 46731190542357) (lf 46731190542357)) (lf 16711688375) (lf 15101288661) (lf 17249018049)) (node (lf 88521223397517) (lf 1581121) (lf 1062977070778040516) (lf 3227975)) (node (lf 3020202019) (lf 8560226109437932765320) (lf 62129722712165) (lf 85772107743256))) (node (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (lf 62125695672337) (lf 46734747664404) (lf 16712130791)) (node (node (lf 1237015) (lf 131955623329876) (lf 1237015) (lf 1237015)) (lf 104466155454618) (lf 69825498701911) (lf 3178761)) (node (lf 14966595743) (lf 1630403) (lf 9076870068535266394278) (lf 3277151)) (node (lf 56628540203047) (lf 1925339) (lf 16175177901) (lf 136349643374616))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29f24fac42f13e925ae028896a95a3184c567c5370ae52b3634583bd0af9296e1de8a5a95971c6c388c711011128160058a050e2d2b2634486ca937b16944de4ac78cde159a562c5410ac109d610482748ddf1bbc00549e9815a1cfa397c4f90d951bae15c89e883d3002c0f486eb0f221cba561c14b05fd0a2e14d828b01392b0611882fc957f0e1423d4abd85260272378c14300161bc4391476987da187c3b487930f0d2aee26a86c69573014402987dd0d120b6a540c86d15012ade15c8ab584660bf2559c1dd156303945284aaf85ca1f82556c5d10baa1b1433982fc955711e423d472d89f2149237ec3ed0dfa1cb2554c2e50fc51c9e3938088954f14941e3848e954b1f1427c849c95471a1c36541ab811206ac393c70b0f221c9a4b6c68b12d92a862fd81f30ad12a7e30586568947023c046835c893b127433884a28ea31a2c1de84a286730ce43a880888e231e243884a9d881e116254dc4d905fd2a66439887d09fe21c254bc07902c90ec61be83b0952b0d0c1b8462b8b52189c32e452f8a5e07144aa89c70c561b22549c45d08f5094e03f81f104a511e633384790ab5158e0f985410ac52a4608d849e951f135c26a849a934316c42be4357853a26821aac35506ae0272546c44f0a652a2e07389609513150c2b04a87886210ac32e4a8588ba124a541c43b0c952a063d6809c94ff03fc27c849e94fb175c11d4a7b83ea158253cc38b0b3a264253bc1eb0462093253ac23103b529ce23184fb091d29c63c886eb00151d663c7875894df09643224a6d81ca039c0d54a6b820604c2381c78f0e05285e1c086ab09ae285a534c41d0109299e1c589208ee31dc41f64a65854e0b5a531c3111085298621e83d094bf19d42c34a5d81ca04d252dc06d07c129662c9838d14b215d42b881fd0c1a251252cc53d0a7e251252bc66308f929560828103129d28e61c58a3894a710ec1e94a51859619ac23e4a4f820e0b52526c5b70ac90a2614b828901391cfe141873f0111292e21d8a49833a14b2523c5af0d351c363868088948b14dc2b84a4381121dcc3c8870a9483181c5124a3f8b3e158251ec6dd123128ee21d852c8ed71dac1f64a398a6e155a51bc38b0b32157251ac1a7025d28ce0738a2c932326442ad4a318b821a6a517c38b133128b61c5848294570e142414a2981ca11fa513c29f0cbd1db614882548def0fb437b876c944b020c12a4a2384d2075411e49498a862522510c3a50ac9283e119825292c715042d28a0e836706cc4b14a1f8a821a2c1de85a30b05287633f85ad13f1286e024804b05ad286615c833d05fd285e20d85d50801285626c81548677022419d87518e221e243a84a138a820e842d18564942307d41d485648a1b1434237849a941f07b42b045ed8bda28362a1855e893303cc24442a3807200f409e849907b90a3e151828f01391d9e228809c8ddb1bb43b383ec9417184c27f86bc941314dc2ac4a0785aa0b4c08581ff03fa253a502c7930ddd280e1408a01887e192a4ffc3c30b620efa4fec2ff09ba1b2a4fdc5d10c6e09cc13682fc93f30ef44da86750b0527de05280a306cd172e2e385cb0aad27d60c284dd0a3d27ce22e8490879f0f3c05383cc93e319ac23f49ef8cca1aea4f6c32f05a9274626189d093d71b844ce49e9869602744f3c149069a0bfa1a5c22f069527961d0855e93c7184c32149e18da61aaa4efc3bd094927763b483ec86970d2c17e49db8b6222424ecc35106a602724ebc6d113ab144434386c693a708c418149d1837604f24e7c2e51011273638e83ed0dfb1bf43b849a3867e268a4e5c4ff0d7516ee2dd869a93930c441828826938f0d1c1a4809c938b26243f382e70ffd270e33e86cd0d3527062a0855e937f18142b049bd8a8215924ddc5f90ac126e614a85ff0cbd26de31386c48ec31e243b049b5877a1a2c25049b38cfe1a041e149b18cde15824d7c9a9111d26b61d0856493570a9c16549a98a6e16342ad49a7803e26961be837f07c1268e1a0809c93430a3404e499f86861b1a4cec5ff0d55266e1f183e1081a0ec20e1c1c30279260e33a8545130612224ccc45d08fd265e22686e70cbd2656186886293271c5c390c7930e412646333847e931f263c14882951125263e414829f107d263630286aa93170b9441447398f261ce2452c8a5003d2626174898785ca22524c2c7c311b202724c1c0ed003d260623680d090cf219c3d6801e92ff1b44446497d853e19724bdc67f0b421a6a4bcc18502a925de19786ba92eb1854306897381120fb438687930ed125c623484a092df16dc2b0496d8a8216942bf496b83020334090496989fe149a4b3c5dd0d552596234849a92c7070404e496188ba11f24afc08900be1c2c3c886fe92bb15cc33482d692b701e412a49598eca1c5604486fd0e29255e0ea820e92ab06d40e2809c92a70e1423f495184aa09440e9823c929f002c04486ef0f261c32379c00b0de31bcc378494d81fe0b524a5c5f90d55252627084ed0801251e1c8894580160fb4378878f0ed5250e22982a10cb91bee00586fd0df5250604482850e7f1c2c3c8873e87fb0ff400f493f820e124a49ec1ff0c2a15ca49dc10d0a020c8c49cc4910cd60b5249bc4370a5924d627d85269267216c2c8885c926324c448d8591123924c62cb858d124524be42c859710b9) (q (ReplayFast.packedGroup 6 0x18443b54b7d96920abc4244b7b8092011c0994b798da61b9448c497f92fe225a5bbcb7512561b8448c4b758da21b3c48a4b73884610a43244b71880a120a5b7c60512392db61c083830cf52dae2aa86448e9b002c3a64b698ee21bb437d875516cf0ad44ab839896cb108c213852a96c710dc2924b61966a1c443bf89610a0d2d7e377873096bb1b94371891496b72cd42834b5986f20dd423f4b5791be1b844754b5596aa225c367889296ab1b4c371892a96a71bbc3bd85068327064c0ba812e89a7117c27e84d296a311742308a05940a044a5a7c70d160e1bba5a6c16b02da1aea5a5c429084e1ada5a4c37906f619b2199c6a10a060cca58bc64b0c8a10dc58b43318d420cc45a3c6170d712d1659c855d07221dda5a1c38500852d06305857e967f17943b54b3d8cf21292597cb2f08852cee30986b69673177c29c8558966f03fc0974b3588be11f2599c60f0bbe1912199c3330d752cc61ce85a30abd2cbe38e8774914b004c4524b03910e2c0a577c01315dd2cb633e868310c11126224865e96570124023813096530ecc305857c964f0c9c19486f8964b17943254b238ba218d20cdc1a703362062590c851003a004c00d87c2963f037c23e4b1d8d42272a2d0c5410b42158258dc6a1162509c62be858304e218da58cc38b0ab510d621e8435161d2c5e3078776962b150432586490bba182c2af857d070a0ecc1e64b138c261ae2588c6f90ebe0ee2578c01315e12bae0098aea961f13f4281897294bf297c2524b0d88c2040c0634b0b906620fc2fe89938026264a584c01b0f252c1e230847c960b1b7c36688969607007400d80130f652c062f38a3695ff12d434d4afd81121e2c30f4afb81fe27b257cc43712e52bde24e849f00aa11bc238801d07012bd627c83b309392bce005873d0455264e00d801d0f1d031606281431326044250eca4f05a60b5450e887095e3007400d886695df007400d8794914b00744524aed89f2149a378c4d10de12bae00e801b10192ba636f86dd11190e361c6848292b310944ac83ba86130c244018307100d0c261848315104d169e33f86db0b4e1a6a50ec0ff03f22872573c6850c5a15f2572c181019a049a571c07904992b860fc82d701fe085c09e4adf8e2a1e1256ec62d0a8e176a56dc3730f02253a56cc2c1156a006a561c2c115852b5e24e849f0d160f0256ac2c1057e0fea569c2ab055a1bca53cc8ad05fd296615c834f05f927fe29c866c93bb19cc17f49b389fa13fc3b886f708ce1bec4abc53b0cd90456160846d022a053c06848c1934602740a483009163136445888bd857e0c0a45cc2a705a922d615382d291630fec45682c1060516062c0866f0b0922b60a983fa9153236411882330026229600d87a0914308bc11887830139227e01e80849097221c1198013110e08c4119801b0f6500c625b8030803f1f5400f482d8f92212a3f5c79d0fd520363ec882c8f871ea440647b38f621eca3d0c7c311491e663e287988f2f1f443cb47958f421e523c9c7cd0f251e463ee87908f1f1e943c747898f721e2244dc42d13fd10063df84008f031ef43c04753808a1d4a1bfc05506fd0dce3da8372910310b44d947b780a6255a1e1c42d07850efe21683be878310b41e047838f7e1e0a1ddc42507750ee621283b8876f10941db43bb86ee0eea1dcc37707710ede1bb83b688031edc200401d803a1002009c0130801006e00d8400803f22e400f484b915a007a3f5c7eb003d20b645e801e901b212c00f47b39102007a3ccc8a9003d1e5e45a801e8f2b203400f47939162007a3c8c8c1003d1e3e416801e8f13226c00f47839142007a3c0c89f003d1d4e3d9801e87f70fec00f437f86fe007a1b9c373003d0e061c0801e87e30fc400f437d86fa007a1c1c383003d1d3e3a9874e8e871d4c3a147378ea61cda38ec7530e391c263a987088e0b1d4c38243ed8f060fb2044c7830111002e3c1800a8ef31e0c3c047638f061d8a37ac7890de91cce3c787328e331e3c38c475f8f1e1d7a3bbc79313b91bbe3c986ee8eaf1e4c3ab47478f261d1a385c7910e151c7e3c8871e8edf1e443bc475b8f221d6a353c7990d4d1c4e3cb86a68e1f1e5435344678eee119a1f6c76f07d9022638980888e171c2c04446f98e1e0222005c6f900151bd637a800a94ab0e1c52c42a380922952018c031054527ee0728a788a5f1b9c297476988521da24d2c43113f5260e1c18982933726944cd495f808e257a4a4c383129127e634589f88ac716942b14a1d896a2872507c5f7141d28262c68a0893ff0dfc4ff434b85720d2a4f6c2af13d9043e024810e8403012c100446786f2119a221c42308850e661ba83988c3f10a430f462188521882285c4270a15141e21385068a13109c284439786ea0e5a02fc04700bd0186023806080bb011c02e43bb809a0eea1dcc04d07710ede02683b68883108c22041138092044a088c04902212a762158a9c95930d3c56449b386fe26ca1d6c37d0759115e215845688b310ac22c445588561152091c0510245049e028812682430144090412580a204924abc26912ad18d62188634841f014c107451f885e147a23ac38108e90eae1be83aa875f0df41d74637886218da31cc4310c7115361c1854c8a3b10bc28e451b885e146a1e1c37f07850efe1bf83be87830dfc1e04a7d84da) (ReplayFast.packedGroup 6 0x15843028c01104e0c5c272880687b3218c2cc887b0b2e21e437182e50fca0f6460b886e87b303944d58553090506c643183d9104e0c5c40384a3182a06c40f288748947162437286d30dc621cc43e8879177a21c454c82dd05ca21143f2810718ae198c24841b18b12166443d8c63182a21a443a859710f20a7c0d8874b0cba18ac3148a81037a0dc416e84a28e9721b43d6844d08a20274314858118d2305c1d983bd10de21c454c8c3083630b943f281b106e20b7418d8187108a22e44d5810701ca21c443784a913f10f6643185890b3221ec436829107b207cc0f888750b2e166c43c88690dc617fc4dc844508a2195c311862915e22544272808487b3218c148823f0b121eac435822505ba0b9402b88450fca0a9c1ec82d705aa04cc0988261063606340b580dd06e20c64372874b10e6069438843d98b120a4417287e505ba211411280ff020e21c45de88790dc626e4631886907b227e25dec59910f616742cb8bbc98d706c404e4c698d0a1b644e386c498c7166443d859b0b3a21d44a588788ecf18ac62e876696ff0c4c4318291054e166443d8c0d10de037c3d5886510d62fc44d581dd03c2110443c85ff049e11f424182270cc6199c230845f07160e442aa86fb0ee221a454fc5cf0b7e2a7a220c0df135607841538bf10b2e16846318a710dea1bfc3b9872508fa120c22f83910aaa31a40ce8199031e11045bf864298d304d4097805f020a02840a3c14702b9319e02f8c65814a029c3254c6381be2c1a630c4f515e1317e28886d70d85317631386850d86062c3624c5b814e028c2954c5980d60f7a62bc491092a2f3c33583b30c160b5c0fc856f0b0221da62ac1890241314e08383b5092619ac16b4c518a22126c24e84710242061c3634c3d89561a0461e4c4f89aa147a626c107076a2a12625c50109f625ca2ddc4bf0b75312630b860f12e531162e28944988311745e34c198876164c4f1423d849a175411e4c0f833a149a601c45b08f92fa61c383cc821f03040874ad18b16184c5224a1d8b162b424fdc3850aad16862ce838b13f60784514866708be2fa22cccc0305c6211460c86cd10fa0b9c4318325181e1b6c43c8a1d188a21cc21d8699034e2724620886f0b3222e407f849d09f214aa2cccc19143a0f1436d8879181e21cc3d683b30782168443a838b0b32311a064c4a1093606240648120988f10ec1e64c4590e610ec54c82e90fca069c2954c43834e0d9a50eca1d10d130ae2918648943b3064366887d0db621e41738863181e21cc17482e30fca211419281a706ce30ac1408a1c98830b9c4318c3f862613cc4034c3d88d230ee2508bf50312138c28f4c39962619842b84bf38c7e2be434e86b8943b0a9c432886b116a22e450e887703fa2fcc1514c37804e04d261ac43b0a55168630285a098670a041b34c278d3a309a618c45d091d30be0fc820b108a0c94616c9ef05a516860f985a098570c9c13d8366967f177c59f4c298c262c4c35e869d161d309e34f8972984b199c2b84c238a8e19ea610c69f0d6d12661d1849895f310fc57c4c1f820e293c3358490983b0ecc24a4c1985ce218c18989c9100e1aac2fb8c1898370c4c4034c1990da181c6084c178d5617bc5fe40fd8cc62f3a07cc0f9001e03f260ac4e518021aaa57fc68115fd304e3a68318982313945784c0f85ce303c431886d09da13bc2708af10bee0c22607c6dd0d55303635585f717f92f2e36e8bca981724f41514bfd90da138c5fe4c098cfa19ea603c19d025d301620a8568948f19fc5234c0385d21f92600c86d0be6180c5784bff8a82160a56bc0ff09f22b5a5fec4f115e12fee54c8526937716d44dd4bf9898212225fbcb4914360b5c16986f502e61c6c0884bf58d0212ac4b24bed88ba11842ba86ef0eba0eda134c26917d92fce0708bef02692fc60f382ca97df009c1654ac1857e2b025f6c1d504752fae153832505a92fa65c9855697cf0edc5f2c75f0ed52f8e2f285df12892f860978a7f0a4d2f7e22683e4824f033c09349a18ce619dc4d04bdd8cca1ae25edc46308ca25125ecc23903b52f5e15882b30ddd2f561cb87570e012f4e1d085650cea12225e8c6310d892f3e27f86b69653123c59486b6979b120c59a838712e52f2e34084b10d352f262ab866708f52f1e072847c978b047c23889b492eb192c322843f086e25d25e1c32f16392f0646583bd12090a5e14b895a977f118423f4bbd90ea287c4344bbb87760f424abc16902ea149a15ac2b512ad0ade15b8bb988c219b25dbc5390aad2ed6157810506592ece3b5853b0de52ec63cf880b12e52d1e3bb8b87168e25ca5d7c32f0d712eb619782f49757117c23d461b8c361ae25d4c2770c892e9e30786b8974b108c213852497470de41ba847a9743286c3d345a38a82168c2b04b9f96562d644b949df8d16277a5cec60d0ae12e6e2d983ac865b0cb416a4b4596722d145ccc5e50eed2e5e06b8101025d2e563c38620972717942ef85550ee21bec23080d708fd290e322864b04c6290c22048a591b22292584cb8d16112e4658185fd11252e3e2ff860717152e362fc8603171723b400e80130036007a584c91d11ca17f400e801316112dbe2ff8b6e971320fc2fc883a970f0cdc19a870c970b06545c1c173025d2e060cf852c962f192c58b843f0e192dfe37786f30e1a))) (q (q (ReplayFast.packedGroup 6 0x3c0904b4183f22d022f8c2330be2188c2ed4b4980661a6a4d9cb4913652fbe2118bf29487012c5214bdf86f22f7a5c6c37717192d461bc8b509473035c51c4153802a054a598c54b16612fb602980550b012f3621684310b0126ce21389b296d30dd45b44b4f96b22d3a5a3cb4b168d0606211818096e72d645e64a4396e6290a5b0c42716c125d65b9897494ab0dd452a4bdf8cce2fb24dbc463136d1dce5b2877297b70dd46464435884e10d25ecc42918912be62118af89763109c6254b9d81d22fba56dc75315b52c3e2138b0e971f07d46414b8d884e328a1cbc375072d1d9e367876697130de45ed4b5180922d42586c811176128e61598b0c8b1f163c51c4b6f8d0e317a51fc541147d2cc615f8bd889a71a7c2694b2d8a822cc24acc04d12b12c2e5758b0a95e31a3c64844a38b52128a315c5f90c552bae2fb8b8e95cf17cc5c6497f96f225fa53ccb6f1711299e2a38ae6932720cc4c94a4d90da2bc244fc8f115d5045607681149137106444f487b80aa226a1e1c05507850f0602a83c08cfb166443d44db91ea004c26d450989862f7a01fc45f08c21bec3b28771076e2e72019cb2d007e142433e803312062206153869781ca0b2a284c03f0cfa00cc4818681121e1a5c28485c10b6e299c46a4697807e19f4019890303ba1a04487866f0a120e142b28921071619f446a803f0066240c0728b2d0d02243c08387dd11021a5c02b81308d2f1a5c1f0450981ca266207ac6db133900fe33e82e9100100ce34b867d14f200843ee88810d02243c33f8927165a0ba44008107149a034c07a803f0066208c45c850911aa17041f04509820e1f6c45f83b518a607f424a849302ee118c23286ef0ef632b42844a4d8cfa29e43388489070a0e8c46a86950cfa19fc4938a4d1242163c29b89670aad293653c81f514f20ea43378a4c996b08cc1814cb385ce225a53cc4f30cfa29e44114cb1834228ea657c5f70d5532b60838c06995710ec2c983cc94f319f4189831710862c1435585f709c613c426d4641871e079c2ad44db91ea007400d8790830319040c042498a6e163c2ac403580ee003c01a824905fe02f40b0815484d7062c26d851e82a7054c1608019001e0ffc53c826b060530962c983b5184932a605580a90c8d30966128492990716e41d28c83082215a2653c60504a93296072874a93f717744fd43d7894a0f5c24f4ca389fe13f45f34ca18b6215fa64fc3a1193b16e45064c9b8752159c2a184e309e2004a5ffc5a517fd32662f986aa92a714d433389530ac925460f08950877f01541df4c978cf2126a64ac1e50bce31ba617c5930c2630ba649c0df14593246238811f09492c662c785371631323e21e81a90a5932361c4838f1289322e27f89cb0cc6123a644c3b50ae1321e03a8164990b122420a83ae990701a41d283de82470334091461d864e187435c441188221162640c0a712bd31fe305858098fb1b344214c7b911209f441a4c798dbe1b6c4494c77877a0f8263ac6df111109ae135823a98e7175411d4c71970e1c3428186ba98df14dc2c5855898db18142b44c6b886210bc3614c6981fa1242631c5370b1615ca0c0caf90c7e173a091c1810245318628786c6806f00dc1d84c5781ce03743f94c4592422354519890295df204c5774c3f8cc61ada617c3b509fe15c433086b698370c9435d497d8dc625f260ac8f10be6180c5754c1391e217f42f78aea8b0b1a2c2d883bd0b0909be135826f03b5304630289e09803007460040f78036004c07b4c018036004c20082c316d92ef62308c1296ff11fc333855692a315545c9845f08fd119e334855888832544439831310c6166443d87ab10ca21ac18b8827177a1f9406e819d025e300442282a716fe26ac081810717e21b4c37181e10dea1bcc43e8879088224dc606876b0a72119a606c4fd0a4d119e3b584670d3a19b2600c31305ba218a5fec43b0a492ece29c8bb297f7046c34784ad12e11eb634287ac92a32ef44a887e4977b0c4c172886292a30c4c43186e501ba25440f281e103ce209c606886f10da1eac432886b09da138423e848315e2118422f83911889254616589510cd611f44374a9989fa14924dbc4fb154d1d9e62e8685136e0a3c1a3876692a30c5c6068826872f29c43aa83968f5b18cc1a386c48ee7096c2968527015a05dc37c475b84ba09642b9474b871611fa328c1e10de518ae2cf89c0837b06f463544a38c46151c56642138c46151c2bf41b18b12166443d81b1094621d42cb859b0b1a21e410985ff1391084e43b82130a8e306c184c86d09ca3182109c8790c56103c20e84f506120a5412a8213137118ae355887710d221e443686e10d9e21f4328886f0c560c4c40384e515e2188c5668871153230bc24783b30b01194637088730d9e2ff42798623100e2b340d08bfa842721e436786e1042630fc437421390fa21cc43b886910f218ac23d83850722084c4388a990a4e149424781a908860ee43ad877284271a2c1de8acd0b06194410983de8c57198c22e88710d160ef456685830c16082c35c83251089128e0d8859910f6128c43c859d0b2221a443b89c90c0a07cc2d144a38bf221b418989c9100e07cc14a8a251376150c60841b18b3221ec43181b110ee16442c6887910ea0f66371894a836306c4105884507b221d410885410b12) (ReplayFast.packedGroup 6 0x1bec3b24c6b83ae0b74428810f085e10c4157865905ca1fc452782d511ba03fc45e88e90d962c6c47a41d785ba0b940fc88510d261fc4635886d03ae23740838a6483af10b4217843103ae2fec4b58b9b094a16c433a8acc98d70abc32c82d297f710b404c842f05fe19e4160812109492e6e21683f7013210bc4b5849d094a11c4234815509de132a0ebc1f910a2026c2178431041e1edc0eb86cb05fa334447a49cd81aa038437d4981885a10c42a085a50af923b61da848e87f30fe41fb83ef149a10bc21883430d9522f6216842f086222f232cc42f08620c6c197849711e9056e0ad85268ca7258446c84e911c213fc60745bd8cc62cea0f7c53b03a1043e08785bd11da10ac21886590caa1b8c14a8c7b110d043e08785bd11da1b84355410f99b223b42de842b0862335c1f783f707f2334c476831315de3364087835f0b7a026c04c86530d9e0d6c1828a4d15862b046518782821f10b4217898103ba043c578868f03de23944e687f117f6046c46c84a5093a116c25b8c6f08f527361fb83f907de2ac446c84f3139907be0fb81ef0f05043e4c088ed11c231ac47a82cd11ba13fc29381a7021d2cbe10c82da821f238446e84ff07f20fdc1f78527035206840cb8aef021e198c1b186ba821f14940ee849109e623645288a93021e10145538b2e93030fe41fb83ef11da238463588f5060a293415c82cd0b7a336c46e8cdd07ee0fe41f78981139b0c4c57749818b7a093c118825509fe23b444e842100fe1e0c0a58ac30636272c331869d0d3e124407f8cdf0fe203ac4c080d111b219d45cd847d08f6255c472810f0722273266fc1a70a4d336e2de87bf085a0fdc04c809107f210bc1f78af106262bbc66f824f19b6095266fc29511d9337632986aa99b701fc4504c6b8d1231aa66ccc7b19a5335e14a865a99ab06a438a4cd38b7a23b42158431110e0a7c371865a994707c46514cd190da330e1578cc2997712b44b24c7d87161572628c68718a116f61fb8aeb0b792a1e08388b185ca1fc234ac0c105ad16f647686950b7a23c454386e3106622c42ee83f707f22c2436781f918fa082c0f28a0911d131f647a888707ee026c04c83f907de21441ad832505a60a9415782fd14992a1e34a88ed04322a1a2dec69511da16f436d8a87842a2a1a4f4c2a7064a0b4a34ac83311da1a5447483f707f227a45844c6f87162312635c6cf18d522c647683f707f22bac5858b0904d222c44f4c5dd13d216f44788a5f83ca28224f4c42b086225f41888886934b0acc08182d692df082c5e648bd8d16297a458c8e90d2b16ac5e6462f8686125e36986c884df221c15f826f11ca151433d845b05ca1fc423ac4f3178e2362137c26f192a20ca13ec6d318d509be29b8591110e1eec21082bf047e08c40f58ac1052232ec18d833d049e23d442885dd0c260a9c16a893d0d7a1914321817513d1088e317827d04460b9c44342238c760b9c1378223112d09be17182e704de13d424b426f91221ab415f863b0a9608e445e82fd029211d41ad85db04de17742f981dd18de223a22ac4e5160509f6317835f08aa1ab413e86830d2a026404d8c7c8d2b09f434a896f1162180c2f984968d2b0afc4ee82fd029a08e400e8695198925be31d86ad08ea274c13e86830cde0d7c15f84f509ca007411c88bd0bb605242ee835b04de07744b78c6f134909f635682bf0c7609f427a8cd1092e152c11c85db08ea0bf2458c545116109f613e8cd181360264356835f05c631f61ad8ac118f70c44419447584e618e213ec2bf09ea125c2a5867b07fe274c00c85dd0be613cc23a896f04fa17043548afe946f0b8c1ad496f862220ea13ec35f12de184c51b827d18f6163c4174a378b1619124b7c83d11fa233c0f28a36892f139400e4455857e18ec0198a6313a625bc11189210a8a07b42db867b0ac2180c2f984d70039088e5318033057e005c00c86cd198e13cc35584ef09ca00742a5823918be174445e867b13b21b0c0b0816308ea125c34d85c1043e088c22a4a63806610c421788f50d9a1b0a4d2c311107925be2a78033057e18ec00c8a630d9a331c27986ab0c1213942a585d10cf625bc3618475092e086434d496f80660afc33d854f0c760064188883318fa210c66384f30d56285c30484e503b6174423a821d0d86125c5a4445588aa02f2458c1ed12dd18be31d85490cfe08142d78bcd0afe0b9c171867f0a920afc00b80110cf618bc3668cc70c5a285c458801c8c5f0afc4d28549057e135c27a801d047222f42ed862f05fa05241ad4ccf85161804128493f88ba24fa666c66905a529fe53f86ba99972e8c06d86ee95c729c437f4abd81ca1ffa53ac20514e9274e560801713a6099c571818315792b8e11888bc94ef0a9c52749d38462005c00889d3057e07ac53b8ae3010600742a588bd04de060c04e4cc98c0e17dc00e4cc78d9a331620d86aa99870cbc1694cc189c613c459049d3829a2b544e94cbf88ce0b2a4a8c0e517e225441654cbd81ae2c1a65dc34305f90cfe19f830099730e2c5bf4cb7853e0dc2651c07f04a9324635d82650d6d2e6e2b38561082a2e6a646c6e318a53216117824c9907053417f4c5f8baa0bf2629c6ab09ea1394625c5ef164131262f786aa97e71c143b247278e4e06b253ac2bf0a9207ac53a40c988d225940648189190a)) (q (ReplayFast.packedGroup 6 0x23063668a3c917b13c458140c988d2032425048b198aa126a048c091199d0d5e048835691430244664489d8122274a443c091193503de04880f690db024460041bd812206f23b3c0910ecd004e04880128037024400d485181222b62144c091051120ce0488af690270244460401d812200721aac09106a91fc604889d88f7f02444e3452f812214ba145c09105151eee0488a16851f02441474783812225220d9c09103651d3e04889548dd7024437546598122268a04ec0910139194e034839f18ed17c627285f709b516864fa849e8ac7024454d801b002610045b64531998a1aac27784e115de17dc40144b1861619f224bc30d0cf911d60488ab715b2004c5b6443189e6043c1198802885f039451a442d89c613c444f442b860a19f2210c5df12e50fde189880487df0c4c40b435d86262072163c5470be109f642984f3100909be0678900821f13cc27184f115dd033e279882081370ae417e4091812223c4531842d085e0b8c17482e710a21fc444382a717d60c9452780ff11ba127425a84b1118a23840d38a3b021d024604d8887012213cc13e4099876a32aa048c8d90136221c349810f113a1efc3dd842d08420fdc04c8091085610bc067886d04de2374163831b06ba23d419288510d1e2bc415c82e105fa0bfc3f8815501ca0c441b1883314ba04bc45083ef00ae03fc01088e5094a0b6c2d0845b0432231423f838507bd0d76217843115450b1e04d8887062220cc13788dd11b2033c4368693085a10bc218831310260b1c472860507de07cc564868710a20a9c16a80ff094a19d422d8abf0acd0b1e13788d9021e22743dd84210b2e0b1c1ae847f0cd6199c22f846105962fc42ab81e117c50d7646c826f058e043c2cb88dd019e21b404d8887113a1084217843107160e441ca88c506ba0b142a881e10aaa11d4336849711d214c44288ac911ea1a7434f8be715a114c6087889d085a108421782d501fe127425b84af0fe223845018c0a892f10c42c281f9041622d44284475918a2374087889d0f761084217843108b600fc474858513be07e410580ff05b221421aec8d9072a0e440878597113a1eec21082cb16722b4c59a876a858f2374216842b01ca03a406d82c9058e1fc41ae83850716231425b806d07b90d76087859711ba10b421889a90ab623a429a86610a761a2c2c381f904162fdc428426f91b21174137847b12c20e14073881301ca1fc407480d3019e21b404d88870d26043c216842b085e10c418882c710660d744288ac911ea0fbc472838b118a01b41ef83dd0b62130c4748a0b11c10fbe087863b131a13bc374435d870a026c443889d0f76108416a810d06ba23940f9860509de15a42b188e10b7223a44628c8f140d0d7616a810d01fe0e14087889d0f7610b4210842b0716231403683df13a216c447088e9140e06a4619426f91b21174137847c84fb0c4c409426f86361174067886d0136221c06980e501ce1fc44098ac3062220cc560878300ce01fc0f88abf0085033e04d8305110d026e2178431019e0c6c04d88f50c5e0d1413e886d10a21a1c15788dd149e22c20ebc43f1701026e067831b021e22743dd842d0842026c04c84310d5a075c46e826f10da0d7458d868f11d226044b7820b117a23942c485b10b0e046c46285350fe2190418685a1102613cc46c426f819e075c46e810f06360cf442888b9116a03fc0fc88bd11d216443098b1303fe1af4331817506be043c3dd842105ca0db43f886ab08ea177440986450c8602b418b873e83af033c0eb826f10a20cf443684ef061a204a137c0cf06360b9453b87f083af033c18d88e1163a272c27f886d0cc60cf42488a8710a1033e34980cf03ae23d417287f104de1b941f788dd05ba21443488107054e0b5c0fc8bcd0b622e6a1fcc74f06310fbe17287f1019e09bc37288e1021e10b421783ef09e6204c0ce80dd147604bc46280ff095212721f7c0cf05ca09bc35487f10d1e214408781d711ea1a2c47486130b221b94337835f113a1eec1fb83ef11b213dc072848315622f1c0ab8385005e077433186670ace2c4c2b988e50cb207f464a8bbc84df1fc408781d711ea19cc35585dd04de1a2c34788e910a21644309864504ee0dc43f881d711ea043c04c809107f2071c23a81610cc60bfc589865910d90fe60c687f1085a10bc27784e90a62204c62b8b37093909be34988dd04de23840eb88f511ba13fc21684310a4e06341b882dd043e08542c0869084df13bc40981d711ea037432941d7885e10c424b40cf85ca31ac43682dd0132075c4b58121019e0bfa0ebcc6b07f223d40eb826f11d222f45e685b111ba2e6c2778b8f10252e6e46288dd021e23844aec43b09fe1492137c2dd03ae31ac43683f911ea31ec42887f1021e1644309895d03fe07f413788dd184a2e6c47084ff18d12e6e16e885118d60fe447a842109de204c45c80dd066e26ac098812f0146009c4af4b8f89d22a2c46c426f8fe221441af8693021e18ec44e87bb085a0fdc04c8091085e122c5fd849d094a04fc5cd847108d20f14257815511b209bc51c878300422e3c37d88e50eca0edc5684c7b8fe221441af8693021e18ec44e87bb085a0fdc04c8091085e041c08188dd17f6127425288bd173611c447483c5095e0554309826f0f0600845c788e515a2318c1db81fd18df) (ReplayFast.packedGroup 6 0x276e6ae812917e60c4444287af1a761316262888b09fe2a2c64589f3021a358c27f88b50d7a2fdc2b789da9ac70cd46794bf789fe22d435e8bf70ade224269dc895096e34ec4414d61912a34ee698888f03ca2aaa698c30b062e218c4048cdf09ca13d458185430be61aac37485b5137629ec0f687b297e735740948829064a27a469884b7105e20a4192884113d234c4245831310062fac4ea883b1a662aac0f081e709ca2fca4eac82f10520c4c40188310f4620ac4f48beb19aa140c27284f5160e323c4c981110be61c6c35587110dd207fc4ea883c9a63131441b83c509fe322c6988be497e721042cd848b03f220c43d188291a7620f43458d61107e10ec6478bf29ac313d42d58213132534ee0ff8d3a9557166c5554d5f83e207ac3e14d5d85c2211c1898d27100a20941828845113a05f43e181f100fe356e5078b1c9ab30a1c6424d278622211a61dc68109120e841e08c3a95af03b46934a7f94fe22e22a5c54b1aa911b656b86ba88d719e4235846d0862060e17e81830605355e2a48d55857e19ea3b4c4ff064a306c33286630d3a1a7c169893b091e1af429582630ade10e657c861f0ed21e3421c871495f72bec24f4d5389c60e9a6a8c6770ac5353e2728317101135361d285689a57184c6954d4b97b2309c35c4d498d7a1aec30b8b63184d351e613866c9a8b11742308110960f036c5834183830605526a1ccc50d5613946a0c5ef11492fde45a8c8b17ee1af20bec0eb0582052c5618303046608bc0be81650106139400d4bef8582052c65a801a83ef139427a807f03ee2f7650780128e83096412e8bdd05a50a16056808917de1d041424cd5864a0b6435e8429064a1aec4f786bd0cc61a7434f82d304c61494293847b080a33543b84d3f933601041f049f584c60b4a135c751136a27d433c826a9a7b029c2964c978ce6325a66fc0eb19bd282e2718a0a99ab065c66a42d98092012c16c43af807a0eba679c52719e6149266fc2c1022e337a637cc6f077105f60be835a9a77323c4ab870d0df234d438c8001022134e61c88a928e4f02ac3934d378bee006c00987889a3302a468c4be58916308c645842517c912ce03f84b295fb306c4f786bd0d3a2e842148afc9a6b2e8c3778bd708c20b54060847c9a6720ec1c5882e8d6319b435885729a6315bc35e4d2f864a0c7c4224d2d871626a266fc47119bd34ae2b98661167534a6189881e8b7b16f42484d2781e61eca692c06d074216e41f04d2381a62582690ca7b075a157a68ec5bf1a39347e66286ab09ca17cc188899299eb151c67a4d1d88a20f8a45ec4e31179346e0b9849084d709ac17f4ced829233b22d9c3a10b660f6a68cc0ad0a55345e08788149a2b063409e4d138eca0eda688c3131045343e1438d0d85260272685c39908f53426188883e9a0f0c4c3ca4d0181de3402682c3111071340e18288729a0303ac4164cff8626206267ec317105133ee189881498d306bc634411f857a047a357c6610d5e15ca67cccc5122a17bc67bc4e5075133d611985da99e702ac0d54cf186c6149a677c37706f2229c27f848e99db06bc0b24cd189ca3342675c4f509b533a61da880e99cf0124026849499cb0c4c1888802952f00540a58a970139075616d81d505f90a2e302898d04aa0a2c3744ce3888221d23b1c7630e69322e27f8c30962310945884c2386ee322c4534be589fe272c6458a930a4a1a7434f83b9080a2f925f3c41513a9121627184f1090a308c33d84010026007400d838295e301fc3d040f181e21682555c38b155628b251fc1970a4d275631585f9075a010451f45a181d603bc3d044b3808613d41d5411f88e2047c06889f515e1083615e8471023e168406841b38a92083208dc511023612cc24e80550da22f9c4ea827303660d52670c1e10ddd337e0a580d0999333243634cdd860a21e266dc2dd0fcd33662788c6a97e70f341e983bb17e6017266bc60704a931ae009801d18d5334e30389c699a313d4009406381de018c0db813c88eb100423a4ccf8da22632664c519013932ae28a86ca99371ffc63fc35f131131ee60986aa98ef2a1c41049bf83e626fa635c01b0fd531a60db809c98ab004c00d801d0f252b761198adc98a320e42fb83a8836706cc5464c258caa302e05d8656980318142b346fd8dfa06b2106c20d0b052fee2d785c107812fde0fc83b318fd17c61898311198a1aac41185f11085274625789d097cf1b44361487b8b0e21ec2bf4be38b3a0f325e6c62d0a8e161a5dec5f7113d2e6e1898b9189de201257bcaf7171f0c4c182880697030c144334b6f91122cde182886e963b139427a8b2095ef218c186880895eb0b7444a4ad985722adc44e86eb15860bfc149880d029a07c444f860712b52afe12b895e85d704a41754aa381fe2bd2543c4e509ea227a531c5f30acd28f616e8856946b1aac41285f71981282e27883a891a3282c48e859b11a1285e1a782b905b5282e2ce85971199281e27884e309b5276607b848893a712bc29949d1877a31424e3c013003600743cc43a98036004c00e882c874f0ea41d38401003600741be49a380360074009879693033314271889e92df189c5b74955803a1e224a4c2b90cf523d644985ef172123c6189826e91d323e4472c4ef1029238648c84ef104523762fb88d989ca2292462c1730265)))) (q (q (ReplayFast.packedGroup 6 0x44e031831302261f7c40a842f01fe03940d38a5d10220a145588bc70a5a149c4b08483004e116c33180a7079613e41f7880f12be277c30e835c82270c14188806306f22984142898302260b3419289e917d6131454381a70fe62c1c1e789db13761f92543c285174a2a1a4edc2a7174a1fe43b089da8227018c142830515fa1f9443781a714ba10bc0728cbd02252bf6031828515fa1f8c42981a714ba10bc5588bc71376009c5a881e110b12bf618882b913ce2bf441a834b130a0a4c03c8c2d89ea139445288a90bee094257ec2850622018c58389bb15fa30b40d38a5d085e0394089cab1178e14b4013896109062d445b881130796078438b8757073130b60318c23913a13d42728bef18d61fac5f2c5f704a708cc1294afd8fc220ec0d38a5d085e2ac45e38acb804e29a60f08b50937713d427289bb113a07dc302898d17de1ba43f585b503e60394515856893770c443f08d1f13262ac4374854303ba26ea531c69f09fa1aea1bcc37906ea228c51487e894c301243e0842f0f35260e34f84fd19e21aea0bec0f31305018e031889705c20c4c0be882293ab01b41cf804282fb225c1888305108621f444e817d0f2207c403f8a0f0ed3139467544b38c2630e20f5c1eb040a0892031c063096622343a8c31309e62062259c063111a340c03184b3111a33fc031888d05c23414036817d113a340441681f100fe283c021839f19ed12ce1708063111a0c4c1888305103220e4439817d113a3404416806703e207dc25946fb8a86298a2e5c5430be629ea2d0c18d0a4d10f62cd85ca80c70ba417085a100c613cc27184f108791ace2fb8233141e093c1498084887b2c0c404831715ee20a442585f70d561ba414a824f04a207ac0f88085087a1eca2d0c2e900c60b84189831109e6200c57b84e309e210c408785f70d561ba414a824f04a207ac0f88a690f2a10f6047808d06b62142135c4f307dd018e1748062814b079448e40639aba02941358889087a0c9446b88a30f820b8445c8769060a03fc0d0886f102a0c4441a817d00c510f647b8325060a21bc5f5831301fe205466f8bf300c722743d085a1001a019c0f8807f00c604f40c681af06ce027413b8c8484d710f46ae87af110a0294094826b066e0cd435984ff151633ca359c43d1aba0294135832f10c60cd418d82a70f5e21fc44281290d6620a43a880e7160e26ac2418b3508fa077401786630cce2fdc44781e1072215546b686fb0de61bbc16b87710e761cc411482010c32173a3a8cac110122b0c6b287b303e2019c40480ef00fe010c5078d69073e1152359c317111609ac44a81291a62223c0f2888b066a0cdc15387af110a33cc27c86b50d66275455582d7110603fc3a84a458a8617cc2b049d5960e222c15387af10fe1d840f28aab1106291437d86ef0eca1cc41db89d5040129160fe81cf112219b434583bd08b6126a3a8c49d0ea20ecc44889d58b1a2912135c7af110a04a445a88b904d613fc545810d0d7a098c679426b917203fc45a87af10fe04a4445826b105229844ea80e7160e26ac241802f1ad9275641482a70f5e21fc4048d6513aa223a530c1f9054e072c0fe8d6711222984441426b911622e407f88b5054e1ebc43f81291ac234c4441888f03ca1d844d580db061635b443181fd04d62242543c367159614b21e7c32509fe0f3c616443d887a28fe1708311150d0a162818a3e84bb0d9c296825d05092a1e5438840959709641424a618b6227e24edcd6d022207ec565443d9aba0c94170812913d210f46118311079e34d441b43cf864a34ec16c84ff0ed20f3c49d8c8b0d7a06a41da82631a922bf221ec48b1aba04a469a843c898b06a41b380ad0a5910f62458d5d17d603fc19289e905b20c4c15380a5025210f42628311107620ac182882704d620f40fe89d58ec22c1c6b6476181d22fc2262c48b13d207e41928beb05b2287c188882b100620f468f81fd0d52139427a8b07132635b464e80e9145510f61928d3b13d22fac21e8311107634cc415882f0b362efc55581e70ec110f618889d4879f0c9427f8be519161af44f7856f05a5029617089db014a2224182886f0626205444e817d0b421e8403381f100fe07dc0218a0f14c20e7c46c40a593b635740948cd5110a1ebc26288950f5e21fc442823f054e0b84094848b096e220c6b381dd17ee223c2cd838b146607840f38809177e002c3778d6d0e6a22e44f682d7066a2e1c4318201087a0f3c44e817d0b1e0f4c2b787b30bba029403f8649131e09525dfc0db177d35b637a871b12ae04425fbc6051aca20240738483070a1aac5fb85689acf225416580e710123594555888e9acb07cc27284f51ace2c0a543c313104210ac44e817d101a07c403f8a0f150d33566b28d5d064a276c0948c2319a935ae27289c699ab34d427f8cd49acf150c6b3898c9ad3019c0f880ef0965359e4dd86e89acb122c6ae89db025234d26b1c2c916b134ee21484270d79298603381f1096527de0f882248ec30c9416c895702221c5c38d87190dde1d840fd81fd07761be44fb8a609a6b27a45f58325047e34ec0e582d905922c1c4ab8483022200bc69a87169a7727a45f5832505b20a9c16580e901b62e945d1895719aa044427e87170e36332c0fd871103520d9c142852c97ef16d437449db93b622245f9c3111069) (q (ReplayFast.packedGroup 6 0x9746a4852113920d841b181b101fe297452b840710ee352c2838875054a1d8431e46fd810e1bf40c9c0e503251bf65fb831306360c941888d37172118f64a8864b19723202283c68d04160b6a203c613167619240538b6086f70dd41bd88af0b2e156a0c9c0871656021c6198bf70a42064a0ecc5d903b215320d6c013003a2db2043cbf7010e13bc5c7408797ee13bc5fb8d350626359c1888803010e16442cb881d1a96206a043c6fd17ee356c189831113d222e415388030a42021c13b828104f606b440d84ed09c207cc5f58aee835b07e4405879f102206b40ba810d0d761af440b86610c16184c31e881d0aae16141c5880e810f1bf45fb8d5b06260c44401880b102214841b38393080e20746a5881b1666021c2908407103a0e4c3cf8b9b0e4e1774324860b09da138467a8aee835b022438a87110e6a1e1438d85071a8a080400381cf022234e46a34087810e185c0d686b90c8a1ca434f8b9897370e4c393864a8dfb2fdc37e8b9a9acf13bc410439382d22d3433282d482e30e4c241416f82e205bc4f782d48073283c01c86b29abb0e442f28b7e8a0f184c2838b129a9716946ae46fd85c2352a203cd3b0c262c4c3248645185a1af434e869f080e02ac0b686fc9a970c4c3ef84ef17ed00fe22e803e806b0fcc01a4ccb81d2332a63ec59b18f9296e2d88a5a855b34ec6a54047808e0ab201ac08d006910e621484388e4f108c3934cf38dc233ca359c3f50d65075615d81d497670dec5d94d4389e6350a08dc6890235296e25b8a5a8ca716c43294a8d83822a32588c04d1621279e15c89e68933130424c4d1d80d634726b2c6891291282e2748a0a99571a1c6554a178d12285a5e6c685179906ce34681b29ac3153c53c43af88320eba6aec541137d356e5fb832506262e4418f8d5b05c21f926adc31306360c4417082b90fbe1f845618c8315822adc3f58c6b001a07c430386eb1a9f0a4c5124d3789de13b42708803156e2bba0c9ca570d76064c69b4d4981ca0d8c09745078d7a12cc332869f05aa12342834ac58b4a2b125cfc193166a2e7a619c1a3186534de35c86bb0c2e2d8269ac53117ed1dd63ba82009a63180c4c949558036004c4aa4d1f905e228469b4d018c0e2c82679c6ab198a17bc2708c6a8a631b7418983110a6133c62708aee890315442404ceb839a0802652c37506f6155a642c415076131ee49486e109c231ea636c5b50bf21e0c2af4a8d89862a32621c66f0bb530b61bb837b0ae1142603685bf0a112d066618b410d712fde356835f08ee044a4d8c02f09051de601e83ac8bf717ec32f47758ef21cd2106c68f04190e1e0a68ad505fd088e2e08afe8227044c444806304461dd4621425f84c215ca111cc43070e018c0898bf7185a1f9c44487af10fe22141768223101226c444781e103ce079416280e5166a11f42418cbd12a2198c33383910de61cec3b5860f0b9e097c11449b183ba0c6c52285b7062e20a46368605137e2b0420a89b11aa12fde0898c43070e2fdc4444c798c0e2c0a5fbc0630fce22340728b3503ba221423e8483197a258422d802f1116329422a8809033a0c5c09781350a5a28ec293882901fe05cc21f888309f21ad45fb89df12be223c448826118c530b6431832f18592dc663c8c84870f044c4448c43070e018c3bac7e7111a039459a8483197a00bc221819d19d62022221c4830a5a04d40538b710796110c02f87050ee933ae652845498db16dc63642238446077427a84e508aa291444781e51052283c5f7807f0f6529162db8a4499ab1d2418c4ca5805e0e140ee87af10fe22142e286fb111e251e0f0894688ab13d422a43878226223444480630fce310c0728b350f5e21fc442847d12c2116c331888b0d761ae458984f90a06185c3078891087214b40d28b73070e220c09880ff13bd321644980f50d5620a46a788f49887044c03187e715622222616c2e3108d309e1ca8ad296df316c0994af18dd60a6c4ad447580ae0892089c25d19f609740898c2715e20c6c192831f10a611d42cc4af184ba2dbc031825d184e13d43f98c4304ee22742728c2d17de2bc2621cc4311f130e60d38a3a984f09745f94be797ce18aa12ec25d02260c4c188830510721664611c81909ea139444e87c907522fbc60d81f107f9306e44e87c907522fbc507807f07f92fae2fb8233049d0e1e01380e508fa120c331845f0d72185c5ec838712bd2d4621f852c84bb09741888313064a044c5a88b5385c620125a8c11313060c142cc825d06362b0c19280e516a2227423a87c300fe29440ee8d5a88eb13d444e868305722adc17f814d08e92d46171882495fb0e44241425d93062bf45a88b2704b92d4602488b90f4d2c9e0728b5884bb0c4469d825c95fb0b8c0894a87966a2512530c4f509ca31aa4edc4f50d5613942f78c6a9377309c4b98bd90a72173a4c1c11300c60c142cc83110fc20c4c30ecc230fbd09760728b35034e2f1c142866304b9040602f810115c50ab633582ab055a32941e7c6ef0e02017a145c7ff1562240212ec25d0d71044e08988f900c61fdc182887301ca1f1c4558cbd15622f1c4b084830cc6117c017828b10ae27a45f581051836072c5a9428b83ba0c4441c831310321f243e388ab11be018c3fb82b913ce1bac04f8079051624440f086f30efa2c9c35d81930a0d) (ReplayFast.packedGroup 6 0x31445c0822317a617dc58e8a77138d2f4e4128a77106d2e060d384e5062203943558d1f170228ec5754b81932617cc5b6cd3309052b6644e8ac305fa0bfc1f8822f029234346514a23860a19f4188884113a70c4c41084f509ca22743ec889f17de2f941fe49838d9e2672499c0e512a22dfa2f8c0e5006a22e40818105054e09ec37c89ab0ec2194215dc689069e0aea2e5cae7161217bc48e42bd8dae113428889d284a7027c02f4035857a1aa401a863d06360c4c18883051046210c43e84f509ca2b0c56084db04a61e4216dc59b19710af631e80350be10aee15c892e806b18f401a803306361b3436384f906c60c142988cc70d56166455d8aad0a4e0ea210ac4150c062702103c5910ae500d607289610069016652c8a17040e0ae434489e719062f2c19486cb0d8a1b4428e403586c6039418d803506220c141f7883710e222745618799025e03fc02c885505722adc5e98c8319a5016618d8ac3113a1e6403f89ab03ba283c27a8d6a806b18f4072831b08ee04a4343803506c20c4c188830516f624cc5b08a5d025e0de459a8b6501fe306c02c89c9108a06c443c872f087e10ec19d886904ca098432285dd042a19dc15282bb057a0b2c4a88b8103ba21d41d28566842b0b6c10882190416085412788771446318c2ec89bf10e9016618d8c1b025e03fc5b0868715b20164402881f10062db450b82b915722adc1a58635103a084410a86cb195616444ba851915de177404e807d04a9016618d8c1b0d0e2b0c2728059054a0ae415f82cb0f8620940ee807f09ea2f7202cc31b025e03fc4c18ac305fa0bfc0a4805904ae099413081d50466172c5e5c2fd04660bfc0a48ac3142e2ae41088215013a256c30381ac8b972c843d48607013a357c6a741d5904a2db450b81d5107a0864134878f18c6172c41d405986360bfc5b28b61067601645e5498390ba20fc15c8aeb13060bfa60dc6870d9e2bb43634ad986361f6442f882110822b6433e4bd3942e08546514933806a2dec18d863d13ae03941908323012226ac52e8b35004e24cc2214bcb99062f2c499c93316a2257a5e5c83f15d6260a3e4c07f09ea004c18ec1f1141d00d618d863d13ae03943e388df0f920c74166831306220c1440c883910e62b0c4f3889d0dd62adc15c882d013e320c5b0812f03ee0ea419d80ff122200d4132826116da24546318912863b0c6c4eb80e510ae0c741898311103220e44d581dd173713d42728c1a926730d402d893297330d7c1754adf81be258218ec873063a215a397c6490a56182c3974a2588b62c7a499cadf0a1524be3628abb0e7b331435585d105351ca627a829a84db175c13686348537100414d46019266352c497429b803606b20c0c0890e7a1c443bf86f90e0604d459a81810a1608a461a800300bd0606388877f166a04d45ac850b0a5630d44af802908fe198c33381808123237c0d38b6480f7112c14d8728806b01ec22587c9113a0a6c04886011586289401a882c9707109c5a94b6d8572141a5b0c16b17052d4e2128ae39862236a4bcc4dd12f12ace3448ac913fa25e2194c5d704d105c6071817083df08b40f742038dc21aac66284ef0651076e10181da93d717bc577463d86262fdc1af863d09de2bda31ecbf703260c4431e8ae2930722740a4814b003e23960068d0f194518f631e84ef100518f614a8ab30c791de635c86bb04c62d82284c4190ef111262248d2087ef227441240f781ee0fdc18988e487ef03dc1fb850909de206a284c19307ee247407b831513d620ea1fbc0f709de03dc1898193135a0c4457183051006201c14a84ed0c7a260c0f883f707621422571c4ef103d28fe0038200935b03dc0c98cf30ff9260e067859b0716120c23d82c908f123c61c5859b18fa1e5e1648b7e8c7b13b45f584ef19e10fde277880e865317bc678425d802a00343f540f78d5a0d7c4c140cf81ee033c12e431f85a60b540ff81fd054509ae0ee8bea84bb03dc48086ad06be18f412e40f7863e0ca409486ad0b8209ac25a879708d22bfc2748c3d077a0fdc61d84f109c613cc3548c9f01ed0fde18f826b0f2e1ab42748c3d077a0ecc34083f7062626b447884f3103526b62798d2891e32b44432c4f310391e5e135831f0b820d7c5e58b6c84d726b4192832914ee09ac1718d350652214c47b83250a622d4c27f8c1e8db720f444e8bef0f2d16ee412889d17de1f0a1fbc6db0b750c7e1fb831f17ee23c218fc3f7063e13a4480431f87ee0c7a2d3cd5715c50fde194886507ee13a425586ad187a0f042d384f3033633fc2798313103e232651d880e87ef219451f83290a6211dc46486db05c6350c1fb8a7707dd232617188c91732242c53b885c919323244264b9984d61d440d384ff1869232653b88c8941b121c5064b918be622925b6c6ad02252d4e69a88f895c719ec160837e947f0c944d6c865062613cc5a948658d5a0d7c29881128f5714f42b847298c02197a236c6a108da27b2393c4ab0d0203220bec3a10b7226b40be8bd2819f0c4c067404180820df237ec1df12890ca619486ad06be28fc3ff463d8626359a30ec05d03c22b8a203c5fd18950ca6174830506220c4c3f2861d0fc10c9e15c8ab7190631aa026c04d009615d218fcc7b0327021c0c986fd010e1ab423b835f06360ca4193831f1a5e21943d5886b01ca))) (q (q (ReplayFast.packedGroup 6 0xe644c6893112361aac66285f71646268c31784e3124e108447e4ab9957223f2548c1e5197d1dce17280628d1f1be459789728843039c1cc892308fa116c24183951466233c4b089091aba2cd452b8b0711ce22cc3e787730ff612dc3478191033e2b2c5ec85230c921ae4321825b08411a3e1cc892311ce22cc3e7852d0a4e10fc27c850317b21ae4585885b0d1e2a423b9c0e708fa19ac52b8b07033a2ac454380911666183c3b986b8970307cc6004b75898234925a4c2e511212cbe0488b38961726ac6708b8695e302443a44ad985ca1fea565cbd914ae1ada564c20111691bf659a86fd1596185c5648b1695971914564c24114a11bf659a81950a062e1449b8135172e1aec4f7869d05962e7437e4ab9806a276617388908edf052417f43998ede27643b7839893b3207418b899d107925de34387bf19911dbe3b786e311211dbe290876e8733139427a83990d551dbe1898311103a20f427988fd17ee260c4934387907a1f4403f807901061b6c3f883868eab1c143c6461b8d4225da2d9c08f012e071a297c4ed09c232644d143cb889a12e42d9418f820a063c09742bd8a5e0af21ccc5ef13450a5e48986e509da1aac27085f71345083606f8135025e120c59a8a570a4e29241e580a7020a00a420283990eaa1dbc38586ed0a160cd430d411f8d0e1b1207ac11f01ea0832144c9d9112108f6144809d00f208f414b49d9819e01ec49344df89be2762559c6e30d55046608c813c950f165c0728ab103ce07844998391160e2a1a544cb71112904ee237849b0a1a14540314137827604dc25044198b72353201ec03d08320ec208bc471022e1282522c3ef0d55270e16b82d302e604424bdc38d1051169e2db897b1386169c2748a8892f725ec2a188bc92f727942f988bc8b4f0b8c42389c312f615042d386a913c9169e2a0867f16e2225c31d87b1142229141df84690b4e11b44314a458a8219fc5ff827104222912544c883112e22345b88891078230bc61e888a88db0cbc2364a2f8d422eba511c6dd0d9a272250bc0dd19590e362fb8c7881c7038c1c649d38616218a4e4c113112d26b611f898f194526065e1884692b7114432e494f89fe125246ec8c9062613cc3ef48c9935a1fca462c3df086619223d5c4e319b1066e171819a8e4f18343d546eb8d0a3282328c0df195918fe0678903006a200231ec0e501ba22242fdc4f3101117d6617888a8a0b0fcc1ff8608892711742f885050ed625143af810b0772124a2f8c45d13e6123c0858c6e8a631244247810d162110be2da85fa88570d8c0d543b582ea22e21d4c3b50b2a15d215dc16b118901ee03d812305761b3435585f70626043a183c6ab09c62baa15dc0350d9a33ec111c4f511ba1aaa0eac5f51511066e2558223148e2d241e085b70e4d048e091807a830307cc37d412393a610aa080c607177903d625483c080f701ec67240cd9892260203dc035062201662798834808f182c64440358c7a016418988e1034e18f402c83130622210c182887d10461f7406686eb11c201ec496842f0526027c07288bf11e61f6c01a836714ba011c4ad85dd0c0a17fc490892b0b2e2dfc16d827b197e28bc1ca8100808f039445f81dd03e60b2c490866b008e00a451440cd80f62e62048c1e70ca101ee02c863d00f60b8c430407b80b218f4189882309de24640d3803506ce016431e831310460c44421830510fa13d403d892101ea24ac45f88f30fb60a042f8407b913a13940fb8bef0f21016602c8b8f00b2033402c807b09de0c14439803506ce09ec49b80e518660244184410183c2040203dc30500b213bc4e4807b059a21cc43c80e50d9e04bc4c6887515622f1c4ab8acb14b901ee02c807b019b069c2778d0280f7016403d84ef060a00d41b3827b1866253c422409196ca17145cf852680f713bc02c80351192288c5bd809106ce01ec43c8307055e2ed416982590a62250203dc6cf0d5613942f783ef060e0c2202cc2bb0d120ae41a782ff00f601640cd80cd19c9016603d81a705760ae431e834f157204a4641805913ae0c4441c8ab70752181c56c407b8c7a0aec15c834f05fe2ae43448035024633941a58ab700f60334189881906ce10bc13b80ff142e141c108863515922acc0c2809d13fa214403e8cd6819b1b442768c610d8e21444bc407b86960ae41a782ff0d121b3c36384dd030a25e404e8851019a2cbc03d412385760d3c15c86890c7a320c091834b179603fc072812e824700d415d8af1025218f402c848b06220d3c4eb8ac314b21a2416682ed10721e8c41880e506ce30cc217827b01fe060450b817503f214ac31f81d480b30ae41a782ff02460162578c2bb05720d3c641863d15721a2458583ef16ea2adc27a8b8b156207745784b759906342436786c509ea18944c94b0b847e2c2a511cb75144528be59a8b7b0e161c340c086ff168a28bc58ec02700bd253e5bd803508ee04a404880e51172297445a89ab06f2041408181cb004e253a585cd090d9e1394355831107dd288e67c86aa919321743678c528a6300d426242eb839e072c2ac42bb86be0aec34982ea87df2bac58585ef107d0aee31e803508ee288c0198cc70d9a0c4c18883050a6219f415d88031032066c27b80f51576207c1a7880514ee0fbc11188c8857714c418886cd0d56331c01a84e50576) (ReplayFast.packedGroup 6 0x341a012c399054e00943e28399002e097407d800d002a20b4349804500a61e8426580e514ba04bc4d5802704c2149c27c80e50732015402787b50f7a01442968bc7090610cc053845b0cce0e144ef83df00de162418f86b505a215ca130c0e515da1f1400b800d002a1e44343805500a2300c252412b8d0e1b4c4cf4053804a1f1407d84a90f7211a40228017001a0054416812b0bba014c3ea85ef0bfa138c200412b804a1f1407d84a90f7211a41cc8017001a005441682cd012a024c045805500a228ec3ea84e309e6149c3ca815509f20c342528a810d561a1c4ee86e306b5014e02a8051186a13e4252868b0d0e01bc60c87dc808b005c12e82610256003400a882d034e1ec40ca81a5031a00943e2839901f61a4c029804f0f6a1ef402289ab03ba0aec3d084cb0892132436d87d50e5608941b482910e161e943ee82470df91cae1cc87b50f7a16c42dc806f0f9a1d8418f46db80a6013c2df829f04491326029804f0b121b6c112829f0fa911261cc801704ba26ac08180250f8a1ef4022800d002a0c6c168844909921be419a87910db61f5436c8cb68db7014c2cb85910f9a287c3e844c98b120774029804f0f6a011404887cd044a287c14f86da88930c6c1cc89ab004a1f1402987b50f7a011438587dd09920cd43e886f9143e1122385c6d306e2047c13b829f0522182c3ea87a5048e1912264c3c503ba0e643da87bd008a1f7419a87150df21d9404883b70f9a15d42dc89528577005c12e800d002a0aec41643cf848e192a130c017001a0054416825d07320b5416b82610d2603ec15d84ca84c3005c0068015105a09740d2819504c2069c01287c501f60f1425487a10f7a011438586ff0e221cac1cc8a6d02622c744d54025802e003400a8399105a097434980fb0916131c08380250e6e04ca012c017073209740128a7681c30ee43b18200804b005c12e8399020e1a4c07d848b0992131c0068015105a00942488501078a1ef40708261079e257c0d28d3c81c329941cc40258732005c0068015105a0f14083866b149e0b5c0708501004a069469e81328f07165c324402584c21ef4022870b0dfe1cdc0978133004a017a39bc017001a005415dc19d0ff503861cc866b149e041c16b826108c611943338017001a005441687830f220f1424584950e6e07f441e82bb15b60f3c0708130879f0e64012802713550aee3da804516c20aec01283ce907b06945b747a9941200bc2ab473784c20c6c1e2805500a61ed43de87d107721a143b2875f0e6e1ea431387d504022ffc0e587cd0b2e2cfc2ac47838732041c27f894f092219ac33182d7179e15bc30587d10b622fb207dc01701f60974049805500a21e0c3e2849d107a1a1c627483d80aa005c0068051002a25c425087a1103b116c5e34783811602540498783130a005c07d825d0732003400a882d142e1fee27987948f9f03845f847a98d0a024c36584d50a391e0e00b80fb1882097209bc105032a04ba07dc00d0f06005402780510f9e04f407d815701a6005c3d08129105a01543de80450f52258423e8a570f8a116c24e813709f21a1c29287dd01562fdc5a68c9103551f3e00b8015001a1e0c3d0882d00aa013c028818d0f52149c29680e709f210cc3ca849d03721f143d98a93070a0f743dc838b14761f343ea85b515420e1a3d4c05500a2258455285268f071dcc00b800d002a13cc3ca8313062e1ec43c784f109c61b4c65784008db701bc2c887d48c730c143d946258dc62672297c30d0f29112604887cc8843189420043998f520b741cc8017002a00343d98d07002e005400687b301160254049803509e626121ccc2e10f390e1e18887a480cb01944fb415d85ce1f62037c15d00de2d2218ec6c50d8e0c7453e835d85fa0c041608978863b006415f897905fd01be1ae806f09de244a0aec15d063a23f214bc6b904b628bc2e7873b04510a265288483166a2c1c0f3894682bb01bc48987fb006a22443728289124a057448d84ed09c2268c07282970d5620f42ee85ef15210a5e0378296863b01bc2748912858b17e43c1899708910a2634987fb05ce0a220aec06f0a5e244a09fc343155901be09f806f15b104fe03787fb0a422244031831106260c1441e881d10ee139427a83870db60c744d1406f88420e6449188e711661f3c4ec88650dbe249431c88fd1562120c0ee82c5070a01bc40e84e509ea268c2e286fb150e246a037c42113b218e447e8ab110ca07743548317033a20f442d813f02ba01bc3b6485b88422764432863911fa295c36989270f9e0e644918a49087e2cd40ce8937116604bc4ab8bd90d720c6c186887715620b144b088e714320c0442d8227041a0cd44a889ba8c7310844ec86d3124e21943548399124622cc3e784f309e2138c40e89a3062e0c340ce8c0d0b8a20f443b8a3b025e14b429389690466233c07f895709f2242457c84690952095c24f86391885108621086aa93b32b2c448442188362ae44d18421112200d427188fc8843106c55c89a309aa276449283991246239c43284e509c6207447e8317061a06745248ab114ba20f443b8a3b025e10fc013842112ae2afa55cc5dd13b224941cc88650bee17cc41e891b152324c4548409b867a026a4ecc9d9103a13cc55c49d986262762432c0dd01ca2192565c0350626219643288fc8843)) (q (ReplayFast.packedGroup 6 0x16ac41c872b051224422d5c905099203944d581e5048e24444608421011616ac0b144138f8e22ac41c83190e561d24048891088232c4c35c86bb05a6185c5ad81cb0ee90dbe3098a1d0ae6254c4884219846a245c43287f7054e0b342cc888d16ba25fc1b781f905a60b5c661831b01fe041c439890504321644309835b1a5615dc17e84f9076619cc59e421990ca1fdc1538235122e23e40fc82d7020e040c16980e5135616644468b5d12fe1f1c45588df043210444608951048e24443958838882303944d581dd054e2d7437187c71156237c46585ab119e24442cb87611266079458583851072027c1ef841108b2104c3b648cf8d52168a460c0e5046a245c4d581dd11e22444459ca2b0e150dbe47c87f701ca245c4d581dd054e22345ae897f0f8e22ac46f836f044a22c421083c31222232c4a882da9163162447c87f701ca26ac0ee82a70f8e22ac46f8613112221cc4568839116217744a88255122216e45cd88cb009e132c20e8c4d08fa120c27b890508b60e1426a8ac7093522c63098589054e03943e388ab11be191432180ad1162244429b8761127a0c7c19b873e91631f1c46f85b911962c1c59a8483078e2952456c24704821912432c59910c922463098a2e90cb0b94446482d90ca20e22ccc8f90b322fdc48c83130622206427a88911a0620e444e82c1105a13940098c510d2122465fb831110720c4c40c89190a5e340c35484e50d221ca22ccc8f917ee2ddc2cc8911192a20e468183131845166668281f3062620645cd8d02846b08d447c8599006a0ba43fb487b8616263441c42358d2608d40678ae9141632bc41c887789e6219618b88188b330b9c44642359182219446082350b320c2c41c4235806624642798865046a219e1a1831c846b08d444648658d5617dc505423592320ba43fb869300f508c634982e705d2224c3fe80cf00f624aa0edc2bf046a076a00cc019046222740c1485b88d2132433d481385ca1ff23f8c4f109c62e2a006c00d12ed0af600682bc847b003411e47dd801a31a2236c00d08d901060068040835b00340d6417d801a05f20dec00d0379170e00685c28fb3003445647d5801a2b521bec00d06f90e0e006838287f700341fd47d1801a269a1fec00d07f90e06006838087e300341f847cd801a204a1aac00d06a91f1600687f08f7f00343df428f801a0a3a3a7c00d0e9d19660068658813b003404e4357801a0d5a095c8ff112604ac40f83430da62ab420d84e5171504ae449815702561f14485412b8da60d0c343812b063a145457547c585ca2b7c3fe43f7908a0fdc40247bd809228123dcc847100a323442e47b78a062d3429347b58952126a3d8c0dd180d080e00687ad0fd60d7c1fe86ad00c61ec41af87ad0fd61ab403187a10326007c18982028f5b0d7c3d647b18a42282a3d6c7b3062600343d980350f420ff408747a58b7e114462c479d88920f0410581c28ad722c425040f58ad603d20ecc56b03b109b62b5826c80df2b1403746eb8dd601ba3c8c56b1645085610a806e8ecf25b40374763948e01ba39bcb4100dd141e283806e8e57352c037470b937a01ba0f5c1eb00dd1bf65f3806e890b121403746db93a201ba348cadd00dd1a365e6806e8d1725bc03741b3836601ba342ca5b00dd19fe43d806e8ca7194c03742c7858e01ba31cc9df00dd18d653a806e8b0b1614037463397fe01ba316c7ad00dd18ae566806e84e309c40374629938201ba251c4a300dd084e109806e8c4f18ac037462398ba01ba2e1c76700dd16c6594806e8b5f268403745ad978a01ba2d5cbc100dd16a6596806e8b47168c03745a594ce01ba2cfcb1500dd09d613a806e8b0f258c0374583942601ba2c0c9f900dd15fe50f806e8afb26d40374209841201ba2bdc57b00dd0816102806e877b0ef403745798c5201ba2a6c63300dd1526316806e8a8f188c03745418a9201ba105c20b00dd14be342806e89931a2c03744bd8cfe01ba224c5ab00dd10862d2806e880316bc03743c38b6201ba1e0c68d00dd0e662d6806e870f16a4037435b8ad61eda15dc56b0c69083e2b5820e84c3161c037425d8b0201ba10dc57f00dd070e2c1806e82c715f403741618ad624c20aec62700dd03ee2bc806e812b15ac2a640938a8e01ba045c54100dd01562b583c280a715ac2e1404f8ad60f02012c59f00dd005e2b58690802b0d0c08f400d804a00343ee80cf009e1ec2006c0250fb2005c0068015009e1ecc03d82e90f39013e0ae802580a6009400b800d002a341a012c055073200940458017001a00543d880530f2a013c18b89ab0f1e07742768085141e1384200405185220dc2027c0d3012a024c045804f00a2039c06e89850f3a12f40e14055802e003400a88670a5e014e277802580a6005c00a800d004a0c4c3d9402580a6005c0068015004a1e52022c1610601009600b800d002a1ecc1c38025008a018c04a80930116139427a84010bee01545408a0f0466058c65a83010cee176c36086aa80ab005c00a800d0c7101160128017001a00543d98063008a1e840ee821b043a0c44272878f03e61f3455587b900aa17fc367865f0cae103c2104055804a03ec25b87c5002e003400a80450f42022c02a804f15260e1454e83de814f0db417e4045808a014e1728024808b005c00a800d0f66005c006801509e6) (ReplayFast.packedGroup 6 0x146a04dc533013507060e0809a8973138404d44a7894e026a257c4af0135114e261809a889f114c04d444d889e026a214c44d0135109e289809a884b143c04d44238a22026a20dc4ed013506ee0dd809a879713bc04d434d8dce026a15ec6e101350a26368809a850b12ec04d41bf837e026a0dac6dd013506ce372809a835b025c04687cc8237106c602403b8d9e1b8401d40cb81960a14461811b038a06cc0da88d7051206b42f985a303ba2ac415e428989c213120e2c6030b5106d604583c30b060e8450884f109c607b4144801b0f0106ce44280cb02361cac21441ad803a006c009878082371314065828511860f0c2138425023606d4442834d1696213c33186a10782082c247886b11b60ae41de84af058e16b428681b301261e0432981ac836b0a144618427084a06d425784b911b630c446b41b5850a230c0da84ef10221b9406583c3062e0c34418886b0522014432c806b089e02f41f284e9007906d60da81c50e9e06fc4088317061a20c4435822f0cb20e9e17e830105822852163c4c9077a070a08dc4e911ae109c21282c715c60a1446184e911ae221401a87ef00da130c47986d1019614bc1e183bd0d0a14444eb811b027616944cd839f151a1f1443642c7850a230c27488d711e61b44065842705ca2d4c16e86da857b0b943f7428581960e9c46b828511de108c21282bd0b3a0f341c588e301160e145d2809b17020b1a1d3cba5071b13a404d42c583e601ba15ecba501360f1406588eb08920af4479815d0dae250c34583bf04ba0824311809c857b23ac5d2809b16ae0af4442834d109e0b843f7803505890af614288ef01962e9404d8449084a108c10c82bd11c6166c1e6838b058b13a446b42bd853e0b1463684e1074d0a1617487ef0d260b9c14240cb819623bc17480cb11de0b9c3f780cb050b2214067807b11e5032e06584c481db130407640cb819614dc471828511e60af46678830858f20c415ec31707190a1606586611695032e14288e30b1a032a142c28511d6164406542858b6a032c2ca88c3050a1ab415e83cb0ee50af63f783d9110a0b1c01d42858b6a23cc26283cb0fde0a1446b803517060af444244c5974a026a214c31110610f2e1e582e511090f2e189838d89de20421a6c3251a750b1e01a88d7050b139c1d083cb097217b402a846909d6137a065c425085215c2031c5f70d2100ee065803b019e018c31f831309e6208a13ec5f51105044e197873681eb2c44539403b939200ec18b85fa80772724279803a816b1a0c3408981111500ee41489c915ee00ec271838c80772724065889509e2138c45e884b016a2fac128803b010a023c04680f505820afc3d940f5946e0bf205ac0cb112a272403186ab0d32138c278884b117a1f9c40480dd016a0b2c4d582a5108e0bf41a68286816b212c0ee8a0f016a226c0428039001e122433c81828197018c04d869301ea1f9c44b89c909e213cc27188bd0c7a202457b8317033a20a44bd896910961aac44586e9058e032c42389ab03ba0a545f540f58b6634442d9809b0b56069c5b28b7b006a1a4c0898ce506220c4c57b84e3021e10c44b482850bee205c35586e90c760b1c065827d13d20c940ff8367098a2502065c2b9030632d406580f48b6716ac01a85b30de313cc48145b389e6044a2d5c06311ba2002143c293050e02722ccc6610ab1104e3058260847316e4510417d84720ff2076c3a100da05f45ba81ed03ea01543e8846901da1222208c54507050d66045867a822f0ef408b435582ba1b0a14bc27b06420d9a0f5c4a90af9026e04d883910ee07aa144c5f3084218a2133c5f3193d086622486e3053e17bc2a38656813707ac10c809b1415094e19a861714de22d20ccc13502620664151423d998627b4100810316bd026e446829109e6206411e823317d6026c0ee885713560374209423d89e608f440c42198ea207aa0ecca5903b235920f5c21903d61aac446831306222064129883884430574224822084a717dc3038cf684431b143618657184a062c3e2826706aa0d620f5c41311f208640f58221147908f61868872844303941104121824205ee0c3817b06e108d632c82fe84430a7c3e388ab11be26ac0ee894b1222079441c85ff049e0a242418a57044e14e41c58555153e232a0f5c235122e104c10c88f9122a088442b829704a60c6c1a487bf068e0d0c439809f06ae0a9c07287c71156237c185830d10f620e440c89110b2e24cc4d587610716077418f88cb047a0f0c03581ea852f215c48b891901ca26ac0ee87c71156237c2418385052e24444c686fb082220b214bcbc70cce039452b8b0713560a9c2cb81e512a2078414480910c1e0a5c599425381ca094c4b0890484a704a4343811f0d8e14641ab825306e218c420885b284a70a9c07287c71156237c1b8818d037a206418b8839182224444a889ab0ec2297409788f103c2041c08189050dde0034380825284430d7c110441385ca1fda208c4f519ed0dbe15480e901ce036c57986f105e908662cc821910ae088616e888c843308d448b88650fee23e40728599111a2d744bf82a71356077410c80570262297408281070206295c208832f066a0b44209859106de0884458441381ca295c4d587c711be16ac35b8b5b0efe1c446548199048e104a2d5c0e50f8e22ac46f860b0c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x332c4b0488d927a07fc1908ccc910b255c43dc32305a907be1538a65116a05cc290851d0e721bbc04881ee8ddb06a45a8468b907a18640c988430f16210441287a3105e1aac1448cb1100613d427289930b8a28ec0cb8c8f087616740c983650c920d8c45a82630a42168c3458ccb0d2b1e340fe86208c3320fc41e8477006a186407b88430d9e1aac189880309ca0fba30cc83f1ac200ec35545c7820a05bc28181788adf00d407b40c19a8a148c2e3847d0182044221ec5490d9510d60c286ec80b7098c2cd843d086a0f4c1e6805b0ade25620a1ccc304c627b408182af0f9e2ed44d581cb0286186411e42b385661a52439c64510e6190a43bc2b31771210616e8840807b00f41f2481988d212a440c4873815a1b6a435c6d3125d21963698cc490af00ec6a1484f83f22b3c105484190520b8427b883d906a0c4c2798802907309b417e44e9878613a2418c4fd0d3e303464880ab0f6e06aa416cb070b8a20ac3d180e515622cd424181dd070a1bec41d8afd0122147a40cc3bd0afa2594408c18909891fde18688268fdf1aac27287c98be634c22d8c45d09fe16c23c5c84105ce0ba441487e1019e01ec42146b18126176a091c2e10ffe048c57a41c18eee064c0e046638eee0f2a30fc879061a207a2b6c4d509851136188856c838300d423b80f70a9e0c4453c86aa81370704226809a8adb3374189881f0ada20fc44e81f709ea13945f7801e8adb0c1443c883f0626207c44e84f311fe00d43fe80f71256125400f84e50f9112560758ac30f8a0d441a981b7152d11960f880ef00fe13944ea8012879307e407f8a64810f022404387df020e22e419b83350792139a1fcc3f90b490d361a68cb68793041c22e8a2901ca2a144d58131025e00bc1e480a30a35021e094808705ca2024672881f0076263440f803b01ee0c441838802810f02242738129010e273a1e3c15106010c96232810b09210b663af851e82b730c454983c70a49055661880ab162103f600d801d02a9022627f82d9064a15b407e83350d5a02243498811092a056c40484f30b8e222224ac89303ca1f1c414408989fe0b6418d8325011203f417284948b8f02ac22e847b154e14c224ac7e7092a1ff207ec56d05b20cd419b84ff015603f22d0c66d02161b8224ac6e3053e16841b8423983ea08e2055c0ab0a4d056e0ad89aa859f07e41688c1d04b903f627f8ce7091633bc4ae8b110a6229cc07e860f15f21492044c4ff020e12541d982d9059e0b5c0fc856d0922198c5e7860b04ba0cd419b8ce7107a02243c587351622199c10081cb17fa162430f85c70ab21084224891c8adb0b6427f856d020e0b3c248849505ae198c2b78bce859f19ac16784908adb1fbc3fb845d0d5a1a4c16c832509fe27cc64582cf05a215b4358858d1022204c37182e512961fe2408c7771126252c447456d8cc215b45e747f785b213fc3fb47ef85b20c9427f87ef0fef16f42c882d11a551fbe34986ad0fde0b943f987fd0dc61aac2f787aa8fdf1ddc444843989e60c1c67e880885b313fc24582d919de24e44e586bd13de0434331869f0d3a0b4c24782630ade10e429240ab815614923e6cc8f07191f1e01d899c8ee71dcc01d898c8f6b0e443724781995e281a3bdc03b18921da23bbc03b09bd1dd632482430c851dce4c6877189be0e323a8c3f50ea11c8e25c84da89a30d5c14e81490469084e224820b042510361f1840d07c1050e35082af15e61bcc5d6872309a20c340a145958b2a32223b6c4b9083622923b5c09f063d1d461ff84e0877f0efc0b1422b84561cec3998cea8e9f17f46a0473f829a2fcc39bcb370e6e227416084f50f4201fc0f88a0f11b11cde65a84e509ea22920bec31b065e21bc6418ac305fa05f44524715837e0dc2275c5bf09d51c4603582248e1b1a4c44480cf12061b34444831106261be641a822310291bde25c841b04051bb626e84c48b6f039c24143558a5e0d520aac1550306025c63944ed899211a4276440997aa017a038c5f71a01008e011840900e106d614281b50d3506662db81990c0a33f2374c693131116de0cc85f308ab115440441998b6e06642d38a0d1179066628886aa8197032c0cc420d81960832347c0cb0d1d124e06584928dcf032c59f416b819605aa372c0cb12890c7e065831e8dc3032c5d941ab819606aa01fc0cb007d1b7606589508db7032c39f46d781962f6a368c0cb18e11a660658c288d23032c5c4433981960ce2345c0cb16e51a0e0658b928ca7032c58b463f81962d3a2fdc0cb170d17b606589728b6b032c5b445b381962d121f6c0cb07d916b606586ec8b57032c37b45a981961dda2d2c0cb0ee1168e06587148a67032c388452181961c32044c0cb0111147e065876a8a3b032c37c42a381960a8a19dc0cb0675146e065895e8a272af448045118dbe288a287c43b0c26306412186488a1b21bc429889111fd080e581801b003a004c10144f78fc200d441442798c2a09e432444ef81961df43bd875f0eee0edc39344ed877a1ed2275c4290cbd13a62a08205058d10ae1f183e1081a004a106c19d041905ae0b5842a872705ac1c94117896e045a273c38d11d100ee371803a8997148426544c78a42131a0e3c521038d138629084f689bf148437444578a42115a22cc52108b11316290851e8987148428e44bb8a42) (q (ReplayFast.packedGroup 6 0x154c21f82530a39060e00684a9106a12dc3f0814589ea20b42728992814f1d84072869703c22cd465e8afd0dc9003605386ab0bba1e2c0cf88350916003440185290fc205140c185370b1a15640ee8557072a0e4406f81e108fa210441280df078a00ac41587a317be00fc0fc81ff107e263c06585bf08e9060e24580a7033e20d400688030a521f840a2854f005620a442084c9077a0f0c1868827030615f42b5896b001e0b0411a806b1335060e33c846f08e21eec0c141459082209441587a31076083426e411f81261aac6628608801b210441282a70a521f8408f894d0019047e0cf8835014e03944208825054e00ac3f7883b02ae20ac3d1811f10860cbc19b83190e921d1438f82cb166a051451c8090823f0c6c4208825014e00ac41487ef1076067c41a80e50d0e0ac4363811f0a32182c1ab8371031a06f4097862d05a22b3a006c19f106a14a43f080a710822094153802b10521fbc41d815710561e8c006818d037e06f445c849b04ae210c34383470d2e1b1c0f381e109f20a8c62d8a5c801b14a43f08841104a029c01588290fde20ec0cf8835054e055c41587a30936210c34b81e705a607e429c831f013e1efc006828d06e114e61e185808937039415382d50f9e0b2c57e8b350206078404886e50e921a7418c86bb02861ae20cfc4f308d2200c0cf86770ce60c34413838d1aaa0b043c784990fc203740ce8be0833f200c3fb80a7005620a43c58841104a1aac66284e307de264c2e885d318be005442d831b093a210a053c02b1052029c3698842814f00ac41480a70dc620fa053c0a7104e184405388270d421a2c42088250992044c4f686750b85029e34586ad0b8e067c05383bd099211c40a9857d1022126a053c529077a13240158829108215ac33a8679058e18ac19480a68a5300ac4c5419f908220943c5819f093b164430c419f8f16164430985c705da1a2c24583c5005620a4420882510561e8c18d8337066a199441d85390ae20ecc1db849d0eba1d9427c87470b460c6421f819f0a5114e63c585910c26199c29a802b0f4621cc2ee855f13ca0e1423d8834893b325c29c849c8ccb1644309866515a11a2e2e3848b078a00ac420882510561e8c2c485b9078620ec3098537127a186456883370ccb0edc439875f0bbe17943738b8d0d3e2cea30cc6131626199425982d515461af2308c841112220922e3c02b036620a22e1c0ff0af914e617f82e512d50ac6015882905621e2a298c195066e171a27bc54f16d91376015882903661ce435544c3805620a441f86e314890646271819087d713741b2c18509850ac62c685970b8620fa0c8c4c9103105560cf81910db5026e04d87c480eb16444ba402b82aa00ac3e4831309ca200a018c1f904d222d418d8300805720f43c5872f02aa177430c8193006a20ec2cb8a03006231f416d858f15060e2c21d802b04f62edc1e986430c421d5402e40318062100c39781550bba18643c5883b0b2e280c4208825107a20ac3d1807507d614e41b286450562173430888770d1d0d9641d883d0f1618642cb81550bba01d45db8395167220bc3978a03108220941af84f710561e8c13d82a703c20d94377836105aa042c084868b0b46344c39343658c3209ec03a882f02aa00c420b872f0bba1e2c41d8597140620f41af84f7108220943d1875d0a4224ec41b83b70e4e1a1203ac1550062100c39785dd0c321e2c41d8597140620f44208825060a20ac3d1807504f60a9c3b083650a6222142904531854e16a4293845f166a133c06d8ccb0cda073c0f740758062100c39781550bba18643c5883b0b2e280c41e8193060a2104412882b0f461914153876105620c9429085a300ea1d943c686eb0c410c9619089f48563065c191836680eb098c15385a9166a221466585a30d2900c63c58619107618ec0aa8505107a1cbc4208825060a17740c9884310561e8c4c985c50ba2174c0188075106e1a340fc82b1105e0ace1e1862a8563165c5018c7d05b62a0c01582b304f607ba03ac07502bf0e2c5494075952611742cb8a0307220e5403a8297064209ec322864b04c6148c16982b10be101d65d885308063171439781550bba18643c58597140620f4420882510561e8c2c7888d141214dc0ee87a90aae0e141c88031106e24ec5d8851d064a0242018c82f1082209430c888d0e5e05542ee8a0310561e8c24580310aea0edc3ae876517ae168c19182d2806320f430c819310861a1c0aa85d10baa1cbc18288270c760d7c27b81f9166201b4189880319be1e3c077804300ea1f1422c83010d96057c018468d8f1620ec2cb868d07660ef44178d33188d1ce625c87c882ab0554397c3130796200a375c53714ca15d463183b70c1a042c0f7468b908220945df810b070a1a1441b42818c162ea2116c09f050206a421f87c50e5d055641e8841104a0c4c401868b078a18640c988430f46139427a86ed132608b404985490dd60a9c4428035116a0c84299871b02a91bae0fc86ea82ab14bc58382a7116a270c18d815509f210f2116c841104a1e2c153883d110a0c4c40184e509ea264c2e286190dda2c1c18288270d1600d441587a30b22223429085330e721c6c11688ab06362b0c45881c9000607f429f81d10f1e07bc0ee8419107522c658386ef199626c44d548ab960e22d445c81fd0222) (ReplayFast.packedGroup 6 0x298c27c860f117222d407f84a507660f341c4838f0b5226cc3988a3e84ff140c35683270fc606f4234832f0d4212a453f4261848a003419385030c4a1ff43f1832f0d421ae4307860b06660cc430d8b130fe61ab40de879b0fd222e445a80ff03f209fc33a845b04c20ad41de836f0e961fb213fc61b09f20cbc3508b130d2629fc31c84ca848b0c9c3f185030f361fa415687f3048a0f543fe4245865e179c2cb827f072210dc20582450ab90f5628186ad064e1f8c0de86e313b633141ea846f09c10f5628186ad064e1f8c0de86e3198a138426a8afb0d26140c26583270fc60cbc35086ad037a27b435c80ff0c160f5c25283d512f90ab611f835f08ee04b42be427f8bce165c198833314c60ab413f86528827330c35c81f90825160665787aa8aff23743f3432799b60c143f28311001a2374400834f15820c4c3ef89e715860c9c3f5860711c915f618787de8a0715f414481b31002140c3f34493854e165c3b08b391a7228242ac853b092515f61e5857d0fbe32bc18b800c8afb12e420d8c6a8aef0e1c3154503871a232218ec32b03f622d207ec9e106861b4c432831d155a19cc4ee84e301f90f1e11f847706be04b41858317100e201440b87df054e022408382d510460c6c4f086d3155a043a1a0c311112d05e61a083c682df140c19b895702de0e4c0bc456b8c4e354c37e447388e6154e06980d08a830074009801b06fd14e601a87f8896b243c490857f11a90f262a08382873312d41de83990afa0f240e145298d261a0401980cf111507ce0f9800c8a03106c1e58aee88db140468d42f5992202ac290429985320032115c35105f9026e04d86c680b7016c1738820818b14dc1c58391007d016e40d82dd100a016c41182e50fbe1b4c157880b0f3e0c2c3e7800d0522073440a869703ba03140a2818d101e0dc418d87bf05a6027c0fc831f07861c42062c5970d2e0784072879f10161b743e780c514ba04bc08186ef0e02319a0e6ccaf021d0316405879f028a205451d838c80b7016c16e8805010e205c19782af163628bc30582e50fbe0b4c0fc8585101e07340628814839b11a423640c590161e7c0a2405b85ba201419780870d420abc02d889113da22d430d8333066228bc18584fd0c1e031417a81cd0455016e0438817065e1a84157880b0f3e2c4c29889ed05a6186c517810303f2182c3078585101e016c1c5838f071226ca286c30d19c5118e231866d099e23b2261c4fd184106a60cb81a90a41129e23d846108be1b9212fc26504bd0886311852f02ba112411083570cad11b6253846c8967319402e44af9816115a202c26305450e5e16e884c850309fc50040598b2e01620dec80102fb02243fa412d89e604b442b88fe825b222409687c1114600340be84af11f607942f384b309860b7448088530b2e06f44d582530aba1564016853b05ca1fcc06a86ef072e1cc420282010c9622d413f85fa837b12bc47d8597001a179c481852f0c5a06f4185886f06861b141408370896712bc64a88fa82fb22240be88fb192a231c1e186df12021b4c48181b30b2e179c45181e500b215641c285350cd214ec16e82cb10a600b4044825311ee18ac16386850c1607e43f986430c8a299405682a282fb222436f89010da6240c0d988c702fa14a447b857f0422233a0bec6d31206184c36f89010b2213d40d9863b118e1f04451852905ba214c286853903fe14f42598571063614d456182390f420afc0be453d8c260edc3b2875f0a7a278c32280ad086e168c19b86988a7b17842f48b8d1842147a29cc6131a5622d42b9857709fa140c19a853d15f22e342f486428a53022427b44fb91ee0224429412d801a13cc44484c3025a13de16e8852825b240409686d30dc606cc48188ff09ea13da24dc2c9079f126c1e744f782ae228c3e084dd11f616741e2850f0842022c3548d2089bb167421d81e50bce32fc59c80590ab21664129864b07120e3c29d827f0da22c3c37786bb186a03540b5412d9202139427a88a5193223ec27284f5114a0f2c17287f3054e07942cd812d0a7609264b38558825b079416580d50f9e166c2e287c1114627343b2812d0dca1b5c2f5855c825b0794165859b0d56215c2ee88ff00b2092451d843b136e04b45dd44c385ce2222257c4f50d5613945c8449b848226aa16dc12310bd01660f2855c80571a84089400d801a00ac02c42b183661c520a2c6dd027d00ae01581450019060e59a86e4827f039416d400d827e20d4401800d005714a43f0400d801a20bc073802b1052060c27b8a4b107e29e45594183801a20bc26e8a2d107504fe401802b10522abc006882f071a292c27184c2801b003441b8841104a1e2c09f88350306022415841838306003441b813f106a0ac61e58a8b1005060e015882910861b4c09f88350f16003441b8841104a0a9c1e2882b0f46278466285dd03061fbc41d87610562258454982c901b60e442ac8a090dc214ec12bc4fb0be1060e01588291006138418684d909aa209c1a189dd0d8d04fe0068837005620a442088250f160e3404488430da627842798cc51006138c1868993027e209a006c00d095220d425b87e1095e122c01588291082209441587a30306200c1868827033e210c34386d310cd067e0ce80e5054e083455885310f9e07842418b35197a110c29686830de6))) (q (q (ReplayFast.packedGroup 6 0x19c0d68081082a0d821cfc0d300850aee36586c705761d44144435d802a20241888665103e064c41187c5012e08bc1d3411b823628220c2c01510120c44332881f0326208c3e28185013a08bc1ae418589f2005440480350fbe0c442e38665103e064c4118517030a146418082ff102e08cc160845d11da2bbc3ca880f06db0e7c0408067035a0d86691804282371c8c410858d054e1d84405879f0592078408d80c508f90c8e1b0832300ea290a19bc93d0ae622d430683230bd9046e29b858d16fe11fc2f2803e80a71b1433989dd05fa1aac66284d90baa2bba00ac015100e0c2c00a880700a6170c1ec8823103e2244071c2dd1009005600a836d00a60b744028477002a1b4c0d9882301c6203c19b86a902350cde15381dd0d2e0c7e17287de823716e408d841909c21f5454d40e380a60f6440f8613054e1c8c410859106be202c3cf843b0c9205bc51d80a905ca1f7c34b849b178e038c18f86db0cce097a00ac2dd100a0a9c391882100a60f6440f859109a60b943ef8015115a1a5a029c81b00a6207c37182e505ba1f7c375869703ca195a029c81b066e1b4c4118723104216340d98a1d03f218ec1af880b0f3e0b744028089048a0f141c58d2d0b1e10ec02981dd0bce0f4c1488474866f206c02d862f03ca0cda317c7231042102e4b38a08866f201c16e88050e46208417287df002a318c0fe858d0a6e24f41af880b0f3e18bc411872f054e1b7445c833708151cbe1af879f020a259c439462f8522201c16e880505ca1f7c1af880b0f3e2a540c680e503ce04bc18c81030e9900563058613104600543178817076e13e44f9472b84d62bba391c69305d20b9c3ef880900f6033c41147218622202238fc2dd0f711c765d88c310922255c588417582ea142a38ac03b0ef6208c18b865684270f0410946d58daa1a4c31d82e716e2033c688863b05ce2dc436a8693019e1dea375c35f054e1ee236bc4b90a010436086887a8dab0b9c31d8b710daa1ace1888656807b00f405e44618f4e0b743d7432d803a1aca157c2af12ae0cb206cc46101b211f2368c84710a600d43f145398a7223ea35ec3950189157659c855d0ab6179429d84a68d770a5445e46b38036004c3d687ea8b030a5468b45398a72223a11fc94d106500362c0800c81fb08fc07e4505847e1412096c23f0259047e11f811e806308fc0184699994e00320e6c1cd001901c6038800c892b1254006446588ca003234ac78100191a3639b800c8d171dcc00646658f8e003232bc99d0019018e031800c803300640064287850e0032162c2c500190196032800c8ca72ad400646358c6a0032316ccaf00191896312800c80a30144006462b94820032313cb81001910be217800c8c4735640064101820200320c0c1810019187e4c1800c83ab0754006422384460032300c6010019186665a800c8c23328c0064329847e0ca201cc03900191826395800c8c0f2fac00646058d6600320fbc1f7001917fe5f7800c8bef26fc00645e1913a00322e9c8a10019171e560800c82a708fc0a945c398220032134c23f04d1166e454800c8afb212c006453d90a20032226c23f14f9110e55b800c8697283c006430786960032158c9b9001901e603c800c80ef01dc006424b84960032119c23300190a562fb800c852708fc304407f80fe0032148c291001908ee11f823a84a30944006408381060032040c081001901f603e800c84d7181c006424f849e003212ac2550019098e2ff800c83e3181400641ad83e20032095c2930019035e14a800c814f035c53540a5889a224c40981ad089a24ac05380a511262d54095830701f908c618d876b0cb106b622680a7014a207c1188929116e1f4c44982dd10ba0a9c06e81ad033e23fc18b800d131e0b2c13587f0835b029440f81b30d5612e418b83ee8257224c09589e0833f02240cf414384e60aea053c61f014b029443c84fd0a7a1ff427988ff01ca0b7442e82a7116e1f4c18582cb014e24ac4f68cc3145e186c08181cb028626c40f440a789fa1b4c27e853d0ffa13cc47f82dd10ba0a9c45b87d309ea13945c585c51932029c48e40a589fa02940d68262814b13f429e87fd09e623fc07282dd10ba0a9c16581dd06be0db456186a909ea1394241857d17160e1400686fb0149098e27e853d0ffa13cc47f80e505ba217415382cb04c60ac41b8818d14ba009c221426381ca0a9c16588b70fa60c6c1a1865911720b4c495809f020a072c14684d10d72098c45886d089a3039452b428d94ae1de20d6c29106ae0a3426881ad057e31cc355457d913a26b400f453d85ca13f6226889289a7263400643e785d224b2117c22f00190ed6186844085eb098c13288b4849b05dc1da40ed8b7203b20acc24d0019050617088468187117c27e869f07ce1adc30b84d30f6e0bd459a847b17fa02ac293851d0eae1c84016815901861bcc5b38140881722b443943d78d3a2e9a1eac961166a11f46a2871b0e3214cc3be850b01550ede3ef8107102d0dbe22f8d450e3a16921b2ccc50e450ab60d986aa850722c4290427f873e3212130c9fd06ca1b2a122c5370c262b4449e84c3076e14f43b2875f0e861b9c3218645087e0a0a0dec5030d5a0c9c3f181bd0f361fa435082af065e0914006826108ee160423486e30ffa165c13f87ed08762c4c30d83310d72) (ReplayFast.packedGroup 6 0x99c12a88070c261644407889b06660cc421d809f0db6192201cc7210072005427340398072201400a881501ea026c3918af708d6028c0ec8776807300e4332881e8073005440a8039101218ec182880708d6028c08b84e702a21f7c09583c501361c8c41080f510361634404888d017e053c0d18b5082a300e400a881501361c8c41080f510362024182880708d618ec051811709ce04ac5fc8499070a0e6c27189a915de0774302414f90120a9c40b810d01ea206c3ef83b7034e1f3c28d8132817f04ac3cf809b0e46208407a881b0b1a20244058305100e22341538015102a1a1c254822d021e1224442854b070a0e8c28e8795135202fc048412b813620241538015102a203c027843b0256205c3438c390fbe1cb465d41398b461e12095c7231042203c04d80f510361634404888d002a205429b810d19d2118c04c872707121f345864039901203d404d8015102a034c18288070cca11ac051811703b220144d581dd0072043a08bc015102a1c8c3b840f58e4220245c780bd83e6005440a81f1110e1814087409b90120c4440480150e46026c051877709cd028e00a85810d55026e1828807002a2054031810e810311a40f5407d878601b427481170fa1005600a880500fa0054402803505c21f7a03ec2dd1011019639188210a5e13244118087102d014e12b86e4802b0054051805310360c4430440538146005423b854f062215bc41180530076098c11040538e462084051805305da0c4400a84770a9e15bc41180630a5e0a9c3b0880b0f3e207c2cb8171102e04340af809b051208b403281f9116a09c419080f480cb028c01a87df00a60c441538761002a11dc2a7856f1046018c40f8171102e057c407806515de0544135809b00da14bc31a808106361f1436088b902560d7403e84470cfe03fc1288795017a19d417c813901a1020605180350fbe014c18882a70ec2005423b854f0ade208c031881f02e2205c0af880f00ca2bbc0a8809b051214bc17f82610e462084051803500a61f7c188801508ee153c2b7882300c601945778403103e165c297809b051208b4153876102be203c03683c302e2205c22e863510161e7c305854d01021e540a78287013a089403e844703ba02f459c818d052e1c72040c06d035a02044ea822501a609dc1658b6b08fd054602980150c6a0b041b6879480cb1c8c41080530146207c2cb84770a9e15bc41180150a5e026c144822d006a1f7c1768311054e1d840af880f00da0f0c0318171102e043431a880b0f3e133413881f904920ecc6188a8509f203fc14686cb0a9a019418082ff0faa06b41128a9312c2092c1c2839e80cb05443ec828700ca0272146c0150a5e014c31a87c50d8204ac33f822500ca19d433b81dd0f2a1f642a982ca849314bc0e1825d0d820922138c8b514ca0c84085868f07d207ba124c3f300c614bc31a8d508137028c01a87df0e4620840298311054e1d840af880f00da00541e184770a9e15bc4118063103e05c440b85970a5e202c3cf809b045a09c4577828d157614bc18d87c5116a04ac0fc82250386077429a8248851b005429780530c6a0ecc6188a8509f203fc36186c70af61f14095822500ca07743ca87d50fb211cc1654271854e04342cb8403081e105458383df076630c4539868f064a061613d8c2b052d026e00a852f00a6114c04d84f9084a30c457783b30819057e029801508ee153c2b7882300c6207c0b8815f102d05c600a84770a9e15bc411852f006a014c3ef835f0e462084405879f02e2203c1c58bbf0dae0e2c2cb8035045a10ec555861d07a505c61e1806d096e0ef409d840d15dd028e40482e5014502c61c28684814f132405381f503da1e54160847106b1029e210808b0992207c39188210e1601bc1c285f304e20ecc1de880f08762f8a051c80900a602c415382ed10161e7c3ef80e50596028c40f86e307b20a7c1b8881b031a0794097831902062bc2051c053054e1c8c41087df01ca0b2c176880b0f3e05c440d81e50ec2051418c87490e06024408180a7025e028c02f417183ba005445940b1854e014c00a880b0f3e0c6c1a18659116a208c04f829d03f2061416581dd05ca1f7c082881f07b2112440d822503ca02c41318254820b22e408288b503960f5c1468a6309a22d1c35c817108090616072831e82371a8c4ff41138cc21a943da855a80a72e3c4048053103e201c185862480a7201c5c7880900a6038c41180150e462084043881709921a8402d808b0842044a029c01500a6207c02d830b0b85014e36783550d56331426a89ea802b005457b801510121c8c410880b0f3e0c44332881f0b22064c4118185013e014c18d834f100a223445a81fd057617740f8881b0b1e046a15dc2a70d560a24442828280a70614047809f002a20241888665103e064c41187231042164423b880b0f3e0d8440b805305120e9c15d86730d120bf44028227054e223449d852112c222c4164853f03fa0742029c6ab0f22014a1d3c477002a20241888665103e064c411818506c202342b6828886c3171c095808f0d0e0aec28a835d0f2a0b0429e847107ea01f4135867b04aa07cc04a435d825606b403b86070e5609520c2c35d030a005440480350fbe0c44332881f0326208c3e285c708ee027415d86730d0e277417e881702a2053c119879515de)) (q (ReplayFast.packedGroup 6 0xaec1658b350bba1544086833706460b5407f810b0f3212dc250410d8b2e1d4c1b9837d06fe1a141e18799038604340fc8270829f0dcc3a9812b07161e241ca859706fe053c59c888515b607bc0fe81f90786070a0c8c325111a09ec1e188c4829f053c0c8412d857e011416082e506221eca022c2e50796094c17481bb0492011427280ef09ea004c09682b902ae04a4423887f0f5e078c3558c9904ae177447a888f0062079426e8a090112220c44584b70495078e15c88470f5e0afc339867702ae00ec3bb889303c610f4365859104621134318830104720524441809d043e10ec51d809f049a09e40d542578ce6078c363425385d209244c3424b877a325a096c12d04930c440dd412d85ca0f2c02284e501de13d400982e909f204b4441821f098a10d43bb818b06021754355421f8d5a078c1248bfd16a904b602284e501de13d40098067037619dc11c888f025a12dc09e8189098a078c10f8249955a1aaa10fc6ad0d7e2d5464a82b2825b04b427a801309f20fac25d888b0d5a078c18085d50bae1aac5aa8c9518620ecc2d741e38f8a0bdc64341bb80fe03bc022816505f633b40dcc287035a05620dbc579036d01160228cd0836f19cc33b82090892086a022c7dd046e19dc02285db0bde0a542f981e3036e06ec0dc82b90ce6055c09480a5041219fc10d84f30b0a100410f803101ee064c0e2887f0f5e223c26e8882843f1f1410f827483c71f7411b8677008a176c0db81b90ce6078c01887c517a21b3c2f98295014a0c44118cc95111d08860d6862283c71f7411b8677008a176c0dc812909e617cc14a85ef01ee223c64a8892808b1f7411b82730089064e4238853032621720e2c0cf112900de1ed83e304fe00da0dfc68510a901f625b806d0b7e128c26483bd00fa04ec215418f8f4a02720c3c4b9024f25ec35540f5849a0e4c61a40e384d63152065cae506060c040c38126817b1a4c0678883185e14a2018c0cb017a038c400803107cd038e01a80cb806232cc49640c5831e045c0658c650a3500c60df80e3054e031440080f50d2e079401a803112fe18b41b241bf924200c4062880101ea00d44bf84d3062e238207ac031071a240a018c715125603d42cb85910b3a248446a80311206160c0a881f2806303144008715125603d42ce88d50b2e24842c8808b0b12038c15380e5059607742b28609038a0e14037830b062e26642f9887d002a12d426d814d006103d6062880101c61c5449582a70fb606fc165813701ea077c0a883cf048e078c21f81170c7d03d607182a7018a200438a892b037e0b2c0ee88bf0fb603d400a830d0626285c43e88970522181c013820d140e240a013c2a70596067409a80270f62040c0f086ef14961c04296843f00bd03d607180c510021c5449581bf117e1f6c3788131124228ac07a4131826e0a9c16587cf028a1b740f0811703d60a8c28d813083d706946328a5c83b306946328134837f031440080e51206037404d4151862205420afc3a50d090316062815f062623820d1c5e1002905c625b807d899201f2062c171120603140d1835f02a1068e44b8315013503160b88903018a248434982e50d1505c606289210d2605c41c285b7002a068c172808682e303144908171002a03d40d1c2e5068103d60c08768818b1a4c062801505ca225c3bb80f483230a9c04888850a3904ae15387610b2e15740f087970bbe179425340c58256240c07182a7032202943b085970a9e22fc3ed80e71516120c62289ab08fa243c1c281e1018a1a120c8c77b002a05c6189815f85ca225a0a8c317025a0052095c69305ca04aa0a7c555022d04ae1a087770d2903f6189801481eb0c4435582950ed1038e071880105c22182071c86105ba225c01a80bd8626240c04dc4f30029021e33184d280cb039c59a405b8796005201cc1bf002b00e418f80390136206c00a87cf054e038a00ac015102a019402d838c80cb04a407e806501e9016e3918821017a207c09480fd0072026c02d88071036165c1af8015102a202c3cf831b06860cf432c8823100a027c043853107ae298c1538231116a22e440b80ff020611a40f5880f087602fc2f285ed03f61b9207ec0bd103e00e404d805b100e206c3918821002a2054405879f192a0b7440280fd071a208c1e384dd0322203a07ac0bd103e00e404d805b100e0c0411980151a2d019601c82dd0252005440a8065071a201405e881f0072026c02d880710361c8c4108015102a202c3cf80f5192a0f1c07e81911046137440740f5817a207c01c809b00b6201c15f82c10f2a0bec14881ad049e056420f84d90c0e2bba032c805017a207c01c809b00b6201c40d8015102a03d40328c9508620bf207ac01509ce00e407a886b1045045e17a864504b2096c45a40f5825225ac40280bd103e026c39188211036005440a86ad010e10d440b8469094a127c1d98ad1090902fe12986db0c9502f601c86e3002a205435585ef021d029e1f582fe814716fc4ad409b802a20540878015102a026c133880e8137026c05f8806813702f440f8015102a026c0518039071a03f4411895d0c26029c40b40bf8616026a05ec5f3156600e2051c015102a0e3439188210b3a10ec3ba409b802a205401c810f0a861c8c41085c31046134c371881f036607c41af879f03e60a4405e8627058a) (ReplayFast.packedGroup 6 0xc20cbc549006106161a8803082ef0d4c0184165869200c20aec3470061056e28a803082730d0c0184133868a00c2095c15d006104461a78030821f1b64018410d8d9e00c207ec6d3006103de366803081e314bc01840d78d0e00c2066c689006100fe333803e81831a041cc40bd866a1d0205ac59d14a502ae05e803280b3179c02c402980521022051c0b50065028615080a280330afc00c4087801218f203dc0d7085d01e636a80cc804702840114021804231d2031c6d51825015e2b78020809700844444049808a029200fc38d0d560a54086400986260054004801f0062033c34984f30069007e0048313002a0c4400f829504d613941964035804200d428180030ffd007e2798021006a140c00180490ffd00261898015060a0c44004808d00f2012c00f8233052a0a1c12840498d9a1aaa00fc313002a13941af80490626043c188830506260054025849509ca007c2f083cb09ea334400183830702302444f4009862600541828009009719f427980030795010e1448030801304a4189801506220d7c00f80090ca61f14279803105d2021c07b40098626005400f831106be00240a68149013a010c024c03109ea080a004c313002a007c188812906be0bfc3e2803105d2021c08780f680070c4400140058092012c53287a68007018c02b80210d260014001831306be01ec0558305001102ae2938197054e2e8401a82c906c611f445a88b91a8a072c458871680f7358c010406380ae0084349800500060c4c1af83050622002415389ab17422e8c01080db01d20a9c01a8527015614944428363116a22e403188b10e2e06a408881ff02b617c2031c1fb03fa147438c80c0800f2cd41658991184e147a001c021006a001c0014057804200d4003c2e1064d000e0108693000a0c14189835f0006001c052831100120a9c5d08ba30042093434980050626005403d84f509ca1bb4458852100ae16440d880630c12315203dc24d0b2e015c376828280af0bd40c24009802a211436883f7003e12543e1804309ca015c0388076800f00ec359400586be070401840038556002400281c900420c14189801506be1ab4188861f014a001c0e581cf059601ec12681fd03f604ac33680fd0b8a0fa42e685c90c12000c2cb81b111a214e424a84650f25000e001800501e2280c321851d08761d64685412b88be117428586ed027103f600284cf0e261bb429940f185560024002812b167211e41c886ed0cda133c2f6407b8c0201ec2ad8b3908f20e4433684cf0b561c4a003c35f06260054188861f014a0aac0e48305000e2114368807b003e125402181e10a761f0c02b81d100fe023411381b8800f1ab415580070012008418284f90626005401a824d116a29941b1893701fa14bc2c8853f01e215d4306848d06de04443368719099e1c3a07ec8b506361b2c30580f1087a13945308309003e1ca2078c53f040d01ee42c884509ca13d40fb85ba80ef02341438077035a0952033c60d0c2a2be202bc09d0f8a1dba010cb37004233ec0a885e103ee139427a85ff0f4100861888020808708bc115402191f600843f9805700f603f429b858d060a0c4c43780150bc21e840788067035a01fc676804313f609c203dc0210fe603f401087f300f60c1443783130c6a00543d080f100fe019c0d68ced008609c420b83aa81fb088c01883050626094c437407b844600c4182831310de005431a80f1092a1e8403f81ad044233b44ea87dd037205940a6859a80af24041af870c8043088c018807b11f6088c018861f00420f2c07e4021814a2cdc0d3802106260d9c00a82770bc2015c3d0807f035a0564315873f0b35015e0a5868c8043165c37681a70636171c02b802104f60a5c132831310a6191400a89e70bba2b0c13887a080af069c0bb852680430c6c176822311461f0419d8313054e00543e78ac30f4201fc01081e105920a8c09740218f820cec2cb8b391356035401088a30f820cec28e81ef13561bcc16880d30a7604cc2ad81ad00ae2d0a111c0fd0796033c34986ad06be03f43bb831104450a3611986b084ff11bc4a44275884600c2138c2870c21098617287f884b70b7442c4259895e195212bcc830029094e24a801484970ae419e8cc50ac509262728014846319c433a86a10825078e118856f027e220a022c4b90089053e224865e808b053c01881e3008a1bda118c88f0ade23ea116c38b07220e542da41e3857a312436a81e30836227a10fc38d0ed9078e20d81e305ca140c15e829f09d625541ec8501071a1db46498c5483c718ec1318b0903c6140c10f822d080e06460f282a7032108b62fe8013003a006c1bf83830f39087e31d8b0904c6177452f41e38bfa0e343a7801d0026006c1be837f0c762c2413185dd03ca31f4504895508520e1c22983da8377079423381918d2e05420a7c14f04c6011425c83170a01053e4f0814e821b12e4280876d151604320a7c41b008a12e458183130a0104b625c841b1605043625c841b138d011615e8c48803f0f2c16082bf008a007c174880c803f0b0415f804502ae007c3fd87a0803f0b0415f804507e20ff41fd801f00620b94101401f825a0b0415f804505721f0c33c8673054a19dc3a9837306fa0dfc176861f0c4e0b9400f87930f66165c095839107160e543c4822d00da06440a7800701b6)))) (q (q (ReplayFast.packedGroup 6 0x1f2c31d807503be047c0b0c3bd09920f0c0e18163041217440e7410785ca1fe40cd86ab115e1f2c0b08317052a09ac62a82dd09c6216408388fa82c308340b0825a841b23ec0a881cc82c31aac0bd81610c7607be12485ca82c30c2c43a82e50ff203940cd81b70d56177448e85051882241c06b89ab037a090430585d10446077c3238645052610cc2c48161082e0ef4163821707bd077e48e88cd11a22a0a0cdc19b038f0c5c02d41bd827206c20dbc2e7123d06a60178b35115e1f2c0ef8241048e0b743728859086e2d8c49b8647049a069417a863e834f107412a419b897218b420d8c54831f06a417e81b904da03c20a4c2350292027205bc12b0cba113c05b40f781ee1aaa0b2c17702c904ce0c2813282f71aac662829502f3092462a416582920bfa087c0090daa0714087888b008a02241098846821f128c2a383f5008a17bc01d844904b102de07880b7021d057e0d3835682bb09d40dc414f825606c2087c12b021e06c2099c22f05f904962388239070104860af8170823b0b040a582fe820f194410640fb89e21aac2718295040502de0b2815d0139025e1968b02811f033409981b8807b1b8c01b812b01e2070426a86e3006e04ac07881b102ca0a3c0ae809d007a0864009854100360f240e3403d8bfa112c32d401180220b0a01bc03d05ba02dc01b83bd029e011408e8248807b2acc13180b7006e0ef40a783ff03de1b8c4a58387008a1b5407d829f05ca131c0478677036e1f5415f8069011a025c26c809d060211441b5803c811f0ffc371838709b20a7c11a8303011e041c05040fb8dc619cc07d84d9153608d41b4819a812f09a4226821a811b0ffc04b823b02f100de0a786e3011a136412483c1099219cc0f780b712960e1c02286d505ca131c01b8451046a047624b811d01120c34422411d861a21c2046c121029e1b8c26a84d703de02dc4a58387008a1b5416e8209011a129408e809d1a3a0b94263411d8dc61aac13183ff04d209244a586d5008a05e41728217092e131c1f184330a5a06743fc81bd0fc9023614f811d011a05ec04e408d811a0b94092411d853e0fcc54784b7023904860a786e309aa135c35583f303de02dc4a58387008a1b5412e85790c9e193401b82dd05ca131c31c811d8242003c08e83b1031d053e1138221016e1b8c624814f0035089e05b86e31892053c00e4221816e1b8c1108c490026053e22285fd029d088e33b873c844302dc37186d507020ff41e4837f06fa20341f88221099215dc2bc879d0f4a0a7c0b8809d024212940c5817f06e10886110804483df02dc02286e300f2138c278809b0d5617bc00e8223138e022466083c1049607ba111c081044e13b2110c9c701121e7459040b78dc602dc32b41ef861a305a05bc0b703a711dc0a84025808a15ac2fc8025042a151c12c40b7816e2acc13181b5862e092205bc219016d053e2248a26816f1b8c05b81b512a902de37180b7114a1d3c0a740b78dc61bf431d80b70b96053c62a40b7808a1b8c36a81d3113e112414f8aab03ba079413182b104aa02dc22b41d38dc606d62fe814f836a0a64207814e836b0c5c0fd419b870e256a0ccc4b700a9041e194823b03a61c42064c9f10595030627c80ff0c71028e04c888a810f044441c808680d70f841ed806b08b1021e0888030808f06640258b71008e03040838087097e12ac13e40878146021c06081990096169c023810705c61ba45b88bfb0b82220c06485f48147021c06081990096169c17186e90146222c0cd804f0191066e0608047020e2dc43098221033202ae04d804a81470304023810705c6211c37482230fcd021e06081990096169c0238107111e0b8c42386e90fce021c0f28b710c2619cc29480ab014629dc2e08863063608844ee82fd09e205342be410783320e3402540c18332012c25e8401036a100417188470332012c37487e7008e066c083888b08d2030404988bc833707bc4414107820e13fc0cd84910c1630fa0f7cb710332012c37487e71496026a0cdc10709fe29dc1678a6483130ebc1a54127810213b40c484e303dd011e582819900961ba43f3819b11160b8c4238253008e06640258b05006606c40cb88bc808f049c0cc804b0dd21f9c582819b111600cc12888830b4e1a6c3b1888f05c6162429b8847008e094e18d8a76808f011c0d84251897e28c2093c199009612fc44184ab11162dc41428c2f02a22c14093422b8d761aaa043c2e3108e1ba43f382a7010e0b2a093c1270332138c025422396e213fc08385bc84431ba40cc804b097e0884447853716e2162c2b883b30fce0674111869b0446066402584e3160a25a4445846917ea1284113c18903dd088e01989690a5108860cc804b097e169a103c14b0c31066610388830332223c34989890fce039451642078b8211dc28882e915fe1f9c620888a8107020c12a41438382050c0dc41ff87660ef449f888a81df092409340eb81de03ac3d941c78892058a062c0dd0189055e0ab81c6835f055c270408582ae021207cc15701f100560d7801480ff01fc00a40ef81de0052075c0eb0029020e041801483f713d400a414d829a00520a4c1490029052e0a5801483ef1ab426f40178d5a005a0f7c6ad0989073e356863680631b2c01841c18d8600c20dcc6c7006106c6362803083531b2401841a7884e) (q (ReplayFast.packedGroup 6 0x12c0718015012e026408681e51556220c05380f10256053c05081c1031602740c289d2814f04340f2840a8133058c04bc311002902560a5867b05fe0c0c0c285d9047500a6014855680e7068c02ac05507fa0b04103405580fe06b41a54015801200545aa80198cae029200ac01f0c76005402580190252029c0398099108e03342868179020a01542788097012a09fa04cc07301c6007c04c8018814f007c00c80150096038c04d819d014e211c06e812f01fe143415c81110a0d029e04d809990fe1ebc013c0dd004d006600a801f01c61f9c03980b7016200640a04055819a0ae408880a7010d0066025899502c6165c29b893d059a122c02a863b10fe1ebc17684f10132220c260806d0172177c2f288bd09c6075c11980191762032c56b8d150a4d02e629b81631412155c0ee838507ba138c22c80bb0c0e2c0a04cc2a70a6e165c23180990b2a0ea432083890c1a07f41f686910d4e19b2058c0b1009502de3f38073002a012c4458141016226540718015009612b423480b701e606b424c8489031222f205bc4f1054e12b423480d7016e2b5c00c85c70a96056c18d823e816f12b423481630912138c45e8385003226a43d981dd022a0a1c30340b1932a041c45e407381560056071801f002a058c43f87af01ca02bc039807795161ec42418ab1197a255c1ca81e10f7901ce3d7887f02c602bc42380e515fa04a42cb807300ea01dc43182a90d2e05140f0803f807e2f1a03bc1a3057204440af810500ed01ce3d7887f02c602bc42380e5025202c443182a9028a220c039820b0b0a065c22a40b183460ae4088815f020e01de09982ff12f601dc04b40af81ca165c0984015803e038c3f38015028101d61ca81e7135100560b1859710fe1ebc00a807501ce11f424180b7135501d60b185970fce005429b893d0f5e21fc1538761036e02bc06980eb13562cd457e81c9034600fc431811b0cda11fc2d586e50b520bcc2aa877f018e042403a810b02ea346429040af802a1f9c3d7887f02c60a9c3b081b7110601b405788630a6e058c2cb82a70ec221fc3d780b90162117408d866d0d4a0bc416a810b0dca044c1648afc8163058c2cb8537127a220c3f3887f0f5e222c25b80b1031a04f407f82d505e205ac336843f01522c9401f40b98a6e0a9c0f081fd03a20bbc16940b1926e14dc49e803f023619b435282f10dca0b540848af90a5902be0d180af0f6601fc0d6834b08a902be160820708a900563d7887f02c61f9c1538761036e220c00a8a8b01ce120c058888a802b1ebc43f81630fce0a9c3b081b71106005406980eb09d201ce4b0888a80c30e445e440158fce059443187af10fe058c2cb82a70ec206dc44183c300da00540c68061015e089413b828702ce01cc445845d023602e417a831d0c92148c2f840b98b2e06ac21f87830c96182c31085e504ba1e1c1d98a730b5102be3d7887f02c6165c3f382a70ec206dc44181dd035a26ac59c847902e2036c44582af1a72014c15a831d0d4a06ac57c85b301522e543c14061831a1ebc43f81630b2e1f9c1538761036e220c0fc8ae114ca0b4c25b816906560bc444581ab08ba042c21f80a902360ad432585e500a500563d7887f02c6165c3f382a70ec206dc4418937002a02e40ee81ad13562ce40b880db11160abc296893500a60c7457c40158fce1ebc43f8163054e1d840db888300da09dc1438167002a018416a8a6506560bc4039888b08ba2a1415a80e080e712dc08c406182c61f9c49b87af10fe0a9c3b081b7110603fc09e84b71116117449a810b0236014c2d2831d0e121c142d18af900e6018405740b9926e0f0c03682a70ec218ec3d78083044a07e453282d301fe0bc405c888b08ba24d42d040b9896e0ef41f180b9027906de2cb838b15562efc5d580b503c2024453886e70dfe12ca0b2c455020f0a540834077829601dc1f840b9817211620a7c0f1029d057e088825682bb1aac12483ee820f065c14640b783c21af201cc95707a9007e00f80e30072057402d403982ca02dc00f831716f2041c0af8038816f059400f82e50a06038c09c83690962011405285e7016e06ea0aec30f0881007e0b28b79003e057409c80d705ba12e40db401f96f2007a0e5c90d188224020dbc41b036d070e3558cc5052506de316886c830f061c071418f998a21b205bc597016d057606b815c816f02dc052410796f2041c0dc8673031d06a61738c9a816f16242c680b6807300e41b8419b81e2065c0d8417b83fa1b920b2c00902f504ce0b281330139061e2cb80a482f7071c021c043030d05e608885c682ef119c34b4163808e225208fc1770139041e01c8139069902de5bc80b6820b044422140e381c6002444740e3820a0c5c07180fd0f9606cc4578261020a1b7c48f830d10ea0b7442c819f11f613c414880dd1356077430384e318a9041612d824901c606cc130810502a203944d586e3123a07ec2418b0718aa17140d44105820a026c47d410581c606cc07e82610dc6247445787cb01ca26ac0838875065e330c4f681050396040c0d28c3703d1041e13080e513560774148860702f2020e135808281c7096c35580e305ca1fe4083819b036e22bc3e5819f023d038e47d815109c60a54071411f820e06dc0cd8089120e0b943fc85310d56039459a89ab02f609040f785dd115e) (ReplayFast.packedGroup 6 0x2ac2031c2e500c3018400a838d00ae1ebc43f804b01c6039c024859700c60a9c4d58bf11aba01e4583807480f30054071869f08be1204336407581c6078400a80910dde1b94373860f07ae2ccc32180ad0bf5018e00a838d00ae0502030c015071a015c3d7887f0096038c003857f01be012431d8597061a218c030813f03c632fc5bf81e703c20e440628847060e018c10580718f5e21fc5838961166a1b9444585c5039e1612031c0e3071a012c00a805710fe1ebc2bf80490b2e018406f8cbf03c22dfc35e8bc680c31b743358bc680b3001c00a80e30a6e184c49e8872809b2d845cb83d70dc900fe067816280670b94025402d800e005434e86a107f1009e05280070cc9002e00a805702c60b9c005401f83f602c2005c01f12021ffc013802d11a6005402b8163007a0294480801f0ffe0b6c3eb88bb01c603941538c41121a002c02687611102078457e80330c1e0282019c0150986038c0f082a70ec203940038b1f15fa036452b86830cce028404886b90b9e1cec19a82288017007c3ff8901002a015c0b18c41121a00cc005867c80670b6c00f87ff12020054620804d1219002e274803d000e0a4400a8033035a0844406800b023900b60728a2d01c5009e00a8027014a015c0b1801f0ffe2404071858b05b61f5c45d8007052203944d581dd03c200b433e8033163e1af424140338c0e31da016c8910029009e00a805702c61b8c0038656803f005402b89888033148428e86ef0e6608044d2400b87860b1c2c2809304e6073a003c00701c6007c0f28b0102a1001e0a880070016002400c82dd01c6079400f863b007e061c00a85e7028205dc2bf401981c6079400f803f0c76061c2f38d2705ca05dc281400b82a2038c00f863b007e061c0f285e7002a156429d89ab00b200b408b8ca5054e286c64a80e501b6124c00586f50e6a1c6c10089c2800f00cc00c8397003200cc00f8015007e038c2f381e51412001c01382dd00a3214c0938854804f038c01f801f0bce00540f28a090c76061c27f85990d6e185c4e585590502199c247846d1621001e071803f003e179c0f280090c76061c6528559167219a401380070d2e0c9a003c7a7000e1f8a013c0e3003e18ec01f818703ca179c00a8059070a32945048461018616cc3ae83b91916026200cc15101c6007c2f3803f0c76061c00a8ca5004e0b340f282a7135600143b080db01860062019c0091106038c01f801f0bce07945048009078600cc42383c10416054400f8015007e18ec0c380e30bce16642ac85350b620b1c445403381c600fc00f85e7002a07945048009011200cc4458685070a0162026c3bd006d00fe0e9803e808b033c026403f807e00540678045009b0b9c0b1404581c604a40f2828a807f005406789c4806f0cbc30d89ed0462030200fc317003d009e2f58060800f039457e8006803f007c01380a5001200dc38f80150012043c22a4037802a029401b8033802a038c0c8857e803f007c07180a503ca00ca003c0e5000d00ce0718a090076259a013c0a5008a007c01380a505ca00240a080e303ca0054044888b00fa220c5558150804f029417280090156011443f87af01c604a40f28a090bd6178c4d78b19070a220c2df806d012e10cc0a080e3002a163403a8537054e26ac06d84790cda1494418817b0d5d007e18b8015019e2a2405286e300c50066233855917421b8200ac0150031006e0978b510545005603c8015003e038c07e862d039a13c427186ab0026006c00e83ef0ea60dcc04e800d181e13e404780271981006601f809d0066007c03c801501fa038c02687f311461f0416e8853004e0062026c01f00f2005407e80e3009a03c402881390769014602881b9031a2bb2026c58d174614dc0268c5714a2120c23e81e10d7a029a019c09d00f2005401f801f006601c4059c2df024501c6173885f052203c462b80fd0ffe072c4d581dd0176066c0dc815b0202069c44f403385ba03f405380b30c760b6c01980f70c5a031c03840b38166029a063c4d5028502ce31d829118ae03f44d581dd01760dc417387ff0396035c0d881b904da05fc0ac80b302ad02ee09c8496814f1894052403f807e029a05bc2a915a6335201fc01500f2007c071809d007e00f40c380fd0df20b7407e803d016e029205cc005015d02de31686ab198a092403885d30036004c3a980b6807f007c04e801500f2038c07e803f0df102c612488a4807f0b74058858d0a6e013405c87e3109201d40728ab115fa2cd40f086830b1e00fa05cc0b10b1a14dc02680fd016f18b44b38cc5194a09240578c6a816303f40ae40a7802a03f403c862d05ce31da03cc0a7013a038c0f28079002a00f40c380a50bce1564334830b02a21a5c3f28079002a00f407e81390336070a053c317002a0b9c137801505ce027407181e508ee0a2a050c0df01b2060a03cc01500f2038c0f280fd081501e60718015013a03f40f280a10daa01e414540a1992a0292031c6ab0492018a04ec2e50029014e06f819d15be303c097888b09f203fc5128638802b014c18b801481330b840df409787ca06641ef405380a6025c00a80e301561f9c0f28ab080a700540e980e3002a025c0f2887f0f5e026400f804b013a224c0c385e71602220c64a8059167215641c28391072a14ec342888b028226ac06d8052813b))) (q (q (ReplayFast.packedGroup 6 0x601d800081970b9c05d40c782a202aa062c0fd014102561608094818305f43f140bf83a602aa05dc009008d009600488948003009400040b98822000205bc125000102d609080008167060400040b183e60002057c267000102b60f880008157182400040a189a6000204ec699000102661ac8000812f3264000409387b20002003c00703d1024611c8000811f03b4000408b88420002041c767000101be03780008103022c000407f8c52000203ec587000101ee10a800080ef18cc00040758e160002038c07b000101b60ea800080cb348400040638df60002030c5f70001017e64e800080bb305400040599296000202bcae7000101562cf800080a72b1c000405194f60002026c5f3000101260f68000808b07d40004037874a0002019c603000100b62af80008053158400040278ace0002011c569000100862a280008037150c00040198bf2000200ac39d000100361d08000801716e400040078a9e00060038001002a02cc01f400780020124005800d0002217c00a803f000e1b7c51a400d8036000400a803f03520004010867d0002001c00a803f0522006400080dd000e003200dc01500020112006c9ab03ba181c21640018012000443f82dd0012000400687e905ca21fa006c0090002005402488490112229c01688a306ea0ddc0718019000e1ec407f8665116e061c5688081188e2262000c00d000200b4019400d8d26006c0248007001a0052010c30d0031006e1728001803200b4000804b0fe6315c27b80490032067400a8c0d0f6200b43e080e3054e26ac0818bf1006e009a000c6930092001c00a800105ba003633281f701f50006024801501c60004003800d00761ff40c387e301121e6c00c801b0a6e184c122893d08761e0c0aa8a3a8037012400a80e30002001c006803b0ffa061c3f180890fea1e6c00c81270fda10ec07a8a990036177c373804d0ebe1c0c1dd81d7079a0e3c02e401b809210ec00a8089000e190c01080be8003001c00c80490cca061c0ce80dd026a04bc18680e3005a029449b80230002006c0ec85370051008e0248a4b0031006e0248019033a001c33280a5030e037409a812f061a00140718001197e006c02840018092005400c8937181a038c00385df0dce16ac2d687030e4a1c1c0eb852d12ae017c0118001028d00de2cb893700e900863078020803300b4055802d0032026c451402198ca013200cc2dd0032026c010401980a6012400a80e306be00b4013859701361f044298531054e1f3c02a8059022e006466182eb0479006600a80e300a601240138597005a026c4298055022e0d7c29887c100b20a9c3e78057006e07840d2801880ab014c071802d002a012415387cf0f8217942ef805510de1a8430d89ed020626ca02ac007005a068c02a801e80a3012400a802d109a25a40284037802a038c0298049004e165c002835f000e015c0ee80370a62016400d4037852200dc422401b81c6079c0f080150092165c0038531022e006c00c887301aa10fc377852b0e621ad4564405781c6001c2338cbf0ab21f3c18c80d50a761d32029c02d05ca026c3f9404d809210ec07183d1016a0eec1c482d8804300b4003890100421be2016c0270092038c0168053059a03940268b1f09061ec4558839512ae29a2026c0e3002a018c0248597005a001c23b812900a60de4032805701ca2bf43d780c30c7601840f5817703c62dfc03681e103ce1544431804d060e2f64439884f0c8a1d6c038406d802a018c07180490b2e0ccc19880c308ee015c00386db166617b2026c0e3002a012457e80c3005a0654026406585ba014e016801500c6038c02485970c761a4c23b8057000e019443f87af032607dc04480ef1926220c122805280cb00b403180e3009201b403280b90f4d01b6593802c80cb00b403180e3009203940578077000e038c016804900c602bc14880150b2e039457e80c308ee015c03081eb02ee2dfc0ee8551006e2114350833106660adc34740378106181c1248b20805b005423b8057005a0b3416e806c805b018c0718597005a012400a80e714ae1edc241838508fa199c57e8a8b146601940eb8ba301b200145ec868f0d72097c19a87e3037e2132016c02d059a005423b8057006e01b60a0857e806f0b74016c01500c6038c02485970c7611dc02b8007000a00b443f857f032602241538761111606dc441824500da0f0c25b83bd02e2132469f813b006e103403f82030696218a016c015000a01f43508b7d011e00b400a800500fa1a845be808f05520b2a047c04900c6038c2cb801501861a8406d80e905922ce423c822d0ab901f6002807d011e00b655480e303ce018c00a8597166a2bf45ac847700ae01d40168bbf0aa221da047c0e300c600542cb8b3515fa2d6423b8057000e2ce41fc407d800a0b24074804900c60054071859706f6030c59c847700ae001c2ae839107f101e6124818e80c7012423b800a809300541c680570092058c03182e7000e012425c810080c7012400a838d00ae0ab40b1406181c6001c36e866b14520e5405b404980b60184003838d00920a4416e82e510a6315c4d5830d03ba21bc303821e8093012403080630a0601e416e800700c212e420d8ab10a1a0a4459081dd0c0d01e607180630a06037c24183950b2e357459a8b591656038c65e859700ea) (ReplayFast.packedGroup 6 0xc00980e7025a00942414005800600440008013002e00543d7887f0b2218ec00c800501ce120c23e8a51160e05040178667000e24f40fe803914c9001600980050006004400a863b003202c422a81fb0036018c0368073070a002c23d8a93075a116c44582e1001e003200cc003015a1a4c0fb86aa802b00f40524013800a000c0254005871a002400281d300220004001808f009e032c00c843b0c7608ac45e81f70a4a02cc27c8385090e005405140058136004c18a8003000a13f2009c00309fa026c00981a1007614b421980708033000c0088001011e220a00bc1290021005606b89648023002400a83170006004400b8042802b016c008c0030002011c44a80190b221f9c43f8017003e012c008819d01be2b7c49b8a3b166a04bc2778175181d0046001801f00961f9c00c8017003a000c0008047112a18ec3d7887f01ca2cd418588630022211c06682b9010e13e42928527002a06540334011800216440728b35002226ac09b824112e90076001801f00961f9c00180e5003a115200fc0030fce006404d8003033a22f451d80af1105006600b800311262d5402c401780320c5c00b4019800600fc01e80170d2615fc06e8019009602840fb86f7003b120c1c280b28033000c01f803d0d2602840fb838c802f000c000803f007a029430980170afe006400a804a8033074c00bc03d000600fc349805b03ee0282009c003000b18ec01d843880070b9c00181c70026000e17280050005003606b867a800b001463f8001001a00144698019002e1ffc00e85930a1d007600688d3087611dc524800d18ee0a4405880b30a120272002c2e50032005c006800505ba000430985910a1e1fb442680e50055001616e80010032005c3098591185a0d7c002801f087628ec32480a9003a1f8c0ce8022803f00343f6884d033e008a00ec0f5017a1b6a00cc2dd05ca006400e87ff033a005c0068a3b11a5007600c800d003a231c3f98151033a28ec053401d801a005c00e884d14961f8a00ec001002e0014448815100021644309800d06be13c414880b109c6007421d8a3b0c9202f40aa401d92aa181c4344019802e09bc0008613001a0d7c2c88c2d000a026c463885309961fcc27d843b183203d424e8649066a007c51d8bfd0b8a069458785e90db5003617382e5001a016c18b8012801b0034001c0c5062e031407e809b0006331435580970492007c02b8c6b01ca0c2c4b08015149a271c30580d70379003616e800c802b00042c88034801b003400b802700320c5c000800b015a005414880b1003a00cc04e4019803200dc02e8021096100de289890118ee28ac02f4027806e03e462b800b004e1fcc18b8483015a02c4067402780161ec418b80ff015a018400a801d0cea19dc05c81af09b20342011c0e5015a09240fd8ab1090607741c2802700a6008a01bc0010b22001430984c3185a006401b87e30fe622443f2802103f605bc63585c5009a017c1c2847b0cce1dd449e8af8806f000400c85910c26054401ac8ad156100ae0008591115a26aa00cc00b00c2005433782490045005e04980a4801b0034005801900560b740008017001611dc0a884f100c2138c011402b815e002c00684a909c613c42a0806a80330064278802d09c600aa019c24f00660212010c1530042012402283fa804300040a6815307fe002c010808d07f60d5c0348225041e09a419f4021829a0ffc005802103b60afc0a4829d0e2209a4181403386b61c4200ac0b1001609ac00a402b8cde008e33b801b0535000600080bb05ce000600082e1017e008c01a8001064e02ac05f804b00020f0418588630572207404c4025870a018a011c2dd0001007601b81ad0045000600081c70155004e0d980a08023091c4d54003812e31da000c0030066022c00e8001002201340098024803b000402880bf0002007401581cb0ffe0c4c4c3401d800200cc0408091003a0092028c4b1015500ce000803301560c5c0458c77009a0042019c0ab000212c400081c5005606a400080bf039500ae0408091099213a405b80511019004605f808100fe1054032400180ea00440008003862e02aa000c0bf00061ebc42380f1010202ac04580330002220c052859d0876015412187750056182c1df4033817e000c07880810122022c0558847017e012c03b87e7016a222c5498385006600b203bc0bf009607fc185807710c607e410288b50f660c6c08e40758022031405f8081011601ec03a8065009a0c5c009c08b00f60074124801280eb03140408091062e007607e808b00f603c404b8079049204e408e8541003a01dc1be821100e9005600a802280570a9c08b82810c86182c04181f905a60b5c0b9830b0671004605f8011000600ac423406f812e115201ec03b00b100ae044888b09920204055808b062e00ac431803d009201143d9847100a30b0404c403d80de00ce026845480230b9402880ad009a00cc00881b51641004602880ad009a00cc0448011036a271a008c03d00a2004404480ad009a00cc2ee80bf018e02940028379062e01f42ce843b01ea030c08b82810c8625645f48bd880fb09244aa4051818e022c03e807f010201441be806f03ba0e1417280c10fc6039406440c181a6220406040d381021324238802b01320b0444087e4819f0e14011401181020582007c00f0021)) (q (ReplayFast.packedGroup 2 0xc0098317001a0c2c003886308aa1aa400d800111162a4c1c28063043a00b2000c0030002005c00d87af0b22035c0058883087628ec13c87750a4a05b430584f90356176c018809f046e047a005c0d70036002c02f80290092010405b8094801b000c18b863b0d2607dc003c00300dd0016002805b0162) (ReplayFast.packedGroup 0 0x90006002400040038006058a000c001038e0012000c005002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h84 h92 h110 h122 h125 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3959,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z940 u20 20),(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨Z292,Z4066,Z292,Z292⟩,Z1202,(R (R (R Z2142 u46 46) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨⟨Z494,Z4137,Z494,Z494⟩,(R (R Z1497 u94 94) u125 125),Z2389,Z3352⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1703 65) 101),Z2643,Z3755⟩⟩,⟨⟨⟨Z35,Z3977,Z35,Z35⟩,(R u84 Z1015 84),Z1958,Z2832⟩,⟨⟨(R u7 Z335 7),Z4084,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1227 84),Z2220,(R u57 Z3118 57)⟩,⟨⟨Z540,Z4157,Z540,Z540⟩,Z1558,Z2435,Z3443⟩,⟨Z774,Z1752,Z2675,Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4014,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u30 Z1087 30),Z2033,Z2875⟩,⟨⟨(R u1 Z389 1),Z4102,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1280 121),Z2264,Z3246⟩,⟨(R Z620 u5 5),Z1582,(R u121 Z2516 121),Z3550⟩,⟨Z802,Z1814,(R u84 Z2693 84),Z3921⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4049,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u7 Z1146 7),(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨(R u26 Z454 26),Z4119,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u92 (R u84 Z1428 84) 92),(R u126 (R u110 Z2358 110) 126),(R u126 Z3304 126)⟩,⟨(R u110 Z682 110),(R u30 Z1608 30),(R Z2589 u122 122),Z3647⟩,⟨(R u26 Z873 26),Z1868,Z2757,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3965,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z950 84),(R u37 Z1909 37),Z2802⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4070,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1210,(R Z2167 u122 122),(R u121 Z3038 121)⟩,⟨⟨Z505,Z4142,Z505,Z505⟩,(R u30 Z1503 30),Z2406,Z3380⟩,⟨(R u71 Z749 71),Z1724,Z2647,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1044 u5 5),(R u37 (R u7 Z1974 7) 37),Z2839⟩,⟨⟨(R u7 Z342 7),Z4088,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 (R u26 Z1242 26) 57),Z2251,(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨Z546,Z4162,Z546,Z546⟩,Z1563,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3470⟩,⟨Z778,Z1758,Z2679,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1103,Z2051,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),Z4106,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u30 (R u26 Z1305 26) 30),Z2274,(R Z3261 u125 125)⟩,⟨Z628,Z1589,(R u121 Z2529 121),Z3601⟩,⟨Z811,Z1822,(R u37 Z2708 37),Z3926⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4053,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1167 71),(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨⟨(R u26 Z460 26),Z4123,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u92 (R u84 Z1440 84) 92),(R u126 (R u110 Z2367 110) 126),Z3315⟩,⟨(R u7 Z710 7),(R u92 Z1637 92),(R Z2593 u122 122),Z3663⟩,⟨(R Z887 u20 20),(R u37 Z1876 37),Z2769,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R u84 Z998 84) 92),(R u101 Z1934 101),Z2810⟩,⟨⟨(R u71 Z322 71),Z4074,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1219 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3050⟩,⟨⟨Z515,Z4147,Z515,Z515⟩,(R u30 (R u26 Z1511 26) 30),Z2414,Z3386⟩,⟨Z762,Z1729,Z2652,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1054,(R u101 (R u71 Z2000 71) 101),Z2847⟩,⟨⟨(R u71 Z361 71),Z4092,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1250 57),Z2255,Z3226⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1568,(R u110 Z2474 110),Z3500⟩,⟨Z787,Z1763,(R u84 Z2683 84),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4040,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1126 u94 94),Z2056,Z2893⟩,⟨⟨Z436,Z4110,Z436,Z436⟩,Z1358,(R u37 Z2291 37),(R u126 Z3293 126)⟩,⟨Z641,Z1594,Z2551,Z3610⟩,⟨(R Z833 u145 145),(R (R Z1843 u44 44) u164 164),(R u101 Z2729 101),Z3930⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4057,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1174 71),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨Z479,Z4127,Z479,Z479⟩,(R u30 Z1451 30),(R u126 (R u110 Z2372 110) 126),Z3321⟩,⟨(R u7 Z720 7),(R Z1656 u94 94),(R (R Z2615 u59 59) u179 179),Z3670⟩,⟨(R u84 Z902 84),(R u101 Z1890 101),Z2783,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u84 Z1005 84) 92),(R u101 Z1938 101),Z2817⟩,⟨⟨(R u71 Z331 71),Z4079,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1223,Z2214,(R u92 Z3097 92)⟩,⟨⟨Z526,Z4152,Z526,Z526⟩,(R (R u30 Z1524 30) u62 62),Z2427,Z3425⟩,⟨Z769,Z1735,Z2659,Z3871⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4010,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1067,Z2026,Z2857⟩,⟨⟨(R u71 Z369 71),Z4096,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1274 121),Z2260,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z584 92),Z1577,(R u57 Z2493 57),Z3519⟩,⟨Z796,Z1788,(R u84 Z2689 84),Z3916⟩⟩,⟨⟨⟨Z152,Z4044,Z152,Z152⟩,(R u7 Z1135 7),Z2061,Z2908⟩,⟨⟨Z447,Z4115,Z447,Z447⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u110 (R u101 Z2311 101) 110),Z3299⟩,⟨Z653,Z1600,(R (R Z2563 u58 58) u178 178),Z3635⟩,⟨(R u65 Z856 65),Z1862,(R u101 Z2745 101),Z3934⟩⟩,⟨⟨⟨Z287,Z4061,Z287,Z287⟩,Z1186,Z2126,(R u121 Z2944 121)⟩,⟨⟨(R Z489 u90 90),Z4133,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1487,Z2382,Z3325⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1677 1) 37),Z2637,Z3750⟩,⟨Z917,(R u101 Z1896 101),(R u126 Z2790 126),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3961,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z944 84),Z1905,(R u126 Z2796 126)⟩,⟨⟨Z293,Z4067,Z293,Z293⟩,(R Z1203 u20 20),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z3029 121)⟩,⟨⟨Z496,Z4139,Z496,Z496⟩,(R (R Z1498 u94 94) u125 125),Z2392,Z3353⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1704 65) 101),Z2644,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3979,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 (R u84 Z1016 84) 92),(R u37 (R u7 Z1962 7) 37),Z2833⟩,⟨⟨(R u7 Z339 7),Z4085,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1228,Z2221,(R u57 Z3123 57)⟩,⟨⟨Z541,Z4158,Z541,Z541⟩,Z1559,Z2444,Z3445⟩,⟨Z775,Z1753,Z2676,Z3901⟩⟩,⟨⟨⟨Z87,Z4016,Z87,Z87⟩,(R u30 Z1091 30),Z2034,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),Z4103,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1282 u90 90),Z2267,(R Z3258 u125 125)⟩,⟨(R Z621 u5 5),Z1583,(R u121 Z2519 121),Z3551⟩,⟨Z803,Z1817,Z2694,Z3922⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,(R u7 Z1148 7),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,(R u92 (R u84 Z1429 84) 92),(R u126 (R u110 Z2361 110) 126),(R u126 Z3305 126)⟩,⟨(R u110 Z687 110),(R u30 Z1609 30),Z2590,Z3649⟩,⟨(R u26 Z881 26),Z1869,Z2760,Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z952 84),(R (R Z1931 u46 46) u166 166),Z2806⟩,⟨⟨(R u71 Z319 71),Z4071,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1212,Z2170,(R u121 Z3039 121)⟩,⟨⟨Z509,Z4143,Z509,Z509⟩,(R u30 (R u26 Z1505 26) 30),Z2408,Z3382⟩,⟨(R u71 Z751 71),Z1726,Z2648,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4003,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),Z2841⟩,⟨⟨(R u7 Z343 7),Z4089,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2252,(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z547,Z4164,Z547,Z547⟩,Z1564,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3472⟩,⟨Z779,Z1759,(R u84 Z2680 84),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4037,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,Z2053,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),Z4107,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2275,(R Z3263 u125 125)⟩,⟨Z631,Z1590,(R u121 Z2532 121),Z3602⟩,⟨(R u1 Z814 1),Z1831,(R u37 Z2712 37),Z3927⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4054,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1169 71),(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨⟨Z467,Z4124,Z467,Z467⟩,(R u92 (R Z1443 u90 90) 92),(R u110 Z2368 110),Z3317⟩,⟨(R u7 Z713 7),(R u92 Z1638 92),Z2594,Z3665⟩,⟨(R u84 Z891 84),(R u37 Z1885 37),Z2772,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z999 84),(R u101 Z1935 101),Z2811⟩,⟨⟨(R u71 Z327 71),Z4075,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1220 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨Z519,Z4148,Z519,Z519⟩,(R u30 (R u26 Z1512 26) 30),Z2418,Z3388⟩,⟨Z764,Z1730,Z2653,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1058,Z2011,Z2850⟩,⟨⟨(R u71 Z362 71),Z4093,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1251 57),Z2256,Z3227⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1569,Z2486,Z3501⟩,⟨Z791,Z1765,Z2685,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4041,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1127 u94 94),Z2057,Z2903⟩,⟨⟨Z440,Z4111,Z440,Z440⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2299 u46 46) u173 173),(R u126 Z3294 126)⟩,⟨Z644,Z1595,Z2557,Z3613⟩,⟨(R u65 Z843 65),(R (R Z1844 u44 44) u164 164),(R u101 Z2732 101),Z3931⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4058,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u71 Z1175 71),(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨⟨Z481,Z4130,Z481,Z481⟩,(R u30 Z1457 30),(R u126 (R u110 Z2374 110) 126),Z3322⟩,⟨(R u7 Z722 7),Z1659,(R (R Z2616 u59 59) u179 179),Z3689⟩,⟨(R u84 Z903 84),(R u101 Z1891 101),(R u126 Z2784 126),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u84 Z1007 84) 92),(R u110 (R u101 Z1939 101) 110),Z2821⟩,⟨⟨(R u71 Z332 71),Z4080,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1224,Z2217,(R Z3099 u122 122)⟩,⟨⟨Z529,Z4153,Z529,Z529⟩,Z1553,Z2429,Z3427⟩,⟨Z770,Z1749,Z2661,Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4011,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1072 u69 69),Z2028,Z2859⟩,⟨⟨(R u71 Z370 71),Z4097,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1276 121),Z2261,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z588 92),Z1579,(R u57 Z2497 57),Z3521⟩,⟨Z797,Z1791,Z2690,Z3918⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,(R u7 Z1137 7),Z2064,Z2909⟩,⟨⟨(R u26 Z450 26),Z4116,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1393,(R u101 Z2313 101),(R u126 Z3301 126)⟩,⟨(R u30 Z664 30),Z1604,(R (R Z2565 u58 58) u178 178),Z3642⟩,⟨Z859,Z1865,(R Z2748 u125 125),Z3937⟩⟩,⟨⟨⟨Z288,Z4062,Z288,Z288⟩,Z1191,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z491 u90 90),Z4134,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1490,Z2383,Z3327⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),Z2639,Z3752⟩,⟨Z928,(R u101 Z1898 101),Z2792,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3963,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u84 Z947 84),(R u37 Z1906 37),(R u126 Z2797 126)⟩,⟨⟨(R Z295 u69 69),Z4068,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1205 u20 20),(R u110 Z2144 110),(R u121 Z3036 121)⟩,⟨⟨Z499,Z4140,Z499,Z499⟩,(R u30 (R u26 Z1501 26) 30),Z2394,Z3359⟩,⟨(R u71 Z746 71),Z1712,Z2645,Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1019 84),(R u37 (R u7 Z1971 7) 37),Z2834⟩,⟨⟨(R u7 Z340 7),Z4086,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1235,Z2222,(R u57 Z3124 57)⟩,⟨⟨Z544,Z4159,Z544,Z544⟩,Z1560,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3446⟩,⟨Z776,Z1754,(R u84 Z2677 84),Z3902⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,(R u30 Z1093 30),Z2049,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),Z4104,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u30 (R u26 Z1293 26) 30),Z2270,(R Z3259 u125 125)⟩,⟨(R Z623 u5 5),Z1586,(R u121 Z2523 121),Z3598⟩,⟨Z804,Z1818,Z2700,Z3924⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4051,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1149 7),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨(R u26 Z456 26),Z4121,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u92 (R u84 Z1437 84) 92),(R u126 (R u110 Z2365 110) 126),(R u126 Z3306 126)⟩,⟨(R Z699 u94 94),(R u30 Z1620 30),(R Z2591 u122 122),Z3651⟩,⟨(R u26 Z882 26),Z1870,Z2765,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,(R u101 Z1932 101),Z2807⟩,⟨⟨(R u71 Z320 71),Z4072,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1213 84),Z2188,(R u121 Z3040 121)⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,(R u30 (R u26 Z1506 26) 30),Z2409,Z3384⟩,⟨Z758,Z1727,Z2649,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1047 u5 5),(R u101 (R u71 Z1997 71) 101),Z2843⟩,⟨⟨(R u7 Z344 7),Z4090,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 (R u26 Z1245 26) 57),Z2253,Z3211⟩,⟨⟨Z557,Z4166,Z557,Z557⟩,Z1565,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3475⟩,⟨Z780,Z1760,Z2681,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1123 u94 94),Z2054,Z2888⟩,⟨⟨(R u65 Z424 65),Z4108,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1341,Z2276,(R u126 Z3291 126)⟩,⟨Z635,Z1591,Z2537,Z3603⟩,⟨(R u1 Z823 1),(R (R Z1839 u44 44) u164 164),(R u37 Z2714 37),Z3928⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4055,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1171 71),(R u121 Z2100 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z470,Z4125,Z470,Z470⟩,Z1447,(R u126 (R u110 Z2369 110) 126),Z3318⟩,⟨(R u7 Z714 7),(R u92 Z1639 92),Z2606,Z3666⟩,⟨(R u84 Z894 84),(R u37 (R Z1888 u5 5) 37),Z2780,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u84 Z1001 84) 92),(R u110 (R u101 Z1936 101) 110),Z2813⟩,⟨⟨(R u71 Z328 71),Z4076,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1221 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u92 Z3085 92)⟩,⟨⟨Z520,Z4149,Z520,Z520⟩,(R u30 Z1514 30),Z2420,Z3390⟩,⟨Z765,Z1732,Z2655,Z3869⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1060,Z2022,Z2855⟩,⟨⟨(R u71 Z363 71),Z4094,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1253 57),Z2257,Z3231⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1571,Z2488,Z3505⟩,⟨Z794,Z1773,(R u84 Z2686 84),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1128 u94 94),Z2058,Z2906⟩,⟨⟨(R u26 Z443 26),Z4113,(R u26 Z443 26),(R u26 Z443 26)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u110 (R u101 Z2304 101) 110),Z3295⟩,⟨(R Z647 u69 69),Z1597,Z2560,Z3632⟩,⟨(R u65 Z849 65),Z1849,(R u101 Z2736 101),Z3932⟩⟩,⟨⟨⟨Z284,Z4059,Z284,Z284⟩,Z1177,Z2112,(R u121 Z2942 121)⟩,⟨⟨Z484,Z4131,Z484,Z484⟩,(R Z1473 u157 157),(R u126 (R u110 Z2375 110) 126),Z3323⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u59 59) u179 179),Z3696⟩,⟨(R u84 Z906 84),(R u101 Z1892 101),Z2786,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3975,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 (R u84 Z1011 84) 92),(R u110 (R u101 Z1940 101) 110),Z2824⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4082,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1225 84),Z2218,(R u57 Z3116 57)⟩,⟨⟨Z532,Z4154,Z532,Z532⟩,Z1554,Z2430,Z3430⟩,⟨Z771,Z1750,Z2664,Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1075 u69 69),Z2029,Z2863⟩,⟨⟨Z386,Z4098,Z386,Z386⟩,(R u121 Z1277 121),Z2262,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z594,Z1580,(R u57 Z2499 57),Z3524⟩,⟨Z798,Z1799,(R u84 Z2691 84),Z3919⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4046,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1139 7),(R u57 Z2067 57),Z2910⟩,⟨⟨(R u26 Z452 26),Z4117,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u92 (R u84 Z1425 84) 92),(R u101 Z2317 101),(R u126 Z3302 126)⟩,⟨(R (R Z674 u46 46) u142 142),Z1605,(R (R Z2567 u58 58) u178 178),Z3644⟩,⟨Z864,Z1866,Z2753,Z3938⟩⟩,⟨⟨⟨Z289,Z4064,Z289,Z289⟩,Z1197,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨⟨(R Z492 u90 90),Z4135,(R Z492 u90 90),(R Z492 u90 90)⟩,(R (R Z1495 u94 94) u125 125),Z2385,Z3328⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),Z2641,Z3753⟩,⟨Z932,(R u101 Z1899 101),(R u126 Z2793 126),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3964,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z948 84),(R u37 Z1908 37),(R u126 Z2799 126)⟩,⟨⟨(R u7 Z305 7),Z4069,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1209 84),(R u110 Z2154 110),(R u121 Z3037 121)⟩,⟨⟨Z503,Z4141,Z503,Z503⟩,(R u30 Z1502 30),Z2404,Z3372⟩,⟨(R u71 Z748 71),Z1723,Z2646,Z3820⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z2837⟩,⟨⟨(R u7 Z341 7),Z4087,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2250,(R Z3129 u62 62)⟩,⟨⟨Z545,Z4161,Z545,Z545⟩,Z1562,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3469⟩,⟨Z777,Z1755,Z2678,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4035,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u30 Z1094 30),Z2050,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z410 u137 137),Z4105,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u30 (R u26 Z1294 26) 30),Z2272,(R Z3260 u125 125)⟩,⟨(R Z625 u5 5),Z1588,(R u121 Z2525 121),Z3599⟩,⟨Z806,Z1819,(R u37 Z2703 37),Z3925⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4052,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1163 71),Z2086,(R u57 Z2926 57)⟩,⟨⟨(R u26 Z459 26),Z4122,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u92 (R u84 Z1438 84) 92),(R u110 Z2366 110),Z3310⟩,⟨Z705,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3661⟩,⟨(R u26 Z884 26),(R u37 Z1875 37),Z2766,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3968,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u110 (R u101 Z1933 101) 110),Z2808⟩,⟨⟨(R u71 Z321 71),Z4073,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1217,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨⟨Z514,Z4146,Z514,Z514⟩,(R u30 Z1508 30),Z2411,Z3385⟩,⟨Z759,Z1728,Z2650,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4005,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),Z2845⟩,⟨⟨(R Z360 u136 136),Z4091,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u57 Z1248 57),Z2254,Z3225⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1566,(R u110 Z2465 110),Z3488⟩,⟨Z785,Z1761,(R u84 Z2682 84),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1124 u94 94),Z2055,Z2889⟩,⟨⟨(R u65 Z427 65),Z4109,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1353,(R u37 Z2290 37),(R u126 Z3292 126)⟩,⟨Z637,Z1592,Z2541,Z3604⟩,⟨(R u1 Z827 1),(R (R Z1842 u44 44) u164 164),(R Z2722 u181 181),Z3929⟩⟩,⟨⟨⟨Z247,Z4056,Z247,Z247⟩,(R u71 Z1172 71),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨Z477,Z4126,Z477,Z477⟩,(R u30 Z1449 30),(R u126 (R u110 Z2371 110) 126),Z3319⟩,⟨(R u7 Z716 7),(R u92 Z1650 92),Z2613,Z3668⟩,⟨Z897,(R u101 Z1889 101),(R u126 Z2781 126),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3972,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1004 84) 92),(R u101 Z1937 101),Z2815⟩,⟨⟨(R u71 Z330 71),Z4078,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1222,Z2197,(R u92 Z3088 92)⟩,⟨⟨Z523,Z4150,Z523,Z523⟩,(R u30 (R u26 Z1517 26) 30),Z2424,Z3424⟩,⟨Z768,Z1734,Z2658,Z3870⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1064,Z2025,Z2856⟩,⟨⟨(R u71 Z364 71),Z4095,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1254 57),Z2258,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z575 92),Z1572,(R u57 Z2490 57),Z3506⟩,⟨Z795,Z1787,(R u84 Z2688 84),Z3914⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,Z1129,Z2059,Z2907⟩,⟨⟨Z444,Z4114,Z444,Z444⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u110 (R u101 Z2307 101) 110),Z3298⟩,⟨Z652,Z1598,(R (R Z2562 u58 58) u178 178),Z3633⟩,⟨(R u65 Z851 65),Z1852,(R u101 Z2742 101),Z3933⟩⟩,⟨⟨⟨Z285,Z4060,Z285,Z285⟩,Z1182,Z2117,(R u121 Z2943 121)⟩,⟨⟨(R Z487 u90 90),Z4132,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1485,(R u110 Z2377 110),Z3324⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u59 59) u179 179),Z3703⟩,⟨Z909,(R u101 Z1895 101),(R u126 Z2788 126),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3976,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 (R u84 Z1014 84) 92),(R u101 Z1941 101),Z2829⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,(R u84 Z1226 84),Z2219,(R u57 Z3117 57)⟩,⟨⟨Z535,Z4155,Z535,Z535⟩,Z1557,Z2432,Z3441⟩,⟨Z773,Z1751,Z2674,Z3897⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4013,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,Z2031,Z2869⟩,⟨⟨Z387,Z4101,Z387,Z387⟩,(R u121 Z1279 121),Z2263,Z3245⟩,⟨Z599,Z1581,(R u57 Z2503 57),Z3545⟩,⟨Z800,Z1813,(R u84 Z2692 84),Z3920⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4047,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1143 7),(R u57 Z2070 57),Z2911⟩,⟨⟨Z453,Z4118,Z453,Z453⟩,(R u92 Z1427 92),(R u110 Z2356 110),(R u126 Z3303 126)⟩,⟨Z680,Z1606,(R Z2588 u122 122),Z3645⟩,⟨(R u26 Z869 26),Z1867,Z2754,Z3939⟩⟩,⟨⟨⟨Z290,Z4065,Z290,Z290⟩,Z1198,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨⟨Z493,Z4136,Z493,Z493⟩,(R (R Z1496 u94 94) u125 125),Z2388,Z3351⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),Z2642,Z3754⟩,⟨Z935,(R u101 Z1901 101),(R u126 Z2794 126),Z3957⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
