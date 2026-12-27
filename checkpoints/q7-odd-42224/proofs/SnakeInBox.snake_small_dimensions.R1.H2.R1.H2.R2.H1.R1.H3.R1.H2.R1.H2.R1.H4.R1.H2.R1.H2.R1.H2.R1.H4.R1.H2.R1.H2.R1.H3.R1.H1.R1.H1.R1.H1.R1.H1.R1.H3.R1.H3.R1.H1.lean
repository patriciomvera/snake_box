import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2459260 : Store4 := (node (node (node (node (node (lf 286739) (lf 91880723694654925561987088) (lf 15101321435) (lf 3260747)) (node (lf 29139004465171) (lf 11732417495893935505438) (lf 1044962122311188646) (lf 123158187999296)) (node (lf 6644080675) (lf 745549) (lf 7449976913) (lf 6644080675)) (node (lf 1400875) (lf 1728711) (lf 141304358985967) (lf 1400875))) (node (node (lf 10000375941) (lf 3959840787) (lf 9445746397716005191888) (lf 3219847)) (node (lf 14631010459) (lf 35738289045536) (lf 15906726059) (lf 138553766936676)) (node (lf 29139809902597) (lf 14832738501) (lf 811059) (lf 29139809902597)) (node (lf 216197523944275980) (lf 14967070875) (lf 141304157438144) (lf 216197523944275980))) (node (node (lf 9887797112474236461060) (lf 99517749035156) (lf 15772475619) (lf 105563585773596)) (node (lf 121506572181645) (lf 11953868503918762827780) (lf 8389500973) (lf 121506572181645)) (node (lf 99517145063557) (lf 123709085556881) (lf 8389615707) (lf 99517145063557)) (node (lf 3288719399) (lf 68725987057693) (lf 3326221) (lf 3288719399))) (node (node (lf 3288473609) (lf 549473243359494170) (lf 8707908163813707907236) (lf 102266661453876)) (node (lf 53330676293663) (lf 21878325319) (lf 7449960551) (lf 53330676293663)) (node (lf 11745419427) (lf 50583239688212) (lf 68727664902236) (lf 11745419427)) (node (lf 1450033) (lf 139103322218701) (lf 3227943) (lf 1450033)))) (node (node (node (lf 1089541) (lf 106114751766697) (lf 139653010940122) (lf 3244369)) (node (lf 46732801122309) (lf 140200686117051) (lf 128108608659625) (lf 139650862661696)) (node (lf 12013838499) (lf 1925339) (lf 7382859824) (lf 12013838499)) (node (lf 96218878664867) (lf 14564368585) (lf 1153061709118554334) (lf 96218878664867))) (node (node (lf 13221798021) (lf 1532083) (lf 9445746397715736690848) (lf 1474612)) (node (lf 18143888187405) (lf 869299194036617376) (lf 9224444023324234498218) (lf 139654889193596)) (node (lf 55528894341157) (lf 14832738445) (lf 2056403) (lf 55528894341157)) (node (lf 130304007577771) (lf 1810525) (lf 3227907) (lf 130304007577771))) (node (node (lf 112709673787525) (lf 12819308711) (lf 1876069) (lf 98967321215016)) (node (lf 990879889489084556) (lf 112713432342661) (lf 59930162339885) (lf 990879889489084556)) (node (lf 125906229502117) (lf 6107603027) (lf 8523833403) (lf 125906229502117)) (node (lf 7449468967) (lf 68725718491165) (lf 3260687) (lf 7449468967))) (node (node (lf 5436219409) (lf 1126004372998078634) (lf 1892455) (lf 126455917625396)) (node (lf 53330676293649) (lf 44535120453701) (lf 7449927727) (lf 53330676293649)) (node (lf 1384489) (lf 121510330671253) (lf 141304224768237) (lf 1384489)) (node (lf 35737416622121) (lf 121510330736797) (lf 3178801) (lf 35737416622121)))) (node (node (node (lf 1409392645) (lf 864788446912544936) (lf 53332689952801) (lf 3318163)) (node (lf 117110136348821) (lf 12819325103) (lf 128108407095464) (lf 123159530176596)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 1007735) (lf 8338730055520019054755)) (node (lf 129205167038635) (lf 6376104027) (lf 1148555359906676926) (lf 129205167038635))) (node (node (lf 1188972292932182020) (lf 3557179428) (lf 7181475939) (lf 1736788)) (node (lf 414347110381682700) (lf 9445602264933327044768) (lf 7315742765) (lf 414347110381682700)) (node (lf 99517145063587) (lf 53331750395977) (lf 1728691) (lf 99517145063587)) (node (lf 130304007577765) (lf 68725718605909) (lf 3326211) (lf 130304007577765))) (node (node (lf 918828891648401540) (lf 104465954128038) (lf 59380406698052) (lf 116559507521576)) (node (lf 4228128799) (lf 125908377247941) (lf 139104127639725) (lf 4228128799)) (node (lf 8412526037914533249156) (lf 1794259) (lf 16980599003) (lf 8412526037914533249156)) (node (lf 16040468655) (lf 139103322218715) (lf 3326229) (lf 16040468655))) (node (node (lf 14026940553) (lf 1564735) (lf 131407277777123) (lf 109963645616186)) (node (lf 123705863938193) (lf 40136872591368) (lf 13503584176538450182190) (lf 123705863938193)) (node (lf 26391030841352) (lf 990909030104334484) (lf 139105000063196) (lf 26391030841352)) (node (lf 3288703017) (lf 9298167940976811344028) (lf 3227973) (lf 3288703017)))) (node (node (node (lf 9463472261) (lf 3959857203) (lf 436900847076114464) (lf 3309935)) (node (lf 116560313360516) (lf 1581121) (lf 7449960491) (lf 139652204838996)) (node (lf 29140078338083) (lf 7315628109) (lf 1007715) (lf 29140078338083)) (node (lf 1053944579064422562) (lf 14832853203) (lf 141304224555201) (lf 1053944579064422562))) (node (node (lf 110512261111941) (lf 3557064724) (lf 13060772241828668530722) (lf 2064508)) (node (lf 121506840682651) (lf 55531042054213) (lf 8389501029) (lf 121506840682651)) (node (lf 125906229436579) (lf 6510223377) (lf 8523800679) (lf 125906229436579)) (node (lf 1062946280693907596) (lf 68725987057749) (lf 3227913) (lf 1062946280693907596))) (node (node (lf 1425552) (lf 106115288703145) (lf 130307766132933) (lf 139649252048936)) (node (lf 6375858207) (lf 954875284611965060) (lf 139104127393965) (lf 6375858207)) (node (lf 11342766243) (lf 51132995510293) (lf 17114816699) (lf 11342766243)) (node (lf 12819226791) (lf 139103053766813) (lf 3277089) (lf 12819226791))) (node (node (lf 7674638256168252833928) (lf 69823350956079) (lf 131407143526599) (lf 138550948364346)) (node (lf 1335331) (lf 7969930299079227113608) (lf 139654017663206) (lf 1335331)) (node (lf 8560081976655523119240) (lf 14967054535) (lf 572024230805094462) (lf 8560081976655523119240)) (node (lf 35737416572945) (lf 1826911) (lf 3342663) (lf 35737416572945))))) (node (node (node (node (lf 141839281831940) (lf 97318524526761) (lf 140202833862875) (lf 3293515)) (node (lf 46732801122323) (lf 11732696719070832476190) (lf 1071984270166769830) (lf 125357211287616)) (node (lf 2886000675) (lf 181426532859980) (lf 7449976881) (lf 2886000675)) (node (lf 58827831877675) (lf 1827015) (lf 141304358985919) (lf 58827831877675))) (node (node (lf 13221601413) (lf 1482931) (lf 8302034753247350751392) (lf 1277980)) (node (lf 14631256219) (lf 4362469408) (lf 16040943843) (lf 139653278580836)) (node (lf 55528894308389) (lf 15906480325) (lf 679987) (lf 55528894308389)) (node (lf 486415151055323172) (lf 14698569883) (lf 3162371) (lf 486415151055323172))) (node (node (lf 9887797121270329483268) (lf 101167217803412) (lf 15504007331) (lf 116558702215196)) (node (lf 720662262378037388) (lf 11953940561512800755716) (lf 7315497005) (lf 720662262378037388)) (node (lf 125906229469349) (lf 123709085524113) (lf 8389615675) (lf 125906229469349)) (node (lf 4228259887) (lf 68725718556749) (lf 3162383) (lf 4228259887))) (node (node (lf 5435957257) (lf 549471593488007194) (lf 1044961022799544484) (lf 105565196386356)) (node (lf 35736342732817) (lf 15503794375) (lf 8523735147) (lf 35736342732817)) (node (lf 15503515811) (lf 119311307530437) (lf 8389607532) (lf 15503515811)) (node (lf 26941189365801) (lf 123709890863261) (lf 3309863) (lf 26941189365801)))) (node (node (node (lf 1409359877) (lf 97318390276241) (lf 1843297) (lf 3277149)) (node (lf 10182981046450943836164) (lf 12953575599) (lf 128108608430249) (lf 125357748158536)) (node (lf 15235063971) (lf 15705260236) (lf 60480387940400) (lf 15235063971)) (node (lf 102816082665643) (lf 15101272265) (lf 1153061709118554302) (lf 102816082665643))) (node (node (lf 7231862348606289805445) (lf 1466531) (lf 9445746396616225063072) (lf 1523770)) (node (lf 3394345040695296950284) (lf 1153027620231119024) (lf 1941613) (lf 3394345040695296950284)) (node (lf 55528894275589) (lf 15906480269) (lf 2056371) (lf 55528894275589)) (node (lf 95119232770189) (lf 53332555817045) (lf 3252619) (lf 95119232770189))) (node (node (lf 95118293082253) (lf 1564857) (lf 59930162520101) (lf 102265856147496)) (node (lf 990878240020267148) (lf 125908377215173) (lf 68726792233005) (lf 990878240020267148)) (node (lf 125905692565637) (lf 5704933395) (lf 8255266875) (lf 125905692565637)) (node (lf 7449600047) (lf 105180088500219139439820828) (lf 3326223) (lf 7449600047))) (node (node (lf 10805715085) (lf 1126004372998078618) (lf 531485236082262086) (lf 138550545711156)) (node (lf 10625612834976808796176) (lf 44535120437257) (lf 8523735087) (lf 10625612834976808796176)) (node (lf 26391030841380) (lf 990910679573217476) (lf 1153060609606910172) (lf 26391030841380)) (node (lf 3288719401) (lf 139103053717661) (lf 3277119) (lf 3288719401)))) (node (node (node (lf 2483200005) (lf 864788446912512144) (lf 53332555735073) (lf 3342687)) (node (lf 117110136283269) (lf 17114325179) (lf 1925227) (lf 125358553464916)) (node (lf 1351717) (lf 6241755205) (lf 974947) (lf 1351717)) (node (lf 129205167055019) (lf 6241869907) (lf 141304359002337) (lf 129205167055019))) (node (node (lf 1188989885118226436) (lf 3557179412) (lf 6778806307) (lf 1835104)) (node (lf 414348759850450956) (lf 1153027619828400288) (lf 68726792478821) (lf 414348759850450956)) (node (lf 125905424130211) (lf 6510223437) (lf 137454121795762) (lf 125905424130211)) (node (lf 130303739076749) (lf 51133398294557) (lf 3350935) (lf 130303739076749))) (node (node (lf 385041) (lf 12953526453) (lf 59380406698020) (lf 125355600674856)) (node (lf 6375612447) (lf 117111747289221) (lf 139104127590605) (lf 6375612447)) (node (lf 1368103) (lf 1744981) (lf 16980598971) (lf 1368103)) (node (lf 11745452199) (lf 123709890977949) (lf 3195163) (lf 11745452199))) (node (node (lf 11879587985) (lf 35738356244527) (lf 128108608643271) (lf 116560715481146)) (node (lf 123708011454621) (lf 43985364631560) (lf 140203773485287) (lf 123708011454621)) (node (lf 26391030824968) (lf 990910679573102740) (lf 140754468831452) (lf 26391030824968)) (node (lf 35737416605713) (lf 9298167940976811278492) (lf 3293509) (lf 35737416605713)))) (node (node (node (lf 10000343173) (lf 3557187619) (lf 53332622835744) (lf 3342703)) (node (lf 1269787) (lf 35738356162593) (lf 4501501009324950700074) (lf 126458870415456)) (node (lf 55528894275619) (lf 14027432133) (lf 1007699) (lf 55528894275619)) (node (lf 1417261) (lf 16846135515) (lf 141304291885280) (lf 1417261))) (node (node (lf 110512261177481) (lf 101167217918116) (lf 15504023779) (lf 2080894)) (node (lf 121506572230805) (lf 55530236715013) (lf 7315693645) (lf 121506572230805)) (node (lf 99517413531813) (lf 12396644407632368042000) (lf 2056315) (lf 99517413531813)) (node (lf 1062944631225090188) (lf 53332555767837) (lf 3326217) (lf 1062944631225090188))) (node (node (lf 1187857) (lf 105565532881064) (lf 130307497435301) (lf 105564659515436)) (node (lf 1318945) (lf 1026932878649892996) (lf 1135037413930598604) (lf 1318945)) (node (lf 127004935774371) (lf 50583239802948) (lf 16846250171) (lf 127004935774371)) (node (lf 16040452263) (lf 123709890928845) (lf 3178789) (lf 16040452263))) (node (node (lf 1812111379) (lf 69823350956063) (lf 131407143526567) (lf 139650460008506)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 131407344877742) (lf 2617548835)) (node (lf 8560118005452542083208) (lf 1827033) (lf 572024230804963390) (lf 8560118005452542083208)) (node (lf 4362477609) (lf 69825498701915) (lf 3162443) (lf 4362477609))))) (node (node (node (node (lf 1335429) (lf 106114751783085) (lf 17114603743) (lf 3342667)) (node (lf 29139004465157) (lf 12953575611) (lf 1071983720075411622) (lf 126456722931776)) (node (lf 11208532131) (lf 1794253) (lf 7449747505) (lf 11208532131)) (node (lf 10994736874783114616866) (lf 122060287918278) (lf 141304358756543) (lf 10994736874783114616866))) (node (node (lf 11074183301) (lf 12550840499) (lf 9445746397716005191840) (lf 1376296)) (node (lf 1286173) (lf 141300197695665) (lf 16040943787) (lf 138553901154406)) (node (lf 55528088969221) (lf 13758931085) (lf 549504032302579762) (lf 55528088969221)) (node (lf 3984712917445207425036) (lf 16846119067) (lf 3187075) (lf 3984712917445207425036))) (node (node (lf 86321394720901) (lf 12819308723) (lf 15772442787) (lf 138548935098396)) (node (lf 8117288054694580748428) (lf 117111747322053) (lf 68726792429645) (lf 8117288054694580748428)) (node (lf 125905424130181) (lf 114912656949392) (lf 8523833451) (lf 125905424130181)) (node (lf 7449468971) (lf 51132995575837) (lf 3211535) (lf 7449468971))) (node (node (lf 3288604689) (lf 138001528610971) (lf 1062975421309026468) (lf 109963242962996)) (node (lf 53328528777233) (lf 15436677319) (lf 7449960495) (lf 53328528777233)) (node (lf 15503581351) (lf 119311307530389) (lf 8389607516) (lf 15503581351)) (node (lf 35737416622125) (lf 139103322218653) (lf 3195179) (lf 35737416622125)))) (node (node (node (lf 2483101701) (lf 106114751766673) (lf 53332690051153) (lf 3211615)) (node (lf 99516339626117) (lf 17114341567) (lf 128108474212521) (lf 138551887888456)) (node (lf 11476983971) (lf 1679437) (lf 7382630448) (lf 11476983971)) (node (lf 102815948431523) (lf 123709622493385) (lf 1153061709118423230) (lf 102815948431523))) (node (node (lf 1122313) (lf 12550824099) (lf 1859683) (lf 1572928)) (node (lf 414348759850500116) (lf 1153027620231119008) (lf 7315742821) (lf 414348759850500116)) (node (lf 88255274378863047984037892) (lf 8707854109071898083468) (lf 1859795) (lf 88255274378863047984037892)) (node (lf 130303739125925) (lf 68725987057755) (lf 3285391) (lf 130303739125925))) (node (node (lf 95118293049477) (lf 1515687) (lf 55531981545509) (lf 105564391079976)) (node (lf 990879889489035404) (lf 117111478853765) (lf 139104127639781) (lf 990879889489035404)) (node (lf 125906229436549) (lf 1745107) (lf 17114833147) (lf 125906229436549)) (node (lf 11879702695) (lf 105181121517887267174711324) (lf 3178773) (lf 11879702695))) (node (node (lf 10805715081) (lf 1126004372998013082) (lf 531485236082262054) (lf 139650057355316)) (node (lf 10625756950164884652048) (lf 43985364631620) (lf 69826438324271) (lf 10625756950164884652048)) (node (lf 216195324652584968) (lf 990910679573217428) (lf 140754468946156) (lf 216195324652584968)) (node (lf 4362477615) (lf 139103053652125) (lf 3350935) (lf 4362477615)))) (node (node (node (lf 4630683653) (lf 864788446778294416) (lf 53332622934096) (lf 3309923)) (node (lf 98966516703364) (lf 140200551866543) (lf 7449976939) (lf 126458065109076)) (node (lf 29139809902627) (lf 7315497029) (lf 974931) (lf 29139809902627)) (node (lf 129205167022243) (lf 4501428942933745877018) (lf 141304359002305) (lf 129205167022243))) (node (node (lf 92918464454789) (lf 29140413874196) (lf 7181492323) (lf 1867876)) (node (lf 88521223397525) (lf 1613893) (lf 59930565189677) (lf 88521223397525)) (node (lf 99517413499043) (lf 6510223433) (lf 1040503) (lf 99517413499043)) (node (lf 792728653582860428) (lf 68725718605853) (lf 3178761) (lf 792728653582860428))) (node (node (lf 148437157003280) (lf 12416622761) (lf 55531914428452) (lf 126455112319016)) (node (lf 4228112411) (lf 125907840311429) (lf 139104127590573) (lf 4228112411)) (node (lf 56628003282983) (lf 51132995624981) (lf 17114816747) (lf 56628003282983)) (node (lf 12819226795) (lf 139103053766869) (lf 3178785) (lf 12819226795))) (node (node (lf 14027071633) (lf 35738356244511) (lf 128108608643239) (lf 123157785346106)) (node (lf 123708011454609) (lf 43985364615176) (lf 140203773485231) (lf 123708011454609)) (node (lf 6789194545579406164104) (lf 14967054547) (lf 2089087) (lf 6789194545579406164104)) (node (lf 4362477613) (lf 9298154428528259072156) (lf 3211591) (lf 4362477613)))) (node (node (node (lf 11074084997) (lf 3557187603) (lf 53332488618016) (lf 3252619)) (node (lf 10404224882845128286226) (lf 4362584112) (lf 16040960235) (lf 139653010145376)) (node (lf 29140078370853) (lf 14832771277) (lf 1007667) (lf 29140078370853)) (node (lf 59926403964965) (lf 14832853147) (lf 141304291885248) (lf 59926403964965))) (node (node (lf 109960827576452) (lf 101167217918100) (lf 15772459235) (lf 98966515908636)) (node (lf 121506572230797) (lf 55531042086981) (lf 7315693613) (lf 121506572230797)) (node (lf 95119098552453) (lf 123709085556937) (lf 8523849851) (lf 95119098552453)) (node (lf 1062946280693858444) (lf 68725987057741) (lf 3178765) (lf 1062946280693858444))) (node (node (lf 5435957261) (lf 1531963) (lf 1062977070778040516) (lf 116559775957036)) (node (lf 35736342749213) (lf 1630279) (lf 1067481769849749676) (lf 35736342749213)) (node (lf 11745435815) (lf 50583239802900) (lf 16846119099) (lf 11745435815)) (node (lf 16040583343) (lf 139103322218709) (lf 3227941) (lf 16040583343))) (node (node (lf 5570207763) (lf 69823216705583) (lf 1071984270166999238) (lf 109964048269376)) (node (lf 2885984291) (lf 8560262138234951729288) (lf 139654017663150) (lf 2885984291)) (node (lf 8560118009301034123400) (lf 1777863) (lf 572024230268092478) (lf 8560118009301034123400)) (node (lf 3288670225) (lf 69825498701855) (lf 3195211) (lf 3288670225))))) (node (node (node (node (lf 1327236) (lf 106114751783081) (lf 17114587355) (lf 3178833)) (node (lf 46732801187861) (lf 106115691405487) (lf 128108608659657) (lf 138551351017536)) (node (lf 11476967587) (lf 1925325) (lf 7382859856) (lf 11476967587)) (node (lf 10994736881380318601250) (lf 15101272277) (lf 140203773386943) (lf 10994736881380318601250))) (node (node (lf 13221666949) (lf 12148170915) (lf 9445746397716005126304) (lf 1409068)) (node (lf 18143888236565) (lf 141300197695649) (lf 15772442795) (lf 139653412798566)) (node (lf 29140078338053) (lf 15906611405) (lf 2056419) (lf 29140078338053)) (node (lf 486415151055273996) (lf 9224371956933029675162) (lf 3195139) (lf 486415151055273996))) (node (node (lf 95117487743109) (lf 1515699) (lf 1053968771944571042) (lf 139648446742556)) (node (lf 990879889489084564) (lf 125907840344261) (lf 68726792429613) (lf 990879889489084564)) (node (lf 99517413499013) (lf 1728595) (lf 8523833435) (lf 99517413499013)) (node (lf 4228243495) (lf 68725718556701) (lf 3244303) (lf 4228243495))) (node (node (lf 5436088337) (lf 855786745484361882) (lf 1062977070777794724) (lf 116560312827956)) (node (lf 53330676293661) (lf 1646665) (lf 8523735143) (lf 53330676293661)) (node (lf 1035923583082487970) (lf 121510599237829) (lf 8389492828) (lf 1035923583082487970)) (node (lf 3288719405) (lf 139103053717709) (lf 3309867) (lf 3288719405)))) (node (node (node (lf 4630585349) (lf 106114751733905) (lf 53332690051105) (lf 3277151)) (node (lf 117108525670533) (lf 140200686117039) (lf 128108541313192) (lf 139651399532616)) (node (lf 15235113123) (lf 5436448837) (lf 7248412720) (lf 15235113123)) (node (lf 129204227498147) (lf 123159866671304) (lf 1153061708313116862) (lf 129204227498147))) (node (node (lf 40134926016521) (lf 1482805) (lf 6913040483) (lf 1638472)) (node (lf 414348759850500108) (lf 1153027620231053472) (lf 8389501035) (lf 414348759850500108)) (node (lf 95119098552483) (lf 1712209) (lf 1859763) (lf 95119098552483)) (node (lf 130303739125901) (lf 53332555816989) (lf 3293443) (lf 130303739125901))) (node (node (lf 112711552966797) (lf 1564839) (lf 59930162274341) (lf 109962437656616)) (node (lf 2214846491) (lf 125907571875973) (lf 130307900350637) (lf 2214846491)) (node (lf 8412490009117514285188) (lf 14698586323) (lf 16980599019) (lf 8412490009117514285188)) (node (lf 12819243183) (lf 123709890978005) (lf 3227925) (lf 12819243183))) (node (node (lf 11879456905) (lf 1126002723126591642) (lf 531485236082032678) (lf 105565599039546)) (node (lf 106113677893777) (lf 360328107062231048) (lf 69826438291503) (lf 106113677893777)) (node (lf 22542538801160) (lf 972894631594852500) (lf 140754468946140) (lf 22542538801160)) (node (lf 35737416605737) (lf 9298167940976811344076) (lf 3195205) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 1466419) (lf 53332622934048) (lf 3285391)) (node (lf 116558702747780) (lf 17114325167) (lf 7315742819) (lf 138552693194836)) (node (lf 55528088969251) (lf 5167947789) (lf 974899) (lf 55528088969251)) (node (lf 1053937981860438178) (lf 14967087323) (lf 141304358772929) (lf 1053937981860438178))) (node (node (lf 110510650499205) (lf 29140413874196) (lf 6913024035) (lf 1884262)) (node (lf 88521223397517) (lf 46734412161093) (lf 68726792478765) (lf 88521223397517)) (node (lf 125905692565667) (lf 53331750363153) (lf 974951) (lf 125905692565667)) (node (lf 1062946280693907620) (lf 53332555767885) (lf 3211529) (lf 1062946280693907620))) (node (node (lf 1433745) (lf 12953526441) (lf 59380406452260) (lf 138549740404776)) (node (lf 6375596059) (lf 125908377182341) (lf 130307497500845) (lf 6375596059)) (node (lf 1324114368627269666) (lf 46734814781461) (lf 17114816731) (lf 1324114368627269666)) (node (lf 16040452267) (lf 121510733455517) (lf 3211553) (lf 16040452267))) (node (node (lf 14027202705) (lf 69823350956091) (lf 131407277777063) (lf 125356808634426)) (node (lf 123156108116112) (lf 128106595147913) (lf 140203773452463) (lf 123156108116112)) (node (lf 8560118009301034123428) (lf 1777875) (lf 572024230805094494) (lf 8560118009301034123428)) (node (lf 3288702993) (lf 9298167940976408625308) (lf 3227975) (lf 3288702993)))) (node (node (node (lf 13221568645) (lf 3959840803) (lf 123709622460577) (lf 3187075)) (node (lf 120409073885339) (lf 4362584096) (lf 15906726115) (lf 126459138850916)) (node (lf 55528357437477) (lf 15906513101) (lf 811091) (lf 55528357437477)) (node (lf 59926672416805) (lf 16846151899) (lf 141304291655872) (lf 59926672416805))) (node (node (lf 1155085) (lf 828761849185206420) (lf 15369789603) (lf 102265050841116)) (node (lf 121506840682645) (lf 55531042021381) (lf 8389501005) (lf 121506840682645)) (node (lf 125905692598437) (lf 114912724066449) (lf 8389615723) (lf 125905692598437)) (node (lf 3288719403) (lf 53332555702301) (lf 3195149) (lf 3288719403))) (node (node (lf 2214731785) (lf 549473243359494186) (lf 1062977070778040484) (lf 125355869110316)) (node (lf 53328528793629) (lf 21878079559) (lf 1957999) (lf 53328528793629)) (node (lf 15503532199) (lf 46734747664404) (lf 2072701) (lf 15503532199)) (node (lf 8781505959783715651750) (lf 123709890928797) (lf 3211559) (lf 8781505959783715651750))) (node (node (lf 1220629) (lf 69823216705567) (lf 1071984270166999206) (lf 116561118134336)) (node (lf 3422855203) (lf 8560262142083443769480) (lf 139654017630382) (lf 3422855203)) (node (lf 8560118009301034107016) (lf 1827027) (lf 572022031244836926) (lf 8560118009301034107016)) (node (lf 4362477585) (lf 1576312652513886238) (lf 3244363) (lf 4362477585))))))
set_option maxRecDepth 524288 in
private def p2459260 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6ea3b2c18d04d11cde02681af0e3209b4134809f1009191e39b81b48c7f156c13443f1831e044205fc7f10c4e02fc3b2820507e10e5e1cd83970b190ca6193832903710fc63ff83f087eb0ea42b243f187520fc438686d50c7d0fc6403855f06a60fc41d4822910120fd419383290372062c36282af0b2e1b5432348198a5609423b2c0bf0752190436ac0870fc902fe05f87650752201c386862b10021b52403c3a90e1a0a143154765817e1b5440c80bf0eca073c36a83a900b2012c403819105261a2440584ab097206ec3ac86828ecb02fc36a876510332064400866e90330ea438648018452156c0c882688ecb02fc1e983a9100212ac3b2880b0d120a4c3f9866f009608640da81130461202e29e856090030ea440088078e1a19ba05fc62d040a02fa30bc625024618d205fc62d075202fc0a8c70d0c5502fe2af8353050a08a440483ef064e0ea41178773022602fc154825702a201fc3db4151817e0fbc194832703721dcc083831d1016185c4038150902f080c40ac20b00b1201e0de801d100d200636a81910ab620040dc481386ae0d6a05fc0ef017e202a406c80d00a9204621d8484901f0154075880d8b86187c2ea46178eb206f22f5c5eb00a9172630b85c890170fc440580b900b2062c136c26d0a56099a405c3f11016203419383ee901b0fc440583ef06521cdc0dc480b873a2024061804d0e3120261cd839d04d5201e03c832900960fd2402c55b0615200e026813d0375200602680bd0e3209ba1abc51f06ae1152230c13f087611823ffc3a90fcd1ff613887fb89be15e21ccc399072e0e123bec5350ef91fe60ca826e8fef0a2c02c47f5810e188a37ec20f0df91fce14b80588fe30ea43f7c4c10acd1fb62b2851b06b51fae18483ee8fd30cd428743f78e761b2a1f8c3f7060a0fc23aec0390eb91f9e29e85648fcb1cec11947e385721e123f0c12f031a06d23efc18d02211f7601d817c846f086411b47db8a7a15ea3ecc61f0b46000a2f8c61d0be116e630e85b88faf0824155406d80da006c01e47d5810e1ed63da82328fa70fac3e8c34d06e11f3e2a187cd878215923e5c2590485181630283028f93089412047c7824605ca3e2c4ab0ae11f0e1c48724874f0f541d347c1850a09423dfc435086e1ada3dec3b906b91eee28d835c8f1f0ae43c747b9866a0bd23dbc2350f6b148c1ae45e981de1c82102c20d040a0162100c2010bd201523d9c21900fe08ca2e2c5c500a91ec6217846a8f5f024411e431b8a5210ac18d836a8f5b07bc151460780aa181c30f85c28f5707d415147a984aa1e9e0af82508f4b039c151479182761e423d1c25304751e8618f831d0ae51e7e36d84648f3b14ac3cdc14304b208ea3ccc14904811e5e19284648f2b0cd420e47938a5608ea2ffc5ff06051e4612a823a8f1f10bc228478d8572115a3c5c15302d51e2605180ca8f0f10bc25e84528f0b115428f835e8f0707ec151478185720d823bfc1290d791df629b86a68ef7153431d47798912117a3bbc0a3018d1dd60ac82508c170b4423246018c1616b618185ad0c011dce02781bc8ee314a4162838906d50b3e16784628edf1464229476d832206ea3b5c2190d951da63a9814502f6117c2318323003e0b622fdc43b05c6121c24045bd88a614642b1404186660ce418180410bf6187c2de475587aa1d523b3c229050a09aa3b2c32709420c2a3b1c39d01411d86112823a8507015414185eb8b92185c2f5475f8972158a3aec14502f51d6e03980588b9b000c04585a30c3e17323acc14b026e001a3abc2d106d51d561a783708ea7051416b84628ea30d3c1b5474f80e6074402c45a58b4a17ec181474d885e114a3a5c1ff0e930ce4287474784d60e842c847458a7a158a3a1c49d09fa07740eb82688e830bc403182ec8e7f08cc2bfc52306bd15f62bf85110af91cf62a4825e8e7714742b2473980b21cb60c5872c8e6f062c02c473587520dc2399c2cb08b91cc627385068e5f149c2b846e58b2a1b922fec5fd06051cb614882688e57154c2ac859a8e5310142c64727831a09ba392c3eb069a0db2391c5530ab21aa2390c28700b11c7e2a7855106151c7614780588e3706340db4719845a001a38bc13504811c5626a845e8e2704d411d456b86460c842b547118a9a15aa387c53d098e158a386c5430ac91c2e28d85648e130b2c2314707885e1152382c5950a9a1c0e146858a8e03073c02c46ff840e05740be46fd840e016237dc13104751be6113823a8def0b8c24046f587760d822e9c6210ba51bce26a856c8bcb18842f2435186a214ca378c22304751bbe11182408ddb015418185c50dd718842fe46e9856a0dba1b1c52d06c6118a373c3eb0add1b962a6856c8dc70eec07384168dc31ac411d46df8aa614ca36ec43b091211fa36dc139029a001a36cc34d0a651b5e1f585708dab0f8c1e9830a8da70d341c246d1878e1592367c0910481172e2fc85b380aa16cc2e546cd8782105a365c11d04611b2609482308d8f03bc02c46c581ea0162361c12304611b0610c82328d7f06f40dc8107033116ae00180550b4e18842e245a9800616ac2d446bd843208c235dc3d50d730f9c18546b780060c0c2d4861d0bfd1ad62a185628bd3170c30f85e88d6703c402c46b18262050400346af87b20fb418546ad85960daa355c1f50539) (q (ReplayFast.packedGroup 6 0xcea0f1c50901d7137c254403f8c6200fc31582a50ae614d42b7883f0c4e22643b5862d0c521c7c18684d30c6a07c408f8873107e189c0f1856f0a9e14ac2b984ab0a9207c426e850f02e603ac3d080630af60fe4428889d884e18ca3d1c2190eef185c11841e38a9209f40f18579039205aa37ac1e1055d117641f865a854b1dec2b741b383e207ec32d403f807e18aa08bc11708a5015611187a2807f06cc01f862d0b3218cc29a8871089a152402a807f054a18a43b580870c4e188c06680c7009e026c444871f0ae212ac26a88590c6a185c0fe88870b890a9603f88930c59015601f805504431b0431440558c5a1664319853510ee21c4226854900aa1bd41dd82b5054a07c40fe86270b8a088431a814909aa1cba152c871089a152442c84ab062a15c429580eb0af615e4271850110a2039420e40eb84e2094c128823b02a6044c0b540558c5a1664319853510e211342a48623113a15ec2bc886309c60a9442c81fd0a0a015442885d5076e03ac20e42a5895615c42a882a5113e1dda152c4ab0ae215442a786370b3218cc221830b061a17fc42885ef05c20a9431384bd0c6a04e4397845d056a1d0431742a58e260a9427248598a1e216419c85c4913b09c41118253112608ec44f810504a1226e10c82608e971c5c00345e181ce0a7a272c1350ee60c2a0d9c03f04ee040e0fd829c807f18ec3bd85950b2618b431981fb113a1e94311810300fe00fc31486bd0106022444782a3022a169c0d3c0e90b8900fe2b886ef019a12ac089803f0366069c31341038c5a07ec3d28623113a1b0443b8629113615c425581030e96143c284833309ca00340e485c50b5e171c2f084e102ad00360b5800d02e1040e07c84ab113e1bbc0668113007e06cc0b586270206069244fc08d000d13962d385a90b8a13942ff489b8f8a226a44ec27501c2210a44dc1fb0a1e0d2c1ae84130545226613b8840912f0eac20b489582261bba449c22304a608f2308c1eb038e072c0b5844f0a11087e10f86110585224619983b708290c4e1ae831306bd222e44583fe911f07a4139829c911b13542b8488b86920e441ae422190ee0882444c34907560fec1ca488581a2034c2bd48718a920ff443848598a1e14241998858889b152413e84eb0af108862268523043e08841af82bf0b4d113622684ad110a1e12226c117024a169c1a58525089a0d7a443c4ad08ae221615e85c68e5f1cbc23240b381660d8401f82b50055220e13b88629103001404c487f8bc2055a43ec4e70a7215da43dc2e3090921e604c80cc895b12b4218845290ef0d241d5835c90eb1434208857c90e7138c256850890e309fc2bd445d858e121c22e486f8a9e13342b840c581460312436c205056521ae13c827b0b5d21a608f845290cf051c11d486587760d72431c54910ad21860a4823a90bf020c04486b690bb07c425e87e890b70eac1db860490b3138c2e3447d8876143c28684ab09be117423e82b505ba0bb242bc53909ce15e242ac147000d214e085853290a30fec1fe86ec909f07f40b9484d86960d72425c4d909a20c2a424c4bd0f19211e19986ec8007000c2f38184908b14b41c2484383f60a82420c1ef053920fe2b785730a9e154426c830a907b047c3a6483b83e2143a41cc11f0f0d20de0fa850e906b13cc23e40ad8782039c0564833809606d2418c1ed095e1bb22c2c42b0b0a108a417c18d0c7e0c2a416c43d0a6520ae04f855d0ecd20a610d821d0b51209e30f83290372188619283708c3f0c9c19183708c3b1df40b180068c2b08a4149855904d1184621985248c0712e432945fd8ace158c1da83c90a7e17fa2fbc22d04dd17b62988370874f15441d345b18bda16c22e8c5ed0ba117062f685c08b7717b42dd43038c220c0a001c611000517ce30885f28bc318742f045dd8c3a17722e7c61d0b9d17be30e85f68b8f18842fe45a78c42169a2e1c6210bdd16fe31085be80ab187c02a44398c2a10e2181c603060501562e180548b5f171c02a40038b5e000a2d8c5b10005209621d85328e7308a439c47478aba1d1a18dc3db063511862448460874f0d3c1d3476d89a21db2396c2290e591c5e11387168dff095c37f45eb852617aa389c2270e25208e05d87629043139c217846c90371eec2b2401b80361b561e386d48037006c311467585c611f22e4c5c900a917ae2ac8590833314d431d401b8c5a08bc1a980bf0036066433a82af0b2e18ec29e862b04321b042b1823100fe12ac08980cd036e012c026881a8517087410d81210b510a062f5828083330a2c3fb804b0192033404c80a3000a009418481988dd703241d080a28ceb006c3758675103f0ee40a846eb8e1a0ee4319401b8c5a02fc1a9822f050a006a306c3ff06061bac30645a78b4e000a0ccc1990369206e40d8058903b063c0db481b8312001a402c3b90ac11c0603987008c8f096c12845db87721f9a133c43f0221040629a81010fcd06ae2908452803708a4400801b0bb6013c0d5830b013e099a00dc8050c8e006a2edc0cd0b47009404c4497800604b42d1861f0bb504061e183b1043208cc044808306aa150c10c85250ac608c408084970d6d201e1dc870c8e6f114c11ac5210469191e02787368037191c06680c9036a027c25080990616006c18f8078900b06dc0de818d0fff013400347f18956) (ReplayFast.packedGroup 6 0x40c34245e9928e26320eac0050e4e063441989870e0207540da81130bd20a4c06d82711041262e2a986e6904319544c58821131b040c344498b90861a1a410c655128e210c34246558ca6195c4108654931319644a38654930f04dc4be81ba8c1704dc26b860a930b06340028727019217dc1f4830a92fb133c4be4833800a1c9c027804b0616156c39c41d5831a0014393822d025e1f84419804f061611140ea805893070014393855313030fac425857092ff04d4367497d89ae0c2a4bdc36b01760dba4bcc4b908ad0b1616283e906d525de014800680d715b4193856e80a3031c065806b00a11fae18387ea92eb089411e4973810a20a24b8c4d50aa215c2393c09f0aba1c6439345018a8e0fec2bb8501082925be1538100834b0a1c13640418082069228fc2b90a3d25b602681bc92d715ec0e585768bef156c2fb49698aba027c135463f894218fa4b3c4c512cb0ef42b3490b824204542d4480d8b7617e23efc80d01d908561168443025e1f7a108c5550aae0c2a02bc21100ae0852484c1ff12111bde12b86f6905f14b44744769845a20ba3aec75d0ed1081e12b820683d707ac48548cb8a82232a40ec4cf103922262a38888906b110441a481d826e20720b3c29d054609cc07485ae821b04340b34141828208fa4b1c4d10ad925861e783db06150aee15d812b08a9142e03380650a151d8e2a9826b0ec615c24afc15f11c905fe107817e92bb0ae41af4949850a08a412846f78dfa057c24589490ded256e1fd85ee8ebb12343ae49498a5e057c245894892b3057c245847e8e5f0b5c232872f087a1aea472c48911c91bfe266856c840f1bfc0ae820712b200740bb495980ae00f437f417b80de00f40bd429184520574148825092af023c00348e986d623a41b6495582521e1a19bc33701d2107224dc53d0aed060e27081830935254e049800692a3093c2c8494f84561dd24a6c52d06e1252e2608744929309440be803b0fed13be29c827909de15e24a3c53d10ad1bee11386fa928b12e43a248d18aa6234232fc68303ea197a4a1c2e305f9208625c874c8b5714e4410417f807605fa0dfc0e90536097c07e81bf0b55100e20185570b1901be0bb806f02f52506050826e927f021c3184815839e205249ec53d0f9924ee0a28133000d2346112826a83b3122c46841d583aa0764088493989aa1b921a8c55706a11e5e19587968df304e437c47bb8f76158249bc53f0966158a28fc35f0a3e114249ac335082922f621888bc926714a41b849119266046c0958911046602042d485fd098a12cc2ff891b876a246a488c51d0e7620a44884933847208c404080850a3a086c39d85a91223158c1da83c9122124c6118851d0ac508d615a807f046a11523eac3bb0fa90bbe17082ee925f1484361492d823604ac41485a71257020411949298462148422a4927823616a2492c12308ad248e46c853291a30b8c241406180c2018c287474f851a0ab43a782aa8f7b23442b144b78a7e12dc2b1470b87721c2c3de483183fe12fc4184921875a0ef42e349178466245c2b2491f8972114248ec3ad123715042b249198aca158c18c83ad0bfd23f60fc88fc922f01fc1d4836c922b06ac1184913897223d2488c4b30bfd243e091816a921b09e413d86ec921713a42864907895e241a484c1ed10621bb4483c53f0ac5241627584e30dd91cc619a8730851708cc14582388f6314e427387b092070ad422849018772159a20dc335083523e62a288f891ff0b8417648fd81d20a8a47dc34d06d523e62a386ec91ef151c2bb48478672211a47ac1230e99217e1d583b710bd23ce19a850c91e312f428448ef8aa20f542b748ed825208e2475c3890d5923a6013800691cf134c18548e588761202471c38906dd23861b8845b0ae1237e16b8006915f038414f419783a6065a3b2c22d0ec9065e08681968b97048445745bf808616fc2e242df88da11ac0aa85cb05bd23761b588db86da22c601382da896b12d445848d98456001a46bc2cb08c62356296836e91a712e446382b911a3146422844f589ea162a467c4b90acd2336228851f06b5232e1d88564919313042b148c789722012462c3c70fcd230e1dc85648203040431548c1878e206a459c34b06bd22c62188868820300fc2a18101116618c238ec2ad0566083438e4101807e040445885430ac613044608626916322c431840cf84ea033c14f48c184a621b245fc5430da1033e0678260917b17fc21985a8917307a413c829c8bdf17fc2f782de8203040431545e58bca171245ac44302c611fa080c03f0c6222d445c86290e1a0ee431981010b2e18ea45cc8b9116922ee31a88610c4d049615f81250f0922e62a185630972229c31a48b78ffe033245ac543116222ce31486c10d7a1c342b180830112045418c83b10b6212bc30248b18c5a150c2b283c70c460ec42b18319111e12bc0fd84c10972171c151829d0c4e18d413a81490b8a1bbc111805b00be227c0b8843f02a604440c48058915f1714456c1150b4d0f2e30083ca91570f0c454c4bf0ac1229e12982230db608ea08bc433022d229621d848708bd228e09c8006807f00fc31248a184ee0a7a44cc43f000d221e21f846490e705cc07d8170907f055c0b8403f807e18e2303c4ad110e12ec2e3430d8446094c1468250854b142428781c90c0e))) (q (q (ReplayFast.packedGroup 6 0x75624a83ff0aed074607485b2839f04f44b64021827a00840de41c18122224a0b7c1c102dd06c612c86fa80e706c40c6883300c6078c13887650a7601cc09a872a80e7018c0c686151066073c18384f903ba077c0f182710eca14ec0028727130e19b40ea807307ea084a039c18d000a20cc30a866d039e077c0ea830709f207740f182710eca149c116811303760744193807310f1084e0f0855f0caa001404c821301b60332109c2a30d061a14489866283bf063441981cf03c609c43b2853b060e185427c81dd0cda018c2af81d5000a1c9c4c381b50652044c08281350caa077c44080cd0d6606340dc84ab042619fc4028680842706340dc84ab0821078e419818d0cda18540e7830700c6157c0ea80050e4e261c27c81dd03c604d40da81bb03c212ac193831f0b3a092410a86a30d321df415080db019a084c03f869d07721eea10ac53d10ae1a7c34a877d0542201406d82130d35078e10a81e284931a144a38688842b2624081821483c7157c410865483bb0a140c68833040a06d409a8105039e0ca40ea800503be1b1c43c41cf800a1c9c0c6883306161da4222855b03ba06e425481cf03620d920eec8330cda07740f182870c99085608981b5040a1a0c091866283c7077400287270ed209c4031818d042a06c40f18684842b001439382850ed107760028727106619b43b4806303ba06c4138818d0c2a26220f1c6150bd107760d88299000a1c9c18584ab10660634336876900c6157c0ea898703c60a64255818d0bee09c4222855f045a04d40da811103a201cc03b805b0c2a09242ce8243104607ec002861d0542143c28481dd084e084c1fc87db0d45077624981dd0a7a202c2bd84eb110a0c441c886ec83bb1a640ee869c8427109c21583f90fb60e2c34c86a70f1e1a3a0f1c669131d07762af840b07721fac066807f0f7507460da8111039a084a0d8c21500c60014393818d1066261c2c2818d03ba07840ea80050e4e20cc4c3822d0886058c08881130c2a0a1c03181b10d261a0c351853d0e8a12bc25f8103054622e40b9856504f6017c1d886ec8363018c0c6822d0886058c08881dd036207440f0861503c6099443d41d1831a0774116844302c600143938833130e085424888b50902074415283810a650776116818d0886058c08881350c2a0a1c10a80050e4e20cc4c381b909fe12440ee88b489ff0634116844302c6044409a8215106606e430a828705c612140eec743054a0774323428783aa20cc0c680050e4e08140da8135050e0a143b4809906520332143c18d040a20cc0ea806301e61b1c14387650a7618cc0dc84ab100a18c2208c10304e21d9429d856283c712e42ad81e286cb185427f42a58ab6156427e426583a213f211ac0830b4d03ae43a82a080c7063430a80050e4e0634419898701f203ac11a87e1037206d4255884b022604d433586a10d52195c29a81fb02e605ac383874d124a143c2848519054a018c275887f10d508d60f08235026a04bc0828265045a0d94138864686cb078414e80ea846b0014393818d106608b40dd84ab10961aa428484e70d4a110c0b1811081d709940028727031a20cc4c3822d0d0e1a24341855304d209c4336864d109606e438081cf042601dc0dd81350a6a1a1c3318123046a0c2c1b2844501d50d962bc851d046108d61f6832d046a0332132c0050e4e06344198987040a1f840dc81b5026a212c33586a10cae24bc38341d5800a1c9c0c68833130e08b44bf898303aa110c10a860306ca09c43f88111022609940dc84ab102a19ac35086150d5214d438389250a320a941428686854b15ec0fd82a1121e05cc2878067110a0bac1878411054920560c6883304ca06e4255874503aa08544198603031a0d9413882850c2a2632132c22d03aa0d944198701130a099422186d88fe3058c0ea436583aa058c116897f000a1c9c0c681d50ed21d94294826d042a1fc441380b506ca191a3f8c2050c8d08560ad82148c070014393818d130e260c32b85858c061d1430a865883ab260c002872703aa1d943b485270ab2013c30585850cda194c32c89450cad19b640b87e08b0b08b44bf81d50eca149c00287270ed2182c4c1804f031a09b42c28169016a0d94336825b0a760944082872b8fe2158a383c1b9036a12ac08984528cdb063411686a10d4a19ac0b4825b04a223d408287f08b0b013c1f48529019a187c1b8882701b606ec15a81e1040a044c2c286a10e0e1a922c2c97905461a0a1b2c18d04da00143938769009e1d942948205055e06e43958323070e25ea0eac833130620540028727031a261c0ea81b9036a12ac089899083ab20540ea80050e4e06344198987130608b44bf81e10e02073c102898504ca016403b85a10b3a0f7c2c280cd06ca14cc08581bb095619b44c74815906620520eac83303aa205640a87e083ab08b44bf883313160014393818d130e075408981b503c20814336c2710cd20a74326466984e2264c3358669128e0a4c33649938246265a0eac83313160014393818d130e264c0028727031a20cc4c384ab0372081413881d50ca6265e081868283ab0014393818d106607544c28265095606e40e7805900ee06ec08584b90d4a10bc22a82b50c2a13fc254830b132b0fa4196499393162646142898f84e20a4c32a88210d421d3435248218bd2) (ReplayFast.packedGroup 6 0x151c482468181062132026c553111a0f641f6804d02961db41854669826a1c6a2fcc0e903e60a82006c00d006517a60a3824083a303840e845e58d120dc2011c02305b5172e03387de8b6b089436f45b19242171217bc2f705c915ae44785ca8a2f173c04540778d8201dc35e42f385e20bca23ec1f90b5d118e1fd8896825f04bc40b8174886705740ba4431824e16a203bc013043209dc2a48261114201dc14e410d845209a412881d3021910ae02f87de880707cc151437989aa221a1b3c52504c2098c21882730bca061218dc0dd01c616ba179c90b04250bc610e892a85df09ec45742ed89b2078a109c21304610b862cf856e85b30ae40918455048a1f8c218843310bd091615c88130f01081e07084168333154c2b640cf91c221bc3544045803a00a417d40398a6e18dc0cc8039040e101402285970d4901163168511008a18d406781df8ebe18e2067c20702be00e40cc84050d4618bc28a85110a2e15342c986690e5218c41388293057218ac119807f127e098414f835b0c46026c06d81de808b081c0af803903321014351862f008a144428b88e505ba033c31c82450c6208cc044856506b20ec417887410e4e16e4018424582be1b742798694819f057c36e84f308761014351854d0b2619a4231858d0d0a0b6418586b3048a0d4201cc0390a2218e406782bb8ebe18d2067c0390c7218cc17980cf0e5618c2103c0450c4907661788741006106fe297815f0d66236201cc199008a189401c862d0b2a0a3412b87d7040e1bdc3138635085618bc25e81290f1a18c201cc633033200e413882930c56076431885110a2e08cc0448083053a0a7c0df823083b3066401c82930c5609c402286250c66153428985110a2e0d342b586990c5e18d41198261053a0a7c11882bb00ef01ec0df4039808a18940af8633033214dc28b80770c620b8431a82330112020c1c88231022604a408d86270b621f642fc85b5006200e431782b9066a0bba01cc15f05c6076424584f70902110c00380590072082c0bc42e1887612242fd87150c5e189c19a81f508f901de0cc80450c4a057c319854d0a6e144c28b834d0ad61a64317863504660cd403f8391057601dc17082b506e21d5435c42e185da0bd4170880d006101de1a684f30d42164416e83790dd20bb2022c077008a06641b38597051a100c2cb8681051a0a640b4863906161014394858f0ab213dc362831b0c6202fc080436780ee05a428b863906ce1ddc179c6330a220bcc0cc85590c56155c2aa869086cf01dc31c86330a221d7c31a80cf05e7230c31840cf8876144428b834d0a6608ac119800700fe0b5c1fa837080ef066402285950a9a0a3434086a700d60c2a022c1990a22145c03b8045070e18b431882f3019e18e2179c54d0b260a1c39440458c5a011417940cf8466020c118856512160ec4393404586ce05a4117825b0c6618e4022843b0332144428b834d0caa18ac067888f0ac6159425784bf075a0e44376436785e610ec0cc854d00ee145c11886cb0226189c26a88a508ca0e3c1b3888c8baf1e94311442789ee0a5c2c8407780ee0bce0b48617084d01de0b4822f04b618b42f4835300ee102c29b85170d2618bc119878302061c1c49f80d10bea175c17080ed00ce00bc179469385c6121c2fd869302ca058c17f8059006e001a2f4c62d02d208bc12d8631069a066403b86690bd218e216ac4cf08c901de3198725008b18c40cc81fb0f4a188c3a7862b0ab20a4c114825102a605940b1816b02e201640038113023a00b40228627100209ac04f830b09ae0b543b9802b00ee208c196474f8a22145c067888f07221c1c2e24725869a18cc28b81fb0f4a08cc311807f0bd21c9431c46a78aae1a9a3a1c557080e164239ac2d70296119238ac13f0e291cae28888c28e4f144448388ab0bfd1c462ab86888e0f145c11982310026020c45641bf81c206fa380c1fb11e51ace244875c8d53154434446a7880e1632103c25702be1bdc244893b040e01bc02c46a582be0a3412b88190b191a561a686990aae258434a46a38716122c171884509011a8627984410909118e244843b1276118a34fc443105d18762ca854d0c391a7626684648857095c0af828d04a214ac2b5834d0b2a1a042c6840706f61ae421546918d121a4234dc555105915ae0af834d07120b8c2458385090220d42038443000e15ac1854699891210ec3a9892287ff0d4c35d83fe858b0d341c482c48d0315543404695870e1a2447d46938bf60d0c0b2805886370e1c18d468587c21a12348c5290d821c3403f87348d130b44185468589a61c42340c4f30e0519b62ca86e689ff0fa427f46698b2615341ee856e8cab156411485328c8f0ea403f87e48c8708cc03f83708c3b1d3c38146038d220f9432145f784e20a7a2f4c5110a2e245a2cec5110f9916161a688ea8ad700e4164894289f3135c27c44ff811e0b4c1b944f982960b54233417b891205ea254c36b004e0db2215c36b06da15ac458417b887624ec3ae817a82fb01c403b817c884f145c11844118a2612f443443ff8d2e19141f483d706150f260738794872303a40ff82a286cb0954121431f8a861d7a183c4bf12c90a9625f8566850f09c40814265897e0f242b34249868e14ca10ac92f08a5084e4b9823883c7154c2b841df8752031a0eec1490f91)) (q (ReplayFast.packedGroup 6 0xf2a351c12b124d11561db83ab06b21152348c5a10b1519b619780788c8b0a4c128459f8816167a309c33908390e5e35f804b00b101ae2c5856f072e01ac2b6849d061513ee359830a83af12940eb84fa8c1f047c0b5460b91961ada2fcc1010bd3036c3c145c9811a17a22dfc08d029a0902265c3c3099516d625281968997132c2b345ab87860af43f642a587860a9222ac8bd08a915fe40b81ce824f15fc0448127047115fe34885a886bb14d41ae457d80ba18c22a5c2250d9d146e2ad882c89db008c1b844a78aba14ca223c55d0d110f660a985aa8487090c11d8227113d0f262a9888c83f307e41a543c5845220044b4830a821f129c0878446873b01fc44a420b804e090209ec96901630fb4437830a80bb14d402e40a987760f22031c4890279017602e840b0152018c058862b0a9211340a1c57b00cb0a7c14e80650739018e27680b10c4601741f2840b015206840a180630c5207d431380730415060e258818287671534336439582d225ba0c1c54b030504060b4810086c3154c135432587b225c218bc43f0c150bb6113897e80470c9401140638c461aac313805d07ca0a8406d806284171aac3138623053a0a7c0ff81ed01b61f7c45b888500fe1474119414384aa050c4ba41a18206189209ec43b0e2902c60548103016103ae20186288163189414e829f03ea07fc0f680dd0c4e16bc05883470c5102a613b862b01d602a4276827104f609e402e840b0452154c31189690342189c39687651002001c185813d09b201641058772834307d415185cb0a1a143c26f84e7097a0bb2075c27701d618aa083c083043a08ca075c0a904f609e4276805d0aa6102c311862507ca07ec2b884ab0546172c28740a98152146c43580b1810e08cc18b857e815309dc27680a90c5609dc13882290c52095407540a984ee18ac27686290c4a09c42a9822904d223440fd827b04f2017420582a301c6026c0c080b100fe02a41208113020e0684189c8550c4d02c62e4860f0626222c2bb8395120a0f140588360872b0d241d9839481d7157c07587608a3707fc1a5c0e305450c5e109834b046502c618b80b08627146c18988f889db18e4276835c8a07080c02c44ed89da14f43a284b904f6140c3f383b1120e22ac484890d0546019c28684df05db18dc17686348a071f9c1d889070a7a22ac02e840b0c1a21f209dc13b06c90d7629e857906ba158a276c6390c4a13b402e81fb053a102c13d82790a7a22ac36881fb05461f9c48383b1085605c443981570b8e177a277c53d057513b631c862509ce14f402e840b03f6215c27786d10a1a09ec2e582a289cb051c3e4439d81a61f7a1bcc873107d0d76281829c8697005c41442e183ea23c211ac10b000d06ee08986a482db1d841ce897481d718ac31c89750aa600941348107000d02ee019816c80bb18cc2ba829906a608d431480eb022615d414c8353046a02ec392805d017618942f0862301f309540a140bb853215d42ed805d01d6044c37781bb0c46227c07c8227017618aa07cc2990aea03ac08985db0c72017437781bb0c46227c03f854910e221042bd85790c4e03e41d4840f05c20a842a7855103c2212c27240f981f221dc08986a306c20d7415a801706960de42d385a90c6a171415e84ec817718e42a982e101761fe435741bb81ce210a060c0c107b21abc425818f0375100e1a38626840f227c322405d84ee18ac2ba80eb0bb609c413c827b0806089408982990c7223442a982550482026c1348625040e0172201c1130de103ae2ba829906a603ac20143ed87da1c1a1cec025000d0d5e111825504790d1e1118790856f1d6434e420787520b820a1c6fb113d02ae11182550dc1017603f836106ba0d1c2da810f113e001c311800901ce02ac3d6841d062e01742df40eb846a18cc314859f028603ac1d483b7075615bc2b9853b0e3e184c26c85f90c4d050e13882770c5608a42a988d10ada15bc035839d0c7e0c2a075c6a301d621dc1ae83610a3615e442b861309be18dc15e82b70c6a040c317843b12b21892075c6a3040e01fc0a1863506ae12b41ad82bd0afa0fec428890501d5050e08186290c4a050c392c62506ca18a211ac2350c591c6e0e3846c8e0f134c2b846b98aa615ba309c5790d7215ea0eac61303a913b627685fe81d707b407546e98be20b02365c4d1032206da35cc3fd1209117e21e845e8d670fb42fbc4d90ae1018e2a9855f00c615c426c84d10616027c3ff80c8809b157c031804d000d08d631882350c66100e2ed863885db057c36e42358c6608d41d480770c56154c1704235846a18c43ea8622846b18c403b87b50d0201fc044862b0d96189420182350c4e1acc2af8063116e0bb406d85f6846b04642d4823488071ed434080890d96189403b862b0aa608c441482350d72189a11ac23510d603a420146cb85de23f445c85af12161b16414823085db08a42a9880104d6027c176830a8d730b84359c55f00c60fb41ec830b000e13440c888028d53151c1fd857a8bcb14a42ae855b0bc911f615182f308f91a7621e869c8d4f17142d7892d04251a9603f8242840f0ff410346a381d20a84034841c8d2b020c4594693827a05e211ac2ef053a0a7c0f281f30b5e171411a83b7081e23e42bd42358f6a022411a8691905204641184685845a1b7a2bec57d0af6) (ReplayFast.packedGroup 6 0xe543cb86730cfe09dc420865d037a078414e43a38aa2153c2938689074a153c2a8868907ce228c1d1862887cf15442a78529004a0c2c1f38370874b239c2324095814a02521d1c54f0aa21a242a985290d7618ac3d98370854312ac398422f8e3e1aec3b84211818218b2075c3a3074a14ca060c627011a0d4c1178007026a01cc10884ab0f5e18e4060884b01d615f431d8625007e07ec06d85090542137c13887428f5f0844255808d000e01cc1cbc6b50c5508461cb8817011a001c1a9857d0c7608443d78638842304d406082108f5f0d4c312839703c2023400380730c56150c15180db0f530fd40804397811a001c0398135036e06240c783968e670d0c07a8428826309540988159129e1fdc37e803b02e918de1a688dc884b121c21d873288430b8c31b4075884a01d421047a78fee0aaa34fc5350aed183e34f860e8c6710142c4460387ba15ba00bc4b9002d07162a481c481af152406b432587d60c92159c2570565166e1ee86028817102c2cd438f88160e3a07bc40b01ed0fce20583f287df102c1f745a188161682204c40b081110a621486328847108c3194425884a18ca210c4210c6503d607a86328803100431943d387a618ca1e8c3d10c650f3e1e78632870f0e1c319438b871618ca20fc41f0c650d061a0863286870d0c3194405880a18ca1edc3db0c650f8e1f1863287c30f84319433d867a18ca1efc3df0c6503c6078863287cb0f9431943dd87ba18ca2c9c5930c65165e2cb863281e703cc31945998b3218ca1c6c38d0c65120617184808f2304fc24c478f8f1e254a272c09309c91e3e09a80548dd312e409185bc8c130a2c48580890d8917f612b82a88677058c186430f861e0b04304833a802f158c28c845108a6159c13285fd002e0f1c374475b891a0b3a322c2290c890d8e16588d706c60dc204bc0c1012d1cae21d86d88e371ac402a43d98eee0f6412841a988861caa01ac4710a661d1c134847b09ee06a401a80588cab185408786548cb707c432d44e989d21c6a156c7fd04a1073615681cd0eb51e060c6807312810b4e16989948efb0ff444284168c6f0e241c2446983e21422087c469021d075e23481d68933126431b469f8d3e18da3bcc7a90c6d1dde3d386368eeb257c31b406380c618da17bc46905ed0436234810c8dbb1b7431b41bf837e18da213c4270c6d1a8635086368d331a6431b417b82f618da37bc6f70c6d19d633a86368ee7229431b476d916a18da3b4c8250c6d1a4e408863688c3118431b45fb8bf618da0b2c1650c6d056e0ad863682c7058c31b42e385c618da23bc4770c6d13de27b863689e713cc31b447988f218da221c4430c6d057e0af86368913122431b448b891618da243c4870c6d121624286368907120c31b447f88fe18da240c4810c6d11ce239863688e311c431b447b88f618da23ac4750c6d11062208636887710ec31b42e588d20b92247c469091d0b560a4843d05a900d601a86928863246c483876885e30bc418d843104251da613282f30bfd1d8613b86aa8d93153414685950b19000e2a4800283571b2409484bd03551d7609487368eb30a1411482688ea70ee446746a581ce1a922d8c27504e616c4386432590de0c94446868912651cfe044873f002e08e23a7c6fd0551037e1dd80de8e83072c286473d887e1cae11585328e5316543814715845a0a1438a41a58d8e06940c580b70371098e10c82628ad723f42b545618a820eb42b04727898220ea03cc01d00f1037e06f841685671bf4159472581ce1e0a38ac2570ee91c4643782d708271d5418543118982241c2b185670a1e15042098310885725f444341c7853a05ac0b980d1038e10aa11ec11f04791c2e03f870a8e0f0b2c47146fb822a086c11844b7823a12da305c1070c150d561aa8524896f130449843938726149224cc43b0ef103f625b84cb119617fa001c1c500261cf41308579093203f403d80028697241c48d82650dda24241a544f58aaa13d22f9c157058217cc2f1446f8a5215442a7861f06150556274815508dd196e08e816a839f12ac0e744478ab6111a329c53f09661582304c5f10c11192e03986268c1f0d34299822711d109fe37c895281af09fc13080d70af5172e284850f09d2172a0cfc19f0a19152e2a58622834b1b1c0c581a484fb2534232425f87d616120cac19504d1071613e825f038a15e2251c30506121372176c1f10c1d08f626385bc842315342b840c58122088c11e80c50946088c2a6857105da084424f86d88423084418542ed894615342b88091046b0d3430f421184461b3c0488305069e08443aa40c58946088c04880c5046a10fc1a683710d361c442994235818a128c048834d11be0dc2062c25509460704048834d06e20db41c48023046a194c00282ed05b60c14313864b0cb6189c0f782a301b60312329c34d094602441b88223000e00a4367464b8ca6192c34886568cb71a1c32d866f0d061a4626386b4846b128c04883710a96195401482348283088c12a8140842308444bb44a3869a128a108c21110a5128e11187af07d20f5c1ef83eb03820c2c2aa85330946092c3484109820a042412846f18446094c12846e180fa149235fc5431191117e267845e8d4b0f043ca450380de140c0bb423f92a608fa09ec54d04520a4c09e43cb8bfe150448c43118622)))) (q (q (q (ReplayFast.packedGroup 6 0x1d144a584ab0c4e1e44273885710fa09ec20688310a1911ae2ba82990b3e15f422dc6210c021aea22cc6250c7615f414c859f02061e0c13b80e70c56262c31144358e3214ca199c1f50bad0b7e1ee8570854f232c2b285670fda206c29f8315002a0a9a0aac4e7066a0ccc0d381550aee14642a285ef08d50556273833506720ccc1fe82df086a21444ad8154834b201410284ab034a006a225c54f093a15b20a4c1490c4d04de09b8626887f110c003442180ba1bca209c13f0c4d0fb626085088643211c2834183886a060a0dfc1bf0eed0ab6190815f037e0ab21d6c3ad0a0215821d9c3bd11510d6e4b580670b890cae0af817a85eb137c38042db92ae18f2021c0430b821812162c7f304a1073e14c81690c4e01a410481ce84bf095c087c61d0c75014612b8229050a154c3ac8251021e097c0cb843d00a1043e2a987590dfe043c028c2290aa61d9c02880eb0141097e4468229050a1d9c0288809014108ae1c386d2844f0e1c31841d38d6218a20d3c3fb11ed039607081a6819f0eac1ad40cb80ba0f94446402381ca16ba007c63107d6008c31382270cfa003c02e80cf10de0fb433281d301961c44344834f0e7a001a0e9c07f06161b044158670801f1a2c00781c10cc9003e1d9868f025212f43a6800f0c9e1dfc0e98670844f089c318822b0f8508d60fb87488457097c38f808f0dae137424f800704561b62099c1330d29089e1628630801f07c425e806105da1f1c08b89250a12143c2758333001e17ca0e9c55300a1008e011863082f307c425e850e816312ac3f4405184ae074c142874e8047014401180b0819f017436b83eb07da02443ad80cb08b61b3c113800681630704314402380a20fac17380b100461b5c294855300ba15443c4402387d6033c11a80230e2221bc0658689000e0d3c2b4873c81970fac43784128047128c1f584dd0fa2128417380cf0ad20fac01180cb0eb2028a067c3eb0ae611bc37340b1811e001c02883b30656189c05887b302f21b5c25580ce82f3154c0bc40cf866a143c0f8822b019e1cc4221834d0db21b7c0bcc05d0ced033e32c87150cf502c603f88ec80a3189c0288663019e01fc4ab80b10d0604a43bf866f0aa61b5c255873681630fac02e80b1087e0d3c21040cf80a2198c19583eb0c4e1f4c15a834d05b61b5c2558323066a0bd4287802d03c207c4326844b0cbe1c44067845902f20564003444b8252115a16dc71f0a9a0c8c2cf857280a30fac04887d101220b9c377802900a21b5c191845b05b5014601483eb0a52154c2a880a300a10cae195862c88431b04342866e879f1dfc313432b814a16640798797079e153c2a8830b07d615cc3d0832b0dd622720cac55b045a06521b7c59907ba153c2b742cd859a024c1b743938a7a1d1425984c504621f9c210844b072617fa321c4b90f79184e06e86ec86db0d341c3836c87470e341d1417181d2184a006c00d02e110be21789030c850a9e15382c28f3714fc2a085fe80d314240348506839b073437842ab8c0e17120e6c1cd0555074e3ac82290d8e074c3e043098eda0c24242445582be122c22a440987121022034c06904011e5e2cc86028f130dc4011878885d310bc27387b108a20ba42834793870e23ea3a8c2230db1056e245815a8d2b10fc36e446387f6151c231896b00ce1df4407440985c61024369452187aa1d4222ac2570fee1bf43ee437586ea0e52130c5210a32098203bc69508a9019610c82770a9214d403b857b038a0192219c8a10866029c36044338a9209dc44d4203840610ca13ec27d000d1b3606c86cc89b70e1c1a684da86c712341b1427d828a0b5c13e4127824e03f23b8c6bd0a5604642d4816703e607942d743cf8aa60f3a325c62b0c46192c4ab45bf8b7e228a2a5c54b0c611d6e04987108e1305143ad406780ce105a175c093000e18b40d8862480cf019c20a417384ae166417581728dff095c0af89488dc3083402381bc82b7056c22184808dbb12343844127820e049a356c3ad0dd912ee1fe83fb10a212ec42c467f83960a7232ec0f100b1188602e856e8c03017437f45f9885a12121e8c3d107c20c2a187c6fd05610bae3fb80f50565090e358824282e71bf41554061897a047c0f8817308ae143c030800f05d60c3a0a4c1490ee517a62f4889c8b3715941d485f88a5709d445744db880a0e12184c2e309210c16182830909b50e6617183988a4b09ec1a5452381ea01621e6c60107991266263874c887310142c6442180721a8c225821d0a4a01f411943e7807217fc145882906061adc21c86e0879f166c2b743a589be19d21d1c34f079e1ab21cac2230a650146028862101950c461a6842085830b04153c5f10bfd092615a824906b5072e15180d10982142418881cb06950176153862900ba044c2a9835f8d7a18aa190c15f0db90a9e36d805d80ba18a42a8854f0616149c2698465056a0e8c2a982a70466148c10c835f0ce50a9e29384d308ca0c843cb83a30aa2154c03f893f0f12188a02ec71f0a4e134c23283210746154c2af87930ae601743ce82a7007d01763bd8793074a0e5402e82550c990e9638f84d3072a0e8c3bd85530a5619cc328879b0932220c33f43958ef60e8c38f84d30a4e119419085530f2615cc1ca83a500ba18b21d2c71f0a4e134c23283210ef60e8c3c985530ae6) (ReplayFast.packedGroup 6 0x257201bc02b0a6a18ec146862d0fe609c401c86290a6e1444081862504aa057c0248489057500ae00280390c52088c29a863b0a6e14443bc8625005617ac2c8858f0e8618ac294854d0aaa0c2c31c80370b2e18b40228631044e0f6c25480070f261db41688490808b0d4c2cd40378c7200e431485370a6a18ec2d086bf06760114313402b807218a411185370ef21894002862f0a6a18ec26f802b066a1c0431686c904a600dc31c4045800e051c02a40378a0e1c9c25c88ba805714d431d853709ee00e43148223004e1444015838100b20df4022858d006e038a022c5810a6500de1fa8074805714d431d853709e613dc26f80390c52088c3bc86250a22136c318802b0b1a15342ab8639061601641a080370c5a148c129871d1192189a01bc3f50bd100ae2c985970c7218b40fd86d107da14243118627097203043cc8634804f001431785350c7614dc28985270a5a10ec31a8027006e00ac0228591087211e42c983850c72089c15c891e808b14dc12585350c761fcc13880390c52009c01b830d0c5a00ac21d85270a22011423881a100931ac403740458c6a16242c981de806f149c23d89508057009c29b843b0a4e14d431d8037049600ac23c8590806f14dc29a863b0a4e009c2138059007218a4186862d000a088c12882710342110c003852d0d620504037895308e60e3c1c240278a6e110c21d80050c5e00e431482230a6a18ec2028027061a18b40038383005609442c384830922050444f89530c4602a4318402b807218a429a863b061a18b4002862f0a6e0954312849105ea120a013c537087e14d431d84050a6e057c31280050c5e10ec31a80390c52088c42e8627049a219a002c5350c7614dc1718045000a00ac0b280270a4e110423d847512a2101c02c830b006e0b2402440278a6e009c18885350c760114002802b012e03e43188153007218a406586250446145428880e90c6a231c31c86c90c5a07ec176816b0c4e044c12085c900fe219431140f982ca0b8c1c5824f00b2164401b834308ee0bfa013c0970a6e0114002802b02ca00e431485350c76088c28883f9080a101c02c86d90c620dd40138639118e18d4074c14d090e0b3a013c0390c52011400280e9004e25dc37740e9808a00dc02d80050056054c29b80390c5214d431d80cb0c4a0b8c17382f905fa0cbc19f847706161ca4249862d03f6003420a85bb10b5025e29b8045000a00ac0b285350c760b8c28885290a9a15542ab863906160b2404b8675090e18d4074840500b200dc19f82f90712231c31840e98a6e0b8c2888311070a18c4463838a812f15542ab830b05920594171847700b200dc024c33f05f5011629b80450c6a17ec0b18006808b14dc21f80070a6e00e431485350c76032c31282e304460cec0b1862d090a07ec26f82e10c4e14240038135087e12ac25c86390a9a1c5c2b886d9012d00ae29b80390c5214d431d80cb0c4a17ec31a80070056051c2088626805700e431485350c760c3431685370bf618d406582e30d42189401584850a4e14b402287430b1616441fc840506f61684166863108221b8c31384fb0c45011629b80390c5214d431d830d0c5a032c14386248057011429b85350c760b8c350847109ee00e4314822300b200dc1a8830b00920cfc164802b05f2227c1c583770c4614cc2ce80e38a9a18e2022c537007218a429a863b01961894186862d03f617ec31a82e30446120c26f84f7000e011402c80370a6e0b8c286832f04160bea022c007028e0114313832f097a20da065c2e3044609540af815b09160b140be806f008a001a039c62300e618c406580c1108203e431240cb82060d5c31240738c460194062863a80cb15f40398639019618ac13b80650c52038c074862307d6024414f80db069a1f0c27680cc81d3032c31582770bc20182071c27b00c1032e039863900c215f42ba82990b3e262c31185e104e208a42a986b90ada18fc35d40738a7a018448e856505de1d1441883bd0a6a0a7415180e9081e243424a849a80c3018431c80cb0c4e14f42be85650e8a0ea425581d501c6188c0a1827104ee18ac32583c500e6013c00380cd09fe107c16941438a6a050a0eac27906b9038e030863901c6149414f40e380c218e429e85350aca0ed43a2831901ba038c2d981d50dd9032e030894b0c71018603085530c56032c3b08626819701842a9862b04ee01943148103068e1892032c43300c901862be83dd00c218d4130862905be084c31383c901960e9a109c57d0d561eac13c86d70c460bc418d811904250b7e2be80610c6a12ac26684d509a6189c18581f50d560d3c13b862b04521424273876884c315f416f80610c6a12ac26a862703ea1424273857d00c218d421d875081570d3c1ca406184c201840d5862880c315f41a98061015618921d3c623086618aa130c6270afa0d4c21a862b044e14d42be82df09a20f742fb830b0a9209dc2bd83f9074e026c1308458886b15f431382df09a20f742fb830b069e11bc317838d08b212a4216843488df15f41a7844907ba0b9c23788db0a4111be1c3857c845f153c11742d585aa189a235c88d0c4d11661ee82df0bee12ac268830b08a20ad4290440d869a1a6213dc27b0aea116431281fb0c721d1415184bf095e03a407088b90d5a1f9a13dc53508d618e429e83ad0fce)) (q (ReplayFast.packedGroup 6 0x18ec2ca87030c3a1b2426f844b04a60e84314830b006a189c26c8239003e1fd201ac1f111e100ce00e862d004e000c01185530ece026c31a86310c4a222430385b70bbe00cc313883902f207c442484bd0672142422b811709d60afc0ab80ba8067008c31a801d0c5a000c3188625006a18a40198089024900ce013862505b218b42a987670136222430384ad00ae00cc02d8738806716dc01985c502de1f1a02bc3fd11221b142ff4035850a154c3b2825302d9008e00e862d06be18a402a889304a6009430e863b00de1c4c003401f803a18b414685730d5e13d43638205055d003e089861700aa18a2001c01f0c6a017400e80230c4e000c312862d03e200d4314876b0c561d640c0800f023a12ac0d1400f803a18b400180230c4e007c31a8625006a18a41a9800f0ed618ac11482850ec500d61298034806318a43b5862a803f00c402b8571045e007a02bc4ab0892008c25180230c4e000c31281f1004e007400f862d107a142426f803f0e0a18ea01fc575081100c601186270006189408f801d003e18b401386bb07aa153c018849d0e521e1c204403187aa009c37288390811008e00f8031004618d2018c05d0596223415b86ba8047000c00e862d006218a42248617004612ac35e862b050a200435d81e28047000c00e862d006218a422486250c2e085200fc0030c4a007431680270c5e007c31a80230c56154c3ac828504521d9c19a81790c4e200435d81e30bee12ac0d6830b00aa03ac314842d0c2e114a011c62f003e18d40018625004e0cd401181790c4d008e00e862d004618a4018c78f1125008e317801f00061e8a00fc01d0c5a000c0138625000a017422d85950c76007c3158031004600d613f88928063009c02e800504a6008e3148871089a1dac31384d5111a1b5c1d486230f2a0bcc011401f80ba08a4395801d0c5a0174114845b0b2a18ec013834d0a361aec15085708007007431680510c56095c1a98005004e187431d801f0c52000c31a80350c4e003c0188622806b017409f84d50412223439781b70d76063c00340318432152406b81c5055a1af411984e70306004c08c8081034e1adc2618320803f05a417588928007007431680510c56095c30e863b0a92009c0b4800510e211343bf862700060fac00f82710fee15ec2bc805b09c6080425d401f8412095c4a783d90552255c2f686c7000e25dc00f8202800700143bf862704121134438821904ae188c35e86a70466000c02d827101ee0aa200ec02700ca18ec2a6801d0c5200c43158293045200fc31a81ab0c4e09ac400876500ae1aec03081e30bee188c1858725069e1d1c00380eb0c4a195401a40578c6a009c31481ab0c4e019431d82930a9a1d9431887d50c460f1400384d90afe18a4032863b0532189412d861703f61e2c322403f806218ac11480650c7600fc311813d0c2a1abc34d84a506fe17aa01fc0310c56007431480270faa039c31882a303c207ec0fa86250c4e04fc1e486cb0d7500c600e86290432019431d854d004e00fc31887d50466188c04180890ee214ac35e8627022615ac3128391009216e435180310c6a2234357845f0d3a123415a87b90c5d01261c8852b02ce07b42d7403f803a18a410c80650c761534002803f0c460fac02480570c6a06ac31386d7130212ac1a7842f0351015e00e8629000a00fc03280490c7615341a6873c8093188c4ab83eb06a60864032863b0a9a009c119852b0d7a004c1c880490c4e1acc36b83250956134431a830b02361d542e682b500fa01ec228851906cd012635e811302521dac0fa86350c4a0d8c13e80b10c5d00fe00e86290432009c00280e7007e0a8c14f823304e2070c13a808501021af43b8862702d2009c07380650c7615340ff86a70b6618d424b8063086e03ec23684df0a0a13842c883f908320ebc1df8604807f009c073862505460a7c0f4827508f9007601380490c4a07ec3d280490c4a07ec11180650c76153401382990c4601cc138803f0c5618541b080610c4e015c00e86af032e1f1409e85090fd218d426f862f107221a417185f8803b153401384a1032a12940c981e3000e227c2c88059075202e405e86ef07f20074336841480c31acc1e2403f8c46019431d80c50c62088c01f8627018217243a5403f804e188c032863b018a18c4039827304ba012431282230a9a157c3c180db03a200fc30d83a90d5e124c0308635087a09242df869c80c320e427882e08093009c1a3862706660954121402b8a9a01aa013c049004e1dec31d856d0ade0f4424e8632804f012401580610c5a009c02a889304a605cc012806f10da03d410287a680df189412986350a6a189c0a78839087e058c378894904e218ac2a4857909be0c22024c5930b3218ec030862c805700ac314404588aa06fa015c02b0ae600ac013856f0d7218d438f862b09b20f3a015c3e107ca0f741e8871f0c46258c49f8627005612ac266875d0c6900ae1f2862307ba24fc0cc86c10c55009e310860107a1001629a863b007218a4002862f00560fe42028335004e18e40228631018a188c1e08414808b0cd41dc8414806f12ac3cf40278a6a18ec0158027007218a42a6837f072900ae0138005007218a411185350c7614dc28a802b04e20a3431680370c72153436c8631034218bc12a815f0d6205ec1b2863500fe) (ReplayFast.packedGroup 6 0x1e60b781be808f011c193831d00f2017a02bc05700c603e2101c1ad03760ac2100c02304d107fe384800682370e1c08d41fd8712183c1cc803e83df0b940b341b5836a01620f6c1ad037d00c6018862482f70d3c0bd41118cde01bc08880f483c7012c06441df8a6a21c425e81f1089a006442c400b802a002c3dc41dd811e001a0dec185031206f20ebc1890382075c13440f580de03d404f826e838306140c481c082370d3408d8636811308e4118808904361ada086c18902190446293811083ab023400340a5814a0fca050c0a50141030e06186228193032431140c7818e188a078c0f10c4507461f18622839f0f4c311404b8096188a047c08f0c4502360468622816b02d431140ef81de188a0e6c3eb0c45013e027862283970fa4311409f813e188a05cc0b90c4502de05b8622838f15d42cf41c58aea102a0e1c57509f907062c8863a837f163431d41bd8b1618ea0ddc5970c7506e6279863a836f0a5431d41b5851e18ea0d9c2970c7506be144863a835b0a3431d41a58b0618ea0d1c5950c7506862ab863a833f155431d41858ab218ea026c04d0309055629c8154833b14f42bc4081826e020207ac22d01e903de11280f68337088c3bc419992a6187a045c50d0a120cd4260868c8093086402482330462173c2ee80130115065e32e862283030604311418b831618ea0c7c18f004d064e2c9863a8323094c0e6418d831a18e20c7c01d031b18c41dc8565123a24043f6873b0a7e0c540c685c70c5208c422782a707721e5419a829b0e8203920c6c91d12020a7c14e80e11061010e48d893712ce010a0c5c293012d0626149863a83030f7c3c94119853214f449e811880330eac00c41198232188a066c0cd0c4505f60e086228127029c00d4069812601a20bdc229094d05d61eb862282e70f6c3ab416f880a18ea0b6c82b0c4505ae093863881230244311416789b618ea0b2c34d0e0d058616583a3001d055e18185e680ef01dc185415380ba11aa022c2570089053e1ef8622810305840408266829b071c15140f381e6188a0a5c0a7055d051e0128068828714d410c83928283018c03a830a81ef0d3c07b40338066254a045c12d00030004045405383ea19fa017c053005e0de209fc84103de072a09ec4c103ea232c1528907053a0a8c48085ad060603442ec861901da014c278850a82771e340dd851e826b041c46582a5120e18242ff4045808a0caa097c4c11201003e09b800e8183024c087852f018104a636d805b08c903de29480f701ea001a092c08506260902090c8bf0422190208dc323064e0daa08cc1a50c4d04561018626821f1cd431340f98dc2189a07bc4e50c4d03d63c0862681d7205c31340e990da189a071c4610c4d00b6016862681af04ec31340d38a06189a067c19b0b69032e0978626818b077431340c18f32189a05ec4f90c4d02ee40e862681671d9431340b1862e189a054c19b0365029e1028626813b0ca4313409b904e189a00dc01b0c4d025e4008626810f1cb431340858e2e189a025c04b0c4d011e0238626810706bc31340818312189a03ec1910c4d01de268862680eb133c313407383361372037c18d0c4d01ae104862680d3066c0a740678372189a027c04f0c4d018e26b862680c31364313405f837a189a02dc4d50c4d015e0a5862680a30834313404d833a1ad40c340358ff61212019c6690c4d00b622283f08057108431340238316189a010c5d10115007e0da8626803b000c31c401986920fec2a383010a6a15dc27588890efa0d6c43b80cf126a019c20b85af0b86174c00a80a700f616a410f809c801f10ac31340098d1a161434b400580ca18b2001c027000a007431680030c62003c12b80510c56006400f80210c7615242268871055a18d400482710fee1aa402d82aa8013001412b82ad0c6a057c4a786f10dee18a431780070572091400480770f09008600e862d0b2a0a34015401f803a18b4007825f004e000c3188019003a18b400780510c56095c0028549089a21c4273886310fa069c138894f000e007c0c188470642143426181f710a1007e028862b0c4e0d1c31481cf0c46021c11b4019803a18b400780510c56095c0b48027000618c4002811300aa18a400f825f089a21c42738863034e09c44a780070046189c03482090956073c1548021037a188c06d80190776021c05940238306211c0cf8320803f044c02a862900a218ac12b8027021e15240af811304ae001415686350252189c104817702ea122c016862f05721ee2007c027000618c400e862d000a189400f8113001e015402e86290242047408a862709aa24e4446863b07521a0448585a70bea008c21d877308ca18bc15a833511fd008e273815503d6143420a841d03fa034c2d7401f803a18b400f8023114e18a2011c625003a000c3188027003e008c31381f10c5a001432d876b02a618ac114803311e61434284862f095617ec37281550c7500ce02e801d0c5a137c394863b09ce1da41c086928047017400280270c4a18b449c888d0c760ea401a86290066188c2318023009a138c275862b10e2211c20e880f00be213a01ac22304a62182019c0870f6d008e013862d127218ec0d3805d111a0ea4311804d0d5e18ac249844d10e2211c286841d03fa203a00fc01d0c5a000c31886250c6a008c2a987670066))) (q (q (ReplayFast.packedGroup 6 0x254c223855d001d006e006843b084a121c00d403f801a1b6c048403b835e00ea008c449001b000c008800d007e013649e8638802301340348631007e00440068067039a01940e3845c80cf01a4033800d0e8a01f2048c0910ddd019e034806700fb0034032868680e7024416d4067897218d2012c257050a0092014c4ab00bd008e07780a70e420164011802900cd01a600180730c720044034807f012208843254069801a004431a88930c52050c3158285012e01a407780a700b2021c01185290aba026c1854073809a18c2034c0610406031c04f830a80c3072c0ba830a809b000c31c800d0a7a00fc46386348083055c026402187ba23bc0108572807f0324277800c806b09c410540258522007e0d9820a802f0164011826c8023005c31a8011003e2174064401f80c2010400f871b0cad007e020801105ce018431a84bd004a166401a803f0ca20f7400f403f8f1a0e7428f40358b3201840088635097a09640d8813b0c620dbc1ee86030ae614a40cc8072804b010400882e700c218d425e8335004a141c26f803509220154449876d028d00d638d8060804b003431a84bd05d100460648061001a18d4012883900061a3400882e30c620e24369803f073e07f2012c061001a14d431a84bd00821c6c327825300aa224c0898025000e042c082874d0ede0424171827100690106002800c80330db42548094802307c431a811f001a12f400c801103be045c25a8457060611a411a8179057e179c275890510a2061c06f8040803f046c2b9401b8cea03d424081db0385005e006870f0c6900461db84c9002d003600e801f0022007c00e801b001a18d446783b902fa18c2023c18504521bfc3b381d707420282014c0b704d9006e0148635003a05a4034800d053218a430b8911035a1af43158185040a08a40db807d00a2012c07780070036011c318864b019900a600e80290c6a24443144029803a01a40068635014602bc318862500d6084c0d78029055102be00682570c4901f61358269013e01f41854029835e03bc01440ad80fe1b0432540a38c6a00743a9801e80ef013c196406d888206e423f406980d207c431a811f00c200340d6878b0de101a6030806d001a007c31a80770146195c26389010ca206b4378889300aa058c03440a3801a01b403081ad033501de051806180c218a2036c635107218d4056801f00ee01b431c4077803e18d40068077015a12f405784990d22044c31287cb120202440388672815f12f432b82590e9a044c3e58091040e1a5c09d81310d1902b603b80a38346003203bc00d003e18d400189550cd612640368691023e19843248071835e095c05a406d898e0f042b34061835618d2006c0030019010e10281d50f91005e15e88cc801b18e4316801f001a18d42d0806106a6010c31486b100da005c048836480db12e4352854b072d010e25c85bd0c86158c46786b50256150429f83bd0c56010c1604061897224043184043866a06f4283402180c201da006c003001900461e0820e801b189431c862d001a007c31a8021044608f40088091024900860068353003e18d4010862880230f0407385e11236194c15188fd12ce07a437680d5015a02bc00880428043048c2de84b3098a1b0c11c8929123a087439d80150c0a0f04010400d8c4a18b4318801f0c6a18e40fd83b911a612e42d58653100a15840b885090f36171c2dc800d03921bb4072841701b2210a01dc1bb0dfa00ea00fc06d0ef6007c0dd820880db007c05c806d0cae18d400f81bb032219ac091816f03da061435e867880db007c0dd863502de07b429d875e807703cc157402781e606ec0d6814a803f007c10680c3004e18a4111825503a608ea013c6350186007c31c81ab004e18a4358825504460d3406983650312254c0ac894f02de059c1c38059019600ec036807105ee10a40d281a8804f244418f814f0c56192c11481b7009603c4066401f804e18c40618635003e05ac314816f04aa088c06480cf0d2218aa046c3c70fdd007e31886350186032410a86b1044609540c480eb00b208440cb804b01ae017c00f808d060a1284003830b040a074405181e2842b18a425c8214836f06dc02c4215820e24542b385630d460f0c3cd418982ba06220fcc35300a5030e312862d018607e431a4213863e18aa0dec4df037907e60648937123607e432181030f0609943088612842303241e388ce841f233c31a40c38c4a18d4061823d019108363bd820c8193009c31c40c38c6a009c31c84b90dd218a435a862b0186012c078820f030a03240ea80cc841f009c31c84b90d6a18ac0e781d103160c2a014c02900b108360c98602829b07ec0a64205830a03220dfc1850192001a061c20500b102e612b81bf035a06ec12b852302ba206410440b585220164077820f055102760dd80f3035a095c1874029830a02cc01181b704da02e405b80b5000e17b4014801e80df012c06680c3013e0fbc04e804700de001a105c06b0bf903d624f849d0ce9032611680f48107027c0f180c90e42020c136420982de07b20d1c1a30321081611281b68407072c02780cc8403139c1f641bf8dfa080a0c8c1ad032103a607480ef014e1e9a0d9c0ef00b106260d98250819f06140c481c104d2033c12840d38d6209541b2895302b2034a0dbc185036e080207cc19f037d) (ReplayFast.packedGroup 6 0x6cc040862f0f2a0ea402b402380460d3401883a9039605d4037830b0cae1dac33c8229019d00c61a6802300ae046c312811d047200c403f80d480af021400340238036002412b853909ce07140d3804d01d218bc045873103ce07dc26084c3096221441e68934801b016c02e80c10019002600180090c71003e265806101f9002602a800f00ae008c004863100970f1c0dd86d50e1a012c33040578fce008c00483c70c61008e00780230a7a0fd40634023871a0d3409c810b037605bc399830b036a03e200fc6b1022e007c297823e801f18e4004800f00ae008c318405781220d34063813307120b340068395073602944a9832700d2034a00fc6b10211003e004801f0c5224fc007401f801204cc03f8629001f0f043f2400980aa18e4004800f003e12dc004800f003e011600d81f1098208041f68065037606f200fc01f0c5100ee14c8092803f00bc07982990089003e004800f003e049c00f803b0ca202440c0401f81e60a6400f802f009f024c328403b89821d142b18567007614742a183a9046619cc03f8056805f02441c6814f026207741b9400f8036002414c8649001e00bc333809d0a7a1304100887d10ae202c0fb81e701b20a041d883c303061bb2017c14f00ae045c039400f803e1922004c009001e008c12988930186081a011c70b1125003e0078009103e18e200fc07d00d604b412b817702fe05743fb801e801f003c00480250c72008c314402580e2095c14881b3038a0aca011c3b900dd003e00d800906a60a140b68025012e013c024830b0cae008c017800f0e45013e2ed804e80130024318400f838a139c0aa86f50a1900260be82e700ce01643358657001e1dac33c8285026607740ca83ff0011003e04882e700c6003c0ba800880b3016403b806d00de0ea4063407780da1304032828502da065418581cb018d01b6048800f02ea031a02cc05900d901be1fb862480db01cc0994067822e018e0ee813280af045c02b4059818e191c099405781ee02e4003402f810e015c02c401b800618e4031802f003618c41e388bf0fde01d446040378c62231431c402f80de018c00d806700aa18c431c8625006e01dc317806d03f600ba036c0670c4a01b405483ed0d7e137c337816f038101de00d806300ce01bc02a8625006e18e4318808300ee05342b181130a8618ac09e804280ef0374033862501be01b405483a507d900de031801b0c7218c406f83b912021fb415a803680df018c02a800480db006c318822300d21bbc0ea812102c60442033c15f01ae047a017c29d0f06241c46582a501a2169418185d50bc600bc0764063803618c4314863900ce018c00d86310c5218e4317816901ca0b740b582a5120e041c465873f011217fc35b80ff0b7208cc0ec8359056a01b42b34067803618c4314863900ce018e09a862480bf02f4185405780a2015c04c806e809f08a40b6818b036e0c2c02b81be809706b40c28078808b01dc0228100802f1a5c333806302da0a140798017012e0c2c025804f014e03342d1805e80ef05b41428017012e0c2c0258095067a01da041c4ab098203d2033c15b00cd00ae2cc802a80eb01fc062862a80db12ac0714063896e1942025c1cf03a20c2a00bc06300ea005c1854029825a085c28e81b70ac603ac025802880cf037c09d40658d6a198200bc1cf002d01862f880ae808b0ea405f870d0ce5005e04f808301de1c8400b402d839a048a00dc00300ca0d4c31c802d008a18b400d813f0c49006e31c801b026e061435f862a808b011401cc4b70c4900b631c80650072037c01684ab00c601d4185817b072d00b6312801b01be043c46c802d0a6610c40cf81a1015a018406583708073006c06f815f01e204dc096806d03420282016c34f000e02c40b1812b005a0c2a00dc00300ca006c31c8005008a189425b8005008a1894218814f015a0db200dc065003618e43178005008a189429e8039075a019a042c0a3011e1f4202ec05b021e04a402d805d0ae2001c1b4808480cf0ecc48386fb12320414005828a80cb18a40a08639000a019406f822300ce02dc0b180ab06a6014c316411f84aa047a055c02d0141019e06f81a1015501964a9835701be0d4c312862d00a6019401f80670c550286065830b00c602820a1c2550c49050602a8628801b2264006405780ae003209dc1ff001904e60b9800c80930504006401180220122060c0c1001904de206800c82670594006413182c20032094c12900190206040800c825b104c006405b80b60032015c02b0019038e071800c821f043c006412b826e0032092c2d5001900de01b800c80130024006412382a6003208fc32b0019046e39e800c822f04cc006405d80ba0032085c3a30019042636e800c820b00441f340f786c6003207ac149001903c6244800c81cb1dd400640df8876003206ec4870019035e2fd800c801f003c00640d58bca0032069c8870019033e28d800c81971a2400640c78b0a0032062c0c5001902f605e800c817702ec00640b181620032061c6f9001901d603a800c8173051400640b78272003205ac011025902be00882c280c7018c00640a385ae0032050c4650019026e233800c812b0b1c00640918596003203ec48d0019015602a80698db60032022c0450019019e0fd82a301ba223c1a54065801a089406280f70a66)) (q (ReplayFast.packedGroup 5 0x159431281d5075204041118081032d00363188001118222fc03a400988060002003c01b001614dc00186310002001440383b9118618ac3f6881b00fe0054062800f066e0d5c31287ad1082038400340038016000c064835300a6006c00180090001000e00e800b0006003407383c1002218bc3e6891d054610742f0853f03ca07cc19886cd0dd90046000800b0006003407387ad0c4a050c00f400d8016000c0738001001a18e41e087cf0ace0a8c31584ab03c200cc0624007803614642a184e90505000e01f80018036002c000818f031a032431886290a6e001408388cb120e0a942ff80890e7e1efc305882902de03ec119846d09be0704315870d0a860d52000c01d001607e40028007000218e40c980208003006c0038001000a18a4218862503de042c0248002800f001c00e4003825a02440014007801600041e086a50c5e024439285670c4a12ac096800380fa026a000c01b000a00b431c80070006002c1a980050c520e4448380010c4a096c08185b1002e18aa000c00b060e241c1e585dd0b9e00140b480110c5600a411982310026000405a401780360614086400b800618b2004c00503de01a4048810b071a04c4092895311aa0282003c02f03dd0016002800380aa000c064801b0012000c003800b05ca012c0b386308017002c0038003013a00e4013400b8016001c001801b00120b9402581670ccd002e0018007013a19240228026800f000c064801b001614f4001887d0c5200644a583f9000e03cc29e855f02d200ec00b87a88033006c29e84e70a6e067443e891b120e0994011400b8006002c4a580c88017002c001802b006e002c001802b0c72000c29e834d070e15941d480188017006c001802b09ce18a414c80f30016195c29e869f07f2013c003c0f300120e1c1a6814f000e04e421180510689002e0158639003603cc29e800a800f006c1728387069a053c09c84a9000e02ec18584010455008e06c860c801700d442b40038006009400586290c4a10c431c400b80360024012848f004618a400580390c71002e00d8031066a00f431586390016189435e8307120e247437d81eb008100f60d6818502da025c059805f000d009601180250c72011c3e7862a804b008c0128031007a18ac35f8638807b006c19a8257035a0024172812d00d60aa406d80ef0366107420d8189022a0ea41fc8531007a0e14042838e801718e42a186c1120e201c48c8263001601ec28b40238006008c026812f0c71013601186290c720ee408c81508047000c0114031801218ba011c6310c5200c40268022806318e400d81c5001224f4074894704e2091c05382af01b6) (ReplayFast.packedGroup 1 0xe8001000618c40468001000e002c00d81f509821eac14e80d10b950006003800300020014034800d008618ac2a180090dde)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459260 : (runProg 6 (evenMask 217) (s2459260,get4 s2459260 0) p2459260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h44 h52 h56 h58 h60 h64 h75 h91 h94 h107 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u3 := (R (R Z3895 u12 12) u76 76)
  have u67 := (R (R Z3896 u12 12) u76 76)
  have u33 := (R (R Z3946 u12 12) u76 76)
  have u97 := (R (R Z3947 u12 12) u76 76)
  have u39 := (R (R Z3949 u12 12) u76 76)
  have u103 := (R (R Z3950 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2459260 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1203,(R u107 Z2409 107),Z3666⟩,⟨Z446,(R Z1574 u27 27),(R Z2644 u123 123),Z4072⟩,⟨(R u1 Z821 1),(R u37 Z1875 37),(R u56 Z2862 56),(R u1 Z821 1)⟩,⟨Z1023,(R u107 (R u75 Z2211 75) 107),Z3239,Z1023⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1254 57),Z2482,Z3868⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u101 Z2736 101),Z4156⟩,⟨Z878,(R u101 Z1936 101),(R u57 Z2927 57),Z878⟩,⟨(R (R Z1097 u30 30) u150 150),(R u101 Z2317 101),(R (R Z3316 u120 120) u124 124),(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1339 u94 94) u122 122),(R u121 Z2525 121),Z3965⟩,⟨Z696,(R Z1734 u33 33),(R u56 Z2768 56),Z696⟩,⟨Z904,Z2052,(R u57 Z3111 57),Z904⟩,⟨(R u7 Z1135 7),Z2345,Z3380,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1470 u30 30) u157 157),Z2590,Z4018⟩,⟨Z768,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u56 Z2807 56),Z768⟩,⟨(R u91 Z954 91),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u91 Z954 91)⟩,⟨Z1182,Z2369,Z3501,Z1182⟩⟩⟩,⟨⟨⟨Z35,Z1219,(R (R Z2432 u79 79) u103 103),Z3691⟩,⟨Z460,Z1583,Z2677,Z4078⟩,⟨(R u65 Z845 65),(R u101 Z1901 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u65 Z845 65)⟩,⟨Z1050,(R u107 Z2251 107),(R Z3258 u123 123),Z1050⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1274 91) 121),Z2486,(R (R Z3942 u12 12) u76 76)⟩,⟨Z663,(R Z1653 u94 94),Z2748,Z4167⟩,⟨Z882,(R u101 Z1940 101),(R u121 Z2940 121),Z882⟩,⟨Z1106,Z2329,Z3321,Z1106⟩⟩,⟨⟨Z286,(R u91 Z1372 91),Z2541,Z3981⟩,⟨(R Z702 u94 94),Z1751,Z2772,(R Z702 u94 94)⟩,⟨Z908,(R u57 Z2070 57),(R u57 Z3118 57),Z908⟩,⟨(R u7 Z1148 7),Z2349,Z3386,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1495 u94 94),Z2594,Z4029⟩,⟨Z778,Z1819,(R u56 Z2813 56),Z778⟩,⟨Z970,Z2161,Z3186,Z970⟩,⟨Z1187,Z2373,Z3545,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1230 u120 120),Z2444,Z3756⟩,⟨Z485,(R u91 Z1590 91),(R (R Z2699 u120 120) u124 124),Z4133⟩,⟨Z859,(R u37 Z1907 37),(R u57 Z2919 57),Z859⟩,⟨Z1058,(R u37 Z2278 37),(R Z3263 u123 123),Z1058⟩⟩,⟨⟨(R (R Z162 u3 3) u12 12),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u57 Z2493 57),(R (R Z3951 u12 12) u76 76)⟩,⟨(R (R Z677 u30 30) u142 142),Z1657,(R u56 Z2757 56),(R (R Z677 u30 30) u142 142)⟩,⟨Z892,Z2022,(R u121 Z2944 121),Z892⟩,⟨Z1115,Z2335,Z3327,Z1115⟩⟩,⟨⟨(R Z296 u69 69),(R (R u91 Z1389 91) u123 123),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3990⟩,⟨(R u7 Z713 7),Z1755,Z2788,(R u7 Z713 7)⟩,⟨Z914,(R u121 (R u107 Z2102 107) 121),(R u121 Z3137 121),Z914⟩,⟨(R u71 Z1165 71),Z2358,Z3420,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1553,Z2621,Z4053⟩,⟨Z799,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2832 u39 39),Z799⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R Z2168 u122 122),(R (R Z3209 u94 94) u122 122),(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨(R u56 Z1195 56),Z2378,Z3635,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1242 57),(R (R Z2459 u64 64) u176 176),Z3824⟩,⟨(R (R Z490 u73 73) u76 76),Z1606,(R u37 Z2716 37),Z4139⟩,⟨Z869,(R u37 Z1913 37),(R u57 Z2923 57),Z869⟩,⟨(R Z1075 u69 69),(R u101 Z2307 101),Z3306,(R Z1075 u69 69)⟩⟩,⟨⟨Z183,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2511 u33 33),(R (R Z3958 u12 12) u76 76)⟩,⟨Z682,Z1726,(R u56 Z2764 56),Z682⟩,⟨Z899,(R u56 Z2031 56),(R u57 Z3010 57),Z899⟩,⟨(R Z1126 u94 94),Z2341,Z3353,(R Z1126 u94 94)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),Z1431,Z2579,Z3998⟩,⟨(R u7 Z725 7),(R Z1760 u97 97),Z2799,(R u7 Z725 7)⟩,⟨(R u91 Z945 91),Z2135,(R u121 Z3144 121),(R u91 Z945 91)⟩,⟨(R u71 Z1172 71),Z2365,Z3472,(R u71 Z1172 71)⟩⟩,⟨⟨Z386,Z1562,Z2632,Z4063⟩,⟨Z811,Z1866,(R (R Z2853 u103 103) u120 120),Z811⟩,⟨Z1019,(R u107 Z2201 107),(R (R Z3233 u64 64) u191 191),Z1019⟩,⟨Z1199,Z2382,Z3651,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1209,Z2411,Z3668⟩,⟨Z450,(R Z1579 u27 27),(R Z2645 u123 123),Z4073⟩,⟨(R u1 Z823 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2863 56),(R u1 Z823 1)⟩,⟨Z1032,(R u107 (R u75 Z2214 75) 107),Z3241,Z1032⟩⟩,⟨⟨(R u65 Z68 65),(R u121 (R u91 Z1265 91) 121),Z2483,(R (R Z3939 u12 12) u76 76)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u101 Z2738 101),Z4157⟩,⟨Z879,(R u101 Z1937 101),(R u57 Z2928 57),Z879⟩,⟨(R (R Z1098 u30 30) u150 150),(R u101 Z2320 101),Z3317,(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1340 u94 94) u122 122),(R u121 Z2529 121),Z3971⟩,⟨(R Z699 u94 94),(R Z1735 u33 33),(R u56 Z2769 56),(R Z699 u94 94)⟩,⟨Z905,Z2055,(R u57 Z3112 57),Z905⟩,⟨(R u7 Z1137 7),Z2346,Z3382,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1472 u30 30) u157 157),(R Z2591 u122 122),Z4019⟩,⟨Z772,(R u107 Z1799 107),(R u56 Z2808 56),Z772⟩,⟨(R u91 Z958 91),Z2145,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u91 Z958 91)⟩,⟨Z1183,Z2370,Z3505,Z1183⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1220,Z2435,Z3746⟩,⟨(R Z462 u12 12),(R u91 Z1584 91),Z2683,Z4108⟩,⟨(R u65 Z847 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u65 Z847 65)⟩,⟨Z1051,(R u107 Z2254 107),(R Z3259 u123 123),Z1051⟩⟩,⟨⟨Z87,(R u121 (R u91 Z1276 91) 121),Z2487,(R (R Z3944 u12 12) u76 76)⟩,⟨(R Z674 u142 142),(R Z1654 u94 94),Z2753,(R Z674 u142 142)⟩,⟨Z884,(R u101 Z1941 101),(R u121 Z2941 121),Z884⟩,⟨Z1108,Z2330,Z3322,Z1108⟩⟩,⟨⟨Z287,(R u91 (R u75 Z1373 75) 91),Z2548,Z3983⟩,⟨(R Z703 u94 94),Z1752,Z2773,(R Z703 u94 94)⟩,⟨Z909,(R u57 Z2074 57),(R u57 Z3123 57),Z909⟩,⟨(R u7 Z1149 7),Z2351,Z3390,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1496 u94 94),(R (R Z2615 u52 52) u179 179),Z4032⟩,⟨(R Z779 u12 12),Z1831,(R u56 Z2815 56),(R Z779 u12 12)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R Z2164 u122 122),(R Z3205 u122 122),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R u56 Z1189 56),Z2374,Z3610,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1233 u120 120),Z2450,Z3757⟩,⟨Z486,(R u91 Z1592 91),Z2700,Z4134⟩,⟨Z864,(R u37 Z1910 37),(R u57 Z2920 57),Z864⟩,⟨Z1064,(R u37 Z2281 37),Z3293,Z1064⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u57 Z2497 57),(R (R Z3953 u12 12) u76 76)⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1658 u94 94),Z2758,(R (R Z678 u30 30) u142 142)⟩,⟨Z894,(R u56 Z2025 56),(R (R (R u121 Z2945 121) u122 122) u123 123),Z894⟩,⟨Z1121,Z2336,Z3328,Z1121⟩⟩,⟨⟨(R u7 Z305 7),(R u91 Z1421 91),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3993⟩,⟨(R u7 Z714 7),Z1756,Z2796,(R u7 Z714 7)⟩,⟨Z917,Z2117,(R u121 Z3138 121),Z917⟩,⟨(R u71 Z1167 71),Z2359,Z3443,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1555,Z2623,Z4056⟩,⟨Z800,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2843,Z800⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R Z2169 u122 122),(R (R Z3210 u94 94) u122 122),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨Z1196,Z2379,Z3639,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1244 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨Z599,Z1614,(R Z2722 u181 181),Z4148⟩,⟨Z873,(R u101 Z1932 101),(R u57 Z2924 57),Z873⟩,⟨Z1076,(R u101 Z2310 101),(R (R Z3311 u120 120) u124 124),Z1076⟩⟩,⟨⟨Z186,(R (R Z1336 u94 94) u122 122),(R u121 Z2516 121),(R (R Z3959 u12 12) u76 76)⟩,⟨Z685,Z1728,(R u56 Z2765 56),Z685⟩,⟨Z901,(R Z2033 u39 39),Z3105,Z901⟩,⟨(R Z1127 u94 94),Z2342,Z3359,(R Z1127 u94 94)⟩⟩,⟨⟨Z334,(R (R Z1446 u76 76) u124 124),Z2586,Z4002⟩,⟨Z758,(R Z1761 u97 97),(R Z2800 u120 120),Z758⟩,⟨Z947,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3149 121),Z947⟩,⟨(R u71 Z1174 71),Z2366,Z3488,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1563,Z2633,Z4064⟩,⟨(R u1 Z814 1),Z1867,(R (R Z2855 u103 103) u120 120),(R u1 Z814 1)⟩,⟨Z1020,(R u107 (R u75 Z2203 75) 107),(R (R Z3234 u64 64) u191 191),Z1020⟩,⟨(R u56 Z1200 56),Z2385,Z3661,(R u56 Z1200 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1210,(R u107 Z2414 107),Z3670⟩,⟨Z457,(R u91 Z1580 91),(R Z2646 u123 123),Z4074⟩,⟨(R u65 Z840 65),(R u101 Z1891 101),(R u56 Z2869 56),(R u65 Z840 65)⟩,⟨(R Z1046 u5 5),(R (R u107 Z2217 107) u123 123),Z3247,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1268 121),Z2484,(R (R Z3940 u12 12) u76 76)⟩,⟨Z652,Z1650,(R u101 Z2742 101),Z4160⟩,⟨Z880,(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z880⟩,⟨(R Z1099 u150 150),(R u101 Z2322 101),Z3318,(R Z1099 u150 150)⟩⟩,⟨⟨Z284,(R u91 Z1368 91),(R u121 Z2532 121),Z3978⟩,⟨Z700,Z1749,Z2770,Z700⟩,⟨Z906,(R (R Z2060 u103 103) u120 120),(R u57 Z3116 57),Z906⟩,⟨(R u7 Z1145 7),Z2347,Z3384,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1489,(R Z2592 u122 122),Z4022⟩,⟨Z773,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u56 Z2810 56),Z773⟩,⟨(R u91 Z961 91),Z2147,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u91 Z961 91)⟩,⟨Z1184,Z2371,Z3519,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1222,Z2437,Z3752⟩,⟨Z483,(R u91 Z1586 91),Z2689,Z4112⟩,⟨(R u65 Z849 65),Z1905,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u65 Z849 65)⟩,⟨Z1054,Z2260,(R Z3260 u123 123),Z1054⟩⟩,⟨⟨Z141,(R u121 Z1279 121),Z2488,(R (R Z3945 u12 12) u76 76)⟩,⟨(R (R Z675 u30 30) u142 142),(R Z1655 u94 94),(R u56 Z2754 56),(R (R Z675 u30 30) u142 142)⟩,⟨Z887,Z1957,(R u121 Z2942 121),Z887⟩,⟨Z1109,Z2332,Z3324,Z1109⟩⟩,⟨⟨Z290,(R u91 (R u75 Z1375 75) 91),Z2551,Z3984⟩,⟨(R Z704 u94 94),Z1753,Z2784,(R Z704 u94 94)⟩,⟨Z910,(R u121 (R u107 Z2093 107) 121),(R u121 Z3132 121),Z910⟩,⟨(R u71 Z1161 71),Z2354,Z3412,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1497 u94 94),(R (R Z2616 u52 52) u179 179),Z4033⟩,⟨(R Z780 u12 12),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2821,(R Z780 u12 12)⟩,⟨(R (R Z993 u52 52) u148 148),(R Z2166 u122 122),(R (R Z3206 u94 94) u122 122),(R (R Z993 u52 52) u148 148)⟩,⟨(R u56 Z1191 56),Z2375,Z3613,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1234 u120 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3773⟩,⟨(R (R Z487 u73 73) u76 76),Z1594,(R u37 Z2703 37),Z4135⟩,⟨Z866,(R u37 Z1911 37),(R u57 Z2921 57),Z866⟩,⟨Z1067,(R Z2299 u173 173),Z3294,Z1067⟩⟩,⟨⟨Z179,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2499 57),(R (R Z3954 u12 12) u76 76)⟩,⟨Z679,Z1712,Z2760,Z679⟩,⟨Z895,(R u56 Z2028 56),(R u60 (R u57 Z3000 57) 60),Z895⟩,⟨(R Z1123 u94 94),Z2339,Z3351,(R Z1123 u94 94)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u91 Z1422 91),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3994⟩,⟨(R u7 Z719 7),Z1757,Z2797,(R u7 Z719 7)⟩,⟨Z924,Z2124,(R u121 Z3142 121),Z924⟩,⟨(R u71 Z1169 71),Z2361,Z3469,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1556,Z2624,Z4058⟩,⟨Z804,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2847,Z804⟩,⟨Z1017,(R u107 Z2197 107),Z3211,Z1017⟩,⟨(R u56 Z1197 56),Z2380,Z3644,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨(R Z620 u5 5),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u101 Z2729 101),Z4152⟩,⟨Z875,(R u101 Z1933 101),(R u57 Z2925 57),Z875⟩,⟨Z1083,(R u101 Z2311 101),(R (R Z3312 u120 120) u124 124),Z1083⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z1337 u94 94) u122 122),(R u121 Z2519 121),Z3962⟩,⟨Z687,Z1729,(R u56 Z2766 56),Z687⟩,⟨Z902,Z2048,(R u57 Z3106 57),Z902⟩,⟨(R Z1128 u94 94),Z2343,Z3372,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z338 7),Z1447,(R Z2588 u122 122),Z4008⟩,⟨Z761,Z1765,(R Z2802 u120 120),Z761⟩,⟨(R u91 Z948 91),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3150 121),(R u91 Z948 91)⟩,⟨(R u71 Z1175 71),Z2367,Z3491,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z396 1),Z1568,(R Z2641 u123 123),Z4067⟩,⟨(R u1 Z817 1),Z1868,(R (R Z2856 u103 103) u120 120),(R u1 Z817 1)⟩,⟨Z1021,(R u107 (R u75 Z2205 75) 107),(R (R Z3235 u64 64) u191 191),Z1021⟩,⟨(R u56 Z1201 56),Z2392,Z3663,(R u56 Z1201 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1213,(R u107 Z2420 107),Z3689⟩,⟨Z459,Z1581,Z2676,Z4077⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u65 Z843 65)⟩,⟨(R Z1049 u5 5),(R u107 Z2250 107),Z3257,(R Z1049 u5 5)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1270 121),Z2485,(R (R Z3941 u12 12) u76 76)⟩,⟨Z653,Z1651,(R u101 Z2745 101),Z4161⟩,⟨Z881,(R u101 Z1939 101),(R u121 Z2939 121),Z881⟩,⟨(R (R Z1102 u30 30) u150 150),Z2325,Z3319,(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨Z285,(R u91 (R u75 Z1370 75) 91),(R Z2537 u97 97),Z3979⟩,⟨(R Z701 u94 94),Z1750,Z2771,(R Z701 u94 94)⟩,⟨Z907,Z2064,(R u57 Z3117 57),Z907⟩,⟨(R u7 Z1146 7),Z2348,Z3385,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1494 u94 94),(R Z2593 u122 122),Z4025⟩,⟨Z774,Z1818,(R u56 Z2811 56),Z774⟩,⟨(R Z966 u67 67),Z2154,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z966 u67 67)⟩,⟨(R u56 Z1186 56),Z2372,Z3524,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1225,Z2439,Z3754⟩,⟨Z484,Z1588,(R (R Z2698 u120 120) u124 124),Z4113⟩,⟨(R u65 Z856 65),(R u37 Z1906 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R u65 Z856 65)⟩,⟨Z1056,(R (R Z2275 u76 76) u124 124),(R Z3262 u123 123),Z1056⟩⟩,⟨⟨Z160,Z1288,(R u57 Z2490 57),(R (R Z3948 u12 12) u76 76)⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1656 u94 94),(R u56 Z2755 56),(R (R Z676 u30 30) u142 142)⟩,⟨Z891,Z2011,(R u121 Z2943 121),Z891⟩,⟨Z1112,Z2333,Z3325,Z1112⟩⟩,⟨⟨Z293,(R u91 (R u75 Z1384 75) 91),Z2560,Z3987⟩,⟨(R u7 Z707 7),Z1754,Z2786,(R u7 Z707 7)⟩,⟨Z913,(R u121 Z2096 121),(R u121 Z3136 121),Z913⟩,⟨(R u71 Z1163 71),Z2356,Z3415,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1498 u94 94),(R (R Z2619 u52 52) u179 179),Z4050⟩,⟨Z798,(R (R Z1841 u52 52) u164 164),Z2824,Z798⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R Z2167 u122 122),(R (R Z3207 u94 94) u122 122),(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨Z1193,Z2376,Z3633,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1235,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823⟩,⟨(R (R Z488 u73 73) u76 76),(R u91 Z1597 91),(R u37 Z2706 37),Z4138⟩,⟨Z868,(R u37 Z1912 37),(R u57 Z2922 57),Z868⟩,⟨(R Z1072 u69 69),(R u101 Z2304 101),Z3300,(R Z1072 u69 69)⟩⟩,⟨⟨Z180,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u57 Z2503 57),(R (R Z3955 u12 12) u76 76)⟩,⟨Z680,Z1723,Z2762,Z680⟩,⟨Z897,Z2029,(R u60 (R u57 Z3001 57) 60),Z897⟩,⟨(R Z1124 u94 94),Z2340,Z3352,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u91 Z1425 91),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3997⟩,⟨(R u7 Z720 7),Z1758,Z2798,(R u7 Z720 7)⟩,⟨(R (R Z943 u3 3) u27 27),Z2126,(R u121 Z3143 121),(R (R Z943 u3 3) u27 27)⟩,⟨(R u71 Z1171 71),Z2362,Z3470,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1557,Z2627,Z4059⟩,⟨(R (R Z806 u76 76) u79 79),Z1854,Z2850,(R (R Z806 u76 76) u79 79)⟩,⟨Z1018,(R u107 (R u75 Z2200 75) 107),(R (R Z3232 u64 64) u191 191),Z1018⟩,⟨(R u56 Z1198 56),Z2381,Z3645,(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1253 57),Z2479,Z3866⟩,⟨Z635,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u101 Z2732 101),Z4153⟩,⟨Z877,(R u101 Z1934 101),(R u57 Z2926 57),Z877⟩,⟨Z1089,(R u101 Z2316 101),(R (R Z3315 u120 120) u124 124),Z1089⟩⟩,⟨⟨Z247,(R Z1338 u122 122),(R u121 Z2523 121),Z3964⟩,⟨Z691,Z1732,(R u56 Z2767 56),Z691⟩,⟨Z903,Z2050,(R u57 Z3110 57),Z903⟩,⟨(R u7 Z1132 7),Z2344,Z3373,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1469 u30 30) u157 157),(R Z2589 u122 122),Z4011⟩,⟨Z762,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z2806,Z762⟩,⟨(R u91 Z952 91),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3158,(R u91 Z952 91)⟩,⟨Z1177,Z2368,Z3500,Z1177⟩⟩,⟨⟨Z440,Z1569,(R Z2642 u123 123),Z4070⟩,⟨(R u1 Z819 1),Z1869,(R (R Z2857 u103 103) u120 120),(R u1 Z819 1)⟩,⟨Z1022,(R u107 (R u75 Z2209 75) 107),(R (R Z3236 u64 64) u191 191),Z1022⟩,⟨(R u56 Z1202 56),(R (R Z2404 u39 39) u43 43),Z3665,(R u56 Z1202 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459260 ok2459260)
