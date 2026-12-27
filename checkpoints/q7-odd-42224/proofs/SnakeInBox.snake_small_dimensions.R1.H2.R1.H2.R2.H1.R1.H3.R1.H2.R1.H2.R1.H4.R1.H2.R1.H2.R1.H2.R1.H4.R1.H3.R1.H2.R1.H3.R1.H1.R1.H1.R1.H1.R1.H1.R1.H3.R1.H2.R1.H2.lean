import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15302516836) (lf 286739) (lf 286739)) (lf 16040468655) (lf 52232641372183) (lf 1007735)) (node (lf 14027071633) (lf 549473243359494170) (lf 1826911) (lf 141304358904001)) (node (lf 4228128799) (lf 55531042086981) (lf 130307497681093) (lf 3162463)) (node (lf 25841275035683) (lf 14832738501) (lf 68726792429613) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 123709622509769) (lf 974935)) (node (lf 14295441557) (lf 69823350956079) (lf 123710025162911) (lf 3178761)) (node (lf 2214846489) (lf 98531217821735768159698950) (lf 1071984270166999206) (lf 3187075)) (node (lf 216195324652584968) (lf 53331750395977) (lf 1957999) (lf 12482895930))) (node (node (node (lf 110512261177481) (lf 15436054630) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607917) (lf 4501428942933745877018) (lf 17114816699)) (node (lf 252219172996694024) (lf 12819325087) (lf 123710025212065) (lf 3309863)) (node (lf 106113677910169) (lf 128107668906181) (lf 1049465172316979368) (lf 92369177608216)) (node (lf 58827831877675) (lf 132505178546321) (lf 140203907735783) (lf 123158187999296))) (node (node (lf 1695919) (lf 1343636) (lf 8389369947) (lf 572024230805094462)) (node (lf 120409073901723) (lf 141300197744817) (lf 7181492323) (lf 3211591)) (node (lf 3615787041520735256611) (lf 1925325) (lf 16846282987) (lf 94569274638376)) (node (lf 130304812884133) (lf 50583239802900) (lf 132507192107185) (lf 13422420040)))) (node (node (node (node (lf 1351817) (lf 16107823216) (lf 1351817) (lf 1351817)) (lf 16040452263) (lf 531476438915268630) (lf 1007699)) (node (lf 1812111379) (lf 855787295844155546) (lf 69825498701911) (lf 141304291786944)) (node (lf 4228112407) (lf 125907840344261) (lf 1044961022799544484) (lf 3342687)) (node (lf 10847144907794593103878) (lf 15906480269) (lf 110016824881924623630434348) (lf 13892943916))) (node (node (node (lf 40134926082057) (lf 14362312790) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 123709622493337) (lf 2056315)) (node (lf 47830433718291) (lf 11732696719620923834398) (lf 8265145767599913156766) (lf 3162383)) (node (lf 53328528793625) (lf 126458200178887) (lf 132506789404901) (lf 11543085063)) (node (lf 97318121824421) (lf 53331750363153) (lf 69826572574823) (lf 123157785346106))) (node (node (node (lf 1207006484530069517) (lf 17046683772) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 132503030800529) (lf 14967070931) (lf 68727732019293)) (node (lf 119307817394327) (lf 17114325151) (lf 123709890896033) (lf 3178801)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 7315742819) (lf 10201096216)) (node (lf 128654538801323) (lf 6107603027) (lf 140203773485231) (lf 12885917760))) (node (node (lf 3288473609) (lf 1556646) (lf 68725987057741) (lf 4686022498755334094910)) (node (lf 6241394715) (lf 869299194305052832) (lf 15504023779) (lf 3162443)) (node (lf 55528357404707) (lf 128657491869900) (lf 68727060930667) (lf 109962437656616)) (node (lf 8707709976289488437388) (lf 119311307530437) (lf 141303419363505) (lf 123158724870216)))) (node (node (node (node (lf 1613965) (lf 17047347326) (lf 1613965) (lf 1613965)) (lf 35737416622125) (lf 999917878962176198) (lf 679987)) (node (lf 3422740499) (lf 12953559227) (lf 52232909938719) (lf 3162371)) (node (lf 12819112095) (lf 15369576645) (lf 61029808365639) (lf 3342701)) (node (lf 15503581351) (lf 647239) (lf 132507057823949) (lf 125355869110316))) (node (node (node (lf 10268844169) (lf 131956428636256) (lf 10268844169) (lf 10268844169)) (lf 106114751783085) (lf 1008925627905638552) (lf 8389615675)) (node (lf 10671562903) (lf 106115691405471) (lf 53332555735073) (lf 3293455)) (node (lf 6509830169) (lf 44535120453641) (lf 132506789404841) (lf 14227767303)) (node (lf 128104984289445) (lf 101553901283135817486237712) (lf 69826438324271) (lf 12483264570))) (node (node (lf 647199) (lf 8855301943827497287824) (lf 16846119067) (lf 68727664902236)) (node (lf 972861642219094152) (lf 35738289111088) (lf 9445746397716005191840) (lf 3211583)) (node (lf 1008894837821472912) (lf 8560262142083443753096) (lf 7449960491) (lf 116558433779736)) (node (lf 24741897609229) (lf 14430150867) (lf 1974385) (lf 14227767363))) (node (node (lf 5436219409) (lf 12752044182) (lf 6241820749) (lf 140204578693311)) (node (lf 6241394709) (lf 1153027620096835744) (lf 59930162520133) (lf 3293515)) (node (lf 1384613) (lf 7315529805) (lf 68726792478765) (lf 117659019165736)) (node (lf 7449485359) (lf 121510330671253) (lf 132507057660081) (lf 139651399532616)))) (node (node (node (node (lf 73735) (lf 126458065109076) (lf 73735) (lf 73735)) (lf 62126769446959) (lf 999917328870719638) (lf 1859795)) (node (lf 5704425491) (lf 1564735) (lf 105785658223678075989245982) (lf 3252619)) (node (lf 12819095703) (lf 1630279) (lf 531485236082032678) (lf 3285391)) (node (lf 26940786663433) (lf 1695943) (lf 1080994218402152620) (lf 139649520484396))) (node (node (node (lf 13490135177) (lf 131956697071716) (lf 13490135177) (lf 13490135177)) (lf 132504104607919) (lf 6241869907) (lf 8255266875)) (node (lf 1253401) (lf 17114341567) (lf 53332488618016) (lf 3277079)) (node (lf 35736342700049) (lf 43985364631560) (lf 128108474212521) (lf 15435874311)) (node (lf 1044931881915957384) (lf 132506252353741) (lf 110621361574202983892762670) (lf 12885549120))) (node (node (lf 1433745) (lf 12684927125) (lf 68725987057755) (lf 69827243663423)) (node (lf 2080595987) (lf 35737886392352) (lf 1859683) (lf 3178821)) (node (lf 2617548835) (lf 876635) (lf 15906726115) (lf 126454038577176)) (node (lf 59926672416781) (lf 1744981) (lf 62129789829168) (lf 15435874371))) (node (node (lf 10805715081) (lf 3825541145) (lf 123709890928845) (lf 1153061709118423230)) (node (lf 50579279872012) (lf 811075) (lf 59380406698020) (lf 3244369)) (node (lf 15369347237) (lf 3984911095072614285324) (lf 68727060930637) (lf 131952670539816)) (node (lf 7449468967) (lf 990909030104334484) (lf 8892402629997261095088) (lf 14362992726))))) (node (node (node (node (node (lf 548899) (lf 15435874383) (lf 548899) (lf 548899)) (lf 11745452199) (lf 531476438915366982) (lf 974947)) (node (lf 14027202705) (lf 549473243359428634) (lf 53332690034775) (lf 141304358772929)) (node (lf 6375612447) (lf 11953868503918762827842) (lf 130307766132933) (lf 3211615)) (node (lf 56627600613411) (lf 15906480325) (lf 59930162339885) (lf 11543273516))) (node (node (node (lf 22541666230281) (lf 125358687682646) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446957) (lf 123709622509721) (lf 8523800679)) (node (lf 1745045) (lf 69823350956063) (lf 140202833862815) (lf 3211529)) (node (lf 4362346527) (lf 127008023060679) (lf 1044962122311188646) (lf 3219847)) (node (lf 252224121671548936) (lf 62127843418185) (lf 62129856929895) (lf 13893058618))) (node (node (node (lf 110512261243017) (lf 139653412798566) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833297) (lf 14967087323) (lf 16846250171)) (node (lf 252219172996677640) (lf 17114325179) (lf 123710025179345) (lf 3326247)) (node (lf 123705863954585) (lf 119311039013001) (lf 1080992019110232232) (lf 94568200896536)) (node (lf 10994736874783114616866) (lf 132506252353681) (lf 132507192058031) (lf 125357211287616))) (node (node (lf 113261375897744) (lf 12617810068) (lf 53332555767885) (lf 572024230804963390)) (node (lf 14631026843) (lf 141300197744801) (lf 6913024035) (lf 3227975)) (node (lf 1351717) (lf 1794255) (lf 16040943787) (lf 102265856147496)) (node (lf 6936768500368374268044) (lf 46734747664404) (lf 141303419363561) (lf 13893173320)))) (node (node (node (node (lf 1613961) (lf 1015887) (lf 1613961) (lf 1613961)) (lf 16040583343) (lf 122610110881991) (lf 1007667)) (node (lf 3422724115) (lf 1126004373065261226) (lf 53332690001951) (lf 141304291655872)) (node (lf 6375596055) (lf 13758963909) (lf 1062975421309026468) (lf 3195235)) (node (lf 11745435815) (lf 8707854109071898083468) (lf 132507057873125) (lf 116559775957036))) (node (node (node (lf 9740061028098951421958) (lf 139652339056726) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 62126769446929) (lf 119311307448473) (lf 8523849851)) (node (lf 47830836387863) (lf 11732696719070832476190) (lf 9371954918371161129118) (lf 3211535)) (node (lf 53330676293663) (lf 1646665) (lf 128108608659657) (lf 12482723847)) (node (lf 92919941079177) (lf 62127843385361) (lf 62129856897071) (lf 125356808634426))) (node (node (lf 11611021453) (lf 132504104607889) (lf 16846151899) (lf 68727664902236)) (node (lf 119307280507017) (lf 9371810785588751483038) (lf 141302345375905) (lf 3211569)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 7315742763) (lf 109961363914776)) (node (lf 128655344124075) (lf 5704933395) (lf 140203773452463) (lf 139650862661696))) (node (node (lf 5435957257) (lf 1556630) (lf 6510321741) (lf 141304358985967)) (node (lf 6241345557) (lf 1153027620231151792) (lf 15772459235) (lf 3195211)) (node (lf 55528357437477) (lf 1679437) (lf 62129722712109) (lf 11274936360)) (node (lf 1433647) (lf 121510330785989) (lf 132507191877809) (lf 125357748158536)))) (node (node (node (node (lf 1351829) (lf 117661971955796) (lf 1351829) (lf 1351829)) (lf 62125695688749) (lf 999917878962176150) (lf 549504032302579762)) (node (lf 1220629) (lf 12685107373) (lf 69825364418591) (lf 3187075)) (node (lf 14966595743) (lf 125908377247941) (lf 531485236082262086) (lf 3162479)) (node (lf 126455515512999) (lf 778319) (lf 132507057823917) (lf 126455380754476))) (node (node (node (lf 11342585993) (lf 15033401440) (lf 11342585993) (lf 11342585993)) (lf 132503030849709) (lf 977398781112287384) (lf 8523833451)) (node (lf 14429659287) (lf 140200686117051) (lf 53332622934096) (lf 3326223)) (node (lf 4362346513) (lf 44535120437257) (lf 128108608430249) (lf 14362001415)) (node (lf 792726454291169416) (lf 101553901350691461298487312) (lf 69826438291503) (lf 139650460008506))) (node (node (lf 647215) (lf 3959840803) (lf 9224371956933029675162) (lf 8389492828)) (node (lf 972865490711134344) (lf 35738289111072) (lf 9445746397716005126304) (lf 3277119)) (node (lf 1008911880453079192) (lf 647245) (lf 7181459499) (lf 117657945423896)) (node (lf 59926403964965) (lf 14698586323) (lf 62129856946257) (lf 14362001475))) (node (node (lf 2951695242168969035784) (lf 35737953443865) (lf 8389369941) (lf 140203773386943)) (node (lf 17593931038732) (lf 565315) (lf 55531981545509) (lf 3342667)) (node (lf 15369314469) (lf 6241755205) (lf 68727060930661) (lf 123156577386536)) (node (lf 4228243499) (lf 990910679573217476) (lf 141303419314385) (lf 14227767375)))) (node (node (node (node (lf 188423) (lf 131955623329876) (lf 188423) (lf 188423)) (lf 35737416605737) (lf 123709622509781) (lf 16779067602)) (node (lf 5704458261) (lf 35738356244527) (lf 123710025195735) (lf 3285391)) (node (lf 14966579351) (lf 56630687899719) (lf 131407277777063) (lf 3309935)) (node (lf 31339370061861) (lf 1827023) (lf 1080994218401956012) (lf 105565599039546))) (node (node (node (lf 13490266249) (lf 15301836900) (lf 13490266249) (lf 13490266249)) (lf 106114751766697) (lf 8255152219) (lf 8255135803)) (node (lf 144128933447761928) (lf 140200686117039) (lf 123710025212121) (lf 3162407)) (node (lf 53328528744465) (lf 43985364615176) (lf 132506789159081) (lf 16107044871)) (node (lf 1044931881915941000) (lf 132505178579089) (lf 132507192090855) (lf 13893107776))) (node (node (lf 1695889) (lf 12617810068) (lf 6510321755) (lf 69827243532351)) (node (lf 3959676955) (lf 106115691421873) (lf 6913040483) (lf 3195205)) (node (lf 6644080675) (lf 12175328519692063703106) (lf 16846266603) (lf 131951596797976)) (node (lf 59926403915789) (lf 46734814781461) (lf 62129789599792) (lf 16107044931))) (node (node (lf 11879456905) (lf 1531963) (lf 123160135155924) (lf 1153061708313116862)) (node (lf 50579682525196) (lf 1613893) (lf 55531914428452) (lf 3260753)) (node (lf 15369347237) (lf 14027432133) (lf 68727060930605) (lf 11275305000)) (node (lf 7449600047) (lf 990910679573102740) (lf 9445818464107209818288) (lf 15033172047))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15436734566) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 16040452267) (lf 531476438915366934) (lf 974931)) (node (lf 7674638256168252833928) (lf 549471593488007194) (lf 69825498701915) (lf 141303419248833)) (node (lf 4228112411) (lf 11953940561512800755778) (lf 1062977070778040516) (lf 3277151)) (node (lf 56628003282983) (lf 13758931085) (lf 68726792233005) (lf 109962706092076))) (node (node (node (lf 40133852274697) (lf 126458199326806) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672337) (lf 119311441666201) (lf 8523800663)) (node (lf 1237015) (lf 69823216705583) (lf 140202699612375) (lf 3227913)) (node (lf 6509830175) (lf 117661570236615) (lf 1071984270166769830) (lf 10200743943)) (node (lf 252227970163589128) (lf 62128917192781) (lf 69826572574827) (lf 116560715481146))) (node (node (node (lf 3020038157) (lf 16107143280) (lf 3020038157) (lf 3020038157)) (lf 106114751733905) (lf 14832853203) (lf 16846119099)) (node (lf 119307280507029) (lf 140200551866543) (lf 141302345490641) (lf 3195179)) (node (lf 123708011454623) (lf 128107668906121) (lf 1925227) (lf 102264782405656)) (node (lf 102816082665643) (lf 1728595) (lf 140203907735727) (lf 126456722931776))) (node (node (lf 1187857) (lf 12819161239) (lf 68725987057749) (lf 572024230268092478)) (node (lf 2214813717) (lf 106115557105825) (lf 7181459491) (lf 3260743)) (node (lf 24741763391523) (lf 1925327) (lf 1941613) (lf 105564391079976)) (node (lf 8707709976289488486564) (lf 50583239688212) (lf 132507192074449) (lf 116561655005256)))) (node (node (node (node (lf 1220749) (lf 1695868) (lf 1220749) (lf 1220749)) (lf 1450033) (lf 122610110881943) (lf 811091)) (node (lf 5570207763) (lf 1126004373065261210) (lf 69825498701855) (lf 1157564758318907584)) (node (lf 6375858207) (lf 125908377215173) (lf 1062977070777794724) (lf 3228003)) (node (lf 127005338443943) (lf 1695823) (lf 132507057873069) (lf 117659287601196))) (node (node (node (lf 9740205143287027277830) (lf 125359358771296) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 91882494582086001678942224) (lf 123709622395033) (lf 8389615723)) (node (lf 10256524826167014998022) (lf 12953575611) (lf 9371950412022486253726) (lf 3244303)) (node (lf 2214797329) (lf 44535120453701) (lf 128108608659625) (lf 12885426183)) (node (lf 97318121824393) (lf 62128917192721) (lf 69826572574767) (lf 126456320278586))) (node (node (lf 385041) (lf 8855234388183685070992) (lf 14967070875) (lf 8389607532)) (node (lf 720660063086346376) (lf 1581121) (lf 9445746397716005191888) (lf 3309873)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 7449960547) (lf 10201194520)) (node (lf 1417261) (lf 6107619411) (lf 8855513644349823500462) (lf 13422362691))) (node (node (lf 3288604689) (lf 1360022) (lf 8389402717) (lf 141304358887615)) (node (lf 6241345549) (lf 1153027620231151776) (lf 15772475619) (lf 3244363)) (node (lf 11611218085) (lf 5436448837) (lf 68726792478821) (lf 13892911144)) (node (lf 3288719399) (lf 121510330785941) (lf 132507057856721) (lf 131954818023496)))) (node (node (node (node (lf 1613973) (lf 123159530176596) (lf 1613973) (lf 1613973)) (lf 35737416622121) (lf 972895731106496662) (lf 2056419)) (node (lf 1677893651) (lf 12953559213) (lf 105784551419033653416149022) (lf 3195139)) (node (lf 10671579287) (lf 15369674949) (lf 531485236082262054) (lf 3211631)) (node (lf 1384489) (lf 909391) (lf 132507057627309) (lf 131952938975276))) (node (node (node (lf 13490069641) (lf 139653010145376) (lf 13490069641) (lf 13490069641)) (lf 106114751783081) (lf 1794139) (lf 8523833435)) (node (lf 14429708439) (lf 12953575599) (lf 53332622934048) (lf 3211543)) (node (lf 6509830161) (lf 43985364631620) (lf 132506789388489) (lf 15033171975)) (node (lf 1044931881915957412) (lf 132505178579145) (lf 110620845065368920025317422) (lf 12885450816))) (node (node (lf 9961593105864873607174) (lf 3959840787) (lf 1810525) (lf 2089087)) (node (lf 972865490711117960) (lf 35738289045536) (lf 9445746397715736690848) (lf 3309887)) (node (lf 1008911880453079184) (lf 745551) (lf 4501501009324950700074) (lf 123155503644696)) (node (lf 26941055082509) (lf 14698602707) (lf 62129856946225) (lf 15033172035))) (node (node (lf 10805715085) (lf 4362543145) (lf 8389369933) (lf 1153061709118554334)) (node (lf 50579682574356) (lf 581699) (lf 59930162274341) (lf 3178833)) (node (lf 15369314469) (lf 7315497029) (lf 62129722662989) (lf 125355600674856)) (node (lf 7449468971) (lf 990910679573217428) (lf 9445818464107210014928) (lf 14228774996)))) (node (node (node (node (lf 319495) (lf 14228095060) (lf 319495) (lf 319495)) (lf 26941055115281) (lf 119311441764553) (lf 1040503)) (node (lf 1253525) (lf 35738356244511) (lf 140202833862875) (lf 3326211)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 131407143526599) (lf 3342703)) (node (lf 26940786647049) (lf 1958095) (lf 1067481769849749676) (lf 12482797626))) (node (node (node (lf 92919001391241) (lf 139653278580836) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833321) (lf 6241869851) (lf 17114816747)) (node (lf 252219172996694036) (lf 140200686117023) (lf 123710025212113) (lf 3211559)) (node (lf 53330676293657) (lf 114912455614661) (lf 1080992019110461640) (lf 1015815)) (node (lf 32438747504683) (lf 132506252353737) (lf 140203907735787) (lf 116561118134336))) (node (node (lf 1433759) (lf 1540260) (lf 68725718605909) (lf 69826438225983)) (node (lf 3959644179) (lf 106115691421857) (lf 7181475939) (lf 3227973)) (node (lf 2886000675) (lf 1695949) (lf 15906726059) (lf 10201563160)) (node (lf 216197523944275980) (lf 51132995510293) (lf 62129655382064) (lf 1015875))) (node (node (lf 14026940553) (lf 279255615845777434) (lf 121510666338508) (lf 1148555359906676926)) (node (lf 1302559) (lf 55530505183301) (lf 59380406452260) (lf 3293521)) (node (lf 1876133) (lf 14832771277) (lf 62129722466349) (lf 139649252048936)) (node (lf 4058562945784431853606) (lf 1761367) (lf 9445818464106941382832) (lf 15034081376))))) (node (node (node (node (node (lf 1220745) (lf 16107044943) (lf 1220745) (lf 1220745)) (lf 12819226791) (lf 531472590289027094) (lf 1007715)) (node (lf 1543675923) (lf 4501284809600976371738) (lf 53332690034719) (lf 141304291786976)) (node (lf 6375596059) (lf 11953940565911115702338) (lf 1062977070778040484) (lf 3318163)) (node (lf 10846892702916925472774) (lf 15906611405) (lf 110016382146554406048989228) (lf 11543371820))) (node (node (node (lf 40134926016521) (lf 131955757547606) (lf 40134926016521) (lf 40134926016521)) (lf 35737416572945) (lf 123709622493385) (lf 7986798679)) (node (lf 17044108140563) (lf 69823216705567) (lf 140202699579551) (lf 3326221)) (node (lf 35736342749209) (lf 126457663258823) (lf 1071983720075411622) (lf 11274616839)) (node (lf 252227970163572744) (lf 62128917192777) (lf 62129856929839) (lf 117660227125306))) (node (node (node (lf 5167751181) (lf 139654083887216) (lf 5167751181) (lf 5167751181)) (lf 132504104607913) (lf 16846135515) (lf 1144052309766652090)) (node (lf 88520954929289) (lf 17114325167) (lf 123709890961617) (lf 3309867)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 7449976939) (lf 105563317338136)) (node (lf 129205167038635) (lf 5839167571) (lf 140203773485287) (lf 131954281152576))) (node (node (lf 2214731785) (lf 12752044182) (lf 6510321749) (lf 572022031244836926)) (node (lf 2214813709) (lf 141300197728433) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 55528088969251) (lf 1925339) (lf 62129722712165) (lf 11274838056)) (node (lf 8707655931444491223180) (lf 121510599237843) (lf 132507192074417) (lf 117661166649416)))) (node (node (node (node (lf 1351821) (lf 17046683727) (lf 1351821) (lf 1351821)) (lf 26941189365801) (lf 122609976533143) (lf 811059)) (node (lf 1812127763) (lf 1126004372998013082) (lf 69825364451415) (lf 141303352131776)) (node (lf 10805829783) (lf 14295834821) (lf 1892455) (lf 3309933)) (node (lf 15503532199) (lf 663631) (lf 130307900350637) (lf 123156845821996))) (node (node (node (lf 9740205152083120300038) (lf 126458870415456) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 91882494649641645491191824) (lf 1008925627905638600) (lf 8389615707)) (node (lf 10256777031044682629126) (lf 106115691405487) (lf 1843297) (lf 3260687)) (node (lf 4362346521) (lf 40136939708425) (lf 132506789404873) (lf 1695751)) (node (lf 128104447402121) (lf 101553310987325458780586000) (lf 69826438324327) (lf 131953878499386))) (node (node (lf 647185) (lf 8855301943827497320592) (lf 14698569883) (lf 8389607516)) (node (lf 972865490711134356) (lf 35738356228145) (lf 8302034753247350751392) (lf 3195187)) (node (lf 864779649745617040) (lf 8560262142083443769480) (lf 8255299691) (lf 13892780056)) (node (lf 26941055131685) (lf 5839151123) (lf 9372022478413690945710) (lf 1695811))) (node (node (lf 5436088337) (lf 12752044182) (lf 68725718556749) (lf 140204578824415)) (node (lf 2214764557) (lf 1153027620231053472) (lf 1876069) (lf 3260747)) (node (lf 125905692598437) (lf 6241787981) (lf 59930565189677) (lf 116559507521576)) (node (lf 4228259887) (lf 121510599237829) (lf 132507057856689) (lf 13422788680)))) (node (node (node (node (lf 1613989) (lf 125358553464916) (lf 1613989) (lf 1613989)) (lf 62125695688745) (lf 999917878962077846) (lf 2056403)) (node (lf 46730922074131) (lf 105565801365676) (lf 105785658228184424664121374) (lf 3227907)) (node (lf 14966579355) (lf 1026937276964864197) (lf 531481387455791142) (lf 3244399)) (node (lf 22542605918217) (lf 1712335) (lf 130307497500845) (lf 11543740460))) (node (node (node (lf 11342651529) (lf 126459138850916) (lf 11342651529) (lf 11342651529)) (lf 132503030849705) (lf 6376104027) (lf 8523833403)) (node (lf 117658348617879) (lf 12953575583) (lf 53332622835744) (lf 3227927)) (node (lf 6510092321) (lf 40136872591368) (lf 132506789388457) (lf 15301640199)) (node (lf 1044928033423917192) (lf 114912724066449) (lf 110621361578709332567638062) (lf 109964048269376))) (node (node (lf 1302673) (lf 1378133375235407890) (lf 53332555817045) (lf 69827243663455)) (node (lf 1269787) (lf 292768064398032928) (lf 9445746396616225063072) (lf 3350935)) (node (lf 1008911880453030032) (lf 876623) (lf 16040960235) (lf 125354526933016)) (node (lf 59926672416805) (lf 119861130461395) (lf 62129789829200) (lf 15301640259))) (node (node (lf 14026940557) (lf 4362543129) (lf 123709890978005) (lf 1153061709118554302)) (node (lf 50579682574348) (lf 680003) (lf 59380406698052) (lf 3211601)) (node (lf 1417381) (lf 7315628109) (lf 62129722662957) (lf 126455112319016)) (node (lf 4228243495) (lf 972894631594852500) (lf 9445818464107210014896) (lf 14362001487)))) (node (node (node (node (lf 581639) (lf 139652204838996) (lf 581639) (lf 581639)) (lf 62125695672361) (lf 119311441764505) (lf 974951)) (node (lf 14295441557) (lf 69823350956091) (lf 140202833862871) (lf 3350935)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 1071984270166999238) (lf 3252619)) (node (lf 252227970163589156) (lf 1712209) (lf 1080994217999302828) (lf 109963645616186))) (node (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 106114751766673) (lf 6376087579) (lf 17114816731)) (node (lf 252215324504653832) (lf 12819325103) (lf 141302345490653) (lf 3227943)) (node (lf 53330676293649) (lf 119311039013061) (lf 1080992019110461608) (lf 17046683655)) (node (lf 32438613270563) (lf 123709085524113) (lf 132507192090799) (lf 117660629778496))) (node (node (lf 1695903) (lf 1540244) (lf 6241869909) (lf 572024230805094494)) (node (lf 6107389979) (lf 141300197744829) (lf 6778806307) (lf 3162439)) (node (lf 3422871587) (lf 1794253) (lf 16040943843) (lf 139648178307096)) (node (lf 103915728511141) (lf 50583239802948) (lf 141303419363565) (lf 17046683715))) (node (node (lf 11879587985) (lf 549473243359494186) (lf 123160135106764) (lf 141304358904033)) (node (lf 2214846487) (lf 55531042054213) (lf 130307766132963) (lf 3342673)) (node (lf 1368103) (lf 15906513101) (lf 68726792429645) (lf 102266124582956)) (node (lf 11879702695) (lf 52232641470487) (lf 9445818463007429755056) (lf 15301640271))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4c24a44978726125a183c2f3060d0c0e1798302805f0064017402d803200b2015c01900550c8600f8320863f007c18f431d803e0c721d7c38f075d0ece1c783b2815f006c05749c1873a2702505c2c31415247e1cd891e8b9b0e742e644ab873612aa256c39b095912a61cd84a88b9f0e742e749bf840a26fa4f8c67b13e2134a509c2b90d020bba508c5a9141f136c28a4a0d933e193a47dc3230a3d1abe35780548d6b001447d86b49417190433e46958d2a0012119c2430466018a375c35b0b6a1bac3918714941310b41de84ce816b02d413549db93ca276a20bc0b3082d25564aa80d4838f190c0e3828a940f16f433b4a058c561942501c37d070e17ea500c5930a1927fe071828c93fb124c24788a293f70f6c1ef49f98d0217042fb49f78b2605bc28649f58b4217da4f9c5c70ced27c61cf85a10bb526ce19184168d5f1c6435749058b8224144d949ef8b2a17ea4f6c52f0b8217f24f5c021069d27a61e383de87b718341ed84fa93cf02cc20948db84d609a405888da93cb062c13449e3888a110c20849e187020df41a349df856e0ad403149dd8c2e19d2461c2451185276e33d8679073a1584134818f0b99218e163886293b302cc06949d7807a02124eac36110b9274e32789d18c120f7a4e7c3c7080d27362c0857b1071272e00480cc93930e9c2ee49c78042068a23fc5350a0911ee23f835f08f522b601d88ac938b18ac32749c389d226ca4e0c4e909d6173a4dfc563039106e602081b8937b09940dc49bb879a120c20149b98c56198a348c7210d2200124dbc60d08051b7638f86dc8d4b1c7c35249b5858619da4d9c5c10a3d26c631889af88da193a379c6f306b526b614982629357043c13549a983920a3a464c26d04d6081c46441ab84ce06ac13049a782d623f24d2c0a504cd268e17f83e293431384271885e933f18241f0499d85fe256a4cdc2fb0aca142a4ccc17f0349265e18d8516932b08fc11880628d931b2402a4993826212e24c8c29504b9263e13c8940931b088c13b82d88d571aac02a498b84ee088c4b949898636261e26d8512930b02844c1c17104c126060bb879892ff0b444bec19f12f70a644bcc17f04d125de02a86f50e421aa24bac18f04d125ce09b82d892e30f1c1f0496f82e609724b6c17904c50e161c2850a92d7086c4b4c27505b1259e04d894292cb00a40d34963874e12e24b0c09304c1257e0b8887e92bb058c13046ed8dda0d6a4adc4db09ed256617f84fc92af05fc0cf49558042069a4a9c13d017925462338948929f13ec30683e2929b08a416c494b85fe22ea4a4c2ff07c9251e11182d8928b0a6413449438262250601480c2927f02cc135493d8a5a141a063c0c7036524ee29d85fe8ddf088c168469b86b61a6c37749398406072a49bc029017d24d6188850892671944498c60709f121ee0a1887a925f0e9c19c492d816609b2495c4e9064614ac291492989f2181c3264927822a038a492c147048a0bba491c29104b91b4e02a82ab0d5e1c6436949218ae6193248fc11300fe018a48ec31307e5246e05183f8923313a418689178a56142248ac3110695244e1a3891180160d3a487c5bb09da147a486c0b100c508de11b80629217162c2758504921317040c78520920f0ae428f89058c2a19da481c24b0472018a374c3c100c51a4e34986e906b52406059841491ff16a4244866491fb136c27c48fb8e461a5247cc3ad0bb923de146844d0cf9055e315864c82a7054c02b815691eb151c2a684f691e70f1c2024667866e01ac19a46658cce180433248f18c6e09fa477c5c5046e17f2265c10f099523b61e2841291cf071447348eb8dd60d6a474c2930519239e15f828a91cb05cc13042b1893e19e2157c2af0561238e244866291c30b0c13548df85760af403148dd855a09aa46dc18b00c5236611b81b891af13a428248d5859209aa372c7190dc9234e320828e882b0c8c20a48d18c56160432648cf8c62193a265c4cb02a9233626d84fa91970ae433b42b18562018a463c18b118d23260888062918f0ad413348c5846a062c0dc48c3846a018a460c2b3051922fe1e983f4917b0c3428548bb878e0f8a45cc46707c922de45b823b047a1f1a45bc781048e1e52362c7230d8922d61de834e916718641f948b1877a135a457c2470bed22b60b981b69157091c2fe48a9816e09aa453c11701c52296050825e914701541ad86ab0e461baa450c26904da046405b43e98c320fa4284489f87a2105244ec0a304c1226e0bc825c9133028444bc17d04c122560be825c91270974448c01304bd223e14c888d814a09aa445c4e90a5a1482444c4890969221e10d8885825e0b62441c0a304c522061e8841090ff0274130487d88e6193a43dc14900c521e602a802f0d521c8435046b38dce1a7e02a869f0d6521de23684b490eb0bec1f148738b2605e4283407d82e601f2438c3c309a521be13b886d825e0b4a435c17704c121a609b82d290cf00f40b881ba80fb14dc12481bb00fa17fa432c27505a51a6600280550d2a1c8c3554697800a1a6434b48638592018a430c09304c5217e002835b0d2e1c7c376485d86ce11f242dc6310c991b2635487210d9121660b681790a81215e0b6825c90ab14c40c781b890a70bfc1ef485182e20972427c3a508d612e2426c45b090612d2425c30d07e5) (q (ReplayFast.packedGroup 6 0xb62575c27515d308a41684ae7845225ca572c6950d2e1aac2d386ec95c705dc3ca4ae182ee1e3a56fc78f02f220b256ec02903452b6e00d801901812b6624384b495af0ec425c4ad58272030a569c38f072a176a568c5dd159f0dbc1b683e4959b18145254acb84520b5a564c13d04f22504563cac3158b1aa435786f50e0a0ec424c84b695870854560c29b05ad2afe1c78393096d2a5e09e8a75151e1aa435586af0d3a1b6437a87050d722aec3468a970c721bc255dc3c7079602ba54bca75151e0f8c34686f107620c1425b84dd0932184c05482530d2d13ce1d284630bba0dd41f241818302182452544e7842e00a41d381a503f2176a0c0c703042e09e45308a7502b60f1c1e58499152e29d454786f30d261b645478279000a06040d2819f0052059c55d415b842e298453a8a8f07c61a34279815b0c26094c34b86910dda1b642d385db0bb20e9c2b3830482b7085c273818102b6067a279c2170002095430984e789ce15342a485d889cf085c34986ed0db2139c2ed85d9074e13c418244e7842e16ac0fc84e709e6067a548c27914c229d454786ab1522182431c8abd8d1a1bc2548c27914c21abc38286ab0d521b6413c8a61151e2a4453a8a4b078e126454b827912ce2aee18288b8952f0e9423184b28d1b0f841b983e2811f0a7c3468a8f155e298404746ad84f2187401180c300de01b40268a8f14c217740d285db034e151c2d481590d5a095454b46ad82b22a3c31b86ad152f1a5435e81888d5b05641e583e30c26062427a86ad0d791446547863715461aac54b8aa30d3a1b8c35786b914ea2aec05783c70912100c309865f0a220c7a55dc6ab151e00041e58aa707c6184c18084dd0de111061e480df08be07d422044e5951e0f84309847109ca1bc22a9ca8f079603741f08613050a117c23885530de12ae60fa8494951b04c45464a8f85ee0bcc1f14a8d84f2250453086a90db21aac31b861d15222a3c4b88a8d11752ade106819e956b049c14e82d29567298435486d906092ac610a829b05a12abe31b8aa514e202f2346c22702720b5a0fac3c9086e0f82047c29f059a18dc5518655095e04f452989530d1a250416b85d1042a1abc35c80af000209541e5808f154e184c26d81f4955b2a4404b8a9d0d292a4653a8a9095570f2422b848508812aa61e383cb0d6b1ad40574a718c6e042c5384aa78d521aac36c869507960f841f1837306092a9608081030cc52a8e1ca83930cbd2a8617b82f90c252a761298a9c951f02f453a8a2b0d561abc36d8a910d722a3c0574a9f8c6e12345384a9d82ce137c1ed8612953715ac2be86f0953318dc15285ad0cc12a465488a9784a6095434a4a91952a29e4548894e952b059c34a83cb0c2613cc1f14a9394f213f4548c3010de12a3e1e583e107c62a362318304951705dc12d4a45853e2912544c2b7120529f6106821f14fa0bc2543c093112d2a16114819e95070a54540c17704b929fe0bb879694fb0a543cb4a7b8b52188c32f46fd875e1bf43604a798ace137427c4a77814a02f253ac3c908ae0f82539c5a50ace1762538c2a70cc511fe184847e94df0c24295850494db13e40cf84d902fe1482535c29f10d929a606e828494cf0bc417682b7132929960bf89a494c71eec1b44a618036006405f4a5f85420a8c34e4a5d87621a4c37a4a5b8766296600286fe94af09cc52ac2291109294e31b829f11c529460b584f8949f069c0d2816302fe09841368093014a02fa526c5570b99291e1358a4704d9292e04d846707c1292631b88e2948f081c0c94a458c6e28da4e4c21f0aee2722521c2010b99290609b84b8947f143c0c94a3d82fa141a51dc4e90bba176c2b285a10a0a147c17d8a3986320cd2471c62511c528de31185a90cc128d634e86e3063d28ce26d8516946305fc0d14a2f85fe253a516c485091a228a515c0230276030a514c1bf09c60582513c3cb07c10a1e2bb895883eb18dc330828703ea1544512c0550e3616d2511c16310c1288610d82d0925f00a44974699837a1a6250fc21f0bb90c861c886b30641287611185dc9437015c1264073808a0ea40394a1982d6069a50bc5c70a3d285630b83f491d708642b488a291a718ac4dc82d305a2193c0818437092a01b434f8708918302c4135472389d6186a390c2c311a51c7e01f83c1010906be0d782688e330e1c1c183f88e2700cc042470d8c822302385c4dd0c251c1e26f86128e03194c326846108ea18b437646d78c2e0fda194c39906510c961cc8324864f0e64193432187220c8218fc391063d0c761c8831c86430bd4190431f85ea0c7a18ec2f50639001636b80048d871b5c36146a78dae1a9a1adc70706b5015638380548dfb1c1c37e46fb8e321bea273c71f09cd1afe38f86be8d6f1c7c35b46e38e3e1b8a12bc72304ad1ab639186ac8de31c8c47546958e461a5236dc7230db51aa639086a88dbf1c8438946bb8e421aea367c7210e011ac639086de89cf1c3427346ad8e16139a1adc6f106b5095e367825680ab1ac402a46a98d52015234ec6ad00a9001634e80048dd70e5437549a185f2268249bc279126d23de32288f690f3006443c44cb8102132a0c4c01d0311061e00e8186815b006c05644e785f2139a2dbc3950b6d0ec61c783b0860b0bcc18245b5872a16d22dcc3950b7112661c98498892b) (ReplayFast.packedGroup 6 0x1ecc54f88a3024e0a8c1694a9f842a0a841684a9b925e1e941908a9b0f5e055c32987b308ca19fc3d446c58d8a1aaa54dc79b0e8a09e43d0879d0e5608a42ec8a790c9a194c16c82d10c5a18bc237812703f6228a497c321125e2a5e3568750925f0c84318892f0d5a206c54b8685135e205254bc2790fe61f4439886310f7a2ac455a8a790c9a193c34f8377152e1bcc22c8437102a19fc40f861d053e26e254bc7bd0c621934327854713e2207c33f846d10292a5612981bf05091b36366822e9527161c546c35b0e1d28ae1e483de825309e453a89711456252437886f70e060ec425c84b302521262544c73f0fbe228a53ec7350faa228a53cc22702720b62538c839105a19fc41e49f18c3a0a7c330492f8642295c356892f0f79254e13c8afd14f21a7a497c6310c9a15ec3c58573102e225614a889490e3169433046fb85d202d44ca46ad8c6221f22d8c38f072612ca2d3c2f705e60f7a2a9c38f072a175a288c4df15e113ce274852b0a0d139e049887489cb1ffc3eb873711450c86047877a8303088c3b0415b8b46144a073c2b90cf5023e047875d103a1ec42d3815b03021f2413c809b14f218dc30e8279101a202c3ee873d03ea0a543cb8441064220cc27382ef041a139407344e78532277c331848110e1139631b82a515f606f4330816504fe16c430882550d1a217a073c27915fa1a7407384b184a62c32073c27915fa1a7435b86ab0882154c34b8165037e13940ee8285078e039c05780bc864309e457e861d149604c427341f585e22a2417641818f921d7413c8181013621242e887c904f207d4419880d05720bbc1358903014a046c49b895283eb2bf453a8a4b08ce04c44b383c7097212d4567849907621bec382415b8eba09e440e884502b6187431b81f5054e29c454f8aa50cc620cc0608481092600a4268882908421fba0fac09b04f2187454c86370f92202c3ee873d0d5a1aac0fa82950f2e110410f8a9a83eb202c39e861d15321ab435787050d5618dc3e4832103ea0a6417643218c3a2a6440586ad0fba2a320adc75d103a026c40e875d0f9209e40c0884502b629f43e4415b903a1d743e48845109227c413c815b106621143e4875d10161f7439e881d09620a543cb8afd064207ac15c82ef04d6093404180a509a6120424f88f3105112c63e482b905d90c8649786ab0d521a7c37a851108821bc42b585dd073e0ebc26984d70656127c219415b94ea13cc42487c910161f7439e84b102b60c824f8c2b905de083415c862110522b34419849f13e1169e3ae881d01361d7413c87b1156a169a48bc31d0a2d169e3ae87b1122e169a4a9c4d3077a1fba48bc27914d5169e40e875d0f62023c13c8a93152a169c4a9881d0eba1f7440582790e7a2b5434f85110d5e1ae4355812f0882250405e8aa71576094c27245a78e7a202c3d882790ba22a5448b883310922b542d38953842a22122d3c80b0fba1cf434f869d0d561b9c28885a7145e1fbc1de84d30902127c41483c7080623cc054831f0d2e136c1298612922f2b5409e895312822a5c10a8916952b09e440686050c3a188430f868d109220a442085c1152a250409e8833155b127c43888630cf52a5642485c110522b542e8880b0e7a1fbc29783230a3e185433a849f106604f453a8ac695271d744abc27914aa2112288c6090c7218ec34686f2811f1d7413c881d0f62224c0478181156a1f220c0c09b024229e405e8b131091023e13c87dd0e7a0604422808f0f921a143408295106621243cb81310c3a026c57e8a4b09cf259c05e85111552059457d408f8302211413c8a930136211413c880b0e7a2b544ab84e7011d2a4e16c82d1027a0a7c419867f1091060652b87c9052a1e5c04d81809523069c0ac81a487bb0c0417f83dd15ad29e630e8aae92af09e441986850cfe1f245358848811f28ac09e8953042a023c4a08a96922f04f456045a782ce2c3454a44e794ea2114405873d0c0a1874310868d10922b2434087c883031cf43ee880b04f2087c49781811092187431b8a990d5a1a7c57b856b08821bca0c0c279043e24bc39e87dd101629e441d87c90caa1a0c419832114ea139c3f78917030215ac2d385d8922f188430f8917105221040b18957125529e610f857702d617644b2819f034e13e427e81f90046180c30383010d562ab4585492f8afa2b4245cc61f0a25056e0ad81808d9f061428a41818de206020adc27909e6139c32a880b0c72056c1e388b908ce04c418284b50db21b3c24c49178c0a187c1f1884105f613a448b432184f228ac54886050c42187c34683e315660c84497457594f22a4c2ba86f0814f025c05380bc896309e4258819f02fe0ae413444b190161f7439e8167161e17741d6827910161f7439e85d90bba0e9457283cb012e0f8425880bd16270294588c2b904d52c3e2ba856709ea1bcc00283cb012e0f8a586c2550d2d2c2e2ec85dd03f225de4bb83ae961320341b44b078902198a582c12f13192c0e09e82d296031fd41b44aff843a069a57ec023025a030a57dc637054a083c33081f9033d2be60bf8514957b18844794a9b95362bda0faca8f1546198c33081f5092a16941e38abc95ef29843558a8f0c6e17742ec8acf0b4a11043784af5911a1012579c21f04521e02578c16709f12bbe08480bc95ab008c56a4aed827a))) (q (ReplayFast.packedGroup 6 0x29062368a4097c70e9c5ef4be1814620525efc13108da12e2127c1b5036e093a5eec18b058e09a25edc6270c0e145a2afc55f0c352f6630c83f8955f2abc2034915807624525ebc57b02ad0b2e0c7852104d209b408c82ca97ab16a42b985d897a7188c15085b30cc12f4601d8bcf82ea06ea5e6c01504c12f2e0b8825a97932ec44df8720978f21f440a4bc58f7a088c3c54bc3855a0baa5e0c2bb0b8a19da5dfc03b03752ef63118a1097770e741cd86749773155c2e74bb7808606ea5dac04103752ece09e827312812ec608a80b6975f13b42dd8526975b033c00380d2975711cc4b841b7836a01ec0db4ba98c5626ba5d3c2c3052d27763228b0887130e641cd839d13ba10621c2c389070922c621388b0974b267c3254ba38d020ae41754ba18c5a15b43264b9f87c6183427b460f8c1e13e25cec45b090a12d25cdc3a709652a6e26e8a9a973316a428a4b97848a08d44ef806304df02c41374b958166107c44f4b93890221da5c8c2ff08e6274a5b4c46116d12e3e22d848509651a4634886d906052e360f784b9096a01c4086869c97171afc34e41ed83e207b428a43218a520c820f1c1e903c616340e548fb8b7613b447d4b89848e06d25c3c5bb09da1482374c9ed17061ba25c2c06900d617724e1c52913852e0e2e08675023a19da5c0c6950d7a061a46ac0b111a92dfe04d897096fb001c1304b7b8c5a15c43264b798efe16043d54b77863610225bac703092d2dce22c84690de12dc62b6816710bd2dbe04b869496db025434b4b6b88b22da6317864e96cf193c326837708b21bb25b2c13f11452cde1138b3696c70bfc19a4b618916120c4514b5f8146097a5aec60709ed2d6e0bc887e96b30c1c19d4b5785420a8c45148eb8ad22d5a10cc21911d6228c5abc62d0c992d5618783fa8b4b16b42d288a296a7001c00981b68cdb04c443b42cb8cda082c1654b518146260a4b0c17112c102b60bf8518804f009c1d58b4e810f021c0564b4f86360ce25a6c46d0ca52d2e31185a9130d262631285a913112cbe1e880b3165d2d2622a864e968f181c3284b458912122c3694b4382c622725a0c3a7096d2cfe51b86070a252cf60b881b49677063c1364b338c662cca59cc3c70805223644680c0966f04fc16c4b3587a20fca599c63511452bde27d802115ed2cc63068512965f027c1fb800b01a12cb631a865e965725e428a4b298bfe17d410085ce964f0c6c2894b258aee1762591c48909652c8604e825a963f0dc44514b1d802e141258dc3d10c35148e2748522963304ac1694b17840e082433b4b158c0a0f1c1e585170d2a2c4e370831c961b080c0e44237849208da57dc16d05260972198c3310bb52bde17d83488dc70c7437186ec8d67145428981850d660c72578c3f3002a0fd250ac477093a134236bc6d707022852486c9df04d209ac0c8890c87bb15bc1ee4ae5879a0f3c42f4ad7880e10241e786970db527be059889e8db71bb4248869c87770c0c36d86a28487090c1dd89ee95ab02844d64ad1861a2b142844a078c8619fc1618a06958b18641fb45c98b9219da553c5730ca52a5e31284890cbd2a56120829505e129f62c08a50940305e450049f185fe254e27b860d07bd24be2bd864c8a9b153430946c781b6048407a464988e6271219ec33d0be916fe232864e8b0f1fec53e443d906a1fc441583bd0842135a190c4e910e503b607687a506421d1421e86090b0e192404d83e08b0f03b419087a509e711cc329443d81da1e9443e832087bb137452841298b7e17ea076c32101da2a5a07fc0ff021612d2076c12906422a9c1ee843d0fe61f44398863110b603b427982950c9e1e2c1bb809508c203ac2b886f3152a0012076c85b10361fcc3e887310c6213cc14a864f0f160ddc23085710de61bb42c384b101d9161e13c8afd0fe61fd439889530d3e207c07e8903142503b60de820f050a0374076869702ca0772279c81b0fea07d221ec85b0fea15ec3c5829514cd0f76553812906421ef452b82790f7a206c55a8a79156218c4326864f087a221c40b82790f7a2ad439887f314f22ac402a870f0aca0ddc34e87d10f16161c0bc83590a8e15242a589f109e6025407583dd0d2d13ce13c881b14f22ad455886c7102a24bc09788850186066401485150fca13cc40c46c78fe61cc413c813d05b2030c0cc80290fca2b1427986210a2a206221ec7310fe60154363869d06ee1f44318856d0b02228c22c8439087a20544978ad10e0f094c3834ad183862c34142492f8fea1874310861f103e204c4978818959b09541e58612959307e40f8819e958f05e42854ac181fe02fa55dc1f10dd52ace26e84f6955f183428b4aa7864218c4553864e955b16f431e8674954f11cc19048b9872a0e4426c84e91172200a54dc6ed09be1a5a497c5c115590f761298284825324bc3d2832102520f743d786850d021ea43d98a5588ca27121eec3dd0af61dfc14a85730af61eac44d877e87bb055c32987b308ca1a0c3d44129953624bc3cd87450f4a09e43d0879d064204a41ee85d114aa271432789d30f6618b431783750cfe2a4c3d4821b15d9295623987a487bb1e6c3a2827914aa1eba094c27914f21e843ce85730ada15fc3d78aa7138a193c4e987b30c5e19fc37887a90dee04f41ee8128954f29e43d0879d0e56119422e87a90cfe) (q (ReplayFast.packedGroup 6 0x17e2bc865280b70e741cd80611416204402d87bb00be1d3c148839904b9018602d87bb00be20341b183650f46191c073868313621ff202dc05f101a0d941c6827b00b606540d885d100c20b341288615186619342b285730af620043c4817b0a16072c00881e6871b06c411482cd00be2034619874f0ba21f3c397838d072e0e6c1ae859910221a2432685790ad20b4416c8a9f0c9e0a8c08f845509a61ff422c8b6480bf06c462187bb04522034619874f00be0e6c1ce864d0af61e24168829911d21e8c14f867d1021310e4068c330362310c449474f84f21d3c04e880d186606c412f82750f76310e14a892f0f1120162bc84750ca5017e1b1805e873320340d8816302ee1e2410f857b033e17640bf85a90732201202fc05f01c52e2e5c581889883182453d4c3189be0582540c31b0805234e052840890130a4c54041b1986220241cb839d036217e4469874f188209e413b876d048e1eea620c8d30e9e20341ce8397186220240d885f50bf231043fe8c430f761a045d48810988708345764c41986220241cb839d036217e42fa86850f76234c3a78bbb841a2212469c80d073a0e5c6188809036217d42fc88d30d0a19fc5dd84290fea0e741cb8c31101217d433f864910212eee40688110c562eec3b68983014221f43fa4bbb8f76083413a83970736271416c8455023e133a469c39d072e30c440481b10bea17e43fe839b073a1f8c173868b14160b9c3dd8297041a08f43b6827512e51f8e04e825e836306c440645bf84ea106610d8972871305e44d641b18b7e106440487fd07120b34469876d0a6e14ec40087e303622044468878902da09845c880a30fe906c66188809072e0e6c1ce867f141617ec0d8823d052e09721c4c61d071219fc40848d384ea30cc3fe88090c9e2eec40888d308e61fd2469c275153e30cc326864f06ee11543fe87cf0e5e0e34620822711a60a8c34f870916d2228c2a38c43092a197a621c5490a8e15b440085350a521f8c593880491a7193c1bb87cf0e5e0e34331866111a6151c31d4c4184ea0e5c1cd82d9023e133c2148c290e9d2eee6188809072e0e6c1ce867f0bf619ec106829905a116fe1cd839d0b7e2eec4084c3f853221a261ec0a310d530ee09f869e986f11945e5c2ff13a52eee50589b10f4516fe2578419059a30c44048397073a195434585fb0b7e08344b945bf84ea1db429b823d1776200220ccc3110120e5c1ce87bb08321db429b85310a76091c40088050fc617ec340868510221ff44068c3717961fd423282ff0b7e25225e5cc3701462f2a61bc295177723443c447f982da096a2dfca2311990e661cc839d0c2a149a20cc7bb18761d3c61e87fd08321fe44048bbb102212242df4bbb87360e7461b45bf8cda203220cc7bb177630ec3a78c3d0ffa10643fa880d186616fa20cc39907360f444408419083a02943f180290262030261ec809072e30c41ce86850bf630ec3a78bbb101a1a14120878901ce204410683970736055c2c088010a6a1f8c01481a702c6271422a825d05ca134a61dc809072e0e6c61d86850296039c269881108aa27144064c3b901230f440680e7187530f63fe868110222ea44064bbb901220345dd86810d0a30ee61d8810977709e43a7880d1866039c4088bbb18772ea43fe4bbb872e0e6c0a58b4909a50e261cc839b073a187430f8621102220143fc867b17760e2430a82650a4d039e1cd839d01cd30e62b28156986f1a040734c35861e0d1a619c36306ca0e6c1ae839d0c6218ac6038a0b102130c64068565185f0d8c1b2839b06ba0e740ab864d102218c45058c06985b08844514c2b84ee29aa614c2771109309e13b82d0971314dc0b98b88984b2fac5fc8062984718ac4714a27812e289a610c37b07f50dfe2fe837f0bed307e2328650973f0bfc5cf4c1d8cc607ec32f413b8276306e01180c09833015438d4c178b02194260ac58b0a0d304e35786b9015d30462bf84690ca527762c8858b16111b5e36b89dc97df16542c68b088abb190c2ae828e97db18642824b15807a0332585c01d16152aa617b8b148dc70bd4371459f85ee2aa22ccc6410c7a18fc60343618b320d842cf421984560862585cad316152c563068b14971b2afc5c64b6185e62fba312c62517d92d161c98b448b4b0e542d249fd87262d8236dc3930db518ee1c989fc888318ec2204c0f8c4a197a516c39314592cc63138b308dc70e4c3714c0d8c322bc2348c2f30d212b9617b8ae49553006c5544a89901e2a22565c2751595023e0ca808e80e704d40394901884a2402605c2c9135529e61398a789453094c51449158a7224525e8c53917a12f063408bc0955718d45554a6f89d229ba23fc59108fd23ee29788fa942f13b450b4c098f120da2603c7a306d1277632189dc980b20441b4415b87920f2c00286e70de60c740ad4c03888612b2206c40f081a0d22600c31b16632cc42034523831e148a5ffc24517692ff615682688dc7122424286e2915b14e445642138aee084c2ec45238a5a148a43ac4d90c1a21d42844be9918a062c11a8be897f7277c05a806297f3062c15f826897ef026c4a84bf5875204fc25c4bf3875212da5f8c4db132d2fbe17e885e97db1224471860908052fae136811904d12fa600481b497cf18ac32f49b58c8226d22aac5a3038215525f2c4730ca1) (ReplayFast.packedGroup 6 0x5c43bd4c7f8c9221fc3ae4c7d82d615dc47e4c7b988e1ec263ccc5104c131de3a282930e8531460b881770ec101ae0358c5098eb07c41164c7382721aaa62ec2770eb901ae32a82cd00d5226e149889a9827006c609417b82f63172638c5930bfd01ae0358277039629543ae486190c2030a035c1cb10d231bc233813d15b601aa637c6490eb931b61b884b898af2fac11b81b280d70a8c09e8a27157e12d425c8489013602f406180af00d6315a635c2050b9d31a611182d491971a7c51686ff1195319e0fb8514985b2dec61646c98dba0c0a116c6c904593196275850698bf0dcc62f491982fa246259fc5a9167d28762bb83a714392dce5b98260973712245cd4aa18fba18ac5504c538b52314a545c09d1515318e00b834c951b23f44668301151a162216bc22702660b5a61dc12b1875039e073831e98c30c044f48c5f86ee13f2512c3951449316e3c882ff0f092dce00b83f690ef2dec3278b730d55064e0e28192904302945d641cb813a260c43b88350f961cfc0e5877d04ea2fcc4104c538a2a181c53d487792be21da479c8f318a5310662084048f470c6c3d14c5388120c6c3f248d38a76314a3d1c8d30f45314e1e0834e90ef072c43b8c531066028413089c508aa313243bc87715c13166084840497e7027406843d7889e0f5a43bc09d10ee2fca626c01707f521de43b81cb01a23162624c275166d311e1498796988b0a4c12f4c23953e312c1698c4d05b12f9e233897095bf136c53e4a47861a14d41a348778396034412f8293188e122409b887712d61e5a068c0b300f30344067807906c527d638a85b69367056428b41cb92be072a3d1c4030c12183433187a30a2d21660bf82668caf181c32b85148397072c3be87cb106a09d439f8c23104320ac4248137136221dc16982d903de089c5a241cb83962b843e047e9813a225a234c17d10590bde26d82ff09f5072e0e587730e6a1f543fd89b3105e0bdc419868b0c562f4c62888150856028412f82610fd20c6c4e2815708ea159458f878f15be21640ef898909b620c44fa851285ef072c4d98a471041072e5f989b30396312424483fd04ea0bdc3758a9f163211a4050825f026e25ac43b879705263112234c275103220743f98be7138a16bc2348459166e228a624cc23188f2ea44144c239366291a0e5c9b318be12241fe80b904ea31246238abd0396119c62d41cb9846072c4204c5f936629544148a478166291a62ec593046607a247fc28b040609a217bc2f505ee1f4c24484028dd7006c00f840883970e4417a83c7091223fc47186650c6618d42d98c5f07220b5c0e58c5d042a0c6c3754c5f825604fc59986af0d1a1ae40434c5d85ae072c25b822714b9316e2d882a3091225c455e84b5010e04fc62bc6b714bd272e138828b0407080c0c949b3939626ca627c0c504c126ce4d987c10f962b865d487c8936726cc3b98275106a027439a87d50ff620cc315864d0c9e2a7c1bb826115c22c7e5b48b7b12d61bcc09181330d3d26ce62789b30efa20ac09b8275101e1f7c39f884d109211b443b82d90c9e194c25c848b044e08543168b1e9367313c4d980c517e6097c62b8c599752311262bc293175216fc3cb49b3989e09ac14c89b30ef6308c3b849b384d60a644d94c5584360b62627c0b304d60a64627883513661df2627c41f189e314e40a8c518c9220ca627c0b304d60a644d98bf397521dea4d9c27510d11b164d982608387184c140828509ba0a6c36281c2826b04d45f94c4d844e297a625c12302661a7258cc2a3163131262448b38946b0e4451a4c478036007c4e78732988b20a452987b093f70bfc4fd89489397063c13680c5130526ce08889ca9303063c1368beb01962152495cc1d0dd6197a480c163034e086c4c04035884a02cc19189010a5624ac4d98a1707aa06442538063006a0da25c5c01d1715310e2c7850a98670f044f646e7831e1b9a4f9c63d13e530be12585fe984b0c545634c21828e05040314c07873e0cea5fdc63f094a19d242ac23710a92e5e18783f696cb17d404185f6962f018c1c680b4956f0e341b2403180620352533c38d04d209ac0c889df8162018a4ccc03f00c52656254867c921b151c55d45258a62170429242b185860ac2412c61f0c422092481c63d0e45237e61084d6918718f446148db841a2662465c3b10965232634085c11195230e2e388ca86270c4c2cb850c90f71a0419185c10a5e241a431c5c10a5e17d2408c17f156d2036320861a90030e3433c8677094e171403147fd962e064a3fac10901811f3e04980bc8f7713a40b785088f4705fc3c4c29904cd1db631388128e9f1704290472f8182029444f46fb8e1212620f3c3d103cd016e02d8c248dd3016c46146e780b62e5a323c05b17f5166602d86e8876f016c533439d80b6243211bc05b046d0e6e02d86fa83eb016c0fa436980b60da21ccc05b13290e5e02d89de871b016c431436f80b6237a1b2c05b11b508ce02d823286c7016c464435d80b6240a185c05b10f50abe02d82ae80c7016c031425188b21bc201ac03506160edc1a841e7883a212a0e5c4b506de12da0d8c2fb0695016e02d880c81cf0014373406182e6227202dc1b100b61db41b2836306ba01846038afb0f1215ec617406180c2200402d876d02e6098405186ad0fe9018661989210361)))) (q (q (ReplayFast.packedGroup 6 0x2ce23e9c44d114d1cce3e98733114511be2378aa298ff190433b89bf051531d64df8676985b158c5864b7183f61762551c5850ca529964bb8ba1114629162378a2b8afe194a02fc46f00bd25de3178c84916b2a8c315880a89632a6c27d41bf84a606fc478408794562a6c27d8b7109ed01b601b81ba80d701ac32484b10ef501ae30e8c7f185a0afc0ca88b500d61924405873d0f2e0b44169806d11361ec431b8661154a31d2035c2bf059a0734035829712dd01ae637808700d522d60358c6f0c3a299432482990c3a24fc45a897510521fbc522884086130c241b442d78b22162c1b442bf857e1d4416b895f0edd0cc630e897685af0afc40b87d10e621fcc198881d04ea0b5c315864d17420b4c54f8b690afe048c4514a2b88ba28aa65cc95f0ee903c617f894b01e227a2504c53b0bf926064ce81d705ed0afe63784b11411021e30e8a650962021c324877b108214c44c082bf12e901ae30e8655059a072c03587508963021c2584331866232d641d8649102d0cc665a829f06621d4465bc7a519321e2a198c29f053231bc04384b106621eb44ba8762866319241984cb599660a6404384b111a221044ba877a9967234440e4b9781462e5a658c0a316a90fde05183f695a314e40b980a315a132be0518c44995b088c3bc4cab839a0a5a486c157138a0ddc21b890c995316142b886f28e47190c3914c9f81460e2264bc16d1139323e35486f50765064e0c9826a990f16442824c838a8e311e270851283272ec40c94c2396a21dda60ac57f16ad2d6e21b83cd080526f62758c148617027c56842c1844e195a15fc2c1057e08dc1858063007a26f406948b5885a010c49f8975116900c604f8030951b05e444e45b582e23252258cc6f0c92202c39e87dd0c3a325c61687e910762a343d8829f0c6e2ac416b82d31846048c02a871b096216d2546cc4712fb05ac10d897d1441021e6378087141319246474087951a187464b8a9f1412182c30386370c562a8400f87b11016308c44d8797043628844b58299054604cc49f8b33105211c4043897094132a3430e8c97153e2a8c43e873d184628245ad87969413187464b887d0e7a1f745518a6500d6086c510896b05320a8c08f8133127e20a41e380870d1a25c422a845f114613842d7865f0a26120418d8a08803f007c00e8516951b325c54686370c561ec439e880b1076308c3528c83188d2a3630e8c97185a2a8c43e87dd0e7a20ec61184db0d4a320c62387b1053e2b3433086970b5e1c1c0b383c91519311e3cb8c471515282650487ee990705ac10d896b05ee069c099802c8b6b19842da855111e11c76361871c98e715fc27b4c5383061452539c82901661d720c0c12f14ae060416c488f84ee223c53940678c3a019a616c61d185931064cc8348985b1744033415b878e056a465c211185915ae13a894c8aab15ac2aa46c58b62232a0adc60502b5046608c86c49803188c6294b3f8c462cfa479c62711e52a6e17c8a9a97e3189c6004b6f84f225922aac6390aa903b60ca80ec91bf11e446f4a358c4e321a469c01f1469010602088d29697189c5f847bb8a5a1eea58ac1471629006600c801d0e4e08a40d2465b8bb2176c1b883ae810f1adc352809901e2021c34b89e9139e2a44197802c845708ac32bc13305b1019e033864914ca325c32b8841031e2d2a32bc0670c922114532865b192e16a451b86650cae05fc5a5c26d014a29ce097809b0179196e64b880b0e7a01ac2578299053e0a8415187b112ea21042d48a730cb6197c24783c7025e026c05e868d015210044d0851294e725d442085a910161f7439e8829016a2fe4134806302fe019428a8c530d5e1aac271870516de2ae2532c0670c92257c3ae465b8b520a64303865b0a2a29946204331988e0cc2522cc8314ca3202508c0a5139d25de3158661193e1932198cc511641019e324877b108a295c3248c970ef6211411489770eba0b4464b82290e7a0a6415082a304d609a416c80a5016605fc41481a5157a273c033865d066228d24c4ca65018125de4bb864912ae1dea4bbc9770caa0b343448c9700d619243bd873d0fba202c422875d045216a452285db0bb21ec41cf837111361e5c4b5856b024604cc08f8a9f1666228c53d848f090220a421184d492ef26243248c9700d612bc3bd873d0fba202c41d8845045216a45088a730bb617640c2818306e22d2c31a86ed0de22c3c34b8c73014e25da5a5c371146e29ec151897709ea2c3c1e4843707bd288e237857f0c952626287853f00d619243bd883b108a1d7411485a918fa284452285db02fe1ec41cf8c47131224b4414498996960c641e389890fde10b41a382fb119a288c1f14ca78aca17d2639c12718e532962b9815699471afc0c34ca192be1d6a52cc4df14b1303e3fb83950726303a0c9c26911fe0a2432181931619327e2ea82d0993b0bcc17c84f69937027406a4a85805206924bbc229150a069c0c28023005225da64cc2930fc5325e13b8c7e992b14ec11b8bb5031606d25dac53b046e2ed403148b5865222d21d1c3a30c75324e01e80d4992315943264c8f92be1dea646c56511f9322e238830107bd22d629d88b499130bd417c8512990f0f1c5404c8588ba193a641c7a3063619745984c818f460c6c32e851893ff2c341b3864313fd31fe3248c7f04ea) (q (ReplayFast.packedGroup 6 0x143c59445998b320d02482c9050681235e46b834091f723ec1a04b87970e0d025c1cb830681270e4e18340873b0e741a04a6f94de0d024fcc9f9068129b65368340942f285c1a04a3b94760d024f6c9ed0681105620a8340832306441a0418d831a0d02191c3230681170e2e183408a37146c1a045cb8b960d022e3c5c7068116ee2dd83408a3b14741a0418f831e0d02298c531068114b629683408a6714cc1a045418a1e1502295c52b068114be29783408b9b143c2e645278a4e0d02290c5210681147e28f83408b8317041a044ed89da0d02274c4e906810ca628783288b9f143c2e7453f8a1e14fa29ec50f0a790c9e28783268a5314a41a045438a1e150a5b8c46510a51c36148870c95ab162c2fa445d88ba330255fc17909d6310a532c5730bad1c7638e85b8942b1f4c390492f8c6224ba4ecc20b0b9d0fbe1f783f101a9264e156828a927b11944674125874e2e3c5cd848908d612dc09a81250b4a30642ed40c998420324463483788ce20da178c42513b108fe17882ed047e0aba46fc2ed05e2092c15748b18782016429d85fd17721542448c037179d107e1e8841f07e90c2e215830a88b318bc22c864a908715ec50f484180b201740a8483f825a306a41bc12509691eb623389928f2705c449143418f261eb41a088198522224449147938f2621023ecc2f105da0adc3744793903218c432681770fb21e4a40cc6ad113a20623ecc5810fb1036e0df80da905f029449b47c585222d7a3acc0b317590d061a0875910310d063e28cdd10820d04611406b911e01aa401c2770eef2afc43447598eee1f14447895f0eb11dde3e2888f0eb21ddc420887f02ee1e4c39c87d982fa20da1a0c83706821e4c39cc58102d624a21a0c837107e04bc09b813302461d64417884310321ce413a822906811ce641f812f0eb220dc09981231086206409b882f04ea02845b48ba110061f6439c82d1116211d41a088a30ae62dc2458c64f0c6231143d6484384ea200c3ec87390d5a29943d6821505a207dc0cf829302c62c8241fc83716d22e840e6827510061f6439c883f103211cc329857f0de61a9c16082d905a607bc02488a3020a03da41fc56b04ea210c41789b10f5a0b4c55f883f0eb1210e13a8340907f05dc56a4341907e0b045b48341195e1eb21a0c8371742200c3ec87390c622ac4326857f11462ad414e875904ea0654214863101421f6432685d50aca210c16982d10c9e19fc08f820d08aa237c4588a1506d215042de85f681cf101420180a901cd0cfe1fa83f9067e0d02478c41f01a11a66274893c82cb059442f4657857224fa2e4c46d19b5036e31b828111e2036c06e8698843323ac5b488051146086432b45ab8c7a172228cc5ab030a1462670c5c11369102e205832499bf01ec1a54cdd8146225a56bc163135a2b5a66dc57b0ca53366316856d0c95335e239809b1419335636e86f899a7190414582050ced33361e085fc921b0a7c2eac62b0c3a26e433082d102ae17544864ccb96a21fd2637cc6f0ea1320e326864f06ee320c5494c478b46311a656cb6905a20b4c091821897b32f64285435f86be0d9c2ce4c75843e32fa638cbbd12f628da60cc65f0cca07bc5994c158a6e31c2484c53112112afe09e827708da271457681ef15b626c433684b9157e043403886d2979302540614b798c560b045b48c150c992d162c0892895af1f0c3c0816b0ec92a8e10d8cac940f2e845bd8790932f09d451048798c9e194c3188b7890ef043c05b47f58fea1d9413c87468feb09dc13a8740856305cc29b81ba84a3052461081ca839318844cb40fd82021fd2020c395183216da019c655111e0b3405c87f30e621f443c5881d03920ac440a868f027a00cc5ee8b7b102610c416c822104222c0c14c897504d6206419480a5008218c455a864d0c9e1aac2c2825080831b4c5a280fd11e601040314033827a223c40e80330ddf26c43d2403397ba2c5c1248057058623844ba8269014a20640b8817f0c3e325401987e5037614dc40b8ccd0182136c519832f09ed0ac644782cd0cfe206c5e28c288393223c40e82b10f1602e443b88150392206c2bd86ef0c9a0a64314863104d619dc5e487a490ef223c3c587d10e621fcc05c8b0315da0a640f7822104d62ec443c87a50c622ad443b48798c8231d439042b1911e20743c58bdd162e015c15887a50c6219342bd881b0aca01f466642b18c820b0c33c867704d212946168cca8393223c40e82cd056204bc447878b102618845bd80b917ba1f4439887f305b2088410882d3053209ac4ba8269014a2ec440c817f018207243d28631156a193443c858503ae0c6c5148ad68393281c0e4872085632a8c32082b098cb163c6324cd18ae6205a667c0a509021022643c315190d14960c78524999b20742c0881696cf1bb43178b6683630f940d880c29997038c3904cc981362eaa447c12f111e09dc1694551878224ea0b0c9a10a2a15440b04341868217fa24bc10b092d331e1618268998b164429a85f49987082413441b1804206c243cc069043621e25f3c09b17cd1ff61d684b88ac71ff413842058ac608142e64cc187920f8265fc16b033d11360b281831451045e08b844d09512bbe0808aee8e671fdc3994cbd823e03b265dc2330bf5321602e80b696730e4459c87f695470a5c42848a78c42) (ReplayFast.packedGroup 6 0x2ede3ff8baf9016299440349fd900e106c1e8835706aa0d4c0298051009e22044fe8327173633b42724b9b901629961ca838f14c927f620d83d106461f841fb82fb13f92dc64058393072a2dc25c0c80f16e318ac5a9c61d0cbd27fe1918b708103134404084cc93fb0e441c783348f83189c1c983910f8127de1de85fe9357127c399490787220e3c3fd48e18f72223c3a648c984ea09dc3b589850e9921ae0fa8145029a0d741cb82ea90cf0e4c1c888a69083018c1ae85c30bf90586216814b09ad00060008160906b188c64048338ae6219a3d1c6230f451e263118788906300745c042b385662102416c6271501044608889aa8d1f0ed4662425180b20942343c53713ed12be25786868d1712bc345442f895e10ba218c4af08610546257815082ab12bc0aa44d5895e1a3a0a9c4af02a512ae25784aa895312bc254447b895e11ea08bc4d5022d133e267811689a7134c08b44d189a2045a266c4cd022d135e26b81168293052408b414d829a045a0a1c143022d05160a281168937126c08b447788ee045a0a5c14b022d106e20d81168847108c08b44218842045a216c42d022d130e26181168993132408b44c7898e045a1e1c3c3022d0efe1df8116877b0ef408b44c18982045a25ec4bd022d12862508116898b131408b44a38946045a24ec49d022d127e24f8116897f12fc08b43b98772045a23cc479022d19fe33f8116897712ec08b46858d0a045a214c429022d1a0e3418116884f109c08b481582de1a622d8c4650b611fee01483388fab0e441c78b628f53136c3d447c1880618343d4c391072a144a3c7cbc510351dce25c84b500e227f23aac299159517a61da8862822f17a443581168bd3028c2f44735852a2a2a363c3e10c1a11741f28cd905fe306c37881830dc2245a2f4c815106611cc08b8a0d0d5a024c62287a8818f30840c580c7118d161e2a88c8d1735078e03a81e2847708ec14a82ea88d30a54428440f85862eba0e5c53b176d045e08b875503961f043c7840f19d61dca207c40f10661e3c234882d0b02234432688350c62331c3d44469906214dc0ca840f16a627fa207c46910661e3c2c3840f13fe20b42c0895d11f9161e0e587c1022e1d544478be088d3103c0c78772881f045c3aa81cb0f8233ac3c741cb9066161c3d4863108d2072c40a883108e617a44e288350d0217044648b110572103c483458783962054418883305220ab44208473138a20d2234c4690126072c40a88330f1e161c416858111c1161e23485871062091c00382b08b0f187c2348093022e1d540e5881510661e3c3fd87d50e6a1dcc13c845d177e15c42c2889305221ea42398afd144e0f84363858702ca18340c28ac90a292efe41981cb102a11a404988e0962b14ec5df446988d2097a420c68118fd11a608b846903962054418883305221ea4318864908e620d434082b9162209a44208a3f0b8217a44648905081f19ec31f811b081e12a2420c1ff1082284a2f4c8310f1e20cc2948c17105911a6130883303962054239878f02e620b42c085e8839722740e588330f1e160423441cb8146072a4ffc8e50ee520c641881710ee620cc4188cfb0f1d26561b6830319aa0eba418c83310621e3c2bd81170eaa227440a8993813623862398ba490cf193430384f70ca6201438084730d911c8629c89348c03051c64945e98ca620ca2cccbc117060d742cc41cb9066193431887a90522097a08bc78f1066045c2c087e91059045e08b864d1065045e4c988330c0218a431881cb0f520b0c4708cc7127e02c44ca8721022e19e433e868f0bc617a42e285c100c627fc4338772961b00f40dd49ff832a28fa4cacb0d185a0d9c4ca499390662c540588bc70c5218c431587a9106a0ab41488cc713fe264a5e3c78f10662f1c13081710ee633ee0be873910592f1e41980a1178d2c563f4882d0f1e20cc67d84db19fa06ac53e87728357231c58a8c21072e06ac0664cfd90661e3c2c080a109e6205267dc82d0f1e20cc59d87390ee533e6292885500860c925edc31b17b52c7629b858b09d62c744de4cf783f616da3a7c52909d21d3a67ac5c10ced33ce274861a99e302c45d64cef853224fa1f4c17d07d133b618683f699a705ac143414199a605041ae4ceb825e25aa674c5c10ce9339e20e841499cb0a7409182d299c7110c1b44ce18cee2d941c64cd383ea0bac15a8c2099a30e5c1774c6b85c209bc37447898b520c6c0568788988702a405f441f8142107a619c2ed03fe043c03f806286c307341b04c2388ca194a60dc45d144e217a35accd11035006e00d86b4979f123455284b496e310742084b3f843e17623c4c31b0b522fc40528789167d2766232857316e21824325450f8a1e2762458c50f1161290e2878a429773143c63542058a1e08121a0cce106811a6634c8340975f143c669490992120d023a7c74f068129362878a4c8ac7143c2b145258a4a0d020c9c50f0325243e487834096772cec1a045238a460d0248cc919068123fe28788fe9397143c4e546e78dce0d02533ca67068100d601a8340904b143c412488b91160d024bac97506812e6e619834090ab21541a049f393e60d02461c8c30681218e431834090f721ec1a048c991920d023ddc7bb0681080e2878202920f241c1a042cb85960d025c7cbaf06810c8619083409653))) (q (ReplayFast.packedGroup 6 0x1ef413a88e511f602e415f852909d20a8440e862b0c9a27141bb88730e621f443b548e591ca31ba482ccb30f1523963de890511ca205c40e87bd0e621f443f0c27517421f82482c7bd04ea23ee3e885d5103923961908ceb0f1521ce439878a8c87190c3228b0091971884465882b0292238605983629197188441584230eb12326059814b01a622f601f8397127d22e60508b72916b1fa441e48b3877a14bc210832312220d1a420c685029a051442048a787a611dc42548a3861a079c485888b88f211dc602487b8b762b52433c3d113fd218e18183bb8dba113a017c3bb005d040e4dc82d105a610dc08182270d51217e6068b1a90670b64080857b0bb207ec10c48158b42147a01ac03516cd1b1e01a86c6901f00d441940db806a036a092c0350249202e01a8b8a900f00d464147ff806a30623fbc03514b9086601a82188fe700d465647e1806a2de20b2c03502c9000601a8000810f00d404347d5806a32a23e0c03510bd1ee601a8c8e896300d425847a9806a2d5a3d0c035119508b601a822c8f0f00d4609476b806a2c7a3a6c03516651c0601a8a9a8de700d461d41c3806a070a378c0351895056e01a815a8ddb00d45b046d3806a2b92359c0350d651abe01a8b0e8d5700d452f46a9806a228a34fc035152515d601a857486b700d41ad4693806a1a4a34dc0350d351a7601a86f08b8700d437945b1806a1a7a2a9c0350d5d139601a86aa80ab00d402a4451806a1aa2227c0350dd9112601a869c881700d43804393806a26821c8c0350da50e3e1dc84d68703063c445436f829a0e5a1abc21f16dd0d5602e8a1a86a7026c13c8942828305040fa4317877e0d22184c63f100102b622784510c3501de3a1888f0f01014e2328a0c80a3191c1cb89e4809f0efc0a68116806b01dc3f9835706aa0d4c0298051009e0c2401a84e5062e1ee444780ac862f202c03b87f304ba0a4435687a0806b00d430f87a8861300d430f817d0f521ffa01ac3090ffe2ebc18487ff00ee1fcc1c8838f070200d403b87f3101616c41de4035862e00d41b7840b0fc10dbe184836f0ffd00d61c9831706121ffc01a80770fe6180c30e8449101e1f842e082ff194e13da1c9c3090ffe01dc3f98391071e14bc1c0cb630fc10dbe03b87d50fe50c5e1c8838f05f60dbc18b852f066a1f8218bc30900ee1fcc1c9839107020c5c00585c30842154a2e1c0770fe60e4c1c8834f0646154e45387f687030c243ff803500ee1fcc4058381070617d42ff85c10b86203c3158c0f0faa1f8421084d7123e1332224c52f006a0d5c1aa835300a60144027861d0c42203c39985c1064623ec5fd890506d20e341da8cdf06fd102e1b783bd0a5e01dc3f9839316720d1e1918421068d0c2627483090fc20fdc3b5840b100e14a40be8bcd0a11102e4058391071e0cd4421855305f61e1c2b28ac687ef13a429681730a12005600a88e4872b14b40b9896f12ea063c16d81b486130fdc1ab804f00a601441a983550fd21d342058733064601dc3f9888f0f7214ac4058395071e21ec50b88070b62175c210849f0aca10445f683d50611102e03b88670fe502b63f4874c806b1f041b780350d06205201ac7c106de102c40384490fc21ee434480770fe6223c3a6839316720d5c027805306a60d540288b9b09ca0e541c880b3006a02b413647c188921f8440580770fe616c430f8357009e014c028835306aa188439983230c3a203c03b87f3084226ac341841711c1112603b87f306ae0d541a9805300a2013c1b784490c3a188440787330d061ee4447874d0a4b108c5f9444986de01dc3f9880b06ae0d541a9805300a2013c1c787d509ca102c403844902f205cc3c388430ed5102e33f881486df0dbc40543f3883a2e5a03bc80b00ee0dbe1c9838f08da12ca03bc80b07260e5403b836f0d062e021b7c07716e2203c33f88070f720d5c1aa835300a601440278395071e2e6c2728ad30bae22e411485650ed622cc0b988bd0fc101de03b89ab06de127c40a436f9336201c03b89ab0fee0dbc214842708161d343f087c1120e1dac45a8525101d0dbe3fb807713560fcc1b787e087e7266c403807713560fcc3ff83bd13fa1ee446488b5101e128c3d4852f13da218c2e0820d046e08cc2b2876b0f0e05ac53649fd80ee26ac1c98391081222d40528b11101d266e40583f314ca1ffa1f9c3f3100e266c54687869337202c1ca838f0af6175a459c17308930e541c8838f11720cd44cd85d687e701dc1f989fd0fc10fce213830d0a6a242c1f9836908f222cc23f43f3888611241f949fd80c21dac48388990e9926ae1ab835506a6014c028804f0c3a18844d5880e80ef01dc4fe8bb7178e2f141b44bc780ee2ab41fb4bc587a611dc5784bbf88ee0da25dbc3b908f213321b7c39307220e3c1b749fd80ee0e441c7841b0852109c3fb874d0fc20c9431087c1116a0ce440780290a4a1daa40ac8b5101d01de1c8838f13fa1fdc5db80770852109c3a687e1064a1f0419c80290a461daa03bc80b100e27f45db87f7072a0e3c03b87b90bae2b4c2b2857b04521e1c3b587c1102901de03b83f796e2203a03bc9fd176e1fdc310839307220e3c03b89190fc20dbe2018335078a0bec1fb4077976e201c4058395071e175c56985650af608343c38179052a07940f482050cf60dbc0a68077022d) (q (ReplayFast.packedGroup 6 0x1f441c2876f103a18ac0ab858517a61daa2ccc50d137a0bec6038b28870b01fc1c281730a6e005600a850c8b0f09dc472439582e61c8219ec49d19d106d60da8751058b1fa403f41b580fe06d41628277072a1ef2162c07f036a05cc34c891f035e0b1440f89c30b8200cc5fd87bd067a0c92162c07f036a20740b98c390d3106d63b78279103a1dbc03f8529036a1ef416289c30b820cf41928bfb123e27e45b282390c8d0cf603f84e908fe0cf42c58b010c7e166219ec5c1138614a419e88d6858b207c315807f09d214a432685650a0e005c46b41b5859a06d4439881e836b06bc3c5821b00fe1d3c0bf81b5150a1f920dac07f09d206d423f858b13fa2c0203fc1af0f16205c03f827f103a18443de85871186207c1628751006623ba162c27f102e20740d7878b00fe230c40f85810e721dbc298864d125218a4318816319ea2e0c3d282c5046e2c3403148c391a2205a308c81d102e06bc3c58611103a09fc03f8817035e1e2c461824711df1ce43b748c38b82205c3c587390ede14c44fc837f11861672159c2910565161e13a82770ede1d4415f881f11aa2cec0598cf8894313b42dd818f0a410c263fb84b884ff23ec13f4281828a128408b427f80fe1dbc140858704fe1ef45098ba317ba302c1488063103a0c243d2427f85021dbc13f8751035e22c613b80328b0f1dbc13f875100fe08341238c290f790cc612488b084ff09fc3f2807f0b0e0f0447d876f06622adc40f45878502235413f87e5102e01fc47d876f0a76010c11b88ef0376018c0b1858691f706bc3c5881715be2072477c53b11dd23ce2c08652912b2bdc0d3461191a2207a1bec4d106fa045a13fc27f1026205c0d7878b103a1604468864d0ca6207c31486310f4a0b0c23689a085030cc440f427f8662205c03f85d1035e1e2c40f831b0656136c30f8731169605fc663826d04d21e940528299071a144c479840700ca07e43088609050209fc08381c100810cce24487a28663205c0d7890480ff0ccc3d281af066222541568bc305da044403f86e9049a07fc134489586661e9440d8817035e1e2c2bb87bd0f1e22543b782750bb216844da881f057e262c0e24895835e0cc419987a5102e1e2c44a8cb3103d2256161840f12e90cc619987a5102e06bc3c58291103a1ef43c787390ede225414c82c30662207a44ac81b12ea2f5440f89b513b6081450a45e98e72207224ac81b102e09dc3a882bf12ea207c24a8ab686670ccc40b455392be1d4224ac4db0c3e01942bb88fd09ee17740b18995065a0cac519853d02fe06da219cb050f150cce40d8645103908ee1cb814d0fb1037e06e80df0f8107162bb816b043e069c27e85dd170a0ccc4ca41af903a08ec0e287a5035e0a5444a83b70d6a09041758397061326c40a641af835e1ef20dac5c10a5e17a4670863f0c7a2c020d7c1af038a1e9411d85650e621f440da881b0d6a05e434c876f04ea15ac5748101053608620dac1af038a1e94318823b0aca05b40da85c113da26bc24e84a319760f0c1dc8b01071a27ca0dac76f04ea1f44486881e82db05b40c78531047a06d20d7c1c50f4a27fc40d81af061226c41de4309835e29744ff881b038a1e94318823b0aca1cc43e883090ede26c46728ab105822da432785b106ee170c2a28ba1102e05e429a85ff1652141c11986150592128c33c4309847a24ea0d7ca5d13fe206c30f823b0aca07143d281cd0fca26c418484330ede05b411e8c15143617fc2fd881710da168426d82990a2a06bc0bf8c56886718c4327837708aa2da467287310fa22ac4160855308a21ee435487050db22e842a38549100e145418d8813092a197c40f849f09a6047c16c819916b10c2611d81c50f4a18c430f8a5d0fca193c1bb845516d233944d889ff1036073439887d107720f0c219876f15620b042a986a90e0a15145d085471602201c18d8813092a197c184881e88670f0c0e287a511f602e4535886d103e0a645ee8b1704d6018c2198c0b0236134252ec9ff103607143d286310476159413a82770ede05b450d89af11f71d441e18ab711f6207a50dc23d0ea2187c60a85fb102e0afc2d084db103e2adc01e8af9036527fe0e287a504761cc43e885d10af21ad40bc89ff04ee098404e875093ff339410c829b0fe5278e24f841093732adc3a8423b84762072386c7a50c8b18c4490423b838a216c3d241e3847a05b414a81f504760e5c15a81e2847f0c8c4f141c5838a08fc3de43998842133211fc2ad052608fc17581110731190e14c897483d309dc3f0886c838b071440f829310ae1dbc13a8177135a2c843a8812f001a0e140f4820d05b10e162b28157103907160e28641058619e20e2c9ff103e071440e84810fa60a243de829305320a3430a86410c86207c42b876f143609d40bc8597070a2c840f48bbb0ea10a2630e89b8838b1f4c149870d055a0a3432281c50956044c11f41c58fa60a4c1568289038a297452fc145029a018a52ec293047d286e40b861d0e621f443b787e1137127fe4da867313fd285e2b9893293ff0a4c32087d3051927f631f8ce919ea127414c8b0293ef160447e49ed8cf60e3433a8aad048618fc58049ab8a7627da4d0c49f0cf1266e11b85fc923f162c2c88b0092230ddc2a3869e8663206c198890784ee1d4447dc7e9057d23963f4875090e7) (ReplayFast.packedGroup 6 0x201204fc09d0199017e06486e700be027c342842d03560ba41cb803d037625bc29e41ab848a0b841b2409f80be06ac04f824500a22294217409f813e017c06482470c8e0e5c01e81b3037609942f980cd001a275a0d5c1ab048e072a0d5c09f048a2adc257409f80be032417482b9095d017e173805f085a072c2578c4f1621017e16f893f05ce027c1ec842f0d06174c02f87f10c921fba02fc93f0dce187c42a864912ee20ac42387df146a0c6c02f88eb0d3a273c3818496813f0b7c49f82e70dce032405c83ef013e02c406581b3037605fc0c588330a7a018c50985f313ae012c38c81ab09fe1fac3f888d10f0913fe5a58333107906ae5d4882a813f0b7c49f82e70dce027c21785d3115d027e04f81aa87df0b9c44882df04d613fc29b82df127e0b9c06486e70162032c06281b302fe062c1f787e5103610bc409868317b620d440f43ef88521c841f7850b11b2185427584af0b9a19f246cc44309511c66052861f14e61fbc18d81c90c1a101a27fc53705be24fc17386e70aca13fc45780b1019603140d9817f0316293446c8429095e23bc30b86290c7a18fc38c864d161123be30d867d07a612a246cc81d0fca204c5ed864c915f24fc5888267095e05fc214881f103a1f9440d88130c5620d641a8a3690ab2154422485988e6283242ac8490fde1e2441448338ba610b429e46e7831e1b9c0b88805806e06ca400c1b3018e00f4668476d88360f444f1472182ea0c545ec471b8c32142a0a1c1490286018a1dfc149077e045a382c4270d370ef426b46719082134a333c3bd0be9191e12382e8846b08d461044b3896612d2283c4e90a0d1846021842b01a912ce03784b28ba71a140a582ee8477091c11d868505d508ee342823a8b731a6c38245ab82ee220a2ccc6930d41158e34288ae8a47063c5fe44a199b21444325860709ee0c043e0446998420352219c5490a8e2c9a0f1c17112be1d7c0f1888f113a207a0f1c7cb10921e4c3e587b3136211a4423868503c61ecc234884713621a143cc84330c622f945a8881e8867091c2b28581086620f2234c469125e1e62219c173171214dc32343638d0a2a5219ac31b09b60bfc51a89cf1696144c4ce8667066a042c0fc88f50ba60102178c2f101660d8a207c0cd06c709441b1418d831a23621eac18f17d621520dac5830ade06d2002c2ff09ee2e7c559860d09be02641ef800508be11c42e142c58a6212820fac3df07ca0f241e583db036b05a43e041af8d3a27d203fc3bd069101f641982d0809b0b143a8807d035e01343de84331035013640e81af0f1601f440d857b009a19340ab8631103e1e94148840e809b207402687e5058a1d440da881f00fa206c0fa807f035e1e2c1ea832500fa206c0d7878b0af624bc32687a50c520b0c4d043d58a461dbc1b5c21f04f200a452741b580fa206c0d7878b17ae2072026c07f009a06d43b7404d80fa206c0d7878b009a15ec40e404d903a01f440d81f5035e1e2c10f832b0fa2210c2ec8b6911d620140ab869306b61bd438d83af009a16e20fac07d103606bc3c585c9103906d60b984e90e4101f603f807d103a247c2b2836b03ea207c32686310f4a0b0c329867908da127203ec36b036a0f543b688130b321ef40fa881f00fe06bc3c5807d0a6e14d43b787e50b0e0c6c51082990cf2333c2b1407d80fe16643de858703ea207c1b58ce10b8a06bc2d5876f006601f44dc45ab8b321ef40d7878b036a065451f894514410dae0fa881f00fe185431f891f147a18441ea8813036a01fc30a81f5103e18f431f8b0108fe1f9418d836b035e166432087a5103a18a43b687bd0f161cc43e885370ede161c326821b0b560b644cb857113763124095866f85361aa2308c3d5102606d403f861503ea207c31e863f160211fc3f284810ce209a4416817f0c1a07221eac1f5103e01fc30883d512062164252891f1602200430a866f116314141bd85f4900316643de81af0f1601fc30881f5103e2164252891f0b0e127c4008ce100fa19cc3b7893f04362bb43a848598c2216643de81f5103e01fc0d7878b103a21643b7817317ba2c5c124806d11621d4242cc21b04ea0b6408f8a21053219e449f86290c82193c22a80ec8c2307d440f8859093e184242cc1af0f1616643de807f0a6e16fc3b7461180fe14dc3b781f5103e16643de81af0f1620742d5c21b04ea0b6408f8a21053219ec33c85e50c522d2426943d58c320f5448f8a3c8b3320740fa881f057204443d286310b320bbc2d589af029916ae0fa881f0b320ae41778c0b00fe207408887a50c62018c2e285ab178218fc48f8b0110b217ec0a883b88b3307d440f82b904d206d41238385847228fa0fac07f0c22207431583850ede166429a81110fd207d2439c62b0c9e26bc22a83c3160e134a42cc9af029507d63f2875104f200a4327845501da047c4c780c101260294130825f02c60b7442c81a282230a440fa8bc302220d722ccc07f02fa18440da83850b3208e41ae8a3f17d5166603f81b5103a06bc3c58599065618ac311815716f615942c285070bee17fc26c85a1077a144c371865e8b3301fc4de881d0c5616643a889af10e516663f281b5070a1dbc03f881d0caa00a461c859890e718440da865502960bbc28785fd07860e5a323c5070bee08244e046118f7a06d40d7878b0e62))))) (q (q (q (ReplayFast.packedGroup 6 0x16e296818f02ea016a01cc78100fe1e143cb82e10e8600e413882770ec21e0c394886f05460a84097821905b208b40128961018509c603f878505c21d0c3cb8781007221bc3c187290fc221bc15082a3005209dc30e87830e5204bc3bb8b6914ae27140ab8a7905b2263c0608475122202543dc87ff0f0e10043fd403980fe1e1417087430f0209dc01c878b0e5204bc155879104e20a5c13d80610ec225a4436831f83de00a411380fd072109c617087430f0204bc03f878504ee21443b0802910da263c0608299012602941318271062f058c51842ab8f021e5c170874304ee00e43c58777025e01fc3c1872909de0b644368a0716d207bc155877f052e21e4672885108ea1aa4113876085570a643cc87850c820aac3c683d10836127c406867d08220c9c28e42ab84f60a645b484ef140e1e0c31083170c9a194c304847504fa1a744ba86d10ec20aac01480fc862f09ec3cc87830afe15cc34e87950da21c5433f82ab0b6e0d040848bf085c31e043cb807f0f0a00e43c587830e52028412f88f104c21e340b182e10f320a5c1618641198e31440be817f04ea1e445a5819f042a2bcc3ca8a0712522da42e08cf50afe170c505867f0de62e4a170c78b01420984170817d0f210b863c584ef014223c43c68621140e09840b1862b0c9e317c3c1872900ee2d443b0426f832a31420f3c2c3139503160ca80a318f101fe01c878b16a21e043cb80390f1603143a182770f061ca43b08777025e01fc3bf81e70c6209bc614886f0c9e15ac10a8227053a118423a87950d52040c503426f8c62109c3c087830e520f4424f841106320c8c30f864d05a60b6414e829b15e6089c5b4864f100e139423a856d0d3901fe13b8777084e01fc3b041e78f2e1e64315861d0f0209dc3c187290efe0a7c4868ab1156a29e40ab89c50cc2198c272843706ee16bc34e407f80fe1e341e8826f114e079c3918479181109be1958791025e09dc3bb87830e52203c1698795053207a43cc81558c8219fc4d0407f84f609dc3bb8427025e1d843c1872907fa30a42b58215044e1e541de886d02061e440f48799072219fc07e834100420674194807f069d040e1de842712320ca452340c5865602e405088f104c226143c686210f2e09bc3bf87e90ec22da413a82c102c61e0c3948791140e24a42bf844f0d4a01dc3cc8cc702fe00b40d1407784ea27143f08a9f020500e6170878107b20c5c0358799174e01dc01c80770f0209ac3cb831f066203141308465127e1e3431083d900d61e6413580a504d205fc195888f0f061ca40b18c510fd209d4624879113a6308c55e864f142e0c0427884810916120c3148795034619f40aa85c086631e5c18f84650f0201dc49f878d078e18841ec806b0f3209ac05289d3141a0bec55e84070c9e024c24083190c52035433c84cb06910c7e3c0879700ee24fc3c683d9062e01ac3cc826b014a09a446a829708e61904216862113a60bec55e81490902082433e43178fc601da173c67f19e90b8603b879708e6274c3f48c5a85070bec466427d86362d6c203882d0d3a02ac5ba426f84f62294166829684cb0d4420e832884a31a1452f82ee848b0e5c16f8330846b0f4443b826a8373106c44f41b78d0a14dc1e185fd0bfe155c2874115822a114a0d9c18f0a6609a40bcc2b7072e1ba40dc417582ea06da065c77d0196207c05088a504c221240b182750fbe1cfc0d9879902f20a4c41e87b3174224a45b482c115623394102c57f0d5106ce39c88b48197032c45a40d188460342065c0cb10fd0526031899902920c5c069831914210336132820700c626640d940cb8efa09d43ef873f023202e41668163040a1fc411a842d084a20ac3108c61048a136c47e8565019603340528abd1202122c2418b3702ab00b435186a10d3a11442a386ce819b02740aa80cc819700844cc8343068a032c0d381a3041a08a40bf884704ce082c2fc42458fe21094415842d013a09144cc80cb032209b2122c621081e058c63086210fbe029455e89cf09060c7c370869d02ee0f743cc423582321df410287f102c609d411a88cb048a0294059882b139e240418c802118c601fc29788471936047c128806303221d54134407f89de233429f82fb00fd08d611a8245813a01e20aac25102a908d63be8275023208143f8816309de1f7c39f80a50166240441580210c422af463089cf0916120c18c8c63046a233447e853f05f60d241e0806303d6091459b86a8848b15b442442358fe21f7c18f852f0dc215d4423420582c61f7c39f82ff129e024c10280d100f220ac05283c712b22af41ef84fb086e0ddc26f84dd0489081617f816304ea253c04982f70fbe1cfc102842312b220ac1e383df09f60ddc26f84dd046a029455e8437048b02643e0423584da05fc0c881a300c600840a480cc840b27ec2328848823302c4135809d0231072e34e8b74837709f430582828367052406941ab8c820b0c145828d0fa606aa0d6c537112106ae102867d141618f449c40cf856e09ba063c1f90b6d027e0a5842901a900f60b8803d018e033c04f405f8c0e145201ec1ab018e017c01e81ad19a1033e0d5818b00be033a0d5c05f018e1f6440086e905b609ba067c0b104ca249403140c7846a031a064c31b0c3e2aba02fc0c90316017c04e8c210c02277c06740c998d6) (q (ReplayFast.packedGroup 6 0x187c4b5808d01b2136c5a5815d05b2251c11088450fb616044948169079d057613b815d0ef226143ad415d89b62d2c111857711fa32742ee816907560f3a06cc61f09b6007c02282cd039a13bc3e8876f1966207c06c867f103a206c3c7807d18d20a6424a40d989de09fa046c4db003e0f6403583348117022c4b58981133a0b642c0843e81170114195896b011a0b64169822301160364413815d10562344414415d8532011430f815d0cfe136c33b85a11655057632087a7105204fe2c0885a81b301141958327039a036424f80f300661dba079c41b11010366111820d01b2078c14c80450656234414f881d0f620c9c422841b027e0f440798881113e12fc05287cf07e904fe36b889f012629da079c3d108360734440889f0936029405e809307ea11e425e8b090fa6157414789bf0bf503663be88d10ef5023613b808b811602344af84230ee102363a8841b0ea5022e193808b02e20232045c08b011b1dc43a089ef0edd022e4af889d0ea101ce2b785830d39011630f8a1d0b360bcc17e813712d60114108822100e6022c046835908720cb42a7408d89b6187c00f84490d7e16c438486a90ade23f40b48187169614542d784988117136c30f801f08921afc17e82f3096a12dc22d832d0d5205d42b7816911f901ce09b807308b62b62039c61f00e621a409b896b0b360bfc26d832b064e022c289831b065a12e4236808c811701cc4348045042204dc4b5859b05fa0bfc1798a1d06560c9c203808b0636023662e895f011a1dba045ca1d0c3e166c17982fd008a0844203807310d209dc09b896b06560c9c2778a3301e615bc47e81690116036441840f38d3a1c542db8625057e1d74046c95f172a1dc2039c045042204dc30f896b0b360bf41798a1d09b60b3c09f80731632043408284b7065a28cc289808b11fa15bc34e871519ed022e0b481d5030e20c407986bd01160234278869c827f187c26d8439027e121a039c4db0c3e007c2cd82f3008a084411084490d7e04dc4b5807305fa10ec354407389b6187c00f8045044208442d88709059e04dc4b5859b14662d2c28a832d02be12dc32e8498808b04dc30f896b0b36136c00f8a1d05aa17cc0228a3316961454196832f027e12dc039810d0cba182a022c61f09b604dc16a85f312e625ac2cd82f3008a13d40b481870d7e102c21f40458c3e136c09b82d50be625ac2cd82fd05e6007c50e88fd0ade076c34e86bd0e2a15d40ae81dd008a1aa43d4810d19ee12dc243c32d0a2510ee2b788fd02d2061a21cc60109710ea62428b2c82bf166c50e82d3027f187c1d4835909b6007c30886bf027e010432e8659096a12dc21c832d0c2628cc0af8174827f187c26d8487027e12d425b843b08720cb4309815f1465184638b86ab0b6d0ea65fa83a90c0310dc25b413f821a180425b412b825604fc272460b8b621bea300c32d02e9101e0e684ef0b02234422c8a07035d0f3e30f831b0a2607e400f817510621b041e78055080e042c540459b826e166a2f9c1fb18cd166e26d84f70b0213ec0eb816b087e0b622bac1f7030d076e22d81da887f1dec4af8c5c83b7187c5fa856f09b6007c50e8137097212d40ed82f505e6322451984fb03f2075c16a810d0cba01020edc5830ade136c30f801f0a9e0cb427d81db01ee03ec21f80890369153e26d801f1466144c0fc8a2d0b6e010438a84870d3915362c1856f05fe169c0fa453d8792117c1ef451d844a23e2287c57d0bad142653a87c088d310b40a580d4807f028401f84688a0715cc5ae864c8a030f4420d83f489ff109c45344f18a9e1532273c13f0ff9137e01681a4899702841fd449781421842229c88f057d0816160865317422da4102445189d2142428585290b35103e2b285030a0220542eb440187760c1212cc62d0c5e113a043c60d079631cc0434039877a10b408b401384b2004c01c825e828b1a14176814505d50d3e1e3842d00b200fc0a484e701a90d0e61982ea8567043c0314145828a0d7212cc25d007300e43cb82910efe18c443e834304d21e2c44e834f0ec20acc3c2889302fe058c12c874306cb09e456e425984b200e43cb82910efe18c41b2878a856700e4449879705221dfc318878b05661d0c050826106cb26bc004809e856700e4449879705221dfc318878b05661e54490864f0f221154236830d084e1934425817d0aca1c6a159c03906ca11b44e28799056626c43bf436581720d941a1878b007209443428427077a082417781110bf608d43bf856515e218c422a865086cb1e2c44e834300720d943ca835d041a0d3c3b0816304d602c43a1827907df25e40cf436580720d943c883ef04be0a443cb86450efd0fbe051878a86cb33743c5434f8f1600e4166885105221e5c3bf8631069e0d9445b434f80721e2c428879705221dfc318834f0f2a0d9649080610f210d3e01c88510f2e0a443bf89b1068600f41a2c25100b201744638051016d0d0e01c82b90f320ab43bf83970f16224c14c861d0c6e198c240866100ca1e0c39482dd05be1e5c0ab864f1362151c22a837709a602041e1841b0f2a1e3454c863a82f3063c299817886831a144d5433186ea0dc419d42e794be134a170c17f141e063a138c2710b6d0aae20d8b34852f1904173427183f607c461341758a26145c0fc818680ff02dc5d8805d1351) (ReplayFast.packedGroup 6 0x20f42c0865108ea118418f45c383c61df406c86bf0fe22a1c4c7431f87b21f7c39f816b07ba294427e844f0dba0c0c3808095131d081642484910f96078c3be827905b2085453c8b6910da0a6406c831f1056170c41e8ba1040a2ad457787b30126077c28081c71115170e06c841b03c61df413c86bf06421fc419380290e5d0c7e0f1877d042a29e45b4827910da1f7c39f85d107fa188418f83910b6218c40d7864f0c9a11d42e1856d0a9220f40818321164e1fc218fc29903c61df439f8ab50212043457787b3063e101404981df0fe20f140e3842711160fd2102c7df0e7e081423a8a8881b3207c0f1877d109209e43ef873f013611cc5d5894101860f841f2882b0fe2008430282fb08420ef406c83510a6a20f418086c68d83091c29b8be904a100960f7898f01862bbc012822c8d7f109c1de8535061a291c27f88a312163014194859114dd1af62d887d4855f0abc0a688de8d730a440a046b38eba223c40e46ab8e96223c3f246a78126250207fc0610ef1006e07f801a8d470f2c04c83e08d43077c0a4879a871b0e3440b468782ee098a1c6c38d0f85073623c8a62809705dc13040138096004a03fc1cd00fd11460e684508cfb32ec00945ab8b56004a331cc25002505b60b68012806707340194355839a0d5232fca8b002519663dd801286430c84009435f839a0d7a325c1cd10f1191e3fc80128c67215c009462598ca004a308c6870025182e40480128b3b07346164181839a06022cdc89b00250c4e189801287130e24009459797de004a2cac8e90025093e0e6824e876f0edc009458f9402004a1cdc39b002516360e68af2846708cc00941c7838e004a29fc9ad0025148e4738012846308c4009448b8b1e004a14ac1cd0b3909360e6824c8527165c00941e583ca004a11ec58d002507ce2ca801283c3078400941df8526004a0bbc177002507760ef801283b708f40094149852a004a077c2ad17fa2374148834280cf206c291848b108a1d6c03087790fb61cec30587c700ce211c0a481db00262a8c4bb8b7b12d611bc13a8a210ed6216404c80ef03e605940ee41db88e61ab42cd83890f5d05260308779107209d446a84730b36194c06888270c4227a417d82ff09ea1fb4216814900b2299c0ed853f065205fc4e3834c8c17211444982910d5a1eba245c8450eb6122c3e387e90eb6119432989cd0c031cd4009448b908a1d6c03087790fb61cec13a87e9107200d62328cd9091630dc32989d3166e25dc01a87f709ea1a7435284b9025600b410a81a68b37024c506454789d21232291c5231089008e0118afe8a47335c40d43739322004a0ebc02904f20d940d281d70c9901862cd80610a8e148c3e3406180c23282046cc9900250186030883909b621142cd87db0c021f1c447812f10a20a4c009808d139a13dc205865306e61b22300c7930b3501862cd80610f8e0a444b74061911e018440d459b9306028c3d7881b0d5a21122a3cb511036223c650448595f6004a072c485155629d407284b48a2f18cc43842f985ea0be428b41af8c622da4326864f0a8e11d40d7459382960d8e1b180128aff0ef429a85fe8aeb0154366455d8b621bfa2aac0770e8d153e1048a3e89e3087c59242458aee287a0bdc18f0a622cf20bcc3bd0a5e2102070c24502f1012e320828d11ee03842e68063009605ea270c31b075112fe0c882508943164445842438486004a24ac67f093e33a21f9c3d107e5124e327856b08aa32f2248ca83002512360be852b1269122e18089d11445121e65780128877121c009407798de0b3421d801300ee325c3fa4487995e1d1203bc75d0e9201dc204c62b17a60a842ea40778eba10ec0ab840905a60a7c3a280770e82004c63b885680ef10ec009875d18de1c943a48077193e1d5a204c75d0c56193c230815706ee10ec00987250e92048c09986a90ada151c204875688771d7424381570b0a1c943a4843b0e822a7c3b5443b8eba234421d8756890f31bc16687f500c223443ab445b96a21d0221fcabf002501de2b6857f0c3a01da21dc06118dd10260e68c6f0c3a198414f8c77014625b2203c3a7148110062c9801283e317740f885d6875b25dc327865313a618b41ba84008753187c4c34307877a0c1a1d2c5a9074e0eb41d283a9080e3004332865f030a181c30486330e9a144c34e832d1625101e2d483a7075a0e94244848d0d66138451686e30a310f3e2118b2e82c30ef40b043cd870e0da21d5cc3d00250e36447875686b31d4c447881282df05bc009434789c2155202fc61f00bd0cb62458c58860f050c08b42d588ba16e455c42cf8c3a124c331401b815e006c35c84e303061b9448b427f89c6060c5cc408785fe021c1ef427197421aa2120c2410025012602486a70b85076e1c6826882bf12cc60e86c482bb192c31784a081b30ef429783468157136c17f830102b501ce17983bb060d00ae26d821b005605a40eb84f709b62d2c17983ce8057233406c82fd05e60844111821b0636136c30f801f0a2623f419c856f02ba00ac055863b04e2010438a849100e502ae18d882d08120f3405586a882bb15bc17e82f30d461a9403986db079a20b206cc04504460bf41d986f50dbe1bdc17982110636136c30f801f0a2623f43dc856f00e616dc24886350546198a045c2d3011625ec5a5408d8116))) (q (ReplayFast.packedGroup 6 0x10741e8852f10ce0c8c20a8481014a12dc060839f13d5126624f805488af20ec318846d0c9e20ea072c45701c9095613c877483831124354869703820954534448b87a610a423b83f4887b0e5c16d83c30bfd10de210849b022d10be342886a87830f04617426584ca0d2a0bcc68502f1103e245866288172774422403f885600fa1fdc62b152d0eb622a89c4855f0a44157439980620e721bac47912390c2e23c83688567138c4d9429b8d661f2213dc49b07310606134826b03220aca0aac7c308a6205a09fc16b05ed04a652f84c90251042626e856f09f1040e04d844081a31d94447876e818f0d643df408b843616343e3407180d2224a01fc03f073901a6034876505221d8c3bd814900e21dbc66e813f0ee901a603487630ef6077c038876f0ece022c19580c701a204242e4877501fe14d40be830a81a301c43b780c70142022c068832b00d21d8c3bd81df055201c43b787270ece04243ba810300fa03fa084cb6916f61604479864d08ea181c43184f6818f022c03487630ef6077c15480710ede1c9c3b387410eee04bc436818105b22dec5b480ff0442031c3b881030b861dd42c08b45081605a434b40c78532031c0aa805481171da403487630ef6077c038876f01161dd408487e90e8104263b182a90e4e1d9c3bb812f021209ec02a89c50baa0b642308475052f0a8c3d0427b85860a5c5518c28821304bc3b482a90eee1c9c3b3861f064e0b64169822104222dec5b480c700aa0e443b6810d02122ddc3b840c78f5216140ab408b80d21d8c3bd81df055209ec3a0812f0116031a13dc0690ec61dec0ef858100e21dbc050826102c624a2063c777025e263407f886d11a20a6414b805480d309ec15482cd00e21dbc655806910da031a034c27b059a32ac038876f018e1c9c3b3877b053a0a6c1548219053209ec1668cab025e30a4116806911190bc622a88ce818f1d040508c7880e30dd40638771111e1d040388bf2818f031c0ef82f0818f1dec1ba862116f611bc3b389770d3a1c541fe83d900d601542398cdb10fa23cc07f86070eea0eb41958325018d062632b818886eb1d943bd82910d5a1d8a19ec35d0ba508762a6800480e308143b7806b055201c43b88423187e24fa038c2050ede0aa43938767067a0f1c31083fd085e04dc233832b05b227a416986a3097207bc1968b8d06da01c436e86970ee60e441828253043908160508204867b10b43b4833d078e0bfc1ef84730ef50cf63f4877485e31d8c356877a85070a0c1fd42a9859a1fd404e8205912e1dd4130816318a22d143bd40cb8b82178c06541e3867a01520c4c8bd05e1032e26b8c03022d01560f1877d00aa1f2c06582050ebd015642483750ebe01544238189092224bc15487b286eb06241ba8899103d0fc6049812f131d081602a8a57108d06260f1877d107a06241028739109105e621381790d3506260f1883d0312207c44780cb0ebd06260f1877d04ea0fc43af8055108e06241f8875f00aa211c424857310b6121c3d943f183c6032a1bac8490d5a20643d94189843e15dc0b588fd0bb215dc0b58c7515920f74288871d031105762b9847302b90d8e17d8a39081d0abe34282af0289031e2e889c30392031c593403f80b200fa1adc4f909ee05a4348428982ee14fa0f3c1570c56198414484371221004e0e386410a460a340f38013124d01f6111807c869f0f4467342a982fa248a01ac88f0069087631c870a83b3076c4d541b7869e018a0b0c057069d041e342816081b30a041ae40018e0e2a7428882530306059c1e4894f06ea28a4000858906b61c3a02ac0d902620364424810703c61df409787cb107a047c02a845506c604b60b585811265015606c8849020e078c3be812f0f961a1441e8279023e048409681b7103e1c143f8802907621f2c08f836300aa28620dbc0d91092041c0f1877d025e1f2c342883d023e1f7c39f84731992021c21e410787e21f2c083877d048e1b041cb81b707ed041e10e881f0d7e09e43f880291092036408f810707e21f2c34283b1025a04841b1805503b103a604a8c4280ab1f2c342811f0fbe1cfc106820f00aa16c436a82a902220bbc3d982b7072e18c41e184d3095a10d43ea865101d211d40dd81c115110fc609780d88763106c15584d705f6301a10ec849111e11cc1d8888f0f961a14083884901b2047c664843c820f036422a812f020e207c10e83b183c61df40148849144e09e406c873f0ba204840968cc9013607641f086050c1a0ec419081ed0ae90ec601480bf041e1e1a10ec21d020e207c42480d9025e1f2c34287f10afe15944c9421d820e207c42480d9025e1f2c342835d043a1fc41de8cc910561084140421d841a078c3be8279005207660f18a4f0ef9041e44584eb0b1605f428583f104c10216042839681b30364083884903b2081624887ca83b3078c3be82790eed042e0858498820f078c3be884901b211b45ef866d16d22dec3298371040a087410781d91512041c07b420581b221240f1877d08da193c3048a4b103e194c5ef837116f61f7c5b486930dea1594102883d04f21cfc2e886c50fe20ec429a830d0046058c28646c584f2263c4b2809502c9170e054831f812a02f2102c84903c61ce43be40d983c61df4102896b0f961a1406c81110f6503660f1877d1092081406c86310b86) (q (ReplayFast.packedGroup 6 0x159402681ad081e0efc0d4883b0b2e110c1548641933a1fba31ec5570bbe0e1c2b2845506d2110c22384770c7a1f2450284a5024e18fe3cd86310ca118f632986b28c7328143e442bd82e60a5413742bb857a0aec0314627930a11f2302c53b077a1a1445545e98a62015425184bd023a266a0f1c49f0a9a078c1b445e3893e01522eac75704ee1f0a006c5d5001a08ec2e0c565035108ee62e87c8801b178c2ea85c104760d141cb82dd0786091c389800d04c10d1612383448bcb1a1415c82ef04a21304207849c8bc705c42e045d592be17062e085d50b9500c6342814b072e0f0c08b8443006211f22eac14b0b9e10a40188cf1067900c6214814b00620e5a2e7c3870b2617162e2847c8b9707942e3c56508aa194c3e445c58fd20d7a2e0c5c10b0f161c3fa45c188aa1d743fa82af119e1d122dec397056a0b6c1e184ad0bf9166e15c84a48b1b0ef429783508b0f09e42bac069085d154e502855192e220a22a6c38106f60da2255c2b909450de617f816b129d045608d8114869f0d3c2558866808f160c235804705fa0de209ac61d16a6307409a8a248a7f14bc666452d8f8615cc5a189288a471f0c17f850288270f4420d8499082510962128328827305ac13c861d004615dc143821f18ea0914498851102720ebc58586f9154a029c34b45078a5e199a103c3bd07860ee4192806314c6081c5c744ed86360cda275c477117d138e09384a289c32d440d544ab823612aa1ebc02915822502146c61b07ae0a32246c4ed091a01542938499064909f618d8c4704f908de11b8a08899708f433e44c3884e130c2fd84cb0bfd13762d084e1077d132e2a083be895f195425744ab8caa12aa256c6550b9d129e32a84ac80ab19d402a44a58cf20152251c67700a9127633d8054892b128c02a44938d060152246c5c700a90af615e805485770aec02a42c7858e0152164c2c900a9114e2528054887b129c02a44338b96015215cc2b900a9103e2e28054881316f402a43bf8b8201521d2c67300a90e263408054870318fc02a437b8c7a01521bbc64100a906de0a181b685ab2a3c16a427d8c4e09f20e3c61d10e5039e37580e682b718340ad419b8336071a1b8c62307490d8e313833481971794065434384e62ac216fc2df08790d0634286708057088401543078c4210ca165c61f0a290b0e3138b26857f0bcc43142a9885a0c1a13fc62304fd038615c80e08493091c1a0422d885a2322111c42d077d07de294887a831b14c40c641e98492154200cc1e50031079e275840e83cb09d415441ad88a6004a035c06b002506ae00987bc8353115432941a58f7e1cb43e1816f866a1eda07ac4290995035e1b687b880b7127402a40338c6e187456482a50cc1009606f80f4802b09a41a1826a8027016c012801500aa00cc0d280d70586077c00940d782de035a0d2c0330ede09d406b802504362bb4472416f8f4a26c440e4033859a00cc06b84d5009900ce00a805502de076c1248ab700661d420b7c02501ae06b43a882770eee2072019c0150066015206bc0d7004a005402a87d10e62013433f8067103a05bc03e859a82df161c01240d7804a005402a804d0cfe20742c387a50c62019c3e887310c9a15a42bc8b690fe608ac672866e80b70094274848d00b61f940b7801500aa009406b81ab00ce06a43b781e500b625345748101045200a453c81a5152207dc40541e58ea21fa401241ab9386125419241a987ee009202dc02509d20b3413a876f009a14b402d82ca82df1f9401281a90ede14b40d58067074e28ec111816f0cb20d8c34c41ab804a06a43b784e9002a242402a41a9804a13a40d48529147a106420041a995ce019a06bc025002a0154166863d0c7e0134580866b01ae13543a785290b2205fc28388d702c60dec2fc820d03521dbc13a819e81af005402a8641009a19fc033866b004a207431483810ede1fa42494025804a205c06b85e90edd035e06b8024806709dc01940d781ae09dc2a940d7802a01540198552804b035c0128751103a1ad442d8cb681af06ac3b78817002a0154026867f103a11b406b88cf0f49035e00a80550c8211b409b82750fa20b0443482990b2a035c024c0f716d22e8460880488357154c012c81d102e0094033870d03ca019c00a80550356295c3b741ab83be25d40d58cc683cb0054093c2c300a900960268277002a01543bb867e802b009440e88c3103a079413b862b0fa21cc400a876f0812193432783770ed60096166881d0caa013434485d10d1600940934015859a207432a804d0d1218ac29b81730c9a159400a41e58fd201da0e3c163033a218209cc36d06e213f2093c7a5053e18dc483864f08aa071c05c812701da047c1694127838e0b3402686550d1217443d2829f0fa21cc416984090272049c1168c26838f0b3402687a50c6e193c32a86890ba20a7c30e87d1057e13bc0f3402580ce013433f8055103a18ac64881df00ce013433f8055004a197c03b402580ce04bc40e827703be013433f80550fa21cc443682d9038e1f9401280930712191c40b81e90edd071e033881d009a19fc02a83bd09ba205c15f827703be01543e88731025e07a443682d90ede0a64106853b04de05b40e385f91772079226ec0670a6a0c442c7449f8cfe01521bac4ff084e0c3429a890b06d2321c30c83748937) (ReplayFast.packedGroup 6 0x11dc58481a7041a10bc09482df05dd003e3ae85870d0a00241de8039084e003a01cc00d06521a143bd816b0056207423c84771612109c1de84db0012225410685fb0252102408b84a7056e0bba015c3d913aa0ef400684db08aa00ac01c85a107520c6404289130a76179c3bd816b112a086c2f287c8810b10b4210814480731154004802b001a1a8c24f83bd09b61f7439e85d10bea17ec29d820d0ef605ac4d383dd033e160c0c181850f821a546608715013616dc3ae83a9085a0c6444a402b87b20ef400684ef001211540d687c90d0a09243bd816b09de0f640d687c90fba1cf44d3856f0b061a8c01585fb041a0d740cf817f0306033c08887c10eba040c3d8402b841612b2006c4ef0fba1cf40048455001a207401583bf035a1f24342821d0fde0ef429788b3049217fc414877b041a05ac4b8809301361d740d3802108d100ae006881d09de1f7439e800908aa00ac0d687c90d0a141c3f781d105fe0f7c1f283c9079606d41ed402b801a20743ee873d0012115424f8507043a1fba007c0d90bf5003623c8477161216ec004800d0f92003c3bd85310ac5003e004847908ee2c242dd800d0f921a1428387ef02d6003c10685fb073e0f0c263802b171e05fc1b2875d072e174a015c7ef06320c943fd83d111721d72007c16b0fde067c0bf8b6f0eba2e3c1e78324801b00343bd816b04360b6408f812f0eba069c21480a100420352006c47908ee0b14584400988aa17442b28387001a03e401c82370e7a1f742058b090b2e20ec00487c900561dec0078555025e0b1447e82d305b205a415082a30442075422480f701f6022434b400f801e08dc2b2800d01f200e42cb85d1081620ec00487c9035a00ac3bd853b084e0ef4021835105f6256c0c6402b82d6086c47e82d90266048c54f819f0a22202a004c009001f0e1c01c8237161215642ad85d1081620ec2cb80f9001a159422a81d1032e003c3f787c9005605fc1628b4b010900ae3f785450e7a06a426d88fd09ee05a417e808509b600ac369882d0586197416841a98a622e1a0cbc565001a00e42e88237081620ec2cb80f90c3a1dec0b589a70a222944303800f0f92086c54f896b0582067c552880a831b010c24b818d028500e607c856508aa11dc03580390d0a18e201cc237032e03e423b806b08861f240d4814b007108de07c856508aa28120d4c0f90aca1154502847701f201ac00787c8832f11dc07c856508aa065c0d4800f088906a6502881c832f11dc02680f90aca11542228197140a1d720cbc3bd01f200342b28455013628140d48605032e17f411c8a5f086e15420cbca050ef61cf41de832b0a5e14d441d855311fa10dc0b3811f01860f840cb8aa882b3223c00940f98352090416b83cd02b208f42ad8565046e0af42e080f8857b01b41de849f0bfa08342ac852102fe08f400685c1197e20ea11bc06d0aca11541de849f057a08dc24a85e282b30f3411e82d700da159422a852f0a76056415ec6530ef5056632980f88023004438f406d82b201b416b42418886111c2f1415982b20e1c42e83870a9a06a41b484430bc507463f7883b13e220720acc49f001a0e1c2b2847702b217043f78b090b2e20ec2ad855702d6027c4148621134e123402a817f0902068c52884fd065e26da0acc477070e07442b2845502b2194c41d4159870e0a542ab855b0a8a127c2b285d10b821fbc3bd85e9064e136c0f6882916960b0c47e815903f216dc651871683db1264079409f89320152036c447088606a42f140098012027c036858b0d0a0e1c0d481ed001e338c24e41ed83521a141c38455077a002429a804d0bfa08e452f847d088610dc154849d075a05163ae8b7f1051027e34283bd0352027c29a85fd05b610ba04fc00900db0e1c04f81e0801306a4004806d084e0ef434285fd06ba0a041948c3480db109c1de86850bde051408b82ef023a179423b806d07a2129a0a2c37508ee06a43028009070e13040a6814503a308f41b441458aca0e5c3428145093a01a40ab80f8810b2c6c414406d801e109c5cb400f801e01b423b85ce80db003c03685750b2600242b284550ba2021420580f9934e20ea036c593070e091c313836706be0af429b806c801f159422a8a0508aa0024342800f009a11dc0f683870aca174439e87dd081620ec3f78b090ef6165c26d88fd0a8a05a415787b109ee0bf406f816308aa09841a28093053203e40e881ba83db15942e88085081620ec4d38596810b1594502400f8012003400780850c46159422a8a050eba1fbc513809b12e20f84306877b00520f5c57e80bf0f0e07b45274085848e05cc5be82b0801f00242b28455140a190441d4009870e002442e800f0a520e1c14a81e0801f1a1400481a9070e003c2fe8241010a027e1af847c810b06a4342800f0bfa09041c3858b02fa2f34228400f8d0a17c426483c319a100262e285590ab6186c58d83ed07d60f9c1308009001e163404f83251142243c0c885ef0bda297c0428250835310042e381a90b820a6a2efc5650ca511162aa888f0c7106a60d4820b8416330a0d4c5df0aae0e1c0d4829506d2111422384ad19e5177e2f085e48b8f155c2e2c387177d10062ab83870bbe10045df804c88030f641c385c5035306a40f0c149085d06a631e81a9014222940f082608353171c200863d0bbe)))) (q (q (ReplayFast.packedGroup 6 0x11e45df837b02ba1f1c204825f00f209842f1823f094632ac05881dd097a1304007415d8026285c2b98ad70c7d033600987b50e5a06ac122849f0f8e148c066847312e202640ae40cd8f6e10b43df892d127e0b240664245835611cc00987b50e5a096c14287bf12e202644f482ff025a1edc0ae842d0f8e0ef412a8191099a09140a142858932108c268808111c1096e0d5847300261ed439685250f7e25c404c89e905f60bfc09687b7085a05743e38009077a064433e840f077e0ca4620419180ba064212ac42d0d3509260e2884481cf188447e851101cd091602d8241881e132c33e81f314c508fe1bb84e284630e24297853f06fe065a0ebc2b913ca297a0c8c495055102ce059841282830dec5218974827f124c0c840eb8b4212aa04ec2bb094901ae02d859a80630edc1b7806a802720ec09f8757013a004c3e1825f029200c441c8291125e1eaa018c0130f8604fc3ab80eb02961a1411881d702820e5c15b82db078608fc018800e847f10a465a400f801e135a075c0130f8608c407582310532075c315813f0eae2924327882308aa11cc20f88168463075c09f875700261f0c1188ba90ba508c609f875700261f0c460835c83af04fc3ab81d700261f0c1c486b908ae1eaa0ebc1d700261f0c460833c83af004c15c87c2838f0e2424e8495067905561bb84a4827f004c3e18155027e1a1441c81d7102e11cc04d81c70af6052435687ab055a3324411839b11ba047c52f80a5017a2fe412a41d780261f0c0aa813f09262d7c3428149139a055a0e3c0130f86055409f8a05092506461df85fd06fe0f0c0cb4155827e004c3e1889305221eac31881490fae1cdc0aa819104f22714324885b08aa11d423088170aca15c44e681c70fd600a40eb817f04160ec441180e902ca00cc01186a9054e0b3a105c11f05ba269406041c7877a109c38284cd05ca12042fd85a116a506460aa813f11261dd400987c305221eac0a487d7138a11844978157107215943ea824713561b0c3f5819105320b740e383968323004c3e18775048e25d41778251029a07ac4638051014a208c064831b0f46061c598865d037d055609f80130f86224c14887ab0c62052415c826903221dd40c58a5f0236091c0aa419180261f0c15c826b027e224c14887ab0c62052405c81950322082c24c8495016d082e00987c3057209a42a7849c8323004c3e182b904d2064452f811b041612741df81548417004c3e1849506ba05564e6864c827f004c3e18893052226c43d540eb855a1eaa00ac2b9002901ae17582ed0462297a009c0eb00d6004c41d84730c960b34035838d197201ac009883b08e60b340aa838d01d61f5c10d8275024e08e449f80a510462af432782d90c5e18b409b812308de072a035cb5100d61d5c09780eb12d61dd2035c13f00d603ac0508b510eea086c1308c4d12e610a209fcb5103c9005e0508261002e03d2035c455107601ac4e2813e80d701ac11f413f907603ac3eb873700fa082c23c854d08ee0da4075813f107229c42048055094612f414c85fb041a0b4211fc20b08ee11e41b4883b08aa03ac16687570baa04bc11f854d0c9e251c318883914e21eac20484e2847f0eb441d420b84162d443ba4239824e09aa105c5bf01d507f6163826883ab167413441bd858e0602075c0eb018a06f2075c1bd01d6121c3d540eb83aa1d5c41d80eb104618c441d8803037a106c1e88b4915e103ae41d8631100604bc3ba81e5037a1f5c39b8621185221bc2b5864f041a0854113829f053a20e4538845508ea118422486a90c9a15242a585c30aca1a5c12980a30c260a141e280eb067e263c3f541d5837a0746050804a837b20ec0de87ab0c6221f400941bd859a02341c641b582961a1408b415f979e057a0d4c1bd030a0a942d9820f03f906860988888832f0aec2a68128831b2d4435940af815e1a5c18d81830566068a0a3c535061a163a023c3a1008d051624a86e8827f00241b0413589321292099c51f013e0c92065c02904f22862032c03d0ef60e740a382b9024a211410f806501721f74134893f04d605fc41480a50fd220ec0b580cb0aee06841ee8a5109fa0914306836d074e101401684830b310496125838905dd03ee050803f11e21fbc4148489007a1dec30e86370fba1cf452482a7024a04d41ee80fa82530efc1c484a2823b052453f825a82370ae424982ee81b300f406c877a81f71fa441d40d98fd2334c41d40cb8c3a188415c893f105101de05083f100ed022620e885f047e0d3a01cc1ad01121dec06c80cb0071036604481ad01b21d740f2886c81b31dec3ae80d9185103de26d83291129036614f87b10436121a069c30309fa13ec2a485888197028412f88f11052294c2df8c7a81132d440d6406b930a079201cc06b085202844c282610ef607940b18a7f04360b6408f89548063052c3ac400f8012045c2fd8443094e0e92006c6850ef605ac006814b001e0ef4216822d022e00c408e811b019e174c069817f041a00840d0403188860d7425385e4801f003421784ef08aa1fbc007842908462074414802b85fe27a2007c14b0d0a0024678835d067a00c416f8a030a82146c49680ca801b1d742c3800d005600e440e83d108f211dc0078b090ac2157a006c75d0b0e00343bd816b0d0a13bc00487ef0a8204fc014881d08f2) (q (ReplayFast.packedGroup 6 0x46239801080f7003c2498013010203343ae814b05720bbc03d8845001a033a03dc4930572052c17785d106aa09a449f826b03fe20a40528063010601ec06c8117090203c206cc429085a207406c87ee81e303540508abd103903360408013019a1ce43a040cd801e124c0a580cd057201a417640cf867a071c24a85eb09a503360408739002502d651f80ce81630a441bb828a8103003c249807582920052007c0b500ea02c400981ab001e223c3ae858109e501e62398cda801f01d40d5888f001e004c03c80b10eba0204030826f0166027c5da8b910d55020605880750356020400940798356223c066849f00c2257c03c40cd8356223c4af875d0e4a0d6431080cd00c2076c137816d06c61aac64a853b077a2fac2fe85a105c10336310888f0ae6216c3a28377024e08fc25285a109020b844d28abc80eb003c00980750f92160427984e0816b2d4400740b3859202d2058c95f001d01d63e4800f16a201d204fc18b03f901d6007801304de01d43e3849f013e1edc1de81d9192a08dc24a82c904d6043c269409f972206aa03ac013002e06aa015c95f0e8d004604d80b2801f01c4007802b0162004413a88870eb9004601580b10eba003c008849f12ad0046009802b01621d74007801114ae211408a8829013e102426e80750fdd027e058800f00561d7452b809f108902c60078011005609d400980b1019a127c3ad812f12d61cec3ed82d9042a089c07880f7890e1eba066c0130e72003c008802b04ea02c406680f70226187c1df809f813e03e2089c00f002200ac13a80130162033409780f705b2089c10a802d05a60a645b48ba101f216841df84db003e322428a86a9033203f207cc02b0022128c24e854d092a077423c838f0486053a07bc12f00261f6c39d84870f5e221410a822701e318c401682d30c9a0a742b68b690d51033600987490e4a121c0168745058233945588b6904e102c6009827507b2295c05881c5090d02c6322874480eb109c1de8075176e2efc266409f858e0b2403183c304b6016c11e407580b60c2c03a40558b4208fa015c011001e004c02a81e5013e02842458845093e00aa04fc5d101420f64130824902ed0156008800f002607940508055093e027c130873915c5027e05083d904c207140bb404b8f3a1cac354402d88ea28aa015c0a10096028408c825f1956038c0154011801e004c0d5888f00221d74040875b093e0794016800f0356223c008801301021d6c3ae847317961aac1de849f0932108408b811f10ca0a64252862910f900b62398bcb111e1c943a4835912e227a4327865301320c0427a862f0c6218b412c87c10e8a1a94160802d034608fc0c183be8103223c03cc0170eb9004600782750356003c008849f002601e4058806680f3019c00b873d105215ac11580f10fde08a416882990c42223c03c826903d605fc37886a509bd01e608c81b6802306ac00780110102019c03c84990846033404f861713cd03362118499081e0efc20b82a9064d021e24c808680f3004c41480cd0fde10b41de8191022603e40b5821b033e069c0bf802101ee01e207cc0f90cf9044e310840f036d03e607c859700b61332066c3c719161cf417f894b0a7a024c04c895d0961020604080b199de2baa043c12702a902060408229105218841688299023209ac13481b7014a082455e84810939020600987ef0ad603c44144011802606ac239801700ce020421683bd0322021c30f84db0ca615942c082330cfa168420781430a262664031831900220d22043c3bf0bbe141a040c47317961ce432786290c621e7c0ef8127047e23fc1df4079877e14bc2c68b870a0e0e0c14a400f8026003c24f87c90f8e005c29681aa802f11cc553400f802e1fd400780558852028445284eb04c201e405880e302ee32ac015c377047e049c0ea828e801f005c3fa85250f9206ac2398013025a004c00b81ab08e61efc55383c70fea003c015842d10a61eda015c7c70f7e1884009802b099a134404083bd028606940de402b892a016c01587b7077a09541208142805700ac3df400f835611cc3df8aa70f8e18843fa872d0b96003c21684bb0f6e0cd402a400f835611cc3df8aa70f8e1884396800f00aa05bc1de81910552103c33e4055877e015424e83810592081c33e400f892a12f426082330cfa003c20783bf147e09a200bc7c90026005c043849f0199021e00980170e8e021c0d5872d02ba04543df828508aa11d42308245077a1c1408f85c30e0229f403a8427099901d638283bd0226053c02d807504b610241b4830f03e60e2a122c013002e1d1c04381ab02ba04543df828508c21cb43db8245005205ac2c083dd01d213f428886ec822b126420983d108362edc1508369070211dc08a84d10102053a150c37b0812027a142c013025a091212dc4cb04860da2122c013002e1d1c04383ab035508f62f1849d07020dec164824483bb125402d8233098608f40ee42458cfa07760f9836882bb004c00b80cd8f8e15cc3a380870356071442d84870f35021e239809b01661f1c24f89710f7e12643da872d010e1edc21080b30f8e25c43df87b50e5a021c3db83bd022e047c05e83e1014a23b2059c5731749005e00980cd0142005c24f87c70166115407a82fb0a0502ce009895d142d005e0668017019a02cc050842908aa) (ReplayFast.packedGroup 6 0x124054881d014203ec12f82910f6102a600c80a9114a2072054c01302d60064007861d05221cf43ee881d0f62028431b88f1105212241998b5311fa1fbc2d785830856057c22a8282809301243b74099801e00e43e44083810600f43ae4083801e006440e89850aa900660418cd70026020c04d895101321f743f780a90ef609e400c40a988ce026c4b888290a76027e028817117fd020e0418a55001d020e3ae809908ce003c30e8013007a1cf43ee877b01061fbc00883dd031220a42448b2302be12cc31a87f68133003c1ec81ad002623443e4408388ce0872008c4630b060332007c011001e1242032c38108a61292031c6310e89010e0a486330ef500ae21e80e2801f003c00980430106003c0318043043e004c0b5802b00220ae4134806502fe1d7413c819e80c7004c021800f00c6020e2c0846d168e29f2031c8450026010c0b5802b0022020c3ae80990aca018c04f4099808600ac00880830eba004c0b58099013f1fbc15c826902fe0d9204cc279077e14bc118820d14d9020e015801100ca003a031c3bf071214bc1e085f5076a065a021c071002200ac15c89748057004400780130056018c56f808307121cf43ae87dd008604443d8404384f204c44d3856f0b0605ac466844d00860ae41358081014a0c7c348408398fa2112031c01300560044007806301fe0234017c5770e7a1d743ee8131005e23f41d3816302d2011c4918b41087214742eb85dd03e21ec42d181cf01be1aa408681ba80c7020c046877b048e02341c482b904d6027c177810f00c602a40f48565013102a63f78bf716a2013204ccc9502c623f2041c08d0eb901165a8881c8087119c04d86a30a1100ae0098011001e00ac0ca816b18fa27dc42283890572010c02284a3127e020a015c02b00e1020e24e805d070212a2022c40f00870ae46108125016a018a015c03d0023010c009802b0f6e033c00780110e8e2fdc270402b8086020c008800f0026011401585330ba2063c04f8171049d00ae19587b50e5a0654015802f8c3e136c2bb813111fa05a427b884f0a3a02641ad8303005e025436c80bb0d621aec05440998156292a046c5811699011600884e10022018402180cf0e8e003c233809b008a25c43df4045802202cc2da40258d2e02640124043810600440078043008a262c4af874b080e1d72022c043001e020c09b801100260184067808d008a14c41df80d30aca160c2c0856f0e7a1f7411d8973041a084411085f910d20e7c25b8439021a1aa2069c0d3169a08ea069c04501a502363f788030e95010e00780130106010c2bb898b019e2d343ae405580aa32aa021c00f0026020c0088043011a16040c640d38c8621a2046c4e107b2023414d40438026003c008808300c214ec09b8043130a06ac06c85830ade034c1ea40d98086018429d813708ce03641ea40d388ce136c30f801f0b4e12e40fa839f05f6034a06cc95305f612e41cf80d386a210941a540a982ea02a418e40cd8602254a041c0cd01060044137888f113a06aa066c0cd0eba033e4af8010819b00440078013019a031403081ab04de076c61b895f162a1d2a066c00f0022004c2b9826f113a023661181aa8107004400787c9090a26c43cd403599ae06aa00cc16b0136253c180846712ce04c457e8a7502120c22008c0710032003c00887c904e6106400880190f9209cc007813d0fba1cf405c829b0026020c63d856b05b20b4c53c8ab515620a6422485b109ca1b74388803502ce06745e48694806b09cc09e888f0069020e007801304e604f444787dd0e7a121c3d8886919ca15ac16c8a7915620a6422485b103361b743888035806a0204069846b18d90206014898906c900d65588ce509ca24c4307851109f200d434a401180320044401800e806b180c30680dd0385004600980190172003c3da846d0fea04b44d8879b0022121c0d5401188da04c425c8cd90136259c0088a4508ba2bf43fb4019803200d4024c2050e8100d601a801900921d7405081e504c2058c4bf821b02ed012601a800f002602043a4872503ca1ce402440818032004c39c81d0809311b409b886916d2336416c8b37182208543548105009100d600780130eca1f2423688930e72193c31886a0803302040f28071010206ac007801300320a6c4be87dd0e7a29fc23381370d4600d43d8886919ca2b0c14c82d9166e139449f82690d2a20a40bf81670a22094c6188c610a961dca01ac1df1641006623280190b4e020c39280348107006423285a7127a1ce4046872b006902060d580130eca1f243a384730d5a1e6c096808c803308a423289d90ae6291400c85a719b2307c22c84e70bb2096434e86a509be07e4354812b096a0434565407b8926166c0a2811a801f003c249807b0572075c08d82470dd2125424e81410b3501ee00784930026020c04080cd0572166c24e838106f62c2403d8845001a103c1dc82e680f7003c03d80830026020415c877b02d609e410f83ee819b01ec05c800f092a126415c88a88107003c2498083002b01a400a40838026020403d800f0106124c15c849d0b0209e40b58493134e10cc52f826910220bba041c0810026003c15c80830b02120424a8499019a0d744d3813f077e04a42978615064a12fc29340cd904e188453e860d15e9020e24984f10b420ae425186291241))) (q (q (ReplayFast.packedGroup 6 0x2e62748000816b0c8400040ab8a560002054c5290001029e16b80008143000c40340998562000204bc68f0001023e3128000811b1844000408995a20002042ca470001020e5c4800080d72774000405790ea0002028c9150001012e5e88000809311fc000404780061a7a022c58b0001010e29a8000807f0c44000403b80060c1201cc591000100de149800080670c5400040318a0a0002017c50b000100b62868000803f14dc000401d82e6000200cc30d0001005e29c800080273374000400f82fa0002003c493070201aa002c8030f8e200c098846d12c61eda001c4ef0003000c000800f175200e2001c01f0f9200045d4800e80030004001801d009a2074342881b001e18ac4908012800300740018001000e00142398032800b00740018001000a001e0f08066800b0014016875d0136007400b899f12e20f941f082fb078a00040a4800f002602144148c7100621054191811d0822001c262840c802f0064238845f001e0014195802d0eba026c009801704f22a3c57e8a61005d006622a800f005a1d7404d8013002e000c13c8a8f003a00040a48567006200dc00c808f05d20e6c5fe820d105205fc0cf84f511750066238845f013609e457e8a6114be05340f581810d5209fc00c4037855a0b8c0474005805a1d7404d8013002e09e45478afd14c21fbc17f8029145e25245cf89a306760cc40b380050796296a002c02d0eba026c009801704f22a3c530845f0fde28bc00281670d5d00ce00780130ae6281200bc033003a00040098017006d00ce019801c806f078407f40338002010a017c511003216942eb85d9075e085c2ae402d803a0004300401d800606ac00781ad0c921f2200cc09b0c3a048457780a70a2e1f02001c00f005e007400f81950076106c21485550fea0064007861d002629ac097886d14f22a7c0168ba116d22b6c15187330f5213942e1800304ae2a8200cc01d003e00bc007803b0852155430e8013032a1fd4213841b006e18ac00087b50e5a1efc3db802901d200fc00c86a1005a2e845b4869d12561b2c3e0816715221c1c019822f07fe20fa01fc0290026003c26d82c3169613b42d781830dda0bf4369848f105900ee01d800103a100ee007802f075a32c400e801f005e003c2aa8013032a1fd4000801903be2e840168b69007629e454f8a6b10da0a8c025403b801e00bc009861d003a065400f87f500322da40168ba1000215540ef862b0f6e1e6c05187b500521cb428083f50f7e0f1407487070f8100de009802f194a003a017c099003f0004248401d96a201a400cc0010b5500463df8c2b0f4d002e3e287448003011c0008013001600440b5835718fa0a1c04c89c90eba052c40e8429073100460058001002615dc39e87dd0ef60014022400b8002003c0098577001600440b5821f00321d7413c81c5033e327400e8138803302640098001001e004463e800b0c3a1fbc0c4839d1052016402b81b7007e2072008c77b0132002c3f781b3008a004c26d800f000216a42bb88fd02d22ef427b85d90bae084c0c38301044a1bf2006c03b0699002e000800f002617440088c7d00161cf43ee87ef095e20a40068323009a1074440834f08960222008c00f0072000400987c90ef61fbc0d9803d005d002e0098001001e31f40b5861d0aee12244988b530b5a238c00584f8801b0004009800f0aee039400883dd167e14742d685a5145a20da005c51d0c1a100c19688d28003004c00f8845001e004c00c80390f921a1400580b9006e00343bd858702d6000440e804902f21fbc01481a302fe10bc10583b11141012600c800f00721f24000881d002600dc3bd816b0016003434284db00921fbc2a088fd119a032c2b282fb041a17dc15585a1058620a2024c019001e00e43e48001103a002c05c80370026003434284270e0a297c15a823515e100060098019006e1dec0b5800b0172161c3ee873d004600043f7802905fe0de44ac833b09f6025c2c18a5907650006000800b0026006401b877b001e05ac01c87c9001a1f7419583bd116614bc1a0882909020f1c55e80e7014a159421782df04d5000600c80370ef6004c005800f0c3a0f740b587dd0e7a00e43e4868509b623f42c181110f6218dc0008103159a1f0201bc045001e00e43e4824702f6006400780390f92091c005809b055e1ec43ee873d002600dc3f7804900a2252c414404980260bfc02c82510532004c26d84f7119a160c2b7816903a6037c0dd4037885e1a14123809b0a76038412882ef118e231408f80a5004202ea005c019001e00e43e480130eba052c024881d0852028406a8037001a002c07a4049801e006401c87c90d0a1d7435c87b10c6e052c30e8013007a00343bd810702d6020c1ce804900b2015c1e1824b07fa094426982990902129c1af85fb0b4219a2041c7ef05ee004a024c75d105229cc2118bac8033004c04688450032011e009801f91a2003a00cc019001e004c0248131010620743bd816b04f2007c39e87dd00460f745ce80a9008e1fba054c00f0262004c5ce873d04f20cac24d80ab1051007e13c801302d604c4007861d09b6007c5ce88cd05e602a2023c0cb008e02041078abb053228b433240ab8342170c23582bf096102a61ee89a7119a160c22782bf06ca250c0c18b6c8107006402240498032003c04180990eba) (ReplayFast.packedGroup 6 0xc401f804d08e6019c66d8490809300ac24c8135093a0dec10485cc807f03445a8802b002a001c19381ed00620ae41358491016e21dc1aa811a806300ac15c8269007628fc01882b9190a09aa018c01509260ae424c80b3093a0d742078250802b02ec0248051057209ac0528007007e1d743f7813100b200544c1803b00960e9c0184059805209e4060403f8092001c01f875d0fde0e9c02b877b00632d443d6803080af0dac24840518056012415c826902fe01441c489af0c5203ac02f40518056187c02482b904d205fc24882f901f6172407f4049817601445d48049108a016401380570eb90166003875d0fde0e9c5a887ad009901265d4804880af04143bd405197520124257404b8146019a024c75d004e041401d877a807f0e24422403d86da2dec5b48002807700741238b7d0131009e00387ee804b00ac01485a919120c6c5a7800d004e311c28c83a28043044c3a44009801216e200bc03300590036015882d0c1a0b0a005c093105d0026567850e800f00ac005804b0c3e001c216814b002e124c0748601103a016c0048829001a058415d82ef049a080424e848110422af200bc02b0016001c0a5842d00961f7439e80e90c02224c40e80090522019c3d885a90c6e00343bd821f045a20a451b8b53054a1204247844d068e17642ed857d073e18ec22784cf00de1154012400d807a001a004c02b000e012c005805900120ca2003c02b00961f7439e800b06561d7400b84930026207404d8007001a1dec15c807501de09a43d8817f088211341a38aa907c61a341dd803a801b005c00581d700f6185406640078056012c009800b002e124c033800d065200fc15c800704d201ac02840178056012c3ae87dd0e7a002c1958013103a026c00b877b04f2124457e802100ce16a410f827f0bb2196c2be86f902b61b7401d83e2804300ac04d800b077a1a14021842f00120ca441488bb05f6032c1a585bd004202fc06180a5023e099c46d82ee8013010c34283bd08420a041ae85ff001209ec03540178056012c3ae8013103a026c0058017003a012403085a900ae0b2c0bf80f880b7002c249814b085a1264268837d00b611f202cc00b085a041c1de804313c206d4221847c8097004c025800b0926013402c84730016124c66d807480b300ac005849300ce0034194803f0572001c13480a700a300ac1c280e68097004c025805100cd013e01584730c5628dc53d8a05021a15a42bc804e80a32f5c248404f8136332416a404b80161a14324804c809300ac06980830c0a0824256403f80160ef4028400d8016124c2108499009e0aec032813506f60da40248066801702ec01580730652002c39e87dd0eba20a4098800d0ef609e4248803f057209a4135817f0406016405280b1108a1ec410f80bd012a0d1c0cf884d109e059201fc02b04f22f9c40e801902621f7439e84890342115425b809d073e0dc401088450186010c0428093019e0fe2006c02b00e60ca400b8b51086200fc006400b80e6002c02587510ea62eac3568093012d012e2368ba90922336c033838919ae0132005c02b009601cc412800a80b300ac1c48a3f00b201740ff815105dd002e2368071119e002a038c02b00e22ea415c8269010205fc17c404b96a20074236837319b6019c123804a813b00ac00c87dd0e7a122425b839f06e20994021884481231594016407380560cac1fe80910fba1d7430f813100e61dec13c83f3103a119c04d801b817a1a8c00d409187e601cc048875100a626bc0498631012f097c1488744812300ac5d482b904d2080c0588cd70ddd01ce00b809e80931854024403787f218641e980e501ea00dc1b44031903a1f945f18750805702ec00980df012200ac40e829b0eba1dec15c809b04d6029403989370fdd00ae0488013015606ac239802b012e019c3568cdb01aa2162015c01301be02ac04e8091017211ec0a980ed024e0ddc01880b503be165426a828d015a00ac0aa40318156004c01881aa8157024400984910156025c249806700f20132055c0df057201c4009846d0156335c3a480fb025218a432740ab85721f44026838901f5024600980910356192414d409181be004c24880d1103a1cf43ee875d0ef6026c13c80ab00e61fbc0148a4f15fa083c10f83d7017e019c22480a5055e09ac3d8829901b606fc0488696815709e4009881d0136119c098835312e212e43f78829073e02ac19181b081a312440098ba90c9201343428bd700cd0276068874080b7124c1c0805b0446027206ac093013602a61448744812f0efc054849f01ba0ef404b80d503c5037608b80b9077e127c06e854c822f02e41df849f026500c623380130172308c4e985650af60bec03380a90061044e17982f50f9a04460148336803f007c030410f80660da401b802e821301a44414105805209e409880c112860294049826d062e098207dc49108da020466d875a810311b413580a5092209e409880bd0c9e024c317862d04c2194c25c8163027602042e485850fed00060a3800081f322b400040f583ce0002078c375000103a644c800081cf15fc00040e58cc60002071c3130001038621f800081bf0fdc00040738a8e0002001c00300e50376250800081b313fc00040d583ee0002069cb1d0001033e1f48000819b0e5400040cb9216000205dc7e90001)) (q (ReplayFast.packedGroup 6 0x97413b8cab08e60ddc11c812719b61d6c24f80d3026a01fa006c007001206ac00087f51306024c029823a8017001c00087f5003a0974001823b04ee31dc00486ad035500260038ccb0003001c000829b000e00ac001800102b21c940d5861f000a002c006874112d62884080887d05820022006c007001600040d5801d08e6336c4e98653003e0bec048400b8002001c0018159035621643568093015100060158003001600043ae87250e92187c002800f00fa2dec3ad80f1064e1d2c0f6875316d22d443a0896b14420b0409180090c9e11d43b581cb03f60032007c02b0006187c000800b0eba1c943a4800500220c9c3a58b6903da1d4c18d80c50e820b0400781230026146410c401380560c6c30f80a10c0e18b416181c9030a0102007c02b001600043ae80030c3e00443a580c50e82001419381ed0ea60c6c5b487490ad6028424380628017003c001800b025e2d4462a877a801f001c001800b025e25ac0008005128e0b6407f82110442127c4368adb16d2045414c8b5100d21d9c007876310b62ad435e400f832600aa005c02b0006000409780050022002c3f7873d064e07b441480c50ef6121c3d8802b0ad600a418d82d90686089c55a84ed01ae0ce2005c02b000a0004008832703da000c097861f05b221b456d81ef018a121c009800f004200a4113800b131d003e0158b690ece1d8c3b88ce5119e216c10c8475001d004e0158003025e187c16c886d03de2da456d80050f9a1da43cf87e714ae089c67288cf0b8606bc22484750d2e0e4c629400f860e011a000c0010006003c09b896b08b5003e000875d136210ea000c003000210644018b510ef50006001880300021fbc062802b000604dc169897303de200c3ee873d0c3e1dec0148bb314f2002e07e80c1012a112435b80ae8003000c401813700022114001856b031a1dea004c02b0c0e18c42f983908007001c00480030fea2d440d5800b00f21f22005c007003a097435086ad0f91000e00387470016001c001800f00121d1c3da80050f9215ec32686530c1218b4317845508ea1a7437b80150656109c0098b550eca024c4218afd075d005601580070c3e1ed419387b703da09f43df4013884e0222001c0070f92001c3a38035000e00ac0bb800f0012174430f8747000a0f645a8876500220c9c3db854303da00a404780e30f7e13b45a78a6306360db421a8c47000500460bb801901b2109c07080a3158a043a007c009001e001c2e487c8801f001c3e489b10029002600380090fea1d1c5a8800b801606aa004c007001206ac3a3800b99ae1f22004c02b000e00243e38747000a002c07883270f6e07b43df831b16a21d9408882fb001e01b401c804506d20f4c48d400f8056001c07887b7000a0c9c0f687bf093e003c0158007000a00bc26c80a305860154131400b800e001400487c90e8e001c015800b0eca04c41ec87c70f6a11b44d78b6b0972194c31685650b0a19b434e80030e0600443db802909da042c06040118656010c00c87f7005a058c011400b800e1f2400f846d003a005c3294009800e1f1c3a387b5000a00243b2800b035600443e4849f19921ab406380870f350046015861f0021002e015800700121d943e38747000a002c3e4849f01e204543db87bf0636044417d80a3051200dc178879a8017001c00487c70f92001c3a381310eca26c40bb80010d42004a004c0070f8e1d1c04682fb001206ac04d83e508e61f22004c00700121f1a002c0070aaa002c002801b025e2634003827701fe022c16c401b800e001400587c717ae1f22002c007001600142aa815904ee04bc012817700360b641148108804b0b4c14f80f6800b001c00585550f6a1cb43e3801b0eca00140d5829b0056013c1b88bde800b00ac00387c70f9218ac0028a7b0902009400c80d9084e03840e68cb0804b00ac003872d0c460c9c3db80f3004a1efa00dc0070aaa2d440d58cd70535001601580070f8e16a41fd800507e61efa00ac60b0f35004609883530136119c5f3801a8017001c005829b000e002c0d58cd70aa9002e0038555002a03c40058b5100221fbc3bd807719d6001c2aa82770d0e29ac63d4011800e002c2aa827716a200440ab8585025e25ac4368b6905b22b6c3b382968023001c0058555002a03c45a880a3000e00ac13b89c508ea2da40ab812f15b621b453583ad0d0e0a24280806900221e7c3ce82c1060e1ea200bc565002d002e003802b0aaa0054078832707b21f243db8b510eca00a401389c508aa002c3df831b09da00f43fd40278056001c5a88765002a1f242aa80f10f6e1ed419385d101461a1c35089c502ae2da41788475008e002c18387be802b2ea400a8b51004e001c2aa827708321dea013c0070aaa2ea400a8b5104ee05dc00087ef0ef629ac03b8c7b04c500560038ae080271edc3538262801706e40058500801300cc0464007817600ac01f8015000e0ae4249803104d609a401380a502fe01240648828800f00fc3ae80130076002401f80070fde019c02b877a801300ac01f80150922001c3c9898300c21f743f7881d0f62024c2d48637146e2d4c1538789068e2ae40818008807700ac009803f002a1d7424882af0076207401387dd0e7a1ec43bd809b0b0e18dc014844d07ae02fc57e81030b3e1a340d481c0807f02ec00a80d10926) (ReplayFast.packedGroup 0 0x2ec003800d001206ac00580030002001411d87f5003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  intro h14 h30 h44 h52 h58 h60 h64 h66 h90 h91 h92 h122 h123 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4121,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1165 71),Z2188,(R u57 Z2919 57)⟩,⟨(R u71 Z369 71),(R (R Z1470 u30 30) u157 157),Z2382,Z3299⟩,⟨(R u7 Z713 7),Z1729,Z2573,Z3750⟩,⟨Z918,(R u101 Z1936 101),Z2771,Z4002⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,Z1196,Z2254,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u90 Z482 90),Z1562,Z2415,Z3351⟩,⟨(R u14 Z759 14),Z1791,(R Z2642 u123 123),Z3866⟩,⟨(R (R Z993 u52 52) u148 148),Z2022,Z2806,Z4054⟩⟩,⟨⟨⟨Z186,(R Z4160 u126 126),Z186,Z186⟩,Z1223,(R Z2299 u173 173),(R u121 Z3144 121)⟩,⟨(R (R Z571 u44 44) u140 140),(R u91 Z1591 91),Z2465,Z3505⟩,⟨Z790,Z1858,(R Z2697 u124 124),Z3940⟩,⟨Z1032,Z2056,Z2837,Z4072⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u14 Z2339 14),(R (R Z3233 u64 64) u191 191)⟩,⟨Z641,Z1641,(R u57 Z2499 57),Z3644⟩,⟨(R Z833 u145 145),(R u101 Z1892 101),(R u101 Z2740 101),Z3980⟩,⟨Z1120,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2889,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4125,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u71 Z1174 71),(R (R Z2195 u44 44) u171 171),(R u57 Z2924 57)⟩,⟨(R u1 Z392 1),(R Z1494 u89 89),Z2388,(R (R Z3312 u124 124) u126 126)⟩,⟨(R u7 Z722 7),Z1750,(R Z2591 u122 122),Z3757⟩,⟨(R Z943 u27 27),(R u101 Z1941 101),Z2777,Z4007⟩⟩,⟨⟨⟨Z161,(R Z4145 u126 126),Z161,Z161⟩,Z1200,Z2262,Z3105⟩,⟨Z497,(R Z1578 u27 27),Z2430,Z3382⟩,⟨Z765,(R (R Z1817 u67 67) u97 97),Z2674,Z3901⟩,⟨Z997,Z2029,Z2811,Z4058⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z4167 u126 126),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1227,(R u101 Z2313 101),Z3166⟩,⟨Z579,(R u91 Z1598 91),Z2476,Z3545⟩,⟨Z802,Z1866,(R u37 Z2706 37),Z3946⟩,⟨(R (R Z1072 u69 69) u81 81),(R u57 Z2070 57),Z2847,(R Z4077 u126 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2343,(R Z3237 u191 191)⟩,⟨(R u14 Z656 14),(R Z1653 u92 92),(R u121 Z2516 121),Z3661⟩,⟨Z871,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2755,Z3987⟩,⟨Z1128,Z2145,Z2894,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4131,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1184,(R Z2217 u123 123),(R u57 Z2928 57)⟩,⟨(R u1 Z401 1),(R u90 Z1527 90),Z2395,Z3317⟩,⟨(R u71 Z739 71),(R u66 Z1754 66),Z2606,Z3817⟩,⟨(R u91 Z961 91),(R u37 (R u7 Z1971 7) 37),Z2791,Z4011⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4149,(R u66 Z178 66),(R u66 Z178 66)⟩,Z1210,(R Z2272 u124 124),(R u57 Z3112 57)⟩,⟨(R u91 Z525 91),Z1582,Z2450,Z3388⟩,⟨(R u14 Z771 14),Z1825,Z2680,Z3921⟩,⟨Z1009,Z2034,Z2821,(R Z4063 u126 126)⟩⟩,⟨⟨(R u7 Z315 7),Z1233,(R u101 Z2322 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z596 u92 92),(R (R (R Z1628 u30 30) u64 64) u160 160),Z2484,Z3608⟩,⟨(R Z806 u78 78),Z1870,(R u37 Z2716 37),Z3951⟩,⟨Z1082,(R u121 Z2093 121),Z2859,Z4085⟩⟩,⟨⟨(R u7 Z344 7),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u14 Z2347 14),Z3253⟩,⟨(R u14 Z665 14),(R Z1658 u92 92),Z2547,Z3668⟩,⟨(R u90 (R u66 Z904 66) 90),(R u37 Z1908 37),Z2762,Z3991⟩,⟨(R u7 Z1139 7),Z2161,Z2901,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4135,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1191,(R Z2222 u123 123),(R u121 Z2942 121)⟩,⟨(R u14 Z447 14),Z1553,Z2408,Z3322⟩,⟨(R u71 Z748 71),Z1765,(R (R Z2619 u52 52) u179 179),Z3823⟩,⟨Z976,(R u101 (R u71 Z1997 71) 101),(R Z2801 u126 126),Z4016⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4154,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1217,(R u37 Z2281 37),(R u57 Z3123 57)⟩,⟨Z546,(R u91 Z1586 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3427⟩,⟨Z775,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2689,Z3929⟩,⟨(R Z1021 u92 92),Z2051,Z2832,Z4068⟩⟩,⟨⟨(R u71 Z321 71),(R u90 Z1331 90),Z2332,Z3226⟩,⟨(R u14 Z600 14),(R (R (R Z1632 u30 30) u64 64) u160 160),Z2488,Z3632⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),(R u101 Z2732 101),Z3955⟩,⟨Z1092,Z2117,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4093⟩⟩,⟨⟨(R u71 Z365 71),(R u60 Z1414 60),Z2366,(R Z3260 u123 123)⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3691⟩,⟨(R u90 Z908 90),(R Z1931 u166 166),Z2767,Z3995⟩,⟨(R u7 Z1148 7),(R Z2168 u122 122),Z2908,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4122,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1167 71),(R (R Z2191 u44 44) u171 171),(R u57 Z2920 57)⟩,⟨(R u71 Z370 71),(R (R Z1471 u30 30) u157 157),Z2383,Z3300⟩,⟨(R u7 Z714 7),(R Z1734 u2 2),Z2579,Z3752⟩,⟨Z921,(R u101 Z1937 101),Z2772,Z4003⟩⟩,⟨⟨⟨Z158,Z4141,Z158,Z158⟩,Z1197,Z2256,(R u57 Z3010 57)⟩,⟨(R u90 (R u66 Z486 66) 90),Z1563,Z2418,Z3352⟩,⟨(R u14 Z761 14),Z1799,(R Z2644 u123 123),Z3868⟩,⟨(R (R Z994 u52 52) u148 148),Z2023,Z2807,Z4055⟩⟩,⟨⟨⟨Z187,Z4161,Z187,Z187⟩,Z1224,(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨(R (R Z572 u44 44) u140 140),(R u91 Z1592 91),Z2466,Z3506⟩,⟨Z791,Z1862,(R Z2698 u124 124),Z3941⟩,⟨(R Z1046 u5 5),Z2057,Z2839,Z4073⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2340,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1642,(R u57 Z2503 57),Z3645⟩,⟨Z864,(R u101 Z1895 101),(R u101 Z2742 101),Z3983⟩,⟨Z1123,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2890,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z4128 u126 126),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u71 Z1175 71),Z2201,(R u57 Z2925 57)⟩,⟨(R u1 Z395 1),(R Z1495 u89 89),Z2389,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z723 7),(R u66 Z1751 66),(R Z2592 u122 122),Z3767⟩,⟨(R u91 Z948 91),Z1957,Z2780,Z4008⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4146,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1202,Z2264,(R u57 Z3106 57)⟩,⟨Z500,(R Z1579 u27 27),Z2432,Z3384⟩,⟨Z768,Z1818,Z2676,Z3907⟩,⟨Z999,Z2030,Z2813,Z4059⟩⟩,⟨⟨(R u66 Z285 66),Z1228,(R u101 Z2316 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z581,Z1603,Z2481,Z3546⟩,⟨Z803,Z1867,(R u37 Z2710 37),Z3948⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2074 57),Z2850,Z4078⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u14 Z2344 14),Z3239⟩,⟨(R u14 Z659 14),(R Z1654 u92 92),(R u121 Z2519 121),Z3663⟩,⟨Z877,Z1905,Z2757,Z3988⟩,⟨Z1129,Z2148,Z2895,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4132,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1186,(R Z2219 u123 123),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z440,(R u90 Z1531 90),Z2401,Z3318⟩,⟨(R u71 Z740 71),Z1755,(R (R Z2615 u52 52) u179 179),Z3818⟩,⟨(R (R Z966 u67 67) u81 81),(R u37 (R u7 Z1973 7) 37),Z2792,Z4012⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z4151 u126 126),(R u66 Z179 66),(R u66 Z179 66)⟩,Z1212,(R Z2273 u124 124),(R u57 Z3116 57)⟩,⟨(R u91 Z529 91),Z1583,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3390⟩,⟨(R u14 Z772 14),Z1831,Z2683,Z3923⟩,⟨(R Z1017 u92 92),Z2035,Z2824,Z4064⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1253 57),Z2325,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z597 u92 92),(R (R (R Z1629 u30 30) u64 64) u160 160),Z2485,Z3610⟩,⟨(R Z807 u78 78),(R u37 Z1873 37),(R u37 Z2719 37),Z3952⟩,⟨Z1083,(R u121 Z2096 121),Z2862,Z4087⟩⟩,⟨⟨(R Z360 u136 136),Z1411,(R u14 Z2348 14),Z3257⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R u37 (R u1 Z1666 1) 37),Z2551,Z3670⟩,⟨(R u90 Z905 90),(R u37 Z1910 37),Z2764,Z3992⟩,⟨(R u7 Z1143 7),(R Z2164 u122 122),Z2902,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4136,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1193,Z2250,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨(R u14 Z453 14),Z1555,Z2409,Z3324⟩,⟨(R u71 Z749 71),Z1773,Z2627,Z3824⟩,⟨Z981,(R u101 (R u71 Z1999 71) 101),(R Z2803 u126 126),Z4050⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z4156 u126 126),(R u66 Z183 66),(R u66 Z183 66)⟩,Z1219,(R u37 Z2284 37),(R u57 Z3124 57)⟩,⟨(R (R Z568 u44 44) u140 140),Z1588,Z2462,Z3498⟩,⟨Z776,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2692,Z3931⟩,⟨(R Z1022 u92 92),Z2053,Z2833,Z4069⟩⟩,⟨⟨(R u71 Z322 71),(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u14 Z2333 14),Z3227⟩,⟨(R u14 Z602 14),Z1634,(R u57 Z2490 57),Z3633⟩,⟨(R u1 Z821 1),(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101),Z3956⟩,⟨Z1095,Z2126,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4095⟩⟩,⟨⟨(R u71 Z366 71),Z1447,(R (R Z2378 u78 78) u126 126),(R Z3262 u123 123)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1712,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3692⟩,⟨(R u66 Z909 66),(R u101 Z1932 101),Z2768,(R Z3997 u126 126)⟩,⟨(R u7 Z1149 7),(R Z2169 u122 122),Z2909,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4123,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u71 Z1171 71),(R (R Z2193 u44 44) u171 171),(R u57 Z2921 57)⟩,⟨Z386,(R (R Z1472 u30 30) u157 157),Z2385,Z3310⟩,⟨(R u7 Z719 7),(R Z1735 u2 2),(R Z2588 u122 122),Z3754⟩,⟨Z924,(R u101 Z1938 101),Z2773,Z4005⟩⟩,⟨⟨⟨Z159,Z4142,Z159,Z159⟩,Z1198,Z2258,(R u57 Z3011 57)⟩,⟨Z493,Z1568,Z2420,Z3353⟩,⟨(R u14 Z762 14),(R (R Z1813 u67 67) u97 97),(R Z2645 u123 123),Z3895⟩,⟨(R (R Z995 u52 52) u148 148),Z2025,Z2808,Z4056⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4163 u126 126),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1225,(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨Z576,Z1594,Z2469,Z3519⟩,⟨Z794,Z1864,Z2700,Z3944⟩,⟨Z1051,Z2064,Z2841,Z4074⟩⟩,⟨⟨Z334,(R u91 Z1384 91),Z2341,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u14 Z653 14),Z1646,(R u57 Z2506 57),Z3647⟩,⟨Z865,(R u101 Z1896 101),Z2753,Z3984⟩,⟨Z1124,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2891,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z4129 u126 126),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1182,Z2203,(R u57 Z2926 57)⟩,⟨(R u1 Z396 1),(R Z1496 u89 89),Z2392,(R Z3315 u124 124)⟩,⟨(R u7 Z725 7),Z1752,(R Z2593 u122 122),Z3769⟩,⟨Z950,Z1958,Z2783,Z4009⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4147,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1205,Z2267,(R u57 Z3110 57)⟩,⟨(R Z514 u27 27),(R u91 Z1580 91),Z2434,Z3385⟩,⟨(R u14 Z769 14),Z1819,Z2677,Z3909⟩,⟨Z1002,Z2031,Z2815,Z4060⟩⟩,⟨⟨(R u7 Z305 7),Z1231,(R u101 Z2317 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z593 u92 92),Z1606,Z2482,Z3550⟩,⟨Z804,Z1868,(R u37 Z2712 37),Z3949⟩,⟨Z1076,(R u57 Z2076 57),Z2855,Z4079⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u14 Z2345 14),Z3246⟩,⟨(R u14 Z661 14),(R Z1655 u92 92),(R u121 Z2525 121),Z3665⟩,⟨(R u90 Z901 90),(R u37 Z1906 37),Z2758,Z3989⟩,⟨(R u7 Z1135 7),Z2150,Z2897,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4133,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1187,(R Z2220 u123 123),(R u121 Z2939 121)⟩,⟨(R u14 Z441 14),(R u90 Z1537 90),Z2404,Z3319⟩,⟨(R u71 Z742 71),(R u66 Z1758 66),(R (R Z2616 u52 52) u179 179),Z3820⟩,⟨Z970,(R u37 (R u7 Z1974 7) 37),Z2795,Z4013⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4152,(R u66 Z180 66),(R u66 Z180 66)⟩,Z1213,Z2276,(R u57 Z3117 57)⟩,⟨(R u91 Z538 91),(R u91 Z1584 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u14 Z773 14),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2685,Z3925⟩,⟨(R Z1018 u92 92),Z2049,Z2829,Z4065⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1254 57),Z2329,Z3211⟩,⟨(R Z598 u92 92),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2486,Z3611⟩,⟨(R Z808 u78 78),(R u37 Z1879 37),(R Z2722 u181 181),Z3953⟩,⟨Z1088,(R u121 Z2102 121),Z2863,Z4089⟩⟩,⟨⟨(R u71 Z362 71),(R u60 Z1412 60),(R u14 Z2349 14),(R Z3258 u123 123)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R u37 (R u1 Z1672 1) 37),Z2560,Z3689⟩,⟨(R u66 Z906 66),(R u37 Z1911 37),Z2765,Z3993⟩,⟨(R u7 Z1145 7),(R Z2166 u122 122),Z2906,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4138 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1194,Z2251,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u90 (R u66 Z480 66) 90),Z1556,Z2411,Z3327⟩,⟨(R u71 Z751 71),Z1787,Z2632,Z3825⟩,⟨Z982,(R u101 (R u71 Z2000 71) 101),(R Z2804 u126 126),Z4051⟩⟩,⟨⟨⟨Z184,Z4157,Z184,Z184⟩,Z1221,(R u37 Z2285 37),(R u121 Z3142 121)⟩,⟨(R (R Z569 u44 44) u140 140),Z1589,Z2463,Z3500⟩,⟨Z777,Z1845,(R Z2694 u124 124),(R Z3935 u126 126)⟩,⟨Z1025,Z2054,Z2834,Z4070⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2335,Z3231⟩,⟨(R u14 Z605 14),Z1635,(R u57 Z2493 57),Z3635⟩,⟨(R u1 Z823 1),(R u101 Z1889 101),(R u101 Z2736 101),(R Z3958 u126 126)⟩,⟨(R (R Z1097 u30 30) u150 150),Z2135,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4099 u126 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1468 u30 30) u157 157),(R (R Z2380 u78 78) u126 126),(R Z3263 u123 123)⟩,⟨Z705,Z1724,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3694⟩,⟨(R u90 (R u66 Z910 66) 90),(R u101 Z1933 101),Z2769,Z3998⟩,⟨(R Z1151 u151 151),Z2170,Z2910,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4124,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u71 Z1172 71),(R (R Z2194 u44 44) u171 171),(R u57 Z2923 57)⟩,⟨(R u1 Z389 1),(R Z1473 u157 157),Z2386,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u7 Z720 7),(R Z1737 u2 2),(R Z2589 u122 122),Z3756⟩,⟨(R Z938 u27 27),(R u101 Z1939 101),Z2776,Z4006⟩⟩,⟨⟨⟨Z160,Z4143,Z160,Z160⟩,Z1199,Z2260,(R u57 Z3013 57)⟩,⟨Z494,Z1569,Z2427,Z3380⟩,⟨Z764,(R (R Z1814 u67 67) u97 97),(R Z2646 u123 123),Z3899⟩,⟨(R (R Z996 u52 52) u148 148),Z2028,Z2810,Z4057⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4164,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1226,(R u101 Z2310 101),(R Z3155 u126 126)⟩,⟨Z577,(R u91 Z1597 91),Z2472,Z3524⟩,⟨Z801,Z1865,(R u37 Z2703 37),Z3945⟩,⟨Z1058,(R u57 Z2067 57),Z2843,Z4075⟩⟩,⟨⟨(R u7 Z339 7),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u14 Z2342 14),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u14 Z654 14),Z1647,Z2511,Z3651⟩,⟨Z868,(R u101 Z1901 101),Z2754,Z3985⟩,⟨Z1125,Z2144,Z2892,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4130,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1183,Z2214,(R u57 Z2927 57)⟩,⟨(R u1 Z398 1),(R Z1499 u89 89),Z2394,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u71 Z736 71),(R u66 Z1753 66),Z2594,Z3816⟩,⟨(R u91 Z952 91),(R u37 (R u7 Z1962 7) 37),Z2786,Z4010⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4148,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1206,(R Z2270 u124 124),(R u57 Z3111 57)⟩,⟨(R Z519 u27 27),Z1581,Z2435,Z3386⟩,⟨(R u14 Z770 14),Z1822,Z2679,Z3918⟩,⟨Z1006,Z2033,Z2817,Z4061⟩⟩,⟨⟨(R u7 Z306 7),Z1232,(R u101 Z2320 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z595 u92 92),Z1611,Z2483,Z3555⟩,⟨(R Z805 u78 78),Z1869,(R u37 Z2714 37),Z3950⟩,⟨Z1077,(R u57 Z2080 57),Z2858,Z4082⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R u91 Z1392 91) u92 92) u123 123),Z2346,Z3251⟩,⟨(R u14 Z663 14),(R Z1657 u92 92),Z2541,Z3666⟩,⟨Z903,(R u37 Z1907 37),Z2760,Z3990⟩,⟨(R u7 Z1137 7),Z2154,Z2898,(R Z4112 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4134,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1189,(R Z2221 u123 123),(R u121 Z2940 121)⟩,⟨Z444,(R (R Z1550 u78 78) u126 126),Z2406,Z3321⟩,⟨(R u71 Z746 71),(R Z1759 u97 97),(R (R Z2618 u52 52) u179 179),Z3821⟩,⟨Z973,(R u101 (R u71 Z1988 71) 101),Z2798,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4153,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1215,(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨(R (R Z541 u67 67) u73 73),(R u91 Z1585 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3425⟩,⟨(R u14 Z774 14),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2686,Z3927⟩,⟨(R Z1020 u92 92),Z2050,Z2830,Z4067⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1256 u26 26) u27 27),Z2330,Z3225⟩,⟨Z599,(R (R Z1631 u64 64) u160 160),Z2487,Z3613⟩,⟨(R Z810 u78 78),(R u37 Z1880 37),(R u101 Z2729 101),Z3954⟩,⟨Z1089,(R (R Z2112 u73 73) u97 97),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R u71 Z364 71),(R u60 Z1413 60),Z2356,(R Z3259 u123 123)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3690⟩,⟨(R u90 (R u66 Z907 66) 90),(R u37 Z1913 37),Z2766,Z3994⟩,⟨(R u7 Z1146 7),(R Z2167 u122 122),Z2907,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4139,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1195,Z2253,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u66 Z481 66),Z1557,Z2414,Z3328⟩,⟨Z758,Z1788,(R Z2641 u123 123),Z3854⟩,⟨(R (R Z992 u52 52) u148 148),Z2011,(R Z2805 u126 126),Z4053⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,Z1222,(R u37 Z2291 37),(R u121 Z3143 121)⟩,⟨(R (R Z570 u44 44) u140 140),(R u91 Z1590 91),Z2464,Z3501⟩,⟨Z778,Z1855,(R Z2695 u124 124),Z3937⟩,⟨Z1028,Z2055,Z2836,Z4071⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u14 Z2336 14),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u14 Z609 14),Z1636,(R u57 Z2497 57),Z3642⟩,⟨(R u1 Z825 1),(R u101 Z1891 101),(R u101 Z2738 101),Z3959⟩,⟨Z1113,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2887,Z4101⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1469 u30 30) u157 157),(R (R Z2381 u78 78) u126 126),Z3298⟩,⟨(R u7 Z710 7),Z1726,Z2568,Z3696⟩,⟨Z917,(R u101 Z1934 101),Z2770,Z4001⟩,⟨(R u71 Z1161 71),Z2183,Z2911,Z4120⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
