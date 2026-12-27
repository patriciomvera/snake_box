import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478315 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080242740) (lf 286725) (lf 286725)) (lf 10847144907794593103878) (lf 121510330671253) (lf 17249050845)) (node (lf 1433759) (lf 16040452263) (lf 8523603999) (lf 3522845)) (node (lf 10268893331) (lf 12550774941) (lf 1908841) (lf 3539297)) (node (lf 35736342732825) (lf 1477237858288320520) (lf 7449976881) (lf 15435874311))) (node (node (node (lf 872488965) (lf 139650460008506) (lf 872488965) (lf 872488965)) (lf 89464347790445215167578120) (lf 122059885166742) (lf 1153061709118554334)) (node (lf 5570207763) (lf 97318390276241) (lf 6778806307) (lf 3473717)) (node (lf 84122774184073) (lf 69823350956063) (lf 1925227) (lf 3457393)) (node (lf 11208532131) (lf 1925339) (lf 679987) (lf 116558433779736))) (node (node (node (lf 188423) (lf 15435874371) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 14967087323) (lf 3416479)) (node (lf 29139004497941) (lf 1482805) (lf 130307766132963) (lf 3342663)) (node (lf 981871590655615122) (lf 11806208975238511067168) (lf 68726792478821) (lf 3416479)) (node (lf 24741763391493) (lf 778319) (lf 17181769944) (lf 126454307012636))) (node (node (node (lf 92919001325701) (lf 125358553464916) (lf 92919001325701) (lf 92919001325701)) (lf 11611234469) (lf 8389369885) (lf 3211543)) (node (lf 86321931657349) (lf 11946737814) (lf 108203214782563847118798918) (lf 3424597)) (node (lf 4228112407) (lf 55531042021381) (lf 139104127590605) (lf 11275395112)) (node (lf 95119098552453) (lf 1744981) (lf 17114816699) (lf 98967589650476)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503532199) (lf 990909030104334484) (lf 69827243532351)) (node (lf 1187857) (lf 35737416622121) (lf 1144036915530023070) (lf 3227943)) (node (lf 1237139) (lf 16980025517) (lf 860263) (lf 3457381)) (node (lf 35736342700049) (lf 745549) (lf 202317522370608) (lf 17046683655))) (node (node (node (lf 4630618117) (lf 1695808) (lf 4630618117) (lf 4630618117)) (lf 92919941079177) (lf 5973385241) (lf 1148555359906676926)) (node (lf 12013707411) (lf 3557187619) (lf 15369789603) (lf 3522875)) (node (lf 972865490711134356) (lf 12819325103) (lf 7181459499) (lf 3359091)) (node (lf 11476983971) (lf 5167947789) (lf 2056371) (lf 139648178307096))) (node (node (node (lf 1237127) (lf 17046683715) (lf 1237127) (lf 1237127)) (lf 10994736881380318601250) (lf 9224371956933029675162) (lf 3547567)) (node (lf 46732801155093) (lf 11363446580124630417428) (lf 130307766132901) (lf 3457353)) (node (lf 10478164982626875818004) (lf 680003) (lf 7315693645) (lf 3539325)) (node (lf 55528088969221) (lf 1827023) (lf 8389615707) (lf 98967321215016))) (node (node (node (lf 24740957921293) (lf 126459138850916) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 105181121517887267174711324) (lf 3408153)) (node (lf 117108257235077) (lf 35737953542169) (lf 108203214782563847118569510) (lf 3359067)) (node (lf 12819112095) (lf 125908377182341) (lf 1957999) (lf 12080701492)) (node (lf 125905424130181) (lf 12544200349672429731908) (lf 2072701) (lf 13087637548)))) (node (node (node (node (lf 1597573) (lf 12482797626) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 14564352151) (lf 14093884496544902529086)) (node (lf 9731940489) (lf 3288703017) (lf 193520355475544) (lf 3522857)) (node (lf 31337759285257) (lf 138550948823196) (lf 7047258153) (lf 3408231)) (node (lf 88521357631641) (lf 1695949) (lf 974947) (lf 94568200896536))) (node (node (node (lf 10000343173) (lf 16912449600) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 1777817) (lf 3187075)) (node (lf 12013756563) (lf 12550840499) (lf 8634112179769926238370) (lf 3375425)) (node (lf 32437673631771) (lf 1144019321196232862) (lf 16040943843) (lf 3211639)) (node (lf 8338730055520019054755) (lf 12249124504285601103884) (lf 137454121795762) (lf 102265050841116))) (node (node (node (lf 13745036271621) (lf 15301640271) (lf 13745036271621) (lf 13745036271621)) (lf 1053944579064430763) (lf 6241869853) (lf 3162383)) (node (lf 46732801122309) (lf 12148056213) (lf 1044961022799544484) (lf 3195211)) (node (lf 14832378013) (lf 1728707) (lf 7315497005) (lf 3473791)) (node (lf 88255274378863047984037892) (lf 6107603027) (lf 8523833403) (lf 13087604776))) (node (node (node (lf 95117487743109) (lf 139653412798566) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 139103053717709) (lf 3522841)) (node (lf 117110136348821) (lf 11585104751532957909034) (lf 131407277777063) (lf 3318163)) (node (lf 12819095703) (lf 1630279) (lf 7449927727) (lf 1105984)) (node (lf 125906229436549) (lf 12544200349672429617172) (lf 1711436586065690716) (lf 125355869110316)))) (node (node (node (node (lf 1597587) (lf 116560715481146) (lf 1597587) (lf 1597587)) (lf 31339370061861) (lf 122060287918278) (lf 141304358985951)) (node (lf 7674638256168252833928) (lf 4362477609) (lf 193520221224992) (lf 3522861)) (node (lf 84628054252200188107210772) (lf 35738356244527) (lf 128108608659625) (lf 3285391)) (node (lf 2617548835) (lf 1794255) (lf 1007699) (lf 10201096216))) (node (node (node (lf 11074183301) (lf 14227767363) (lf 11074183301) (lf 11074183301)) (lf 1044931881915941000) (lf 6241869851) (lf 3285391)) (node (lf 29138736029715) (lf 1466531) (lf 13134568226422340206660) (lf 3506497)) (node (lf 10404368998033204142098) (lf 35737953509409) (lf 1941613) (lf 3187075)) (node (lf 55528088969251) (lf 13758931085) (lf 17181769944) (lf 10469629980))) (node (node (node (lf 1677860873) (lf 16912449615) (lf 1677860873) (lf 1677860873)) (lf 11068262641749675245580) (lf 8389369941) (lf 3293455)) (node (lf 117108257235091) (lf 12819161239) (lf 61029808365639) (lf 3457357)) (node (lf 4228128799) (lf 6778626117) (lf 68726792233005) (lf 10201653272)) (node (lf 99517413499043) (lf 14698586323) (lf 16980599003) (lf 125355600674856))) (node (node (lf 9961593105864873607174) (lf 11745452199) (lf 995415378645057692) (lf 3375389)) (node (lf 7822230220957885309074) (lf 9224227823600260169882) (lf 1071984270166999206) (lf 3440993)) (node (lf 35736342749213) (lf 4765294601) (lf 140203773485287) (lf 14227767303)) (node (lf 1368103) (lf 117112149942421) (lf 17249050875) (lf 102266661453876))))) (node (node (node (node (node (lf 548869) (lf 13893009460) (lf 548869) (lf 548869)) (lf 11342766243) (lf 990910679573217476) (lf 16980484317)) (node (lf 1695903) (lf 16040583343) (lf 12913288357382577569822) (lf 3178789)) (node (lf 10671562903) (lf 16980074669) (lf 7047274597) (lf 3375461)) (node (lf 2214830105) (lf 1477237858288304136) (lf 7449944113) (lf 15436144742))) (node (node (node (lf 1409359877) (lf 548928) (lf 1409359877) (lf 1409359877)) (lf 89464347826474012186542088) (lf 1777753) (lf 1153061709118554302)) (node (lf 1812127763) (lf 97318457409680) (lf 7181492323) (lf 3506485)) (node (lf 119307280507029) (lf 69823216705583) (lf 7449976939) (lf 3482023)) (node (lf 11476967587) (lf 1053962173398220994) (lf 13651140118577370775602) (lf 125354526933016))) (node (node (node (lf 319495) (lf 15436636262) (lf 319495) (lf 319495)) (lf 58827831861283) (lf 14967070931) (lf 3449251)) (node (lf 46731190542357) (lf 31339638464533) (lf 128108474425541) (lf 3375433)) (node (lf 1286173) (lf 1441187618644951072) (lf 59930565189677) (lf 3441021)) (node (lf 55528357437477) (lf 909391) (lf 2056315) (lf 138548935098396))) (node (node (node (lf 92919001391241) (lf 126458065109076) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 68725718556749) (lf 3227927)) (node (lf 99516339658901) (lf 12752044182) (lf 108203214782563847118798886) (lf 3473749)) (node (lf 6375596055) (lf 125908377247941) (lf 139104127590573) (lf 11543085063)) (node (lf 125905692598437) (lf 51132995624981) (lf 16846250171) (lf 102266124582956)))) (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (lf 15503515811) (lf 990910679573102740) (lf 69826975227967)) (node (lf 1140957193) (lf 3288719401) (lf 6376103969) (lf 3408169)) (node (lf 1302679) (lf 16980025501) (lf 7047274537) (lf 3506533)) (node (lf 2214797329) (lf 745551) (lf 202317522337840) (lf 17046757502))) (node (node (node (lf 2483200005) (lf 14227767360) (lf 2483200005) (lf 2483200005)) (lf 128104447402149) (lf 729113) (lf 17249067261)) (node (lf 14161191059) (lf 3557187603) (lf 15772475619) (lf 3244351)) (node (lf 972861642219094152) (lf 17114325179) (lf 109412288176133265261609002) (lf 3424627)) (node (lf 12013854883) (lf 7315628109) (lf 1859795) (lf 92369446043676))) (node (node (node (lf 1368199) (lf 17047249022) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 1810525) (lf 3178765)) (node (lf 29139004465157) (lf 1387137825643986964) (lf 128108474179749) (lf 3490121)) (node (lf 10478164980977407000588) (lf 811075) (lf 7315693613) (lf 3359103)) (node (lf 29140078338053) (lf 1958095) (lf 8389615675) (lf 102265856147496))) (node (node (node (lf 42334217805837) (lf 138553766936676) (lf 42334217805837) (lf 42334217805837)) (lf 4228259887) (lf 139103053766869) (lf 3424537)) (node (lf 117110136316053) (lf 31339638497305) (lf 108203214782563297027211302) (lf 3277149)) (node (lf 10671579287) (lf 954875284410613892) (lf 7449960551) (lf 12482723847)) (node (lf 99517413499013) (lf 12544200349672429731860) (lf 1711436586065690716) (lf 11543371820)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 14967054487) (lf 14093884496544902398014)) (node (lf 10805715081) (lf 4362477613) (lf 1585318752055656480) (lf 3195179)) (node (lf 31338296188937) (lf 138550948757660) (lf 7047258153) (lf 3457383)) (node (lf 88521223381137) (lf 1679555) (lf 974931) (lf 98966247473176))) (node (node (node (lf 11074084997) (lf 17046683712) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957412) (lf 14564368537) (lf 3195139)) (node (lf 7748434236364146507923) (lf 12148170915) (lf 1876069) (lf 3408193)) (node (lf 32437539397651) (lf 35738356228145) (lf 16846282987) (lf 3228023)) (node (lf 1351717) (lf 15906513101) (lf 8523800679) (lf 10469507100))) (node (node (node (lf 22541666164741) (lf 15302516836) (lf 22541666164741) (lf 22541666164741)) (lf 1053944579064422562) (lf 68725718605909) (lf 3211535)) (node (lf 83418980732527781374738436) (lf 99517749035156) (lf 1062975421309026468) (lf 3244363)) (node (lf 14832345237) (lf 1859779) (lf 68726792429645) (lf 3506559)) (node (lf 95119098552483) (lf 5704933395) (lf 8255135803) (lf 11274936360))) (node (node (node (lf 647185) (lf 139654889193596) (lf 647185) (lf 647185)) (lf 7449600047) (lf 121510330736797) (lf 3195163)) (node (lf 117110136283269) (lf 11585104751532957909018) (lf 128108608413863) (lf 3342687)) (node (lf 14966579351) (lf 12027736546106338197510) (lf 8523735087) (lf 1597575)) (node (lf 8412526040113757855906) (lf 121510599237843) (lf 1711436586065690716) (lf 126455380754476)))) (node (node (node (node (lf 1597603) (lf 125356808634426) (lf 1597603) (lf 1597603)) (lf 26940786647049) (lf 122060287918230) (lf 141304358985919)) (node (lf 1204243) (lf 3288670225) (lf 1859683) (lf 3375413)) (node (lf 84628054252196339615170568) (lf 35738356244511) (lf 15638257833) (lf 3375473)) (node (lf 2885984291) (lf 1925327) (lf 1007667) (lf 13087473688))) (node (node (node (lf 13221666949) (lf 14228676692) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 6376087635) (lf 3293443)) (node (lf 46730922074131) (lf 1466515) (lf 13134568226422340206628) (lf 3522881)) (node (lf 10404369013426501148690) (lf 1441187619047669808) (lf 7315742821) (lf 3219847)) (node (lf 29140078338083) (lf 15906611405) (lf 2097384) (lf 13892812828))) (node (node (node (lf 2751602697) (lf 16913129596) (lf 2751602697) (lf 2751602697)) (lf 11068532859376786292772) (lf 6241820701) (lf 3326223)) (node (lf 99516339626131) (lf 104465551376534) (lf 65428391780423) (lf 3227987)) (node (lf 2080595991) (lf 6778691653) (lf 139104127639781) (lf 10469212167)) (node (lf 125905692565667) (lf 14295916691) (lf 16980598971) (lf 126455112319016))) (node (node (lf 1302673) (lf 12819226795) (lf 1135028616763637916) (lf 3391773)) (node (lf 7822230220957885309060) (lf 12550840493) (lf 1044962122311188646) (lf 3473761)) (node (lf 35736342749209) (lf 1477237858288320580) (lf 140203773452463) (lf 14228185172)) (node (lf 56627600613411) (lf 121510599237829) (lf 16980599021) (lf 12080119860))))) (node (node (node (node (node (lf 286739) (lf 116560312827956) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 990910679573217428) (lf 1153060609606910172)) (node (lf 1695919) (lf 1450033) (lf 17114587355) (lf 3227941)) (node (lf 10671562903) (lf 16980074653) (lf 7047274597) (lf 3391845)) (node (lf 35736342732817) (lf 647245) (lf 202317522370664) (lf 16912449543))) (node (node (node (lf 2483101701) (lf 1597504) (lf 2483101701) (lf 2483101701)) (lf 89464347826477860678582280) (lf 729173) (lf 1153061709118423230)) (node (lf 5570256915) (lf 1466419) (lf 15504023779) (lf 3522869)) (node (lf 119307817394327) (lf 69823216705567) (lf 7315742763) (lf 3506545)) (node (lf 12013838499) (lf 6241755205) (lf 2056419) (lf 126454038577176))) (node (node (node (lf 581639) (lf 16912449603) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 16846151899) (lf 3482023)) (node (lf 29138736029701) (lf 1387139475112869924) (lf 128108474425509) (lf 3408201)) (node (lf 51129505521691) (lf 565315) (lf 68726792478765) (lf 3473789)) (node (lf 29139809902597) (lf 1712335) (lf 8523849851) (lf 139648446742556))) (node (node (node (lf 684626317392527492) (lf 138552693194836) (lf 684626317392527492) (lf 684626317392527492)) (lf 8707655931444491223180) (lf 68725718556701) (lf 3277079)) (node (lf 117108525703317) (lf 104465551376534) (lf 108202919607636519910162470) (lf 3490133)) (node (lf 6375858207) (lf 117111747289221) (lf 130307497500845) (lf 11543830572)) (node (lf 99517145063557) (lf 46734814781461) (lf 16846119099) (lf 11543248940)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 14967054547) (lf 69826438225983)) (node (lf 2214731785) (lf 4362477615) (lf 6376071201) (lf 3424553)) (node (lf 1253401) (lf 16979959965) (lf 7047274537) (lf 3539301)) (node (lf 4362346521) (lf 876623) (lf 202317388120112) (lf 85772107743256))) (node (node (node (lf 4630683653) (lf 15301640256) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 1777877) (lf 17249059068)) (node (lf 10403111059) (lf 3959840803) (lf 15504007331) (lf 3277119)) (node (lf 972865490711134344) (lf 17114325167) (lf 16040960235) (lf 3473779)) (node (lf 15235080355) (lf 6241755149) (lf 1859763) (lf 94568469331996))) (node (node (node (lf 1630343) (lf 14227767375) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 6241869909) (lf 3195149)) (node (lf 46731190509573) (lf 1387139475112755220) (lf 1062977070778040516) (lf 3539273)) (node (lf 10478164982626875768844) (lf 1614019) (lf 8389501005) (lf 3383707)) (node (lf 55528894341157) (lf 14027440332) (lf 8523833451) (lf 11274813480))) (node (node (node (lf 9887797112474236461060) (lf 139653278580836) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449485359) (lf 121510733455517) (lf 3473689)) (node (lf 99516339626117) (lf 35737953443865) (lf 128108608643271) (lf 3211615)) (node (lf 12819095707) (lf 1026932878448541828) (lf 8523735147) (lf 12483354682)) (node (lf 125906229502117) (lf 12544182333624451366932) (lf 208915598884972) (lf 13892943916)))) (node (node (node (node (lf 1335431) (lf 12482895930) (lf 1335431) (lf 1335431)) (lf 31339370061863) (lf 14564253847) (lf 14093884496544365527102)) (node (lf 11879456905) (lf 3288702993) (lf 193520355475488) (lf 3309867)) (node (lf 84626873552489231146975240) (lf 138550546104476) (lf 860201) (lf 3506535)) (node (lf 88521290514576) (lf 1794253) (lf 974899) (lf 102264782405656))) (node (node (node (lf 13221568645) (lf 1695811) (lf 13221568645) (lf 13221568645)) (lf 1044928033423917192) (lf 1794139) (lf 3227907)) (node (lf 1220629) (lf 12148170899) (lf 55531981545509) (lf 3440961)) (node (lf 50031738724379) (lf 35738356228129) (lf 16040943787) (lf 3252619)) (node (lf 24741763391523) (lf 14832738501) (lf 205617131085926) (lf 10469531676))) (node (node (node (lf 1677795333) (lf 15435874383) (lf 1677795333) (lf 1677795333)) (lf 1417261) (lf 68725718605853) (lf 3244303)) (node (lf 86321931657363) (lf 12819259559) (lf 1062977070777794724) (lf 3260747)) (node (lf 2214846491) (lf 1613893) (lf 68726792429613) (lf 3539327)) (node (lf 99517145063587) (lf 12470404363979179180050) (lf 17114833147) (lf 13892911144))) (node (node (lf 647199) (lf 12819243183) (lf 139103053717661) (lf 3244315)) (node (lf 6641530511650192507012) (lf 11585104749883086422042) (lf 131407143526599) (lf 3375457)) (node (lf 14966841503) (lf 1035941177349128326) (lf 69826438324327) (lf 1695751)) (node (lf 8412526037914533249156) (lf 121510330785989) (lf 208915598770268) (lf 138550008840236)))) (node (node (node (node (lf 873787397950718084) (lf 126456320278586) (lf 873787397950718084) (lf 873787397950718084)) (lf 89462576903014139050622984) (lf 118761350283414) (lf 141304358887615)) (node (lf 1812111379) (lf 4362477585) (lf 6913040483) (lf 3391797)) (node (lf 84628054252200188107210760) (lf 69823350956091) (lf 15638241449) (lf 3408241)) (node (lf 6644080675) (lf 1794243) (lf 811091) (lf 10201194520))) (node (node (node (lf 13221798021) (lf 15301640259) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 6376087579) (lf 3326211)) (node (lf 29139004465171) (lf 12550824099) (lf 13134550210374361710628) (lf 3547567)) (node (lf 102814874558611) (lf 1441187619047669792) (lf 8389501035) (lf 3375485)) (node (lf 55528894275619) (lf 1695823) (lf 2097368) (lf 116558702215196))) (node (node (node (lf 2751668233) (lf 17046683727) (lf 2751668233) (lf 2751668233)) (lf 11068532859376786243596) (lf 8389369933) (lf 3178773)) (node (lf 117108525670547) (lf 12752142502) (lf 61029808136231) (lf 3375445)) (node (lf 4228112411) (lf 5704818693) (lf 130307900350637) (lf 10470088732)) (node (lf 125906229436579) (lf 1794259) (lf 17114816747) (lf 138549740404776))) (node (node (lf 1433745) (lf 16040452267) (lf 1826911) (lf 3440925)) (node (lf 1237015) (lf 12550840477) (lf 1071984270166769830) (lf 3490145)) (node (lf 2214846489) (lf 1477229060987322376) (lf 1076488969238724782) (lf 15301640199)) (node (lf 56628003282983) (lf 121510599237781) (lf 141304224653533) (lf 12080144436))))) (node (node (node (node (node (lf 548899) (lf 125356405981236) (lf 548899) (lf 548899)) (lf 11745435815) (lf 972894631594852500) (lf 2089087)) (node (lf 927837191354318982) (lf 3288719405) (lf 17114587295) (lf 3211559)) (node (lf 1253527) (lf 12148121757) (lf 57731273498665) (lf 3424613)) (node (lf 4362346525) (lf 630851) (lf 1657385143260479536) (lf 16912539772))) (node (node (node (lf 4630585349) (lf 647232) (lf 4630585349) (lf 4630585349)) (lf 89464347826477860678565896) (lf 5973385241) (lf 1153061708313116862)) (node (lf 10134659219) (lf 3959857203) (lf 15772459235) (lf 3359035)) (node (lf 720660063086346376) (lf 11732696719070832476190) (lf 7449960491) (lf 3539313)) (node (lf 15235063971) (lf 7315497029) (lf 2056403) (lf 138548666662936))) (node (node (node (lf 1122439) (lf 16913031292) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 14967070875) (lf 3514795)) (node (lf 46730922074117) (lf 1387139475112869908) (lf 125909316706469) (lf 3424585)) (node (lf 51129505521685) (lf 581699) (lf 8389501029) (lf 3506557)) (node (lf 55528894308389) (lf 1695943) (lf 8389615723) (lf 94569274638376))) (node (node (node (lf 756683911430455428) (lf 139652204838996) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288719403) (lf 68725718491165) (lf 3326231)) (node (lf 99516071190661) (lf 35737953542185) (lf 108203214755541699262988326) (lf 3539285)) (node (lf 10805829783) (lf 125907840311429) (lf 139104127393965) (lf 12080021511)) (node (lf 125906229469349) (lf 51132995510293) (lf 9372081034554964132026) (lf 11543273516)))) (node (node (node (node (lf 1335429) (lf 12482773050) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 14564352199) (lf 14093884496544902529118)) (node (lf 3288473609) (lf 35737416605737) (lf 6241853473) (lf 3457321)) (node (lf 31338296188949) (lf 102266662387868) (lf 860261) (lf 3359079)) (node (lf 4362346513) (lf 12175328519692063703106) (lf 1007735) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 15435874368) (lf 4630814725) (lf 4630814725)) (lf 128104984289417) (lf 14564368537) (lf 3162371)) (node (lf 14161207443) (lf 1482931) (lf 15772442787) (lf 3350935)) (node (lf 972865490711117960) (lf 17114325151) (lf 15906726115) (lf 3539315)) (node (lf 12013887651) (lf 7315496973) (lf 1728691) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 14228774996) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 8389369947) (lf 3244301)) (node (lf 46732801187861) (lf 12148170901) (lf 1062977070778040484) (lf 3162443)) (node (lf 14832345243) (lf 1630403) (lf 8389500973) (lf 3408255)) (node (lf 55528894275589) (lf 1728595) (lf 8523833435) (lf 11274838056))) (node (node (node (lf 9887797121270329483268) (lf 138553901154406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468971) (lf 139103053766813) (lf 3490073)) (node (lf 117108525670533) (lf 1531963) (lf 128108608643239) (lf 3277151)) (node (lf 14966579355) (lf 1026937276495052932) (lf 8523735143) (lf 524295)) (node (lf 125905692565637) (lf 12544200348022960848916) (lf 208915598884956) (lf 116559775957036)))) (node (node (node (node (lf 1335443) (lf 13893058618) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 14967005383) (lf 14093884494345342271550)) (node (lf 11879587985) (lf 35737416572945) (lf 193520355442720) (lf 3457325)) (node (lf 84628054144109948558278664) (lf 1564735) (lf 15638257893) (lf 3359083)) (node (lf 1335331) (lf 1925325) (lf 1007715) (lf 10201071640))) (node (node (node (lf 13221601413) (lf 1695939) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957384) (lf 6376104027) (lf 3252619)) (node (lf 15944596496403) (lf 1532083) (lf 59930162274341) (lf 3473729)) (node (lf 50031738740763) (lf 35738356162593) (lf 9224444023324234498218) (lf 3449251)) (node (lf 29139809902627) (lf 15906480325) (lf 17248887001) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 15436734566) (lf 22541666230281) (lf 22541666230281)) (lf 26941055082509) (lf 6241820749) (lf 3260687)) (node (lf 99516071190675) (lf 12013854871) (lf 1892455) (lf 3342667)) (node (lf 2214846487) (lf 5704884293) (lf 59930162339885) (lf 10200743943)) (node (lf 125905424130211) (lf 1745107) (lf 16980599019) (lf 116559507521576))) (node (node (lf 647215) (lf 16040468655) (lf 139103053652125) (lf 3277083)) (node (lf 7822122132367603810436) (lf 12819325099) (lf 1071984270166999238) (lf 3408225)) (node (lf 1318945) (lf 5973270597) (lf 69826438291503) (lf 1695879)) (node (lf 8412526040113757855876) (lf 121510330785941) (lf 141304224768237) (lf 139649520484396)))) (node (node (node (node (lf 1089541) (lf 138550948364346) (lf 1089541) (lf 1089541)) (lf 89464347826477860678582308) (lf 122060287819926) (lf 141304358756543)) (node (lf 3422724115) (lf 97318524526761) (lf 7181475939) (lf 3424565)) (node (lf 84628054252200188107194376) (lf 69823350956079) (lf 128108541542568) (lf 3441009)) (node (lf 3422871587) (lf 1925315) (lf 811059) (lf 13892780056))) (node (node (node (lf 73735) (lf 15302418532) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 46732801122323) (lf 12550824083) (lf 13134568226422339960868) (lf 3227975)) (node (lf 120409073885339) (lf 1441187619047604256) (lf 7315742765) (lf 3391869)) (node (lf 29140078370853) (lf 647239) (lf 1900760) (lf 125354795368476))) (node (node (node (lf 92918464454789) (lf 17047347326) (lf 92918464454789) (lf 92918464454789)) (lf 11879686315) (lf 6241755165) (lf 3227925)) (node (lf 117110136283283) (lf 12752142486) (lf 65427854647335) (lf 3391829)) (node (lf 6375596059) (lf 55531042086981) (lf 139104127639725) (lf 11274616839)) (node (lf 99517413531813) (lf 1728659) (lf 17114816731) (lf 139649252048936))) (node (node (lf 1695889) (lf 12819226791) (lf 8523604059) (lf 3490077)) (node (lf 1252017190627065862) (lf 16980074677) (lf 1071983720075411622) (lf 3514795)) (node (lf 4362346527) (lf 12101532535097922191368) (lf 1144045712696787118) (lf 15301927012)) (node (lf 10846892702916925472774) (lf 119311307415701) (lf 17249050861) (lf 13087703092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7243ac45f0931 0xd6c1f4439f873e 0x1a7243bc81b1032 0x172c2f648798e82) (w 0x21f6321869e90f7 0xe3c31a87350da5 0x1d0436f487f8012 0x11ac23883a29103)) (q (w 0x1aee32486ba9107 0x1a84442c7230e11 0x18d2444c4bb110f 0x193c31ac0090c6e) (w 0x5340a4806f0266 0x18cc39d86528c6f 0x1ad2445c00900f2 0x69c258488d8e6e))) (q (q (w 0x224621885bc911f 0xb82449c10905c1 0x225600e820f014e 0x16f244bc74d0e1d) (w 0x10b42de48998866 0x22763a0873e9137 0xcf42f7889f8d66 0x228e44f833c9143)) (q (w 0xb1a450c18d1141 0x191c37248a5854e 0x22a643e8742914f 0x22ae15385f3058e) (w 0xb12456c35507d9 0x6fc16248af839a 0x1e431f865a9163 0x133a360c6c10cb7)))) (q (q (q (w 0x1ca42d148b38366 0x22de23285ee916b 0x22e606c83db0809 0x1cf245dc8a70d45) (w 0x17bc39488bd8e9a 0x1d0433447298b46 0x1062460c69d117f 0x192435248c387ae)) (q (w 0x1ac2462c2c70d4b 0xf642d848c78e9a 0x232e1b184cc9193 0xe8a466c42d0b7d) (w 0x15fa465c5f71196 0x13ec27e84ab0506 0x233e157820905ba 0x232a468c4a509f1))) (q (q (w 0x232e2d285d70bb2 0xd0a469c3d70b61 0x1c3c27148d58302 0x23662ed85b091af) (w 0x1d2a46dc2af05bd 0x61c24948dd8e9a 0x147426748df88b6 0x238e083841c91c3)) (q (w 0xadc472c10705bd 0x1d2e463874a91cf 0x237438d48c78c22 0x23ae44e871c91d3) (w 0x1bda476c3d70839 0x23c639f88ef8e82 0x10cc2df48f38926 0x16dc265840691eb))))) (q (q (q (q (w 0x1bf637f86fc8997 0x23e624988f78d72 0xd0a47dc42d080d 0x145c2dd48fd913e) (w 0x2406216840491ff 0x11ea481c6bb0685 0x1cec36849058742 0x241e03c838f0ca6)) (q (w 0x1342484c74d0e35 0x237437a490b8b5a 0x243e3a5833e921b 0xcea488c5170b71) (w 0x1db400e4913918e 0x1cdc38348139026 0x24561ed80b28e0f 0x21a48bc0d90039))) (q (q (w 0x7248cc77b109e 0x1cec349483b9076 0x246e43c86b28d27 0x1264477c8ef0dbd) (w 0x19ce39d8672923b 0x101a48fc49d105d 0x245e2d584a9122e 0x1012490c4610299)) (q (w 0x1d04382492387b2 0x12fc493c71d124b 0x1c8c34b49298b1a 0x1a0632486808d2f) (w 0x21a495c6450d41 0x9d613a892d82d2 0x1262497c6ff0e8d 0x221c25e49318dee)))) (q (q (q (w 0x1a9416449338592 0x80c15c82e0926b 0x24e63918744926f 0x17ba49dc5990bdd) (w 0x178417c493d8b96 0x25062ea8604927f 0xb324a1c32f05bd 0x251e1a189459236)) (q (w 0x133a33dc7410cf5 0x129426649498ac6 0x253648d83429297 0x21a4a7c8bb07d9) (w 0x24243874951840e 0x242622c84988e1f 0x254e2eb85d90745 0x9224aac5ab0809))) (q (q (w 0x92612c825d0a4a 0x162a12cc32b05bd 0x18fc36b49578ade 0x101231fc667071e) (w 0x19fa333c47507ae 0x1b441c7467f8c8e 0x2566493858c8da3 0x17ba4adc56f0b09)) (q (w 0x1cdc370495d8b36 0x8da4afc7430dc3 0xb1213bc28104ee 0x258e25e8961910e) (w 0x25962ca859b0c25 0x18524b3c5d105e1 0x138a30ac6170b1e 0xfb230bc49d0b66)))))) (q (q (q (q (q (w 0x32421482c70b42 0x5bc223848892d3 0x111e2e285ec82df 0x18ca4b5c29d0b19) (w 0xa9c162496d8e76 0x18c4367838e92df 0x1b3e07484068c63 0x133a4b8c5330b61)) (q (w 0x22f4353497383ae 0x25d60d982c4917b 0x13424bbc1770679 0xe8a4bcc1e906d2) (w 0x100c2eb85d906c6 0x1ce432e497b8b4e 0x197600480d30c5e 0x25f628e81e90469))) (q (q (w 0xc9c32b87190d59 0x3c0fb46ad80f2 0x32416641f383e6 0x63447e85ec83ef) (w 0xf640b5814092ff 0x244a0b5c5b105f2 0x17b2489c59b0b2a 0x1cfc4c0c4bb0b2e)) (q (w 0x146c3e347058e0a 0x12740e681c70fe6 0x1cfe28084b9097e 0xe024c1c10705c1) (w 0xd41b549858a2a 0x8d426784d1076e 0x262615782e0930f 0x261e4bc81e9130d)))) (q (q (q (w 0x25ce252851912e5 0x24424c5c2a71161 0x165c25d498d8862 0x1d0c384898f8be6) (w 0x1a7c35086430c8a 0x1a7e446866a8c87 0x1b524c8c6ff0cdd 0x134a31cc38f0c72)) (q (w 0x80c16e46d586c6 0x26562b084ce9327 0x133a4cbc0c907d9 0xa042bf49998a32) (w 0x1fda4cdc4fb09ee 0x15842b3886d115e 0xa9c425885f12a6 0x26762ed85d51042))) (q (q (w 0x33c4cfc30d0f89 0x268e0c383429343 0x10a44d2c05d023d 0xc344d187c4934f) (w 0xb1c34e86410d66 0x1fdc41982991342 0x133c28e87df037e 0x208415385a50366)) (q (w 0x26862ea880d0bb6 0x26924d4c35507e1 0xc5c16e49a58306 0x26ae10f81f90676) (w 0x16ea4d6c51d0b75 0xa641a149af8bf2 0x26ce0fc82dc9363 0x26bc28082991355))))) (q (q (q (q (w 0x14744d749ab8b52 0x20cc2ea89ab0fbe 0x1a74320868b0d66 0x176c41082a7058a) (w 0x19064d085d5101a 0x116c34ec35b07e1 0x1a724d0c5bd0846 0x2684436469d884a)) (q (w 0x1a8c32386e50c82 0x208440682a7058e 0xfb24d0c5d50bb6 0xd6c4d5c4bd0b3a) (w 0x16ec2118501136b 0x1b9435086450e12 0xa9c16386a30c8e 0xc343fb85bd039a))) (q (q (w 0x190443689a10f8a 0x17542ed8821101a 0x1fdc2a5873e8c8f 0x1914384835b0b76) (w 0x1fdc0e682c50d42 0x191c06787c5061a 0x2034320886d054e 0x19062ea85db1042)) (q (w 0x33c323c45b0d39 0x268621885be8e7f 0x462320c5f90c81 0xb7a4dbc427031a) (w 0x143c25f49b9862e 0x191438489bb86b6 0x21b43fb86a1039a 0x14e42b08567133a)))) (q (q (q (w 0x212c42f89530c82 0x238a320c5d5101a 0x1ea428d83750b4e 0x20cc17382e90fbe) (w 0x217c3c5884b0b7e 0x254e2ea880d0c82 0x175c2ea85a51335 0x254e21889529337)) (q (w 0x1ea44cec2e91065 0x1754406864112a6 0x152c18487f68c83 0x14041ad8641097e) (w 0x127425c49538baa 0x146c438854b137b 0xc243fb81c30fbe 0xd6c32085d512a6))) (q (q (w 0xc2c3e249538a02 0x26fe21183f108b6 0x30c4e0c4310f51 0x1b8c4df830b0f8a) (w 0x17544a987090c8a 0x254e2de835b0c82 0x1b7a4dfc9250d15 0x1c8c33646df917e)) (q (w 0x89c08f88bf8d1e 0x63414c82ed00ba 0x271648e869c9387 0xe3a4a9c5f912a5) (w 0x254c4d746d38da6 0x26be44686c692a7 0x271e0c683830682 0xd04446c88d0d19))))))) (q (q (q (q (q (q (w 0x23dc24c49c9844e 0x116c4e6c3431397 0x108c18587c5030e 0x14743ef82990b7a) (w 0x254c43686410b76 0xbb44e046418baa 0x16f428e87df0c82 0x17544a9886d0b76)) (q (w 0x2692320c5d51066 0x1cdc34649538186 0x223644682268d1b 0xb7a320c5f90c81) (w 0x29c44a82e104fe 0xb7244ac5a9002e 0x1aec19f49cf8412 0x1916322868e93a3))) (q (q (w 0x10124e9c8870595 0x127427049d58866 0x276621685b893af 0x1b124edc8c1023d) (w 0x10b420149dd90f2 0x219c2eb88830b4e 0x1754425885f0c82 0x278607e82de93bf)) (q (w 0x16f2329c65300f1 0x169c4ef890107fe 0x212c32088671106 0x277e2ea885f0bae) (w 0x25ea324c6490ce1 0x219c44188cb0b6e 0x217c2eb884b0c82 0x277a338c9df0baa)))) (q (q (q (w 0x1cdc33548838bf2 0x232e2a385ec8cd7 0x2692337c92f0cdd 0x10ac24c497b8856) (w 0x1c2649c8708934b 0x60c24c49398bd6 0x279628e84d093c7 0x16324f3c54710d9)) (q (w 0x27ae2f689e991d6 0xfaa4f3c51d13cd 0x27be2f989ed92be 0x7dc347c92b0d1d) (w 0x27c62d083ea9257 0x1741c149f38592 0x26f61ad89bc93eb 0xfaa4fbc2e90599))) (q (q (w 0x11641f549f98b32 0x27f638484ba93f7 0x27fe2cd859f0be6 0x101a500c6f90931) (w 0x24b2501c2d30b5e 0x24b617082df04fe 0x281608f88c1058d 0xd0a382c7410e09)) (q (w 0x281e08e87418d3e 0x28260e38511044d 0x282e21380c91409 0xe3a506c3d7080d) (w 0x11842f7438f8dae 0x22ec1f546d78b96 0x1222508c2c7141f 0x284e20e841f07ba))))) (q (q (q (q (w 0xb7250ac4ad0b61 0x285e10484f90c3a 0x286639c862f0011 0x6c250dc5c50c25) (w 0x7a42674a1d8496 0x3f423e841a943f 0x288e3b680869443 0x28962ca85931421)) (q (w 0xfa2513c4a509ed 0x17d2514c5ef0b32 0x21a372c6e5125e 0x15f2497c32d065e) (w 0x16a429982dd0412 0x14ce31386250796 0x28ae0e681bf0fb1 0xc5c516c0fd05c5))) (q (q (w 0x49e0808126945f 0xb7c16e810312a1 0xf2c1e384fc9463 0x16741f284bc9467) (w 0x28de1aa84d4946b 0x1fc246bc74d11ad 0x1c6432b4a39838e 0x1c662e285ee8caf)) (q (w 0x188a51dc5690b15 0x15bc40e4a3d8af2 0x29060f184d4947f 0x1e8a521ca3507d1) (w 0x288a522c78f038e 0x12c16d4a23902e 0x21c15b82db8092 0x41c20f4a239446)))) (q (q (q (w 0x27b64f685ee948f 0x189410385a905b9 0x27c41634a498a66 0x292e08582de93e3) (w 0x17ba526c47d0831 0x2fc4454a4f8e86 0x294e09c82f494a3 0x1a0a45ac74d1169)) (q (w 0x240e8862f0e72 0x295608482de8c5f 0x6c252bc59f0975 0x25c13a4a598952) (w 0x9d63a686a6812f 0x18a2353c6bd0d51 0x15a427146a988fa 0x297602f823094b7))) (q (q (w 0x18d2319c6330011 0x297e15582a9038a 0x1982530c5e10c51 0x1e2330c00912da) (w 0x27e42f746578cae 0x298e0f1881a92db 0xdd20b7c3c902dd 0xd4c2584375869e)) (q (w 0x223e1a9888e8963 0xdba2bfc3cb0afd 0xd341b6436f869a 0x12261e4848886db) (w 0x83a2bec3cb0af9 0xf141e6420f8096 0x1960238064878b 0xdaa033c04700cd)))))) (q (q (q (q (q (w 0xcac530436b869a 0x3fe02080fe879b 0x120a022c04506e5 0xd241ea43738782) (w 0x7fe02181fe87ab 0x245a021c0430401 0x10944a9420186a6 0x245e00889868907)) (q (w 0x270a44ac0191129 0x18f400449538a2a 0x2631d80088c7b 0x1e231dc65500f1) (w 0x196403c46518ca2 0xec636c83b080f3 0x10fa1eac6db07a9 0x1c5c295443f8dd2))) (q (q (w 0x195639585a28a57 0x168a32cc72f0b45 0x1cc42da45a38e5a 0x16d639985b48db3) (w 0x14aa21fc74d087d 0x1c8c364452b8e9a 0x1b6e39187128d93 0xec2374c7230e41)) (q (w 0x1bfc36543b18e46 0x1b1e39b86c68d97 0x1a6232ac7370ca9 0x1af434846998d7a) (w 0x194639c86508d23 0x18ca326c73b0c99 0x1cec36846338e76 0x1afe39a86be8d7b)))) (q (q (q (w 0x198a32fc7350cbd 0x1cd434246638e6a 0x1a2639a86888d0b 0x16d21eac73507a9) (w 0x1bc400445b58e6a 0x1e637880788013 0x7231ec6af0c79 0xd3400e435386a6)) (q (w 0xe4e1c9801c869b 0x721a8c3510039 0xe7400e434f869e 0x1abe41b801c873b) (w 0x72368c7e90039 0x212c00e46f18fa2 0x1c4e41f801c8dff 0x7238bc7b70039))) (q (q (w 0x1ffc00e47219086 0x1cae412801c8e47 0x72396c79b0039 0x641d1401d908e) (w 0x4600883a28033 0xe8a00dc01b0745 0xd1c02243a38ee6 0x1ddc3574045877e)) (q (w 0xdd61e383748d5f 0xe8a1a7c04d069d 0x1d9436843a38eee 0x1bc63b086f08da3) (w 0x1c4a37fc78b0dfd 0x1d7438b47138efe 0x1c863c187208e2f 0x1c8a397c77b1075))))) (q (q (q (q (w 0x1dc439547238ed2 0x1cb63ac872c8e57 0x225200ec7870039 0x10ac4a947318026) (w 0x1b4c2a981d08e67 0x1a0e50c86350d06 0x1cba39ac34d0811 0x71c3df47378032)) (q (w 0x151c3ec47398f56 0x26602f80988e77 0x1d3615482ab0c69 0x1d7615b832b127d) (w 0x8c23b2c4a70b61 0xca404380630542 0x80c17082dd0206 0x14da081c2b703a6))) (q (q (w 0x1bca29bc5790956 0x14f448347738cb6 0x169c202477f851a 0x11840c381488f37) (w 0x1f460e182268f6f 0xdaa3f4c69f023d 0x1ffe26884cf076e 0x20de28b8825894a)) (q (w 0x11241dc2930b19 0x1c7a360c3bf0d82 0x280241fc58d0d1a 0x60c4bd88438cd6) (w 0x222a423c0c308b6 0x189211fc23f047a 0x1cda425c31708fa 0x10ac4c247378036)))) (q (q (q (w 0x6438b489580ba 0x64409493f8036 0xa3c19d49538036 0xf9e1f38498930f) (w 0x14544d389c38706 0x1b42500c42700ba 0x280250cc0190036 0x1bf45004a61831a)) (q (w 0x1a541234a018d8e 0x26bc1c140098012 0xa6428a89c694cb 0x152c4dd4a6780ba) (w 0x29ae06482c694d3 0x29b635988791161 0x29c63c88a6f930e 0x6c00c80110e55))) (q (q (w 0x64008872294e7 0x18ac4194a758036 0x27764ee838294ef 0xf4c1f54a798592) (w 0x28660088a1894f7 0x29f602e8515044d 0x29fe02b818b023d 0x2a0623f8481120d)) (q (w 0x2a024a9c01112a5 0x144c4da4a8388ae 0x2a16363871e936b 0x2a1e2d9856f0c21) (w 0x2a261aa837106f5 0x14e42b484cd09ee 0x1b24374858d0b16 0x7c42674a8b894a)))))))) (q (q (q (q (q (q (q (w 0x15fc1ef83510a5a 0x13dc2d8820b041a 0x18ac157899b09f6 0x16c2106c517094a) (w 0x103e207899b8bf2 0x129428b85bf041a 0x272e4e5833e951b 0xc2c3c6845b030e)) (q (w 0x2a4614c8a8f884a 0x1ba42c54a938f2e 0x142c5438751152b 0x1e5c14c87a90ade) (w 0x1ea418e8a92952f 0x2a4e3ca862b0f2e 0x152c54cc3090f21 0x2a760e18a989537))) (q (q (w 0x26ea54cc2911531 0x2a6c54e858d124e 0x174418e8a969537 0x1bf424c4a978c0e) (w 0x116c0c38a9d8e4a 0xc2c29c878d0b1a 0x108c54b86410c0a 0x2a6c3d188ff0f4a)) (q (w 0x1e5c2dd85010b7a 0x1e4c54987931532 0x145c4a44a938f2a 0x6cc5228949894a) (w 0x21e4543896f0f4a 0x29c435886b311ba 0x174418e82990676 0x18ac3cb87a905ce)))) (q (q (q (w 0x7145284a97854e 0xc6418d818f036e 0xcec1a1896f114a 0x145454586b70d42) (w 0x1e6448885170846 0xa64173879d0eae 0x1d2e3a58a8694a3 0x2a662e8831d0676)) (q (w 0x1c9c54dc5690b0d 0x262c18b86a50c46 0x14e42b1879114e2 0x2a643d486410c0a) (w 0xa9c52887a50a16 0x2a6a4c5c29905ce 0x190430286230a72 0xcec18b831d0f52))) (q (q (w 0x1a8443c86e90d66 0x1e8c522851112de 0xb9c54b82991316 0x113422b838e9317) (w 0xa442a5892894a3 0x262e4c587969253 0x29c605f80d110fd 0x262e3ca898b1525)) (q (w 0x13dc27d82810afd 0x2a5e176833a9527 0x1b1c33582ed14c1 0x298635c86fd0d6a) (w 0x63453082ed0685 0x17445434a9b8532 0xa645308a96953f 0x129428b84ce94c3))))) (q (q (q (q (w 0x2a8e13f820e9543 0x262a552c2df05c2 0x20a45464aa79536 0x1f923b8c2af0ee2) (w 0x20b41ad89290612 0x20b23b8c5150ee2 0x17fc3f28aa10386 0x1dc63b881b30612)) (q (w 0x109c061845b07d5 0x1cac0848aa4951b 0x2a9615781dd03e2 0x162a554c6fd0e49) (w 0x2aae0c1845b153a 0xc2c3f287b30522 0x15bc28584270612 0x1062556ca77105e))) (q (q (w 0x161a557c10b0912 0x1dc45564ab1924e 0x1dc64c58aa70ff6 0x1c7c39286491401) (w 0x83a500c58b0e4e 0x2ab6170827f0342 0x15f2559c18d0685 0x3f408d4ab58a5a)) (q (w 0x7e416982e1016a 0xabc11382250366 0x2ae60e184ba956f 0x15842ad880314e9) (w 0x2aee14c8ab294eb 0x17455b4abd85da 0x2afe35a866b0d1a 0xebc07f85230c7d)))) (q (q (q (w 0x162c0518131026a 0x5240a681170b1a 0x1bec34086490dd2 0x116c02e84990e02) (w 0x209c41184230306 0x192455b41318186 0x4c4407463f8d22 0xc2c3f287b30522)) (q (w 0xc242de85bb0a02 0x2a9c3fd8aa71316 0x249436241318ee2 0x127428384ba8ee3) (w 0x21e43598ab2954f 0x71c3994ac1914a 0x18ea561c0c90e67 0x251a562c31f0642))) (q (q (w 0x2b263f18ac7837e 0x116c26a88811351 0xd0c3d881b30d66 0x206c2b1830d128e) (w 0x63456484271586 0x26a617580c90532 0x145c40e856f1401 0x1ccc40d4ac38a02)) (q (w 0x32417589a91586 0x2b04410818d0532 0x18ac06482eb0532 0x1ba428589568e67) (w 0x145454549a98d42 0xb1c35089a9105e 0x26a61538a7705d6 0xbac18688470f65)))))) (q (q (q (q (q (w 0x3244d44847884e 0x17450449a9884e 0x71c16486a10c8a 0xbac4d48ac3905a) (w 0x28b24d4c2a70192 0x89408d831703f2 0x23743488649150e 0x15bc2c5871b0e4e)) (q (w 0x140428b882f00ba 0x32417589a91586 0xa9c53b85d1084e 0xa4442387e49353) (w 0x2abc20e49a99352 0x1ccc4d4880e945b 0x26a648d833c8e67 0x2abe18e88a5031a))) (q (q (w 0x22ca561c94d1149 0x158c30289470b4a 0x29f2459cac31592 0x1a3c1134ac9837e) (w 0x2b2e3f181bf03ee 0x324175818d1165 0x251a399c2990e66 0x634561881b038e)) (q (w 0xa6406482eb0e66 0x3241758ac08e67 0x1d044d348b38532 0x2b2c18687b10302) (w 0x32417588b300ba 0x46a3a0c5010532 0x1cca459c041007e 0x6fc51c47338e82)))) (q (q (q (w 0x24fe008893e8e83 0x26a6452831d1351 0x23060fb88c1134d 0x29ca51cc45b07e1) (w 0x191453e4a739052 0x21e41664acb8d42 0x3241758a7d0d16 0x2b340df87e4959b)) (q (w 0x2b3414887e4959b 0x1cce4c58733108e 0x1b412086310c95 0x265a318c25d04b6) (w 0x1a9445382c90b42 0x211e25e870d0e16 0x2ada098c7330261 0x1a3402e85150856))) (q (q (w 0xa641a086b50cd6 0x219c176818d063a 0xd0a399c62b1056 0x1ef41768181157e) (w 0x140418582911056 0x1fbc2de84230b76 0x20643d087330612 0x25264a488608e67)) (q (w 0x1ef406081811585 0x1adc559498b861a 0x6fc53e82eb0c8a 0xbac14c898b0fde) (w 0xc5c2b486229317 0x262e4c58804957f 0xb1239bc0110e6d 0x262c3d04acd9236))))) (q (q (q (q (w 0x4c4399882b1032 0x1cce47485868263 0xfaa474c3250c25 0x12ea4c5c3d1089a) (w 0x183a567c53b093e 0x1632568c56f0b66 0xa645604ad38a2a 0x2b562a587f49583)) (q (w 0x1742148515156d 0xcec35a866b0d1a 0x2b6654d883095af 0x219256dcaa90b15) (w 0x4c609887a715b2 0x277c47f856f0fb5 0x14e42a586050fb2 0x1f7a56cc58d0b16))) (q (q (w 0x2b76174862b155e 0x125c3ef86411095 0x1bf40c689a9067a 0x229443c86b30d46) (w 0x2a7a56fc2e90192 0x10a456f4ae1863a 0x2b7606487cd15ba 0x1e3a56fc31d0c25)) (q (w 0x1b4a56ec7d715ba 0x12043604ae38a92 0xdec24b829d051a 0x1b2437b8ae1067e) (w 0x1b8c44088dd0d76 0x143c1f686dd0dce 0x103a572c31d06b6 0x1f543b0820d094a)))) (q (q (q (w 0x7b426a420d855e 0xa4c1aa85390f8e 0x1ba419f83ed0b0a 0x1d3c3a886bb1102) (w 0x1424570856f0eaa 0x2b943ec820d0fb6 0x18ac3ef831d0ebe 0x1b02106c5b70f9a)) (q (w 0xdec137815f00b2 0xbcc30986110706 0x9d446e86c712ce 0x16842e886b10d6a) (w 0xc243e3415f8b26 0x57c137c33f0526 0xc74213818d0ebe 0x2a0a0afc50f06b6))) (q (q (w 0x103e14e828d0a4a 0x259c34e84b9092e 0x220449286fd067e 0x1d3c3a986bb0d4e) (w 0x143c0af8ae10eaa 0x1f3c3af87d306b6 0x168418e8427031a 0x12944cd415f8b3a)) (q (w 0x103c2c24a83855e 0xcfc4b384970932 0x1aec35386fd0dd2 0x15bc3aa87530ea2) (w 0x2a0c3ed850915c2 0xf3c2d0815f0fb2 0x1f3c3af87d3041a 0x1f7c0c68427063a))))))) (q (q (q (q (q (q (w 0x1eaa106c7cd0c56 0x259e061840f8616 0x2b843aa86bb04dd 0x9be18e85170fb6) (w 0x9bc3ec815f15c9 0x259c3af820d0b7e 0x18ac3ef818d084e 0x2b620afc7cb0f9a)) (q (w 0x1eac149845b153a 0x634184830b0f8e 0x108c28087d70f1e 0x2b743e485bd0b76) (w 0x1f5c3c7815f0f9a 0x57e3e58add0f92 0x13e2106c0c91351 0x57c3ee426f8ad2))) (q (q (w 0xd7c35e41318262 0x18420afcacf097e 0xc8e2e883230ae6 0x6e42508a351169) (w 0x174424088e892cf 0xd241a588b491d3 0x198633080fe9507 0x11fc21f4a9d87a6)) (q (w 0xcea21fc3d1089a 0xcf256cc2890632 0x124256ec17b0636 0xf0424b4ae588ae) (w 0xd441a985b095cf 0xc2418587ac95d3 0x2bb61e1858a95d7 0x124a577c30b0f65)))) (q (q (q (w 0xc744c34af1889a 0x2bd6185878c95e7 0x2bde06d80ed0e59 0x87a57cc1870679) (w 0x12ea57dc1f90366 0xa643f241b98372 0xa9c5354afd8522 0x175c2ec8a7295ff)) (q (w 0x1cde42787369603 0xc74581c2990675 0x2c1e0c6833c960b 0x72584c47d0c25) (w 0x216c00d80110032 0xf4c05d83ec9617 0x14ec25b838f0c7a 0x152435e4b0d8a92))) (q (q (w 0x8920afcacf02be 0x89a0ccc2270332 0x134a029c0530392 0x62431d4acf8952) (w 0x20f43be8906961f 0x12840dc4b1190a2 0x2c4e1e185848373 0x2c561a4834507d1)) (q (w 0xd0a58bc3c10921 0xfa258cc2970312 0x6dc3194b1b87a2 0x194a58fc653163b) (w 0xc7c19d4b218d26 0xf4c5294b238512 0x1ed44834a538b42 0x128431a4b258eb6))))) (q (q (q (q (w 0x127c25c4b278da6 0x2cae0aa82f29653 0x1cba596c5cb116d 0xcf2597c0ed01b6) (w 0x2ae2595c31b1656 0x1b841f44b31893e 0x1b841f84b338e86 0x4d421f4b358e86)) (q (w 0x172c14c897e887f 0x228622c88a0966f 0x2cda59cc42713f5 0x1b1c3a14b3785da) (w 0x2cee22c85eb0706 0x2cf621481831211 0x2cfe213818b1211 0x2cf659688f11679))) (q (q (w 0xb4a46ac29911a9 0x2cd42f54b41855e 0x27aa59ac42708b2 0x17ba5a1c54f0522) (w 0x2cce1e884531666 0xbb40618181134d 0x12e42ce83e8968b 0x2d261ad8513168f)) (q (w 0x24f25a5c5551571 0x72431e4b4d9152 0xf4c51a838f12ce 0x154c2a085a10b26) (w 0x1a745a48b3307d2 0x1b8439e835b0a26 0x11642f787430e0e 0xd5c483463d884a)))) (q (q (q (w 0x259e21283f11316 0x2d040fc81b30439 0x47c07e80b505c2 0x2cda51ac2af023a) (w 0x22a41624b338a8e 0x151c0e38b378bda 0x17b447585849693 0x22143a285ec969f)) (q (w 0x2d4e5a5855516a3 0x161a5aac66b0df1 0x17d25abc44711d6 0x16ac20348fd91fa) (w 0xae415d834c96b3 0x2d7608388ec96b7 0xdb22a1c5431661 0x2cc620184050076))) (q (q (w 0x269e3808649134d 0x21aa5afc2ed1061 0x2d86213851d138a 0x1262556caad11b5) (w 0x2d843ee8b5f134e 0x116c0c184270186 0x4645108492934f 0x1a8c5afc9910dfa)) (q (w 0x30c4e24b618592 0x116c0c1842716c7 0x211e0e3884696cb 0x574037864d0ca5) (w 0x147a0aec149029a 0x253c164464d89ae 0x71c423859f0b3a 0x71458f484785d6)))))) (q (q (q (q (q (w 0x21e44408968929f 0x9e40d4824e92d3 0x2c7e335811e849f 0x251c1a180250fd1) (w 0x10b446147e9818a 0xcf448d8afe96cf 0x227c2f64b6985d2 0xa4c2a7833f16d7)) (q (w 0x2dbe37486b696db 0x2dce19f8b718b1a 0x282a5bac2930a9e 0x4ba505c18d05d2) (w 0x5fc19e4b7782ee 0x2dee32a874296f3 0x10125bec3690699 0x22341a14b7f8b5e))) (q (q (w 0x2e0625284fa911b 0x280c15a82b316f9 0x15844a94b7d85a6 0xd0a5c1c8170ab6) (w 0xa6453e4b8596de 0x1b2437d4b8785da 0x299e2158a669713 0x16f25c5c62b0b79)) (q (w 0x2aa42c64b8d8c02 0x7544094aa98932 0x2a8c46d4b8f83ca 0x2e4631586229547) (w 0x15a42b788210c82 0x6345308a01062e 0x2e4e285829905da 0x16c25cac1830231)))) (q (q (q (w 0x2540324b978baa 0x20625ccc233046a 0x108c2df4b9b885a 0xd043068496973b) (w 0x1ba435a86f90b16 0x145408f866d0cd6 0x2e7e0c6829900ba 0x2c7e35a805d163d)) (q (w 0x116c21281871551 0x10ac1768b9e9553 0x2e8623e8b66973f 0x6041f586df0231) (w 0x211e06488468dbf 0x29f25d1c87914d5 0x10cc3ca4ba58522 0x3407d4ba79032))) (q (q (w 0x22443ca40f981f2 0x1c3e38784e081f7 0x63414c8b850b19 0x3ec5d4c80f05da) (w 0x71c06082cc9757 0xc2418687f90f62 0x26125d6c54b0fc6 0x1742c5822509ba)) (q (w 0x2ebe28b881d0856 0x8944c284dd1039 0x108c02e858b1516 0x2eb440d8baf0b72) (w 0x1adc43c868d0d8e 0xa641a186b30d6a 0x203c176818d1756 0xa640c682ed170a))))) (q (q (q (q (w 0x22041f544dd901e 0x145426e80fa9757 0x2eb62a5858689bb 0xd0c5d8c91b058d) (w 0x162a5d9c187019e 0x11f43104bb58a2a 0x125c47b8340976f 0x188c23e83171773)) (q (w 0x1c3c2c54bbb8c42 0x2efe5c2880e977b 0x2efc2c685010b75 0x2f06407818d05d2) (w 0x140428d8a3f0b15 0x14e430289df0b76 0x1bf424c844b1782 0xba45df83430d72))) (q (q (w 0x1f2c407818d0856 0x146c2dd4a3f89ba 0x3ee51f80fa977f 0x125c4e8c9d10e01) (w 0x1884311847d062e 0x15a42b7882113be 0x16f42118bbf103a 0x1e540c684dd0f96)) (q (w 0x1ec251fc80f1122 0x226c40c8aab0616 0x108c4488795147e 0x2efc40e85090b7a) (w 0x13743e580fb0ff2 0x28fe0c3849481f7 0x116c5e0c30d0f61 0xd6c4b486f70932)))) (q (q (q (w 0x108c07d82930fc6 0x16ec28e881b0b7a 0xba40c684dd0f96 0x13762de8b9b101e) (w 0x1f8c26e83090ff1 0x3ee40780fb0526 0x3ec26ec4310f29 0xf41b540fb8b7a)) (q (w 0x113422b8a7086d7 0x2a9e0e38aa694e3 0x162a460c0c91181 0x13cc1714bc3850a) (w 0x1e5440c810716ba 0x2f16211842b084a 0x2d763ca8b5d1031 0x2f1e211842b084a))) (q (q (w 0x10125e4c76d06ea 0xd3c24480e908d6 0x106c15d82b902ea 0x13cc08383d705c2) (w 0x10945e387951032 0x16fc5e48bc50856 0x2f1607d862b0846 0x3a420380350255)) (q (w 0x2f2e25585b09793 0x6cc02782850461 0x1ba425e83830b16 0x1d4c3a889250d96) (w 0x1144c24bcd8e9e 0x2f3e369805b0d7e 0x2f463aa86bb0675 0x13c1c04bd38532))))))))) (q (q (q (q (q (q (q (q (w 0x41c20f812d06e2 0x2a5c1a0879502ee 0x1c9c38f86bb0d8e 0x208430a847d176a) (w 0xdea5eac2990a02 0x2f5e54086c106b2 0x13c40c80e5025d 0x1141bd838106b6)) (q (w 0x24d25edc6c717b3 0x1ad249ac6cd016a 0x18ec35f833b17b6 0x61c0c787950f62) (w 0x20540bb817f031a 0x15cc14c85010ed6 0x2f145e98bd50ade 0x18ac40785bf1042))) (q (q (w 0x2f3c5eb4bdb81f6 0x125c2a484370902 0x1ba437e858d0932 0x1ad435b86b90d8e) (w 0x15cc2b68bdb0682 0x20545e98bd50ade 0x2f14410876b1022 0xa6431585bf0a02)) (q (w 0x1e525e7c80f01f6 0x185454b847d148e 0x1c6c39388dd0d76 0x20741ba856f176a) (w 0xa645e7881b0a2e 0x203c2df88210eda 0x21da5e7c0fb0c56 0x166423e848b16ce)))) (q (q (q (w 0x220454386150682 0x1c9c38e88dd0d76 0x2f4e2b7858b0e36 0xd644ad89270971) (w 0x2a025eac49d0a92 0x15bc54386150b9a 0x2f761eb840297b7 0x124440c8bdf8896)) (q (w 0x2f34540835506b6 0x138c2c281f90a76 0x1d4437e86db0dd2 0xa345ea8bdb0ea6) (w 0x16cc24e8bd3053a 0x20741ba881b0ade 0x2f3c3e5851b0a3a 0x1db43b58811102a))) (q (q (w 0x16fc2808bc51042 0x2f3e07d862b101e 0x1ba424b83370b15 0x2f4e3a987510dfa) (w 0x63c14e8adb092d 0x2b940c68b5c95b7 0x2ed439286fd092e 0x206c28e87cb0532)) (q (w 0x173c56d890717aa 0x20545e9860f0b9a 0xc84280876b1022 0xdd42d9856f063e) (w 0x2ca22e7c76d09ae 0x138c29d8711124a 0x12741ad80891502 0x81c40d808717aa))))) (q (q (q (q (w 0x2e4c0fc87cb0a3a 0x42c2d7879505ba 0x107c20c8819020e 0xdd42e7847d16ce) (w 0x205426b856f0b66 0x205c3b6876b1022 0xc5c2df8501178a 0x20844078bcf063e)) (q (w 0x9122e7c0fb0c56 0x150c29d852b0372 0x194c5eb8693093e 0x9160c783428373) (w 0x1aec49286c70372 0x1c6c393871d0e3e 0x2054304860d176a 0xc7c190876b1022))) (q (q (w 0x2f643d841b98532 0x5dc0c681870f2a 0x1c9436386fd092e 0x146c3e581b90e3e) (w 0x173c40e85171036 0x1afc5e285bf0a02 0x1dac5e78815158a 0x203c07d862b1042)) (q (w 0x203c0c38bc08a57 0x125c48187008a87 0x152c3f185430c13 0x6e414c852b0b1a) (w 0x145c40d851b0f96 0x16fc28085cf103a 0x18ac4108bcf178a 0x1632295c80f01f6)))) (q (q (q (w 0x1ba41138383096e 0x1be437d86910d8e 0x63c02d84970e02 0x1f2c14c81b90a56) (w 0x207428b851b1036 0x14045e288210b9e 0x3ec315880f0b7e 0x14ec571405b979e)) (q (w 0x270c08f41b98d7e 0x1c9432486c70dfa 0x206a295c7270e3e 0x271c35b835b1516) (w 0x15bc306881d0682 0xa7402c852b0b16 0x2e241bd4543831a 0x115c1ab84990b9f))) (q (q (w 0x15cc2b686c11502 0x1b02481c4810ade 0x1ba41bd858b051a 0xa341a049c38d92) (w 0x78c55049c7863e 0x1f2c3f1881b15b7 0xa6414985390a76 0x1b1c38f858b0b0a)) (q (w 0x271c3608a8106f6 0x1adc37d849908ae 0x240c240881d1386 0x1b0640a88110ed6) (w 0x8cc4e1ca630fc5 0x7e414282930a76 0x1c7c271858b0b0a 0x128c36186c7112e)))))) (q (q (q (q (q (w 0x168c1f1811894c7 0x7fc171819f01fa 0x8e20cfc66d03f2 0xa14149853b1386) (w 0x225c38d858b0b0a 0xe0c027819f09c6 0x1734251831714c6 0x115c34486bd17b6)) (q (w 0x271c24c863b0ca6 0x205435b86fb0ea2 0x16cc0c6876b1022 0x57c40d419f8f96) (w 0x1f8c32981b303c6 0xa14149828d0472 0x1ba41c1858b009e 0x1f2c0cf86c9110a))) (q (q (w 0x11fc24086c11726 0x6342db85431206 0x206440784310f2a 0x20845e2805b085a) (w 0x20443b580fb0c56 0x29043f1415f902a 0x162c2c282930a72 0x13842518a80833f)) (q (w 0x225c35d8379138e 0x67c38d87270a56 0x240c2d98b930f96 0x2084407818d0a86) (w 0x20443b580fb0c56 0x206c1ab8355102a 0x7a440945a386b6 0x17405881a50f96)))) (q (q (q (w 0xf74224852b0b62 0x2e0c2fe85f70b0a 0x129426684d10a72 0xd6c40d85a3103a) (w 0x150c481815f06aa 0x10b43ca8819031a 0x204440a847d0862 0x203c31588210ed6)) (q (w 0x3ec02d85b7178a 0xd6c0cf881a8163 0x162c14c87cb06aa 0x207430b881a82bf) (w 0x8e40fc820903c6 0x57c5cd419f846e 0x1f8c0cf804f0706 0xa1414c82930f96))) (q (q (w 0x1b1c37a88970b16 0x125c37d86e90df2 0x10b41ad881882bf 0x12941b8881b06f6) (w 0x206a0cfc4f909fa 0x1f2a295c7f9038e 0x20740cf82091362 0x1b1c0af85690ade)) (q (w 0x125c38086f90d76 0x57c0c684dc82bf 0x203c31588210162 0x3ec02d85b7178a) (w 0xa345e886148163 0xb8a0afc31f0ae6 0xd0427d8317082a 0x125c38086bb0412))))) (q (q (q (q (w 0x57c329818f053a 0x206c252876b102a 0x67e20a84fa82bf 0xc5c104854385c6) (w 0x47c1f3837c8b47 0x1ae433586c70dfa 0xa7402c83410d6a 0x3244fb437d831a)) (q (w 0x2a840d981e70ff2 0x21e437485890a72 0xa344e386b30d6e 0x168c1be8a810ae6) (w 0x1143ca8819031a 0x1afc0af8431085a 0x204440a86d30d7a 0x206c25288210ed6))) (q (q (w 0x78c3f1415f903a 0xdf629c853f1542 0xf9e1a08b6f0b11 0xf9a30bc56315b5) (w 0x10c42d18795031a 0xdf430b87e30526 0x1f2c252815f0ada 0x142428a881b103a)) (q (w 0x203c31588210a1e 0x3ec02d85b7178a 0x11345d3415f8162 0xdf624b8491031a) (w 0x12945c183550999 0xf4440d881d07d2 0x20642878509089a 0xdf437b8881085a)))) (q (q (q (w 0x18ac410843508fe 0x16c2db8bc5101e 0xd021bec0b101f6 0x168c3f186bb0526) (w 0x126425286170e02 0x115c40d881d0f96 0x63428785090a2a 0x10c421687951032)) (q (w 0x16c2db8bc5101e 0xd0202dc0b101f6 0x237435d86150b06 0x5fc24b86f50e02) (w 0x16c0af83210902 0x203c5e280b106fa 0x16e07d862b1042 0x2c601d839506d9))) (q (q (w 0x1b6328864b00d9 0x20640758b8d0815 0x70c494835506b6 0x1e543fc83090fc6) (w 0x206c3e582ed05ce 0x16fc28085170a36 0x13320afc05b101e 0x26221b5caa106d6)) (q (w 0xba43e587f90412 0x1054218879505da 0xbb446787ca86fb 0x137417487f9102e) (w 0x203c0af85b706fa 0x57e02d80fb0c56 0x2aac14983090fc5 0x10c421687951032))))))) (q (q (q (q (q (q (w 0x15bc407830b0f62 0x1424211862b1042 0x57c40e85bf01f6 0x1fe417484dc86fb) (w 0x16c40785bf06fa 0x16bc0ba8a4a86fb 0xf9e20f841d1426 0x2d9c26ec47d092d)) (q (w 0x2aac39288190dfa 0xc2c14987b10b16 0xba43fc83090fc6 0xf9c0838795031a) (w 0x20842b78817178e 0x14043b683750b6e 0x16c0af881d06fa 0x16e40780fb0c56))) (q (q (w 0x2c1a07dc8f7092d 0x57419f415f9762 0x17d43a486bb0d02 0xc1c3d8818708c2) (w 0x71c3fc8b41016a 0x12ec3f181b3005e 0x1dac40a84b91696 0x160e0758a0286fb)) (q (w 0xa6428082ed175d 0x1b1c346851d0f96 0x168e35b86e90d6a 0x12ec30bc7090be9) (w 0x892325cb410366 0x106a328c6911366 0xae440946bf8c3e 0x2f2430f82df0576)))) (q (q (q (w 0x206408383d70836 0x1e54211862d084a 0x275a360c05b0856 0x1dae28185b30ade) (w 0x11843fc83070f61 0x2d2c2fa81c70fc6 0x1c74492889d0976 0x165c40782990b1a)) (q (w 0x204602d881f0a8e 0x204e2f588f10921 0x151c14c881113d5 0x145c28d881b0f96) (w 0x2046280805b103e 0x107c2d7861f05bd 0xdd420fc10711c6 0x204402d876d0c5a))) (q (q (w 0x240e21885bf101e 0x26f448486fd0e15 0x112c20149898a8e 0x12e42fa83551363) (w 0x125c37b8925113a 0x206446183d708fa 0x206c2a3849d1312 0x207c3b6851d06ea)) (q (w 0x1db640e850100b6 0x25ac2b8845d06f9 0x151c24e858711fa 0x168c49286e91036) (w 0xa641a186b30d6e 0x20743b687cb05da 0x14042db818d1022 0x207c48187950d82))))) (q (q (q (q (w 0x23c42fa437d80b6 0x206422c89090b47 0x151c0c685bf085a 0x207c48187950d82) (w 0x28da3b6c37d00b6 0x16643f183e903c6 0x17d42f785390a9e 0x1f2c37b8881113a)) (q (w 0x206422c8a9b1212 0x63402d881f085a 0x240c3ca86c10b7e 0xdf63b6881b06fa) (w 0x27aa360c5031379 0x203a3b6c5470a1e 0x2eac37b437d86fa 0x2cd40888b3a9023))) (q (q (w 0x240e2a3835b0a1e 0x47c08e80bb01fd 0x187414183309367 0x13f628d84fc9387) (w 0x8ca4e3c50912b5 0x8da4ebc51d03c6 0xf411a4a03809e 0xe411a4a13806a)) (q (w 0x23c42f74a378062 0xcf4517811c91e3 0x286a517c6bb0c92 0x23cc2f74a6391ba) (w 0xb3452f82c691e7 0x15cc2b6890694bf 0x2b8e2e385ec95b7 0x2b96146877f120e)))) (q (q (q (w 0x162a571c53d15c5 0x87a2b8c50b0ae2 0x16f2594c511038e 0x104c16f4b3b86fa) (w 0x211e1ad884696bb 0x16c40f845907e1 0x16645074b838846 0x3244ae85ef14d6)) (q (w 0x1a9437089f0941f 0x32450787490e86 0x12e42cb85ea941f 0x1b8c37088850e86) (w 0x12cc1f0845910ee 0x21de1ad850f0a8e 0x32443b85991669 0x108c1ad84310f2a))) (q (q (w 0x16c40f85471676 0x2cd64f485f490ef 0xbac5c9c459141d 0x26b43e584310f2a) (w 0x2cec21188771036 0x21de1be805b103e 0x206459dc37d1135 0x295c162487790ee)) (q (w 0x1d3405c82c69737 0x194c31d8633174f 0xb14062874c9757 0x112c20249f793ee) (w 0x6345ba4baf816a 0x8ac4498b8e96eb 0xabc5c180b51682 0x1c2c453835b0b7a)))))) (q (q (q (q (q (w 0x140459d8819137a 0x206c02d881f0a8e 0x2efc40e85bb135a 0x2cee43b87f906fa) (w 0x22425c1c2911669 0x2d458f4b8f86fa 0x1ec45a088d50302 0x203c18381ed05da)) (q (w 0x153c2a387e31036 0x16f4211805b103e 0x1f2c43b87f906fa 0x16e5c787951676) (w 0xdf42dd85011751 0x1f2c5c7879500b6 0x3f4170405b9676 0x91614b824486fb))) (q (q (w 0xfa243bc5170b7d 0x113c3694b1f9102 0x2cee2f785ed0756 0x16fa5c7c5c90bdd) (w 0x1dc41bd4ba98a3a 0x227434547718972 0x2a1c2b787329783 0x163454283828e67)) (q (w 0x2ec0638632978b 0x109c22c8492978f 0x13425e8c18d179f 0x2ebc2f74bd38366) (w 0x2d5408e4baf858e 0x113c22e86bc97b3 0x1dfe2a6877e8d7b 0x2f6e06280b90c65)))) (q (q (q (w 0x220422c893b1671 0x155440d493b913a 0xcc03247e38fc6 0x1cce28187329673) (w 0x2ce611b8b390465 0x17b25f0c6ef06e5 0x24022a2c5c70a8a 0xa1411b490187ae)) (q (w 0x2f960e384be97c7 0x18cc05ec0bd058d 0x2f9e0de81cf0e9a 0x59e09781670255) (w 0x1b4c22ac455171d 0x41c21788ec971f 0x2c9e24f8b2697d3 0x12dc58683d107d9))) (q (q (w 0x2fae2ce84b8961b 0x15042f64bed87da 0x27e42f545418b8e 0x174215811e97df) (w 0xa64173833a97e3 0x2fd628d85be97e7 0xc4a49fc7bb127d 0x233a5fbc62b0656)) (q (w 0xb7420a84fd0c3a 0x82451982af05c2 0x2fe628d85bf177e 0x5c4141805f010d) (w 0x12b417082dd15d2 0x13f427d85a50b5a 0x11c104851b1466 0x20ac2878aaa97f7))))) (q (q (q (q (w 0xb1a5fec82d0f2e 0x2a3440282e90182 0x1e8439f87a297ff 0x18442c98bff0f26) (w 0x1acc46e88791102 0x2ff40c3833f0d62 0x219c39f880c97ff 0x17445ff4c0190da)) (q (w 0xcfc35988811802 0x1eba5fecbfd030e 0x1e343d987bd1416 0xcc119828517fa) (w 0x16c2b4861d122e 0xadc18b84f9069e 0xb8c2d682a50572 0x13c5fd841505c2))) (q (q (w 0x2fe42118bbf0412 0x146c2df8431085a 0x2ff61a784fa97f3 0x2ffe25281e903ae) (w 0x13e420a85ad05c1 0x13f6104851b09fa 0x12ac16e861d0afd 0x1ec1514c018b5a)) (q (w 0xadc1a789c303c2 0x105417082e30572 0x9dc1048c0109f6 0x8245fc8235046e) (w 0x146c2df84fd177e 0x224e15d889297f3 0x15fa5fcc20917f2 0xb840578c0112e2)))) (q (q (q (w 0xaec16e82830c3a 0x15fe174833c815f 0x30024b8c46111e5 0x1e82601cbbf0412) (w 0x8d2602c0cf0182 0x7d204ac233012a 0x211a11ac00d002e 0xd3a423c4290a26)) (q (w 0x1d0c4b64c078572 0x3026351887d114e 0x302e17382eb0f2d 0x302c3e682e90f1d) (w 0x303e2798374981b 0x1d843ea82e107ce 0x4b2608cc0d020e 0x1f5a018c1290062))) (q (q (w 0x238c1a78bc9084a 0x108c2d782b90576 0x303c20f4c13820e 0x2e7460982e11822) (w 0x108c3b08c0d020e 0xae410582e0973b 0x31402a811e9823 0x6341768bf09827)) (q (w 0x66c133888a982b 0xcde0c7833705e2 0x222e1a4834507dd 0x5242f881350efd) (w 0x140c27145f1853a 0x1cf444b877f893a 0x188260cc56f182f 0x1caa60dc3cb0792)))))))) (q (q (q (q (q (q (q (w 0x20a260ec72305d2 0x306260fc80305d2 0x20c260cc5eb0b66 0x26744064c2185d2) (w 0x151c2e28c18933b 0x204640884929833 0x308e24e85030975 0x116430b4c258a8e)) (q (w 0x30a62a387a2984f 0x20aa615c62b0b75 0xdf408b4c2d85d2 0xdf660482ca822f) (w 0x30be15c82bb0e55 0x30c6453874317dd 0x30ce41682930fe1 0x30d641782930fe5))) (q (q (w 0x30de41582930fdd 0x30e63fa862b0fed 0x30e41498a771061 0x30f602782389877) (w 0xcfa61fc4610f19 0x1b941f5474b8e96 0x310606184650dcb 0x310e0538bf711b5)) (q (w 0x1622622c3070fdd 0x151c5ab4c478ad2 0x7540f286fe9893 0x20cc61588309897) (w 0x313e2e5805a989b 0x1cce2e285470e65 0x20460c3845b1021 0x1b9622c82c30dc9)))) (q (q (q (w 0x151c3c88a410f45 0x1842628c5390a9e 0x15de2d9831f0aee 0xc5c16e8a4b12a1) (w 0x2546044818f067e 0x314e40382e91059 0x225c62ac1f90efd 0xc5c38d8c5785ba)) (q (w 0x151c28187330b0e 0x270a399c5b30ade 0x13e416e82e102e2 0xba441749c38412) (w 0x11641be4c599012 0x30b44024c5b8192 0x109c1538c5a985b 0xc740c6833e98b7))) (q (q (w 0x3bc2d5840898bb 0xae44c94c5f92f2 0x17c0f082389327 0x142452d405f8542) (w 0x8242098809079a 0xadc16e82df03f2 0x165c2e5805b0656 0x225c44e85ef0b1e)) (q (w 0x116448486f50dee 0x634405842d185a 0x16fc211862b05d2 0x13540f187e494b7) (w 0x31861aa85390a9e 0x220444e83f117de 0x24244c486f7105a 0x20b24c4c50908b2))))) (q (q (q (q (w 0x1a741f88bef18c2 0x318622c8881113a 0x15f4298c5310b61 0xb7416f82070822) (w 0x178419582b7079a 0x2d3c136865698c7 0xdcc29c86ef13d6 0x27b40d983d109aa)) (q (w 0x318c02d85cb18b6 0xe0c1aa835b105a 0x26240be81130316 0x209c3b784d70a12) (w 0x1bdc248847d0d8a 0x313422c80c918c2 0x26262df84230c0e 0x15ec1718c01033d))) (q (q (w 0x20bc10484fd0c3a 0x16fc2168c2d1312 0xcc11b49898ff6 0x2d4461240338466) (w 0x296c4c442378a8e 0x296e61389bc9313 0xb4a613c5470a06 0x1082626c0b50366)) (q (w 0x236c5fc861f06ea 0x4c05580a701b6 0x216c59e87ba8157 0x250c497891918b7) (w 0x250e157862b11b6 0x42c48c8c5b010d 0x16c189805f1286 0x236a4a1c00b0c56)))) (q (q (q (w 0x316e1958c630826 0x3dc51b82071285 0x250e15782d30156 0x3186103832d05b9) (w 0xa8e11980950545 0x1424149854f13d5 0x1c84368801d0b86 0x12c101872b15d2)) (q (w 0x250c18380ed0546 0x2ac630862b18b6 0x2ae2df82af05a6 0x8245fc83070545) (w 0x250c21680aa9287 0x2ae1578c610b7e 0x1b442e182930ed9 0x1cac574801d0e26))) (q (q (w 0x143c61a89ea9287 0x27aa62dc547046e 0x21a4619854f0a12 0x1082619cc5b0fe2) (w 0x4241ef88db0c3e 0x12c10483751286 0x7940ea82af0c56 0x2dc262dc1df03ce)) (q (w 0xcfc2848c658a96 0x21bc4358c39031a 0x250a61dcc3b1062 0x316c17080490212) (w 0x7540f281e703be 0x2ae31582af0156 0x11842d1c5a30931 0x36c1694c5b8306)))))) (q (q (q (q (q (w 0x24ec37b4c67856a 0x2622634c18d1212 0x187c46140ab8156 0x172c61949899326) (w 0xc5c195805b1876 0x6cc11581df05ba 0x146c28e862b0c0e 0x319c621422b855e)) (q (w 0x313c5b64c339682 0x125c5d087bc96db 0x1d1c37e842b18b6 0x17b43a18707137a) (w 0x31ae0c68c438a8e 0x151c2158c5b0f66 0x31be2158c5a98db 0x31b62a38c6d0f82))) (q (q (w 0x37c07989890e25 0x31b43df8b3d10c2 0xbec183805b0b96 0x218407887be98db) (w 0x10ac2a78c6918b6 0x31c605a882d0fe2 0xd6c3f78b751055 0x8ec178859f0972)) (q (w 0x9d438385ab0362 0x187c39e87430832 0x80c4c985ed062e 0x3b402d89430b96) (w 0xabc31582fd01e2 0x2d0463885471866 0x1ecc63487bc9287 0x2ba4079842b18b6)))) (q (q (q (w 0xc4c5fb85e11326 0x30cc63885471286 0x2d4157862b18da 0x724a1c3751682) (w 0x2dd606f80f31312 0x7461d83171325 0x1f0c633830701da 0x250c5ba8865134e)) (q (w 0x1404315860706ea 0x2d0428d851d0b6e 0x12c170422b8456 0xabc11589438092) (w 0x5460e422b8156 0x202a5bac0130016 0x309c6164bf79842 0x30744c9861f16ce))) (q (q (w 0xdd462c851d18a6 0x2fdc055851b16ea 0xdb2610c62b0456 0x30ce2038405076a) (w 0x30ee1748c5b0f65 0x16c3fd85cb18d5 0x37416f832b1876 0xaec1ed8c33014e)) (q (w 0x10ac2db85011842 0x30b42a38b7506ea 0x314c28d8c59184e 0x2ac28e862b17ee) (w 0x316c3d74c218456 0x185c25c4c3b9876 0x101c20283550896 0x1274635c3d718b7))))) (q (q (q (q (w 0x16dc2808c6d8a8e 0x10ac2a38c3b01de 0x31646138c2d1842 0x18ac5fb8c530a36) (w 0x2ae11580ab0a3a 0x146c3d18c6d0f49 0x8ae28085b70a3a 0x42610cc4f0bd9)) (q (w 0x317c253847308da 0x23324bcc97906d2 0x10b4619422b8456 0x18ac11587a6984f) (w 0x1e4414989ea8457 0x172c26381e318a2 0x24bc02d85b1012a 0x1d6416e832b0c36))) (q (q (w 0x1e5c31587a70f3e 0x10b45d440958a3a 0x317e5d084949877 0x17d419c87470dfa) (w 0x26243964c71966a 0x11843c680dd01de 0x1e8c1ba854718e2 0x14042db851d0a36)) (q (w 0x8ac31587a70eb2 0x8ae46680ab0f2e 0xce43a386fd1211 0x262622c8b350bea) (w 0x28a6440889d1451 0x11f431482d90841 0x15f451486f70922 0x16b4253809518c2)))) (q (q (q (w 0x78c26785a50b56 0x31443c887a306aa 0x262429c854f0a8e 0x1d643d283750a12) (w 0x1e8422c84250f2e 0x2ac31587a70456 0x2d6c2528a16812b 0xdbe1048a1306de)) (q (w 0x1e8c252826f0b11 0x1d143748b350a1e 0xce4484426f8bea 0x17d43a3826f0dfa) (w 0x254104836f18a2 0x116421287970eb2 0x18ac3d3822b0f42 0x30a44c440958156))) (q (q (w 0x109404a85010a3a 0x18ac3d3822b0f42 0x168a04ac0ab0f2e 0xd42055c461030e) (w 0xb4a115c1d503ca 0x9be1ed822b0b5e 0x296c1b7c89b0f41 0x2efc3d285bb0a02)) (q (w 0x2544d687a30a8e 0x15a45db84968b47 0x1c7c2c685850672 0x262638587070dfa) (w 0xdba387c70f0b09 0x16ec2808989137a 0x17543d185bd0846 0x1cfc1b74a138f2e))))))) (q (q (q (q (q (w 0x61c24c86f71102 0xc2418687930f1a 0x152c30287910896 0x16f42118a130a72) (w 0x1e9c3cb85d50f46 0x2efc3d289ad0b46 0xb0c4dd436f812a 0xd6c370870717da)) (q (w 0x1c1c5a345a38a1e 0x17ce2f987430dc2 0x284e024804b05c5 0x152c0e689d31845) (w 0x152c0c68b7293a7 0x1fd45a3c29314b7 0x21944d387c3060e 0x2ede2808317085a))) (q (q (w 0x2edc46d84130a65 0x2fdc41882af18c2 0x2542dd85bd06de 0x1a7408784988a67) (w 0x12e429c86050896 0x1b1c44089250df2 0x2712087c35b0d8a 0x27162ea86050896)) (q (w 0x7345dbc30d0fc9 0x30a63fd87b30596 0x191c1f685a11312 0x1c3438586a5114e) (w 0x44c4e28539137a 0xd6c08783830222 0x316424e842d185a 0x16f421185bb0a02)))) (q (q (q (w 0x11e4302410f8baa 0xe5c29789898616 0xb842d882030962 0x26b42098485081a) (w 0x10b415785d5177e 0x14b44c449c58b7a 0x26262be83970742 0x318421689c50c42)) (q (w 0x16f41b7810f055e 0x43e2ea8095177e 0x189431082831311 0x43c29949898baa) (w 0x10b44e28988821f 0x2efc2de836f18a6 0x2544d6810f10d6 0x14ce17e8c20821f))) (q (q (w 0x27162f0832b0c45 0x318c19582b716b9 0x1db41838c3696bb 0x30b40c683751886) (w 0x240c415877b10c6 0x10b45ae805b0b96 0x16ec2808bbf06de 0x43c04a85bd0846)) (q (w 0x24242e588f08ef7 0x2d74430805b08b2 0x20b40c68423085a 0x16f45df810f0ef6) (w 0x2561b78095135a 0x1d62087cc1f0f3d 0x5c416e436f96ea 0x242c169477b85c2))))) (q (q (q (q (w 0x2d762a08b3a9217 0x12625bac42d0f41 0x13f42df4c1f831e 0x310e15b89ce9843) (w 0x318e1ef81090841 0xdb20b6c16d0661 0xba43d74c71872e 0x262c0dc4c738f66)) (q (w 0xd1c1df804517da 0x1c1c1c1837b0222 0xd6c28786c70dc2 0x60c22d8b62808b) (w 0x10ac2e289028223 0x2f3436d8c548373 0x2cc21a3c49d0ea2 0x2d9c51683950882))) (q (q (w 0x147428d83751207 0x2d8e46683d7085a 0x2f360e6854b1845 0xd4a62ac5af0831) (w 0x100c202803b014e 0x31de15b805a98eb 0x31e617582ed0ff5 0x181c63dc5e90c59)) (q (w 0x31e43e48c7d935a 0x2a1c199858a98ff 0x1bd437d88dd0dd2 0xadc4a84c818ade) (w 0x2b842bb805b1502 0x1c6c39388dd0d76 0x1f84149853f0b16 0x116c22b8c73061a)))) (q (q (q (w 0x15bc64084970932 0x1d9c3fe88010856 0x63440588030ed2 0x23344028c7f0ff6) (w 0x254663c87c90a3a 0x25cc48b80af17f9 0x13f610484fd094a 0x2ea429c895118b2)) (q (w 0x31e43e489ad0a3a 0x26b428e84fc92a3 0xc1402d44fd9752 0x237422d8ae118e6) (w 0x256c640871b0932 0x63421584fd18b2 0x4fc62e805a92e7 0x1bf424b847d0892))) (q (q (w 0x31cc39387250d76 0x1f841498aa90b1a 0x17dc53a856307ba 0x6344a889730bfa) (w 0x10ac63f87fb1016 0x14744668805135a 0x11222fbcc790f92 0x1c9409f86fd09ba)) (q (w 0xa4c554858d18e6 0x29d42b183dd0fc2 0x63421585390bfa 0x2a341828c72827f) (w 0x224c71d1102 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,2150098839976533167854894152990724),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,1134996176338190460),(24,972865490711134341),(25,1044931881915957381),(33,1324114368627269666),(34,127243206105142703967117337),(41,732891939054749633958316810245),(45,1523770),(47,1044930232648343685),(50,83572548509828),(51,92368641532036),(54,1582216129874555527191914881269764),(60,14942214005766452543494),(74,140199075184697),(75,927846538478362758),(76,62870636635070970534658181),(85,563009332955324445),(87,1157556511377244307),(88,125359024021653),(94,11363446580124630360083),(124,954862087519273109),(125,176477925212192),(127,152834129715218),(129,62266579571652625077313670),(135,113811534315577),(136,454911946580533273),(139,693300225323501171774427660296),(147,720660062952120456),(152,8117522257819062173820),(159,23478191434216992192922526706400616310966485155865),(174,25942680003083386629978382538154258800297690316804),(175,19647332217233583619907604),(179,972864940955304072),(181,41542959220268933917647492475379703954),(182,1144019321196232859),(183,17047478427),(204,89464347826477860678557704),(207,8560329705974532456599),(220,4686036000206689345561),(249,1026919682631073957),(251,11363577186163292930073),(255,1324083581899038754),(256,567045152502920110435027959940),(262,314462462050495873444479238169),(263,1035923583082487970),(277,7785341243557791547526),(282,1026919682362613907),(283,563017030543646756),(287,12961311744027297408760744597151334404),(290,1441187618644893713),(292,6085460710890110692861538700902412),(295,128654404575399),(300,140200283357334),(311,7859263334438789087366),(314,3383611),(315,1076487866035806344),(337,8560072971105737162916),(365,12752142471),(401,1720444884563222575),(411,234973840050218156577256988285099744626166611094585348),(419,7768581337599238661663482775797828),(422,887298196832829572),(423,109412279795844),(424,950348591616016516),(425,1022406185653944452),(437,71335183686970745711919308),(438,125358017388676),(439,98966248153145),(441,1576329145188302878),(442,15436669062),(446,309512818362205997277420748820),(455,15053020595190753755202),(457,923326993851793540),(462,986377388634980484),(463,1058434982672908420),(465,128657491853447),(472,15680218901995577704460),(482,1712332),(486,140203706269883),(490,1787978535727161362),(499,1144033066433953942),(519,1139510222801666076),(527,1157565306463895705),(543,124826276897694372537524253),(547,208915733127276),(548,913676220450594246405900410905),(554,208915598630941),(577,10330559518034752675865),(580,139652943790238),(600,1053968771944571042),(613,77682081124419699876339860),(622,193529012486176),(638,129757876101289),(661,8412553066102185599013),(664,1126031314254446770),(665,1711467374740217964),(667,9408965507256858501290),(672,208915598762085),(673,8560329705974532653222),(674,208915598762029),(696,1657381290942783529),(699,14093884496543895527471),(702,131407344877742),(703,11806208975238309609497),(705,7969952814327443783833),(721,127243427466071588481736757),(730,218261514805350),(743,1589827848972582980),(760,2329605747565574088977879397814788366656177673342587928582),(761,2535603290470878943056946906439748),(763,567030944340609315271856259097),(772,3468384238362490699808),(778,1720444884026638398),(779,196271215050844),(791,2028404381750012634529708617285636),(792,27404360062709763976092039114932252269254893764612),(793,14499438098204019703812),(794,14647012050793696116740),(795,25942680000359466078481550488527759928556655788036),(796,14794766178158820032578),(797,14610172612439680614406),(798,309521885785468466657648517126),(799,8782731524110712790393974876741640),(800,139105066270805),(801,93394131737694472273362980),(802,3481897),(803,1531279404347662356),(804,3547417),(805,448179029088805865161474457692),(806,128108406833255),(808,1072113504565080308339834167304),(809,14462598659850004201478),(810,15532708014095745040434),(811,14794640053176776130566),(812,15938536383717355175986),(813,15089787958356128956422),(814,1703885825068828578298268649308164),(815,3252501),(816,19948530537359028045004804),(817,3252503),(819,1139529467276009620),(821,3449113),(823,3121433),(824,139105067114622),(825,3219739),(829,3416349),(831,3514653),(832,3547421),(833,11419197076555677939049360733958707010131013451780),(834,3252517),(836,3252519),(838,3449129),(839,2531625),(840,3547433),(841,3219755),(843,3481901),(844,3547437),(846,1531279404817883156),(847,2629913),(850,3547445),(851,3547451),(852,1148555359906414687),(854,311984466277949301900057903110),(855,113810326306948),(861,3547457),(862,14499703850169486917698),(863,9482774990553039233174),(864,1603340847884836949),(867,3449161),(868,3481929),(869,3514697),(871,7969952822025031721093),(872,774708206148550700),(873,14610298737421724516418),(874,8707894651364686012580),(875,208915598368797),(876,215512735735910),(877,3481959),(879,15287907014046245941536782288240689172),(880,3449173),(882,309517654065484471737508077605),(884,3481969),(888,756693807639068712),(894,3514721),(895,1144003375592931454),(898,15385147566807795408932),(899,3449189),(900,3121509),(903,35667370448773718028861510),(905,1026909785281298532),(907,729668911339962396),(908,208915733127260),(912,1035916984536039526),(913,810737003167514676),(916,37783433399989785114329138),(917,89070240825408),(918,729666712316706840),(919,954852191243370580),(920,9261301445285467283588),(921,6567612916119666204720),(922,544758000333823975430472908932),(923,1053962173800874068),(924,8412471988114417819676),(925,1026913082406707240),(927,1531279404347858973),(928,1026915276597567525),(933,38387896242224961335722016),(934,14647012061241271173124),(942,140200283291802),(946,1126029114828538034),(949,1612358492500041798),(950,68727664844848),(952,32644834507279763644137540),(953,12949965645805820968966),(957,11946737823),(959,13208400242012121243686),(973,1130524467246309524),(987,10478313619556520902676),(1000,732891939054749633958585376776),(1009,8412553061708635938874),(1012,217897094025069719532482011141),(1023,8560320698774942154884),(1032,28413003770751811152224276),(1033,4612235516961863991384),(1042,8560329707623464337540),(1051,1040457422232387716),(1053,1657384043480096813),(1055,163284725334064),(1057,154487558438944),(1059,454910295165706265),(1061,1153061709117382719),(1082,1585315452513681437),(1083,15504023768),(1084,3416373),(1085,208915598770235),(1086,3449141),(1087,2150158270771006118228631549427716),(1088,3416405),(1089,16980598910),(1090,3481957),(1091,2924853),(1092,11400574283493642354724),(1093,1531274456545648660),(1094,257511175282179366483094929416),(1095,1053968771944571045),(1096,2097305),(1097,1360019),(1098,180324604911641),(1099,3383655),(1100,17181614233),(1101,2097365),(1102,3416445),(1103,3121473),(1104,37783433251352853455765529),(1105,1715907196317270048),(1106,1387141124581662740),(1107,3514709),(1108,3121461),(1109,309521886043754398440942379028),(1110,12544673227633303633940),(1111,11363649243757330972717),(1112,11363446580124630491177),(1113,10330573028832560971783),(1114,15237560108916392214578),(1115,1711436586065502237),(1116,990910679572750483),(1117,2793781),(1118,3121467),(1119,2433305),(1120,25691739940860448087474201),(1121,122060287942854),(1122,1950089428534181908),(1123,11843381719552337231934),(1124,1126024166355148978),(1125,208915598884965),(1126,1900757),(1127,76775349875223930735075497),(1128,1071984270167023782),(1129,137454121820338),(1130,11806208971938969395225),(1131,124825944802264998271008806),(1132,1139534964633067698),(1133,12752167062),(1134,3383679),(1135,12986931214640713572381),(1136,1062975421308805284),(1137,118761350283417),(1138,12752142489),(1139,12752216217),(1140,1720444884563222559),(1141,3121521),(1142,118761551610006),(1143,2892117),(1144,194072191909980),(1145,4612235509265148346400),(1146,15571001497),(1147,2892097),(1148,1445707163607171104),(1149,117112082825364),(1150,37782916774043986577195040),(1151,17181761765),(1152,14765695124),(1153,9371972928921044402374),(1154,1135036313546358940),(1155,2150158270771006118235229424582662),(1156,1585335794217426976),(1157,8560320682280187363476),(1158,3137889),(1159,1724914395571945504),(1160,140752992379096),(1161,38387453349228756796334128),(1162,7859114700806403817619),(1163,8560320698772056490117),(1164,954858789118541908),(1165,2629941),(1166,187472907272224),(1167,126450616000576),(1168,10478313601414578995212),(1169,990912329042010260),(1170,3416421),(1171,3023205),(1172,3837377668280366735396),(1173,10957748816541682794521),(1174,7600860287622760759430),(1175,1148531167496110214),(1176,228704593313824),(1177,2109620692288900960889202582781972),(1178,12138628667635245924388),(1179,11342733462),(1180,1607853794636169308),(1181,1878069769794691092),(1182,208915598639163),(1183,1053962173263609884),(1184,1153061709319864540),(1185,1458311),(1186,1445686270268571668),(1187,19647110842791150504640532),(1188,76473081441245588878032980),(1189,1062977070912282820),(1190,1391648022743875616),(1191,12961311729172319095035640455412973574),(1193,8634058124478226317370),(1194,1022438076189417620),(1195,1657394488840871984),(1196,196270074167344),(1197,1657394489109315687),(1198,208915598639155),(1199,3121493),(1200,1607815856854024228),(1201,257522057164172480577295237156),(1202,1720444882952634419),(1203,462801633149612617364626295085708894928902),(1204,15384967400829246414873),(1205,1657384043480096785),(1206,114860497212360430954651668),(1207,1387141124581662756),(1208,4612235509264879452189),(1210,1387199398697934898),(1211,1441240395807178808),(1212,70126147105814232777859205),(1213,10330428905398416384020),(1214,1031417234541576325),(1215,37783433354935644482568217),(1216,114861087508179586827198500),(1217,11946737817),(1218,1477229060987101192),(1219,11806208975238511042601),(1220,77380661434351023514353845),(1221,1531273906991308820),(1222,140752992379033),(1223,940942028867007175288410570788),(1224,3514649),(1225,12752068771),(1226,9335097462319832735908),(1227,102761941677051505598177305),(1228,8707903660214080315556),(1229,1157564207623454898),(1230,1144013269854789657),(1231,1144053405183885340),(1232,1900697),(1233,1441187618644951069),(1234,193520220766233),(1235,9298208420038216753177),(1236,38385793115237226436100116),(1237,7221379649562506678158901750562836),(1238,17181745321),(1239,2695489),(1240,972894631594852445),(1241,5679763010283814620371620072726536),(1242,881516070392496665596560441364),(1243,84627943612281336635768852),(1244,11946606655),(1245,1603340847750488100),(1246,13134568226422474448981),(1247,2924841),(1248,139652540383256),(1249,77682044239945896927051945),(1250,140754603065531),(1251,202318663221351),(1252,2109531549725297279084583215955976),(1253,3394597262068055146528),(1254,3394597262067652493344),(1255,127006345150633),(1256,1589806406750830624),(1257,3800484171886946000916),(1258,990909030103982228),(1259,1031421083302305958),(1260,17181769941),(1261,93392766444406249623814152),(1262,1391669465368264712),(1263,140754468954238),(1264,12752142359),(1265,1585317652275109913),(1266,1031448572636504228),(1267,9371995421074818834541),(1268,209464213700656),(1269,563017030879215664),(1270,37783433282890696774795284),(1271,309521886043754414385807376404),(1272,841892317396766186440625659924),(1273,6896781864114308599321605406228500),(1274,12101532535097787752473),(1275,8052879203663587305158078852440070),(1276,12544339963460102823956),(1277,12544348968460132958228),(1278,14056905430107817787428),(1279,37782916828106975730884644),(1280,272378243850292361337137004569),(1281,1044931881915957257),(1282,217894373831281602579136675848),(1283,217897094025047192737782349832),(1284,89464237146016167670128648),(1285,3136239255646816641032),(1286,118761551593620),(1287,37782326460230224478380057),(1288,227807566732857310913233305620),(1289,1556615),(1290,1126026914529951907),(1291,77682892794679638657220777),(1292,8634058124478226202668),(1293,14093884498194169839678),(1294,68311208692245968312369315),(1295,8707908163813707686021),(1296,118761349439511),(1297,7600914337965651656762),(1298,35968937730808280716320788),(1299,1071984270167023814),(1300,15385147558010628513860),(1301,1026913077574344741),(1302,1144034166616768710),(1303,1072106247689573046910525317128),(1304,62266690274635064800313478),(1305,127558852665510),(1306,49187115366891802420750279395778961416),(1307,1044928033423794309),(1308,12544182333623511523348),(1309,202326179381296),(1310,9445881521098995851454),(1311,1585318752055468061),(1312,8707908163811694452905),(1313,59157542089216054855065195877165727765),(1314,8412471985915394564120),(1315,122060287819929),(1316,1153061707239112873),(1317,12752142495),(1318,118761350283359),(1319,230905831440476),(1320,15053020596840490975298),(1321,52177918776150751335428420210790744092),(1322,12752142483),(1323,13134568226422339821604),(1324,8449410519962276364451),(1325,31435797845051311732924441),(1326,6494015113553259929733),(1327,983017480915924713164960333830),(1328,382841706615480345),(1329,15237582630764162039870),(1330,1445712660896710664),(1331,2509049962088896995353),(1332,1603336998385721380),(1333,11363577186163293044761),(1334,11843061926041078833193),(1335,19647332217233583620071465),(1336,2150165700526935801822623272443910),(1337,128657491853376),(1339,141304223744064),(1340,2109588496780493158522118276808712),(1341,12544200349672429223955),(1342,10920724719606218129433),(1343,84628054252205135909519377),(1344,2576128491666956894692379767996422),(1345,1860053724232704050),(1346,3023177),(1347,1720444884832018494),(1348,1477290092405784664),(1349,128456928663761966028488752),(1350,1531270608053313561),(1351,626452369379933021183431540760),(1352,626452369379933021183431483416),(1353,9371999959316109738182),(1354,233653603729456),(1355,11806208975237974138905),(1356,4685936901221933056048),(1357,46733606592537),(1358,210474894324395006899435651076),(1359,1720444883556614203),(1360,129757876101284),(1361,8486317517809133043862),(1362,8486533697738139541568),(1363,13134568225872584024105),(1364,3984965141016116330525),(1365,33249297358533133565403161),(1366,8486317523306758316182),(1367,38385793115237226436042772),(1368,1607845547359404080),(1369,1441187618644951065),(1370,131407546204334),(1371,49187115366896639304656391275802730504),(1372,107598382910851810972770345),(1373,1441187618644893721),(1374,175926222856217),(1375,1153061709117513791),(1376,19647221536769140758618132),(1377,19647221536769141228437524),(1378,119688341966159519812812806),(1379,160949132024145109882421641236),(1380,89462576925535985947975705),(1381,11400340065522666471449),(1382,1445686270268686372),(1383,1062975419295498403),(1384,1720444884832018526),(1385,202317387661353),(1386,1135001672419745893),(1387,448159986293330453932131295257),(1388,11806208973589243617321),(1389,2576140869556192473976841217114118),(1390,11806208973589243486233),(1391,115457101795695840444555323),(1392,1720444883556638779),(1393,25502392427),(1394,517249968732870609721648218416341248507910),(1395,193519952715808),(1396,9224173766658688598148),(1397,139100367978524),(1398,202317119479856),(1399,139100368142364),(1400,12986931216290182504480),(1401,96718751334931471333171241),(1402,1139510221727825944),(1403,6678451024144356253720),(1404,1441187619047669789),(1405,89466672607154294797762601),(1406,11543126057),(1407,11363577187812761837593),(1408,139105066909760),(1409,1441187619047669801),(1410,11806488200064876871721),(1411,1441187619047669785),(1412,14094316844858177667134),(1413,1135035763589218428),(1414,31058125321383706399000244610833897980857164021764),(1415,980472087565787576298069237766),(1416,564532698138107373520033136656),(1417,202317388120143),(1418,1531274456747122755),(1419,193520221225039),(1420,11806208971938969362449),(1421,12544200351321898524740),(1422,973040820109872077192202076164),(1423,15384998937023700680772),(1424,11031504262140027600902),(1425,11806488200064675471401),(1426,3164318368661698062457567396986896),(1427,2048768509300306193827614299308036),(1428,89464237146016167670128678),(1429,792376530320781444725915140127),(1430,1711436583582261277),(1431,7822234727856383107156),(1432,8412706208291128754380),(1433,4612140917727839985689),(1434,563009334029287472),(1435,37783433354930696478933028),(1436,8560081976655523020944),(1437,119697676230361338299924546),(1438,562996686625153049),(1439,1585335794015608849),(1440,12148048020),(1441,563017030610296873),(1442,10330559522982555000857),(1443,3837377666632240177177),(1444,37783433323405499087339561),(1445,107599010100150317097525289),(1446,169882935853115),(1447,563017031013466216),(1448,196271215165548),(1449,37783433336941040000933929),(1450,2892057),(1451,4686036005156035559472),(1452,1022435876964696212),(1453,108313908920452),(1454,119697676230361337964380226),(1455,8701688573535538023177277134807060),(1456,294038859120779764383804346364305841790996),(1457,139652272300166),(1458,55531041693721),(1459,14899912902),(1460,25692072022796068251238425),(1461,176480005865580),(1462,6862751781111663534112),(1463,3023169),(1464,176478864867376),(1465,3984965130020798726176),(1466,119307212849176),(1467,972861642084778017),(1468,1441187619047669791),(1469,14056968488198980911154),(1470,69218973125743600217522310),(1471,990910679572963476),(1472,1044962122512515238),(1473,4612172464367922946089),(1474,1661864000386105376),(1475,1333101226581327897),(1476,2892105),(1477,17114833112),(1478,16980353240),(1479,980563363679048010365646946333),(1480,1148557009979556030),(1481,4612082381927599218713),(1482,84628054252198538839769108),(1483,1148557008368713906),(1484,8560050449808729768068),(1485,881506399244266231986234236964),(1486,9482383107556200849448),(1487,571992889555623956),(1488,14295810143),(1489,15384967394231975297049),(1490,10920724717956950687769),(1491,8052879203663255250238558894604292),(1492,15369699497),(1493,3434420939639462207996009697555111797843869700),(1494,13577299091390623776813),(1495,63144577316795908696795696862088044594),(1496,1445686270268686356),(1497,25692071995771171750936605),(1498,202317521879081),(1499,139098757529644),(1500,28413003680668822884712480),(1501,5192928283521507944916609143275552),(1502,35667370430758769427791920),(1503,17181761705),(1504,3121449),(1505,202322018680936),(1506,3984965142665585098760),(1507,118780098020886115820675078),(1508,7969952822022146015365),(1509,1126029114962755762),(1510,1603338098971156525),(1511,12987070829527696670745),(1512,12987070829527696941081),(1513,1044961022799544357),(1514,572014334193737805),(1515,245450340818129896449835099580448131451933110403465222),(1516,106690950460167170545598472),(1517,118779396986064519701897222),(1518,120960776315076),(1519,118761551593565),(1520,1801509126556827678),(1521,1044928033423687729),(1522,107598382910851808959569961),(1523,65970911040402277311290003809024319494),(1524,14295810201),(1525,13134568226422340083780),(1526,7221379650771543236786418746949652),(1527,940937193163728710173769506836),(1528,10330428905398617710612),(1529,1441187619047645225),(1530,15503917225),(1531,1135006070465830937),(1532,15503532188),(1533,1040440376916328585),(1535,70126220964827780487618706),(1536,9482702941206479224998),(1537,1076487319769694377),(1538,954846687443263509),(1539,109413420646532),(1540,11400650838089365364756),(1541,83566709350441),(1542,92369177747509),(1543,128106460668038),(1544,15503483030),(1545,84628054252211733449089029),(1546,1261043632543309844),(1547,14056950469402760618022),(1548,4686036001307275001894),(1549,140754603163855),(1550,6641557529948280266777),(1551,1585317652275404817),(1552,130857454854313),(1553,1603340847884836900),(1554,1603350193733672996),(1555,1026937827122905220),(1556,762647535399167639918691450900),(1557,17114833128),(1558,954862082686656537),(1559,12013568064),(1560,1062279495530088269697377804308),(1561,8412688192243149996164),(1562,126455380754481),(1563,116559775957041),(1564,1157519670690938924),(1565,15369674921),(1566,1044931881915940873),(1567,702645113142878232),(1568,37782916756040584928665625),(1569,127006345224361),(1570,954862637341638700),(1571,202326179414064),(1572,4686036005155767099440),(1573,9371761233896812986494),(1574,99517747994645),(1575,12483272827),(1576,70124929422517294576017432),(1577,1026919677798326297),(1578,122060287819955),(1579,124828601439664084158832741),(1580,1035926877187285017),(1581,4381527900319562712592897033412706),(1583,1585384180111081504),(1584,140199679353001),(1585,14899789971),(1586,1445712661768962093),(1587,99516809453715),(1588,4612082381928202969108),(1589,534854477731978012912031408226),(1590,65289853238766847010857061),(1591,68726724730905),(1592,129207918698628),(1593,810733698659090457),(1594,562091276725594271431561240710),(1595,1466426),(1596,98959872040985),(1597,17249058941),(1598,125905423818877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478315,get4 s2478315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f824a8c0350471 0x162c14989738606 0x13f462c856f0892 0x1fec405805b027e) (w 0x170c2cc85c50ba2 0x147446688050bee 0x4fe63c87c9135a 0x14ec2a48a81092d)) (q (w 0x1fec146829d0672 0x1be438f858b0b0a 0x23342b48805008a 0x10ac404851b1842) (w 0x1f243b387fd1002 0x13f609f880718f2 0x81c194c32905b9 0xa3454045f7856e))) (q (q (w 0x16408984970ff6 0x2d8c402835b0706 0x256c2c5853b0a92 0x225c36586fd0e36) (w 0x200421586070e2a 0x1f243b487670ffa 0x15bc09f880718f2 0x11242c54a7589fa)) (q (w 0x16642e68a81051a 0x21c54386150112 0x17dc16e877b062e 0x1fec570805b056e) (w 0xd6c5ea880b068e 0x181c5b188050372 0x1d9c3fe88010856 0x31e43e488030ed2)))) (q (q (q (w 0x15bc53a84e303f2 0x201c27e849d0b66 0x2ffc412413f827e 0x30844d68917015e) (w 0x201c10481b9894a 0x142428788cd1012 0x31e43e4813f0a02 0x316446681b8827f)) (q (w 0x6e41048c588373 0xd1e28485010373 0x2a4c1cb852d06d5 0x30321b5c4a509ee) (w 0x314c09f810d068e 0x94c13243478a1e 0x11262a38b4e84a7 0x256a27ec56f0b8a))) (q (q (w 0x17362a58bcd124e 0x1ec38f8bc31671 0x314c4158331008a 0xa0c466842b021a) (w 0x105417082e3056e 0x9dc60040458ad2 0x2bc02284fb17f6 0x2efc61081b90b7e)) (q (w 0x181c26b851b0412 0x31641a3813f05d2 0x1ee31689ac808b 0x2be2d782d70841) (w 0x314c0dcc50909f9 0x9de1048c7d18b2 0x26ac02a81bd1619 0x3241ad89bd0706))))) (q (q (q (q (w 0x20ac44089250d96 0x1dfc5b187110e2a 0x209c62c85b30ade 0x10ac30388230ede) (w 0x82402581f905d2 0xba4416813f0a1e 0x22b42684055827e 0x13521a3c49b0b3a)) (q (w 0x162c29c828512a2 0x138c44b871b12b6 0x15bc2d981e9068e 0xcc418280f883d3) (w 0xb7c0b781750166 0xaec0848c6307be 0x7e421581e9183a 0x8241ba8203040e))) (q (q (w 0x32428e80450a12 0x181c0258b631056 0x9dc418810d00aa 0x307207cc13f05d2) (w 0x183c50f847d18c6 0x256c24d85970a72 0x225c46e86e909c6 0x147407c86dd0dc6)) (q (w 0x16cc2b7850900aa 0x8241018375008a 0x45a02ac1f90096 0xfb415b83790916) (w 0x166402d84e107d6 0x184430a8a9f0b2e 0x225c46e86491102 0x10ac38d87270e3a)))) (q (q (q (w 0x3e6284856f0b66 0x8cc01981d71839 0x30742d68916822f 0x3e418b899305ba) (w 0x32408b82850b16 0x147446688931056 0x15bc02a813f05d2 0xc3463940558a12)) (q (w 0x1f945b1882b0222 0x314c27e85cd1062 0x10ac303810d06de 0x154284813f05d2) (w 0x2c42014045808a 0x10b41eb8901145a 0x154544840280ab 0x2f5a02ac42d07ae))) (q (q (w 0x12642b685730316 0x1b1c37486fd0b0a 0x1d0c3a287470902 0x17142a385eb1026) (w 0x2322058c50f0856 0x1114261836916b6 0xf5c5b38a2d0806 0x28b207cc8cd085a)) (q (w 0x2d9c07c81118882 0x4fc0228c0c81f3 0x14645c04045821a 0x4fe0f08a5c822f) (w 0xfb20b7c2b705b9 0xbb446a41e986b6 0xd1e2138b9284ef 0x30f21b7c8a90be9)))))) (q (q (q (q (q (w 0x14241bd43ed850a 0x11160498066882b 0xb4a27dcb1f0d89 0x2dda27ec0e703ca) (w 0xb122e6c343009e 0x119436f468f8d1e 0x47445f821c8dbf 0x1da60d4820e8e2b)) (q (w 0xd0c18c818f0c75 0x1341ba47fd8676 0x20960258c0e86eb 0x2862456c81712a5) (w 0x177429b48d58fda 0x25460718af68a6f 0x4fa4a9c0f1165d 0x34398413f8542))) (q (q (w 0x10fe2e9843e8e63 0x15c24adc2ed1631 0x14645ff45718516 0x24b64a1892c9357) (w 0x2c924dec2110261 0xba41064a198f72 0x287e0208a9c841b 0x31d2460c2eb1181)) (q (w 0xf045404a5d8b56 0x1fa617487e894eb 0x31a2540c3c315b5 0x14544944a89884e) (w 0x2a762148aaa9253 0x57a529c59914a5 0x2bbc614415f85d2 0x280628a8a009557)))) (q (q (q (w 0x2b92445c88b12cd 0xba457f4967853a 0x2b9628d8c2095b7 0x2c12081c0150205) (w 0xd2450f4af785ce 0x299e1768a66943f 0x294a494c1c31251 0x79c5524a5387a2)) (q (w 0x1b7e06186de954b 0x1f422f8c5cb0be1 0x74c50e47d18a26 0x72582c2bd095a) (w 0x18d2586c1d903d6 0x179a58cc1c5036e 0x179e574839f073a 0xb740d8827b0661))) (q (q (w 0x113c4834b1f8ef6 0x111c2f78553164b 0x17d22a0c5c50a82 0x298c358455388ba) (w 0x199407f4a63960e 0x22044f94b2f8cae 0x220444e8bee93e7 0x62c02b811c9673)) (q (w 0x2dde1ba842080af 0x24a25c0c0b51201 0x15bc558492986b6 0x10e34380429563) (w 0xfaa343c0bb14f5 0x32c3a64bc38192 0x24161cb89048197 0x21e444e895d058d))))) (q (q (q (q (w 0x46c5ed865297ab 0x163c2f6405780ae 0x3040c0894697af 0x2fbe2a384be97b7) (w 0x2fee2ae85650035 0x2ff628a850f0fb1 0x1b560ed85650da9 0x31225ffc2990f91)) (q (w 0x8145824c0f8ade 0x2c1654a86b6840b 0x1dac56883711499 0x16f23b5c89711ba) (w 0x112c49c4a4d8c5a 0x17144638bf29843 0x22143a18980918f 0x46a614c6a110fa))) (q (q (w 0x1742148225117e 0x21a40e38808844b 0x218406487a2917f 0x2ac65588c229893) (w 0x23f20b0c1610231 0x1c7c2c24c5d88b2 0x26ec2878c698e0e 0x31d63168bbe98e7)) (q (w 0xb72470c1d711c1 0x18ac3104c79835a 0x31fe1e583c910be 0x4ba4acc50f12b1) (w 0x12a44704c818866 0x71c4b08aa691c3 0x221e443896e92c3 0x28ca641c0ed0d5d)))) (q (q (q (w 0xf245b34c858412 0xf246314c87878e 0xf2c5134c89878e 0x3ac5be4a27878e) (w 0x32361e6885e9917 0xf2c2e585c5115a 0xe641cd83c90722 0x32465b3884e991f)) (q (w 0x24e622c89390d81 0x324e2de84310f3d 0x2b400b820f05c9 0x20c17c83050282) (w 0xadc2ed8399010a 0x2b649286c08107 0xb3264ac28f1565 0x4041704c97837e))) (q (q (w 0x289e28b8a269933 0x8c31985730085 0x2ca415482ab1226 0x1a3416282cd1412) (w 0xcec35986b510f2 0xb9c14c88350eea 0x215c5138853038e 0x24fc5ed8c928087)) (q (w 0x10c18e805b060a 0xe641cd839110b6 0x214c0e382e70532 0x27aa021c857144e) (w 0x144402185c50a8e 0xa6442b8a2710a6 0x23458283428087 0x183c21b85ee811b))))))) (q (q (q (q (q (q (w 0x1c6c38e88dd113a 0x234483858b0b8a 0x16cc41a8775077a 0x14f42a68321063e) (w 0x1c9a046c56f16ae 0xa64046858b0ca2 0x10c2b7850b05ce 0xc7402d82b7062e)) (q (w 0x20c3b482dc811b 0x16c15b808d10b6 0x8440428317063a 0xcea041c04309ae) (w 0x236173891314da 0xb9c54c830300b5 0x1fb42d988c710b6 0x20c14c856f011a))) (q (q (w 0x10e443f40438086 0x66c0e2809d0a9a 0xb1c2f685ef15c6 0x227417982f112de) (w 0x1ac4359827510f2 0x1754153885b17e6 0x306c18b88170b86 0x10c42f8627079a)) (q (w 0xef41e483cb05ce 0x2c62021c8350eea 0x20a2041cb3b0172 0xbb441440438086) (w 0x2362de84310f3e 0x151c1f4895f0bd5 0x18fc38043bd86b6 0x189c42f860d092e)))) (q (q (q (w 0x29840c683171402 0x10c43cf851500ba 0x2d9c42785bd0846 0x200c1e383c90796) (w 0x20a414c808d0086 0x2360d9888c8087 0xf245b38929109d 0x189e5138853078e)) (q (w 0x151c31fc5cb13d5 0xc2417d885b102e 0x214c28886270fda 0x189e4148299144e) (w 0x19461e483cb0799 0x217c328863f102d 0x20a414c8547181e 0x18fe31388570a16))) (q (q (w 0x1e7c18b810711b5 0x1d2435d8277067e 0xc1c49f81870dae 0xa641cc839b0722) (w 0x2d0c3f647759052 0x189c42b850b0eea 0xd423bac8170b96 0x7740f8883587b6)) (q (w 0x10cc47a8b7d0996 0x257e23085f4918f 0x231a504c6b3113a 0x15bc64648c781d6) (w 0x17d43a286e90b0e 0x1e7c463884f08ca 0x1fb42a78a0904ee 0x1dd417e82fb127e))))) (q (q (q (q (w 0xe441e5863f10a6 0x1ddc1cc839b0792 0x142c41482990086 0x2a7a31fc62710ae) (w 0x61c3bac31d121e 0xbfc49f885f102e 0x18fc42d830b0c56 0x20a414c862710ae)) (q (w 0x10c1cc839b0722 0xf242188a468c4f 0xbac304463f878e 0x216a304c18d0532) (w 0x2e7a3bbc62b068e 0xbac3bb885f0192 0x213c02186271006 0x1e7c1e383c916ce))) (q (q (w 0xb1a021c8290c7e 0x189e58c874d017e 0x17b2065c0cb0599 0x119c2fa490f8a9e) (w 0x91c17a44678a9a 0x289e2a685f49413 0x28ca2a9c54d0aa5 0x10c3ea82090a36)) (q (w 0x151c03d88529467 0x1f543a7889d0bda 0x217c2e285e90086 0x2ca6519885694db) (w 0x217c2e28a6d150e 0x1ec3ea4b7d8ca2 0x1cf2607c5e90086 0x214c2a3844718ae)))) (q (q (q (w 0x215c2d9856f181e 0xc5c15b885f1466 0x2b82328c65116fa 0x194440b885f14da) (w 0x43e31f810e94db 0xf1c1e489391921 0x194440b85cb0a8e 0x24e61468baa8ca3)) (q (w 0x1e7a4bbc31712ed 0x2d9c31f884f0eee 0x1f541e383c9135a 0x29b432888530086) (w 0x43e5948803021e 0x12e4643835b109d 0x28cc42b8503093a 0x151c2f687430e0e))) (q (q (w 0x4841184651991e 0x12a40d882e104be 0x35c18986af0406 0x79c16980e701c6) (w 0x1dde15780430faa 0x6c412f80650461 0x79c03f86af0952 0x1fe15780430faa)) (q (w 0xc4c03f851d146d 0x10c3ea81e705a6 0x2964357407f855e 0x1fc18380ed04a2) (w 0x2141cd82e1014e 0x10c3ea81e705a6 0x320a03fc777055e 0x2cf4427408598ce)))))) (q (q (q (q (q (w 0x24fc64486af01e6 0xe4403f8203010a 0x79c16983990736 0x1e7c15780430faa) (w 0xbbc32888530eee 0x2d5a03fc5e9021e 0x2d5a042c2930a9e 0xf241e6885f0ade)) (q (w 0x1fb42a782930796 0xe4403f88ad05f6 0x2ca4087839b0732 0x10c64287d480ff) (w 0x10c28488568087 0x2d02021c07f0a02 0x10c414407f83ce 0x43e2188ba88087))) (q (q (w 0xd0a128c42f1915 0x2eaa12fc18f053a 0x175463f4391837a 0xe66021885b10be) (w 0xa3429d854914e9 0xc1440b439b853a 0x194658283408797 0x200c1068303102d)) (q (w 0x213c021885b0612 0x1e7c5b38399031a 0xf2a357c3c9078e 0x2a7432887bb063a) (w 0x10c42d87ed0526 0x213c1cc86af031a 0x1e7c1e383c916ce 0x2a7418587ba8797)))) (q (q (q (w 0x11418487ed0526 0x2ca42b785090796 0x2d9c42783991052 0x216c3cf83c70792) (w 0x31a436040438086 0x10e31f80428733 0x265a1e3c51b11e9 0xd545e943c986b6)) (q (w 0xb821e5c9970592 0x13c5f1463f856e 0x3f418b811d0682 0x192435d82e105ba) (w 0x1dde18e833c8d5f 0x24fa3cfc90110c9 0x1eee23a846b08e2 0x1f0c239846d1615))) (q (q (w 0x16545a447d590ca 0x2b341a147ed8b1e 0xa6440bc5951007 0x2732414c18d05d6) (w 0xbac14c818d0896 0x6341758342909f 0x214c5d186b290a7 0x282a429c2eb0b2a)) (q (w 0x20a42ca88530436 0x2d44808c4890a7 0x216e480886290af 0x1e7c42fc0b5173d) (w 0x23240268b5a927f 0x235454983690bb2 0x24fc2b1855b0fde 0x129455084d1076e))))) (q (q (q (q (w 0x6fc0d986070a2e 0x24fc42b8b9e927f 0x213c41481c7021a 0x217c42d493f90a6) (w 0x214c42785b3127e 0x215c550885a90bf 0x1acc43c82c7016a 0x217c4bf83430a72)) (q (w 0x71c42788530532 0x163c2ca88290366 0x63417585b3021a 0x2ec413b48298856) (w 0x213e17585950182 0x1a3e2ca868f044d 0x29aa429c9bf170d 0x265c42bc6e70d4a))) (q (q (w 0x21f42258a4e90bf 0x26fe5c082c6927f 0xb82519c5110975 0x1164512419f833e) (w 0xd5442f4a598192 0x1a9444083ca90bf 0xdc44c286cd0d8a 0x1654213836b00ba)) (q (w 0x20ac06482eb0b26 0x20b21e5c517094a 0x20bc41583cb108e 0xf2e41485b30c0e) (w 0x14442a388890591 0x26162c88595038e 0xf2c536c5171199 0x2a4e41485b3105e)))) (q (q (q (w 0x165402a89351201 0x3040c18b6080ab 0x15422584750f66 0x20c41eb842d038e) (w 0x2ff41758595105a 0x20a41e5842b1526 0x240202ac6070422 0x151c05a84bb1842)) (q (w 0x20b40e38511130a 0x15441485910b1e 0x15617583cb1526 0x100c05a83551265) (w 0xf5c2c885951202 0x2ea443443cb885a 0x145c3ec44bb8fb6 0x24ce46688298a36))) (q (q (w 0x22943e5493580aa 0x1cec35287dd0bb6 0x10ac1bd87710d9a 0x233428d84ed0b62) (w 0x143c1aa80b50b22 0x28b40268b5b06e2 0x24d4259836d072a 0xf5c201803b0c0e)) (q (w 0xb0402280551202 0x23b40248b62926b 0x15449a87db06ea 0x233249ac6070b66) (w 0x1a8c16349858a36 0x1eac060818316be 0x11405887dd08ea 0x1f4c3e7875f0856)))))))) (q (q (q (q (q (q (q (w 0x1542d982c10b2a 0x24d4499844b07ae 0x2d9a058cbf500aa 0x2c4088c3750222) (w 0x2c649a83d70c0e 0x2d94499c3050f55 0x2abc3e549358fb2 0x1cec3ee89350f9a)) (q (w 0xd6c37188850972 0x140428b88290792 0x3242c985910b7e 0x11405887d7084e) (w 0x24d6160805517ea 0x1b8437c818d0931 0x2a4e21385931786 0x3f432489b7105d))) (q (q (w 0xdd41e483e70dce 0x15425d86070b26 0x2c443184270192 0x16cc49a82c1008a) (w 0x253453540b18086 0x1f2a4a6c293126b 0x2a4c106845b1266 0x1f5c3e68055031a)) (q (w 0x24ce02a80b1085a 0x12944d589171731 0x1abc3bb8c769357 0x14ec48346af8d76) (w 0x1204146829d0a92 0x125c2c5858508fe 0x143c35787010e4e 0x6342b489ab10c2)))) (q (q (q (w 0x20e44158ae51126 0xb04616884d0ef2 0x146c1048423021a 0x17dc601819e8d5f) (w 0x824572851b056e 0x165418e815e9527 0x6cc1f64aaf8192 0x1ba416483830b16)) (q (w 0x1b9c37186a50d92 0x114287835b0792 0x2a4c02d8aaf105a 0x2b9444985691356) (w 0x164c2ca86af0192 0x82421684230582 0x43405889330a36 0x1abe22c89ec87db))) (q (q (w 0x1f7421687d70192 0x108c02a85930b1e 0x112202ac3ed0162 0x181c63a44498a1e) (w 0x1fca02ac05507da 0x8344a6805b0606 0x16544178c59031a 0x2c421688630582)) (q (w 0x1aba1f6c5b300aa 0x21ba357c5930b1e 0x218c06486af07da 0x108c2d98055085a) (w 0xec20240558162 0x288424b40b18806 0x14644d543ed8232 0x116421389ec8d5f))))) (q (q (q (q (w 0xba44db46c98192 0x11641de46e38192 0xb12499c5930b1e 0x213c4cf48899112) (w 0x10c0434a2180aa 0x233e02188ce810f 0x288a496c0431259 0x10c5184a238086)) (q (w 0x24be021892e9463 0x6a04bc043012d 0x10c081401b8086 0x6602180188207) (w 0xf9a008c0430021 0x10c4bc43e78086 0x10e0218bfa92f3 0x14f4359889d1675))) (q (q (w 0x18d414c897f1566 0x6dc428877d107a 0xb1406280b9038e 0x2abe2c78595058e) (w 0x24d643282991269 0x21e444e8083058d 0x2acc40b853d0d66 0x21343bc883912fe)) (q (w 0x63449a83470532 0x1f5a041c58f0b2a 0x20aa49ac7dd068e 0x164c2c788310d92) (w 0x20e0418934959b 0x134a49ac44b1201 0x1252582c5ab07ea 0x1d043e34b0b8896)))) (q (q (q (w 0x3ec19e47419456 0x10ac4fa40fb831a 0x2d4582840b06aa 0x227436382c7175e) (w 0x1acc35a81b310f2 0x25fc55988170a72 0xa642c78595031a 0x162c55f833a93eb)) (q (w 0x1a8443e86e90d6a 0x21e444e8bae957f 0x2312582c58f0b2a 0x2f5c62d8749016a) (w 0x16442ca88290e76 0x24fc1e548c58a02 0x163c2ca81c7058a 0x24fe18082528797))) (q (q (w 0x1efa594c47114e5 0x31245028181061a 0x16540e3874110d6 0x10a44304b3d821a) (w 0x17434781c7167a 0xc343de4b3d8532 0x2d7e4328b578fde 0x2d7a1e4c4290791)) (q (w 0xa644278817037e 0xa3c3474817831a 0x137c111468f837e 0x1a8436586450702) (w 0x14342ca82c50d46 0x213e1498ab289bf 0x250259ec5151679 0x18ac4324b618a72)))))) (q (q (q (q (q (w 0x288461c4b7d90ce 0x29dc02e85150d1e 0x1543ef887305d6 0x106c07e8a068d1f) (w 0x11f4041842d07ae 0xa6402e842b0c12 0x20c43ee8bf7031a 0x1a3e160868f0c56)) (q (w 0x1b145ee83550705 0x2d9c5168b050882 0x21b4536837507ae 0x233428085b71692) (w 0x174175858f0b2a 0x219a510c0550856 0x1f7c1758a21068e 0x20aa510c68f00aa))) (q (q (w 0xda45ad4b9f919a 0x2ec618b86a8975f 0x30342f488cd0105 0x2e7e5cf810d0d1e) (w 0x27d4559891b155d 0x14042f480830532 0x2c1437b849693eb 0x2abe5b383d708fa)) (q (w 0x2ec424b4bc386ea 0x15a435d86fd067a 0x2d3c2d387490e8e 0x145c39d88c517ae) (w 0x20c4fa842b1786 0x14042f4858f031a 0x15c40be8056918b 0x2c14334871d023a)))) (q (q (q (w 0x137c1eb80fd036e 0x21dc1ba882f11da 0x2d2402e842b105a 0x209c41187cd0ede) (w 0x2e7c2db88c51056 0x3034347858f0b2a 0x30341a3810d1442 0x2d8a02bc68f021a)) (q (w 0x9ac5d544df8f16 0x6f456e80fb1566 0xd5418084bd00b6 0x16461c84070f86) (w 0x4745e680b50182 0x1a9432489250232 0x125c38086f70d76 0x1e142c882e9031a))) (q (q (w 0x14242158859108a 0x2ea443580fd08fa 0x23b4084801d003e 0xdd45b3861f1326) (w 0x2614437842d07ae 0x15402b84df0c56 0x15426f862b1062 0x217c26a468f80ae)) (q (w 0x164c2ca856303c6 0x2d944cf478b884e 0x21b428e878a90bf 0x6344a68c3910be) (w 0x16544398a77133a 0x1dca3c5c0550582 0x2acc0b18373051a 0x1bf435a86e3092e))))) (q (q (q (q (w 0x1a8c43e844d1322 0x282c1638a1100b2 0x32402a85930b2a 0x216442fc18d084e) (w 0x25431587851062 0x2df402b810d0f16 0x219a347c0550d1e 0x164c2c784df0d92)) (q (w 0x137e347805700aa 0x1ad411c82851565 0xb1c502887d009e 0x125a364c18d0b2a) (w 0x1bf42bf8bab02ca 0x1d243a386bb0d4a 0x73c0de829d051a 0x151c11b876d17ae))) (q (q (w 0x1a3c04a8aae8f17 0x43426f898506ea 0x15c46685b7031a 0xaec39748c58856) (w 0x129450b89170572 0x280c51749f58412 0x2f5c4bf8749050a 0x108c4fa88610a8e)) (q (w 0x163c5fa851b0412 0x27d60c6810d012a 0x1b1c0f18c3d0701 0x1d0c1428c3709b6) (w 0x163c5eb897f169e 0x162a501c5090856 0x1b1c374837b09b6 0x10ac55986b50d6e)))) (q (q (q (w 0x24449f4a0b8a12 0xa1411c803500ca 0xd543de8c611416 0x135406085ad094e) (w 0x1fbc0f186c9099e 0x280c29c854f11c2 0x27d421588630a3a 0x137c04a868f068e)) (q (w 0x2464628057021a 0x10ac048878b10c1 0x20e43bc89f510c6 0x163c0c68347109a) (w 0x137c04a868f118a 0x2c2048c10d00ae 0x151c39588130896 0x187c41681091326))) (q (q (w 0x2d9c5d488ed08fa 0xdd4215842d07ae 0x244566858f130a 0x1a3c2f4805709be) (w 0x1f5a048c89b00af 0x137e3e9875f10be 0xba404185e9167a 0x16ec28d88ff0122)) (q (w 0x217c433468f80ae 0x1543c4885d1136 0x205a364c05705d2 0x17a426f82e91536) (w 0x15c44d82e90106 0x137e2258b608107 0x1ad424b884b0afd 0x634351887d0dfa))))))) (q (q (q (q (q (q (w 0x3040e68b56902f 0x29ac16382c510c2 0x175440b88c58b2a 0x26b417485bd0846) (w 0x20c02b80910d92 0x21643c2885e8d93 0x218a40bc2e910ca 0x20e43bc88610f16)) (q (w 0x163c40b8347109a 0x244364818d05d2 0x108c3478083135a 0xf22041c0570b7a) (w 0x1d0416240919176 0x15404188328d1f 0x1b2618289bc80ab 0x2894225845b0f66))) (q (q (w 0x1f3444d882b0192 0x16f4211810d181a 0x1d0602b85e90106 0x226c41580911189) (w 0x26b40418593105a 0x4343a0809500ae 0x2964415409180aa 0x16f4211889b1062)) (q (w 0x15e048808300ae 0xbac02a80950f99 0x156041810d00ae 0x107202bc58f1195) (w 0x16c2041c049009a 0xb12048c5e1056e 0xadc12c47419852 0xd8c2b284d484b3)))) (q (q (q (w 0x6400d834c8f17 0xd8e1b483630746 0x301a40bc34d09a1 0xd8c268485f8576) (w 0x23c424c48bb8bbe 0x21a49fc58f118b 0x1eec3ea4985840e 0x217c08b47d587c2)) (q (w 0xadc17241178412 0x17743b242e58656 0x134a501c36313eb 0xe441624a0b8ab6) (w 0x15e425584fe8723 0x2b1405f8b1889ff 0x2fcc12f82c7058a 0x285e2ca86b70d42))) (q (q (w 0xa6428a84251515 0x16cc3d24a218f2e 0xdd41f34a258f52 0x2abe2188a59820e) (w 0x288450b4acd944a 0x1ea43cb8c0d0f42 0x1e3c3ce87990eae 0x10c450bc51700aa)) (q (w 0x154566887714da 0x13cc42f89829443 0x29b61eb8be91792 0x1ad45da860b17e5) (w 0xb14350887d0dd2 0x30345228299159b 0x16543c787a90f2e 0x21e43474b0580aa))))) (q (q (q (q (w 0x5dc3bb86b3061a 0x1a3e2ca80e10252 0x2e741ad854b0ee1 0xb9c3eb87d90f8e) (w 0x1a3e18685910d1e 0x20ac41689290fc9 0x24a461c47718f9a 0x1a3c3ef8b7d10da)) (q (w 0xc40ca830d0ee2 0x2f240ba833100fa 0x16bc42f805b0836 0x13cc4c182e30c7e) (w 0x16fc1f3850106e2 0x17a45828431020e 0x147c2df468f9442 0x1a3c51284310ee3))) (q (q (w 0x1a3e31680551442 0x1a3c488842d142d 0x2b3250bc055144a 0x165414c8a17148a) (w 0x1543d487970f1e 0x1a3c2de8431181a 0x1fb63f687a28d1f 0x233250bc4f307cd)) (q (w 0x1d0a510c10714da 0x61c4d445a38b46 0x2b3618e805a94db 0x28920a2c14505e5) (w 0x29d2582c05517ea 0xe0c2c58267011e 0x1b2c38f82f10c2a 0x1c2c383827511ba)))) (q (q (q (w 0x12f42a4853b0e06 0x16442c7859518e6 0x1e42133c50f06b6 0x99c0e68615861a) (w 0x1ea43ab87990c5a 0x1e84572856917f2 0x26ac3d18423119a 0x2a4c02d82091126)) (q (w 0x2894582851b177e 0x2a4c02d831d00aa 0x1543d48a25160a 0x1c0e28d837484cf) (w 0x41c1f389ab8b7e 0x99e1338431160b 0x20bc59ec43117e9 0x99c3cb88330b66))) (q (q (w 0xe4118426780aa 0x184018812b012e 0x2d2628c8916812f 0x1e9a133c2670d1d) (w 0x1543c78c0d0fda 0x1fb614c8bb48d1f 0x2afa19bc17f066d 0x303452282c50532)) (q (w 0x175402a85950f1e 0x16442ca896296af 0x9cc0ac8b2492c7 0x2fcc12f83430bde) (w 0x1ba435a87430fda 0xb9c2c786a110fa 0x2fc58e4b258532 0x165416382c50056)))))) (q (q (q (q (q (w 0xa6428a8abe963b 0x10b43d08b1d157f 0x1e3c3cc8757181a 0x18ac2ea898d0b72) (w 0x2c944ba498d80aa 0x14e429e854d1542 0x165414c851513d6 0x1d5c3cc879d0b1e)) (q (w 0x1e3c60687a700aa 0x1b644c689a100aa 0x1b66133860709ae 0x291416288a916b9) (w 0x1e6460687a70f46 0x1542c785950f3a 0x16d436c8c2b1342 0x16d6133860709ae))) (q (q (w 0x1b66315889116ad 0x260c17185af0d7d 0x41c218841f09e6 0x1b6434784310b7a) (w 0x99c2da85010a2e 0x16d6212893289e7 0x2e2c4188877105a 0x1e5c2188a211056)) (q (w 0x13ce133805509e6 0x1e32347c459149d 0x2ecc45886158c2a 0x1542ca8299157e) (w 0x2e2c21687a10baa 0x18ac02a878f181a 0x1b662188b8a8d7f 0x10b45c546bf8d7e)))) (q (q (q (w 0xda45ad8a029267 0x2d9c0418407090a 0x15c4329497587ae 0x5fc0c786e90ae3) (w 0x2c742f7893f0e8a 0x25d43d08459084a 0x14f459282c7016a 0x16541ba89eb0a9a)) (q (w 0x1d5c3cc879d0b1e 0x1543d2850b0532 0x1ba458e857092eb 0x63c3a487450d4a) (w 0x116449f85ef02fe 0x25d4211842d0f42 0x1d5c3cc879d0b1e 0x30343d380550f4a))) (q (q (w 0x15c635f80550f1e 0x10c42de8375083d 0x1e822b8c57112eb 0xb141e5887d0d1e) (w 0x1e9c3d18a450a0e 0x16543c78c0d0f4a 0x6521e5c0550b1e 0x107c2de419580fa)) (q (w 0x25d41e5441f8862 0x1e5a1e5c6bf0ae2 0x15427983cb12ea 0x24bc51843cb84ce) (w 0x137c25c44f39286 0x1a84453888507d2 0x137e2c985910d46 0x1874600854317e9))))) (q (q (q (q (w 0x2b942bd82090a36 0xf343ca4543977e 0x161459a8569066e 0x12441aa847d18a2) (w 0x108c284893f07d2 0x1e742c985951752 0x1cf413a87570f32 0x1d1437487430dc2)) (q (w 0x11642f787470dfa 0xf362c788cd0f42 0xfa6043892f1495 0x2fc1e685b50f45) (w 0x1a9416382c501a2 0x1e8422c85ef0e92 0x2542c78595119a 0xf3602a85430f4a))) (q (q (w 0xf5c16380b518b5 0x16d43a487a10d4a 0x16dc3d180570a8e 0x1e9c1e685010a3a) (w 0x16442ca8797012a 0x107a02bc62b00aa 0x15e02b84311356 0x1e8461585b50f4d)) (q (w 0x18521e6c89b00aa 0x258c16381cd180a 0x16d421287a709be 0x1e841e6850106b6) (w 0x1542ca80950f46 0x15602b889b135a 0x10c420f87030b81 0x99c1e5805700aa)))) (q (q (q (w 0x17742ef836280ab 0x99e2ea8b9080af 0x1c4a1e5c46d06c5 0xf3600880190036) (w 0x1cb226fc193010d 0x16cc43745438032 0x7bc269457190e6 0x27f42f6457b86d2)) (q (w 0x16d62a78b348b2b 0x27b22e0c5dd1479 0xda4367461d816a 0x1afe10482e28d1f) (w 0x1b3e2ee85df0035 0x150e008801b0a85 0x45a408c0cf1021 0x45e2d682091692))) (q (q (w 0x2ba249fc37517d1 0x28024b1c0df01e6 0xbb45ff8a610c16 0x25d60c680550f92) (w 0x26360848a171125 0x2f2a4fec0f10ccd 0x7946194a018bae 0x246c5794a0385a6)) (q (w 0x286a50bc2e712de 0x18d43298ac50902 0x27c15480d10c66 0x1cf446e82c5059a) (w 0x11642f787490d4a 0x6fc50b409f8b8a 0x28c61478ac6942f 0x25ba1b5c51706d5))))))))) (q (q (q (q (q (q (q (q (w 0x28f61738af71236 0x1a72527c17f0925 0xd6c49288811486 0x127c2508a709487) (w 0x71c25e8a43136a 0x12861ad89251102 0x4400d801906a5 0xfcc50085b10746)) (q (w 0xb121f9c46b08e2 0xc845bc40cb8196 0x290e58c80ca936b 0x29c60bc81850c75) (w 0x127c18c8b21048d 0x9d445a82f305ea 0x2afe1478342893f 0x1da24b8c18712e1))) (q (q (w 0x22044f8427984f2 0x26a402d476990f2 0x27c621987bc9353 0x29d2563c5d115bd) (w 0x29d630885770aea 0x2616509898505c5 0x1cd20c8c19109bd 0x2d416944df86a2)) (q (w 0x5a40ca83308e6b 0x116c48e873e832b 0xa7c150808695bf 0x238a579c1d30462) (w 0x2bc242fc5af10be 0x11f45634af188fe 0x16bc15b841b0ff2 0x1236246833c958f)))) (q (q (q (w 0x1ef257bc2970c75 0xdd447647bb8f76 0x22944074b1d820e 0x4a4049892c9643) (w 0x2c9608380938256 0x141e24e85071695 0x2f652182ab0179 0xf8450087bb0809)) (q (w 0x290e17d87f48f77 0x41c1f38c11069d 0x35c073834e9693 0x41c59283e71822) (w 0x11ac5944b4b855e 0x2d5e4a18ae89653 0x2a625aec10707cd 0x1aec4bb4b618532))) (q (q (w 0x174423e86130eaa 0xc5c2d7805b0836 0xc417182e10c7e 0x26345ae8b49104a) (w 0x29642df8431020e 0x237456349778862 0x20941bd82e10d86 0x14040838b5d06e2)) (q (w 0x2014403835b084a 0x296443b897705ce 0x2c224bbc4310b7e 0x16c46e841b0ba2) (w 0x18fc36183170b5e 0x20941bd82e305c2 0x14040838b5d06e2 0x20a431fc35b084a))))) (q (q (q (q (w 0x16fc4bb87d714b2 0xa6439946c38862 0x25de31688908e67 0x2c724c6c2990ed9) (w 0x1b0c2188ac79442 0x21dc31f882c8d87 0x20ac21885bf14b2 0x18fe2188ac70d86)) (q (w 0x10c431f8b4b14b1 0x1f4033812e8c7f 0x1dec16e8331032a 0xf41ed83510342) (w 0xbfc169840b080a 0xabc4a180eb171a 0x165c44440678616 0x35409541958b36))) (q (q (w 0x3a439546c38202 0x22260c38ade8ef7 0x18fe2188b050c7d 0x296606b81010255) (w 0x12a458f82f70361 0x101a0d8c2031326 0x1240ea822b069a 0x3ac09582d309fa)) (q (w 0x79c41a8c328457 0x11c07582d303aa 0x2964115404780c2 0x8ae1578047808e) (w 0xdca41acad9129d 0x1bcc1538a1107a2 0xa240b2865b0d5a 0xd0c19e88df052e)))) (q (q (q (w 0xb9c3b486b30dee 0xa2622d80cf030e 0x41c5a480e10255 0x1b0e55784310d86) (w 0x203436182890f89 0x1f7c419885d0f12 0x2d2c31f8867084a 0xdfa144c431155e)) (q (w 0x144c250835b0d8a 0x21243c48b5d06e2 0x21dc436842510ba 0xa2402787df101a) (w 0x10c431f8867155e 0x2c142188aaf1696 0x288455742898862 0x194a144c2890862))) (q (q (w 0xf420344a18d7a 0x774378463f9866 0xd8425e46bd83e2 0xde01b836c897b) (w 0x2ee2361c8a30e31 0x72425e494f8532 0x12f61e98a108393 0x1a9431d8627013d)) (q (w 0x17bc3a486bb1646 0x1f82313c5c508b2 0x194252cc30b061a 0x1262557c56f0532) (w 0x2fc53d4ac7884a 0xd6c27d837a94f7 0x1184361437b8a1e 0x1af416944fb830e)))))) (q (q (q (q (q (w 0x1dea35ec5af07b6 0x44448046c381b2 0x17ac3848be48223 0x29a23bdc5470a22) (w 0x25662a5829312b2 0x12f24e5c2931395 0x120452744bd817e 0x143c2a5883a949f)) (q (w 0x1aec2468a1a9077 0x123639e874911ba 0x194c31d8be70195 0xe542358b308197) (w 0x23b45d481730912 0x29a64d583d716ce 0x280e16981e71405 0x282a56fc62d1135))) (q (q (w 0xa4c54c4a0b894e 0xad406b82d2960b 0x2c760bc80ca9613 0x2bda2d6c5ad05a5) (w 0x1aec3528343017a 0x2d260d984be95ef 0x1d5a33ac6750275 0x2d8e02087790dc6)) (q (w 0xd1441c89970f31 0x1d3416243498692 0x12f615584bc971b 0x21e44f940ff81fe) (w 0x2e4625384ce93e7 0x2e7635984250ed1 0x272a5cfc59b0595 0x2ec60c3845b084a)))) (q (q (q (w 0x18445d9c56915c9 0x2ecc3d24bb991ba 0x8fa5d9ca870c22 0x5fc0c780d1017e) (w 0x1a9c19f82cb05e2 0x2ecc3aa86bb0d4a 0x17443ab87990f3a 0xa4c50b878f054e)) (q (w 0x1ba42848956831f 0x2ecc55087510f4a 0x7343d189ad0bfe 0x1e3c149818f0366) (w 0xc143ca85d1142e 0xa243c88bb10f1a 0x11dc2378542831f 0x11be6028a6c847f))) (q (q (w 0xc34181878d0f2a 0x2a1a23bc18f0512 0x1bdc46e888113f2 0x116c3d28ac70dea) (w 0x1e345fc8c05030e 0x11dc606830d084a 0x1bda0c7c289031e 0x109423bcac70ed2)) (q (w 0x1e34602818708b6 0x255e18e805b060a 0x2b1c32d84a314a1 0x225c37e808909c6) (w 0x292c38d8725010e 0x1e942b785090b16 0xb742fb81f90412 0x303419983351426))))) (q (q (q (q (w 0xc7c02d82b712ae 0x63c18b831d0642 0xa243ce87990eae 0x255e2408a80831f) (w 0x294628d82090465 0x1982536c4570931 0x2d8c4db8481005e 0x184c4cb81f70692)) (q (w 0x237443c88810cd6 0x166c2d082a90556 0x57c35886b30d6a 0x109c06482e90afe) (w 0x63c1448bb1831a 0x2f0e4f089b69767 0x2f0a07fc45b01fd 0x1eb442786b50cd6))) (q (q (w 0x1da4535845b054a 0x109c06482e910f2 0x1eb433180fe9787 0x2d8c4db8ae7158a) (w 0x19a437b825f109e 0x3241748bc30d66 0xc8418b818d084e 0x16c5d98303060a)) (q (w 0xa240c7818d041a 0x63e4f0811881ff 0x8361e883d30271 0x1a34331c1bf170d) (w 0x218a4f0c84f0d6a 0x1f5a5b1c59b150e 0x1ad43468ae50cc6 0xb04616884f10c6)))) (q (q (q (w 0x2abe2858aae8cc7 0x25260d981c71291 0xb1c431856f1225 0x2be4359887917f2) (w 0x30dc51887d70f7a 0x1ef4060818d0fde 0x218a489c2c1185a 0xb1a4a4c949155e)) (q (w 0x1ac446e8bf916c6 0x1ef457c86b310f2 0xb3448989490fae 0x30b457c86b310f2) (w 0x1ef4060818d0582 0x3f421181189227 0x21843eb82df1752 0x7340df82b70cd6))) (q (q (w 0x213c5ed80c10d6a 0x1fbc61b87bd062e 0x30b418183051226 0x1fba489c18d0582) (w 0x2374570830d0cc6 0xb0461687770d62 0x1ef2331c7a1031a 0x18442b4866308de)) (q (w 0xc743bb86b111ba 0x30b4489805b0ba2 0xa243d0818d0582 0x2b943c740ff81fe) (w 0x2a1c5f985690f4a 0x1d2446e86bb0c22 0x171422c87190e7a 0xa24237cbb10f4e))))))) (q (q (q (q (q (q (w 0x714313466381fe 0x1e940fc8c188c4f 0x26b45df87a305ba 0x97c313809e8eef) (w 0x1aec3bb878f181a 0x116415b87190e92 0x1e743cc87570f4e 0x19b204fc62d0512)) (q (w 0x15bc371877f0db6 0x2eaa313c0fd03f2 0x21e4335866d94fe 0x1fa435986b5036e) (w 0xba414c8ab3128e 0x189c4374777831a 0x2efc43582df05ba 0xadc3bb87dd135a))) (q (q (w 0x109c422878510b2 0x324174862d068e 0xc5c190831f013e 0x111a04fc0ff0cc6) (w 0x11ba313c56f182e 0xa2404f805b063a 0x2a84430409f81fe 0x1714543854710c6)) (q (w 0x1b4c4fb81b30a72 0x111c38c85230756 0x237443c889d0c22 0x298c35886b308fe) (w 0x213441c8779160e 0x27dc59d43ab8b8a 0x1acc29e8879113a 0x1502237cab312fe)))) (q (q (q (w 0x27dc430887d0e86 0xa743eb8ac5135a 0x20e43bc846f0532 0xc7c19085c5109a) (w 0x2cec5d38b1888df 0x1acc29e8879113a 0xa640e28ab312fe 0x151c31388628a47)) (q (w 0xb744308bbf03f2 0x11bc29187d7135a 0x213441c87790c5a 0x16c15b83170b8a) (w 0x30b443283ab063a 0x3fc14487a10582 0x255c309409f813e 0x2b9441740ff8c22))) (q (q (w 0xeae3088a870ad2 0x15b424c818b1115 0x184c30884810ae6 0x1dbc41383eb0b32) (w 0xc14407446f884e 0x29fc07f85d10a47 0x262c4c8876f1046 0x116c3d98457084e)) (q (w 0x1a6c46e88a708de 0x3240fb86a30dfa 0xeaa2a0c2890f2e 0x1ecc29186278ba2) (w 0x2374453846f08b6 0x7dc35186fd0d36 0x1f3414487970192 0x150604f882b0a82))))) (q (q (q (q (w 0x198e3cb82c10089 0x19b23bbc9e30f65 0xeac2b987cd038a 0xaa44b286110902) (w 0x1b9c3528a6b0b36 0x19a437b874f08de 0x1dbc41188270ed2 0x2eda0e2c4270192)) (q (w 0xc143d943ab837e 0x189a237c1c508b6 0x203c57f869b11ba 0x1ecc1d587cd08de) (w 0x1e5c41581c508b6 0xa2404f86630a82 0x11be5e6882e838b 0x19cc319824314a5))) (q (q (w 0x12640c586531116 0x209c191832506ba 0xfc41f5876f1046 0x148c121c4270d0e) (w 0x9d445387770286 0x1d3c0fb869b0d46 0x109c06489f30dee 0xa24331882b0f2e)) (q (w 0x1b4a191c09f038a 0x17a4364435d8ada 0xc8c22d87b30896 0xfae144809f1056) (w 0x45e25281171385 0x1cac4be80af05bd 0x464631804f01fa 0x2b4423e848b140a)))) (q (q (q (w 0x26b408b882f06ea 0x203c15385d10a3a 0x152c5db40af9326 0xc14057882d1376) (w 0x264444283eb0f9a 0x1a6c35186a111ba 0xc8c22d87b303ee 0x20ac3cb84270192)) (q (w 0xc5c144809f0cc6 0x159c5394323838a 0x60c22d847687d7 0x32418284778f66) (w 0x198c3cb882b084e 0x60c02e8a048a47 0x109c06483ab0f66 0x203c153882b0f2e))) (q (q (w 0x1bf405782428757 0x9d446e8991114e 0x32457f869b0d46 0x50c4078317084e) (w 0x32442b869c815f 0x287c1e44243854e 0x6f421380c90232 0x183a1e4c669039e)) (q (w 0x62e0c5848b1502 0xb8c45a8209123d 0xf2407e8a1f0dba 0x19a43a7818b0232) (w 0x109c064876f1046 0x115c0e781bd0f9a 0x20b41218ba3089a 0xc5c3cb882b015e)))))) (q (q (q (q (q (w 0xeac3e682a70ba2 0x11dc4078663064a 0x1e5c21380c90a46 0xa2404f86631056) (w 0x20c2057c323038a 0x109c33180af1726 0xa2404f87971056 0xc7417f805a813f)) (q (w 0xcec1478790815f 0x794396418b8612 0x272c3c841c583aa 0xc240c3845b084a) (w 0x90e057830b0f1a 0x1ae437e845b158d 0x2bc5484323867e 0x2a8c44943ab8f26))) (q (q (w 0x90c3c943c9814e 0x2022226c09f0512 0x143440381f911a2 0x89c3e8821d0a02) (w 0x1a34308856900ba 0x261c35886b511ba 0x16c14785d1063a 0x876176830514b2)) (q (w 0xa41d4828f02b9 0xd0c19e8b2312b6 0x220435a814d07e2 0xbb4334866b0cf6) (w 0x1ebc22d8b450186 0x109c4008767043a 0xa6226809f031a 0x63410ec4270931)))) (q (q (q (w 0x2022245c45b08ef 0x213c54c86b11772 0x16c2e880450526 0x148e3e4830514b2) (w 0x122c2a0c8f70679 0x63429187af008a 0x26dc34f8ab28917 0x3f40618293008a)) (q (w 0xc0c16f87af0fc2 0xc7402d82b7060a 0x27c014848b062e 0x840364029889a) (w 0x1c0435d8b068a47 0x11da2b6c4770acf 0x2be42b9c6b90dfa 0x272a313c45b0c1f))) (q (q (w 0x19b6213818d08b6 0x2ce059827f02d9 0x1eac147805d1469 0x1f020b6caeb0616) (w 0xc2c0b68bf9160a 0x1ad4346866b15d6 0xbfc02d831d067a 0x1d2a0b6c18d084e)) (q (w 0x1eac5fc87c10526 0x634575816d05da 0x16c18e85d10616 0xc74307416d85fe) (w 0x2434543427f88b6 0x1f1c5fc87f30932 0x9fc176860f8cda 0x174418e816d08b6))))) (q (q (q (q (w 0xc2c18482ff00b6 0xa42268427031a 0x11362e288a08053 0x472336c0ed0039) (w 0x22843c9469d80ba 0x1b2640585c50512 0x1c643a486490d39 0x202c22c818d084e)) (q (w 0xc5c16f80fd0f92 0x1e4c18e805b056e 0x82460c88088d3b 0x26b416e880703f2) (w 0x16c15b862d0d3a 0xa243648317063a 0x1e4c022880b08b2 0x1acc4c3469d8512))) (q (q (w 0xc1c38c8791113a 0x1a7427d878d0f4e 0xa43d38459013e 0xbec3c844fb8512) (w 0x61c1a1828f0d93 0x1d2435d82fd0f1a 0x13ec18e805b0e32 0xa243d3878f08b2)) (q (w 0x13ee04f80290d3a 0x15d40e287351115 0x2b941ba87a518c6 0x11f42b4826d055e) (w 0x184460f833b136a 0x1aec37086fd1436 0x1d0c3a3848d11ba 0x1e742f7873d0e92)))) (q (q (q (w 0xa24226875709f6 0xf8404f80290d3a 0x71622c85c50c0e 0x116437b889d0e31) (w 0x109c0c68908891b 0x1bf4563448d891a 0x1b763a3818709f7 0x123417e85ef0f1a)) (q (w 0xa240e2831d00b6 0xf8404f80290d3a 0x71622c85c50c0e 0x1cd62f784fb0e8d) (w 0x12623a5c041165d 0x17bc3a386fd066a 0x1d9e2e2842508b2 0xcfc0c382fd0f19))) (q (q (w 0x1dde17d8791051e 0x27b4445824114a5 0x1d0c370873d04ea 0x19cc21284590bde) (w 0x2cc46d42418ca6 0x179c084889307be 0x250c16981f103ba 0x20dc3d240b3855e)) (q (w 0x254412081dd0aee 0x1e4405980b501da 0x2b1c0c3878d060e 0x1e8c3b3877700b6) (w 0x1d5c30383e10c7a 0x1cf446e879d0f32 0x293c60f87490d76 0x17bc3a386fd084a)))))))) (q (q (q (q (q (q (w 0x1e8a120c4590b8a 0x12644d683390eda 0x1094120878f0c5a 0x12342f787470dfa) (w 0xa242e28459038a 0xf8404f80290d3a 0xc1c3fa41c58c0e 0x21ac3e189590483)) (q (w 0x18b42dd89ad134e 0xce63d382ed0fba 0x17438a828f1485 0xb7c07e8427031a) (w 0xac418b82dd03f2 0x1e9a1efc31d103e 0xa40e2828908ee 0xf7c2b3860707c2))) (q (q (w 0x71414487a70672 0xf8404f80290d3a 0xbf43e144778c0e 0x1a740e2847708b6) (w 0x181c1f08029013e 0x19ac3468a3488ef 0x159e4c3828f0d6a 0x1741208427031a)) (q (w 0x16c13f87c307be 0x27c34e833908ee 0xa40e282890f4e 0x26da120c60707c2) (w 0xbf43e180c31086 0x63418b82df01fa 0xa2419c87a7084e 0xf84014809f0d3a)))) (q (q (q (w 0x189c22d81c50c0e 0xce43d382fd0f86 0x714144809f0d3a 0x9fe30383e10052) (w 0x26ca1efc31d0ad9 0x29d431c80590cca 0x1e14572886f0aea 0x109c0c68859108a)) (q (w 0x115c30885690c26 0x1bf44748af107be 0x1ad435c88dd0cd6 0x174418e8b070d62) (w 0x109c0c6827f00b6 0x27c34e83390f4e 0x71412087dd0512 0xabc30383e10052))) (q (q (w 0xf84014809f0d3a 0xc7c19f40298c0e 0x53433b82570cae 0xf4c0c387b70276) (w 0xbf44fd87910f1a 0xac416980b505f6 0x1e743ab81b305de 0x1b843a486810d76)) (q (w 0x1d1c37e8a4f0e86 0x3fa09dc4590e32 0x1d0c37083f106ae 0x10943a386fd183e) (w 0x23742e2831d08fe 0x286c22c87190e7a 0x262c09d805b063a 0x109460f8b41016a))))) (q (q (q (q (w 0x1d1c46e86e10dfa 0x1e6438c873d0e86 0x6cc30382890eae 0x4ee24684590052) (w 0x1a1c10d874b0239 0x1924370895b1566 0x1c643a487430d76 0x476213818d08b2)) (q (w 0x4720e2c0450f25 0x476190831f1002 0x1cf4306850511ad 0x11642e2871911e6) (w 0x63463e8807093a 0x82440481f9084e 0x1e4c0e2811d0f92 0xc5c16e80290512))) (q (q (w 0x4ec18e87f9056e 0x47630383e1013e 0x1e4c08e81c50899 0x181c1f0809f0512) (w 0x18b42dd411d8276 0xbf43d387c3134e 0x181c02d813b85fe 0x4743038289063a)) (q (w 0x181c144813a8483 0x13ec35c413b823a 0x9fe0c3832284af 0xbb410c8a8f0f4d) (w 0x47401486070512 0x1ac07f43218482 0x10fc33d814d00d2 0x1acc0c3845b11ba)))) (q (q (q (w 0x2d43c8878d0d62 0x2d04184830b0316 0x174412080290366 0x1d5c190813b00b6) (w 0xa243cc811d0f4e 0x112c4de40298c0e 0xa241f08b070ae6 0x1a6120811d0c0e)) (q (w 0xa2035c66d0f85 0xa609d832100d2 0x181c14482430f4d 0x2b541cc4069823a) (w 0x21bc3e1856f060e 0x2efc28089a710d6 0x1f7431685bb135a 0x116c30740ff8c0e))) (q (q (w 0x3fc184830b02da 0x474034818d084e 0x4ec02d85d10482 0x28c3a540298052) (w 0x213c34f89b680d3 0xc0c3d787e10186 0xadc16f80fd060a 0x1e4c18b831d0ff2)) (q (w 0x1e4c53080a3838a 0x27c08e880b0512 0x122c014860707c2 0x1e4c08e880b0146) (w 0xa241f0809f0052 0x1b243ca40298c0e 0x3fe17f8a428147 0x4763e582fd0f55)))))) (q (q (q (q (w 0x4ee0e1854b1561 0x147a0b6c4530bdd 0x720c5c4d70966 0x2d445f7424183aa) (w 0x2eb2121c35b0a8e 0x2b438e43218526 0xfba056c3210a96 0x2d45f6432197d6)) (q (w 0x1d0c5a086e10e0e 0xd6c12185ed0366 0xc8e3ec873b17fa 0x1d0c370870717d9) (w 0xce62a3835b0bda 0x2e62121c50f0485 0x2d419c4357946e 0x1e8a1e9c50f05a6))) (q (q (w 0xf7e3d387a50e66 0x4ea21fc31711c9 0x12745a9413b8a16 0x62402c8a06889b) (w 0x115e33781188313 0x1f1a23bc3070f81 0xbf43df448b860e 0xd2c25c448d900e)) (q (w 0x1a3455b4345868a 0xa6456b434b8cd6 0x1f0c06d806a89f7 0x36e0bd8b0e80d7) (w 0x6040618457116d 0xf4c0d9824282f7 0x2b628480ac8487 0x2c72121c4290485)))) (q (w 0xcec19e829d051a 0x2c9a1e9c6bb0d4a 0x2fb425c80bb018e 0x2ee214835b0a1e) (w 0x245a063c52f0961 0x79c5cc83570b5a 0x11dc3f943578a3a 0x8af))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,2150098839976533167854894152990724),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1134996176338190460),(20,69826907906113),(24,972865490711134341),(25,1044931881915957381),(27,125358017388685),(33,1067479020399337635),(34,98964569792537),(35,7969952806080905289881),(41,732891939054749633958316810245),(42,974901),(43,1148555909058437317),(45,1523770),(47,1044930232648343685),(50,83572548509828),(51,76776124570924879275425945),(52,2877899257576035639312),(53,9297974253752610160668),(54,1582216129874555527191914881269764),(60,14942214005766452543494),(61,139654890037417),(63,125906229469332),(65,14497235079),(66,4686036005155766804525),(67,95668115996806),(70,408551647433814428627658604552),(72,140202900865211),(73,972875386315784340),(74,140199075184697),(75,534847829414918055874192785541),(76,62870636635070970534658181),(79,1144030862108442677),(81,815235099330445336),(85,563009332955324445),(86,4058747622508762505261),(87,1139510220050407487),(88,990910679573217413),(89,9372081022457114697876),(93,484618584875987559182727144528976470548486),(94,983017480915924713164960407558),(99,1067479570826682530),(101,419244659132234345646705926842945898676230),(109,119686534126683053747281926),(124,76775239127209343163351174),(125,3468384238362893418521),(127,102816484917292),(129,842268249416818841),(135,15369314457),(136,9371981936120299143316),(139,9482671416009221947561),(142,815243895423434780),(147,720660062952120456),(152,8117522257819062173820),(157,4685936921012404068393),(159,779215655408902277),(162,777463220340090712152300855325),(174,25942680003083386629978382538154258800297690316804),(175,2398355981899552464916),(176,693273020692386448246155976724),(179,972864940955304072),(181,41542959220268933917647492475379703954),(182,1711436586065551445),(183,12752216230),(189,2535603284425548706559618315395094),(196,26598766360479393174962193),(197,128104379768933),(199,693303852543681886625590353940),(200,783714856385847430),(202,37178453918299658727628836),(204,89464347826477860678557704),(207,8560329705974532554918),(216,9371977411626997678243),(220,69827377815653),(226,810731504333692980),(228,107598235323386772274356229),(244,12544240882069076066324),(249,1026919682631073957),(251,11363577186163292930073),(255,1324083581899038754),(256,567045152502920110435027959940),(258,1040434329870999715),(262,10404346509172259651611),(263,1035923583082487970),(270,1585317652073807897),(274,2109581065513184785441608668725268),(277,972894629648474265),(282,1026919682362613907),(283,563017030543646756),(287,9335106465116410019864),(288,76169005118275377398055036),(289,54710460941469241165127705),(290,1441187618644893713),(292,6085460710890110692861538700902412),(295,128654404575399),(296,8449568151996413976710),(297,4787228078621724427735860405092492),(299,176477790969888),(300,17114292374),(303,175926222979089),(307,140204713033918),(311,7859263334438789087366),(314,3383611),(315,1441187617638162457),(316,126455314186407),(319,382841706615537693),(324,17046904950),(337,8560072971105737162916),(365,12752142471),(370,140200283259030),(400,7221379650771543236788617770205204),(401,564555368006139993120102326312),(404,102816284008614),(411,28683330084255146066559690952770964920185548488708),(412,37783433336941039330172948),(418,1603340847951945795),(419,562996686424023065),(420,12544740816812287483957),(421,8539342608866892745306607861309448),(422,887298196832829572),(423,109412279795844),(424,950348591616016516),(425,1022406185653944452),(427,1031423831812915352),(430,119688342114792052418510914),(433,1053968221517553861),(437,1144041314314780870),(438,125358017388676),(439,169882935984220),(441,1576329145188302878),(442,1884359),(445,3726656682439264059462),(446,309512818362205997277420748820),(455,15053020595190753755202),(456,28135032812431472718133781302013325607156880293892),(457,923326993851793540),(460,4058770142157375053909),(461,314469716933741269611564113926),(462,986377388634980484),(463,1058434982672908420),(465,128657491853447),(469,626443603745403611435766194200),(472,15680218901995577704460),(478,37783433323425292645736530),(482,1712332),(483,127007888580761),(484,8486317517808797393043),(485,8634107672321068671133),(486,1053967671761666148),(489,71946513988367136242530323624720834566),(490,1787978535727161362),(495,5111736741453631665302231190937624),(499,139652473864342),(500,1148515773192470662),(501,9335119983066211524672),(502,7140101492197130090231865089925140),(505,76473782503115174597796018),(519,1139510222801666076),(522,1477237308532506692),(527,17114382489),(543,11946631231),(546,92369782382724),(547,208915733127276),(548,68727664918629),(550,37783433336942139713888297),(554,208915598630941),(555,1035927426942992412),(563,208915598516253),(567,13135117663925128568877),(577,10330559518034752675865),(580,139652943790238),(581,815243902067245096),(582,1026923526088982556),(591,2531773935528423506101384423571959977234200415936241074182),(592,2535563671855190598990178214346758),(600,1053968771944571042),(605,1035946668396937256),(606,3394597273062768812051),(613,77682081124419699876339860),(622,193529012486176),(623,66498779121444518171295876),(633,1148515772857000080),(637,54707029576822565177204761),(638,815249400431583365),(639,1148547113099509926),(643,13134644787066249257001),(657,1582216129874555527191914881294342),(661,8412553066102185599013),(664,1126031314254446770),(665,1711467374740217964),(667,1148547663124029610),(672,1589806406750896160),(673,1053962173263577112),(674,208915598762029),(681,25502392397),(691,30075568417629788494987425366887571464),(696,1144052859253260407),(701,8707894651364685750405),(702,131407344877742),(703,11806208975238309609497),(705,7969952814327443783833),(714,37783433354957087979618340),(721,115154169269925296734674997),(730,563007134200365101),(736,1153061708111863998),(742,792346912782272820948733657097),(743,1589827848972582980),(760,284375701607084907073009647046406994147816392953593862),(761,2535603290470878943056946906439748),(763,12550791337),(772,3468384238362289315865),(778,1139494271561465880),(779,196271215050844),(782,45037099016153102126063698),(791,2028404381750012634529708617285636),(792,27404360062709763976092039114932252269254893764612),(793,14499438098204019703812),(794,14647012050793696116740),(795,25942680000359466078481550488527759928556655788036),(796,14794766178158820032578),(797,14610172612439680614406),(798,309521885785468466657648517126),(799,8412688192243150135444),(800,139105066270805),(801,93394131737694472273362980),(802,3481897),(803,1531279404347662356),(804,3547417),(805,448179029088805865161474457692),(806,128108406833255),(808,33249297254937698289188896),(809,14462598659850004201478),(810,15532708014095745040434),(811,14794640053176776130566),(812,15938536383717355175986),(813,15089787958356128956422),(814,1703885825068828578298268649308164),(815,3252501),(816,19948530537359028045004804),(817,684616966644113461),(819,1139529467276009620),(821,3449113),(824,139105067114622),(825,3219739),(826,14610226662232278917138),(829,3416349),(831,3514653),(832,3547421),(833,11419197076555677939049360733958707010131013451780),(834,3252517),(836,3252519),(838,3449129),(839,8449581680390569140357),(840,3547433),(841,3219755),(843,3481901),(844,3547437),(850,3547445),(851,3547451),(852,1148555359906414687),(854,311984466277949301900057903110),(855,8523427179288354554002),(861,3547457),(862,69218862436271958973906984),(863,127006345076886),(864,1603340847884836949),(865,959355791340642368),(867,3449161),(869,3514697),(871,140204578537635),(872,774708206148550700),(873,14610298737421724516418),(874,8449626716386507464867),(875,208915598368797),(876,17114833049),(877,3481959),(878,1715922041267822621),(879,2535519103596072255525511036608534),(880,3449173),(881,10330559522983360274454),(882,309517654065484471737508077605),(884,3481969),(888,756693807639068712),(894,3514721),(895,1144003375592931454),(897,15637995689),(898,15385147566807795408932),(899,3449189),(900,3121509),(903,35667370448773718028861510),(905,1026909785281298532),(907,729668911339962396),(908,208915733127260),(912,1035916984536039526),(913,810737003167514676),(916,37783433399989785114329138),(917,89070240825408),(918,729666712316706840),(919,954852191243370580),(920,1130529961582698643),(922,563017029805318176),(923,1053962173800874068),(924,8412471988114417819676),(925,1026913082406707240),(927,1531279404347858973),(928,309517654655852325396332036132),(933,2877899257575767162896),(934,14647012061241271173124),(942,140200283291802),(946,1126029114828538034),(948,126033911292098154231930900),(949,124829560814476053739004005),(950,68727664844848),(952,126459139784872),(953,12949965645805820968966),(954,4685936901221932990496),(957,37783433323425291303297065),(965,8560320691627646886052),(973,1130524467246309524),(975,1135028062309548116),(989,5132021623311875980964822426746908),(1002,1053963823134769180),(1009,8412553061708635938874),(1014,202317522018345),(1022,8032626508247655956217065659154438),(1023,8560320698774942154884),(1025,19647110842792250821607456),(1032,28413003770751811152420893),(1033,4612235516961863991384),(1035,574473397570256385799292502148),(1042,15637995687),(1044,128108607602728),(1050,29230902565526147099770555262764960634806340812806),(1053,202316918038573),(1055,163284725334064),(1059,454910295165706265),(1061,1153061709117382719),(1063,1441187618644926489),(1065,1607820803850928153),(1069,1035948870507216980),(1071,118759269539972),(1082,1585315452513681437),(1083,15504023768),(1084,3416373),(1085,208915598770235),(1086,3449141),(1087,2150158270771006118228631549427716),(1088,3416405),(1089,16980598910),(1090,3481957),(1091,1607817506322817060),(1092,3726638666390144720925),(1093,56494339984083571455552777497518145542),(1094,257511175282179366483094929416),(1095,1053968771944571045),(1096,2097305),(1097,1360019),(1098,180324604911641),(1099,3383655),(1100,17181614233),(1101,2097365),(1102,3416445),(1103,3121473),(1105,1715907196317270048),(1106,1387141124581662740),(1107,3514709),(1108,3121461),(1109,309521886043754398440942379028),(1110,1053962173263855674),(1111,11363649243757330972717),(1112,11363446580124630491177),(1113,10330573028832560971783),(1114,15237560108916392214578),(1115,1711436586065502237),(1116,990910679572750483),(1117,631425288764845945698136006820),(1118,3121467),(1119,8486529193584326156325),(1120,3136185205853278961689),(1121,122060287942854),(1122,563017029805342752),(1123,9482657895311513690246),(1124,1126024166355148978),(1125,208915598884965),(1126,1900757),(1127,9371990951564884222121),(1129,137454121820338),(1130,1053962173263740972),(1132,1139534964633067698),(1133,12752167062),(1134,3383679),(1135,12986931214640713572381),(1136,129757741392035),(1137,118761350283417),(1138,12752142489),(1139,12752216217),(1141,3121521),(1142,118761551610006),(1143,2892117),(1144,194072191909980),(1145,4612235509265148346400),(1146,15571001497),(1147,2892097),(1148,1445707163607171104),(1149,117112082825364),(1150,37782916774043986577195040),(1151,17181761765),(1152,14765695124),(1153,9371972928921044402374),(1154,138554237493404),(1155,2150158270771006118235229424582662),(1156,1585335794217426976),(1157,8560320682280187363476),(1159,208915598884909),(1160,140752992379096),(1162,7859114700806403817619),(1164,954858789118541908),(1165,2629941),(1166,187472907272224),(1168,10478313601414578995212),(1169,990912329042010260),(1170,3416421),(1171,3023205),(1172,55531041824809),(1173,10957748816541682794521),(1174,97867340628112),(1175,140200551514246),(1176,228704593313824),(1177,17114833109),(1178,14295400541),(1179,11342733462),(1180,28134776337527969850263133977852919256965829410820),(1181,1878069769794691092),(1182,208915598639163),(1183,15436783769),(1184,1153061709319864540),(1185,1458311),(1186,1445686270268571668),(1187,19647110842791150504640532),(1189,1062977070912282820),(1190,210469453789357438983471366169),(1191,28413003680668822884655136),(1193,815240603533221972),(1194,1022438076189417620),(1196,454910295971045412),(1198,208915598639155),(1199,208915598770205),(1200,32644797613768524131876905),(1201,75565722854139123649912966),(1203,63140865323836744350787136037151031302),(1204,15384967400829246414873),(1205,1657384043480096785),(1206,114860497212360430954651668),(1207,1387141124581662756),(1208,4612235509264879722525),(1209,1139513522141954092),(1210,54407860560689658593812505),(1211,17047715993),(1212,8560320691625230835845),(1213,10330428905398416384020),(1215,37783433354935644482568217),(1216,114861087508179586827198500),(1217,11946737817),(1218,855776848537370768),(1220,77380661434351023514353845),(1221,1531273906991308820),(1222,563017030409134121),(1223,940942028867007175288410570788),(1224,3514649),(1225,12752068771),(1226,9335097462319832735908),(1227,102761941677051505598177305),(1228,8707903660214080315556),(1229,1157564207623454898),(1230,1144013269854789657),(1231,1144053405183885340),(1232,1900697),(1233,1441187618644951069),(1234,193520220766233),(1235,9298208420038216753177),(1236,56219736377839744511639572),(1237,14497145001),(1238,17181745321),(1239,2695489),(1240,972894631594852445),(1244,11946606655),(1245,1603340847750488100),(1247,11364185258424852193330),(1248,139652540383256),(1249,77682044239945896927051945),(1250,140754603065531),(1251,202318663221351),(1252,2109531549725297279084583215955976),(1253,3394597262068055121952),(1254,3394597262067652493344),(1255,127006345150633),(1256,1589806406750830624),(1257,3800484171886946000916),(1258,990909030103982228),(1259,1031421083302305958),(1260,17181769941),(1261,93392766444406249623814152),(1262,1391669465368264712),(1263,140754468954238),(1264,2398328960301452828697),(1265,1585317652275109913),(1266,1031448572636504228),(1267,9371995421074818834541),(1268,209464213700656),(1269,563017030879215664),(1270,37783433282890696774795284),(1271,309521886043754414385807376404),(1272,977366891314708508),(1274,1148547112965390514),(1275,8052879203663587305158078852440070),(1276,12544339963460102823956),(1278,1139529467276206237),(1279,37782916828106975730884644),(1280,1139539913844867250),(1281,65289853518020815200002196),(1282,217894373831281602579136675848),(1283,217897094025047192737782349832),(1284,52178243294709244506054344116218904602),(1285,1139539913710534820),(1286,118761551593620),(1287,37782326460230224478380057),(1288,227807566732857310913233305620),(1289,1556615),(1290,1126026914529951907),(1291,4685765761137155350569),(1292,386269332112014665571836854288),(1294,68311208692245968312369315),(1296,127008090267801),(1297,855779597316390970),(1298,1144040759390822424),(1299,208915598639181),(1300,15385147558010628513860),(1301,1026913077574344741),(1302,1144034166616768710),(1303,1072106247689573046910525317128),(1304,19647110842789501572743188),(1305,13134568224772870971428),(1308,12544182333623511523348),(1309,202326179381296),(1310,4685765761137155317796),(1311,1585318752055468061),(1312,8707908163811694452905),(1314,8412471985915394564120),(1315,122060287819929),(1316,1153061707239112873),(1317,12752142495),(1318,17047716056),(1320,127005405552804),(1322,12752142483),(1323,13134568226422339821604),(1324,139098757431340),(1325,31435797845051311732924441),(1326,68614657803417266240544902),(1327,983017480915924713164960333830),(1330,1445712660896710664),(1331,306280512950181913),(1332,1144053408070279337),(1333,11363577186163293044761),(1334,1585315453050920992),(1335,19647332217233583620071465),(1336,119686534126683053747314694),(1337,128657491853376),(1339,141304223744064),(1340,2109588496780493158522118276808712),(1341,12544200349672429494291),(1342,10920724719606218129433),(1344,314470320990737138909272211462),(1345,1860053724232704050),(1346,3023177),(1347,1720444884832018494),(1348,562996687027773460),(1349,128456928663761966028488752),(1350,1531270608053313561),(1353,127008157163689),(1354,233653603729456),(1355,11806208975237974138905),(1357,46733606592537),(1358,4058752117309813530649),(1359,1720444883556614203),(1360,129757876101284),(1362,1035953820524650560),(1363,13134568225872584024105),(1364,3984965141016116330525),(1365,93096622617726493577674772),(1366,8486317523306758316182),(1369,1441187618644951065),(1370,131407546204334),(1372,107598382910851810972770345),(1373,1441187618644893721),(1374,175926222856217),(1375,11806208971939237928992),(1376,19647221536769140758618132),(1377,19647221536769141228437524),(1379,193520221200416),(1380,89462576925535985947975705),(1381,11400340065522666471449),(1382,102263104741439),(1383,1062975419295498403),(1384,1720444884832018526),(1385,202317387661353),(1387,448159986293330453932131295257),(1388,11806208973589243617321),(1389,11363577191111498047513),(1390,11806208973589243486233),(1391,17047716053),(1393,25502392427),(1394,15973802153),(1395,193519952715808),(1396,9224173766658688598148),(1397,139100367978524),(1398,202317119479856),(1399,139100368142364),(1401,52292277445516784579969158),(1402,1139510221727825944),(1403,4828217514547808703458181253297458381840424966),(1404,1441187619047669789),(1405,89466672607154294797762601),(1406,11543126057),(1408,139105066909760),(1409,1441187619047669801),(1412,99516809420947),(1413,193528878317600),(1414,9297974259800998035580),(1416,564532698138107373520033136656),(1417,202317388120143),(1418,1531274456747122755),(1419,193520221225039),(1420,119988322805682997972582406),(1421,12544200351321898524740),(1423,76775128311617667678372003),(1424,11364032054123905327124),(1426,118759202431124),(1428,1139539363417989184),(1429,792376530320781444725915140127),(1430,1711436583582261277),(1432,8412706208291128754380),(1433,4612140917727839985689),(1434,563009334029287472),(1435,37783433354930696478933028),(1436,126035128867282862048190484),(1437,119697676230361338299924546),(1438,15503532185),(1439,1585335794015608849),(1440,12148048020),(1441,563017030610296873),(1443,3837377666632240177177),(1444,13134824933800324931652),(1445,1144041313442111641),(1446,169882935853115),(1447,563017031013466216),(1450,2892057),(1451,1125997774250328196),(1452,1022435876964696212),(1453,108313908920452),(1454,139652473864345),(1455,954831296360972316),(1456,4685936901221933056041),(1458,55531041693721),(1459,14899912902),(1460,25692072022796068251238425),(1461,176480005865580),(1462,6862751781111663534112),(1463,3023169),(1464,176478864867376),(1465,3984965130020798726176),(1466,119307212849176),(1467,126458737082518),(1468,1441187619047669791),(1469,14056968488198980911154),(1470,1157541660923494484),(1471,990910679572963476),(1472,14765694997),(1473,4612172464367922946089),(1474,1661864000386105376),(1475,1333101226581327897),(1476,2892105),(1477,17114833112),(1478,983017480915924713164624674820),(1479,980563363679048010365646946333),(1480,1062978720246833316),(1482,84628054252198538839769108),(1483,1148557008368713906),(1485,881506399244266231986234236964),(1486,11843224073220252934164),(1487,1387176308752285716),(1488,14295810143),(1489,15384967394231975297049),(1490,10920724717956950687769),(1492,15369699497),(1494,13577299091390623776813),(1495,1031441425878114438),(1498,202317521879081),(1499,139098757529644),(1501,5192928283521507944916609143275552),(1502,35667370430758769427791920),(1503,17181761705),(1504,3121449),(1506,3984965142665585098760),(1507,118780098020886115820675078),(1510,1603338098971156525),(1511,12987070829527696670745),(1512,12987070829527696941081),(1514,15385147558008480768020),(1516,106690950460167170545598472),(1517,19647110842791150504615961),(1518,120960776315076),(1519,118761551593565),(1520,1801509126556827678),(1522,107598382910851808959569961),(1524,14295810201),(1527,13134644787616005259300),(1528,10330428905398617710612),(1529,1441187619047645225),(1530,15503917225),(1532,15503532188),(1534,15302197353),(1535,810740296265924657),(1538,954846687443263509),(1540,11400650838089365364756),(1541,83566709350441),(1542,92369177747509),(1544,15503483030),(1545,84628054252211733449089029),(1546,1261043632543309844),(1550,6641557529948280266777),(1551,1585317652275404817),(1553,1603340847884836900),(1554,1603350193733672996),(1555,1026937827122905220),(1556,11400650846886532259876),(1557,17114833128),(1559,12013568064),(1560,1062279495530088269697377804308),(1561,8412688192243149996164),(1562,126455380754481),(1563,116559775957041),(1564,1157519670690938924),(1565,15369674921),(1567,702645113142878232),(1568,37782916756040584928665625),(1569,127006345224361),(1570,954862637341638700),(1571,202326179414064),(1573,9371761233896812986494),(1574,99517747994645),(1575,12483272827),(1577,1026919677798326297),(1578,122060287819955),(1580,1035926877187285017),(1581,4381527900319562712592897033412706),(1582,37782916742518789185601568),(1583,1585384180111081504),(1584,140199679353001),(1585,14899789971),(1586,1445712661768962093),(1589,534854477731978012912031408226),(1590,65289853238766847010857061),(1591,68726724730905),(1592,129207918698628),(1594,139654890053801),(1596,124807321895075),(1597,17249058941),(1600,959354691829006472),(1610,11806208971939237928985),(1611,11363446580124294914068),(1612,97867676197011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11de0c080c30231 0x21a0c2c1850685 0xb1a085c0490216 0x14be05f85058556) (w 0xfba2b6c2ff12e5 0x18c11845738b3a 0xde1dc80368aeb 0x1b521dcc04914b9)) (q (w 0xba41a345778952 0x179e2188a208b5b 0x2afa306c01515e5 0xb9c458460f85ce) (w 0x25e00580968c27 0x148a313c2e714dd 0x10b453445238116 0x19b617489f68ccb))) (q (q (w 0x45a1ccc5090731 0xae458f41178a32 0x6c615c81b08a33 0x28c2337c2e917b5) (w 0xfc291467785ce 0x182621586088a47 0x6c209dc2910275 0xb9c57b41b183ae)) (q (w 0xc1418187ac8d0f 0xd7c2a483208d3b 0x1e4c04280a28643 0xc5c02a88e70f4e) (w 0xa418e805b0c16 0x310c3c7435f8a2a 0x181c1af88e7144a 0xa418e805b062e)))) (q (q (q (w 0x239c057879286bf 0xc5c18e805b06be 0xcfa1afc02900aa 0x22dc3a486bb030e) (w 0x1e345fc878f0532 0x1b2628a8b428d3f 0x1e443648c750f1d 0x28943c9869f060e)) (q (w 0x1542c786070f4e 0x26821afc35f0052 0x18b447f469f8a02 0x1b5630389768d93) (w 0x2cf4404435f86be 0xeaa38ac0550f92 0xeae014835f00aa 0xeac3c7830b17f1))) (q (q (w 0x1543038a250f26 0xdd21d5c35f0052 0x41c21883e71696 0x1f8418687ae8e67) (w 0x201c1bd892908b6 0xf9c43b842506e2 0x1ccc40481070862 0x1c521bdc0550b26)) (q (w 0xd7c1d5837b0e66 0xd7e01485b30c0e 0xa6406185150449 0xbec3d6422585da) (w 0x1f0c28a808506f7 0xb740fc82250c16 0xabc18b82df01fa 0x89617e835f0052))))) (q (q (q (q (w 0x8941d5c2ed09f5 0xeac1af422586be 0x8941d5c05b063a 0x90c03d8868844b) (w 0xd7c30385710fb6 0xabc01485b30b1e 0x1b2419144fb844a 0x13ec63a87dd0852)) (q (w 0x163c1af8607044a 0x8444ba42258052 0xc8e014822506be 0x10a41de84630175) (w 0x31d43e440bb8a8e 0x16cc11288090646 0x896303802900aa 0xc8e11282ff0755))) (q (q (w 0x109c22d89cb0fe5 0xeae0c687c10612 0x10a4546845b1239 0x6341d58bf90f56) (w 0x164c2d980af0616 0xc8c112835f0052 0xbb417487c8844b 0x894022835e8647)) (q (w 0xef602a80288757 0x25d2034c15b00d1 0x56e1af8029044a 0x20240ad8a9317e9) (w 0x89401480550b66 0x1c8a2b8cacd09f7 0x8cc01987e103a6 0x143c32882850526)))) (q (q (q (w 0x224c2b4818d100e 0x82428d8ae5022e 0x16cc404815b177e 0x8941af83ab0052) (w 0xce1de857109f6 0x9020adc1070f4d 0x7c4169422583ca 0x15bc042423381ce)) (q (w 0x167c0a285ee810b 0x227436d81f909c6 0x1d4425485190d4e 0x1dd439687550e9e) (w 0x3cc06f831d153e 0x7b417d8b410f2a 0x15bc14c80850f22 0xabc30383df0a16))) (q (q (w 0x16cc26b85c50bd2 0x113405987a2810b 0xbf418387910a1a 0x1e84042878d01e2) (w 0x17142f480330c0e 0x5162d98288810b 0x21604282418c0e 0x18b447f898d0f45)) (q (w 0x1e942e285e90c0e 0x17a436a4085810a 0xbfc3ca4085810a 0x27f43c681870eea) (w 0x1cb21afc299085a 0x2dca1d5c0f301be 0x61c18487910a96 0x21dc3c685010f46)))))) (q (q (q (q (q (w 0xa6421689fd119a 0x1e9c057835f0f4a 0xd7e01980850f42 0x90443285e710dd) (w 0x216019808506be 0xef643184311695 0x2141de843300cd 0x84401986070482)) (q (w 0x2fd43d2406786be 0x10b45d487a30372 0x19943d340858f1e 0x181c3d0878f010a) (w 0x218a042c0670066 0x181c3eb8b3d028a 0x3ac2198b24828b 0xcc0428067028a))) (q (q (w 0x1846194067855e 0x1540148b74810b 0x2f0422341458f26 0xd7e3038a4c8483) (w 0x1e421dec5e9028a 0x61c1a18c650606 0xf7e288829905ce 0xf7c226c3050f19)) (q (w 0x8445228a3d0f2a 0x61c22643df8f46 0x2ed439386bb0686 0xa642b78b610f2a) (w 0x21dc3d2444d85ce 0xef43d383df089a 0x19920a2c793028a 0x1e3c1de87a70c0e)))) (q (q (q (w 0x15401487a1028a 0x20120a2c0670f26 0xf7e03383bd8066 0x113602a86070511) (w 0x20221efc14507be 0xa242d984fb8bce 0x5141ef844d0c0e 0x135c3b8406780ce)) (q (w 0xf7e26b893e828b 0x1794226c3630805 0x16c228cc5a70bc6 0x100c5ad84030986) (w 0xf41a644c38d1e 0xa5e14b81848ae3 0xdc1b683b704c9 0x151c1208b8686db))) (q (q (w 0xa443288610fae 0x151c4298a328483 0xcc43288610fae 0x9da120c2410b22) (w 0x1fbc18387bd16d6 0x1f5c2e281c30a8e 0xcc402886510c2 0x218a120c0670482)) (q (w 0x21943038c750372 0x90401488610052 0xcc63a88628373 0x90430381b90b66) (w 0x154303809e8373 0xf5c48141b98372 0x9bc5014241885a 0x2c406e834c876f))))) (q (q (q (q (w 0x2e241c045918806 0x26bc54b4593892e 0x2232305c299112a 0x251419e468f851e) (w 0x1a9e17481810182 0x111a364ca830d35 0xa6444644478a8e 0x164420246d5838e)) (q (w 0x6e43038ade8b23 0x2c6405c8a5e8373 0xa3c503466d8cda 0xbb417d80fd0fde) (w 0x17446d818d0856 0xc5c01988050fae 0xbec2b387ee8db7 0x1740c6842b05da))) (q (q (w 0x1b6c01988050fae 0x305405a80b28acf 0xbb419e86b50cd6 0xcc40287d7031a) (w 0x181c2b3805b063a 0x181c03d81b900ce 0x15404f40b38372 0x2ce30380b30373)) (q (w 0x159e46e8ba115a1 0x1b6e02e8181140d 0x1c5628485150fb5 0x2ca336c2e90cd9) (w 0x12a41a640b3885a 0x17945ee80b10b62 0x2d9c51680a70882 0xadc1ba811111da)))) (q (q (q (w 0x3e2088c3d70106 0xd7a07cc3d70106 0x70c34740b38166 0xede07883b686bf) (w 0x1a3e22983d113d9 0x7122f1c5e30ec9 0x71608682e9015e 0x201c289805d06bd)) (q (w 0xb32399c18d0f92 0x6e41de476793b6 0x1ccc2b643bd8c0e 0x21e405a8a5e8e67) (w 0x1f0434587bb01b6 0x4ec5c382b706be 0x1d6c3da87b900ba 0xa4c33787ab0f7e))) (q (q (w 0xf5c2168a2b17fa 0x30460a40db860a 0x1ad439c866b0277 0x1740c68343111a) (w 0x1f1a1afcbfd0532 0x1ccc06d835f0606 0x71418f83bd060a 0x19941de40db815e)) (q (w 0x36e30380db015e 0xadc46c84a50221 0x2bc1de83d7085a 0x181c18e805b01b6) (w 0x25ba057c0b300ce 0x6fc3b340db838e 0x175c2ec844c8223 0x25ac54041c58b4e))))))) (q (q (q (q (q (q (w 0x12dc374848108fe 0x27244a7865106b2 0x6342158a670d6e 0x21843bc8839152e) (w 0x17417680330532 0xdc45d0431d8a2a 0x1bf4215860b092e 0xbb414c83410d72)) (q (w 0x19c057831d031a 0x147c276899a863b 0x233444d82af0482 0x181c01987d707ae) (w 0x184218fc31d0166 0x166c3a6887506ba 0x73c380875508fe 0x1a9c1e980fb02be))) (q (q (w 0x57e02a818d0182 0x199c18280b51351 0x1d7c3e9815f0f56 0xc8c215818d0f9e) (w 0x15404f842d0fb2 0xc74303831f0f92 0x27e03380b3015e 0xdc42b7836b10c5)) (q (w 0x1454305818d0ca2 0x2bc30380330532 0x57e033809f05da 0x3e418ec87706e9) (w 0xd06303842d063f 0x1f5a0afc09f02be 0x27c0af80330682 0x143c61b8a5a813f)))) (q (q (q (w 0xbec01988610fde 0x271c1cd858a82bf 0x1d4437e86e9092e 0x143c2b78a870ea6) (w 0x233c27a89c28683 0x2efc28d82af15ca 0x634215834110c6 0xcc43087791072)) (q (w 0x181c0af805b0ba2 0x2be04f80af00ce 0x6343ba8309186d 0x218c2ff8aa082bf) (w 0xbfc02d803302be 0x19c05789ad03ce 0x19941de809f0166 0x27e0598607013e))) (q (q (w 0x1f82057c2fd06f5 0x2ce05787af0602 0x5220afc0170791 0x114c58d406980d2) (w 0x1d340dd82c48683 0x72c16641bb8c6a 0xd660dd81cb81a2 0x289a0b6c5c902d9)) (q (w 0xe9c31c435d88c6 0x17d45148b150b8e 0x22740b688810bde 0xdee07e88da86bf) (w 0xe6e49d86f7179d 0x5ee0bd85990dbd 0x23c01083af02b9 0x1924340811f029a))))) (q (q (q (q (w 0x22dc2fa89f90dce 0x5ec02084650186 0x841d4815c874f 0x47c0a683f1011e) (w 0x1d0c32486810dc2 0x119406183a70e92 0x22da0aec17b0082 0x1acc440889d13f2)) (q (w 0x1194061815d0686 0x5ee057842902bb 0xd0a1d3c0c31275 0xe9c359817b04d6) (w 0x2543e340af815e 0x2bc17682fb0fee 0x17d2057c09f021a 0xa4c057417b8ab2))) (q (q (w 0xe9c2a78c5c874f 0x2543e240af815e 0xe9e17782fd023a 0x1194213893b1261) (w 0x2bc17683a70186 0x2be0c6809f021a 0x2ba20bdc46302f5 0x2d02076c0ed05b6)) (q (w 0x30c1cd43af81ee 0xf040c682fd0f72 0xbb464a40af815e 0x189420985bc877b) (w 0x7945a043c991b6 0xb6c4c98ae901da 0x116439a40ed855e 0xb6e02d85cb031a)))) (q (q (q (w 0xf141d9839704a5 0x318408582a10132 0x2bc16d4099801e 0x57414980b2815f) (w 0x2bc400826b0526 0x94e04a832282bb 0x259a0b0c15902c1 0x2f5435942db8e86)) (q (w 0x1aec42780b28647 0x2f441cd87010186 0x5b45f0439b831a 0xd0c359889d06be) (w 0x27c1cd816502ba 0x1164213818d1002 0x1cd20aec05b015e 0x11640c6815d0b96))) (q (q (w 0x16b4057810d04a6 0x94e086825282bb 0x2bc04f85ad1019 0x178440f40af82ba) (w 0xdcc24b415d8baa 0xd7e32b86ef1316 0x30c335837b0231 0xbf442787c30d6a)) (q (w 0x2bc18b818d01fe 0x237a07fc05b05fe 0x15b43d7884f11ee 0x18ac312847d060a) (w 0x1fe418b80af1016 0x109c057815d01fe 0xc4c4d3805e81ff 0x3b400e83e90f86)))))) (q (q (q (q (q (w 0x4243c3899318c2 0x1f720aec2af11b6 0xc5c0ae837b9536 0x2bc40580ff05de) (w 0x1c6038826482bb 0x2d944d384d110d5 0x745a0806b0076 0x236c0848993044a)) (q (w 0x1694057831706f6 0x576057880b02ba 0x1904112c62b0791 0x70c10f4265813e) (w 0x1a423b437b8a22 0x99618b826480d3 0x201c40480ad14b1 0x1f22056c9ad177e))) (q (q (w 0x2b6056839b9536 0x1924340825f00d1 0x237c38080698d76 0x2b43d780c308b6) (w 0x99c312856908fa 0x63440083190c56 0x57432080ff04ca 0x2b62138317013e)) (q (w 0x3fe29a827d0af9 0x1aa20aec77306e5 0x2543ee42658ad2 0x190418b822484fb) (w 0x2bc05682ed04fa 0x2b4129809f021a 0x32404f835e815b 0x63435186fd114e)))) (q (q (q (w 0xba418b818e844b 0xc043fa43b38192 0xecc33586b5109e 0xf160c680af05d2) (w 0x2b6c3518991031d 0x63e06482e9062e 0x1f0c334845b0ed1 0x63c40f83c50766)) (q (w 0x109c05680c905d2 0x2e8a0c7c0af031a 0x97c1af43b38e9a 0x229c42c8785013e) (w 0x58443e86b50dfa 0xa9453586a31322 0x2b417480c9084e 0x2bc15b881f0632))) (q (q (w 0x5720c7c18d031e 0x1aca02cc49700b2 0x97c02886ab0766 0xba404f86ad064e) (w 0x2b0c047822480a3 0x47c0b0805115b6 0x962028c0c905d2 0x1eaa047c6e301fa)) (q (w 0x73440887bf135a 0x19dc4a689470b42 0x2b406482e90526 0xc140c6862508fa) (w 0xc5c04f86410c56 0x124a0aec427031e 0x1a7422d87690dee 0x189423e842702ba))))) (q (q (q (q (w 0x63c320818d0c56 0xc5c05682e90192 0x2b9c028415d813e 0x32417484271166) (w 0xf8408684270692 0x1bf445389910632 0x57402d8adb0d46 0x1a2056c18d015a)) (q (w 0x1c0456340698186 0xc2c22587c500d2 0x109c0c6885d0c0a 0x190417f88210632) (w 0x2b404f80af10e6 0x1a426080c680d3 0xb742d884ef035a 0x16f42dd88db0822))) (q (q (w 0x21cc3208317055e 0x1a604f80ad015e 0x26b43e28b6510d9 0xb7c3ef810901da) (w 0xc5c157806905da 0x27c05788730c82 0xa4c5614069815a 0xc1418688210fee)) (q (w 0x2acc1358050818f 0x21743c486b30cd2 0x63404f80ad1092 0xc143e24051884e) (w 0x1da456d845b1042 0x324213805110f2 0x21cc034880d133a 0x1a6056809f015e)))) (q (q (q (w 0x2d94436851d09a9 0x312c37f8b410076 0xc2c3e281311326 0x21cc17f83e1021a) (w 0xc5c30088db0212 0x2b404f80af10e6 0x1da402840ed80d2 0x267406387c508b6)) (q (w 0x2b4439880d0192 0x27c0578427031a 0x21cc03485ff01da 0x14604f80af015a) (w 0x1262034c8a30bd9 0x10a40c684590a82 0xcac16e40ad80a2 0x2d04101806a815f))) (q (q (w 0x20ec43581e706ae 0x1f7442786b70dd2 0x1f0c18387f5021a 0xa3c56b406b815a) (w 0x1f0c18387f500d6 0x23a035c051015a 0x2da435a805b0cd6 0x2b4405818d067a)) (q (w 0x3ea035c05100d6 0xc2c035408f88fa 0x26b441d87be815b 0x31c54d87aa818f) (w 0xcf435b86e915d6 0x18ac028818d00d6 0x2eea056c06b015a 0xe6a063c5890ad2)))))))) (q (q (q (q (q (q (q (w 0x296441d8807135a 0x1adc37487af00d6 0x2b4028818d067a 0x16a056c06b0c56) (w 0x26ea076c05116d2 0x6342bf415d839a 0x1bf426e862482c3 0x58407686b90656)) (q (w 0x1904028818d084e 0x18ac056809f00d6 0x6345b6406b80d6 0x94c3d5848b05fa) (w 0xbb4028810d012a 0x103c12940ad80d6 0x434056827d012a 0xeba035c06b05da))) (q (q (w 0x83c00b800f0342 0xabc46d82e1065a 0x3b6191833c815b 0x2b1a0b0c8f90679) (w 0x116c0c080510a82 0x16f42098988831f 0x8960c7806a835b 0x6b2191c0c31511)) (q (w 0x2b4191827d0c56 0x1ac129814307c2 0x434112809505da 0x9f44148c2a815b) (w 0x30c0568a8916ca 0x89408682ed00d6 0x2b62cd88ca80d7 0x18b42fa89e70b75)))) (q (q (q (w 0x27c03585e908b2 0x15ac1bc84ea835b 0xb840fc820910e2 0x9407e899710fe) (w 0xa942cf85a10552 0x14bc371811f1316 0x1540648a6b03ee 0x63c3e2830b101a)) (q (w 0x21743c481ad10e6 0x21e435888971092 0x19ac359889d1102 0x1ae437e8a6d0d6a) (w 0x109c0c68051067a 0x1f7a012c09f00d6 0x1ac04f80251536 0x31041d38820804b))) (q (q (w 0x90c2a385990b96 0xbb4214899d055e 0x1ac04f8025021a 0x47c03d886c823f) (w 0x9417687df10e6 0x1f1203dc09f00d6 0x2aa208fc30b04fe 0xa4c08f418f8a96)) (q (w 0x267403d83090fee 0x14404f806b004a 0x1462cb8a32804b 0xfc2035c1b312b1) (w 0x10c269407b91de 0x6b60e68c22823f 0x1b4c16380b90375 0x21e42cd88ae83ef))))) (q (q (q (q (w 0x213c14986b312fe 0x11740fb42258aaa 0x15142f685f50b36 0x31e37480c683ef) (w 0x227416380c503ed 0x1acc2cd85c910f2 0x153c149884f12fe 0x1b4c2e48b3a83ef)) (q (w 0x9f6284858c8487 0x10dc31c86eb08d1 0x9421584970932 0x80c4a94323831a) (w 0x79c6308b410546 0x2012151c51d055e 0x1de442682a303ee 0x16a151c0251072))) (q (q (w 0x20142e5832785fa 0x218461b822512fe 0x9443282a3004a 0xa8e13e886e844b) (w 0xd264278b6f1075 0xa4c46685010b19 0xd5e42786b70dd2 0x1bf41914225844a)) (q (w 0x154442c88450d72 0x50c2a7884f0a7e 0x131c2044225844a 0x3c416986bd0b62) (w 0x15c2044323855e 0x1f2407886bd0646 0x22742fa844b03ee 0x1f3c3e9884f0d66)))) (q (q (q (w 0x153c01287d70ebe 0x172c149897e80af 0x1f642aa82fd00b6 0x7dc3e4405780ae) (w 0x1f4c3e7875f00ae 0x1fba02bc2250fba 0x264c36841f79876 0x316c30f810901de)) (q (w 0xf5c44d8b67083a 0x1274381850f085a 0x23343e3851b0fe6 0x1f1c0fb87f10fde) (w 0x151c02b87f5004a 0x1fd43e381f70fe2 0x2f3202bc02500ae 0x201443181cd110e))) (q (q (w 0x2dc442741f790c2 0x11d430285390526 0x2efc2ea802503ee 0x7de61585010c56) (w 0x7dc112c89b0fdd 0xc1402d8025135a 0x31c35b41f78c56 0xa4c0c6884f0856)) (q (w 0x175431586050a72 0x7dc3eb87c708ea 0x15e01280570616 0xd5a063c5a51175) (w 0x1ef43e187ad0a9e 0x227c2fa41f7804a 0xfb2191c54f109e 0xd2443043578856)))))) (q (q (q (q (q (w 0x2eea1a4c025135a 0x22921afc42b1476 0xc8a1bcc93d1152 0x1fbc432839b88c2) (w 0xe9e02b80250f7a 0x1f5c1d3862b0691 0x226c1a4c0250fde 0x21ac2a582a2874f)) (q (w 0x213c35b86e90736 0x151c63742a38526 0xabc4b18a02875f 0x1fd41d787f08767) (w 0x10b45d481f70546 0x1bda0fbcbf90c56 0x7dc1a442a397aa 0x1f720fbc057074e))) (q (q (w 0x7dc3d587c70736 0x15e02b83a70c56 0x1a0a0fbc36309a5 0x149404e8439018a) (w 0x25bc49e85ed0336 0x227417882f3114a 0x1ac4359827510f2 0xd2615385cb067a)) (q (w 0x21f422e844f05b5 0xb6e45283791586 0x1ab2038c1e100e1 0x1621d3c28d053a) (w 0x1a8c37e849908a2 0xa9c0c688a5140a 0x17c41a140598856 0x1a0444e8add078b)))) (q (q (q (w 0x126438086f70d76 0x1de4426842b08c2 0xf260c080251072 0xf121e9c54710c1) (w 0x19ac33d889d0d6a 0x236c07e81190cd2 0xf160c083170636 0x16c18383c90f79)) (q (w 0xf26012880505f6 0xfb61a4831b05b5 0x21e444e80ad058d 0x218421581190cd2) (w 0x424397805f0a3a 0x292c4c98a2301fa 0xadc19585f704b2 0x9540c683ed00b6))) (q (q (w 0xf2441c8779109a 0x219402b80250fae 0x77c5a040ad804a 0xe4635283908233) (w 0x1d221e4c2bb14a9 0x13c465842b145e 0x81c4eb823110c2 0xfb60c68025053e)) (q (w 0x218c43081bd046d 0x194c528851d0c66 0x213404482a100be 0x17e0f088390ef2) (w 0xb8c243820916ed 0xfa408589190b5e 0x1cbc0f083ed00be 0xc6c50989930792))))) (q (q (q (q (w 0x6341a483170632 0x1de4426805704aa 0x172c01287d71072 0x20143de830100b6) (w 0x943eb80570232 0x201460280c50172 0x219405680b50232 0x15c012810d0fae)) (q (w 0x2b6230849880bf 0x233423e870316cd 0x204c1808c4e87d3 0x2c4055844b0f5e) (w 0x10ac40387230a8e 0x4244c983b31016 0x23b423e86190c3e 0x2ea4041870316ce))) (q (q (w 0x10b41eb889b119a 0x205a1d9c05f00ae 0xfb60f1897906a6 0x10121f8c55d1721) (w 0x6221e5c4070796 0x16ac50e4189853a 0xc04482440f8b5e 0x2ea404883b90962)) (q (w 0x273c12c842d07ae 0x15c1958993056e 0xa7c08543b980be 0x26416b813f0462) (w 0x30cc01b803502a2 0xde405a863f080e 0x20c5d485910896 0x264c21688ed07ae)))) (q (q (q (w 0x23343818b670c3e 0x2c438b40359136 0x23ca01bc44b08c2 0xd40c680370856) (w 0xf5c02d80570b96 0x11f421688ed0212 0x1c0c5b3861f1326 0x1c0201ac89b119a)) (q (w 0x125c18c831b0722 0x10ac07d8189003e 0x1e14435801d031a 0x264c01a8859108a) (w 0x3f4084847d0c3e 0x2ea438188ed16ce 0x17c216889b119a 0xecc1dc805b054e))) (q (q (w 0xd60b28494803f 0x1acc37b8ab3074e 0x30423080ed17aa 0xbec3e483010f56) (w 0x1d7c3e9860700ae 0x7c3ee818d05de 0x17745d78764806f 0xb6c05a83cb080e)) (q (w 0xc1c3e483490636 0x1f4c3b0805704aa 0xdc02d875f0f9e 0x6343ee842d07ae) (w 0x23a041c01f00be 0xdd42158b67078a 0x7b41698877016a 0x1d7c3e787d3055e))))))) (q (q (q (q (q (q (w 0xde2047c461085a 0x118404787c90182 0x1f7402b80830f56 0x17c01b805b003e) (w 0x1ff412f893880bf 0x31405c81bd0c6a 0x1f2415388a5058a 0x1d7c3e787d30916)) (q (w 0x1d2435d8add0d4a 0x1eaa041c5cb1196 0x1f6439d808318de 0x16c02b825500be) (w 0x7e00f87dd006e 0xa3402c86b515b9 0x30144528ac310fa 0xc0c02d8309100a))) (q (q (w 0x1de418687bd0302 0x181c012810d109a 0x7c02b862b1136 0xde0e38226803f) (w 0x1f8a02bc1091229 0x1662f785f50b96 0x3c44fa842d0795 0x1ba441d405f855e)) (q (w 0xf3402c80838e8a 0x112c3ea8a7311aa 0xabc4a1835280b3 0x2d0401e88fa811f) (w 0x17742d884af011e 0x17c02b82af00b2 0x11b415780f10286 0x53c18382fd08e6)))) (q (q (q (w 0x15e1578b56807b 0xd4201ec3d70079 0xf4480405983ba 0x7c402c403d81e2) (w 0x17e2aa898080b3 0x1f94407855510f5 0x30ca047c82d1062 0x27c3f240998866)) (q (w 0x3b6101860c818b 0x3ee14480550ff5 0x2f72085c29106f5 0x1a4453e414f885a) (w 0x175414441898e4e 0xb5e5c586648463 0x151c11b8c29173d 0x20c42a38c2885b7))) (q (q (w 0x29f40ed8afc8693 0x39406e87970e56 0xb5a1bdc0390366 0x2fe441742d7885a) (w 0xc540f1882d184a 0x1a8444282d71062 0x1fec05a81b3059a 0xe439580dd05a2)) (q (w 0x254331883285af 0x1cac06c82d70723 0xb5e16887fb0072 0xb96172832b02d5) (w 0x1a84442851b08dd 0x2d40d983a7859a 0x75c41681d30fca 0x233416887fb05ae))))) (q (q (q (q (w 0x198c1d343b3812a 0x2d40d983b31066 0x75c41682d10ff6 0x233416b81d30fca) (w 0xe9e2198b8a83af 0xc5418785db05c9 0x1540eb80e50512 0x68c0e981a1002e)) (q (w 0x1fec16b81a5034e 0x1d0c223401785a2 0xb34186887d1062 0x1fec05a8c0d01ea) (w 0xc442f082e48347 0x6840f98261046a 0x12cc0fa81a5034e 0x20cc00b82d10072))) (q (q (w 0x2e5c1fb86048343 0xb320ebc8830c56 0x6cc0728c0d0692 0x20cc0eb87fb016a) (w 0xe40fa81a7034a 0x5c25981f304c6 0x20cc0eb81a105a2 0xe40fa81a7034a)) (q (w 0x5c25981f304c6 0x5c3e6851305a2 0x181c14481a28343 0x12cc0f982350342) (w 0x1fec02a80390366 0x1eca0d0c01705a2 0x2644322837b12f6 0x303416686a30d42)))) (q (q (q (w 0x2d40d981a38f2e 0x5c3e682d10ff6 0xa220d3c1a1105a 0x76c18a81f38c56) (w 0x69c06c80e50e56 0xb443fd80550072 0x3ea0d3c1a1105a 0x6cc0d1860705a2)) (q (w 0x1f3416887fb016a 0x3ee0d0882d002e 0x69426481d70629 0x1cac2dc84a903b6) (w 0xe406c80e50866 0x69c0d0882d05a2 0x20b40d180fb1066 0x1fec05a81b30342))) (q (q (w 0x5e00b87cd05a2 0x3ee17b827b0499 0x30441584750f65 0x943d441a18192) (w 0xf9a0d1c09f10ce 0x41c5c585bf104a 0x69615784311306 0x69e3f28afd1591)) (q (w 0x1584204801709a5 0x169c2eb8b011652 0x147452041d78b4a 0x8d615388ae83eb) (w 0x25b2126c18d06bd 0x872130c881113a 0x9840c186f708ca 0x876061842708ca)))))) (q (q (q (q (q (w 0xdca131c3911819 0x153c2fa427b8dda 0x203c17e87b285af 0x17d42e5846105cb) (w 0x231c44c42f78bda 0xbde2a382f6861f 0x260a188c6d91065 0xa242d9882f0416)) (q (w 0xbdc41883110c0e 0xacc32386e10e86 0x35c07387b30e56 0xbde41680b501c6) (w 0xc4621882af1649 0xa2c48342f785ee 0x2bf42da428b8536 0x187416943498fca))) (q (q (w 0x11f420c8c55079e 0x2cb43a386fd0922 0xc1c40787b30b96 0x14041a482fb03da) (w 0x21dc2df87cd06ea 0x11642128431021e 0x69441842f785ee 0x3ac18841a585ee)) (q (w 0xc460d2882b05ef 0x1eca1a4c4a90ffd 0x48c12c435f843a 0x6e60dc883286f7) (w 0xfaa1c8c8910f2d 0x25460643b38abe 0xf161578aac8773 0x2c821e5c42d0371)))) (q (q (q (w 0x18ac0dc43e79816 0x15942ae8a7287d7 0x9660838258883b 0x238a18fcb8b063d) (w 0x10e621889830b5e 0x1d040ca859f0b29 0xf2e30383ca889b 0x9400f889b10cd)) (q (w 0x9741d484be88a7 0xd4420144638aae 0x6c0088019069a 0xecc3f243a38746) (w 0x241c4b381848767 0x616571845508ce 0x11a62ee85310c45 0xad615a80df1405))) (q (q (w 0x21fa16bc46105ad 0xa220dac1b50382 0x1541ee8419090a 0x5ec0b686d28383) (w 0x12944cc417b8a8a 0x11de05c850488df 0x11fe492889d131d 0x68406489011055)) (q (w 0x1e5c0df82c9016a 0x2b2c2cf8211181a 0x8446068797037e 0x1d0441842c98522) (w 0x6fc2cf82c90903 0x152c2888211181a 0x6fc5d287968593 0xb2455c870d0d22))))) (q (q (q (q (w 0x844606854b0a22 0xa9405788328593 0x42c0fc82a7101e 0x167c55c870d0d22) (w 0xb22085c54b0a22 0x15408586070512 0x2bc278851e8217 0x18ac15b89c51856)) (q (w 0x42c16484810512 0x15425985110a96 0x12e2085c1bf0422 0x17a240c5470a1e) (w 0x17e44e89250386 0x16ac1ed811f06a1 0x10e0218ace823f 0x1e94249c095003d))) (q (q (w 0x7c43844b78fb6 0x40c3ed44bf813e 0xbcc45e85ec8983 0x7ac0ec8720898f) (w 0x218c01287a48993 0x13ca26ec0f101c6 0x13ae15c82030aea 0x1fcc36b82fb1039)) (q (w 0x23f4359854f113a 0x13b623081870686 0x1d2435d843f067d 0x13c60c386d709df) (w 0x13c4282c2591039 0xabc16984dd0f82 0x27c438862b10de 0x1ad4335897a89bb)))) (q (q (q (w 0x21c228fc27705da 0x943d2809f0db2 0x13c440e4531905e 0x153c3f9845705f6) (w 0xabc2808299166a 0x115e22c80250f4a 0x7c40ee81010e41 0x16ec14c84dd078a)) (q (w 0x943d287db08ae 0x48c49b872088af 0x79c03f8ba91612 0x1e94157845709fa) (w 0x1c1c2404457804a 0x17d42f987430b2e 0x10941ad850f0a8e 0x115c43484dd88b2))) (q (q (w 0x115e417853110de 0x96c2f0823b02d5 0x1fcc1898699062e 0x13243a4849b067e) (w 0x4042fa864b0d66 0xf1414c854708fe 0x140416988690366 0x23d444c80eb118e)) (q (w 0x61c3ed82af0f06 0x21c401e87c108c2 0x13b20b5c86f013e 0x21c401e87c10532) (w 0x5ac3d282ed013e 0x31ba0b5c7db10de 0x5ac417423b8a9e 0x8ae219822a82d7))))))))) (q (q (q (q (q (q (q (q (w 0x12ec1d783b70f81 0x1e9410882af0f06 0x21bc0b5842d0456 0x27c499887082d7) (w 0x218a0b5c16b105e 0x47a0b5c16b08ae 0x49a08fc3d907f2 0x116c4f1412781ae)) (q (w 0xede12288348457 0x307c13581650195 0x1a944d18af911be 0x1da437386b30dee) (w 0x116c06784250e7e 0x9ae15382f482cb 0x9da1e2c3d713a9 0x118425f8bd50d66))) (q (q (w 0x20bc62c830310de 0x5ac40480d90f4a 0x9de18087c1016a 0x130222bc03b029d) (w 0x1d2435282cd117e 0x202425985470bea 0x14642d8447f82d6 0x21a40ed811f0952)) (q (w 0xaf405a878308fe 0x21bc23084330e42 0x115c13b80f50606 0x11fe18087c102d6) (w 0x1f6c260c2e7105d 0x5ac40481030993 0x9dc39080f508fe 0x40e0b5830108ae)))) (q (q (q (w 0x15410180af0511 0x20242648203857a 0x3a406c872102d6 0x1ad44d1882e84ef) (w 0xa440df82cd10fa 0x1f6a15ec16b1012 0x5ac40482bd0406 0x1c8407287c1016a)) (q (w 0x1fcc13b80e901b2 0x19dc25f42038206 0x20244178c59031a 0x40c3f980b502d6) (w 0x1f6a081c2030f4a 0x1141758871012a 0x9de4d687da8407 0x1e940b582031011))) (q (q (w 0xaf655d84be8407 0x1e941018ac1096d 0x21c449f816b1012 0x207441780b5013e) (w 0xae42d841038206 0x20ba23fc4a908af 0x13263d284b7804a 0x2e0a276c10310c6)) (q (w 0xa6441744f18a9e 0x116459c871d0b1a 0x202402a81f310de 0x146628a842502d6) (w 0x297a298c5c90d1d 0x302429886d30982 0x109442a88410f02 0x14f40b5880908b2))))) (q (q (q (q (w 0x21bc05a85190a9a 0x5ac404805503e6 0xf3c21884188a33 0x124423e837513da) (w 0x116421282610dee 0x21a41bd8ba88833 0x207443886e50a8e 0x172c2e2837d1422)) (q (w 0x2d420c859b0b32 0x1540f9886f08b2 0x1f6c212816b1012 0x40c43184ed0a32) (w 0x40c43184c91122 0x1c8449789928207 0xdee3c1806100c6 0x24f21bec2991345))) (q (q (w 0x106618d83190942 0x216a056c1870159 0x17d2250c103084a 0x151c22c84ed8b46) (w 0x12845c584bb10de 0x20bc17380550512 0x1466218816b1012 0x18c1bd82bb09e5)) (q (w 0xb1418d83b686f7 0x1aec3528bf30a5e 0x116449e4535854e 0x21bc0f989408a83) (w 0x1d242c685390a82 0x21043c085350e4e 0x202402a828910aa 0x20bc14c851902d6)))) (q (q (q (w 0xc043f945518a2a 0x1f6c2a885048aaf 0x202402a828906f6 0x153c2ab437b82d6) (w 0x11642a085f5103a 0x5dc218812e8a0b 0x14642508103139a 0xdee417845906f6)) (q (w 0x25bc48480d1066d 0x1bf415385cb06f2 0x1d1c40e82750d4a 0x1414180873d0e92) (w 0x12f442a88410f02 0x20bc28c84a108b2 0xdec61a816b1012 0x33c15180ac86f7))) (q (q (w 0x1464250837b0f82 0x5ac404882f08b2 0x21a40b287c08547 0x21043c08563061a) (w 0x5960b5880910aa 0x2074434853504ed 0x1f04492830502ba 0x163455487270e3a)) (q (w 0x14e40b287f3186a 0x7cc61589410a02 0x21043c082a310de 0x202402a828910aa) (w 0x57628c882f02d6 0x216a0b2c1f31121 0x216c264810302ba 0x226c43141038206)))))) (q (q (q (q (q (w 0x5ac404834702bb 0x11d425b886284ef 0x9de13b886f0206 0x109c3b486f71349) (w 0x202406081030896 0x9dc3e0818302d6 0x1724369415d82ba 0x19b42a6853d0bde)) (q (w 0x21e444e886f0bea 0xaf443886b30c56 0x21043c0809f097e 0x112c0b5880910aa) (w 0x576417815d0206 0x20240b2c05502c9 0x9de0ae87a502d6 0x5743d282590511))) (q (q (w 0xa8e0b5880900aa 0xf941aa840710c5 0x1543948481079e 0x5ac40481030896) (w 0x5dc62f42bd816a 0x28341fa8085025e 0x24f41ba87470dfa 0xa8c40e8379016a)) (q (w 0x1e940b588090896 0x17ca042c10302ba 0x214431437b884a 0x143c15e84b506f6) (w 0x25bc38383790b96 0x1d2435282a70a8e 0x207449e874310d2 0x2024081844b0546)))) (q (q (q (w 0x5743d2843102d6 0x57408787a4810b 0x152c52b4085810a 0x1e92151c8af039a) (w 0x214437815d02ca 0x20ba042c16b1012 0x21043c088630a6a 0x112c49e874910aa)) (q (w 0x207404287db0206 0x5ac404827710de 0x5760ae87a5127e 0x21e444e80bd171d) (w 0x14f42a6837d0d66 0xaf418087c0857b 0x1fcc4178299166a 0x9dc437871509e2))) (q (q (w 0x1e0404287db02ba 0x5ac40488551082 0x1304042c1030896 0x16f20aec16b1012) (w 0x14042df41f383e6 0x218c21284ec84ef 0x40c225816b1012 0x24fc4378547010a)) (q (w 0x1540f9815d0976 0x80c218816b1012 0x16742404085810a 0x57605e86d28207) (w 0x5720b5c5cb121d 0x1154571846710f2 0x7ce38488ca82bb 0x134024842d11d9))))) (q (q (q (q (w 0x9421c87588093 0x4c024872f0e56 0x13402580150016 0x4e47f80848017) (w 0x21200ac4d706e9 0x12ac0424049894a 0x13626b84b08097 0x212101c4d7111d)) (q (w 0x13e404242bd89ee 0xdee26b857c86eb 0x212107c4d7041d 0x145c04243cf8a36) (w 0x82610480848873 0x212250c4ad0109 0x15e404244a589ea 0x82e10580848957))) (q (q (w 0x1cc2256c9110109 0x285404244b189ae 0x12de5458084896b 0x21225dc5370109) (w 0x135c55244bd9542 0x130643b8084897f 0x212264cbbf0109 0x2b9404244ed97f2)) (q (w 0x816102808489eb 0x21227bc6af0109 0x2fd4042419f833e 0x9e626b827889f3) (w 0x2121e3c3c70109 0x13fc04245058bce 0x145e4a5808489ff 0x21228cc5c10109)))) (q (q (q (w 0x2804042451b8d7e 0x14de60880848a6b 0x2121b5c36b0109 0x45c04243f387e6) (w 0x14f64e78084822f 0x57a2a8cb3d0109 0x135c55a415f89ae 0x21623780848aaf)) (q (w 0x27ba07fc4d701fd 0x30c2237c59b0b42 0x11bc16586a310fa 0x3043ea84de88df) (w 0x135e005839f016a 0x1740c681110da1 0x137c21180f5061a 0x7c39784d70746))) (q (q (w 0x1c8c3958c1d004a 0x17a41c9839d073e 0x2e5a088c00b021a 0x9439784df059e) (w 0xd441a981110e56 0x24445641118016 0xe8c05a844b06f2 0xd341ce839f080e)) (q (w 0xba41a883530726 0x27c37f80250e5e 0x94397842d0016 0xf423d814e873f) (w 0x17a41c9834d073a 0x94397839f0e46 0xe7e005809f0dfe 0xe7c00e85d500ad))))))) (q (q (q (q (q (q (w 0x23ea02bc09f0dfe 0x15c088847501ea 0xd441a6809f0dfe 0x1cbc1cf801d021a) (w 0x2e5202bc00b004a 0x10433041118182 0x12421c84d08083 0x21e0058086873f)) (q (w 0xe4a100c00b0401 0x2c1a843938016 0xe76005839c86a3 0xd321a9c00b06a5) (w 0x2c5ad434d8016 0x94600582508747 0x258a26bc00b118d 0x2c13744df8016))) (q (q (w 0x130e00584c284df 0xfb22acc00b0b21 0x2c2b843ed8016 0x64600581908abb) (w 0x47a02cc00b00b1 0x2c187411f8016 0x3e621680f88017 0x10b4466870311d9)) (q (w 0x1a1c05e8a70861f 0x545b345658d4a 0xc6c0bc833c8adb 0xcf6250845682f3) (w 0x8ca100c0e90401 0x8442494233855e 0xffe1ff82d288af 0x107a249c4310981)))) (q (q (q (w 0x185c3604571802a 0x15e632182ca8aeb 0x151c218857509f1 0x15f600a88e28aeb) (w 0xf1a057c2b7015d 0xc7420f457f87be 0xaec64c431d8862 0xd6c08183ee8b23)) (q (w 0x14e41aa81f48207 0xa8414f808687df 0x16561e788cc853f 0x166618e843116b9) (w 0x2e322bcc9ff0af1 0x168e52f8b1901a2 0x6120aec89d02b9 0x2b640bc85650e92))) (q (q (w 0x23320aec15d0d66 0x71c22641798872 0x1420c2c5470a22 0x1bf44d24051924a) (w 0x42c33287cc8acb 0x98c0dc831f105a 0x1f9421680550512 0x1e5a085c1b90606)) (q (w 0x264437e83d706ae 0xa9c13182c70d46 0x10b43cb81830182 0x1dac19e43578f66) (w 0x2d441682c70d36 0x10b43338559063e 0x17441ab847507ae 0x6e4085805b054e))))) (q (q (q (q (w 0x20cc02a828904c6 0x16c5db83568217 0xa240dc810b0bb6 0xd8c0eb435780aa) (w 0x13e20ebc5d90bae 0x1f344428bcd0796 0x20b411a82c90d42 0x176c02d835703ae)) (q (w 0xa2413181b90216 0x6e2085c83300aa 0x42e085862d1136 0x6e600a84b30481) (w 0x68c0dc80f910d9 0x1541448015013e 0x17f428b40f98216 0xaec37f80b106d2))) (q (q (w 0xf5c21c804911a6 0x27c0d1842d1106 0x75e30080b08373 0x98e1eb80a91865) (w 0x11f430484f50fbd 0x30cc25280a70836 0x15c13185b10482 0x220c19e81b903ae)) (q (w 0x68c3d483d7085a 0x21cc07c80550512 0x21b20dcc10b013e 0x12b428a805d0daa) (w 0x27c0c6842d08a6 0x1ea4160899d0372 0x27c02a82890346 0x16a0dcc0f90216)))) (q (q (q (w 0xa9415385b10bca 0x1f7c0c2886c83af 0x68a120c3cf0872 0x3e40dc8241119a) (w 0xa243d482c1133a 0x3e6085809f00aa 0x21ac40f80db0fb9 0xefc1e184e08217)) (q (w 0x98e45887d28483 0x3e20e2c42d0389 0x98c3f542898c56 0x98e144830d135a) (w 0x205411a830d0fd5 0x51c16342c9860a 0xb2616487b9028f 0x21440a382630f71))) (q (q (w 0xf042488ae70592 0x53c1aa8414828f 0x112c1df86a30d96 0x209a131c3c10922) (w 0x16c18287b9030e 0x2b9c1318147054e 0x85c1c0414790b2 0x214428e87d30b16)) (q (w 0x140412084e9093a 0x10b41e183bf0b72 0x225c42c828900aa 0x1ba437c86c70dea) (w 0x1c3a0a3c1470df6 0x107c3ce4241893a 0x209c014802510ba 0x51c426801500aa)))))) (q (q (q (q (q (w 0x51e01288268053 0xa2421288991099 0x1e72131c02910b2 0xa601482630856) (w 0x147442885470481 0x9061e183bf0a02 0x164a131c8cd1099 0xefc215850d00ba)) (q (w 0x3e40c6801f0782 0x2bb207cc79d104e 0xe02164c299170a 0x13a4162848f0426) (w 0x1a9444e86c70bde 0x1c7c2cf8597112e 0x2ef438d87270e3a 0xefc14c82c915da))) (q (q (w 0xa4413850d0786 0x140c387421380aa 0x15424e833d8a8e 0xa601483c3077e) (w 0xa41abc10f10a1 0xa607c82130fa6 0x217207cc0150b31 0xbac3e98095008a)) (q (w 0xb0407c82138f3a 0xb0410940f98052 0x2162014c1650052 0x214424e8029067a) (w 0xf0c1df805501f2 0xf1c26e884c8053 0x209a07cc3570052 0x51c4264213831a)))) (q (q (q (w 0xa407c879d0b2a 0x6e661581b881f3 0xa41e780f910b2 0x13040c2885081f3) (w 0x1f4c01482e70862 0x216219ec82701f2 0x21320b2c33d02ca 0x5943ce88471136)) (q (w 0x1f4c014801310a2 0x51c131433d81f2 0x2c4a131c1650f3a 0x21442a38895150a) (w 0x216413185010872 0xa41df833d0512 0x5943ce80f90fa6 0x1be41098ae68053))) (q (q (w 0x10e44ec40f98d8e 0x84e17380da82cb 0x6e2131c10d08ad 0x18ac00941b98bd2) (w 0x90612083ce8513 0x69a19ec2e706f9 0xefc3a541a785d6 0xdf62e584c686af)) (q (w 0x209a19cc50f0671 0xbb416443cb813e 0x217413187d30a2a 0xc2c50c81810796) (w 0x1dc03a83850716 0x2004413838d00e6 0x1b6442e42c98052 0xb26164879d0796))))) (q (q (q (q (w 0x100a1e5c3d71661 0x112220ac4410886 0x163c16488590786 0x28644b888268837) (w 0xf042d9885d007a 0xe1403b807500e6 0xb2442c838d0716 0x5e42c780291002)) (q (w 0x2c44005879d0856 0x1dc03a80730836 0x20041c6838b070a 0x3e41c040738052) (w 0x10b402e8277077e 0x1f4c12085be80eb 0xb2442c879d00ea 0x2c5a039c42d00e6))) (q (q (w 0x140422583550b9e 0x3ac47a83c5080e 0xa440083bf00e6 0x2d02039c42d07ae) (w 0x1e74075800b0c7e 0xf5c21680730856 0x1e72014c0291002 0xa442681471342)) (q (w 0x10944788b1680e7 0x2164014884d08b2 0x209a03ac58f0592 0x1f4c37d86e90fda) (w 0x11642128241162e 0x21641e1807300ea 0xa6014884d0592 0x1f92039c1e71611)))) (q (q (q (w 0xc1c03ac791004a 0x27c395407781c6 0x6400d801101f3 0x3d20a3c4d30ac2) (w 0x11c420440f58286 0x175c2d380390022 0x6c07c40398bb2 0xd8c01c86710032)) (q (w 0x71201cc5d70bb2 0xd8c0a3803908e2 0x19c42ec85d70b4a 0x3e604f87fa8073) (w 0xd9c07b41478ce2 0x12c4269823114e6 0x16945a085fb0616 0x27c01c85d90bae))) (q (q (w 0x4a0bcc6710b66 0x4e0a381790bf2 0x51e539851d1329 0x17642eb85a50026) (w 0x51a009c671013e 0x27c2ec85d70b4a 0x33c51c41478ce2 0x1a941f341798846)) (q (w 0x22442de81790dce 0x69a0bcc355019e 0x1ecc4b4830d0d16 0x5e44488c0b0f2e) (w 0x17e42ed8671013e 0x16942fd84d306aa 0x19c404f87cd0026 0x27c01c882b028e)))))))) (q (q (q (q (q (q (w 0x2b2c16540138ce2 0x1caa0a3c0c905d6 0x6c01c87370066 0x19c42b080190022) (w 0x224a008c5d70bb2 0xa435640198412 0xce014863a8037 0x1e20bcc0290da5)) (q (w 0xa432940798052 0x8c60148656838b 0xe3a120c0290cb5 0xa431842778052) (w 0xd9e01489068593 0x222a1c2c0290c79 0xa4036438b8052 0xcde014833680db))) (q (q (w 0x127a1c6c0290ff9 0xa4291438f8052 0x32e01480ca877f 0x21fa05dc0290175) (w 0xa40da43c18052 0xa2e014828a836b 0xeda0bdc02902f5 0xa420c43b78052)) (q (w 0x576014815c8787 0xe42014c0290485 0x4c0d98afd028e 0xfac2ed805b054e) (w 0x90e01c8671013e 0x1f321c8c8910f21 0x90e338809f0486 0x1fea1e2c8910f19)))) (q (q (q (w 0x90e338809f0486 0xa6c0ab83570701 0x191408d822304d2 0x51c46089910d96) (w 0x1a8c350805d0852 0x22441f38c0b0f2e 0x6cc18687b3019e 0xfac2ed805b054e)) (q (w 0x1cac04d85150072 0x7bc338809f03b6 0x90c3e687fb0026 0xe44158671013e) (w 0x20aa08dc671013e 0x51e338809f0072 0x27c00984bf0235 0x67c2df41578ce2))) (q (q (w 0x1b34348822103f2 0x13341b8835506fe 0x10a40ab843906d6 0x2bf428a879700ba) (w 0x16a42d28147034a 0x440d980390baa 0x46c0f68671013e 0x19c404f87cd0026)) (q (w 0xe60dc87fa8023 0x27c00881e70a3a 0x1e5a008c6710026 0x10b418f40138906) (w 0xa4c287818e8237 0x55e185862c828f 0x16bc1aa8b4905a5 0x10cc30084050816))))) (q (q (q (q (w 0x24940a3886701d6 0x20ec0ab871d0f8a 0x21b4287854b0c5a 0x1f1421f827e828f) (w 0x219c31682af0616 0x30e20abc2930016 0x18b40ab85e90612 0x12220abc4310b7a)) (q (w 0xc2c3de4105820a 0x67e1738184831f 0xc6c164813705e5 0x9c11e83bf0116) (w 0x96c12e8be508c6 0x191434b8885006e 0xa9c34d86a104ea 0x71c17381950426))) (q (q (w 0xde2e588aa804f 0x16f428084230695 0x108c056408b8b76 0x1bf418385bd0f7a) (w 0x20642e585ed0e8e 0x219209bc82b05f6 0x2b209bc1370612 0xa64432818713a2)) (q (w 0x1e8417686da815b 0xc5c46d80fd0246 0x16f45a08423015a 0x1ef44d687d70532) (w 0xf4c0f6882b060e 0x2b609b830910ca 0xf0209bc31b16f1 0x6a099c133026a)))) (q (q (q (w 0x108c055419584e6 0xbf443287bd0b7a 0x2b43f7854b05fe 0x125c4ef884a834b) (w 0x50c0c38313067e 0x219c149818f03df 0x5ac43280ad0fde 0x1c9435d889d0dfa)) (q (w 0x108c41d87270e3a 0x27c05687ef0b7a 0x20ac43081a51032 0x1f5c1de87a0831f) (w 0xbb402e808b0d6a 0x1f5c14888910f42 0x63c05687ef135a 0x67c415408b9056))) (q (q (w 0x38406a86fe815b 0x386297835881ab 0xb6017802d0599 0x147411983490dfd) (w 0xbe03981e707c2 0x79c017825110cd 0x1ce0758b40805f 0x9bc03981e50131)) (q (w 0x22420c7c02f01d6 0x696419802f028e 0x1f1443984650ae9 0x6943fb83070612) (w 0x63c433802f10da 0x219c2f48ade805f 0x20cc01787a9004a 0x69621682b4831f)))))) (q (q (q (q (q (w 0x264c18b850f168d 0x219c07980df00ae 0xbc3d48833004a 0x63c43983090fee) (w 0x312c13781a4831f 0x94433818f1682 0x63e01787a91066 0x3cc06f81b100ad)) (q (w 0x219c0c7886d00fe 0xbc3d48833004a 0x19ac5c08c14805f 0xa3c17689a30d6a) (w 0x24020c7c02f0fbe 0x63e0c787c501e2 0x69621c804906e9 0x16320d8c1cd0899))) (q (q (w 0x15cc0e441e58e3a 0x2082066c0cd06c2 0xcf44b782a30d3a 0x1c7435d86a5124a) (w 0x72617381c70e4e 0x1f14109891b0679 0x1fdc181830d1042 0x143c53b81c91076)) (q (w 0x63c0a387a88393 0x18043fb892910ce 0x203453b84b30612 0xa645c2418f8392) (w 0x7344ac41c985da 0x88621288888427 0x219c10987f7133e 0x1f7c017880d14ee)))) (q (q (q (w 0x16dc0dc4213831e 0x24940d684f88447 0x203441d854b0e3a 0x70408241ad805e) (w 0x4445aa8496820b 0x3f423e842b05d2 0xf7c47688c30f52 0x1f140c384ed002a)) (q (w 0x88c0d687f7061a 0x1f7c017880d0426 0x6c2088ca77031e 0x444439418f8aaa) (w 0x37c07983928223 0x6c604f8640835b 0x38644e80e102f5 0xe8a0bdc3db06a1))) (q (q (w 0x119413042138076 0x21942a3895e8467 0x274a11ec8610f7a 0x249c5e64243854e) (w 0x7cc25c42519076 0x140c24e85470b96 0x146c2d7857c83e7 0x96e218810711ca)) (q (w 0x5d412ec015148d 0x260c1038209010e 0x4b4018806310be 0x217a018c25b020e) (w 0x96c08382d5012e 0xf7420f848880c7 0xc40b489ab11c6 0x260c104825d04b6))))) (q (q (q (w 0x24a018c43100c6 0x31340814063855e 0x1d0c370870717de 0xbec232805b165a) (w 0x4443fb83070f8a 0xd6c28982af028e 0x219c448815710da 0x1f0a049c7df05ee)) (q (w 0xc24586409795d6 0x41e384887a8207 0x12d40d4841709fd 0x12ec31080fb035e) (w 0x180c2eb85190956 0x27c13187f681f7 0x51e08787f0825b 0x51c47a84dd0fdd))) (q (w 0x3143fb41478fea 0xc520a3c1471856 0x31b43f7415781ca 0x3ac0ab416989ba) (w 0x16dc26e87ef02d2 0x1fdc4488c390c56 0x140428e87f1018a 0xa3c551028e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,2150098839976533167854894152990724),(5,125908377051289),(8,16980599013),(9,84630415566063606390136861),(10,1630311),(11,117109062541376),(12,11342602342),(13,38083487868848175575072774),(14,1134996176338190460),(15,1148453642865803289),(18,5704785945),(19,147019264522477417823751486172859942117404),(20,14611532742962956566594),(22,1387146622139801605),(23,139650124816510),(24,1384601),(25,1783450743219552262),(26,1585317650597412895),(27,37782916774040688042352660),(28,139103791644736),(30,140202028212381),(32,2435123356611209478148),(33,8449590678241492107427),(34,98964569792537),(35,7969952806080905289881),(36,15369789542),(37,15772442726),(38,1053967672365301863),(40,15385138559608338849828),(41,732891939054749633958316810245),(42,974901),(43,729663412841750553),(44,1031440325292630162),(45,1523770),(47,15385147564608570368041),(49,972877035583226004),(50,83572548509828),(51,8523358232),(52,37783433354935644885286944),(53,743149469558120493),(54,188180789725234124029280960516),(56,71333117390393272435875973),(57,117110136406169),(58,94568201232428),(59,815237854216757292),(60,1823983139865886726),(61,13023815695588877959188),(63,125906229469332),(65,209463743619117),(66,1062975417483559014),(67,11678236816),(69,140751716917332),(70,408551647433814428627658604552),(71,14020660528482165817408),(72,140202900865211),(73,9371761233346251702337),(74,140199075184697),(75,815237302782885916),(76,8412674679791175237764),(79,1040449),(81,815235099330445336),(85,563009332955324445),(86,7821982492737245978665),(87,17114292390),(88,990910679573217413),(89,102807827218460),(93,484618585220840519251186030617088758063110),(94,983017480915924713164960407558),(98,11543765036),(99,77078282319927483605622948),(101,51177326524514242028216245478995656710),(102,7221379649562506696173298448048133),(106,9371675658906017898622),(109,11363649245406799765545),(112,8458527413569014467753399269302278),(118,779215655207682184),(122,6641512495602214141981),(124,12080635956),(125,77380661434353772225986662),(127,16040419431),(129,815246651384021116),(130,76775017766272208485933109),(131,196271215050811),(133,762647234938983030485412151349),(135,15369314457),(136,1157564750667677797),(139,1157551010799231078),(140,99517413531796),(141,16980418773),(142,815243895423434780),(143,69218862436267560658968708),(147,815239503753142408),(150,774712049002709017),(152,8117522257819062173820),(153,2150123604822501335320604474130436),(155,1441187618846343199),(157,10330469444392937824281),(159,779215655408902277),(162,125358822457447),(163,94569342640172),(167,14765695172),(173,138548599554072),(174,2535464628188866009958833853800454),(175,815243901531218023),(176,28413151358205853660807200),(178,140752858030182),(179,972864940955304072),(181,208915598368813),(182,208915598630997),(183,12752216230),(188,1783483732595408962),(189,117112149655684),(194,563005482517045289),(196,13613949354367812665369),(197,128104379768933),(199,4612154448317730168877),(200,95668317429913),(202,38085258778803846898647046),(204,89464347826477860678557704),(207,563005483121025065),(208,9335047832002611060757),(209,139652205051969),(210,130857252995174),(211,10921247145959891476505),(214,959379432719794325),(216,139105065934913),(218,2150158270166174178968100162125830),(220,16980443189),(221,8052879203663255250249553943773188),(224,986407078938746933),(226,1765436344710070278),(228,1661863999379341337),(229,11363577186163293003781),(235,1017933926402269235),(242,228705667186736),(244,12544240882069076066324),(247,479170746937441017367607631560584370454557),(249,563006585048694843),(250,1062975419295572137),(251,71335257464938191491080356),(255,1324083581899038754),(256,69219378967641615043338389),(257,1053967672365326439),(258,842268249416818790),(260,11342766182),(261,11208515686),(262,10404346509172259651611),(263,783718705347706983),(265,13221912725),(270,68725181227033),(272,454910295971110941),(273,141304224489525),(274,140749031768108),(277,1585315453050527769),(280,1805968741356404742),(281,15385147555811403472916),(282,11363649245406799765549),(283,563017030543646756),(285,68722496872473),(286,14020660528483910516820),(287,9335106465116410019864),(288,1841997538375368710),(289,3800484175185682210836),(290,1441187618644893713),(292,6085460710890110692861538700902412),(294,7464560636522173671592900621107225),(295,128654404575399),(296,463926291318874157),(297,1148516865388519449),(299,176477790969888),(300,17114292377),(303,175926222979089),(304,15385147558010628513812),(305,140199074471961),(306,1148555356684542047),(307,140204713033918),(309,11585104749883287748634),(311,959382731254734996),(314,3383611),(315,1837526928123854914),(316,94019519832167),(317,1765480329537863710),(318,202317388111920),(319,382841706615537693),(324,140204712960102),(325,262470491963644311155090112518),(331,11806208971938969395217),(335,97318390276254),(337,107605761608481291974909997),(350,1071984269831225446),(363,208915598254109),(365,37782769249650783809732628),(370,99510097756188),(391,14295572630),(392,12147957824),(398,17114636441),(399,139103590613205),(400,881516070503235680685217390612),(401,4612100385330992357401),(403,12147990586),(404,102816284008614),(411,3501383064931814719133109222015810133651668996),(412,4612235513113170583572),(414,1441187618443567133),(416,12544348970109601751108),(418,1603340847951945795),(419,562996686424023065),(422,108312768168068),(423,109412279795844),(424,116009349562500),(425,124805442584708),(430,208915598581837),(431,702630267051311129),(433,1053968221517553861),(435,262470491963644309505084358662),(438,68916040527927558104449156),(439,169882935984220),(441,1576329145188302878),(442,1071984269830963302),(444,4612100382032457539604),(445,131407344418919),(446,4612172441275964211226),(450,37783433323421442878283782),(453,6896281736338326449571422569365510),(454,980545227577932820803886497798),(455,309054435489309510021877967085213273018297121681571846),(456,140749031440408),(457,112710814679172),(460,495455339551694933),(461,4611978783192512700441),(462,120407396073604),(463,125907236061286),(467,140204712829081),(469,7859128216003466666008),(471,68726254968857),(472,15680218901995577704460),(473,1139541012482883628),(475,435572397108269176877982220494469412831238),(476,140197933555765),(478,1441187617906696217),(480,262470491963644302907209203716),(481,7707625166436425588942697415180294),(482,140747957567512),(483,117109331009638),(484,1556627),(485,1026941675816788172),(486,1053967671761666148),(487,15637749862),(490,1787978535727161362),(495,14295441511),(500,14295572575),(501,1157564206682734645),(502,574473397090681576128855122066),(503,1031419433765937221),(504,1058473471150235812),(505,76473782458076979032113254),(511,8006846303024618815652),(519,7785368267354646282403),(522,1004423127924121796),(526,1067479020399337536),(527,17114382489),(540,15638241382),(546,92369782382724),(547,208915733127269),(550,37782916828106973314981924),(553,9445300455030225436697),(554,208915598630941),(563,208915598516253),(564,9445881512850980585650),(567,309517654213071936775065468948),(571,1387139475112665107),(575,137454323122339),(576,1603350193599430724),(580,139652943790238),(581,815243902067245096),(582,1026923526088982556),(585,15369183334),(592,15235047526),(603,128456928654686047162794032),(606,129757741351014),(607,1031423831543963712),(608,15369699430),(609,619040448021282386037536604313),(612,17181253734),(613,77682081124419699876339860),(619,1157551012611268761),(622,8389435477),(623,9224331403093154742421),(629,9408632204046028267673),(630,11342676070),(631,14057220709017352273952),(632,563007134200340521),(633,1148515772857000080),(634,15973294182),(635,8449369985365667102822),(636,14496899174),(637,959365686944907316),(638,815249400431583365),(642,14295441510),(643,13134644787066249257001),(655,292756517713813524),(661,8412553066102185599013),(663,1387155418232823827),(664,562999987106652180),(665,1711467374740217964),(666,1139539912435318886),(667,10939973734),(670,104465551401062),(672,208915598581819),(673,1053962173263577112),(674,208915598762029),(681,25502392397),(683,131407545745511),(686,108312969625746),(690,235851418435609),(691,15237969980464894525543),(694,14899912807),(696,17114013799),(699,1031441426414936227),(700,309517654655852345187541221396),(701,8707894651364685750405),(703,14295572633),(705,7969952814327443783833),(712,11141324947),(721,8052879209406021841815715186884614),(742,792346912782272820948733657097),(753,1058471820607840434),(772,423374102657835033),(775,11806208970289970487328),(777,11363487112521276825641),(778,1139494271561465880),(787,2398355981899552628777),(791,2028404381750012634529708617285636),(795,25942680000359466078481550488527759928556655788036),(799,8412688192243150135444),(802,3481897),(803,1531279404347662356),(805,448179029088805865161474457692),(806,128108406833255),(810,15532708014095745040434),(812,15938536383717355175986),(814,1703885825068828578298268649308164),(815,3252501),(821,3449113),(822,983017480915965245561606709254),(823,2398315446753187569689),(825,3219739),(826,14610226662232278917138),(829,3416349),(831,3514653),(832,3547421),(834,3252517),(836,3252519),(838,3449129),(841,3219755),(843,3481901),(847,1253481),(850,3547445),(861,3547457),(864,1603340847884836949),(865,959355791340642368),(867,3449161),(868,1391679362986172466),(871,140204578537635),(876,17114833049),(878,1715922041267822621),(880,3449173),(884,3481969),(888,756693807639068712),(894,3514721),(897,15637995689),(898,15385147566807795408932),(899,3449189),(905,1026909785281298532),(907,729668911339962396),(908,208915733127260),(916,37783433399989785114329138),(917,89070240825408),(918,729666712316706840),(934,14647012061241271173124),(942,140200283291802),(946,1126029114828538034),(948,126033911292098154231930900),(950,68727664844848),(957,37783433323425291303297065),(965,8560320691627646886052),(973,1130524467246309524),(975,1135028062309548116),(1014,202317522018345),(1025,19647110842792250821607456),(1053,202316918038573),(1055,163284725334064),(1059,454910295165706265),(1084,3416373),(1085,208915598770235),(1086,3449141),(1088,3416405),(1089,16980598910),(1094,257511175282179366483094929416),(1096,2097305),(1099,3383655),(1100,17181614233),(1101,2097365),(1102,3416445),(1107,3514709),(1108,3121461),(1114,15237560108916392214578),(1116,990910679572750483),(1121,122060287942854),(1122,563017029805342752),(1124,1126024166355148978),(1126,1900757),(1129,137454121820338),(1133,12752167062),(1136,129757741392035),(1141,3121521),(1142,118761551610006),(1146,15571001497),(1150,37782916774043986577195040),(1152,14765695124),(1157,8560320682280187363476),(1168,10478313601414578995212),(1169,990912329042010260),(1170,3416421),(1172,55531041824809),(1173,10957748816541682794521),(1174,97867340628112),(1177,17114833109),(1178,14295400541),(1179,11342733462),(1182,208915598639163),(1187,19647110842791150504640532),(1194,1022438076189417620),(1198,208915598639155),(1199,208915598770205),(1200,32644797613768524131876905),(1205,1657384043480096785),(1207,1387141124581662756),(1211,17047715993),(1212,8560320691625230835845),(1213,10330428905398416384020),(1215,37783433354935644482568217),(1218,855776848537370768),(1225,12752068771),(1230,1144013269854789657),(1233,1441187618644951069),(1234,193520220766233),(1237,14497145001),(1238,17181745321),(1240,972894631594852445),(1244,11946606655),(1247,11364185258424852193330),(1248,139652540383256),(1254,3394597262067652493344),(1262,1391669465368264712),(1263,140754468954238),(1264,2398328960301452828697),(1266,1031448572636504228),(1268,209464213700656),(1269,563017030879215664),(1272,977366891314708508),(1274,1148547112965390514),(1281,65289853518020815200002196),(1283,217897094025047192737782349832),(1284,52178243294709244506054344116218904602),(1285,1139539913710534820),(1286,118761551593620),(1287,37782326460230224478380057),(1291,4685765761137155350569),(1299,208915598639181),(1300,15385147558010628513860),(1301,1026913077574344741),(1309,202326179381296),(1311,1585318752055468061),(1316,1153061707239112873),(1327,983017480915924713164960333830),(1330,1445712660896710664),(1337,128657491853376),(1339,141304223744064),(1340,2109588496780493158522118276808712),(1341,12544200349672429494291),(1342,10920724719606218129433),(1345,1860053724232704050),(1354,233653603729456),(1358,4058752117309813530649),(1359,1720444883556614203),(1363,13134568225872584024105),(1364,3984965141016116330525),(1365,93096622617726493577674772),(1369,1441187618644951065),(1374,175926222856217),(1379,193520221200416),(1384,1720444884832018526),(1385,202317387661353),(1388,11806208973589243617321),(1391,17047716053),(1393,25502392427),(1399,139100368142364),(1402,1139510221727825944),(1404,1441187619047669789),(1405,89466672607154294797762601),(1406,11543126057),(1409,1441187619047669801),(1413,193528878317600),(1420,119988322805682997972582406),(1428,1139539363417989184),(1429,792376530320781444725915140127),(1432,8412706208291128754380),(1433,4612140917727839985689),(1434,563009334029287472),(1435,37783433354930696478933028),(1436,126035128867282862048190484),(1439,1585335794015608849),(1440,12148048020),(1441,563017030610296873),(1446,169882935853115),(1447,563017031013466216),(1450,2892057),(1452,1022435876964696212),(1455,954831296360972316),(1458,55531041693721),(1459,14899912902),(1464,176478864867376),(1469,14056968488198980911154),(1470,1157541660923494484),(1471,990910679572963476),(1472,14765694997),(1475,1333101226581327897),(1477,17114833112),(1485,881506399244266231986234236964),(1486,11843224073220252934164),(1492,15369699497),(1494,13577299091390623776813),(1498,202317521879081),(1506,3984965142665585098760),(1507,118780098020886115820675078),(1510,1603338098971156525),(1516,106690950460167170545598472),(1518,120960776315076),(1519,118761551593565),(1522,107598382910851808959569961),(1524,14295810201),(1528,10330428905398617710612),(1529,1441187619047645225),(1535,810740296265924657),(1542,92369177747509),(1545,84628054252211733449089029),(1546,1261043632543309844),(1551,1585317652275404817),(1554,1603350193733672996),(1555,1026937827122905220),(1559,12013568064),(1561,8412688192243149996164),(1563,116559775957041),(1564,1157519670690938924),(1565,15369674921),(1567,702645113142878232),(1570,954862637341638700),(1571,202326179414064),(1577,1026919677798326297),(1581,4381527900319562712592897033412706),(1584,140199679353001),(1585,14899789971),(1589,534854477731978012912031408226),(1591,68726724730905),(1592,129207918698628),(1596,124807321895075),(1597,17249058941),(1600,959354691829006472),(1611,11363446580124294914068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a062c0c51871 0x2cd42e584610166 0x1fc40cf85470eda 0x1f1c57e84330982) (w 0x140406287e5028e 0x1e4447a879107be 0x2b1a059c7911132 0x9942484147830e)) (q (w 0x1fc20abc425176a 0x2cc3f784dd063a 0xe4406285e90c5a 0x1d411240b38f22) (w 0x2cc2f480c5021a 0x5a60e4858c818b 0x63406287f50a8e 0x4b43e385150532))) (q (q (w 0x23426941a98166 0x16942ee85df06c6 0x6342c6824d0a72 0x145402e829905da) (w 0x1c9c35d8abc811b 0x6a43f8808d035f 0x4b43fb87ef0f8e 0x1f94059809f004a)) (q (w 0x1bf40c689a4811b 0x1f1c0d4cabd0d72 0x8963f280b3025a 0x1f843368ae30051) (w 0x118422e87ad007a 0x1acc43c889d044a 0x4b43f787c7157a 0x1d8c3f280750c5a)))) (q (q (q (w 0x1fd4059810d0fce 0x12da03ac08d018a 0xf5c048408d8872 0x9c40ff40918952) (w 0x5e2059c4e109ce 0x119c22a80bd15c6 0x152c41f8a7c817b 0x4a4222812a818b)) (q (w 0x126421b84968253 0x1e3c5f487d6825b 0x264c1d58a0283ff 0x61c47e4225855e) (w 0xc0c03a425b88c2 0x1fec04f811084bb 0xf52132c80b0c56 0x118451f4269814a))) (q (q (w 0xad6326850484e3 0x99426e88050062 0xb2640385bd0b7e 0x98c3e48bff02d1) (w 0x143c2f4818d0c5a 0x1e4c3fd82650a8e 0x9320b4c8070592 0x94c0c68bff0392)) (q (w 0x1e4a0e4c7c90a26 0x10b42188805004a 0x202a164c7fb04cb 0x17842ea87f91666) (w 0x98c3e488070392 0x26c44e641c98ff6 0x169c2ee85df06c6 0xbdc0d7824c85ef))))) (q (q (q (q (w 0x2014129842b031a 0x1f240e48515004a 0x6be3fd826317fe 0x11f407e8bd9092d) (w 0x94c00a8b6711da 0x1f2402e8025100a 0x3f60c6842b04c6 0x10e425b86b71579)) (q (w 0x6bc0b4842b01fa 0x98c5ff87c90a2a 0x3f63fd82650ff6 0x5a602484390579) (w 0x16f20d7c5470b19 0xc7440341c98592 0x202c07e879309ba 0x20120e4c1c90c56))) (q (q (w 0x3f43c981c909f6 0x1e4c0e4880507be 0x2bec25e40fd81fa 0x11642f541a5834a) (w 0x6410484f68393 0x3f407c880c8033 0xe4c1ce847a81f3 0x9361ed8c268413)) (q (w 0x822129c3110f2d 0x61c462424d849a 0x94c3d3878d0b96 0xc1c168824c84cb) (w 0x9360f681d903d6 0x1e5c18383af0f65 0x6b215ec8310622 0xc1c5a0847b0aee)))) (q (q (q (w 0xb262b684bc835b 0x1ecc164853918dd 0x20b40d6844108da 0x1e5c418824d057a) (w 0x12145b341ad8622 0x160c00a83b508f6 0x89215ec433078e 0x108c034831707ae)) (q (w 0x172c3d182650a8e 0x242a034c1870f4e 0x2ea428e83fd07f6 0x894034878c844b) (w 0x98c18382bd012a 0x6b417d805b0896 0x177c0214225849a 0x1bc41d787d908fe))) (q (q (w 0x3cc06f840107ee 0x1e3a132c7dd1682 0x8943d5826500e6 0x7c3c74265849a) (w 0x9542458264857b 0x144459a4225844a 0x99614c844b0a8e 0x99613280730f45)) (q (w 0x1ce13280730f4d 0xfdc23f85770d9d 0x1cc0058b410756 0x2e112824d035a) (w 0x112c55e85650d71 0x6b4112800b031a 0x1ce38188cc8017 0x1d20d6c4dd0f45)))))) (q (q (q (q (q (w 0xa4406241e383c6 0xf0a112c1c30a26 0x1a5c3a182490a8a 0x8416686a110fa) (w 0xfc00180010046 0xa9c36483c28003 0xe02a896f0b96 0x1c1c3806d0491)) (q (w 0x6a003c1c50d26 0x5fc01f85450006 0x6a001c33b0686 0xcec350896f013e) (w 0xd0c0bf803f037e 0x861738245051e 0x21f43a1809f0005 0x4003874d058a))) (q (q (w 0x71401986970d26 0xcec4d181bf0042 0xb9c1a1817f048a 0x2ed2000c03f051e) (w 0x32043cc40078dd2 0x117422c83c11072 0xaac154895d089e 0x325c16280b50046)) (q (w 0x1c3a286a10a8a 0x2acc19d81bf04e6 0xa3c173834302ee 0xa003c04f007e) (w 0x44b78a171152 0x9140df828f000e 0x12841a9400185ce 0x1e01287a28007)))) (q (q (q (w 0x25ba005c00b00e9 0x76c03a4021969a 0xfe2a78b368047 0x1b6436809f1059) (w 0x76e2c6826d0b09 0x9ac166819b048d 0x19e433e827510fa 0x114409a85d30292)) (q (w 0x1e603c83670d2a 0x11f446180150349 0x14545da84950ad2 0x1adc37486b50d1a) (w 0x17d429c86b90dfa 0xd0c359889d08c2 0x4d63cb81870532 0x61c1a1846104ad))) (q (q (w 0x4d421189cc834b 0x61c14c81a50f42 0x1e3a09ac4610f2e 0x28a2124c1351876) (w 0x1bdc055807507de 0x1e3c0d281470526 0x11843d08425026a 0x2cd209ac2490f2e)) (q (w 0x69628982990a8e 0x1ea2055c5470155 0x7b403a4249813e 0x93622d8af483db) (w 0x11a430283d708f1 0xdec2ab83970742 0x14f418585d50c46 0xca12bc2af18c2))))) (q (q (q (q (w 0x97c09b838d051a 0x9b61488bac84cb 0x11e2154c09f0f2d 0xe5c1d0830d1136) (w 0x17542ab837b0c0a 0x2612155c7a90c56 0xaac03e80810826 0x95c3c9825100ea)) (q (w 0x1e5c5c582671492 0x18ac26489ad0f46 0x1852040c2a90f52 0x582110c2510442) (w 0xc2c126878d030e 0x226c3d082210f26 0x13243cb8b8b0846 0x11f43d480950c56))) (q (q (w 0xc5c31589ad0f46 0x58615487a90102 0x11e4110830b0f25 0xe5c1d0889b0f42) (w 0x18842ab837b0c0a 0x1e5c040832d02c2 0x18ac4d684c90f46 0x20615487a90baa)) (q (w 0x62a0b0c30900e9 0x1e4a0c5c5bb0102 0xa645f9827f15ea 0xb8c140820e8443) (w 0x1894206841308fe 0x1c9c35d8221062e 0x1e3c00885690fda 0x16f444d87a10102)))) (q (q (q (w 0x1d415286268443 0xc2c18682e10f26 0x9fc23f878d041e 0xc5c196840d0826) (w 0x1e8411082670c42 0x1e5c14c82491136 0x16f40c587a30022 0x1ea20c5c0810f1e)) (q (w 0x9a110c62b0552 0x1e5403a82498a96 0x1e643c68305061a 0x11f4585424d8532) (w 0x15a429c86210c0a 0x1ba437e87ed0b1a 0x61c19e86b70d72 0x1e8a12bc5150532))) (q (q (w 0x145412b824d02ca 0x1ea40c580810f1e 0x596110809f13be 0x181418680fb047d) (w 0x4c207dc9df0f52 0x1444013424d8bd2 0x156c2af87a300ea 0x3ec29c824d047e)) (q (w 0x1e643c683050f2a 0x1e3c14c8221013e 0x2043c7816504ae 0x27c4ef87a90316) (w 0x24a40b040278442 0x1aec37e81ee81f7 0x14e42c687270e4a 0xbfc1f986050612))))))) (q (q (q (q (q (q (w 0x277c3d480fb0f42 0x2043c78299013e 0x16f42118501055e 0x1e4c2dd84390f46) (w 0x2bd4110818b004e 0x9e3cb80270f26 0x1d2040c89d0179 0x22c40240438086)) (q (w 0x3ee01887cc817b 0x260de81cf0011 0x2f7445c80b10699 0xdea058c42f07ae) (w 0xc1c03a41658506 0x7be18080748317 0x1d20efc1df00e9 0x7ac03a42218542))) (q (q (w 0x7660ec807483d7 0x1d20e9c1d300e9 0xbec03a41e183c2 0x9362b18074847f) (w 0x1d2133c2550625 0x92c03a4281861a 0xa0e12a8afc8497 0x1d2127c255049d)) (q (w 0x4fc03a42a18aee 0xaa63c58074827f 0x1d2155c36d00e9 0xfb403a42c987e2) (w 0xbee207807485ef 0x23a08cc11900e9 0x1c403a408f84aa 0x3b6076807480e3)))) (q (q (q (w 0x1d20d3c255034d 0x7d403a4301883a 0x816102807483eb 0x1d208fc11f00e9) (w 0x95461b429f853e 0xc0e2bd807484ab 0x20aa03ac10300e9 0x7642ae41038346)) (q (w 0x1e003882c860f 0x2322184c0eb05a5 0x10e41648363018e 0x1cb2024c049073e) (w 0x7b402440c780ae 0x234c30d889a8093 0xc063820b05ba 0xc245a080f301be))) (q (q (w 0x10b431f4003855e 0x7ac0ec817b05a2 0xe15780490006 0x7b40f58c710405) (w 0x1262d5840905a6 0x137c63c861f0ad9 0xc315800b0092 0x2322024c89b0b4a)) (q (w 0x7b40fb42038bbe 0x100c1b1864c83ef 0x30fc3d3430d8b7e 0x16c42ee830c8627) (w 0x80c00183d7085a 0xe0b0800b0092 0x1e3409a831300d1 0xc13180950f4e))))) (q (q (q (q (w 0x5840c5823f00b6 0x22e4183840a8007 0xc07584330612 0xe15781610016) (w 0x118404981a90f51 0x584439818b0f8a 0x27c001802f0fbe 0x2e0b08ade8007)) (q (w 0x1264d28b5517e1 0x47c4fa820303ed 0x31bc41685390952 0x584418800b075e) (w 0xb3c0c587b304a6 0x3cc06f872b05a2 0x7b45a0400b8006 0x2c1d7882d00d3))) (q (q (w 0x62c41882530f66 0x20c2001c00302c2 0x584005c18b06be 0x94c101c82b03ef) (w 0xa6413f42cf8006 0x46426e87dc85a3 0x172c1c2430782c2 0x1e6401387a70146)) (q (w 0x692184c0250eae 0x26e4168430d88b2 0xc3404b80750202 0xc241578b410316) (w 0x69203ac2cf060e 0x31143de809788c2 0xc04f808b16fa 0x25fc02886b2834b)))) (q (q (q (w 0x1461768299157a 0x1d40d281190fad 0x1f6203ac2cf0006 0x1e3208cc1ed03be) (w 0x2d020d2c7a7026a 0x218208cc0750232 0xc0348007800e 0x108c24c41ed80ea)) (q (w 0x1bf438981010252 0x2d043a381eb03b2 0x16c3df8541030e 0x464108823f0316) (w 0x21ac001886108b2 0x7b4167807500d2 0x27c049406982c2 0x1ef404b87d680eb))) (q (q (w 0x1a4071800309ba 0xa640c384ee8127 0x21843ec87bf0a82 0x38c11f805b0126) (w 0x107a049c00300d2 0xc740494097869e 0xabc086825300ea 0xc842b581328127)) (q (w 0x24942728149019a 0x1acc44b867b1102 0x7e41b8833f0d62 0xb8420f849d062e) (w 0x4340ad853705be 0xa640cb8785108a 0x61c22d80b50a22 0x33418e886a819b)))))) (q (q (q (q (q (w 0x8fc129805b00ea 0x219400e87c30fba 0x38c08680030126 0x1a407382af01ae) (w 0x18ac03a82528127 0x25a049c10d0126 0xbc279822109d6 0x24c0ef8253013e)) (q (w 0x43407380d7055e 0x6940d6409380d2 0x25604a87a10f4e 0x62c04a82630405) (w 0x2c41540958006 0x6a2005c00304a6 0x1f5c62287bd08c2 0x25e001802510ca))) (q (q (w 0x28c22c86dd0a81 0x1e843d380770f1a 0x18ac04a800b012e 0x2e04980690006) (w 0xc00581a304a5 0x7dc08140958126 0x24c00581a3012a 0x941e2400b8006)) (q (w 0xc005808b0127 0x8cc37b8146812b 0x116404a85bd0846 0x22c0348077016a) (w 0x1e9a04ac0030016 0x2c0458025004e 0xb4204bc0950006 0x24dc16f87dd062e)))) (q (q (q (w 0x58400e82b30f86 0x39c06b85bd0246 0x1a403b8095012e 0x76001800b0116) (w 0x22c00e81f704a5 0x9aa001c0030016 0x15413a88b50a52 0x94432400b854e)) (q (w 0xedc4b7401d8f4e 0x1d2405f86bb0d4a 0x1a622c854106f2 0x89a03bc025004d) (w 0x21f432286b50002 0x6fc14782c50d42 0x22d413482f48003 0x113c13b84a30a4a))) (q (q (w 0x21ec019824108ba 0x4dc56c8245127a 0x21f413a86b50e86 0x172c15380550d36) (w 0x1ca204ac96f0117 0xa9c02a85cb08b2 0x28e00180f8812f 0x1342066c1111135)) (q (w 0x19cc0e240d787fe 0x2de05b81b48207 0x5a2011c0230085 0x1d1428486e9188e) (w 0xa4c2a785f5166a 0x98c087878c8087 0x4663d9809f0f8a 0x1ef426e86d90f85))))) (q (q (q (q (w 0x27c3e282630f1a 0x48e08c87bf0f66 0x100c3d882fb0e2d 0x112c2e580d901d2) (w 0x8bc59a89eb02ce 0x4ce142829f045a 0x36407484eb0411 0x4cc1eb840318b6)) (q (w 0x1f0c2a38503093a 0x262099c35504a2 0x78438b817b01b2 0x98c3c6811903a6) (w 0x4de3d9809f0f8a 0x51e155824b0e2d 0x2f7c0a3800f0161 0x163422582851172))) (q (q (w 0x1c1c3a1871f0bea 0x4cc0f984b90f62 0x140c24e8251026e 0x1f0c2a388f50866) (w 0x1f14131878d074e 0x27c09181190f7e 0xac413340b18f66 0x2c407e8003008e)) (q (w 0x1e3409183a70866 0x1ecc04f87c504c6 0x70c02840b189da 0x67c3e140518a8e) (w 0x3f63d980b10f56 0x63414c805d1119 0x10208cc1c70a22 0x66460980b902c6)))) (q (q (q (w 0x10ac3048c15140e 0xa643da851500ba 0x1ad4346866b031a 0x3e405887ab157a) (w 0x1ef2020c78d0f66 0xb0402040b9919a 0x2c43d5878d05d6 0x27c3d94041863a)) (q (w 0x10602081238f8a 0x17a402080fd0f7d 0x3f602f81e48083 0x3e4001854f0522) (w 0x2c43d585110082 0x5422c80428267 0xc26b87b30f7a 0x4cc3df804101f2))) (q (q (w 0x51e5b883bc826f 0x4dc3c681498f66 0x3e4001854f0522 0x2c43d5850b0082) (w 0x153c2858148826f 0x10407c80030522 0xb920a4c0b10f56 0x27c422c887b0086)) (q (w 0x1c7444e81490f1a 0x4dc2de80150b1a 0x3e4001854f0522 0x142c09987bf0082) (w 0x2b4a021c0b10f56 0x11642fa87450dd2 0x153c05887ab0522 0x2e402080f90006)))))))) (q (q (q (q (q (q (q (w 0x4cc3df80430872 0x1f0c31581228083 0x24a400140418082 0x104049404381f2) (w 0x226c3de40938f66 0x4ba020c0410126 0x5e2030c0e700c2 0x5b41ae8ae30b46)) (q (w 0x15c1d540938a5e 0x15e07580df01e6 0x34a058c30302f5 0x1bca002c1d1000a) (w 0xf6c02c40b98482 0x34e06d805a80b3 0x4b422f853f016d 0x10ac2c6897b170e))) (q (q (w 0x1ba437e85150352 0x1adc35c866b0d1a 0x21243c489a30d6a 0x1f7c17680030522) (w 0x2de419818d005e 0xc2c439854f028d 0xbc3ef82910a2a 0x20cc05b80410006)) (q (w 0x1ea403a8310816f 0x2e72017c02f016e 0xfac173833d08b6 0xbc4068867019e) (w 0x20643c808080eb 0xcf205bcb8106f1 0x36e17380810d66 0x162a06fc3df0981)))) (q (q (q (w 0xd0c0ac801b04e6 0x1acc38e829717e6 0xb9c14c815d0102 0x203442487891066) (w 0x203200dc515005e 0x1ea2040c02f0276 0x1ad4335808101be 0x206017880d067a)) (q (w 0x20604080750b79 0x1ea412681bf0cdd 0x20411184310c0a 0xa64017880d0022) (w 0x4442de40818896 0x71c33787a90862 0x21cc040886d01bf 0x20614c802f101a))) (q (q (w 0xa6401780df1019 0x13041ef807481bf 0x37c43688730b7a 0x3040c0804880eb) (w 0x203417380750f52 0x273203ac081005e 0x108c21887a90302 0xb9c14c808100ea)) (q (w 0x6c419802f101a 0x1d622c84f08037 0x206148854f15a5 0xb7409782b901a9) (w 0x89c0fc804f0862 0x189c3228317043e 0x20844b782a70d42 0xa3c0df82e7060a))))) (q (q (q (q (w 0x356017880d0082 0xa9441081f90651 0x1a34309896f043e 0x183c35986b510f2) (w 0x145406a81770322 0x10414781bf05ce 0x6c419802f101a 0x227404940d592ee)) (q (w 0x35414089768127 0xa206ac01b0082 0x22743368ae30aa6 0xb9c55986b310f2) (w 0xa0443980df8532 0x203402088490f12 0xb9c4f040e7805e 0x3ce3d4802f101a))) (q (q (w 0x48e15385cb007d 0x3543d480f301cd 0xb6a00dc01b1066 0x14740dc40d58a06) (w 0x6c3ef802f101a 0x21b42f480cc81cf 0x68c41940cd81ce 0x16f44e0810d019a)) (q (w 0x17a4073886d0222 0x26743168452819b 0x334419802f0036 0xbc01887a8805f) (w 0x10200dc01b0fbe 0x1cc5b3402f81ca 0x15bc54a874480e7 0xad447a40cd8a16)))) (q (q (q (w 0x39e63d85bc81cb 0xf1c2b785030b09 0x2f92079c09f0f9a 0x1c1c37480f30a22) (w 0x151c22387430e8a 0x3ce04f83110ff6 0x3e2073c43101cd 0x27c088c10d04a6)) (q (w 0xc3c0828072825b 0x10cc09687cd1356 0x27c415801b013e 0x27c41541058036) (w 0xc7c036412d8036 0x39c00d809f1062 0x392036c12d0866 0x12cc09681050422))) (q (q (w 0x3340e4406d80da 0x33614885c50a9e 0x2242072c56f0731 0xfac08840e787d6) (w 0x6c04f89771122 0x17d2036c06d07c2 0x1ba451d410588b2 0x2b1c18b86fb0c46)) (q (w 0x61c22d827f0a02 0xa4c00d862b0b76 0x1f3404f80410362 0x1e3a088c0030616) (w 0x94149858d0d3e 0x1ba43e680030a9e 0x153c22c85f50e8a 0x44608887dd0006)))))) (q (q (q (q (q (w 0x99a094c1010251 0x27c00d82ef007a 0x1f5c00187cd0bd2 0x27a416b403d8222) (w 0x153c14988cd0a02 0x4443eb811d0006 0x1f7201ec7cd007a 0x27c00d803d1266)) (q (w 0xf608887d70f9a 0x1f5a078c0f10081 0x4463ee87d909ba 0x38208ec0811061) (w 0x153c08240e190f2 0xcc1398588825b 0x72c29781bb04be 0x56409687490d4a))) (q (q (w 0x1acc38e833b0686 0xa4c3cc875701c2 0x6c1dc87a70a9e 0x744184033813e) (w 0x3862368040803b 0x1d7201fc1bf007d 0x922057c0af049e 0x17b2096c2990a22)) (q (w 0xa9c541412f96f6 0xaf2099c0550b96 0xc07c83b90232 0x27c00d810d04c6) (w 0x1b6400d411990c2 0x1f5a09dc09f026f 0x4ec43280ad0062 0x3e408c87a110c2)))) (q (q (q (w 0x1c740d740ad8006 0x218412a851100be 0x2274299405f815a 0x20ec055871d0082) (w 0x17c3eb84f90846 0x2b4430854b100a 0x143c382871c80bf 0x73408cc54b1076)) (q (w 0x2b4430886500be 0xb9c26487d680bf 0x1c7435289250546 0x218441d850f0e4e) (w 0x17c31580bd015a 0x7a02fc09f0036 0x6c3d083b9170e 0x944056413b813e))) (q (q (w 0x8f202fc86100be 0x1db444e85cb064e 0x2df4315883b0e3a 0x95402f8805017a) (w 0x27c00d8861015a 0x98c08787a080bf 0x2b602f809f0036 0xef40a3c31d0f41)) (q (w 0x1f5c04087270d76 0x17c04f801b015a 0x17c55e81468103 0xa220a4c09f0036) (w 0x6c02f815d8ae2 0x4ec04f808110ca 0x6fc0a486b50d1a 0x27c0408b7d017a))))) (q (q (q (q (w 0x2f44d687d6817b 0x27c02f808116fa 0x2f618e801a8103 0x2df45af85d504ad) (w 0x201404f801b10ca 0x2b43eb80810006 0x201441c877901be 0x2b43eb80810006)) (q (w 0x27c00d805f028e 0x20617e804080bf 0x2e2056c1ef0081 0xf441f18373183e) (w 0x37e1db852a8173 0x17a09dc62b0035 0x7a0a3c025029e 0x27c174801b0352))) (q (q (w 0x29920a3c1470896 0x17428a8abd0856 0x6c00f814706aa 0x6a00fc09f05d2) (w 0x9c00f806702ba 0x21e40494147803e 0x1e542f081568127 0xd0c18b815900d2)) (q (w 0x1acc37b871d1606 0x1e643ab82990126 0x1164033801b0772 0x24e00f81470f4e) (w 0x51c0d2803303dd 0x7c033801b0772 0xc64081820c8293 0x67417882f5012e)))) (q (q (q (w 0x18bc595825f0336 0x34405f82750d76 0x841bc873d0e92 0x16c2a082a70b96) (w 0xcc22c80930292 0x4d43cc87570966 0x1e9c033801b0772 0x16a049c01f028e)) (q (w 0xaa42a1846d016e 0x2de0f1851d0592 0x197c342802b0009 0x1a9413282c7058a) (w 0x16153801f0d76 0x126c04d83d50cb1 0xa447084cf05ee 0x1d2443d8ae30a72))) (q (q (w 0x10d405b845d000a 0x78c16482a90a86 0x12cc02a878f0a3a 0x4d40d287990eae) (w 0x17c033801b0772 0x16c2e582a70126 0xae00f81470f4e 0x254350848f0119)) (q (w 0x1e643ab82c51006 0xa9c033801b0772 0x172c2f785150532 0x7c04981470f4e) (w 0x12f404589be811b 0x14e4225808d0366 0x1e643ab887b0bde 0x17c033801b0772))))))) (q (q (q (q (q (q (w 0x16c2e582a70126 0x7c01581470f4e 0xbd400582468117 0x6dc349809d0142) (w 0xb1c16281c51632 0x2cac12f826515b2 0x1d2413a86bb0d4a 0x172c015808b0e7a)) (q (w 0x1e643ab805b054e 0x1e9c033801b0772 0x6940f7801f028e 0x51c033801b0772) (w 0x178c057400b803e 0x31c0bd82bf027a 0x24c02f83b9034a 0x19c00d81470016))) (q (q (w 0x6944bc8091003e 0x51c049805f0772 0xae00f80670036 0xee4000859b1685) (w 0x600f80670036 0xee401582bd0a2a 0x6c00581470f4e 0xaf2015c01f00ce)) (q (w 0xee4280851d0002 0x51c3d380670036 0x6015800b003e 0x1e3c374827d0031) (w 0x172c43d803f0e8a 0x153c000805b054e 0x6c1dc800b0526 0x7c0a387a700ce)))) (q (q (q (w 0x7c03380bc8003 0x2e404b40018002 0x18bc19d819d0632 0x8403480d1066e) (w 0x9d42e582a706f2 0x1d2435d873d0266 0x1b842128a7b0922 0x1bf4563817f0e86)) (q (w 0x2e22c85410e8e 0x10f409c867304f5 0x5fc005833505e6 0x1094563849114f6) (w 0x9d422c85cb054e 0x1bf43a186e10e7a 0x4a2005c5410e8e 0x17c415402b81b2))) (q (q (w 0x17e157853c807f 0x1b2033c25900d9 0x7c0d04069874e 0x23618e806c8117) (w 0x1c2036c28900d9 0x109c11540718442 0x24e288826c8123 0x69a04ac26f1405)) (q (w 0xc400c4097803e 0x36006802a8033 0x6a004c1cd0011 0x177400d402b8bc2) (w 0x2be195801a8137 0x6a05bc61f0035 0x121400d40b9890e 0x2fe197801a817b))))) (q (q (q (q (w 0x6a063c32d0035 0x189400d40d18c46 0x4a6310801a8207 0x122200dc6290035) (w 0x181c19841338c0e 0x4e6303862c826b 0x10209ec4730081 0x37402040e381c6)) (q (w 0x51e185804081bb 0x1020a4c3050081 0x64c020415788ea 0x54e0a9804082b3) (w 0x102077c0ef0081 0xa04020415182a2 0x5060a181408083 0x11e207bc14301ed))) (q (q (w 0x50c133415d8286 0x30340df892a8287 0x20c20b0c10d012e 0x33454e8167828e) (w 0xa0c2b7850904a6 0x392066c7cd0006 0xd5403d40e58a96 0x2bbc26a845b0122)) (q (w 0x1fc05a81390bfe 0x20b428e89ad03ce 0x94c214800301ca 0x13740b3407b819a) (w 0x20c203fc2530186 0x191c26e85a11556 0x1a94453807f03d2 0x152c360870d0e16)))) (q (q (q (w 0x94c2148003105a 0x2f1c156865480ff 0xe2c1f284d909b6 0x5f41c18381038a) (w 0x2d3c4d2804f0ad6 0x1b1c37086fd0472 0xa1414382950b96 0x2cd417287430e8e)) (q (w 0x153c22c821d020a 0x26b40f38a771062 0x208c3b787cd0a3a 0x142412984290006) (w 0x20c2048c07f00f6 0x2bbc284800300ea 0x30e04882530186 0x153c22c8b390e39))) (q (q (w 0x29dc066c831023a 0x4a40b2810282cf 0xb84063820e82cb 0x282c0b2841311b6) (w 0x2bbc07b800f0076 0x16f415783110022 0x33425f8b4102be 0x244061821102ce)) (q (w 0x94c214800307c2 0x94a03dc07f00f6 0x2ea03fc82d16ca 0xd6c24083410b3a) (w 0x1d0c37087070852 0x20441885cb011e 0x1dbc03f8aef05ca 0x20b412980031046)))))) (q (q (q (q (q (w 0x16ec300813080ff 0x10e4188883105fe 0x79c2ff8084811f 0x874418808f0992) (w 0x1ec03f825307c2 0x1ba408e87cc810b 0xc2a781050e8a 0x23e0428aef1062)) (q (w 0x20404781170991 0x1ee03d807f010a 0x324214845908dd 0x1ec3fd81b91062) (w 0x153c08787970a3a 0x1ec3fd81b91062 0x1fe0f181b30a3a 0xe628e807b0071))) (q (q (w 0x1bbc29c81db0461 0xe0c1aa837309aa 0x2694248817d0226 0x1bdc38e8045167e) (w 0x9841a385310d8a 0xe441884590a12 0x6428e876f084e 0x43c3cb80c900fe)) (q (w 0x40a01cc07b0ff6 0x1caa022c2df0826 0x4fc2d88165095e 0x42416c84110826) (w 0x11405f80c7010e 0x155c038835080ff 0x4a42108c6301fe 0x1041cb815c810b)))) (q (q (q (w 0xecc2d88605009a 0x24dc04280bd081a 0x2fc063808700fe 0x13243818243008a) (w 0x220c1f581b90b7a 0x20b403d87fb07c2 0x90c02040458072 0xe84407860502ba)) (q (w 0x2bc0638557072e 0x220c081812902ca 0xf8403d87fb07d6 0xaec09f872a809b) (w 0x21c022824305aa 0x2e405780c7101e 0x13240268413126e 0x137441883eb0b7a))) (q (q (w 0x1ec3fd8039105a 0x90c038404587c2 0x1cac07f8557101e 0x3444c282b7040e) (w 0x11416f82e30792 0x13405c8413126e 0x220c1f585bd0992 0x1fec1f084dd1062)) (q (w 0x11601c882d00f6 0x32441885c50671 0x2d94020404d8852 0x1341f584c901ca) (w 0xe441683e1008a 0xe603d87fb0192 0x84401c80fb0f2d 0x1ec42387fa8073))))) (q (q (q (q (w 0x20c2022c0390f9a 0x1e5c26e804d81ce 0x1ec3fd83e1008a 0xe42498c0c808b) (w 0x114416807b0ff6 0xd1c249879680e3 0x1fec0dc883100e2 0x114416843900f6)) (q (w 0x1e5c6068a0e80e3 0x1fec22c8425011a 0xe4022882d00f6 0x19a4009407f9062) (w 0x33c22d8769011a 0x20b401c87cd0082 0x1ec3fd807f008a 0x2346064013884a))) (q (q (w 0x216046882c80ff 0x1fec1f080750099 0x1f34038850b00f6 0x1e5a026c0130072) (w 0x1fec009804d02c2 0x1fc01c87cd00f6 0x114416807b0ff6 0x97406940138072)) (q (w 0x161c38682150d4a 0x1c740498503154e 0x12540b180788073 0x60c225880f022a) (w 0x29dc441860504ba 0x1bdc33488230ede 0x10ec14540458182 0x1a6c45a8ad1064a)))) (q (q (q (w 0x34c15385d1153e 0x1274411876f101e 0x85c022825d00aa 0x1c74049874f0536) (w 0x152429d853903fa 0x15428184e30072 0x1a46068797093a 0x844009803f0e22)) (q (w 0x1a43cb8c0d14fa 0x71c1088013007e 0x7ec31b40398d16 0x87c02981830896) (w 0x14e42a485810c0a 0x1a8c04489610cfe 0x21c06082a70486 0x1e5c606880f01a6))) (q (q (w 0x5d403480af018e 0x29dc441812901a2 0x1dbc01c85690ade 0x140c009803f1046) (w 0xe634581c70422 0x203a022c54b0081 0x1a940208149046a 0x1060228aa70e1a)) (q (w 0x122022c0691819 0x2f3412e40498306 0xe443c892501a6 0xfc10880450082) (w 0x11ac1e540398026 0xc3c0b98133072a 0x106009803f00e6 0xe43e684b314ee))))))))) (q (q (q (q (q (q (q (w 0x226c01f40398b7a 0x2ca2026ca770026 0xd54157814f0a6a 0x1f34141805d178a) (w 0xfc1eb842d09f2 0x143c001854b0026 0x14e129842b105a 0x14c21680410289)) (q (w 0x46c0268013007e 0x6e2020c013007e 0x13602087fb0872 0x112c0ab808b0091) (w 0x2d41aa8a7880a7 0xa9c216890117ba 0x10ac029825d101e 0x20b40e380450a02))) (q (q (w 0x17402087fb009a 0x4c01f80690f2e 0x1e5c11283cf0f9a 0xf3c3e6804500d2) (w 0x1043fd8013007e 0x1fec0dc804d105a 0xe441640458082 0x1fec009803f063e)) (q (w 0xfc21680450082 0x2bc00d40398026 0xb5c172401b8056 0x10b401f404182d6) (w 0x3f441640458026 0x20c42a780450982 0x145400182830072 0x153c6378252809b)))) (q (q (q (w 0x14e00180391062 0x16f45a080590995 0xfc02980f10b7e 0x102029c0450026) (w 0x20b428387070e86 0xe4418804d00a6 0xebc07840418006 0xabc5d48095105a)) (q (w 0xfc12980410f9a 0x11401c88310026 0x2dc05681348083 0x3d40328b6700fa) (w 0x264c0b880ed0242 0x1e5a007c00f126e 0x20c407480ef075e 0x136009803f0072))) (q (q (w 0x16f4020800f0e55 0x3e0228013007e 0x13400780a7061d 0x20c405a80d5039a) (w 0x5402087fb0072 0x140c6358013007e 0xe44188547093a 0x3e0228013007e)) (q (w 0x30ca026cc6f0f2d 0xfc395817b01ba 0x512029c0450026 0x3e2598045001e) (w 0x279408f8c970f99 0x2d400b80ef0b56 0x4c01f840b0806 0x16602087fb008a))))) (q (q (q (q (w 0xfc02c81531419 0x3c41680450026 0x20c42a6836f06aa 0x20c202cc3a50072) (w 0x19d2032c039144e 0x52c0a6874d02aa 0x1a0423b802d058e 0x192016c0c10d4a)) (q (w 0x30401b802d0e92 0x1fec411876f00b2 0x20c42a683890082 0xb61d483a50072) (w 0x4340168ba91819 0x20b402087fb008a 0x3c042402d801e 0x20c2016c02d0f2e))) (q (q (w 0x2ea201bc03908ba 0x166007882d008a 0x5cc05e814105f1 0xb7c05682790212) (w 0x6c01580af05ba 0x203c5a785690ade 0x1fec152859b054e 0xe4418854d0082)) (q (w 0x17d200dc7cd0a16 0xe4418854d006e 0xb2c10c858c806f 0x1d1435286e9058e) (w 0x1043fd80370e92 0x142c01c88310a9a 0x2d402c801b0f9a 0x1a843228096806f)))) (q (q (q (w 0x6fc3cb8c0d059a 0x1fec05a80590f9a 0x13c2032c0370082 0x194017806988c2) (w 0xdc02c87cd0a16 0xe44188013007e 0x20c428584f0806f 0x1643e6845d0072)) (q (w 0xfa032c0391062 0xde01b8013126a 0xdc1d887450be9 0xb401c88310a9a) (w 0x10ac5f48796806f 0xfc10d80150706 0xb6285802d0026 0xb4032801b0589))) (q (q (w 0x1d0c36387490d4a 0x1043fd8b350bea 0x153401b83ad0a16 0x1fc3e680391062) (w 0x3c41680410ff6 0x384491401b80b2 0x11409e8bdc805b 0x1a201bc013007e)) (q (w 0x279426887cd0a02 0x20b401c88310952 0x4c01f8017001e 0x3640264065806e) (w 0x4c01f80650e56 0xe4418854f006e 0xe411d883080cb 0x1a4074879680d3)))))) (q (q (q (q (q (w 0xdc009803f00ca 0x1e5c606804880cb 0x11843e680410ff6 0x804024c0391062) (w 0x19418084d303ea 0x1145398363006e 0x5c05a800f105a 0xb5a01bc013007e)) (q (w 0x1f34141827d11d6 0x134c4f285390602 0x3c41680391062 0x2ea427887cc80cb) (w 0x11401c883108c2 0x1a6284800f105a 0xb2428e80b50091 0x4c01f801700d2))) (q (q (w 0x26a038c00f105a 0x1c444c84c30272 0xfe420080690592 0x5c022803900ca) (w 0xdc2538013007e 0x622032c00f105a 0x303408e81bf0506 0xe44f280230f9a)) (q (w 0x8e3cb80410ff6 0x1a9444e8a5f0051 0x1741c186cd0d8a 0x1643e68c0d0856) (w 0x1cac01183550a12 0xbc06e80ef0f2e 0xdc29084a700ca 0xe441888230ede)))) (q (q (q (w 0x3c41680410ff6 0xfc00b80b50036 0x2774163401b8026 0x1e5c606842b00ba) (w 0x7043e680410ff6 0x1f3428580b5008a 0x20b425481d7002a 0xf6402087fb001e)) (q (w 0x8e00d8013007e 0x8c1aa841516cd 0x4c01f801b008a 0x3bc395401b802a) (w 0x6c361804901ba 0x2ea405a8013007e 0x6e007882d008a 0x101c3b28369185d))) (q (q (w 0x114009803f07ae 0x8e00d800f105a 0x54491844116cd 0x114009803f06c6) (w 0xa600d800f105a 0x1f3427882a10161 0xeec26685010a3a 0x2d6422583d914e6)) (q (w 0xfc014840b080e 0x11401c88310026 0x3e00d800f105a 0x1c6400a85670e79) (w 0x170c3cd809b0896 0xfc00d800f0046 0xe441880450026 0x3c02284c0801f))))) (q (q (q (q (w 0x8e27c87cc8037 0x20b4598844b0ef6 0xfc2d385c30036 0x1043fd80450026) (w 0x3c1cb80391062 0xde0e380228053 0x1d0c3838be50045 0x3c02087fb008a)) (q (w 0x8e01c88310a8e 0x143c01185470be9 0x20b41aa80391062 0x12422583ca8093) (w 0xe5c0228013007e 0x12f400b89008093 0x1660078013007e 0x240405481ab0e55))) (q (q (w 0x164296837511a6 0x10e40258013007e 0x30bc2d84059801e 0x1241b4805907ea) (w 0x4c01f804b0052 0x2dfa014c355001e 0x114009803f0426 0x1f340838be48093)) (q (w 0x1043fd804509f2 0xe44188547001e 0x5ba025c82d0a1e 0x34057872b0416) (w 0xfc27c8c0d01e6 0x11401c88310026 0x3600780410ff6 0x20c402081850ff5)))) (q (q (q (w 0x111c01540598072 0x8140bd85b10046 0x3402c87cd031e 0x4c01f804b101e) (w 0x1043fd80391062 0x36416850f001e 0x255402986c30099 0xfc024800d0942)) (q (w 0xd5400780450026 0x20b401c88310a8e 0x248c539400d8036 0xfc006803b06ca) (w 0x3601480450026 0x3422580230be9 0x6c41685470a1e 0x361aa80391062))) (q (q (w 0x1140098a0d007d 0xdc2bc401b801a 0x2d402087fb008a 0x143c01c88310a8e) (w 0x6c00b839f105a 0x340078013007e 0xfc022800d17be 0x1c1c5cd400d8026)) (q (w 0x7c07c400f90fa 0x5e191886a8027 0x24b2009c2af0025 0x1a00dc12502b2) (w 0x2dfa011c0e301e2 0x1f62014c06102a2 0x21ac2e580031686 0xb04246805b028e))))))) (q (q (q (q (q (q (w 0x49a015c7d90a2a 0x164403182290036 0x13f40ea87130202 0x8c157802b05a6) (w 0xae21680948037 0x6c00382af0046 0x8c49a8016806f 0x6c3d182ed000e)) (q (w 0xc2f480370fb2 0x5c0a3886a802f 0x4ec11d886a802f 0x27c3d180071136) (w 0x19c09d8142800f 0x5c00180071122 0x1e8a003c82d013e 0x1c403801f1122))) (q (q (w 0x5e416809f0276 0x71404e86931411 0x97c06f8ad9036e 0x9d435d80051656) (w 0xf3439e87490a42 0x4f449e83790042 0x20b441e877d0896 0x1c40382a707c2)) (q (w 0x5c435881b0b96 0x20b43be800a800b 0x2b440d8007100e 0x2402005c01710d6) (w 0xbc219802d000a 0x1e8c056800b10c2 0x1c403882d003e 0x1e8a002c82d013e)))) (q (q (q (w 0x6e00f800b8062 0x1440382e70fb2 0x206a002c82d000e 0x5c435812300ce) (w 0x7c3d180051456 0x164168007100e 0x1c403801b1059 0x20b2002c0050037)) (q (w 0x1c40387d905ce 0x314c0054021800a 0x160108005000e 0x1f64416877d01b5) (w 0x201c00b886b000a 0x1600d883d000e 0x1e00f803d0f91 0x2e00682e70145))) (q (q (w 0x3e200bc2e701f1 0x56c171401b833e 0x87c5f981f9062e 0x1a8443e86450d6a) (w 0x144414c80670216 0x140e3819f003a 0xfc0028043001a 0x24a400540218222)) (q (w 0x4440108005007e 0x3400d80048017 0xc0e181188037 0x6e00680050036) (w 0x191435a85cd044d 0x2b408586a110fa 0x144421981c7005e 0x4aa010c299000a))))) (q (q (q (q (w 0x223405a804f02b6 0x71c3d38187128e 0x652011c2990a22 0x2fcc1a1809302fe) (w 0x3c35a871f048a 0x8c010854b025a 0x1e1421985110532 0x71c00b87a7108a)) (q (w 0x18a007c0051016 0x3c075843302b6 0x6c3d3800b001a 0x28404e838e801f) (w 0x2cac12f82c70cba 0x1d2413a86bb0d4a 0xa9c2e5887b0e7a 0x11340e781bd00aa))) (q (q (w 0x7fc00a8504802f 0x2c007878f07c2 0x3e00f80a28017 0x2c006800500a2) (w 0x7c001880a802b 0x1444062401b9062 0x6c0e1828f05da 0x540058831000a)) (q (w 0x5400387cc802b 0x224401340078016 0x2e003813b000e 0x5601f813b1135) (w 0x2c003800d004a 0x2e26e803e800f 0x6e00280070afe 0x1d5c00b80ad00b5)))) (q (q (q (w 0x2c1f0801b0f32 0xc07c800d0a8e 0xd40654017800a 0x2be41a280310eae) (w 0x1aec35287070dfa 0xa743a487430e8e 0x61c12d85f5051a 0x3e42a3801708c2)) (q (w 0x14003800d0006 0x151c0178c6a802f 0x6e1e3849d0866 0x1a2405983770155) (w 0x24841d4806f0c9e 0x25ac0e781bd0586 0x1c1c3748c250972 0x1d0c3a288970d02))) (q (q (w 0x61c2fa873d0e92 0xf1c24e801b08c2 0x6e10880550a8e 0x8dc09780a50011) (w 0xbc429384f5093a 0xa34199827506fa 0x2d3c3b6873d0ad2 0x151c15385cb10f6)) (q (w 0x263ab879900aa 0x1bf4039847d04e1 0x2b423085f50e8e 0x5c00d800900b6) (w 0x142a380070016 0x26006800301f2 0x22005c031000d 0x1e9a004c0050a1e)))))) (q (q (q (q (q (w 0x3c00480070062 0x4dc0134009801a 0x2400180f9003e 0xc40194009801a) (w 0x3e401f800d003e 0xf1a007c0070012 0x4643d3401784a2 0x73400780170037)) (q (w 0x1c00280f9003e 0x11a007c00d0012 0x9bc21980990052 0x2d0200bc00701e2) (w 0x38c00b803f00d6 0x3c0068009000a 0xfc26e801c802f 0x152c041887a8043))) (q (q (w 0x1e9c009802a8047 0x3c4040805b0046 0x1400780170042 0x3e0068009000e) (w 0x3e400f8027026e 0x3c0a3800d001e 0x2c013801a801f 0x1407c801f039a)) (q (w 0x143c554400b8012 0x152c1498015002f 0x560078009000a 0x1c9437e83e9092d) (w 0x61c3d3842b1076 0xa4c2a58017007e 0x140c02b864a8037 0xc5c02f8993093a)))) (q (q (q (w 0x11843a486bb067e 0x5c01f801b12be 0x542a582930062 0x240c38007000a) (w 0x16006800b001e 0x14003c09f0019 0x12004c019000b 0x1474002400b83ce)) (q (w 0x562548004801f 0x1200bc4c50009 0x7c4002401983ba 0x7e5d480048037) (w 0x12010c4390009 0x1b40024023811a 0x460088004804b 0x12014c0d70009))) (q (q (w 0x600680f90002 0x8446640058006 0x7428a80748057 0xfc004803d0006) (w 0x16fc218802b0002 0x1dc01f40038042 0xc012800d0013 0x2c16940038056)) (q (w 0x1449a83228043 0x4c010803d05da 0x9600080f1001a 0xae0d4844b0f3d) (w 0x51c010803d004a 0x4c1f0800101e2 0x5402b4025801a 0x7c00780210052))))) (q (q (q (w 0x2e000800d0016 0xbb4012839b0009 0x4009800b007a 0x5ec2d8400f801a) (w 0x16ec00c801b002e 0x4ec00880011682 0xf41f0802b000e 0x3400080130016)) (q (w 0x2d428f4007801e 0x94005803d000e 0x1e00680130002 0xb5c2fa80f11269) (w 0x153c2c6871d113a 0xa4c28480270f4e 0x14000800d000e 0x1ba413e40018006))) (q (q (w 0xfc2a781050e8a 0x3400280010526 0x400440038006 0xc00e4005801a) (w 0x118001000a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h48 h56 h58 h64 h91 h92 h94 h96 h100 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478315 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4023,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z943 u27 27),Z2161,(R u94 Z3200 94)⟩,⟨(R u71 Z330 71),(R u71 Z1174 71),(R u48 Z2392 48),Z3458⟩,⟨(R u91 Z522 91),(R u94 Z1534 94),Z2647,Z3764⟩,⟨Z770,(R (R u36 Z1843 36) u40 40),(R u56 Z2863 56),Z3929⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,Z993,(R (R u107 Z2222 107) u123 123),(R Z3258 u123 123)⟩,⟨(R u1 Z396 1),Z1220,(R u57 Z2497 57),Z3568⟩,⟨Z574,Z1563,Z2700,Z3829⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),(R u57 Z2928 57),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4093,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,(R u101 Z2304 101),Z3331⟩,⟨Z452,Z1288,Z2568,Z3651⟩,⟨(R Z647 u69 69),(R Z1631 u64 64),Z2758,Z3875⟩,⟨Z876,(R u37 (R u7 Z1973 7) 37),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z3975⟩⟩,⟨⟨⟨Z181,Z4134,Z181,Z181⟩,(R u94 Z1107 94),(R u48 Z2345 48),Z3424⟩,⟨Z477,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2615,Z3710⟩,⟨(R u7 Z722 7),Z1732,Z2796,Z3900⟩,⟨Z902,Z2117,(R u121 Z3144 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z952 91),(R Z2168 u122 122),Z3227⟩,⟨Z334,Z1187,(R Z2432 u112 112),Z3501⟩,⟨(R u107 (R u91 Z535 91) 107),(R u94 Z1544 94),(R u56 (R u36 Z2653 36) 56),Z3780⟩,⟨Z775,(R u37 Z1875 37),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3937⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4069 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,Z999,(R u36 Z2238 36),(R Z3263 u123 123)⟩,⟨(R u65 Z421 65),(R u57 Z1244 57),(R u121 Z2523 121),Z3596⟩,⟨(R Z595 u92 92),(R u91 Z1590 91),(R u37 Z2719 37),Z3833⟩,⟨(R u65 Z849 65),(R u37 Z1912 37),(R u121 Z2941 121),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4101,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1049 u5 5),Z2325,Z3339⟩,⟨Z456,(R Z1312 u58 58),Z2580,Z3656⟩,⟨(R Z675 u30 30),(R u37 (R u1 Z1677 1) 37),(R u56 Z2765 56),Z3879⟩,⟨Z880,(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57),Z3981⟩⟩,⟨⟨⟨Z261,Z4153,Z261,Z261⟩,(R u7 Z1135 7),Z2354,Z3433⟩,⟨Z481,Z1406,Z2619,Z3733⟩,⟨(R u71 Z739 71),Z1758,Z2806,Z3904⟩,⟨Z906,(R Z2138 u58 58),Z3158,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4051,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u107 Z2200 107),(R Z3233 u64 64)⟩,⟨(R u71 Z361 71),(R u56 Z1195 56),(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3515⟩,⟨Z560,(R (R u94 Z1549 94) u96 96),(R u56 Z2660 56),Z3786⟩,⟨Z785,(R u101 Z1889 101),(R u57 Z2920 57),Z3941⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4077 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1017 u92 92),(R u124 (R u107 Z2259 107) 124),Z3318⟩,⟨(R u65 Z430 65),(R u121 Z1268 121),Z2537,Z3614⟩,⟨Z602,(R Z1603 u96 96),(R u101 Z2738 101),Z3852⟩,⟨Z859,(R Z1931 u40 40),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3964⟩⟩,⟨⟨⟨Z152,Z4120,Z152,Z152⟩,(R Z1073 u69 69),(R u48 Z2333 48),Z3382⟩,⟨Z460,(R u94 Z1331 94),(R Z2591 u122 122),Z3663⟩,⟨(R u94 Z694 94),(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56),Z3884⟩,⟨Z887,(R u57 Z2070 57),(R u57 Z3118 57),Z3986⟩⟩,⟨⟨⟨Z285,Z4161,Z285,Z285⟩,(R u7 Z1148 7),Z2372,Z3439⟩,⟨Z485,(R Z1469 u30 30),Z2627,Z3756⟩,⟨(R u71 Z748 71),Z1765,(R u56 Z2813 56),(R Z3910 u96 96)⟩,⟨Z910,(R Z2143 u58 58),(R (R Z3182 u30 30) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,(R (R u107 Z2217 107) u123 123),Z3240⟩,⟨Z386,(R u56 Z1200 56),(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3534⟩,⟨Z569,Z1555,Z2677,Z3823⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),(R u57 Z2924 57),Z3946⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4085,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1022 u92 92),(R u37 Z2285 37),Z3324⟩,⟨Z443,(R u121 (R u91 Z1276 91) 121),(R Z2562 u58 58),Z3618⟩,⟨(R Z621 u5 5),Z1623,Z2753,Z3866⟩,⟨Z868,(R u101 Z1938 101),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3969⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4128,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1097 u30 30),(R u48 Z2341 48),Z3388⟩,⟨Z470,(R u91 Z1384 91),Z2606,Z3675⟩,⟨(R u7 Z713 7),(R u36 Z1724 36),Z2773,Z3896⟩,⟨Z895,(R u121 Z2096 121),(R u121 Z3137 121),Z3993⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1167 71),(R Z2377 u112 112),Z3451⟩,⟨Z489,Z1499,(R Z2642 u123 123),Z3760⟩,⟨Z761,(R u36 Z1822 36),Z2843,Z3921⟩,⟨Z917,Z2152,(R u94 Z3188 94),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4024,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z945 91),(R Z2164 u122 122),(R u94 Z3204 94)⟩,⟨(R u71 Z331 71),(R u71 Z1175 71),(R Z2408 u43 43),Z3488⟩,⟨(R u91 Z525 91),(R u94 Z1535 94),(R u56 Z2648 56),Z3775⟩,⟨(R u48 Z771 48),(R (R u36 Z1844 36) u40 40),(R u56 Z2866 56),Z3930⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4065 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z994,Z2223,(R Z3259 u123 123)⟩,⟨(R u1 Z398 1),(R (R Z1232 u96 96) u120 120),(R u57 Z2499 57),Z3569⟩,⟨Z576,Z1568,(R u37 Z2703 37),Z3830⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),(R (R u57 Z2929 57) u58 58),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4094,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1041,(R u101 Z2313 101),Z3333⟩,⟨Z453,Z1302,Z2570,Z3652⟩,⟨Z652,(R (R Z1632 u30 30) u64 64),Z2760,Z3876⟩,⟨Z877,(R u37 (R u7 Z1974 7) 37),Z3105,Z3978⟩⟩,⟨⟨⟨Z184,Z4135,Z184,Z184⟩,(R u94 Z1120 94),Z2346,Z3425⟩,⟨Z478,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2616,Z3712⟩,⟨(R u7 Z723 7),Z1755,Z2797,Z3901⟩,⟨Z903,Z2124,(R u121 Z3149 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z958 91),(R Z2169 u122 122),Z3229⟩,⟨(R u7 Z335 7),(R u56 Z1189 56),(R u48 Z2439 48),Z3509⟩,⟨(R u107 (R u91 Z538 91) 107),(R u94 Z1545 94),(R u56 Z2654 56),Z3782⟩,⟨(R u48 Z776 48),(R u37 Z1879 37),(R (R u56 (R Z2884 u40 40) 56) u64 64),Z3938⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4070 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1000,(R u48 (R u36 Z2241 36) 48),(R u124 Z3291 124)⟩,⟨(R u65 Z422 65),(R u57 Z1245 57),(R u121 Z2525 121),Z3609⟩,⟨(R Z596 u92 92),(R u91 Z1592 91),Z2722,Z3837⟩,⟨(R u65 Z851 65),(R u37 Z1913 37),(R u121 Z2942 121),Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4102,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,Z2329,Z3372⟩,⟨Z457,(R (R Z1313 u30 30) u58 58),Z2583,Z3658⟩,⟨(R Z677 u30 30),(R u37 (R u1 Z1678 1) 37),(R u56 Z2766 56),Z3880⟩,⟨Z881,(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57),Z3983⟩⟩,⟨⟨⟨Z267,Z4156,Z267,Z267⟩,(R u7 Z1137 7),Z2361,Z3434⟩,⟨Z482,Z1408,Z2620,Z3746⟩,⟨(R u71 Z742 71),(R Z1760 u100 100),(R u56 Z2807 56),Z3907⟩,⟨Z907,(R Z2140 u58 58),(R (R Z3179 u58 58) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,Z973,(R u107 Z2203 107),(R Z3234 u64 64)⟩,⟨(R u71 Z365 71),(R u56 Z1197 56),(R (R u48 Z2458 48) u64 64),Z3519⟩,⟨Z563,(R (R u94 Z1550 94) u96 96),(R u36 Z2663 36),Z3789⟩,⟨Z795,(R u101 Z1890 101),(R u57 Z2921 57),Z3942⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4078 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1018 u92 92),(R u124 Z2265 124),Z3319⟩,⟨Z436,(R u121 Z1270 121),Z2541,Z3615⟩,⟨Z605,Z1611,(R u101 Z2740 101),Z3853⟩,⟨Z864,(R u101 Z1934 101),(R u57 Z3010 57),(R Z3965 u96 96)⟩⟩,⟨⟨⟨Z155,Z4121,Z155,Z155⟩,(R Z1075 u69 69),Z2335,Z3384⟩,⟨Z462,(R (R Z1338 u92 92) u122 122),(R Z2592 u122 122),Z3665⟩,⟨(R u94 Z697 94),(R u101 (R u65 Z1704 65) 101),Z2770,Z3885⟩,⟨Z891,(R u57 Z2074 57),(R u57 Z3124 57),Z3988⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4167,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),Z2373,Z3443⟩,⟨Z486,(R Z1470 u30 30),Z2630,Z3757⟩,⟨(R u71 Z749 71),(R Z1791 u43 43),(R u56 Z2815 56),Z3914⟩,⟨Z912,Z2144,(R (R Z3183 u30 30) u58 58),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4059,(R u65 Z33 65),(R u65 Z33 65)⟩,Z982,(R (R u107 Z2219 107) u123 123),Z3241⟩,⟨Z387,(R u56 Z1201 56),Z2488,Z3563⟩,⟨Z570,Z1556,(R u124 Z2682 124),Z3826⟩,⟨(R u1 Z817 1),(R u101 Z1896 101),(R u57 Z2925 57),Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R u37 Z2287 37),Z3325⟩,⟨Z444,(R u121 (R u91 Z1277 91) 121),(R Z2563 u58 58),Z3619⟩,⟨(R Z625 u5 5),(R (R Z1628 u30 30) u64 64),(R u56 Z2754 56),Z3868⟩,⟨Z869,(R u101 Z1939 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3970⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4129,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1098 u30 30),(R u48 Z2342 48),Z3390⟩,⟨Z472,(R (R u91 Z1388 91) u92 92),Z2611,Z3701⟩,⟨(R u7 Z716 7),(R u36 Z1726 36),Z2784,Z3897⟩,⟨Z897,(R u121 Z2100 121),(R u121 Z3138 121),Z3994⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1169 71),(R Z2379 u112 112),Z3452⟩,⟨Z492,(R u94 Z1531 94),(R Z2644 u123 123),Z3761⟩,⟨Z764,(R (R u36 Z1839 36) u40 40),Z2850,Z3922⟩,⟨Z921,Z2154,(R u94 Z3193 94),(R Z4019 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4025,(R u1 Z15 1),(R u1 Z15 1)⟩,Z947,(R Z2166 u122 122),(R Z3205 u122 122)⟩,⟨(R u71 Z332 71),Z1182,(R u107 Z2420 107),Z3491⟩,⟨(R u107 Z526 107),(R u94 Z1536 94),(R u36 Z2650 36),Z3776⟩,⟨Z772,(R u37 Z1873 37),(R (R u56 (R Z2880 u40 40) 56) u64 64),Z3935⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4066 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,(R u48 (R u36 Z2234 36) 48),(R Z3260 u123 123)⟩,⟨(R u1 Z405 1),Z1235,(R u121 Z2516 121),Z3570⟩,⟨Z579,Z1569,(R u37 Z2710 37),Z3831⟩,⟨(R u65 Z845 65),(R u37 Z1910 37),(R u121 Z2939 121),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1044 u5 5),(R u101 Z2316 101),Z3335⟩,⟨Z454,(R (R Z1310 u30 30) u58 58),Z2571,Z3653⟩,⟨Z656,(R u37 (R u1 Z1666 1) 37),Z2762,Z3877⟩,⟨Z878,(R u101 (R u71 Z1988 71) 101),(R u57 Z3106 57),Z3979⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4138,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1125,Z2348,Z3427⟩,⟨Z479,(R (R u91 Z1393 91) u123 123),Z2617,Z3713⟩,⟨(R u7 Z725 7),Z1756,Z2798,Z3902⟩,⟨Z904,Z2126,(R u121 Z3150 121),(R Z4002 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4033,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z961 91),(R u107 Z2197 107),Z3231⟩,⟨(R u7 Z339 7),(R u56 Z1191 56),(R u48 Z2442 48),Z3510⟩,⟨Z546,(R u94 Z1546 94),(R u36 Z2657 36),Z3783⟩,⟨(R u48 Z777 48),(R u37 Z1880 37),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3939⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4073 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1003,(R u124 (R u107 Z2252 107) 124),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨(R u65 Z424 65),(R u57 Z1253 57),(R u121 Z2529 121),Z3610⟩,⟨(R Z597 u92 92),(R u91 Z1597 91),(R u101 Z2729 101),Z3839⟩,⟨(R u65 Z853 65),(R u37 Z1914 37),(R u121 Z2943 121),Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4114,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1070 u69 69),(R u48 Z2330 48),Z3373⟩,⟨Z458,(R (R Z1314 u30 30) u58 58),(R Z2588 u122 122),Z3660⟩,⟨(R Z678 u30 30),(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),Z3881⟩,⟨Z882,(R (R (R Z2058 u100 100) u112 112) u120 120),(R u57 Z3116 57),(R Z3984 u96 96)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4157,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1139 7),Z2362,Z3436⟩,⟨Z483,Z1411,Z2623,Z3752⟩,⟨(R u71 Z745 71),(R Z1761 u100 100),(R u56 Z2808 56),Z3908⟩,⟨Z908,(R Z2141 u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,Z975,(R u107 Z2205 107),(R Z3235 u64 64)⟩,⟨(R u71 Z366 71),(R u56 Z1198 56),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3524⟩,⟨Z567,(R (R u94 Z1552 94) u96 96),(R u56 (R u36 Z2666 36) 56),Z3791⟩,⟨(R (R Z808 u96 96) u112 112),(R u101 Z1891 101),(R u57 Z2922 57),Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1020 u92 92),Z2276,Z3321⟩,⟨Z440,(R u121 Z1271 121),Z2551,Z3616⟩,⟨Z609,Z1612,(R u101 Z2742 101),Z3854⟩,⟨Z865,(R u101 Z1936 101),(R (R (R Z3024 u27 27) u43 43) u60 60),Z3966⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4122,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1076,Z2339,Z3385⟩,⟨Z467,(R u91 Z1378 91),(R Z2593 u122 122),Z3666⟩,⟨(R u7 Z707 7),Z1712,Z2771,Z3886⟩,⟨Z892,(R Z2086 u43 43),(R u121 Z3132 121),Z3989⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1163 71),Z2374,Z3445⟩,⟨Z487,(R Z1472 u30 30),Z2632,Z3758⟩,⟨(R u71 Z751 71),(R Z1814 u100 100),Z2817,Z3918⟩,⟨Z914,Z2148,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z991,(R (R u107 Z2220 107) u123 123),Z3246⟩,⟨(R u1 Z392 1),(R u56 Z1202 56),(R u57 Z2490 57),Z3564⟩,⟨Z571,Z1557,(R u124 Z2688 124),Z3827⟩,⟨(R u1 Z821 1),(R u101 Z1898 101),(R u57 Z2926 57),Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4091,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R u37 Z2291 37),Z3327⟩,⟨Z446,(R u121 Z1279 121),(R Z2565 u58 58),Z3620⟩,⟨Z631,(R (R Z1629 u30 30) u64 64),(R u56 Z2755 56),Z3873⟩,⟨Z873,Z1958,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3971⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4130,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1102 u30 30),(R u48 Z2343 48),Z3412⟩,⟨Z473,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2613,Z3707⟩,⟨(R u7 Z719 7),(R u36 Z1727 36),Z2786,Z3898⟩,⟨Z899,(R u121 (R u107 Z2102 107) 121),(R u121 Z3142 121),Z3997⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1171 71),Z2382,Z3454⟩,⟨Z493,(R u94 Z1532 94),(R Z2645 u123 123),Z3762⟩,⟨(R u48 Z765 48),(R (R u36 Z1840 36) u40 40),(R Z2855 u120 120),Z3927⟩,⟨Z924,Z2156,Z3198,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4028,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z948 91),(R Z2167 u122 122),Z3211⟩,⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1186 56),(R u107 Z2427 107),Z3500⟩,⟨(R u107 (R u91 Z529 91) 107),(R u94 Z1543 94),Z2651,Z3778⟩,⟨(R u48 Z774 48),(R u37 Z1874 37),(R (R u56 Z2881 56) u64 64),Z3936⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4068 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,Z996,(R u48 Z2236 48),(R Z3262 u123 123)⟩,⟨(R u65 Z415 65),(R u57 Z1242 57),(R u121 Z2519 121),Z3589⟩,⟨(R Z593 u92 92),(R Z1579 u27 27),(R u37 Z2716 37),Z3832⟩,⟨(R u65 Z847 65),(R u37 Z1911 37),(R u121 Z2940 121),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),(R u101 Z2317 101),Z3337⟩,⟨Z455,(R (R Z1311 u30 30) u58 58),Z2577,Z3654⟩,⟨Z665,(R u37 (R u1 Z1672 1) 37),(R u56 Z2764 56),Z3878⟩,⟨Z879,(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57),Z3980⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4139,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1132 7),Z2349,Z3430⟩,⟨Z480,Z1405,Z2618,Z3715⟩,⟨(R u71 Z736 71),Z1757,Z2799,Z3903⟩,⟨Z905,Z2135,Z3155,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4050 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,Z966,(R u107 Z2198 107),(R Z3232 u64 64)⟩,⟨(R u7 Z340 7),Z1193,(R u48 Z2448 48),Z3512⟩,⟨Z558,(R (R u94 Z1547 94) u96 96),(R u56 (R u36 Z2659 36) 56),Z3784⟩,⟨(R u48 Z778 48),(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57),Z3940⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4074 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1015,(R u107 Z2253 107),Z3317⟩,⟨(R u65 Z428 65),(R u121 (R u91 Z1265 91) 121),(R u121 Z2532 121),Z3613⟩,⟨(R Z598 u92 92),(R u91 Z1598 91),(R u101 Z2732 101),Z3841⟩,⟨(R u65 Z854 65),(R u37 Z1915 37),(R u121 Z2944 121),Z3962⟩⟩,⟨⟨⟨Z141,Z4115,Z141,Z141⟩,(R Z1072 u69 69),(R u48 Z2332 48),Z3375⟩,⟨Z459,(R u94 Z1320 94),(R Z2589 u122 122),Z3661⟩,⟨(R u94 Z688 94),(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3882⟩,⟨Z884,Z2064,(R u57 Z3117 57),Z3985⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4160,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1145 7),Z2365,Z3437⟩,⟨Z484,Z1447,Z2624,Z3754⟩,⟨(R u71 Z746 71),(R Z1762 u100 100),(R u56 Z2811 56),(R Z3909 u96 96)⟩,⟨Z909,(R Z2142 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,Z976,(R u107 Z2207 107),(R Z3236 u64 64)⟩,⟨(R u71 Z368 71),Z1199,(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3531⟩,⟨Z568,Z1553,(R u124 Z2675 124),Z3801⟩,⟨Z811,(R u101 Z1892 101),(R u57 Z2923 57),(R Z3945 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1021 u92 92),(R u37 Z2278 37),Z3322⟩,⟨Z441,(R u121 (R u91 Z1274 91) 121),Z2560,Z3617⟩,⟨Z615,Z1614,Z2748,Z3861⟩,⟨Z866,(R u101 Z1937 101),(R u124 Z3095 124),Z3967⟩⟩,⟨⟨⟨Z158,Z4123,Z158,Z158⟩,Z1088,(R u48 Z2340 48),Z3386⟩,⟨Z469,(R u91 Z1381 91),Z2594,Z3670⟩,⟨(R u7 Z710 7),(R u36 Z1723 36),Z2772,Z3895⟩,⟨Z894,(R u121 (R u107 Z2093 107) 121),(R u121 Z3136 121),Z3990⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1165 71),Z2375,Z3446⟩,⟨Z488,(R u94 Z1475 94),(R Z2641 u123 123),Z3759⟩,⟨Z758,(R u36 Z1820 36),Z2824,Z3920⟩,⟨Z916,Z2150,Z3186,Z4016⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,Z992,(R (R u107 Z2221 107) u123 123),Z3247⟩,⟨(R u1 Z395 1),Z1209,(R u57 Z2493 57),Z3566⟩,⟨Z572,Z1562,(R (R Z2696 u100 100) u120 120),Z3828⟩,⟨(R u1 Z825 1),(R u101 Z1899 101),(R u57 Z2927 57),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1028,Z2299,Z3328⟩,⟨Z450,(R u121 Z1280 121),(R Z2567 u58 58),Z3645⟩,⟨Z635,(R (R Z1630 u30 30) u64 64),(R u56 Z2757 56),Z3874⟩,⟨Z875,(R u37 (R u7 Z1971 7) 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3974⟩⟩,⟨⟨⟨Z179,Z4131,Z179,Z179⟩,(R u94 Z1104 94),(R u48 Z2344 48),Z3415⟩,⟨Z476,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2614,Z3708⟩,⟨(R u7 Z720 7),Z1729,Z2788,Z3899⟩,⟨Z901,(R u121 (R u107 Z2106 107) 121),(R u121 Z3143 121),Z3998⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1172 71),(R u48 Z2385 48),Z3456⟩,⟨(R (R Z519 u27 27) u43 43),(R u94 Z1533 94),(R Z2646 u123 123),Z3763⟩,⟨(R u48 Z768 48),(R u36 Z1842 36),(R Z2856 u120 120),Z3928⟩,⟨(R Z938 u27 27),Z2158,(R u94 Z3199 94),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
