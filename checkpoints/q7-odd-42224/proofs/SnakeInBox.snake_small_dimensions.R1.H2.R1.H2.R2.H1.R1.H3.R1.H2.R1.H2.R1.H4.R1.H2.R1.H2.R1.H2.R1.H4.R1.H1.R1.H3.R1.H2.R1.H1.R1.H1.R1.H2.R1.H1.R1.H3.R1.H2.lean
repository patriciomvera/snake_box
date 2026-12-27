import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116560447045686) (lf 155653) (lf 155653)) (lf 10994736881380318601250) (lf 120960574849172) (lf 3162383)) (node (node (lf 2214731785) (lf 139652204838996) (lf 2214731785) (lf 2214731785)) (lf 1482805) (lf 69825364451415) (lf 3522881)) (node (lf 10404369013426501148690) (lf 139101174472885) (lf 136904835899593) (lf 3408255)) (node (lf 8265006124671624741008) (lf 128106595131529) (lf 17181909176) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 130303739125925) (lf 6510157849) (lf 3195163)) (node (node (lf 46731190542357) (lf 16644882534) (lf 46731190542357) (lf 46731190542357)) (lf 11437512780695877238806) (lf 6510321697) (lf 3342673)) (node (lf 121508719730843) (lf 8523358263) (lf 1925291) (lf 12482723847)) (node (lf 29140078370853) (lf 6241787981) (lf 208915598770268) (lf 11274838056))) (node (node (node (lf 79791760605864921497911300) (lf 1867843) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 51133398294557) (lf 3457321)) (node (lf 17044108140563) (lf 106115288703129) (lf 1892515) (lf 3359079)) (node (lf 14966579355) (lf 141300197728417) (lf 1135037413930598604) (lf 15435874311)) (node (lf 30239321546787) (lf 647239) (lf 17114710238) (lf 11543273516))) (node (node (node (lf 112710479126669) (lf 14362001487) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783085) (lf 139103053766813) (lf 3359031)) (node (lf 1677910037) (lf 12617998490) (lf 13208400238713586106406) (lf 3359091)) (node (lf 106113677910173) (lf 125358017413317) (lf 1007735) (lf 109961363914776)) (node (lf 10920940892388331929636) (lf 123709085524113) (lf 3252619) (lf 109963242962996)))) (node (node (node (node (lf 548899) (lf 126456051843126) (lf 548899) (lf 548899)) (lf 102815948431523) (lf 14899929238) (lf 3326223)) (node (node (lf 82209907429036952849055752) (lf 16644751446) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387137825643986964) (lf 123710025195735) (lf 3227975)) (node (lf 119859250970779) (lf 103915996946589) (lf 1117020816129425608) (lf 10200743943)) (node (lf 2886000675) (lf 1044949476249747592) (lf 8523849851) (lf 117658213859356))) (node (node (node (lf 581639) (lf 116561118134336) (lf 581639) (lf 581639)) (lf 8707709974640019669132) (lf 6241869851) (lf 3490077)) (node (node (lf 29139004465157) (lf 17047683198) (lf 29139004465157) (lf 29139004465157)) (lf 101167352037526) (lf 141302345490653) (lf 3539285)) (node (lf 121506840682637) (lf 3959873567) (lf 68726792478765) (lf 13422362631)) (node (lf 10773096719422698307588) (lf 7315628109) (lf 140754468831452) (lf 116559507521576))) (node (node (node (lf 756688309946753158) (lf 17046683715) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288719401) (lf 53332555767837) (lf 3309867)) (node (lf 47832446984211) (lf 136901614280857) (lf 15638241477) (lf 3539303)) (node (lf 35736342749209) (lf 1153027620096901280) (lf 8523735143) (lf 16912449543)) (node (lf 88859811120685952352403462) (lf 1695943) (lf 141304358969569) (lf 116559775957036))) (node (node (node (lf 385041) (lf 15435874383) (lf 385041) (lf 385041)) (lf 106114751766673) (lf 139103322218701) (lf 3359035)) (node (lf 88520954929301) (lf 106115557187765) (lf 131407277777095) (lf 3449251)) (node (lf 123708011454623) (lf 98530627489893313900199942) (lf 1007667) (lf 123155503644696)) (node (lf 128104447402149) (lf 5704933395) (lf 3350935) (lf 123157382692916)))) (node (node (node (node (lf 872488965) (lf 105565599039546) (lf 872488965) (lf 872488965)) (lf 129205167022243) (lf 5839167561) (lf 3424531)) (node (node (lf 3422724115) (lf 126458870415456) (lf 3422724115) (lf 3422724115)) (lf 103915996881045) (lf 140202833862815) (lf 3195211)) (node (lf 10478164982626875818004) (lf 7084401006900703232156) (lf 8255299691) (lf 11274616839)) (node (lf 1351843) (lf 876621) (lf 8523833451) (lf 16644276252))) (node (node (node (lf 1630343) (lf 126456722931776) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 14967087323) (lf 3277089)) (node (lf 99516339658901) (lf 101717107974297) (lf 1013431976714698912) (lf 3277149)) (node (lf 8117414157133615890572) (lf 8523276335) (lf 68726792233005) (lf 14227767303)) (node (lf 99517413499043) (lf 15906513101) (lf 139104060407996) (lf 126455112319016))) (node (node (node (lf 42334217707533) (lf 123158724870216) (lf 42334217707533) (lf 42334217707533)) (lf 3288703017) (lf 68725718556701) (lf 3457325)) (node (lf 84023517546408279781031942) (lf 136901614182553) (lf 130307766132901) (lf 3285391)) (node (lf 35736342732817) (lf 581699) (lf 140203773485231) (lf 85772107743256)) (node (lf 100617059360931) (lf 5436448841) (lf 141304224751809) (lf 126455380754476))) (node (node (node (lf 1433745) (lf 16913129596) (lf 1433745) (lf 1433745)) (lf 864788446778294416) (lf 121510330736797) (lf 3309887)) (node (lf 828746454143238280) (lf 103916399665325) (lf 1908841) (lf 3391869)) (node (lf 106113677893777) (lf 1646665) (lf 8523800663) (lf 138548666662936)) (node (lf 8560118005452542083208) (lf 51132995624981) (lf 3514795) (lf 138550545711156)))) (node (node (node (node (lf 2483134469) (lf 117660227125306) (lf 2483134469) (lf 2483134469)) (lf 11068262641749675245580) (lf 5839069209) (lf 3277079)) (node (node (lf 46730922074131) (lf 15436906598) (lf 46730922074131) (lf 46730922074131)) (lf 103366241058964) (lf 8265145767599913156766) (lf 3342667)) (node (lf 103914654638235) (lf 4362559519) (lf 1941739) (lf 12080021511)) (node (lf 1351717) (lf 1925325) (lf 1711436586065690716) (lf 98967321215016))) (node (node (node (lf 40133852274697) (lf 13422362691) (lf 40133852274697) (lf 40133852274697)) (lf 909359) (lf 1810525) (lf 3227943)) (node (lf 98966516727957) (lf 136902151184567) (lf 1892581) (lf 3318163)) (node (lf 253975) (lf 1581121) (lf 139104127590605) (lf 15033171975)) (node (lf 125906229469349) (lf 15906611405) (lf 140754603065566) (lf 98967589650476))) (node (node (node (lf 9887797112474236461060) (lf 138551887888456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4362477609) (lf 139103322218715) (lf 3424565)) (node (lf 118209782210711) (lf 1531963) (lf 65428391780391) (lf 3441009)) (node (lf 53330676293657) (lf 117111747322053) (lf 1657385143260479536) (lf 100065759117336)) (node (lf 8486322024707295297670) (lf 5436416017) (lf 3162371) (lf 100067638165556))) (node (node (node (lf 1140957193) (lf 15302557780) (lf 1140957193) (lf 1140957193)) (lf 3557187603) (lf 1826911) (lf 3408193)) (node (lf 32437539397651) (lf 139100906021037) (lf 7047028777) (lf 3506557)) (node (lf 123705863905425) (lf 128106595147973) (lf 7986667575) (lf 98966515908636)) (node (lf 32438747504683) (lf 120960574849172) (lf 3178765) (lf 12214362166))))) (node (node (node (node (node (lf 286725) (lf 117659958689846) (lf 286725) (lf 286725)) (lf 96218878664867) (lf 1761367) (lf 3211535)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 1387137825643986964) (lf 69825364418591) (lf 3547567)) (node (lf 102815008792731) (lf 106115557073053) (lf 136904835899561) (lf 3441023)) (node (lf 1335331) (lf 1044949476249747652) (lf 16712007864) (lf 10469629980))) (node (node (node (lf 73735) (lf 139650460008506) (lf 73735) (lf 73735)) (lf 6936768500368374268044) (lf 1549291054145536024) (lf 3244315)) (node (node (lf 29138736029701) (lf 138553901154406) (lf 29138736029701) (lf 29138736029701)) (lf 101167352037526) (lf 53332555735073) (lf 3391829)) (node (lf 88521223348365) (lf 8523358255) (lf 1941613) (lf 12483354682)) (node (lf 24741763391493) (lf 7315529805) (lf 141304224653533) (lf 109962437656616))) (node (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 1071953480082866342) (lf 68725718605853) (lf 3522857)) (node (lf 30238247673875) (lf 136902151184565) (lf 1925283) (lf 3408231)) (node (lf 14966579351) (lf 141300197630113) (lf 1067481769849749676) (lf 15436144742)) (node (lf 56628003282983) (lf 778319) (lf 141304359002361) (lf 109962706092076))) (node (node (node (lf 112711552966797) (lf 15033172047) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783081) (lf 123709890928845) (lf 3408183)) (node (lf 1677893641) (lf 103366643761306) (lf 108203214782563847118569510) (lf 3539315)) (node (lf 123705863954589) (lf 125358554316997) (lf 974931) (lf 10201194520)) (node (lf 10920940892388331929608) (lf 1008921229322190992) (lf 3285391) (lf 13893009460)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644489270) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 14430027926) (lf 3457297)) (node (node (lf 14026940553) (lf 138552827412566) (lf 14026940553) (lf 14026940553)) (lf 1387137825643986964) (lf 140202833862875) (lf 3342663)) (node (lf 1286173) (lf 139100905971885) (lf 1049465172316979368) (lf 10201653272)) (node (lf 10699336765825203077155) (lf 1044949476249731208) (lf 8389615723) (lf 123155772080156))) (node (node (node (lf 1122439) (lf 117660629778496) (lf 1122439) (lf 1122439)) (lf 8707709976289488437388) (lf 6376087579) (lf 3522845)) (node (node (lf 46732801187861) (lf 139654889193596) (lf 46732801187861) (lf 46732801187861)) (lf 101167352037526) (lf 141302345490593) (lf 3227993)) (node (lf 8117288054694580748428) (lf 8523309111) (lf 8389501005) (lf 13422878792)) (node (lf 95119098552483) (lf 6241755149) (lf 140754468831420) (lf 117659019165736))) (node (node (node (lf 900812294115631238) (lf 13422420040) (lf 900812294115631238) (lf 900812294115631238)) (lf 4362477615) (lf 68725987057741) (lf 3375405)) (node (lf 47832447049751) (lf 106115288604825) (lf 15906676933) (lf 3359083)) (node (lf 53330676293663) (lf 1153027620096835744) (lf 7449927727) (lf 16912539772)) (node (lf 96218610196643) (lf 1827023) (lf 141304358969537) (lf 117659287601196))) (node (node (node (lf 9961593105864873607174) (lf 2031695) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751733905) (lf 123709890863261) (lf 3211583)) (node (lf 84122774184073) (lf 106115557187757) (lf 131407277777063) (lf 3187075)) (node (lf 88521223381137) (lf 127008023060679) (lf 679987) (lf 15302066200)) (node (lf 6789194545579406164104) (lf 6107619411) (lf 3416479) (lf 15302295604)))) (node (node (node (node (lf 1409359877) (lf 109963645616186) (lf 1409359877) (lf 1409359877)) (lf 1053937981860438178) (lf 5839167513) (lf 3490067)) (node (node (lf 82814444134824463330082835) (lf 16644833376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103366442524836) (lf 140202699612375) (lf 3244363)) (node (lf 10478164980977407000588) (lf 9298023808193998979228) (lf 7449960491) (lf 11275395112)) (node (lf 11476983971) (lf 876611) (lf 8523833435) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 16644571200) (lf 1122313) (lf 1122313)) (lf 385067) (lf 14832853147) (lf 3359011)) (node (lf 117108525703317) (lf 136901614297269) (lf 1153045214564941984) (lf 3162463)) (node (lf 1302559) (lf 8523276319) (lf 139104127639781) (lf 14228185172)) (node (lf 125906229436579) (lf 14832738501) (lf 2089087) (lf 16644374568))) (node (node (node (lf 24740957888517) (lf 15302459464) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605713) (lf 68725718491165) (lf 3522861)) (node (lf 100615985504407) (lf 7084382990303170461848) (lf 128108474179749) (lf 3309935)) (node (lf 53330676293661) (lf 680003) (lf 140203773452463) (lf 92369177608216)) (node (lf 127005875298467) (lf 6510223437) (lf 141304224555201) (lf 16644407340))) (node (node (node (lf 1433759) (lf 17046683727) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 139103053717661) (lf 3326271)) (node (lf 828750302635278472) (lf 103916399665309) (lf 7047274569) (lf 3416479)) (node (lf 123705863938193) (lf 57729796874309) (lf 8523800631) (lf 139648178307096)) (node (lf 8560118009301034123400) (lf 6241820693) (lf 3547567) (lf 139650057355316)))) (node (node (node (node (lf 4630618117) (lf 123157785346106) (lf 4630618117) (lf 4630618117)) (lf 11068532859376786292772) (lf 6510256201) (lf 3408153)) (node (node (lf 29139004465171) (lf 2031844) (lf 29139004465171) (lf 29139004465171)) (lf 1499191) (lf 9371954918371161129118) (lf 3178833)) (node (lf 121506840682651) (lf 8523358267) (lf 15906726059) (lf 12080701492)) (node (lf 24741763391523) (lf 1925339) (lf 208915598884972) (lf 100066832859176))) (node (node (node (lf 40134926016521) (lf 14227767363) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 53332555817045) (lf 3375401)) (node (lf 116558702772373) (lf 101717107875993) (lf 1925349) (lf 3342687)) (node (lf 10805829783) (lf 4362477601) (lf 139104127590573) (lf 15033491552)) (node (lf 125906229502117) (lf 14832738445) (lf 17181958382) (lf 100067101294636))) (node (node (node (lf 9887797121270329483268) (lf 139651399532616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288670225) (lf 123709890977949) (lf 3473717)) (node (lf 819742003801809030) (lf 3959775259) (lf 13208400242012188368966) (lf 3457393)) (node (lf 53330676293649) (lf 125907840344261) (lf 1657385143260282928) (lf 102264782405656)) (node (lf 1384489) (lf 6510223377) (lf 3187075) (lf 102266661453876))) (node (node (node (lf 2214731789) (lf 126458065109076) (lf 2214731789) (lf 2214731789)) (lf 3959873587) (lf 69825498701915) (lf 3440961)) (node (lf 50031738724379) (lf 139100906021021) (lf 136904835916005) (lf 3539325)) (node (lf 123708011454617) (lf 110514274869385) (lf 13798732086115580952630) (lf 100066027552796)) (node (lf 32438613270563) (lf 14765695124) (lf 3195149) (lf 109963377180726))))) (node (node (node (node (node (lf 548869) (lf 123157516910646) (lf 548869) (lf 548869)) (lf 102816082665643) (lf 14899929286) (lf 3244303)) (node (node (lf 3288604689) (lf 15302574166) (lf 3288604689) (lf 3288604689)) (lf 169328347856932) (lf 105784551419033653416149022) (lf 3342661)) (node (lf 120409073885339) (lf 139101174472877) (lf 128108474212521) (lf 3473791)) (node (lf 2617548835) (lf 936859236700815496) (lf 140754200363192) (lf 13892812828))) (node (node (node (lf 188423) (lf 109964048269376) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 1794139) (lf 3391773)) (node (node (lf 46730922074117) (lf 139653412798566) (lf 46730922074117) (lf 46730922074117)) (lf 12349530278) (lf 6510223393) (lf 3424597)) (node (lf 103914654638229) (lf 8523358239) (lf 8389501035) (lf 12886007872)) (node (lf 29139809902597) (lf 5436448781) (lf 141304224522429) (lf 11274936360))) (node (node (node (lf 110512261177481) (lf 2031683) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 53332555767885) (lf 3195179)) (node (lf 30238650343447) (lf 101716973658265) (lf 128658297356450) (lf 3424615)) (node (lf 1318945) (lf 869298094524989600) (lf 1135037413930401964) (lf 2031623)) (node (lf 56628540153895) (lf 909391) (lf 141304359002337) (lf 11543371820))) (node (node (node (lf 139271) (lf 1867855) (lf 139271) (lf 139271)) (lf 106114751766697) (lf 139103322218709) (lf 3473719)) (node (lf 2214797321) (lf 103366643761306) (lf 13208400242012120989734) (lf 3228023)) (node (lf 106113677910169) (lf 1630279) (lf 974899) (lf 116558433779736)) (node (lf 10920940892388331913224) (lf 5839167571) (lf 3293443) (lf 116560312827956)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 122060220711062) (lf 3490065)) (node (node (lf 11879587985) (lf 139652339056726) (lf 11879587985) (lf 11879587985)) (lf 169328347742228) (lf 140202833862871) (lf 3408201)) (node (lf 51129505521691) (lf 139100905971869) (lf 1925227) (lf 10469212167)) (node (lf 11208532131) (lf 630851) (lf 8389615707) (lf 15302098972))) (node (node (node (lf 1237127) (lf 123158187999296) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 6107586587) (lf 3178785)) (node (lf 46732801122309) (lf 12282282134) (lf 141302345474257) (lf 3359067)) (node (lf 8117414157133615939732) (lf 8523309103) (lf 8389500973) (lf 1105999)) (node (lf 99517145063587) (lf 7315496973) (lf 140754468700348) (lf 123156577386536))) (node (node (node (lf 1155085) (lf 116561655005256) (lf 1155085) (lf 1155085)) (lf 35737416605737) (lf 68725987057693) (lf 3391789)) (node (lf 84023517438318590189256710) (lf 136902151184553) (lf 15369543845) (lf 3211631)) (node (lf 35736342732825) (lf 1153027619828400288) (lf 110621361574202983892762670) (lf 17046683655)) (node (lf 100616656707747) (lf 1958095) (lf 141304358772929) (lf 123156845821996))) (node (node (node (lf 1187975) (lf 2031823) (lf 1187975) (lf 1187975)) (lf 864788446912544936) (lf 139103322218653) (lf 3244351)) (node (lf 720660063086346376) (lf 106115557187741) (lf 128108608413863) (lf 3219847)) (node (lf 106113677893785) (lf 1035941177416278150) (lf 1666398940255895602) (lf 126454038577176)) (node (lf 8560118009301034123428) (lf 6107586579) (lf 3449251) (lf 126455917625396)))) (node (node (node (node (lf 2483101701) (lf 12482895930) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 6510272585) (lf 3227925)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (lf 103366442524820) (lf 140202699612319) (lf 3260747)) (node (lf 10478164982626875768844) (lf 4362559543) (lf 13355992209000642732074) (lf 11543085063)) (node (lf 1368227) (lf 12175328519692063703106) (lf 8255135803) (lf 139648446742556))) (node (node (node (lf 22541666164741) (lf 138551351017536) (lf 22541666164741) (lf 22541666164741)) (lf 385063) (lf 14967070875) (lf 3178789)) (node (lf 117110136316053) (lf 106115288719529) (lf 1153045214564843680) (lf 3277151)) (node (lf 270367) (lf 11732696719620588290078) (lf 130307900350637) (lf 14362001415)) (node (lf 99517413531813) (lf 15906480325) (lf 8523800671) (lf 138549740404776))) (node (node (node (lf 42334217674757) (lf 126457259802696) (lf 42334217674757) (lf 42334217674757)) (lf 4362477613) (lf 105180088500219139439820828) (lf 3375413)) (node (lf 118208171548823) (lf 9150449853405433495704) (lf 1062977070777794724) (lf 3375473)) (node (lf 35736342700049) (lf 1613893) (lf 1076488969238724782) (lf 94568200896536)) (node (lf 127005875364007) (lf 5436448785) (lf 141303956119745) (lf 138550008840236))) (node (node (node (lf 927837191354318982) (lf 117661971955796) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959857203) (lf 139103053652125) (lf 3350935)) (node (lf 828750302635262088) (lf 139100906021045) (lf 7047274537) (lf 3441021)) (node (lf 123708011454621) (lf 4899512329) (lf 7986798679) (lf 92369446043676)) (node (lf 8560118009301034107016) (lf 12544200348022960848916) (lf 3211529) (lf 102266795671606)))) (node (node (node (node (lf 2483200005) (lf 15302344762) (lf 2483200005) (lf 2483200005)) (lf 11068532859376786292748) (lf 6510256153) (lf 3424537)) (node (node (lf 46732801122323) (lf 16913301628) (lf 46732801122323) (lf 46732801122323)) (lf 3691307031) (lf 1843297) (lf 3211601)) (node (lf 86322065875085) (lf 4362526767) (lf 1958123) (lf 12214255623)) (node (lf 29139809902627) (lf 128657491869900) (lf 208915598884956) (lf 102265856147496))) (node (node (node (lf 40134926082057) (lf 14362001475) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 68725987057755) (lf 3408169)) (node (lf 116560313385109) (lf 136901614297257) (lf 1876131) (lf 3490145)) (node (lf 14966595743) (lf 175926222913568) (lf 130307497500845) (lf 1867783)) (node (lf 1026915284316102818) (lf 15906480269) (lf 17181958366) (lf 102266124582956))) (node (node (node (lf 9887797121271134789636) (lf 14227767375) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4362477585) (lf 139103053766869) (lf 3506485)) (node (lf 963857191877664902) (lf 11585104749883086422042) (lf 13208400242012188368934) (lf 3482023)) (node (lf 87046200935750735069642768) (lf 125908377215173) (lf 1657385142991847472) (lf 105563317338136)) (node (lf 26940786647049) (lf 101553310987325458780586000) (lf 3195139) (lf 105565196386356))) (node (node (node (lf 3288473613) (lf 16644735060) (lf 3288473613) (lf 3288473613)) (lf 3691405347) (lf 69825498701911) (lf 3473729)) (node (lf 50031738707987) (lf 106115557138605) (lf 136904835915977) (lf 3359103)) (node (lf 123708011454609) (lf 128107132035271) (lf 17181909224) (lf 102265050841116)) (node (lf 58827831877675) (lf 14295793812) (lf 3244301) (lf 12214460470))))) (node (node (node (node (node (lf 286739) (lf 15302311990) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 122060220711062) (lf 3260687)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 169328347856916) (lf 105785658228184424395685918) (lf 3211591)) (node (lf 119857371906203) (lf 139101174472861) (lf 136904835670185) (lf 3539327)) (node (lf 2885984291) (lf 1044945627757707400) (lf 140754200363192) (lf 116558702215196))) (node (node (node (lf 319495) (lf 13893107776) (lf 319495) (lf 319495)) (lf 8707709976289488486540) (lf 6376104027) (lf 3440925)) (node (node (lf 46732801155093) (lf 16913465468) (lf 46732801155093) (lf 46732801155093)) (lf 12349530262) (lf 12986944728738600452128) (lf 3490133)) (node (lf 121506840682645) (lf 3959873583) (lf 7315742765) (lf 1105987)) (node (lf 29140078338053) (lf 5167947789) (lf 139104127525053) (lf 13892911144))) (node (node (node (lf 110512261243017) (lf 16912449603) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622125) (lf 68725987057749) (lf 3244331)) (node (lf 47832447000599) (lf 136901614280873) (lf 15906709733) (lf 3457383)) (node (lf 35736342749213) (lf 1153027620096901296) (lf 1957999) (lf 2031751)) (node (lf 88858040197222780681601030) (lf 1712335) (lf 141304359002305) (lf 13892943916))) (node (node (node (lf 253969) (lf 1867983) (lf 253969) (lf 253969)) (lf 97318390276241) (lf 123709890928797) (lf 3522871)) (node (lf 10330320810210796666888) (lf 12550750362) (lf 16040927463) (lf 3252619)) (node (lf 123705863954585) (lf 56630687899719) (lf 1007699) (lf 117657945423896)) (node (lf 92919941079177) (lf 6107603027) (lf 3326211) (lf 117659824472116)))) (node (node (node (node (lf 1327238) (lf 139650191573046) (lf 1327238) (lf 1327238)) (lf 129205167055019) (lf 6510272597) (lf 3358995)) (node (node (lf 1812111379) (lf 15302656096) (lf 1812111379) (lf 1812111379)) (lf 103916265447573) (lf 123710025162911) (lf 3162443)) (node (lf 10477894764999764770828) (lf 139100905906333) (lf 7315742763) (lf 10470088732)) (node (lf 11476967587) (lf 745549) (lf 8389615675) (lf 126454307012636))) (node (node (node (lf 1368199) (lf 15302393920) (lf 1368199) (lf 1368199)) (lf 401455) (lf 104576584825608357357961242) (lf 3244321)) (node (lf 83418980732527781374738436) (lf 101717107974313) (lf 1153045214564942032) (lf 3490139)) (node (lf 8117414157133615939724) (lf 8523309087) (lf 7315497005) (lf 1695879)) (node (lf 125905424130211) (lf 14027432133) (lf 1153060608667254972) (lf 15302197288))) (node (node (node (lf 24740957921293) (lf 117661166649416) (lf 24740957921293) (lf 24740957921293)) (lf 26941055115281) (lf 68725718556749) (lf 3440941)) (node (lf 84023517546408279848181766) (lf 136902151184537) (lf 130307766132933) (lf 3244399)) (node (lf 53328528777241) (lf 565315) (lf 140203773485287) (lf 17046757502)) (node (lf 100617059377319) (lf 1712209) (lf 141304224751841) (lf 15302230060))) (node (node (node (lf 1302673) (lf 16912449615) (lf 1302673) (lf 1302673)) (lf 864788446912512144) (lf 139103053717709) (lf 3277119)) (node (lf 828750302635278484) (lf 139101174472891) (lf 16040911047) (lf 3375485)) (node (lf 123705863938201) (lf 1035945575865442438) (lf 8523800679) (lf 16644243480)) (node (lf 8560081976655523119240) (lf 1744981) (lf 3482023) (lf 16644472884)))) (node (node (node (node (lf 4630585349) (lf 116560715481146) (lf 4630585349) (lf 4630585349)) (lf 59926403915789) (lf 6510272537) (lf 3227927)) (node (node (lf 29138736029715) (lf 139653010145376) (lf 29138736029715) (lf 29138736029715)) (lf 101167217803412) (lf 140202699579551) (lf 3293515)) (node (lf 88521223397525) (lf 4362559535) (lf 16040960235) (lf 11543830572)) (node (lf 1400995) (lf 1794253) (lf 2072701) (lf 94569274638376))) (node (node (node (lf 22541666230281) (lf 139650862661696) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 122060556427418) (lf 3227941)) (node (lf 117110136348821) (lf 106115288719513) (lf 1153045214430625952) (lf 3293535)) (node (lf 253979) (lf 11732696716321784971294) (lf 139104127639725) (lf 14362402902)) (node (lf 125905692598437) (lf 13758931085) (lf 14093884496544902529118) (lf 139649252048936))) (node (node (node (lf 42334217805837) (lf 16644636744) (lf 42334217805837) (lf 42334217805837)) (lf 35737416572945) (lf 123709890978005) (lf 3391797)) (node (lf 118209782161559) (lf 9150449853405299277976) (lf 1892455) (lf 3408241)) (node (lf 53328528744465) (lf 11953832472922519257092) (lf 1657385143260479568) (lf 98966247473176)) (node (lf 8486285992611741450374) (lf 6510223433) (lf 1157564759124213952) (lf 139649520484396))) (node (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (lf 3557187619) (lf 9298167940976811278492) (lf 3375425)) (node (lf 1269787) (lf 103916399599773) (lf 57731273269289) (lf 3473789)) (node (lf 106113677861009) (lf 99135754491495030974873608) (lf 7986798647) (lf 94568469331996)) (node (lf 1400875) (lf 14765695172) (lf 3227913) (lf 105565330604086)))) (node (node (node (node (lf 4630814725) (lf 16644522042) (lf 4630814725) (lf 4630814725)) (lf 11068532859376786243596) (lf 5704851481) (lf 3490073)) (node (node (lf 29139004497941) (lf 17047519358) (lf 29139004497941) (lf 29139004497941)) (lf 7986405415) (lf 6510338141) (lf 3244369)) (node (lf 121506572230805) (lf 4362526751) (lf 16040943787) (lf 12214919222)) (node (lf 29140078338083) (lf 1679437) (lf 1711436586065690716) (lf 105564391079976))) (node (node (node (lf 79791760533807327459983364) (lf 15033172035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452267) (lf 68725718605909) (lf 3424553)) (node (lf 1237015) (lf 136901614297241) (lf 1925351) (lf 3514795)) (node (lf 10671579287) (lf 141300197728433) (lf 139104127393965) (lf 1867911)) (node (lf 1368103) (lf 663631) (lf 140754603065566) (lf 105564659515436))) (node (node (node (lf 95118293082253) (lf 14228774996) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526761) (lf 121510733455517) (lf 3522869)) (node (lf 1253401) (lf 12617998506) (lf 13208364209916567142438) (lf 3539313)) (node (lf 88521357631641) (lf 125908377247941) (lf 1657384043480219696) (lf 10201096216)) (node (lf 10920688686960707141640) (lf 123709085556937) (lf 3227907) (lf 12080144436))) (node (node (node (lf 5435957261) (lf 138552693194836) (lf 5435957261) (lf 5435957261)) (lf 3691405331) (lf 69825498701855) (lf 3506497)) (node (lf 10404368998033204142098) (lf 106115557138589) (lf 136904835915945) (lf 3383707)) (node (lf 7084274890716363292816) (lf 114912455614601) (lf 140754200363192) (lf 10469531676)) (node (lf 10994736874783114616866) (lf 120960574849172) (lf 3326221) (lf 13893025846))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x120c240892094c30d942054a5f8a8e155a316c06b0c021bac3164a5d836e135252dc0ab145527560e2854909c51b462c4859c866b092412d833513aa01aa303c6d10c0d27164e2836294b310cc17049038dfe240a52bc2f70417082c16f4a55851219040f04a5386aa02541fa4a5189721eba527c4b9101129363a1800e9497035c0774a498972227a523c4310809291625c876a948706843d74a4184e623ba4b5c48d080909ae135896a947f25dc1524a3d81ae03ca51dc02d001d28e625c8806946f0f5c2af4a3589722242519c2a5039e01d406982a694632244517c4b9111d28ae5158286945b12e44184a2b8cb227142ce4a298a3e084a02fc05f02d604c22fbc6e70bed25d615a8974944f22942bb880e944b22342bc880e8c77235c31d4a23889a167234cc699072928861788298943f175c2c04a1d837e0ab250dc2b3054d286613982a0942f235444f4a1588ce0fe24b8c2730509031606280c3119519064b88640942717542c04a118a06227a507c59b141b243c2af426984d2098403a461d8dd21872301c60300d5282e1b384da94130b442c04a07816a0a52502c0b70529280e0ac8896821305040844a0189fa15f24ffc063045117be2f7864093fb01ac34d86eb0c0127ee46781e48c7f1ba431f49f983760a624fbc5cf112d233e467863e8d271a4c1ca49f581ae102a4f9c1bf03c1043608683f493e3096419e49ef84aa0cf24f6c0d7054d27ae167858093d314042be49e781ae0aec15346b1839a0a9234ac6b10bc70e542f186948457018c11549e5827e042230fc6bf0c3d278e467861c93c309d447749df81ae0aa24eec025004e0a824edc159122e166a200c46508012766053828c93af01ac19b89d58c0e1b4433749d3891210124e8c78d0e1e23524e7c6610ddd2736260800e8d1f12e43c7423b811a08ec03a45db8bb61a3c1ca49cb85c210d42e049c98b12166a4e3c8e90b35271637486f4916715cc2a484f51165270e0a0843509351a9637486a49383082416f49bf8ad216724dec9b900ea26ee08182e09373081416f435b859e25e212fc35b04bd26de1f3843f07e926d62a485568d231a441ca49b385e20b82314c5230b5117c62f886289363170c2d649af83720a5a4d6c5c5135712342de49a984120b924d3c0b31325269623989a385f616b24bdc97b1301143e10c821f0a1e08024d0c46d0b59267e1ae8400933b0c342d6499b8a0e22da491c3070b5910ae2158429094d07ce0f9818d03e91b0649186c093331dcc4cbc5c30af9265617d82e0932711cc1fd499189860e720f8c1af03e1263e28087ae931b0c142d6498b86161bce0d882988c4b1bcc312498992c21daa4c3c195001d230e2d484bb118526161da83b30b51260e2e7857c93030b442c146578a7616a22f5c28d071317ac32b435b8c560e1c1c4835b07c525fe1b5840a835706ac00745eb8bd624424bec45106c7163c2ce425f92fa0d8a0f7c52d0397087c4b7859a835706ac12f81cb03dd25f61c4838706b20f8a4bdc50310a525e62e8858092ef07340074975839e0a8a392c72511a925ce0e682a892e317bc32d462b878e0f241c445f38be618aa4b7c6f70ca31b74328496d843e193436b496b84c601d24b4c7eb12cf1c6c46a4965835a0a4a4b1c2c5075f141c2c1436387120e1c1d7836292c312e43b6495f891a10224aec4b90fd9256e0db81ee8c431bb4310464d8de619324abc9570cb125663a3800e92af1ba4327495588720fea4a9c1b5052d254638d800e929b25343d7494f88720fda4a6c71311a9252e29d85aa929314042c14947917619e238bc717001d19163768644928b1dac4a1c70b11a9250617e829291c7238c312493f8a7616c22c3c5cf0b0d24f6167893b8ba2161a49cc73310be01d249bc725001d24d61ae8505070d1c8e391800e9267174c18085ac82f705ec079493190ee22042e4887c925f223c44f8885125b12342dc48f78a6623da495c4fb0af924a62818586924f0ecc1b04925801e064414949238dfe1b52490c06b072a180c3768690923f0e6c23b491d8d020cf248dc46707f5246623985ac922f237c19e49158cfe1af635f86bc89a7134c1fe49138592160a488c6790679243e37886d6921b15642db890b8dfa1b52484c1bb05251b1637486c4920f11941fd46678be6199a469c8d3052d1bf637f86fc920b065c00749038d821372480c13f01b523fe082843691fb053419e48fb88f216da47cc4730b6123de29c839c8cbf17cc32f48f588a21672370c6e10ad923ce05b829891e30bcc14c468b80be08aa304c68b0bd301ac2f4860891df068414241d983260762476c6650bde1b1c26e48eb85921602474c5ed0de91a9e2f886a691cf09d414348e588ae118c1ce48e38de619e2470c59d11bf19e4378c6f30de1237615f858091b706c400748d9856615fa46bc6ff0d81198637f866091ab12f400748d38366003a468c1910989233e374867a919b0acc2c048cb801601ac2ee86ed0c05178600585df8bc2177a464c2750509231e278857c918b09cc14346818be61a02351c6f30d45230e22c84690739230600583950bbe1b9c34948bf88ca16a22f6c5ed0cb122f62c7859a8bcf002c2f485e691771bcc32b48b9835a003a45bc2c70b0522d60c7800e9167071426e48b188c211d41ce48af86ba0fda456c315103d) (q (ReplayFast.packedGroup 6 0x19f430585a9083a2a343f44ac1867a056418d87e913561fca55fc159157b05343c5474b8e962aee20f87fa8fff1ffc1ce4a978b9e014c5408a97150d2ae60c681d6952f014c5408a9711592ade06c83cb08092a5e54b8a80956b10744484a978b86173c18d8a9695670acc2c14a9185660a4a541c41d10092a063ad875915062a04548875d154f0ae42c04aa18876111434c4a9195021dac12c84b90eda13d418d87730b52148c29d875513c2197c2dd86df0a8e1562541c7590eae2a0c46644c7898e16a2541c75b150317442e1875d06361dca463c30d0175205620d87608e4313f42c140538e42014c43f88350ee2208419588ab0f7a225453d8aa68f7b2ab43b8470b8baa2a82029c72100a6204440f88170eb617444c68a810f7a09cc05381a10512196c30585d1131a1ef420e881b0c5209442be84b709e22a422e3c41f1025014e3908053106621f43b7832b1152171c20e889307db26ac209888885b72284141c4b9113509ee23d847f1241093e01e84f903c9031625c88a080a709ec39088150e160cac46385ad0b52148c541873110762174414898d0f920c1c0d08787013e0a0c32a865b0ca2093c1288329064e17a4243827b043e086c02b805305b607ec0fe86990bc203141f6809295070cac46385a90b5a0a0413d80a71562195432d86510c162a0c1828307156a0684291832706520cac13d8251043e086c16d81fb156e013c029841d1566030e1f480c301252ade3ca877d8b76151c3be4ab58fae104c3e589ab083a1f32127c24f009e087a559c6eb151b2a642be492391760a0c491809f0f0d2a0e14d8a8e918f17442e188368e17231c546870b0fca2a0c557c41f0fc12a36463882915062a2e20f88249513107441448c78ba220a4456c41d151120563ae870b0ba226343aa875704f623bc32d860b06561dcc2d485bb0a46151c128877d918e1562390c8ad151a2abc18a88170eb6029c54587210f7a09340d085eb02b2206c19088231356104c40c4721902a1c8413985ad061e2ac43be88bb029a19e419e8321063e0cd2558c0a7050d2a365468aaf862a2082556c41d10fd2aae4518aa989722272553c41311152a960d88292954722ac2e48aa1883a225254fc41f10b119261e989208017002c32481fe953313c429184b715230f3c2af4a8d951a1ccc54885cf062a2a6254ec7e5153710743f44a99950e205a54bc41d112d2a561b68a93898219d2548c33905362674547c2d30b012a3614d86fe9517173c543c41d1035232e20e88508e5f108442646ff8dfe1cbc4658a8692671c2c3fb48cb883e10744658833114e1fbc49988929197232c54488350baa2252544c5d10b9e20b2465c5811506232a543c7710eae1d74385876e950b0b0c2c04a838b0227a441782c30fd52a0640888210e161f6a53fc55f14fb18fc36c48cb904a0b0c3f0472f8dfe1cbc405880d0eb2107c20e87fb100a173c3a5c9e9100d1cee27e878e8e6f27a43d7472f8e5e1cce18a875a8e5f107c20e8315103e2084409881b0b9e27a440e472b8afa27a427e88988e1f13f428088988dff205c3f2887f10fa1bfc400470b860217442d646ff81761bfc18a88288dff0c0416182948ddb1e943d088ca8dd720fc431873911951ba6125852512411a2e17b868a8dcf17a435d46e584ee09e42f046e388660b9236ec2090d711b6e39d800e8d971d2c00746c78e16003a35fc71f001d1ae6399800e8d6f1cdc00746b38e1e003a357c73f001d1ab63a7800e8d571c4c00746978e56003a348c72f07391a26396800e8d07008400746758062003a1e4c727001d076601781d886df0f241b7436d87920db21e0c72f001d0da61e0835106d119ce33a86728bff19d42ff43958d720e52005c6b90015194e35c86b68af71b9c2bd46438dce1aaa31cc6e70c7118de37386368c2f1b9c30b46158dce1852319c6e70d11184e37686908bbb1bb42ee45fb8dda17ea035c6eb00d5184637586b28c1f1a0c321460d8d06194a2f2c6e90bc9180635f86008aab1afc2aa454d8d7e1532044c6dd0111182e36e86da8c0b1b7436345158dfe1452217c6ff085d062e37f818a81271bfc049457b8dca15ea2b6c6e30ad914563658514885f1ab421746018d5e10ba1cac6970729062e319818a8127183c04945e58c22024a2aac6130125022630580888a9b1834044406b8c0201aa243c60500d5002e2f2800a866b096419a40c5804a03120bdc2cf02f5072601381c8838f009c0e34357869e0d5a242c3c50a990f8e1e184848083008c020403f804600fa1b4c02906d10f761df83dc879b0f0c24340d1804a0342067c025019d033601280cc84770f3411d404b8056012a024c02b00910f1e1e383e281bb00b406e40db805a036a0ecc23d03b1075e01781d689370f342aa43cb8796126a24cc3cb093128a611f8a2893870f2c4e14901805a240253dc5cd14f3123425946078c0e01aa52dc45114b529de13c8277034a17822eec5dd001529d605f840a8cd31bfc3344635891616f22ecc00b03521764375863494e71954370c6ff0dc114d629e85350739177e07f800b0bbe188a538c3e1096129be06c82a6856f0adc1534a6d886216f2535c59d11d20a32534c02d005e0ab2533c48d0b8128ce15d8a3294cb035c2034a63805a00bc15149c5808e03d232cc9c50cb126f617b89bc8907) (ReplayFast.packedGroup 6 0xa3453b8286936b0f5c27989b495c327242ce8acb0a4a10fc5704b6b872e10c45884b6982b227c2486c93303c606144864b67850e2d9604a83fa96c71bec5b0c6810cbe2b445b181a5033a2d945b0828696cb025c2a64b63851a0a140518b618dca24ca5afc2bf0b052d7605a829696b715245844b598b9616025abc53f0b612d561b580db881610140a180da96a7152426d4b5180d617e402c4b4f8b22164c4904b4d88ba0fea5a5c36509b52d2646b8b488c930f6c3244b49950213725a3c30b0b552d1611989d68d831b042ae46858a0e15f21abc3570bce1a125a1c3d709f215725a0c15301560cf459fc947050d2cf622e85ac96770ee42d646c18d82136a59cc2cd0b0129560e28a54966f19041274b3581560a324f9c5ef13e52cce2e78580966302fc0734b2f83660a4a476c4f5038a152447682a0965b151c595c5c30b7526be16389ae965311942e785ac8a3b14742dd4b2785660a542d28580964b170c2c04b2384b2093a58ecb1d0679249e49383fa93f726141b0490f93f60cf22cfc59f121e156a590c7f50b1e203258fc14501e92c76305867c9637237c2cd4b1995da1efa0dac2c703692c5e2e48580962b17743438368962708f40c98212836b06d4178829295af069456b405b8222045409b805b0bf6180a304c4dd09b6070c3048368827704ec06d466581660fea302c4e30c0a1992588c36107ed2c3e15882a8961b0d741fe4b0b922e168257ec2c315f92c264e48b07921e1562582c309152206c435c4b038ae211f42db4b018b9229e257fc52d04a2283a57ec2fd06912bee2808ab295f317544f44af78572284a57aca1311212bce2e489e895e30acc14b4aed86122bb247ec25911f92bbe2238ae895db2a440d8893695d71f8427e87ec95d3163c0ac8259122e1672569c86315a52b9e428836b11052b9625c8ae3897a2932570cad115b108de25e86be846308dc11881e095bf0f742ae4add8e1a1dfc4904689897a1a2256dc15906792b66191832512411c8e40e84bd0e4525060dd894095af180c56ac19d0bb929be537888e8e4b1c944174ad38e7220fc4904ad184ae2b3e0aa833c959b1e2c18487cc94df12f436d4695868a29bc13444558d2a1152565c44f0a561662564c1bb158f06cc38b4ac593ba1c72560c7c50e2a1f044904aa390ca210439e8920953314ec3cb4a8d84aa1e5a53dc1970445297e0aa8486830b07940c281e293fb07240f141f983f2078a0d1c21b043a068c02c487193fa0f7242fc8710739208625c887a8f4f217c1ce4333879e12c2198c3330662180a37fc6e50d2515362f0893288f7042c05d443b831a0a92217c1e1002a078a1e2c3bf078a1572029c15700a50e1e1f3843b08f610ba1a9c3c5078616da045c3530dc1014e01b825b07b6153201ac0350f521ed43d9805301160e1c2d687a705020c3437f47a786722a3a3cec7a707390e1e3ce87a900a61e6c3a9879f06561edc20987ab14f61ef2045c5cf0f5a10743a94049870e0e0c045804880a71e743d487531042014c46687989043173c3dec41d0f59014e3d480530ea51c2e20f87a280a7029c029879f0e16239c32d860b0afa13c420e87ad096e0f3c18d87b70b5216ec2918a5e8e17170c18d87b680a71744553403580a600d4453880d104221fc3de82b30b021dc43858aa2925f227425e86ca8e1724bc38587708f7b1dc443f87bd113a27a454f4a81837e0a924c6c27515611ef63b8887f0fe2029c41087bd1156172c2e48835112a09640ac8a868f7b20843de892f863620d23dec5d50f7a2252491c4f9146d243631c81c8806b00d439748ad88f2204e2a4856f0b6d1d2e27a854912191cbe0fe889a8b8f15c444445558a6616c20fec4bd12b100d60298035102e1d9440085550fca09d40fe85c7105224bc3f28879131a1f2412881a10a02213412789230c79171e40b85c70ec9195e4a382848b8f1f9443c82590b8e1f240d0857d13d213c4426831b049e220431f85a90db2148c2ac86298a8e16ea2e3c5ad061e1e1c2cac09f029a2a1a2b6c87b097221e22aac817119a07f62e885c310520c6c44041fb8e421cba01ac053006a1d2a060c2b9069100d654088ad0b8e00d44178057954e201a01ac8ad0cae00d412282510f7e1eec15c834c806b15f428080350342107c3e140358afa13ec28084f1014e00d4409824f0c7a22ec1464035814e09d45588a550cba196c32f85ef0ca2182c12781e50f862094425883910aa00d401b85ad060e1e04314802704ea087c10d855900ae030426c859507ce15b20fcc1bf017e0ab2060c0a704ea07ec0fc81fd0d261a642f085e907d203e40608554925f0ae42bf4827904e0e7232bc8ad0cae16b4182882e8fb706843e745c7915a029c12c8ac10b8e2b140ac881d09e2096405388e70cb6182c18d85a90a4615642a387db08262a323edc403125d171e28085c709e2096405388e70cb6182c2d485230ab2151c2dd8a990fb52b16543881c958322b42be4a8d951a220a543c38911cd22b654388ac956f0c3c2d84a97956e102a543c5c30b9e029c12c87db150d280e0d085ea92670c8c19284868fb7239c45d8679067a0c6c501474b952e014c3a587db12662a9c3ee49338e9623343edc9330fb11d2e3a587f5119a1f6a3a5ca810e962b044668ac388261f9a3f1c7e307392b0612c88cd1582))) (q (ReplayFast.packedGroup 6 0x15b43c5847311062f1c54b456d8aca027c59f88fc83bb11745e2405b804a15cc4028571110615bc44885b315ce291c54b40258ade10742b68b63083a108424e85710ae615bc2d989050872009402d839b08ba325202dcc9b194e11cc44588a3194a2162012c1590aca027c2da8ca9050e0c8c0d081a50cba17b430f85f10d7a19ec08a84a7067a2b441d283bf03ba016c01280e69953056412c8c98994f326c3c787890f0232961b58a96920b15bc24e8421120a215425c8852920b15c42b785b3115e0c6c3918899120a22125b1c421093a15c42b785b316c60c6c3918899110a214c482c36b1209328e2b28c9d050d2d8e20e84210ade12e443488430e8221ec42a8b6319431b4421c88ae993f0fec43d4c9d812a0fec62f4c9b901a2004239877a9933159432bc6570679325e43e879108e6229a64ac87f0f2611c422f885e8f0b11cc22e846f0f09324e1fd887e9477130451d897e992313fc4c04c8f85f216c2646c15b1917097419e411d823a08a263ec25518f9322615e8b9a83ff07fc16e4c878a56321622985a0809b01340294c3398660a32641cc130dca02741434c8198261a4a269c0b50592244c269829698ff152427a825118fb14b4584422184420a6263dc3a9012e304a63cc52f18dd31de17c894a90cf162436a86d70dfa1bc42db84270b390f061e0886694ef29dc4ec4c7583420a32639c1bb144123c605b88f098e3056c2f443c1897a0f02123c613048e094c3014c6f849a068410d4c6d85860a4a633cc6d18cd26862e789a098db0bec0cb82de98d71f2c20a87c298d32fe44474c67897a2272632c4471615318e163896498c3156445085491151317e43c80a70ed5317617b89c098b7221462cc41910a5278e4f180e698af07141398c03171931562b887e698a70ae415249df857e277a1c5c0a70edd0e161c5838509fa0dba628c2590f31313e12c87ac989b10843b94c4b905a26a620a882493231eb43d184150f55047e4d4811f188e26421dac807064220ba172c7af09ea226208fc4bd04120bdc49383b507ee047c17243b584120bdc1b083b5032227fa624c4f910a5311e1ac847107ed2e8e5d18286988b027c0a685ea9887170c59dcb3b0b5531063e985c90fad30fe2b0859a987b1d342e48738987720dc2e4882c9873203c2e48804986f22ec37889bf050d247e1cc891e986b0cf4146828504ae24cc619c0a90dc926a617b8105135109ee12d824904f530c60d386e4985f0db42054c2d900e06cc35f4c2b8c1e0792614c4210ff5309e4018c2588321fea611c18f0d7d308608282e08c33146c16f40d18c32034260fc89f183b0c8440349058816101401689c3120a0b9a60dc44b0b411b7636e82de983310f44904c178566305653189cc982706940ce85e08c5b18b40ae4b739116106442c48ed88422252138c45d0b51030e04c80c284db09b403882708e9709745b94649877e1922315c57311d9120e2b7874a87870f0c241427b878609ea12fc62b04bd2bf62e58afc95bb1e0c56e4c1185761ac2376c7110dd92dd615e858284ff09245ba40c384fe030a607c2bd173107d616881f4870f164c1c34c0d859e2d625e5c0b70d711f1e3e3839c90db21b41ce402f805e2f2a1b7c03106dd0db6018836c98170cf418b815b090d30260c981d6971b13d45c64c078a02227a602c1e1180719041424b1f80662c7a600c5370b552ffe21c811097fb23a42d04be98a5a2fa25fdc7e1082a1f9a5fcc853082a22125fbc421082a1dbc4fa8888810b021c042855a97eb07344ac4bf389920fda5f8c5330b552fbe016803108152fb6296889c97d712e43f54be98de216825f3ca63001d2f9627485b897c71e2418187ca97c311e42028766924f249c1fe41cf839e0a92345c13f054d099e133868a97bf0a944bbc02f12ed2f760cf85e097b714b44e443c787620f1a582cb050f912f66179829497af0bd41704bd5905209543e44bd39052174443f4bd18b8615fa5e7c54910f507d6283804703e9207e17a8301103e0c6c419413f827e03725e6c04b01e52f2e276836c9793103c3d54bc795ce1da45e2c41f10ed2f0e055809f0ec92f062c48a228f0b1e141ce4bbf88ca2c4247bc86d11ed2ef63dd81a10f351a46348800e8557034c1554b9588862e525ddc2bb01a603ca214c115085204025b3c56516cd2ee611c8484973b026c14346e9863e1ba421e8b9c976f162c294859a8dd316742d0858d0dd12ed64b58ba909fe141c1b64bb384ba1ba629586e894270b345094bb1887a112c3094baf8baa15f25c0c287170216725d6c467115d298633088d70542138405f8a60975710c41e54ba98b9215f25d3c43f12412e962e4858105a6246e05b891a974715a42cd4ba181660fe25cfc50713012e762258b729737140c2c14b9989fe160a5cbc16d016603ba494c2d112512e562c6859c9727112c5c8c52b0b410ea62ce859b075210f43494b8f8abe283450786df087a112c2c5868117152e3612c81e097170cf418f831d02b624825c4c4fb0b052e1e12b815b06792e161288a0c9707025448d4b81812a25525bfc28d050a028c37245dd8c06121c2ee8b7d8dca025c1434b7b857a24a2506ca0d0b412de629685a096ef180c0d2819d04f217725bac4f50a9615725b8c52516e12dce12586e912422dc62c5859a96df16242a485b696db) (q (ReplayFast.packedGroup 6 0xcf4627825904aa22fc3cb86350a6e14fc3ce4a998bda19ec07d8a2d142e2a643da889504b215b419e87931256051423388a3160215d44454a998bda19ec32d860b0afa13c454c833d1656151c2ac85230b5222fc2398abc9533313c12c8255153222fa07dc339145a037c14080fb053615dc2bc82d3177f15f427f850706da036c44340fb945a159407d8bbf050e0a1404f8c29057a201a614c78d178a227448cc30f12312f1652187db0f2d2efe07d8159145a17b433d833d04b215f43d782bd0a0e30a251ac439094d03ee5168a170aca03ec1438095013e28b451a8501178e1e1657b84bb0f092bde1fc84cf0b5128d6516857c899716a426583fe81f7056432e85ed0be21af433d833d04b2095412580fb1463140c2be40fb82b21ed43d087110f2e14ec4a585bd0b5209c417c830f08f210e423787230eea129c3ce8319013e044407d850d0c9128b650b85c915ee0af451688050aee28c2516c0df145a285c2e485c30b962efc57b82bd146a159420e880110ba1cc441d8bc50bda0a1c62f857710412f1633d8b558dea2ab664686e915b528d65568894945b285c2e58a35105e285c2e58a3515ee0af43fb8577145928d650b85c916aa223c5aa8a170b922bdc15e88050aee28d25aacbc515ee0af440385790aee108406f885311322d544424c7b98ba1afa5e2cbc515ee0af42b28c7b050e32b404a825d04962c342108565050e028c3fd884b0e5220e418f85dd03061a5a63dc5610bda19ec37a8c8d15b6167421c88af08421fec425872910721ba25e2caf7057a285c2e180df101a2f142bb8bc716aa228a57bca170b92172c2e180df05020b4c6538af7177d2d8e5b18c7a977f00945448c3a95ef2efc57b4c7b883a1ea25dfc5610aca2d8c39c883f10c621dc44a8c4f1562296c2f6878b0cf61bd4568833d0b3616745b88acb026a14b421f89210f9a0c5c3918c5d177d2d8e2b0856502b22d8c20e825910ba1cc441d89db15b63264292867911761bc463d828696c721fc12c8b62994f285c2e580250aca329c61d882f19620a1c04a8b0d195532c650b85cb0b8620d42b08025105e30ec2f686f50b3a10e44578cab88422092653cca719561eba657cc5d0d5532ae50b85c9194e1eb42e187b50aca32ac1438095161a32a2655c5610bda1bd42ce8439115e32a621087a2994f285c2e48a6f142e170c655889d194e15842b28287050a028c04b819d10ca1cf442085e1195132ae50b85c30aca329c1438285012a025c5868bc7084232aa656c5650ac22b6c33c8b818de22e02655c56110961ca441c8c13195309644ed8adb0a4a19e437883a8994f05642f6867b13e1296652c889e994b00942b68836944715845114a5993d22962651c46707ee132444f4c9f8842216a50bc02511631d3c50b43c1878222c2135c3c104d514d61e0853491cb0f04472469587821a52134c3c104d10e761e0839c94670f0451948c38782230a4dec3c1137901d61e08074993b31740074c9b883e220264ac7f70aee20c2649c77b0aee1e3a601c4ff0af92f1e2108858978b20342bc888a977f29a40074a59883e216a348ca590d212ebe3ca8c5d0d590096012890493f727ec1fb4b6387122ac259fc41f10a92bde3de87a895eb10843d64025804a2b862b9856f14722022012c56f004a24340128ae115cf13fc27d87ae95c300945ba8a50952f0af41d7490d8f62322444c41fb89fe13f43d14025920a07ec2b7889903f615cc40380df03f60094417890d152e2bdc555c421111d2a5e2b98a9716aa1fea54bc2b90e42214a486c57103f62212320c5cf08ca2cfc1fb41fb8ade0314012856f145a07ec2b8856f0b66190457b82b90972221c2c1894906da101454b843117e519062b785730ae2037c404880309f62ebc40280db06d630a20fdc5730ade241432081fb101221ec15c841d15e907ee32089050ae6243440081fb15ee21da0fdc641120a15cc4868801057207ea486c4b90ae210744868a3b1109243632089050ae6107c3fd8af710a1190601285710ade20c44158829083e28ec41245b5883e21d208fcc5d12b1016e0e98958804b15c42b7811f06e20094443836d081600b446a856f1131009601284b90c82037c02d85ed1946119c2da405b823e0dc4624803d00b615cc2b780df0cf61bd41918ad10da210e4651865b0bde219439e8259121900960128a2e8c832aac432873d1082190443c4aab8972047c2b78ae6823f00942b7811f10d2210c3a0889110aa2aac320887a955715b444c8bad0f1d047e2b88b6307820094517805b0aca28ec4258729107215b43c08641109a119c1fd8095050e1a5c2f686f506362724391852d023e1f0a320c05b0ac2159455885ed0cf61bd4570405b8ade016c5554289812a029c649405b80b600942b789050c8222442e78bbf113227a442a82890ada06843c787d1061e14ec2d74bbf812a029c64f4641804a28bc06f85cf140224ac64e88530ada1e3414487db061e2682144c565051219045914b638972221259fc985177d24162b782da8e7715bc062405b8ade016c39d88a30ada1e4c235845b097e217a39dc46908b21194236856f0e76228425f886c8e77173c2be89050ada1cec3c04905920a2b9e20f887a920b24ac2dac56d0f1907762b28c0303c9016e01285710ae615bc2d980df11222254402805b03ba) (ReplayFast.packedGroup 6 0x1cec43e4ce586361c8a39dc439089a0fec059879087db0fb444d873b1151338e260893699a30afc52243ed99a20fb444c856f113d0fb666883ed19be334c6688ce1910a15c444f4cdf804a1daa669c0d70b06334c2054cdd93ea334e27689de99a30fb401284b919562294617c0d7129230ba452c8a50ade15c44434cab8ee615bc3b64c3f813a304a1f6c025057e1dcc133c56f131103ee29f84750b6100961338cab01f6009445485cd19a626ac66d427f8a6616a2133c0fb1136159407d8cab19a60094454883307da229c668887d156217b437a80a70e8e1d14422886b04fe15845658a5b187e16743c885230a5a10fc3e98cdd036e1c8c13389bc99bb0c6461f8b7117662a1c0aa8317124133465158cd088c3118423a886c99b722242ba88a095c72b8c44c435f89760d7a66cc46f0739335e082839c99ab0d641ce4cd381f60a0a13fc27f19a5285e1af83f684ff09fc6558a1701f6335444485cd1355335607d85750189334e07d889a999b1304357435f86be0e72656c46f0a7216a2483c35f0a7a1352092c5c5024915ee202856d89720db2092c48d08ca241c2d684b3024a02e213fccab142e03ec3d9883307da229c2b68413111212342b28ab10bda1bd433d865b0c1603ec3a2884510d600942b0825915962dc4568859d067a04d421c843f028a248434984b1063a0f3c13f857a8adb03ec41983ed114e1ecc655856d142d2d9e1ae8bad195915b607d887d0e8a21ac01282590ada226c3c88a2b08ce215c668803d09f2106426b8b671702333431e857b053e078a668c8a106da15d4667c96b1111333612c865b0bda17bc33d81e315a20cf409a8235090d0fb607d889b1956285c2e280fb0c6a0fb443e46358b8a22fc31a88f6995732ac07d8ccb9126107443e4cc997de003a655ccab01f6224c4538cc501f6226c515c5610aca0d7445783fd087202545154cab995603ec663c893198b108442b4cb588e602e2655c0fb113624b6457846f08ba12ec43640fd925a1ec207dc0fb01fa1602654c4fd10a5329629b879c9877329461d4b63999a227a07ec0fb01fa2d8c2e48ca91736223a654c0fb01fa0ebc66485031937108442948a5999622925b1c02501fa03ec5cd889e81fb03ec01280fd16c630e42bb8c9a994b17542e588969937326c2e4889119472e244474c9b914a2e2444f40fd804a33146638b631936172c2e48c3b0f5a214407e841f126103f642884f9111e0a6c07d858309f60db4614840b170202fc33c863d0dae03f264dcb63198a03ec01287b7112e216c2ea8ca50f2a326c651858296c7333c2e58cc7198a32ac6548597196a2d8a667ccc5004a327a665c5751119331e662802513ee331c2e18bc6998f00944fb8c9f198b03ec6638cc493ef332c4fb88aa998b160c2808cc5199b17244474ccb8b86172444a4cc781f6331c6648501198a172c417859716c62e0433c8adb04b21eba664c0fb0b05331e2c18501198a170c44e4cc5804a227a661c57710a933062bd8486997f11841ce4cbd912215dc4024cbb84aa2b6a55ec8a30aee2032516c8010aee21ea2dac9e90e1503ee516857d157a16d407d8a1710f22efc20e8cb39356223a2daca2d13d203ec50b8cb30b6a107c21089ab10ed2e0e187894a8b6b2e0c2ba85b4996728b44f480fb142e2134375841d1356214255ec0fb09f613f4429841f10f124b62bb879a81f724b455e80fb15eb22642bb880681f724b455e80fb15e92af607d8abd145a27a41b68c5b881600b446a4b2d88de209a55ec83105721e163c28abc906320ac2ba8830925b28b42be84fd09f603ec50b80df165a20bc42982b901b613a4210892d111d2cb6516857d09f603ec41782b919612bd615c882e94f31e242ba878e8dd721542ba884e81f7037c51680fb057a15f42818b2d100d03ee07d8a2d142e1bac57a8bbf170219e43d782590ada1e3419e8adb028a223c2338a7895eb1bac516857d01f6285c57a8b810cf22b9c12c856d0f1a0cf456d8145111e119c5804af5945a15f427e86eb18b529f620c88848dd728b42be84f10672037c14082d3053603ec50b89e912560db453e840b080a02fc2468b810cf218f436b80fd15ea1e8a07ec0250ac6159412c8cb50e7220fc4318851112200f40ee81a5033a0cf456881e3029208d44eb84d90bba1bac2ae85590caa025c04983a30a4a03f44904b818ac215945c04a7d994e096453e8cb29707215420c888694fb32d4614856d04b205140aa8149170615d441e873510c2213c3c4803d08ce077425b81a5033a0f3c65c85dd038609fc53e81e2970732d4614856d04b215943c78467096e0f3c65c8b83050d32e632d860b196f18a42ae4cb38ac21594659833c996b09642b0856515b632ce33c8b8191762e02658c8070af22212656c0b907f9329e3d885750f5530a6448857511052efe442857511311e162bb8784957b20242bc88869533133c1fb4289957a222a07dca2d142e037c07d8289057a15f427f850706da2a64596c5770af22efa54cc805101225ac3c2c57510050a2607d8a2d0aca2a641438285012a027c3c288950f26119c1444abd8aea228a3c2c785178a24643c647858f0a15f254cc0fb145a285c32d85ed0c1619ec54c857d09e2227455e814d1852148c596825904aa1e5c48c8774965b2cb42ac4c298b5222fc2398abe957b)))) (q (q (ReplayFast.packedGroup 6 0x2d4a511c1ad0d71280e44d8505039a25622c9c20d12b116462c8859315b1277e17c89a785be0a9411ec23d1811260603b89bc92cb0bec4c089648327064c4b2498185f6064e156819305bd259615682df047a075a4afc24d0679245e1588be6922b095c4994147828e054424348ff982622aa470cc5d0db522ae61982849063095c56b478598ba1ae239dc571052d016e06b805b161d1a1e14b85c7836625622a6c24d140502462c484470b3a1bec32f8285051a024413b80ad0a9915c60d689588acb0acc50f454b92ca256227dc8810ae221d226fc6ad0ae21ada15bc5c7115109be0128c550fe503e65f788d480c314b44e388ee805f01840984025804a00bc3b780f9056e336c450857704de202a26cc723023f047c3e943ed8926170208fc11f0f210ade0178282851305dc0b28074846b0df41b6402f81f200bc4f5802505122a9c11a428993d60a22017c0f9004a172c0178cab114a289c137c0d7056d03f6455856f114500be07c826f097200942e580fd0b061c8466f802f100e15cc44f402f81ae102c01789de84df172c25c8ce0846322ac2b8888a81fb0b3c15c8cec81f303f444d80fd01f2202c2bb80c481fb03e407e8231004a08d41688b9b15e908d63ac85770ed908c607e84ff0972260466f41dd85a22e6a07ec0f907da08d427d84df03ba325407e836d0462152c55e856504de13e41eb868704b22e0436b8cb684df2bd412c85c9197a09bc64984d90d0f106c51644d9880a02cc26c454b932e08c41b680fd0a16152c2b2c96b1979152e12c89970b8615941eb8cb9050e23bc04a854b145a2d046498b830fa215dc3dd454b934e2bdc2028c93087211e40a9833d122a129a118ccc30ff507766718a5107da03e427d823112560774659423187da16cc25c8b6303bb0fb407c84df0a9613ec25c88531892096426b84030b6615841eb81dd03322f14403889d141e14ac292852304de1e34118829f862a1c8a118c8410e7a219425f829f04620e7214fc561084a124c47f8b8b08722382137c153122e288a118c2f7098208ae4ff822b040a09bc036800e83bb09642b2828503ba326432d80230076052c2f7860b03c22d0c1e28231053e33022b1c2f90b55152e2e1892b1999137e1f680f909f6158c64a80fd15ea0dc420185610aca27a457985c3197a2af412c8a2b145a111c2ce86ef0df6235c340865f191a0cf4143828502960274056819d0a961c743fc8b1509bd152e2bb831d0e82210c4348ad689bf1c743fc87fd1012304c27a84870a96070c26f45638972333227dc785097232c211ac02505021d6416985770eda2e2466f40f9804a08d43b780f9057613ec230c0d717ea0aa20f8c2bb03e10d5e2398ba081f308d441980250ede0fb434380d712be20c407c88a7004a1dbc06b87b30e8a211443585610aca0d5c44d81a10e761f4c2ce86fb0d02197c143846110fa296c56a809d0f22304c2b18723143b317415682f71372075a2b1c3170632180c12b8c0a88c327d4515836c86af00943b785610aca0a142f686f50e76167207cc7b308c203e44d5889281f3226c45080250ede1d1442285630aca28cc43e8a1d034206940ce87d30a76252c17c830f0b521c8c3c8843902a602ac143865d083617c4353811502220fd41d380f906ad2876012876f01ae2872230c89b0f6600943b780d7114217144498a1d03421f4c12c85650a7628cc43e8b410f220c3c2d884bb08c128ce4fa892d06d928762b282850cb617bc50e8b8c92bf08d4141483192be224a375c46310d91a1e11a84fb8506336a11ac23509f633ac0128b750a061daa2bac41b075e1d820f8ca63146507360e681f089f7303c15e8b9b177d08d61f682350aea13ec3438cdf0b9227a41b6896a8d0f17244958cdf091a172415f89f517ca16122bac3ed046a1724012868711ba15d2343c3ed046a0a2427dc2bf162d0a260128a44846b0fb401284fb051208d4138875c846b0a2411a8cdf04e3035c15f82a6846b0a2411a82bf185d08d61388289004a1d4c3b48771004a1db427a82590e121d7c3b185610aca08d41b6876107ae283c295852518320a1c04a868708361d92343c40509b30ff4249835e846b13d412c80250e121d7c3b184030ac20dc45158765088e167437786fb11ae1a0432f833d191a2b5409a86870c060da411a854b09bd09c60128cf50ed633d401287530ed200942e189e90ec2159465c828711de02543aa853b12960c3c3a88bc304e20d7c1fe4289994e20c467b8289177e30a40128575057e160c2808cef185200942ba82bf0b06140437584f10aca29e41438095082a158412c888712aa167437d86f70d02183c3058b5f09b20cf458f81e294f330a401285750ac217b437a8a230b3a33cc53c4cf7804a15d467ac2bf164915d63b385750ed932a615f8cd29493106c41244fb9952292427d8cdd19bd32e612c83d709f232e256ac565050e0a1400e809d15a933ce21c86649953292427d888509f632a420a888e983309642b0865b0bda182c33d86f516be323419e859d047204d460c4cef99de33c6207841b109d33be43a841510992c1e583859a96bf09645a14a4989722d7c66f43ed87da2924513ca270ade15cc4044a49949215cc51c4a25944a15cc2b8880299db1dcc2b9875899d7035c2058b7519d313fc283836c99cf11a4348473b888e) (q (ReplayFast.packedGroup 6 0x2f543c38321188a20040d0820f90f232243d4420d805e2c44614820d19ca1e1c43b87650642200436e82e101ee0b7c04f81590f9232ec2a686790f52189415e88790222073c35884390aaa084a106cce5041a00bc3c2420d805e21dc588876518521f245ea832106360c9419188010e4626ec17082df020a08340fb8877197619e4326810b02b2217439881a10a9a31bc63c82190146148c5a885b100ee11d449c820f0f4d08363d48421152e2132017c02f14dd02f65588c3113b100be20e8c2916220c843ac831b0e4600bc17c82fb0eaa1d445e181530a9a15d2017c3210eb20c6c39187090ebe1d8c17080f7005e082c05e87511786054c22481110c4e18942f68679146615d205ec0fb19ad00be18d872305c203dc3aa802f0ea22f0c0a984490222189433c89ee805f1d54190875906361c8c16f8597005e1d4c15e81cf18ce1484109402f85c204144dd810b01ee0b7c0fb87090ebe1d8c1408387015a02f4363854d001a0844106814507820e740178074870f068412a8c2f191a19dc33c83870c9a22ec10d8c79050a149c37f4c2f83420954191832512661b94477865b0ca2086463c8b508aeb1d4c15e857498532c44665876e848f0c7c1238b8a98471f5c4e086ac962303b44584917922e0ebc202840b1736050c1e5839708ba2c4260cc9170809296e1398a5a982b0b44604cb9b10f11f1e25d87c697570fec1fe835d06da101420581431755301e27e892681db03b43924bf9867a2fa65f4867897ef1fec20a8802846f0c843ec40ed81da0c8411b880697eb0c8440549038a92240a5f5c3210f35249617a892497cf277c17a82df18460a4a5f2c4fd12252f6662e8950979331743574bbf8b12111c2ce86fb0646197c2438c8301212ec605882c917b12e8625d879c8d7f270435f4b9d88ba33625c0c0ab11892b5e0a58c70940732bc3cb49e7810e18b2268c4d10b55277e190831b0fe925ce0d986aa91732ec430140ed81da225c45c82bf0b06277c66984fd12e622324efc0ed11720afc2c18c0701da225c42d836d13ea10544464973882a216a45cc0ed1151073618b8ad681e30aec0788047016a0a5c0dc892681e302d40788297005a22e2076c0ed057607345cd83af13ce31a248bcce90b0507360e688929123158c17c853f0a6e16b422e839c8ceb215c0238a02839b03b40e682bb1829073607682bb14c607341b68bf710ad07360e6889a8a0b25cc33a41cd8576011c28281cd001d0d5e2288b150df61b42076c35713be03b21abc357105a03b444889170636206a448c35701da0afc2c18891131f1404447489186ae20b43f480ed057e263c4418ca310a21eb415f858309e22244285854906ce0c6c40d841110ee2e043e681a1054a06fc5c6863b8c76138a5c0c2f9127e2c3e22e846f14f1263e07689f519520db21abc0ed057e16042eb80ed06ae2c9c58788291352263a593c0b5164e0fea587c0ed06ae245c67249a981ae286a4c8cac91521245e48b82f503222a421abc35701da0afc2c182711056264427e89a893230d5c07682bf0b062644280882e93230db462589f51055263e207882a86af03b446e83570bad164644e88650e7a21045a9878c86af03b41ab8271057e160c4c7899086af03b42c8827106ae03b413882bf1712160c27e8bf886af0afc2c1835717f614043f5435799ca0afc2c183570a0213c45c088990a920964432873d10822e743c64357857e160c2858b0f19ca13c41ab841510aa1ca44258781107209642a48b9d82a60cf433c867d1176182c47f855d07b624ca1abc2fb08e60d5c26785b0961f0afc443884f04b20c6c2a4872316be1b7c340833d02a6269c17d87888b2303b42c889df857e287a2c8c0ed057e160c2c887a913be106c0fd49df8f522f2415f858313ea263c1b6459181da164415f8c148b2309c42c8887b081e221a2c8c2bf0b0633945ce8ba109e2277c2078731107621743c3854904b22c3c36f87070ab2157458183db074616424efc78910ea054c055854d13be1f2a5d0c7e5081e1f9a5cec2bf17030bec4d34b77812a0a32596c45d16592d4e5e08b1f8df62c56340865f146503b607682da961f197c340885d0e6220ec5194af798ba293257ac9550da12b565f587ec9387270c20440ed81da224a519c91511ff23fc13c8b9c922b0c8c0a38915067903b6076883292cb113461b40ed99ca28cc0768095016a02cc43588450e8a1ecc4b287ee86f71d1c4de40ed81da27b451983ef06f52ade17a8292946721f407689ed081e2222076c0ed106520c62398ab681db3394418887d05621fbc3d98745108a21ac0768095016625963c8895902a625944538bc10df61a0432f8323064a0cf4146828704ae2dda4b2c7ef012a15343e982f9138103b607680d712c928762c4847d102503b6418887d01da2596418837b89ae0dbc43e8bf710ae2c3444d40ed89ae102c1b6840907f60ff4218837b079604f4076483190660ac426b840f10d621143a287b311121fbc06b831b0e4625943c88153015611242a687d31466229c2c486d1186e296c37d867904f2197c1918325186a20c419e49658562103c44480d706361c8c3f787b30e8a211443584d712ca229c56a8a1d0fa52b562c484470b3a1bec34081a112be056c0484abd897a1ada53cc4bb073928ce17c8192945b12f433a4a2b89e6) (ReplayFast.packedGroup 6 0x96427a8549161216241918325089231f4041852b0a4a1c6c38b86790de2167421f898115b11c5e2a484f504b22c2419183250a56149449c849d15a22b642f488670d42157420f83dc810709643dc87c10e2a1f141f2408184b213d42a48b090a5614942c487570e121d7c3b180810cf219f4378860b0b3a157421f8ad90d26021c0418717121d0a4616482b305221c2a443caf70f1d0a462c4832109ea15243ac8c7d03a21eec3bd831b18f61c8a089c1131906044c5f5811305220cce3858259064213d42a4871d0ffa1fe43ec8b0906460c941f283210ffa1c743fc83570ef6152427a82590b1224e43ac816f010219dc33c867d0dfa1bc4305881306661672040c259161214ac29283571272127419e8385010e02042ae86df0dae219c307869303ca1c5e0d28c13013a1b2a148c2910e170c844044291864213d42a48c7d0f76334c403411382260a443d789490e150a4608982911132252459f46cb8de22dc41e046b38f1e06cc1798ce483672a4452681b311310a46089831b0e460a4444e8949153d0a462a484f504b216240e88c7d042e0a444a48aaf16120c8c192841f109620e439483e4889316240e882590ef21c343c1877f16120c8c19283e5870e06940ce8448852313d42a48c7d0b1207443c682910f9d085e5e489090eee0bcc4c841d191fa237c47a41138226074410b87530f321ed43d885490b0613c4280836d0f4631f43cb831b0e460f94657877487cb02ac2c48451082230dc3d58701115a299210bc1d1042e1dc42c1850110b227b465b438584b20c8c19e83250c59085e0898a631272085c3b6874110d2210c3f683570b061e3c278816f070a03d401983e118f21f421f0c25917b6068461586fa870b025452683850fa231746724385849a068414682a513e6196a10bc1d1022613d42a4831b0e460e142c1850113da152427a8259161214b410b829107c23264208884b10721ca41ab878087c31f9c430883d0e6a0d5c3c4438584b21c243af87630eae0d5c3a88b090a5a1d54148c2f7134d085e3e184110f9507463d7889d11320b9408982590a920c6c39187eb0e7a21044328b090a5a1f3c1ab8c688227044c57881d115f606ec10b87b50f621e8c3cb8cd709e6152412a8b08842f044c57881d1037606cc65186cb1272293455984f104b2152418d8b090e4614b45d883850eed07463d78113113a0b944dd81d11131044e089821715f6330c42c87a304b213d42a4831b0e462c24484852d0f85085e3d782e5054a227444c81d11522063435741d184b2152418d8b090e4614b417887ce82270a941b88ccb02261d4c3da87b10162152466b84f30eea2c2412a81d0822706fc04a8ca30162085c5488b2f03761acc3658a4d02261c5a10bcca30522085c18d83e4842f085c4d48886842f02c410b81d119a61dda0e8c9390b12298c18d8a1b0e4624240e84217956613c41268972822709342c48ab309e223d422886ef0df61bd437e86810be6183c3528353067a078c21781e102a20f84089821716b5328e3b8876d04b213d418d85490eb6328c58448c7918e152a66bc7af0a5a1e5c669c90919c9332e28585829987228457d885499831c8434b48878822221a65ecb331712228a65cc44f0c2532de208888a99670d4426d4cb186d2136a655c43f0b39329e599893899472424296875494570d9c51543338aba11e421c8332993310443f049738a5a2d6a216c959031e0b7a1f2c72314362a4417a80d71116104442c8afb113906e60dc897287c30c94191831b004624cc30185f70c4200fc1f0837507e90f8621683e902010e162c48a6314360a940e88af1031a1c5a0e8c0d70f960f9406984510b3a1bd4352809501d610441fa87170f860d540e8838507c201d264ac1550c0524e649c8a6e99270acc54882a5031a1b6a49cc5b306720fbc49c4c838642203246dc30911b60a4a484c2f1121131e618d8c9d0e452f263c68bc90f9d31c63e0877f079331741e44c6997921e32633c7cf097a1c5a62acc5d0d8d313e190831b100a11d639182f5116a0b7a0c9c47503251b9e37383e2916b0acc5488a631169312e421883d12fe20e261ac7bb186731ec3bd4a0394061dd2618cc63036a1c5a614c01116a1238e19e88e3022124e620e8938977f12ec44d4ba78fb2303c3f64939805e24e458887690eae106c3b0876b12922df61598a8986421d624f7c2c7052926ee159829492732c443b7420d85ea2f5c2d585ad167610cc30c839c832714e42d8402f962200bc4168a890eb902460168192805f0244614802f16221d9443b887f064220042c4885d10761cc42eb820d0dba09640d28adb13b619e429288bb0de20ea45be8c12841b0c84400858910ba20ec398820d04b21b763d4821196f621e2106cadb13b619e429288bb0de22dfc1d44091805e30a419083250646084404885d7112a20141068739107e218c3d68c4f0aeb0e1c0ce81a50892272437d86810cbe2b442ee4449814e14ac29283c10cf22b442ee89210bda10fc37a86d0878322ec61b8287087e1bfa1c3c589014e27642f585ed02aa1bd43688acb16e22e9a108cc29005e0c84192841d0123175c58887630ebe1c243b487710eb2111c36886fb0d020e1c3a98c8d042202421c3cb7b0ed508460d28bbe841b2dec447402f805e2c443b28c29041a339417c82fb0f92))) (q (q (ReplayFast.packedGroup 6 0x24e32180ab0ede1d1442288890846035c27c82ad037e078c0f0842f06ea304c37283e9021a024a1abc6df0d92096449c849d09ea28ac56f41d5903e0ac421682928003007c00088a68103148c2ac400186420754040801f12721274422874510d607bc3b7800105b50a4613b85ae83df007c190880b182225620eac1d501020c8418d8589003e1fbc391880b055e07bc3c882f30a9507be0a680a108a223d437d86810be60cf4088825501ee26cc3e941d581020c8400f87ef0ede202c15784611112104433a40818e92020400f87b3003e0754422874510d60f120eac259064a0c8c18d8589003e24e424e88450e8a21ac39183570f220754316807b00ee0dec3e981a103dd075612c8589067a19e43788b710da22b2c148843f015a02743498c1303a9020626c8081003e031226cc01f1072229c00f87b30a92162400f84f503a231f418d84d89073007c45380811072212e00f8bf49073007c3d98549003e13d463e87ef0ede1f4c1588cd28e93007c45346838642200a040c89b003f1a0c00f808119121ca61908a4e8d0724e404086830e52007a35dc4131005161e16885868d071d24040801f0a0624e45ba8683093a0c8440687fd0e3a1fe435d4749803e1d2416882bd15111d260408b9b003d1ca628189828d07007c04085030b060b1c4b340819272020400f868310a6141c4c14683883e1a0a38bca090ed51bfe15e85808dcf146426246c185a20b1c3ab46bb864200021f8c3f111890206040801f127222743f5868310ca210439e849d0b660c8460f8001181e2262341c76b003e16cc60f8ceb152e221420888528c77052464a45b584e62ac22d7c6e50bba061464543d58c72071a040c01f19ca266c0da82c717322264429854909e6227463e87ce803f020449c801f07aa16bc2e785b48b5f173c3a988dd17d5167e185894a8443112411084d18eea1e5c5e2825518890f5604087ae84430be42b185af0a6e16b422c879c810324e400f85cf07aa27a449c801f0442167c2e783d514020b9444c82590a920c841f2884110ca020440343e3988a1e32110c01f1272167c06f83ef19ca173c22484d10b562cec34183e30c760b7c05d82208b3f007c49c85cf07aa27a400f859f12711a0e10a863b8c32150a268c2f50fd50f561ea84d10c76212c41c87290d0612e442a832101021fea268c3d51272007c3418aaf0b9e107c190831b0ff61c8c46c82b309a11a0e31d88528b5f11a429f85ae8a37277c5eb82df0b5a16ac59d84330a361ffa31dc41f07ab24e400f85cf07aa167c25c863b11ba1a0c19087fa8d0713e419089390b9e1ff438e87f91012152418d872308921dec63b87bb03420c94191825912722c5405586df0e0e17ac2ac855d028a054429783cf169e23ec25a463b927212e43b0876d09f209643b1875f0e12173c2a4831b0e46230c29185390a6615641ce86df08b22c544d187508b3f1dac2e788dd18390f5600f83d5151224e41c7c3210b9e0e3a268cab705ea13421f1c7b907c6158a224c46d13450f8e29f85370b5a11643f143d59272007c2e788dd0eae0acc65343c18fc210643f3438f91d61f620c2c14914bd03960c289fc803f0394554801e81cb007c528801f01ca12e443240e581ca007c1c784b910821cf41e240d18df6183c068438f871e007a0e9c1d3083e1a5a1c7c38f064228e21c7c4b90fd60acc15281d30d5d039600f80e50ec621945c482bf070f0c843fe40e5803e03945284333918a30fc4b840e5803e0c8407287090e3a0afc15281d30d0507e63f58bb10f190396190801f01ca28e20eac8bb0de20a145b886fe82272e2440340e5803e039449c8cd1064a0c8c12c849d14c60a9c15281d503a61b1c5c480d300ea01dc4208357022618b4227852b1615044e1ab8589070a19e4378859d16e210fc56c40e581ca0acc15f875681cb007c15281d3182e254200fc113003e1ed43a4884710de228c190880d05660afc3f880810ee1034607281e28103029c2a484f504b20c8c19280831266034432d860b0ab215741d18b4f0101034653b8ab08107055456880370cf6187431f81f901cd020649c849d04b213d42a480a706460c94040819d034a0ccc4994081851a22ec041401f822624e424e833901021c443d087a50f620f043cc844901be0b4c14d80018b120c8c192800104ba24cc2f486bb002a2ecc4e486ef0dfa104c1f18812802b029c21f801f14d500061928323014e15242c48001071e113c2958c370b3e104c38083d50dce204a000c32506460e1c053863b02aa0cf433c867b0de21b2c61b861d16e2000400a843f0bc6104c06880e68c770c9419183870a92162449985e90d42007c56c852516e22c2437b84f30c1615d61ee855a803f029c21f859d0df61bd432f86a5156226dc00f86e488931d4c15f8bea87830acc5f5433398261b942ee83e914e50a4619e85eb0cf206941e0408182260a4419982bf01021d0443488430fda1db41e2c25906460c942ba408182260a4419982bf0636020439141c389ea09645c681e5038600dc01e8870810718f436b824f03ca157401b88708103162412c84f506a2020c040435186a6242c1e2408384b213d42a48b090a560c9419183e512721274041835119661b043648681083e2b4443843e58052008c013863b03c5020e192832304b213d42a48b0907ca) (ReplayFast.packedGroup 6 0xc8427a87d9057e25241b687e113ea1f9c1b3832309b615242c488d70d8a1b5438185590aba204c292852b07b20f0a1bdc5cf169a10044c28ca5117d0b6e0808339076a0afc15281950d5d082e38e87f9070e162421c84670b3a2c7c3bd406b8b6615bc2b9806a83d704041058025003e07ac07842b1804a007c43c41eb804a007c41d885d0e6216cc19c8b11057e2ccc43f887903d62e242c189490f5221ec278884d0636152440b8c7d021e1f24133c7850f0d082e02d81cb80021f92080c05b0201064e4c1815199d2036a080c1010ea61dac2818b75151104063ab81010ee2009400f87650ed62c3c3b581510ed22584012801f0eca09642a4831b0eb6072c36f8681067a054c3a882fb0325072e5a1820a82a3009400f87650b9e11942be84c70ed504063ab8a450e121d7c3b181010ed22d4c3a88025003e1d943b581510ec222bc238845f14f10546080876b0ed20dc41b6841518b61d9a080c76b0972040203cc4f904b2162429681a115fe0f840e583d100f10406012801f0eca1dac0808151041722bc3b041518eda13dc3b1875f0e12152418d8c7d0eb61d541bd810f84b22c24292852b162a1b7c37d855d172a0f6456c41018b121d8c3af87090872119c2ce8b1f0ea1016e02d81010ede0ac45fa410185922df2076c2671905016e076810100b602d41908c2d052d0406000805b01e30c8440040ed9512016e000805b01da040443e80f10f65040600080ed00b6040426980f10f5d04063d481eb10f103b602d876f0ea62e6c3b5405b8002043c02d887d016a0a5c2e3889a80b7043c08080010b660ce40a8820b166603b4593887b00b613ea105c0010202043c0a8887f114602d448984d3180d05462d983390ade2c44599887f09a62272087c1010ee2298c18d89250eb50406087810100020544105887d016a1a1a105cb8909a621ea0a8c10f0202000444d8151016a2264390892682a3305c43d410f931204064a2800114c604044698001128a040406c8ce511361f3c17889ba820302d407ec6b9097a21e206cc24d09ea024e2a4856f0a5a15645a486d4805300a401384e080b73374559404f9116035c3b8400199ca013c00080fd00b6024c01287ef0ef20bec4d08a9a8127013c0008939003e0542027c0fd01b20b6c02d80a1041619e445d8625004a007c43588450e8a053400082d901260c9408680a1029a02f43118933009e043c08a844102010b6e3f7801f0ade15cc5d3420b81b203f4190820b004a15bc5d387ee8417016c0a6833d003e000412a87d312720be44e0820b1136339c49f40d9877e03f4000805b0cf222ec16d83b70642016c07e80a1029a037c19c87ef05ae1d14422886b0f66202c0e98b6d137224cc17082a700ee036409f43bf80b603f40a683bf003e0094628833c877f23f43d943b780b603f4050814d00020be40e982db803e00942b7841d0fd2107c575898283a71fbc3d9854d0fa5065e0a688fd151a0cf2089c521032e131207ec0fd17ea044c2d9801f0ae6074c51340fd80b603f400081130f660abc06f83ef118e1cea15bc31b08e9099e1908be68227044c02d8267127215cc54142678226016c00085b304ce15cc513880b130613f455d42679096044e08980fd1209044e1338ce5022624e2133c0fd0505044e07e800105ea2f5c07b811304cd064e61081930aaa0e72133c0fd1135044e000805b04b222842a484f502261e440a68267014216c421c88e284cf096429185590dbe1a0447e411388da30840c9855510d903f602d8001003e0acc2b780fd16661c8408988ca81fb2ccc55a40018002009407e856f15a9074e3cd84ff116d03f607e8ae1000103f6000856f05b603f40e98c0f14a1074e07e80010ade2432089c41f00b503f607e82b300b61c840e982a481fb016c000856f0ac216cc07e81d10d6501ae3ec87ed195209ba02dc26700d615cc2b780250b66044c3f7880b0562016a089c26700d615cc01285b302261f64138826e8227099c03585730b660b2415b8113144d0ade13382c900d616cc1db426784ce01aa02dc3b7056e016c45043b7982e27b445243a386ae157a1c2c3e70c010dee62a875083870efc0e14079804601e21bacc4f112d0d86531869486af0efc4f341ef8ade240a03cc079185107ae15f8b9a81f70c3c07d41d5876e0d820e4c04303d5043604e8279050d036601680d900e901ae000801f0ede01ac08641518f2211b44ca82fb020a226c47b85b0821b007c0f787b281cb054419e40cf8cbe17cc4558287021e0064372406b803e1dbc18d87230642202c0ea87ef10d61d14422874712721274035879108da265417d810305be07dc2c9807500ee24cc1c2867911762db404a80ad00be30bc3e9406b803e1dbc18d87230642202c0ea87ef10d61d144228323015601ac33c8625117623fc14681470342024e44d87d305f20b8449f80f717fd01ae00f874510d60c8419289150c2e024c03580ce8127007c3b7831b0e460c8440581d50fde1d1443588451466196c2f78259067a195448a8b150d5224e424e809300d7007c208874510d609643b7831b0e460c8440581d50fde0cf40a888451466196c2f789150c7217dc58a806b09ea0b6a035c01f10d61d14192832300d61a6c12c8321021a039401f8003039210ba086c6df04b2007c2d984d70a9231841ab83a30ab9)) (q (ReplayFast.packedGroup 6 0xbc3f2413f88321e22076c45d0fc500a6014805b06360c8439181c7041603b407c85b3067209bc00f82b106a204fc3fd81cf17ee20120e7c5cf089222fc25c8c770ef6148c40487bb029a13cc2a48255163a156209fc0df057a1ac40e78b7b054e0adc09f821505ce12ec10943518b66200401785cf16f5082e02d802906361c8c0e380f904150aa61b680da8417016c014831b0e46071c10585b304de0aa416d85cf08ca2fcc2be42a9803e16cc19c87a90fca00bc2e7844918ee1e1c3e4814d013e1532105c2f50415071e19080df0b66071c07682a906a2190448b82bd01b62a4c1b643518b660ce40e58025005e007c59982bd10010aa642981c70552190416d42b78b9e0af4153813f05c20be463587cc85631f6415e8bfb16661fa2154c5b3055203b62cb82c7056e03b20e3c85301be071c1a882b10c822aaa158c2b103950d462d982b717ae0d4448085cf13850d4619082b705ea146a105c3210b660adc28d85cf17ee0dd20e3c1c70416214c1a8842108321f2c44182f916510d462d982a984de007c230420b8642309c10a85b3038e09bc00f80df14fa1e8c3f0884d049a1f6c1058c450f01082e23982fb132a16c416f813f0c322c4c15641c786420adc613410f881a240421b40d9887a024e29885290d3100a601481fd0052226a03cc8bb045500a602d8029055200a4000887f0416016c5b9856d13a60ed421140298052082c03c805a812315b406d407981f20b6a014c20b0972082c014850316ea016c06f836d01b6016c1908c2680533394087820b0672016c06f8093050201e41698b8907ca0db424e83210f361c7c40480d9005231e43dd407989720f941b6849d00b60c9419181c70216119c048842306a21ec442a886900f21f42211c9d30976285a048cc7905ee02421f2c3e50f6213e442a43e589e613d43d143518a9231f410bc7c308321f2a0e3c36d053600a43d8886910861d043c78259013e23f40418679126622ec47f4029864600941f785890a92085c33b867911ae1bf445d86f119660d4c40989c90da22dc429584270d26115431c809f050e09dc26e802911fe071a10bc3250b12085c3d287110f421e8c3ba814d013e0cf420c87ab080a11e440987010de230dc5ca84530e95085e2a480250b12096447e8ad107ca0d44584877f0a5614945b08ad90df61c1c36884271025024e10580930366140c5ba823683670b1c5cd409399ca082c049823709722fac06c83210f760bc435f40d98e1614b412c85b3144e0db42c4832109ea152424187fb0ab211e436a840511ae28ac34140938416016c049879918a212e43f0871b0b120db43f680d90f7232743bc88fd0cee1bf44098479083210143f340d98a9215bc27c85890a5a120c2ac84790daa101446b8a0b0fcd024e1598ab317122424278809315020acc484805b036600f466180d90f8506ce159825903c618fc33d88fd042e03640d982f30f1d024e3d8879704aa024a1f0c025005d085e1598216821f082c02d8ce5085e043c2818025003e0c845ba8800821f009400f810f109908ae5bf8c13012e2db2087c323004a007c3d4803d10762174398833904b213e421183e103321f24087878714ae317417b8c210f4e14f4115410f89f2009400f883b10ba1cc425c8bcf021d118620c887488830004078442f864210bc0008800885f322421780010f5110be220814d085e0664000884d0fca00f450d8af111fa02fc04a89e2888300043f2878705660bcc25c821701b206ca217c00104b223f442688cf049d10063f2826f003d0aa647688588417227402d82a9004a0a0408080df0b660ce42c4840106422fbc403820b0f5e0af46078b75143e160444c836d09e210142a48479095231f42db83fb0f9e1c1c04a80b9001e197c62e88e70e45082e15481010802016c43288410e7a2fbc2c4828101be0c6c391842f0fb632743c68b15041510be1918853007a2194420873d18920964211442d952a036a045c08b0ca9108e48781e5030a18f445d8b7e8553016c06f87eb0e7e100415487af058e160c6748a3f01b50aa6080805b0b66307c429803d06720acc2b28ab3123613c43c6814d11fa096433d890f0c3a18fc0cc81e315e206fc04a8b31055110064298a7d00b50fa662e8cc887a3175c2be43c5882e1fa21dfc4190f55082e37d820b0b390b6e16d8851082e213a16dc4210832220a105c43901720fea0f5cc5d17950406000887880d7115c375405b80d6016c0fe406b9136016e08082db03ba0b6c0f5805b0202082c394806b004a16cc19c8b11057e160c65e8b890f621d04434884317e610e423386d1163e1e3a105c05b020207ac16d806b004a16cc19c8b110416173c46e83bf17d50f0e2e789e8877f152412c832109ea0c6c3918c77177a22fc29185390a6615643ff86df169a0ede32f8b768417016c08081eb05b601ac1058c83004a16cc19c8b11057e160c5f98457076b118c1c3c4bb10bd082e02d810103d60b6c035820b17d600942d9833916220afc2c18bf308ae118c5d0420b80b604040f582db00d60ed401283870b660ce4588854904b20c8427a83e518fa1fe410589df0f7622bc3fd810f18650ed615f858309e2162415281bf17e610e42ce838f83de1bba035c95d0b660ce40358b11076a1fc42e788dd071d0ed63cc84d700d61f7c38c854904b2) (ReplayFast.packedGroup 6 0x2b4401b867b0c3a039c05f8a1b186908de00f841d0826072c0e38a0300ca047c11b8259067a19e437881ad16e2070c560892107922b7211bc01f083a071c5018ad1006e095c33d861d0c7e039c14e81e309e215f427a8b63046e31043e642378972221a110c0f7136507f62c6843f0709071e15b8c31023d019604a8065063e047c15b89bb1869019604a81c7140601941f981fd0df61a044f841fd856e06b42ce858b03862b044fc8aa283971d143a68739187a26ac39a40e1907a02962e489aa80cb029404c8095056e0b6400f80df00ca01dc0e38a0315a219dc33c86610de206b420f841301c20fcc2ce89bf0ac2162c17081c303960cdc33586130e4e1dfc4de87c083970a6c15089010382071462588c0838f0adc4f7811e8387113c5c841ad8b1a32aa0c9c4c3073903c60358081815a069c146406b8bc21b940cf828480b706b4357404990320bcc3c4402f81722d3200fc00103fa007a014c4bb00d622ba00fc89b000300a402d80df0b660004017899b003e2a5c024819301b60dac07888af196a2eaa024c321003e00a4078835d07fa025445780010a0e2a5c4cd8081101a1f6465086fb0cbe239c1468723033212ec26a84bd07721a4200fc0010052266c0e58025003e0ed2017c02f097203c2017c02f00b601241908236809300a4024836f0002141c078835d0706141c2be84ad115d040662e872281e300bc60e40498b6603c4017c029152e00060008029010228ec07c831b00921c8a000c001097200ba03cc5a3115d00be02d8353000200bc5174001805e00a4000805b01be0dbc192826e8093044c16f4001805e0ce422080490002071a024c02905662524080402f805e020401485cf165227a4080402f809200bc07c889c809300a40178a3b00f200bc02481c3044200a46238bef01020c6c3918c21073a130c0074221876e08843d743b780b6012406f8079005e16cc0e180b9175509e606f80b88443012403c888f0b221faa0e1c05b0672071c00f8025153901e6024802f00b6037c2d983390aca036c51683390b6601242b28c1c809300a402d80df0092070c5b3804900f1070e02d80490396009400f83c2809300a4017805b01be012427e836b1566036a024c029009208840e18c1c844322bc25d88e483870acc040831b054a1c8c11e82de80930004014832110022bec43c402f80b6037c01481c3044200bc024822104df0edc02d422184de00a402d80df04422274024c50106ba09e4024426f84de12e40e180798fd61ebc02d884110ca1cf439f8b610df627245ed852b0f9e01e463c878c84df0884014805b01be0dbc192805b093a16cc0e1826f003e1fac17287af110a1624420886504b21cf444c8b610a921bec3838b090b6e2dc4368852b090201e422a42218b66070c13781cb0442007c02d83c390ba20ec24e85890e621ea45b088790df61c1c4e48b710da214ac03c8455084e204c4104237852220120e1c1c3097233340e1c05b01be00a404081c3046e0dbc60e83258a020d7402441c395220acc39082a503862ae211bc2370b6603c6512801f01e108de0408a9105660a940c686b90b66137c00f41c380e6033e06e8a1a810300a402d80df067202040e180cf0a0e266c2be80010b4a071c1fd8ce505f602e2067c0290386020419c82370002071c19281c3046e339402d82f905f61fac06784d0876f223c1a9c417110908de11b81c286a30c5440243258a0215f4191c5a5115d033e17c82fb019d00be2d9833904de00bc2d984008523105c401427989720dba118c94712bd08862d9887f0462007a0e1c0290b66020419c85d713d200a40e185070b66020419c83d083870f0c04085b30672175c3f588cd1839020601480810b9e27a401480810b9e1a1404085cf00b6070c67282f905f60884067cbc504b20f8a040c1c300520d4413c8081152e141c1908423019e06dc48384bb115e115c3ff42798052020454b8c1c819f0c843dd40818052103428083510386033c3da8bad04b200a41ae805b0f2612e447e8c45114619f40cc854909ea182c04084d4819f0c6c39182d90052070c1a8805b081a0d7465086fb004a162437786fd06a60edc3d087110be6197c34083250646108c3cb82f70eea053404f833d051a0a1c12e8279052224cc3018019019e1884214442385020ce410a8bad06250ede340805b076e0c6c47e872318e22d840108715193a1c321dbc281067208545ed81a106261bec1db8a14881b070c1e1c89d00b633943d788410e7a21945b086fb13922f6c29587cf00f20bdc3c643518386009400f887f0386009400f802906a21ea41daca9701e10d4641d885d0e62016c5b086fb13922f6c29587c900f21e1c17b8ce480f32dc447e8b950cf201e434941c38052070c1a883c30fd50d460e1823785ea33920e1c351076a00a40e18a97046d070e0148351076a1fac280849d175a31443cc802906ba1fc438c805b0ef223f425c87ed064a19f4305867b0c7e152427a85590aba148c29584d50332070a1dac029076a2c341478948876b0ed467243e58656201a1dac2f30f1a0bc402d814d0f9e095419e86790de20dd65ed889c86a300a40e5810115f6110215bc2f305e21dda014c02903fa00a444d42b18832215a109c57111e1064e2e78581057a064a105c30d18c61ae20e7cb8906d9071e3f280250b66))))) (q (q (q (ReplayFast.packedGroup 6 0x12344358745019e029c450841f09ea215c038839b0aa2147c050804902660c6409a872303a60b9c52b8106809309640538049003e01cc14d808313ad01c6024849b04820a9200ac49d031a151c444848d0e8e21ac3a2801f00fa076c20f88570506228400a839b0aa2147c050807102660c6439182df05ce026408340a18e8e033c053822f062e1c8c16f82e701321e440a68451067a30dc33c40998232040c0908a7100e901c6067807100e702844c64071819e1274024829b003e1c8c4eb833705ce055412e866d0ce203dc19e86330ca619fc1b483cd03fa026200ac48d083e215c0248283002a22840ed85470e8e21ac3a280cf0536005c2cb833901be21b424d842513a608b40388073047e0d9404c83190e460b7c1738105086605fc18984b106fa0dfc0d54099804a007c04c85ed0d8a2ac44c68277066e13941ea866c813319ec37a8098802b0e5c1cc83df093608b40388073047e005418c872305be0b9c0838121023212c200ac39f072e21ac3a280cf014e012414d80bd0f22041c0a682e7002a1c8c12e8a86817b0e7c3a3886b0e8a029c14d801f08d612c40a2801504ba0cf454386790e460cdc45d89bd0cda02f43e94015814e007c24389d70b1e263454380150bda034637a874a819f005c067404980922a0c18f831d01a210742da8863107e1ce42f6867b0dea2dc40e181ad0e962b3c56940d1802e2a6c024c04901a215842b4849d002e007c18e831f019e16d432a85ed0cc219ec37a8ac50386104c03e806710d6029443040678b1a162c03340498092034640580a50d75012600b831d063e01242e488450e8a21ac3f780c38b6a02862f6867b0dea0282024c49d1356030c5b881c3035a166c209801f039601f43f3886100922ecc2da8155071101264308048819f1fbc0528ac281871bec32f84130b6a1f9a050c1ad01332dc40e1806792421d2c5674017802e1c8c18a8067003e203c45482b3054a06fc391858f003e1d3c2c184f10132074412c879511b61f5c296859b0df6034448e4099803e28443db4067802e1c8c18a872f00ce026405082b3054a06fc2c780c3042a2bbc0e88acd1925030e2c78aef04b21f34296859b0df6223c3408949067a214427c80d081431cbc03387bd05662f7a04cc3151506019e06f80a50b9216f424880cf0d75005e00b886b00ce10744314067803e21cc052841310c1012641e8735124101062278040802f007c00b814d02b20124209806680ff106434b4067856e308c15b81d71382047c35b89c1014a1b6a024c017067605640aa8149029a007c050804908260b640e589d7046608e403e852d00fe06b45db81c30c261a6434e85ff01c2193436b855909f2019a03fc6f70c161bec306821d0ab2156c27c83a507ba03842ff86a08093028400b833b02b205540a4814d003e0c7420981cb0c0e121c2f486030d6a0f340e5804900fa0b8416f80f703ee026403f827d0336070410d818b0c95028600b833b02b205540a4814d003e0284209852d05b2072c024807d13ae0b8411980f7018606b45db81c30c26176c34e85f901c2193436b841f00cd038610e821b00320162061c233047214b437786fb0dee1be4306860b043a086c2ad8019074a01642fc8611079a07f42ed858b0a29028600b833b063a104c00f814d02b205540a481cb030a18ec0e5852d042a012403e82e105be03dc0fb807f030628a405081ad176e070c30940a1800614b437d860d043a2d4422783a5038e283204cc093035a07f437c407f80fe06b45db8cb90b4101fe37786fb018618342f0821d0032086a033c069047215d2032c0690472156c2ac837307b9005e0338451002e01945fc4067802e019419e86790de206b45db81370a5a31942cd85690ace104c19e86790c9a19ec33b82d9003e072c02482e105be03dc0fb821d04360064033819b00fa1a6446085ff0ce6030c04c85e5034604e4034833680fb211441f80e11091019e19e86790c9a012416f81f7043a086c00c82d900fe01f405082210d3217fc339806700b1088639388450f422ed441e407f867a19e4326804905be07dc10e821b0032072c33e860b063a0c7c5a8807f0ab6157c2a381c789e2071c3db88b71151071e0c6858317520b1c3d6418d9126299c444404985b20bcc02487950f1602943c84137889e14c4585406780d2019c19b40a1901e22d4454407d9126324c402406584aa005a020c5310b41005e03280410cf2005c117833c8083028400f841d0826088200bc2d900ca1144050801f083a104c0e582210cf20cf40c680170df617cc0888115026e01f44eb4017803e0194050841d0826088433c833d031a186c20f88f50ace162c12c8451035a028416c81c71366070c07b81110c4e1a941fa834f0bc61a4c33785f7066e019c09c80e7002e0102110c4510c4a044407b89b30fae075e3e687cb188226aa0c6c31f003e0b6420e841303960cd4032841f08a202840e3818d0df617cc1108110831b019408583ef01be02ec0c641c78fa61e5c4cd87c2831b019447a858b035a0c7c12e81c3158231cc5514065856e0194116831d038e047c20f823705662a44152818d1982075a11bc2370f75019600f8065063e107408f8413046e1f5c3e680a50f9508de15b823703762f2211bca911865019600f81c71406019416c841d0826072c11b89d7023e) (q (ReplayFast.packedGroup 6 0x1e5c38887a10f4a0954296805116161eb421c8048830b0054397807d0f5206142e18210830b00a400a87870f9216cc43f8185126206362268148830b005439786dd00f9029604f8ba281070d8c47488e680fb0ce406f807d0f661e6c05287b5053e020c1698b2481070bd404140c58f5a108439b87a2814b00a403e87750f2e1ecc12a852d032e19e433e86f10c16168422687ad0b921df203ec07d014a06142e1818d132e141c0628996831f10643f0418d946222120c2c0df021705444cb40a580fa029444d801510fa24b466340a5802a21f431a889a80fb00a400a872f00fa1274052810b10fe1f5412a81850fe2311444e81990a06108442c88af06ba247c26a83b90a8906161638b9b1139042e22681490f7611340a487c50f821c5408587b904e6027c1438c370bda19e45aa410b889a0524163810a814b1e4c3bf870d0f061ddc028852d04aa32ec3bc867d058e182c1d7878107ae157c3c684f30d1d01f603e85b3031a05340c282c7075e2c5c2c180df19d2036c16d407d8f1617242be85030f1900a600a80290e5e029403e87a908e61ebc0aac5c30b5200543d48a990af9029605280290e5e1e5c15e8b170f9a042e1d784210f8502963978029014a1ed43d7852d002a1ea438887a10f4a042c3d68cbb0cf21bc42d0843900a21e6415980b7052e13341ff410b8b922bcc49587a306da25ac1df40a58e5e00a40528bed057a2dec25e85c9075e1b6c2968bc6814b00a43978c89057a0ebc0528cbb0cfa182c12a82bd0b0613c42af83d710a50296014872f19120af458b888e80cf1a4c2c683a880a314b412a8cbb13b619e42b4858d11761bc414380a3014900a600a802900a2170c033833901be042c2398155151e170c239868513f505562e185a91532265a085c015005201443d480e390f2140c4cb4067933a11cc10587a880a300a40288893002a042c2cb8c971136005443e88af1989014600a887d101617144d2829e805300a40288066814b2edc2cd85a10ad2112c0524067900e1eec0338290814b1a4c143809700d5019e406801510021c7c0ac80df0a5a0954585843901c5014602887cf00a200a400a87c901be019c20b87ca80cf2fbc071847108be1f1a028c0290e5e0294497806700a232ec0a48679087222ec1fd8095118a1faa028c155082e218441e87e70e6a01420aac0df17de038c21c814997d232ea071c8af0859019e00a885d0e6220ec3f2805180a2019a052c015062a1c8c07182f30f520b7c479818f037206f2033c15915b619e445d86f112e223145db819f034e025c2f085e70752163404988c108962c2a028c31f063a094c37488e9035500a600a833901be014401481a5028a16cc00a80670e460c54400880d18722c843dd880508ce15f42968255096e13c41e78a0e80cf16cc03389f70345019e2d9818d002a038c0a2833901be019c3e487cd08ce030c580821680cf005407182d9014a1fa439c8863107e05540a4831d0676180c32281ab0cb617b4328867b0dea2edc29685a10b36019c1d5821d043e061c10041ab92e2067c0d540a58b920ce406f80a50afa030c2818885018b140c62c40299136031400a887d112600a426b889305620db466741ab92e2069c2ee41a38afa140c44e40518672037c0288723034606ac0e587ad05a62c5a0e5c351038f17242be850303830c5440341ab80a21c8c0d1801503561ea448d87ac83571c8c1638b1706a1068e18a880a80a3005419c80df00a2068c0d2c7a9174a1eb20d1c5b3002a038c0c2818d987215f42818806830b06140c688950fd21f34296825516160cf421c86791176066e5b288c4831b0ce406f85c90afa030c278850319d2036c10b8255067a19f43058629031709545f68558830b16cc00a833910ba1cc441d87c910fe21dc3f28bd50a5a0cf458586790cfa22ec378860b118a25c45b8859b012e028c0cf88790b1a01ac57988c10d9e21341d0855f0ab613cc5dc40e385e60b1c1498a051445014600a874510d621143d9887d0fa6202c45382550a5a0cf433c867d11761bc410985a10fde25c42cd88c516e20c7418f819f034e163407180970bba23041d08051011105fe2498408826f140c4ad4121853227e4563407385f601ca08fc0cf023300c44b5410f84e609d43fa41078926043a082c2c71649033e2e48581176a0b4a061c5c91752160428382d28143298c1578712802f0acc4c382a4802b007c00a8017014210744fb4017802e007c52c80a0817b27a444f40a1802e007c45440178826028400b841d017a107c4cb884f0a02221205ec9ad083e265c4c788508143104c00b841d111226b44494017802a104c20e801681330d4440d40838b8601ca03ec2bd164901ce2dd85ad14da2cec2d58517073901c628f823f0935005e4458895014a229a00ac01f002e00543a688730fe621240388317063201ca038c015003e005c3f988231152029c42488730e9a107c42d808305362a5c3db807100fa1f5c0a68bae8107005400f80170fe62124439874d101e0c7418f80c280fb096419e85eb0cf2069437881c30d95005600a841d14dd01c629680a7003e1534038814902aa2d12038c1a118de255c4ec40498b9212342be896b0b7e12bc2748234802b104c00a80a5083e2214579884e802b007c24e807d1112063400a82830672005c06f82d70f66) (ReplayFast.packedGroup 6 0x1cb40108315063a16ec2a3803b0189044e26b811280e3135c038423797ca2b8a050c4d7014108d626b86e684432e645714217939a2b8a109cca915c508466488ae2841f2b9c571420b89ae08f20fec4d705c907ee3908ae283c72e2457141d992fe2b8a0ebc92b15c5074e2768ae283a313ac57141cd8aa62b8a0e5c54f15c507262608ae2838f135c28541b989d22b8a0dac4d703b106ae2738ae2834b135c46841a3897e2b8a0cbc4d706dd064e26b8508831f135c1b6418d831a24dc00f86ad0b92282400b86c6831b284c3a3418789ee05fa0c2c3d90ab905fe3a184b90e7d0546534871e82770c146004139888e0d8a09bc2750d02197c086828506320422092c025132e24f4588411f82da0b2c4e2411586320c5c45c8362821f0964044410b8a5a2e1207fc2f901fe16b2084cb87039904160e481f081ff17442e789b1162103662ce80d90b3501065db8041035a1a4a07cc435021103b62268b7881d3273c1b140cd854204e406640e596e22e5464389210e960392065c0e9027503261fb8359032500ee0e284f5004a0d9c06580c909c6304c36484870c1e00ec073c25b03c5012607380ed08ca173c2d48049099e169c1fb40ed81ce140407140e781ce260c07140e789762cb445740e3905a209420a80f9105503460d081e0818b071427a84e30d92199c30782a103c2032c19a40c387c220da052c25b04922482050c2df00e216ea04cc1a104e6071460240918dfe039a044c153067901f62818a5c80a3007c44080150ee501262d685ab167611742998826808b0e5c1cd85428073235c4594017802a037c00b872f006600e43d480490f56068c022830b0b86246405c837a809300e400b80330e5e00543d4804506161e6417c872304ea170c48c8775029a027c01280df0e221e942018125132e1eb42788287150e1954125825d11ae108418c81fb090e1ec459586330a8e32c2022c5c3188616ac2d6853708ba1e7201cc72f0066170c37f872f0066005c01c85c31232011406f810b06720124082805100fa1c8c20b807f862a200a028c5c3117e030c29d86408093170c44840458072170c02287230dfe041408f40458b860be40da8563188616b429b80ec807300540714033929a00cc01c80c50e5d00e601980490e5d00ce0288033002e085404880450e46043c03f83150ff21c743fe880d100a2c844018159014a027c0518097062e0c6407f836316e2166c21c844b087a1a643248807176624842ff88af067a01743fd867d0072022203fc0450e46071c397404580a201fc048872f0066005c04c80d1157e011403e80a1013e1e32068c3390502037c0618ba90a06249a050c291082e1e2408a888a80fb16cc03e857d0a0e0b6a022c1b70a0612e41b782db06ba24d426a8383008a0f1a04cc07f00a20a0413c407f802e1cbc028809118ba026462e82810672037c061807f0d6d026647084170d6d0246028872f0066005c06f80e70b920244391809902b2070405083150ff21c743fe877b101a027c06840cf862a2032052c159004a0a1c32a8661158a0c6418a87f90ffa029440640a1836e140c48384bb073a117c0aa40918e5e037c2d9803301ce1724028801707d22afc03e8091019e028409b889c81430fec1fe891f0766028423b4137812a1e344038115889a30dc33c833d045e3234462831f0cba17b42f886f5022a2dc42d08b95075a2a8a067c50707d2039c2e481b7120e22bc23b891f0143036c21980a0812316cc397805101be039c2e4801707d201f40488c9a814304dc1f6407d957e27dc402883f10c61ce403e878a80a31cbc05082bd0d6201444a840a18e5e033c391815102fe047c16380a082ff17242be8b170a0e0b1c1e0415181be047c16381510b05047e18a87d8819f1cbc0198017067206d406787e7078a037c061818e819f0ce40da80df0e36033c08f83fb07fa0ecc5ec891f08ee124c1f68433080a04de17384ef040a126a08fc1b501be2f6405c40e78d0a300c154403381ce00cc04a80150f521cbc00b80df1002047c5e18787053e00543c2411f802a1f941638952806700cc073c72f002a083a019c0170e5e00543d4887f02fe200408f83150e4600cc00a814d04cd00ce00a88c50caa1984139802510ea031c15081bf0bda19ec32e861f0f520cf40738245006604dc43c411f8e5e00543d4817f100223142f686f50cf620ec398885d01be2ab41408339023e21da0bfc0150b661f941638015075e21342c08421126105562498437120205fa068c8e70632020c54385ed08a6110c06840ff84ea009437786fb0cd21a0432f833d050a097430185dd0c42061c37082dd07d603fa052c8e701062a1c2f6844b087a034203ec09f118a0c7c2f6867b0dea0cf45ca8bb3190a1d2a014c09f1189005e014872f002e170c2e4807d0eea1e5c3da818d0f5901f639780170b9201f415e83af05b6012615e8bef147d005e397818500fa00a40248197014a1ed43d7801706720554656846508ba1e7429985ab06222cac2de851f0932050417340178e26005a052c1970f2e00a43ba814d0e5e01f412a852d067a19e445d86f1119a02943cc41a3882e1eb20cbc0490e5e01f4062c2bd162e02861d782da80a3028400740498e5e061403e80df0b020af415980490f6a0494062404980521cbc03e8581057a1dd41598799029a))) (q (ReplayFast.packedGroup 6 0x232400f80f880230cf40a58023024e1914002832101122edc00880f90026022e06c858d012609f2009c1270c8a00241c6828b0a1d004601288c90b1e09d40458114800b008c002800300260044146865b0bda194437a850f176e045201fc219043600441d6803e845315dc53040cf85e2003c10486e305560ee41dd822880670db41b9872300660dbc1bb842110b222742808ab3019d0dde21c8ae886df0dbc1bb84d312850dde0d9876a82ff005c3a9403386de0db40bf80330ea606ce1648b5c82ff0dbc1b6817f06ee06cc3b54377858e2d721b9c2f11382003a1b6c36d0e490dbe0d8800e86db0bf41618aa5001d0d560c782d8836b148c29681b518cd0ab6223859884bf097c2de426986aa09a41ec837682cb0bac633414380de2dac154406f80de05940a18bcc81bb0374156436b8ac6319a165c44d05950da6283817f0d82160a165c1531615098e1658349018a098c1a34367860a319a1acc5d116710d4e0a5815b024d0d4653f824e869f0504150434d847a32b215dc095132504766438b9511fe2dc408e42a388de16a2112c4f513a907ce0e2834e83e308ec2be41ed84762a9a0f4c24107ed079e22e83f6832708ec4f5403b865600ec1a24179803e22c20bbc40f020b04144fa81050576035c282415181862372082cabd110901d612180c48087010c03a897b05760eba03ac2250209010e15d804301ae079a021c04300ea05dc0f84075820a0aec0f680d300ea0dc408c815112b2064c0f9415182a204140f680d300ea05e40f48c5282f30aec0f98178835f08ec2c0419392b206bc0c94151820a054411d822592b206bc44d41ed8576079e4ba80c501e6041415d81e7054505e620a86b682a30aec1a68bbb00e904164bb82bb02a20412021c04303e1059e120866481e305e40b3802a80831bc40788040836b099428182cd036e08940da81ec869f009450c40e7806e039a078c10d01e10cee11f85a8866f0c7c5c3831d0225041e52381068127024c60d416982d201b41a3417d82d205f4015433585822cbc35c433184ba16f2191c0c9001d00d604f803485ab09041fd400185aa00043cf42d7809220a2033c2d700cd085e16b821681b30b5c06c413785ae04da08ac2d70229042616b810880830b5c02040a585ae0292072c2d701c9024e16b8092848f0b5c123432185ae2b5a0a3c2d7028d0c4e16b862c85eb0b5c60542e785ae2a82172c2d70e950b6e16b8b8e85270b5c2ee428b85ae2d4213ec2d7171509e616b860884d30b5c198425385ae24820e4c2d70729060616b85e282e70b5c309416385ae1a6209ec2d70bd1049e16b8602823b0b5c349411385ae121a07cc2d713ad029e1c5887c811b029c59b828a806b09440d08b3718e900c605882db05ca0b9c058875d083a0c2449b81b1006200d404682f518ba130c1ce83bd076204bc07c8292811b094c2618826806302c43ae841d024624dc62e881103620c240b181730056080c1118031011a170413485ba811b20dc19587f715da20ca01ac93703620c240588313105600d40938117011a09f421b408d822e048c0938437027a06040468a7a806b0c4c058875d07de107449b8c5d016209e401a882b04fa09e41cd8397126e06c418484bd0392044c21b8541023900d62cb8034862702c4209875c8623104c41542f5897a072408984c313fe0e72173c0b105ca0b6c184893718c620ca172c0b1002a251216dc755002a1efa16cc25d08090b5e3448864856f092413bc27707390ac611f85ac845f2cbc0074065845e0192157c49d0bad060624e81808557127423b42a9893a0f2a150c49d09310a7625a8a6e852712c45374289896629ba141c4b714dd05e60bc8a6e82fb05f4537416382c629ba0b3c16714dd05a60b48a6e84fb1224537427988b629ba13bc45914dd09be22b8a6e84d7123c5374269895629ba133c49114dd097e2458a6e84bb1234537425788c629ba129c46b14dd09262348a6e8483119c537416f82de29ba0b9c17314dd08fe2328a6e847b1714537423b8baa29ba0bac5cd14dd04960ba8a6e81c7173c53740c38b9229ba05ec5d314dd01e65e8893b0afe173c03c40b98a0e161c09240798186007c0128b1100a2038c42d80bd0502175c44f832300f20d741fe88f90171038e53780c3004a2c4400f8c4c817b030c00f8025162229bc3b98c9f003e02f445440c3818620cc41785d713d2038a061c83301860124417421791761bc40868971035a070c5b88c80839f0b3461d8580836b06d457241918a4622f20c6c2bf039e27d20c3c2c9140d05fe0ed801682f706440074059832a0a9201fc03f00b217ec2fa40d184a203420a8c2cb055601d2006c00d193904660068216818b00341444075801a09aa036c00d04d100c6006823a805b003446a402b801a01d2010c4510b41003e007800d801a00843a3802d0d2e01b4018802b04be1404357402d801a008436d8031005a105420586b680770ba439140218e8e003401081db031900860068747005a00ac010817b0d8e00ec34b8151053600c406d84190d6d00ee00686af0e8e2be4010c00d0e8e24dc00f86ad0b921aac010869713d21aba010c151001a24dc00f86ad02321adc2bc87470b92061c0bf8367038a10642c086c70592254413980210b760a842a386048043054413983670af2007c00686ad0e4e) (q (ReplayFast.packedGroup 6 0x3261d78852814309fc2e5836106561ab2048c09105860e0a048c0a101220d3c35740918e4a0284048880715e206c435740a181420b2456482968143009c05a8ac9014102d6011887881431c9401380510142079c2e1822e81430c143918af10e4a009c03f80a105760482050c033002a0c5440040338ee200cc3a8409185d20a7a013c215004e1c9413f8c6c804f009c0bc400f86c2003a02cc2fd0739009e08c8027014201641b78369060608d202cc0a1023201fc06482bb00b22bc456481a507320e6c15583fa80b3046403f80270142032415d8091032e0ba439188eb0672032c4d7832500b202d418a829100650246475809107f60ff42be83b30992071c1558379148d0326050834f001d028601388eb023201fc05b800f036212f409f82b3051e028409b80c9019e032a09bc00f027e0a3c15984bd023204dc03f40a186de02844d8413f804e160205acb730ee101663c0813f0ea1009e08c807f0b86009c1fd80b5001e05a406482b300b1032606d818f02aa03220b4c11900fe170c01383fb001e065425e816905660a3c09bc137019505a61b082a505d2032e0e0872281430bf45ce407f86e6030c03f80a10b020a3c065872b03ae249a065c37301861604475816900fe0ba439187250566070406189e9031e0b6418a8c270eb102860b4872506e6030c475807f05d21c8c061858101fa005415983150eb101fe03f8723061e003a03fc38500fe0dcc1bd82c901860acc18a8759100e27a4612407f870a0dcc18880fd06f60acc08c80a10e46032c1aa807e8197030c2be82c70566071c061857d110a0b6412e837d06f20a7420480cb07f9028608c8373018602821c2c1690e490c460b48385002a0c441bd816907120b24011835586e6030c4f48354871305a400a837301861cac545438586f60b24159875902d21d741b980c30ed6075c18a80a10e450dee1b9830b81861602011c023105d05a61b980c3058609fc0b4830a86e70dcc1bd8580870709fc14a437b86e60acc16482c306f60e0c1c281d701f10e1600f877310b6063c20c80db11190e0e1b982c313d203e21bfc209001d0dee161872486ef00c405d437384760dc60bc8724842b06c400740938126319a067c0cf18cd011610a804482d305a4633436f968e319a0f5c1eb18cd0db65ab8c6686d3167c6334361954a319a09dc13b18cd03fe07f8c66869f1bcc633434d991e319a07dc0fb18cd0cc64188c66863714d4633430f9382319a136c21504d90c2e57e8c6686130d84633406d80da319a02fc05f18cd0c165108c668607262c6334207840e319a101c20318cd09861308c6685fb14dc63342f9842a150a104c20918cd0bde1878c6684cb099463341bd842a06f2113c22718cd018e0318c6685eb14fc63342f18a76319a175c2f918cd0ba61788c66836306c463342d78606319a160c2f718cd0aee1848c6684ff0bf463342799282319a125c25d051104060808c66845f252c6334205840a319a111c22318cd077e17482c1045d0476378811c826f0b8416f807113960d3c2e041078ede04dc08341b787ae13e412c8153021e19f433f860b0d7a2d7c51b85470a4616e42d48479146904de2e185d1036d041e3b5876f020e27a43b041078ede092c15c875d003e1dcc159875703be1d4c12c81070e121d7c595854716be1b7c340865f01121d440398b830eb6319c09b8c7505761d92125c5810edd079e1858c6683bf1dbc15e81df164a1dca0efc76f057a007c4bc875c8377323418c82f50496044a0dbc773003e1d72083c76f01c6041c3ae801f0ee606dc3b2823f067615f43b5834d04fe133c0f3839c836f038c0db876113d21daa0dbc1070eba007c071877308220cc43b3410781c6041c3b585ad17e20ada083c979060a319c180875701c62a9c3ac82cd0ea6041c0eb876a820f071427a807d81a218f445d8a40806701f43b288150eba041c0198752820f14043b2844d003e1dcc384875f16ea0da43ac8bc317020c7461b85ed063e19e437a80e480fb00cc3a9875d03760954633844d003e1dcc083876106ba2a5c1b48b0d00fa1d6404a852304e62ff414341078eba00cc3a981bb04aa319c28181b70976241c1ce83710a061d7400f877316ea10543b3856d020d06ee2268153067a06ec33c867f0eca1bc435e85a101da148c633807d15ca0d740c7876107ae129c20a8be080671d7412c81bb00661d920ddc153067a19e437880ed18ce11342d08523137e1a8c5a0897d11ea106c4b487230ace1d840dd8c730a02294c26a40338eba054c12c833d0cf21bc40768c67089a19fc35e801f0ee6165c0ef876106ba22bc1fe8033012a30dc4b441df86e210541eb8767094e11e42bd40798a060b5c00f807905a2266208ac4f50a920f5c1ed847d08fe09e2006c00d18cd03e644f80d9803e20ba049c32b068e0bac391408b8a5a2ff44b8403f8cb22322013c03318cd008e00a876a80272edc0454011849a1a0419e814b170e183c32f89e10342001452081df004e03e2002cb87034209340098093000a1944464831b11d20042009c24d067a2b6c5c38089034208cc11c80130dee196c14284a1137d004e0d086510c162d0c01f40058046093419e814b170e02240d08093024e044c3288645000a004c37282850bda1bd400f801081272e1c126833d0296008c0d0865b12e2) (ReplayFast.packedGroup 6 0x9543af8709008219e436b833d026a008437d865f0c1a0204086806b0bfa01441658c8d022608cc11c80e107a6156a028c0210df6197c040875f0e120434035869f0c5e1bd4352860d04aa010433c833d026a1b5c29683ef00a205740898451178608cc0ca83f5043a0e9c032405180421bec32f80810ebe1c24086806b0c8e183412a80410cf20cf436b852d07de007c4588069010a01ec10f821d033e144c05a820111ce0c54053875901862dea010c2550e121d7c0208679067a04d436b852d07de007c4588b710b42070c0d680210302072422386310da605740348085010e12142af84f30ede02d402880c313d1010645d8040815702ac19e8569163502ce09a8313010a01ec4b640118a5a111c2d086fb0c1a032c008408b84aa1e6c3da87a90a5a111c63285a10116056c0a586fb033e197c18e810d0dd902ae11888ee80fb201c39e8841113a21e412c8217122101be05b89d080030acc161800100de1e7a03ac51905f101be0bf88b0809f2d64458404b82de274201dccbf13a1009e1b88027032500e61b3813b02d209dc2d640279162009c01d82cf007225a44a48237001e0b3c4b1873d0f5e010c4bc889c808709442c4852d055a06d424140399162009c01d82cf00ea25e444e840f110a00e44e880ab17821bec32f88c513da201a01cc075059e25e444e84470b1200940b686af0072025402586ef0df6235c32f8043147a2314403404381d6010a025c447055a0d8c296810080730b3c0b68979113a03bc08f80d70f5e201c08c80390dde1b42021c0f3008e0764205854903fa2d2a01dc03b1162007c0c98724807722c4013801f1492009c01d8ae5013900ee16780270076111c458818f19e2160c278841b10a607743d1840b01ae1fec0e2838f0da100ee01d835b06e100ee458801f106a227416781af11622b940c7885901be105444581dd08161ed405f804f101a00ec09b8968807707142a484f3001e09445a181ef0da9009e01d802700860b3c4bc8027125d01260e2807c808722c400f8835009203e201dc0271162007c5e98042804f0dc40c9803b009622c400f802703ae27ac4174027804e2374458801f0b020b2416787dd0fee20bc3cf857d003e14040c78825082a04dc53a882a804f22c400f82d1004e1614281882e809700ec458801f008727ac414403b8b2e0abc167803b1812165c157803b00861c8c025806e80eb0b3c4a4406f92d2077c43c4043916200ec3988597055e0b3c2c4806f12d2003c29680430f52094443c81e3066a120c17f81b501da2742021c04306562002037c03b182a00ec2cb82af00970b3c43c81e3129200ec3d488b1109a063c20a8875081602fc06b8137100100ee2cb82af004e0b3c458804b0b0601bc387894913da1ebc39e8841100e01d44b48187067e0d0401d4075838a15242b782cf0b0613c42c480750b6e11e42048405017e0d9430281f280eb1c1c3808667023a07cc4e880bf172d01be2cb82af059e160c2788027045222c403787af0286214c0e38409080a0f5c10980d503a606e4403810b065601b43918165068a0314102807480df009c16788b10b12078c0c7840508f201bc40982a90e02291c378866517822742025c597055e009c458804b059e22c42c482290b3a22c437786fd143a1054572805f83f6214a025c2cf0b121eac44281e3022a204c38087050de2182c0f5852d178227445f180b302da03d43688439115e017c02541eb8b1216644da81eb06ba213a08ac2cf03c613d42a4856f0e6a1624108849f0b321bbc37b88d70c1604542ab42118e6a20f4295852504f606d45e089d101662bd20dac4f50a9215bc37786f711ae182c08a855c804f0b3c4588589008608442b78549045208ac29686d10dde1bf450e85b708f2306401388850e4605940da422b8b12166410882cf0dee182c4da81dd019108a621c844d042b19944e841eb887211341fc81e7816627420a3c1470679039633d86f5063a0c7c07241b185ae27420d4c2d513a1041620a810481c7038c46e41a5848227420cac56b0ace271c143406784b22b6c33c88bb0de208ac5b88b9300cd059e0b389d0831b0c24345417984a214b4491411d917604720a9c1530a99049609289d082d309241b64155801a2742057c1a9000e02ba09fc23d067504de139862a82430f5c16d40cf88421daa009c3210025032e1198c6e817709cc050c8dd100d027620d8852800b068412682850cb617b42f7867b000a0792048c4470272020c37d809d0d02197c08488c880ff027c4b240518ec200544264033883a1daa018c72b038a08a2013cb030656200a007c00f150a1c9400788eb0062009c00780fd002a1dc40f3822f0ed500c62cb807f004e003c07e8015012200c402888eb0065014600a88eb0ed5003e0138091001e0acc161805110520b24065847b0f0e07ac14f4051804e003c16482c306ee0242007c091004e003c05080bb00a2048406780ca8243009c13f83610d72048420e807e8243028401380bb00a21c9413c876a817702840078091004e172c065812101760ddc3b240bb8122009c00a8b05017504860488027019f2c6405d40cb8fee200400a87588143003c013807f0142200420d87fb1292201a050c02700fe02844a4818d19dd0286013807f10f2103c4f68884801f028439182e9001d028605083150e49)))) (q (q (ReplayFast.packedGroup 6 0xacc02d888504e2226c00f876b0b02011403d889d089a04c202dc89b0566007c02d876b082e01ec2c04069808a23aa02dc6af11360acc011843b0366103c07e4001867204fc05a8001113a03ac07d806880030ce403780010e4603140bd829880030ce409f80b500de06a42c780b10a5a00043d7824d027e276c3b5400183b60ce409f806f00b60a5c000889a827f0ce4037813f058a016c14b413f91360a040fc8723067201bc16480b1052e0c54403843b037902c6007889a80df02c403780b4807716ac2d68b3b05fa00ea09bc0d5017a0b8209ac30f0d5d04c60a4889c80b30cb4197829280370bac00d836b167a0162097c06f052902ae0558408825b1bec32f8028825701441fd4129817a0b8a091c0fb0b59047e203847916de02aa03acb3b00ea16aa08dc12f13a1046609589d0822f04b44e8411585ee2742089c15f13a1043e0b089d0821b04a44e8410b822e2742084c12313a1041e0b889d0820705ac4e8410182da274207dc47313a103e617d89d081e70bb44e840eb861a2742070c30713a1037617f89d0816302c44e8406380c62742066c47113a1030e08d89d0817b040c4e840af8b8222c2056c5bd1161022e2dd88b08103099c458407f82ea22c203dc0c3116101e60e588b080e712544584067892e22c202ac1cd116101162e188b08073172c458402f817a00e2013c56f0449007600e802680470c2c0134001858e0002010c151004d0076168830a802f28dc1d1401392e217b433d831d0dea196c32882730012095410f8657063e01ec0098312800709cc012828113ba000a00ac27500121a0432f81bb050e0a1430a8637003a02ba006c31f035a2e4c5b882e504f90026016889b001a008400f88b1002a03f409f8009008a005c11f81a10046196c2f78b230646214a011c01f1162005c010800d047a005407e813f0012011411f8c75012a0fe44c2839d0a2e2caa010c159003e22c40068009002e257c33c88bb0342005407e802108e6008c2e189a311921c8a011c89b02b2007c458800d0012005c4af867b0c7e09340d085eb012a005407e802108e6008c2e18b23133e215a011c00d003e22c400a80fd004211cc00b8009049a06840ac85eb012a132a010c01f1162005c006800913a2027c0a9400d805a0084006801f1162005c39e884100cd003600a80fd003e22c4010872f018615f400b81db0046003412f802f19aa071c0d585ba805f007c458872f01861472011c01f1162008439780c3002a03f412f835f001b008c397801f1162005c12c8095001a030c0ac8adb0a9a2a1c33c872300fe0552006c01f002a03f404a88b1002e00bc0d0805511ce1c8c00689d111fa19e44a78c3680ab005407e85ed0cf62da447e81e913a100be19c80df0502007c458801703b6005407e858105a615f42788259012a0a3462285eb0cb627440a281590bde0904125828903c2099c0df80dc8043008444e4023802a0ff407e4021914e007c00a80fd00420d7442c842113ee13242be4021802a03f41fe8021003e22c400b88a704b2076c00a80fd01be02540118859064a27a428089f702b22da42a685eb0cfa2b940cc860b09ea065c26a8523063615642a383ec8047005407e842104ae09bc1c34021802a0fdc07e4009802a03f406f80210012117400f88b1002e00bc198834d13a2008c391402f85e2002422e8281067201a417b802e8043002422e801f11621dbc4d8810705d61ccc3ac400980120e7417a846f0b52007c45885c30e5d002601080090e46274417e801f116204fc02a876f0ed6170c1f7833900f227a43a981b70ec1015600f88b1002e008e12c859480430bac00d839d05fa0dac00f88b10b862efa00dc46f06d9002619880fb00b1001e11e88b0800703f44b4800904e6007c45880150672000c33c88bb0102290414280410836001c01080230ec2170c4f4400781fa106c4b4801f1162001c2e1801b125227a43d1401b948602e44294007803625a2001c0fd12d200241398315063a0c7c00188bb01e632340894003803e22c4391896904e603f412a8b4113a201cc12a80fd12d2002419e831d04e60c7c646811301e617b437a80130cb6194436b8015067200840018007034e068400dc08b03ba2272003c273063a0c7c646811301e6196c328865d0d4e09545a0833d027a049c2fd80eb0c8a143c00380ad00aa006c1fa84a507ce091c29380e10a26156a003c1270c8a143c07c828b07220802001c31d063e044c30b827304aa2d0401280150006001c0cf80f90312103c06640f984360864297828a81e702040868bdd050903ae1398025088a0b9c25185270ab6144c28880e10c96193c37085ed07e1002600f88b1108a03ac33c831500121c8a075c0150ebe22ec52087a103ba2102004c27304aa2d044e88393071a002418e8c8d067a0d4c2fd8645040201cc42384470a5a16844b780e080e7170c03940d78212207206ac2c113a1032e296867b0db2039419e831d06ae156a062c2f313a102de087811d0cf102ce10282de8157097445840a79136021e6068026810b02142d980271135021645882630b96226a035c09f18e901a644d89b101f1019609889d080c31624030405188be2742010c7710e12007c45882550a5a01440d0801101561dbc01080c30df6197c3068b3518de16ec1198547016501463a987710a5a) (q (ReplayFast.packedGroup 6 0x43f580090ed6001c44e88410e7a0afc16888070f5e085c33c8337001a1bec32f8332801700cc00c83fb105e002c083810f0056008c1a18bc9103a06c4003889d00021fac04a810911ce1abc2f682030dea06441134019905e002c083810f0056008c1a18bc9006e2072005c89b000e227400087eb1792207400c882f0362003c420873d010e1dac005809511ce020c32e85ed0872112c21e86f506560cbc1968b71100e094c15c803b031a1ebc026811a801700cc41781b100860fec019882f010e1dac003889d00021fac5e4881d04ea00642c481b1001e210439e843900a20d8c041803f06560e7437786fb0df2025c05188070a1a19a432f86bd065e0cb401d87af033a016400583db02ae0b7421585de805f30644424023913600bc40e882f00320f940d882b9004500de01981b1000e227400087eb08720144066810d007e0e740cc8207044500be417802f020e043c01580330362081417180c302160fea017c89b005e207400c882f036203041f2402f905e06c41a586af00da08240944019905e006401c889a8033226c4178019020e043c015822d036201b41a381010ed6001c44e80010fd600bc40e800f10821cf415c82cd100e1ebc03a80370106239c225843d0cb617b42f786f5065210845b8885304a61cac0e280e6806f20bc0d88019020e043c03683470572201c003889d00021fac017881d0202003c16680750f5e00cc015822d0ed6210439e809512aa028c04b8363007e1bec37c819d1826197c2fe832905260f6c12d8053141a0eb402e4019913601143b58007113a00043f5802f103a20bc0d8800f10821cf4060880706960914132806d0f5e01d40998055012a020c473844b087a197432d85ed0bde1bd41938b7104a6058c01b80530bfe079400c805c80ab20bc0d8834b04ca1ebc036802f103a00cc003889d00021fac021808b015a01cc0338141073a221408b8079018e10e407481f2808b029c417402f805e20ba019c045105e226c00788790066001c44e800f10f2111c08082cf00aa20742078885000e227400087eb01060cac04a8a4b100d0156167810103620d1403680bd06fe0b8a022c82f1136003c43c8033007206c408082cf069100ee13282b5068900be0d88134801f226c007807b04760362007c89b005e2074007882f00021fac004876b062a0282007c81d036204940608807001e0694144834b00da0cac040400f90f206c409280c1100e003c1a582cf00da1dac209888504d60cac056402f913600043f580d5005e002400f876b02ce00ec40382bf0116161416f82a500e2074201dc02f00021fac14d80090ed6001c44e88410e7a03f404580ad0a8e020401d81db04b201f410b86d7063e0c74189835700ee157401581fd00a900ee00e87ae805f20bc06a8125069604dc036401b815a0d2c040806c800f00bc417889b003e011400087eb00121dac050802f105e226c00d80010fd609cc003803b00c5001e017882f000e006c12a801f008a00043f580090ed6022433c88bb141223bc3d7403b803e011407c85ab16760be428b808a800f00043f5802f105e007c004876b1136038c4038273000e15f4278801b003a290c13687af04aa23bc62b865b0bde194406881bf03460adc2d4852305f2086c1d881f7050603c402a8242803700bc417801f00021fac004876b1136011446e880700c600ec44d805700ca21e4017882f003e011400d4065805e20bc00f804500021fac004876b00ca1ebc05c809c80cb00043f580090ed6096405d8b4080af226c017882f00021fac004876b0042201c02b8063862a207202bc02f105e007c44d804500021fac004876b004a0bac1b580ff16760bf413b403b822a00bc417801f1136011401d402f805e174444d404983061aba01ac05502f900be0178359113500be44d8057006a1ebc017889b00ca1dac03a80630092038203ac7af03fa1cac62440638f5e1dac01988790246012600087eb00d6108432d88530bde018c39540359136015c3d7802f11360944032876b00021fac52180750562038401a804880eb00043f582730f5e1dac43c8c5f011a214c39581fd14a900be032876b06ce00ba032c9eb1135018e0e280d0805f018c09d82f5073a2cf4017841d10f1018e44d80870ed6226c03185ab01c204ec032804990a62a9c403872b00021fac2be868509e201243d7406580021fac09d803516721eba031c063073a0194151887880cb018c1ce85a90492226c4f5803280c7018c40380650b560bbc195881c80cb16a421880ac80c72a9c44d40018002226a021c0cd00c60192011c349021e01b41a3400f868e0d24130817c8003000441782c3035e000441782c3016203740978001105e0b0c43c804f0046227403a87af001e14b4000882f05861cf42c48043055a017e37b860b02f2017a058c023113a003c03a87af04a214b4000882f058603b437b860b02f2214c0fd84f50ab215240274075800220bc16180870ed606bc034c4210191016e1eb83508047000441785d1060201d400740018162000400f889b00461dac0a68255067a19e4378805b008a01ec076889c80b7007c00080b11136008c3b5805b100e0c54391820d029a095419e867d0c1615f4278818b0a8e022a011c0b11136007c00082c9004601a4037c255113a03b437d86810111016e44d80010162) (ReplayFast.packedGroup 5 0x226c15e852d002a1bdc30583af10a626d41078582801b226c006800f00161ebc003889d000a000c15c801518fe017a007c00d113607b4001400d81b20016002800d1136000c15a804e801b226c007887900021fac41780090ed6079c001800d0009003e002800f000610740bb876a800b226c002882f000600e455340059136004443c80010fd600243b581e70f5e002c126800f0006001c44e82bf0b0614b409584f1000a15a413882a7160e034c2a382a1015d004600580010fd6290c3d7800f0006001c44e8447083a00fc3b5881d11360afc0088725020203cc01c8348801f226c001800f002701fc553400f800600043f5882f00121dac44d807b11b9000e0098007113a000c2c4880700160364007889b059a005437786fd044215244098b0308f200ba007c001001e1faa009c003100e002c00981a500021fac00a86fb0cbe066a009c0010fd6004c3b5800b0006201c1398879156217b437a8015800e0dd2009c0030016004c06c808500060364079881d100e0cac001401380021fac403800f84e6001c44e80610f5d000e40380010fd6002c001876b001220bc009889b00722ce4003889d00021fac3b5889b0a5a1ebc521807504a2016c00740138ed6002c00980010fd60024417889b00fe2ce2009c89b00021fac3d78a410cb617bc5218009105e01fc0f8825109e2093c007c0990e56214a001c8070006226c053882f00021fac003889d0016210439e852d04aa004c52182d1173e160c42984f10241000e0b380df100e00043f5800b008a000c0078095118a17b444d8007113a210439e807b04aa0c7c04585470195000e43c80010fd6201c003889d10821cf4020889b0cc6000a007c04510f2201c44d804b01be00043f58007113a002c420873d00f614b412a80130082290c33c86d705a2271419e831d0b0a214c18f84f1002d003654b89268017226c00087eb001600243b58019001a21e40f3812b002a00043f5800b001208543b5400d800e227400c881d00021fac0068145001600243b5800f10821cf4223841b027200fc42986fb03321a0418c833d012209140fa87ae803300043f5800b00121dac0068103022600ac06a80b2801b00043f5800b00121dac00681e702562f2440e80190b0603bc07a89e5002a0fe408c838103a90056003889d103a163c00087eb04ea0fbc005800f10821cf421c80cd06c6020c01f839d0dde1bec28686690d02005418c8c8d01ae0c5c0ce8127011e19140ff401980021fac00580090ed60afc0e0400d80021fac00580090ed6003c003889d10821cf407e8447001a2f2440e841b0106214c04a80f50632011c04887ae801b))) (q (q (ReplayFast.packedGroup 4 0x460028853001f033c006c0870017210400087eb000e227400180050f5e20bc39e80b6800b001400f882f113607b444d800b001a0014403800300021fac00e8015025a1daa006c00b100e001406c8265113608ec16680928017201c3d7800b1136001406c8007113a000c00087eb004a210439e823b023a021c33186c30e021dac39581f3004e02fc0638365023e2212005c89b0f5e31244298001000a201c06c8007113a16243f5800310821cf452d811d010e21e4346876b005200f42f684190dea22143688c8716e22e5406d843902e60d9413483f6800b226c002807b0016073c417400b80021fac0048716800b226c00580130009002e44d80010fd6001403f87af0006001c44e88410e7a047436b800b0a5a094404585470ab213c40f8400b8f5e000c00087eb0e7a2104003889d023a198c403800500fe021c3b5800b0e5607cc05f80c701562212005c007113a00043f58003100e0014043876b005217b437a8b71172a210464381730d9a058c3d7873d023a1b5c4298c4903e2071c005881d064e0ca424280a5030a04f2005c07f02ca022c01a801a800b20bc002889b00021fac00480210ed5001641787af000600043f58007113a210439e880704b2039408e85ed0cf223fc18e81468007003c00681db000a000c003889d0016) (ReplayFast.packedGroup 2 0x2a4024806f0bb1002e44d800f10a6000c003889d00021fac002801117821bec2f9865f00161ebc226800d0ed6053c04f802900d60444041880701ee207415c8165054a07ec10582e2801f003c00240119136002c01c8011154e002c3d78003000a00043f5880704e6021c3b580750052105c32a80311109)) (q (ReplayFast.packedGroup 1 0x243b5800b05a20ebc002800b10a600043f5882f00121dac0018105100d000e00087eb0016076c0028007113a000c420873d01ca17b446289710136) (ReplayFast.packedGroup 0 0xb400080050016000c3b5889b059a01a2001c0a70003226c00087eb105e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h31 h44 h50 h56 h58 h60 h64 h66 h73 h113
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u120 := (R u56 Z2859 56)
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
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4041,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1049 u5 5),(R (R Z2169 u108 108) u122 122),Z3382⟩,⟨⟨(R u7 Z339 7),Z4139,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1288,Z2394,Z3619⟩,⟨(R Z625 u5 5),Z1539,Z2687,Z3882⟩,⟨Z809,Z1860,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3968⟩⟩,⟨⟨⟨Z88,Z4063,Z88,Z88⟩,Z1109,(R u44 Z2241 44),Z3443⟩,⟨⟨Z453,(R Z4159 u60 60),Z453,Z453⟩,(R Z1365 u28 28),(R u44 Z2448 44),Z3696⟩,⟨Z688,(R u31 Z1560 31),(R u113 (R u101 Z2745 101) 113),Z3907⟩,⟨Z875,(R u37 Z1907 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3985⟩⟩,⟨⟨⟨Z164,(R Z4091 u50 50),Z164,Z164⟩,(R u71 Z1174 71),Z2336,Z3512⟩,⟨Z494,Z1432,(R u121 (R u113 Z2529 113) 121),Z3784⟩,⟨(R u71 Z746 71),Z1648,(R Z2800 u120 120),Z3929⟩,⟨Z919,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4003⟩⟩,⟨⟨⟨Z288,Z4116,Z288,Z288⟩,Z1210,Z2365,Z3572⟩,⟨(R u44 Z550 44),(R (R (R Z1496 u89 89) u95 95) u125 125),(R Z2618 u49 49),Z3833⟩,⟨Z787,(R (R Z1761 u66 66) u97 97),(R u57 Z2919 57),Z3948⟩,⟨(R Z992 u28 28),Z2055,Z3322,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4045,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1054,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3390⟩,⟨⟨Z360,(R Z4144 u60 60),Z360,Z360⟩,(R (R Z1312 u28 28) u58 58),Z2409,Z3645⟩,⟨(R (R Z651 u69 69) u73 73),Z1543,(R Z2694 u120 120),Z3895⟩,⟨(R u1 Z823 1),(R Z1869 u108 108),(R u57 Z3106 57),Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4070,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1127,(R u37 Z2285 37),Z3456⟩,⟨⟨Z457,(R Z4166 u60 60),Z457,Z457⟩,(R (R Z1391 u89 89) u123 123),Z2464,Z3715⟩,⟨Z693,(R u31 Z1565 31),Z2762,Z3915⟩,⟨(R Z887 u50 50),(R u37 Z1913 37),(R (R Z3205 u122 122) u125 125),Z3990⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4101,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u56 Z1189 56),Z2342,Z3524⟩,⟨Z509,Z1436,(R u113 Z2570 113),Z3792⟩,⟨Z764,(R Z1655 u95 95),(R u56 Z2811 56),Z3935⟩,⟨Z943,(R u101 (R u71 Z1997 71) 101),Z3296,Z4008⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4122,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1222,Z2369,Z3589⟩,⟨Z573,Z1527,Z2626,Z3861⟩,⟨Z794,Z1787,(R u57 Z2925 57),Z3953⟩,⟨Z1000,(R u57 Z2074 57),Z3328,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4050,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1067,(R u44 Z2225 44),Z3405⟩,⟨⟨(R u1 Z395 1),Z4148,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1331,Z2418,Z3663⟩,⟨(R Z675 u30 30),Z1547,(R u37 Z2714 37),Z3899⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1876 37),(R u57 Z3116 57),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4074,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1139 7),(R u101 Z2304 101),Z3472⟩,⟨Z478,Z1423,(R Z2483 u108 108),Z3746⟩,⟨Z704,(R u31 Z1571 31),Z2773,Z3921⟩,⟨Z895,(R u101 Z1934 101),(R (R Z3209 u122 122) u125 125),Z3994⟩⟩,⟨⟨⟨Z263,Z4107,Z263,Z263⟩,(R u56 Z1195 56),Z2348,Z3531⟩,⟨Z519,Z1440,Z2580,Z3823⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),Z2847,Z3939⟩,⟨Z954,(R u56 Z2023 56),Z3303,Z4012⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4129,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1234 u120 120),Z2373,Z3611⟩,⟨(R Z596 u108 108),Z1531,Z2647,Z3874⟩,⟨Z798,Z1818,(R u57 Z3011 57),Z3958⟩,⟨Z1020,Z2124,Z3337,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4057,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1097 u30 30),(R u44 Z2232 44),Z3427⟩,⟨⟨Z444,(R Z4153 u50 50),Z444,Z444⟩,(R (R Z1339 u89 89) u122 122),Z2430,Z3670⟩,⟨Z681,(R u31 Z1556 31),(R u113 (R u101 Z2732 101) 113),Z3903⟩,⟨Z864,(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64),Z3981⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,(R u31 (R u7 Z1149 7) 31),Z2329,Z3501⟩,⟨(R (R Z487 u66 66) u73 73),Z1427,(R u121 (R u113 Z2516 113) 121),Z3756⟩,⟨(R u31 (R u7 Z722 7) 31),Z1606,Z2796,Z3925⟩,⟨Z905,(R u101 Z1939 101),(R (R Z3258 u123 123) u125 125),Z3999⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4112,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u56 Z1200 56),Z2358,Z3566⟩,⟨Z538,Z1447,Z2612,Z3828⟩,⟨Z777,Z1749,(R (R u56 Z2881 56) u64 64),Z3943⟩,⟨Z969,(R u56 Z2030 56),Z3317,Z4017⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4134 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1245 57),Z2382,Z3615⟩,⟨Z605,Z1535,(R u56 Z2666 56),Z3878⟩,⟨Z802,Z1847,(R u57 Z3015 57),Z3962⟩,⟨Z1025,(R (R Z2165 u105 105) u108 108),Z3372,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4042,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1050,Z2170,Z3384⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1309 u28 28) u30 30),Z2401,Z3620⟩,⟨Z628,Z1540,Z2688,Z3883⟩,⟨Z811,(R Z1865 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4064,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1123,(R (R u44 Z2248 44) u60 60),Z3445⟩,⟨⟨Z454,Z4160,Z454,Z454⟩,(R (R Z1388 u89 89) u95 95),Z2450,Z3708⟩,⟨Z689,(R u31 Z1562 31),Z2753,Z3908⟩,⟨Z876,(R u37 Z1908 37),Z3198,Z3987⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,(R Z1177 u95 95),Z2339,Z3515⟩,⟨Z496,Z1433,(R u121 (R u113 Z2532 113) 121),Z3786⟩,⟨(R u71 Z749 71),Z1652,(R Z2802 u120 120),Z3930⟩,⟨Z924,(R u37 (R u7 Z1973 7) 37),Z3291,Z4005⟩⟩,⟨⟨⟨Z293,Z4118,Z293,Z293⟩,Z1213,Z2366,Z3574⟩,⟨(R u44 Z561 44),(R (R Z1497 u95 95) u125 125),Z2619,Z3841⟩,⟨Z788,(R (R Z1763 u66 66) u97 97),(R u57 Z2921 57),Z3949⟩,⟨(R Z995 u28 28),(R Z2061 u120 120),Z3324,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4047 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3395⟩,⟨⟨(R u71 Z367 71),Z4145,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1313 u30 30) u58 58),Z2411,Z3651⟩,⟨Z652,Z1544,(R Z2696 u120 120),Z3896⟩,⟨(R Z833 u49 49),(R Z1870 u108 108),(R u57 Z3110 57),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1128,(R u37 Z2291 37),Z3458⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,(R (R Z1392 u95 95) u123 123),Z2471,Z3727⟩,⟨Z700,(R u31 Z1566 31),(R u56 Z2767 56),Z3916⟩,⟨Z891,(R u37 Z1914 37),(R (R Z3206 u122 122) u125 125),Z3991⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4103,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u56 Z1191 56),Z2343,Z3527⟩,⟨Z512,Z1437,(R u113 Z2573 113),Z3801⟩,⟨Z768,(R Z1656 u95 95),(R u56 Z2813 56),Z3936⟩,⟨Z944,(R u101 (R u71 Z1999 71) 101),Z3297,Z4009⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4126 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1225,Z2370,Z3608⟩,⟨Z574,Z1528,Z2627,Z3866⟩,⟨Z795,Z1799,(R u57 Z2928 57),(R Z3954 u50 50)⟩,⟨Z1017,(R u57 Z2076 57),Z3331,(R Z4028 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4053,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1072 u69 69),(R u44 Z2227 44),Z3408⟩,⟨⟨Z410,(R Z4150 u60 60),Z410,Z410⟩,(R (R Z1336 u89 89) u122 122),Z2420,Z3665⟩,⟨(R Z677 u30 30),Z1552,(R u37 Z2716 37),Z3900⟩,⟨(R u65 Z849 65),(R u37 Z1883 37),(R u57 Z3117 57),Z3978⟩⟩,⟨⟨⟨Z141,(R Z4076 u60 60),Z141,Z141⟩,(R u31 (R u7 Z1143 7) 31),(R u101 Z2311 101),Z3477⟩,⟨Z479,Z1424,(R Z2484 u108 108),Z3750⟩,⟨Z705,(R u31 Z1572 31),Z2784,Z3922⟩,⟨Z899,(R u101 Z1936 101),Z3211,(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z264,(R Z4108 u50 50),Z264,Z264⟩,Z1196,Z2349,Z3534⟩,⟨Z525,Z1441,Z2583,Z3824⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),Z2850,Z3940⟩,⟨Z958,(R u56 Z2025 56),Z3306,(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4130,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1239 57),Z2374,Z3612⟩,⟨(R Z597 u108 108),Z1532,(R u56 Z2653 56),Z3875⟩,⟨Z799,Z1830,(R u57 Z3012 57),Z3959⟩,⟨Z1021,(R u44 Z2130 44),Z3339,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4058,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1098 u30 30),(R u44 Z2234 44),Z3433⟩,⟨⟨Z446,(R (R Z4155 u50 50) u60 60),Z446,Z446⟩,Z1341,Z2432,Z3689⟩,⟨Z682,(R u31 Z1557 31),(R u101 Z2736 101),Z3904⟩,⟨Z865,(R u101 Z1901 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3982⟩⟩,⟨⟨⟨Z160,Z4085,Z160,Z160⟩,(R u71 Z1165 71),Z2330,Z3508⟩,⟨(R (R Z488 u66 66) u73 73),Z1428,(R u121 (R u113 Z2519 113) 121),Z3757⟩,⟨(R u71 Z736 71),(R u31 Z1614 31),Z2797,Z3926⟩,⟨Z908,(R u101 Z1940 101),(R (R (R Z3259 u95 95) u123 123) u125 125),Z4000⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4113,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u56 Z1201 56),Z2359,Z3568⟩,⟨(R Z540 u73 73),(R u31 Z1461 31),(R Z2615 u49 49),Z3829⟩,⟨Z778,Z1750,(R (R u56 Z2883 56) u64 64),Z3944⟩,⟨Z970,(R u56 Z2031 56),Z3318,Z4018⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4135,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1248 57),Z2385,Z3616⟩,⟨Z609,Z1536,Z2675,Z3879⟩,⟨Z803,Z1848,(R Z3024 u60 60),Z3963⟩,⟨Z1028,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3373,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4043,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1051,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3385⟩,⟨⟨(R u7 Z342 7),(R Z4141 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2404,Z3641⟩,⟨Z635,Z1541,Z2689,Z3884⟩,⟨(R u1 Z814 1),(R Z1866 u108 108),(R (R Z3103 u108 108) u123 123),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4067,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1124,Z2276,Z3452⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,(R (R (R Z1389 u89 89) u95 95) u123 123),(R u44 Z2453 44),Z3710⟩,⟨Z690,(R u31 Z1563 31),(R u56 Z2755 56),Z3910⟩,⟨Z878,(R u37 Z1909 37),Z3200,Z3988⟩⟩,⟨⟨⟨Z186,(R Z4097 u60 60),Z186,Z186⟩,Z1182,Z2340,Z3519⟩,⟨Z499,Z1434,(R u113 (R Z2537 u97 97) 113),Z3787⟩,⟨Z758,(R Z1653 u95 95),(R Z2803 u120 120),(R Z3933 u60 60)⟩,⟨Z926,(R u37 (R u7 Z1974 7) 37),Z3293,Z4006⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4120 u50 50),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1219,Z2367,Z3577⟩,⟨(R u44 Z564 44),(R (R Z1498 u89 89) u125 125),(R Z2620 u49 49),Z3853⟩,⟨Z790,Z1765,(R u57 Z2922 57),Z3951⟩,⟨(R Z996 u28 28),(R u57 Z2067 57),Z3325,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1060,(R (R Z2222 u105 105) u123 123),Z3397⟩,⟨⟨(R u71 Z368 71),Z4146,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2414,Z3653⟩,⟨Z656,Z1545,Z2700,Z3897⟩,⟨(R u65 Z840 65),(R u37 Z1874 37),(R u57 Z3111 57),(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4072,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1129,(R u37 Z2294 37),Z3469⟩,⟨Z460,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2475,Z3733⟩,⟨Z701,(R u31 Z1568 31),(R u56 Z2768 56),Z3919⟩,⟨Z892,(R u37 Z1915 37),(R (R Z3207 u122 122) u125 125),Z3992⟩⟩,⟨⟨⟨Z247,Z4105,Z247,Z247⟩,Z1193,Z2345,Z3528⟩,⟨Z515,Z1438,(R u113 Z2577 113),Z3820⟩,⟨Z770,(R Z1657 u95 95),Z2832,Z3937⟩,⟨Z945,(R u101 (R u71 Z2000 71) 101),Z3300,Z4010⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4127 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1230 u120 120),Z2371,Z3609⟩,⟨(R Z594 u108 108),Z1529,Z2630,Z3868⟩,⟨Z796,(R Z1814 u97 97),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3955⟩,⟨Z1018,(R u57 Z2083 57),Z3333,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4054,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u44 Z2228 44),Z3415⟩,⟨⟨Z440,Z4151,Z440,Z440⟩,(R (R Z1337 u89 89) u122 122),Z2424,Z3666⟩,⟨(R Z678 u30 30),(R u31 Z1554 31),(R Z2722 u49 49),Z3901⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 (R Z1888 u5 5) 37),(R u57 Z3124 57),Z3979⟩⟩,⟨⟨⟨Z155,Z4077,Z155,Z155⟩,(R u31 (R u7 Z1146 7) 31),(R u101 Z2317 101),Z3488⟩,⟨Z482,Z1425,(R Z2486 u108 108),Z3754⟩,⟨(R u31 (R u7 Z713 7) 31),(R u31 Z1577 31),Z2786,Z3923⟩,⟨Z901,(R u101 Z1937 101),(R u31 Z3230 31),Z3997⟩⟩,⟨⟨⟨Z266,Z4109,Z266,Z266⟩,(R u56 Z1197 56),Z2351,Z3563⟩,⟨Z526,Z1445,(R Z2593 u122 122),Z3826⟩,⟨Z775,Z1712,(R Z2855 u120 120),Z3941⟩,⟨Z961,(R u56 Z2027 56),Z3309,Z4015⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4132,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1242 57),Z2375,Z3613⟩,⟨(R Z598 u108 108),Z1533,(R u56 Z2654 56),Z3876⟩,⟨Z800,(R u44 Z1833 44),(R u57 Z3013 57),Z3960⟩,⟨Z1022,(R Z2142 u58 58),Z3352,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4059 u50 50),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1100 u30 30),(R u44 Z2236 44),Z3434⟩,⟨⟨Z450,(R Z4156 u50 50),Z450,Z450⟩,(R u31 Z1358 31),Z2435,Z3690⟩,⟨Z683,(R u31 Z1558 31),(R u113 (R u101 Z2738 101) 113),Z3905⟩,⟨Z866,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3983⟩⟩,⟨⟨⟨Z161,Z4087,Z161,Z161⟩,(R u71 Z1167 71),Z2332,Z3509⟩,⟨(R (R Z490 u66 66) u73 73),Z1429,(R u121 (R u113 Z2523 113) 121),Z3762⟩,⟨(R u71 Z740 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2798,(R Z3927 u50 50)⟩,⟨(R Z913 u66 66),(R u101 Z1941 101),(R (R (R Z3260 u95 95) u123 123) u125 125),Z4001⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4114,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u56 Z1202 56),Z2361,Z3569⟩,⟨(R Z541 u73 73),(R Z1472 u30 30),(R Z2616 u49 49),Z3830⟩,⟨Z780,Z1752,(R (R u56 Z2884 56) u64 64),Z3945⟩,⟨Z982,Z2033,Z3319,Z4019⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4137 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1250 57),Z2388,Z3617⟩,⟨Z618,Z1537,Z2681,Z3880⟩,⟨Z804,Z1850,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3964⟩,⟨Z1032,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3375,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4044 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1053,(R (R Z2218 u105 105) u108 108),Z3386⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2407,Z3644⟩,⟨(R (R Z647 u69 69) u73 73),Z1542,Z2693,Z3886⟩,⟨(R u1 Z817 1),(R Z1868 u108 108),(R (R Z3104 u108 108) u122 122),Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4069,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1126,(R u37 Z2278 37),Z3454⟩,⟨⟨Z456,(R Z4165 u60 60),Z456,Z456⟩,(R (R (R Z1390 u89 89) u95 95) u123 123),(R Z2459 u64 64),Z3713⟩,⟨Z691,(R u31 Z1564 31),(R u56 Z2757 56),Z3913⟩,⟨Z881,(R u37 Z1912 37),Z3204,Z3989⟩⟩,⟨⟨⟨Z187,Z4099,Z187,Z187⟩,Z1184,Z2341,Z3521⟩,⟨Z503,Z1435,(R u113 Z2568 113),Z3789⟩,⟨Z761,(R Z1654 u95 95),Z2806,(R Z3934 u60 60)⟩,⟨Z938,(R u101 (R u71 Z1988 71) 101),Z3294,Z4007⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4121 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1220,Z2368,Z3579⟩,⟨(R Z567 u28 28),(R (R (R Z1499 u89 89) u95 95) u125 125),(R u113 Z2621 113),Z3854⟩,⟨Z791,Z1773,(R u57 Z2924 57),Z3952⟩,⟨Z999,(R u57 Z2070 57),Z3327,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4049,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1064,(R u44 Z2224 44),Z3401⟩,⟨⟨(R u1 Z392 1),(R Z4147 u50 50),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1326,Z2415,Z3661⟩,⟨(R Z673 u30 30),Z1546,(R u37 Z2710 37),Z3898⟩,⟨(R u65 Z843 65),(R u37 Z1875 37),(R u57 Z3112 57),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4073 u50 50),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u31 (R u7 Z1137 7) 31),Z2299,Z3471⟩,⟨Z462,Z1422,(R Z2482 u108 108),Z3739⟩,⟨Z702,(R u31 Z1569 31),(R u56 Z2769 56),Z3920⟩,⟨Z894,(R u101 Z1932 101),(R Z3208 u125 125),(R Z3993 u50 50)⟩⟩,⟨⟨⟨Z261,Z4106,Z261,Z261⟩,Z1194,Z2346,Z3530⟩,⟨Z518,Z1439,Z2579,Z3821⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),Z2843,Z3938⟩,⟨Z948,Z2011,Z3302,(R Z4011 u50 50)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4128,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1233 u120 120),Z2372,Z3610⟩,⟨(R Z595 u108 108),Z1530,(R u113 Z2632 113),Z3873⟩,⟨Z797,(R Z1817 u97 97),(R u57 Z3010 57),(R Z3957 u60 60)⟩,⟨Z1019,Z2117,Z3335,(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1095,(R u44 Z2230 44),Z3425⟩,⟨⟨Z443,Z4152,Z443,Z443⟩,(R (R Z1338 u89 89) u122 122),Z2427,Z3668⟩,⟨Z679,(R u31 Z1555 31),(R u101 Z2729 101),Z3902⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1891 101),Z3158,Z3980⟩⟩,⟨⟨⟨Z158,Z4078,Z158,Z158⟩,(R u7 Z1148 7),(R (R Z2325 u105 105) u125 125),Z3491⟩,⟨Z485,Z1426,(R Z2487 u108 108),Z3755⟩,⟨(R u31 (R u7 Z719 7) 31),(R u31 Z1579 31),Z2788,Z3924⟩,⟨Z903,(R u101 Z1938 101),(R Z3232 u64 64),Z3998⟩⟩,⟨⟨⟨Z267,(R Z4111 u60 60),Z267,Z267⟩,Z1199,Z2356,Z3564⟩,⟨Z529,Z1446,Z2594,Z3827⟩,⟨Z776,(R Z1735 u50 50),(R (R u56 Z2880 56) u64 64),Z3942⟩,⟨Z966,(R u56 Z2028 56),(R Z3314 u120 120),Z4016⟩⟩,⟨⟨⟨Z334,Z4133,Z334,Z334⟩,(R u57 Z1244 57),Z2379,Z3614⟩,⟨Z599,Z1534,Z2657,Z3877⟩,⟨Z801,Z1841,(R u57 Z3014 57),Z3961⟩,⟨Z1023,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3353,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4062 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1102 u30 30),(R u44 Z2238 44),Z3437⟩,⟨⟨Z452,(R Z4157 u50 50),Z452,Z452⟩,(R u31 Z1359 31),(R u44 Z2436 44),Z3691⟩,⟨Z685,(R u31 Z1559 31),(R u101 Z2742 101),Z3906⟩,⟨Z869,Z1905,(R (R Z3182 u30 30) u64 64),Z3984⟩⟩,⟨⟨⟨Z163,Z4089,Z163,Z163⟩,(R u71 Z1171 71),Z2335,Z3510⟩,⟨Z493,Z1430,(R u121 (R u113 Z2525 113) 121),Z3763⟩,⟨(R u71 Z742 71),Z1647,Z2799,(R Z3928 u50 50)⟩,⟨Z917,(R u37 (R u7 Z1962 7) 37),(R (R Z3262 u95 95) u123 123),Z4002⟩⟩,⟨⟨⟨Z287,Z4115,Z287,Z287⟩,Z1209,Z2362,Z3570⟩,⟨Z546,(R (R (R Z1495 u89 89) u95 95) u125 125),(R Z2617 u49 49),Z3832⟩,⟨Z785,Z1755,(R (R u56 Z2885 56) u64 64),Z3946⟩,⟨(R Z991 u28 28),Z2048,Z3321,Z4020⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4138,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1251 57),Z2392,Z3618⟩,⟨(R Z621 u5 5),Z1538,Z2682,Z3881⟩,⟨Z805,Z1851,(R (R Z3100 u122 122) u123 123),Z3966⟩,⟨(R Z1046 u5 5),(R (R Z2168 u105 105) u122 122),Z3380,Z4040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
